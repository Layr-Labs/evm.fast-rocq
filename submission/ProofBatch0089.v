From Candidate Require Import ProofBatch0054 ProofBatch0040 ProofBatch0006 ProofBatch0012 ProofBatch0051 ProofBatch0057 ProofBatch0047 ProofBatch0011 ProofBatch0044 ProofBatch0055 ProofBatch0000 ProofBatch0074 ProofBatch0002 ProofBatch0024 ProofBatch0062 ProofBatch0007 ProofBatch0088 ProofBatch0058 ProofBatch0003 ProofBatch0023 ProofBatch0025 ProofBatch0045 ProofBatch0026 ProofBatch0073 ProofBatch0013 ProofBatch0077 ProofBatch0056 ProofBatch0076 ProofBatch0035 ProofBatch0028 ProofBatch0021 ProofBatch0022 ProofBatch0018 ProofBatch0046 ProofBatch0039 ProofBatch0060 ProofBatch0036 ProofBatch0009 ProofBatch0042 ProofBatch0080 ProofBatch0053 ProofBatch0034 ProofBatch0001 ProofBatch0065 ProofBatch0066 ProofBatch0005 ProofBatch0082 ProofBatch0014 ProofBatch0041 ProofBatch0084 ProofBatch0081 ProofBatch0064 ProofBatch0087 ProofBatch0069 ProofBatch0071 ProofBatch0059 ProofBatch0086 ProofBatch0038 ProofBatch0061 ProofBatch0010 ProofBatch0067 ProofBatch0020 ProofBatch0075 ProofBatch0049 ProofBatch0029 ProofBatch0032 ProofBatch0037 ProofBatch0050 ProofBatch0043 ProofBatch0052 ProofBatch0072 ProofBatch0004 ProofBatch0008 ProofBatch0063 ProofBatch0068 ProofBatch0030 ProofBatch0070 ProofBatch0031 ProofBatch0033 ProofBatch0019 ProofBatch0079 ProofBatch0078 ProofBatch0085 ProofBatch0083.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.HOL.src.list.src Require list.
From Galette.cakeml.pancake.semantics Require panSem pan_commonProps panProps.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.pancake Require panLang.
From InitE.Guest Require Ast HostMemory.
From Galette.HOL.src.list.src.list Require extra.
From Galette.cakeml.compiler.encoders.asm Require asm.
From InitE.InitE Require Parameters SourceSemantics SourceAllocation.
From Galette.HOL.src.coretypes Require option.
From Stdlib Require ZArith.
From Galette.cakeml.semantics.ffi Require ffi.
Module QbML.
Import Base.
Import words.
Import finite_map.
Import list.
Import panSem pan_commonProps.
Import Qbk QZ QaK Qbh Qcv QaL Qau QaT Qae Qa0 QcI.
Open Scope N_scope.
Local Lemma row_at_index {A B:Type}(P:A->B->Prop)xs ys x:List.Forall2 P xs ys ->List.In x xs ->exists i y,List.nth_error xs i=Some x/\List.nth_error ys i=Some y/\P x y.
Proof.
intros Bound;induction Bound as[|a b xs ys Rel More IH];[contradiction|].
intros[<-|Member].
- exists O,b;auto.
- destruct(IH Member)as(i&y&Left&Right&Good);exists(S i),y;auto.
Qed.
Theorem YfsD {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp spec changed:Yam s bs pl rows n bo arr tx log builder msg fence first ->Yn s hp ->List.In spec tx_rows ->record_offset spec<>8 ->Yj s tx(record_offset spec)=Word(Yq changed) ->Ybj s hp changed ->forall base off row,(base=bs/\off=72 \/base=tx/\off=8) ->Yao s base off(Yq row) ->YaR s hp row ->Yau(YV row)changed.
Proof.
intros(h&old&fresh&warm&Ptr&_&_&_&_&_&_&_&_&_&Block&Tx&_&Group&Unique&_)Heap Member Different Field Ready base off row Read Slot Live.
unfold Yn in Ptr,Heap;rewrite Heap in Ptr;injection Ptr as<-.
set(members:=(old++fresh)++warm)in*.
assert(Chosen:forall base spec row,YaU s base spec row ->List.In row members ->forall expected,Ybj s hp expected ->Yj s base(record_offset spec)=Word(Yq expected) ->row=expected).
{ intros base0 spec0 item Bind In Expected Rdy Cell.
destruct Bind as((_&Value) &_&_).
apply(Ya8 s hp hp item Expected(proj1(proj1 Group item In))Rdy).
congruence. }
destruct(row_at_index _ _ _ _ Tx Member)as(i&selected&AtSpec&AtSel&Binding).
assert(InSel:List.In selected members).
{ unfold members;apply in_or_app;left;apply in_or_app;right;eapply List.nth_error_In;exact AtSel. }
pose proof(Chosen tx spec selected Binding InSel changed Ready Field)as ->.
assert(TxAddr:List.In(Yq changed)(map Yq fresh)).
{ apply in_map;eapply List.nth_error_In;exact AtSel. }
unfold members in Unique;rewrite !map_app in Unique.
apply NoDup_app_remove_r in Unique as Outer.
assert(TxND:List.NoDup(map Yq fresh))by(now apply NoDup_app_remove_l in Outer).
pose proof(NoDup_app_disj(map Yq old) (map Yq fresh)Outer)as Between.
destruct Read as[(-> & ->)|(-> & ->)].
- assert(MemberBlock:List.In YaJ(block_rows++[YaJ]))by(apply in_or_app;right;left;reflexivity).
destruct(row_at_index _ _ _ YaJ Block MemberBlock)as(j&peer&_&AtPeer&Bind).
assert(InPeer:List.In peer members).
{ unfold members;apply in_or_app;left;apply in_or_app;left;eapply List.nth_error_In;exact AtPeer. }
pose proof(Chosen bs YaJ peer Bind InPeer row(proj1 Live)(proj2 Slot))as ->.
apply(proj2 Group changed row InSel InPeer);intro Eq.
apply(Between(Yq row));[apply in_map;eapply List.nth_error_In;exact AtPeer|now rewrite<-Eq].
- destruct(row_at_index _ _ _(Build_record_table 8 20 24 32)Tx(or_introl eq_refl))as(j&peer&AtRead&AtPeer&Bind).
assert(InPeer:List.In peer members).
{ unfold members;apply in_or_app;left;apply in_or_app;right;eapply List.nth_error_In;exact AtPeer. }
pose proof(Chosen tx(Build_record_table 8 20 24 32)peer Bind InPeer row(proj1 Live)(proj2 Slot))as ->.
apply(proj2 Group changed row InSel InPeer);intro Eq.
assert(AtAddress:List.nth_error(map Yq fresh)i=Some(Yq changed)).
{ rewrite List.nth_error_map,AtSel;reflexivity. }
assert(AtReadAddress:List.nth_error(map Yq fresh)j=Some(Yq row)).
{ rewrite List.nth_error_map,AtPeer;reflexivity. }
assert(InRange:(i<length(map Yq fresh))%nat).
{ apply List.nth_error_Some;rewrite AtAddress;discriminate. }
assert(Same:i=j)by(apply(proj1(List.NoDup_nth_error _)TxND i j InRange);congruence).
subst j;rewrite AtSpec in AtRead;injection AtRead as ->;apply Different;reflexivity.
Qed.
End QbML.
Module QbMM.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaC QhH QZ QT Qb0c QU Qd8 Qaa QQ Qa9 Qha Qac Qeq QJ QaL QbMK Qaiu QUZ QbML QN Qar Qau Qay Qbx QaT QxZ Qae Qa7 Qa0 QcI.
Open Scope N_scope.
Local Abbreviation clear_storage:= (Yh guestFn_destroy_storage).
Local Abbreviation table_set:= (Yh guestFn_htab_set).
Local Definition storage_mark_row:=Build_record_table 24 52 56 32.
Theorem YfsE {F}(en s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first ret:let R:=fun st=>Yam st bs pl rows n bo arr tx log builder msg fence first in mapped en ->R s ->Yb1 s bs tx ->reached clear_storage en table_set s -> (forall hp row key,Yn s hp ->Yj s tx 24=Word(Yq row) ->Ybj s hp row ->Ya s(strlit "key")key ->YaR s hp row/\ YK8(Yq row)(array_order(table_arrays_at row)) (Yc9(table_arrays_at row))key hp(Yav row)) ->evaluate(table_set,s)=(Some(panSem.Return ret),t) ->R t/\Yb1 t bs tx.
Proof.
intros R Map Tables Reads Visit Supported Run.
pose proof Tables as(hp&old&fresh&warm&Ptr&Align&_&_&_&_&_&_&_&Ts&_).
destruct(Y2X en s tx(proj1 Map)Visit Ts)as(tab&key&_&Field&T&K&V).
assert(Member:List.In storage_mark_row tx_rows)by(right;right;left;reflexivity).
destruct(YzN s bs pl rows n bo arr tx log builder msg fence first storage_mark_row tab Tables Member Field)as(h&row&Hp&Hi&Address&_&Ready&Apart).
unfold Yn in Ptr,Hp;rewrite Ptr in Hp;injection Hp as<-;subst tab.
destruct(Supported hp row key Ptr Field Ready K)as(Row&Query).
refine(YfsC s t bs pl rows n bo arr tx log builder msg fence first transaction_fields storage_mark_row row hp key(n2w 1)ret Tables Member Field Row Ptr Align Hi Query Reads _(path_mapped _ _ _ _ Map Visit)T K V Run).
intros base off peer Which Slot Live _.
exact(YfsD s bs pl rows n bo arr tx log builder msg fence first hp storage_mark_row row Tables Ptr Member ltac:(discriminate)Field Ready base off peer Which Slot Live).
Qed.
Theorem YfsF {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first ret:let R:=fun st=>Yam st bs pl rows n bo arr tx log builder msg fence first in code s=Yi ->FLOOKUP(globals s)sk_key=Some(ValWord(YD bs)) ->Yal bs tx ->R s ->Yb1 s bs tx ->evaluate(Yh guestFn_sk_make,s)=(Some(panSem.Return ret),t) ->R t/\Yb1 t bs tx.
Proof.
intros R Code Key(Before&After)Tables Reads Run.
set(buf:=YD bs)in*.
destruct(YjL s t buf ret Code Key ltac:(pose proof(w2n_lt tx);lia)Run)as(Names&Words).
destruct(evaluate_invariants _ _ _ _ Run)as(Domain&_&Byte&_).
split.
- exact(YdZY s t bs pl rows n bo arr tx log builder msg fence first Tables Before After Names Domain Byte Words).
- pose proof Tables as(hp&past&fresh&warm&Ptr&_&_&BsTx&TxFence&Fence&Msg&First&_).
assert(Stop:Yn t hp)by(unfold Yn;now rewrite Names).
refine(YdZe s t bs pl rows n bo arr tx log builder msg fence first hp hp Tables Reads Ptr Stop(N.le_refl _)Domain Byte _ _ _).
+unfold Yj;apply Words;right;rewrite Yo by(pose proof(w2n_lt hp);lia);lia.
+unfold Yj;apply Words;left;rewrite Yo by(pose proof(w2n_lt buf);lia);lia.
+intros base off row Which Slot Ready Away b len cell Seg Cell.
assert(Buffer:YS bs pl rows n bo arr tx log builder fence first buf 64)by(left;apply active_key_region).
specialize(Away buf 64 b len Buffer Seg);unfold YU in Away;unfold YA in Cell.
apply Words;lia.
Qed.
End QbMM.
Module QbMN.
Import Base Classical.
Import words.
Import finite_map alist.
Import list.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QT QU Qav QcB QdX Qaf Qaq QJ Qc7 QN QHD Qak QEJ.
Open Scope N_scope.
Local Abbreviation clear_storage:= (Yh guestFn_destroy_storage).
Local Abbreviation Yu4:= (Yh guestFn_sk_make).
Local Definition storage_mark(p:prog 64):bool:=match p with Call(Some(None,None))f[panLang.Load One(Op asm.Add[Var Global g;Const off]);Var Local k;Const v] =>bool_decide(f=strlit "htab_set") &&bool_decide(g=strlit "ts") &&bool_decide(off=n2w 24) &&bool_decide(k=strlit "k") &&bool_decide(v=n2w 1) |_=>false end.
Local Definition YfsG(p:prog 64):bool:=match p with|Seq a b=>storage_mark a&&negb(storage_mark b) |DecCall k One f _ b=>storage_mark b&&bool_decide(k=strlit "k")&&bool_decide(f=strlit "sk_make") |_=>false end.
Local Definition YfsH(p:prog 64):bool:=match p with Seq a _=>storage_mark a|_=>false end.
Local Definition YfsI:=Eval vm_compute in call_closure 5000[](QdX.callees clear_storage).
Local Definition in_clear f:=existsb(fun k=>bool_decide(k=f))YfsI.
Local Definition YfsJ(p:prog 64):bool:=match p with Call _ f _|DecCall _ _ f _ _=>bool_decide(f=strlit "htab_set")&&negb(storage_mark p) |_=>false end.
Local Example storage_mark_checked:YAK storage_mark YfsG Ymm/\ excludes_site(Yij storage_mark YfsG)(fun _=>true)clear_storage=true/\ forallb(YaG YfsJ in_clear)(functions guestAst)=true/\ excludes_site YfsJ in_clear clear_storage=true/\ forallb(YaG YfsH in_clear)(functions guestAst)=true/\ excludes_site YfsH in_clear clear_storage=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Example storage_key_decl:FLOOKUP Yi(strlit "sk_make")=Some([(strlit "addr",One);(strlit "key",One)],(Yu4,One)).
Proof. vm_compute;reflexivity. Qed.
Local Opaque evaluate Yi.
Local Strategy opaque[in_clear].
Local Lemma YfsK {F}(en caller:state 64 F)site args:code en=Yi ->reached clear_storage en site caller ->YN site(strlit "htab_set")args ->storage_mark site=true.
Proof.
intros Code At Call.
destruct storage_mark_checked as(_&_&Sites&Safe&_).
pose proof(YaS _ _ Sites _ _ _ _ Code Safe At)as Good.
destruct site;cbn[YN]in Call;try contradiction;destruct Call as[-> ->];cbn[YfsJ]in Good;apply Bool.negb_false_iff;exact Good.
Qed.
Theorem YfsL {F}(en caller:state 64 F)site args buf:code en=Yi ->FLOOKUP(globals en)(strlit "sk_buf")=Some(ValWord buf) ->w2n buf+52<=dimword 64 ->reached clear_storage en site caller ->YN site(strlit "htab_set")args ->Ya caller(strlit "k")buf.
Proof.
intros Code Buf Fit At Call.
destruct storage_mark_checked as((Decl&Parents) &Root&_&_&Local&Scope).
pose proof(YfsK en caller site args Code At Call)as Mark.
destruct(Ygd storage_mark YfsG Ymm Decl Parents clear_storage en caller site Code Root eq_refl At Mark)as(p&s&Visit&Edge& [Parent|(f&xs&ls&rt&Bad&_)]);[|discriminate Bad].
pose proof(YaS _ _ Local _ _ _ _ Code Scope Visit)as Only.
pose proof(YJ _ _ Code _ _ Visit)as Cs.
destruct p;try discriminate Parent.
- change(storage_mark p1=false)in Only.
change(storage_mark p1&&negb(storage_mark p2)=true)in Parent.
rewrite Only in Parent;discriminate Parent.
- destruct s0;try discriminate Parent.
cbn[YfsG]in Parent;apply andb_true_iff in Parent as[Both Name];apply andb_true_iff in Both as[_ Slot].
apply bool_decide_spec in Name,Slot;subst.
inversion Edge;subst.
+match goal with Entry:QJ.entry_call s(strlit "sk_make")_ _ _ _|-_=>pose proof Entry as(vs&Operands&Lookup&Tick);pose proof(Yak s _ _ _ _ _ _ _ _ Cs storage_key_decl Lookup)as ->end.
discriminate Mark.
+match goal with Entry:QJ.entry_call s(strlit "sk_make")_ _ _ _|-_=>pose proof Entry as(vs&Operands&Lookup&Tick);pose proof(Yak s _ _ _ _ _ _ _ _ Cs storage_key_decl Lookup)as ->end.
assert(ReachedKey:reached clear_storage en Yu4(set_locals ls(dec_clock s))).
{ refine(reached_child _ _ _ _ _ _ Visit _);eapply bound_run;eassumption. }
assert(Global:FLOOKUP(globals(set_locals ls(dec_clock s)))(strlit "sk_buf")=Some(ValWord buf)).
{ rewrite(Ynz en _ _ _(or_intror(or_introl eq_refl))Code ReachedKey); [exact Buf|cbn[transfer_table_bindings List.map List.In];tauto]. }
match goal with KeyRun:evaluate(Yu4,set_locals ls(dec_clock s))=(Some(panSem.Return ?ret),_)|-_=>pose proof(YFw(set_locals ls(dec_clock s))_ buf ret Cs Global Fit KeyRun)as ->end.
unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
Qed.
Local Lemma YfsM p args:storage_mark p=true ->YN p(strlit "htab_set")args ->exists field value,args=[field;Var Local(strlit "k");value].
Proof.
intros Mark Call;unfold storage_mark in Mark.
repeat match type of Mark with|context[match ?x with _=>_ end]=>first[is_var x;destruct x;try discriminate Mark|fail 1]end;try discriminate Mark.
cbn[YN]in Call;destruct Call as[-> <-].
apply andb_true_iff in Mark as[Prefix _];apply andb_true_iff in Prefix as[_ Key].
apply bool_decide_spec in Key;subst;eauto.
Qed.
Local Example storage_mark_decl:FLOOKUP Yi(strlit "htab_set")=Some( [(strlit "t",One);(strlit "key",One);(strlit "value",One)],(Yh guestFn_htab_set,One)).
Proof. vm_compute;reflexivity. Qed.
Theorem YfsN {F}(en caller:state 64 F)site args buf ls rt:code en=Yi ->FLOOKUP(globals en)(strlit "sk_buf")=Some(ValWord buf) ->w2n buf+52<=dimword 64 ->reached clear_storage en site caller ->YN site(strlit "htab_set")args ->QJ.entry_call caller(strlit "htab_set")args(Yh guestFn_htab_set)ls rt ->Ya(set_locals ls(dec_clock caller))(strlit "key")buf.
Proof.
intros Code Buf Fit At Call Enter.
pose proof(YfsL en caller site args buf Code Buf Fit At Call)as Key.
destruct(YfsM site args(YfsK en caller site args Code At Call)Call)as(field&value& ->).
destruct Enter as(vs&Args&Lookup&Tick).
cbn[extra.OPT_MMAP eval]in Args;rewrite Key in Args.
destruct(eval caller field)as[tab|]in Args;[|discriminate Args].
destruct(eval caller value)as[val|]in Args;[injection Args as<-|discriminate Args].
unfold lookup_code in Lookup;rewrite(YJ _ _ Code _ _ At),storage_mark_decl in Lookup.
destruct(_&&_)%bool in Lookup;[|discriminate Lookup].
injection Lookup as<- _.
unfold Ya;cbn[set_locals locals list.ZIP list.MAP List.map].
rewrite FLOOKUP_FUPDATE_LIST;reflexivity.
Qed.
End QbMN.
Module QbMO.
Import Base Classical.
Import words alignment.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QaC QZ QkU QT QU Qaa QQ Qha QrW Qbi QaL QN8 Qb3U Qar Qau QaT QxZ Qae Qa7 QkR Qa0 Qfj QcI Qad.
Open Scope N_scope.
Local Lemma transaction_field_fits spec:List.In spec tx_rows ->record_offset spec+8<=72.
Proof.
cbn[tx_rows List.In];intros[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]]];vm_compute;discriminate.
Qed.
Theorem YfsO {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp spec r key value ret:let R:=fun st=>Yam st bs pl rows n bo arr tx log builder msg fence first in R s ->List.In spec tx_rows ->Yj s tx(record_offset spec)=Word(Yq r) ->YaR s hp r ->Yn s hp ->aligned 3 hp ->w2n hp<=w2n Yy ->YOB s hp r key ->mapped s ->Ya s(strlit "t")(Yq r) ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->R t/\(forall off,off+8<=72 ->Yj t tx off=Yj s tx off) /\ (forall peer,List.In peer tx_rows -> (peer=spec \/Ygq s tx peer) ->Ygq t tx peer) /\ forall b len a,YS bs pl rows n bo arr tx log builder fence first b len ->YA b len a ->memory t a=memory s a.
Proof.
intros R Layout Member Slot Linked Ptr Align Limit Key Map T K V Run.
destruct(YeW5 s t bs pl rows n bo arr tx log builder msg fence first transaction_fields spec r hp key value ret Layout Member Slot Linked Ptr Align Limit Key Map T K V Run)as(stop&target&Stop&Span&Address&Size&New&Tables&Keep).
pose proof Layout as(cap&old&fresh&warm&Heap&_&_&BsTx&TxFence&Fence&Msg&First&_).
unfold Yn in Ptr,Heap;rewrite Ptr in Heap;injection Heap as<-.
assert(RecordCell:forall off,off+8<=72 ->Yj t tx off=Yj s tx off).
{ intros off Fit;unfold Yj;apply(Keep tx 72).
- left;right;split;reflexivity.
- unfold YA;rewrite Yo by(pose proof(w2n_lt hp);lia);lia. }
split;[exact Tables|split;[exact RecordCell|split;[|exact Keep]]].
intros peer InPeer Own.
pose proof(transaction_field_fits peer InPeer)as Offset.
destruct(classic(peer=spec))as[->|Different].
- exists stop,target;split;[exact Stop|split;[now rewrite RecordCell,Address|exact New]].
- destruct Own as[Impossible|(cap&other&Heap&Other&Row)];[contradiction|].
unfold Yn in Ptr,Heap;rewrite Ptr in Heap;injection Heap as<-.
exists stop,other;split;[exact Stop|split;[now rewrite RecordCell|]].
apply(Yrr t hp stop other(proj1 Span)).
destruct(evaluate_invariants _ _ _ _ Run)as(Domain&_&Byte&_).
apply(YeM s t hp other Row Domain Byte).
assert(Apart:Yau(YV other)r).
{ exact(YemF s bs pl rows n bo arr tx log builder msg fence first hp spec peer r other Layout Ptr Member InPeer(not_eq_sym Different)Slot(proj1 Linked)Other(proj1 Row)). }
intros b len a Seg Cell.
destruct(proj1 Row)as(Base&Width&Wide&Contents).
destruct(YcF s hp _ _ _ _ Contents Base Wide b len Seg)as(Low&Len&Top).
exact(Yk7 s t hp r key value ret(proj1 Linked)Ptr Limit Map T K V Run b len a Low Len Top((proj1(YfH _ _))Apart b len Seg)Cell).
Qed.
Theorem YfsP {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp spec r key value ret:let R:=fun st=>Yam st bs pl rows n bo arr tx log builder msg fence first in R s ->List.In spec tx_rows ->Yj s tx(record_offset spec)=Word(Yq r) ->YaR s hp r ->Yn s hp ->aligned 3 hp ->w2n hp<=w2n Yy ->YOB s hp r key ->mapped s ->Ya s(strlit "t")(Yq r) ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->R t/\(forall off,off+8<=72 ->Yj t tx off=Yj s tx off) /\ (forall peer,List.In peer tx_rows -> (peer=spec \/Ygq s tx peer) ->Ygq t tx peer).
Proof.
intros R Layout Member Slot Linked Ptr Align Limit Key Map T K V Run.
destruct(YfsO s t bs pl rows n bo arr tx log builder msg fence first hp spec r key value ret Layout Member Slot Linked Ptr Align Limit Key Map T K V Run)as(Tables&Cells&Links&Regions).
exact(conj Tables(conj Cells Links)).
Qed.
Theorem YfsQ {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp spec r key value ret:let R:=fun st=>Yam st bs pl rows n bo arr tx log builder msg fence first in R s ->List.In spec tx_rows ->Yj s tx(record_offset spec)=Word(Yq r) ->YaR s hp r ->Yn s hp ->aligned 3 hp ->w2n hp<=w2n Yy ->YK8(Yq r)(array_order(table_arrays_at r))(Yc9(table_arrays_at r))key hp(Yav r) ->mapped s ->Ya s(strlit "t")(Yq r) ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->R t/\(forall off,off+8<=72 ->Yj t tx off=Yj s tx off) /\ (forall peer,List.In peer tx_rows -> (peer=spec \/Ygq s tx peer) ->Ygq t tx peer).
Proof.
intros R Layout Member Slot Linked Ptr Align Limit Key Map T K V Run.
exact(YfsP s t bs pl rows n bo arr tx log builder msg fence first hp spec r key value ret Layout Member Slot Linked Ptr Align Limit(or_introl Key)Map T K V Run).
Qed.
End QbMO.
Module QbMP.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qbf QZ QT QaC QhH QbMI QbMJ QbMM Qb0c QU Qav Qd8 QajC QQ Qa9 Qha QdX QfH QQJ Qac QdH QE4 Qeq Qaj Qcv Qaf Qaq QacZ QJ QbMN QaL QUZ QbMO QN Qar Qau Qay Qbx QaT QxZ Qae Qa7 QdS Qak QkR Qa0 QEJ QcI.
Open Scope N_scope.
Local Abbreviation clear_storage:= (Yh guestFn_destroy_storage).
Local Abbreviation table_set:= (Yh guestFn_htab_set).
Local Abbreviation Yu4:= (Yh guestFn_sk_make).
Local Definition mark_call f:=bool_decide(f=strlit "htab_set").
Local Definition key_call f:=bool_decide(f=strlit "sk_make").
Definition storage_clear_summarized_call f:=mark_call f||key_call f||bool_decide(f=strlit "jdel").
Local Definition clear_site(p:prog 64):bool:=match p with Call _ f _|DecCall _ _ f _ _=>storage_clear_summarized_call f|_=>false end.
Local Definition clear_names:=Eval vm_compute in call_closure 5000[](QdX.callees clear_storage).
Local Definition in_clear f:=existsb(fun k=>bool_decide(k=f))clear_names.
Local Definition prefix_callee f:=arithmetic_reader 10 f||mark_call f||key_call f.
Local Definition prefix_leaf p:=arithmetic_read_only(arithmetic_reader 10)p.
Local Example storage_clear_prefix_checked:forallb(YaG clear_site in_clear)(functions guestAst)=true/\ reached_prefix_check clear_site in_clear prefix_leaf prefix_callee clear_storage=true.
Proof. vm_compute;split;reflexivity. Qed.
Local Example clear_prefix_decls:FLOOKUP Yi(strlit "htab_set")=Some( [(strlit "t",One);(strlit "key",One);(strlit "value",One)],(table_set,One)) /\ FLOOKUP Yi(strlit "sk_make")=Some([(strlit "addr",One);(strlit "key",One)],(Yu4,One)) /\ YeV(strlit "htab_set")=true/\YeV(strlit "sk_make")=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Opaque evaluate Yi arithmetic_reader arithmetic_read_only.
Local Definition storage_mark_row:=Build_record_table 24 52 56 32.
Local Lemma transaction_field_fits spec:List.In spec tx_rows ->record_offset spec+8<=72.
Proof.
cbn[tx_rows List.In];intros[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]]];vm_compute;discriminate.
Qed.
Theorem YVj {F}(en caller:state 64 F)site f args bs pl rows n bo arr tx log builder msg fence first:let R:=fun st=>Yam st bs pl rows n bo arr tx log builder msg fence first in mapped en ->R en ->Yb1 en bs tx ->Yb6 en tx ->Yal bs tx ->FLOOKUP(globals en)sk_key=Some(ValWord(YD bs)) -> (forall spec,List.In spec tx_rows ->Ygq en tx spec) ->reached clear_storage en site caller ->YN site f args ->storage_clear_summarized_call f=true ->R caller/\Yb1 caller bs tx/\Yb6 caller tx/\ (forall spec,List.In spec tx_rows ->Ygq caller tx spec) /\ (forall off,off+8<=72 ->Yj caller tx off=Yj en tx off) /\ (forall a,scratchStart<=w2n a ->memory caller a=memory en a) /\ (forall a,YA msg 176 a ->memory caller a=memory en a).
Proof.
intros R Map Ready Reads Floor Order Key Linked At Call Marker.
set(P:=fun s=>R s/\Yb1 s bs tx/\Yb6 s tx/\ (forall spec,List.In spec tx_rows ->Ygq s tx spec) /\ (forall off,off+8<=72 ->Yj s tx off=Yj en tx off) /\ (forall a,scratchStart<=w2n a ->memory s a=memory en a) /\ (forall a,YA msg 176 a ->memory s a=memory en a)).
assert(MemberMark:List.In storage_mark_row tx_rows)by(right;right;left;reflexivity).
assert(Fit:w2n(YD bs)+52<=dimword 64).
{ pose proof(proj2 Order);pose proof(w2n_lt tx);lia. }
assert(Same:forall s t,Yx t=Yx s ->memaddrs t=memaddrs s ->be t=be s ->P s ->P t).
{ intros s t Data Dom Byte(Tables&Indexes&Ordered&Links&Cells&Scratch&Message);split.
- exact(Yzr s t bs pl rows n bo arr tx log builder msg fence first Data Dom Byte Tables).
- split.
+exact(YFt s t bs tx Indexes(f_equal snd Data)Dom Byte(f_equal fst Data)).
+assert(Keep:forall off,Yj t tx off=Yj s tx off)by(intro off;exact(f_equal(fun m=>m(tx+n2w off)%w)(f_equal fst Data))).
split;[apply(Yh7 s t tx Ordered);intros spec _;apply Keep|].
split.
*intros spec Member;exact(YCm s t tx spec Data Dom Byte(Links spec Member)).
*split.
{ intros off FitOff;rewrite Keep;exact(Cells off FitOff). }
split.
{ intros a High;rewrite(f_equal fst Data:memory t=memory s);exact(Scratch a High). }
intros a Cell;rewrite(f_equal fst Data:memory t=memory s);exact(Message a Cell). }
assert(Mark:clear_site site=true).
{ destruct site;cbn[YN]in Call;try contradiction;destruct Call as[-> ->];exact Marker. }
destruct storage_clear_prefix_checked as(Closed&Prefix).
refine(YdaT clear_storage en P Same Map clear_site in_clear prefix_leaf prefix_callee clear_storage en site caller _ _ Closed Prefix(reached_root _ _)(conj Ready(conj Reads(conj Floor(conj Linked(conj(fun _ _=>eq_refl)(conj(fun _ _=>eq_refl)(fun _ _=>eq_refl)))))))At Mark).
- intros p Good s r t Visit Live Run Flow.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
exact(Same s t(YdA _(@Yb2 F 10)p Good s t r(YJ _ _(proj1 Map)_ _ Visit)Run)Dom Byte Live).
- intros p name xs Good Here s body ls rt r t Visit Live Enter Run Flow.
unfold prefix_callee in Good;repeat rewrite orb_true_iff in Good;destruct Good as[[Read|Write]|Make].
all:pose proof(YJ _ _(proj1 Map)_ _ Visit)as Code.
all:pose proof Enter as(vs&Operands&Lookup&Tick).
+rewrite Code in Lookup.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
exact(Same s t(@Yb2 F 10 name Read vs body ls rt Lookup(set_locals ls(dec_clock s))t r Code Run)Dom Byte Live).
+unfold mark_call in Write;apply bool_decide_spec in Write;subst name.
destruct(YcN s t(strlit "htab_set")xs body ls rt r Code(proj1(proj2(proj2 clear_prefix_decls)))Enter Run Flow)as(ret& ->).
pose proof(Yak s _ _ _ _ _ _ _ _ Code(proj1 clear_prefix_decls)Lookup)as ->.
set(z:=set_locals ls(dec_clock s))in*.
assert(Entered:reached clear_storage en table_set z).
{ refine(reached_child _ _ _ _ _ _ Visit _).
destruct p;cbn[YN]in Here;try contradiction;destruct Here as[-> ->].
- exact(called_run _ _ _ _ _ _ _ Enter).
- exact(bound_run _ _ _ _ _ _ _ _ _ Enter). }
destruct(Same s z eq_refl eq_refl eq_refl Live)as(Tables&Indexes&Ordered&Links&Cells&Scratch&Message).
assert(Operand:Ya z(strlit "key")(YD bs)).
{ exact(YfsN en s p xs(YD bs)ls rt(proj1 Map)Key Fit Visit Here Enter). }
assert(Rows:forall hp row,Yj z tx 24=Word(Yq row) ->Ybj z hp row ->YaR z hp row).
{ intros hp row Slot ReadyRow.
destruct(Links storage_mark_row MemberMark)as(h&current&H&Current&L).
change(Yj z tx 24=Word(Yq current))in Current.
rewrite Slot in Current;injection Current as Address.
assert(Eq:current=row)by(exact(Ya8 z h hp current row(proj1 L)ReadyRow(eq_sym Address))).
subst current;exact(conj ReadyRow(proj2 L)). }
assert(Supported:forall hp row key,Yn z hp ->Yj z tx 24=Word(Yq row) ->Ybj z hp row ->Ya z(strlit "key")key ->YaR z hp row/\ YK8(Yq row)(array_order(table_arrays_at row)) (Yc9(table_arrays_at row))key hp(Yav row)).
{ intros hp row key Heap Slot Row KeyRead;split;[exact(Rows hp row Slot Row)|].
assert(Eq:key=YD bs)by(unfold Ya in Operand,KeyRead;rewrite Operand in KeyRead;now injection KeyRead);subst key.
destruct(YzN z bs pl rows n bo arr tx log builder msg fence first storage_mark_row(Yq row)Tables MemberMark Slot)as(h&actual&Hp&_&Address&Binding&Actual&_).
unfold Yn in Heap,Hp;rewrite Heap in Hp;injection Hp as<-.
assert(SameRow:actual=row)by(exact(Ya8 z hp hp actual row Actual Row Address)).
subst actual;left;left.
apply(YdaH z bs tx storage_mark_row row Ordered MemberMark(proj2 Order)Slot).
rewrite(proj1(proj2 Binding));reflexivity. }
destruct(YfsE en z t bs pl rows n bo arr tx log builder msg fence first ret Map Tables Indexes Entered Supported Run)as(Next&ReadNext).
pose proof Tables as(hp&old&fresh&warm&Ptr&Align&Hi&_&_&_&_&_&_&Ts&_).
destruct(Y2X en z tx(proj1 Map)Entered Ts)as(tab&key&_&Field&T&K&V).
destruct(YzN z bs pl rows n bo arr tx log builder msg fence first storage_mark_row tab Tables MemberMark Field)as(h&row&Hp&_&Address&_&ReadyRow&_).
unfold Yn in Ptr,Hp;rewrite Ptr in Hp;injection Hp as<-;subst tab.
destruct(Supported hp row key Ptr Field ReadyRow K)as(Selected&Query).
destruct(YfsQ z t bs pl rows n bo arr tx log builder msg fence first hp storage_mark_row row key(n2w 1)ret Tables MemberMark Field Selected Ptr Align Hi Query(path_mapped _ _ _ _ Map Entered)T K V Run)as(_&RecordCell&RowFrame).
split;[exact Next|split;[exact ReadNext|split]].
{ apply(Yh7 z t tx Ordered);intros spec MemberSpec.
exact(RecordCell(record_offset spec)(transaction_field_fits spec MemberSpec)). }
split.
*intros spec MemberSpec;exact(RowFrame spec MemberSpec(or_intror(Links spec MemberSpec))).
*split.
{ intros off FitOff;rewrite RecordCell by exact FitOff;exact(Cells off FitOff). }
split.
{ intros a High.
rewrite(Yfs6 en z t bs pl rows n bo arr tx log builder msg fence first ret a Map Tables Entered Run High).
exact(Scratch a High). }
intros a Cell.
rewrite(Yfs9 en z t bs pl rows n bo arr tx log builder msg fence first ret a Map Tables Entered Run Cell).
exact(Message a Cell).
+unfold key_call in Make;apply bool_decide_spec in Make;subst name.
destruct(YcN s t(strlit "sk_make")xs body ls rt r Code(proj2(proj2(proj2 clear_prefix_decls)))Enter Run Flow)as(ret& ->).
pose proof(Yak s _ _ _ _ _ _ _ _ Code(proj1(proj2 clear_prefix_decls))Lookup)as ->.
set(z:=set_locals ls(dec_clock s))in*.
assert(Entered:reached clear_storage en Yu4 z).
{ refine(reached_child _ _ _ _ _ _ Visit _).
destruct p;cbn[YN]in Here;try contradiction;destruct Here as[-> ->].
- exact(called_run _ _ _ _ _ _ _ Enter).
- exact(bound_run _ _ _ _ _ _ _ _ _ Enter). }
destruct(Same s z eq_refl eq_refl eq_refl Live)as(Tables&Indexes&Ordered&Links&Cells&Scratch&Message).
assert(Installed:FLOOKUP(globals z)sk_key=Some(ValWord(YD bs))).
{ rewrite(Ynz en z clear_storage Yu4(or_intror(or_introl eq_refl))(proj1 Map)Entered).
- exact Key.
- cbn[sk_key transfer_table_bindings List.map List.In];tauto. }
destruct(YfsF z t bs pl rows n bo arr tx log builder msg fence first ret Code Installed Order Tables Indexes Run)as(Next&ReadNext).
destruct(YjL z t(YD bs)ret Code Installed Fit Run)as(Names&Words).
pose proof Tables as(hp&old&fresh&warm&Ptr&_&Hi&_&TxFence&Fence&Msg&First&_).
assert(Stop:Yn t hp)by(unfold Yn;now rewrite Names).
assert(Buffer:YS bs pl rows n bo arr tx log builder fence first(YD bs)64)by(left;apply active_key_region).
destruct(evaluate_invariants _ _ _ _ Run)as(Domain&_&Byte&_).
assert(Writes:forall a,w2n a+8<=w2n hp -> (w2n a+8<=w2n(YD bs) \/w2n(YD bs)+64<=w2n a) ->memory t a=memory z a)by(intros a _ Bounds;apply Words;lia).
destruct(YVw z t bs pl rows n bo arr tx log builder msg fence first hp hp(YD bs)64 Tables Ptr Stop(N.le_refl _)Buffer(proj2 Order)Domain Byte Writes)as(Keep&RowFrame).
split;[exact Next|split;[exact ReadNext|split]].
{ apply(Yh7 z t tx Ordered);intros spec MemberSpec.
exact(Keep(record_offset spec)(transaction_field_fits spec MemberSpec)). }
split.
*intros spec MemberSpec;exact(RowFrame spec MemberSpec(Links spec MemberSpec)).
*split.
{ intros off FitOff;rewrite Keep by exact FitOff;exact(Cells off FitOff). }
split.
{ intros a High;rewrite Words;[exact(Scratch a High)|right].
change(w2n hp<=scratchStart)in Hi;pose proof(proj2 Order);lia. }
intros a Cell;rewrite Words;[exact(Message a Cell)|right].
unfold YA in Cell;pose proof(proj2 Order);lia.
Qed.
Theorem YfsR {F}(en caller:state 64 F)site f args bs pl rows n bo arr tx log builder msg fence first:let R:=fun st=>Yam st bs pl rows n bo arr tx log builder msg fence first in mapped en ->R en ->Yb1 en bs tx ->Yb6 en tx ->Yal bs tx ->FLOOKUP(globals en)sk_key=Some(ValWord(YD bs)) -> (forall spec,List.In spec tx_rows ->Ygq en tx spec) ->reached clear_storage en site caller ->YN site f args ->storage_clear_summarized_call f=true ->R caller/\Yb1 caller bs tx/\Yb6 caller tx/\ (forall spec,List.In spec tx_rows ->Ygq caller tx spec) /\ (forall off,off+8<=72 ->Yj caller tx off=Yj en tx off) /\ (forall a,scratchStart<=w2n a ->memory caller a=memory en a).
Proof.
intros R Map Ready Reads Floor Order Key Linked At Call Marker.
destruct(YVj en caller site f args bs pl rows n bo arr tx log builder msg fence first Map Ready Reads Floor Order Key Linked At Call Marker)as(Tables&Indexes&Ordered&Links&Cells&Scratch&Message).
exact(conj Tables(conj Indexes(conj Ordered(conj Links(conj Cells Scratch))))).
Qed.
End QbMP.
Module Q1c.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import QaC Qat QZ Qaa QaE Qiq QbC Qeq QHu Qbi QaL Qar Qau Qae Qad.
Open Scope N_scope.
Theorem YfsS {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp stop:Yam s bs pl rows n bo arr tx log builder msg fence first ->Yb1 s bs tx ->Yn s hp ->Yn t stop ->aligned 3 stop ->w2n hp<=w2n stop<=w2n Yy ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") ->memaddrs t=memaddrs s ->be t=be s ->Yyc s t hp log ->Yam t bs pl rows n bo arr tx log builder msg fence first/\Yb1 t bs tx.
Proof.
intros Tables Read Ptr Stop Al Span Before After BG TG Domain Byte Write.
split.
- exact(YeUp s t bs pl rows n bo arr tx log builder msg fence first hp stop Tables Ptr Stop Al Span Before After BG TG Domain Byte Write).
- pose proof Tables as(h&past&fresh&warm&Heap&_&_&BsTx&TxFence&Fence&Msg&First&_).
unfold Yn in Ptr,Heap;rewrite Ptr in Heap;injection Heap as<-.
refine(YdZe s t bs pl rows n bo arr tx log builder msg fence first hp stop Tables Read Ptr Stop(proj1 Span)Domain Byte _ _ _).
+unfold Yj;apply Write;rewrite Yo by(pose proof(w2n_lt hp);lia);lia.
+unfold Yj;apply Write;rewrite Yo by(pose proof(w2n_lt hp);lia);lia.
+intros base off row Which Slot Ready Away b len cell Seg Cell.
assert(J:YS bs pl rows n bo arr tx log builder fence first log YP).
{ left;left;unfold Ybz;right;right;right;left;right;split;reflexivity. }
destruct(proj1 Ready)as(B&W&Wide&Contents).
destruct(YcF s hp _ _ _ _ Contents B Wide b len Seg)as(_&_&Top).
specialize(Away log YP b len J Seg).
unfold YA in Cell;unfold YU in Away;apply Write;lia.
Qed.
End Q1c.
Module QbMQ.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QaC QZ QT QHZ QU QaE Qiq QaK QQ Qha QQJ Qac QbC Qeq QgS Qab Qaj Qcv QJ QkQ Q1c QaL QbMK QN8 QUZ QbML QbMO Qau QaT Qae Qa7 QdS QkR Qa0 QcI.
Import Qar.
Open Scope N_scope.
Local Abbreviation commit:= (Yh guestFn_modify_state_commit).
Local Abbreviation jset:= (Yh guestFn_jset).
Local Definition account_row:=Build_record_table 16 20 24 32.
Local Lemma transaction_field_fits spec:List.In spec tx_rows ->record_offset spec+8<=72.
Proof.
cbn[tx_rows List.In];intros[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]]];vm_compute;discriminate.
Qed.
Theorem YfsT {F}(en s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first ret:let R:=fun st=>Yam st bs pl rows n bo arr tx log builder msg fence first in mapped en ->R s ->Yb1 s bs tx ->Yb6 s tx -> (forall spec,List.In spec tx_rows ->Ygq s tx spec) ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbN)) ->reached commit en jset s -> (forall z hp row key,Ya s(strlit "key")key ->reached jset s(Yh guestFn_htab_set)z ->Yn z hp ->Yj z tx 16=Word(Yq row) ->Ybj z hp row ->Ya z(strlit "key")key ->Yav row=20 ->w2n tx+72<=w2n(Yq row) ->YOB z hp row key) ->evaluate(jset,s)=(Some(panSem.Return ret),t) ->R t/\Yb1 t bs tx/\Yb6 t tx/\ (forall spec,List.In spec tx_rows ->Ygq t tx spec) /\ forall a,YA msg 176 a ->memory t a=memory s a.
Proof.
intros R Map Tables Reads Floor Links Before After Log Cap Visit Supported Run.
pose proof Tables as(hp&old&fresh&warm&Ptr&Al&Limit&BsTx&TxFence&Fence&Msg&First&Block&Ts&_).
destruct(Yzb en s tx(proj1 Map)Visit Ts)as(tab&key&value&_&Field&T&K&V).
destruct(YEt jset s s t hp log tab key value ret(path_mapped _ _ _ _ Map Visit)Ptr Limit ltac:(pose proof(w2n_lt hp);lia)Log Cap T K V(reached_root _ _)Run)as(z&last&rv&stop&count&At&Eval&End&_&Tab&Key&Value&Align&Span&_&Names&Domain&Byte&Write).
assert(Stop:Yn z stop)by(unfold Yn;rewrite Names,!FLOOKUP_UPDATE;reflexivity).
assert(Layout:R z/\Yb1 z bs tx).
{ apply(YfsS s z bs pl rows n bo arr tx log builder msg fence first hp stop Tables Reads Ptr Stop Align Span Before After);try assumption.
- rewrite Names,!FLOOKUP_UPDATE;reflexivity.
- rewrite Names,!FLOOKUP_UPDATE;reflexivity.
- intros addr Low Away;exact(Write addr(or_introl Low)Away). }
assert(Own:YS bs pl rows n bo arr tx log builder fence first log YP).
{ left;left;unfold Ybz;right;right;right;left;right;split;reflexivity. }
destruct(YVw s z bs pl rows n bo arr tx log builder msg fence first hp stop log YP Tables Ptr Stop(proj1 Span)Own After Domain Byte(fun addr Low Away=>Write addr(or_introl Low)ltac:(lia)))as(Cells&RowFrame).
assert(Slot:Yj z tx 16=Word tab)by(rewrite Cells by(lia);exact Field).
assert(Member:List.In account_row tx_rows)by(right;left;reflexivity).
destruct(YzN z bs pl rows n bo arr tx log builder msg fence first account_row tab(proj1 Layout)Member Slot)as(h&row&Hp&Hi&Address&RowBinding&Ready&Apart).
unfold Yn in Stop,Hp;rewrite Stop in Hp;injection Hp as<-;subst tab.
assert(Size:Yav row=20)by(exact(proj1(proj2 RowBinding))).
assert(Lower:w2n tx+72<=w2n(Yq row))by(exact(Floor account_row _ Member Field)).
pose proof(Supported z stop row key K At Stop Slot Ready Key Size Lower)as Query.
pose proof(path_mapped _ _ _ _(path_mapped _ _ _ _ Map Visit)At)as MapZ.
assert(Row:YaR z stop row).
{ destruct(RowFrame account_row Member(Links account_row Member))as(h&current&H&Current&Linked).
change(Yj z tx 16=Word(Yq current))in Current.
rewrite Slot in Current;injection Current as Address.
assert(Eq:current=row)by(exact(Ya8 z h stop current row(proj1 Linked)Ready(eq_sym Address))).
subst current;exact(conj Ready(proj2 Linked)). }
assert(Keep:forall base off q,(base=bs/\off=72 \/base=tx/\off=8) ->Yao z base off(Yq q) ->YaR z stop q ->Yau(YS bs pl rows n bo arr tx log builder fence first)q ->Yau(YV q)row).
{ intros base off q Which ReadSlot ReadRow _.
exact(YfsD z bs pl rows n bo arr tx log builder msg fence first stop account_row row(proj1 Layout)Stop Member ltac:(discriminate)Slot Ready base off q Which ReadSlot ReadRow). }
destruct(YfsB z last bs pl rows n bo arr tx log builder msg fence first transaction_fields account_row row stop key value rv(proj1 Layout)Member Slot Row Stop Align Hi Query(proj2 Layout)Keep MapZ Tab Key Value Eval)as(TablesLast&ReadsLast).
destruct(YfsO z last bs pl rows n bo arr tx log builder msg fence first stop account_row row key value rv(proj1 Layout)Member Slot Row Stop Align Hi Query MapZ Tab Key Value Eval)as(_&CellsLast&LinkedLast&Message).
split;[exact(Ycr last t bs pl rows n bo arr tx log builder msg fence first End TablesLast)|].
split;[exact(YdY last t bs tx End ReadsLast)|split;[|split]].
- apply(Yh7 s t tx Floor);intros spec MemberSpec.
change(Yj(Yl t)tx(record_offset spec)=Yj s tx(record_offset spec)).
rewrite End;change(Yj last tx(record_offset spec)=Yj s tx(record_offset spec)).
now rewrite CellsLast,Cells by(exact(transaction_field_fits spec MemberSpec)).
- intros spec MemberSpec.
exact(YCm last t tx spec(f_equal(@Yx F)End) (f_equal(@memaddrs 64 F)End)(f_equal(@be 64 F)End) (LinkedLast spec MemberSpec(or_intror(RowFrame spec MemberSpec(Links spec MemberSpec))))).
- intros a Cell.
assert(OwnMsg:YS bs pl rows n bo arr tx log builder fence first fence(w2n first-w2n fence))by(right;split;reflexivity).
assert(Within:YA fence(w2n first-w2n fence)a)by(unfold YA in*;lia).
change(memory(Yl t)a=memory s a);rewrite End.
change(memory last a=memory s a);rewrite(Message _ _ _ OwnMsg Within).
unfold YA in Cell;apply Write;[left;lia|lia].
Qed.
End QbMQ.
Module QbMR.
Import Base.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaC QZ QT QU Qaa QaP QrK QQ Qha Qbh Qeq Qcv Qmk Qgg QoL QaL QbML Qar Qau QaT Qae Qa7 Qa0 QcI.
Open Scope N_scope.
Theorem YfsU {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first spec hp selected ret:let R:=fun st=>Yam st bs pl rows n bo arr tx log builder msg fence first in let owns:=YS bs pl rows n bo arr tx log builder fence first in R s ->Yb1 s bs tx ->List.In spec tx_rows ->record_offset spec<>8 ->Yj s tx(record_offset spec)=Word(Yq selected) ->YaR s hp selected ->Yn s hp ->mapped s ->Ya s(strlit "t")(Yq selected) ->evaluate(Yh guestFn_htab_del,s)=(Some(panSem.Return ret),t) ->R t/\Yb1 t bs tx.
Proof.
intros R owns Tables Reads Member Different Field Row Ptr Map Tab Run.
pose proof(proj1 Map)as Code.
assert(Contents:ret=ValWord(n2w 1) ->forall frontier row,Yn s frontier ->YaU s tx spec row ->Ybj s frontier row ->YYM t frontier(Yq row)(Yav row)(table_stride row)(table_arrays_at row)).
{ intros _ frontier row Heap Bind Ready.
unfold Yn in Ptr,Heap;rewrite Ptr in Heap;injection Heap as<-.
destruct Bind as((_&Cell) &_&_).
assert(Eq:row=selected)by(apply(Ya8 s hp hp row selected Ready(proj1 Row));congruence).
subst row;exact(proj1(Yd46 s t hp selected ret(proj1 Row)(proj2 Row)Code Tab Run)). }
destruct(Yd37 s t bs pl rows n bo arr tx log builder msg fence first transaction_fields spec(Yq selected)ret Tables Member Field Map Tab Run Contents)as(TablesT&Keep&High).
split;[exact TablesT|].
pose proof Tables as(h&past&fresh&warm&Heap&_&_&BsTx&TxFence&Fence&Msg&First&_).
unfold Yn in Ptr,Heap;rewrite Ptr in Heap;injection Heap as<-.
pose proof(evaluate_invariants _ _ _ _ Run)as(Domain&_&Byte&_).
assert(PtrT:Yn t hp)by(unfold Yn;rewrite(delete_global_read s t(strlit "heap_ptr")ret ltac:(cbn;auto)Code Run);exact Ptr).
refine(YdZe s t bs pl rows n bo arr tx log builder msg fence first hp hp Tables Reads Ptr PtrT(N.le_refl _)Domain Byte _ _ _).
- unfold Yj;apply(Keep tx 72);[unfold owns;left;right;auto|].
unfold YA;rewrite Yo by(pose proof(w2n_lt hp);lia);lia.
- unfold Yj;apply(Keep bs 80);[unfold owns;left;left;left;auto|].
unfold YA;rewrite Yo by(pose proof(w2n_lt hp);lia);lia.
- intros base off q Which Slot Live _ b len cell Seg Cell.
pose proof(YfsD s bs pl rows n bo arr tx log builder msg fence first hp spec selected Tables Ptr Member Different Field(proj1 Row)base off q Which Slot Live)as ApartRows.
apply(Ywu s t selected hp ret(proj1 Row)Code Tab Run).
intros(addr&size&Target&CellIn).
pose proof(ApartRows b len addr size Seg Target)as Disjoint.
unfold YU in Disjoint;unfold YA in*;lia.
Qed.
End QbMR.
Module QbMS.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QZ QT QU Qaa QrK QQ Qha Qbh Qcv Qgg Qmk QoL QaL Qb3U Qar Qau QaT Qae QkR Qa0 Qfj QcI.
Open Scope N_scope.
Local Lemma transaction_field_fits spec:List.In spec tx_rows ->record_offset spec+8<=72.
Proof.
cbn[tx_rows List.In];intros[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]]];vm_compute;discriminate.
Qed.
Theorem YfsV {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp spec r ret:let R:=fun st=>Yam st bs pl rows n bo arr tx log builder msg fence first in R s ->List.In spec tx_rows ->Yj s tx(record_offset spec)=Word(Yq r) ->YaR s hp r ->Yn s hp ->mapped s ->Ya s(strlit "t")(Yq r) ->evaluate(Yh guestFn_htab_del,s)=(Some(panSem.Return ret),t) ->R t/\(forall off,off+8<=72 ->Yj t tx off=Yj s tx off) /\ (forall peer,List.In peer tx_rows -> (peer=spec \/Ygq s tx peer) ->Ygq t tx peer).
Proof.
intros R Layout Member Slot Linked Ptr Map T Run.
pose proof(proj1 Map)as Code.
destruct(Yd46 s t hp r ret(proj1 Linked)(proj2 Linked)Code T Run)as(Deleted&Links).
assert(Contents:ret=ValWord(n2w 1) ->forall frontier row,Yn s frontier ->YaU s tx spec row ->Ybj s frontier row ->YYM t frontier(Yq row)(Yav row)(table_stride row)(table_arrays_at row)).
{ intros _ frontier row Heap Bind Ready.
unfold Yn in Ptr,Heap;rewrite Ptr in Heap;injection Heap as<-.
destruct Bind as((_&Cell) &_&_).
assert(Eq:row=r)by(apply(Ya8 s hp hp row r Ready(proj1 Linked));congruence).
now subst row. }
destruct(Yd37 s t bs pl rows n bo arr tx log builder msg fence first transaction_fields spec(Yq r)ret Layout Member Slot Map T Run Contents)as(Tables&Keep&High).
pose proof Layout as(cap&old&fresh&warm&Heap&_&_&BsTx&TxFence&Fence&Msg&First&_).
unfold Yn in Ptr,Heap;rewrite Ptr in Heap;injection Heap as<-.
assert(Stop:Yn t hp)by(unfold Yn;rewrite(delete_global_read s t(strlit "heap_ptr")ret ltac:(cbn;auto)Code Run);exact Ptr).
assert(RecordCell:forall off,off+8<=72 ->Yj t tx off=Yj s tx off).
{ intros off Fit;unfold Yj;apply(Keep tx 72).
- left;right;split;reflexivity.
- unfold YA;rewrite Yo by(pose proof(w2n_lt hp);lia);lia. }
split;[exact Tables|split;[exact RecordCell|]].
intros peer InPeer Own.
pose proof(transaction_field_fits peer InPeer)as Offset.
destruct(classic(peer=spec))as[->|Different].
- exists hp,r;split;[exact Stop|split;[now rewrite RecordCell|]].
destruct(proj1 Linked)as(Base&Width&Wide&_);exact(conj(conj Base(conj Width(conj Wide Deleted)))Links).
- destruct Own as[Impossible|(cap&other&Heap&Other&Row)];[contradiction|].
unfold Yn in Ptr,Heap;rewrite Ptr in Heap;injection Heap as<-.
exists hp,other;split;[exact Stop|split;[now rewrite RecordCell|]].
destruct(evaluate_invariants _ _ _ _ Run)as(Domain&_&Byte&_).
apply(YeM s t hp other Row Domain Byte).
assert(Apart:Yau(YV other)r).
{ exact(YemF s bs pl rows n bo arr tx log builder msg fence first hp spec peer r other Layout Ptr Member InPeer(not_eq_sym Different)Slot(proj1 Linked)Other(proj1 Row)). }
intros b len a Seg Cell;apply(Ywu s t r hp ret(proj1 Linked)Code T Run).
intros(addr&size&Target&CellIn).
pose proof(Apart b len addr size Seg Target)as Disjoint.
unfold YU in Disjoint;unfold YA in*;lia.
Qed.
End QbMS.
Module QbMT.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QaC QZ QT QT4 QaE Qiq QQ QQJ Qac QbC QE4 Qeq Qab Qaj Qcv QJ QbMR Qb0T Q1c QaL QbMS QUZ Qau QaT Qae QdS QkR Qa0 QcI.
Open Scope N_scope.
Local Abbreviation clear_storage:= (Yh guestFn_destroy_storage).
Local Abbreviation journal_del:= (Yh guestFn_jdel).
Local Definition storage_outer_row:=Build_record_table 32 20 24 8.
Local Lemma transaction_field_fits spec:List.In spec tx_rows ->record_offset spec+8<=72.
Proof.
cbn[tx_rows List.In];intros[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]]];vm_compute;discriminate.
Qed.
Theorem YfsW {F}(en s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first ret:let R:=fun st=>Yam st bs pl rows n bo arr tx log builder msg fence first in mapped en ->R s ->Yb1 s bs tx ->Yb6 s tx -> (forall spec,List.In spec tx_rows ->Ygq s tx spec) ->FLOOKUP(globals en)(strlit "ts")=Some(ValWord tx) ->Yj s tx 32=Yj en tx 32 ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbN)) ->reached clear_storage en journal_del s ->evaluate(journal_del,s)=(Some(panSem.Return ret),t) ->R t/\Yb1 t bs tx/\Yb6 t tx/\ (forall spec,List.In spec tx_rows ->Ygq t tx spec).
Proof.
intros R Map Layout Indexes Floor Links Ts Outer Before After Log Cap Visit Run.
set(P:=fun st=>R st/\Yb1 st bs tx/\Yb6 st tx/\ (forall spec,List.In spec tx_rows ->Ygq st tx spec)).
assert(Same:forall u v,Yx v=Yx u ->memaddrs v=memaddrs u ->be v=be u ->P u ->P v).
{ intros u v Data Dom Byte(Tables&Reads&Ordered&Link);split.
- exact(Yzr u v bs pl rows n bo arr tx log builder msg fence first Data Dom Byte Tables).
- split.
+exact(YFt u v bs tx Reads(f_equal snd Data)Dom Byte(f_equal fst Data)).
+split.
*apply(Yh7 u v tx Ordered);intros spec _.
exact(f_equal(fun m=>m(tx+n2w(record_offset spec))%w)(f_equal fst Data)).
*intros spec Member;exact(YCm u v tx spec Data Dom Byte(Link spec Member)). }
destruct(YZf en s tx(proj1 Map)Visit Ts)as(tab&key&_&Field&Table&Operand).
destruct(YeaU clear_storage en s t bs pl rows n bo arr tx log builder msg fence first tab key ret Map Layout Before After Log Cap Table Operand Visit Run)as[Early|(z&last&value&Seen&Eval&Exit&Tables&T&K&Fields&Keep&hp&stop&Ptr&Stop&Align&Span&Bs&Tx&Domain&Byte&Writes)].
- destruct(evaluate_invariants _ _ _ _ Run)as(Domain&_&Byte&_).
exact(Same s t Early Domain Byte(conj Layout(conj Indexes(conj Floor Links)))).
- assert(Frame:Yyc s z hp log).
{ intros a Low Away;exact(Writes a(or_introl Low)Away). }
destruct(YfsS s z bs pl rows n bo arr tx log builder msg fence first hp stop Layout Indexes Ptr Stop Align Span Before After Bs Tx Domain Byte Frame)as(_&ReadsZ).
assert(Own:YS bs pl rows n bo arr tx log builder fence first log YP).
{ left;left;unfold Ybz;right;right;right;left;right;split;reflexivity. }
destruct(YVw s z bs pl rows n bo arr tx log builder msg fence first hp stop log YP Layout Ptr Stop(proj1 Span)Own After Domain Byte(fun a Low Outside=>Frame a Low ltac:(lia)))as(Old&RowFrame).
assert(Ordered:Yb6 z tx).
{ apply(Yh7 s z tx Floor);intros spec Member;exact(Old _(transaction_field_fits spec Member)). }
assert(Slot:Yj z tx 32=Word tab)by(rewrite Fields by lia;now rewrite Outer,Field).
assert(Member:List.In storage_outer_row tx_rows)by(right;right;right;left;reflexivity).
destruct(YzN z bs pl rows n bo arr tx log builder msg fence first storage_outer_row tab Tables Member Slot)as(h&row&Hp&Hi&Address&_&Ready&Apart).
unfold Yn in Stop,Hp;rewrite Stop in Hp;injection Hp as<-;subst tab.
assert(Selected:YaR z stop row).
{ destruct(RowFrame storage_outer_row Member(Links storage_outer_row Member))as(h&current&H&Current&Linked).
change(Yj z tx 32=Word(Yq current))in Current.
rewrite Slot in Current;injection Current as Address.
assert(Eq:current=row)by(exact(Ya8 z h stop current row(proj1 Linked)Ready(eq_sym Address))).
subst current;exact(conj Ready(proj2 Linked)). }
pose proof(path_mapped _ _ _ _ Map Seen)as M.
destruct(YfsU z last bs pl rows n bo arr tx log builder msg fence first storage_outer_row stop row value Tables ReadsZ Member ltac:(discriminate)Slot Selected Stop M T Eval)as(TablesLast&ReadsLast).
destruct(YfsV z last bs pl rows n bo arr tx log builder msg fence first stop storage_outer_row row value Tables Member Slot Selected Stop M T Eval)as(_&CellsLast&LinkedLast).
apply(Same last t(f_equal(@Yx F)Exit)(f_equal(@memaddrs 64 F)Exit)(f_equal(@be 64 F)Exit)).
split;[exact TablesLast|split;[exact ReadsLast|split]].
+apply(Yh7 z last tx Ordered);intros spec MemberSpec;exact(CellsLast _(transaction_field_fits spec MemberSpec)).
+intros spec MemberSpec;exact(LinkedLast spec MemberSpec(or_intror(RowFrame spec MemberSpec(Links spec MemberSpec)))).
Qed.
End QbMT.
Module QbMU.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qbf QaD Qcz QjN QT Qbp QaN Qab Qaj Qaf QJ QN Qdk Qaz.
Open Scope N_scope.
Local Abbreviation clear_storage:= (Yh guestFn_destroy_storage).
Local Abbreviation journal_del:= (Yh guestFn_jdel).
Definition Y8J:list(exp 64):=[Var Local(strlit "outer");Var Local(strlit "addr")].
Definition YJq:=Call(Some(None,None))(strlit "jdel")Y8J.
Local Definition YfsX:prog 64:=panLang.Return(Const(n2w 0)).
Local Definition YfsY:=Seq YJq YfsX.
Local Definition after_lookup:=match clear_storage with Dec _ _ _(DecCall _ _ _ _ body)=>body|_=>Skip end.
Local Definition YfsZ:=match after_lookup with Seq p _=>p|_=>Skip end.
Local Definition on_hit:=match after_lookup with Seq _ q=>q|_=>Skip end.
Local Definition lookup_mark(p:prog 64):=match p with Seq(If _(panLang.Return _)Skip)(Dec _ _ _ _)=>true|_=>false end.
Local Definition Yfsa(p:prog 64):=match p with Seq(Call _ f _)(panLang.Return _) =>bool_decide(f=strlit "jdel")|_=>false end.
Local Example clear_prefix_checked:prefix_target lookup_mark[]clear_storage=Some after_lookup/\ prefix_target Yfsa[]on_hit=Some YfsY/\ arithmetic_read_only(arithmetic_reader 10)(before_mark lookup_mark clear_storage)=true/\ arithmetic_read_only(arithmetic_reader 10)YfsZ=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Example after_lookup_shape:after_lookup=Seq YfsZ on_hit.
Proof. reflexivity. Qed.
Local Example journal_delete_decl:FLOOKUP Yi(strlit "jdel")=Some( [(strlit "t",One);(strlit "key",One)],(journal_del,One)).
Proof. vm_compute;reflexivity. Qed.
Local Opaque evaluate Yi.
Theorem Yfsb {F}(s t:state 64 F)ret:code s=Yi ->evaluate(clear_storage,s)=(Some(panSem.Return ret),t) ->Yx t=Yx s \/exists caller en last value,reached clear_storage s YJq caller/\ reached clear_storage s journal_del en/\Yl en=Yl caller/\ evaluate(journal_del,en)=(Some(panSem.Return value),last) /\Yl t=Yl last.
Proof.
intros Code Run.
destruct clear_prefix_checked as(Lookup&Delete&Pure&Guard).
destruct(Yg9 _ _ _ _ Lookup _ _ _ _ _(reached_root _ _)Run)as(u&result&Path&At&_&Suffix).
destruct(Ykm _ _ _ _ _ Path _ _ Suffix)as(v&Full&Frame).
rewrite Run in Full;injection Full as<-.
rewrite after_lookup_shape in At,Suffix.
rewrite evaluate_eqn in Suffix;cbn[evaluate_body]in Suffix;rewrite fix_clock_evaluate in Suffix.
destruct(evaluate(YfsZ,u))as[[out|]z]eqn:Gate.
- left;assert(Out:out=panSem.Return ret)by(congruence);assert(EndState:z=result)by(congruence).
subst out z.
destruct(YfM _ _ _ _ _ Path)as(mid&Prefix&Entry).
pose proof(YdA _(@Yb2 F 10)_ Pure s mid None Code Prefix)as Begin.
pose proof(YdA _(@Yb2 F 10)_ Guard u result(Some(panSem.Return ret)) (YJ _ _ Code _ _ At)Gate)as End.
change(Yx(Yl t)=Yx s).
rewrite Frame;change(Yx result=Yx s).
now rewrite End,<-Entry,Begin.
- pose proof(reached_child _ _ _ _ _ _ At(seq_right_run _ _ _ _ Gate))as Hit.
destruct(Yg9 _ _ _ _ Delete _ _ _ _ _ Hit Suffix)as(caller&stop&Cut&Tail&_&Exec).
destruct(Ykm _ _ _ _ _ Cut _ _ Exec)as(w&Whole&Same).
rewrite Suffix in Whole;injection Whole as<-.
destruct(YaE YJq YfsX caller stop ret eq_refl Exec)as(after&Call&Return).
unfold YfsX in Return;rewrite evaluate_eqn in Return;cbn[evaluate_body eval]in Return.
injection Return as<- <-.
pose proof(reached_child _ _ _ _ _ _ Tail(seq_left_run _ _ _))as Seen.
destruct(YbM _ _ _ _ _ Call Logic.I)as(vs&body&ls&rt&value&last&Args&Look&Body&_& ->).
assert(Entered:entry_call caller(strlit "jdel")Y8J body ls rt).
{ exists vs;split;[exact Args|split;[exact Look|eapply Ykw;exact Call]]. }
pose proof(YJ _ _ Code _ _ Seen)as C.
unfold lookup_code in Look;rewrite C,journal_delete_decl in Look.
destruct(_&&_)%bool in Look;[injection Look as<- _ _|discriminate Look].
right;exists caller,(set_locals ls(dec_clock caller)),last,value.
split;[exact Seen|split;[|split;[reflexivity|split;[exact Body|]]]].
+exact(reached_child _ _ _ _ _ _ Seen(called_run _ _ _ _ _ _ _ Entered)).
+now rewrite Frame,Same.
Qed.
End QbMU.
Module QbMV.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QZ QT QbMT QbMI QbMJ QbMP QaE QQ Qa9 QE4 Qeq Qab Qaj QaL Qar Qay QbMU Qbx QaT QdS QkR Qa0 QEJ.
Open Scope N_scope.
Local Abbreviation clear_storage:= (Yh guestFn_destroy_storage).
Local Abbreviation journal_del:= (Yh guestFn_jdel).
Theorem Y6g {F}(en t:state 64 F)bs pl rows n bo arr tx log builder msg fence first ret:let R:=fun st=>Yam st bs pl rows n bo arr tx log builder msg fence first in mapped en ->R en ->Yb1 en bs tx ->Yb6 en tx -> (forall spec,List.In spec tx_rows ->Ygq en tx spec) ->Yal bs tx ->FLOOKUP(globals en)sk_key=Some(ValWord(YD bs)) ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w YbN)) ->evaluate(clear_storage,en)=(Some(panSem.Return ret),t) ->R t/\Yb1 t bs tx/\Yb6 t tx/\ (forall spec,List.In spec tx_rows ->Ygq t tx spec) /\ (forall a,scratchStart<=w2n a ->memory t a=memory en a) /\ (forall a,YA msg 176 a ->memory t a=memory en a).
Proof.
intros R Map Ready Reads Floor Links Order Key Before After Log Cap Run.
set(P:=fun st=>R st/\Yb1 st bs tx/\Yb6 st tx/\ (forall spec,List.In spec tx_rows ->Ygq st tx spec)).
assert(Same:forall u v,Yx v=Yx u ->memaddrs v=memaddrs u ->be v=be u ->P u ->P v).
{ intros u v Data Dom Byte(Tables&Indexes&Ordered&Linked);split.
- exact(Yzr u v bs pl rows n bo arr tx log builder msg fence first Data Dom Byte Tables).
- split.
+exact(YFt u v bs tx Indexes(f_equal snd Data)Dom Byte(f_equal fst Data)).
+split.
*apply(Yh7 u v tx Ordered);intros spec _.
exact(f_equal(fun m=>m(tx+n2w(record_offset spec))%w)(f_equal fst Data)).
*intros spec Member;exact(YCm u v tx spec Data Dom Byte(Linked spec Member)). }
destruct(Yfsb en t ret(proj1 Map)Run)as[Early|(caller&z&last&value&At&Seen&Entry&Eval&Exit)].
- destruct(evaluate_invariants _ _ _ _ Run)as(Domain&_&Byte&_).
destruct(Same en t Early Domain Byte(conj Ready(conj Reads(conj Floor Links))))as(Live&Indexes&Ordered&Linked).
exact(conj Live(conj Indexes(conj Ordered(conj Linked(conj(fun a _=>f_equal(fun d=>fst d a)Early)(fun a _=>f_equal(fun d=>fst d a)Early)))))).
- destruct(YVj en caller(YJq)(strlit "jdel")Y8J bs pl rows n bo arr tx log builder msg fence first Map Ready Reads Floor Order Key Links At ltac:(split;reflexivity)ltac:(vm_compute;reflexivity))as(Tables&Indexes&Ordered&Linked&Whole&Scratch&Message).
destruct(Same caller z(f_equal(@Yx F)Entry)(f_equal(@memaddrs 64 F)Entry) (f_equal(@be 64 F)Entry)(conj Tables(conj Indexes(conj Ordered Linked))))as(TablesZ&IndexesZ&OrderedZ&LinkedZ).
assert(Outer:Yj z tx 32=Yj en tx 32).
{ change(Yj(Yl z)tx 32=Yj en tx 32);rewrite Entry;exact(Whole 32 ltac:(lia)). }
pose proof Ready as(hp&old&fresh&warm&Ptr&Align&Hi&BsTx&TxFence&Fence&Msg&First&Bs&Ts&_).
pose proof(Ynz en z clear_storage journal_del(or_intror(or_introl eq_refl))(proj1 Map)Seen)as Binding.
assert(J:FLOOKUP(globals z)(strlit "journal")=Some(ValWord log))by(rewrite Binding;[exact Log|cbn[transfer_table_bindings List.map List.In];tauto]).
assert(C:FLOOKUP(globals z)(strlit "journal_cap")=Some(ValWord(n2w YbN)))by(rewrite Binding;[exact Cap|cbn[transfer_table_bindings List.map List.In];tauto]).
destruct(Same last t(f_equal(@Yx F)Exit)(f_equal(@memaddrs 64 F)Exit)(f_equal(@be 64 F)Exit) (YfsW en z last bs pl rows n bo arr tx log builder msg fence first value Map TablesZ IndexesZ OrderedZ LinkedZ Ts Outer Before After J C Seen Eval))as(Live&IndexesLast&OrderedLast&LinkedLast).
split;[exact Live|split;[exact IndexesLast|split;[exact OrderedLast|split;[exact LinkedLast|]]]].
split.
+intros a High;change(memory(Yl t)a=memory en a);rewrite Exit.
change(memory last a=memory en a).
rewrite(Yfs7 en z last bs pl rows n bo arr tx log builder msg fence first value a Map TablesZ Ts Outer Before After J C Seen Eval High).
change(memory(Yl z)a=memory en a);rewrite Entry;exact(Scratch a High).
+intros a Cell;change(memory(Yl t)a=memory en a);rewrite Exit.
change(memory last a=memory en a).
rewrite(YfsA en z last bs pl rows n bo arr tx log builder msg fence first value a Map TablesZ Ts Outer Before After J C Seen Eval Cell).
change(memory(Yl z)a=memory en a);rewrite Entry;exact(Message a Cell).
Qed.
Theorem Yfsc {F}(en t:state 64 F)bs pl rows n bo arr tx log builder msg fence first ret:let R:=fun st=>Yam st bs pl rows n bo arr tx log builder msg fence first in mapped en ->R en ->Yb1 en bs tx ->Yb6 en tx -> (forall spec,List.In spec tx_rows ->Ygq en tx spec) ->Yal bs tx ->FLOOKUP(globals en)sk_key=Some(ValWord(YD bs)) ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w YbN)) ->evaluate(clear_storage,en)=(Some(panSem.Return ret),t) ->R t/\Yb1 t bs tx/\Yb6 t tx/\ (forall spec,List.In spec tx_rows ->Ygq t tx spec) /\ (forall a,scratchStart<=w2n a ->memory t a=memory en a).
Proof.
intros R Map Ready Reads Floor Links Order Key Before After Log Cap Run.
destruct(Y6g en t bs pl rows n bo arr tx log builder msg fence first ret Map Ready Reads Floor Links Order Key Before After Log Cap Run)as(Tables&Indexes&Ordered&Linked&Scratch&Message).
exact(conj Tables(conj Indexes(conj Ordered(conj Linked Scratch)))).
Qed.
End QbMV.
Module QbMW.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qbf QZ QT QbLc QbMQ QU QaE QQ Qa9 Qac QE4 Qeq Qab Qaj Qaf QJ QeP QbMV QaL QN8 QN Qau Qay Qbx QaT Qae Qa7 QdS QkR Qa0 QEJ.
Open Scope N_scope.
Local Abbreviation commit:= (Yh guestFn_modify_state_commit).
Local Abbreviation clear_storage:= (Yh guestFn_destroy_storage).
Local Abbreviation jset:= (Yh guestFn_jset).
Local Definition commit_writer f:=bool_decide(f=strlit "jset")||bool_decide(f=strlit "destroy_storage").
Local Fixpoint indexed_commit_callee(fuel:nat)(f:funname):bool:=commit_writer f||arithmetic_reader 10 f||match fuel with|O=>false|S k=>match FLOOKUP Yi f with|Some(_,(p,_))=>checked_frame_control(fun _=>false)(indexed_commit_callee k)p|None=>false end end.
Local Example commit_control:checked_frame_control(fun _=>false)(indexed_commit_callee 4)commit=true.
Proof. vm_compute;reflexivity. Qed.
Local Example commit_writer_decls:FLOOKUP Yi(strlit "jset")=Some( [(strlit "t",One);(strlit "key",One);(strlit "value",One)],(jset,One)) /\ FLOOKUP Yi(strlit "destroy_storage")=Some([(strlit "addr",One)],(clear_storage,One)).
Proof. vm_compute;split;reflexivity. Qed.
Local Opaque evaluate Yi arithmetic_reader.
Import Qar.
Theorem Y18 {F}(en t:state 64 F)ret(P:state 64 F->Prop):code en=Yi -> (forall u v,Yx v=Yx u ->memaddrs v=memaddrs u ->be v=be u ->P u ->P v) ->Yx5 commit en P commit_writer ->evaluate(commit,en)=(Some(panSem.Return ret),t) ->P en ->P t.
Proof.
intros Code Same Writers Run Seed.
assert(Callees:forall fuel,Yx5 commit en P(indexed_commit_callee fuel)).
{ induction fuel as[|fuel IH];intros f vs body ls rt Check Lookup u v value Visit Eval Inv;cbn[indexed_commit_callee]in Check;repeat rewrite orb_true_iff in Check;destruct Check as[[Write|Pure]|Nested].
all:try solve[exact(Writers f vs body ls rt Write Lookup u v value Visit Eval Inv)].
all:try solve[pose proof(YJ _ _ Code _ _ Visit)as C;destruct(evaluate_invariants _ _ _ _ Eval)as(D&_&B&_);exact(Same(Yl u)(Yl v) (@Yb2 F 10 f Pure vs body ls rt Lookup u v _ C Eval)D B Inv)].
- discriminate Nested.
- unfold lookup_code in Lookup;destruct(FLOOKUP Yi f)as[[ps[p sh]]|]eqn:Decl;[|discriminate Lookup].
lazymatch type of Lookup with context[if ?guard then _ else _]=>destruct guard in Lookup end; [injection Lookup as<- _ _|discriminate Lookup].
exact(YNe commit en P Code(fun _=>false)(indexed_commit_callee fuel)IH ltac:(intros p' Impossible;discriminate Impossible)p Nested u v _ Visit Eval Logic.I Inv). }
apply(Same(Yl t)t eq_refl eq_refl eq_refl).
exact(YNe commit en P Code(fun _=>false)(indexed_commit_callee 4) (Callees 4%nat)ltac:(intros p Impossible;discriminate Impossible)commit commit_control en t _(reached_root _ _)Run Logic.I(Same en(Yl en)eq_refl eq_refl eq_refl Seed)).
Qed.
Theorem Yfsd {F}(en t:state 64 F)bs pl rows n bo arr tx log builder msg fence first ret:let R:=fun st=>Yam st bs pl rows n bo arr tx log builder msg fence first in mapped en ->R en ->Yb1 en bs tx ->Yb6 en tx -> (forall spec,List.In spec tx_rows ->Ygq en tx spec) ->Yal bs tx ->FLOOKUP(globals en)sk_key=Some(ValWord(YD bs)) ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w YbN)) -> (forall before z hp row key,reached commit en jset before ->Ya before(strlit "key")key ->reached jset before(Yh guestFn_htab_set)z ->Yn z hp ->Yj z tx 16=Word(Yq row) ->Ybj z hp row ->Ya z(strlit "key")key ->Yav row=20 ->w2n tx+72<=w2n(Yq row) ->YOB z hp row key) ->evaluate(commit,en)=(Some(panSem.Return ret),t) ->R t/\Yb1 t bs tx/\Yb6 t tx/\ (forall spec,List.In spec tx_rows ->Ygq t tx spec) /\ (forall a,scratchStart<=w2n a ->memory t a=memory en a) /\ (forall a,YA msg 176 a ->memory t a=memory en a).
Proof.
intros R Map Ready Reads Floor Links Order Key Before After Log Cap Supported Run.
pose proof(proj1 Map)as Code.
set(P:=fun st=>R st/\Yb1 st bs tx/\Yb6 st tx/\ (forall spec,List.In spec tx_rows ->Ygq st tx spec) /\ (forall a,scratchStart<=w2n a ->memory st a=memory en a) /\ (forall a,YA msg 176 a ->memory st a=memory en a)).
assert(Same:forall u v,Yx v=Yx u ->memaddrs v=memaddrs u ->be v=be u ->P u ->P v).
{ intros u v Data Dom Byte(Tables&Indexes&Ordered&Linked&Scratch&Message);split.
- exact(Yzr u v bs pl rows n bo arr tx log builder msg fence first Data Dom Byte Tables).
- split.
+exact(YFt u v bs tx Indexes(f_equal snd Data)Dom Byte(f_equal fst Data)).
+split.
*apply(Yh7 u v tx Ordered);intros spec _.
exact(f_equal(fun m=>m(tx+n2w(record_offset spec))%w)(f_equal fst Data)).
*split.
{ intros spec Member;exact(YCm u v tx spec Data Dom Byte(Linked spec Member)). }
split.
{ intros a High;rewrite(f_equal fst Data:memory v=memory u);exact(Scratch a High). }
intros a Cell;rewrite(f_equal fst Data:memory v=memory u);exact(Message a Cell). }
assert(Writers:Yx5 commit en P commit_writer).
{ intros f vs body ls rt Check Lookup u v value Visit Eval Inv.
destruct(Same(Yl u)u eq_refl eq_refl eq_refl Inv)as(Tables&Indexes&Ordered&Linked&Scratch&Message).
pose proof(Ynz en u commit body(or_introl eq_refl)Code Visit)as Bind.
assert(J:FLOOKUP(globals u)(strlit "journal")=Some(ValWord log))by(rewrite Bind;[exact Log|cbn[transfer_table_bindings List.map List.In];tauto]).
assert(C:FLOOKUP(globals u)(strlit "journal_cap")=Some(ValWord(n2w YbN)))by(rewrite Bind;[exact Cap|cbn[transfer_table_bindings List.map List.In];tauto]).
unfold commit_writer in Check;apply orb_true_iff in Check as[Write|Destroy].
- apply bool_decide_spec in Write;subst f;unfold lookup_code in Lookup;rewrite(proj1 commit_writer_decls)in Lookup.
destruct(_&&_)%bool in Lookup;[injection Lookup as<- _ _|discriminate Lookup].
destruct(YfsT en u v bs pl rows n bo arr tx log builder msg fence first value Map Tables Indexes Ordered Linked Before After J C Visit(fun z hp row key=>Supported u z hp row key Visit)Eval)as(New&NewIndexes&NewOrder&NewLinks&KeepMessage).
apply(Same v(Yl v)eq_refl eq_refl eq_refl).
split;[exact New|split;[exact NewIndexes|split;[exact NewOrder|split;[exact NewLinks|]]]].
split.
{ intros a High.
rewrite(Yfq7 en u v bs pl rows n bo arr tx log builder msg fence first value a Map Tables Before After J C Visit Eval High);exact(Scratch a High). }
intros a Cell;rewrite(KeepMessage a Cell);exact(Message a Cell).
- apply bool_decide_spec in Destroy;subst f;unfold lookup_code in Lookup;rewrite(proj2 commit_writer_decls)in Lookup.
destruct(_&&_)%bool in Lookup;[injection Lookup as<- _ _|discriminate Lookup].
assert(K:FLOOKUP(globals u)sk_key=Some(ValWord(YD bs)))by(rewrite Bind;[exact Key|cbn[sk_key transfer_table_bindings List.map List.In];tauto]).
destruct(Y6g u v bs pl rows n bo arr tx log builder msg fence first value(path_mapped _ _ _ _ Map Visit)Tables Indexes Ordered Linked Order K Before After J C Eval)as(New&NewIndexes&NewOrder&NewLinks&Keep&KeepMessage).
apply(Same v(Yl v)eq_refl eq_refl eq_refl).
split;[exact New|split;[exact NewIndexes|split;[exact NewOrder|split;[exact NewLinks|]]]].
split.
{ intros a High;rewrite Keep by exact High;exact(Scratch a High). }
intros a Cell;rewrite(KeepMessage a Cell);exact(Message a Cell). }
exact(Y18 en t ret P Code Same Writers Run(conj Ready(conj Reads(conj Floor(conj Links(conj(fun _ _=>eq_refl)(fun _ _=>eq_refl))))))).
Qed.
Theorem Yfse {F}(en t:state 64 F)bs pl rows n bo arr tx log builder msg fence first ret:let R:=fun st=>Yam st bs pl rows n bo arr tx log builder msg fence first in mapped en ->R en ->Yb1 en bs tx ->Yb6 en tx -> (forall spec,List.In spec tx_rows ->Ygq en tx spec) ->Yal bs tx ->FLOOKUP(globals en)sk_key=Some(ValWord(YD bs)) ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w YbN)) -> (forall before z hp row key,reached commit en jset before ->Ya before(strlit "key")key ->reached jset before(Yh guestFn_htab_set)z ->Yn z hp ->Yj z tx 16=Word(Yq row) ->Ybj z hp row ->Ya z(strlit "key")key ->Yav row=20 ->w2n tx+72<=w2n(Yq row) ->YOB z hp row key) ->evaluate(commit,en)=(Some(panSem.Return ret),t) ->R t/\Yb1 t bs tx/\Yb6 t tx/\ (forall spec,List.In spec tx_rows ->Ygq t tx spec) /\ (forall a,scratchStart<=w2n a ->memory t a=memory en a).
Proof.
intros R Map Ready Reads Floor Links Order Key Before After Log Cap Supported Run.
destruct(Yfsd en t bs pl rows n bo arr tx log builder msg fence first ret Map Ready Reads Floor Links Order Key Before After Log Cap Supported Run)as(Tables&Indexes&Ordered&Linked&Scratch&Message).
exact(conj Tables(conj Indexes(conj Ordered(conj Linked Scratch)))).
Qed.
End QbMW.
Module QD4.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import Parameters.
Import QT QHn QU QaE QQ Qa9 Qeq QbMW QaL Qau Qay Qbx QdS QkR Qa0 Qad.
Open Scope N_scope.
Definition YoB tx(key:word 64):=w2n key+27<=w2n(tx:word 64)+72 \/(w2n Yy<=w2n key/\w2n key+20<=dimword 64).
Theorem Yfsf {F}(en t:state 64 F)bs pl rows n bo arr tx log builder msg fence first ret address:let R:=fun st=>Yam st bs pl rows n bo arr tx log builder msg fence first in mapped en ->R en ->Yb1 en bs tx ->Yb6 en tx -> (forall spec,List.In spec tx_rows ->Ygq en tx spec) ->Yal bs tx ->FLOOKUP(globals en)sk_key=Some(ValWord(YD bs)) ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w YbN)) ->Ya en(strlit "addr")address ->YoB tx address ->evaluate(Yh guestFn_modify_state_commit,en)=(Some(panSem.Return ret),t) ->R t/\Yb1 t bs tx/\Yb6 t tx/\ (forall spec,List.In spec tx_rows ->Ygq t tx spec) /\ (forall a,scratchStart<=w2n a ->memory t a=memory en a).
Proof.
intros R Map Layout Indexes Floor Links Order Buffer Before After Log Cap Addr Bounds Run.
refine(Yfse en t bs pl rows n bo arr tx log builder msg fence first ret Map Layout Indexes Floor Links Order Buffer Before After Log Cap _ Run).
intros from z hp row k At Key _ _ _ _ _ Width Lower.
pose proof(Yyw en from address(proj1 Map)Addr At)as Exact.
change(FLOOKUP(locals from)(strlit "key")=Some(ValWord address))in Exact.
assert(Eq:k=address)by(unfold Ya in Key;rewrite Exact in Key;now injection Key).
subst k;left;rewrite Width.
destruct Bounds as[Low|High].
- left;left;lia.
- right;exact High.
Qed.
End QD4.
Module QbMX.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QRj Qagg QT Qvg QQ Qeq QaL Qae Qbs QdS QkR Qa0 Qad.
Open Scope N_scope.
Local Abbreviation copy_body:= (Yh guestFn_acct_copy).
Theorem Yfsg {F}(s t:state 64 F)hp ret:mapped s ->Yn s hp ->aligned 3 hp ->w2n hp<=w2n Yy ->evaluate(copy_body,s)=(Some(panSem.Return ret),t) ->table_heap_frame s t hp(Yac hp(n2w 56)).
Proof.
intros Map Ptr Al Hi Run.
destruct(YdTb s t hp ret Map Ptr Hi Run)as(_&Span&G&Keep).
set(next:=Yac hp(n2w 56))in*.
assert(Aligned:aligned 3 next).
{ apply aligned_iff in Al;apply aligned_iff.
change(w2n hp mod 8=0)in Al.
unfold next;change 56 with(8*7);rewrite YcPn by(try exact Al;change(w2n Yy)with 2952790016 in Hi;change(dimword 64)with 18446744073709551616;lia).
change((w2n hp+56)mod 8=0);lia. }
destruct(evaluate_invariants _ _ _ _ Run)as(Domain&_&Byte&_).
constructor.
- exact Ptr.
- unfold Yn;rewrite G,FLOOKUP_UPDATE;reflexivity.
- exact Aligned.
- lia.
- rewrite G,FLOOKUP_UPDATE;reflexivity.
- rewrite G,FLOOKUP_UPDATE;reflexivity.
- exact Domain.
- exact Byte.
- exact Keep.
Qed.
Theorem Yfsh {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first ret:let R:=fun st=>Yam st bs pl rows n bo arr tx log builder msg fence first in mapped s ->R s ->Yb1 s bs tx ->Yb6 s tx -> (forall spec,List.In spec tx_rows ->Ygq s tx spec) ->evaluate(copy_body,s)=(Some(panSem.Return ret),t) ->R t/\Yb1 t bs tx/\Yb6 t tx/\ (forall spec,List.In spec tx_rows ->Ygq t tx spec).
Proof.
intros R Map Layout Indexes Floor Links Run.
pose proof Layout as(hp&old&fresh&warm&Ptr&Align&Hi&_).
exact(Ysn s t bs pl rows n bo arr tx log builder msg fence first hp(Yac hp(n2w 56))Layout Indexes Floor Links(Yfsg s t hp ret Map Ptr Align Hi Run)).
Qed.
End QbMX.
Module QbMY.
Import Base Classical.
Import words.
Import finite_map.
Import list.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QT QU QKn Qav QcB QdX Qaf Qaq QJ Qc7 QN Qa9t.
Local Abbreviation move:= (Yh guestFn_move_ether).
Local Abbreviation commit:= (Yh guestFn_modify_state_commit).
Local Abbreviation Yfsi:= (strlit "modify_state_commit").
Local Definition Yfsj(p:prog 64):bool:=match p with Seq a(DecCall _ _ f _(Seq(If _ _ _) (panLang.Return _))) =>invokes_name(strlit "set_account")a&&bool_decide(f=strlit "acct_is_empty") |_=>false end.
Local Definition Yfsk key account(p:prog 64):bool:=match p with panLang.Call(Some(None,None))f[Var Local k;Var Local v] =>bool_decide(f=Yfsi) &&bool_decide(k=key) &&bool_decide(v=account) |_=>false end.
Local Definition Yfsl:=Yfsk(strlit "sender")(strlit "s").
Local Definition Yfsm:=Yfsk(strlit "recipient")(strlit "r").
Local Definition transfer_names:=Eval vm_compute in call_closure 5000[](QdX.callees move).
Local Definition transfer_callee f:=existsb(fun k=>bool_decide(k=f))transfer_names.
Local Definition other_commit p:=invokes_name Yfsi p&&negb(Yfsl p||Yfsm p).
Local Definition Yfsn mark(p:prog 64):bool:=match p with Seq a b=>mark a&&negb(mark b)|_=>false end.
Local Example commit_origins_checked:YAK Yfsj Ymm(fun f=>bool_decide(f=Yfsi)) /\ excludes_site(Yij Yfsj Ymm)(fun _=>true)move=true/\ forallb(YaG other_commit transfer_callee)(functions guestAst)=true/\ excludes_site other_commit transfer_callee move=true/\ YAK Yfsl(Yfsn Yfsl)Ymm/\ excludes_site(Yij Yfsl(Yfsn Yfsl))(fun _=>true)move=true/\ forallb(YaG(Yfsn Yfsl)transfer_callee)(functions guestAst)=true/\ scoped_slot(strlit "sender")(Yfsn Yfsl)transfer_callee move=true/\ YAK Yfsm(Yfsn Yfsm)Ymm/\ excludes_site(Yij Yfsm(Yfsn Yfsm))(fun _=>true)move=true/\ forallb(YaG(Yfsn Yfsm)transfer_callee)(functions guestAst)=true/\ scoped_slot(strlit "recipient")(Yfsn Yfsm)transfer_callee move=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Example commit_decl:FLOOKUP Yi Yfsi=Some([(strlit "addr",One);(strlit "a",One)],(commit,One)).
Proof. vm_compute;reflexivity. Qed.
Local Opaque evaluate Yi.
Local Strategy opaque[transfer_callee].
Local Lemma Yfso key account site args:Yfsk key account site=true ->YN site Yfsi args ->args=[Var Local key;Var Local account].
Proof.
intros Mark Call;unfold Yfsk in Mark.
repeat match type of Mark with|context[match ?x with _=>_ end]=>first[is_var x;destruct x;try discriminate Mark|fail 1]end;try discriminate Mark.
cbn[YN]in Call;destruct Call as[-> <-].
apply andb_true_iff in Mark as[Prefix V];apply andb_true_iff in Prefix as[_ K].
apply bool_decide_spec in K,V;subst;reflexivity.
Qed.
Local Lemma Yfsp {F}(s:state 64 F)operand account key ls rt:code s=Yi ->Ya s operand key ->QJ.entry_call s Yfsi[Var Local operand;Var Local account]commit ls rt ->Ya(set_locals ls(dec_clock s))(strlit "addr")key.
Proof.
intros Code Key(vs&Args&Lookup&Tick).
cbn[extra.OPT_MMAP eval]in Args;rewrite Key in Args.
destruct(FLOOKUP(locals s)account)as[v|]in Args;[injection Args as<-|discriminate].
unfold lookup_code in Lookup;rewrite Code,commit_decl in Lookup.
destruct(_&&_)%bool in Lookup;[|discriminate Lookup].
injection Lookup as<- _.
unfold Ya;cbn[set_locals locals list.ZIP list.MAP List.map].
first[reflexivity|rewrite FLOOKUP_FUPDATE_LIST;reflexivity].
Qed.
Local Lemma Yfsq {F}(en caller:state 64 F)mark site:YAK mark(Yfsn mark)Ymm ->excludes_site(Yij mark(Yfsn mark))(fun _=>true)move=true ->mark move=false ->code en=Yi ->reached move en site caller ->mark site=true ->exists p,reached move en p caller/\Yfsn mark p=true.
Proof.
intros(Decl&Parents)Root Off Code At Mark.
destruct(Ygd mark(Yfsn mark)Ymm Decl Parents move en caller site Code Root Off At Mark)as(p&s&Visit&Edge& [Good|(f&args&ls&rt&Bad&_)]);[|discriminate Bad].
destruct p;try discriminate Good.
cbn[Yfsn]in Good;apply andb_true_iff in Good as[Left Right].
inversion Edge;subst.
- exists(Seq site p2);split;[exact Visit|unfold Yfsn;now rewrite Left,Right].
- rewrite Mark in Right;discriminate Right.
Qed.
Theorem YL7 {F}(en seen:state 64 F)sender recipient:code en=Yi ->Ya en(strlit "sender")sender ->Ya en(strlit "recipient")recipient ->reached move en commit seen ->Ya seen(strlit "addr")sender \/Ya seen(strlit "addr")recipient.
Proof.
intros Code Sender Recipient Visit.
destruct commit_origins_checked as((Decl&Parents) &Root&Only&InRoot&SenderOrigin&SenderRoot&StableSender&ScopedSender&RecipientOrigin&RecipientRoot&StableRecipient&ScopedRecipient).
destruct(Ygd Yfsj Ymm(fun f=>bool_decide(f=Yfsi))Decl Parents move en seen commit Code Root eq_refl Visit eq_refl)as(site&caller&At&_& [Off|(f&args&ls&rt&Name&Call&Entry& ->)]);[discriminate Off|].
apply bool_decide_spec in Name;subst f.
assert(Invoke:invokes_name Yfsi site=true).
{ destruct site;cbn[YN]in Call;try contradiction;destruct Call as[->_];reflexivity. }
pose proof(YaS _ _ Only _ _ _ _ Code InRoot At)as Safe.
unfold other_commit in Safe;rewrite Invoke in Safe.
assert(C:code caller=Yi)by exact(YJ _ _ Code _ _ At).
destruct(Yfsl site)eqn:From.
- rewrite(Yfso _ _ _ _ From Call)in Entry.
left;refine(Yfsp caller(strlit "sender")(strlit "s")sender ls rt C _ Entry).
destruct(Yfsq en caller Yfsl site SenderOrigin SenderRoot eq_refl Code At From)as(p&P&Mark).
unfold Ya;rewrite(YbQi(strlit "sender")(Yfsn Yfsl)transfer_callee StableSender move ScopedSender en caller p Code P Mark);exact Sender.
- assert(To:Yfsm site=true)by(destruct(Yfsm site);[reflexivity|discriminate Safe]).
rewrite(Yfso _ _ _ _ To Call)in Entry.
right;refine(Yfsp caller(strlit "recipient")(strlit "r")recipient ls rt C _ Entry).
destruct(Yfsq en caller Yfsm site RecipientOrigin RecipientRoot eq_refl Code At To)as(p&P&Mark).
unfold Ya;rewrite(YbQi(strlit "recipient")(Yfsn Yfsm)transfer_callee StableRecipient move ScopedRecipient en caller p Code P Mark);exact Recipient.
Qed.
End QbMY.
Module Q62.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QT QD4 QU QbMX QaE QQ Qa9 QfH Qac QdH Q4M Qaq QJ QbD QN Qdm Qay Qbx Qak QEJ QbMY.
Open Scope N_scope.
Local Abbreviation move_body:= (Yh guestFn_move_ether).
Local Abbreviation copy_body:= (Yh guestFn_acct_copy).
Local Abbreviation commit:= (Yh guestFn_modify_state_commit).
Local Example transfer_writers_checked:FLOOKUP Yi(strlit "acct_copy")=Some([(strlit "a",One)],(copy_body,One)) /\ FLOOKUP Yi(strlit "modify_state_commit")=Some([(strlit "addr",One);(strlit "a",One)],(commit,One)) /\ YeV(strlit "acct_copy")=true/\YeV(strlit "modify_state_commit")=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Opaque evaluate Yi.
Theorem Yfsr {F}(en z t:state 64 F)bs pl rows n bo arr tx log builder msg fence first sender recipient ret:let R:=fun s=>Ybw s bs pl rows n bo arr tx log builder msg fence first in mapped en ->R z ->Ya en(strlit "sender")sender ->Ya en(strlit "recipient")recipient ->YoB tx sender ->YoB tx recipient ->Yal bs tx ->FLOOKUP(globals en)sk_key=Some(ValWord(YD bs)) ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w YbN)) ->reached move_body en commit z ->evaluate(commit,z)=(Some(panSem.Return ret),t) ->R t/\ forall a,Parameters.scratchStart<=w2n a ->memory t a=memory z a.
Proof.
intros R Map Live Sender Recipient SenderRange RecipientRange Order Buffer Before After Log Cap Entered Run.
pose proof(path_mapped _ _ _ _ Map Entered)as Ms.
destruct Live as(Layout&Indexes&Floor&Links).
pose proof(Ynz en z move_body commit(or_intror(or_intror eq_refl))(proj1 Map)Entered)as Bind.
assert(B:FLOOKUP(globals z)sk_key=Some(ValWord(YD bs)))by(rewrite Bind;[exact Buffer|cbn[sk_key transfer_table_bindings List.map List.In];tauto]).
assert(J:FLOOKUP(globals z)(strlit "journal")=Some(ValWord log))by(rewrite Bind;[exact Log|cbn[transfer_table_bindings List.map List.In];tauto]).
assert(C:FLOOKUP(globals z)(strlit "journal_cap")=Some(ValWord(n2w YbN)))by(rewrite Bind;[exact Cap|cbn[transfer_table_bindings List.map List.In];tauto]).
assert(Key:exists address,Ya z(strlit "addr")address/\YoB tx address).
{ destruct(YL7 en z sender recipient(proj1 Map)Sender Recipient Entered)as[From|To].
- exists sender;auto.
- exists recipient;auto. }
destruct Key as(address&Addr&Range).
destruct(Yfsf z t bs pl rows n bo arr tx log builder msg fence first ret address Ms Layout Indexes Floor Links Order B Before After J C Addr Range Run)as(New&NewIndexes&NewFloor&NewLinks&High).
exact(conj(conj New(conj NewIndexes(conj NewFloor NewLinks)))High).
Qed.
Theorem Yfss {F}(en z t:state 64 F)bs pl rows n bo arr tx log builder msg fence first sender recipient ret:let R:=fun s=>Ybw s bs pl rows n bo arr tx log builder msg fence first in mapped en ->R z ->Ya en(strlit "sender")sender ->Ya en(strlit "recipient")recipient ->YoB tx sender ->YoB tx recipient ->Yal bs tx ->FLOOKUP(globals en)sk_key=Some(ValWord(YD bs)) ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w YbN)) ->reached move_body en commit z ->evaluate(commit,z)=(Some(panSem.Return ret),t) ->R t.
Proof.
intros R M Live Sender Recipient SRange RRange Order Buffer Before After Log Cap Visit Run.
exact(proj1(Yfsr en z t bs pl rows n bo arr tx log builder msg fence first sender recipient ret M Live Sender Recipient SRange RRange Order Buffer Before After Log Cap Visit Run)).
Qed.
Theorem Yfst {F}(en caller:state 64 F)site bs pl rows n bo arr tx log builder msg fence first sender recipient:let R:=fun s=>Ybw s bs pl rows n bo arr tx log builder msg fence first in mapped en ->R en ->Ya en(strlit "sender")sender ->Ya en(strlit "recipient")recipient ->YoB tx sender ->YoB tx recipient ->Yal bs tx ->FLOOKUP(globals en)sk_key=Some(ValWord(YD bs)) ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w YbN)) -> (forall p args,YN p(strlit "get_account")args ->YcQ move_body en R p(strlit "get_account")args) ->reached move_body en site caller ->Y2E site=true ->R caller.
Proof.
intros R Map Ready Sender Recipient SenderRange RecipientRange Order Buffer Before After Log Cap Read At Mark.
refine(Ydac en caller site R Map Ready _(fun p Good=>YdbA en p bs pl rows n bo arr tx log builder msg fence first Map Ready Read Good)_ At Mark).
- intros s t;exact(Yeg s t bs pl rows n bo arr tx log builder msg fence first).
- intros p f args Allowed Here.
unfold transfer_writer in Allowed;repeat rewrite orb_true_iff in Allowed.
destruct Allowed as[[ReadName|CopyName]|WriteName].
+apply bool_decide_spec in ReadName;subst f;exact(Read p args Here).
+apply bool_decide_spec in CopyName;subst f.
intros s body ls rt r t Visit Live Enter Run Flow.
pose proof(path_mapped _ _ _ _ Map Visit)as Ms.
destruct(YcN s t(strlit "acct_copy")args body ls rt r(proj1 Ms) (proj1(proj2(proj2 transfer_writers_checked)))Enter Run Flow)as(ret& ->).
pose proof Enter as(vs&Operands&Lookup&Tick).
pose proof(Yak s _ _ _ _ _ _ _ _(proj1 Ms)(proj1 transfer_writers_checked)Lookup)as ->.
set(z:=set_locals ls(dec_clock s))in*.
destruct(Yeg s z bs pl rows n bo arr tx log builder msg fence first eq_refl eq_refl eq_refl Live)as(Layout&Indexes&Floor&Links).
exact(Yfsh z t bs pl rows n bo arr tx log builder msg fence first ret Ms Layout Indexes Floor Links Run).
+apply bool_decide_spec in WriteName;subst f.
intros s body ls rt r t Visit Live Enter Run Flow.
pose proof(path_mapped _ _ _ _ Map Visit)as Ms.
destruct(YcN s t(strlit "modify_state_commit")args body ls rt r(proj1 Ms) (proj2(proj2(proj2 transfer_writers_checked)))Enter Run Flow)as(ret& ->).
pose proof Enter as(vs&Operands&Lookup&Tick).
pose proof(Yak s _ _ _ _ _ _ _ _(proj1 Ms)(proj1(proj2 transfer_writers_checked))Lookup)as ->.
set(z:=set_locals ls(dec_clock s))in*.
assert(Entered:reached move_body en commit z).
{ refine(reached_child _ _ _ _ _ _ Visit _).
destruct p;cbn[YN]in Here;try contradiction;destruct Here as[-> ->].
- exact(called_run _ _ _ _ _ _ _ Enter).
- exact(bound_run _ _ _ _ _ _ _ _ _ Enter). }
exact(Yfss en z t bs pl rows n bo arr tx log builder msg fence first sender recipient ret Map(Yeg s z bs pl rows n bo arr tx log builder msg fence first eq_refl eq_refl eq_refl Live)Sender Recipient SenderRange RecipientRange Order Buffer Before After Log Cap Entered Run).
Qed.
End Q62.
Module QbMZ.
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
Import QajD QfW QaD QT QU QQ QaWZ Qac Qab Qaj Qaf QJ Qbl QN Qa2b Qae Qbs Qak QajE Qaz Qad.
Open Scope N_scope.
Local Abbreviation getter:=(Yh guestFn_get_account).
Local Abbreviation commit:=(Yh guestFn_modify_state_commit).
Local Abbreviation fields:=(Comb[One;One;One;One]).
Local Abbreviation end_return:=(panLang.Return(Const(n2w 0))).
Local Definition add_amount:prog 64:=panLang.Call(Some(Some(Local,strlit "nb"),None))(strlit "u256_add") [panLang.Load fields(Op asm.Add[Var Local(strlit "r");Const(n2w 8)]);Var Local(strlit "amount")].
Local Definition commit_receiver:prog 64:=panLang.Call(Some(None,None))(strlit "modify_state_commit") [Var Local(strlit "recipient");Var Local(strlit "r")].
Definition receiver_balance_suffix:prog 64:=DecCall(strlit "r")One(strlit "get_account")[Var Local(strlit "recipient")] (Seq(Ydal(strlit "r")) (Seq add_amount(Seq(Ydaj(strlit "r"))(Seq commit_receiver end_return)))).
Local Example receiver_callees:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(getter,One)) /\ FLOOKUP Yi(strlit "u256_add")=Some([(strlit "a",fields);(strlit "b",fields)], (Yh guestFn_u256_add,fields)) /\ FLOOKUP Yi(strlit "modify_state_commit")=Some([(strlit "addr",One);(strlit "a",One)],(commit,One)).
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Opaque evaluate Yi.
Theorem Yfsu {F}(s t:state 64 F)(R:state 64 F->Prop)ret: (forall u v,Yl v=Yl u ->R u ->R v) -> (forall u,R u ->exists hp,Yn u hp/\alignment.aligned 3 hp/\w2n hp<=w2n Yy) -> (forall u v hp top,mapped u ->mapped v ->R u ->table_heap_frame u v hp top ->(forall a,scratchStart<=w2n a ->memory v a=memory u a) ->FLOOKUP(globals v)(strlit "bal_accounts")=FLOOKUP(globals u)(strlit "bal_accounts") ->FLOOKUP(globals v)(strlit "bal_idx_accts")=FLOOKUP(globals u)(strlit "bal_idx_accts") ->R v) ->mapped s ->R s -> (forall ls rt last v,entry_call s(strlit "get_account")[Var Local(strlit "recipient")]getter ls rt ->evaluate(getter,set_locals ls(dec_clock s))=(Some(panSem.Return v),last) ->R last) -> (forall en last v,reached receiver_balance_suffix s commit en ->R en ->evaluate(commit,en)=(Some(panSem.Return v),last) ->R last) ->evaluate(receiver_balance_suffix,s)=(Some(panSem.Return ret),t) ->R t.
Proof.
intros Same GetHeap Carry Map Ready Read Commit Run.
unfold receiver_balance_suffix at 1 in Run.
destruct(YRQ _ _ _ _ _ receiver_balance_suffix s s t ret(reached_root _ _)Run)as(vs&body&ls&shape&value&loaded&finish&Args&Lookup&_&ReadRun&AtCopy&Tail& ->).
pose proof(Yak s _ _ _ _ _ _ _ _(proj1 Map)(proj1 receiver_callees)Lookup)as ->.
assert(EnterRead:entry_call s(strlit "get_account")[Var Local(strlit "recipient")]getter ls shape).
{ exists vs;refine(conj Args(conj Lookup _));intro Zero.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite Args,Lookup,Zero in Run;discriminate. }
lazymatch type of Tail with evaluate(_,?pre)=_=>set(before:=pre)in*end.
assert(Live:R before)by exact(Same loaded before eq_refl(Read _ _ _ _ EnterRead ReadRun)).
destruct(GetHeap _ Live)as(hp&Ptr&Align&Hi).
destruct(YaE(Ydal(strlit "r"))_ before finish ret eq_refl Tail)as(copied&Copy&Suffix).
destruct(Ydan before copied(strlit "r")hp(path_mapped _ _ _ _ Map AtCopy)Ptr Align Hi Copy)as(Address&Fit&GlCopy&Heap&CopyHigh).
pose proof(reached_child _ _ _ _ _ _ AtCopy(seq_right_run _ _ _ _ Copy))as AtAdd.
destruct(YaE add_amount _ copied finish ret eq_refl Suffix)as(sum&Add&Rest).
destruct(Ydi copied sum(Some(strlit "nb"))(strlit "u256_add")_ Add)as(fn&ls' &sh&v&out& (vals&Operands&L&Tick) &Calc&Data&Bind).
pose proof(YJ _ _(proj1 Map)_ _ AtAdd)as C.
rewrite C in L.
pose proof(@YtP F 8(strlit "u256_add")eq_refl vals fn ls' sh L(set_locals ls'(dec_clock copied))out _ C Calc)as Pure.
assert(Arithmetic:Yx sum=Yx copied).
{ change(Yx(Yl sum)=Yx copied);rewrite Data;exact Pure. }
assert(SumPtr:Ya sum(strlit "r")hp).
{ unfold Ya in*;rewrite Bind;cbn[YEY];rewrite FLOOKUP_UPDATE;exact Address. }
destruct(YaUL copied sum(strlit "nb")(strlit "u256_add")_ _ _ _ ltac:(rewrite C;exact(proj1(proj2 receiver_callees)))Add)as(word&Bound&Width).
destruct(YaE(Ydaj(strlit "r"))_ sum finish ret eq_refl Rest)as(updated&Write&CommitTail).
assert(Room:w2n hp+56<dimword 64).
{ pose proof(proj2(table_heap_span _ _ _ _ Heap))as Limit.
change(w2n Yy)with 2952790016 in Limit.
change(dimword 64)with 18446744073709551616;lia. }
destruct(Ydap sum updated(strlit "r")hp word SumPtr Bound Width Room Write)as(Globals&Older).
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
{ intros a High;rewrite(Ydak sum updated(strlit "r")hp word a SumPtr Bound Width ltac:(change(w2n hp+56<=w2n Yy);lia)High Write).
rewrite(f_equal fst Arithmetic:memory sum=memory copied);exact(CopyHigh a High). }
assert(Updated:R updated).
{ apply(Carry before updated hp _(path_mapped _ _ _ _ Map AtCopy) (YI _ _ _ _ Write(YI _ _ _ _ Add(YI _ _ _ _ Copy(path_mapped _ _ _ _ Map AtCopy))))Live Frame HighFrame);rewrite Names,FLOOKUP_UPDATE;reflexivity. }
pose proof(reached_child _ _ _ _ _ _ AtAdd(seq_right_run _ _ _ _ Add))as AtStore.
pose proof(reached_child _ _ _ _ _ _ AtStore(seq_right_run _ _ _ _ Write))as AtCommit.
destruct(YaE commit_receiver end_return updated finish ret eq_refl CommitTail)as(saved&Committed&Return).
apply YpX in Return;subst finish.
destruct(Ydi updated saved None(strlit "modify_state_commit")_ Committed)as(proc&locals' &result_shape&res&final&Entry&Call&Exit&_).
pose proof Entry as(argv&_&Look&_).
pose proof(Yak updated _ _ _ _ _ _ _ _(YJ _ _(proj1 Map)_ _ AtCommit) (proj2(proj2 receiver_callees))Look)as ->.
assert(Entered:reached receiver_balance_suffix s commit(set_locals locals'(dec_clock updated))).
{ eapply reached_child;[eapply reached_child;[exact AtCommit|apply seq_left_run]|eapply called_run;exact Entry]. }
refine(Same final _ _(Commit _ _ _ Entered(Same updated(set_locals locals'(dec_clock updated))eq_refl Updated)Call)).
exact Exit.
Qed.
End QbMZ.
Module Q9P.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QbMZ Q62 QaN Q4M Qaq QJ QN.
Open Scope N_scope.
Local Abbreviation move:= (Yh guestFn_move_ether).
Local Abbreviation commit:= (Yh guestFn_modify_state_commit).
Local Abbreviation getter:= (strlit "get_account").
Local Abbreviation recipient_args:= ([Var Local(strlit "recipient")]).
Local Example recipient_suffix_checked:prefix_target YdaU[]move=Some receiver_balance_suffix/\ YdaU receiver_balance_suffix=true/\YN receiver_balance_suffix getter recipient_args.
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Opaque evaluate Yi.
End Q9P.
Module QbMa.
Import Base.
Import words.
Import string.
Import mlstring.
Import panSem.
Import Qez QaC QZ QT QU QajA QTf QaK QQ QgS Qab Qaj Qcv QaL QN8 QUZ QbMO Qdm Qar Qau QaT Qae Qa7 QdS QkR Q3u Qa0 QcI.
Open Scope N_scope.
Local Definition account_reads:=Build_record_table 8 20 24 32.
Local Example read_row:List.In account_reads tx_rows.
Proof. left;reflexivity. Qed.
Local Lemma field_fit spec:List.In spec tx_rows ->record_offset spec+8<=72.
Proof.
cbn[tx_rows List.In];intros[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]]];vm_compute;discriminate.
Qed.
Lemma Yfsv {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first:Yam s bs pl rows n bo arr tx log builder msg fence first ->Ygq s tx account_reads ->Y1x s tx.
Proof.
intros Tables(hp&row&Ptr&Field&Linked).
destruct(YzN s bs pl rows n bo arr tx log builder msg fence first account_reads(Yq row)Tables read_row Field)as(h&actual&Heap&_&Address& (Slot&Width&_) &Ready&_).
assert(Eq:actual=row)by(exact(Ya8 s h hp actual row Ready(proj1 Linked)Address)).
subst actual;exists hp,row;exact(conj Ptr(conj Slot(conj Linked Width))).
Qed.
Theorem Yfsw {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first addr:let R:=fun st=>Ybw st bs pl rows n bo arr tx log builder msg fence first in mapped s ->R s ->Ya s(strlit "addr")addr -> (forall hp row,Yn s hp ->Yao s tx 8(Yq row) ->YaR s hp row ->Yav row=20 ->YOB s hp row addr) ->evaluate(Yd5 8 "addr",s)=(None,t) ->R t/\ forall b len a,YS bs pl rows n bo arr tx log builder fence first b len ->YA b len a ->memory t a=memory s a.
Proof.
intros R Map Ready Addr KeyRange Run.
pose proof Ready as(Tables& (Read&Block) &Floor&Links).
destruct Read as(hp&row&Ptr&Slot&Linked&Width).
pose proof Tables as(cap&old&fresh&warm&Heap&Align&Hi&_&_&_&_&_&_&Ts&_).
unfold Yn in Ptr,Heap;rewrite Ptr in Heap;injection Heap as<-.
destruct(YlX s t 8 "addr" tx(Yq row)addr(proj1 Map)Ts Slot Addr Run)as(en&fin&ret&T&K&V&Entry&Body&Exit).
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact Map).
destruct(Yeg s en bs pl rows n bo arr tx log builder msg fence first(f_equal(@Yx F)Entry)(f_equal(@memaddrs 64 F)Entry)(f_equal(@be 64 F)Entry)Ready)as(TablesE&IndexesE&OrderE&LinksE).
assert(Field:Yj en tx(record_offset account_reads)=Word(Yq row)).
{ change(Yj(Yl en)tx 8=Word(Yq row));rewrite Entry;exact(proj2 Slot). }
assert(PtrE:Yn en hp)by(change(Yn(Yl en)hp);rewrite Entry;exact Ptr).
assert(Safe:YOB en hp row addr).
{ destruct(KeyRange hp row Ptr Slot Linked Width)as[Sep|Resident].
- left;exact Sep.
- right;exact(YdaD s en hp row addr Entry Resident). }
destruct(YfsO en fin bs pl rows n bo arr tx log builder msg fence first hp account_reads row addr(n2w 1)ret TablesE read_row Field(YiF s en hp row Entry Linked)PtrE Align Hi Safe Me T K V Body)as(New&Cells&Kept&Regions).
assert(Layout:Yam t bs pl rows n bo arr tx log builder msg fence first)by(exact(Ycr fin t bs pl rows n bo arr tx log builder msg fence first Exit New)).
assert(LinksT:forall spec,List.In spec tx_rows ->Ygq t tx spec).
{ intros spec Member;exact(YCm fin t tx spec(f_equal(@Yx F)Exit) (f_equal(@memaddrs 64 F)Exit)(f_equal(@be 64 F)Exit) (Kept spec Member(or_intror(LinksE spec Member)))). }
split.
- split;[exact Layout|split;[split|split]].
+exact(Yfsv t bs pl rows n bo arr tx log builder msg fence first Layout(LinksT _ read_row)).
+exact(Y8T s t bs pl rows n bo arr tx log builder msg fence first account_reads "addr" addr Tables Block read_row Map Addr Run).
+apply(Yh7 en t tx OrderE);intros spec Member.
change(Yj(Yl t)tx(record_offset spec)=Yj en tx(record_offset spec)).
rewrite Exit;exact(Cells _(field_fit spec Member)).
+exact LinksT.
- intros b len a Own Cell.
change(memory(Yl t)a=memory(Yl s)a);rewrite Exit,<-Entry.
exact(Regions b len a Own Cell).
Qed.
End QbMa.
Module QbMb.
Import Base.
Import words.
Import list.
Import string.
Import mlstring.
Import panSem panProps pan_commonProps.
Import Ast.
Import QaC Qbk QZ QkU QT QU Qqa Qaa QajA QgN QbMa QaK QQ Qha Qab Qaj Qcv QrW Qbi QaL QN8 Qar Qdm Qau QaT Qae Qa7 QdS QbA QkR Qa0 Qfj QcI.
Open Scope N_scope.
Local Lemma field_fit spec:List.In spec tx_rows ->record_offset spec+8<=72.
Proof.
cbn[tx_rows List.In];intros[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]]];vm_compute;discriminate.
Qed.
Local Lemma block_read_apart_from_transaction {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp item spec peer:Yam s bs pl rows n bo arr tx log builder msg fence first ->Yn s hp ->Yj s bs 72=Word(Yq item) ->Ybj s hp item ->List.In spec tx_rows ->Yj s tx(record_offset spec)=Word(Yq peer) ->Ybj s hp peer ->Yau(YV peer)item.
Proof.
intros(h&old&fresh&warm&Ptr&_&_&_&_&_&_&_&_&_&Block&Tx&_&Group&Unique&_)Hp Fld BlockItem Member Slot TxItem.
unfold Yn in Ptr,Hp;rewrite Hp in Ptr;injection Ptr as<-.
assert(MemberBlock:List.In YaJ(block_rows++[YaJ]))by(apply in_or_app;right;left;reflexivity).
destruct(Ybo s bs _ old YaJ Block MemberBlock)as(pre&selected&post&Old& ((_&Cell) &_)).
destruct(Ybo s tx _ fresh spec Tx Member)as(earlier&kept&later&Fresh& ((_&Other) &_)).
assert(Selected:List.In selected old)by(rewrite Old;apply in_elt).
assert(Kept:List.In kept fresh)by(rewrite Fresh;apply in_elt).
assert(InSel:List.In selected((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;left;exact Selected).
assert(InKept:List.In kept((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;right;exact Kept).
change(Yj s bs 72=Word(Yq selected))in Cell.
assert(First:selected=item).
{ apply(Ya8 s hp hp selected item(proj1(proj1 Group selected InSel))BlockItem);congruence. }
assert(Second:kept=peer).
{ apply(Ya8 s hp hp kept peer(proj1(proj1 Group kept InKept))TxItem);congruence. }
subst selected kept.
apply(proj2 Group item peer InSel InKept);intro Equal.
rewrite !map_app in Unique;apply NoDup_app_remove_r in Unique.
exact(NoDup_app_disj(map Yq old)(map Yq fresh)Unique(Yq item) (in_map Yq old item Selected)ltac:(rewrite Equal;exact(in_map Yq fresh peer Kept))).
Qed.
Theorem Yfsx {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first addr ret:let R:=fun st=>Ybw st bs pl rows n bo arr tx log builder msg fence first in mapped s ->R s ->Ya s(strlit "addr")addr -> (forall hp row,Yn s hp ->Yao s bs 72(Yq row) ->YaR s hp row ->Yav row=20 ->YOB s hp row addr) ->evaluate(Yh guestFn_record_pre_state_read,s)=(Some(panSem.Return ret),t) ->R t/\ forall b len a,YS bs pl rows n bo arr tx log builder fence first b len ->YA b len a ->memory t a=memory s a.
Proof.
intros R Map Ready Addr Supported Run.
pose proof Ready as(Tables& (_&Block) &Floor&Links).
destruct Block as(hp&row&Ptr&Slot&Linked&Width).
pose proof Tables as(cap&old&fresh&warm&Heap&Align&Hi&BsTx&TxFence&Fence&Msg&First&Bs&_).
unfold Yn in Ptr,Heap;rewrite Ptr in Heap;injection Heap as<-.
destruct(YpK s t bs(Yq row)ret(proj1 Map)Bs Slot Run)as(en&fin&value&key&Entry&Exit&Input&T&K&V&Body).
unfold Ya in Input,Addr;rewrite Addr in Input;injection Input as<-.
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact Map).
destruct(Yeg s en bs pl rows n bo arr tx log builder msg fence first(f_equal(@Yx F)Entry)(f_equal(@memaddrs 64 F)Entry)(f_equal(@be 64 F)Entry)Ready)as(TablesE&IndexesE&OrderE&LinksE).
assert(Field:Yj en bs 72=Word(Yq row)).
{ change(Yj(Yl en)bs 72=Word(Yq row));rewrite Entry;exact(proj2 Slot). }
assert(PtrE:Yn en hp)by(change(Yn(Yl en)hp);rewrite Entry;exact Ptr).
assert(RowE:YaR en hp row)by(exact(YiF s en hp row Entry Linked)).
assert(MemberBlock:List.In YaJ(block_rows++[YaJ]))by(apply in_or_app;right;left;reflexivity).
assert(Safe:YOB en hp row addr).
{ destruct(Supported hp row Ptr Slot Linked Width)as[Sep|Resident].
- left;exact Sep.
- right;exact(YdaD s en hp row addr Entry Resident). }
destruct(YeW5 en fin bs pl rows n bo arr tx log builder msg fence first block_fields YaJ row hp addr(n2w 1)value TablesE MemberBlock Field RowE PtrE Align Hi Safe Me T K V Body)as(stop&target&Next&Span&Address&Size&New&TablesF&Keep).
destruct(evaluate_invariants _ _ _ _ Body)as(Domain&_&Byte&_).
assert(Cells:forall off,off+8<=72 ->Yj fin tx off=Yj en tx off).
{ intros off Fit;unfold Yj;apply(Keep tx 72).
- left;right;split;reflexivity.
- unfold YA;rewrite Yo by(pose proof(w2n_lt hp);lia);lia. }
assert(LinksF:forall spec,List.In spec tx_rows ->Ygq fin tx spec).
{ intros spec Member;destruct(LinksE spec Member)as(h&peer&H&Peer&Row).
unfold Yn in PtrE,H;rewrite PtrE in H;injection H as<-.
exists stop,peer;split;[exact Next|split;[rewrite Cells by(exact(field_fit spec Member));exact Peer|]].
apply(Yrr fin hp stop peer(proj1 Span)).
apply(YeM en fin hp peer Row Domain Byte).
assert(Apart:Yau(YV peer)row).
{ exact(block_read_apart_from_transaction en bs pl rows n bo arr tx log builder msg fence first hp row spec peer TablesE PtrE Field(proj1 RowE)Member Peer(proj1 Row)). }
intros b len a Seg Cell;destruct(proj1 Row)as(Base&W&Wide&Contents).
destruct(YcF en hp _ _ _ _ Contents Base Wide b len Seg)as(Low&Len&Top).
exact(Yk7 en fin hp row addr(n2w 1)value(proj1 RowE)PtrE Hi Me T K V Body b len a Low Len Top((proj1(YfH _ _))Apart b len Seg)Cell). }
assert(BlockF:YcM fin bs).
{ exists stop,target;split;[exact Next|split;[split|exact(conj New(eq_trans Size Width))]].
- rewrite Domain;change(memaddrs(Yl en)(bs+n2w 72)%w);rewrite Entry;exact(proj1 Slot).
- rewrite Address;unfold Yj;rewrite(Keep bs 80).
+exact Field.
+left;left;left;split;reflexivity.
+unfold YA;rewrite Yo by(pose proof(w2n_lt hp);lia);lia. }
split.
- exact(Yeg fin t bs pl rows n bo arr tx log builder msg fence first(f_equal(@Yx F)Exit)(f_equal(@memaddrs 64 F)Exit)(f_equal(@be 64 F)Exit) (conj TablesF(conj(conj(Yfsv fin bs pl rows n bo arr tx log builder msg fence first TablesF(LinksF(Build_record_table 8 20 24 32)(or_introl eq_refl)))BlockF) (conj(Yh7 en fin tx OrderE(fun spec Member=>Cells _(field_fit spec Member)))LinksF)))).
- intros b len a Own Cell.
change(memory(Yl t)a=memory(Yl s)a);rewrite Exit,<-Entry.
exact(Keep b len a Own Cell).
Qed.
End QbMb.
Module QbMc.
Import Base.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qez QaC QaD QcQ Qat QT QU QbMb QbMa QaK QQ Qod QQb Qac Qab Qaj QjH QJ QN8 Qar Qdm Qau Qae Qa7 QcI.
Open Scope N_scope.
Local Abbreviation optional:= (Yh guestFn_get_account_optional).
Local Abbreviation block_mark:= (Yh guestFn_record_pre_state_read).
Section OptionalAccountFrame.
Context {F}(root:panLang.prog 64)(start:state 64 F)(bs pl rows n bo arr tx log:word 64) (builder:builder_region)(msg fence first addr:word 64)(tracked:word 64->Prop).
Local Abbreviation R:= (fun st=>Ybw st bs pl rows n bo arr tx log builder msg fence first).
Hypothesis Map:mapped start.
Local Lemma Yfsy(s t:state 64 F):Yl t=Yl s ->R s ->R t.
Proof.
intro Frame;exact(Yeg s t bs pl rows n bo arr tx log builder msg fence first(f_equal(@Yx F)Frame)(f_equal(@memaddrs 64 F)Frame)(f_equal(@be 64 F)Frame)).
Qed.
Hypothesis TxKey:forall(s:state 64 F)hp row,R s ->Yn s hp ->Yao s tx 8(Yq row) ->YaR s hp row ->Yav row=20 ->YOB s hp row addr.
Hypothesis BlockKey:forall s hp row,reached root start block_mark s ->R s ->Yn s hp ->Yao s bs 72(Yq row) ->YaR s hp row ->Yav row=20 ->YOB s hp row addr.
Hypothesis Owned:forall(s:state 64 F),R s ->forall a,tracked a ->exists b len,YS bs pl rows n bo arr tx log builder fence first b len/\YA b len a.
Hypothesis Witness:forall s t value,reached root start after_block_read s ->R s ->evaluate(after_block_read,s)=(Some(panSem.Return value),t) ->R t/\forall a,tracked a ->memory t a=memory s a.
Local Lemma Yfsz(s t:state 64 F):R s ->(forall b len a,YS bs pl rows n bo arr tx log builder fence first b len ->YA b len a ->memory t a=memory s a) ->forall a,tracked a ->memory t a=memory s a.
Proof.
intros Ready Frame a Track;destruct(Owned s Ready a Track)as(b&len&Region&Cell).
exact(Frame b len a Region Cell).
Qed.
Local Lemma Yft0(s t:state 64 F):Yl t=Yl s ->forall a,tracked a ->memory t a=memory s a.
Proof. intros Frame a _;exact(f_equal(fun st=>memory st a)Frame). Qed.
Local Lemma Yft1 s t ret:reached root start block_lookup_tail s ->R s ->Ya s(strlit "addr")addr ->evaluate(block_lookup_tail,s)=(Some(panSem.Return ret),t) ->R t/\forall a,tracked a ->memory t a=memory s a.
Proof.
intros At Live Ptr Run.
destruct(Yqj root start s t addr ret At(proj1(path_mapped _ _ _ _ Map At))Ptr Run)as[Same|(mark&marked&before&last&value&AtMark&Entry&Key&Write&ReadEntry&_&AtRead&Read&Exit)].
- exact(conj(Yfsy s t Same Live)(Yft0 s t Same)).
- pose proof(Yfsy s mark Entry Live)as Rm.
destruct(Yfsx mark marked bs pl rows n bo arr tx log builder msg fence first addr value(path_mapped _ _ _ _ Map AtMark)Rm Key(fun hp row=>BlockKey mark hp row AtMark Rm)Write)as(Updated&KeepMark).
destruct(Witness before last ret AtRead(Yfsy marked before ReadEntry Updated)Read)as(Rlast&KeepRead).
split;[exact(Yfsy last t Exit Rlast)|].
intros a Track.
rewrite(Yft0 last t Exit a Track), (KeepRead a Track), (Yft0 marked before ReadEntry a Track), (Yfsz mark marked Rm KeepMark a Track).
exact(Yft0 s mark Entry a Track).
Qed.
Theorem Yft2 s t ret:reached root start optional s ->R s ->Ya s(strlit "addr")addr ->evaluate(optional,s)=(Some(panSem.Return ret),t) ->R t/\forall a,tracked a ->memory t a=memory s a.
Proof.
intros At Live Ptr Run.
pose proof(path_mapped _ _ _ _ Map At)as Ms.
rewrite(proj1 installed_account_marks)in At,Run.
destruct(YaE(Yd5 8 "addr") (YnA optional)s t ret eq_refl Run)as(u&Mark&Tail).
destruct(Yfsw s u bs pl rows n bo arr tx log builder msg fence first addr Ms Live Ptr(fun hp row=>TxKey s hp row Live)Mark)as(Ru&KeepFirst).
pose proof(reached_child _ _ _ _ _ _ At(seq_right_run _ _ _ _ Mark))as AtTail.
pose proof(path_mapped _ _ _ _ Map AtTail)as Mu.
pose proof(YED s u addr Ptr Mark)as Au.
destruct(YyX _ _ u t addr ret AtTail(proj1 Mu)Au Tail)as[Same|(mark&marked&last&value&AddrM&Entry&MarkM&AtBlock&Read&Exit)].
- split;[exact(Yfsy u t Same Ru)|].
intros a Track;rewrite(Yft0 u t Same a Track).
exact(Yfsz s u Live KeepFirst a Track).
- pose proof(Yfsy u mark Entry Ru)as Rm.
assert(Mm:mapped mark).
{ change(mapped(Yl mark));rewrite Entry;exact Mu. }
destruct(Yfsw mark marked bs pl rows n bo arr tx log builder msg fence first addr Mm Rm AddrM(fun hp row=>TxKey mark hp row Rm)MarkM)as(Rmarked&KeepSecond).
destruct(Yft1 marked last value AtBlock Rmarked(YED mark marked addr AddrM MarkM)Read)as(Rlast&KeepRead).
split;[exact(Yfsy last t Exit Rlast)|].
intros a Track;rewrite(Yft0 last t Exit a Track), (KeepRead a Track), (Yfsz mark marked Rm KeepSecond a Track), (Yft0 u mark Entry a Track).
exact(Yfsz s u Live KeepFirst a Track).
Qed.
End OptionalAccountFrame.
Section OptionalAccount.
Context {F}(root:panLang.prog 64)(start:state 64 F)(bs pl rows n bo arr tx log:word 64) (builder:builder_region)(msg fence first addr:word 64).
Local Abbreviation R:= (fun st=>Ybw st bs pl rows n bo arr tx log builder msg fence first).
Hypothesis Map:mapped start.
Hypothesis TxKey:forall(s:state 64 F)hp row,R s ->Yn s hp ->Yao s tx 8(Yq row) ->YaR s hp row ->Yav row=20 ->YOB s hp row addr.
Hypothesis BlockKey:forall s hp row,reached root start block_mark s ->R s ->Yn s hp ->Yao s bs 72(Yq row) ->YaR s hp row ->Yav row=20 ->YOB s hp row addr.
Hypothesis Witness:forall s t value,reached root start after_block_read s ->R s ->evaluate(after_block_read,s)=(Some(panSem.Return value),t) ->R t.
Theorem Yft3 s t ret:reached root start optional s ->R s ->Ya s(strlit "addr")addr ->evaluate(optional,s)=(Some(panSem.Return ret),t) ->R t.
Proof.
intros At Live Ptr Run.
refine(proj1(Yft2 root start bs pl rows n bo arr tx log builder msg fence first addr(fun _:word 64=>False)Map TxKey BlockKey _ _ s t ret At Live Ptr Run)).
- intros u Ready a[].
- intros st fin value Visit Ready Read;split;[exact(Witness st fin value Visit Ready Read)|intros a[]].
Qed.
End OptionalAccount.
End QbMc.
Module Qni.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QaC QcQ Qbk QZ QT QD4 QU Qan Qah QbMc QSt QaK QQ QbO Qac Qai QbC Qcv QJ QY QaL QN8 QQX Qar Qdm Qau QG QaT Qae Qa7 QbA QcI Qad.
Open Scope N_scope.
Local Abbreviation optional:= (Yh guestFn_get_account_optional).
Definition YcL(bs addr:word 64):=w2n addr+27<=w2n bs+80 \/(w2n Yy<=w2n addr/\w2n addr+20<=dimword 64).
Local Lemma block_read_table_after_record {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp row:Yam s bs pl rows n bo arr tx log builder msg fence first ->Yn s hp ->Yao s bs 72(Yq row) ->YaR s hp row ->w2n bs+80<=w2n(Yq row).
Proof.
intros(h&old&fresh&warm&Ptr&_&_&_&_&_&_&_&_&_&Block&_&_&Group&_&Bounds)Heap Slot Linked.
unfold Yn in Ptr,Heap;rewrite Heap in Ptr;injection Ptr as<-.
assert(Member:List.In YaJ(block_rows++[YaJ]))by(apply in_or_app;right;left;reflexivity).
destruct(Ybo s bs _ old YaJ Block Member)as(pre&chosen&post&Old& ((_&Cell) &_)).
assert(InRow:List.In chosen((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;left;rewrite Old;apply in_elt).
destruct(proj1 Group chosen InRow)as(Ready&Apart).
assert(Same:chosen=row).
{ apply(Ya8 s hp hp chosen row Ready(proj1 Linked));change(Yj s bs 72=Word(Yq chosen))in Cell;pose proof(proj2 Slot)as Field;congruence. }
subst chosen.
assert(Gap:YS bs pl rows n bo arr tx log builder fence first(n2w 88) (w2n bs+80-88)).
{ left;left;unfold Ybz;right;right;right;right;right;auto. }
assert(Head:YV row(Yq row)88)by(left;split;reflexivity).
pose proof(Apart _ _ _ _ Gap Head)as BoundsHead.
pose proof(proj1(Bounds bs 80 ltac:(left;left;left;split;reflexivity)))as Low.
pose proof(proj1 Ready)as Source.
unfold YU in BoundsHead;change(w2n(n2w 88:word 64))with 88 in BoundsHead;unfold sourceBase in Source;lia.
Qed.
Theorem Yft4 input ctxt initial k s t ret lower bs pl rows n bo arr tx log builder msg fence first addr:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let start:=set_clock k initial in reached QG.entry_call start optional s ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock t ->Ybw s bs pl rows n bo arr tx log builder msg fence first ->w2n YG<=w2n bs ->Ya s(strlit "addr")addr ->YcL bs addr ->evaluate(optional,s)=(Some(panSem.Return ret),t) ->Ybw t bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros D start At Releases Saved Low Live Sponge Key KeyRange Run.
assert(Map:mapped start)by(split;[exact(evaluate_decls_functions _ _ _ D)|exact(YQ _ _ _ D)]).
pose proof(path_mapped _ _ _ _ Map At)as Ms.
pose proof(proj1 Live)as(hp&old&fresh&warm&Ptr&Align&Hi&BsTx&_).
assert(TxRange:YoB tx addr).
{ destruct KeyRange as[Older|High];[left;lia|right;exact High]. }
refine(Yft3 optional s bs pl rows n bo arr tx log builder msg fence first addr Ms _ _ _ s t ret(reached_root _ _)Live Key Run).
- intros u cap row Ready _ Slot _ Width;left;rewrite Width.
destruct TxRange as[Older|High];[left;left|right;exact High].
pose proof(proj1(proj2(proj2 Ready)) (Build_record_table 8 20 24 32) (Yq row)(or_introl eq_refl)(proj2 Slot));lia.
- intros u cap row _ Ready Heap Slot Linked Width.
left;rewrite Width.
destruct KeyRange as[Older|High];[left;left|right;exact High].
pose proof(block_read_table_after_record u bs pl rows n bo arr tx log builder msg fence first cap row(proj1 Ready)Heap Slot Linked);lia.
- intros u v value Witness Ready Read.
pose proof(reached_trans _ _ _ _ _ _ At Witness)as Visit.
destruct(indexed_witness_nibble_order input ctxt initial k u D Visit)as(other&nib&B&Nib&Before).
pose proof(proj1 Ready)as(h&older&new&hot&H&A&Limit&BsBefore&TxFence&Fence&Msg&First&Block&_).
rewrite Block in B;injection B as<-.
exact(YdbD input ctxt initial k u v lower bs pl rows n bo arr tx log builder msg fence first nib value D Visit Releases Saved(N.le_trans _ _ _ Low(Ya7 _ _ _ _ _ _ _ _ Witness Run Read))Ready Sponge Nib Before Read).
Qed.
Import QaK QN8 Qar.
Theorem Yft5 input ctxt initial k s t ret lower bs pl rows n bo arr tx log builder msg fence first addr:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let start:=set_clock k initial in let R:=fun st=>Ybw st bs pl rows n bo arr tx log builder msg fence first in reached QG.entry_call start optional s ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock t ->R s ->w2n YG<=w2n bs ->Ya s(strlit "addr")addr -> (forall u hp row,R u ->Yn u hp ->Yao u tx 8(Yq row) ->YaR u hp row ->Yav row=20 ->YOB u hp row addr) -> (forall u hp row,reached optional s(Yh guestFn_record_pre_state_read)u ->R u ->Yn u hp ->Yao u bs 72(Yq row) ->YaR u hp row ->Yav row=20 ->YOB u hp row addr) ->evaluate(optional,s)=(Some(panSem.Return ret),t) ->R t/\forall a,YA msg 176 a ->memory t a=memory s a.
Proof.
intros D start R At Releases Saved Low Live Sponge Key TxKey BlockKey Run.
assert(Map:mapped start)by(split;[exact(evaluate_decls_functions _ _ _ D)|exact(YQ _ _ _ D)]).
pose proof(path_mapped _ _ _ _ Map At)as Ms.
refine(Yft2 optional s bs pl rows n bo arr tx log builder msg fence first addr(YA msg 176)Ms TxKey BlockKey _ _ s t ret(reached_root _ _)Live Key Run).
- intros u Ready a Cell.
pose proof(proj1 Ready)as(h&older&new&hot&H&A&Limit&BsBefore&TxFence&Fence&Msg&_).
exists fence,(w2n first-w2n fence);split;[right;split;reflexivity|].
unfold YA in*;lia.
- intros u v value Witness Ready Read.
pose proof(reached_trans _ _ _ _ _ _ At Witness)as Visit.
destruct(indexed_witness_nibble_order input ctxt initial k u D Visit)as(other&nib&B&Nib&Before).
pose proof(proj1 Ready)as(h&older&new&hot&H&A&Limit&BsBefore&TxFence&Fence&Msg&First&Block&_).
rewrite Block in B;injection B as<-.
exact(YdbC input ctxt initial k u v lower bs pl rows n bo arr tx log builder msg fence first nib value D Visit Releases Saved(N.le_trans _ _ _ Low(Ya7 _ _ _ _ _ _ _ _ Witness Run Read))Ready Sponge Nib Before Read).
Qed.
End Qni.
Module QbMd.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QT QKn Qav QcB Qbo QbE QdX Qab Qaf Qaq QJ Qc7 QN Qak.
Local Abbreviation move:= (Yh guestFn_move_ether).
Local Abbreviation account:= (Yh guestFn_get_account).
Local Abbreviation optional:= (Yh guestFn_get_account_optional).
Local Abbreviation get:= (strlit "get_account").
Local Abbreviation get_optional:= (strlit "get_account_optional").
Local Definition Yft6 f b key(p:prog 64):bool:=match p with DecCall x One n[Var Local k]_=>bool_decide(x=b) &&bool_decide(n=f) &&bool_decide(k=key) |_=>false end.
Local Definition sender_site:=Yft6 get(strlit "s") (strlit "sender").
Local Definition recipient_site:=Yft6 get(strlit "r") (strlit "recipient").
Local Definition Yft7(p:prog 64):bool:=Yft6 get_optional(strlit "a") (strlit "addr")p&&match p with DecCall _ _ _ _(Seq(If _ call _) (panLang.Return _)) =>invokes_name(strlit "acct_empty")call|_=>false end.
Local Definition Yft8(p:prog 64):bool:=match p with Seq(panLang.Call _ f[panLang.Load One(Op asm.Add[Var Global x;Const off]);Var Local k;Const one]) (DecCall _ _ g[panLang.Load One(Op asm.Add[Var Global y;Const next]);_]_) =>bool_decide(f=strlit "htab_set") &&bool_decide(g=strlit "htab_get") &&bool_decide(y=strlit "ts") &&bool_decide(next=n2w 16) &&bool_decide(x=strlit "ts") &&bool_decide(off=n2w 8) &&bool_decide(k=strlit "addr") &&bool_decide(one=n2w 1) |_=>false end.
Local Definition transfer_names:=Eval vm_compute in call_closure 5000[](QdX.callees move).
Local Definition transfer_callee f:=existsb(fun k=>bool_decide(k=f))transfer_names.
Local Definition Yft9 p:= (invokes_name get_optional p&&negb(Yft7 p)) || (invokes_name get p&&negb(sender_site p||recipient_site p)).
Local Definition sender_tail:=match move with DecCall _ _ _ _ p=>p|_=>panLang.Skip end.
Local Example read_origins_checked:YAK Yft8 Ymm(fun f=>bool_decide(f=get_optional)) /\ YAK Yft7 Ymm(fun f=>bool_decide(f=get)) /\ excludes_site(Yij Yft8 Ymm)(fun _=>true)move=true/\ excludes_site(Yij Yft7 Ymm)(fun _=>true)move=true/\ forallb(YaG Yft9 transfer_callee)(functions guestAst)=true/\ excludes_site Yft9 transfer_callee move=true/\ forallb(YaG sender_site transfer_callee)(functions guestAst)=true/\ excludes_site sender_site transfer_callee sender_tail=true/\ transfer_callee get=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Example sender_binding:move=DecCall(strlit "s")One get[Var Local(strlit "sender")]sender_tail.
Proof. reflexivity. Qed.
Local Opaque evaluate Yi.
Local Strategy opaque[transfer_callee].
Local Lemma YftA f site args:YN site f args ->invokes_name f site=true.
Proof.
destruct site;cbn[YN];try contradiction;intros[->_];apply bool_decide_spec;reflexivity.
Qed.
Local Lemma YftB f b key p args:Yft6 f b key p=true ->YN p f args ->exists tail,p=DecCall b One f[Var Local key]tail/\args=[Var Local key].
Proof.
destruct p;try discriminate;destruct s;try discriminate.
destruct l as[|e[|? es]];try discriminate.
all:destruct e;try discriminate;destruct v;try discriminate.
cbn[Yft6 YN];intros Pass[-> <-].
apply andb_true_iff in Pass as[Left Key];apply andb_true_iff in Left as[Bind _].
apply bool_decide_spec in Bind;apply bool_decide_spec in Key;subst.
eexists;split;reflexivity.
Qed.
Local Lemma YftC {F}(en caller:state 64 F)site:code en=Yi ->reached move en site caller ->sender_site site=true ->site=move/\caller=en.
Proof.
intros Code Visit Mark.
destruct read_origins_checked as(_&_&_&_&_&_&Closed&Tail&Get).
destruct(Ya4 _ _ _ _ Visit)as[(-> & ->)|(? & ? &Step&Rest)];[auto|].
rewrite sender_binding in Step;inversion Step;subst.
- match goal with Entry:QJ.entry_call en get _ _ _ _|-_=>pose proof(YeL _ _ Closed _ _ _ _ _ _ Code Entry Get)as Safe end.
pose proof(YaS _ _ Closed _ _ _ _(YfB _ _ _ _ Code Step)Safe Rest)as No;congruence.
- pose proof(YaS _ _ Closed _ _ _ _(YfB _ _ _ _ Code Step)Tail Rest)as No;congruence.
Qed.
Theorem YftD {F}(en on:state 64 F)p:code en=Yi ->reached move en p on ->Yft7 p=true ->exists site caller args ls rt,reached move en site caller/\YN site get args/\ QJ.entry_call caller get args account ls rt/\p=account/\on=set_locals ls(dec_clock caller) /\ ((caller=en/\args=[Var Local(strlit "sender")]) \/exists tail,site=DecCall(strlit "r")One get[Var Local(strlit "recipient")]tail/\args=[Var Local(strlit "recipient")]).
Proof.
intros Code AtOp Wrapper;destruct read_origins_checked as(_& (DeclGet&ParentsGet) &_&RootGet&NoBad&NoRootBad&_).
destruct(Ygd Yft7 Ymm(fun f=>bool_decide(f=get))DeclGet ParentsGet move en on p Code RootGet eq_refl AtOp Wrapper)as(site&caller&AtRead&_& [Off|(f&args&ls&rt&Name&Call&Entry& ->)]);[discriminate Off|].
apply bool_decide_spec in Name;subst f.
assert(Decl:FLOOKUP Yi get=Some([(strlit "addr",One)],(account,One)))by(vm_compute;reflexivity).
pose proof Entry as(vs&E&Lookup&Tick).
pose proof(Yak caller _ _ _ _ _ _ _ _(YJ _ _ Code _ _ AtRead)Decl Lookup)as ->.
do 5 eexists;repeat first[eassumption|reflexivity|split].
pose proof(YaS _ _ NoBad _ _ _ _ Code NoRootBad AtRead)as Safe.
unfold Yft9 in Safe;rewrite(YftA _ _ _ Call)in Safe.
destruct(sender_site site)eqn:Sender.
- destruct(YftC en caller site Code AtRead Sender)as(_& ->).
destruct(YftB _ _ _ _ _ Sender Call)as(_&_& ->);left;auto.
- assert(Recipient:recipient_site site=true)by(destruct(recipient_site site);[reflexivity|apply orb_false_iff in Safe as[_ Bad];discriminate Bad]).
right;exact(YftB _ _ _ _ _ Recipient Call).
Qed.
Theorem YftE {F}(en seen:state 64 F):code en=Yi ->reached move en optional seen ->exists site caller args ls rt op_ls op_rt,reached move en site caller/\ YN site get args/\ QJ.entry_call caller get args account ls rt/\ QJ.entry_call(set_locals ls(dec_clock caller))get_optional[Var Local(strlit "addr")]optional op_ls op_rt/\ seen=set_locals op_ls(dec_clock(set_locals ls(dec_clock caller))) /\ ((caller=en/\ args=[Var Local(strlit "sender")]) \/exists tail,site=DecCall(strlit "r")One get[Var Local(strlit "recipient")]tail/\ args=[Var Local(strlit "recipient")]).
Proof.
intros Code Visit.
destruct read_origins_checked as((DeclOp&ParentsOp) & (DeclGet&ParentsGet) &RootOp&RootGet&NoBad&NoRootBad&_).
destruct(Ygd Yft8 Ymm(fun f=>bool_decide(f=get_optional))DeclOp ParentsOp move en seen optional Code RootOp eq_refl Visit eq_refl)as(p&on&AtOp&_& [Off|(f&xs&ols&ort&Name&CallOp&EnterOp& ->)]);[discriminate Off|].
apply bool_decide_spec in Name;subst f.
pose proof(YaS _ _ NoBad _ _ _ _ Code NoRootBad AtOp)as Form.
unfold Yft9 in Form;rewrite(YftA _ _ _ CallOp)in Form.
assert(Wrapper:Yft7 p=true).
{ destruct(Yft7 p);[reflexivity|discriminate Form]. }
assert(Operands:xs=[Var Local(strlit "addr")]).
{ assert(Mark:Yft6 get_optional(strlit "a")(strlit "addr")p=true).
{ unfold Yft7 in Wrapper;apply andb_true_iff in Wrapper;tauto. }
destruct(YftB _ _ _ _ _ Mark CallOp)as(_&_&Args);exact Args.
}
subst xs.
destruct(YftD en on p Code AtOp Wrapper)as(site&caller&args&ls&rt&AtRead&Call&Entry& -> & -> &Role).
do 7 eexists;repeat first[eassumption|reflexivity|split].
Qed.
End QbMd.
Module QbMe.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QfH QJ QN.
Open Scope N_scope.
Local Abbreviation copy_body:= (Yh guestFn_acct_copy).
Local Example copy_decl:FLOOKUP Yi(strlit "acct_copy")=Some([(strlit "a",One)],(copy_body,One)) /\ YeV(strlit "acct_copy")=true.
Proof. vm_compute;split;reflexivity. Qed.
End QbMe.
Module QbMf.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import QS0 QT QU Qav QdX QJ Q4M QN Qa9t QajG.
Open Scope N_scope.
Local Abbreviation move_body:= (Yh guestFn_move_ether).
Local Abbreviation account_body:= (Yh guestFn_get_account).
Local Abbreviation optional_body:= (Yh guestFn_get_account_optional).
Local Definition YftF:=Eval vm_compute in call_closure 5000[](QdX.callees move_body).
Local Definition YftG f:=existsb(fun k=>bool_decide(k=f))YftF.
Local Example recipient_binding_checked:forallb(YaG YdaU YftG)(functions guestAst)=true/\ scoped_slot(strlit "recipient")YdaU YftG move_body=true.
Proof. vm_compute;split;reflexivity. Qed.
Theorem YftH {F}(en caller:state 64 F)site key:code en=Yi ->reached move_body en site caller ->YdaU site=true ->Ya en(strlit "recipient")key ->Ya caller(strlit "recipient")key.
Proof.
intros Code Visit Mark Key;unfold Ya.
rewrite(YbQi(strlit "recipient")YdaU YftG(proj1 recipient_binding_checked)move_body(proj2 recipient_binding_checked)en caller site Code Visit Mark).
exact Key.
Qed.
Local Opaque evaluate.
End QbMf.
Module Q2A.
Import Base Classical.
Import words.
Import finite_map.
Import list.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QT QU Qod Qab Qaf QJ QgS QSv QTf QaL QN QbMd QbMf.
Local Abbreviation move:= (Yh guestFn_move_ether).
Local Abbreviation account:= (Yh guestFn_get_account).
Local Abbreviation optional:= (Yh guestFn_get_account_optional).
Local Abbreviation get:= (strlit "get_account").
Local Abbreviation get_optional:= (strlit "get_account_optional").
Local Example read_declarations:FLOOKUP Yi get=Some([(strlit "addr",One)],(account,One)) /\ FLOOKUP Yi get_optional=Some([(strlit "addr",One)],(optional,One)).
Proof. vm_compute;split;reflexivity. Qed.
Local Opaque Yi.
Local Lemma YftI {F}(s:state 64 F)f body read_key key ls rt:code s=Yi ->FLOOKUP Yi f=Some([(strlit "addr",One)],(body,One)) ->Ya s read_key key ->QJ.entry_call s f[Var Local read_key]body ls rt ->Ya(set_locals ls(dec_clock s))(strlit "addr")key.
Proof.
intros Code Decl Key(vs&Args&Lookup&Tick).
cbn[extra.OPT_MMAP eval]in Args;rewrite Key in Args;injection Args as<-.
unfold lookup_code in Lookup;rewrite Code,Decl in Lookup.
destruct(_&&_)%bool in Lookup;[|discriminate Lookup].
injection Lookup as<- _.
unfold Ya;cbn[set_locals locals list.ZIP list.MAP List.map].
first[reflexivity|rewrite FLOOKUP_FUPDATE_LIST;reflexivity].
Qed.
Theorem YftJ {F}(en seen:state 64 F)bs pl rows n bo arr tx log builder msg fence first sender:let R:=fun s=>Yam s bs pl rows n bo arr tx log builder msg fence first in code en=Yi ->reached move en optional seen ->Ya en(strlit "sender")sender ->R en ->account_key_phase true en tx sender -> (forall caller tail,reached move en(DecCall(strlit "r")One get[Var Local(strlit "recipient")]tail)caller ->exists key,Ya caller(strlit "recipient")key/\R caller/\account_key_phase true caller tx key) ->exists key,R seen/\account_key_phase true seen tx key/\Ya seen(strlit "addr")key.
Proof.
intros R Code Visit Sender Start SenderPhase Recipient.
destruct(YftE en seen Code Visit)as(site&caller&args&ls&rt&op_ls&op_rt&At&Called&Entry&Read& -> &Role).
assert(C:code caller=Yi)by exact(YJ _ _ Code _ _ At).
set(a:=set_locals ls(dec_clock caller))in*.
set(s:=set_locals op_ls(dec_clock a))in*.
assert(Same:Yl s=Yl caller)by reflexivity.
assert(Ca:code a=Yi)by exact C.
assert(Handoff:forall operand key,Ya caller operand key ->QJ.entry_call caller get[Var Local operand]account ls rt ->R caller ->account_key_phase true caller tx key ->R s/\account_key_phase true s tx key/\Ya s(strlit "addr")key).
{ intros operand key Key Call Tables Phase;split.
- exact(Ycr caller s bs pl rows n bo arr tx log builder msg fence first Same Tables).
- split.
+destruct Phase as[(Linked&Lo&Hi)|Heap].
*left;exact(conj(Y4K caller s tx Same Linked)(conj Lo Hi)).
*right;exact(YLw true caller s tx key Same Heap).
+exact(YftI a get_optional optional(strlit "addr")key op_ls op_rt Ca(proj2 read_declarations) (YftI caller get account operand key ls rt C(proj1 read_declarations)Key Call)Read). }
destruct Role as[(-> & ->)|(tail& -> & ->)].
- exists sender;exact(Handoff(strlit "sender")sender Sender Entry Start SenderPhase).
- destruct(Recipient caller tail At)as(key&Addr&Tables&Phase).
exists key;exact(Handoff(strlit "recipient")key Addr Entry Tables Phase).
Qed.
Theorem YPS {F}(en seen:state 64 F)sender recipient:code en=Yi ->reached move en account seen ->Ya en(strlit "sender")sender ->Ya en(strlit "recipient")recipient ->Ya seen(strlit "addr")sender \/Ya seen(strlit "addr")recipient.
Proof.
intros Code Visit Sender Recipient.
destruct(YftD en seen account Code Visit eq_refl)as(site&caller&args&ls&rt&At&Here&Enter&_& -> &Role).
destruct Role as[(-> & ->)|(tail& -> & ->)].
- left;exact(YftI en get account(strlit "sender")sender ls rt Code(proj1 read_declarations)Sender Enter).
- right;exact(YftI caller get account(strlit "recipient")recipient ls rt(YJ _ _ Code _ _ At)(proj1 read_declarations) (YftH en caller _ recipient Code At eq_refl Recipient)Enter).
Qed.
Theorem YftK {F}(en seen:state 64 F)sender recipient:code en=Yi ->reached move en optional seen ->Ya en(strlit "sender")sender ->Ya en(strlit "recipient")recipient ->Ya seen(strlit "addr")sender \/Ya seen(strlit "addr")recipient.
Proof.
intros Code Visit Sender Recipient.
destruct(YftE en seen Code Visit)as(site&caller&args&ls&rt&op_ls&op_rt&At&Called&Entry&Read& -> &Role).
assert(C:code caller=Yi)by exact(YJ _ _ Code _ _ At).
set(a:=set_locals ls(dec_clock caller))in*.
assert(Ca:code a=Yi)by exact C.
assert(Handoff:forall operand key,Ya caller operand key ->QJ.entry_call caller get[Var Local operand]account ls rt ->Ya(set_locals op_ls(dec_clock a))(strlit "addr")key).
{ intros operand key Key Call.
exact(YftI a get_optional optional(strlit "addr")key op_ls op_rt Ca(proj2 read_declarations) (YftI caller get account operand key ls rt C(proj1 read_declarations)Key Call)Read). }
destruct Role as[(-> & ->)|(tail& -> & ->)].
- left;exact(Handoff(strlit "sender")sender Sender Entry).
- right;apply(Handoff(strlit "recipient")recipient);[|exact Entry].
exact(YftH en caller _ recipient Code At eq_refl Recipient).
Qed.
End Q2A.
Module QbMg.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import QS0 QT QD4 QU Qan Qah Q62 Q9P Qni QaE QQ QbO Qa9 QfH Qac Qai QdH Q4M Qaf Qaq QJ QbD QY QN Qdm QG Qay Qbx Qak Q2A.
Open Scope N_scope.
Local Abbreviation move:= (Yh guestFn_move_ether).
Local Abbreviation get:= (strlit "get_account").
Local Abbreviation account:= (Yh guestFn_get_account).
Local Example get_declaration:FLOOKUP Yi get=Some([(strlit "addr",One)],(account,One)) /\YeV get=true.
Proof. vm_compute;split;reflexivity. Qed.
Local Opaque evaluate.
Theorem YftL input ctxt initial k en fin outcome lower site args bs pl rows n bo arr tx log builder msg fence first sender recipient:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let start:=set_clock k initial in let R:=fun s=>Ybw s bs pl rows n bo arr tx log builder msg fence first in reached QG.entry_call start move en ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->evaluate(move,en)=(outcome,fin) ->lower<=clock fin ->w2n YG<=w2n bs ->Ya en(strlit "sender")sender ->Ya en(strlit "recipient")recipient ->YcL bs sender ->YcL bs recipient ->YN site get args ->YcQ move en R site get args.
Proof.
intros D start R Root Releases Saved Whole Low Sponge Sender Recipient SenderRange RecipientRange Here s body ls rt r t At Live Enter Run Flow.
assert(Map:mapped start)by(split;[exact(evaluate_decls_functions _ _ _ D)|exact(YQ _ _ _ D)]).
pose proof(path_mapped _ _ _ _ Map Root)as M.
pose proof(YJ _ _(proj1 M)_ _ At)as Code.
destruct(YcN s t get args body ls rt r Code(proj2 get_declaration)Enter Run Flow)as(ret& ->).
pose proof Enter as(vs&Operands&Lookup&Tick).
pose proof(Yak s _ _ _ _ _ _ _ _ Code(proj1 get_declaration)Lookup)as ->.
set(z:=set_locals ls(dec_clock s))in*.
assert(Entered:reached move en account z).
{ refine(reached_child _ _ _ _ _ _ At _).
destruct site;cbn[YN]in Here;try contradiction;destruct Here as[-> ->].
- exact(called_run _ _ _ _ _ _ _ Enter).
- exact(bound_run _ _ _ _ _ _ _ _ _ Enter). }
refine(Yf3W input ctxt initial k move en z t ret bs pl rows n bo arr tx log builder msg fence first D Root Entered(Yeg s z bs pl rows n bo arr tx log builder msg fence first eq_refl eq_refl eq_refl Live)Sponge _ Run).
intros u v value Visit Ready Read.
destruct(YftK en u sender recipient(proj1 M)Visit Sender Recipient)as[From|To].
- exact(Yft4 input ctxt initial k u v value lower bs pl rows n bo arr tx log builder msg fence first sender D(reached_trans _ _ _ _ _ _ Root Visit)Releases Saved(N.le_trans _ _ _ Low(Ya7 _ _ _ _ _ _ _ _ Visit Whole Read))Ready Sponge From SenderRange Read).
- exact(Yft4 input ctxt initial k u v value lower bs pl rows n bo arr tx log builder msg fence first recipient D(reached_trans _ _ _ _ _ _ Root Visit)Releases Saved(N.le_trans _ _ _ Low(Ya7 _ _ _ _ _ _ _ _ Visit Whole Read))Ready Sponge To RecipientRange Read).
Qed.
Theorem YftM input ctxt initial k en fin outcome lower site caller bs pl rows n bo arr tx log builder msg fence first sender recipient:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let start:=set_clock k initial in let R:=fun s=>Ybw s bs pl rows n bo arr tx log builder msg fence first in reached QG.entry_call start move en ->R en ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->evaluate(move,en)=(outcome,fin) ->lower<=clock fin ->w2n YG<=w2n bs ->Ya en(strlit "sender")sender ->Ya en(strlit "recipient")recipient ->YcL bs sender ->YcL bs recipient ->Yal bs tx ->FLOOKUP(globals en)sk_key=Some(ValWord(YD bs)) ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w YbN)) ->reached move en site caller ->Y2E site=true ->R caller.
Proof.
intros D start R Root Live Releases Saved Whole Low Sponge Sender Recipient SenderRange RecipientRange Order Buffer Before After Log Cap At Mark.
assert(Map:mapped start)by(split;[exact(evaluate_decls_functions _ _ _ D)|exact(YQ _ _ _ D)]).
pose proof(proj1 Live)as(hp&old&fresh&warm&Ptr&Align&Hi&BsTx&_).
assert(Range:forall addr,YcL bs addr ->YoB tx addr).
{ intros addr[Older|High];[left;lia|right;exact High]. }
exact(Yfst en caller site bs pl rows n bo arr tx log builder msg fence first sender recipient(path_mapped _ _ _ _ Map Root)Live Sender Recipient(Range _ SenderRange)(Range _ RecipientRange)Order Buffer Before After Log Cap(fun p args Here=>YftL input ctxt initial k en fin outcome lower p args bs pl rows n bo arr tx log builder msg fence first sender recipient D Root Releases Saved Whole Low Sponge Sender Recipient SenderRange RecipientRange Here)At Mark).
Qed.
End QbMg.
Module QbMh.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import QT QU Qan Qah Q9P Qni QaE QQ QbO Qa9 Qai Qaf QJ QN Qdm QG Qay Qbx Q2A.
Open Scope N_scope.
Local Abbreviation move:= (Yh guestFn_move_ether).
Local Abbreviation get:= (strlit "get_account").
Local Abbreviation account:= (Yh guestFn_get_account).
Import QbMg Qod Qaj8 Qwy QaT Qa7 QbMf QaL Qau.
Import Parameters.
Local Opaque evaluate Yi guestAst.
Lemma YftN {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first addr:Ybw s bs pl rows n bo arr tx log builder msg fence first ->YcL bs addr ->account_key_phase true s tx addr.
Proof.
intros(Layout& (Read&_) &Floor&Links) [Older|High];[right|left;exact(conj Read High)].
pose proof Layout as(h&old&fresh&warm&Ptr&Al&Max&BsTx&_).
destruct Read as(hp&row&H&Slot&Ready&Width).
exists hp,row;refine(conj H(conj Slot(conj Ready(conj Width _)))).
unfold Yda3,Y9J,YdAz;left;rewrite Width.
pose proof(Floor(Build_record_table 8 20 24 32)(Yq row) (or_introl eq_refl)(proj2 Slot))as Sep;clear - Older BsTx Sep;lia.
Qed.
Theorem YftO input ctxt initial k en fin outcome lower seen bs pl rows n bo arr tx log builder msg fence first sender recipient:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let start:=set_clock k initial in let R:=fun s=>Ybw s bs pl rows n bo arr tx log builder msg fence first in reached QG.entry_call start move en ->R en ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->evaluate(move,en)=(outcome,fin) ->lower<=clock fin ->w2n YG<=w2n bs ->Ya en(strlit "sender")sender ->Ya en(strlit "recipient")recipient ->YcL bs sender ->YcL bs recipient ->Yal bs tx ->FLOOKUP(globals en)sk_key=Some(ValWord(YD bs)) ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w YbN)) ->reached move en(Yh guestFn_get_account_optional)seen ->exists addr,Yam seen bs pl rows n bo arr tx log builder msg fence first/\ account_key_phase true seen tx addr/\Ya seen(strlit "addr")addr.
Proof.
intros D start R Root Live Releases Saved Whole Low Sponge Sender Recipient SenderRange RecipientRange Order Buffer Before After Log Cap Visit.
assert(Map:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst initial D)|exact(Qah.YQ guestAst(set_structs ctxt(sourceInitialState input))initial D)]).
pose proof(YJ _ _(proj1 Map)_ _ Root)as Code.
apply(YftJ en seen bs pl rows n bo arr tx log builder msg fence first sender Code Visit Sender(proj1 Live)(YftN en bs pl rows n bo arr tx log builder msg fence first sender Live SenderRange)).
intros caller tail At;exists recipient.
split;[exact(YftH en caller _ recipient Code At eq_refl Recipient)|].
pose proof(YftM input ctxt initial k en fin outcome lower _ caller bs pl rows n bo arr tx log builder msg fence first sender recipient D Root Live Releases Saved Whole Low Sponge Sender Recipient SenderRange RecipientRange Order Buffer Before After Log Cap At eq_refl)as Ready.
exact(conj(proj1 Ready)(YftN caller bs pl rows n bo arr tx log builder msg fence first recipient Ready RecipientRange)).
Qed.
End QbMh.
Module QbMi.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qagf QT QbMZ Q62 QaN QQ Qac QdH Qaj Q4M Qaq QJ QbD QY QN Qak.
Open Scope N_scope.
Local Abbreviation move:= (Yh guestFn_move_ether).
Local Abbreviation commit:= (Yh guestFn_modify_state_commit).
Local Abbreviation getter:= (strlit "get_account").
Local Abbreviation recipient_args:= ([Var Local(strlit "recipient")]).
Local Example recipient_suffix_checked:prefix_target YdaU[]move=Some receiver_balance_suffix/\ YdaU receiver_balance_suffix=true/\YN receiver_balance_suffix getter recipient_args.
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Opaque evaluate.
Import QbMX QajG Qbs Qae Qad QcK QfH.
Import alignment.
Local Example move_writer_decls:FLOOKUP Yi(strlit "acct_copy")=Some([(strlit "a",One)],(Yh guestFn_acct_copy,One)) /\ FLOOKUP Yi(strlit "modify_state_commit")=Some([(strlit "addr",One);(strlit "a",One)],(commit,One)) /\ YeV(strlit "acct_copy")=true/\YeV(strlit "modify_state_commit")=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Import QjN Qab.
Local Opaque Yi.
Theorem YftP {F}(en t:state 64 F)(R:state 64 F->Prop)ret:mapped en ->R en -> (forall u v,Yx v=Yx u ->memaddrs v=memaddrs u ->be v=be u ->R u ->R v) -> (forall u,R u ->exists hp,Yn u hp/\aligned 3 hp/\w2n hp<=w2n Yy) -> (forall u v hp top,mapped u ->mapped v ->R u ->table_heap_frame u v hp top ->(forall a,scratchStart<=w2n a ->memory v a=memory u a) ->FLOOKUP(globals v)(strlit "bal_accounts")=FLOOKUP(globals u)(strlit "bal_accounts") ->FLOOKUP(globals v)(strlit "bal_idx_accts")=FLOOKUP(globals u)(strlit "bal_idx_accts") ->R v) -> (forall p args,YN p getter args ->YcQ move en R p getter args) -> (forall u v value,reached move en commit u ->R u ->evaluate(commit,u)=(Some(panSem.Return value),v) ->R v) ->evaluate(move,en)=(Some(panSem.Return ret),t) ->R t.
Proof.
intros M Init Same Heap Carry Read Commit Run.
destruct recipient_suffix_checked as(Check&Mark&Call).
destruct(Yg9 _ _ _ _ Check move en en t ret(reached_root _ _)Run)as(s&last&Path&Found&_&Suffix).
assert(Live:R s).
{ refine(Ydac en s receiver_balance_suffix R M Init Same _ _ Found(orb_true_intro _ _(or_intror Mark))).
- intros p Store x outcome y Site _ StoreRun Flow.
pose proof(fun pre At=>Ydb7 en pre R M Init Same Read At)as Before.
destruct(Ydb8 en x y p outcome M(fun pre At=>Heap _(Before pre At))Store Site StoreRun Flow)as(pre&hp&Entry&Gl&High&Frame).
apply(Carry pre y hp _(path_mapped _ _ _ _ M Entry) (YI _ _ _ _ StoreRun(path_mapped _ _ _ _ M Site)) (Before _ Entry)Frame High);rewrite Gl,FLOOKUP_UPDATE;reflexivity.
- intros p f args Kind Here;unfold transfer_writer in Kind;repeat rewrite orb_true_iff in Kind.
destruct Kind as[[A|A]|A];apply bool_decide_spec in A;subst f;[exact(Read p args Here)| |].
all:intros x b ls rt r y Site Rx Enter Body Flow;pose proof(path_mapped _ _ _ _ M Site)as Mx.
+destruct(YcN x y _ args b ls rt r(proj1 Mx)(proj1(proj2(proj2 move_writer_decls)))Enter Body Flow)as(v& ->).
pose proof Enter as(vs&_&L&_);pose proof(Yak x _ _ _ _ _ _ _ _(proj1 Mx)(proj1 move_writer_decls)L)as ->.
set(u:=set_locals ls(dec_clock x))in*;assert(Ru:R u)by(exact(Same x u eq_refl eq_refl eq_refl Rx)).
destruct(Heap _ Ru)as(h&Ptr&Al&Max).
pose proof(Yfsg u y h v Mx Ptr Al Max Body)as Frame.
destruct(YdTZ u y h v Mx Ptr Max Body)as(_&Span&Gl&Range).
assert(High:forall a,scratchStart<=w2n a ->memory y a=memory u a).
{ intros a A;apply Range;right;change(w2n Yy<=w2n a)in A;lia. }
apply(Carry u y h _ Mx(YI _ _ _ _ Body Mx)Ru Frame High);rewrite Gl,FLOOKUP_UPDATE;reflexivity.
+destruct(YcN x y _ args b ls rt r(proj1 Mx)(proj2(proj2(proj2 move_writer_decls)))Enter Body Flow)as(v& ->).
pose proof Enter as(vs&_&L&_);pose proof(Yak x _ _ _ _ _ _ _ _(proj1 Mx)(proj1(proj2 move_writer_decls))L)as ->.
exact(Commit _ y v(YbI _ _ _ _ _ _ _ _ _ Site Here Enter)(Same x(set_locals ls(dec_clock x))eq_refl eq_refl eq_refl Rx)Body). }
assert(End:R last).
{ refine(Yfsu s last R ret _ Heap Carry(path_mapped _ _ _ _ M Found)Live _ _ Suffix).
- intros u v E;exact(Same u v(f_equal(@Yx F)E)(f_equal(@memaddrs 64 F)E)(f_equal(@be 64 F)E)).
- intros ls rt out v Enter Body;exact(Read _ _ Call s _ ls rt _ out Found Live Enter Body Logic.I).
- intros u out v At;exact(Commit u out v(reached_trans _ _ _ _ _ _ Found At)). }
destruct(Ykm _ _ _ _ _ Path _ _ Suffix)as(done&Back&Frame);rewrite Run in Back;injection Back as<-.
exact(Same last t(f_equal(@Yx F)Frame)(f_equal(@memaddrs 64 F)Frame)(f_equal(@be 64 F)Frame)End).
Qed.
End QbMi.
Module Q94.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import QT QD4 QU Qan Qah Q62 Q9P Qni QaE QQ QbO Qa9 QfH Qac Qai QdH Qaf QJ QN Qdm QG Qay Qbx Qak Q2A.
Open Scope N_scope.
Local Abbreviation move:= (Yh guestFn_move_ether).
Local Abbreviation get:= (strlit "get_account").
Local Abbreviation account:= (Yh guestFn_get_account).
Local Example get_declaration:FLOOKUP Yi get=Some([(strlit "addr",One)],(account,One)) /\YeV get=true.
Proof. vm_compute;split;reflexivity. Qed.
Local Opaque evaluate Yi guestAst.
Import QbMg QbMh QbMi Qvg QcK Qod QbKp QbO Qab.
Import Parameters.
Theorem YftQ input ctxt initial k en fin value lower a bs pl rows n bo arr tx log builder msg fence first sender recipient:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let start:=set_clock k initial in let R:=fun s=>Ybw s bs pl rows n bo arr tx log builder msg fence first in reached QG.entry_call start move en ->R en ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->evaluate(move,en)=(Some(panSem.Return value),fin) ->lower<=clock fin ->w2n YG<=w2n bs ->Ya en(strlit "sender")sender ->Ya en(strlit "recipient")recipient ->YcL bs sender ->YcL bs recipient ->Yal bs tx ->FLOOKUP(globals en)sk_key=Some(ValWord(YD bs)) ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w YbN)) ->scratchStart<=w2n a ->YUv move en a ->R fin/\memory fin a=memory en a.
Proof.
intros D start R Root Live Releases Saved Whole Low Sponge Sender Recipient SenderRange RecipientRange Order Buffer Before After Log Cap High Witness.
assert(Map:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst initial D)|exact(Qah.YQ guestAst(set_structs ctxt(sourceInitialState input))initial D)]).
pose proof(path_mapped _ _ _ _ Map Root)as M.
set(P:=fun x=>R x/\ memory x a=memory en a).
assert(Range:forall addr,YcL bs addr ->YoB tx addr).
{ pose proof(proj1 Live)as(h&old&fresh&warm&Ptr&Al&Max&BsTx&_).
intros addr[Older|Upper];[left;lia|right;exact Upper]. }
apply(YftP en fin P value M(conj Live eq_refl));[| | | | |exact Whole].
- intros x y Same Domain Byte(Tables&Word);split.
+exact(Yeg x y bs pl rows n bo arr tx log builder msg fence first Same Domain Byte Tables).
+now rewrite(f_equal fst Same:memory y=memory x).
- intros x((Tables&_) &_);destruct Tables as(hp&old&fresh&warm&Ptr&Al&Max&_);exists hp;auto.
- intros x y hp top Mx My((Tables&Idx&Floor&Links) &Word)Frame Upper _ _;split.
+exact(Ysn x y bs pl rows n bo arr tx log builder msg fence first hp top Tables Idx Floor Links Frame).
+now rewrite(Upper a High).
- intros site args Here x body ls rt r y At(Tables&Word)Enter Run Flow;split.
+exact(YftL input ctxt initial k en fin _ lower site args bs pl rows n bo arr tx log builder msg fence first sender recipient D Root Releases Saved Whole Low Sponge Sender Recipient SenderRange RecipientRange Here x body ls rt r y At Tables Enter Run Flow).
+pose proof(YJ _ _(proj1 M)_ _ At)as C.
destruct(YcN x y get args body ls rt r C(proj2 get_declaration)Enter Run Flow)as[v ->].
pose proof Enter as(vs&_&Lookup&_);pose proof(Yak x _ _ _ _ _ _ _ _ C(proj1 get_declaration)Lookup)as ->.
assert(Optional:Yfo4 move en a).
{ intros u last rv Seen Read.
destruct(YftO input ctxt initial k en fin _ lower u bs pl rows n bo arr tx log builder msg fence first sender recipient D Root Live Releases Saved Whole Low Sponge Sender Recipient SenderRange RecipientRange Order Buffer Before After Log Cap Seen)as(key&Ready&Phase&Addr).
exact(Yf3F move en u last key rv a bs pl rows n bo arr tx log builder msg fence first M Seen Ready Phase Addr High Witness Read). }
exact(eq_trans(Yfo5 input ctxt initial k move en(set_locals ls(dec_clock x))y v a D Root Optional(YbI _ _ _ _ _ _ _ _ _ At Here Enter)High Run)Word).
- intros u last rv Seen(Ready&Word)Run.
destruct(Yfsr en u last bs pl rows n bo arr tx log builder msg fence first sender recipient rv M Ready Sender Recipient(Range _ SenderRange)(Range _ RecipientRange)Order Buffer Before After Log Cap Seen Run)as(New&Upper).
exact(conj New(eq_trans(Upper a High)Word)).
Qed.
End Q94.
Module Qzj.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QZ QT QU QQ Qac QdD Q5F Qaj Qaq QJ QN.
Local Lemma YftR {F}(s:state 64 F)msg offset value:Ya s(strlit "msg")msg ->memaddrs s(msg+n2w offset)%w ->Yj s msg offset=panSem.Word value ->eval s(panLang.Load One(increment(strlit "msg")(n2w offset)))=Some(ValWord value).
Proof.
intros Msg Domain Cell.
cbn[eval];rewrite(Ybh _ _ _ _ Msg);cbn[ValWord mem_load mem_load_f is_wf_shape].
destruct(classical_dec _);[|contradiction].
unfold Yj in Cell;rewrite Cell;reflexivity.
Qed.
Local Example prologue_move_decl:exists amount,FLOOKUP Yi(strlit "move_ether")=Some([(strlit "sender",One);(strlit "recipient",One);(strlit "amount",amount)], (Yh guestFn_move_ether,One)).
Proof. eexists;vm_compute;reflexivity. Qed.
Theorem Y33 {F}(en caller:state 64 F)site args body ls rt ev msg from dst:mapped en ->reached prologue en site caller ->YN site(strlit "move_ether")args ->FLOOKUP(globals en)(strlit "ev")=Some(ValWord ev) ->memaddrs en(ev+n2w 112)%w ->Yj en ev 112=panSem.Word msg ->memaddrs en(msg+n2w 16)%w ->Yj en msg 16=panSem.Word from ->memaddrs en(msg+n2w 32)%w ->Yj en msg 32=panSem.Word dst ->QJ.entry_call caller(strlit "move_ether")args body ls rt ->let entry:=set_locals ls(dec_clock caller)in body=Yh guestFn_move_ether/\Yx entry=Yx en/\ Ya entry(strlit "sender")from/\Ya entry(strlit "recipient")dst.
Proof.
intros Map At Called Ev Domain Msg FromDomain Sender ToDomain Recipient Enter entry.
pose proof(path_mapped _ _ _ _ Map At)as Mc.
pose proof(YdaK en caller site args(proj1 Map)At Called)as Same.
pose proof(YdaN en caller site args(proj1 Map)At Called)as ->.
assert(Loc:Ya caller(strlit "msg")msg).
{ exact(YdaS en caller site _ msg(proj1 Map)At Called(YYD _ _ _ Ev Domain Msg)). }
assert(Dom:memaddrs caller=memaddrs en)by(rewrite(proj2 Mc),(proj2 Map);reflexivity).
assert(Mem:memory caller=memory en)by exact(f_equal fst Same).
assert(A:eval caller(panLang.Load One(increment(strlit "msg")(n2w 16)))=Some(ValWord from)).
{ apply(YftR _ msg 16);[exact Loc|now rewrite Dom|unfold Yj;now rewrite Mem]. }
assert(B:eval caller(panLang.Load One(increment(strlit "msg")(n2w 32)))=Some(ValWord dst)).
{ apply(YftR _ msg 32);[exact Loc|now rewrite Dom|unfold Yj;now rewrite Mem]. }
destruct Enter as(vs&Args&Lookup&Tick).
change(extra.OPT_MMAP(eval caller)[panLang.Load One(increment(strlit "msg")(n2w 16));panLang.Load One(increment(strlit "msg")(n2w 32));Var Local(strlit "v")]=Some vs)in Args.
cbn[extra.OPT_MMAP]in Args;rewrite A,B in Args.
destruct(eval caller(Var Local(strlit "v")))as[value|]in Args;[injection Args as<-|discriminate].
destruct prologue_move_decl as(amount&Decl).
unfold lookup_code in Lookup;rewrite(proj1 Mc),Decl in Lookup.
lazymatch type of Lookup with context[if ?guard then _ else _]=>destruct guard eqn:Shape in Lookup end.
2:discriminate Lookup.
injection Lookup as<- <- _.
split;[reflexivity|split;[exact Same|]].
unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map].
rewrite !FLOOKUP_FUPDATE_LIST;split;reflexivity.
Qed.
End Qzj.
Module QAl.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QcQ QT QcP QiY Qke QQ QdD Qaf QJ QG.
Open Scope N_scope.
Import Qar1.
Import Qaw QaEf Qah Qw6 Qai Q5W QY.
Theorem YftS input ctxt initial k en s t value a lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let start:=set_clock k initial in YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock t ->reached QG.entry_call start prologue en ->reached prologue en after_block_read s ->scratchStart<=w2n a ->Yek(w2n a)(globals en) ->evaluate(after_block_read,s)=(Some(panSem.Return value),t) ->memory t a=memory s a.
Proof.
intros D start Releases Pairs Low Pro Read Above Order Run.
assert(Map:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst initial D)|exact(YQ _ _ _ D)]).
pose proof(YJ _ _(proj1 Map)_ _ Pro)as Code.
pose proof(Qaw.Yab _ _ _ D)as Base.
pose proof(reached_trans _ _ _ _ _ _ Pro Read)as Visit.
destruct(YdyA en s(w2n a)Code Order Read)as(fp&sp&Fp&Sp&Range).
destruct(YdyB start s Map Base Visit)as(hp&Heap&_&Fit&_).
destruct nibble_global_sources as(Only&Observe&Callees).
assert(Small:64<=scratchStart)by(change(64<=2952790016);lia).
pose proof(Ybnt YQu 64 Small eq_refl _ _ D)as Init.
destruct(Ybns YQu 64 Small Only Observe Callees start Map Base Init after_block_read s Visit)as(buf&Buf&End).
exact(Ydy9 input ctxt initial k s t value buf a hp sp lower D Visit Above Heap Fit Sp(proj2 Range)Releases Pairs Low Buf ltac:(lia)Run).
Qed.
End QAl.
Module QbMj.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QaC Qbf QZ QT QT4 Qb0c Qav Qd8 Qaa QQ QdX Qbb QfH Qac QdH Qab Qaj Qaf Qaq QacZ QJ QrW QaL QUZ QN Qar Qau Qay Qbx QaT Qae Qak Qa0.
Open Scope N_scope.
Local Abbreviation clear_storage:= (Yh guestFn_destroy_storage).
Local Abbreviation table_set:= (Yh guestFn_htab_set).
Local Abbreviation journal_del:= (Yh guestFn_jdel).
Local Abbreviation sk_make:= (Yh guestFn_sk_make).
Local Definition storage_mark_row:=Build_record_table 24 52 56 32.
Theorem YftT {F}(en s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first ret off:mapped en ->Yam s bs pl rows n bo arr tx log builder msg fence first ->reached clear_storage en table_set s ->evaluate(table_set,s)=(Some(panSem.Return ret),t) ->off+8<=72 ->Yj t tx off=Yj s tx off.
Proof.
intros Map Layout Visit Run Fit.
pose proof Layout as(h&past&fresh&warm&Ptr&Al&Hi0&Bs&Tx&Fence&Msg&First&Block&Ts&_&_&_&_&_&Bounds).
destruct(Y2X en s tx(proj1 Map)Visit Ts)as(tab&key&_&Field&T&K&V).
destruct(YzN s bs pl rows n bo arr tx log builder msg fence first storage_mark_row tab Layout ltac:(unfold storage_mark_row;cbn[tx_rows List.In];tauto)Field)as(hp&row&Hp&Hi&Address&_&Ready&Apart).
unfold Yn in Ptr,Hp;rewrite Hp in Ptr;injection Ptr as<-.
assert(Own:YS bs pl rows n bo arr tx log builder fence first tx 72).
{ left;right;split;reflexivity. }
destruct(Bounds tx 72 Own)as(Low&Width&End).
subst tab;unfold Yj.
apply(Yk7 s t hp row key(n2w 1)ret Ready Hp Hi(path_mapped _ _ _ _ Map Visit)T K V Run tx 72);try assumption.
- exact(proj1(YfH _ _)Apart tx 72 Own).
- unfold YA;rewrite Yo by(pose proof(w2n_lt hp);lia);lia.
Qed.
Local Definition clear_callees:=Eval vm_compute in call_closure 5000[](QdX.callees clear_storage).
Local Definition in_clear f:=existsb(fun k=>bool_decide(k=f))clear_callees.
Local Definition mark_call f:=bool_decide(f=strlit "htab_set").
Local Definition key_call f:=bool_decide(f=strlit "sk_make").
Local Definition clear_prefix_call f:=arithmetic_reader 10 f||mark_call f||key_call f.
Local Definition clear_prefix_leaf p:=arithmetic_read_only(arithmetic_reader 10)p.
Local Example clear_prefix_checked:forallb(YaG Yead in_clear)(functions guestAst)=true/\ reached_prefix_check Yead in_clear clear_prefix_leaf clear_prefix_call clear_storage=true.
Proof. vm_compute;split;reflexivity. Qed.
Local Example clear_prefix_decls:FLOOKUP Yi(strlit "htab_set")=Some( [(strlit "t",One);(strlit "key",One);(strlit "value",One)],(table_set,One)) /\ FLOOKUP Yi(strlit "sk_make")=Some([(strlit "addr",One);(strlit "key",One)],(sk_make,One)) /\ YeV(strlit "htab_set")=true/\YeV(strlit "sk_make")=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Opaque evaluate Yi arithmetic_reader arithmetic_read_only.
Theorem YftU {F}(en s:state 64 F)bs pl rows n bo arr tx log builder msg fence first:mapped en ->Yam en bs pl rows n bo arr tx log builder msg fence first ->w2n(YD bs)+64<=w2n tx -> (forall z,reached clear_storage en table_set z ->Yam z bs pl rows n bo arr tx log builder msg fence first) -> (forall z,reached clear_storage en sk_make z ->FLOOKUP(globals z)sk_key=Some(ValWord(YD bs))) ->reached clear_storage en journal_del s ->Yj s tx 32=Yj en tx 32.
Proof.
intros Map Layout Buffer Tables Key Visit.
assert(TxFit:w2n tx+72<=dimword 64).
{ destruct Layout as(hp&xs&ys&zs&Ptr&Align&Hi&Bs&Tx&Fence&Msg&First&_).
pose proof(w2n_lt hp);lia. }
destruct(Yeai en s(proj1 Map)Visit)as(site&caller&At&Mark&Entry).
set(P:=fun z:state 64 F=>Yj z tx 32=Yj en tx 32).
assert(Same:forall u v,Yx v=Yx u ->P u ->P v).
{ intros u v Data Old;unfold P,Yj in*;rewrite(f_equal fst Data:memory v=memory u);exact Old. }
destruct clear_prefix_checked as(Closed&Check).
assert(Before:P caller).
{ refine(reached_prefix_sound Yead in_clear clear_prefix_leaf clear_prefix_call clear_storage en P Same _ _ Closed clear_storage Check en site caller(proj1 Map)(reached_root _ _)eq_refl At Mark).
- intros p Good u out v Seen Live Run _;refine(Same u v _ Live).
exact(YdA _(@Yb2 F 10)p Good u v out(YJ _ _(proj1 Map)_ _ Seen)Run).
- intros p f args Allowed Here u body ls rt out v Seen Live Call Run Flow.
unfold clear_prefix_call in Allowed;repeat rewrite orb_true_iff in Allowed.
pose proof(YJ _ _(proj1 Map)_ _ Seen)as Code.
set(z:=set_locals ls(dec_clock u))in*.
assert(AtBody:reached clear_storage en body z).
{ refine(reached_child _ _ _ _ _ _ Seen _).
destruct p;cbn[YN]in Here;try contradiction;destruct Here as[-> ->].
- exact(called_run _ _ _ _ _ _ _ Call).
- exact(bound_run _ _ _ _ _ _ _ _ _ Call). }
pose proof Call as(vs&Args&Lookup&Tick).
destruct clear_prefix_decls as(SetDecl&KeyDecl&SetQuiet&KeyQuiet).
destruct Allowed as[[Pure|Write]|Make].
+rewrite Code in Lookup;refine(Same u v _ Live).
exact(@Yb2 F 10 f Pure vs body ls rt Lookup z v out Code Run).
+unfold mark_call in Write;apply bool_decide_spec in Write;subst f.
destruct(YcN u v(strlit "htab_set")args body ls rt out Code SetQuiet Call Run Flow)as(ret& ->).
pose proof(Yak u _ _ _ _ _ _ _ _ Code SetDecl Lookup)as ->.
unfold P;rewrite(YftT en z v bs pl rows n bo arr tx log builder msg fence first ret 32 Map(Tables z AtBody)AtBody Run ltac:(lia));exact Live.
+unfold key_call in Make;apply bool_decide_spec in Make;subst f.
destruct(YcN u v(strlit "sk_make")args body ls rt out Code KeyQuiet Call Run Flow)as(ret& ->).
pose proof(Yak u _ _ _ _ _ _ _ _ Code KeyDecl Lookup)as ->.
destruct(YjL z v(YD bs)ret Code(Key z AtBody)ltac:(pose proof(w2n_lt tx);lia)Run)as(_&Words).
unfold P,Yj;rewrite Words.
*exact Live.
*right;rewrite Yo by lia;lia. }
change(Yj(Yl s)tx 32=Yj en tx 32);rewrite Entry;exact Before.
Qed.
End QbMj.
Module QbMk.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QeP QJ Qab Qbf Qaf QN QT.
Open Scope N_scope.
Local Definition set_body:=Yh guestFn_set_account.
Local Definition delete_storage_body:=Yh guestFn_destroy_storage.
Local Definition destroy_body:=Yh guestFn_destroy_account.
Local Definition commit_body:=Yh guestFn_modify_state_commit.
Local Definition account_writes f:bool:=bool_decide(f=strlit "set_account")||bool_decide(f=strlit "destroy_storage").
Local Definition commit_calls f:bool:=account_writes f||bool_decide(f=strlit "destroy_account")||arithmetic_reader 8 f.
Local Example commit_control_checked:checked_frame_control(fun _=>false)account_writes destroy_body=true/\ checked_frame_control(fun _=>false)commit_calls commit_body=true.
Proof. vm_compute;split;reflexivity. Qed.
Local Example commit_leaf_declarations:FLOOKUP Yi(strlit "set_account")=Some([(strlit "addr",One);(strlit "a",One)],(set_body,One)) /\ FLOOKUP Yi(strlit "destroy_storage")=Some([(strlit "addr",One)],(delete_storage_body,One)) /\ FLOOKUP Yi(strlit "destroy_account")=Some([(strlit "addr",One)],(destroy_body,One)).
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Opaque Yi evaluate.
Definition YftV {F} root(start:state 64 F)a:Prop:=forall body s t value, (body=set_body \/body=delete_storage_body) ->reached root start body s ->evaluate(body,s)=(Some(panSem.Return value),t) ->memory t a=memory s a.
Theorem YftW {F} root(start s t:state 64 F)a ret:code start=Yi ->YftV root start a ->reached root start commit_body s ->evaluate(commit_body,s)=(Some(panSem.Return ret),t) ->memory t a=memory s a.
Proof.
intros Code Writes Visit Run.
set(P:=fun u:state 64 F=>memory u a=memory s a).
destruct commit_leaf_declarations as(SetDecl&StorageDecl&DestroyDecl).
assert(Leaf:Yx5 root start P account_writes).
{ intros f vs body ls rt Allowed Lookup u v value At Eval Before.
unfold account_writes in Allowed;apply orb_true_iff in Allowed as[Name|Name];apply bool_decide_spec in Name;subst f;unfold lookup_code in Lookup; [rewrite SetDecl in Lookup|rewrite StorageDecl in Lookup];destruct(_&&_)%bool in Lookup;[injection Lookup as<- _ _|discriminate Lookup|injection Lookup as<- _ _|discriminate Lookup];unfold P in*;change(memory v a=memory s a).
- rewrite(Writes _ _ _ _(or_introl eq_refl)At Eval);exact Before.
- rewrite(Writes _ _ _ _(or_intror eq_refl)At Eval);exact Before. }
assert(Commit:Yx5 root start P commit_calls).
{ intros f vs body ls rt Allowed Lookup u v value At Eval Before.
unfold commit_calls in Allowed;repeat rewrite orb_true_iff in Allowed;destruct Allowed as[[LeafName|Destroy]|Pure].
- exact(Leaf _ _ _ _ _ LeafName Lookup _ _ _ At Eval Before).
- apply bool_decide_spec in Destroy;subst f;unfold lookup_code in Lookup;rewrite DestroyDecl in Lookup.
destruct(_&&_)%bool in Lookup;[injection Lookup as<- _ _|discriminate Lookup].
exact(YNe root start P Code(fun _=>false)account_writes Leaf ltac:(intros p No;discriminate No)destroy_body(proj1 commit_control_checked)u v _ At Eval Logic.I Before).
- pose proof(YJ _ _ Code _ _ At)as Cu.
pose proof(Yb2 8 f Pure vs body ls rt Lookup u v _ Cu Eval)as Same.
unfold P in*;change(memory v a=memory s a).
pose proof(f_equal fst Same)as Mem;change(memory v=memory u)in Mem;rewrite Mem;exact Before. }
exact(YNe root start P Code(fun _=>false)commit_calls Commit ltac:(intros p No;discriminate No)commit_body(proj2 commit_control_checked)s t _ Visit Run Logic.I eq_refl).
Qed.
Import SourceSemantics Parameters.
Local Transparent Yi.
End QbMk.
Module QbMl.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Parameters.
Import Qbf QT QbLc QbMI QbMj Qd8 QaE QQ Qbb Qac Qab Qaf QJ QeP QaL QY QN Qay Qbx QbMk Qad.
Open Scope N_scope.
Local Abbreviation commit:= (Yh guestFn_modify_state_commit).
Local Abbreviation clear_storage:= (Yh guestFn_destroy_storage).
Local Abbreviation set_account:= (Yh guestFn_set_account).
Local Abbreviation table_set:= (Yh guestFn_htab_set).
Local Abbreviation journal_del:= (Yh guestFn_jdel).
Local Abbreviation journal_set:= (Yh guestFn_jset).
Local Abbreviation Yu4:= (Yh guestFn_sk_make).
Definition YftX {F}(s:state 64 F)log:Prop:=FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) /\ FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbN)).
Definition YftY {F}(s:state 64 F)(R:state 64 F->Prop)bs log:Prop:=R s/\(forall z,reached clear_storage s table_set z ->R z) /\ (forall z,reached clear_storage s Yu4 z ->FLOOKUP(globals z)sk_key=Some(ValWord(YD bs))) /\ (forall z,reached clear_storage s journal_del z ->R z/\YftX z log).
Local Definition is_mark f:=bool_decide(f=strlit "htab_set").
Local Definition is_key f:=bool_decide(f=strlit "sk_make").
Local Definition YftZ f:=bool_decide(f=strlit "jdel").
Local Definition is_jset f:=bool_decide(f=strlit "jset").
Local Definition clear_callee f:=arithmetic_reader 10 f||is_mark f||is_key f||YftZ f.
Local Example commit_high_control:checked_frame_control(fun _=>false)clear_callee clear_storage=true/\ checked_frame_control(fun _=>false)is_jset set_account=true.
Proof. vm_compute;split;reflexivity. Qed.
Local Example commit_high_decls:FLOOKUP Yi(strlit "htab_set")=Some( [(strlit "t",One);(strlit "key",One);(strlit "value",One)],(table_set,One)) /\ FLOOKUP Yi(strlit "sk_make")=Some([(strlit "addr",One);(strlit "key",One)],(Yu4,One)) /\ FLOOKUP Yi(strlit "jdel")=Some([(strlit "t",One);(strlit "key",One)],(journal_del,One)) /\ FLOOKUP Yi(strlit "jset")=Some( [(strlit "t",One);(strlit "key",One);(strlit "value",One)],(journal_set,One)).
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Opaque evaluate Yi arithmetic_reader.
Theorem Yfta {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first ret a:let R:=fun state=>Yam state bs pl rows n bo arr tx log builder msg fence first in mapped s ->YftY s R bs log ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->w2n(YD bs)+64<=w2n tx ->scratchStart<=w2n a ->evaluate(clear_storage,s)=(Some(panSem.Return ret),t) ->memory t a=memory s a.
Proof.
intros R Map(Layout&Marks&Key&Deletes)Before After Buffer High Run.
pose proof Layout as(hp&xs&ys&zs&H&Al&Hi&Bs&Tx&Fence&Msg&First&_&Ts&_).
set(P:=fun u:state 64 F=>memory u a=memory s a).
destruct commit_high_decls as(SetDecl&KeyDecl&DeleteDecl&_).
assert(Callees:Yx5 clear_storage s P clear_callee).
{ intros f vs body ls sh Allowed Lookup u v value Visit Eval Keep.
unfold clear_callee in Allowed;repeat rewrite orb_true_iff in Allowed.
destruct Allowed as[[[Pure|Mark]|Make]|Delete].
- pose proof(YJ _ _(proj1 Map)_ _ Visit)as Code.
pose proof(@Yb2 F 10 f Pure vs body ls sh Lookup u v _ Code Eval)as Same.
change(memory v a=memory s a);rewrite(f_equal fst Same:memory v=memory u);exact Keep.
- unfold is_mark in Mark;apply bool_decide_spec in Mark;subst f.
unfold lookup_code in Lookup;rewrite SetDecl in Lookup.
lazymatch type of Lookup with context[if ?guard then _ else _]=>destruct guard in Lookup end; [injection Lookup as<- _ _|discriminate Lookup].
change(memory v a=memory s a).
rewrite(Yfs6 s u v bs pl rows n bo arr tx log builder msg fence first value a Map(Marks u Visit)Visit Eval High);exact Keep.
- unfold is_key in Make;apply bool_decide_spec in Make;subst f.
unfold lookup_code in Lookup;rewrite KeyDecl in Lookup.
lazymatch type of Lookup with context[if ?guard then _ else _]=>destruct guard in Lookup end; [injection Lookup as<- _ _|discriminate Lookup].
pose proof(YJ _ _(proj1 Map)_ _ Visit)as Code.
destruct(YjL u v(YD bs)value Code(Key u Visit)ltac:(pose proof(w2n_lt hp);lia)Eval)as(_&Words).
change(memory v a=memory s a);rewrite Words;[exact Keep|right;change scratchStart with(w2n Yy)in High;lia].
- unfold YftZ in Delete;apply bool_decide_spec in Delete;subst f.
unfold lookup_code in Lookup;rewrite DeleteDecl in Lookup.
lazymatch type of Lookup with context[if ?guard then _ else _]=>destruct guard in Lookup end; [injection Lookup as<- _ _|discriminate Lookup].
destruct(Deletes u Visit)as(Tables&Log&Cap).
pose proof(YftU s u bs pl rows n bo arr tx log builder msg fence first Map Layout Buffer Marks Key Visit)as Outer.
change(memory v a=memory s a).
rewrite(Yfs7 s u v bs pl rows n bo arr tx log builder msg fence first value a Map Tables Ts Outer Before After Log Cap Visit Eval High);exact Keep. }
exact(YNe clear_storage s P(proj1 Map)(fun _=>false)clear_callee Callees ltac:(intros p No;discriminate No)clear_storage(proj1 commit_high_control)s t _(reached_root _ _)Run Logic.I eq_refl).
Qed.
Definition Yftb {F}(en:state 64 F)(R:state 64 F->Prop)bs log:Prop:= (forall u,reached commit en journal_set u ->R u/\YftX u log) /\ (forall u,reached commit en clear_storage u ->YftY u R bs log).
Theorem Yftc {F}(en t:state 64 F)bs pl rows n bo arr tx log builder msg fence first ret a:let R:=fun state=>Yam state bs pl rows n bo arr tx log builder msg fence first in mapped en ->Yftb en R bs log ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->w2n(YD bs)+64<=w2n tx ->scratchStart<=w2n a ->evaluate(commit,en)=(Some(panSem.Return ret),t) ->memory t a=memory en a.
Proof.
intros R Map(Journal&Clear)Before After Buffer High Run.
refine(YftW commit en en t a ret(proj1 Map)_(reached_root _ _)Run).
intros body u v value[->| ->]Visit Eval.
- set(P:=fun z:state 64 F=>memory z a=memory u a).
assert(Setter:Yx5 set_account u P is_jset).
{ intros f vs p ls rt Allowed Lookup s z rv At Run' Keep.
unfold is_jset in Allowed;apply bool_decide_spec in Allowed;subst f.
unfold lookup_code in Lookup;rewrite(proj2(proj2(proj2 commit_high_decls)))in Lookup.
lazymatch type of Lookup with context[if ?guard then _ else _]=>destruct guard in Lookup end; [injection Lookup as<- _ _|discriminate Lookup].
pose proof(reached_trans _ _ _ _ _ _ Visit At)as Within.
destruct(Journal s Within)as(Tables&Log&Cap).
change(memory z a=memory u a).
rewrite(Yfq7 en s z bs pl rows n bo arr tx log builder msg fence first rv a Map Tables Before After Log Cap Within Run' High);exact Keep. }
exact(YNe set_account u P(YJ _ _(proj1 Map)_ _ Visit) (fun _=>false)is_jset Setter ltac:(intros p No;discriminate No)set_account(proj2 commit_high_control)u v _(reached_root _ _)Eval Logic.I eq_refl).
- exact(Yfta u v bs pl rows n bo arr tx log builder msg fence first value a(path_mapped _ _ _ _ Map Visit)(Clear u Visit)Before After Buffer High Eval).
Qed.
End QbMl.
Module Qdy.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QT QcP QU Qah QbMl QaE QQ QbO QbB0 Qod Qac Qai QjS QdD QAl Qaf Qaq QJ QaL Qay QY QN QG Qak QbKp.
Open Scope N_scope.
Local Abbreviation move_body:= (Yh guestFn_move_ether).
Local Abbreviation optional_body:= (Yh guestFn_get_account_optional).
Local Abbreviation commit:= (Yh guestFn_modify_state_commit).
Definition Yftd {F}(en:state 64 F):Prop:= (forall s t value,reached move_body en commit s ->evaluate(commit,s)=(Some(panSem.Return value),t) ->exists bs pl rows n bo arr tx log builder msg fence first,Yftb s(fun z=>Yam z bs pl rows n bo arr tx log builder msg fence first)bs log/\ w2n bs+80<=w2n log/\w2n log+YP<=w2n tx/\w2n(YD bs)+64<=w2n tx) /\ (forall s t value,reached move_body en optional_body s ->evaluate(optional_body,s)=(Some(panSem.Return value),t) ->exists key bs pl rows n bo arr tx log builder msg fence first,Yam s bs pl rows n bo arr tx log builder msg fence first/\ account_key_phase true s tx key/\Ya s(strlit "addr")key).
Definition Yfte {F}(en:state 64 F):Prop:=forall move,reached prologue en move_body move ->Yftd move.
Local Example prologue_move_decl:exists amount,FLOOKUP Yi(strlit "move_ether")=Some([(strlit "sender",One);(strlit "recipient",One);(strlit "amount",amount)],(move_body,One)).
Proof. eexists;vm_compute;reflexivity. Qed.
Theorem Yftf input ctxt initial k en r fin a lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let start:=set_clock k initial in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start prologue en ->evaluate(prologue,en)=(r,fin) ->lower<=clock fin ->scratchStart<=w2n a ->Yek(w2n a)(globals en) ->Yfte en ->YfAP start en a.
Proof.
intros D start Earlier Saved Pro Whole Low Above Order Rows site s args body ls rt At Called Entry Global.
assert(Map:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst initial D)|exact(YQ _ _ _ D)]).
pose proof(YJ _ _(proj1 Map)_ _ Pro)as Code.
destruct prologue_move_decl as(amount&Decl).
pose proof Entry as(vs&Args&Look&Tick).
pose proof(Yak s _ _ _ _ _ _ _ _(YJ _ _ Code _ _ At)Decl Look)as ->.
set(move:=set_locals ls(dec_clock s))in*.
assert(Within:reached prologue en move_body move).
{ refine(reached_child _ _ _ _ _ _ At _).
destruct site;cbn[YN]in Called;try contradiction;destruct Called as[-> ->].
- exact(called_run _ _ _ _ _ _ _ Entry).
- exact(bound_run _ _ _ _ _ _ _ _ _ Entry). }
pose proof(path_mapped _ _ _ _ Map Global)as Mm.
destruct(Rows move Within)as(Commit&Optional).
assert(Witness:YUv move_body move a).
{ intros u v value Visit Run.
pose proof(reached_trans _ _ _ _ _ _ Within Visit)as Actual.
pose proof(Ya7 _ _ _ _ _ _ _ _ Actual Whole Run)as Time.
exact(YftS input ctxt initial k en u v value a lower D Earlier Saved ltac:(lia)Pro Actual Above Order Run). }
intros fn u v value[->| ->]Visit Run.
- refine(Yfo5 input ctxt initial k move_body move u v value a D Global _ Visit Above Run).
intros entry last result ReadAt Eval.
destruct(Optional entry last result ReadAt Eval)as(key&bs&pl&rows&n&bo&arr&tx&log&builder&msg&fence&first&Tables&Phase&Addr).
exact(Yf3F move_body move entry last key result a bs pl rows n bo arr tx log builder msg fence first Mm ReadAt Tables Phase Addr Above Witness Eval).
- destruct(Commit u v value Visit Run)as(bs&pl&rows&n&bo&arr&tx&log&builder&msg&fence&first&Layout&Before&After&Buffer).
exact(Yftc u v bs pl rows n bo arr tx log builder msg fence first value a(path_mapped _ _ _ _ Mm Visit)Layout Before After Buffer Above Run).
Qed.
End Qdy.
Module Q9Q.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QZ QT QU Qav Qam QcX Qbo QdX QjS QdD Qaq QJ QbG QN.
Open Scope N_scope.
Local Definition move_site(p:prog 64):bool:=match p with panLang.Call _ f _|DecCall _ _ f _ _=>bool_decide(f=strlit "move_ether")|_=>false end.
Local Definition dispatch_callees:=Eval vm_compute in call_closure 5000[](QdX.callees Yk5).
Local Definition dispatch_name f:=existsb(fun k=>bool_decide(k=f))dispatch_callees.
Local Example no_move_away_from_transfer_branch:forallb(YaG move_site dispatch_name)(functions guestAst)=true/\ excludes_site move_site dispatch_name Yk5=true.
Proof. vm_compute;split;reflexivity. Qed.
Local Example prologue_shape:prologue=Seq panLang.Skip(Dec(strlit "msg")One(Ybb(strlit "ev")112)(Seq Yvw Yk5)).
Proof. reflexivity. Qed.
Local Definition transfer_guard:exp 64:=Cmp asm.NotEqual(panLang.Load One(QU.increment(strlit "msg")(n2w 136)))(Const(n2w 0)).
Local Definition guarded_transfer:=match Yvw with If _ p _=>p|_=>panLang.Skip end.
Local Example prologue_prefix_shape:Yvw=If transfer_guard guarded_transfer panLang.Skip.
Proof. reflexivity. Qed.
Local Opaque evaluate Yi.
Local Lemma zero_transfer_guard {F}(en:state 64 F)msg:memaddrs en(msg+n2w 136)%w ->Yj en msg 136=Word(n2w 0) ->eval(YD1 en msg)transfer_guard=Some(ValWord(n2w 0)).
Proof.
intros Domain Zero;set(s:=YD1 en msg).
pose proof(Ybh s(strlit "msg")msg(n2w 136)eq_refl)as Addr.
pose proof(YMI s _ _ _ Addr Domain Zero)as Read.
unfold transfer_guard;change(match eval s(panLang.Load One(QU.increment(strlit "msg")(n2w 136)))with Some(Val(Word w))=>Some(ValWord(if asm.word_cmp asm.NotEqual w(n2w 0)then n2w 1 else n2w 0)) |_=>None end=Some(ValWord(n2w 0):v 64)).
rewrite Read;reflexivity.
Qed.
Theorem Yftg {F}(en caller:state 64 F)site args ev msg:code en=Yi ->FLOOKUP(globals en)(strlit "ev")=Some(ValWord ev) ->memaddrs en(ev+n2w 112)%w ->Yj en ev 112=Word msg ->memaddrs en(msg+n2w 136)%w ->Yj en msg 136=Word(n2w 0) ->reached prologue en site caller ->YN site(strlit "move_ether")args ->False.
Proof.
intros Code Ev Domain Message DomainFlag Zero Visit Call.
assert(Move:move_site site=true).
{ destruct site;cbn[YN]in Call;try contradiction;destruct Call as[-> ->];reflexivity. }
destruct no_move_away_from_transfer_branch as(Closed&Dispatch).
rewrite prologue_shape in Visit.
destruct(Ya4 _ _ _ _ Visit)as[(<- & <-)|(body&mid&Step&Rest)];[discriminate Move|].
destruct(seq_child_cases _ _ _ _ _ Step)as[(-> & ->)|(-> &First)].
{ pose proof(YaS move_site dispatch_name Closed panLang.Skip en site caller Code eq_refl Rest)as No.
congruence. }
rewrite evaluate_eqn in First;injection First as<-.
destruct(Ya4 _ _ _ _ Rest)as[(<- & <-)|(body&entry&Step' &Rest')];[discriminate Move|].
pose proof(YYD en ev msg Ev Domain Message)as LoadValue.
inversion Step';subst.
match goal with Eq:eval en(Ybb _ _)=Some _|-_=>rewrite LoadValue in Eq;injection Eq as<- end.
set(s:=YD1 en msg)in*.
destruct(Ya4 _ _ _ _ Rest')as[(<- & <-)|(body&at_body&Edge&Within)];[discriminate Move|].
destruct(seq_child_cases _ _ _ _ _ Edge)as[(-> & ->)|(-> &Before)].
- rewrite prologue_prefix_shape in Within.
destruct(Ya4 _ _ _ _ Within)as[(<- & <-)|(body&selected&Branch&After)];[discriminate Move|].
inversion Branch;subst.
pose proof(zero_transfer_guard en msg DomainFlag Zero)as Off.
change(eval s transfer_guard=Some(ValWord(n2w 0)))in Off.
match goal with Tested:eval _ _=Some(ValWord ?w)|-_=>is_var w;change(eval s transfer_guard=Some(ValWord w))in Tested;rewrite Off in Tested;injection Tested as<- end.
change(reached panLang.Skip s site caller)in After.
pose proof(YaS move_site dispatch_name Closed panLang.Skip s site caller Code eq_refl After)as No.
congruence.
- pose proof(eq_trans(evaluate_code_invariant _ _ _ _ Before)Code)as Dcode.
pose proof(YaS move_site dispatch_name Closed Yk5 at_body site caller Dcode Dispatch Within)as No.
congruence.
Qed.
End Q9Q.
Module QbMm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qjt Qjd QFK QZE Qxe Qao QJ QN QT.
Open Scope N_scope.
Local Example Yfth:FLOOKUP Yi(strlit "set_delegation")=Some([],(Ycy,One)).
Proof. vm_compute;reflexivity. Qed.
End QbMm.
Module Q3G.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QT Qao Qob QJ Qab.
Open Scope N_scope.
Import Qjd Qjt.
Import Qng QjS QcP.
Definition Yfti {F}(en:state 64 F):=forall a,scratchStart<=w2n a ->Yek(w2n a)(globals en) ->Yxs en a.
End Q3G.
Module QlV.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import QT QU Q9P QQ QbO Qac Qaq QJ QN QG Q2A.
Open Scope N_scope.
Local Abbreviation move:= (Yh guestFn_move_ether).
Local Abbreviation get:= (strlit "get_account").
Local Abbreviation account:= (Yh guestFn_get_account).
Import Q94 QZ Qao Qbn QaG QdD QjS QcK.
Import Parameters.
Local Opaque evaluate Yi guestAst.
Import extra.
Import Qab QS8 Q5F.
Local Lemma loaded_transfer_domains {F}(en caller:state 64 F)site args body ls rt ev msg:mapped en ->YE en ev ->YH ev ->Yj en ev 112=panSem.Word msg ->reached prologue en site caller ->YN site(strlit "move_ether")args ->QJ.entry_call caller(strlit "move_ether")args body ls rt ->memaddrs en(msg+n2w 16)%w/\memaddrs en(msg+n2w 32)%w.
Proof.
intros M E Fr Cell At Here(vs&Args&_).
pose proof(YdaS en caller site args msg(proj1 M)At Here(YYD en ev msg E(Ycm en ev 112 M Fr ltac:(lia)eq_refl)Cell))as Msg.
rewrite(YdaN en caller site args(proj1 M)At Here)in Args.
change(extra.OPT_MMAP(eval caller)[panLang.Load One(increment(strlit "msg")(n2w 16));panLang.Load One(increment(strlit "msg")(n2w 32));Var Local(strlit "v")]=Some vs)in Args.
cbn[extra.OPT_MMAP]in Args.
destruct(eval caller(panLang.Load One(increment(strlit "msg")(n2w 16))))as[from|]eqn:A;[|discriminate].
destruct(eval caller(panLang.Load One(increment(strlit "msg")(n2w 32))))as[to|]eqn:B;[|discriminate].
rewrite(proj2 M),<-(proj2(path_mapped _ _ _ _ M At));split; [exact(YdoN caller _ _ from(Ybh _ _ _ _ Msg)A) |exact(YdoN caller _ _ to(Ybh _ _ _ _ Msg)B)].
Qed.
Import Q1p.
End QlV.
Module QbMn.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QJ QT Qdm.
Open Scope N_scope.
Local Opaque evaluate.
Import QJ QT Qdm QbMG QbJ2 Qxe QaT.
Definition Yftj {F}(en:state 64 F):=exists bs pl rows n bo arr tx log builder msg fence first,Ybw en bs pl rows n bo arr tx log builder msg fence first/\ FLOOKUP(globals en)(strlit "journal")=Some(ValWord log).
End QbMn.
Module QbMo.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QbJ2 QbIj Qxe QcK Qo0 SiteEm SiteTracker Qch QJ QT Qnr.
Open Scope N_scope.
Local Opaque evaluate.
Import QbJ4.
Import QbMG QbIg Qnr.
Definition Yftk(p:prog 64):=match p with|panLang.Call _ f xs|DecCall _ _ f xs _=>match xs with|panLang.Load One(Op asm.Add[Var Global g;Const off])::_=>bool_decide(f=strlit "htab_set") &&bool_decide(g=strlit "ts") &&(w2n off=?24) |_=>false end|_=>false end.
Example destruction_mark_scope:forallb(fun p=>negb(Yftk p))(subs Ycy)=true/\ forallb(fun g=>bool_decide(g=strlit "destroy_storage") ||forallb(fun p=>negb(Yftk p))(subs(bodyof g)))YQP=true.
Proof. vm_compute;split;reflexivity. Qed.
End QbMo.
Module QbMp.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QsM Qce Qa8 Qbg QaV Qdh Qag QG Qaf QJ QT QN QY Qay Qbx.
Open Scope N_scope.
Local Opaque evaluate.
Import Qxe QCN.
Example delegation_requires_initialized_tables:Yft Yd7 ProofBatch0087.QsM.Y3x ProofBatch0087.QsM.YfhV Ycy=false.
Proof. vm_compute;reflexivity. Qed.
Theorem Yftl input ctxt s0 k en p u bs tx:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Ycy en ->reached Ycy en p u ->FLOOKUP(globals u)(strlit "bs")=Some(ValWord bs) ->FLOOKUP(globals u)(strlit "ts")=Some(ValWord tx) ->w2n bs+80<=w2n tx ->FLOOKUP(globals u)sk_key=Some(ValWord(YD bs)) /\w2n(YD bs)+64<=w2n tx.
Proof.
intros D start Root Local Bs Ts Pos;assert(C:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct ProofBatch0087.QsM.journal_entry_checks as(_&_&_&Closed&Good).
destruct(Yfz _ _ _ Closed _ _ _ _ C Good delegation_requires_initialized_tables Root)as(q&st&Q&At&Path).
pose proof(Yc3 Yd7 _ _ _ _ C At Q)as In;rewrite unique_initialized_tail in In;destruct In as[<-|[]].
pose proof(reached_trans _ _ _ _ _ _ Path Local)as Full.
destruct(YBH input ctxt s0 k st p u bs tx D At Full Bs Ts Pos)as(log&Lo&Hi&_).
destruct(initialized_block_key_address input ctxt s0 k st D At)as(base&BG&Key).
pose proof(YJ _ _ C _ _ At)as Cs.
destruct initialized_tail_checked as(_&_&_&_&Stable&Keeps&_).
rewrite(proj2(Yaj _ _(proj1 block_pointer_after_init)_ _ _ _ Cs(proj2 block_pointer_after_init)Full)),BG in Bs;injection Bs as<-.
rewrite(proj2(Yaj _ _ Keeps _ _ _ _ Cs Stable Full));split;[exact Key|lia].
Qed.
End QbMp.
Module QbMq.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaN QeN Qac Qbf QJ QN QT SiteTracker QqW QQv QQ Qbb Qae.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst arithmetic_reader arithmetic_read_only.
Import Qp6 QbLQ Qau Qo9 QbIg Qaq QaQ Qoq Qae Qnr Qa0 QbA Qaa Qar QZ QaK Qac QaT Qbs Qat.
Local Abbreviation getcode:=(Yh guestFn_get_code).
Theorem Yftm {F}(s u:state 64 F)q args buf bs tx msg fence first owns bytes b ls rt:mapped s ->YZ s bs tx msg fence first owns ->owns buf bytes ->52<=bytes ->FLOOKUP(globals s)(strlit "sk_buf")=Some(ValWord buf) ->w2n buf+52<=w2n tx ->lreach getcode s q u ->YN q(strlit "htab_set")args ->QJ.entry_call u(strlit "htab_set")args b ls rt ->exists hp r,YIb(set_locals ls(dec_clock u))hp r.
Proof.
intros M Tables O Len Sk Gap At Here Enter.
destruct(YfpW s u q args buf M Sk ltac:(pose proof(w2n_lt tx);lia)At Here)as(-> &K&G&D&B&Write).
destruct Here as(_& <-).
destruct Tables as(hp&os&fs&ws&H&Al&Cap&_&Room&_&_&_&_&Ts&_&Tx&_&Rows&_).
set(spec:=Build_record_table 40 52 56 8).
assert(I:List.In spec tx_rows)by(cbn;tauto).
destruct(Ybo s tx _ _ spec Tx I)as(pre&target&post&Where& (Slot&_)).
assert(T:List.In target((os++fs)++ws))by(apply List.in_or_app;left;apply List.in_or_app;right;rewrite Where;apply List.in_or_app;right;now left).
destruct(proj1 Rows target T)as((Base&Width&Wide&Live) &Away).
assert(SlotU:Yao u tx 40(Yq target)).
{ destruct Slot as(Dom&Cell);split;[now rewrite D|]. unfold Yj;rewrite Write;[exact Cell|right;rewrite Yo by(pose proof(w2n_lt fence);lia);lia]. }
pose proof(path_mapped _ _ _ _ M(Yaa _ _ _ _ At))as Mu.
destruct(Yds u _ _ b ls rt _ _ _ 0%nat(strlit "t")(YcPd(strlit "ts")40) (proj1 Mu)Enter Yfgx eq_refl eq_refl)as(tab&_&Rd&Tab).
rewrite(Y8r u(strlit "ts")tx 40 _ ltac:(rewrite G;exact Ts)SlotU)in Rd;injection Rd as<-.
exists hp,target;split;[exact Mu|split;[exact Tab|split;[change(Yn u hp);unfold Yn;now rewrite G|split;[exact Cap|]]]].
split;[exact Base|split;[exact Width|split;[exact Wide|]]].
apply(Yl6 s _ hp hp _ _ _(table_lanes target)_ Live(N.le_refl _)Width eq_refl);[exact D|exact B|].
intros c n a Seg Cell;apply Write;specialize(Away buf bytes c n O Seg);unfold YA in Cell;unfold YU in Away;lia.
Qed.
End QbMq.
Module QbMr.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QG QJ QQ QT Qaq Qay Qah.
Open Scope N_scope.
Local Opaque evaluate.
Import Qxe.
Import QbMp QbLV QbMq Qac Qnr Qam QaQ SiteTracker.
Definition Yftn {F}(en:state 64 F):=forall u,reached Ycy en(Yh guestFn_get_code)u ->exists bs tx msg fence first owns bytes,YZ u bs tx msg fence first owns/\ owns(YD bs)bytes/\52<=bytes.
Theorem Yfto input ctxt s0 k en site s key value b ls rt:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Ycy en ->Yftn en ->reached Ycy en site s ->YN site(strlit "htab_set")[Ybb(strlit "ts")40;key;value] ->QJ.entry_call s(strlit "htab_set")[Ybb(strlit "ts")40;key;value]b ls rt ->exists hp row,YIb(set_locals ls(dec_clock s))hp row.
Proof.
intros D start Root Rows At Here Enter.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ M Root)as Me.
assert(Mark:Yfpe site=true)by(destruct site;cbn[YN]in Here;try contradiction;destruct Here as[-> ->];reflexivity).
destruct(Yfpf Yfpe en s site(proj1 delegated_code_check)(proj2 delegated_code_check)(proj1 Me)At Mark)as(u&Prior&Path).
destruct(Rows u Prior)as(bs&tx&msg&fence&first&owns&len&Tables&O&Fit).
pose proof Tables as(hp&os&fs&ws&_&_&_&Pos&_&_&_&_&Bs&Ts&_).
destruct(Yftl input ctxt s0 k en _ u bs tx D Root Prior Bs Ts Pos)as(Sk&End).
exact(Yftm u s site _(YD bs)bs tx msg fence first owns len b ls rt(path_mapped _ _ _ _ Me Prior)Tables O Fit Sk ltac:(lia)Path Here Enter).
Qed.
End QbMr.
Module QbMs.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QbMB QbJo QbJC Qam QbMn QbMG QbJ9 QbJ4 QbIj QbIl Qxe QbIr QJ Qaq QG QaQ QaE QT.
Open Scope N_scope.
Local Opaque evaluate.
Import QbMr.
Definition Yftp {F}(en:state 64 F)(needs_row:exp 64->Prop):=forall site s x key value b ls rt,reached Ycy en site s ->YN site(strlit "htab_set")[x;key;value] ->YfiF site=false ->Yfh9 site=false ->YfhJ site=false ->QJ.entry_call s(strlit "htab_set")[x;key;value]b ls rt ->Yfic site=false ->x<>Ybb(strlit "ts")24 ->x<>Ybb(strlit "ev")168 ->needs_row x ->YfiX s(set_locals ls(dec_clock s))x.
Definition Yftq {F}(en:state 64 F):= (forall u,reached Ycy en(YMt false)u ->exists bs tx msg fence first owns log,YZ u bs tx msg fence first owns/\ owns log YP/\FLOOKUP(globals u)(strlit "journal")=Some(ValWord log)) /\ (forall writer,reached Ycy en(Yh guestFn_destroy_storage)writer ->Yftj writer) /\ Yfkj en/\YfrL en/\ (Yftp en(fun _=>True) \/Yftn en/\Yftp en(fun x=>x<>Ybb(strlit "ts")40)).
Import SourceSemantics Parameters.
End QbMs.
Module QbMt.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qam QbMG QbJ4 Qxe QJ QaQ QT QN.
Open Scope N_scope.
Local Opaque evaluate.
Import QbLO QbMs QbJ6 Qxw SiteTracker Qch.
Definition Yftr {F}(en:state 64 F):=forall g u,In g YfpN ->reached Ycy en(bodyof g)u ->exists bs tx msg fence first owns,YZ u bs tx msg fence first owns.
Theorem Yfts {F}(en:state 64 F):code en=Yi ->Yftr en ->Yftp en(fun x=>x<>Ybb(strlit "ts")40).
Proof.
intros C Rows site s x key val b ls rt V Here Fw S R Enter Pair NotStorage NotWarm NotCode.
destruct(YfiP en s site _ C V Here Fw S R)as(y&k&v& [= <- <- <-] &Cases).
assert(Handles:x=Ybb(strlit "bs")72 \/x=Ybb(strlit "ts")8).
{ destruct Cases as[->|[->|[A|[A|[A|[A|A]]]]]];try tauto;destruct site;try contradiction;destruct Here as[-> ->];discriminate Pair. }
assert(Mark:account_mark site=true)by(destruct Handles as[->| ->];destruct site;try contradiction;destruct Here as[-> ->];reflexivity).
destruct(YfpQ en s site C V Mark)as(g&Member&At).
destruct(Rows g s Member At)as(bs&tx&msg&fence&first&owns&Tables).
pose proof Tables as(hp&os&fs&ws&H&A&Cap&_).
assert(T:YZ(set_locals ls(dec_clock s))bs tx msg fence first owns).
{ apply(YF7 s(set_locals ls(dec_clock s))bs tx msg fence first hp hp owns Tables H H A ltac:(lia));reflexivity. }
destruct Handles as[->| ->];exists bs,tx,msg,fence,first,owns;split;[exact T|discriminate|exact T|discriminate].
Qed.
End QbMt.
Module QbMu.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qbg QbIj QbIn QbLO Qxe Q7X QJ QN QT Qch SiteTracker.
Import QbLP QbJo.
Definition warm_body_mark(p:prog 64):=match p with Seq a _=>Yfkk a|_=>false end.
Example warm_gate_checks:forallb(cut_entry YfpR warm_body_mark YfpT)(functions guestAst)=true/\ Yft YfpR warm_body_mark YfpT Ycy=true/\ Yft YfpR warm_body_mark YfpT(Yh guestFn_warm_address)=false.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem Yftt {F}(en e:state 64 F):code en=Yi ->reached Ycy en(Yh guestFn_warm_address)e ->exists gate,lreach Ycy en Yj5 gate/\reached Yj5 gate(Yh guestFn_warm_address)e.
Proof.
intros C At;destruct warm_gate_checks as(Closed&Init&Bad).
destruct(Yfz _ _ _ Closed _ _ _ _ C Init Bad At)as(q&gate&On&Pre&Post).
destruct reader_gate_checks as(_&_&_&_&Lex&Unique).
pose proof(YfhB YfpR en gate q Lex C Pre On)as Path.
assert(InQ:In q(filter YfpR(subs Ycy)))by(apply filter_In;split;[exact(lreach_sub _ _ _ _ Path)|exact On]).
rewrite Unique in InQ;destruct InQ as[<-|[]];exists gate;auto.
Qed.
End QbMu.
Module QbMv.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import QSM Qxe QbLO QaC Qat QaQ QJ SiteTracker QT.
Open Scope N_scope.
Import QcK Qad QaI QZ QlZ QbJ8 Qaxc QaC Qau QbA Qlf Qae QaL QaG QaT.
Lemma Yftu {F}(e:state 64 F)bs tx msg fence first owns child:YZ e bs tx msg fence first owns ->Ydq e child msg ->exists hp row,Yn e hp/\w2n hp<=w2n Yy/\YE e child/\Yj e child 168=Word(Yq row) /\ Ybj e hp row/\Yau owns row.
Proof.
intros Cat(tab&Ev&Slot&Cell).
pose proof Cat as(h&os&fs&ws&_&_&_&_&_&_&_&_&_&_&_&_&Warm&_).
destruct(Ybo _ _ _ _ _ Warm ltac:(left;reflexivity))as(pre&item&post&Eq& ((Dom&Field) &_)).
change(Yj e msg 152=Word(Yq item))in Field;rewrite Cell in Field;injection Field as Id.
assert(Member:YeJN e bs tx msg tab).
{ exists msg,message_access_rows,(Build_record_table 152 20 24 4);split;[right;right;auto|split;[now left|exact(conj Dom Cell)]]. }
destruct(YfiU e bs tx msg fence first owns tab Cat Member)as(hp&row&H&Max& <- &Ready&Apart).
exists hp,row;auto 8.
Qed.
End QbMv.
Module QWu.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import SourceSemantics Parameters.
Import Qau Qa7 Qlf Qae QJ Q6q QT.
Import extra.
Import panLang.
Import panSem panProps.
Import lemmas.
Import QT Qae Qab QJ Qau QiQ.
Import alignment.
Import words.
Import QT QJ QaN Qc4 ProtectedGlobal.
Import Parameters.
Import QaX Qae.
Import SourceSemantics.
Import QaT QgU QbX Qab Qau Qfq Qa7 Qae Qao.
Import asm.
Import Qj6 Qke.
Import list.
Import alist.
Import Base.
Import QT QaP Qao.
Import Qer QaI FrameIterationWork QJ Qab.
Import Qbs ProtectedGlobal Qae.
Import Qul PlacedSites.
Import Qa6 RunInvCont.
Import SiteEm QiQ.
Import Qo0 QiY.
Import Qro HandlerFam3 CoreSites2 Qn5 CoreSites3.
Import Qbb SiteTracker.
Import QuG QjF QeN QqW Qws QoA Qc4 QKw Qhl Qeg Qgq Qof QhK QIc QKG QKo QbJ QrT QDB QwG QDv QGM.
Import QCH Qkq LowCells QJn.
Import QJ9 QLd Qfq Qat QKk QEz Qdr QDu QaT Qau QK5 QaN QaX QgU QbX Qa7 QK6 Qp8 QKu.
Import panProps.
Import finite_map alist.
Import QK3 QLN QMB QNe QNf QMM QNq QNG QjZ QhC QLr Qf1 Qva QBE Qsu Qy8 Qa5 QBf QBF QCt QBm QNk Qkz QNE Qj5 Qa3 QNZ QM6 QNF QN6.
Import Parameters SourceSemantics.
Import option.
Import Qw4 Qe3 QhS Qms Qhi Qj0 Qh8.
Import Qom LinRel LinDom.
Import QEg QAA.
Import ZArith.
Import QIe QEL QJg QKl.
Import QDC RmdEffect ShaEffect.
Import QOC QIm QOf QCz QHq.
Import Qj6 SiteTracker Qkq.
Import Qae Qeg.
Import Classical.
Import QJ QbJ Qkz QeN Qom.
Import QoA QDr Qn5 QLG Qbb QCA.
Import Qww Qm6 FirstDirectRows Qnr Qat Qha.
Import SiteTracker.
Import Qab.
Import Qiq QSz QaP QaT QjZ QCy QRp Qau Qae QvH.
Import Qbs Qao.
Import ffi.
Import QA1 Qb14 Qb16 Q7X Qc4 QaN QiG Qlf Qat QaT.
Import Qdr Qau Qa7 Qae QJ Qab QT QaP.
Import QkZ.
Import pan_commonProps.
Import Qat Qfq QT Qiq Qab.
Import QkZ QBq.
Import Qdr QaT Qae QaP.
Import SiteTracker ProtectedGlobal Qlf QJ Qa7.
Import QZA.
Import Qau QSM.
Open Scope N_scope.
Lemma YmC {F}(s:state 64 F)(a b:word 64):Yn s a ->Yn s b ->a=b.
Proof. unfold Yn;intros A B;rewrite A in B;injection B as E;exact E. Qed.
  End QWu.
Module QbMw.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import SourceSemantics Parameters.
Import Qau Qa7 Qar Qlf QJ Q6q QT.
Import extra.
Import panLang.
Import panSem panProps.
Import lemmas.
Import QT Qab QJ Qau Qar QiQ.
Import alignment.
Import words.
Import QT QJ QaN Qc4 ProtectedGlobal.
Import Parameters.
Import QaX.
Import SourceSemantics.
Import QaT QgU QbX Qab Qau Qfq Qa7 Qbi Qar Qao.
Import asm.
Import Qj6 Qke.
Import list.
Import alist.
Import Base.
Import QT QaP Qao.
Import Qer QaI FrameIterationWork QJ Qab.
Import Qbs ProtectedGlobal.
Import Qul PlacedSites.
Import Qa6 RunInvCont.
Import SiteEm QiQ.
Import Qo0 QiY.
Import Qro HandlerFam3 CoreSites2 Qn5 CoreSites3.
Import Qbb SiteTracker.
Import QuG QjF QeN QqW Qws QoA Qc4 QKw Qhl Qeg Qgq Qof QhK QIc QKG QKo QbJ QrT QDB QwG QDv QGM.
Import QCH Qkq LowCells QJn.
Import QJ9 QLd Qfq Qat QKk QEz Qeh Qdr QDu Qar QaT Qau QK5 QaN QaX QgU QbX Qa7 QK6 Qp8 QKu.
Import panProps.
Import finite_map alist.
Import QK3 QLN QMB QNe QNf QMM QNq QNG QjZ QhC QLr Qf1 Qva QBE Qsu Qy8 Qa5 QBf QBF QCt QBm QNk Qkz QNE Qj5 Qa3 QNZ QM6 QNF QN6.
Import Parameters SourceSemantics.
Import option.
Import Qw4 Qe3 QhS Qms Qhi Qj0 Qh8.
Import Qom LinRel LinDom.
Import QEg QAA.
Import ZArith.
Import Qgp QIe QEL QJg QKl.
Import QDC RmdEffect ShaEffect.
Import QOC QIm QOf QCz QHq.
Import Qj6 SiteTracker Qkq.
Import Qeg.
Import Classical.
Import QJ QbJ Qkz QeN Qom.
Import QoA QDr Qn5 QLG Qbb QCA.
Import Qww Qm6 FirstDirectRows Qnr Qat Qha.
Import SiteTracker.
Import Qab.
Import Qiq QSz QaP QaT QjZ QCy QRp Qau QvH.
Import Qar Qbs Qbi Qao.
Import ffi.
Import QA1 Qb14 Qb17 Qb16 Qb1L Q7X Qc4 QaN QiG Qlf QbKz Qat QaT.
Import Qeh Qdr Qau Qa7 Qbi Qar QJ Qab QT QaP.
Import Qcy QRE QkZ.
Import pan_commonProps.
Import Qat Qfq Qiq.
Import QkZ.
Import QMw.
Import SiteTracker ProtectedGlobal Qlf Qa7.
Import QZA.
Import Qau QT Qa6 QlW Qbb QqB QaP QJ Qab Qhi QaT.
Import Qar Qars.
Import QatT Qdr QBq QRE Qeh QbKv Qcy Qbi.
Open Scope N_scope.
  Definition band_region(X:word 64->N->Prop)(lo:N)(hp:word 64)(b:word 64)(n:N):Prop:=lo<=w2n b/\w2n b+n<=w2n hp/\(X b n \/(n=8/\exists p k,X p k/\YA p k b)).
Lemma Yftv X lo hp b n:band_region X lo hp b n ->24<=n ->X b n.
Proof. intros(_&_& [Xb|(-> &_)])W;[exact Xb|lia]. Qed.
  Lemma Yftw {F}(t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns X lo hp:Yxn t bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns(band_region X lo hp) ->Yxn t bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns X.
Proof.
intros(Tables&h0&parts&records&zones&old&fresh&index&H0&Dir&B&T&Group&Strong&Sep&Name&Width&Start&Ready&Apart&Scratch&Safe&Floor&Bound&Regions& (Heat0&DirCover) &IX).
split;[exact Tables|exists h0,parts,records,zones,old,fresh,index].
do 17(split;[assumption|]);split;[split;[exact Heat0|]|exact IX].
intros b len P;apply(Yftv X lo hp b len(DirCover b len P)).
exact(proj1(proj2(YnP t h0 dir parts records zones Dir b len P))).
Qed.
  Lemma Yftx {F}(t:state 64 F)bs tx msg owns X lo hp:YjX t bs tx msg owns(band_region X lo hp) ->YjX t bs tx msg owns X.
Proof.
intros C h old fresh warm H B T W G a At.
destruct(C h old fresh warm H B T W G a At)as(b&len& (_&_& [Xb|(-> &p&k&Xp&Cp)]) &Cb).
- exists b,len;exact(conj Xb Cb).
- assert(E:a=b)by(apply w2n_11;unfold YA in Cb;lia).
subst a;exists p,k;exact(conj Xp Cp).
Qed.
  Lemma Yfty {F}(t:state 64 F)top X lo hp:Y72 t top(band_region X lo hp) ->Y72 t top X.
Proof.
intros C ix N R b len S;apply(Yftv X lo hp b len(C ix N R b len S)).
destruct(YaQ t top ix R)as(Bi&Wi&Si&Ri).
exact(proj1(proj2(YcF t top _ _ _ _ Ri Bi Si b len S))).
Qed.
End QbMw.
Module QQm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qfi QQ Qab QT QJ Qp8 Qay Qeg.
Open Scope N_scope.
Local Abbreviation body:= (Yh guestFn_get_code).
Import Qat QaC QaL Qhl Qar Qau Qae Qa7 QaT QbS QbA QaP.
Import lemmas.
Import Qb7Q QhH Qat.
Import alignment.
Import SourceSemantics Parameters.
Import Qad Qag Qb7R Qb7S Qbv QayE QbW.
Lemma Yue {F}(s:state 64 F)hp r b n:Ybj s hp r ->YV r b n ->w2n(Yq r)<=w2n b.
Proof.
intros(_&_&_&_&_&_&_&_&pos&z&live&slots&Lay&_)Seg.
destruct Lay as((Head&NodeEnd&OrdEnd) &Key&KeyEnd&_).
destruct Seg as[(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]];lia.
Qed.
Theorem Yftz {F}(s t:state 64 F)bs pl rows count bo arr tx log buf cell dir floor packet stop msg fence first hp ix rv:let owns:=Yai(YS bs pl rows count bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in mapped s ->FLOOKUP(globals s)(strlit "sk_buf")=Some(ValWord(YD bs)) ->registered_scan_tables s bs pl rows count bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns ->Yn s hp ->FLOOKUP(globals s)(Yaf true)=Some(ValWord(Yq ix)) ->YaC s hp ix -> (forall b n,YV ix b n ->w2n dir<=w2n b/\ w2n b+n<=w2n buf) ->w2n(YD bs)+52<=w2n dir ->w2n dir<=w2n buf ->w2n buf<=w2n tx ->w2n buf<=w2n(Y8(memory s)tx 40) ->evaluate(body,s)=(Some(panSem.Return rv),t) ->exists top,Yn t top/\aligned 3 top/\w2n hp<=w2n top<=w2n Yy/\ FLOOKUP(globals t)(Yaf true)=Some(ValWord(Yq ix)) /\ YaC t top ix/\ forall b n a,YV ix b n ->YA b n a ->memory t a=memory s a.
Proof.
intros owns M Sk(Runtime&h&parts&records&zones&old&fresh&index&H&Dir&B&T&G&Rest)P Named Ready Span Early Dbuf Btx ReadFloor Run.
unfold Yn in H,P;rewrite P in H;injection H as<-.
destruct Runtime as(h&os&fs&ws&Ptr&A&L&BT&TF&_&_&_&_&Ts&_).
unfold Yn in Ptr;rewrite P in Ptr;injection Ptr as<-.
set(spec:=Build_record_table 40 52 56 8).
destruct(Ybo s tx _ _ spec T ltac:(unfold spec;cbn;tauto))as(xs&q&ys&Eq&Slot&W&Str).
assert(InQ:List.In q(old++fresh))by(apply in_or_app;right;rewrite Eq;apply in_or_app;right;now left).
destruct(proj1 G q InQ)as(Row&Apart).
assert(Safe:forall p size,YV q p size ->YU(YD bs)52 p size).
{ intros p size S;pose proof(Apart _ 64 p size ltac:(apply QhH.active_key_region)S);unfold YU in*;lia. }
destruct(YexU s t hp tx _ q rv M P A L Sk ltac:(lia)ltac:(pose proof(w2n_lt fence);lia)Ts Slot Row Safe Run)as((top&Hp&Al&Grow) &_&Keep).
assert(Addr:Y8(memory s)tx 40=Yq q).
{ unfold Y8;pose proof(proj2 Slot)as V;change(memory s(tx+n2w 40)%w=Word(Yq q))in V;now rewrite V. }
rewrite Addr in ReadFloor.
assert(Words:forall b n a,YV ix b n ->YA b n a ->memory t a=memory s a).
{ intros b n a S C;destruct Ready as(Base&Width&Wide&Live).
destruct(YhH _ _ _ _ _ _ Live Base Wide b n S)as(Lo&Size&End).
destruct(Span b n S)as(Left&Right);apply(Keep b n a Lo Size End);[right;lia| |exact C].
intros c k Src;pose proof(Yue s hp q c k Row Src);left;lia. }
exists top;split;[exact Hp|split;[exact Al|split;[exact Grow|split;[|split;[|exact Words]]]]].
- rewrite(Yap _ _(proj1 storage_index_global_closed)(body,s)(proj1 M)ltac:(vm_compute;reflexivity)_ _ Run);exact Named.
- destruct Ready as(Base&Width&Wide&Live);split;[exact Base|split;[exact Width|split;[exact Wide|]]].
exact(Yf3 s t hp top _ _ _(table_lanes ix)_ Live(proj1 Grow)Width eq_refl(proj1(evaluate_invariants _ _ _ _ Run))(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Run))))Words).
Qed.
End QQm.
Module QbMx.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import SourceSemantics Parameters.
Import Qau Qa7 Qar Qlf Qad Qae QQ QJ Q6q QT.
Import extra.
Import panLang.
Import panSem panProps.
Import lemmas.
Import QT Qae Qad QQ Qab QJ Qau Qar QiQ Qbk.
Import alignment.
Import words.
Import QT QJ QaN Qc4 ProtectedGlobal.
Import Parameters.
Import QQ QaX Qae Qad.
Import SourceSemantics.
Import Qbk QaT QgU QbX Qab Qau Qfq Qa0 Qa7 Qbh QaC QaL Qae Qbi Qar Qao Qcv.
Import asm.
Import Qj6 Qke.
Import list.
Import alist.
Import Base.
Import QT QaP Qao.
Import Qer QaI FrameIterationWork QJ Qab QaC.
Import Qbs QQ ProtectedGlobal Qae Qad.
Import Qul PlacedSites.
Import Qa6 RunInvCont.
Import SiteEm QiQ.
Import Qo0 QiY.
Import Qro HandlerFam3 CoreSites2 Qn5 CoreSites3.
Import Qbb SiteTracker.
Import QuG QjF QeN QqW Qws QoA Qc4 QKw Qhl Qeg Qgq Qof QhK QaL QIc QKG QKo QbJ QrT QDB QwG QDv QGM.
Import QCH Qkq LowCells QJn.
Import QJ9 QLd Qfq Qat QKk QEz Qeo Qeh Qdr QDu Qar Qa0 Qbk QaT Qbh Qau QK5 QaN QaX QgU QbX Qa7 QK6 Qp8 QKu.
Import panProps.
Import finite_map alist.
Import QK3 QLN QMB QNe QNf QMM QNq QNG QjZ QhC QLr Qf1 Qva QBE Qsu Qy8 Qa5 QBf QBF QCt QBm QNk Qkz QNE Qj5 Qa3 QNZ QM6 QNF QN6.
Import Parameters SourceSemantics.
Import option.
Import Qw4 Qe3 QhS Qms Qhi Qj0 Qh8.
Import Qom LinRel LinDom.
Import QEg QAA.
Import ZArith.
Import QIe QEL QJg QKl.
Import QDC RmdEffect ShaEffect.
Import QOC QIm QOf QCz QHq.
Import Qj6 SiteTracker Qkq.
Import Qae Qeg.
Import Classical.
Import QJ Qad QbJ Qkz QeN Qom.
Import QoA Qbk QDr Qn5 QLG Qbb QCA.
Import Qww Qm6 FirstDirectRows Qnr Qat Qha.
Import SiteTracker.
Import Qab Qcv QQ Qbh.
Import Qiq QSz QaP QaT Qa0 QjZ QCy QRp Qau Qae Qey QvH.
Import Qar QaL Qbs Qbi QaC Qao.
Import ffi.
Import QA1 Qb14 Qb17 Qb16 Qb1L Q7X Qc4 QaN QiG Qlf QbKz Qey Qat Qa0 Qbh QaT Qbk QbW.
Import QgI Qeh Qdr Qau Qa7 Qbi Qar Qae QJ Qad Qab QQ QT QaP.
Import QaL QaC Qcy QRE QkZ Qcv.
Import pan_commonProps.
Import Qat Qfq QbW QaC Qiq.
Import QkZ.
Import QaL Qa0 Qbh QMw Qey.
Import SiteTracker ProtectedGlobal Qlf Qa7.
Import QZA Qbk.
Import Qau QT Qa6 QlW QQ Qae Qad Qbb QqB QaP QJ Qab Qhi QaT.
Import Qar Qars.
Import QatT Qdr QBq QRE QgI Qeh QbKv Qcy Qbi QbMw QWu Qeo QQm Qcv.
Open Scope N_scope.
  Theorem Yfu0 {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet(stop:word 64)msg fence first(hp top:word 64)(owns X:word 64->N->Prop)(lo:N):mapped s ->Yxn s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X ->YbG s msg ->Yn s hp ->Yn t top ->aligned 3 top ->w2n hp<=w2n top<=w2n Yy ->YjX s bs tx msg owns X ->Y72 s hp X -> (forall old fresh warm,List.Forall2(YaU s bs)(block_rows++[YaJ])old ->List.Forall2(YaU s tx)tx_rows fresh ->List.Forall2(YaU s msg)message_access_rows warm ->Ydc s hp owns((old++fresh)++warm) ->forall a,YiD bs tx msg((old++fresh)++warm)a ->lo<=w2n a/\w2n a+8<=w2n hp) ->lo<=floor ->lo<=w2n arr+128 -> (forall k,List.In k[strlit "bs";strlit "ts";strlit "bal_accounts";Yaf false] ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->memaddrs t=memaddrs s ->be t=be s ->(forall a,lo<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a) ->Yxn t bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X/\YbG t msg/\ YjX t bs tx msg owns X/\Y72 t top X.
Proof.
intros M RC Ix H Ht Al Span Cov IxCov LkB DirB IxB Names D B Band.
assert(IxL:forall ix,FLOOKUP(globals s)(Yaf false)=Some(ValWord(Yq ix)) ->YaC s hp ix ->forall b len,YV ix b len ->lo<=w2n b).
{ pose proof RC as(_&h0&parts&records&zones&old&fresh&index&H0&_&_&_&_&_&_&Name&_&Start&Ready&_).
pose proof(YmC s h0 hp H0 H)as E;subst h0.
intros ix Nm R b len S.
rewrite Name in Nm;injection Nm as Ea.
pose proof(Ya8 s hp hp index ix(YaQ s hp index Ready)(YaQ s hp ix R)Ea)as Ei;subst ix.
pose proof(Yue s hp index b len(YaQ s hp index Ready)S);lia. }
set(Y:=band_region X lo hp).
assert(RCY:Yxn s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns Y).
{ destruct RC as(Tables&h0&parts&records&zones&old&fresh&index&H0&Dir&Bl&Tl&Group&Strong&Sep&Name&Width&Start&Ready&Apart&Scratch&Safe&Floor&Bound&Regions& (Heat0&DirCover) &IX).
pose proof(YmC s h0 hp H0 H)as E;subst h0.
split;[exact Tables|exists hp,parts,records,zones,old,fresh,index].
do 17(split;[assumption|]);split;[split;[exact Heat0|]|exact IX].
intros b len P;split;[pose proof(Yvq s hp dir parts records zones floor(proj2(proj2(proj2(proj2(proj2 Dir)))))Floor b len P);lia|split;[|left;exact(DirCover b len P)]].
exact(proj2(proj2(YnP s hp dir parts records zones Dir b len P))). }
assert(CovY:YjX s bs tx msg owns Y).
{ intros h old fresh warm Hh Bl Tl Wl G a At.
pose proof(YmC s h hp Hh H)as E;subst h.
destruct(Cov hp old fresh warm Hh Bl Tl Wl G a At)as(b&len&Xb&Cb).
destruct(LkB old fresh warm Bl Tl Wl G a At)as(La&Ha).
exists a,8;split;[split;[exact La|split;[exact Ha|right;split;[reflexivity|exists b,len;exact(conj Xb Cb)]]]|].
unfold YA;lia. }
assert(IxY:Y72 s hp Y).
{ intros ix Nm R b len S;split;[exact(IxL ix Nm R b len S)|split;[|left;exact(IxCov ix Nm R b len S)]].
destruct(YaQ s hp ix R)as(Bi&Wi&Si&Ri).
exact(proj2(proj2(YcF s hp _ _ _ _ Ri Bi Si b len S))). }
assert(KeepY:forall b len a,Y b len ->YA b len a ->memory t a=memory s a).
{ intros b len a(Lb&Hb&_)Ca;unfold YA in Ca;apply Band;lia. }
destruct(YfoF s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first hp top owns Y M RCY Ix H Ht Al Span CovY IxY Names D B KeepY)as(RCt&Ixt&Covt&IxCt).
split;[exact(Yftw t bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X lo hp RCt)|split;[exact Ixt|split]].
- exact(Yftx t bs tx msg owns X lo hp Covt).
- exact(Yfty t top X lo hp IxCt).
Qed.
End QbMx.
Module QbMy.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import SourceSemantics Parameters.
Import Qau Qa7 Qar Qlf Qae QJ Q6q QT.
Import extra.
Import panLang.
Import panSem panProps.
Import lemmas.
Import QT Qae Qab QJ Qau Qar QiQ.
Import alignment.
Import words.
Import QT QJ QaN Qc4 ProtectedGlobal.
Import Parameters.
Import QaX Qae.
Import SourceSemantics.
Import QaT QgU QbX Qab Qau Qfq Qa7 QaL Qae Qbi Qar Qao.
Import asm.
Import Qj6 Qke.
Import list.
Import alist.
Import Base.
Import QT QaP Qao.
Import Qer QaI FrameIterationWork QJ Qab.
Import Qbs ProtectedGlobal Qae.
Import Qul PlacedSites.
Import Qa6 RunInvCont.
Import SiteEm QiQ.
Import Qo0 QiY.
Import Qro HandlerFam3 CoreSites2 Qn5 CoreSites3.
Import Qbb SiteTracker.
Import QuG QjF QeN QqW Qws QoA Qc4 QKw Qhl Qeg Qgq Qof QhK QaL QIc QKG QKo QbJ QrT QDB QwG QDv QGM.
Import QCH Qkq LowCells QJn.
Import QJ9 QLd Qfq Qat QKk QEz Qdr QDu Qar QaT Qau QK5 QaN QaX QgU QbX Qa7 QK6 Qp8 QKu.
Import panProps.
Import finite_map alist.
Import QK3 QLN QMB QNe QNf QMM QNq QNG QjZ QhC QLr Qf1 Qva QBE Qsu Qy8 Qa5 QBf QBF QCt QBm QNk Qkz QNE Qj5 Qa3 QNZ QM6 QNF QN6.
Import Parameters SourceSemantics.
Import option.
Import Qw4 Qe3 QhS Qms Qhi Qj0 Qh8.
Import Qom LinRel LinDom.
Import QEg QAA.
Import ZArith.
Import QIe QEL QJg QKl.
Import QDC RmdEffect ShaEffect.
Import QOC QIm QOf QCz QHq.
Import Qj6 SiteTracker Qkq.
Import Qae Qeg.
Import Classical.
Import QJ QbJ Qkz QeN Qom.
Import QoA QDr Qn5 QLG Qbb QCA.
Import Qww Qm6 FirstDirectRows Qnr Qat Qha.
Import SiteTracker.
Import Qab QaQ.
Import Qiq QSz QaP QaT QjZ QCy QRp Qau Qae Qey QvH.
Import Qar QaL Qbs Qbi Qao.
Import ffi.
Import QA1 Qb14 Qb16 Q7X Qc4 QaN QiG Qlf Qey Qat QaT.
Import Qdr Qau Qa7 Qbi Qar Qae QJ Qab QT QaP.
Import QaQ QaL QkZ.
Import pan_commonProps.
Import Qat Qfq Qiq.
Import QkZ.
Import SiteTracker ProtectedGlobal Qlf.
Import QZA.
Import QT Qa6 QlW QqB QaP QJ Qab Qhi.
Import Qars.
Import QatT Qdr QBq Qbb Qar Qau QaL QaT Qae Qa7 Qvm Qey Qbi QWu QaQ.
Open Scope N_scope.
  Lemma YYr {F}(s:state 64 F)(bs tx msg fence first hp:word 64)owns old fresh warm:YZ s bs tx msg fence first owns ->owns(n2w 88)(w2n bs+80-88) ->Yn s hp ->Ydc s hp owns((old++fresh)++warm) ->forall a,YiD bs tx msg((old++fresh)++warm)a ->w2n bs<=w2n a/\w2n a+8<=w2n hp.
Proof.
intros RT Pre H G a At.
pose proof RT as(h&os&fs&ws&Ptr&_&Lim&L1&L2&L3&L4&L5&_).
pose proof(YmC s h hp Ptr H)as E;subst h.
unfold YiD in At;destruct At as[C|[C|[C|(r&b&len&I&Seg&C)]]];unfold YA in C;try lia.
destruct(proj1 G r I)as(R&Ap).
pose proof(Yeqk s hp r bs b len R Seg(Ap _ _ b len Pre Seg))as Lb.
destruct R as(Bi&Wi&Si&Ri).
destruct(YcF s hp _ _ _ _ Ri Bi Si b len Seg)as(_&_&Hb).
lia.
Qed.
End QbMy.
Module QbMz.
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
Import QT QN QJ Qom Qus.
Import words alignment.
Import panSem.
Import SourceSemantics Parameters.
Import Qau Qa7 Qlf QJ QaU Q6q QN QT.
Import lemmas.
Import QN QT Qab QJ Qau QiQ.
Import alignment.
Import QN QT QJ QaN Qc4 ProtectedGlobal.
Import Parameters.
Import QaX.
Import SourceSemantics.
Import QaT QgU QbX Qab Qau Qfq Qa7 Qao.
Import asm.
Import Qj6 Qke.
Import list.
Import alist.
Import Base.
Import QT QN QaP Qao.
Import Qer QaI FrameIterationWork QJ Qab.
Import Qbs ProtectedGlobal.
Import QaU.
Import Qul PlacedSites.
Import Qa6 RunInvCont.
Import SiteEm QiQ.
Import Qo0 QiY.
Import Qro HandlerFam3 CoreSites2 Qn5 CoreSites3.
Import Qbb SiteTracker.
Import QuG QjF QeN QqW Qws QoA Qc4 QKw Qhl Qeg Qgq Qof QhK QIc QKG QKo QbJ QrT QDB QwG QDv QGM.
Import QCH Qkq LowCells QJn.
Import QJ9 QLd Qfq Qat QKk QEz Qdr QDu QaT Qau QK5 QaN QaX QgU QbX Qa7 QK6 Qp8 QKu.
Import panProps.
Import finite_map alist.
Import QK3 QLN QMB QNe QNf QMM QNq QNG QjZ QhC QLr Qf1 Qva QBE Qsu Qy8 Qa5 QBf QBF QCt QBm QNk Qkz QNE Qj5 Qa3 QNZ QM6 QNF QN6.
Import Parameters SourceSemantics.
Import option.
Import Qw4 Qe3 QhS Qms Qhi Qj0 Qh8.
Import Qom LinRel LinDom.
Import QEg QAA.
Import ZArith.
Import QIe QEL QJg QKl.
Import QDC RmdEffect ShaEffect.
Import QOC QIm QOf QCz QHq.
Import Qj6 SiteTracker Qkq.
Import Qeg.
Import Classical.
Import QbJ Qkz QeN Qom.
Import QoA QDr Qn5 QLG Qbb QCA.
Import Qww Qm6 FirstDirectRows Qnr Qha.
Import SiteTracker.
Import Qiq QSz QjZ QCy QRp QvH.
Import Qbs.
Import Qao QA1 Qb14 Qb16 Q7X Qc4 QaN QiG Qlf Qat QaT.
Import Qdr Qau Qa7 QJ Qab QN QT QaP.
Import QkZ.
Import pan_commonProps.
Import Qat Qau Qfq QaT QaP Qdr QT Qiq Qab QJ QN Qa7 QkZ QBq.
Import QqN Qus QaU.
Open Scope N_scope.
Example warm_cannot_raise_evm:primitive_evm_error_free(primitive_evm_safe_callee 11)(Yh guestFn_warm_address)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma Yfu1 {F}:@YEe F(Yh guestFn_warm_address).
Proof. exact(Yk2 _(YkB 11)_ warm_cannot_raise_evm). Qed.
  Lemma Yfu2 {F}(s t:state 64 F)o:code s=Yi ->evaluate(Yh guestFn_warm_address,s)=(o,t) ->Yah o ->exists ret,o=Some(panSem.Return ret).
Proof.
intros C E Fin;destruct o as[res|];cbn in Fin;[|contradiction].
destruct res;cbn in Fin;try contradiction.
all:lazymatch goal with|E:evaluate(_,_)=(Some(panSem.Return ?w),_)|-_=>exists w;reflexivity|E:evaluate(_,_)=(Some(Exception ?g ?x),_)|-_=>subst g;destruct(Yfu1 s t x C E)end.
Qed.
End QbMz.
Module QbN0.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import SourceSemantics Parameters.
Import QPD Qau Qa7 Qlf QaD Qae QZ QQ QJ QcI Q6q QT.
Import extra.
Import panLang.
Import panSem panProps.
Import lemmas.
Import QT Qae QQ Qab QJ QcI Qau Qp6 QaD QiQ QZ.
Import alignment.
Import words.
Import QT QJ QaN Qc4 ProtectedGlobal.
Import Parameters.
Import QQ QaX Qae.
Import SourceSemantics.
Import QaT QZ QgU QaD QbX Qab Qau Qfq Qa7 Qbv QcI Qbh QaC Qae Qao Qcv QPD.
Import asm.
Import Qj6 Qke.
Import list.
Import alist.
Import Base.
Import QT QaP Qao.
Import QZ Qer QaI FrameIterationWork QJ Qab QaC.
Import Qbs QQ ProtectedGlobal Qae.
Import Qul PlacedSites.
Import Qa6 RunInvCont.
Import SiteEm QiQ.
Import Qo0 QiY.
Import Qro HandlerFam3 CoreSites2 Qn5 CoreSites3.
Import Qbb SiteTracker.
Import QuG QjF QeN QqW Qws QoA QaD Qc4 QKw Qhl Qeg Qgq Qof QhK QIc QKG QKo QbJ QrT QDB QwG QDv QGM.
Import QCH Qkq LowCells QJn.
Import Qbv QJ9 QLd Qfq Qat QKk QEz Qdr QDu QaT Qbh Qau QK5 QaN QaX QgU QbX Qa7 QK6 Qp8 QKu.
Import panProps.
Import finite_map alist.
Import QK3 QLN QMB QNe QNf QMM QNq QNG QjZ QhC QLr Qf1 Qva QBE Qsu Qy8 Qa5 QBf QBF QCt QBm QNk Qkz QNE Qj5 Qa3 QNZ QM6 QNF QN6.
Import Parameters SourceSemantics.
Import option.
Import Qw4 Qe3 QhS Qms Qhi Qj0 Qh8.
Import Qom LinRel LinDom.
Import QEg QAA.
Import ZArith.
Import QIe QEL QJg QKl Qp6.
Import QDC RmdEffect ShaEffect.
Import QOC QIm QOf QCz QHq.
Import Qj6 SiteTracker Qkq.
Import Qae QZ Qeg.
Import Classical.
Import QJ QbJ Qkz QeN Qom.
Import QoA QDr Qn5 QLG Qbb QCA.
Import Qww Qm6 FirstDirectRows Qnr Qat Qha.
Import SiteTracker.
Import Qab Qcv QQ QaD Qbh.
Import Qiq QSz QaP QaT QjZ QCy QRp Qau Qae QvH.
Import Qbs QaC QZ QcI Qbv Qao.
Import ffi.
Import QA1 Qb14 Qb16 Q7X Qc4 QaN QiG Qlf Q5a QPD Qat Qbh QaT.
Import Qdr Qau Qa7 Qae QJ QZ Qab QQ QT QaP.
Import QaC QcI QkZ Qcv.
Import pan_commonProps.
Import Qat Qfq Qiq Qab.
Import QkZ QBq.
Import Qdr QaT Qbh Qae QaP.
Import SiteTracker ProtectedGlobal Qlf QJ.
Import QZA Qcv.
Import Qau QSM QcI.
Import QT QQ QdP Qp5 Qa6 QlW.
Import QZ QjF QfC Q5a QaC Qa7 Qao QWu Qbv.
Open Scope N_scope.
Lemma Yfu3 {F}(s:state 64 F)(msg:word 64)wl:List.Forall2(YaU s msg)QaC.message_access_rows wl ->exists w1,List.In w1 wl/\Yj s msg 152=Word(Yq w1) /\Yav w1=20.
Proof.
intros W;unfold QaC.message_access_rows in W;inversion W as[|x y l l' R1 W'];subst.
exists y;split;[left;reflexivity|split;[exact(proj2(proj1 R1))|exact(proj1(proj2 R1))]].
Qed.
  Lemma Yfu4 {F}(s t:state 64 F)(child:word 64)ret:mapped s ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord child) ->evaluate(Yh guestFn_warm_address,s)=(Some(panSem.Return ret),t) ->exists tab,Yj s child 168=Word tab.
Proof.
intros M Ev Run.
destruct warm_address_facts as(Bd&Tset).
rewrite Bd in Run.
pose proof(fun Hf=>YaE _ _ s t ret Hf Run)as RS;destruct(RS eq_refl)as(u&Call&Rt).
destruct(call_none _ _ s u Call)as(b&ls&rt&v&z&En&Body&Eu).
destruct(Yds s(strlit "htab_set")_ b ls rt _ _ _ 0%nat(strlit "t") (panLang.Load One(Op asm.Add[Var Global(strlit "ev");panLang.Const(n2w 168)]))(proj1 M)En Tset eq_refl eq_refl)as(tab&_&Etab&_).
exists tab;exact(Yebt s _ child 168 tab Ev Etab).
Qed.
  Lemma Yfu5 {F}(s t:state 64 F)(child:word 64)ret bs pl rows n bo arr tx log builder msg fence first:mapped s ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord child) ->evaluate(Yh guestFn_warm_address,s)=(Some(panSem.Return ret),t) ->Yu1 s bs pl rows n bo arr tx log builder msg fence first child ->exists r,Yj s msg 152=Word(Yq r) /\Yj s child 168=Word(Yq r) /\Yav r<=24/\ forall hp,Yn s hp ->YaR s hp r.
Proof.
intros M Ev Run(RM& (L168&_) &W152&_).
destruct(Yfu4 s t child ret M Ev Run)as(tab&Wt).
destruct W152 as(h1&r&G152&Tr1).
assert(Et:tab=Yq r).
{ unfold Y8 in L168;unfold Yj in Wt,G152;rewrite Wt,G152 in L168;exact L168. }
subst tab.
destruct RM as(h0&old&fresh&warm&H0&_&_&_&_&_&_&_&_&_&_&_&Wl&G&_&_).
destruct(Yfu3 s msg warm Wl)as(w1&Iw&Ew1&Bw).
assert(Iw':List.In w1((old++fresh)++warm))by(apply in_or_app;right;exact Iw).
assert(Aw:Yq w1=Yq r)by(rewrite G152 in Ew1;injection Ew1 as Ea;exact(eq_sym Ea)).
pose proof(Ya8 s h0 h1 w1 r(proj1(proj1 G w1 Iw'))(proj1 Tr1)Aw)as Ew;subst w1.
exists r;split;[exact G152|split;[exact Wt|split]].
- rewrite Bw;lia.
- intros hp H;pose proof(YmC s hp h0 H H0)as E;subst hp.
exact(conj(proj1(proj1 G r Iw'))(proj2 Tr1)).
Qed.
End QbN0.
Module QbN1.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import SourceSemantics Parameters.
Import QPD Qau Qa7 Qlf QU QaD QQ QJ Q6q QT.
Import extra.
Import panLang.
Import panSem panProps.
Import lemmas.
Import QT QQ Qab QJ Qau Qp6 QaD QiQ QU.
Import alignment.
Import words.
Import QT QJ QaN Qc4 QU ProtectedGlobal.
Import Parameters.
Import QQ QaX.
Import SourceSemantics.
Import QaT QU QgU QaD QbX Qab Qau Qfq Qa7 Qao QPD.
Import asm.
Import Qj6 Qke.
Import list.
Import alist.
Import Base.
Import QT QU QaP Qao.
Import Qer QaI FrameIterationWork QJ Qab.
Import Qbs QQ ProtectedGlobal.
Import Qul PlacedSites.
Import Qa6 RunInvCont.
Import SiteEm QiQ.
Import Qo0 QiY.
Import Qro HandlerFam3 CoreSites2 Qn5 CoreSites3.
Import Qbb SiteTracker.
Import QuG QjF QeN QqW Qws QoA QaD Qc4 QKw Qhl Qeg Qgq Qof QhK QIc QKG QKo QbJ QrT QDB QwG QDv QGM.
Import QCH Qkq LowCells QJn.
Import QJ9 QLd Qfq Qat QKk QEz Qdr QDu QaT Qau QK5 QaN QaX QgU QbX Qa7 QK6 Qp8 QKu.
Import panProps.
Import finite_map alist.
Import QK3 QLN QMB QNe QNf QMM QNq QNG QjZ QhC QLr Qf1 Qva QBE Qsu Qy8 Qa5 QBf QBF QCt QBm QNk Qkz QNE Qj5 Qa3 QNZ QM6 QNF QN6.
Import Parameters SourceSemantics.
Import option.
Import Qw4 Qe3 QhS Qms Qhi Qj0 Qh8.
Import Qom LinRel LinDom.
Import QEg QAA.
Import ZArith.
Import QIe QEL QJg QKl Qp6.
Import QDC RmdEffect ShaEffect.
Import QOC QIm QOf QCz QHq.
Import Qj6 SiteTracker Qkq.
Import Qeg.
Import Classical.
Import QJ QU QbJ Qkz QeN Qom.
Import QoA QDr Qn5 QLG Qbb QCA.
Import Qww Qm6 FirstDirectRows Qnr Qat Qha.
Import SiteTracker.
Import Qab QQ QaD.
Import Qiq QSz QaP QaT QjZ QCy QRp Qau QvH.
Import Qbs Qao.
Import ffi.
Import QA1 Qb14 Qb16 Q7X Qc4 QaN QiG Qlf QPD Qat QaT.
Import Qdr Qau Qa7 QJ Qab QQ QT QU QaP.
Import QkZ.
Import pan_commonProps.
Import Qat Qfq Qiq Qab.
Import QkZ QBq.
Import Qdr QaT QaP.
Import SiteTracker ProtectedGlobal Qlf QJ.
Import QZA.
Import Qau QSM.
Import QT QU QQ QdP Qp5 Qa6 QlW.
Import QjF QfC Qa7 Qao.
Open Scope N_scope.
  Lemma Yfu6 {F}(s t:state 64 F)ret:mapped s ->evaluate(Yh guestFn_warm_address,s)=(Some(panSem.Return ret),t) ->exists key,Ya s(strlit "addr")key.
Proof.
intros M Run.
destruct warm_address_facts as(Bd&Tset).
rewrite Bd in Run.
pose proof(fun Hf=>YaE _ _ s t ret Hf Run)as RS;destruct(RS eq_refl)as(u&Call&Rt).
destruct(call_none _ _ s u Call)as(b&ls&rt&v&z&En&Body&Eu).
destruct(Yds s(strlit "htab_set")_ b ls rt _ _ _ 1%nat(strlit "key")(Var Local(strlit "addr"))(proj1 M)En Tset eq_refl eq_refl)as(kw&_&Ek&_).
exists kw;cbn[eval lookup_kvar]in Ek;unfold Ya;exact Ek.
Qed.
  End QbN1.
Module QbN2.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qxe Qnr QG Qaf QJ SiteTracker QeN QE7 Q7X QQ QT.
Import extra.
Import Qlf Qau Qa7 QbJB Qdu Qab Qbm QFK QpX Qel QbKM QbKA QbKB QbKC QbKD QbKF Qan QaS Q7q.
Import words.
Import lemmas.
Import asm.
Import Parameters.
Import QG QJ Qaf QT.
Import alignment.
Import QaX QIm Qb1e QoA Qb1h Qb1a Qel Qeg.
Import QT QJ Qaf SiteTracker.
Import QE7 QiQ QeN QEg QQ Qkz Qao QHq Qc4 QaS Q7q QG Qan Qdu QpX Qbm QbJp QDB QbKM QbKA QbKB.
Open Scope N_scope.
  Theorem Yfu7 {F}(start en:state 64 F)cell ws:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Yk6 en ->YaK(w2n cell+8)(globals en) ->w2n YG<=w2n cell ->w2n ws+640<=w2n cell -> (forall p z,reached Yk6 en p z ->FLOOKUP(globals z)Yh2=Some(ValWord ws)) ->forall out t,evaluate(Yk6,en)=(out,t) ->YaZ out ->memory t cell=memory en cell.
Proof.
intros M Base Full Floor Low WsLe Keep out t Run Good.
pose proof(YJ _ _(proj1 M)_ _ Full)as C.
eapply(Yfm2 start en cell M Base Full Floor Low).
- intros q f args pre body loc ret rr fin Pending Lex Call Entry Eval Flow.
destruct(classic(f=strlit "rlp_encode_list_header"))as[->|Other].
+exact(Yfm4 en _ _ _ _ _ _ _ _ _ C Floor Lex Call Entry Eval Flow).
+destruct(classic(f=strlit "rlp_encode_bytes"))as[->|OtherBytes].
*exact(Yfm6 en _ _ _ _ _ _ _ _ _ C Floor Lex Call Entry Eval Flow).
*destruct(classic(f=strlit "rlp_encode_word"))as[->|OtherWord].
-- exact(Yfm8 en _ _ _ _ _ _ _ _ _ C Floor Lex Call Entry Eval Flow).
-- destruct(classic(f=strlit "rlp_put_u256"))as[->|OtherScalar].
++exact(YfmA en _ _ _ _ _ _ _ _ _ C Floor Lex Call Entry Eval Flow).
++assert(Id:f=strlit "secp256k1_recover").
{ unfold Yfm1 in Pending;repeat rewrite Bool.orb_true_iff in Pending;repeat rewrite bool_decide_spec in Pending;tauto. }
subst f;exact(YfmP start en pre fin q args body loc ret rr cell ws M Full Floor WsLe Keep Lex Call Entry Eval Flow).
- exact Run.
- exact Good.
Qed.
End QbN2.
Module QbN3.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Parameters.
Import QaL QaC Qb1 Qbv Qar QaQ Qau QaT QZ Qa7.
Open Scope N_scope.
Theorem Yfu8 {F}(s:state 64 F)bs tx msg fence first owns child:YZ s bs tx msg fence first owns ->owns(n2w 88)(w2n bs+80-88) ->Ybi s child msg ->forall off,off=168 \/off=176 ->w2n bs+80<=w2n(Y8(memory s)child off).
Proof.
intros(h&old&fresh&warm&H&Al&Limit&Bs&Tx&Fence&Msg&Top&Bg&Tg&Block&Tr&Warm&Group&Unique&Bounds)Low(Ac&St).
inversion Warm as[|? ? ? ? Ba Tail];subst;inversion Tail as[|? ? ? ? Bb End];subst;inversion End;subst.
destruct Ba as((_&Sa) &_),Bb as((_&Sb) &_).
cbn[record_offset]in Sa,Sb.
lazymatch type of Group with Ydc _ _ _ ?all=>assert(Bound:forall r,List.In r all ->w2n bs+80<=w2n(Yq r))end.
{ intros r Mem;destruct(proj1 Group r Mem)as((Base&_) &Apart).
specialize(Apart _ _ _ _ Low(or_introl(conj eq_refl eq_refl))).
unfold YU in Apart;change(w2n(n2w 88:word 64))with 88 in Apart;assert(88<=sourceBase)by(vm_compute;discriminate);lia. }
intros off[->| ->];[rewrite Ac|rewrite St];unfold Y8;unfold Yj in Sa,Sb;[rewrite Sa|rewrite Sb];cbn[theWord];apply Bound;apply in_or_app;right;cbn;auto.
Qed.
Corollary Yfu9 {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first child:Yam s bs pl rows n bo arr tx log builder msg fence first ->Ybi s child msg ->forall off,off=168 \/off=176 ->w2n bs+80<=w2n(Y8(memory s)child off).
Proof.
intros Tables Links;apply(Yfu8 s bs tx msg fence first(YS bs pl rows n bo arr tx log builder fence first)child Tables);[|exact Links].
left;left;right;right;right;right;right;split;reflexivity.
Qed.
End QbN3.
Module QbN4.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qaa Qab Qad Qdu QWs Qao QZ QJ QN QT QaQ QjA QcK Qb0l Qlf Qa2 Qae Qb3g Qbb.
Import Base.
Import words.
Import QaN.
Import ProtectedGlobal Qad Qab.
Import QN QT Qa2 Qae Qaa QJ.
Import alignment.
Import QPk Q7q.
Open Scope N_scope.
Example recovery_names_checked:forallb(fun key=>call_global_check key(preserves_key key 8)Yk6)dispatch_names=true.
Proof. vm_compute;reflexivity. Qed.
  Lemma YfuA {F}(e t:state 64 F)o:code e=Yi ->evaluate(Yk6,e)=(o,t) ->forall key,List.In key dispatch_names ->FLOOKUP(globals t)key=FLOOKUP(globals e)key.
Proof.
intros C Run key I.
pose proof(proj1(forallb_forall _ _)recovery_names_checked key I)as Check;cbv beta in Check.
exact(YbP key _(YbL key 8)Yk6 Check e t o C Run).
Qed.
Import Qaa.
Import QN QT QJ QaN Qc4 ProtectedGlobal.
Import Parameters.
Import QaX Qae Qad.
Import SourceSemantics.
Import QaT Qaa.
Import lemmas.
Import QgU QbX Qab Qau Qfq Qa7.
Import QaL Qbs QaC QZ Qaa QhX Qfj QjI Qao.
Import panSem.
Import Qau Qa7 Qlf Qad Qae QZ QJ Q6q QN QT.
Import extra.
Import QN QT Qad Qab QJ Qau QiQ QZ QjI Qfj QaC QaL Qae Qaa Qao QhX.
Import asm.
Import Qj6 Qke.
Import list.
Import alist.
Import QT QN Qa2 QaP Qao.
Import Qaa QZ Qer QaI FrameIterationWork QJ Qab QaC.
Import Qbs ProtectedGlobal Qae Qad.
Import Qul PlacedSites.
Import Qa6 RunInvCont.
Import SiteEm QiQ.
Import Qo0 QiY.
Import Qro HandlerFam3 CoreSites2 Qn5 CoreSites3.
Import Qbb SiteTracker.
Import QuG QjF QeN QqW Qws QoA Qc4 QKw Qhl Qeg Qgq Qof QhK QaL QIc QKG QKo QbJ QrT QDB QwG QDv QGM.
Import QCH Qkq LowCells QJn.
Import QJ9 QLd Qfq Qat QKk QEz Qdr QDu QaT Qau QK5 QaN QaX QgU QbX Qa7 QK6 Qp8 QKu.
Import panProps.
Import finite_map alist.
Import QK3 QLN QMB QNe QNf QMM QNq QNG QjZ QhC QLr QaZ Qf1 Qva QBE Qsu Qy8 Qa5 QBf QBF QCt QBm QNk Qkz QNE Qj5 Qa3 QNZ QM6 QNF QN6.
Import Parameters SourceSemantics.
Import option.
Import Qw4 Qe3 QhS Qms Qhi Qj0 Qh8.
Import Qom LinRel LinDom.
Import QEg QAA.
Import ZArith.
Import Qgp QIe QEL QJg QKl.
Import QDC RmdEffect ShaEffect.
Import QOC QIm QOf QCz QHq.
Import Qj6 SiteTracker Qkq.
Import Qae QZ Qeg Qa2.
Import Classical.
Import QJ Qad QbJ Qkz QeN Qom.
Import QoA QDr Qao Qn5 QLG QN Qbb QCA.
Import Qww Qm6 FirstDirectRows Qnr Qaa Qat Qha.
Import SiteTracker QjI.
Import Qab QaC QaQ Qfj.
Import Qiq QSz QaP QaT QjZ QCy QRp QaL Qau Qae QvH.
Import ffi.
Import QA1 Qb14 Qb16 Q7X Qc4 QaN QaZ QiG Qlf QhX Qfj Qat Qaa QaT.
Import Qdr Qau Qa7 Qae QJ QZ Qad Qab QN QT QaP.
Import QaQ QaL QaC QkZ.
Import pan_commonProps.
Import Qat Qfq Qiq.
Import QkZ.
Import SiteTracker Qa2 ProtectedGlobal Qlf.
Import QZA.
Import QN QT Qa6 QlW QqB QaP QZ QJ Qab Qhi Qaa.
Import Qars.
Import QatT Qdr QBq Qbb QaC Qau QaL Qae Qa7 Qad QaQ QaT QbMy QVq Qvm QhX.
  Lemma YfuB {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first(hp stop:word 64):Yam s bs pl rows n bo arr tx log builder msg fence first ->Yn s hp ->Yn t stop ->aligned 3 stop ->w2n hp<=w2n stop<=w2n Yy ->FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") ->memaddrs t=memaddrs s ->be t=be s ->(forall a,w2n bs<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a) ->Yam t bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros RM H Ht A Sp Gb Gt D B Band.
change(YZ s bs tx msg fence first(YS bs pl rows n bo arr tx log builder fence first))in RM.
change(YZ t bs tx msg fence first(YS bs pl rows n bo arr tx log builder fence first)).
destruct(YAc s bs tx msg fence first hp _ RM H)as(old&fresh&warm&Bl&Tl&Wl&G&Fr).
apply(Fr t stop Ht A Sp Gb Gt D B).
intros a C;destruct(YYr s bs tx msg fence first hp _ old fresh warm RM(YkT bs pl rows n bo arr tx log builder fence first)H G a C)as(Lo&Hi).
exact(Band a Lo Hi).
Qed.
  Lemma YfuC {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp:Yam s bs pl rows n bo arr tx log builder msg fence first ->Yn s hp ->YbW s msg 152 ->YbW s msg 160 ->memaddrs t=memaddrs s ->be t=be s -> (forall a,w2n bs<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a) ->YbW t msg 152/\YbW t msg 160.
Proof.
intros(h&old&fresh&warm&H&Ah&Hi&BsFit&TxFit&Floor&Top&First&Bs&Ts&Block&Tx&W&G&Unique&Bounds)Ptr L1 L2 Dom Byte Keep.
unfold Yn in H;rewrite Ptr in H;injection H as<-.
pose proof(w2n_lt hp)as HL.
inversion W as[|? a ? tl RA Rest];subst;inversion Rest as[|? b ? e RB End];subst;inversion End;subst.
destruct RA as((Da&Sa) &Wa&Ta),RB as((Db&Sb) &Wb&Tb).
change(Yj s msg 152=Word(Yq a))in Sa;change(Yj s msg 160=Word(Yq b))in Sb.
assert(Ia:List.In a((old++fresh)++[a;b]))by(apply in_or_app;right;cbn;tauto).
assert(Ib:List.In b((old++fresh)++[a;b]))by(apply in_or_app;right;cbn;tauto).
assert(Move:forall r,List.In r((old++fresh)++[a;b]) ->forall off,Yj s msg off=Word(Yq r) ->(off=152 \/off=160) ->YbW s msg off ->YbW t msg off).
{ intros r I off Sr Off Lr.
destruct(proj1 G r I)as(Ready&Ap).
pose proof(conj Ready(Yf5t s msg off hp r Lr Sr Ready))as T.
exists hp,r;split.
- unfold Yj in*;rewrite Keep;[exact Sr| |];rewrite Yo by(destruct Off as[-> | ->];lia);destruct Off as[-> | ->];lia.
- apply(YeM s t hp r T Dom Byte).
intros b0 len cell Seg(C1&C2);pose proof(Yjf s hp r b0 len T Seg)as Hb.
pose proof(Yeqk s hp r bs b0 len Ready Seg(Ap _ _ b0 len(YkT bs pl rows n bo arr tx log builder fence first)Seg))as Lb.
apply Keep;lia. }
exact(conj(Move a Ia 152 Sa(or_introl eq_refl)L1)(Move b Ib 160 Sb(or_intror eq_refl)L2)).
Qed.
End QbN4.
Module QbN5.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import SourceSemantics Parameters.
Import QdC Qau QbM Qa7 Qar Qlf Qad Qae QQ QJ Q6q QT.
Import extra.
Import panLang.
Import panSem panProps.
Import lemmas.
Import QT Qae Qad QQ Qab QJ Qau Qar QiQ Qbk.
Import alignment.
Import words.
Import QT QJ QaN Qc4 ProtectedGlobal.
Import Parameters.
Import QQ QaX Qae Qad.
Import SourceSemantics.
Import Qbk QaT QgU QbX Qab Qau Qfq QbM Qa0 QdC Qa7 Qbh QaC QaL Qae Qar Qao.
Import asm.
Import Qj6 Qke.
Import list.
Import alist.
Import Base.
Import QT QaP Qao.
Import Qer QaI FrameIterationWork QJ Qab QaC.
Import Qbs QQ ProtectedGlobal Qae Qad.
Import Qul PlacedSites.
Import Qa6 RunInvCont.
Import SiteEm QiQ.
Import Qo0 QiY.
Import Qro HandlerFam3 CoreSites2 Qn5 CoreSites3.
Import Qbb SiteTracker.
Import QuG QjF QeN QqW Qws QoA Qc4 QKw Qhl Qeg Qgq Qof QhK QaL QIc QKG QKo QbJ QrT QDB QwG QDv QGM.
Import QCH Qkq LowCells QJn.
Import QJ9 QLd Qfq Qat QKk QEz Qdr QDu Qar Qa0 Qbk QaT Qbh Qau QK5 QaN QaX QgU QbX QbM QdC Qa7 QK6 Qp8 QKu.
Import panProps.
Import finite_map alist.
Import QK3 QLN QMB QNe QNf QMM QNq QNG QjZ QhC QLr Qf1 Qva QBE Qsu Qy8 Qa5 QBf QBF QCt QBm QNk Qkz QNE Qj5 Qa3 QNZ QM6 QNF QN6.
Import Parameters SourceSemantics.
Import option.
Import Qw4 Qe3 QhS Qms Qhi Qj0 Qh8.
Import Qom LinRel LinDom.
Import QEg QAA.
Import ZArith.
Import QIe QEL QJg QKl.
Import QDC RmdEffect ShaEffect.
Import QOC QIm QOf QCz QHq.
Import Qj6 SiteTracker Qkq.
Import Qae Qeg.
Import Classical.
Import QJ Qad QbJ Qkz QeN Qom.
Import QoA Qbk QDr Qn5 QLG Qbb QCA.
Import Qww Qm6 FirstDirectRows Qnr Qat Qha.
Import SiteTracker.
Import Qab QQ Qbh.
Import Qiq QSz QaP QaT Qa0 QjZ QCy QRp Qau Qae Qey QvH.
Import Qar QaL Qbs QaC Qao.
Import ffi.
Import QA1 Qb14 Qb16 Q7X Qc4 QaN QiG Qlf QbKz Qey Qat QbM Qa0 Qbh QaT Qbk QbW.
Import QgI Qdr Qau Qa7 Qar Qae QJ Qad Qab QQ QT QaP.
Import QaL QaC QkZ.
Import pan_commonProps.
Import Qat Qfq QbW Qiq.
Import QkZ.
Import SiteTracker ProtectedGlobal Qlf.
Import QZA.
Import Qa6 QlW QqB QaP Qhi.
Import Qars.
Import QatT Qdr QBq QgI Qbb QaC Qbk Qbh QaL Qey QWu QT QJ QQ Qae Qad Qab Qh8 Qhl QaX Qa0 Qar Qa7 QaT Qau QbMx QSM QdC QbM.
Open Scope N_scope.
  Theorem YfuD {F}(s t:state 64 F)(written second bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N) (packet stop msg fence first:word 64)(owns:word 64->N->Prop)(hp top:word 64)(lo:N):YlI written second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns s(fun _ _=>False) ->YbG s msg ->mapped s ->Yn s hp ->Yn t top ->aligned 3 top ->w2n hp<=w2n top<=w2n Yy -> (forall old fresh warm,List.Forall2(YaU s bs)(block_rows++[YaJ])old ->List.Forall2(YaU s tx)tx_rows fresh ->List.Forall2(YaU s msg)message_access_rows warm ->Ydc s hp owns((old++fresh)++warm) ->forall a,YiD bs tx msg((old++fresh)++warm)a ->lo<=w2n a/\w2n a+8<=w2n hp) ->lo<=floor ->lo<=w2n arr+128 ->lo<=w2n written ->w2n written<=w2n second -> (forall k,List.In k[strlit "bs";strlit "ts";strlit "bal_accounts";Yaf false] ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->memaddrs t=memaddrs s ->be t=be s ->(forall a,lo<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a) ->YlI written second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns t(fun _ _=>False) /\ YbG t msg.
Proof.
intros(h&a0&b0&X&H0&A0&Cap0&Gr&Bound&Prefix&Cover&Dir&Index)Ix M H Ht Al Span LkB Fl Ar Lw Ord Names D B Band.
pose proof(YmC s h hp H0 H)as E;subst h.
destruct(Yfu0 s t bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first hp top owns X lo M Dir Ix H Ht Al Span Cover Index LkB Fl Ar Names D B Band)as(RCt&Ixt&Covt&IxCt).
split;[|exact Ixt].
exists top,a0,b0,X;split;[exact Ht|split;[exact Al|split;[exact(proj2 Span)|split]]].
- apply(YxZ s t hp top _ _ Gr(proj1 Span)D B).
intros r b len c I Seg C.
destruct(Ydn s hp r b len(proj1(proj1 Gr r I))Seg)as(Lb&Hb).
assert(Ra:w2n written<=w2n(Yq r))by(destruct I as[<-|[<-|[]]];cbn;lia).
unfold YA in C;apply Band;lia.
- split;[intros p k O;destruct(Bound p k O)as(L&Sz&En);split;[exact L|split;[exact Sz|lia]]|].
exact(conj Prefix(conj Covt(conj RCt IxCt))).
Qed.
End QbN5.
Module QbN6.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT Qag QaV Qc4 Qa8 Qbg QQ Qaf QJ QY QG Qae.
Import Parameters.
Import SourceSemantics.
Import lemmas.
Import alignment.
Import QSM Qlf Qxe QsM SiteTracker Qau Qat.
Import QN QT QJ Qaf QaN Qag Qc4 ProtectedGlobal.
Import Qa8 QQ QY QaX Qae Qaq QaT QG QZ Qan Qdh QcG Qel Qbg QaV QcV.
Import words alignment.
Import panSem.
Import SourceSemantics Parameters.
Import Qau Qa7 Qlf Qae QZ QQ QJ QcI Q6q QN QT.
Import extra.
Import QN QT QQ QJ QiQ QZ QcG QaV Qbg QgU Qan QcV Qel Qgb Qag QbX Qab Qau Qfq Qa7 Qbv QcI Qae Qbi Qao.
Import asm.
Import Qj6 Qke.
Import list.
Import alist.
Import Base.
Import QT QN QaP Qao.
Import QZ Qer QaI FrameIterationWork QJ Qab.
Import Qbs QQ Qag ProtectedGlobal Qae QY.
Import Qaq Qaf.
Import Qul PlacedSites.
Import Qa6 RunInvCont.
Import SiteEm QiQ.
Import Qo0 QiY.
Import Qro HandlerFam3 CoreSites2 Qn5 CoreSites3.
Import Qbb SiteTracker.
Import QuG QjF QeN QqW Qws QoA Qc4 QG QKw Qhl Qan QaV Qa8 Qeg Qgq Qof QhK QIc QKG QKo QbJ QrT QDB QwG QDv QGM.
Import QCH Qkq LowCells QJn.
Import Qbv QJ9 QLd Qfq Qat QKk Qbg QuJ QEz Qdr QDu QaT Qau QK5 QaN QaX Qdh QcG QgU Qgb QcV Qel QbX Qa7 QK6 Qp8 QKu.
Import panProps.
Import finite_map alist.
Import QK3 QLN QMB QNe QNf QMM QNq QnJ QNG QjZ QhC QLr Qf1 Qva QBE Qsu Qy8 Qa5 QBf QBF QCt QBm QNk Qkz QNE Qj5 Qa3 QNZ QM6 QNF QN6.
Import Parameters SourceSemantics.
Import option.
Import Qch Qw4 Qe3 Qel Qa8 QhS Qms Qhi Qj0 Qh8 QcV.
Import Qom LinRel LinDom.
Import QEg QAA.
Import ZArith.
Import QIe QEL QJg QKl.
Import QDC RmdEffect ShaEffect.
Import QOC QcV QIm QOf QCz QHq.
Import Qj6 SiteTracker Qkq.
Import Qae QZ Qeg.
Import Classical.
Import QJ Qaq QbJ Qkz QeN Qom.
Import Qan QoA QDr Qn5 QLG QN Qbb QCA.
Import Qww Qm6 FirstDirectRows Qch Qnr Qat Qha.
Import SiteTracker.
Import Qab Qa8 Qag QQ.
Import Qiq QSz QaP QaT QjZ QCy QRp Qau Qae QvH.
Import Qbs Qbi QZ QcI Qbv Qao.
Import ffi.
Import QA1 Qb14 Qb16 Q7X Qan Qc4 QaN QiG Qlf Q5a Qat QaT.
Import Qdr Qag Qaf Qau Qa7 Qbi Qae QJ QZ QY Qab QQ QG QN QT QaP.
Import QcI QkZ.
Import pan_commonProps.
Import Qan Qat Qfq QY Qaf Qiq Qab.
Import QkZ QBq.
Import Qdr QaT Qae QaP.
Import Q7a SiteTracker QG Qag ProtectedGlobal Qlf QJ.
Import QZA Qbi QTP.
Import Qau QSM QcI.
Import QT QN QQ QdP Qp5 Qa6 QlW.
Import QZ QjF QfC Q5a Qa7 Qaq Qao QWu Qbv.
Import QqW QcK QaN.
Import ProtectedGlobal.
Import QZA QTP Qxe Qnr Q7X Qlf QbJB Qab QFK Qag QcI QaX QaV QIm Qb1e QoA Qb1h Qb1a Qeg.
Import QN QT QJ Qaf Qaq QY SiteTracker Qae.
Import QE7 QiQ QeN QEg QQ Qkz Qao QHq Qc4 Q7q QG Qan Qdu QpX QbJp QDB Qau QaT QZ Qa7 QbN2 QbN3 Qbv QcV QcG Qdh Qel Qbg QsM Q7a Qch Qbi QWu.
Local Opaque Yft.
Open Scope N_scope.
Example deleg_after_initialization:Yft Yd7 ProofBatch0087.QsM.Y3x ProofBatch0087.QsM.YfhV Ycy=false.
Proof. Local Transparent Yft. vm_compute;reflexivity. Qed.
  Theorem YfuE input ctxt s0 k(callD:state 64 HostMemory.HostMemory):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Ycy callD ->exists st(bs ws:word 64),reached QG.entry_call start YeB st/\reached YeB st Ycy callD/\ w2n ws+640<=w2n bs/\w2n YG<=w2n bs/\ forall p u,reached YeB st p u ->FLOOKUP(globals u)(strlit "bs")=Some(ValWord bs) /\FLOOKUP(globals u)Yh2=Some(ValWord ws).
Proof.
intros D start Root;assert(C:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct ProofBatch0087.QsM.journal_entry_checks as(_&_&_&Closed&Good).
destruct(Yfz _ _ _ Closed _ _ _ _ C Good deleg_after_initialization Root)as(q&st&Q&Visit&From).
pose proof(Yc3 Yd7 _ _ _ _ C Visit Q)as In;rewrite unique_initialized_tail in In;destruct In as[<-|[]].
destruct(Ycql input ctxt s0 k st D Visit)as(bs&ws&B&W&Room).
destruct(YcTH input ctxt s0 k st D Visit)as(hp&_&_& (bs' &tab&B' &_&Sp&_)).
rewrite B in B';injection B' as<-.
pose proof(YJ _ _ C _ _ Visit)as Cs.
exists st,bs,ws;split;[exact Visit|split;[exact From|split;[exact Room|split;[exact Sp|]]]].
intros p u R;split.
- rewrite(proj2(Yaj _ _(proj1 Qdh.block_pointer_after_init)_ st _ u Cs(proj2 Qdh.block_pointer_after_init)R));exact B.
- rewrite(proj2(Yaj _ _ workspace_table_checked YeB st _ u Cs eq_refl R));exact W.
Qed.
  Theorem YfuF {F}(start st s z:state 64 F)(bs ws:word 64)body1 ls1 rt1 rv bsR pl rows n bo arr tx log builder msg fence first child:mapped start ->base_addr start=n2w sourceBase ->w2n ws+640<=w2n bs ->w2n YG<=w2n bs -> (forall p u,reached YeB st p u ->FLOOKUP(globals u)(strlit "bs")=Some(ValWord bs) /\FLOOKUP(globals u)Yh2=Some(ValWord ws)) ->reached YeB st YmD s ->reached QG.entry_call start YmD s ->Yu1 s bsR pl rows n bo arr tx log builder msg fence first child ->QJ.entry_call s(strlit "recover_authority")[Ytm]body1 ls1 rt1 ->evaluate(body1,set_locals ls1(dec_clock s))=(Some(panSem.Return rv),z) ->forall hp r0,Yn s hp ->YaR s hp r0 ->Yj s msg 152=Word(Yq r0) ->YQZ s z(Yq r0).
Proof.
intros M Base Room Sp Keys Rs Rstart PL Enr Er hp r0 H Tr S0 c Cc.
pose proof(YJ _ _(proj1 M)_ _ Rstart)as Cs.
pose proof(entry_body _ _ _ _ _ _ Cs Enr)as Id;change(body1=Yk6)in Id;subst body1.
assert(Rec:YN YmD(strlit "recover_authority")[Ytm])by(split;reflexivity).
pose proof(YbI _ _ _ _ _ _ _ _ _ Rstart Rec Enr)as Re1.
pose proof(YbI _ _ _ _ _ _ _ _ _ Rs Rec Enr)as Re1st.
destruct PL as(RM&Links&_).
pose proof RM as(h0&_&_&_&H0&_&Lim&_&_&_&_&_&Gbs&_).
assert(Eb:bsR=bs).
{ pose proof(proj1(Keys _ _ Rs))as Kb;rewrite Gbs in Kb;injection Kb as E;exact E. }
subst bsR.
pose proof(Yfu9 s bs pl rows n bo arr tx log builder msg fence first child RM Links 168(or_introl eq_refl))as Above.
assert(La:Y8(memory s)child 168=Yq r0).
{ rewrite(proj1 Links);unfold Y8;unfold Yj in S0;rewrite S0;reflexivity. }
rewrite La in Above.
pose proof(YmC s hp h0 H H0)as E0;subst h0.
destruct(proj1 Tr)as(Bi&Wi&Si&Ri).
destruct(YcF s hp _ _ _ _ Ri Bi Si(Yq r0)88(or_introl(conj eq_refl eq_refl)))as(H88&_&Hh).
destruct Cc as(Lo&Hi).
change(memory z c=memory(set_locals ls1(dec_clock s))c).
assert(Cl:w2n c+8<=w2n hp)by lia.
assert(Cs1:w2n YG<=w2n c)by lia.
assert(Cw:w2n ws+640<=w2n c)by lia.
exact(Yfu7 start(set_locals ls1(dec_clock s))c ws M Base Re1(ex_intro _ hp(conj H(conj Cl Lim)))Cs1 Cw(fun p u R=>proj2(Keys p u(reached_trans _ _ _ _ _ _ Re1st R)))_ z Er I).
Qed.
End QbN6.
Module QbN7.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import QhK Qbb QaP.
Import ProtectedGlobal.
Import QbIO Q6q.
Import SiteTracker Qxe.
Import QT QN QJ Qc4.
Import alignment.
Import QhK QaP.
Import words alignment.
Import SourceSemantics Parameters.
Import Qab Qdu QWs Qao QJ QN QT QjA QcK Qb0l Qlf Qa2 Qb3g Qbb.
Import Base.
Import Qab Qa2 QPk.
Import QN QT QJ QaN Qc4 ProtectedGlobal.
Import QaX.
Import SourceSemantics.
Import QaT.
Import lemmas.
Import QgU QbX Qab Qau Qfq Qa7.
Import Qbs Qao.
Import panSem.
Import Qa7 Qlf Q6q QN QT Qab QJ Qau QiQ Qao.
Import asm.
Import Qj6 Qke.
Import list.
Import alist.
Import QT QN Qa2 QaP Qao.
Import Qer QaI FrameIterationWork QJ Qab.
Import Qbs ProtectedGlobal.
Import Qul PlacedSites.
Import Qa6 RunInvCont.
Import SiteEm QiQ.
Import Qo0 QiY.
Import Qro HandlerFam3 CoreSites2 Qn5 CoreSites3.
Import Qbb SiteTracker.
Import QuG QjF QeN QqW Qws QoA Qc4 QKw Qhl Qeg Qgq Qof QhK QIc QKG QKo QbJ QrT QDB QwG QDv QGM.
Import QCH Qkq LowCells QJn.
Import QJ9 QLd Qfq Qat QKk QEz Qdr QDu QaT Qau QK5 QaN QaX QgU QbX Qa7 QK6 Qp8 QKu.
Import panProps.
Import finite_map alist.
Import QK3 QLN QMB QNe QNf QMM QNq QNG QjZ QhC QLr Qf1 Qva QBE Qsu Qy8 Qa5 QBf QBF QCt QBm QNk Qkz QNE Qj5 Qa3 QNZ QM6 QNF QN6.
Import Parameters SourceSemantics.
Import option.
Import Qw4 Qe3 QhS Qms Qhi Qj0 Qh8.
Import Qom LinRel LinDom.
Import QEg QAA.
Import ZArith.
Import QIe QEL QJg QKl.
Import QDC RmdEffect ShaEffect.
Import QOC QIm QOf QCz QHq.
Import Qj6 SiteTracker Qkq.
Import Qeg Qa2.
Import Classical.
Import QJ QbJ Qkz QeN Qom.
Import QoA QDr Qao Qn5 QLG QN Qbb QCA.
Import Qww Qm6 FirstDirectRows Qnr Qat Qha.
Import SiteTracker.
Import Qab.
Import Qiq QSz QaP QaT QjZ QCy QRp Qau QvH.
Import ffi.
Import QA1 Qb14 Qb16 Q7X Qc4 QaN QiG Qlf Qat QaT.
Import Qdr Qau Qa7 QJ Qab QN QT QaP.
Import QkZ.
Import pan_commonProps.
Import Qat Qfq Qiq.
Import QkZ.
Import SiteTracker Qa2 ProtectedGlobal Qlf.
Import QZA.
Import QN QT Qa6 QlW QqB QaP QJ Qab Qhi.
Import Qars.
Import QatT Qdr QBq Qbb Qau Qa7 QaT QPk.
Open Scope N_scope.
Example witness_names_checked:forallb(fun key=>call_global_check key(preserves_key key 14)Ywv)dispatch_names=true.
Proof. vm_compute;reflexivity. Qed.
  Lemma YfuG {F}(e t:state 64 F)o:code e=Yi ->evaluate(Ywv,e)=(o,t) ->forall key,List.In key dispatch_names ->FLOOKUP(globals t)key=FLOOKUP(globals e)key.
Proof.
intros C Run key I.
pose proof(proj1(forallb_forall _ _)witness_names_checked key I)as Check;cbv beta in Check.
exact(YbP key _(YbL key 14)Ywv Check e t o C Run).
Qed.
End QbN7.
Module QbN8.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import panLang.
Import QQ QT QJ.
Import Ast.
Import lemmas.
Import alist.
Import panProps.
Import asm.
Import Qao Qbb Qa6 Qf1.
Import Parameters.
Import QaN Qva Qan Qcm QG.
Import Qke.
Import QJ ProtectedGlobal.
Import QY.
Import alignment.
Import Qan Qcm QhK QC4 QaP.
Import list.
Import extra.
Import QWs.
Import panSem panProps.
Import QT QJ QhK QG QY QQ Qbb QaP Qgq QWs QaI.
Import SourceSemantics.
Import QWs Qgq QT QG QQ QY Qc4 QbIO QaP QaMp QC4 QJ.
Import words alignment.
Import SourceSemantics Parameters.
Import Qyl QcK QOH QQg QcF QbKS QjA Qat Qfx QaI Qfp Qhl QSD QWs Qxe QFK QSM.
Import QaN Qc4 ProtectedGlobal.
Import QY QaX QaT QG QgU Qan QbX Qfq.
Import Qbs.
Import Qa7 Qlf Q6q QT QQ Qab QJ Qau QiQ Qao Qj6 Qke.
Import Base.
Import QT QaP Qao.
Import Qer QaI FrameIterationWork QJ Qab.
Import Qbs QQ ProtectedGlobal QY.
Import Qul PlacedSites.
Import Qa6 RunInvCont.
Import SiteEm QiQ.
Import Qo0 QiY.
Import Qro HandlerFam3 CoreSites2 Qn5 CoreSites3.
Import Qbb SiteTracker.
Import QuG QjF QeN QqW Qws QoA Qc4 QG QKw QC4 Qhl Qan Qcm Qeg Qgq Qof QhK QIc QKG QKo QbJ QrT QDB QwG QDv QGM.
Import QCH Qkq LowCells QJn.
Import QJ9 QLd Qfq Qat QKk QEz Qdr QDu QaT Qau QK5 QaN QaX QgU QbX Qa7 QK6 Qp8 QKu.
Import finite_map alist.
Import QK3 QLN QMB QNe QNf QMM QNq QNG QjZ QhC QLr Qf1 Qva QBE Qsu Qy8 Qa5 QBf QBF QCt QBm QNk Qkz QNE Qj5 Qa3 QNZ QM6 QNF QN6.
Import Parameters SourceSemantics.
Import option.
Import Qw4 Qe3 QhS Qms Qhi Qj0 Qh8.
Import Qom LinRel LinDom.
Import QEg QAA.
Import ZArith.
Import QIe QEL QJg QKl.
Import QDC RmdEffect ShaEffect.
Import QOC QIm QOf QCz QHq.
Import Qj6 SiteTracker Qkq.
Import Qeg.
Import Classical.
Import QJ QbJ Qkz QeN Qom.
Import Qcm Qan QoA QDr Qao Qn5 QLG Qbb QCA.
Import Qww Qm6 FirstDirectRows Qnr Qat Qha.
Import SiteTracker.
Import Qab QQ.
Import Qiq QSz QaP QaT QjZ QCy QRp Qau QvH.
Import ffi.
Import QA1 Qb14 Qb17 Qb16 Qb1L Q7X Qan Qc4 Qcm QaN QiG Qlf Qat QaT.
Import Qdr Qau Qa7 QJ QY Qab QQ QG QT QaP.
Import QkZ.
Import pan_commonProps.
Import Qat Qfq Qiq.
Import QkZ.
Import QZA.
Import QWs QjA QcK Qb0l Qb3g QaN.
Import ProtectedGlobal.
Import Qa6 QlW QqB QaP Qhi.
Import Qars.
Import QatT Qdr QBq Qbb Qh8 Qhl.
Import QaT.
Import QSM Qxe Qnr Q7X Qlf Qau Qa7 QbJB Qab QFK QaX QIm Qb1e QoA Qb1h Qb1a Qeg.
Import QT QJ QY SiteTracker.
Import QE7 QiQ QeN QEg QQ Qkz Qao QHq Qc4 QG Qan Qcm Qdu QpX QbJp QbJq QDB.
Import QbK7 QbJw QbJy QbEa QbEs QiQ Qke QSM Qat QdP Qp5 Qa6 QlW.
Import QjF QfC Qao QqW QeN QaN QpX Qlf Qab QcK QZA Qau QaT Qa7.
Import ProtectedGlobal.
Import Q6q.
Import QbJq SiteTracker Qxe.
Import QT QJ QG QQ QY Qc4 Qcm Qan QhK QaP.
Import QbIO QC4 Qgq.
Open Scope N_scope.
  Import QC4.
  Lemma YfuH {F}(start en:state 64 F):mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Ywv en ->forall v,reached(Yh guestFn_ws_get_account_optional)en YLh v ->Yb5 v Yc2 Yc1 YG.
Proof.
intros M B Re v P;exact(proj2(Yfky start v QC4.YLh M B eq_refl(reached_trans _ _ _ _ _ _ Re P))).
Qed.
End QbN8.
Module QbN9.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import QBp QiY Qbf QbIO QbFM QbIG QbId QT Qag Qav Qb9c QSb QCy Qan Qdn Qd4 Qyp Qhq QlB Qw6 QQ Qac Qai Qcj QfT Qj6 Qaf Qgq Qaq QJ QaW Qaj QFz QY QN SiteTracker QG QGo Qas Qad QbKR QbN8 QFY.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import asm.
Import Ast.
Import Parameters.
Import SourceSemantics.
Local Definition leaf_site:=YZB(strlit "ws_account_leaf").
Local Example leaf_excluded:forallb(YaG leaf_site YmP)(functions guestAst)=true/\ forallb(YaG leaf_site YjP)(functions guestAst)=true.
Proof. vm_compute;split;reflexivity. Qed.
Local Example nibble_same:forallb(Qag.entry_ok YQu Yf37)(functions guestAst)=true/\ Qag.keeps_key YQu Yf37 Ywv=true.
Proof. vm_compute;split;reflexivity. Qed.
Theorem YfuI input ctxt s0 k sys s t sp lower v base:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start main sys ->reached main sys Ywv s ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->FLOOKUP(globals sys)(strlit "bs")=Some(ValWord base) ->w2n base<=w2n Yy ->Ymz sp(globals s) ->lower<=clock t ->evaluate(Ywv,s)=(Some(panSem.Return v),t) ->forall a,scratchStart<=w2n a ->w2n sp<=w2n a ->memory t a=memory s a.
Proof.
intros D start main M B Sys Path U P Base BsBound Ptr Time Run a High Cap.
pose proof(reached_trans _ _ _ _ _ _ Sys Path)as Root.
pose proof(YJ _ _(proj1 M)_ _ Root)as C.
assert(Arena:Y7 s).
{ pose proof(evaluate_clock _ _ _ _ Run)as Clock.
refine(Yld leaf_site start s Ywv lower(proj1 leaf_excluded)(proj2 leaf_excluded)eq_refl eq_refl _ _ _ M B U P eq_refl Root ltac:(lia)).
- vm_compute;reflexivity.
- destruct tag;reflexivity.
- intros tag tail;destruct tag;reflexivity. }
destruct(Arena)as(hp&fp&top& (H&_) &_&L&_).
destruct(Ycv6 input ctxt s0 k sys Ywv s D Sys Path)as(bs&nib&G&N&Below).
assert(Nib:forall p u,reached Ywv s p u ->FLOOKUP(globals u)YQu=Some(ValWord nib)).
{ intros p u A;rewrite(proj2(Yaj _ _(proj1 nibble_same)_ _ _ _ C(proj2 nibble_same)A));exact N. }
assert(Fl:Yj9(Ylb 0)s)by(exists hp;split;[exact H|split;[lia|exact L]]).
assert(Sponge:w2n YG<=scratchStart)by(apply N.leb_le;vm_compute;reflexivity).
assert(Top:w2n Yy<=w2n a)by exact High.
assert(Fit:w2n bs<=w2n Yy).
{ destruct(YId input ctxt s0 k sys D Sys)as(b0&Bg&All).
destruct(All _ _ Path)as(G' &_);rewrite G in G';injection G' as<-.
rewrite Base in Bg;injection Bg as<-;exact BsBound. }
refine(Yfmj s t a nib _ 0 C ltac:(lia)ltac:(lia)Top Nib Fl(YfuH start s M B Root)_ Run Logic.I).
refine(witness_decoder_high start s a sp M B(YZA input ctxt s0 k D)Root Ptr Cap High _).
intros u At.
pose proof(Yw5 _ _ _ _ At)as Ex;rewrite Run in Ex;cbn[snd]in Ex.
refine(Yld YIj start u YwC lower decoder_call_writers decoder_call_setup eq_refl eq_refl _ _ _ M B U P eq_refl(reached_trans _ _ _ _ _ _ Root At)ltac:(lia)).
- vm_compute;reflexivity.
- destruct tag;reflexivity.
- intros tag tail;destruct tag;reflexivity.
Qed.
Theorem YfuJ input ctxt s0 k sys s t sp lower v base:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start main sys ->reached main sys(Yh guestFn_ws_storage_root_of)s ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->FLOOKUP(globals sys)(strlit "bs")=Some(ValWord base) ->w2n base<=w2n Yy ->Ymz sp(globals s) ->lower<=clock t ->evaluate(Yh guestFn_ws_storage_root_of,s)=(Some(panSem.Return v),t) ->forall a,scratchStart<=w2n a ->w2n sp<=w2n a ->memory t a=memory s a.
Proof.
intros D start main M B Sys Path U P Base Limit Ptr Time Run a High Cap.
pose proof(YJ _ _(proj1 M)_ _(reached_trans _ _ _ _ _ _ Sys Path))as C.
cbn[Yh guestFn_ws_storage_root_of body]in Run.
destruct(Yxj _ s s t _ _ _ _ _ v(lr0 _ _)Run)as(b&ls&rt&val&z&last&En&Body&L&Post& ->).
assert(Fn:FLOOKUP Yi(strlit "ws_get_account_optional")=Some([(strlit "addr",One)],(Ywv,One)))by(vm_compute;reflexivity).
pose proof(Qhq.lookup_body _ _ _ _ _ _ _ _ _ C En Fn)as ->.
assert(Visit:reached main sys Ywv(set_locals ls(dec_clock s))).
{ eapply reached_child;[exact Path|exact(bound_run _ _ _ _ _ _ _ _ _ En)]. }
assert(T:lower<=clock z).
{ pose proof(evaluate_clock _ _ _ _ Post)as E;change(clock last<=clock z)in E;exact(N.le_trans _ _ _ Time E). }
lazymatch type of Post with evaluate(?q,?y)=_=>pose proof(Ygj _(Yb2 8)q ltac:(vm_compute;reflexivity)y last _(Yda _ _ _ _ C L)Post)as Data;change(memory last a=memory s a);rewrite(f_equal fst Data:memory last=memory y)end.
exact(YfuI input ctxt s0 k sys _ z sp lower val base D M B Sys Visit U P Base Limit Ptr T Body a High Cap).
Qed.
Definition YfuK {F}(x:state 64 F)sp lower floor:=forall site y args b ls rt z v,lreach YKh x site y ->YN site(strlit "ws_storage_trie")args ->QJ.entry_call y(strlit "ws_storage_trie")args b ls rt ->Ymz sp(globals y) ->lower<=clock z ->evaluate(b,set_locals ls(dec_clock y))=(Some(panSem.Return v),z) ->YvD y z floor.
Theorem YfuL input ctxt s0 k sys x t sp lower v base floor:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start main sys ->reached main sys YKh x ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->FLOOKUP(globals sys)(strlit "bs")=Some(ValWord base) ->w2n base<=w2n Yy ->Ymz sp(globals x) ->lower<=clock t ->evaluate(YKh,x)=(Some(panSem.Return v),t) ->scratchStart<=floor ->w2n sp<=floor ->YfuK x sp lower floor ->Yfgd x floor.
Proof.
intros D start main M B Sys Path U P Base Limit Ptr Time Run High Bound Trie site y f args b ls rt z val At Here Cases En Body.
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys Path))as Mx.
pose proof(YffP x y YKh sp site Mx Ptr(proj1(proj2 storage_cursor_checks))At)as K.
pose proof(reached_child _ _ _ _ _ _(Yaa _ _ _ _ At)(Qj6.call_child _ _ _ _ _ _ _ Here En))as Call.
pose proof(YaP _ _ _ _ Call)as T;rewrite Run,Body in T;cbn[snd]in T.
destruct Cases as[->| ->];[|exact(Trie site y args b ls rt z val At Here En K(N.le_trans _ _ _ Time T)Body)].
assert(Fn:FLOOKUP Yi(strlit "ws_storage_root_of")=Some([(strlit "addr",One)],(Yh guestFn_ws_storage_root_of,One)))by(vm_compute;reflexivity).
pose proof(Qhq.lookup_body _ _ _ _ _ _ _ _ _(Yda _ _ _ _(proj1 Mx)At)En Fn)as ->.
intros a A;exact(YfuJ input ctxt s0 k sys _ z sp lower val base D M B Sys(reached_trans _ _ _ _ _ _ Path Call)U P Base Limit K(N.le_trans _ _ _ Time T)Body a(N.le_trans _ _ _ High A)(N.le_trans _ _ _ Bound A)).
Qed.
End QbN9.
Module QbNA.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import QiY QbIG QbIJ QT Qav Qhq QQ Qac Qai Qcj QfT Qj6 QJ QY QN SiteTracker QG Qar6 QbID Qae Qas Qcx QFz QbN9.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import asm.
Import Ast.
Import Parameters SourceSemantics.
Import panProps.
Definition YfuM {F}(h:state 64 F)(rec:word 64)lower:=forall x z v sp,reached(Yh guestFn_op_sload)h YKh x ->Ymz sp(globals x) ->w2n sp<=w2n rec ->evaluate(YKh,x)=(Some(panSem.Return v),z) ->lower<=clock z ->YfuK x sp lower(w2n rec).
Example trie_entry_excluded:forallb(YaG Yfex YmP)(functions guestAst)=true/\ forallb(YaG Yfex YjP)(functions guestAst)=true.
Proof. vm_compute;split;reflexivity. Qed.
Definition YfuN {F}(h:state 64 F)lower:=forall en z v,reached(Yh guestFn_op_sload)h YwA en ->evaluate(YwA,en)=(Some(panSem.Return v),z) ->lower<=clock z ->exists hp ws item,Yn en hp/\sourceBase<=w2n ws/\YbY en hp ws item.
Theorem YfuO {F}(start h:state 64 F)rec lower:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start(Yh guestFn_op_sload)h ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->YfuN h lower ->YfuM h rec lower.
Proof.
intros M Base H U P Cache x t r sp At Ptr Bound Run Time site y args b ls rt z v L Here En K T Body.
pose proof(reached_trans _ _ _ _ _ _ At(Yaa _ _ _ _ L))as Site.
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ H Site))as My.
pose proof(Qhq.lookup_body _ _ _ _ _ _ _ _ _(proj1 My)En cache_decl)as ->.
pose proof(reached_child _ _ _ _ _ _ Site(Qj6.call_child _ _ _ _ _ _ _ Here En))as Call.
set(e:=set_locals ls(dec_clock y))in*.
pose proof(reached_trans _ _ _ _ _ _ H Call)as Path.
destruct(Cache e z v Call Body T)as(hp&ws&item&Heap&Low&Ready).
assert(A:Y7 e).
{ refine(Yld Yfex start e YwA lower(proj1 trie_entry_excluded)(proj2 trie_entry_excluded)eq_refl eq_refl _ _ _ M Base U P _ Path _).
- vm_compute;reflexivity.
- destruct tag;reflexivity.
- intros tag tail;destruct tag;reflexivity.
- vm_compute;reflexivity.
- exact(N.le_trans _ _ _ T(evaluate_clock _ _ _ _ Body)). }
destruct A as(h0&fp&sp0&Pt&O).
assert(E:Yn e h0)by exact(proj1 Pt).
unfold Yn in E,Heap;rewrite Heap in E;injection E as<-.
change(FLOOKUP(globals e)(strlit "scratch_ptr")=Some(ValWord sp))in K.
rewrite(proj2(proj2 Pt))in K;injection K as ->.
intros a High;exact(Yffn e z hp fp sp ws item v(path_mapped _ _ _ _ M Path)Pt O Low Ready Body a(N.le_trans _ _ _ Bound High)).
Qed.
End QbNA.
Module QbNB.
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
Import alignment.
Import Ast.
Import Parameters SourceSemantics.
Import Parameters.
Import panSem.
Import alist.
Import panProps.
Import list.
Import SourceSemantics.
Import Base.
Import words alignment.
Import HostMemory.
Import finite_map alist.
Import SourceSemantics Parameters.
Import QT QN QJ QG QQ QY Qav Qae Qad Qc4 Qao Qbb Qa6 Qf1.
Import ProtectedGlobal.
Import QaN Qva Qbo Qah Qke QhK QaP QWs Qai Qgq QaI Qac QaT Qab Qh8 Qhl QaX Qdu Qk5 QaCl QbJ Qb0 Qcx Qb3p Qgj QgU QbX Qau Qfq Qa7 QasI Q6B Qar6 Qeg Qe3 QhS Qms Qhi Qj0 QaYA QOS QfC QrI QasP Qof QlW QqB QhC Q8U QtE Qa0a Q0y Qa0y QaBZ Qgv QXi Qha QdP QaR Qqm Q8m QaZt QiY QaY7 QayG Qsu QO2 QPC Q8C Qcw QaoF QayN QbID QayJ QavF QZh QiQ Q6y Qfp Qom QrT QfA QayP QayV QayY.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Definition YfuP:=Eval vm_compute in grow_preparation 18(List.map strlit["ws_storage_root_of";"memeq";"htab_get";"decode_witness_to_mpt";"htab_set";"heap_mark";"alloc";
"keccak256";"trie_lookup";"heap_release";"rlp_decode_fully";"u256_from_be"]).
Definition YfuQ f:=existsb(fun k=>bool_decide(f=k))YfuP.
Example cache_free_checked:forallb(YaG Yfex YfuQ)(functions guestAst)=true/\Yfex YwA=true.
Proof. vm_compute;split;reflexivity. Qed.
  Lemma YfuR {F}p(s u:state 64 F):code s=Yi ->excludes_site Yfex YfuQ p=true ->reached p s YwA u ->False.
Proof.
intros C X R;pose proof(YaS Yfex YfuQ(proj1 cache_free_checked)p s YwA u C X R)as Bad.
rewrite(proj2 cache_free_checked)in Bad;discriminate Bad.
Qed.
Lemma YfuS {F}(s t:state 64 F)g e:evaluate(If g(panLang.Return e)Skip,s)=(None,t) ->t=s.
Proof.
intro E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;destruct(eval s g)as[[[test]| | ]|]in E;try discriminate E.
destruct(negb _)in E;[rewrite(evaluate_eqn(panLang.Return _))in E;cbn[evaluate_body]in E;destruct(eval s e)in E;[destruct(_<=?_)in E|];discriminate E|rewrite(evaluate_eqn Skip)in E;now injection E].
Qed.
Local Lemma entries_return_clock {F} root(s:state 64 F)p u:reached root s p u ->clock(snd(evaluate(root,s)))<=clock(snd(evaluate(p,u))).
Proof. intro Path;induction Path;[reflexivity|eapply N.le_trans;[exact IHPath|eapply YFb;eassumption]]. Qed.
Local Lemma storage_get_binding:Ycs=DecCall(strlit "r")(Comb[One;One;One;One])(strlit "ws_get_storage")[Var Local(strlit "addr");Var Local(strlit "key")](panLang.Return(Var Local(strlit "r"))).
Proof. reflexivity. Qed.
  Theorem YfuT input ctxt s0 k sys before cache h lower ws item:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->reached(Yh guestFn_process_unchecked_system_transaction)sys Ycs before ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->Ya5 start ws ->Yn before h ->w2n h<=w2n Yy ->YbY before h ws item ->lower<=clock(snd(evaluate(Ycs,before))) ->reached Ycs before YwA cache ->exists h',Yn cache h' /\YbY cache h' ws item.
Proof.
intros D start Sys Pre U P Work H Hi WC Time Path.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys Pre))as Mb.
pose proof(proj1 Mb)as Cb.
rewrite storage_get_binding in Path,Time.
destruct(Ya4 _ _ _ _ Path)as[(Bad&_)|(p&u&Edge&Tail)];[discriminate Bad|].
pose proof Edge as Edge0;inversion Edge;subst.
2:{ exfalso;destruct(Ya4 _ _ _ _ Tail)as[(Bad&_)|(q&e&No&_)];[discriminate Bad|inversion No]. }
match goal with Enter:QJ.entry_call before _ _ _ _ _|-_=>pose proof Enter as(vs&_&Lookup&_)end.
assert(Decl:FLOOKUP Yi(strlit "ws_get_storage")=Some([(strlit "addr",One);(strlit "key",One)],(YyL,Comb[One;One;One;One])))by(vm_compute;reflexivity).
unfold lookup_code in Lookup;rewrite Cb,Decl in Lookup;destruct(_&&_)%bool in Lookup;[injection Lookup as<- _ _|discriminate Lookup].
pose proof(reached_child _ _ _ _ _ _(reached_root _ _)Edge0)as R1.
lazymatch type of Tail with reached _ ?en _ _=>set(en1:=en)in*end.
assert(C1:code en1=Yi)by exact Cb.
unfold YyL in Tail,R1;cbn[Yh guestFn_ws_get_storage body]in Tail,R1.
  destruct(Ya4 _ _ _ _ Tail)as[(Bad&_)|(p1&u1&E1&T1)];[discriminate Bad|].
pose proof E1 as E1c;inversion E1;subst.
all:try solve[exfalso;refine(YfuR _ _ _ _ _ T1);first[exact C1|match goal with Enter:QJ.entry_call _ ?f _ _ _ _|-_=>let A:=fresh in assert(A:YfuQ f=true)by(vm_compute;reflexivity);exact(YeL _ _(proj1 cache_free_checked)_ _ _ _ _ _ C1 Enter A)end]].
match goal with|Enter:QJ.entry_call en1 _ _ ?b _ _,Run:evaluate(?b,?x)=(Some(panSem.Return _),?y)|-_=>rename Enter into Enter1;rename Run into RootRun;set(e0:=x)in*;set(z0:=y)in*end.
pose proof Enter1 as(vs1&_&Look1&_).
assert(RootDecl:FLOOKUP Yi(strlit "ws_storage_root_of")=Some([(strlit "addr",One)],(Yh guestFn_ws_storage_root_of,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look1;rewrite C1,RootDecl in Look1;destruct(_&&_)%bool in Look1;[injection Look1 as Eb _ _|discriminate Look1].
rewrite<-Eb in RootRun;change(evaluate(Yh guestFn_ws_storage_root_of,e0)=(Some(panSem.Return val),z0))in RootRun.
assert(R2:reached(DecCall(strlit "r")(Comb[One;One;One;One])(strlit "ws_get_storage")[Var Local(strlit "addr");Var Local(strlit "key")](panLang.Return(Var Local(strlit "r"))))before(Yh guestFn_ws_storage_root_of)e0).
{ rewrite<-Eb in Enter1;refine(reached_trans _ _ _ _ _ _ R1(reached_child _ _ _ _ _ _(reached_root _ _)_));eapply bound_run;exact Enter1. }
assert(Clock:lower<=clock z0).
{ pose proof(entries_return_clock _ _ _ _ R2)as Cl;rewrite RootRun in Cl;cbn[snd]in Cl;lia. }
rewrite<-storage_get_binding in R2.
destruct(Yeo4 input ctxt s0 k sys e0 z0 lower h h ws item _ D Sys(reached_trans _ _ _ _ _ _ Pre R2)U P H(conj(N.le_refl _)Hi)Work(Yxv before e0 h ws item eq_refl WC)RootRun Clock)as(stop&Hz&Bz&Wz&_).
lazymatch type of T1 with reached _ ?x _ _=>set(u1:=x)in*end.
assert(Me0:mapped e0)by exact(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys(reached_trans _ _ _ _ _ _ Pre R2))).
assert(Cu1:code u1=Yi)by exact(proj1(YI _ _ _ _ RootRun Me0)).
  destruct(Ya4 _ _ _ _ T1)as[(Bad&_)|(p2&v2&E2&T2)];[discriminate Bad|].
inversion E2;subst.
all:try solve[exfalso;refine(YfuR _ _ _ _ _ T2);first[exact Cu1|match goal with Enter:QJ.entry_call _ ?f _ _ _ _|-_=>let A:=fresh in assert(A:YfuQ f=true)by(vm_compute;reflexivity);exact(YeL _ _(proj1 cache_free_checked)_ _ _ _ _ _ Cu1 Enter A)end]].
match goal with|Enter:QJ.entry_call u1 _ _ ?b _ _,Run:evaluate(?b,?x)=(Some(panSem.Return _),?y)|-_=>rename Enter into Enter2;rename Run into EqRun;set(e1:=x)in*;set(z2:=y)in*end.
pose proof Enter2 as(vs2&_&Look2&_).
assert(EqDecl:exists ps sh,FLOOKUP Yi(strlit "memeq")=Some(ps,(Yh guestFn_memeq,sh)))by(eexists;eexists;vm_compute;reflexivity).
destruct EqDecl as(ps&sh&EqD).
unfold lookup_code in Look2;rewrite Cu1,EqD in Look2;destruct(_&&_)%bool in Look2;[injection Look2 as Eb2 _ _|discriminate Look2].
rewrite<-Eb2 in EqRun.
assert(EqFr:Yl z2=Yl e1)by exact(Y0T e1 z2 _ Cu1 EqRun).
lazymatch type of T2 with reached _ ?x _ _=>set(u2:=x)in*end.
assert(Cu2:code u2=Yi).
{ change(code(Yl u2)=Yi);change(code(Yl z2)=Yi);rewrite EqFr;exact Cu1. }
  destruct(Ya4 _ _ _ _ T2)as[(Bad&_)|(p3&v3&E3&T3)];[discriminate Bad|].
inversion E3;subst.
all:try solve[exfalso;refine(YfuR _ _ _ _ _ T3);first[exact Cu2|(match goal with R:evaluate(_,?e)=(_,?z)|-code _=Yi=>change(code z=Yi);rewrite(proj1(proj2(proj2(proj2(proj2(proj2(proj2(evaluate_invariants _ _ _ _ R))))))));exact Cu2 end)|(lazymatch goal with|-excludes_site _ _ _=true=>vm_compute;reflexivity end)]].
match goal with Skip:evaluate(If _ _ _,u2)=(None,?w)|-_=>pose proof(YfuS _ _ _ _ Skip)as Same;subst w end.
  destruct(Ya4 _ _ _ _ T3)as[(Bad&_)|(p4&v4&E4&T4)];[discriminate Bad|].
inversion E4;subst.
all:try solve[exfalso;refine(YfuR _ _ _ _ _ T4);first[exact Cu2|(match goal with R:evaluate(_,?e)=(_,?z)|-code _=Yi=>change(code z=Yi);rewrite(proj1(proj2(proj2(proj2(proj2(proj2(proj2(evaluate_invariants _ _ _ _ R))))))));exact Cu2 end)|(lazymatch goal with|-excludes_site _ _ _=true=>vm_compute;reflexivity end)|match goal with Enter:QJ.entry_call _ ?f _ _ _ _|-_=>let A:=fresh in assert(A:YfuQ f=true)by(vm_compute;reflexivity);exact(YeL _ _(proj1 cache_free_checked)_ _ _ _ _ _ Cu2 Enter A)end]].
match goal with Enter:QJ.entry_call u2 _ _ ?b _ _|-_=>rename Enter into Enter4 end.
pose proof Enter4 as(vs4&_&Look4&_).
unfold lookup_code in Look4;rewrite Cu2,cache_decl in Look4;destruct(_&&_)%bool in Look4;[injection Look4 as<- _ _|discriminate Look4].
assert(Fr:forall x,Yl x=Yl u2 ->Yl x=Yl z0).
{ intros x Ex;rewrite Ex;change(Yl z2=Yl z0);rewrite EqFr;reflexivity. }
destruct(Ya4 _ _ _ _ T4)as[(_& <-)|(p5&v5&E5&T5)].
- lazymatch goal with|-exists _,Yn ?c _/\_=>assert(F0:Yl c=Yl z0)by(apply Fr;reflexivity);exists stop;split;[change(Yn(Yl c)stop);rewrite F0;exact Hz|exact(Yxv z0 c stop ws item F0 Wz)]end.
- exfalso;unfold YwA in E5;cbn[Yh guestFn_ws_storage_trie body]in E5.
inversion E5;subst;refine(YfuR _ _ _ _ _ T5);first[exact Cu2|(match goal with R:evaluate(_,?e)=(_,?z)|-code _=Yi=>change(code z=Yi);rewrite(proj1(proj2(proj2(proj2(proj2(proj2(proj2(evaluate_invariants _ _ _ _ R))))))));exact Cu2 end)|(lazymatch goal with|-excludes_site _ _ _=true=>vm_compute;reflexivity end)].
Qed.
  Local Abbreviation index_body:=(Yh guestFn_idx_start_storage).
End QbNB.
Module QbNC.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf.
Open Scope N_scope.
Import Qaq Qav Q6B Qar6 QbID.
Definition YfuU(p:prog 64):=Yfex p||match p with|panLang.Call _ f _|DecCall _ _ f _ _=>bool_decide(f=strlit "ws_get_storage") &&negb(bool_decide(p=Ycs)) |_=>false end.
Definition YfuV f:=negb(bool_decide(f=strlit "ws_storage_trie")).
Definition YfuW:=excludes_site YfuU YfuV.
Definition YfuX(d:funname*(list(varname*shape)*(prog 64*shape))):=bool_decide(fst d=strlit "ws_get_storage")||YaG YfuU YfuV d.
Example checked_reader_table:forallb YfuX(functions guestAst)=true.
Proof. vm_compute;match goal with|-context[?d(?a= ?b)]=>destruct(d(a=b));[reflexivity|congruence]end. Qed.
Lemma YfuY fs f ps b sh:FLOOKUP(FUPDATE_LIST FEMPTY fs)f=Some(ps,(b,sh)) ->forallb YfuX fs=true ->f<>strlit "ws_get_storage" ->YfuV f=true ->YfuW b=true.
Proof.
intros L T N A;rewrite FLOOKUP_FUPDATE_LIST in L;destruct(ALOOKUP _ _)as[v|]eqn:V;[|discriminate L];injection L as ->.
apply ALOOKUP_In in V;apply List.in_rev in V;rewrite forallb_forall in T;specialize(T _ V).
unfold YfuX,YaG in T;cbn[fst snd]in T;rewrite A in T;destruct(bool_decide _)eqn:B;[apply bool_decide_spec in B;contradiction|exact T].
Qed.
Local Opaque guestAst.
Lemma YfuZ {F} p(s:state 64 F)f args b ls rt:code s=Yi ->QJ.entry_call s f args b ls rt ->YN p f args ->negb(YfuU p)=true ->YfuV f=true ->YfuW b=true \/p=Ycs.
Proof.
intros C(vs&_&L&_)Here Good A.
destruct(decide(f=strlit "ws_get_storage"))as[->|N].
- right;apply Bool.negb_true_iff in Good;apply Bool.orb_false_iff in Good as[_ Test].
destruct p;cbn[YN]in Here;try contradiction;destruct Here as[->_];change(bool_decide(strlit "ws_get_storage"=strlit "ws_get_storage"))with true in Test;rewrite Bool.andb_true_l in Test;apply Bool.negb_false_iff in Test;now apply bool_decide_spec in Test.
- left;unfold lookup_code in L;rewrite C in L.
destruct(FLOOKUP Yi f)as[[ps[q sh]]|]eqn:D;[|discriminate L].
destruct(_&&_)%bool in L;[injection L as<- _ _|discriminate L].
exact(YfuY _ _ _ _ _ D checked_reader_table N A).
Qed.
Lemma Yfua {F} p(s:state 64 F)q u:code s=Yi ->child_run p s q u ->YfuW p=true ->YfuW q=true \/p=Ycs.
Proof.
intros C Step;destruct Step;unfold YfuW;cbn[excludes_site];intros Q;try solve[left;exact Q];apply andb_true_iff in Q as[Good Q];try solve[left;exact Q].
- apply andb_true_iff in Q;tauto.
- apply andb_true_iff in Q;tauto.
- apply andb_true_iff in Q;left. clear Good;destruct(negb _);tauto.
- apply(YfuZ(panLang.Call kind f args)_ _ _ _ _ _ C H(conj eq_refl eq_refl)Good).
destruct kind as[[dst[[tag[k h]]|]]|];try exact Q;apply andb_true_iff in Q;tauto.
- apply(YfuZ(DecCall key sh f args q)_ _ _ _ _ _ C H(conj eq_refl eq_refl)Good);apply andb_true_iff in Q;tauto.
- apply andb_true_iff in Q;tauto.
- apply andb_true_iff in Q;tauto.
Qed.
Theorem Yfub {F}(h en:state 64 F):code h=Yi ->reached(Yh guestFn_op_sload)h YwA en ->exists before,reached(Yh guestFn_op_sload)h Ycs before/\ reached Ycs before YwA en.
Proof.
intros C R;assert(All:forall p u,reached(Yh guestFn_op_sload)h p u ->YfuW p=true \/exists before,reached(Yh guestFn_op_sload)h Ycs before/\ reached Ycs before p u).
{ intros p u Site;induction Site;[left;vm_compute;reflexivity|].
destruct IHSite as[Safe|(v&At&Within)].
- destruct(Yfua _ _ _ _(YJ _ _ C _ _ Site)H Safe)as[S| ->];[left;exact S|].
right;eexists;split;[exact Site|eapply reached_child;[apply reached_root|exact H]].
- right;exists v;split;[exact At|eapply reached_child;eassumption]. }
destruct(All _ _ R)as[Bad|Ok];[discriminate Bad|exact Ok].
Qed.
Import SourceSemantics Parameters.
Import QbNA QbNB Qb0 QQ QG Qai Qae Qad Qcx Qan QaW QY.
Definition Yfuc {F}(start h:state 64 F):=forall before,reached(Yh guestFn_op_sload)h Ycs before ->exists hp ws item,Yn before hp/\w2n hp<=w2n Yy/\ Ya5 start ws/\YbY before hp ws item.
Theorem Yfud input ctxt s0 k sys h lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in mapped start ->reached QG.entry_call start main sys ->reached main sys(Yh guestFn_op_sload)h ->lower<=clock(snd(evaluate(main,sys))) ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->Yfuc start h ->YfuN h lower.
Proof.
intros D start main M Sys At Time U P Before en z v Cache Run End.
destruct(Yfub h en(YJ _ _(proj1 M)_ _(reached_trans _ _ _ _ _ _ Sys At))Cache)as(x&Mark&Tail).
destruct(Before x Mark)as(hp&ws&item&Heap&Limit&Work&Ready).
pose proof(reached_trans _ _ _ _ _ _ At Mark)as Site.
destruct(YfuT input ctxt s0 k sys x en hp lower ws item D Sys Site U P Work Heap Limit Ready(N.le_trans _ _ _ Time(YaP _ _ _ _ Site))Tail)as(next&H&R).
exists next,ws,item;split;[exact H|split;[|exact R]].
exact(N.le_trans sourceBase(w2n YG)_ ltac:(vm_compute;discriminate)(proj1 Work)).
Qed.
End QbNC.
Module QbND.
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
Import Qcd Qaq QN QT QJ Qav Qk5 SiteTracker.
Import QTB QY QCy QbEn Q6B QbFO Qch Qhq QbNC QZQ Qb0 Qbx Qay Qa9 QQ.
Definition world_mark:=YZB(strlit "ws_get_storage").
Definition read_helpers:=Eval vm_compute in grow_preparation 20(source_callees YfU).
Definition read_member:=Ydx read_helpers.
Definition Yfue:=Eval vm_compute in grow_preparation 20(List.filter(fun f=>negb(bool_decide(f=strlit "get_storage")))(callees(Yh guestFn_op_sload))).
Definition Yfuf:=Ydx Yfue.
Example storage_scope_checks:forallb(YaG world_mark read_member)(functions guestAst)=true/\ forallb(YaG(fun _=>false)read_member)(functions guestAst)=true/\ excludes_site(fun _=>false)read_member YfU=true/\ forallb(YaG world_mark Yfuf)(functions guestAst)=true/\ forallb(fun f=>bool_decide(f=strlit "get_storage")||Yfuf f)(callees(Yh guestFn_op_sload))=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem Yfug {F}(h y:state 64 F):code h=Yi ->reached(Yh guestFn_op_sload)h Ycs y ->exists site x args ls rt,lreach(Yh guestFn_op_sload)h site x/\ YN site(strlit "get_storage")args/\ QJ.entry_call x(strlit "get_storage")args YfU ls rt/\ lreach YfU(set_locals ls(dec_clock x))Ycs y.
Proof.
intros C At.
destruct storage_scope_checks as(M&G&B&Outside&All).
destruct(YfUn _ _ _ _ At)as[L|(site&x&f&args&b&ls&rt&L&Here&En&Rest)].
{ exfalso;refine(YkS _ _ _ _(strlit "ws_get_storage") [Var Local(strlit "addr");Var Local(strlit "key")]_ L(conj eq_refl eq_refl));vm_compute;reflexivity. }
pose proof(Yda _ _ _ _ C L)as Cx.
pose proof(YKs _ _ _ _(Qch.lreach_sub _ _ _ _ L)Here)as In.
pose proof(proj1(forallb_forall _ _)All f In)as Cases.
apply orb_true_iff in Cases as[Get|Other].
- apply bool_decide_spec in Get;subst f.
assert(Fn:FLOOKUP Yi(strlit "get_storage")=Some([(strlit "addr",One);(strlit "key",One)],(YfU,Comb[One;One;One;One])))by(vm_compute;reflexivity).
pose proof(Qhq.lookup_body _ _ _ _ _ _ _ _ _ Cx En Fn)as ->.
exists site,x,args,ls,rt;split;[exact L|split;[exact Here|split;[exact En|]]].
exact(YOy _ _ _(set_locals ls(dec_clock x))_ _ M G B Cx Rest eq_refl).
- pose proof(YeL _ _ Outside _ _ _ _ _ _ Cx En Other)as Check.
pose proof(YaS _ _ Outside _(set_locals ls(dec_clock x))_ _ Cx Check Rest)as Bad.
discriminate Bad.
Qed.
Import QbNA Qai Qac QG.
Import SourceSemantics Parameters.
Definition Yfuh {F}(start h:state 64 F)bs pl rows n bo arr tx log builder msg fence first:=forall site x args ls rt,lreach(Yh guestFn_op_sload)h site x ->YN site(strlit "get_storage")args ->QJ.entry_call x(strlit "get_storage")args YfU ls rt ->FLOOKUP(globals x)sk_key=Some(ValWord(YD bs)) /\ exists ws item,Ya5 start ws/\YfYS ws item bs/\ YfYK ws item(set_locals ls(dec_clock x))bs pl rows n bo arr tx log builder msg fence first.
Theorem Yfui {F}(start h:state 64 F)bs pl rows n bo arr tx log builder msg fence first:mapped h ->Yal bs tx ->Yfuh start h bs pl rows n bo arr tx log builder msg fence first ->Yfuc start h.
Proof.
intros M Order Get y At.
destruct(Yfug h y(proj1 M)At)as(site&x&args&ls&rt&L&Call&En&Inside).
destruct(Get site x args ls rt L Call En)as(Sk&ws&item&Work&Key&Layout).
pose proof(path_mapped _ _ _ _ M(Yaa _ _ _ _ L))as Mx.
destruct(YfYU(set_locals ls(dec_clock x))y ws item bs pl rows n bo arr tx log builder msg fence first Ycs[Var Local(strlit "addr");Var Local(strlit "key")]Mx Key Layout Sk Order Inside(conj eq_refl eq_refl))as(hp&Heap&_&Limit&_&Cache).
exists hp,ws,item;exact(conj Heap(conj Limit(conj Work Cache))).
Qed.
Theorem Yfuj input ctxt s0 k sys h lower bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in mapped start ->reached QG.entry_call start main sys ->reached main sys(Yh guestFn_op_sload)h ->lower<=clock(snd(evaluate(main,sys))) ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->Yal bs tx ->Yfuh start h bs pl rows n bo arr tx log builder msg fence first ->YfuN h lower.
Proof.
intros D start main M Sys At Time U P Order Get.
exact(Yfud input ctxt s0 k sys h lower D M Sys At Time U P(Yfui start h bs pl rows n bo arr tx log builder msg fence first(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys At))Order Get)).
Qed.
End QbND.
Module QbNE.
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
Import Base.
Import words alignment.
Import panSem.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Ast HostMemory.
Import asm.
Import Parameters SourceSemantics.
Import extra.
Import Qez QaD QcQ Qat QT QU Qan Q0Z QgN Qm0 QQ QbO Q9s Qt5 Qod QQb Qb9l QYh QY6 Qac Qai QjH QJ Qb0 QgS Qab QY QaL QaQ QQX QG QaT Qae Qbs QyJ.
Open Scope N_scope.
  Section AccountWatch.
Variable base:word 64.
Theorem Yfuk {F} root(start s t s0:state 64 F)key ret bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qat.builder_region)msg fence first(owns:word 64->N->Prop):let RM:=fun u=>Yam u bs pl rows n bo arr tx log builder msg fence first in let RO:=fun u=>YZ u bs tx msg fence first owns in mapped start ->reached root start block_lookup_tail s ->RM s ->RO s ->frozen owns base s0 s ->owns bs 80 ->owns tx 72 ->owns fence(w2n first-w2n fence) ->Yfm s bs key ->Ya s(strlit "addr")key ->YHt root start(fun u=>RM u/\RO u/\frozen owns base s0 u) ->evaluate(block_lookup_tail,s)=(Some(panSem.Return ret),t) ->RM t/\RO t/\frozen owns base s0 t.
Proof.
intros RM RO Map Visit Tables TablesO Fz BsR TxR MsgR Phase Addr Witness Run.
pose proof(path_mapped _ _ _ _ Map Visit)as Ms.
destruct(Yqj _ _ s t key ret Visit(proj1 Ms)Addr Run)as[Frame|(mark&marked&before&done_&value&AtMark&Entry&Key&Write&Next&_&AtWitness&Read&Exit)].
- exact(conj(Ycr s t _ _ _ _ _ _ _ _ _ _ _ _ Frame Tables)(conj(YhI s t _ _ _ _ _ _ Frame TablesO)(frozen_frame owns base s0 s t Frame Fz))).
- assert(Mm:mapped mark)by(change(mapped(Yl mark));rewrite Entry;exact Ms).
pose proof(Ycr s mark _ _ _ _ _ _ _ _ _ _ _ _ Entry Tables)as Tm.
pose proof(YhI s mark _ _ _ _ _ _ Entry TablesO)as TmO.
pose proof(frozen_frame owns base s0 s mark Entry Fz)as Fm.
assert(Tz:RM marked/\RO marked).
{ destruct(YiP s mark bs key Entry Phase)as[(Linked&Lo&Hi)|Heap].
- split;[exact(proj1(Y9U mark marked bs pl rows n bo arr tx log builder msg fence first key value Tm Linked Lo Hi Mm Key Write))|].
exact(proj1(Yf3Z mark marked bs pl rows n bo arr tx log builder msg fence first owns key value TmO BsR TxR MsgR Linked Lo Hi Mm Key Write)).
- split;[exact(YdaB mark marked bs pl rows n bo arr tx log builder msg fence first key value Tm Heap Mm Key Write)|].
exact(Yf3a mark marked bs pl rows n bo arr tx log builder msg fence first owns key value TmO BsR TxR MsgR Heap Mm Key Write). }
pose proof(frozen_owned owns base s0 mark marked(YfXq mark marked bs tx msg fence first owns value TmO Mm Write)Fm)as Fz2.
destruct Tz as(Tz&TzO).
pose proof(Ycr marked before _ _ _ _ _ _ _ _ _ _ _ _ Next Tz)as Tb.
pose proof(YhI marked before _ _ _ _ _ _ Next TzO)as TbO.
destruct(Witness before done_ ret AtWitness(conj Tb(conj TbO(frozen_frame owns base s0 marked before Next Fz2)))Read)as(Wd&WdO&WdF).
exact(conj(Ycr done_ t _ _ _ _ _ _ _ _ _ _ _ _ Exit Wd)(conj(YhI done_ t _ _ _ _ _ _ Exit WdO)(frozen_frame owns base s0 done_ t Exit WdF))).
Qed.
Local Definition optional_tail_t:=YnA(Yh guestFn_get_account_optional).
Theorem Yful {F} root(start s t s0:state 64 F)key ret bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qat.builder_region)msg fence first(owns:word 64->N->Prop):let RM:=fun u=>Yam u bs pl rows n bo arr tx log builder msg fence first in let RO:=fun u=>YZ u bs tx msg fence first owns in mapped start ->reached root start(Yh guestFn_get_account_optional)s ->RM s ->RO s ->frozen owns base s0 s ->owns bs 80 ->owns tx 72 ->owns fence(w2n first-w2n fence) ->account_key_phase true s tx key ->Yfm s bs key ->Ya s(strlit "addr")key ->YHt root start(fun u=>RM u/\RO u/\frozen owns base s0 u) ->evaluate(Yh guestFn_get_account_optional,s)=(Some(panSem.Return ret),t) ->RM t/\RO t/\frozen owns base s0 t.
Proof.
intros RM RO Map Visit Tables TablesO Fz BsR TxR MsgR Phase Block Addr Witness Run.
pose proof(path_mapped _ _ _ _ Map Visit)as Ms.
rewrite(proj1 installed_account_marks)in Run.
destruct(YaE(Yd5 8 "addr")optional_tail_t s t ret eq_refl Run)as(u&Mark&Tail).
destruct(account_mark_step true s u bs pl rows n bo arr tx log builder msg fence first key Tables Phase Ms Addr Mark)as(Ru&PhaseU).
destruct(Yf3Q true s u bs pl rows n bo arr tx log builder msg fence first owns key TablesO BsR TxR MsgR Phase Ms Addr Mark)as(RuO&_).
pose proof(frozen_owned owns base s0 s u(YfXp s u bs tx msg fence first owns(Build_record_table 8 20 24 32)"addr" key TablesO(or_introl eq_refl)Ms Addr Mark)Fz)as Fu.
pose proof(Y1C s u bs pl rows n bo arr tx log builder msg fence first key Tables Block Ms Addr Mark)as BlockU.
assert(AtTail:reached root start optional_tail_t u).
{ rewrite(proj1 installed_account_marks)in Visit;exact(reached_child _ _ _ _ _ _ Visit(seq_right_run _ _ _ _ Mark)). }
pose proof(path_mapped _ _ _ _ Map AtTail)as Mu.
pose proof(YED s u key Addr Mark)as Au.
destruct(YyX _ _ u t key ret AtTail(proj1 Mu)Au Tail)as[Same|(mark&marked&last&value&AddrM&Entry&MarkM&AtBlock&Read&Exit)].
- exact(conj(Ycr u t _ _ _ _ _ _ _ _ _ _ _ _ Same Ru)(conj(YhI u t _ _ _ _ _ _ Same RuO)(frozen_frame owns base s0 u t Same Fu))).
- assert(Mm:mapped mark)by(change(mapped(Yl mark));rewrite Entry;exact Mu).
pose proof(Ycr u mark _ _ _ _ _ _ _ _ _ _ _ _ Entry Ru)as Rm.
pose proof(YhI u mark _ _ _ _ _ _ Entry RuO)as RmO.
pose proof(frozen_frame owns base s0 u mark Entry Fu)as Fm.
destruct(account_mark_step false mark marked bs pl rows n bo arr tx log builder msg fence first key Rm(account_key_phase_frame false u mark tx key Entry(PhaseU eq_refl))Mm AddrM MarkM)as(Rmark&_).
destruct(Yf3Q false mark marked bs pl rows n bo arr tx log builder msg fence first owns key RmO BsR TxR MsgR(account_key_phase_frame false u mark tx key Entry(PhaseU eq_refl))Mm AddrM MarkM)as(RmarkO&_).
pose proof(frozen_owned owns base s0 mark marked(YfXp mark marked bs tx msg fence first owns(Build_record_table 8 20 24 32)"addr" key RmO(or_introl eq_refl)Mm AddrM MarkM)Fm)as Fmk.
pose proof(Y1C mark marked bs pl rows n bo arr tx log builder msg fence first key Rm(YiP u mark bs key Entry BlockU)Mm AddrM MarkM)as BlockZ.
destruct(Yfuk root start marked last s0 key value bs pl rows n bo arr tx log builder msg fence first owns Map AtBlock Rmark RmarkO Fmk BsR TxR MsgR BlockZ(YED mark marked key AddrM MarkM)Witness Read)as(Lm&Lo&Lf).
exact(conj(Ycr last t _ _ _ _ _ _ _ _ _ _ _ _ Exit Lm)(conj(YhI last t _ _ _ _ _ _ Exit Lo)(frozen_frame owns base s0 last t Exit Lf))).
Qed.
Lemma Yfum {F}(u:state 64 F)bs tx msg fence first owns hp a:YZ u bs tx msg fence first owns ->Yn u hp ->tracked owns base a ->w2n a+8<=w2n hp.
Proof.
intros(h&old&fresh&warm&H&_&_&_&_&_&_&_&_&_&_&_&_&_&_&Bounds)Hp(_&b&len&O&C1&C2).
unfold Yn in H,Hp;rewrite Hp in H;injection H as ->.
destruct(Bounds b len O)as(_&_&E);lia.
Qed.
  Lemma Yfun input ctxt initial k sys s t ret0 lower bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qat.builder_region)msg fence first(owns:word 64->N->Prop)(s0:state 64 HostMemory.HostMemory):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let start:=set_clock k initial in reached QG.entry_call start(Yh guestFn_get_account)s ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->evaluate(Yh guestFn_get_account,s)=(Some(panSem.Return ret0),t) ->lower<=clock t ->reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->reached(Yh guestFn_process_unchecked_system_transaction)sys(Yh guestFn_get_account)s ->Ya5 start base ->owns base 40 ->w2n YG<=w2n bs ->owns(n2w 88)(w2n bs+80-88) ->YHt(Yh guestFn_get_account)s(fun u=>Yam u bs pl rows n bo arr tx log builder msg fence first/\YZ u bs tx msg fence first owns/\frozen owns base s0 u).
Proof.
intros D start Root U P Run Low Sys At Work Below Sponge P88 en last v AtW(Rm&Ro&Fz)Read.
destruct(Yf3g input ctxt initial k s t ret0 lower bs pl rows n bo arr tx log builder msg fence first owns D Root U P Run Low Sponge P88 en last v AtW(conj Rm Ro)Read)as(Rl&Rol).
split;[exact Rl|split;[exact Rol|]].
pose proof(QY.reached_trans _ _ _ _ _ _ Root AtW)as Visit.
destruct Work as(Front&_&_&nib&Nib&Before).
pose proof(eq_trans(Yj3 input ctxt initial k sys after_block_read en D Sys(QY.reached_trans _ _ _ _ _ _ At AtW))Nib)as NibNow.
pose proof Rm as(hp&old&fresh&warm&H&Al&Hi&BsTx&TxF&Fence&Msg&First&Bs&_).
pose proof Ro as(h&os&fs&ws&Hh&_&_&_&_&_&_&_&_&_&_&_&_&_&_&Bounds).
unfold Yn in Hh,H;rewrite H in Hh;injection Hh as<-.
pose proof(Bounds base 40 Below)as Fit.
pose proof(Ya7 _ _ _ _ _ _ _ _ AtW Run Read)as Tl.
destruct(Yx6 input ctxt initial k en last lower base hp nib v D Visit U P ltac:(lia)H Al ltac:(lia)Front NibNow Before Read)as(next&Hn&Aln&Span&BG&TG&Dom&Be&Keep).
intros a T;rewrite(Keep a(proj1 T)(Yfum en bs tx msg fence first owns hp a Ro H T));exact(Fz a T).
Qed.
  End AccountWatch.
End QbNE.
Module Qmq.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import panLang.
Import QaC QZQ QcC Qjn QZ QT Qag QU Qav QQ Qha QYh QaQ QN Qar Qau QnX QaT QxZ Qae Qa7 QcI Qad.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import extra.
Import ListNotations.
Import alignment.
Definition Ynh ws item bs pl rows n bo arr tx log builder fence first b len:=YS bs pl rows n bo arr tx log builder fence first b len \/Yop ws item b len.
Lemma YFS {F}(s:state 64 F)ws item kb bs pl rows n bo arr tx log builder msg fence first:YbQ s ws item kb bs pl rows n bo arr tx log builder msg fence first ->YZ s bs tx msg fence first(Ynh ws item bs pl rows n bo arr tx log builder fence first).
Proof.
intros((h&Ptr&_&_&Low&C) &_&_&hp&old&fresh&warm& (H&Al&Lim&BT&TF&FM&MF&FH&Bs&Ts&Bl&Tx&W& (Items&Pairs) &ND&Bounds) &Sep).
unfold Yn in Ptr,H;rewrite H in Ptr;injection Ptr as<-.
exists hp,old,fresh,warm.
refine(conj H(conj Al(conj Lim(conj BT(conj TF(conj FM(conj MF(conj FH(conj Bs(conj Ts(conj Bl(conj Tx(conj W(conj(conj _ Pairs)(conj ND _))))))))))))))).
- intros q I;destruct(Items q I)as(R&A);split;[exact R|].
intros b len c k[Old|New]Seg;[exact(A _ _ _ _ Old Seg)|exact(Sep q I _ _ _ _ New Seg)].
- intros b len[Old|New];[exact(Bounds b len Old)|exact(YlB s hp ws item Low C b len New)].
Qed.
Lemma YP5 {F}(s:state 64 F)ws item kb bs pl rows n bo arr tx log builder msg fence first:Yaz s ws item ->YfYS ws item bs -> (forall b len,Yop ws item b len ->YU b len kb 32) ->YZ s bs tx msg fence first(Ynh ws item bs pl rows n bo arr tx log builder fence first) ->YbQ s ws item kb bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros L A K(hp&old&fresh&warm&H&Al&Lim&BT&TF&FM&MF&FH&Bs&Ts&Bl&Tx&W& (Items&Pairs) &ND&Bounds).
refine(conj L(conj A(conj K _)));exists hp,old,fresh,warm;split.
- refine(conj H(conj Al(conj Lim(conj BT(conj TF(conj FM(conj MF(conj FH(conj Bs(conj Ts(conj Bl(conj Tx(conj W(conj(conj _ Pairs)(conj ND _))))))))))))))).
+intros q I;destruct(Items q I)as(R&Apart);split;[exact R|].
intros b len c k Old Seg;exact(Apart _ _ _ _(or_introl Old)Seg).
+intros b len Old;exact(Bounds b len(or_introl Old)).
- intros q I b len c k New Seg;exact(proj2(Items q I)_ _ _ _(or_intror New)Seg).
Qed.
Local Example setter_ws:keeps_key(strlit "ws")Ynm(Yh guestFn_htab_set)=true.
Proof. vm_compute;reflexivity. Qed.
Theorem Yfuo {F}(s t:state 64 F)ws item kb bs pl rows n bo arr tx log builder msg fence first o row r hp key value ret:YbQ s ws item kb bs pl rows n bo arr tx log builder msg fence first ->List.In row(owner_rows o) ->Yj s(owner_record o bs tx msg)(record_offset row)=Word(Yq r) ->YaR s hp r ->Yn s hp ->aligned 3 hp ->w2n hp<=w2n Yy ->YK8(Yq r)(array_order(table_arrays_at r))(Yc9(table_arrays_at r))key hp(Yav r) ->mapped s ->Ya s(strlit "t")(Yq r) ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->YbQ t ws item kb bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros P Member Field Row H Al Lim Sup M T K V Run.
pose proof(YFS s ws item kb bs pl rows n bo arr tx log builder msg fence first P)as Tables.
set(O:=Ynh ws item bs pl rows n bo arr tx log builder fence first).
assert(BsR:O bs 80)by(left;left;left;left;split;reflexivity).
assert(TxR:O tx 72)by(left;left;right;split;reflexivity).
assert(MsgR:O fence(w2n first-w2n fence))by(left;right;split;reflexivity).
destruct(Yf3L s t bs pl rows n bo arr tx log builder msg fence first O o row r hp key value ret Tables BsR TxR MsgR Member Field Row H Al Lim Sup M T K V Run)as(stop&target&Ptr& (Grow&Cap) &_&_&_&Post&Keep).
destruct P as((h&Old&_&_&Low&C) &A&Gap&_).
refine(YP5 t ws item kb bs pl rows n bo arr tx log builder msg fence first _ A Gap Post).
unfold Yn in Old,H;rewrite H in Old;injection Old as<-.
destruct Post as(h' &_&_&_&Hp&Align&_).
unfold Yn in Hp,Ptr;rewrite Ptr in Hp;injection Hp as<-.
exists stop;refine(conj Ptr(conj Align(conj Cap(conj Low _)))).
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
refine(YiR s t hp stop ws item C Grow _ D B _).
- exact(Yap _ _(proj1 decoder_keeps_ws) (_,s)(proj1 M)setter_ws _ _ Run).
- intros b len a Reg Cell;exact(Keep b len a(or_intror Reg)Cell).
Qed.
End Qmq.
Module QbNF.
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
Import QjC QbNE QhU Qmq QcC Qjn Qat QT Qag QU Qan QSf Qah QQ Qt5 Qod QxQ Qb9l QYh Qac Qai Qog Qaf QJ Qb0 QgS QY Qbi QaL QaQ QN QG Qae Qbs QyJ.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Local Lemma tracked_account(base:word 64)input ctxt initial k root scope s t ret bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qat.builder_region)msg fence first(owns:word 64->N->Prop):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let start:=set_clock k initial in let RM:=fun u=>Yam u bs pl rows n bo arr tx log builder msg fence first in let RO:=fun u=>YZ u bs tx msg fence first owns in reached QG.entry_call start root scope ->reached root scope(Yh guestFn_get_account)s ->RM s ->RO s ->owns bs 80 ->owns tx 72 ->owns fence(w2n first-w2n fence) ->w2n YG<=w2n bs ->forall key,account_key_phase true s tx key ->Yfm s bs key ->Ya s(strlit "addr")key ->YHt root scope(fun u=>RM u/\RO u/\frozen owns base s u) ->evaluate(Yh guestFn_get_account,s)=(Some(panSem.Return ret),t) ->RM t/\RO t/\frozen owns base s t.
Proof.
intros D start RM RO Root Visit Tables TablesO BsR TxR MsgR Sponge key Kp Kb Ka Witness Run.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst initial D)|exact(YQ guestAst _ initial D)]).
pose proof(path_mapped _ _ _ _ M Root)as Ms.
refine(YNH input ctxt initial k root scope s t ret(fun u=>RM u/\RO u/\frozen owns base s u)D Root Visit(conj Tables(conj TablesO(fun a _=>eq_refl)))_ _ _ _ Run).
- intros u v E(A&B&C);exact(conj(Ycr u v bs pl rows n bo arr tx log builder msg fence first E A)(conj(YhI u v bs tx msg fence first owns E B)(frozen_frame owns base s u v E C))).
- intros u(Live&_);destruct Live as(hp&old&fresh&warm&Ptr&Align&Hi&BsFit&TxFit&Fence&Msg&First&_).
exists hp;split;[exact Ptr|split;[exact Align|lia]].
- intros u v hp next(A&B&C)Fr;split;[exact(YJl u v bs pl rows n bo arr tx log builder msg fence first hp next A Fr)|split;[exact(YtW u v bs tx msg fence first owns hp next B Fr)|]].
intros a T;rewrite(table_older_words _ _ _ _ Fr a(Yfum base u bs tx msg fence first owns hp a B(table_heap_before _ _ _ _ Fr)T));exact(C a T).
- intros en last v At Fr Ad(A&B&C)Opt.
pose proof(account_key_phase_frame true s en tx key Fr Kp)as Phase.
pose proof(YiP s en bs key Fr Kb)as Block.
pose proof(Ad key Ka)as Addr.
exact(Yful base root scope en last s key v bs pl rows n bo arr tx log builder msg fence first owns Ms At A B C BsR TxR MsgR Phase Block Addr Witness Opt).
Qed.
Theorem Yfup input ctxt initial k sys s t ret lower ws item kb bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let start:=set_clock k initial in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->reached(Yh guestFn_process_unchecked_system_transaction)sys(Yh guestFn_get_account)s ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->evaluate(Yh guestFn_get_account,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->Ya5 start ws ->w2n YG<=w2n bs ->forall key,account_key_phase true s tx key ->Yfm s bs key ->Ya s(strlit "addr")key ->YbQ s ws item kb bs pl rows n bo arr tx log builder msg fence first ->YbQ t ws item kb bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros D start Sys At U P Run Time Work Sponge key Kp Kb Ka Prefix.
pose proof(QY.reached_trans _ _ _ _ _ _ Sys At)as Visit.
pose proof(YJ _ start(evaluate_decls_functions _ guestAst initial D)_ _ Visit)as Code.
pose proof(YFS s ws item kb bs pl rows n bo arr tx log builder msg fence first Prefix)as Tables.
set(O:=Ynh ws item bs pl rows n bo arr tx log builder fence first).
assert(BsR:O bs 80)by(left;left;left;left;split;reflexivity).
assert(TxR:O tx 72)by(left;left;right;split;reflexivity).
assert(MsgR:O fence(w2n first-w2n fence))by(left;right;split;reflexivity).
assert(P88:O(n2w 88)(w2n bs+80-88))by(left;left;left;right;right;right;right;right;split;reflexivity).
assert(WsR:O ws 40)by(right;left;split;reflexivity).
destruct Prefix as((hp&H&Al&Lim&Low&C) &Gap&Buf&h&old&fresh&warm&Layout&_).
assert(RM:Yam s bs pl rows n bo arr tx log builder msg fence first)by(exists h,old,fresh,warm;exact Layout).
destruct(tracked_account ws input ctxt initial k(Yh guestFn_get_account)s s t ret bs pl rows n bo arr tx log builder msg fence first O D Visit(reached_root _ _)RM Tables BsR TxR MsgR Sponge key Kp Kb Ka(Yfun ws input ctxt initial k sys s t ret lower bs pl rows n bo arr tx log builder msg fence first O s D Visit U P Run Time Sys At Work WsR Sponge P88)Run)as((stop&_&_&_&Ptr&A&Cap&_) &Post&Keep).
refine(YP5 t ws item kb bs pl rows n bo arr tx log builder msg fence first _ Gap Buf Post).
exists stop;refine(conj Ptr(conj A(conj Cap(conj Low _)))).
destruct(YfXt s t(w2n hp)ret Code(ex_intro _ hp(conj H(conj(N.le_refl _)Lim)))Run)as(next&N&Grow&_).
unfold Yn in Ptr;rewrite Ptr in N;injection N as<-.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&B&_).
refine(YiR s t hp stop ws item C Grow _ Dom B _).
- exact(Yap _ _(proj1 ws_pointer_after_init) (Yh guestFn_get_account,s)Code eq_refl _ _ Run).
- intros b len a Reg Cell;apply Keep;split;[|exists b,len;exact(conj(or_intror Reg)Cell)].
destruct Cell as(L&_);destruct Reg as[(-> & ->)|Seg];[exact L|].
destruct C as(_&_&_&Bound&Ready).
pose proof(YtS s hp item Ready b len Seg);lia.
Qed.
End QbNF.
Module QZY.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QkO QeR QcC Qjn Qat QfK Qa2 Qao Qbm Qey QQ Qfd Qac Qcp QJ Qaj Qar Qau Qds QKH Qae Qad.
Open Scope N_scope.
Local Opaque evaluate.
Local Example stack_ws:forallb(preserves_key(strlit "ws")7)Y5c=true.
Proof. vm_compute;reflexivity. Qed.
Lemma Yfuq {F} stmt(s t:state 64 F)fuel r:Yel(effect_function YcP fuel)stmt=true ->mapped s ->evaluate(stmt,s)=(r,t) ->YaZ r ->FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals s)(strlit "ws").
Proof.
intros Static M Run Flow.
set(P:=fun x:state 64 F=>FLOOKUP(globals x)(strlit "ws")=FLOOKUP(globals s)(strlit "ws")).
assert(Transport:forall x y,Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y).
{ intros x y Eq D B K;unfold P;rewrite(f_equal snd Eq:globals y=globals x);exact K. }
refine(Yu9 stmt s P Transport _(YpQ stmt s P Transport YcP _ M fuel)M stmt Static s r t(reached_root _ _)eq_refl Run Flow).
intros site f args Check Here x p ls rt o z Visit Kx Enter Body Good.
pose proof(path_mapped _ _ _ _ M Visit)as Mx.
destruct Enter as(vs&_&L&_);rewrite(proj1 Mx)in L.
exact(eq_trans(YbL _ 7 f((proj1(forallb_forall _ _))stack_ws f(YCi f Check))vs p ls rt L(set_locals ls(dec_clock x))z o(proj1 Mx)Body)Kx).
Qed.
Section Cache.
Context {F:Type} (ws:word 64)(item:table_instance)(kb bs pl rows n bo arr tx log:word 64)(builder:builder_region)(msg fence first:word 64).
Local Abbreviation C:=(fun x:state 64 F=>YbQ x ws item kb bs pl rows n bo arr tx log builder msg fence first).
Lemma YyK(s t:state 64 F): (forall k,List.In k YmO ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals s)(strlit "ws") ->memaddrs t=memaddrs s ->be t=be s -> (forall a,w2n a+8<=scratchStart ->memory t a=memory s a) ->C s ->C t.
Proof.
intros Keys Ws D B Keep((h&H&A&Cap&Low&R) &KeyAway&BufAway&hp&old&fresh&warm&Layout&Sep).
assert(Ptr:forall p,Yn s p ->Yn t p)by(intros p P;unfold Yn;rewrite Keys;[exact P|cbn;tauto]).
split.
- exists h;refine(conj(Ptr h H)(conj A(conj Cap(conj Low _)))).
refine(YiR s t h h ws item R(N.le_refl _)Ws D B _).
intros c len q Seg Fit;apply Keep.
pose proof(YlB s h ws item Low R c len Seg)as(_&_&End).
change(w2n Yy)with scratchStart in Cap;unfold YA in Fit;lia.
- split;[exact KeyAway|split;[exact BufAway|]].
exists hp,old,fresh,warm;split;[|exact Sep].
pose proof Layout as(P&Al&Max&_).
refine(YrP s t bs pl rows n bo arr tx log builder msg fence first hp hp old fresh warm Layout(Ptr hp P)Al(conj(N.le_refl _)Max)_ _ D B _).
+apply Keys;cbn;tauto.
+apply Keys;cbn;tauto.
+intros q Cell;apply Keep.
exact(N.le_trans _ _ _(YtT s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm Layout q Cell)Max).
Qed.
Lemma Yfur stmt(s t:state 64 F)ev rec fuel r:Yel(effect_function YcP fuel)stmt=true ->mapped s ->YH ev ->Ya6 s ev rec ->evaluate(stmt,s)=(r,t) ->YaZ r ->C s ->C t.
Proof.
intros Check M Fr St Run Flow.
destruct(Yt1 stmt s t ev rec fuel r Check M Fr St Run Flow)as(_&Keys&Keep).
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
refine(YyK s t _(Yfuq stmt s t fuel r Check M Run Flow)D B Keep).
intros k I;apply Keys;apply in_or_app;right;apply in_or_app;now left.
Qed.
End Cache.
End QZY.
Module QFe.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QjC QbFW QbNF QZY Qjn QZ QT QkL Qan Qah Qql Qgy QaU QsP QdI QdN QyO QQ Qa9 QbF Qe8 Qac Qai QJ QaW Qb0 Qab QY QN QkG QbFY QG Qad.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Lemma YcT {F}(x y:state 64 F)ws item kb bs pl rows n bo arr tx log builder msg fence first:Yl y=Yl x ->YbQ x ws item kb bs pl rows n bo arr tx log builder msg fence first ->YbQ y ws item kb bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros Eq Live.
refine(YyK ws item kb bs pl rows n bo arr tx log builder msg fence first x y _ _ _ _ _ Live).
- intros k _;rewrite(f_equal(@globals 64 _)Eq:globals y=globals x);reflexivity.
- rewrite(f_equal(@globals 64 _)Eq:globals y=globals x);reflexivity.
- exact(f_equal(@memaddrs 64 _)Eq).
- exact(f_equal(@be 64 _)Eq).
- intros a _;rewrite(f_equal(@memory 64 _)Eq:memory y=memory x);reflexivity.
Qed.
Theorem Yfus input ctxt s0 k sys h t r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first cm target a b ws item kb:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in let body:=Yh guestFn_op_selfbalance in reached QG.entry_call start main sys ->reached main sys body h ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yal bs tx ->nested_frames root stack((ev,rec)::tail) ->w2n cm+40<=scratchStart ->Yj h ev 112=Word cm ->Yj h cm 32=Word target -> (w2n target+20<=w2n bs \/(w2n Yy<=w2n target/\w2n target+20<=dimword 64) \/forall en,reached body h(Yh guestFn_get_account)en ->Yec en bs tx target) ->Ya5 start ws ->let P:=fun s=>YbQ s ws item kb bs pl rows n bo arr tx log builder msg fence first/\ rj_inv h ev rec tail l bs tx msg fence first s/\ YeT s bs pl rows n bo arr tx log builder msg fence first/\ Ydg s bs pl rows n bo arr tx log builder msg fence first ev a b in P h ->evaluate(body,h)=(r,t) ->Yah r ->P t.
Proof.
intros D start main body Sys At U V Time Floor Order N Lim C Target TK Work P Live Run End.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ _ _ _ D)]).
pose proof(reached_trans _ _ _ _ _ _ Sys At)as Root.
destruct(YaM _ _ _ N)as((Fr&Gap&_) &_).
refine(YfYn body h h t ev cm target r P(reached_root _ _) (path_mapped _ _ _ _ M Root)Fr Lim C Target _ _ _ _ Live Run End).
- intros x(_&J&_);exact(proj1(proj1(proj1(proj1 J)))).
- intros x y F(Cc&J&Ix&L).
pose proof(proj1(proj1(proj1 J)))as St.
split;[exact(YcT x y ws item kb bs pl rows n bo arr tx log builder msg fence first F Cc)|].
exact(conj(YjV x y h root stack ev rec tail l bs tx msg fence first N F J) (conj(proj2(YkF x y ev rec bs pl rows n bo arr tx log builder msg fence first F(conj St Ix))) (proj2(Yhw x y ev rec bs pl rows n bo arr tx log builder msg fence first a b F(conj St L))))).
- intros stmt x y o fuel Check Mx(Cc&J&Ix&L)Call Flow.
pose proof(proj1(proj1(proj1 J)))as St.
split;[exact(Yfur ws item kb bs pl rows n bo arr tx log builder msg fence first stmt x y ev rec fuel o Check Mx Fr St Call Flow Cc)|].
exact(conj(Yt5 x y h root stack ev rec tail l bs tx msg fence first stmt fuel o Check Mx N J Call Flow) (conj(proj2(YrG stmt x y ev rec fuel o bs pl rows n bo arr tx log builder msg fence first Check Mx Fr(conj St Ix)Call Flow)) (proj2(Ytd stmt x y ev rec fuel o bs pl rows n bo arr tx log builder msg fence first a b Check Mx Fr(conj St L)Call Flow)))).
- intros en z v Site Key(Cc&J&Ix&L)Get.
pose proof(reached_trans _ _ _ _ _ _ At Site)as Visit.
pose proof(YaP _ _ _ _ Visit)as T;rewrite Get in T;cbn[snd]in T.
destruct(Yfo en ev rec(proj1(proj1 J)))as(sp&Sp&Low&Cap).
assert(Mode:Yec en bs tx target).
{ destruct TK as[Lo|[Hi|Gen]];[exact(YddD en bs pl rows n bo arr tx log builder msg fence first target(proj1 Ix)Lo)|now left|exact(Gen en Site)]. }
destruct(Ygl en bs tx target(proj2(proj2(proj1 Ix)))Mode)as(Kp&Kb).
split;[exact(Yfup input ctxt s0 k sys en z v lower ws item kb bs pl rows n bo arr tx log builder msg fence first D Sys Visit U V Get(N.le_trans _ _ _ Time T)Work Floor target Kp Kb Key Cc)|].
split.
+exact(YPn input ctxt s0 k en z v lower h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first sp D(reached_trans _ _ _ _ _ _ Sys Visit)U V Get(N.le_trans _ _ _ Time T)N J(proj1 L)Floor target Kp Kb Key Sp Low Cap).
+exact(YfYj input ctxt s0 k sys en z target v ev sp lower bs pl rows n bo arr tx log builder msg fence first a b D Sys Visit U V Time Floor Order Ix Key Mode Fr L Sp ltac:(lia)Get).
Qed.
End QFe.
Module QbNG.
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
Import QFt Qat QT Qag QU QfX QEH Qhj Qvk QaF Qao QaE QaU Qm4 QQ QbF Qbd QaA Qcp QJ Qab Qaj QrL QgM QN Qau QJV Qds Qap Qae QbW.
Open Scope N_scope.
Import Ast.
Local Opaque evaluate Yi dispatcher guestAst.
Definition YU6 {F}(x y:state 64 F):Prop:=Yl y=Yl x \/ (mapped x/\memaddrs y=memaddrs x/\be y=be x/\ (forall k,List.In k Yi7 ->FLOOKUP(globals y)k=FLOOKUP(globals x)k) /\ FLOOKUP(globals y)(Yaf true)=FLOOKUP(globals x)(Yaf true)).
Section RowsDispatch.
Context {F:Type}(bs pl rows n bo arr tx:word 64)(floor:word 64)(log kbuf address:word 64) (builder:builder_region)(msg fence first:word 64)(lo:N)(items:list table_instance).
Local Abbreviation P:= (fun x:state 64 F=>YbK x bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items).
Hypothesis Before:w2n bs+80<=w2n log.
Hypothesis After:w2n log+YP<=w2n tx.
Lemma Yfut(s t:state 64 F)stmt r:P s ->evaluate(stmt,s)=(r,t) -> (forall k,List.In k YmO ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) -> (forall k,List.In k[journal_key;strlit "journal";strlit "journal_cap"] ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) -> (forall a,w2n a+8<=scratchStart ->memory t a=memory s a) ->P t.
Proof.
intros Live Run Keys Journal Words.
pose proof Live as(prior& (rn&_&_&_&_& (hp&old&fresh&warm&H&Al&Max&_) &_) &_).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
refine(Yxr s t hp hp bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items Live _ Journal Before After).
constructor;[exact H|unfold Yn;rewrite Keys by(cbn;tauto);exact H|exact Al|exact(conj(N.le_refl _)Max)|apply Keys;cbn;tauto|apply Keys;cbn;tauto|exact Dom|exact Byte|].
intros a End;apply Words;exact(N.le_trans _ _ _ End Max).
Qed.
Theorem Yfuu(Q:state 64 F->Prop) (Keep:forall x y,YU6 x y ->(forall a,w2n a+8<=scratchStart ->memory y a=memory x a) ->Q x ->Q y) (s t:state 64 F)(op:word 64)ev rec:eval s Yar=Some(ValWord op) ->mapped s ->YH ev ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev -> (forall z r,evaluate(dispatcher,YaY s op)=(r,z) ->Yah r ->P z/\Q z/\Ya6 z ev rec) ->evaluate(Yz,s)=(None,t) ->P t/\Q t/\Ya6 t ev rec.
Proof.
intros Fetch M Fr Low Gap Transfer Call;set(en:=YaY s op)in*.
destruct(YaD YF Yz s)as(k&W).
destruct(YgS s t op k(proj1 M)Fetch Call W)as(z&j&J& [(rv&Run& -> &_)|(exn&h&Run&Handler&H&_)]).
- destruct(Transfer z _ Run Logic.I)as(L&Qz&St).
split;[|exact(conj(Keep z(set_locals(locals s)z) (or_introl eq_refl) (fun _ _=>eq_refl)Qz)(YiC z(set_locals(locals s)z)ev rec eq_refl St))].
exact(YcW z(set_locals(locals s)z)bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items Before After eq_refl L).
- destruct(Transfer z _ Run eq_refl)as(L&Qz&Ez&Cz&Bz&Sz).
pose proof(YI _ en _ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in*end.
destruct(Yh5 caught t exn(proj1 Mz)eq_refl Handler)as(err&ls&u&v&_&Arg&Body&End).
set(entry:=set_locals ls(dec_clock caught))in*.
destruct(Yup entry u ev rec err v Mz Bz Ez Fr Cz Low Gap Arg Body)as(Keys&Words).
split.
2:{ split.
- refine(Keep z t _ _ Qz).
+right;destruct(evaluate_invariants _ _ _ _ Body)as(D&_&B&_).
refine(conj Mz(conj(eq_trans(f_equal(@memaddrs 64 _)End)D)(conj(eq_trans(f_equal(@be 64 _)End)B)_))).
rewrite(f_equal(@globals 64 _)End:globals t=globals u);split;[exact Keys|].
set(allow:=fun f=>bool_decide(f=strlit "refill_frame_state_gas") ||bool_decide(f=strlit "frame_halt")).
refine(Yap(Yaf true)allow _(Ynl,entry)(proj1 Mz)_ _ _ Body);vm_compute;reflexivity.
+intros a LowA;rewrite(f_equal(@memory 64 _)End:memory t=memory u);apply Words;lia.
- exact(YiC u t ev rec(f_equal(@Yx _)End) (YX6 entry u ev rec err v Mz Bz Ez Fr Cz Gap Sz Arg Body)). }
apply(YcW u t bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items Before After End).
apply(Yfut entry u Ynl _(YcW z entry bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items Before After eq_refl L)Body).
+intros key In;apply Keys;apply in_or_app;now left.
+intros key In;set(allow:=fun f=>bool_decide(f=strlit "refill_frame_state_gas") ||bool_decide(f=strlit "frame_halt")).
refine(Yap key allow _(Ynl,entry)(proj1 Mz)_ _ _ Body);destruct In as[<-|[<-|[<-|[]]]];vm_compute;reflexivity.
+intros a E;apply Words;lia.
Qed.
End RowsDispatch.
Lemma Yfuv {F} (Q:state 64 F->Prop) (Keep:forall x y,YU6 x y ->(forall a,w2n a+8<=scratchStart ->memory y a=memory x a) ->Q x ->Q y)main(start a out:state 64 F)ev rec op bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items:List.In op YB2 ->reached main start Yz a ->eval a Yar=Some(ValWord(n2w op)) ->mapped a ->YH ev ->w2n rec+104<=w2n ev ->scratchStart<=w2n rec ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->let P:=fun z:state 64 F=>YbK z bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items in(forall h y r,reached main start(Yh(YuK op))h ->Yl h=Yl a ->evaluate(Yh(YuK op),h)=(r,y) ->Yah r ->P y/\Q y/\Ya6 y ev rec) ->evaluate(Yz,a)=(None,out) ->P out/\Q out/\Ya6 out ev rec.
Proof.
intros Byte Site Fetch M Fe Gap Low Before After P Body Call.
apply(Yfuu bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items Before After Q Keep a out _ ev rec Fetch M Fe Low Gap);[|exact Call].
set(en_d:=YaY a(n2w op)).
pose proof(Yix main start a out _(proj1 M)Site Fetch Call)as Dispatch.
assert(Pcl:forall x y,Yl y=Yl x ->P x/\Q x/\Ya6 x ev rec ->P y/\Q y/\Ya6 y ev rec).
{ intros x y SF(I&Qx&St);split;[exact(YcW x y bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items Before After SF I)|].
split;[refine(Keep x y(or_introl SF)_ Qx);intros;rewrite(f_equal(@memory 64 _)SF:memory y=memory x);reflexivity|].
exact(YiC x y ev rec(f_equal(@Yx _)SF)St). }
intros z r Run Good.
assert(Hop:Ya en_d(strlit "op")(n2w op)).
{ unfold Ya,en_d,YaY;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|Nq];[reflexivity|contradiction Nq;reflexivity]. }
destruct r as[[| | | |ret|tag exn|evt]|];try contradiction.
- destruct(YAG main start en_d z op _ _ ret(YGT op Byte)(YGS op Byte)(proj1 M)Hop Dispatch Run)as(h&y&val&Visit&Eq&Eval&Fin).
exact(Pcl y z Fin(Body h y _ Visit Eq Eval Logic.I)).
- change(tag=strlit "EvmErr")in Good;subst tag.
destruct(YAF main start en_d z op _ _ exn(YGT op Byte)(YGS op Byte)(proj1 M)Hop Dispatch Run)as(h&y&Visit&Eq&Eval&Fin).
exact(Pcl y z Fin(Body h y _ Visit Eq Eval eq_refl)).
Qed.
Lemma Yfuw {F} main(start a out:state 64 F)root stack ev rec tail op bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items:List.In op YB2 ->reached main start Yz a ->eval a Yar=Some(ValWord(n2w op)) ->mapped a ->nested_frames root stack((ev,rec)::tail) ->scratchStart<=w2n rec ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->let P:=fun z:state 64 F=>YbK z bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items in(forall h y r,reached main start(Yh(YuK op))h ->Yl h=Yl a ->evaluate(Yh(YuK op),h)=(r,y) ->Yah r ->P y/\Ya6 y ev rec) ->evaluate(Yz,a)=(None,out) ->P out.
Proof.
intros Byte Site Fetch M N Low Before After.
destruct(YaM _ _ _ N)as((Fe&Gap&_) &_).
intros P Body Call.
refine(proj1(Yfuv(fun _=>True) (fun _ _ _ _ I=>I)main start a out ev rec op bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items Byte Site Fetch M Fe Gap Low Before After _ Call)).
intros h y r Hit Eq Run Good;destruct(Body h y r Hit Eq Run Good)as(R&St);exact(conj R(conj Logic.I St)).
Qed.
End QbNG.
Module QbNH.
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
Import Parameters.
Import alignment.
Import QZ QT QU Qdg Qadx Q6p Qadw Q1a Qaj0 Qadv QrK Q2h QQ Q0Y Q1P Qv6 Qaj6 QXd Qgg QaL QN Qgx Qau Qae Qa7 QcI Qad.
Open Scope N_scope.
Local Opaque evaluate Yi.
  Lemma Yfux {F}(s:state 64 F)tab nodes next live slots:Yj s tab 72=Word(n2w 0) ->YvZ s tab nodes next live slots ->slots=[].
Proof.
intros Zero((_&Cell) &_&Valid&_).
destruct slots as[|a rest];[reflexivity|].
change(Yj s tab 72=Word a)in Cell;rewrite Zero in Cell;injection Cell as<-.
inversion Valid as[|? ? ((Lo&_) &_)_];change(0<0)in Lo;lia.
Qed.
Lemma Yfuy {F}(s:state 64 F)hp r:Ybj s hp r ->Yj s(Yq r)72=Word(n2w 0) ->YaC s hp r.
Proof.
intros(Base&W&Wide&Min&Ak&An&Ao&End&pos&next&live&slots&Lay&Head&Pool&Bal&Bound&Idx&Shape)Zero.
rewrite(Yfux _ _ _ _ _ _ Zero Pool)in Head,Bal.
refine(conj Base(conj W(conj Wide(conj Min(conj Ak(conj An(conj Ao(conj End _)))))))).
destruct Shape as[(-> &Empty&_)|(Pos&root&tag&Route)].
- change(w2n next=1)in Bal.
assert(E:next=n2w 1)by(rewrite<-(n2w_w2n next);now rewrite Bal).
subst next;left;auto.
- right;exists pos,next;split.
+split;[exact(conj Lay Head)|exists root,live,tag;auto].
+split;[exact Bound|].
unfold Yuu in Bal;rewrite(proj2(N.eqb_neq(w2n pos)0)ltac:(lia))in Bal.
change(w2n next=2*w2n pos+0)in Bal;lia.
Qed.
Lemma Yfuz {F}(s:state 64 F)hp r:YaC s hp r ->YDS s r ->Yej s(Yq r) \/YdZn s r.
Proof.
intros(_&_&_&C)[E|(pos&next&live&tag&slots&root&Pos&Row)];[now left|right].
pose proof Row as(_&_&Pool&_).
rewrite(Yfux _ _ _ _ _ _(YcTg _ _ _ _ _ _ C)Pool)in Row.
exists pos,next,live,tag,root;auto.
Qed.
  Theorem Yfv0 {F}(s t:state 64 F)hp r key value ret:YaC s hp r ->YaR s hp r ->Yn s hp ->aligned 3 hp ->w2n hp<=w2n Yy ->YJ2 hp r key ->mapped s ->Ya s(strlit "t")(Yq r) ->Ya s(strlit "key")key ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->Yj t(Yq r)72=Word(n2w 0).
Proof.
intros Fresh(Ready&Linked)Hp Al Lim Query M T K V Run.
destruct(Yfuz s hp r Fresh Linked)as[Empty|Front].
- destruct(Yd4B s t r hp value ret(proj2(proj2(proj2 Fresh)))Empty M T V Run)as(_&_&_&Pool&_).
exact(proj2(proj1 Pool)).
- destruct(YdZz s t hp r key value ret Ready Front Hp Al Lim Query M T K V Run)as[(_&pos&next&live&tag&root&_&_&_&Pool&_)| (nodes&order&stop&_&_&_&pos&next&live&tag&root&_&_&_&Pool&_)];exact(proj2(proj1 Pool)).
Qed.
Theorem Yfv1 {F}(s t:state 64 F)hp r key value ret:let a:=table_arrays_at r in let tab:=Yq r in let size:=Yav r in YaC s hp r ->YaR s hp r ->Yn s hp ->aligned 3 hp ->w2n hp<=w2n Yy ->w2n Yy<=w2n key ->w2n key+size<=dimword 64 ->mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->Yj t tab 72=Word(n2w 0).
Proof.
intros a tab size Fresh(Ready&Shape)Heap Al Lim High KeyFit M T K V Run.
pose proof Ready as(_&_&_&_&_&_&_&End0&pos0&z&ls&free&Lay0&_).
assert(Q:YdEF tab hp(array_keys a)(array_nodes a)(array_order a)(Yc9 a)(Qau.table_stride r)key size).
{ split;[right;auto|apply(YdEC tab(array_keys a) (array_nodes a) (array_order a) (Yc9 a) (Qau.table_stride r)key size);[right;auto|exact(proj1 Lay0)|exact(proj1(proj2(proj2 Lay0))) ] ]. }
assert(Sep:YAQ tab(array_order a)(Yc9 a)key size)by(left;unfold YbZ1;exact(N.le_trans _ _ _ End0(N.le_trans _ _ _ Lim High))).
destruct(Yfuz s hp r Fresh Shape)as[Empty|(pos&frontier&live&tag&root&Pos&Row)].
{ destruct(Yd4B s t r hp value ret(proj2(proj2(proj2 Fresh)))Empty M T V Run)as(_&_&_&Pool&_).
exact(proj2(proj1 Pool)). }
set(cap:=Yc9 a).
destruct(classical_dec(w2n frontier=cap))as[AtCap|Spare].
- destruct Ready as(Base&Width&Wide&Min&Ak&An&Ao&End&Rep).
pose proof(Yd4I s r pos frontier live tag root Row)as Rdy.
pose proof Row as(Lay&Head&Pool&Bal&Nx&Bound&Journal&Part&Prefix).
pose proof Lay as((Lo&NR&OR) &KLo&_).
assert(E:(w2n pos=?0)=false)by(apply N.eqb_neq;lia);pose proof Bal as B;unfold Yuu in B;rewrite E in B;change(w2n frontier=2*w2n pos+0)in B.
assert(Room:w2n pos<cap)by lia.
change(sourceBase<=w2n tab)in Base.
assert(KBase:sourceBase<=w2n(array_keys a))by(change(w2n tab+88<=w2n(array_keys a))in KLo;lia).
assert(Cap:2<=cap)by(unfold cap,Yc9,a;lia).
destruct(YdEK s t tab hp(array_keys a)(array_nodes a)(array_order a)pos size(Qau.table_stride r)(table_lanes r)cap frontier value key ret Rdy(proj1 Nx)AtCap Room Heap Lim KBase Ak An Ao Al End eq_refl Cap Q M T V K Width Run)as[Same|(ns&ord&New&_)].
+exact(proj2(proj2(proj1 Same)72 _(or_introl eq_refl))).
+exact(proj2(proj2(proj1 New)72 _(or_introl eq_refl))).
- pose proof Row as(Lay&Head&Pool&Bal&Nx&Rest);change(0<w2n frontier<=cap)in Nx.
assert(Room:Yd4n frontier[]cap).
{ intros _;unfold Yuu in Bal;assert(Z:(w2n pos=?0)=false)by(apply N.eqb_neq;lia);rewrite Z in Bal;change(w2n frontier=2*w2n pos+0)in Bal;unfold cap,Yc9 in*;lia. }
destruct Ready as(Base&Width&Step&Min&Ak&An&Ao&End&Rep).
destruct(Yd4u s t r pos frontier live tag[]root value key ret Base An Pos Row Room Sep KeyFit M T V K Width Run)as[Old|(p&d&New)].
+exact(proj2(proj1(proj1(proj2(proj2 Old))))).
+exact(proj2(proj1(proj1(proj2(proj2 New))))).
Qed.
End QbNH.
Module QbNI.
Import Base Classical.
Import words alignment.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import panLang.
Import Qdr Qct QbNH Qb93 QlK Qie QZ QT QU Qeh Qawc QQ Qb4A QdZ Qcv QaL Qar Qau Qae Qa7 QcI Qad.
Open Scope N_scope.
Local Abbreviation body:=(Yh guestFn_htab_set).
Definition mark_key {F}(s:state 64 F)(dst key:word 64):=exists hp r,Yn s hp/\Yq r=dst/\YaR s hp r/\YZ2 hp r key.
Lemma Yfv2 {F}(s:state 64 F)dst key hp r:mark_key s dst key ->Yn s hp ->Yq r=dst ->Ybj s hp r ->YaR s hp r/\YZ2 hp r key.
Proof.
intros(h&q&H&A&R&K)P E I.
assert(q=r)by(apply(Ya8 s h hp q r(proj1 R)I);congruence).
unfold Yn in H,P;rewrite P in H;injection H as<-;now subst q.
Qed.
Lemma Yfv3 {F}(s t:state 64 F)hp r key value ret:YaC s hp r ->YaR s hp r ->Yn s hp ->aligned 3 hp ->w2n hp<=w2n Yy ->YZ2 hp r key ->mapped s ->Ya s(strlit "t")(Yq r) ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(body,s)=(Some(panSem.Return ret),t) ->Yj t(Yq r)72=Word(n2w 0).
Proof.
intros Fresh Row H Al Lim[(Hi&Fit)|Q]M T K V Run.
- exact(Yfv1 s t hp r key(Word value)ret Fresh Row H Al Lim Hi Fit M T K V Run).
- exact(Yfv0 s t hp r key(Word value)ret Fresh Row H Al Lim Q M T K V Run).
Qed.
  Definition Yfv4 {F}(s:state 64 F)hp owns r key:Prop:= (YaR s hp r/\YZ2 hp r key) \/ (YaC s hp r/\Yca(Yav r)owns key).
Definition Yfv5 {F}(s:state 64 F)owns dst key:Prop:=forall hp r,Yn s hp ->Yq r=dst ->Ybj s hp r ->Yfv4 s hp owns r key.
Lemma Yfv6 {F}(s:state 64 F)owns dst key:mark_key s dst key ->Yfv5 s owns dst key.
Proof. intros Mk h r H T R;left;exact(Yfv2 s dst key h r Mk H T R). Qed.
Lemma Yfv7 {F}(s:state 64 F)hp(small large:word 64->N->Prop)r key: (forall b n,small b n ->large b n) ->Yfv4 s hp small r key ->Yfv4 s hp large r key.
Proof.
intros Inc[L|(Strong&Fit&Q)];[now left|right;split;[exact Strong|split;[exact Fit|]]].
intros x W;destruct(Q x W)as(b&n&O&C);exists b,n;auto.
Qed.
Theorem Yfv8 {F}(s t:state 64 F)hp owns r rows key value ret:Yfv4 s hp owns r key ->Ydc s hp owns(r::rows) ->(forall q,List.In q rows ->Yq r<>Yq q) -> (forall b n,owns b n ->88<=w2n b/\24<=n/\w2n b+n<=w2n hp) ->Yn s hp ->aligned 3 hp ->w2n hp<=w2n Yy ->mapped s ->Ya s(strlit "t")(Yq r) ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->exists stop new,Yn t stop/\aligned 3 stop/\w2n hp<=w2n stop<=w2n Yy/\ (YdN r new=r \/w2n hp<=w2n(array_keys new)) /\Ydc t stop owns(YdN r new::rows) /\ forall b n a,YnK owns rows b n ->YA b n a ->memory t a=memory s a.
Proof.
intros[ (R&J) | (R&Fit&Owned) ]G Ne Bounds H A Max M T K V Run.
- destruct(Yf1R s t hp owns r rows key value ret R G Ne Bounds J H A Max M T K V Run)as(stop&new&P&Al&Span&Origin&_&Gr&Keep).
exists stop,new;exact(conj P(conj Al(conj Span(conj Origin(conj Gr Keep))))).
- assert(Q:forall x,YcJ key(Yav r)x ->exists b n,YnK owns rows b n/\YA b n x).
{ intros x W;destruct(Owned x W)as(b&n&O&C);exists b,n;exact(conj(or_introl O)C). }
destruct(YeFb s t hp owns r rows key value ret R G Ne Bounds Q Fit H A Max M T K V Run)as(stop&new&P&Al&Span&Origin&_&Gr&Keep).
exists stop,new;exact(conj P(conj Al(conj Span(conj Origin(conj Gr Keep))))).
Qed.
Theorem Yfv9 {F}(s t:state 64 F)hp owns dst rows key value directory segments records zones rv:mapped s ->Ya s(strlit "t")(Yq dst) ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->Yfv4 s hp owns dst key ->(forall q,List.In q rows ->Yq dst<>Yq q) -> (forall b len,owns b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n hp) ->YcV s hp directory segments records zones ->aligned 3 hp ->w2n hp<=w2n Yy ->YaC s hp dst ->Ydc s hp owns(dst::rows) -> (forall r,List.In r(dst::rows) ->YuP segments records zones r) ->evaluate(body,s)=(Some(panSem.Return rv),t) ->exists top arrays,let more:=YwV segments hp top in Yn t top/\aligned 3 top/\w2n hp<=w2n top<=w2n Yy/\ YcV t top directory more records zones/\YpS hp segments records zones more records zones/\ YaC t top(YdN dst arrays) /\Ydc t top owns(YdN dst arrays::rows) /\ (forall r,List.In r(YdN dst arrays::rows) ->YuP more records zones r) /\ (forall b len a,YeE s hp directory segments records zones b len ->YA b len a ->memory t a=memory s a) /\ (forall b len a,YnK owns rows b len ->YA b len a ->memory t a=memory s a).
Proof.
intros M T K V[(R&J)|(_&Fit&Owned)]Ne Bounds Dir Al Limit Strong G Sep Run.
- destruct(Yf1S s t hp owns dst rows key value directory segments records zones rv M T K V J Ne Bounds Dir Al Limit R G Sep Run)as(top&arrays&P&A&Span&_&Final&Growth&New&Gr&Away&Words&Keep).
exists top,arrays;split;[exact P|split;[exact A|split;[exact Span|split;[exact Final|split;[exact Growth|]]]]].
split;[|exact(conj Gr(conj Away(conj Words Keep)))].
exact(Yfuy t top _(proj1 New)(Yfv3 s t hp dst key value rv Strong R(proj1 Dir)Al Limit J M T K V Run)).
- refine(Yeoj s t hp owns dst rows key value directory segments records zones rv M T K V _ Fit Ne Bounds Dir Al Limit Strong G Sep Run).
intros x W;destruct(Owned x W)as(b&n&O&C);exists b,n;exact(conj(or_introl O)C).
Qed.
End QbNI.
Module QbNJ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Qbk QZ QT Qbh Qau QaT QbA Qa0.
Open Scope N_scope.
Import alignment.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).
Local Abbreviation setter:= (Yh guestFn_htab_set).
  Definition YfvA {F}(s:state 64 F)bs tx dst:Prop:=Yj s bs 72=Word dst \/exists spec,List.In spec tx_rows/\List.In(record_offset spec)[8;24;40;56] /\ Yj s tx(record_offset spec)=Word dst.
Lemma YfvB {F}(s:state 64 F)bs tx dst old fresh:List.Forall2(YaU s bs)(block_rows++[YaJ])old ->List.Forall2(YaU s tx)tx_rows fresh ->YfvA s bs tx dst ->exists front item post,old++fresh=front++item::post/\Yq item=dst/\ (List.In item old \/exists i,List.In i[8;24;40;56] /\Yj s tx i=Word(Yq item)) /\ forall a,exists old' fresh',old'++fresh'=front++YdN item a::post/\ (forall t:state 64 F,List.Forall2(YaU t bs)(block_rows++[YaJ])old ->List.Forall2(YaU t tx)tx_rows fresh ->List.Forall2(YaU t bs)(block_rows++[YaJ])old' /\ List.Forall2(YaU t tx)tx_rows fresh') /\ (forall r,List.In r old' ->r=YdN item a \/List.In r old).
Proof.
intros Block Tx[D|(spec&Tin&Mut&D)].
- assert(I:List.In YaJ(block_rows++[YaJ]))by(apply in_or_app;right;now left).
destruct(Ybo s bs _ _ _ Block I)as(pre&item&rest&E& ((_&Slot) &_)).
change(Yj s bs 72=Word(Yq item))in Slot.
exists pre,item,(rest++fresh);split;[rewrite E,<-app_assoc;reflexivity|split;[congruence|split]].
+left;rewrite E;apply in_elt.
+intro a;exists(pre++YdN item a::rest),fresh;split;[rewrite<-app_assoc;reflexivity|split].
*intros t B T;split;[apply YV8;now rewrite<-E|exact T].
*intros r J;apply in_app_or in J as[J|[<-|J]];[right;rewrite E;apply in_or_app;now left|now left|].
right;rewrite E;apply in_or_app;right;now right.
- destruct(Ybo s tx _ _ spec Tx Tin)as(pre&item&rest&E& ((_&Slot) &_)).
exists(old++pre),item,rest;split;[rewrite E,<-app_assoc;reflexivity|split;[congruence|split]].
+right;exists(record_offset spec);auto.
+intro a;exists old,(pre++YdN item a::rest);split;[rewrite<-app_assoc;reflexivity|split].
*intros t B T;split;[exact B|apply YV8;now rewrite<-E].
*auto.
Qed.
End QbNJ.
Module QbNK.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import QaC Qbk QYd Qde QT QU QQ QAt Qbh QpU QaL QaQ Qar Qau Qg0 QaT QbA Qa0 QbNJ QbNI.
Open Scope N_scope.
Import alignment.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).
Local Abbreviation setter:= (Yh guestFn_htab_set).
Theorem YfvC {F}(s t:state 64 F)bs tx msg fence first dst key value ret(owns:word 64->N->Prop):owns bs 80 ->owns tx 72 ->owns fence(w2n first-w2n fence) ->mapped s ->YZ s bs tx msg fence first owns ->YfvA s bs tx dst ->Yfv5 s owns dst key ->Ya s(strlit "t")dst ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(setter,s)=(Some(panSem.Return ret),t) ->YZ t bs tx msg fence first owns/\ (forall b len a,owns b len ->YA b len a ->memory t a=memory s a) /\ forall h ws,List.Forall2(YaU s msg)message_access_rows ws ->(forall r,List.In r ws ->Ybj s h r) ->forall r,List.In r ws ->forall b len a,YV r b len ->YA b len a ->memory t a=memory s a.
Proof.
intros BsOwn TxOwn FenceOwn M(hp&old&fresh&warm&Ptr&A&Max&BL&TL&MF&Fst&Limit&Bs&Ts&Block&Tx&Warm&Gr&ND&Bounds)Slot Supported ArgD Key Val Run.
destruct(YfvB s bs tx dst old fresh Block Tx Slot)as(front&target&post&Rows&Di&_&Replace).
set(tail:=post++warm).
assert(Eq:(old++fresh)++warm=front++target::tail)by(unfold tail;rewrite Rows,<-app_assoc;reflexivity).
rewrite Eq in Gr,ND.
pose proof(proj1(proj1 Gr target ltac:(apply in_elt)))as Rt.
pose proof(Supported hp target Ptr ltac:(congruence)Rt)as Rq.
assert(Ne:forall q,List.In q(front++tail) ->Yq target<>Yq q).
{ intros q I E;rewrite map_app in ND;cbn[map]in ND.
apply(List.NoDup_remove_2(map Yq front)(map Yq tail)(Yq target)ND);rewrite<-map_app,E;apply in_map;exact I. }
pose proof(YBZ s hp owns _(target::front++tail) (fun r=>proj2(middle_members front tail target r))Gr)as Group.
destruct(Yfv8 s t hp owns target(front++tail)key value ret Rq Group Ne Bounds Ptr A Max M ltac:(congruence)Key Val Run)as(top&arrays&P&Al&Span&Origin&Members&Keep).
pose proof(YBZ t top owns _ _(fun r=>proj1(middle_members front tail(YdN target arrays)r))Members)as Final.
assert(W:forall b len a,owns b len ->YA b len a ->memory t a=memory s a)by(intros b len a O Cell;exact(Keep b len a(or_introl O)Cell)).
split.
2:{ split;[exact W|intros h ws Bind Live r InR b len a Region Cell].
assert(Inside:forall q,List.In q warm ->List.In q(front++tail)).
{ intros q I;unfold tail;apply in_or_app;right;apply in_or_app;auto. }
assert(Same:ws=warm).
{ apply(YhR s h hp msg _ _ _ Bind Warm Live).
intros q I;exact(proj1(proj1 Gr q(proj2(middle_members front tail target q)(or_intror(Inside q I))))). }
subst ws;exact(Keep b len a(or_intror(ex_intro _ r(conj(Inside r InR)Region)))Cell). }
pose proof(proj1(evaluate_invariants _ _ _ _ Run))as Dom.
pose proof(YDf s t ret M Run)as Gl.
destruct(Replace arrays)as(os&fs&New&Bind&_).
exists top,os,fs,warm.
split;[exact P|split;[exact Al|split;[lia|split;[exact BL|split;[exact TL|split;[exact MF|split;[exact Fst|split;[lia|]]]]]]]].
split;[rewrite Gl by(cbn;tauto);exact Bs|split;[rewrite Gl by(cbn;tauto);exact Ts|]].
assert(B:List.Forall2(YaU t bs)(block_rows++[YaJ])old).
{ apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x C;apply(W bs 80 x);[exact BsOwn|exact C]]|exact Block].
intros row I;apply in_app_or in I as[I|[<-|[]]];[exact(Yi9 _ _ block_rows_checked _ I)|reflexivity]. }
assert(TxB:List.Forall2(YaU t tx)tx_rows fresh).
{ apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x C;apply(W tx 72 x);[exact TxOwn|exact C]]|exact Tx].
intros row I;unfold tx_rows in I;cbn[List.In]in I;repeat destruct I as[<-|I];try contradiction;reflexivity|| (vm_compute;discriminate). }
destruct(Bind t B TxB)as[OldB FstB];split;[exact OldB|split;[exact FstB|]]. split.
*apply(transfer_table_bindings s t msg _ _ 176 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x[L U];apply(W fence(w2n first-w2n fence)x);[exact FenceOwn|unfold YA;lia]]|exact Warm].
intros row[<-|[<-|[]]];vm_compute;discriminate.
*assert(After:(os++fs)++warm=front++YdN target arrays::tail)by(unfold tail;rewrite New,<-app_assoc;reflexivity).
rewrite After;split;[exact Final|split;[rewrite map_app in ND|-*;exact ND|intros b len O;specialize(Bounds b len O);lia]].
Qed.
End QbNK.
Module QbNL.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import QaC QbNI QbNK Qb8R Qbk QYd QbW Qat QlK QeJ Qok Q5K Qde QZ QT Qa2 QU QbS Qaa QcJ QQ QAt Qbh QbC Qcv QpU QaL Qar Qau Qg0 QaT Qae Qa7 QbA Qa0 Qcy QbNJ.
Open Scope N_scope.
Import alignment.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).
Local Abbreviation setter:= (Yh guestFn_htab_set).
Theorem YfvD {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell directory floor msg fence first packet stop dst key value ret(owns:word 64->N->Prop):let regular:=YdC(Ybz bs pl rows n log bo arr(BuilderKeyBuffer buf)tx)tx in let base:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in(forall b len,base b len ->owns b len) ->mapped s ->YDe bs pl rows n bo arr tx log buf cell directory msg fence first floor owns s ->YfvA s bs tx dst ->Yfv5 s owns dst key ->Ya s(strlit "t")dst ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(setter,s)=(Some(panSem.Return ret),t) ->YDe bs pl rows n bo arr tx log buf cell directory msg fence first floor owns t/\ forall b len a,owns b len ->YA b len a ->memory t a=memory s a.
Proof.
intros regular base BaseCover M(Runtime&Cat&Prot&hs&st&Hs&Nx&Rst&Upper)Slot Supported Dst Key Value Run.
assert(Reg:forall b len,regular b len ->owns b len)by(intros;apply BaseCover;left;now left).
assert(BsO:owns bs 80)by(apply Reg;left;left;auto).
assert(TxO:owns tx 72)by(apply Reg;right;auto).
assert(FenceO:owns fence(w2n first-w2n fence))by(apply BaseCover;left;right;auto).
destruct(YfvC s t bs tx msg fence first dst key value ret owns BsO TxO FenceO M Runtime Slot Supported Dst Key Value Run)as(FinalRuntime&Protected&WarmRead).
split;[split;[exact FinalRuntime|]|exact Protected].
destruct Runtime as(h&os&fs&warm&Ptr&Al&Limit&BsFit&TxFit&MF&Fst&Top&Bs&Ts&Bl&Tr&Warm&Gr&ND&Bounds).
destruct Cat as(hp&parts&records&zones&old&fresh&index&H&Dir&Block&Tx&Group&Strong&SX&IndexName&IndexWidth&IndexOrder&IndexReady&IndexApart&IndexBuf&IndexCatalog&Floor&Bound&Regions&Reads).
assert(hs=hp)by(unfold Yn in Hs,H;rewrite H in Hs;now injection Hs);subst hs.
destruct(Prot hp old fresh st H Block Tx(fun q J=>proj1(proj1 Group q J))Nx Rst)as(SOrder&SApart&SBuf).
unfold Yn in Ptr,H;rewrite H in Ptr;injection Ptr as<-.
assert(OS:old=os).
{ apply(YhR s hp hp bs _ _ _ Block Bl);intros q I;[apply(proj1(proj1 Group q(in_or_app _ _ _(or_introl I))))|apply(proj1(proj1 Gr q(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_introl I))))))]. }
assert(FS:fresh=fs).
{ apply(YhR s hp hp tx _ _ _ Tx Tr);intros q I;[apply(proj1(proj1 Group q(in_or_app _ _ _(or_intror I))))|apply(proj1(proj1 Gr q(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_intror I))))))]. }
subst os fs.
rewrite map_app in ND;pose proof(NoDup_app_remove_r _ _ ND)as Unique.
set(extended:=fun b len=>owns b len \/YV index b len \/YV st b len).
assert(WithIndex:Ydc s hp extended(old++fresh)).
{ split;[|exact(proj2 Group)].
intros r I;destruct(proj1 Group r I)as(Rdy&Apart);split;[exact Rdy|intros b len p bytes[O|[Ix|Ix]]Part].
- exact(proj2(proj1 Gr r(in_or_app _ _ _(or_introl I)))b len p bytes O Part).
- pose proof(IndexApart p bytes b len ltac:(right;right;exists r;exact(conj I Part))Ix);unfold YU in*;tauto.
- pose proof(SApart p bytes b len ltac:(right;right;exists r;exact(conj I Part))Ix);unfold YU in*;tauto. }
assert(ExtBounds:forall b len,extended b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n hp).
{ intros b len[O|[Part|Part]];[exact(Bounds b len O)| |].
- destruct IndexReady as(L&W&Wide&Live);exact(YhH _ _ _ _ _ _ Live L Wide b len Part).
- destruct Rst as(L&W&Wide&Live);exact(YhH _ _ _ _ _ _ Live L Wide b len Part). }
destruct(YfvB s bs tx dst old fresh Block Tx Slot)as(front&item&post&ListEq&Di&WhichItem&Replace).
set(peers:=front++post).
assert(Item:List.In item(old++fresh))by(rewrite ListEq;apply in_elt).
pose proof(proj1(proj1 Group item Item))as RR.
pose proof(Yfv7 s hp owns extended item key(fun b len Own=>or_introl Own)(Supported hp item H ltac:(congruence)RR))as JK.
pose proof Unique as Unique0;rewrite map_app in Unique0;apply NoDup_app_remove_l in Unique0.
rewrite ListEq in WithIndex,Unique,SX.
assert(Ne:forall q,List.In q peers ->Yq item<>Yq q).
{ intros q I E;rewrite map_app in Unique;cbn[map]in Unique;apply(List.NoDup_remove_2(map Yq front)(map Yq post)(Yq item)Unique);rewrite<-map_app,E;apply in_map;exact I. }
pose proof(fun r=>proj2(middle_members front post item r))as Incl.
destruct(Yfv9 s t hp extended item peers key value directory parts records zones ret M ltac:(congruence)Key Value JK Ne ExtBounds Dir Al Limit(Strong item Item WhichItem) (YBZ s hp extended _ _ Incl WithIndex)(fun r I=>SX r(Incl r I))Run)as(top&arrays&P&Align&Span&FinalDir&Growth&New&GrNew&SepNew&ReadCells&Keep).
set(more:=YwV parts hp top)in*.
set(new:=YdN item arrays)in*.
destruct(Replace arrays)as(oldNew&freshNew&NewList&Bind&FromOld).
fold new in NewList,FromOld.
assert(InclNew:forall r,List.In r(oldNew++freshNew) ->List.In r(new::peers))by(intros r I;rewrite NewList in I;exact(proj1(middle_members _ _ _ _)I)).
pose proof(YBZ t top extended _ _ InclNew GrNew)as WideGroup.
assert(W:forall b len a,regular b len ->YA b len a ->memory t a=memory s a)by(intros b len a O Cell;exact(Keep b len a(or_introl(or_introl(Reg b len O)))Cell)).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
assert(Bframe:YoE s t bs 80).
{ split;[exact Dom|intros a C;apply(W bs 80 a);[left;left;auto|exact C]]. }
assert(Tframe:YoE s t tx 72).
{ split;[exact Dom|intros a C;apply(W tx 72 a);[right;auto|exact C]]. }
assert(Ix:YaC t top index).
{ destruct IndexReady as(L&Wd&Wide&Live);split;[exact L|split;[exact Wd|split;[exact Wide|]]].
apply(Yf3 s t hp top _ _ _(table_lanes index)_ Live(proj1 Span)Wd eq_refl Dom Byte).
intros b len a Seg Cell;exact(Keep b len a(or_introl(or_intror(or_introl Seg)))Cell). }
assert(St:YaC t top st).
{ destruct Rst as(L&Wd&Wide&Live);split;[exact L|split;[exact Wd|split;[exact Wide|]]].
apply(Yf3 s t hp top _ _ _(table_lanes st)_ Live(proj1 Span)Wd eq_refl Dom Byte).
intros b len a Seg Cell;exact(Keep b len a(or_introl(or_intror(or_intror Seg)))Cell). }
assert(Nt:FLOOKUP(globals t)(Yaf true)=Some(ValWord(Yq st))).
{ rewrite(YbP(Yaf true)_(YbL _ 10)(Yh guestFn_htab_set)ltac:(vm_compute;reflexivity)s t _(proj1 M)Run);exact Nx. }
assert(Bot:List.Forall2(YaU t bs)(block_rows++[YaJ])old).
{ apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|exact Bframe|exact Block].
intros r In;apply in_app_or in In as[I|[<-|[]]];[exact(Yi9 _ _ block_rows_checked _ I)|reflexivity]. }
assert(Bft:List.Forall2(YaU t tx)tx_rows fresh).
{ apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|exact Tframe|exact Tx].
intros r I;unfold tx_rows in I;cbn[List.In]in I;repeat destruct I as[<-|I];try contradiction;reflexivity|| (vm_compute;discriminate). }
destruct(Bind t Bot Bft)as[BoN TxN].
split.
2:{ split;[|exists top,st;exact(conj P(conj Nt(conj St Upper)))].
intros hp' old' fresh' ix H' B' T' R' G' I'.
assert(ix=st)by(apply(Ya8 t hp' top ix st(YaQ t hp' ix I')(YaQ t top st St));rewrite Nt in G';now injection G').
subst ix.
assert(old'=oldNew)by(apply(YhR t hp' top bs _ _ _ B' BoN);intros q I;[apply R';apply in_or_app;now left|apply(proj1(proj1 WideGroup q(in_or_app _ _ _(or_introl I))))]).
assert(fresh'=freshNew)by(apply(YhR t hp' top tx _ _ _ T' TxN);intros q I;[apply R';apply in_or_app;now right|apply(proj1(proj1 WideGroup q(in_or_app _ _ _(or_intror I))))]).
subst old' fresh';split;[exact SOrder|split;[|exact SBuf]].
intros b len p bytes[Prefix|[TxPart|(r&I&R)]]Part.
- exact(SApart b len p bytes(or_introl Prefix)Part).
- exact(SApart b len p bytes(or_intror(or_introl TxPart))Part).
- pose proof(proj2(proj1 WideGroup r I)p bytes b len(or_intror(or_intror Part))R);unfold YU in*;tauto. }
exists top,more,records,zones,oldNew,freshNew,index.
split;[exact P|split;[exact FinalDir|split;[exact BoN|split;[exact TxN|]]]].
split.
*split;[|exact(proj2 WideGroup)];intros r I;destruct(proj1 WideGroup r I)as(Ready&Apart).
exact(conj Ready(fun b len p bytes O R=>Apart b len p bytes(or_introl(Reg b len O))R)).
*split.
-- intros r I Which;destruct(InclNew r I)as[<-|PeerR].
{ exact New. }
assert(OldPeer:List.In r(old++fresh))by(rewrite ListEq;apply Incl;now right).
assert(Orig:List.In r old \/exists i,List.In i[8;24;40;56] /\Yj s tx i=Word(Yq r)).
{ destruct Which as[OldR|(i&Off&SlotAfter)].
- destruct(FromOld r OldR)as[->|OldIn];[exfalso;exact(Ne new PeerR eq_refl)|now left].
- right;exists i;split;[exact Off|]. unfold Yj in*;rewrite<-SlotAfter;symmetry;apply(proj2 Tframe);unfold YA;destruct Off as[<-|[<-|[<-|[<-|[]]]]];rewrite Yo by(pose proof(w2n_lt hp);lia);lia. }
destruct(Strong r OldPeer Orig)as(L&Wd&Wide&Live);split;[exact L|split;[exact Wd|split;[exact Wide|]]].
apply(Yf3 s t hp top _ _ _(table_lanes r)_ Live(proj1 Span)Wd eq_refl Dom Byte).
intros b len a Seg C;exact(Keep b len a(or_intror(ex_intro _ r(conj PeerR Seg)))C).
-- split;[intros r I;exact(SepNew r(InclNew r I))|].
split;[rewrite(YDf s t ret M Run(Yaf false)ltac:(cbn;tauto));exact IndexName|].
split;[exact IndexWidth|split;[exact IndexOrder|split;[exact Ix|split]]].
++intros b len p bytes[Prefix|[TxPart|(r&I&R)]]Part.
**exact(IndexApart b len p bytes(or_introl Prefix)Part).
**exact(IndexApart b len p bytes(or_intror(or_introl TxPart))Part).
**pose proof(proj2(proj1 WideGroup r I)p bytes b len(or_intror(or_introl Part))R);unfold YU in*;tauto.
++split;[exact IndexBuf|split;[exact(Y0P s t hp top directory parts records zones index index Dir IndexCatalog Ix eq_refl(or_introl eq_refl))|split;[exact Floor|split;[lia|split]]]].
**assert(Ext:forall b len,YcI parts records zones b len ->YcI more records zones b len).
{ intros b len((p&size&Cover&L&R) &Separated);split;[exists p,size;split;[exact(proj1 Growth p size Cover)|lia]|exact Separated]. }
destruct Regions as(B&T&C&K&S0).
exact(conj(Ext _ _ B)(conj(Ext _ _ T)(conj(Ext _ _ C)(conj(Ext _ _ K)(Ext _ _ S0))))).
**refine(YeD3 s t hp top directory parts more records zones(w2n fence)index Dir Reads _ IndexName(YDf s t ret M Run(Yaf false)ltac:(cbn;tauto))IndexReady Ix).
intros b len Piece a C;exact(ReadCells b len a Piece C).
Qed.
End QbNL.
Module QbNM.
Import Qb8X.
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
Import Qez QaC Qzw Qb93 QbNL QbNI Qt4 Qat QZ QT QU QbS Qaa QcJ QaK QQ Qno Qod QbC Qab QN Qar Qau QzN QaT Qae QdS QcI QbNJ Qqa Qt5.
Open Scope N_scope.
Local Opaque Yi evaluate.
Theorem YfvE {F}(head s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first tab key value ret:let G:=Yby head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in mapped s ->G s ->YfvA s bs tx tab ->Yfv5 s(Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop)tab key ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->G t.
Proof.
intros G M(Pair& (Warm0&Fields) &Old)Slot Target T K V Run.
set(owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop)in*.
set(reg:=YdC(Ybz bs pl rows n log bo arr(BuilderKeyBuffer buf)tx)tx).
assert(Cover:forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len)by(intros;now left).
destruct(YfvD s t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop tab key value ret owns(fun b len O=>O)M Pair Slot Target T K V Run)as(After&Words).
pose proof(proj1 Pair)as(hp&os&fs&ws&Hp&Align&Lim&BsEnd&TxEnd&Fence&Msg&Top&Bs&Ts&Bl&Tr&Warm&Gr&Unique&Bounds).
pose proof(w2n_lt hp)as Hdim.
split;[exact After|].
split.
+split.
*apply(YrU s t msg ltac:(lia));[|exact Warm0].
intros x A;apply(Words fence(w2n first-w2n fence));[apply Cover;right;auto|unfold YA in*;lia].
*apply(Yh7 s t tx Fields).
intros q J;pose proof(YezK q J);unfold Yj;apply(Words tx 72);[apply Cover;left;right;auto|].
unfold YA;rewrite Yo by lia;lia.
+intros x E.
assert(C:forall b len,Ybz bs pl rows n log bo arr(BuilderKeyBuffer buf)tx b len ->owns b len)by(intros b len Reg;apply Cover;left;left;exact Reg).
pose proof(Bounds pl 64(C pl 64 ltac:(right;left;auto)))as P.
pose proof(Bounds bo 72(C bo 72 ltac:(right;right;right;left;left;right;left;auto)))as Bo.
destruct(Yezp head bs pl rows n log bo arr(BuilderKeyBuffer buf)tx x ltac:(lia)ltac:(lia)E)as(b&len&Rg&Within).
exact(eq_trans(Words b len x(C b len Rg)Within)(Old x E)).
Qed.
Theorem YfvF {F}(head s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first tab key value ret:let G:=Yby head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in mapped s ->G s ->YfvA s bs tx tab ->mark_key s tab key ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->G t.
Proof.
intros G M Before Slot Mark.
exact(YfvE head s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first tab key value ret M Before Slot(Yfv6 s _ tab key Mark)).
Qed.
Lemma YfvG {F}phase(s:state 64 F)tx key hp:Yn s hp ->aligned 3 hp ->account_key_phase phase s tx key ->exists tab,Yao s tx 8 tab/\mark_key s tab key.
Proof.
intros Hp Al[((h&r&H&Slot&R&W) &Hi&Fit)|(h&r&H&Slot&R&W&Q)];exists(Yq r);split;[exact Slot| |exact Slot|];exists h,r;refine(conj H(conj eq_refl(conj R _))).
- left;rewrite W;auto.
- unfold Yn in Hp,H;rewrite Hp in H;injection H as<-.
exact(Yf1Q phase s hp r key R Al Q).
Qed.
Theorem YfvH {F}phase(head s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first name key:let G:=Yby head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in mapped s ->G s ->account_key_phase phase s tx key ->Ya s(strlit name)key ->evaluate(Yd5 8 name,s)=(None,t) ->G t.
Proof.
intros G M Before Ready K Run.
pose proof(proj1(proj1 Before))as(hp&os&fs&ws&H&A&_&_&_&_&_&_&_&Ts&_).
destruct(YfvG phase s tx key hp H A Ready)as(tab&Slot&Target).
destruct(YlX s t 8 name tx tab key(proj1 M)Ts Slot K Run)as(en&fin&ret&T&Key&V&Entry&Body&Exit).
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact M).
assert(SlotE:Yj en tx 8=Word tab)by(change(Yj(Yl en)tx 8=Word tab);rewrite Entry;exact(proj2 Slot)).
assert(TargetE:mark_key en tab key).
{ destruct Target as(h&r&P&R&Row&Q);exists h,r;split.
- change(Yn(Yl en)h);now rewrite Entry.
- exact(conj R(conj(YiF s en h r Entry Row)Q)). }
pose proof(Yct head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop s en Entry Before)as Pre.
apply(Yct head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop fin t Exit).
exact(YfvF head en fin bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first tab key(n2w 1)ret Me Pre(or_intror(ex_intro _(Build_record_table 8 20 24 32)(conj(or_introl eq_refl)(conj(or_introl eq_refl)SlotE))))TargetE T Key V Body).
Qed.
Lemma YfvI {F}(s:state 64 F)bs key hp:Yn s hp ->aligned 3 hp ->Yfm s bs key ->exists tab,Yao s bs 72 tab/\mark_key s tab key.
Proof.
intros Hp Al[((h&r&H&Slot&R&W) &Hi&Fit)|(h&r&H&Slot&R&W&Q)];exists(Yq r);split;[exact Slot| |exact Slot|];exists h,r;refine(conj H(conj eq_refl(conj R _))).
- left;rewrite W;auto.
- unfold Yn in Hp,H;rewrite Hp in H;injection H as<-.
exact(Yf1Q true s hp r key R Al Q).
Qed.
Theorem YfvJ {F}(head s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first key result:let G:=Yby head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in mapped s ->G s ->Yfm s bs key ->Ya s(strlit "addr")key ->evaluate(Yh guestFn_record_pre_state_read,s)=(Some(panSem.Return result),t) ->G t.
Proof.
intros G M Before Ready K Run.
pose proof(proj1(proj1 Before))as(hp&os&fs&ws&H&A&_&_&_&_&_&_&Bs&_).
destruct(YfvI s bs key hp H A Ready)as(tab&Slot&Target).
destruct(YpK s t bs tab result(proj1 M)Bs Slot Run)as(en&fin&ret&addr&Entry&Exit&Input&T&Key&V&Body).
unfold Ya in K,Input;rewrite K in Input;injection Input as<-.
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact M).
assert(SlotE:Yj en bs 72=Word tab)by(change(Yj(Yl en)bs 72=Word tab);rewrite Entry;exact(proj2 Slot)).
assert(TargetE:mark_key en tab key).
{ destruct Target as(h&r&P&R&Row&Q);exists h,r;split.
- change(Yn(Yl en)h);now rewrite Entry.
- exact(conj R(conj(YiF s en h r Entry Row)Q)). }
pose proof(Yct head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop s en Entry Before)as Pre.
apply(Yct head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop fin t Exit).
exact(YfvF head en fin bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first tab key(n2w 1)ret Me Pre(or_introl SlotE)TargetE T Key V Body).
Qed.
End QbNM.
Module QbNN.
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
Import Qez Qzw Qb93 QbNI Qt4 QbNM QZ QU QtX QQ Qab QN Qau QaT Qae QcI.
Open Scope N_scope.
Local Opaque Yi evaluate.
Theorem YfvK {F}(head s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first key:let G:=Yby head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in mapped s ->G s ->Yf5 s tx key ->Ya s(strlit "k")key ->evaluate(Yd5 40 "k",s)=(None,t) ->G t.
Proof.
intros G M Before(h&item&P&Slot&Tr&Width&Bound)K Run.
pose proof(proj1(proj1 Before))as(hp&os&fs&ws&H&A&_&_&_&_&_&_&_&Ts&_).
assert(h=hp)by(unfold Yn in H,P;rewrite H in P;now injection P);subst h.
set(tab:=Yq item)in*.
assert(Target:mark_key s tab key).
{ exists hp,item;split;[exact H|split;[reflexivity|split;[exact Tr|]]].
apply(Yf1Q true s hp item key Tr A).
left;rewrite Width;fold tab;lia. }
destruct(YlX s t 40 "k" tx tab key(proj1 M)Ts Slot K Run)as(en&fin&ret&T&Key&V&Entry&Body&Exit).
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact M).
assert(SlotE:Yj en tx 40=Word tab)by(change(Yj(Yl en)tx 40=Word tab);rewrite Entry;exact(proj2 Slot)).
assert(TargetE:mark_key en tab key).
{ destruct Target as(h&r&Ptr&R&Row&Q);exists h,r;split.
- change(Yn(Yl en)h);now rewrite Entry.
- exact(conj R(conj(YiF s en h r Entry Row)Q)). }
pose proof(Yct head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop s en Entry Before)as Pre.
apply(Yct head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop fin t Exit).
exact(YfvF head en fin bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first tab key(n2w 1)ret Me Pre(or_intror(ex_intro _(Build_record_table 40 52 56 8)(conj(or_intror(or_intror(or_intror(or_intror(or_introl eq_refl)))))(conj(or_intror(or_intror(or_introl eq_refl)))SlotE))))TargetE T Key V Body).
Qed.
End QbNN.
Module QbNO.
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
Import Qez QaC Qb9R Qb9G Qat QZ QT QU QvH Qaa QQ Qod QgS Qab QaL QN Qar QaT Qae QyJ.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Section Effects.
Context {F:Type}.
Variables bs pl rows n bo arr tx log:word 64.
Variable builder:Qat.builder_region.
Variables msg fence first:word 64.
Local Abbreviation RM:=(fun x:state 64 F=>Yam x bs pl rows n bo arr tx log builder msg fence first).
Local Abbreviation owns:=(YS bs pl rows n bo arr tx log builder fence first).
Definition YfvL(s t:state 64 F):Prop:=RM t/\memaddrs t=memaddrs s/\be t=be s/\ (forall off,List.In off[16;32;48;64] ->Yj t tx off=Yj s tx off) /\ forall hp,Yn s hp ->Yf24 s t tx hp.
Lemma YfvM(s u t:state 64 F):YfvL s u ->YfvL u t ->YfvL s t.
Proof.
intros(R&D&B&Slots&P)(T&Dt&Bt&St&Q).
refine(conj T(conj(eq_trans Dt D)(conj(eq_trans Bt B)(conj(fun i I=>eq_trans(St i I)(Slots i I))_)))).
pose proof R as(h&_&_&_&H&_).
intros hp Ptr;exact(Yf2v s u t bs pl rows n bo arr tx log builder msg fence first hp h(P hp Ptr)D B Slots R H(Q h H)).
Qed.
Lemma YfvN(s t:state 64 F):RM s ->Yl t=Yl s ->YfvL s t.
Proof.
intros R E.
refine(conj(Ycr s t _ _ _ _ _ _ _ _ _ _ _ _ E R) (conj(f_equal(@memaddrs 64 F)E)(conj(f_equal(@be 64 F)E)(conj _ _)))).
- intros i _;exact(f_equal(fun x=>Yj x tx i)E).
- intros hp _ off r _ _ _ b len a _ _;exact(f_equal(fun x=>memory x a)E).
Qed.
Lemma YfvO(s t:state 64 F):RM s ->RM t ->memaddrs t=memaddrs s ->be t=be s -> (forall a,YA tx 72 a ->memory t a=memory s a) -> (forall hp,Yn s hp ->Yf24 s t tx hp) ->YfvL s t.
Proof.
intros(h&_&_&_&_&_&_&_&F0&F1&F2&F3&_)R D B Keep Step.
refine(conj R(conj D(conj B(conj _ Step)))).
pose proof(w2n_lt h);intros i I;unfold Yj;apply Keep;unfold YA.
destruct I as[<-|[<-|[<-|[<-|[]]]]];rewrite Yo by lia;lia.
Qed.
Lemma YfvP(s t:state 64 F)hp:RM s ->RM t ->Yn s hp ->memaddrs t=memaddrs s ->be t=be s -> (forall a,w2n bs<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a) ->YfvL s t.
Proof.
intros R T H D B Keep.
apply(YfvO s t R T D B).
- destruct R as(q&_&_&_&P&_&_&A&C&E&G&J&_).
pose proof(Yde s hp q H P)as Eq;subst q.
intros a L;unfold YA in L;apply Keep;lia.
- intros q P;pose proof(Yde s hp q H P)as Eq;subst q.
exact(Yf2w s t bs pl rows n bo arr tx log builder msg fence first hp R H Keep).
Qed.
Lemma YfvQ phase(s t:state 64 F)key:RM s ->account_key_phase phase s tx key ->mapped s ->Ya s(strlit "addr")key ->evaluate(Yd5 8 "addr",s)=(None,t) ->YfvL s t/\(phase=true ->account_key_phase false t tx key).
Proof.
intros R Phase M A Run.
destruct(account_mark_step phase s t bs pl rows n bo arr tx log builder msg fence first key R Phase M A Run)as(T&K).
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
split;[apply(YfvO s t R T D B)|exact K].
- intro addr;exact(YfXp s t bs tx msg fence first owns(Build_record_table 8 20 24 32)"addr" key R(or_introl eq_refl)M A Run tx 72 addr(or_introl(or_intror(conj eq_refl eq_refl)))).
- intros hp;exact(Yf2s s t bs tx msg fence first owns hp(Build_record_table 8 20 24 32)"addr" key R(or_introl eq_refl)M A Run(or_introl eq_refl)).
Qed.
Lemma YfvR(s t:state 64 F)ret:RM s ->RM t ->mapped s ->evaluate(Yh guestFn_record_pre_state_read,s)=(Some(panSem.Return ret),t) ->YfvL s t.
Proof.
intros R T M Run.
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
apply(YfvO s t R T D B).
- intro addr;exact(YfXq s t bs tx msg fence first owns ret R M Run tx 72 addr(or_introl(or_intror(conj eq_refl eq_refl)))).
- intros hp;exact(Yf2t s t bs tx msg fence first owns hp ret R M Run).
Qed.
End Effects.
End QbNO.
Module QbNP.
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
Import Qez QaD Qzw QbNO Qt4 QbNM QcQ Qat QT QU QQ Qt5 Qod QQb Qb9l Qac QjH QJ Qab QaL QaQ QN.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Section Account.
Context {F:Type}.
Variables bs pl rows n bo arr tx log:word 64.
Variables buf cell dir msg fence first:word 64.
Variable floor:N.
Variables packet stop:word 64.
Variable head:state 64 F.
Let builder:=BuilderKeyBuffer buf.
Let G:=Yby head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop.
Let Move:=Yct head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop.
Let RM:=fun x:state 64 F=>Yam x bs pl rows n bo arr tx log builder msg fence first.
Lemma YkG(s:state 64 F):G s ->RM s.
Proof.
intros A;exact(Yqa s bs pl rows n bo arr tx log builder msg fence first packet stop(proj1(proj1 A))).
Qed.
Variables(root:prog 64)(start:state 64 F).
Hypothesis Map:mapped start.
Hypothesis Witness:forall en t v,reached root start after_block_read en ->G en ->evaluate(after_block_read,en)=(Some(panSem.Return v),t) ->G t.
Lemma YfvS(s t:state 64 F)key ret:reached root start block_lookup_tail s ->G s ->Yfm s bs key ->Ya s(strlit "addr")key ->evaluate(block_lookup_tail,s)=(Some(panSem.Return ret),t) ->G t.
Proof.
intros Visit Tables Phase Addr Run.
pose proof(path_mapped _ _ _ _ Map Visit)as Ms.
destruct(Yqj _ _ s t key ret Visit(proj1 Ms)Addr Run)as[Frame|(mark&marked&before&done_&value&AtMark&Entry&Key&Write&Next&_&AtWitness&Read&Exit)].
- exact(Move s t Frame Tables).
- assert(Mm:mapped mark)by(change(mapped(Yl mark));rewrite Entry;exact Ms).
pose proof(Move s mark Entry Tables)as Start.
pose proof(YfvJ head mark marked bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first key value Mm Start(YiP s mark bs key Entry Phase)Key Write)as W.
exact(Move done_ t Exit(Witness before done_ ret AtWitness(Move marked before Next W)Read)).
Qed.
Lemma YfvT(s t:state 64 F)key ret:reached root start(Yh guestFn_get_account_optional)s ->G s ->account_key_phase true s tx key ->Yfm s bs key ->Ya s(strlit "addr")key ->evaluate(Yh guestFn_get_account_optional,s)=(Some(panSem.Return ret),t) ->G t.
Proof.
intros Visit State Phase Block Addr Run.
pose proof(YkG s State)as Tables.
pose proof(path_mapped _ _ _ _ Map Visit)as Ms.
rewrite(proj1 installed_account_marks)in Run.
set(tail:=YnA(Yh guestFn_get_account_optional)).
destruct(YaE(Yd5 8 "addr")tail s t ret eq_refl Run)as(u&Mark&Tail).
destruct(YfvQ bs pl rows n bo arr tx log builder msg fence first true s u key Tables Phase Ms Addr Mark)as(A&PhaseU).
pose proof(YfvH true head s u bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first
"addr" key Ms State Phase Addr Mark)as Gu.
pose proof(proj1 A)as Ru.
pose proof(Y1C s u bs pl rows n bo arr tx log builder msg fence first key Tables Block Ms Addr Mark)as BlockU.
assert(AtTail:reached root start tail u).
{ rewrite(proj1 installed_account_marks)in Visit;exact(reached_child _ _ _ _ _ _ Visit(seq_right_run _ _ _ _ Mark)). }
pose proof(path_mapped _ _ _ _ Map AtTail)as Mu.
pose proof(YED s u key Addr Mark)as Au.
destruct(YyX _ _ u t key ret AtTail(proj1 Mu)Au Tail)as[Same|(mark&marked&last&value&AddrM&Entry&MarkM&AtBlock&Read&Exit)].
- exact(Move u t Same Gu).
- assert(Mm:mapped mark)by(change(mapped(Yl mark));rewrite Entry;exact Mu).
pose proof(Move u mark Entry Gu)as B.
pose proof(YkG mark B)as Rm.
pose proof(YfvH false head mark marked bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first
"addr" key Mm B(account_key_phase_frame false u mark tx key Entry(PhaseU eq_refl))AddrM MarkM)as C.
pose proof(Y1C mark marked bs pl rows n bo arr tx log builder msg fence first key Rm(YiP u mark bs key Entry BlockU)Mm AddrM MarkM)as BlockZ.
pose proof(YfvS marked last key value AtBlock C BlockZ(YED mark marked key AddrM MarkM)Read)as D.
exact(Move last t Exit D).
Qed.
End Account.
End QbNP.
Module QbNQ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import panLang.
Import Qez QhH Qbf QaD QbNN Qb9F QPE QbNP Qzw Qt4 QZ QT QU Qbc Qd8 Qaa Qbj QQv QtX QQ QwS QcW Qno Qbb Qax Qac QbJ Qaj Q9J Q6h QN Qay QdS Qak Qad.
Open Scope N_scope.
Import extra.
Local Opaque evaluate Yi guestAst.
Section Getter.
Context {F:Type}(head:state 64 F)(bs pl rows n bo arr tx log buf cell dir msg fence first:word 64)(floor:N)(packet stop:word 64).
Let G:=Yby head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop.
Let kb:=YD bs.
Lemma YZD(s t:state 64 F):mapped s ->G s ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n kb ->w2n kb+64<=w2n log ->w2n log<=w2n tx ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->globals t=globals s ->memaddrs t=memaddrs s ->be t=be s ->YdS s t(w2n kb)52 ->G t.
Proof.
intros M Before PL Lo Hi L O BA Low Glo D B W.
pose proof Before as(Pair& (Warm&Fields) &Early).
pose proof(YkG bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop head s Before)as RM.
pose proof RM as(hp&os&fs&ws&H&A&Max&BT&TF&FM&MF&FH&_).
split.
- refine(Yf23 s t bs pl rows n bo arr tx log buf cell dir msg fence first floor _ kb 52 M Pair RM Low ltac:(lia)L ltac:(lia)ltac:(right;lia)_ Glo D B W).
exists kb,64;split;[left;apply active_key_region|lia].
- pose proof(w2n_lt hp);pose proof(w2n_lt arr);split.
+split.
*apply(YrU s t msg ltac:(lia));[intros a[Start Limit];apply W;lia|exact Warm].
*apply(Yh7 s t tx Fields);intros spec I;pose proof(YC9 spec I).
unfold Yj;apply W;rewrite Yo by lia;lia.
+intros a E;rewrite<-(Early a E);apply W.
destruct E as[[<-|[<-|[<-|[<-|[]]]]]|[Lword _]];try rewrite Yo by lia;lia.
Qed.
Lemma YO6(s t:state 64 F):mapped s ->YlP s t ->G s ->G t.
Proof.
intros M(Eq&D&B&W).
apply(YvS head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop s t M D B); [intros;now rewrite Eq|now rewrite Eq|exact W].
Qed.
Theorem YfvU(s t:state 64 F)ret:G s ->Yf5 s tx kb ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n kb ->w2n kb+64<=w2n log ->w2n log<=w2n tx ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->mapped s ->FLOOKUP(globals s)(strlit "sk_buf")=Some(ValWord kb) ->evaluate(Yh guestFn_get_code,s)=(Some(panSem.Return ret),t) ->G t.
Proof.
intros Prefix Cache PL Lo Hi After O BA Low M Buf Run.
pose proof(proj1(proj1 Prefix))as(hp&_&_&_&Ptr&Al&Lim&BsFit&TxFit&Fence&Msg&First&_).
assert(Floor:w2n kb+64<=w2n tx)by lia.
assert(BeforeLog:w2n bs+80<=w2n log)by lia.
destruct(YPE _(Yb2 8)_ _ _(proj1 get_code_read_prefix)s t ret(proj1 M)Run)as[Data|(en&last&At&Body&Before&Final)].
- pose proof(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
refine(YO6 s t M _ Prefix).
exact(conj(f_equal snd Data)(conj D(conj B(fun c _=>f_equal(fun m=>m c)(f_equal fst Data))))).
- pose proof(path_mapped _ _ _ _ M At)as Me.
assert(Ge:globals en=globals s)by exact(f_equal snd Before).
assert(De:memaddrs en=memaddrs s)by(rewrite(proj2 Me);exact(eq_sym(proj2 M))).
assert(Be:be en=be s)by exact(reached_byte_order _ _ _ _ At).
assert(Pre:G en).
{ refine(YO6 s en M _ Prefix).
exact(conj Ge(conj De(conj Be(fun c _=>f_equal(fun m=>m c)(f_equal fst Before))))). }
assert(Ce:Yf5 en tx kb)by(apply(Yw0 s en _ _ Cache Ge);[exact De|exact Be|exact(f_equal fst Before)]).
rewrite(proj1 code_insert_suffix)in Body.
destruct(Ybd _ _ _ _ _ _ _ _ Body)as(vs&b&ls&rt&val&z&last' &A&L&Make&Tail&Close).
destruct(YfC val(Ypw _ _ _ _ _ _ _ _ _ _ _ _ _ Body A L Make))as[key ->].
assert(Fn:FLOOKUP Yi(strlit "sk_make")=Some([(strlit "addr",One);(strlit "key",One)],(Yh guestFn_sk_make,One)))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Me)Fn L)as ->.
lazymatch type of Make with evaluate(_,?st)=_=>set(entry:=st)in*end.
assert(Sk:FLOOKUP(globals entry)(strlit "sk_buf")=Some(ValWord kb))by(change(FLOOKUP(globals en)(strlit "sk_buf")=Some(ValWord kb));rewrite Ge;exact Buf).
pose proof(YQV entry z kb(ValWord key)(proj1 Me)Sk ltac:(pose proof(w2n_lt Yy);lia)Make)as Id;assert(EqualKey:key=kb)by(now injection Id).
destruct(YjL entry z kb(ValWord key)(proj1 Me)Sk ltac:(pose proof(w2n_lt Yy);lia)Make)as(Gz&Around).
pose proof(YZD entry z Me(Yct head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop en entry eq_refl Pre)PL Lo Hi After O BA Low Gz(proj1(evaluate_invariants _ _ _ _ Make))(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Make))))Around)as Ck.
assert(Centry:Yf5 entry tx kb)by(exact(Yw0 en entry _ _ Ce eq_refl eq_refl eq_refl eq_refl)).
pose proof(YdZZ entry z tx kb Centry Floor ltac:(pose proof(w2n_lt hp);lia)Gz(proj1(evaluate_invariants _ _ _ _ Make))(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Make))))Around)as Cz.
lazymatch type of Tail with evaluate(_,?bound)=_=>set(u:=bound)in*end.
destruct(YaE(Yd5 40 "k")_ _ _ _ eq_refl Tail)as(mid&Write&Last).
assert(Mu:mapped u)by exact(YI _ _ _ _ Make Me).
assert(Key:Ya u(strlit "k")kb)by(rewrite<-EqualKey;unfold u;apply YaT).
pose proof(YI _ _ _ _ Write Mu)as Mm;pose proof(YI _ _ _ _ Run M)as Mt.
pose proof(YdA _(Yb2 8)YIR(proj2 code_insert_suffix)_ _ _(proj1 Mm)Last)as LastData.
assert(All:Yx t=Yx mid)by(rewrite Final,Close;exact LastData).
assert(Cu:Yf5 u tx kb)by(exact(Yw0 z u _ _ Cz eq_refl eq_refl eq_refl eq_refl)).
pose proof(YfvK head u mid bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first kb Mu(Yct head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop z u eq_refl Ck)Cu Key Write)as Imid.
assert(D:memaddrs t=memaddrs mid)by(rewrite(proj2 Mt);exact(eq_sym(proj2 Mm))).
assert(B:be t=be mid).
{ rewrite(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Run)))),(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Write)))).
change(be s=be z);rewrite(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Make))));exact(eq_sym(reached_byte_order _ _ _ _ At)). }
refine(YO6 mid t Mm _ Imid).
exact(conj(f_equal snd All)(conj D(conj B(fun c _=>f_equal(fun m=>m c)(f_equal fst All))))).
Qed.
End Getter.
End QbNQ.
Module QbNR.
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
Import Qat Qau QbM QbC Qa0 QcJ Qar Qfq Qae QBr QaT Qa7 QQ QT QJ QZ QaP QbW Qks Qeh Qbi QaE Qiq Qdr Qbk QbA Qde Qok Qeo.
Theorem YfvV {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor ceiling hp top:mapped s ->YFx s bs pl rows n bo arr tx log buf cell dir floor ceiling ->Yn s hp ->Yn t top ->w2n hp<=w2n top ->w2n tx+72<=w2n hp ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->w2n log+YP<=w2n arr+128 ->w2n log+YP<=floor ->FLOOKUP(globals t)(strlit "bal_accounts")=FLOOKUP(globals s)(strlit "bal_accounts") ->FLOOKUP(globals t)(Yaf false)=FLOOKUP(globals s)(Yaf false) ->memaddrs t=memaddrs s ->be t=be s ->Yyc s t hp log ->YFx t bs pl rows n bo arr tx log buf cell dir floor ceiling.
Proof.
intros M(h&parts&records&zones&old&fresh&index&H&Dir&B&T&Group&Strong&Sep&Name&Width&Start&Ready&Apart&Scratch&Safe&Floor&Bound&Regions&Reads)Ptr Stop Grow TxEnd Before After IdxLo FloorLo Accounts K Dom Byte Write.
unfold Yn in H,Ptr;rewrite Ptr in H;injection H as<-.
set(reg:=YdC(Ybz bs pl rows n log bo arr(BuilderKeyBuffer buf)tx)tx)in*.
assert(Own:reg log YP)by(left;right;right;right;left;right;split;reflexivity).
assert(RowWords:forall r,List.In r(old++fresh) ->forall b len a,YV r b len ->YA b len a ->memory t a=memory s a).
{ intros r I b len a Seg[L U];destruct(proj1 Group r I)as((Base&W&Wide&Live) &Far).
destruct(YcF s hp _ _ _ _ Live Base Wide b len Seg)as(_&_&End).
specialize(Far log YP b len Own Seg);unfold YU in Far;apply Write;lia. }
assert(Parts:forall b len,YeE s hp dir parts records zones b len ->forall a,YA b len a ->memory t a=memory s a).
{ intros b len Piece a[L U];pose proof Dir as(_&_&_&_&_&Cat).
pose proof(Yvq s hp dir parts records zones floor Cat Floor b len Piece).
destruct(YnP s hp dir parts records zones Dir b len Piece)as(_&_&End);apply Write;lia. }
assert(Ix:YaC t top index).
{ destruct Ready as(Base&W&Wide&Live);split;[exact Base|split;[exact W|split;[exact Wide|]]].
apply(Yf3 s t hp top _ _ _(table_lanes index)_ Live Grow W eq_refl Dom Byte).
intros b len a Seg[L U];destruct(Ydn s hp index b len(conj Base(conj W(conj Wide Live)))Seg);apply Write;lia. }
exists top,parts,records,zones,old,fresh,index;split;[exact Stop|split].
- exact(Yp0 s t hp top dir parts parts records zones Dir M Dom Byte Stop Grow(or_introl eq_refl)Accounts Parts).
- split.
+apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros a[L U];apply Write;lia]|exact B].
intros spec I;apply in_app_or in I as[I|[<-|[]]];[exact(Yi9 _ _ block_rows_checked _ I)|reflexivity].
+split.
*apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros a[L U];apply Write;lia]|exact T].
intros spec I;unfold tx_rows in I;cbn[List.In]in I;repeat destruct I as[<-|I];try contradiction;reflexivity|| (vm_compute;discriminate).
*split;[exact(Yls s t hp top reg _ Group Grow Dom Byte(fun r b len a I=>RowWords r I b len a))|split].
-- intros r I Case;assert(Pre:List.In r old \/exists i,List.In i[8;24;40;56] /\Yj s tx i=Word(Yq r)).
{ destruct Case as[Old|(i&Off&Slot)];[now left|right;exists i;split;[exact Off|]].
unfold Yj in*;rewrite<-Slot;symmetry;apply Write;destruct Off as[<-|[<-|[<-|[<-|[]]]]];rewrite w2n_add,w2n_n2w;change(dimword 64)with 18446744073709551616 in*;pose proof(w2n_lt hp);change(dimword 64)with 18446744073709551616 in*;repeat rewrite N.mod_small by lia;lia. }
destruct(Strong r I Pre)as(Base&W&Wide&Live);split;[exact Base|split;[exact W|split;[exact Wide|]]].
apply(Yf3 s t hp top _ _ _(table_lanes r)_ Live Grow W eq_refl Dom Byte);exact(RowWords r I).
-- split;[exact Sep|split;[now rewrite K|split;[exact Width|split;[exact Start|split;[exact Ix|split;[exact Apart|split;[exact Scratch|split;[exact Safe|split;[exact Floor|split;[lia|split;[exact Regions|]]]]]]]]]]].
exact(YeD3 s t hp top dir parts parts records zones ceiling index Dir Reads Parts Name K Ready Ix).
Qed.
End QbNR.
Module QbNS.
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
Import QbM Qb8R Qbk QbW Qde QaE Qiq QbNR QQ Qcv Qb3O Qbi QaL Qar Qau QzN Qae Qa7 QbA Qa0 Qcy Qad.
Open Scope N_scope.
Import alignment.
Theorem YfvW {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir msg fence first floor owns hp top:mapped s ->YDe bs pl rows n bo arr tx log buf cell dir msg fence first floor owns s ->Yn s hp ->Yn t top ->aligned 3 top ->w2n hp<=w2n top<=w2n Yy ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->w2n log+YP<=w2n arr+128 ->w2n log+YP<=floor ->owns log YP ->FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") ->FLOOKUP(globals t)(strlit "bal_accounts")=FLOOKUP(globals s)(strlit "bal_accounts") -> (forall flag,FLOOKUP(globals t)(Yaf flag)=FLOOKUP(globals s)(Yaf flag)) ->memaddrs t=memaddrs s ->be t=be s ->Yyc s t hp log ->YDe bs pl rows n bo arr tx log buf cell dir msg fence first floor owns t.
Proof.
intros M(Rt&Cat&P&h&st&H&Nx&Rst&Upper)Ptr Stop Al Span Before After IdxLo FloorLo Own BG TG Accounts Names Dom Byte Write.
split;[exact(YW8 s t bs tx msg fence first hp top owns log Rt Ptr Stop Al Span Before After Own BG TG Dom Byte Write)|].
destruct Rt as(h0&old&fresh&warm&H0&_&_&_&TxFit&FM&MF&FH&_&_&B&T&_&Gr&_).
pose proof(eq_trans(eq_sym Ptr)H0)as E0;injection E0 as<-.
pose proof(eq_trans(eq_sym Ptr)H)as E;injection E as<-.
split;[exact(YfvV s t bs pl rows n bo arr tx log buf cell dir floor(w2n fence)hp top M Cat Ptr Stop(proj1 Span)ltac:(lia)Before After IdxLo FloorLo Accounts(Names false)Dom Byte Write)|].
assert(Ready:forall r,List.In r(old++fresh) ->Ybj s hp r).
{ intros r I;exact(proj1(proj1 Gr r(in_or_app _ _ _(or_introl I)))). }
pose proof(proj1(P hp old fresh st Ptr B T Ready Nx Rst))as IxLow.
assert(RstV:YaC t top st).
{ destruct Rst as(Base&W&Wide&Live);split;[exact Base|split;[exact W|split;[exact Wide|]]].
apply(Yf3 s t hp top _ _ _(table_lanes st)_ Live(proj1 Span)W eq_refl Dom Byte).
intros b len a Seg[L U];destruct(Ydn s hp st b len(conj Base(conj W(conj Wide Live)))Seg);apply Write;lia. }
split;[|exists top,st;rewrite Names;exact(conj Stop(conj Nx(conj RstV Upper)))].
intros hp' old' fresh' ix H' B' T' R' G' I'.
assert(ix=st)by(apply(Ya8 t hp' top ix st(YaQ t hp' ix I')(YaQ t top st RstV));rewrite Names,Nx in G';now injection G').
subst ix.
pose proof(Yls s t hp top owns _ Gr(proj1 Span)Dom Byte)as Frame.
assert(Rv:forall r,List.In r(old++fresh) ->Ybj t top r).
{ assert(Keep:forall r b len a,List.In r((old++fresh)++warm) ->YV r b len ->YA b len a ->memory t a=memory s a).
{ intros r b len a I Seg[L U];destruct(proj1 Gr r I)as((Base&W&Wide&Live) &Far).
destruct(YcF s hp _ _ _ _ Live Base Wide b len Seg)as(_&_&End).
specialize(Far log YP b len Own Seg);unfold YU in Far;apply Write;lia. }
intros r I;exact(proj1(proj1(Frame Keep)r(in_or_app _ _ _(or_introl I)))). }
assert(old'=old).
{ apply(Ytw t hp' top bs _ old' old B');[|intros r I;apply R';apply in_or_app;now left|intros r I;apply Rv;apply in_or_app;now left].
apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros a[L U];apply Write;lia]|exact B].
intros spec I;apply in_app_or in I as[I|[<-|[]]];[exact(Yi9 _ _ block_rows_checked _ I)|reflexivity]. }
assert(fresh'=fresh).
{ apply(Ytw t hp' top tx _ fresh' fresh T');[|intros r I;apply R';apply in_or_app;now right|intros r I;apply Rv;apply in_or_app;now right].
apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros a[L U];apply Write;lia]|exact T].
intros spec I;unfold tx_rows in I;cbn[List.In]in I;repeat destruct I as[<-|I];try contradiction;reflexivity|| (vm_compute;discriminate). }
subst old' fresh';exact(P hp old fresh st Ptr B T Ready Nx Rst).
Qed.
End QbNS.
Module QbNT.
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
Import QaC Qb8R Qbk QbW Qat QZ QT Qa2 QU Qb8b QrI QbS QcJ QrK QQ Qha Qb8a Qbh QbC Qcv QSs Qb8Z Qmk Qoq Qgg QaL QG2 QN Qar Qau QzN QaT Qae Qa7 QbA Qa0 QcI Qcy.
Open Scope N_scope.
Local Opaque Yi evaluate.
Theorem YfvX {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first spec tab ret:let G:=YDe bs pl rows n bo arr tx log buf cell dir msg fence first floor(Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop)in mapped s ->G s ->List.In spec tx_rows ->~List.In(record_offset spec)[8;24;40;56] ->Yj s tx(record_offset spec)=Word tab -> (exists h row,Yn s h/\Yq row=tab/\YaR s h row) ->Ya s(strlit "t")tab ->evaluate(Yh guestFn_htab_del,s)=(Some(panSem.Return ret),t) ->G t.
Proof.
intros G M(Tables&Cat&Prot&hs&st&Hs&Nx&Rst&Upper)Spec Mut Slot(hq&row&Hq&Erow&Trunc)Arg Run.
set(owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop)in*.
set(reg:=YdC(Ybz bs pl rows n log bo arr(BuilderKeyBuffer buf)tx)tx).
assert(Cover:forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len)by(intros;now left).
assert(Links:ret=ValWord(n2w 1) ->forall hp r,Yn s hp ->YaU s tx spec r ->Ybj s hp r ->YDS s r).
{ intros _ hp r _((_&At) &_)Ready;rewrite Slot in At.
assert(r=row)by(apply(Ya8 s hp hq r row Ready(proj1 Trunc));congruence).
subst r;exact(proj2 Trunc). }
destruct(Yezu s t bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first transaction_fields spec tab ret owns Cover Tables Spec Slot M Arg Run Links)as(After&Words&_).
destruct Tables as(hp&os&fs&ws&Hp&Align&Lim&BsEnd&TxEnd&Fence&Msg&Top&Bs&Ts&Bl&Tr&Warm&Gr&Unique&Bounds).
destruct Cat as(h&parts&records&zones&old&fresh&index&H&Dir&B&T&Group&Strong&Sep&Name&Width&Start&Ready&Apart&Scratch&Safe&Floor&Bound&Regions&Reads).
unfold Yn in H,Hp;rewrite Hp in H;injection H as<-.
assert(OS:os=old).
{ apply(Ywf s hp hp bs _ os old Bl B);intros q I.
- exact(proj1(proj1 Gr q(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_introl I)))))).
- exact(proj1(proj1 Group q(in_or_app _ _ _(or_introl I)))). }
assert(FS:fs=fresh).
{ apply(Ywf s hp hp tx _ fs fresh Tr T);intros q I.
- exact(proj1(proj1 Gr q(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_intror I)))))).
- exact(proj1(proj1 Group q(in_or_app _ _ _(or_intror I)))). }
subst os fs;rewrite map_app in Unique;apply NoDup_app_remove_r in Unique.
destruct(Ybo s tx _ _ spec T Spec)as(pre&r&post&Eq&Bind).
assert(R:List.In r fresh)by(rewrite Eq;apply in_or_app;right;now left).
pose proof(in_or_app old fresh r(or_intror R))as I.
pose proof(proj1(proj1 Group r I))as Live.
pose proof Bind as((_&At) &_);rewrite Slot in At;injection At as Addr.
assert(ArgR:Ya s(strlit "t")(Yq r))by(congruence).
destruct(Yezw s t hp dir parts records zones r index bs tx(old++fresh)(w2n fence)ret M Dir Reads(Sep r I)I Name Ready Apart Live ArgR Run)as(DirT&IxT&NameT&ReadsT).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
assert(Fit:w2n tx+72<=dimword 64)by(pose proof(w2n_lt hp);lia).
assert(New:YYM t hp(Yq r)(Yav r)(table_stride r)(table_arrays_at r)).
{ destruct(classical_dec(ret=ValWord(n2w 1)))as[Ok|Miss].
- exact(proj1(Yd46 s t hp r ret Live(Links Ok hp r Hp Bind Live)(proj1 M)ArgR Run)).
- pose proof(YaXt s t ret(proj1 M)Run Miss)as E.
destruct Live as(L&W&Wide&Content);apply(Yl6 s t hp hp _ _ _(table_lanes r)_ Content(N.le_refl _)W eq_refl Dom Byte).
intros;now rewrite(f_equal(@memory 64 F)E:memory t=memory s). }
assert(GroupT:Ydc t hp reg(old++fresh)).
{ assert(E:old++fresh=(old++pre)++r::post)by(rewrite Eq,<-app_assoc;reflexivity).
rewrite E in Unique,Group|-*.
exact(proj1(Yd35 s t hp reg(old++pre)r post Group Unique Dom Byte(Ywu s t r hp ret Live(proj1 M)ArgR Run)New)). }
pose proof(w2n_lt hp)as Hdim.
assert(Bot:List.Forall2(YaU t bs)(block_rows++[YaJ])old).
{ apply(Y6a s t bs _ old 80 Dom ltac:(lia)YezJ);[intros;apply(Words bs 80);[apply Cover;left;left;left;auto|assumption]|exact B]. }
assert(Bft:List.Forall2(YaU t tx)tx_rows fresh).
{ apply(Y6a s t tx _ fresh 72 Dom ltac:(lia)YezK);[intros;apply(Words tx 72);[apply Cover;left;right;auto|assumption]|exact T]. }
assert(hs=hp)by(unfold Yn in Hs;rewrite Hp in Hs;now injection Hs);subst hs.
pose proof(Prot hp old fresh st Hp B T(fun q J=>proj1(proj1 Group q J))Nx Rst)as(_&Protect&_).
assert(RstV:YaC t hp st).
{ destruct Rst as(L&W&Wide&Content).
split;[exact L|split;[exact W|split;[exact Wide|]]].
apply(Yf3 s t hp hp _ _ _(table_lanes st)_ Content(N.le_refl _)W eq_refl Dom Byte).
intros b len x Seg Within;apply(Ywu s t r hp ret Live(proj1 M)ArgR Run).
intros(c&k&Hit&Cont).
pose proof(Protect c k b len(or_intror(or_intror(ex_intro _ r(conj I Hit))))Seg).
unfold YU,YA in*;lia. }
assert(Nt:FLOOKUP(globals t)(Yaf true)=Some(ValWord(Yq st))).
{ rewrite(YbP(Yaf true)_(YbL _ 10)(Yh guestFn_htab_del)ltac:(vm_compute;reflexivity)s t _(proj1 M)Run);exact Nx. }
assert(Storage:YjC t bs tx buf arr).
{ intros hp' old' fresh' ix H' B' T' R' G' I'.
assert(ix=st)by(apply(Ya8 t hp' hp ix st(YaQ t hp' ix I')(YaQ t hp st RstV));rewrite Nt in G';now injection G').
subst ix.
assert(Rv:forall r,List.In r(old++fresh) ->Ybj t hp r)by(intros qq II;exact(proj1(proj1 GroupT qq II))).
assert(Eo:old'=old).
{ refine(eq_sym(Ytw t hp hp' bs _ old old' Bot B' _ _));[intros qq II;apply Rv;apply in_or_app;now left|intros qq II;apply R';apply in_or_app;now left]. }
assert(Ef:fresh'=fresh).
{ refine(eq_sym(Ytw t hp hp' tx _ fresh fresh' Bft T' _ _));[intros qq II;apply Rv;apply in_or_app;now right|intros qq II;apply R';apply in_or_app;now right]. }
subst old' fresh'.
exact(Prot hp old fresh st Hp B T(fun r I=>proj1(proj1 Group r I))Nx Rst). }
split;[exact After|split;[|split;[exact Storage|exists hp,st;exact(conj(proj1 DirT)(conj Nt(conj RstV Upper)))]]].
exists hp,parts,records,zones,old,fresh,index.
refine(conj(proj1 DirT)(conj DirT(conj Bot(conj Bft(conj GroupT(conj _ _)))))).
+exact(Yezv s t hp tx old fresh reg r spec ret Group Unique T R Spec Bind Mut Strong(or_intror(conj eq_refl eq_refl))Fit(proj1 M)ArgR Run).
+exact(conj Sep(conj NameT(conj Width(conj Start(conj IxT(conj Apart(conj Scratch(conj Safe(conj Floor(conj Bound(conj Regions ReadsT))))))))))).
Qed.
End QbNT.
Module QbNU.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaC QbNS Qb8R Qat QZ QbS QPH QvH Qaa QaE Qiq Qm4 QQ QbC QjI Qajg QN Qar Qau Qae Qfj QcI Qad.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Lemma YfvY {F}(s en:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop hp top nj rn tab:let owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in let G:=YDe bs pl rows n bo arr tx log buf cell dir msg fence first floor owns in mapped s ->G s ->Yn s hp ->aligned 3 top ->w2n hp<=w2n top<=w2n Yy ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->w2n log+YP<=w2n arr+128 ->w2n log+YP<=floor ->YuG s tx log ->FLOOKUP(globals s)journal_key=Some(ValWord rn) ->Yj s tx 64=Word tab ->globals en=(globals s|+(strlit "heap_ptr",ValWord top))|+(strlit "journal_n",ValWord nj) ->memaddrs en=memaddrs s ->be en=be s ->YSI s en hp top log ->G en/\Yn en top/\Yj en tx 64=Word tab/\exists r,Yq r=tab/\YaR en top r.
Proof.
intros owns G M P H Al Span Before After IdxLo FloorLo O N Slot Ge De Be Jf.
pose proof(proj1 P)as(h&_&_&_&Ptr&_&_&_&TxEnd&FM&MF&FH&_).
pose proof(Yde s hp h H Ptr)as Eq;subst h.
assert(Own:owns log YP)by(left;left;left;unfold Ybz;right;right;right;left;right;split;reflexivity).
assert(Hen:Yn en top).
{ unfold Yn;rewrite Ge,!FLOOKUP_UPDATE;destruct(decide _)as[E|_];[discriminate E|];destruct(decide _)as[_|Ne];[reflexivity|exfalso;exact(Ne eq_refl)]. }
assert(Keys:forall k,k<>strlit "heap_ptr" ->k<>strlit "journal_n" ->FLOOKUP(globals en)k=FLOOKUP(globals s)k).
{ intros k A B;rewrite Ge,!FLOOKUP_UPDATE;repeat destruct(decide _);congruence. }
split.
- refine(YfvW s en bs pl rows n bo arr tx log buf cell dir msg fence first floor owns hp top M P H Hen Al Span Before After IdxLo FloorLo Own _ _ _ _ De Be(fun a Bound=>Jf a(or_introl Bound))).
+apply Keys;discriminate.
+apply Keys;discriminate.
+apply Keys;discriminate.
+intros[];apply Keys;discriminate.
- split;[exact Hen|split].
+unfold Yj;rewrite Jf;[exact Slot|left;rewrite Yo by(pose proof(w2n_lt hp);lia);lia|rewrite Yo by(pose proof(w2n_lt hp);lia);lia].
+destruct(O hp rn H N 64 ltac:(cbn;tauto))as(r&Sr&Tr&Far&_).
rewrite Slot in Sr;injection Sr as A;exists r;split;[symmetry;exact A|].
apply(YYT en hp top r);[|exact(proj1 Span)].
apply(YeM s en hp r Tr De Be).
intros b len a Seg C.
pose proof(Yjf s hp r b len Tr Seg).
pose proof(Far log YP b len(conj eq_refl eq_refl)Seg).
apply Jf;unfold YA,YU in*;lia.
Qed.
End QbNU.
Module QbNV.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import QaC Qb8R Qb8t QXO Qat QZ QT QU QbS Qaa QcJ QQ QbC Qcv Qay1 QaQ Qar Qau Qay QaT Qae QcI.
Open Scope N_scope.
Import alignment.
Local Abbreviation setter:= (Yh guestFn_htab_set).
Lemma YfvZ {F}(s:state 64 F)bs tx msg fence first owns tab hp r:YZ s bs tx msg fence first owns ->owns(YD bs)64 ->Yj s tx 64=Word tab ->Yn s hp ->Yq r=tab ->YaR s hp r ->undo_key s tab(YD bs).
Proof.
intros(h&old&fresh&warm&Ptr&_&_&_&_&_&_&_&_&_&_&Tx&_&Gr&_&Bounds)Buf Slot H E Tr.
unfold Yn in Ptr,H;rewrite H in Ptr;injection Ptr as<-.
destruct(YEH _ _ _ 7%nat(Build_record_table 64 52 56 8)Tx eq_refl)as(q&AtQ& (_&Val) &Width&_).
change(Yj s tx 64=Word(Yq q))in Val;rewrite Slot in Val;injection Val as A.
assert(Iq:List.In q((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;right;eapply List.nth_error_In;exact AtQ).
assert(Eq:r=q)by(eapply(Ya8 s hp hp);[exact(proj1 Tr)|exact(proj1(proj1 Gr q Iq))|congruence]).
subst q;change(Yav r=52)in Width.
exists hp,r;refine(conj H(conj E(conj Tr _))).
pose proof(proj2(proj2(Bounds _ _ Buf)))as End.
set(k:=YD bs)in*.
assert(Al:aligned 3 k)by(unfold k;apply aligned_align).
assert(Adr:w2n(k+n2w 64)%w=w2n k+64)by(rewrite Yo by(pose proof(w2n_lt hp);lia);reflexivity).
exists(k+n2w 64)%w;split;[exact Al|split].
- apply aligned_iff in Al;apply aligned_iff;change(w2n k mod 8=0)in Al.
change(w2n(k+n2w 64)%w mod 8=0);rewrite Adr,N.add_mod by discriminate;rewrite Al;reflexivity.
- split;[lia|split;[lia|]].
intros b len Seg;rewrite Adr;exact(proj2(proj1 Gr r Iq)k 64 b len Buf Seg).
Qed.
Theorem Yfva {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell directory floor msg fence first packet stop dst value ret hp r(owns:word 64->N->Prop):let regular:=YdC(Ybz bs pl rows n log bo arr(BuilderKeyBuffer buf)tx)tx in let base:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in(forall b len,base b len ->owns b len) ->mapped s ->YDe bs pl rows n bo arr tx log buf cell directory msg fence first floor owns s ->Yn s hp ->Yq r=dst ->YaR s hp r ->Yj s tx 64=Word dst ->Ya s(strlit "t")dst ->Ya s(strlit "key")(YD bs) ->Ya s(strlit "value")value ->evaluate(setter,s)=(Some(panSem.Return ret),t) ->YDe bs pl rows n bo arr tx log buf cell directory msg fence first floor owns t/\ forall b len a,owns b len ->YA b len a ->memory t a=memory s a.
Proof.
intros regular base Cover M Pair Hp Addr Tr Slot T K V Run.
assert(Buf:owns(YD bs)64).
{ apply Cover;left;left;left;unfold Ybz;right;right;right;left;left;left;split;reflexivity. }
exact(Yf0r s t bs pl rows n bo arr tx log buf cell directory floor msg fence first packet stop(Build_record_table 64 52 56 8)dst(YD bs)value ret owns Cover M Pair ltac:(cbn;auto 10)ltac:(cbn;intuition discriminate) (YfvZ s bs tx msg fence first owns dst hp r(proj1 Pair)Buf Slot Hp Addr Tr)Slot T K V Run).
Qed.
End QbNV.
Module QbNW.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaC QbNS Qb8R QbNT QbNU QbNV Qat QZ QT QU QbS Qvk QaE QQ Qac QbC QJ QbLm QkQ QN QG Qay QaT Qae.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Theorem Yfvb {F}(start s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop rowfloor kbuf address lo L tab ret:let owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in let G:=YDe bs pl rows n bo arr tx log buf cell dir msg fence first floor owns in mapped start ->G s ->YbK s bs pl rows n bo arr tx rowfloor log kbuf address(BuilderKeyBuffer buf)msg fence first lo L ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->w2n log+YP<=w2n arr+128 ->w2n log+YP<=floor ->Yj s tx 64=Word tab ->Ya s(strlit "t")tab ->Ya s(strlit "key")(YD bs) -> ((exists value,Ya s(strlit "value")value/\reached QG.entry_call start(Yh guestFn_jset)s/\ evaluate(Yh guestFn_jset,s)=(Some(panSem.Return ret),t)) \/ (reached QG.entry_call start(Yh guestFn_jdel)s/\ evaluate(Yh guestFn_jdel,s)=(Some(panSem.Return ret),t))) ->G t.
Proof.
intros owns G Ms Pair(prior& (rn&N&_&D&_&R&O&_) &_)Before After IdxLo FloorLo Slot T K Cases.
pose proof R as(hp&old&fresh&warm&H&Al&Lim&_).
pose proof D as(_&_&_&_&_&_& (_&_&_&_&_&_&J&Cap&_) &_).
assert(Fit:w2n log+YP<=dimword 64)by(pose proof(w2n_lt tx);lia).
destruct Cases as[(value&V&At&Run)|(At&Run)].
- pose proof(path_mapped _ _ _ _ Ms At)as M.
destruct(YEt QG.entry_call start s t hp log tab(YD bs)value ret M H Lim Fit J Cap T K V At Run)as(en&fin&rv&next&nj&AtE&Ev&Ft&_&Te&Ke&Ve&Aln&Span&_&Ge&De&Be&Jf).
destruct(YfvY s en bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop hp next _ rn tab M Pair H Aln Span Before After IdxLo FloorLo O N Slot Ge De Be Jf)as(Pen&Hen&Se&r&A&Tr).
destruct(Yfva en fin bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop tab value rv next r owns(fun _ _ W=>W)(path_mapped _ _ _ _ Ms AtE)Pen Hen A Tr Se Te Ke Ve Ev)as(Pfin&_).
exact(YezQ fin t bs pl rows n bo arr tx log buf cell dir msg fence first floor owns Ft Pfin).
- pose proof(path_mapped _ _ _ _ Ms At)as M.
destruct(YfqN QG.entry_call start s t hp log tab(YD bs)rn ret M H Lim Fit J Cap T K N At Run)as[Same|(en&fin&rv&next&AtE&Ev&Ft&Te&Ke&Aln&Span&Ge&De&Be&Jf)].
+injection Same as Mem Glob.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
assert(Own:owns log YP)by(left;left;left;unfold Ybz;right;right;right;left;right;split;reflexivity).
refine(YfvW s t bs pl rows n bo arr tx log buf cell dir msg fence first floor owns hp hp M Pair H _ Al(conj(N.le_refl _)Lim)Before After IdxLo FloorLo Own _ _ _ _ Dom Byte _).
*unfold Yn;rewrite Glob;exact H.
*now rewrite Glob.
*now rewrite Glob.
*now rewrite Glob.
*intros;now rewrite Glob.
*intros a _ _;now rewrite Mem.
+destruct(YfvY s en bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop hp next _ rn tab M Pair H Aln Span Before After IdxLo FloorLo O N Slot Ge De Be Jf)as(Pen&Hen&Se&r&A&Tr).
apply(YezQ fin t bs pl rows n bo arr tx log buf cell dir msg fence first floor owns Ft).
exact(YfvX en fin bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first(Build_record_table 64 52 56 8)tab rv(path_mapped _ _ _ _ Ms AtE)Pen ltac:(cbn;auto 10)ltac:(cbn;intuition discriminate)Se(ex_intro _ next(ex_intro _ r(conj Hen(conj A Tr))))Te Ev).
Qed.
End QbNW.
Module QbNX.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaC QT QU QbS QcD QcJ QaE Qey QQ Qac QbC QJ QkQ QrW Qbi QaL QN Qar Qau Qae.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Theorem Yfvc {F} root(start s t:state 64 F)(r:table_instance)key value ret bs pl rows n bo arr tx log builder msg fence first hp old fresh warm L:let owns:=YS bs pl rows n bo arr tx log builder fence first in YgV s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ->Ydc s hp owns(L++(old++fresh)++warm) ->List.In r(L++(old++fresh)++warm) ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->mapped start ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbN)) ->Ya s(strlit "t")(Yq r) ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->reached root start(Yh guestFn_jset)s ->evaluate(Yh guestFn_jset,s)=(Some(panSem.Return ret),t) ->forall b len x,owns b len ->YA b len x -> ~(w2n log<=w2n x<w2n log+YP) ->memory t x=memory s x.
Proof.
intros owns Lay Gr Ir Before After Ms J Cap T K V At Run b len x Reg Cell Away.
pose proof(path_mapped _ _ _ _ Ms At)as M.
pose proof Lay as(H&Al&Lim&BsTx&TxF&FM&MF&FH&_&_&_&_&_&_&_&Bnd).
assert(Fit:w2n log+YP<=dimword 64)by(pose proof(w2n_lt hp);lia).
destruct(YEt root start s t hp log(Yq r)key value ret M H Lim Fit J Cap T K V At Run)as(en&fin&rv&next&nj&AtE&Ev&Ft&_&Te&Ke&Ve&Aln&Span&_&Ge&De&Be&Jf).
set(G:=L++(old++fresh)++warm)in*.
assert(Ol:owns log YP)by(unfold owns,YS,Yai,YdC,Ybz,journal_output_regions;left;left;right;right;right;left;right;split;reflexivity).
assert(Rq:forall q,List.In q G ->forall c k,YV q c k ->88<=w2n c/\24<=k/\w2n c+k<=w2n hp).
{ intros q I c k Sg;destruct(proj1(proj1 Gr q I))as(Bq&Wq&Wide&Rep);exact(YcF s hp _ _ _ _ Rep Bq Wide c k Sg). }
assert(SegKeep:forall q c k y,List.In q G ->YV q c k ->YA c k y ->memory en y=memory s y).
{ intros q c k y I Sg Cy;destruct(Rq q I c k Sg)as(L1&L2&L3).
pose proof(proj2(proj1 Gr q I)log YP c k Ol Sg)as Sp.
apply Jf;unfold YA,YU in*;lia. }
assert(Gen:Ydc en next owns G).
{ apply(Yls s en hp next owns G Gr(proj1 Span)De Be).
intros q c k y I Sg Cy;exact(SegKeep q c k y I Sg Cy). }
assert(Hen:Yn en next).
{ unfold Yn;rewrite Ge,!FLOOKUP_UPDATE;destruct(decide _)as[E|_];[discriminate E|];destruct(decide _)as[_|Ne];[reflexivity|exfalso;exact(Ne eq_refl)]. }
pose proof(Bnd b len Reg)as Bds.
pose proof(proj1(YfH _ _)(proj2(proj1 Gr r Ir))b len Reg)as Out.
assert(Mfin:memory fin x=memory en x).
{ destruct Bds as(L1&L2&L3).
exact(Yk7 en fin next r key value rv(proj1(proj1 Gen r Ir))Hen(proj2 Span)(path_mapped _ _ _ _ Ms AtE)Te Ke Ve Ev b len x L1 L2 ltac:(lia)Out Cell). }
assert(Men:memory en x=memory s x).
{ apply Jf;unfold YA in Cell;lia. }
rewrite(f_equal(@memory 64 F)Ft:memory t=memory fin),Mfin;exact Men.
Qed.
End QbNX.
Module QbNY.
Import Base Classical.
Import words.
Import lemmas.
Import string.
Import finite_map.
Import extra.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qau.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import alignment.
Import QaP Qae Qab QAH QaE Qm4.
Import ProtectedGlobal.
Import QIl.
Import QaT.
Import QFJ QGE QaQ Qa7.
Import Parameters.
Import QAH QaL Qiq Qb0e QbJ.
Import list.
Import QDz Qcv QaQ QaL Qaz6 QFJ QTz Qb0e QGE QaC.
  Lemma Yfvd {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp buf outer members L:Ynr s tx hp log buf outer members ->Yam s bs pl rows n bo arr tx log builder msg fence first ->YuZ s bs pl rows n bo arr tx log builder msg fence first L -> (forall r,List.In r members ->exists q,List.In q L/\Yq q=Yq r) ->exists owns,YZ s bs tx msg fence first owns/\owns tx 72/\ (YS bs pl rows n bo arr tx log builder fence first log YP ->owns log YP) /\ forall r,List.In r members ->forall b len,YV r b len ->owns b len.
Proof.
intros D(h&old&fresh&warm&Layout)Ext Cover.
pose proof D as(_&_&_&_&Hp&_&_&_& (_&_&Members&_) &_).
pose proof Layout as(H&Al&Max&BsEnd&TxEnd&Before&Bound&FirstEnd&Bs&Ts&Bl&Tr&W&Group&Nodup&Bounds).
destruct(Ext h old fresh warm Layout)as(G&Ne).
set(owns:=fun b len=>YS bs pl rows n bo arr tx log builder fence first b len \/exists r,List.In r members/\YV r b len).
exists owns;split.
- exists h,old,fresh,warm;refine(conj H(conj Al(conj Max(conj BsEnd(conj TxEnd(conj Before(conj Bound(conj FirstEnd(conj Bs(conj Ts(conj Bl(conj Tr(conj W(conj _(conj Nodup _))))))))))))))).
+split;[|exact(proj2 Group)];intros item I;split;[exact(proj1(proj1 Group item I))|].
intros b len c k[O|(r&Ir&Seg)]Piece;[exact(proj2(proj1 Group item I)b len c k O Piece)|].
destruct(Cover r Ir)as(q&Iq&Adr).
assert(Iq':List.In q(L++(old++fresh)++warm))by(apply in_or_app;now left).
pose proof(Members r Ir)as((Ready&_) &_).
assert(Eq:r=q)by(apply(Ya8 s hp h);[exact Ready|exact(proj1(proj1 G q Iq'))|symmetry;exact Adr]).
subst r;exact(proj2 G item q(in_or_app _ _ _(or_intror I))Iq' (fun E=>Ne q item Iq I(eq_sym E))b len c k Seg Piece).
+intros b len[B|(r&Ir&Seg)];[exact(Bounds b len B)|].
unfold Yn in H,Hp;rewrite Hp in H;injection H as<-.
exact(YC5 s hp r b len(proj1(Members r Ir))Seg).
- split;[left;left;right;auto|split;[now left|]].
intros r I b len B;right;exists r;auto.
Qed.
  Import Qb5Q.
Lemma Yfve {F}(s t:state 64 F)bs pl rows n bo arr tx floor log buf address builder msg fence first rn prior L h old fresh warm(alternative:Prop):Yesa s bs pl rows n bo arr tx floor log buf address builder msg fence first rn prior L h old fresh warm ->YS bs pl rows n bo arr tx log builder fence first log YP -> (forall hp outer members owns,YZ s bs tx msg fence first owns ->owns tx 72 ->owns log YP -> (forall r,List.In r members ->forall b len,YV r b len ->owns b len) ->Ynr s tx hp log buf outer members ->Yeau s tx hp log outer members rn -> (exists top c,w2n hp<=w2n top/\(c=rn \/w2n c=w2n rn+1) /\ Ynr t tx top log buf outer members/\ Yeau t tx top log outer members c) \/alternative) -> (exists c,(c=rn \/w2n c=w2n rn+1) /\FLOOKUP(globals t)journal_key=Some(ValWord c) /\w2n c<=YbN/\ YQj t tx floor log buf address prior(w2n c) /\ Ytr t log(w2n c)(YwZ t tx address prior)) \/alternative.
Proof.
intros(N&Cap&Dir&Targets&Layout&Hist&Ext&RegL)Log Update.
destruct(YeX9 s tx floor log buf address prior(w2n rn)Dir)as(hp&outer&members&Reg&Grow&Id&Ds&Ptr&Keys&Inner&Width).
assert(Tables:Yam s bs pl rows n bo arr tx log builder msg fence first)by(exists h,old,fresh,warm;exact Layout).
destruct(Yfvd s bs pl rows n bo arr tx log builder msg fence first hp buf outer members L Ds Tables Ext)as(owns&Group&RegionTx&RegionLog&Coverage).
{ intros r I;apply RegL;apply(proj1(Reg _));exists r;auto. }
assert(History:Yeau s tx hp log outer members rn).
{ refine(conj N(conj Cap(conj _(conj Ptr(conj Keys Inner))))).
intros i I;destruct(Targets i I)as(tab&key&prev&W0&W8&W24&K).
exists tab,key,prev;refine(conj W0(conj W8(conj W24 _))).
unfold YwZ in*;rewrite Id;destruct K as[Off|[A|R]]; [now left|right;now left|right;right;exact(proj2(Reg _)R)]. }
destruct(Update hp outer members owns Group RegionTx(RegionLog Log)Coverage Ds History)as[(top&c&After&C&Dt&Past)|Other];[left|now right].
destruct Past as(Nt&Ct&T&P&K&I).
exists c;split;[exact C|split;[exact Nt|split;[exact Ct|split]]].
- exists top,outer,members;refine(conj Reg(conj _(conj Id(conj Dt(conj P(conj K I))))));lia.
- intros i Below;destruct(T i Below)as(tab&key&prev&W0&W8&W24&Kn).
exists tab,key,prev;refine(conj W0(conj W8(conj W24 _))).
unfold YwZ in*;rewrite<-Id;destruct Kn as[Off|[A|R]]; [now left|right;now left|right;right;exact(proj1(Reg _)R)].
Qed.
End QbNY.
Module QbNZ.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem.
Import Ast.
Import QN QT Qav QcB QdR QJ Qab QbT QdX QhK QaP.
Open Scope N_scope.
Local Opaque evaluate.
  Definition Yfvf(p:prog 64):bool:=match p with|Dec k _ _(Dec s _ _(DecCall l _ f _(Seq _ _)))=>bool_decide(k=strlit "klen" /\s=strlit "stride" /\l=strlit "leaf" /\f=strlit "htab_find_leaf") |_=>false end.
Definition Yfvg f:=bool_decide(f=strlit "htab_del").
Definition Yfvh(p:prog 64):bool:=match p with|Call(Some(None,None))f[Var Local a;Var Local b]=>bool_decide(f=strlit "htab_del" /\a=strlit "t" /\b=strlit "slot") |_=>false end.
Definition Yfvi p:=QdR.invokes_name(strlit "htab_del")p&&negb(Yfvh p).
Definition incorporation_functions:=Eval vm_compute in call_closure 5000[](QdX.callees Yba).
Definition Yfvj f:=existsb(fun g=>bool_decide(g=f))incorporation_functions.
Example incorporation_delete_checked:forallb(Yrh Yfvf Yfvg)(functions guestAst)=true/\ forallb(YaG(Yij Yfvf(fun _=>false))(fun _=>true))(functions guestAst)=true/\ forallb(YaG Yfvi Yfvj)(functions guestAst)=true/\ excludes_site Yfvi Yfvj Yba=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Opaque Yi.
  End QbNZ.
Module QbNa.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QJ QT QN Qav QcB QTB Qk5 SiteTracker Qaq Qcd Qjs QbNZ QCy.
Definition journal_body(del:bool):=Yh(if del then guestFn_jdel else guestFn_jset).
Definition update_body(del:bool):=Yh(if del then guestFn_htab_del else guestFn_htab_set).
Definition Yfvk(del:bool):=if del then strlit "htab_del" else strlit "htab_set".
Definition Yfvl(del:bool):=if del then Yfvf else YGd.
Definition journal_helpers:=Eval vm_compute in grow_preparation 16(source_callees(journal_body true)++source_callees(journal_body false)).
Definition Yfvm:=Ydx journal_helpers.
Local Lemma Yfvn del writer:let mark:=YZB(Yfvk writer)in forallb(YaG mark Yfvm)(functions guestAst)=true/\ forallb(YaG(fun _=>false)Yfvm)(functions guestAst)=true/\ excludes_site(fun _=>false)Yfvm(journal_body del)=true.
Proof. destruct del,writer;vm_compute;repeat split;reflexivity. Qed.
Theorem Yfvo {F} del writer(s en:state 64 F):code s=Yi ->reached(journal_body del)s(update_body writer)en ->del=writer/\ exists site caller args ls rt,lreach(journal_body del)s site caller/\YN site(Yfvk writer)args/\ QJ.entry_call caller(Yfvk writer)args(update_body writer)ls rt/\en=set_locals ls(dec_clock caller).
Proof.
intros C At.
assert(Origins:forallb(Yrh(Yfvl writer)(fun f=>bool_decide(f=Yfvk writer)))(functions guestAst)=true/\ forallb(YaG(Yij(Yfvl writer)(fun _=>false))(fun _=>true))(functions guestAst)=true).
{ destruct writer;[exact(conj(proj1 incorporation_delete_checked)(proj1(proj2 incorporation_delete_checked)))|exact setter_incoming_checked]. }
destruct(Ygd(Yfvl writer)(fun _=>false)(fun f=>bool_decide(f=Yfvk writer)) (proj1 Origins)(proj2 Origins)(journal_body del)s en(update_body writer)C ltac:(destruct writer,del;reflexivity)ltac:(destruct writer,del;reflexivity)At ltac:(destruct writer;reflexivity))as(site&caller&Path&_& [No|(f&args&ls&rt&Name&Call&Enter&Eq)]);[discriminate No|].
apply bool_decide_spec in Name;subst f.
destruct(Yfvn del writer)as(Marks&Calls&Root).
assert(M:YZB(Yfvk writer)site=true).
{ destruct site;cbn[YN]in Call;try contradiction;destruct Call as[->_];apply bool_decide_spec;reflexivity. }
pose proof(YOy _ _ _ _ _ _ Marks Calls Root C Path M)as L.
split;[|exists site,caller,args,ls,rt;auto].
destruct del,writer;try reflexivity;exfalso;refine(YkS _ _ _ _ _ _ _ L Call);vm_compute;reflexivity.
Qed.
End QbNa.
Module QbNb.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QbNa QCy QLG QPH QJ QT QN QcI Qfj Qa7 Qar QTz Qau QaL Qay2 Qay1 Qha Qcv Qm4 Qiq QaP QaK Qy1 Qjs QT2 Qba Qaxk Qaxo SiteTracker Qae QaE QQ QZ QU.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Theorem Yfvp {F} del(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp rn off tab:mapped s ->Yam s bs pl rows n bo arr tx log builder msg fence first ->YuG s tx log ->Yn s hp ->FLOOKUP(globals s)journal_key=Some(ValWord rn) ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbN)) ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->List.In off[16;48;64] ->Yao s tx off tab ->Ya s(strlit "t")tab ->w2n log+YP<=w2n tab ->YBA(QbNa.journal_body del)s log.
Proof.
intros M R Hist H N J Cap Before After Ix Slot T Floor.
destruct(Hist hp rn H N off Ix)as(r&Cell&Tr&Apart&_).
rewrite(proj2 Slot)in Cell;injection Cell as Adr.
assert(Layout:forall writer en,reached(QbNa.journal_body del)s(update_body writer)en ->if writer then YeJm en log else YeJl en log).
{ intros writer en At.
destruct(Yfvo del writer s en(proj1 M)At)as(<- &site&y&args&ls&rt&L&Call&Enter& ->).
assert(Prefix:Yam y bs pl rows n bo arr tx log builder msg fence first/\ Ya y(strlit "t")tab/\Yyc s y hp log/\mapped y).
{ destruct del;[eapply YeUw|eapply YeUv];eassumption. }
destruct Prefix as(Ry&Ty&Frame&My).
destruct(targ(QbNa.journal_body del)s site y(Yfvk del)args ltac:(destruct del;[exact(proj2 journal_targs)|exact(proj1 journal_targs)])L Call)as(rest& ->).
pose proof(YeTR y(Yfvk del)(strlit "t")rest _ ls rt ltac:(destruct del;cbn;tauto)(proj1 My)Enter)as Tc.
assert(Te:Ya(set_locals ls(dec_clock y))(strlit "t")(Yq r)).
{ unfold Ya in*;rewrite Tc,<-Adr;exact Ty. }
destruct Ry as(top&old&fresh&warm&Lay).
pose proof Lay as(Hp&_&Max&_&BoundTx&BoundFence&BoundMsg&BoundFirst&_&_&_&TxRows&_&Gr&_).
destruct(YeKI off Ix)as(i&spec&AtSpec&Off&_).
destruct(YEH _ _ _ i spec TxRows AtSpec)as(q&AtQ&SlotQ&_).
assert(Same:Yj y tx off=Yj s tx off).
{ rewrite<-Off;exact(YeUy s y bs pl rows n bo arr tx log builder msg fence first hp transaction_fields spec R H Before After(List.nth_error_In _ _ AtSpec)Frame). }
destruct SlotQ as(_&CQ);rewrite Off,Same,(proj2 Slot)in CQ;injection CQ as AQ.
assert(TrY:YaR y hp r).
{ eapply(YeM s y hp r Tr(YbJ _ _ _ _(Yaa _ _ _ _ L)) (QT2.reached_byte_order _ _ _ _(Yaa _ _ _ _ L))).
intros b len a Seg W;pose proof(YC5 s hp r b len Tr Seg)as(_&_&End).
pose proof(Apart log YP b len(conj eq_refl eq_refl)Seg)as Gap.
unfold YU in Gap;unfold YA in W;apply Frame;lia. }
assert(Member:List.In q((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;right;eapply List.nth_error_In;exact AtQ).
pose proof(proj1(proj1 Gr q Member))as Ready.
assert(Eq:r=q)by(apply(Ya8 y hp top r q(proj1 TrY)Ready);congruence).
subst q.
assert(TrE:YaR(set_locals ls(dec_clock y))top r)by(exact(Yid y(set_locals ls(dec_clock y))top r eq_refl eq_refl eq_refl(conj Ready(proj2 TrY)))).
destruct del.
- exists top,r;split;[exact TrE|split;[exact Te|congruence]].
- destruct Enter as(vs&_&Lookup&_);rewrite(proj1 My)in Lookup.
destruct(Y2p vs ls rt Lookup)as(_&key&value&_&_&K&V).
exists top,r,key,value;split;[exact TrE|split;[exact Hp|split;[exact Max|split;[exact Te|]]]].
split;[exact K|split;[exact V|split;[congruence|lia]]]. }
split;[exact(Layout false)|exact(Layout true)].
Qed.
End QbNb.
Module QbNc.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QbNY QbNb Qb5Q QaL QaC QbLs QJ QQ QG QN QT Qay2 Qb0i QbLr Qm4 QGE Qae QaK QaE Qab QU Qau Qac QIl QFJ Qa7.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Theorem Yfvq {F} (del:bool) (start s t:state 64 F)bs pl rows n bo arr tx floor log buf address builder msg fence first ret rn prior L h old fresh warm off tab:let body:=if del then Yh guestFn_jdel else Yh guestFn_jset in mapped start ->reached QG.entry_call start body s ->Yesa s bs pl rows n bo arr tx floor log buf address builder msg fence first rn prior L h old fresh warm ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->List.In off[16;48;64] ->Yao s tx off tab ->Ya s(strlit "t")tab ->w2n log+YP<=w2n tab ->evaluate(body,s)=(Some(panSem.Return ret),t) ->exists c,(c=rn \/w2n c=w2n rn+1) /\FLOOKUP(globals t)journal_key=Some(ValWord c) /\w2n c<=YbN/\ YQj t tx floor log buf address prior(w2n c) /\ Ytr t log(w2n c)(YwZ t tx address prior).
Proof.
intros body M At Live Before End Ix Slot T Floor Run.
assert(Region:YS bs pl rows n bo arr tx log builder fence first log YP)by(left;left;right;right;right;left;right;auto).
match goal with|- ?Goal=>enough(Choice:Goal \/False)by tauto end.
refine(Yfve s t bs pl rows n bo arr tx floor log buf address builder msg fence first rn prior L h old fresh warm False Live Region _).
intros hp outer members owns Group Tx Log Coverage D History.
pose proof(YeKJ s bs tx hp log buf outer members msg fence first owns off tab Group Tx Log Coverage D T Ix Slot)as Target.
assert(Good:YwZ s tx(Yq outer)members tab hp)by(left;exists off;auto).
pose proof D as(_&_&_&_&Hp&_&J&Cap&_).
pose proof Live as(N&_&_&_&Layout&OH&_).
assert(Tables:Yam s bs pl rows n bo arr tx log builder msg fence first)by(exists h,old,fresh,warm;exact Layout).
pose proof(path_mapped _ _ _ _ M At)as Ms.
pose proof(Yfvp del s bs pl rows n bo arr tx log builder msg fence first hp rn off tab Ms Tables OH Hp N J Cap Before End Ix Slot T Floor)as Updates.
destruct(YfqT del start s(proj1 M)At)as(tab0&key&_&K&V).
pose proof Group as(top&_&_&_&H&_&_&_&_&_&_&_&_&_&_&_&_&_&_&Bounds).
unfold Yn in H,Hp;rewrite Hp in H;injection H as<-.
destruct(Bounds tx 72 Tx)as(Low&_&Bound);destruct(Bounds log YP Log)as(LogLow&_).
left;destruct del.
- exact(YfqS s t tx hp log buf outer members rn tab key ret Ms Bound Low LogLow End D History T K Good Target Updates Run).
- destruct(V eq_refl)as(value&Value).
destruct(Yeb2 s t tx hp log buf outer members rn tab key value ret Ms Bound Low LogLow End D History T K Value Good Target Updates Run)as(stop&c&Grow&Inc&Dir&Last).
exists stop,c;exact(conj Grow(conj(or_intror Inc)(conj Dir Last))).
Qed.
End QbNc.
Module QbNd.
Import QaC Qar.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QZ QJ QQ Qae Qad Qac QG Qar QaK QaE Qa7 Qfj QcI QjI QPH QJU QR6 QSz Qajg Qazu QbNc Qb5Q Qb0o Qha QaT QvH FirstDirectRows QLG Qau.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qbi QS9 QcD QbC QaC QbS QcJ QoL QrK Qmk Qajg Qiq Qag Qb0n QcI Qvk.
Theorem Yfvr {F}(start s t:state 64 F)off tab key ret bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L:let P:=fun x:state 64 F=>YbK x bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L in mapped start ->88<=w2n tx ->88<=w2n log ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->reached QG.entry_call start(Yh guestFn_jdel)s ->evaluate(Yh guestFn_jdel,s)=(Some(panSem.Return ret),t) ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->List.In off[16;48;64] ->Yao s tx off tab ->P s ->w2n log+YP<=w2n tab ->P t/\(forall b len a,YS bs pl rows n bo arr tx log builder fence first b len ->YA b len a ->~(w2n log<=w2n a<w2n log+YP) ->memory t a=memory s a).
Proof.
intros P Ms Tx Low Before After At Run T K Ioff Slot Live Floor.
pose proof(path_mapped _ _ _ _ Ms At)as M.
destruct Live as(prior& (rn&N&Cap&D&Tg&R&O&E&Cv) &Pfloor).
pose proof R as(hp&old&fresh&warm&Lay).
pose proof Lay as(H&Al&Lim&BsTx&TxF&FM&MF&FH&_&_&_&_&_&_&_&Bnd).
destruct(E hp old fresh warm Lay)as(Gr&Ne).
assert(W:Yesa s bs pl rows n bo arr tx floor log kbuf address builder msg fence first rn prior L hp old fresh warm)by(exact(conj N(conj Cap(conj D(conj Tg(conj Lay(conj O(conj E Cv)))))))).
destruct(Yfvq true start s t bs pl rows n bo arr tx floor log kbuf address builder msg fence first ret rn prior L hp old fresh warm off tab Ms At W Before After Ioff Slot T Floor Run)as(c&_&Nt&Capt&Dt&Tgt).
destruct D as(h0&outerMap&rws&Reg&Grow&Id&Dir&Ptr&Keys&Inner).
pose proof Dir as(Ts&_&_&_&H0&_&Jl&Jc&_).
pose proof(Yde s hp h0 H H0)as ->.
assert(Fit1:w2n rn+1<dimword 64)by(change YbN with 524288 in Cap;change(dimword 64)with 18446744073709551616;lia).
assert(TxHp:w2n tx+72<=w2n hp)by lia.
destruct(O hp rn H N off Ioff)as(r&Sr&Trw&Apl&_).
assert(Ar:Yq r=tab)by(destruct Slot as(_&Sl);rewrite Sr in Sl;injection Sl as E0;exact E0).
pose proof(Y5S s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm off r Lay Ioff Sr Trw)as Ir.
set(owns:=YS bs pl rows n bo arr tx log builder fence first)in*.
set(G:=L++(old++fresh)++warm)in*.
assert(IoG:List.In r G)by(apply in_or_app;right;exact Ir).
set(Region:=fun b len=>(b=bs/\len=80) \/(b=tx/\len=72) \/(b=fence/\len=w2n first-w2n fence) \/exists q,List.In q G/\Yq q<>Yq r/\YV q b len).
assert(Ol:owns log YP)by(unfold owns,YS,Yai,YdC,Ybz,journal_output_regions;left;left;right;right;right;left;right;split;reflexivity).
assert(Otx:owns tx 72)by(unfold owns,YS,Yai,YdC,Ybz;left;right;split;reflexivity).
assert(Rq:forall q,List.In q G ->forall c0 k,YV q c0 k ->88<=w2n c0/\24<=k/\w2n c0+k<=w2n hp).
{ intros q I c0 k Sg;destruct(proj1(proj1 Gr q I))as(Bq&Wq&Wide&Rep);exact(YcF s hp _ _ _ _ Rep Bq Wide c0 k Sg). }
assert(Below:forall b len x,Region b len ->YA b len x ->w2n x+8<=w2n hp/\~(w2n log<=w2n x<w2n log+YP)).
{ intros b len x Rg Cx;destruct Rg as[(-> & ->)|[(-> & ->)|[(-> & ->)|(q&I&_&Sg)]]].
- destruct(Bnd bs 80 ltac:(unfold owns,YS,Yai,YdC,Ybz;left;left;left;split;reflexivity))as(_&_&B3).
unfold YA in Cx;split;lia.
- destruct(Bnd tx 72 Otx)as(_&_&B3);unfold YA in Cx;split;lia.
- destruct(Bnd fence(w2n first-w2n fence)ltac:(unfold owns,YS,Yai,YdC,Ybz;right;split;reflexivity))as(_&_&B3).
unfold YA in Cx;split;lia.
- destruct(Rq q I b len Sg)as(_&_&B3).
pose proof(proj2(proj1 Gr q I)log YP b len Ol Sg)as Sp.
unfold YA,YU in*;split;lia. }
assert(OutO:forall b len x,Region b len ->YA b len x ->~YER r x).
{ intros b len x Rg Cx(b' &n' &Sg&C').
destruct Rg as[(-> & ->)|[(-> & ->)|[(-> & ->)|(q&I&Nq&Sq)]]].
- pose proof(proj2(proj1 Gr r IoG)bs 80 b' n' ltac:(unfold owns,YS,Yai,YdC,Ybz;left;left;left;split;reflexivity)Sg)as Sp.
unfold YA,YU in*;lia.
- pose proof(proj2(proj1 Gr r IoG)tx 72 b' n' Otx Sg)as Sp;unfold YA,YU in*;lia.
- pose proof(proj2(proj1 Gr r IoG)fence(w2n first-w2n fence)b' n' ltac:(unfold owns,YS,Yai,YdC,Ybz;right;split;reflexivity)Sg)as Sp.
unfold YA,YU in*;lia.
- pose proof(proj2 Gr r q IoG I(fun E0=>Nq(eq_sym E0))b len b' n' Sq Sg)as Sp;unfold YA,YU in*;lia. }
set(Q:=fun u:state 64 F=>YuG u tx log/\(forall b len x,Region b len \/(owns b len/\~(w2n log<=w2n x<w2n log+YP)) ->YA b len x ->memory u x=memory s x) /\ exists stop,Yn u stop/\aligned 3 stop/\w2n hp<=w2n stop<=w2n Yy/\YaR u stop r).
assert(QEq:forall x y:state 64 F,memory y=memory x ->globals y=globals x ->memaddrs y=memaddrs x ->be y=be x ->Q x ->Q y).
{ intros x y Mm Gg Dd Bb(Ox&Kx&stop&Px&Ax&Sx&Trx);split;[exact(YeXL x y tx log Mm Gg Dd Bb Ox)|split].
- intros b len a Rg Ca;rewrite Mm;exact(Kx b len a Rg Ca).
- exists stop;split;[unfold Yn;rewrite Gg;exact Px|split;[exact Ax|split;[exact Sx|exact(Yid x y stop r Mm Dd Bb Trx)]]]. }
assert(Qs:Q s)by(split;[exact O|split;[intros b len x _ _;reflexivity|exists hp;exact(conj H(conj Al(conj(conj(N.le_refl _)Lim)Trw)))]]).
destruct(YebM Q QG.entry_call start s t bs pl rows n bo arr tx log builder msg fence first hp rn tab key ret Ms R O H Al Jl Jc N Fit1 T K At Run Before After QEq Qs)as(Ot&Kt&stop&Pt&At' &Span&Trt).
{ intros en u v Ncap OldEn DEn BEn(top0&H0e&A0e&S0e)Ren OHen Cen Men Tn Kn Run2 Cu.
assert(Tre:YaR en top0 r).
{ apply(YYT en hp top0 r);[|exact(proj1 S0e)].
apply(YeM s en hp r Trw DEn BEn).
intros b len cell Sg C;pose proof(Yjf s hp r b len Trw Sg)as Bl.
apply OldEn;[unfold YA in C;lia|].
pose proof(Apl log YP b len(conj eq_refl eq_refl)Sg)as Sp;unfold YU,YA in*;lia. }
assert(Tn':Ya en(strlit "t")(Yq r))by(rewrite Ar;exact Tn).
assert(TxTop:w2n tx+72<=w2n top0)by lia.
assert(LogTop:w2n log+YP<=w2n top0)by lia.
assert(Cc:w2n(rn+n2w 1)%w<=YbN).
{ rewrite w2n_add_small by exact Fit1;lia. }
assert(TxCell:forall j,j+8<=72 ->Yj en tx j=Yj s tx j).
{ intros j Lo;unfold Yj.
assert(Wa:w2n(tx+n2w j)%w=w2n tx+j)by(apply w2n_add_small;pose proof(w2n_lt hp);lia).
apply OldEn;rewrite Wa;lia. }
assert(SlotEn:Yj en tx off=Word tab).
{ rewrite TxCell;[exact(proj2 Slot)|cbn[List.In]in Ioff;destruct Ioff as[<-|[<-|[<-|[]]]];lia]. }
split;[|split].
- exact(proj2(YeXW en u bs pl rows n bo arr tx log builder msg fence first(rn+n2w 1)%w v off Ren OHen After Cc Cen Ioff ltac:(rewrite SlotEn;exact Tn)Men Run2 Cu)).
- pose proof(Ywu en u r top0 v(proj1 Tre)(proj1 Men)Tn' Run2)as Wd.
intros b len x[Rg|(Owned&Away)]Cx.
+rewrite(Wd x(OutO b len x Rg Cx)).
destruct(Below b len x Rg Cx)as(B1&B2);exact(OldEn x B1 B2).
+rewrite(Wd x).
*apply OldEn;[pose proof(Bnd b len Owned);unfold YA in Cx;lia|exact Away].
*intros(b' &n' &Sg&C').
pose proof(proj2(proj1 Gr r IoG)b len b' n' Owned Sg)as Sp.
unfold YA,YU in*;lia.
- destruct(Yd46 en u top0 r v(proj1 Tre)(proj2 Tre)(proj1 Men)Tn' Run2)as(Ct&Lt).
exists top0;split;[unfold Yn in*;rewrite(delete_global_read en u(strlit "heap_ptr")v ltac:(cbn;tauto)(proj1 Men)Run2);exact H0e|].
split;[exact A0e|split;[exact S0e|]].
destruct(proj1 Tre)as(Bq&Wq&Wide&_);split;[exact(conj Bq(conj Wq(conj Wide Ct)))|exact Lt]. }
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byt&_).
assert(Gbs:FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs")).
{ pose proof jdel_bs_keeps as Ck;apply andb_true_iff in Ck as[Closed Checked].
exact(Qag.Yap _ _ Closed(_,s)(proj1 M)Checked _ _ Run). }
assert(Gts:FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts"))by(destruct Dt as(_&_&_&_&_&_& (Ts2&_) &_);rewrite Ts,Ts2;reflexivity).
destruct(YeZl s t bs pl rows n bo arr tx log builder msg fence first hp old fresh warm L r r stop Lay Gr Ne Ir Pt At' Span Gbs Gts Dom Byt(fun b len a Reg=>Kt b len a(or_introl Reg))eq_refl eq_refl eq_refl(proj1 Trt)(fun X A _=>A))as(Rt&Et).
split.
2:{ intros b len a Owned Cell Away;exact(Kt b len a(or_intror(conj Owned Away))Cell). }
exists prior;split;[exists c|exact Pfloor]. exact(conj Nt(conj Capt(conj Dt(conj Tgt(conj Rt(conj Ot(conj Et Cv))))))).
Qed.
End QbNd.
Module QbNe.
Import QbNX QaC Qar.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QZ QJ QQ Qae Qad Qac QG QaL Qar QaK QaE Qa7 Qfj QcI QjI Qcv Qon QPH QJU QQU QR6 QSz QWj Qajg Qb0j Qazu QbNc Qb5Q Qay2 Qb0o Qay6 Qha QaT QvH FirstDirectRows QLG Qau.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qvk.
Theorem Yfvs {F}(start s t:state 64 F)off tab key value ret bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L:let P:=fun x:state 64 F=>YbK x bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L in mapped start ->88<=w2n tx ->88<=w2n log ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->reached QG.entry_call start(Yh guestFn_jset)s ->evaluate(Yh guestFn_jset,s)=(Some(panSem.Return ret),t) ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->List.In off[16;48;64] ->Yao s tx off tab ->P s ->w2n log+YP<=w2n tab -> (forall hp r,Yn s hp ->Yq r=tab ->YaR s hp r ->YpJ tab hp(array_keys(table_arrays_at r))(array_nodes(table_arrays_at r))(array_order(table_arrays_at r)) (Yc9(table_arrays_at r))(table_stride r)key(Yav r)) ->P t/\(forall b len a,YS bs pl rows n bo arr tx log builder fence first b len ->YA b len a ->~(w2n log<=w2n a<w2n log+YP) ->memory t a=memory s a).
Proof.
intros P Ms Tx Low Before After At Run T K V Ioff Slot Live Floor RQ.
pose proof(path_mapped _ _ _ _ Ms At)as M.
destruct Live as(prior& (rn&N&Cap&D&Tg&R&O&E&Cv) &Pfloor).
pose proof R as(hp&old&fresh&warm&Lay).
pose proof Lay as(H&Al&Lim&BsTx&TxF&FM&MF&FH&_&_&_&_&_&_&_&Bnd).
destruct(E hp old fresh warm Lay)as(Gr&Ne).
assert(W:Yesa s bs pl rows n bo arr tx floor log kbuf address builder msg fence first rn prior L hp old fresh warm)by(exact(conj N(conj Cap(conj D(conj Tg(conj Lay(conj O(conj E Cv)))))))).
destruct(Yfvq false start s t bs pl rows n bo arr tx floor log kbuf address builder msg fence first ret rn prior L hp old fresh warm off tab Ms At W Before After Ioff Slot T Floor Run)as(c&_&Nt&Capt&Dt&Tgt).
destruct D as(h0&outer&rws&Reg&Grow&Id&Dir&Ptr&Keys&Inner).
pose proof Dir as(Ts&_&_&_&H0&_&Jl&Jc&_).
pose proof(Yde s hp h0 H H0)as ->.
assert(Fit1:w2n rn+1<dimword 64)by(change YbN with 524288 in Cap;change(dimword 64)with 18446744073709551616;lia).
assert(TxHp:w2n tx+72<=w2n hp)by lia.
destruct(O hp rn H N off Ioff)as(r&Sr&Trw&Apl&_).
assert(Ar:Yq r=tab)by(destruct Slot as(_&Sl);rewrite Sr in Sl;injection Sl as E0;exact E0).
pose proof(Y5S s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm off r Lay Ioff Sr Trw)as Ir.
pose proof(RQ hp r H Ar Trw)as Query;rewrite<-Ar in Query.
destruct(YeXU QG.entry_call start s t hp log rn tab ret M H Lim ltac:(lia)Jl Jc N T Al At Run)as(_&_&_&_&_&_&Room&_).
set(Q:=fun u:state 64 F=>(Yam u bs pl rows n bo arr tx log builder msg fence first/\YuG u tx log) /\ exists stop r',Yn u stop/\aligned 3 stop/\w2n hp<=w2n stop<=w2n Yy/\ Yq r'=Yq r/\Yav r'=Yav r/\table_stride r'=table_stride r/\YaR u stop r' /\ (forall X,Yau X r ->(forall b n0,X b n0 ->w2n b+n0<=w2n hp) ->Yau X r')).
assert(QEq:forall x y:state 64 F,memory y=memory x ->globals y=globals x ->memaddrs y=memaddrs x ->be y=be x ->Q x ->Q y).
{ intros x y Mm Gg Dd Bb((Rx&Ox) &stop&r1&Px&Ax&Sx&E1&E2&E3&Tx1&Apx).
split;[split;[exact(Yhd x y _ _ _ _ _ _ _ _ _ _ _ _ Rx Mm Gg Dd Bb)|exact(YeXL x y tx log Mm Gg Dd Bb Ox)]|].
exists stop,r1;refine(conj _(conj Ax(conj Sx(conj E1(conj E2(conj E3(conj(Yid x y stop r1 Mm Dd Bb Tx1)Apx))))))).
unfold Yn;rewrite Gg;exact Px. }
destruct(YeZe Q QG.entry_call start s t bs pl rows n bo arr tx log builder msg fence first hp rn tab key value ret Ms R O H Al Jl Jc N Fit1 T K V At Run Before After QEq)as((Rt&Ot) &stop&r' &Pt&At' &Span&Ea&Eb&Es&Rd0&ApT).
{ intros en u v OldEn DEn BEn(top0&H0e&A0e&S0e)Ren OHen Cen Men Tn Kn Vn Run2 Cu.
assert(Tre:YaR en top0 r).
{ apply(YYT en hp top0 r);[|exact(proj1 S0e)].
apply(YeM s en hp r Trw DEn BEn).
intros b len cell Sg C;pose proof(Yjf s hp r b len Trw Sg)as Bl.
apply OldEn;[unfold YA in C;lia|].
pose proof(Apl log YP b len(conj eq_refl eq_refl)Sg)as Sp;unfold YU,YA in*;lia. }
assert(Tn':Ya en(strlit "t")(Yq r))by(rewrite Ar;exact Tn).
assert(QueryEn:YpJ(Yq r)top0(array_keys(table_arrays_at r))(array_nodes(table_arrays_at r))(array_order(table_arrays_at r)) (Yc9(table_arrays_at r))(table_stride r)key(Yav r))by(eapply YeKd;[exact Query|exact(proj1 S0e)]).
assert(SlotEn:Yj en tx off=Word(Yq r)).
{ destruct(YeKI off Ioff)as(i&spec&S&Off&_).
pose proof(YeUy s en bs pl rows n bo arr tx log builder msg fence first hp transaction_fields spec R H Before After(List.nth_error_In _ _ S)OldEn)as Keep.
change(Yj en tx(record_offset spec)=Yj s tx(record_offset spec))in Keep;rewrite Off in Keep;now rewrite Keep. }
split.
{ assert(Capacity:w2n(rn+n2w 1)%w<=YbN)by(rewrite w2n_add_small by exact Fit1;lia).
apply(YeXH en u bs pl rows n bo arr tx log builder msg fence first(rn+n2w 1)%w v off key value Ren OHen Before After Low Capacity Cen Ioff).
- intros h2 q H2 AtQ Tq;rewrite SlotEn in AtQ;injection AtQ as AQ.
pose proof(Yde en top0 h2 H0e H2)as SameHeap;subst h2.
assert(Eq:r=q)by(eapply(Ya8 en top0 top0);[exact(proj1 Tre)|exact(proj1 Tq)|exact AQ]).
now subst q.
- rewrite SlotEn;exact Tn'.
- exact Kn.
- exact Vn.
- exact Men.
- exact Run2.
- exact Cu. }
destruct(YeZc en u r top0 key value v Tre H0e A0e(proj2 S0e)QueryEn Men Tn' Kn Vn Run2)as(stop&r1&P1&A1&S1&E1&E2&E3&T1&Ap1).
assert(Sp1:w2n hp<=w2n stop<=w2n Yy)by(split;[exact(N.le_trans _ _ _(proj1 S0e)(proj1 S1))|exact(proj2 S1)]).
exists stop,r1;refine(conj P1(conj A1(conj Sp1(conj E1(conj E2(conj E3(conj T1 _))))))).
intros X AX BX;apply Ap1;[exact AX|intros b n0 Xb;eapply N.le_trans;[exact(BX b n0 Xb)|exact(proj1 S0e)]]. }
pose proof(proj1 Rd0)as Rd.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byt&_).
pose proof Rt as(h2&o2&f2&w2&Lay2).
pose proof Lay2 as(_&_&_&_&_&_&_&_&Gb2&Gt2&_).
pose proof Lay as(_&_&_&_&_&_&_&_&Gb1&Gt1&_).
assert(Tr:Ya s(strlit "t")(Yq r))by(rewrite Ar;exact T).
assert(IrG:List.In r(L++(old++fresh)++warm))by(apply in_or_app;right;exact Ir).
pose proof(Yeb3 QG.entry_call start s t r key value ret bs pl rows n bo arr tx log builder msg fence first hp old fresh warm L Lay Gr IrG Before After Ms Jl Jc Tr K V At Run)as Kt.
destruct(YeZl s t bs pl rows n bo arr tx log builder msg fence first hp old fresh warm L r r' stop Lay Gr Ne Ir Pt At' Span ltac:(rewrite Gb2,Gb1;reflexivity)ltac:(rewrite Gt2,Gt1;reflexivity)Dom Byt Kt Ea Eb Es Rd ApT)as(_&Et).
split.
2:{ exact(Yfvc QG.entry_call start s t r key value ret bs pl rows n bo arr tx log builder msg fence first hp old fresh warm L Lay Gr IrG Before After Ms Jl Jc Tr K V At Run). }
exists prior;split;[exists c|exact Pfloor]. exact(conj Nt(conj Capt(conj Dt(conj Tgt(conj Rt(conj Ot(conj Et Cv))))))).
Qed.
End QbNe.
Module QbNf.
Import QaC Qar.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import QbNe QvH Qb9Y QN QT QJ QQ QG QZ QU Qay QaE Qau QaK Qay1 QaT Qcv.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qvk.
Theorem Yfvt {F}(start s t:state 64 F)tab value ret bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L:let P:=fun x=>YbK x bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L in mapped start ->w2n bs+80<=w2n log ->88<=w2n log ->w2n log+YP<=w2n tx ->reached QG.entry_call start(Yh guestFn_jset)s ->evaluate(Yh guestFn_jset,s)=(Some(panSem.Return ret),t) ->Ya s(strlit "t")tab ->Ya s(strlit "key")(YD bs) ->Ya s(strlit "value")value ->Yao s tx 64 tab ->w2n log+YP<=w2n tab ->P s ->P t/\(forall b len a,YS bs pl rows n bo arr tx log builder fence first b len ->YA b len a ->~(w2n log<=w2n a<w2n log+YP) ->memory t a=memory s a).
Proof.
intros P M Before Low After At Run T K V Slot Floor Live.
refine(Yfvs start s t 64 tab(YD bs)value ret bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L M ltac:(lia)Low Before After At Run T K V ltac:(cbn;tauto)Slot Live Floor _).
intros hp r Hp Adr Tr.
destruct Live as(_& (_&_&_&_&_& (top&old&fresh&warm&Lay) &_) &_).
pose proof Lay as(H&_&_&_&_&_&_&_&_&_&_&Tx&_&Group&_).
pose proof(Yde s hp top Hp H)as Eq;subst top.
destruct(YEH _ _ _ 7%nat(Build_record_table 64 52 56 8)Tx eq_refl)as(q&AtQ& (_&Val) &Width&_).
change(Yj s tx 64=Word(Yq q))in Val;rewrite(proj2 Slot)in Val;injection Val as A.
assert(Iq:List.In q((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;right;eapply List.nth_error_In;exact AtQ).
assert(E:r=q)by(eapply(Ya8 s hp hp);[exact(proj1 Tr)|exact(proj1(proj1 Group q Iq))|congruence]).
subst q;rewrite<-Adr.
apply(Yf34 s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm r Lay Iq).
change(Yav r=52)in Width;lia.
Qed.
End QbNf.
Module QbNg.
Import QaC Qar.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import panLang.
Import QFt QZ QT QU QLG Qww Qvk Qhq QaE QaK QQ QbNd Qj6 Qaf Qaq QbLs QJ Qay1 QN QG Qay QaT QbNf Qaz QanG.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import extra.
Import ListNotations.
Import list.
Import alist.
Import ListNotations.
Lemma Yfvu {F}(u:state 64 F)f arg rest b ls rt key:code u=Yi ->f=strlit "jset" \/f=strlit "jdel" ->Ya u(strlit "k")key ->QJ.entry_call u f(arg::Var Local(strlit "k")::rest)b ls rt ->Ya(set_locals ls(dec_clock u))(strlit "key")key.
Proof.
intros C Kind K(vs&A&L&_).
cbn[extra.OPT_MMAP]in A.
destruct(eval u arg)as[v|];[|discriminate].
unfold Ya in K;cbn[eval]in A;rewrite K in A.
destruct(extra.OPT_MMAP(eval u)rest)as[vr|];cbn in A;[|discriminate];injection A as<-.
unfold lookup_code in L;rewrite C in L.
assert(S:FLOOKUP Yi(strlit "jset")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(Yh guestFn_jset,One)))by(vm_compute;reflexivity).
assert(D:FLOOKUP Yi(strlit "jdel")=Some([(strlit "t",One);(strlit "key",One)],(Yh guestFn_jdel,One)))by(vm_compute;reflexivity).
destruct Kind as[->| ->];[rewrite S in L|rewrite D in L].
all:destruct(_&&_)%bool eqn:Sh in L;[injection L as _<- _|discriminate L].
all:apply andb_true_iff in Sh as(_&R);apply bool_decide_spec in R.
all:repeat match goal with H:list.LIST_REL _(_::_)_|- _=>inversion H;clear H;subst end.
all:match goal with H:list.LIST_REL _[]_|- _=>inversion H;clear H;subst end.
all:unfold Ya;cbn[set_locals locals list.ZIP list.MAP List.map fst];rewrite FLOOKUP_FUPDATE_LIST;reflexivity.
Qed.
Definition Yfvv:exp 64:=panLang.Load One(Op asm.Add[Var Global(strlit "ts");Const(n2w 64)]).
Theorem Yfvw {F}(start u t:state 64 F)f rest ret bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L:let args:=Yfvv::Var Local(strlit "k")::rest in let site:=panLang.Call(Some(None,None))f args in let P:=fun s=>YbK s bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L in mapped start ->reached QG.entry_call start site u ->f=strlit "jset" \/f=strlit "jdel" ->w2n bs+80<=w2n log ->88<=w2n log ->w2n log+YP<=w2n tx ->Ya u(strlit "k")(YD bs) -> (forall tab,Yj u tx 64=Word tab ->w2n log+YP<=w2n tab) ->P u ->evaluate(Seq site(panLang.Return(panLang.Const(n2w 0))),u)=(Some(panSem.Return ret),t) ->P t/\(forall b len a,YS bs pl rows n bo arr tx log builder fence first b len ->YA b len a ->~(w2n log<=w2n a<w2n log+YP) ->memory t a=memory u a).
Proof.
intros args site P M At Kind Before Low After Key Floor Rows Run.
destruct(seq_call_ret _ _ _ _ _ _ Run)as(mid&Call&End).
rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;injection End as _<-.
destruct(YbM _ _ u mid None Call Logic.I)as(vs&b&ls&rt&v&z&A&D&Body&_& ->).
assert(En:QJ.entry_call u f args b ls rt).
{ exists vs;exact(conj A(conj D(Y4X _ _ _ _ _ Call))). }
pose proof(YJ _ _(proj1 M)_ _ At)as C.
pose proof Rows as(_& (_&_&_&_&_& (hp&old&fresh&warm&Lay) &_) &_).
pose proof Lay as(_&_&_&_&_&_&_&_&_&Ts&_&Tx&_).
destruct(YeV3 u f tx 64 _ b ls rt C Kind Ts En)as(tab&T&Slot).
pose proof(Yfvu u f Yfvv rest b ls rt _ C Kind Key En)as K.
destruct(YEH _ _ _ 7%nat(Build_record_table 64 52 56 8)Tx eq_refl)as(q&_& (Dom&_) &_).
set(en:=set_locals ls(dec_clock u))in*.
assert(SlotE:Yao en tx 64 tab)by exact(conj Dom Slot).
pose proof(YcW u en bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L Before After eq_refl Rows)as Inp.
assert(Back:P z ->P(empty_locals(set_locals(locals u)z)))by exact(YcW z(empty_locals(set_locals(locals u)z))bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L Before After eq_refl).
assert(Post:P z/\(forall b len a,YS bs pl rows n bo arr tx log builder fence first b len ->YA b len a ->~(w2n log<=w2n a<w2n log+YP) ->memory z a=memory en a));[|exact(conj(Back(proj1 Post))(proj2 Post))].
assert(Here:YN site f args)by(split;reflexivity).
pose proof(reached_child _ _ _ _ _ _ At(Qj6.call_child _ _ _ _ _ _ _ Here En))as Visit.
destruct Kind as[->| ->].
- pose proof(Qhq.lookup_body _ _ _ _ _ _ _ _ _ C En YeV5)as ->.
destruct(YfqT false start en(proj1 M)Visit)as(_&_&_&_&Value).
destruct(Value eq_refl)as(val&V).
exact(Yfvt start en z tab val v bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L M Before Low After Visit Body T K V SlotE(Floor tab Slot)Inp).
- pose proof(Qhq.lookup_body _ _ _ _ _ _ _ _ _ C En YeV6)as ->.
exact(Yfvr start en z 64 tab(YD bs)v bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L M ltac:(lia)Low Before After Visit Body T K ltac:(cbn;tauto)SlotE Inp(Floor tab Slot)).
Qed.
End QbNg.
Module QbNh.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import panLang.
Import QaC Qb8R QFt QbNW QbNg Qat QU QbS QLG Qww Qvk Qhq QaE QQ Qj6 Qaf Qaq QbLs QJ QN QG Qay Qaz QanG.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import extra.
Import ListNotations.
Import list.
Import alist.
Import ListNotations.
Theorem Yfvx {F}(start u t:state 64 F)f rest ret bs pl rows n bo arr tx floor log kbuf address buf msg fence first lo L cell dir lower packet stop:let args:=Yfvv::Var Local(strlit "k")::rest in let site:=panLang.Call(Some(None,None))f args in let builder:=BuilderKeyBuffer buf in let owns:=Yai(YS bs pl rows n bo arr tx log builder fence first)packet stop in let G:=YDe bs pl rows n bo arr tx log buf cell dir msg fence first lower owns in mapped start ->reached QG.entry_call start site u ->f=strlit "jset" \/f=strlit "jdel" ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->w2n log+YP<=w2n arr+128 ->w2n log+YP<=lower ->Ya u(strlit "k")(YD bs) ->YbK u bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L ->G u ->evaluate(Seq site(panLang.Return(panLang.Const(n2w 0))),u)=(Some(panSem.Return ret),t) ->G t.
Proof.
intros args site builder owns G M At Kind Before After IdxLo FloorLo Key Rows Pair Run.
destruct(seq_call_ret _ _ _ _ _ _ Run)as(mid&Call&End).
rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;injection End as _<-.
destruct(YbM _ _ u mid None Call Logic.I)as(vs&b&ls&rt&v&z&A&D&Body&_& ->).
assert(En:QJ.entry_call u f args b ls rt).
{ exists vs;exact(conj A(conj D(Y4X _ _ _ _ _ Call))). }
pose proof(YJ _ _(proj1 M)_ _ At)as C.
pose proof Rows as(_& (_&_&_&_&_& (hp&old&fresh&warm&Lay) &_) &_).
pose proof Lay as(_&_&_&_&_&_&_&_&_&Ts&_&Tx&_).
destruct(YeV3 u f tx 64 _ b ls rt C Kind Ts En)as(tab&T&Slot).
pose proof(Yfvu u f Yfvv rest b ls rt _ C Kind Key En)as K.
set(en:=set_locals ls(dec_clock u))in*.
pose proof(YcW u en bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L Before After eq_refl Rows)as Inp.
pose proof(YezQ u en bs pl rows n bo arr tx log buf cell dir msg fence first lower owns eq_refl Pair)as Pe.
apply(YezQ z(empty_locals(set_locals(locals u)z))bs pl rows n bo arr tx log buf cell dir msg fence first lower owns eq_refl).
refine(Yfvb start en z bs pl rows n bo arr tx log buf cell dir lower msg fence first packet stop floor kbuf address lo L tab v M Pe Inp Before After IdxLo FloorLo Slot T K _).
assert(Here:YN site f args)by(split;reflexivity).
pose proof(reached_child _ _ _ _ _ _ At(Qj6.call_child _ _ _ _ _ _ _ Here En))as Visit.
destruct Kind as[->| ->].
- pose proof(Qhq.lookup_body _ _ _ _ _ _ _ _ _ C En YeV5)as ->.
destruct(YfqT false start en(proj1 M)Visit)as(_&_&_&_&Value).
destruct(Value eq_refl)as(val&V).
left;exists val;exact(conj V(conj Visit Body)).
- pose proof(Qhq.lookup_body _ _ _ _ _ _ _ _ _ C En YeV6)as ->.
right;exact(conj Visit Body).
Qed.
End QbNh.
Module QbNi.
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
Import Qb9R Qb9G Qb9Z QvH QSq Qvk QaE Qbb QN Qay Qae.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Theorem YDR {F}(s t:state 64 F)bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L:let buf:=YD bs in w2n bs+80<=w2n buf ->w2n buf+64<=w2n log ->w2n log+YP<=w2n tx ->globals t=globals s ->memaddrs t=memaddrs s ->be t=be s ->YdS s t(w2n buf)52 ->YbK s bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L ->YbK t bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L.
Proof.
intros buf Low High After G D B W Rows.
pose proof Rows as(_& (_&_&_&_&_&RM&_&Ext&_) &_).
pose proof RM as(hp&old&fresh&warm&Lay).
pose proof Lay as(H&A&Max&_&_&_&_&_&_&_&_&Tx&_&Group&_).
assert(Keep:forall a,YeZg s bs pl rows n bo arr tx log builder msg fence first kbuf a ->memory t a=memory s a).
{ intros a I;pose proof(Yf35 s bs pl rows n bo arr tx log builder msg fence first kbuf a RM Low High ltac:(lia)I)as Away.
apply W;fold buf in Away;lia. }
assert(Pt:Yn t hp)by(unfold Yn;now rewrite G).
destruct(YeZi s t bs pl rows n bo arr tx log kbuf builder msg fence first hp hp H Pt A(conj(N.le_refl _)Max)D B Keep L ltac:(now rewrite G)ltac:(now rewrite G)RM Ext)as((top&old' &fresh' &warm' &New) &Et).
pose proof(Yde t hp top Pt(proj1 New))as E;subst top.
refine(Yf25 s t bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo hp hp old fresh warm old' fresh' warm' L Rows Lay New(N.le_refl _)After D B _ _ _ Et _ _).
- intros;now rewrite G.
- intros a C;apply Keep;right;now left.
- intros a C;apply Keep;right;right;right;now left.
- intros off r I Slot Tr b len a Seg C.
pose proof(Yf2u s tx hp hp off r old fresh warm _ Tx Group I Slot Tr)as InR.
apply Keep;right;right;right;right;exists r,b,len;split;[|auto].
left;exists hp,old,fresh,warm,L;exact(conj Lay(conj Ext(in_or_app _ _ _(or_intror InR)))).
- intros r I b len a Seg C;apply Keep;right;right;right;right;exists r,b,len;split;[|auto].
left;exists hp,old,fresh,warm,L;exact(conj Lay(conj Ext(in_or_app _ _ _(or_introl I)))).
Qed.
End QbNi.
Module QbNj.
Import Qb9F QbNS QbNh Qb8R Qat QbS QbC QaC Qar.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import panLang.
Import Qbw Qbf QaD QFt QbNi QbIS QbFM QbNg Qex QZ QT QU Qw8 Qd8 QvH Qvk Qaa Qnr QCA Qhq QaE QQ Qa9 Qax Qac QId Qj6 QJ Qab QY QN SiteTracker QG Qay Qbx QHD Qae Qad.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import extra.
Import ListNotations.
Import lemmas.
Import alignment.
Definition beacon_pair_step {F}bs pl rows n bo arr tx log builder msg fence first(s t:state 64 F):Prop:=forall buf cell dir lower packet last,builder=BuilderKeyBuffer buf ->w2n log+YP<=w2n arr+128 ->w2n log+YP<=lower ->let owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet last in let G:=YDe bs pl rows n bo arr tx log buf cell dir msg fence first lower owns in G s ->G t.
Theorem Yfvy {F}(start e t:state 64 F)bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L ret:let P:=fun s=>YbK s bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L in mapped start ->reached QG.entry_call start YBf e ->Yal bs tx ->w2n(YD bs)+64<=w2n log ->w2n log+YP<=w2n tx ->FLOOKUP(globals e)sk_key=Some(ValWord(YD bs)) -> (forall tab,Yj e tx 64=Word tab ->w2n log+YP<=w2n tab) ->sok(params(strlit "set_transient_storage"))e ->P e ->evaluate(YBf,e)=(Some(panSem.Return ret),t) ->P t/\beacon_pair_step bs pl rows n bo arr tx log builder msg fence first e t/\(forall b len a,YS bs pl rows n bo arr tx log builder fence first b len ->YA b len a ->~(w2n log<=w2n a<w2n log+YP) -> (w2n a+8<=w2n(YD bs) \/w2n(YD bs)+52<=w2n a) ->memory t a=memory e a).
Proof.
intros P M0 At(Early&_)KeyGap After Sk Floor So Rows Run.
assert(Before:w2n bs+80<=w2n log)by lia.
assert(Low:88<=w2n log)by lia.
pose proof(path_mapped _ _ _ _ M0 At)as M.
pose proof Rows as(_& (_&_&_&_&_&R&_) &_).
pose proof(proj1 M)as C.
destruct(So(strlit "value")(Comb[One;One;One;One])ltac:(vm_compute;reflexivity))as(vv&Lv&Sv).
destruct(shape4 vv Sv)as(w1&w2&w3&w4& ->).
pose proof R as(h&_&_&_&Hp&Al&Hi&_&TxF&FM&MF&FH&_&_&_&_&_&_&_&Bnd).
assert(Fit:w2n(YD bs)+52<=scratchStart)by(change scratchStart with 2952790016;rewrite YF0 in Hi;lia).
cbn[YBf Yh guestFn_set_transient_storage body]in Run.
destruct(Yxj YBf e e t _ _ _ _ _ ret(lr0 _ _)Run)as(b1&ls1&rt1&v1&z1&t1&En1&Run1&L1&Post1& ->).
pose proof(Qhq.lookup_body e _ _ _ _ _ _ _ _ C En1 YeV9)as ->.
destruct(YjL(set_locals ls1(dec_clock e))z1(YD bs)v1 C Sk ltac:(change scratchStart with 2952790016 in Fit;change(dimword 64)with 18446744073709551616;lia)Run1)as(G1&W1).
pose proof(YFw(set_locals ls1(dec_clock e))z1(YD bs)v1 C Sk ltac:(pose proof(w2n_lt tx);lia)Run1)as Ekey.
set(x1:=set_var(strlit "k")v1(set_locals(locals e)z1))in*.
destruct(Yxj _ _ _ _ _ _ _ _ _ _ L1 Post1)as(b2&ls2&rt2&v2&z2&t2&En2&Run2&L2&Post2& ->).
pose proof(Yda _ _ _ _ C L1)as C1.
destruct En2 as(vs2&_&D2&_);rewrite C1 in D2.
pose proof(Yb2 8(strlit "u256_is_zero")ltac:(vm_compute;reflexivity)vs2 b2 ls2 rt2 D2(set_locals ls2(dec_clock x1))z2 _ C1 Run2)as Data.
injection Data as W2 G2.
set(x2:=set_var(strlit "z")v2(set_locals(locals x1)z2))in*.
destruct(evaluate_invariants _ _ _ _ Run1)as(D1&_&B1&_).
destruct(evaluate_invariants _ _ _ _ Run2)as(Dom2&_&B2&_).
assert(W:forall a,w2n a+8<=w2n(YD bs) \/w2n(YD bs)+52<=w2n a ->memory x2 a=memory e a).
{ intros a Good;change(memory z2 a=memory e a);rewrite W2;exact(W1 a Good). }
assert(R2:P x2).
{ exact(YDR e x2 bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L Early KeyGap After(eq_trans G2 G1) (eq_trans Dom2 D1) (eq_trans B2 B1)W Rows). }
assert(Pair2:beacon_pair_step bs pl rows n bo arr tx log builder msg fence first e x2).
{ intros buf cell dir lower packet last ->IdxLo FloorLo owns Inv Pair.
refine(Yf23 e x2 bs pl rows n bo arr tx log buf cell dir msg fence first lower owns(YD bs)52 M Pair R ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia) (or_intror Early)_(eq_trans G2 G1) (eq_trans Dom2 D1) (eq_trans B2 B1)W).
exists(YD bs),64;split;[left;left;unfold Ybz;right;right;right;left;left;left;split;reflexivity|lia]. }
assert(K2:Ya x2(strlit "k")(YD bs)).
{ unfold Ya,x2,x1;lk;now rewrite Ekey. }
assert(Adr:w2n(tx+n2w 64)%w=w2n tx+64)by(rewrite Yo by(pose proof(w2n_lt fence);lia);reflexivity).
assert(F2:forall tab,Yj x2 tx 64=Word tab ->w2n log+YP<=w2n tab).
{ intros tab S;apply Floor;unfold Yj in*;rewrite W in S by(right;lia);exact S. }
set(Post:=fun u:state 64 F=>P u/\beacon_pair_step bs pl rows n bo arr tx log builder msg fence first e u/\(forall b len a,YS bs pl rows n bo arr tx log builder fence first b len ->YA b len a ->~(w2n log<=w2n a<w2n log+YP) -> (w2n a+8<=w2n(YD bs) \/w2n(YD bs)+52<=w2n a) ->memory u a=memory e a)).
assert(Move:forall x y,Yl y=Yl x ->Post x ->Post y).
{ intros x y Eq(R0&PairX&Cells);split;[exact(YcW x y bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L Before After Eq R0)|].
split.
- intros buf cell dir lower packet last E IdxLo FloorLo owns Inv Pair.
exact(YezQ x y bs pl rows n bo arr tx log buf cell dir msg fence first lower owns Eq(PairX buf cell dir lower packet last E IdxLo FloorLo Pair)).
- intros b len a Rg Cell Away Gap;rewrite(f_equal(@memory 64 _)Eq:memory y=memory x);exact(Cells b len a Rg Cell Away Gap). }
lazymatch goal with|- P ?st/\ _=>change(Post st)end.
eapply(Move t2);[reflexivity|].
destruct(YfgF _ _ _ _ _ _ _ L2 Post2)as[(Ly&Ey)|[(Ln&En)|(u&Bad)]].
- destruct(Yfvw start x2 t2(strlit "jdel") []ret bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L M0 ltac:(exact(reached_trans _ _ _ _ _ _ At(Yaa _ _ _ _(lrs _ _ _ _ _ _ Ly(l_seql _ _ _))))) (or_intror eq_refl)Before Low After K2 F2 R2 Ey)as(Done&Cells).
split;[exact Done|split;[|intros b len a Rg Cell Away Gap;exact(eq_trans(Cells b len a Rg Cell Away)(W a Gap))]].
intros buf cell dir lower packet last E IdxLo FloorLo owns Inv Pair.
pose proof(Pair2 buf cell dir lower packet last E IdxLo FloorLo Pair)as I2;subst builder.
exact(Yfvx start x2 t2(strlit "jdel") []ret bs pl rows n bo arr tx floor log kbuf address buf msg fence first lo L cell dir lower packet last M0 ltac:(exact(reached_trans _ _ _ _ _ _ At(Yaa _ _ _ _(lrs _ _ _ _ _ _ Ly(l_seql _ _ _))))) (or_intror eq_refl)Before After IdxLo FloorLo K2 R2 I2 Ey).
- pose proof(Yda _ _ _ _ C Ln)as C2.
destruct(Yxj _ _ _ _ _ _ _ _ _ _ Ln En)as(b4&ls4&rt4&v4&z4&t4& (vs4&A4&D4&_) &Run4&L4&Post4& ->).
rewrite C2 in D4.
destruct(Yd8 _ _ _ _ _ _ _ _ Yex D4)as(size& -> &N4& ->).
cbn[extra.OPT_MMAP eval]in A4;injection A4 as<-.
destruct(YdU(set_locals ls4(dec_clock x2))z4(n2w 32)v4 C2 N4 Run4)as(p0&Pp&Room&Lim& -> &Mem&G4).
change(FLOOKUP(globals z2)(strlit "heap_ptr")=Some(ValWord p0))in Pp;rewrite G2 in Pp.
change(FLOOKUP(globals z1)(strlit "heap_ptr")=Some(ValWord p0))in Pp;rewrite G1 in Pp.
change(Yn e p0)in Pp;unfold Yn in Hp,Pp;rewrite Hp in Pp;injection Pp as<-.
specialize(Room Hi);change(w2n(n2w 32:word 64))with 32 in Room.
set(x4:=set_var(strlit "v")(ValWord h)(set_locals(locals x2)z4))in*.
destruct(YaE(panLang.Store(Var Local(strlit "v")) (Var Local(strlit "value")))_ x4 t4 ret eq_refl Post4)as(x5&E5&Rest).
pose proof(lrs _ _ _ _ _ _ L4(l_seqr _ _ _ _ E5))as L5.
destruct(YeSp _ _ _ _ E5)as(Names&G5&_&Writes).
assert(Keep:forall a,w2n a+8<=w2n h ->memory x5 a=memory x2 a).
{ intros a Earlier.
rewrite Writes;[change(memory z4 a=memory x2 a);rewrite Mem;reflexivity|].
assert(V:FLOOKUP(locals x4)(strlit "value")=Some(panSem.RStruct[Val w1;Val w2;Val w3;Val w4]))by(unfold x4,x2,x1;lk;exact Lv).
intros dst v D E;cbn[eval]in D,E;rewrite V in E;unfold x4 in D;rewrite YoO in D.
injection D as<-;injection E as<-;apply YeKY;[exact Earlier|].
change(w2n h+8*4<dimword 64);pose proof(w2n_lt(Yac h(n2w 32)));lia. }
set(stop:=Yac h(n2w 32))in*.
assert(G:globals x5=globals x2|+ (strlit "heap_ptr",ValWord stop))by exact(eq_trans G5 G4).
assert(RestG:forall k,k<>strlit "heap_ptr" ->FLOOKUP(globals x5)k=FLOOKUP(globals x2)k).
{ intros k Ne;rewrite G,FLOOKUP_UPDATE;destruct(decide _);congruence. }
destruct(evaluate_invariants _ _ _ _ Run4)as(D4' &_&B4&_).
destruct(evaluate_invariants _ _ _ _ E5)as(D5&_&B5&_).
assert(R5:P x5).
{ refine(Yxr x2 x5 h stop bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L R2 _ _ Before After).
- constructor.
+unfold Yn;change(FLOOKUP(globals z2)(strlit "heap_ptr")=Some(ValWord h));rewrite G2;change(FLOOKUP(globals z1)(strlit "heap_ptr")=Some(ValWord h));rewrite G1;exact Hp.
+unfold Yn;rewrite G,FLOOKUP_UPDATE;destruct(decide _);congruence.
+unfold stop,Yac;apply aligned_align.
+lia.
+apply RestG;discriminate.
+apply RestG;discriminate.
+exact(eq_trans D5 D4').
+exact(eq_trans B5 B4).
+exact Keep.
- intros k In;apply RestG;destruct In as[<-|[<-|[<-|[]]]];discriminate. }
eapply(Move t4);[reflexivity|].
assert(F5:forall tab,Yj x5 tx 64=Word tab ->w2n log+YP<=w2n tab).
{ intros tab S;apply F2;unfold Yj in*;rewrite Keep in S by lia;exact S. }
assert(K5:Ya x5(strlit "k")(YD bs))by(unfold Ya;rewrite Names;unfold x4;lk;exact K2).
destruct(Yfvw start x5 t4(strlit "jset") [Var Local(strlit "v")]ret bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L M0 ltac:(exact(reached_trans _ _ _ _ _ _ At(Yaa _ _ _ _(lrs _ _ _ _ _ _ L5(l_seql _ _ _))))) (or_introl eq_refl)Before Low After K5 F5 R5 Rest)as(Done&Cells).
+split;[exact Done|split].
{ intros buf cell dir lower packet last E IdxLo FloorLo owns Inv Pair.
pose proof(Pair2 buf cell dir lower packet last E IdxLo FloorLo Pair)as I2;subst builder.
assert(P2:Yn x2 h).
{ unfold Yn;change(FLOOKUP(globals z2)(strlit "heap_ptr")=Some(ValWord h));rewrite G2;change(FLOOKUP(globals z1)(strlit "heap_ptr")=Some(ValWord h));rewrite G1;exact Hp. }
assert(P5:Yn x5 stop)by(unfold Yn;rewrite G,FLOOKUP_UPDATE;destruct(decide _);congruence).
assert(M2:mapped x2)by exact(path_mapped _ _ _ _ M(Yaa _ _ _ _ L2)).
assert(I5:Inv x5).
{ refine(YfvW x2 x5 bs pl rows n bo arr tx log buf cell dir msg fence first lower owns h stop M2 I2 P2 P5 _ ltac:(lia)Before After IdxLo FloorLo _ _ _ _ _(eq_trans D5 D4') (eq_trans B5 B4) (fun a B _=>Keep a B)).
- unfold stop,Yac;apply aligned_align.
- left;left;left;unfold Ybz;right;right;right;left;right;split;reflexivity.
- apply RestG;discriminate.
- apply RestG;discriminate.
- apply RestG;discriminate.
- intros[];apply RestG;discriminate. }
exact(Yfvx start x5 t4(strlit "jset") [Var Local(strlit "v")]ret bs pl rows n bo arr tx floor log kbuf address buf msg fence first lo L cell dir lower packet last M0 ltac:(exact(reached_trans _ _ _ _ _ _ At(Yaa _ _ _ _(lrs _ _ _ _ _ _ L5(l_seql _ _ _))))) (or_introl eq_refl)Before After IdxLo FloorLo K5 R5 I5 Rest). }
intros b len a Rg Cell Away Gap.
rewrite(Cells b len a Rg Cell Away),<-(W a Gap);apply Keep.
pose proof(Bnd b len Rg);unfold YA in Cell;lia.
- rewrite evaluate_eqn in Bad;cbn[evaluate_body]in Bad;rewrite fix_clock_evaluate in Bad.
destruct(evaluate _)as[[o|]z]in Bad;[discriminate|rewrite evaluate_eqn in Bad;discriminate].
Qed.
End QbNj.
Module QbNk.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QaP Qao Qer QaI FrameIterationWork QJ Qab.
Open Scope N_scope.
Import Parameters.
Import Qbs QQ ProtectedGlobal Qae.
Import Qaj Qdu Qbm Qbj Qaq Qac.
Import QfU SiteTracker.
Section effect_proof.
Context {F:Type}(root:prog 64)(start:state 64 F)(P:state 64 F->Prop).
Variable transfer:forall x y,mapped x ->Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y.
Variable allow:funname->bool.
Hypothesis calls:forall site f args,allow f=true ->YN site f args ->YhQ root start P site f args.
Hypothesis mapped_start:mapped start.
Theorem Y2W:Ye9 Yp5 allow root=true ->forall r t,P start ->evaluate(root,start)=(r,t) ->YaZ r ->P t.
Proof using Type*.
intro Check;set(Lift:=fun x:state 64 F=>exists u,P u/\mapped u/\memaddrs u=memaddrs start/\be u=be start/\Yx x=Yx u).
assert(Same:forall x y:state 64 F,Yx y=Yx x ->Lift x ->Lift y).
{ intros x y E(u&Pu&Mu&Du&Bu&Eq);exists u;split;[exact Pu|split;[exact Mu|split;[exact Du|split;[exact Bu|exact(eq_trans E Eq)]]]]. }
assert(Get:forall x:state 64 F,memaddrs x=memaddrs start ->be x=be start ->Lift x ->P x).
{ intros x D B(u&Pu&Mu&Du&Bu&Eq);eapply transfer;[exact Mu|exact Eq|exact(eq_trans D(eq_sym Du))|exact(eq_trans B(eq_sym Bu))|exact Pu]. }
assert(Run:forall q x r t,reached root start q x ->evaluate(q,x)=(r,t) ->memaddrs t=memaddrs start/\be t=be start).
{ intros q x r t At E;pose proof(path_mapped root start q x mapped_start At)as M;pose proof(YI q x t r E M)as Mt;split;[rewrite(proj2 Mt),(proj2 mapped_start);reflexivity|].
rewrite(proj1(proj2(proj2(evaluate_invariants _ _ _ _ E))));exact(reached_byte_order _ _ _ _ At). }
assert(Calls:forall site f args,allow f=true ->YN site f args ->YhQ root start Lift site f args).
{ intros site f args Write Here x b ls rt r t At L Enter E Flow.
pose proof(Yaa _ _ _ _ At)as Reach.
pose proof(path_mapped _ _ _ _ mapped_start Reach)as Mx.
assert(Px:P x)by(apply Get;[rewrite(proj2 Mx),(proj2 mapped_start);reflexivity|exact(reached_byte_order _ _ _ _ Reach)|exact L]).
pose proof(calls site f args Write Here x b ls rt r t At Px Enter E Flow)as Pt.
exists t;split;[exact Pt|]. pose proof(YI _ _ _ _ E(Mx:mapped(set_locals ls(dec_clock x))))as Mt.
split;[exact Mt|].
split;[rewrite(proj2 Mt),(proj2 mapped_start);reflexivity|split;[rewrite(proj1(proj2(proj2(evaluate_invariants _ _ _ _ E))));exact(reached_byte_order _ _ _ _ Reach)|reflexivity]]. }
intros r t Init E Flow.
destruct(Run root start r t(reached_root _ _)E)as(D&B);apply(Get t D B).
eapply(ProofBatch0063.QfU.Ydg3 root start Lift Same(proj1 mapped_start)allow Calls root Check start r t).
- constructor.
- exists start;repeat split;try reflexivity;try exact Init;apply mapped_start.
- exact E.
- exact Flow.
Qed.
End effect_proof.
Import QbNS QbNj Qb8R QbW QbC QaE QrL Qab.
Lemma Yfvz {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first:mapped s ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->memaddrs t=memaddrs s ->be t=be s -> (forall k,List.In k Yi7 ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->FLOOKUP(globals t)(Yaf true)=FLOOKUP(globals s)(Yaf true) -> (forall a,w2n a+8<=scratchStart ->memory t a=memory s a) ->beacon_pair_step bs pl rows n bo arr tx log builder msg fence first s t.
Proof.
intros M Before After Dom Byte Keys Index Words buf cell dir floor packet stop ->IdxLo FloorLo owns G Pair.
pose proof(proj1 Pair)as(hp&_&_&_&H&A&Max&_).
refine(YfvW s t bs pl rows n bo arr tx log buf cell dir msg fence first floor owns hp hp M Pair H _ A(conj(N.le_refl _)Max)Before After IdxLo FloorLo _ _ _ _ _ Dom Byte _).
- unfold Yn;rewrite Keys by(cbn;tauto);exact H.
- left;left;left;unfold Ybz;right;right;right;left;right;split;reflexivity.
- apply Keys;cbn;tauto.
- apply Keys;cbn;tauto.
- apply Keys;cbn;tauto.
- intros[];[exact Index|apply Keys;cbn;tauto].
- intros a Bound _;apply Words;exact(N.le_trans _ _ _ Bound Max).
Qed.
Lemma Yfw0 {F}(x y z:state 64 F)bs pl rows n bo arr tx log builder msg fence first:let P:=beacon_pair_step bs pl rows n bo arr tx log builder msg fence first(F:=F)in P x y ->P y z ->P x z.
Proof.
intros P A B buf cell dir floor packet stop E I L owns G Pair.
exact(B buf cell dir floor packet stop E I L(A buf cell dir floor packet stop E I L Pair)).
Qed.
Lemma Yfw1 {F}(x y:state 64 F)bs pl rows n bo arr tx log builder msg fence first:Yl y=Yl x ->beacon_pair_step bs pl rows n bo arr tx log builder msg fence first x y.
Proof.
intros Frame buf cell dir floor packet stop E I L owns G Pair.
exact(YezQ x y bs pl rows n bo arr tx log buf cell dir msg fence first floor owns Frame Pair).
Qed.
End QbNk.
Module QbNl.
Import Base.
Import words.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import QQk Qanp Qnv QT QsB QCy QdL Qkz Qaq Qab QN SiteTracker.
Open Scope N_scope.
Import string.
Import Ast.
Local Opaque evaluate Yi guestAst.
Definition YG0 f:=List.existsb(fun n=>bool_decide(f=n)) (List.map strlit["stack_pop";"u256_to_be32";"is_warm_storage_key";"charge_gas";"warm_storage_key"]).
Definition Yfw2:=Yvo(strlit "v").
Definition Yfw3:=Eval vm_compute in match first_mark_before_call Yfw2(strlit "get_storage") (Yh guestFn_op_sload)with Some p=>p|None=>Skip end.
Local Example before_storage_checked:contextual_prefix_check(fun _=>false)Yfw2 YG0(Yh guestFn_op_sload)=true.
Proof. vm_compute;reflexivity. Qed.
  Theorem Yfw4 {F}(h x:state 64 F)(P:state 64 F->Prop)site args:code h=Yi ->P(Yl h) ->YlG(Yh guestFn_op_sload)h P YG0 ->lreach(Yh guestFn_op_sload)h site x ->YN site(strlit "get_storage")args ->P(Yl x) /\site=Yfw3.
Proof.
intros C Init Calls At Here.
destruct(YuB Yfw2(strlit "get_storage") (Yh guestFn_op_sload)Yfw3 h x site args eq_refl At Here)as(mid&Prefix&Rest).
pose proof(YdrF _ h P(fun _=>false)Yfw2 YG0 _ _ _ _ C ltac:(intros p Bad;discriminate)Calls Prefix before_storage_checked(lr0 _ _)Init)as Ready.
unfold Yfw3 in Rest.
apply Yf9 in Rest;destruct Rest as[[-> ->]|(b&ls&rt&v&u&_&_&_&_&Later)].
- split;[exact Ready|reflexivity].
- exfalso;refine(YkS _ _ _ _ _ _ _ Later Here);vm_compute;reflexivity.
Qed.
End QbNl.
Module QbNm.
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
Import QaC Qb9R Qb9G QJU QvH QSq Qvk QaE Qey Qbb QbC QaL QN Qar Qau Qae QcI.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Theorem Yfw5 {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first kbuf a(buf:word 64):Yam s bs pl rows n bo arr tx log builder msg fence first ->88<=w2n buf ->w2n buf+32<=w2n bs ->w2n bs+80<=w2n log ->w2n log<=w2n tx ->YeZg s bs pl rows n bo arr tx log builder msg fence first kbuf a ->w2n a+8<=w2n buf \/w2n buf+32<=w2n a.
Proof.
intros(hp&old&fresh&warm&Layout)Low BsBuf Log Tx Fp.
change(YgV s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm)in Layout.
pose proof Layout as(H&_&_&_&TxEnd&Fence&_&_&_&_&_&_&_&Group&_).
assert(Buf:YS bs pl rows n bo arr tx log builder fence first(n2w 88) (w2n bs+80-88)).
{ left;left;unfold Ybz;right;right;right;right;right;split;reflexivity. }
destruct Fp as[B|[T|[M|[J|(r&b&len&Row&Seg&Cell)]]]];unfold YA in*;try lia.
assert(Away:YU(n2w 88) (w2n bs+80-88)b len);[|unfold YU in Away;change(w2n(n2w 88:word 64))with 88 in Away;lia].
destruct Row as[(h&os&fs&ws&L&Lay&Ext&I)|[(h&off&Ptr&O&Field&Trunc)|(h&outer&peers&Dir&InRow)]].
- destruct(Ext h os fs ws Lay)as(G&_);exact(proj2(proj1 G r I)_ _ b len Buf Seg).
- unfold Yn in Ptr,H;rewrite H in Ptr;injection Ptr as<-.
pose proof(Y5S s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm off r Layout O Field Trunc)as I.
exact(proj2(proj1 Group r I)_ _ b len Buf Seg).
- destruct Dir as(_&_&_&_&_&_&_&_& (Outer&Bound&Rows&_) &_).
assert(Head:w2n log<=w2n(Yq r) /\YaR s h r).
{ destruct InRow as[->|I];[split;[lia|exact Outer]|destruct(Rows r I)as(R&_&B&_);split;[lia|exact R]]. }
destruct Head as(B& ((_&_&_&_&_&_&_&_&pos&z&ls&free&Lay&_) &_)).
destruct Lay as((K&Nend&Oend) &Key&KeyEnd&_).
unfold YU;change(w2n(n2w 88:word 64))with 88;left;destruct Seg as[(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]];lia.
Qed.
Theorem Y7o {F}(s t:state 64 F)bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L(buf:word 64):88<=w2n buf ->w2n buf+32<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->globals t=globals s ->memaddrs t=memaddrs s ->be t=be s ->YdS s t(w2n buf)32 ->YbK s bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L ->YbK t bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L.
Proof.
intros Low High Before After G D B W Rows.
pose proof Rows as(_& (_&_&_&_&_&RM&_&Ext&_) &_).
pose proof RM as(hp&old&fresh&warm&Lay).
pose proof Lay as(H&A&Max&_&_&_&_&_&_&_&_&Tx&_&Group&_).
assert(Keep:forall a,YeZg s bs pl rows n bo arr tx log builder msg fence first kbuf a ->memory t a=memory s a).
{ intros a I;pose proof(Yfw5 s bs pl rows n bo arr tx log builder msg fence first kbuf a buf RM Low High Before ltac:(lia)I)as Away.
exact(W a Away). }
assert(Pt:Yn t hp)by(unfold Yn;now rewrite G).
destruct(YeZi s t bs pl rows n bo arr tx log kbuf builder msg fence first hp hp H Pt A(conj(N.le_refl _)Max)D B Keep L ltac:(now rewrite G)ltac:(now rewrite G)RM Ext)as((top&old' &fresh' &warm' &New) &Et).
pose proof(Yde t hp top Pt(proj1 New))as E;subst top.
refine(Yf25 s t bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo hp hp old fresh warm old' fresh' warm' L Rows Lay New(N.le_refl _)After D B _ _ _ Et _ _).
- intros;now rewrite G.
- intros a C;apply Keep;right;now left.
- intros a C;apply Keep;right;right;right;now left.
- intros off r I Slot Tr b len a Seg C.
pose proof(Yf2u s tx hp hp off r old fresh warm _ Tx Group I Slot Tr)as InR.
apply Keep;right;right;right;right;exists r,b,len;split;[|auto].
left;exists hp,old,fresh,warm,L;exact(conj Lay(conj Ext(in_or_app _ _ _(or_intror InR)))).
- intros r I b len a Seg C;apply Keep;right;right;right;right;exists r,b,len;split;[|auto].
left;exists hp,old,fresh,warm,L;exact(conj Lay(conj Ext(in_or_app _ _ _(or_introl I)))).
Qed.
End QbNm.
Module QbNn.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaC QhH Qbk QZ Qaa QaK Qey Qa9 Qt5 Qcv QaL QN Qar Qau Qay Qae QbA Qfj QcI Qad.
Open Scope N_scope.
Local Opaque evaluate Yi.
Lemma Yfw6 {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first addr(kb:word 64):Yam s bs pl rows n bo arr tx log builder msg fence first ->88<=w2n kb ->w2n kb+128<=w2n bs ->Yal bs tx ->globals t=globals s ->memaddrs t=memaddrs s ->be t=be s -> (forall a,w2n a+8<=w2n Yy -> (w2n a+8<=w2n kb \/w2n kb+32<=w2n a) -> (w2n a+8<=w2n(YD bs) \/w2n(YD bs)+52<=w2n a) ->memory t a=memory s a) ->Yfm s bs addr ->Yfm t bs addr.
Proof.
intros(h&old&fresh&warm&Layout)K88 Fit(Lo&End)Gl Dom Byte W.
pose proof Layout as(H&Al&Lim&BsLo&TxLo&Fence&Msg&Hi&BG&TG&Block&Tx&Warm&Gr&ND&Bounds).
assert(Keep:forall hp q,Yn s hp ->Yao s bs 72(Yq q) ->YaR s hp q ->Yn t hp/\Yao t bs 72(Yq q) /\YaR t hp q).
{ intros hp q Ptr Slot Row.
assert(Mem:List.In YaJ(block_rows++[YaJ]))by(apply in_or_app;right;left;reflexivity).
destruct(Ybo s bs _ old YaJ Block Mem)as(p&actual&z&Eo& ((_&Cell) &_)).
assert(Ia:List.In actual((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;left;rewrite Eo;apply in_elt).
destruct(proj1 Gr actual Ia)as(Ready&Away).
assert(q=actual)by(apply(Ya8 s hp h q actual(proj1 Row)Ready);pose proof(proj2 Slot);change(Yj s bs 72=Word(Yq actual))in Cell;congruence).
subst q;split;[unfold Yn;now rewrite Gl|split].
- split;[rewrite Dom;exact(proj1 Slot)|unfold Yj;rewrite W;[exact(proj2 Slot)| | |]].
all:rewrite Yo by(pose proof(w2n_lt tx);lia);lia.
- apply(YeM s t hp actual Row Dom Byte).
intros b len a Seg Point.
pose proof(YtT s bs pl rows n bo arr tx log builder msg fence first h old fresh warm Layout a(or_intror(or_intror(or_intror(ex_intro _ actual(ex_intro _ b(ex_intro _ len(conj Ia(conj Seg Point)))))))))as Below.
assert(Early:YS bs pl rows n bo arr tx log builder fence first(n2w 88)(w2n bs+80-88))by(left;left;right;right;right;right;right;split;reflexivity).
pose proof(Away _ _ _ _ Early Seg)as Before.
specialize(Away _ _ b len(or_introl(active_key_region bs pl rows n bo arr tx log builder))Seg).
unfold YA,YU in*;change(w2n(n2w 88:word 64))with 88 in Before;apply W;lia. }
intros[((hp&q&P&S&Tr&Size) &Low&High)|(hp&q&P&S&Tr&Size&Pos)];destruct(Keep hp q P S Tr)as(Pt&St&Tt).
- left;split;[exists hp,q;auto|auto].
- right;exists hp,q;auto 7.
Qed.
End QbNn.
Module QbNo.
Import QZy.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import panLang.
Import Qjn QbNQ QbNm Qb9F QPE QbNP Qzw QbNn QbNi Qat QZ Qvk Qaa QaE QQ QwS Qa9 Qno Qbb Qt5 QN Qay QdS Qad.
Open Scope N_scope.
Import extra.
Local Opaque evaluate Yi guestAst.
Section Getter.
Context {F:Type}(head:state 64 F)(bs pl rows n bo arr tx log buf cell dir msg fence first:word 64)(floor:N)(packet stop:word 64).
Let G:=Yby head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop.
Lemma Yfw7(s t:state 64 F)(kb:word 64):mapped s ->G s ->w2n pl+64<=w2n bs ->FLOOKUP(globals head)Yeo=Some(ValWord kb) ->88<=w2n kb ->w2n kb+32<=w2n pl ->w2n bs+80<=w2n log ->w2n log<=w2n tx ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->globals t=globals s ->memaddrs t=memaddrs s ->be t=be s ->YdS s t(w2n kb)32 ->G t.
Proof.
intros M Before PL KH Lo Hi BeforeLog L O BA Low Glo D B W.
pose proof Before as(Pair& (Warm&Fields) &Early).
pose proof(YkG bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop head s Before)as RM.
pose proof RM as(hp&os&fs&ws&H&A&Max&BT&TF&FM&MF&FH&_).
split.
- refine(Yf23 s t bs pl rows n bo arr tx log buf cell dir msg fence first floor _ kb 32 M Pair RM Low ltac:(lia)L ltac:(lia)ltac:(left;lia)_ Glo D B W).
exists(n2w 88),(w2n bs+80-88);split;[left;left;right;right;right;right;right;split;reflexivity|change(w2n(n2w 88:word 64))with 88;lia].
- pose proof(w2n_lt hp);pose proof(w2n_lt arr);split.
+split.
*apply(YrU s t msg ltac:(lia));[intros a[Start Limit];apply W;lia|exact Warm].
*apply(Yh7 s t tx Fields);intros spec I;pose proof(YC9 spec I).
unfold Yj;apply W;rewrite Yo by lia;lia.
+intros a E;rewrite<-(Early a E);apply W.
destruct E as[[<-|[<-|[<-|[<-|[]]]]]|[_[_[_[[_ Key]_]]]]];try rewrite Yo by lia;try lia.
specialize(Key kb KH);lia.
Qed.
  Lemma Yfw8(x y:state 64 F)prior kbuf address lo items(kb:word 64):let builder:=BuilderKeyBuffer buf in let R:=fun s=>YbK s bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items in mapped x ->G x ->R x ->FLOOKUP(globals head)Yeo=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n pl ->Yal bs tx ->w2n pl+64<=w2n bs ->w2n(YD bs)+64<=w2n log ->w2n log+YP<=w2n tx ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->globals y=globals x ->memaddrs y=memaddrs x ->be y=be x -> ((forall a,w2n a+8<=w2n Yy ->memory y a=memory x a) \/YdS x y(w2n kb)32 \/YdS x y(w2n(YD bs))52) ->G y/\R y/\ (forall addr,Yfm x bs addr ->Yfm y bs addr) /\ forall ws cache,YbQ x ws cache kb bs pl rows n bo arr tx log builder msg fence first ->YbQ y ws cache kb bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros builder R M Gx Rx KH K88 Kpl Order PL Gap After O BA Low Gl D B Foot.
pose proof(proj1 Order)as BL.
assert(Before:w2n bs+80<=w2n log)by lia.
assert(W:forall a,w2n a+8<=w2n Yy ->(w2n a+8<=w2n kb \/w2n kb+32<=w2n a) -> (w2n a+8<=w2n(YD bs) \/w2n(YD bs)+52<=w2n a) ->memory y a=memory x a).
{ intros a A K S;destruct Foot as[H|[H|H]];[exact(H a A)|exact(H a K)|exact(H a S)]. }
assert(Base:G y/\R y).
{ destruct Foot as[H|[H|H]];split.
- exact(YO6 head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x y M(conj Gl(conj D(conj B H)))Gx).
- exact(Yzk x y bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After(conj Gl(conj D(conj B H)))Rx).
- exact(Yfw7 x y kb M Gx PL KH K88 ltac:(lia)Before ltac:(lia)O BA Low Gl D B H).
- exact(Y7o x y bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items kb K88 ltac:(lia)Before After Gl D B H Rx).
- exact(YZD head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x y M Gx PL BL Gap ltac:(lia)O BA Low Gl D B H).
- exact(YDR x y bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items BL Gap After Gl D B H Rx). }
split;[exact(proj1 Base)|split;[exact(proj2 Base)|split]].
- intros addr;exact(Yfw6 x y bs pl rows n bo arr tx log builder msg fence first addr kb(YkG bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop head x Gx)K88 ltac:(lia)Order Gl D B W).
- intros ws cache C;exact(YfYX x y ws cache kb bs pl rows n bo arr tx log builder msg fence first C K88 ltac:(lia)Order Gl D B W).
Qed.
End Getter.
End QbNo.
Module QbNp.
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
Import QaC Qb9G Qb8h Qbk QYd Qads Qde QZ QT QU QvH QtC QQ Qcv Qadt QrW QOT Qb8e Qbi QaL QaQ QN Qar Qau QqV QaT QxZ Qae Qa7 QbA Qa0 QcI.
Open Scope N_scope.
Local Abbreviation setter:= (Yh guestFn_htab_set).
Local Opaque evaluate Yi guestAst.
  Definition warm_binding {F}(s:state 64 F)msg r:Prop:=Yj s msg 152=Word(Yq r) \/Yj s msg 160=Word(Yq r).
Lemma Yfw9 {F}(s:state 64 F)msg r:warm_binding s msg r ->exists spec,List.In spec message_access_rows/\Yj s msg(record_offset spec)=Word(Yq r).
Proof.
intros[A|K].
- exists(Build_record_table 152 20 24 4);split;[now left|exact A].
- exists(Build_record_table 160 52 56 4);split;[right;now left|exact K].
Qed.
  Import Qon QJe.
Definition YfwA r hp key:=YK8(Yq r)(array_order(table_arrays_at r))(Yc9(table_arrays_at r))key hp(Yav r) \/YpJ(Yq r)hp(array_keys(table_arrays_at r))(array_nodes(table_arrays_at r)) (array_order(table_arrays_at r))(Yc9(table_arrays_at r))(table_stride r)key(Yav r).
Theorem YfwB {F}(s t:state 64 F)bs tx msg fence first r hp key value ret(owns:word 64->N->Prop):owns bs 80 ->owns tx 72 ->owns fence(w2n first-w2n fence) ->mapped s ->YZ s bs tx msg fence first owns ->warm_binding s msg r ->YaR s hp r ->Yn s hp ->YfwA r hp key ->Ya s(strlit "t")(Yq r) ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(setter,s)=(Some(panSem.Return ret),t) ->YZ t bs tx msg fence first owns/\ (forall b len a,owns b len ->YA b len a ->memory t a=memory s a) /\ Yf24 s t tx hp/\exists top,Yn t top/\w2n hp<=w2n top.
Proof.
intros BsOwn TxOwn FenceOwn M(h0&old&fresh&warm&Ptr&A&Max&BL&TL&MF&Fst&Limit&Bs&Ts&Block&Tx&Warm&Gr&ND&Bounds)Slot Row H Q ArgD Key Val Run.
pose proof(Yde s hp h0 H Ptr)as E;subst h0.
destruct(Yfw9 s msg r Slot)as(spec&Member&AtSlot).
destruct(Ybo s msg _ _ spec Warm Member)as(pre&target&post&WarmEq& ((_&Dptr) &_)).
rewrite AtSlot in Dptr;injection Dptr as Di.
set(front:=(old++fresh)++pre).
assert(Eq:(old++fresh)++warm=front++target::post)by(unfold front;rewrite WarmEq;repeat rewrite<-app_assoc;reflexivity).
assert(Iw:List.In target warm)by(rewrite WarmEq;apply in_elt).
assert(It:List.In target((old++fresh)++warm))by(apply in_or_app;now right).
assert(target=r)by exact(Ya8 s hp hp target r(proj1(proj1 Gr target It))(proj1 Row)(eq_sym Di)).
subst target.
pose proof(Yk7 s t hp r key value ret(proj1 Row)H Max M ArgD Key Val Run)as Keep.
assert(Mutable:Yf24 s t tx hp).
{ intros off q I SlotQ Tr b len a Seg Cell.
destruct(YYl off I)as(specQ&InSpec&Mut&E);subst off.
destruct(Ybo s tx tx_rows fresh specQ Tx InSpec)as(preR&row&postR&Parts& (Sq&_)).
assert(Iq:List.In row(old++fresh))by(apply in_or_app;right;rewrite Parts;apply in_elt).
assert(Im:List.In row((old++fresh)++warm))by(apply in_or_app;now left).
assert(row=q)by(apply(Ya8 s hp hp row q(proj1(proj1 Gr row Im))(proj1 Tr));pose proof(proj2 Sq);congruence).
subst row.
assert(Ne:Yq r<>Yq q)by(intro Bad;exact(Yf0A(old++fresh)warm q r ND Iq Iw(eq_sym Bad))).
pose proof(proj2 Gr r q It Im Ne)as Peer.
destruct(proj1 Tr)as(Base&_&Str&Rep).
destruct(YcF s hp _ _ _ _ Rep Base Str b len Seg)as(Low&Size&End).
exact(Keep b len a Low Size End(proj1(YfH _ _)Peer b len Seg)Cell). }
rewrite Eq in Gr,ND.
destruct(YpM s t hp ret M H A Max Run)as(_&top&P&Al&Span).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
assert(Next:exists arrays,Ydc t top owns(front++YdN r arrays::post) /\ forall b len a,owns b len ->YA b len a ->memory t a=memory s a).
{ assert(Cases:YaR t hp r \/exists nodes order stop,Yn t stop/\aligned 3 stop/\YaR t stop(relocated_row r hp nodes order)).
{ destruct Q as[Regular|Resident].
- exact(YdEO s t hp r key(Word value)ret Row H A Max Regular M ArgD Key Val Run).
- exact(YeIE s t hp r key value ret Row H A Max Resident M ArgD Key Val Run). }
destruct Cases as[Same|(ns&ord&stop&Ps&_&Grown)].
- exists(table_arrays_at r);replace(YdN r(table_arrays_at r))with r by(destruct r;reflexivity).
pose proof(YrJ _ _ _ _ Same(proj1 Span))as New.
exact(YdE0 s t hp top owns front r post Gr ND(proj1 Span)Bounds Dom Byte(fun b n a Bound=>Keep b n a(proj1 Bound)(proj1(proj2 Bound))(proj2(proj2 Bound))) (proj2(proj2(proj2(proj1 New))))).
- pose proof(Yde t top stop P Ps)as E;subst stop.
exists(table_arrays_at(relocated_row r hp ns ord)).
exact(YdE2 s t hp top owns front r post ns ord Gr ND(proj1 Span)Bounds Dom Byte(fun b n a Bound=>Keep b n a(proj1 Bound)(proj1(proj2 Bound))(proj2(proj2 Bound))) (proj1 Grown)). }
destruct Next as(arrays&Group&W).
split;[|split;[exact W|split;[exact Mutable|exists top;exact(conj P(proj1 Span))]]].
pose proof(YDf s t ret M Run)as Gl.
exists top,old,fresh,(pre++YdN r arrays::post).
split;[exact P|split;[exact Al|split;[lia|split;[exact BL|split;[exact TL|split;[exact MF|split;[exact Fst|split;[lia|]]]]]]]].
split;[rewrite Gl by(cbn;tauto);exact Bs|split;[rewrite Gl by(cbn;tauto);exact Ts|]].
split.
- apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x C;apply(W bs 80 x);[exact BsOwn|exact C]]|exact Block].
intros row I;apply in_app_or in I as[I|[<-|[]]];[exact(Yi9 _ _ block_rows_checked _ I)|reflexivity].
- split.
+apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x C;apply(W tx 72 x);[exact TxOwn|exact C]]|exact Tx].
intros row I;unfold tx_rows in I;cbn[List.In]in I;repeat destruct I as[<-|I];try contradiction;reflexivity|| (vm_compute;discriminate).
+split.
*apply(YV8 t msg _ pre r post arrays);rewrite<-WarmEq.
apply(transfer_table_bindings s t msg _ _ 176 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x[L U];apply(W fence(w2n first-w2n fence)x);[exact FenceOwn|unfold YA;lia]]|exact Warm].
intros row[<-|[<-|[]]];vm_compute;discriminate.
*replace((old++fresh)++(pre++YdN r arrays::post))with(front++YdN r arrays::post)by(unfold front;repeat rewrite<-app_assoc;reflexivity).
split;[exact Group|split;[rewrite map_app in ND|-*;exact ND|intros b len O;specialize(Bounds b len O);lia]].
Qed.
Theorem YfwC {F}(s t:state 64 F)bs tx msg fence first r hp key value ret(owns:word 64->N->Prop):owns bs 80 ->owns tx 72 ->owns fence(w2n first-w2n fence) ->mapped s ->YZ s bs tx msg fence first owns ->warm_binding s msg r ->YaR s hp r ->Yn s hp ->YK8(Yq r)(array_order(table_arrays_at r))(Yc9(table_arrays_at r))key hp(Yav r) ->Ya s(strlit "t")(Yq r) ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(setter,s)=(Some(panSem.Return ret),t) ->YZ t bs tx msg fence first owns/\ (forall b len a,owns b len ->YA b len a ->memory t a=memory s a) /\ Yf24 s t tx hp/\exists top,Yn t top/\w2n hp<=w2n top.
Proof.
intros B T F0 M Tables Slot Row H Q ArgD Key Val Run.
exact(YfwB s t bs tx msg fence first r hp key value ret owns B T F0 M Tables Slot Row H(or_introl Q)ArgD Key Val Run).
Qed.
End QbNp.
Module QbNq.
Import Qb8X.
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
Import QaC QbM Qb9F Qzw QbNp Qbk QbW Qat Qde QZ QT Qa2 QU QbS QvH Qaa QQ Qno QAt Qbh QbC Qcv QrW Qb8e Qbi QaL QN Qar Qau QzN QxZ Qae Qa7 QdS QbA Qa0 QcI Qcy QIg.
Open Scope N_scope.
Local Opaque Yi evaluate.
Theorem YfwD {F}(head s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first r hp key value ret:let G:=Yby head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in mapped s ->G s ->w2n bs+80<=w2n log ->w2n log<=floor ->w2n log<=w2n arr+128 ->w2n log<=w2n tx ->warm_binding s msg r ->YaR s hp r ->Yn s hp ->YK8(Yq r)(array_order(table_arrays_at r))(Yc9(table_arrays_at r))key hp(Yav r) ->Ya s(strlit "t")(Yq r) ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->G t.
Proof.
intros G M(Pair& (Warm0&Fields) &Old)BL DirLo IxLo TxLo Slot Tr Hs Q T K V Run.
set(owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop)in*.
assert(Cover:forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len)by(intros;now left).
assert(BsO:owns bs 80)by(apply Cover;left;left;left;auto).
assert(TxO:owns tx 72)by(apply Cover;left;right;auto).
assert(FenceO:owns fence(w2n first-w2n fence))by(apply Cover;right;auto).
destruct(YfwC s t bs tx msg fence first r hp key value ret owns BsO TxO FenceO M(proj1 Pair)Slot Tr Hs Q T K V Run)as(Post&Words&_&top&Hst&Grow).
pose proof Pair as((h0&old&fresh&warm&Ptr&A&Lim&BsTx&TxEnd&FM&MF&FH&Bs&Ts&L1&L2&L3&GrL&ND&Bounds) &Cat&P&h&st&H&Nx&Rst&Upper).
assert(h0=hp)by exact(Yde s hp h0 Hs Ptr);subst h0.
pose proof(w2n_lt hp)as Hdim.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Be&_).
assert(Names:forall flag,FLOOKUP(globals t)(Yaf flag)=FLOOKUP(globals s)(Yaf flag)).
{ intros flag;exact(YbP(Yaf flag)_(YbL _ 10)(Yh guestFn_htab_set)ltac:(destruct flag;vm_compute;reflexivity)s t _(proj1 M)Run). }
pose proof(YbP(strlit "bal_accounts")_(YbL _ 10)(Yh guestFn_htab_set)ltac:(vm_compute;reflexivity)s t _(proj1 M)Run)as Ac.
pose proof(Yk7 s t hp r key value ret(proj1 Tr)Hs Lim M T K V Run)as Keep.
assert(Ir:List.In r warm).
{ destruct(Yfw9 s msg r Slot)as(spec&Member&AtSlot).
destruct(Ybo s msg _ _ spec L3 Member)as(pre&item&post&Eq& ((_&Dptr) &_)).
rewrite AtSlot in Dptr;injection Dptr as Di.
assert(I:List.In item warm)by(rewrite Eq;apply in_elt).
assert(item=r)by exact(Ya8 s hp hp item r(proj1(proj1 GrL item(in_or_app _ _ _(or_intror I))))(proj1 Tr)(eq_sym Di)).
congruence. }
assert(Early:forall a,w2n log<=w2n a ->w2n a+8<=w2n fence ->memory t a=memory s a).
{ pose proof(YB4 s msg warm L3(proj1 Warm0)(proj2 Warm0)r Ir)as Low.
pose proof(Bounds bs 80 BsO).
intros a L U;apply(Keep bs(w2n fence-w2n bs)a);try lia;[|unfold YA;lia].
apply(proj1(YfH(fun b len=>b=bs/\len=w2n fence-w2n bs)r));[|split;reflexivity].
intros b len c k0[-> ->]Seg;pose proof(YnM s hp r c k0(proj1 Tr)Seg);unfold YU;lia. }
assert(Ready:forall q,List.In q(old++fresh) ->Ybj s hp q)by(intros q I;exact(proj1(proj1 GrL q(in_or_app _ _ _(or_introl I))))).
assert(Bt:List.Forall2(YaU t bs)(block_rows++[YaJ])old).
{ apply(transfer_table_bindings s t bs _ _ 80 ltac:(lia));[|exact(conj Dom(fun a=>Words bs 80 a BsO))|exact L1].
intros row I;apply in_app_or in I as[I|[<-|[]]];[exact(Yi9 _ _ block_rows_checked _ I)|reflexivity]. }
assert(Tt:List.Forall2(YaU t tx)tx_rows fresh).
{ apply(transfer_table_bindings s t tx _ _ 72 ltac:(lia));[|exact(conj Dom(fun a=>Words tx 72 a TxO))|exact L2].
intros row I;unfold tx_rows in I;cbn[List.In]in I;repeat destruct I as[<-|I];try contradiction;reflexivity|| (vm_compute;discriminate). }
assert(Peers:forall q,List.In q(old++fresh) ->forall b len a,YV q b len ->YA b len a ->memory t a=memory s a).
{ intros q I b len a Seg C.
pose proof(Yf0A _ _ q r ND I Ir)as Ne.
pose proof(proj2 GrL r q(in_or_app _ _ _(or_intror Ir))(in_or_app _ _ _(or_introl I)) (not_eq_sym Ne))as Peer.
destruct(Ready q I)as(Base&_&Str&Rep).
destruct(YcF s hp _ _ _ _ Rep Base Str b len Seg)as(Low&Size&End).
exact(Keep b len a Low Size End(proj1(YfH _ _)Peer b len Seg)C). }
split.
2:{ split.
+split.
*apply(YrU s t msg ltac:(lia));[|exact Warm0].
intros x CellX;apply(Words fence(w2n first-w2n fence));[apply Cover;right;auto|unfold YA in*;lia].
*apply(Yh7 s t tx Fields).
intros q J;pose proof(YezK q J);unfold Yj;apply(Words tx 72);[apply Cover;left;right;auto|].
unfold YA;rewrite Yo by lia;lia.
+intros x E.
assert(C:forall b len,Ybz bs pl rows n log bo arr(BuilderKeyBuffer buf)tx b len ->owns b len)by(intros b len Reg;apply Cover;left;left;exact Reg).
pose proof(Bounds pl 64(C pl 64 ltac:(right;left;auto)))as Ppl.
pose proof(Bounds bo 72(C bo 72 ltac:(right;right;right;left;left;right;left;auto)))as Bo.
destruct(Yezp head bs pl rows n log bo arr(BuilderKeyBuffer buf)tx x ltac:(lia)ltac:(lia)E)as(b&len&Rg&Within).
exact(eq_trans(Words b len x(C b len Rg)Within)(Old x E)).
}
split;[exact Post|split].
- exact(Yf20 s t bs pl rows n bo arr tx log buf cell dir floor(w2n fence)hp top old fresh M Cat Hs Hst Grow ltac:(lia)BsTx Ac(Names false)Dom Be DirLo IxLo TxLo Bt Early TxEnd L1 L2 Ready Peers).
- assert(h=hp)by(unfold Yn in H,Hs;rewrite Hs in H;now injection H);subst h.
pose proof(proj1(P hp old fresh st Hs L1 L2 Ready Nx Rst))as Start.
assert(RstV:YaC t top st).
{ destruct Rst as(L&W&Wide&Live).
split;[exact L|split;[exact W|split;[exact Wide|]]].
apply(Yf3 s t hp top _ _ _(table_lanes st)_ Live Grow W eq_refl Dom Be).
intros b len a Seg C;destruct(Ydn s hp st b len(conj L(conj W(conj Wide Live)))Seg);specialize(Upper b len Seg);unfold YA in C;apply Early;lia. }
split;[|exists top,st;rewrite Names;exact(conj Hst(conj Nx(conj RstV Upper)))].
intros hp' old' fresh' ix H' B' T' R' G' I'.
assert(ix=st)by(apply(Ya8 t hp' top ix st(YaQ t hp' ix I')(YaQ t top st RstV));rewrite Names,Nx in G';now injection G').
subst ix.
assert(Rv:forall q,List.In q(old++fresh) ->Ybj t top q).
{ intros q I;exact(proj1(proj1(Yls s t hp top owns(old++fresh) (YBZ s hp owns _ _(fun x J=>in_or_app _ _ _(or_introl J))GrL)Grow Dom Be(fun x b len a J=>Peers x J b len a))q I)). }
assert(old'=old)by(apply(Ytw t hp' top bs _ old' old B' Bt);intros q I;[apply R'|apply Rv];apply in_or_app;now left).
assert(fresh'=fresh)by(apply(Ytw t hp' top tx _ fresh' fresh T' Tt);intros q I;[apply R'|apply Rv];apply in_or_app;now right).
subst old' fresh';exact(P hp old fresh st Hs L1 L2 Ready Nx Rst).
Qed.
End QbNq.
Module QbNr.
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
Import QaC Qb9C Qb9G QbNp QT Qa2 QU Quw QvH Qvk QaE Qm4 QQ QhF Qb8e QN Qar Qau QxZ Qae Qa7 QcI.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Lemma YfwE {F}(s t:state 64 F)r:panSem.code s=Yi ->evaluate(Yh guestFn_htab_set,s)=(r,t) ->forall key,List.In key[journal_key;strlit "journal";strlit "journal_cap"] ->FLOOKUP(globals t)key=FLOOKUP(globals s)key.
Proof.
intros C Run key K.
exact(YbP _ _(@YnB F key) (Yh guestFn_htab_set)ltac:(destruct K as[<-|[<-|[<-|[]]]];vm_compute;reflexivity)s t r C Run).
Qed.
Lemma YfwF {F}(s t:state 64 F)bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L r hp key value ret:mapped s ->w2n log+YP<=w2n tx ->YbK s bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L ->warm_binding s msg r ->YaR s hp r ->Yn s hp ->YfwA r hp key ->Ya s(strlit "t")(Yq r) ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->YbK t bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L.
Proof.
intros M After Rows Slot Tr H Q T K V Run.
pose proof Rows as(_& (_&_&_&_&_&RM&_&Ext&_) &_).
pose proof(Yf1m s bs pl rows n bo arr tx log builder msg fence first L RM Ext)as Tables.
set(O:=YHd(YS bs pl rows n bo arr tx log builder fence first)L).
assert(BsR:O bs 80)by(left;left;left;left;split;reflexivity).
assert(TxR:O tx 72)by(left;left;right;split;reflexivity).
assert(MsgR:O fence(w2n first-w2n fence))by(left;right;split;reflexivity).
destruct(YfwB s t bs tx msg fence first r hp key value ret O BsR TxR MsgR M Tables Slot Tr H Q T K V Run)as(Own&Keep&Mutable&stop&Ptr&Grow).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&B&_).
assert(Inner:forall q b len a,List.In q L ->YV q b len ->YA b len a ->memory t a=memory s a).
{ intros q b len a I Seg Cell;apply(Keep b len a);[right;exists q;auto|exact Cell]. }
pose proof(Yf1n s t bs pl rows n bo arr tx log builder msg fence first L hp stop RM Ext H Ptr Grow Dom B Inner Own)as Et.
destruct RM as(h&old&fresh&warm&Lay).
pose proof(Yde s hp h H(proj1 Lay))as E;subst h.
destruct Own as(top&old' &fresh' &warm' &Pt&Al&Hi&BT&TF&FM&MF&Fh&Bs&Ts&Bl&Tl&Wl&Gr&ND&Bounds).
pose proof(Yde t stop top Ptr Pt)as E;subst top.
pose proof Lay as(_&_&_&_&_&_&_&_&Bs0&Ts0&_).
refine(Yf25 s t bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo hp stop old fresh warm old' fresh' warm' L Rows Lay _ Grow After Dom B _ _ _ Et Mutable _).
- refine(conj Pt(conj Al(conj Hi(conj BT(conj TF(conj FM(conj MF(conj Fh(conj Bs(conj Ts(conj Bl(conj Tl(conj Wl(conj _(conj ND _))))))))))))))).
+exact(Yf06 t stop _ O _(fun b len Own=>or_introl Own)Gr).
+intros b len Own;exact(Bounds b len(or_introl Own)).
- intros name I;destruct I as[<-|[<-|[<-|[<-|[<-|[]]]]]];try congruence;apply(YfwE s t _(proj1 M)Run);cbn;auto.
- intros a Cell;exact(Keep tx 72 a TxR Cell).
- intros a Cell;apply(Keep log YP a);[left;left;left;right;right;right;left;right;split;reflexivity|exact Cell].
- intros q I b len a;exact(Inner q b len a I).
Qed.
Lemma YfwG {F}(s t:state 64 F)bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L r hp key value ret:mapped s ->w2n log+YP<=w2n tx ->YbK s bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L ->warm_binding s msg r ->YaR s hp r ->Yn s hp ->YK8(Yq r)(array_order(table_arrays_at r))(Yc9(table_arrays_at r))key hp(Yav r) ->Ya s(strlit "t")(Yq r) ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->YbK t bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L.
Proof.
intros M After Rows Slot Tr H Q T K V Run.
exact(YfwF s t bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L r hp key value ret M After Rows Slot Tr H(or_introl Q)T K V Run).
Qed.
End QbNr.
Module QbNs.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qbk QZ QT QU QRR QaK Qey QQ Qt5 Qcv Qb8e QaL QN Qau QbA Qaj9 QcI.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Lemma YfwH {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first addr hp old fresh warm r key value ret:YgV s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ->List.In r warm ->Yfm s bs addr ->mapped s ->Ya s(strlit "t")(Yq r) ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->Yfm t bs addr.
Proof.
intros Lay I Key M T K V Run.
pose proof Lay as(H&_&_&_&_&_&_&_&_&_&Block&_&_&Gr&ND&_).
assert(RM:Yam s bs pl rows n bo arr tx log builder msg fence first)by(exists hp,old,fresh,warm;exact Lay).
assert(Ir:List.In r((old++fresh)++warm))by(apply in_or_app;now right).
destruct(proj1 Gr r Ir)as(R&Apart).
assert(Peer:forall q,YaR s hp q ->Yao s bs 72(Yq q) ->Yau(YV q)r).
{ intros q Row Slot.
assert(Mem:List.In YaJ(block_rows++[YaJ]))by(apply in_or_app;right;now left).
destruct(Ybo s bs _ old YaJ Block Mem)as(p&actual&z&Eo& ((_&Cell) &_)).
assert(Io:List.In actual(old++fresh))by(apply in_or_app;left;rewrite Eo;apply in_elt).
assert(Ia:List.In actual((old++fresh)++warm))by(apply in_or_app;now left).
assert(q=actual)by(apply(Ya8 s hp hp q actual(proj1 Row)(proj1(proj1 Gr actual Ia)));pose proof(proj2 Slot);change(Yj s bs 72=Word(Yq actual))in Cell;congruence).
subst q;apply(proj2 Gr r actual Ir Ia);intro Eq;exact(Yf0A _ _ _ _ ND Io I(eq_sym Eq)). }
destruct Key as[(Idx&Lo&Hi)|Heap].
- left;split;[|auto].
exact(Yda6 s t bs pl rows n bo arr tx log builder msg fence first hp r key value ret RM Idx H R Apart Peer M T K V Run).
- right;exact(Yda9 s t bs pl rows n bo arr tx log builder msg fence first addr hp r key value ret RM Heap H R Apart Peer M T K V Run).
Qed.
End QbNs.
Module QbNt.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qez QhH Qbk QZ QU Qaa QRR QaK QQ Qa9 Qbb Qt5 QgS Qab Qcv QaL QN Qar Qau Qay QaT Qae QbA Q3u Qa0 Qfj QcI.
Open Scope N_scope.
Local Opaque evaluate Yi.
  Lemma YfwI {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first addr:Yam s bs pl rows n bo arr tx log builder msg fence first ->Yal bs tx ->globals t=globals s ->memaddrs t=memaddrs s ->be t=be s ->YdS s t(w2n(YD bs))52 ->Yfm s bs addr ->Yfm t bs addr.
Proof.
intros(h&old&fresh&warm&H&Al&Lim&BsLo&TxLo&Fence&Msg&Hi&BG&TG&Block&Tx&Warm&Gr&ND&Bounds) (Lo&End)Gl Dom Byte W.
assert(Keep:forall hp q,Yn s hp ->Yao s bs 72(Yq q) ->YaR s hp q ->Yn t hp/\Yao t bs 72(Yq q) /\YaR t hp q).
{ intros hp q Ptr Slot Row.
assert(Mem:List.In YaJ(block_rows++[YaJ]))by(apply in_or_app;right;left;reflexivity).
destruct(Ybo s bs _ old YaJ Block Mem)as(p&actual&z&Eo& ((_&Cell) &_)).
assert(Ia:List.In actual((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;left;rewrite Eo;apply in_elt).
destruct(proj1 Gr actual Ia)as(Ready&Away).
assert(q=actual)by(apply(Ya8 s hp h q actual(proj1 Row)Ready);pose proof(proj2 Slot);change(Yj s bs 72=Word(Yq actual))in Cell;congruence).
subst q;split;[unfold Yn;now rewrite Gl|split].
- split;[rewrite Dom;exact(proj1 Slot)|unfold Yj;rewrite W;[exact(proj2 Slot)|]].
left;rewrite Yo by(pose proof(w2n_lt tx);lia);lia.
- apply(YeM s t hp actual Row Dom Byte).
intros b len a Seg[L U].
specialize(Away _ _ b len(or_introl(active_key_region bs pl rows n bo arr tx log builder))Seg).
unfold YU in Away;apply W;lia. }
intros[((hp&q&P&S&Tr&Size) &Low&High)|(hp&q&P&S&Tr&Size&Pos)];destruct(Keep hp q P S Tr)as(Pt&St&Tt).
- left;split;[exists hp,q;auto|auto].
- right;exists hp,q;auto 7.
Qed.
Lemma YfwJ {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first addr key:Yam s bs pl rows n bo arr tx log builder msg fence first ->Yfm s bs addr ->mapped s ->Ya s(strlit "k")key ->evaluate(Yd5 24 "k",s)=(None,t) ->Yfm t bs addr.
Proof.
intros G C M Key Run.
set(row:=Build_record_table 24 52 56 32).
assert(Member:List.In row tx_rows)by(unfold row,tx_rows;cbn[List.In];tauto).
destruct C as[(Linked&Lo&Hi)|C].
- left;split;[|auto].
exact(Y8T s t bs pl rows n bo arr tx log builder msg fence first row "k" key G Linked Member M Key Run).
- right.
pose proof G as(hp&old&fresh&warm&H&Al&Lim&BsLo&TxLo&Fence&Msg&Hi&BG&TG&Block&Tx&Warm&Group&ND&Bounds).
destruct(Ybo s tx tx_rows fresh row Tx Member)as(pre&item&post&_& (Slot&_)).
destruct(YlX s t(record_offset row) "k" tx(Yq item)key(proj1 M)TG Slot Key Run)as(en&fin&rv&T&K&V&Entry&Body&Exit).
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact M).
assert(SlotE:Yj en tx(record_offset row)=Word(Yq item))by(change(Yj(Yl en)tx(record_offset row)=Word(Yq item));rewrite Entry;exact(proj2 Slot)).
apply(YEO fin t _ _ Exit).
exact(YdaA en fin bs pl rows n bo arr tx log builder msg fence first addr row _ key(n2w 1)rv(Ycr s en _ _ _ _ _ _ _ _ _ _ _ _ Entry G)(YEO s en _ _ Entry C)Member SlotE Me T K V Body).
Qed.
End QbNt.
Module QbNu.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import panLang.
Import Qez QaC Qbf QaD Qmq QcC QFe QZY Qjn QZ QT QU Qbc Qd8 Qbj QQv QtX Qey QQ QcW Qa9 Qha Qbb Qax Qac QbJ Qab Qaj Q9J Q6h QN Qar Qau Qay QaT Qae Qak Qa0 QcI Qad.
Open Scope N_scope.
Import extra.
Local Opaque evaluate Yi guestAst.
Lemma YfwK {F}(s t:state 64 F)ws row kb bs pl rows n bo arr tx log builder msg fence first:Yx t=Yx s ->memaddrs t=memaddrs s ->be t=be s ->YbQ s ws row kb bs pl rows n bo arr tx log builder msg fence first ->YbQ t ws row kb bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros Eq D B;refine(YyK ws row kb bs pl rows n bo arr tx log builder msg fence first s t _ _ D B _).
- intros k _;now rewrite(f_equal snd Eq:globals t=globals s).
- now rewrite(f_equal snd Eq:globals t=globals s).
- intros q _;now rewrite(f_equal fst Eq:memory t=memory s).
Qed.
Lemma Y4W {F}(x y:state 64 F)ws item kb bs pl rows n bo arr tx log builder msg fence first:YbQ x ws item kb bs pl rows n bo arr tx log builder msg fence first ->Yal bs tx ->globals y=globals x ->memaddrs y=memaddrs x ->be y=be x ->YdS x y(w2n(YD bs))52 ->YbQ y ws item kb bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros((h&H&A&Cap&Low&Ready) &Clear&Gap&hp&old&fresh&warm&Layout&Sep) (Lo&Hi)G D B W.
split.
- exists h;split;[unfold Yn;rewrite G;exact H|].
split;[exact A|split;[exact Cap|split;[exact Low|]]].
refine(YiR x y h h ws item Ready(N.le_refl _)ltac:(now rewrite G)D B _).
intros b len a R C;specialize(Clear b len R);unfold YA,YU in*;apply W;lia.
- split;[exact Clear|split;[exact Gap|]].
exists hp,old,fresh,warm;split;[|exact Sep].
pose proof Layout as(P&Al&Lim&_&TF&FM&_&_&_&_&_&_&_&Gr&_).
assert(Py:Yn y hp)by(unfold Yn;rewrite G;exact P).
refine(YrP x y bs pl rows n bo arr tx log builder msg fence first hp hp old fresh warm Layout Py Al(conj(N.le_refl _)Lim)ltac:(now rewrite G)ltac:(now rewrite G)D B _).
intros a[C|[C|[C|(r&b&len&I&S&C)]]];apply W;unfold YA in C;try lia.
assert(Key:YS bs pl rows n bo arr tx log builder fence first(YD bs)64)by(left;left;right;right;right;left;left;left;split;reflexivity).
pose proof(proj2(proj1 Gr r I)_ _ _ _ Key S)as Away;unfold YU in Away;lia.
Qed.
Lemma YfwL {F}(s t:state 64 F)ws row kb bs pl rows n bo arr tx log builder msg fence first buf:YbQ s ws row kb bs pl rows n bo arr tx log builder msg fence first ->Yf5 s tx buf ->mapped s ->Ya s(strlit "k")buf ->evaluate(Yd5 40 "k",s)=(None,t) ->YbQ t ws row kb bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros Prefix(hp&item&Ptr&Slot&Row&Size&Older)M K Run.
pose proof Prefix as(_&_&_&h&old&fresh&warm& (H&Al&Limit&_&_&_&_&_&_&TG&_) &_).
unfold Yn in H;rewrite Ptr in H;injection H as<-.
assert(Member:List.In(Build_record_table 40 52 56 8)tx_rows)by(unfold tx_rows;cbn[List.In];tauto).
destruct(YlX s t 40 "k" tx(Yq item)buf(proj1 M)TG Slot K Run)as(en&fin&ret&T&Key&V&Entry&Body&Exit).
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact M).
assert(Pe:Yn en hp)by(change(Yn(Yl en)hp);rewrite Entry;exact Ptr).
assert(Field:Yj en tx 40=Word(Yq item))by(change(Yj(Yl en)tx 40=Word(Yq item));rewrite Entry;exact(proj2 Slot)).
refine(YcT fin t ws row kb bs pl rows n bo arr tx log builder msg fence first Exit _).
refine(Yfuo en fin ws row kb bs pl rows n bo arr tx log builder msg fence first transaction_fields(Build_record_table 40 52 56 8)item hp buf(n2w 1)ret(YcT s en ws row kb bs pl rows n bo arr tx log builder msg fence first Entry Prefix)Member Field(YiF s en hp item Entry Row)Pe Al Limit _ Me T Key V Body).
left;left;rewrite Size;lia.
Qed.
Theorem YfwM {F}(s t:state 64 F)ws row kb bs pl rows n bo arr tx log builder msg fence first ret:let buf:=YD bs in YbQ s ws row kb bs pl rows n bo arr tx log builder msg fence first ->Yf5 s tx buf ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->mapped s ->FLOOKUP(globals s)(strlit "sk_buf")=Some(ValWord buf) ->evaluate(Yh guestFn_get_code,s)=(Some(panSem.Return ret),t) ->YbQ t ws row kb bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros buf Prefix Cache Lo Floor M Buf Run.
pose proof Prefix as(_&_&_&hp&_&_&_& (Ptr&Al&Lim&BsFit&TxFit&Fence&Msg&First&_) &_).
destruct(YPE _(Yb2 8)_ _ _(proj1 get_code_read_prefix)s t ret(proj1 M)Run)as[Data|(en&last&At&Body&Before&Final)].
- pose proof(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
exact(YfwK s t ws row kb bs pl rows n bo arr tx log builder msg fence first Data D B Prefix).
- pose proof(path_mapped _ _ _ _ M At)as Me.
assert(Ge:globals en=globals s)by exact(f_equal snd Before).
assert(De:memaddrs en=memaddrs s)by(rewrite(proj2 Me);exact(eq_sym(proj2 M))).
assert(Be:be en=be s)by exact(reached_byte_order _ _ _ _ At).
pose proof(YfwK s en ws row kb bs pl rows n bo arr tx log builder msg fence first Before De Be Prefix)as Pre.
assert(Ce:Yf5 en tx buf)by(apply(Yw0 s en _ _ Cache Ge);[exact De|exact Be|exact(f_equal fst Before)]).
rewrite(proj1 code_insert_suffix)in Body.
destruct(Ybd _ _ _ _ _ _ _ _ Body)as(vs&b&ls&rt&val&z&last' &A&L&Make&Tail&Close).
destruct(YfC val(Ypw _ _ _ _ _ _ _ _ _ _ _ _ _ Body A L Make))as[key ->].
assert(Fn:FLOOKUP Yi(strlit "sk_make")=Some([(strlit "addr",One);(strlit "key",One)],(Yh guestFn_sk_make,One)))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Me)Fn L)as ->.
lazymatch type of Make with evaluate(_,?st)=_=>set(entry:=st)in*end.
assert(Sk:FLOOKUP(globals entry)(strlit "sk_buf")=Some(ValWord buf))by(change(FLOOKUP(globals en)(strlit "sk_buf")=Some(ValWord buf));rewrite Ge;exact Buf).
pose proof(YQV entry z buf(ValWord key)(proj1 Me)Sk ltac:(pose proof(w2n_lt Yy);lia)Make)as Id;assert(EqualKey:key=buf)by(now injection Id).
destruct(YjL entry z buf(ValWord key)(proj1 Me)Sk ltac:(pose proof(w2n_lt Yy);lia)Make)as(Gz&Around).
pose proof(Y4W entry z ws row kb bs pl rows n bo arr tx log builder msg fence first(YcT en entry ws row kb bs pl rows n bo arr tx log builder msg fence first eq_refl Pre) (conj Lo Floor)Gz(proj1(evaluate_invariants _ _ _ _ Make))(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Make))))Around)as Ck.
assert(Centry:Yf5 entry tx buf)by(exact(Yw0 en entry _ _ Ce eq_refl eq_refl eq_refl eq_refl)).
pose proof(YdZZ entry z tx buf Centry Floor ltac:(pose proof(w2n_lt hp);lia)Gz(proj1(evaluate_invariants _ _ _ _ Make))(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Make))))Around)as Cz.
lazymatch type of Tail with evaluate(_,?bound)=_=>set(u:=bound)in*end.
destruct(YaE(Yd5 40 "k")_ _ _ _ eq_refl Tail)as(mid&Write&Last).
assert(Mu:mapped u)by exact(YI _ _ _ _ Make Me).
assert(Key:Ya u(strlit "k")buf)by(rewrite<-EqualKey;unfold u;apply YaT).
pose proof(YI _ _ _ _ Write Mu)as Mm;pose proof(YI _ _ _ _ Run M)as Mt.
pose proof(YdA _(Yb2 8)YIR(proj2 code_insert_suffix)_ _ _(proj1 Mm)Last)as LastData.
assert(All:Yx t=Yx mid)by(rewrite Final,Close;exact LastData).
assert(Cu:Yf5 u tx buf)by(exact(Yw0 z u _ _ Cz eq_refl eq_refl eq_refl eq_refl)).
pose proof(YfwL u mid ws row kb bs pl rows n bo arr tx log builder msg fence first buf(YcT z u ws row kb bs pl rows n bo arr tx log builder msg fence first eq_refl Ck)Cu Mu Key Write)as Imid.
assert(D:memaddrs t=memaddrs mid)by(rewrite(proj2 Mt);exact(eq_sym(proj2 Mm))).
assert(B:be t=be mid).
{ rewrite(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Run)))),(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Write)))).
change(be s=be z);rewrite(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Make))));exact(eq_sym(reached_byte_order _ _ _ _ At)). }
exact(YfwK mid t ws row kb bs pl rows n bo arr tx log builder msg fence first All D B Imid).
Qed.
End QbNu.
Module QbNv.
Import QCA.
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
Import QbNQ QbNP Qzw Qt4 QFt QbNi QbNq QbNr Qat QDO Qi5 Qb1 QZ QT QEa Qxm Qd8 FirstDirectRows Qww QEI Qvk Qao QaE QIv QQ Qa9 Qha Qax QaB Qab Qbv QaL QN Qau Qay Qbx QHD QaT QxZ Qa7 Qaz.
Import QbNs QbNt Qb9l Qt5 Qjn Qmq QFe QbNu QrW Qar QaC QbC.
Open Scope N_scope.
Import ListNotations.
Local Opaque Yi guestAst evaluate.
  Lemma YfwN {F}(head c t:state 64 F)bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop ev fl a b prior kbuf address lo items v:let builder:=BuilderKeyBuffer buf in let G:=Yby head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in let R:=fun x=>YbK x bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items in mapped c ->YH ev ->FLOOKUP(globals c)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals c)sk_key=Some(ValWord(YD bs)) ->Yfp c fl ev a b ->Ybi c ev msg ->Yal bs tx ->w2n pl+64<=w2n bs ->w2n(YD bs)+64<=w2n log ->w2n log+YP<=w2n tx ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->G c ->R c ->evaluate(Yh guestFn_warm_storage_key,c)=(Some(panSem.Return v),t) -> (forall ptr,88<=w2n ptr ->w2n ptr+8<=w2n bs ->memory t ptr=memory c ptr) /\ G t/\R t/\ (forall addr,Yfm c bs addr ->Yfm t bs addr) /\ forall ws cache kb,YbQ c ws cache kb bs pl rows n bo arr tx log builder msg fence first ->YbQ t ws cache kb bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros builder G R M Fr Ev Sk Car Links Order PL Gap After O BA Low Gc Rc Run.
pose proof(proj1 M)as C.
pose proof Car as(_&_&_&Wb0&_).
pose proof(YkG bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop head c Gc)as Rx.
pose proof(proj1 Order)as BL.
assert(Before:w2n bs+80<=w2n log)by lia.
cbn[Yh guestFn_warm_storage_key body]in Run.
destruct(Ybd _ _ _ _ _ _ _ _ Run)as(vs1&b1&ls1&rt1&v1&z1&u1&_&L1&Run1&Tail& ->).
assert(Cc:code c=Yi)by exact C.
unfold lookup_code in L1;lazymatch type of L1 with context[code ?st]=>assert(Cst:code st=Yi)by exact C;rewrite Cst,YB3 in L1 end;destruct(_&&_)%bool in L1;[injection L1 as<- <- <-|discriminate L1].
set(c1:=set_locals(FEMPTY|++list.ZIP(map fst[(strlit "addr",One);(strlit "key",One)],vs1))(dec_clock c))in*.
assert(Sk1:FLOOKUP(globals c1)sk_key=Some(ValWord(YD bs)))by exact Sk.
assert(Fit:w2n(YD bs)+52<=dimword 64)by(destruct Order;pose proof(w2n_lt tx);lia).
pose proof(YFw c1 z1 _ v1 C Sk1 Fit Run1)as ->.
destruct(YjL c1 z1 _ _ C Sk1 Fit Run1)as(G1&U1).
destruct(evaluate_invariants _ _ _ _ Run1)as(D1&_&B1&_).
assert(C1:code z1=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Run1)C).
pose proof(Yhd c c1 _ _ _ _ _ _ _ _ _ _ _ _ Rx eq_refl eq_refl eq_refl eq_refl)as Rc1.
pose proof(YHs c1 z1 bs pl rows n bo arr tx log builder msg fence first _ C Sk1 Order Rc1 Run1)as Rz1.
destruct(YdBG c1 z1 bs pl rows n bo arr tx log builder msg fence first ev fl a b Rc1(YiU c c1 fl ev a b eq_refl Car)Links Fr Order D1 B1 U1)as(Car1&Lz1).
set(x1:=set_var(strlit "k")(ValWord(YD bs))(set_locals(locals c)z1))in Tail.
destruct(seq_call_ret _ _ _ _ _ _ Tail)as(m&Em&Er).
destruct(YbM _ _ x1 m None Em Logic.I)as(vs2&p2&ls2&rt2&v2&u2&A2&Lk2&Run2&_& ->).
assert(Cx1:code x1=Yi)by exact C1.
assert(Ev1:FLOOKUP(globals x1)(strlit "ev")=Some(ValWord ev))by(change(FLOOKUP(globals z1)(strlit "ev")=Some(ValWord ev));rewrite G1;exact Ev).
assert(Kl:FLOOKUP(locals x1)(strlit "k")=Some(ValWord(YD bs)))by(unfold x1;lk;reflexivity).
destruct(YeWW x1 ev(YD bs)vs2 p2 ls2 rt2 Cx1 Ev1 Kl A2 Lk2)as(tab& -> &Slot&T&K&V).
set(e:=set_locals ls2(dec_clock x1))in*.
pose proof Car1 as(_&Pb1&_).
assert(Tb:Yq b=tab)by(rewrite Pb1;unfold Y8;change(memory z1)with(memory x1);unfold Yj in Slot;rewrite Slot;reflexivity).
assert(Field:Yj e(owner_record warm_fields bs tx msg)(record_offset(Build_record_table 160 52 56 4))=Word(Yq b)).
{ unfold Yj in*;cbn[owner_record record_offset];rewrite Tb;exact(Y8O x1 _ _ tab Slot(proj2 Lz1)). }
assert(Re:Yam e bs pl rows n bo arr tx log builder msg fence first)by exact(Yhd z1 e _ _ _ _ _ _ _ _ _ _ _ _ Rz1 eq_refl eq_refl eq_refl eq_refl).
pose proof Re as(hp&old&fresh&warm&Layout).
pose proof Layout as(Hp&Al&Lim&_&_&_&_&_&_&_&_&_&Wm&Gr&_&Bounds).
destruct(YVR e hp fl ev msg old fresh warm a b _ Wm Gr(YiU z1 e fl ev a b eq_refl Car1)Lz1)as(Warm&_&Tb2).
assert(Me:mapped e)by(split;[exact Cx1|change(memaddrs z1=ordinaryDomain);rewrite D1;exact(proj2 M)]).
assert(Ge:G e).
{ apply(Yct head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop z1 e eq_refl).
exact(YZD head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop c1 z1 M(Yct head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop c c1 eq_refl Gc)PL BL Gap ltac:(lia)O BA Low G1 D1 B1 U1). }
assert(Rentry:R e).
{ apply(YcW z1 e bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After eq_refl).
exact(YDR c1 z1 bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items BL Gap After G1 D1 B1 U1(YcW c c1 bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After eq_refl Rc)). }
change(Yj e msg 160=Word(Yq b))in Field.
pose proof Ge as(_& (WarmOrder&_) &_).
pose proof(proj1(proj1 Ge))as(_&_&_&_&_&_&_&_&TF&FM&_).
assert(Q:YK8(Yq b)(array_order(table_arrays_at b))(Yc9(table_arrays_at b)) (YD bs)hp(Yav b)).
{ destruct WarmOrder as(A&B).
unfold Y8 in B;unfold Yj in Field;rewrite Field in B.
change(w2n(Y8(memory e)msg 152)+88<=w2n(Yq b))in B.
left;left;rewrite Wb0;lia. }
rewrite<-Tb in T.
assert(Final:Yl(YcU c u1(strlit "k"))=Yl u2).
{ change(Yl u1=Yl u2).
rewrite evaluate_eqn in Er;cbn[evaluate_body eval]in Er;destruct(_<=?_)in Er;injection Er as _<-;reflexivity. }
split.
{ intros ptr Lo Hi.
change(memory(Yl(YcU c u1(strlit "k")))ptr=memory c ptr);rewrite Final.
assert(Own:YS bs pl rows n bo arr tx log builder fence first(n2w 88)(w2n bs+80-88)).
{ left;left;unfold Ybz;do 5 right;auto. }
destruct(Bounds _ _ Own)as(Lb&Sz&Top).
assert(I:List.In b((old++fresh)++warm))by(apply in_or_app;right;rewrite Warm;right;now left).
destruct(proj1 Gr b I)as(Rd&Sep).
change(memory u2 ptr=memory c ptr).
rewrite(Yk7 e u2 hp b _ _ v2 Rd Hp Lim Me T K V Run2 _ _ ptr Lb Sz Top(proj1(YfH _ _)Sep _ _ Own)ltac:(unfold YA;change(w2n(n2w 88:word 64))with 88;lia)).
apply U1;left;lia. }
split.
- apply(Yct head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop u2 _ Final).
exact(YfwD head e u2 bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first b hp _ _ v2 Me Ge Before Low ltac:(lia)ltac:(lia) (or_intror Field)Tb2 Hp Q T K V Run2).
- split;[|split].
+apply(YcW u2 _ bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After Final).
exact(YfwG e u2 bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items b hp _ _ v2 Me After Rentry(or_intror Field)Tb2 Hp Q T K V Run2).
+intros addr Key.
pose proof(YfwI c1 z1 bs pl rows n bo arr tx log builder msg fence first addr Rc1 Order G1 D1 B1 U1(YiP c c1 bs addr eq_refl Key))as Kz.
apply(YiP u2 _ bs addr Final).
exact(YfwH e u2 bs pl rows n bo arr tx log builder msg fence first addr hp old fresh warm b _ _ v2 Layout ltac:(rewrite Warm;right;now left) (YiP z1 e bs addr eq_refl Kz)Me T K V Run2).
+intros ws cache kb Prefix.
pose proof(Y4W c1 z1 ws cache kb bs pl rows n bo arr tx log builder msg fence first(YcT c c1 ws cache kb bs pl rows n bo arr tx log builder msg fence first eq_refl Prefix)Order G1 D1 B1 U1)as Cz.
apply(YcT u2 _ ws cache kb bs pl rows n bo arr tx log builder msg fence first Final).
exact(Yfuo e u2 ws cache kb bs pl rows n bo arr tx log builder msg fence first warm_fields(Build_record_table 160 52 56 4)b hp _ _ v2(YcT z1 e ws cache kb bs pl rows n bo arr tx log builder msg fence first eq_refl Cz) (or_intror(or_introl eq_refl))Field Tb2 Hp Al Lim Q Me T K V Run2).
Qed.
End QbNv.
Module QbNw.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import panLang.
Import QFe Qjn QPE Qzw QbIP Qt4 QbNl QbNo QbIQ QFt QbIR QbNv Qat QT Qa2 Qxm Qww QDr Qvk Qaa Qao Qhq QaE QdL QdI QQ Qa9 Qbb Qt5 Qb9l Qac Qjo Qaq QJ Qab QN SiteTracker Qay Qbx Qad.
Open Scope N_scope.
Import extra.
Local Opaque evaluate Yi guestAst.
Import ListNotations.
Local Example warm_ev:call_global_check(strlit "ev")(preserves_key(strlit "ev")8)(Yh guestFn_warm_storage_key)=true.
Proof. vm_compute;reflexivity. Qed.
Theorem YfwO {F}(head h x y:state 64 F)bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items ev kb a b site f args body ls rt v:let builder:=BuilderKeyBuffer buf in let G:=Yby head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in let R:=fun s=>YbK s bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items in mapped h ->Ydg h bs pl rows n bo arr tx log builder msg fence first ev a b ->FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->YH ev ->FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->FLOOKUP(globals head)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n pl ->FLOOKUP(globals h)sk_key=Some(ValWord(YD bs)) ->Yal bs tx ->w2n pl+64<=w2n bs ->w2n(YD bs)+64<=w2n log ->w2n log+YP<=w2n tx ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->lreach(Yh guestFn_op_sload)h site x ->YN site f args ->YG0 f=true ->QJ.entry_call x f args body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),y) ->FLOOKUP(globals x)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals x)sk_key=Some(ValWord(YD bs)) ->G x ->R x ->FLOOKUP(globals y)(strlit "ev")=Some(ValWord ev) /\G y/\R y/\ (forall ptr,w2n pl<=w2n ptr ->w2n ptr+8<=w2n bs ->memory y ptr=memory x ptr) /\ (forall addr,Yfm x bs addr ->Yfm y bs addr) /\ forall ws cache,YbQ x ws cache kb bs pl rows n bo arr tx log builder msg fence first ->YbQ y ws cache kb bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros builder G R M Links Ev Fr Kb KeyHead K88 Kpl Sk Order PL Gap After O BA Low At Here Allow En Run Ex Sx Gx Rx.
assert(KB:w2n kb+128<=w2n bs)by lia.
pose proof(proj1 Order)as BL.
assert(Before:w2n bs+80<=w2n log)by lia.
pose proof(path_mapped _ _ _ _ M(Yaa _ _ _ _ At))as Mx.
pose proof(proj1 Mx)as C.
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
set(c:=set_locals ls(dec_clock x))in*.
unfold YG0 in Allow;apply existsb_exists in Allow as(q&I&E);apply bool_decide_spec in E;subst q.
destruct(classic(f=strlit "warm_storage_key"))as[->|Other].
{ pose proof(Qhq.lookup_body _ _ _ _ _ _ _ _ _ C En YwR)as ->.
pose proof(YVn h bs pl rows n bo arr tx log builder msg fence first ev kb a b Links K88 KB)as Cold.
destruct(YfgA h bs pl rows n bo arr tx log builder msg fence first ev kb M(proj1 Links)Ev Fr(proj2(proj2 Links))Kb K88 KB Sk Order Cold x site _ args At Here(or_introl eq_refl))as((_&_&_&L) &_&Ready).
destruct(Ready eq_refl)as(fl&a' &b' &Car&_).
destruct(YfwN head c y bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop ev fl a' b' prior kbuf address lo items v Mx Fr Ex Sx(YiU x c fl ev a' b' eq_refl Car)L Order PL Gap After O BA Low(Yct head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x c eq_refl Gx) (YcW x c bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After eq_refl Rx)Run)as(Warm&Gy&Ry&Key&Cache).
split.
- exact(eq_trans(YbP(strlit "ev")_(YbL _ 8)_ warm_ev c y _ C Run)Ex).
- split;[exact Gy|split;[exact Ry|split;[intros ptr Lp Up;exact(Warm ptr ltac:(lia)Up)|split]]].
+intros addr K;exact(Key addr(YiP x c bs addr eq_refl K)).
+intros ws cache K;exact(Cache ws cache kb(YcT x c ws cache kb bs pl rows n bo arr tx log builder msg fence first eq_refl K)). }
assert(Foot:globals y=globals x/\ ((forall u,w2n u+8<=w2n Yy ->memory y u=memory x u) \/YdS x y(w2n kb)32 \/YdS x y(w2n(YD bs))52)).
{ cbn[List.map List.In]in I.
destruct I as[<-|[<-|[<-|[<-|[<-|[]]]]]];[ | | | |contradiction].
- destruct(YWm x ev(strlit "stack_pop")args 1 _ ls rt _ y eq_refl Mx Fr Ex En Run Logic.I)as(A&_&_&W).
split;[exact A|left;exact W].
- pose proof(proj1 Links)as(hp&_&_&_&_&_&Lim&BT&TF&FM&MF&FH&_).
assert(Fit:w2n kb+32<=scratchStart)by(change(w2n Yy)with scratchStart in Lim;lia).
destruct(Yxa guestFn_op_sload h x y site args body ls rt _ kb(or_introl eq_refl)(proj1 M)Kb Fit At Here En Run Logic.I)as(A&W).
split;[exact A|right;now left].
- pose proof(Qhq.lookup_body _ _ _ _ _ _ _ _ _ C En YJQ)as ->.
destruct(YLz c y v(YD bs)C Sx ltac:(pose proof(w2n_lt log);lia)Run)as(A&_&_&_&W&_).
split;[exact A|right;right;exact W].
- pose proof(Qhq.lookup_body _ _ _ _ _ _ _ _ _ C En QDr.charge_lookup)as ->.
destruct(YIX c y ev v Ex Run)as(A&W).
split;[exact A|left].
destruct Fr as(Start&Top&_);change scratchEnd with 2965299200 in Top;change scratchStart with(w2n Yy)in Start.
intros u H;apply W;intros ->;rewrite Yo in H by(change(dimword 64)with 18446744073709551616;lia);lia. }
destruct Foot as(Gl&W);split;[now rewrite Gl|].
destruct(Yfw8 head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x y prior kbuf address lo items kb Mx Gx Rx KeyHead K88 Kpl Order PL Gap After O BA Low Gl D B W)as(Gy&Ry&Rest).
split;[exact Gy|split;[exact Ry|split;[|exact Rest]]].
intros ptr Lp Up.
destruct W as[Heap|[Key|Block]].
- pose proof(proj1 Links)as(hp&_&_&_&_&_&Lim&BT&TF&FM&MF&FH&_).
apply Heap;lia.
- apply Key;right;lia.
- apply Block;left;lia.
Qed.
Theorem YfwP {F}(head h x:state 64 F)bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items ev kb a b site args ws cache:let builder:=BuilderKeyBuffer buf in let G:=Yby head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in let R:=fun s=>YbK s bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items in mapped h ->Ydg h bs pl rows n bo arr tx log builder msg fence first ev a b ->FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->YH ev ->FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->FLOOKUP(globals head)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n pl ->FLOOKUP(globals h)sk_key=Some(ValWord(YD bs)) ->Yal bs tx ->w2n pl+64<=w2n bs ->w2n(YD bs)+64<=w2n log ->w2n log+YP<=w2n tx ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor -> (forall q u,lreach(Yh guestFn_op_sload)h q u ->FLOOKUP(globals u)sk_key=Some(ValWord(YD bs))) ->G h ->R h ->YbQ h ws cache kb bs pl rows n bo arr tx log builder msg fence first ->lreach(Yh guestFn_op_sload)h site x ->YN site(strlit "get_storage")args ->G x/\R x/\YbQ x ws cache kb bs pl rows n bo arr tx log builder msg fence first/\ (forall addr,Yfm h bs addr ->Yfm x bs addr) /\site=Yfw3/\ (forall ptr,w2n pl<=w2n ptr ->w2n ptr+8<=w2n bs ->memory x ptr=memory h ptr).
Proof.
intros builder G R M Links Ev Fr Kb KeyHead K88 Kpl Sk Order PL Gap After O BA Low All Gh Rh Ch At Here.
assert(Before:w2n bs+80<=w2n log)by(destruct Order;lia).
set(P:=fun u:state 64 F=>FLOOKUP(globals u)(strlit "ev")=Some(ValWord ev) /\G u/\R u/\ (forall ptr,w2n pl<=w2n ptr ->w2n ptr+8<=w2n bs ->memory u ptr=memory h ptr) /\ YbQ u ws cache kb bs pl rows n bo arr tx log builder msg fence first/\ forall addr,Yfm h bs addr ->Yfm u bs addr).
assert(Move:forall u z,Yl z=Yl u ->P u ->P z).
{ intros u z Eq(E&Gu&Ru&Sl&Cu&K).
split;[rewrite(f_equal(@globals 64 _)Eq:globals z=globals u);exact E|].
split;[exact(Yct head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop u z Eq Gu)|].
split;[exact(YcW u z bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After Eq Ru)|].
split;[rewrite(f_equal(@memory 64 _)Eq:memory z=memory u);exact Sl|].
split;[exact(YcT u z ws cache kb bs pl rows n bo arr tx log builder msg fence first Eq Cu)|].
intros addr A;exact(YiP u z bs addr Eq(K addr A)). }
assert(Initial:P h)by(exact(conj Ev(conj Gh(conj Rh(conj(fun _ _ _=>eq_refl)(conj Ch(fun addr A=>A))))))).
assert(Calls:YlG(Yh guestFn_op_sload)h P YG0).
{ intros q u f argv bdy ls rt Visit Call Allowed En z v Run Pre.
destruct(Move(Yl u)u eq_refl Pre)as(E&Gu&Ru&Sl&Cu&K).
destruct(YfwO head h u z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items ev kb a b q f argv bdy ls rt v M Links Ev Fr Kb KeyHead K88 Kpl Sk Order PL Gap After O BA Low Visit Call Allowed En Run E(All q u Visit)Gu Ru)as(Ez&Gz&Rz&Wz&Kz&Cz).
apply(Move z(Yl z)eq_refl);split;[exact Ez|split;[exact Gz|split;[exact Rz|split]]].
- intros ptr Lp Up;rewrite(Wz ptr Lp Up);exact(Sl ptr Lp Up).
- exact(conj(Cz ws cache Cu)(fun addr A=>Kz addr(K addr A))). }
destruct(Yfw4 h x P site args(proj1 M)(Move h(Yl h)eq_refl Initial)Calls At Here)as(End&Shape).
destruct(Move(Yl x)x eq_refl End)as(_&Gx&Rx&Sl&Cx&Kx).
exact(conj Gx(conj Rx(conj Cx(conj Kx(conj Shape Sl))))).
Qed.
End QbNw.
Module QbNx.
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
Import QCA QXI QbNl QbFO Qex QZ QT QU QCy QDr Qaa Qao Qn5 QQ Qkz Qaq QJ QjZ QN SiteTracker.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Lemma YfwQ {F}(h x:state 64 F)ev cm target kb:mapped h ->YH ev ->FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->w2n kb+32<=scratchStart ->w2n cm+40<=scratchStart ->(w2n cm+40<=w2n kb \/w2n kb+32<=w2n cm+32) ->Yj h ev 112=Word cm ->Yj h cm 32=Word target ->lreach(Yh guestFn_op_sload)h Yfw3 x ->Ya x(strlit "target")target.
Proof.
intros M Fr Ev Kb Fit Top Away Ptr Cell L.
pose proof(proj1 M)as C.
pose proof(YtE ev Fr)as(End&Lo).
change scratchEnd with 2965299200 in End.
assert(Small:scratchStart<dimword 64)by(vm_compute;reflexivity).
cbn[Yh guestFn_op_sload body]in L.
apply Yf9 in L;destruct L as[[E0 _]|(b1&ls1&rt1&v1&z1&En1&Run1&_&_&L)];[discriminate E0|].
destruct(YeVF h b1 ls1 rt1 v1 z1 ev C Ev En1 Run1)as(G1&D1&B1&C1&M1).
set(x1:=set_var(strlit "kv")v1(set_locals(locals h)z1))in L.
apply YmB in L;destruct L as[[E0 _]|(v2&Ev2&_&L)];[discriminate E0|].
cbn[eval]in Ev2;change(FLOOKUP(globals z1)(strlit "evm_key_buf")=Some v2)in Ev2;rewrite G1,Kb in Ev2;injection Ev2 as<-.
set(x2:=set_var(strlit "key")(ValWord kb)x1)in L.
apply Yew in L;destruct L as[[E0 _]|[L|(x3&E3&L)]];[discriminate E0|destruct(call_leaf _ _ _ _ _ L)as(E0&_);discriminate E0|].
destruct(YeVH x2 x3 _ _ kb(eq_trans C1 C)ltac:(unfold x2;lk;reflexivity)ltac:(lia)E3)as(G3&D3&B3&C3&L3&M3).
assert(Mx:mapped x3).
{ split;[exact(eq_trans C3(eq_trans C1 C))|rewrite D3;change(memaddrs z1=ordinaryDomain);rewrite D1;exact(proj2 M)]. }
assert(Ex:FLOOKUP(globals x3)(strlit "ev")=Some(ValWord ev))by(rewrite G3;change(FLOOKUP(globals z1)(strlit "ev")=Some(ValWord ev));now rewrite G1).
assert(Off:forall i,i<=112 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros;apply Yo;change(dimword 64)with 18446744073709551616;lia).
assert(Px:Yj x3 ev 112=Word cm).
{ unfold Yj;rewrite M3 by(right;rewrite Off by lia;lia);change(memory z1(ev+n2w 112)%w=Word cm).
rewrite M1;[exact Ptr|intros E;apply(f_equal w2n)in E;rewrite !Off in E by lia;lia]. }
assert(Cx:Yj x3 cm 32=Word target).
{ assert(A:w2n(cm+n2w 32)%w=w2n cm+32)by(rewrite Yo by lia;reflexivity).
unfold Yj;rewrite M3 by(rewrite A;lia);change(memory z1(cm+n2w 32)%w=Word target).
rewrite M1;[exact Cell|intros E;apply(f_equal w2n)in E;rewrite A,Off in E by lia;lia]. }
apply YmB in L;destruct L as[[E0 _]|(v4&Val&_&L)];[discriminate E0|].
assert(V:[v4]=[ValWord target]).
{ apply(YfYm x3 ev cm target _ Mx Fr Ex Px Cx).
change(eval x3 YGZ=Some v4)in Val;cbn[OPT_MMAP];now rewrite Val. }
injection V as ->.
unfold Ya;lazymatch type of L with lreach ?root _ _ _=>rewrite(Yjk(strlit "target")root _ _ _ ltac:(vm_compute;reflexivity)L)end.
lk;reflexivity.
Qed.
Lemma YfwR {F}(x:state 64 F)target args p ls rt:code x=Yi ->Ya x(strlit "target")target ->YN Yfw3(strlit "get_storage")args ->QJ.entry_call x(strlit "get_storage")args p ls rt ->p=YfU/\Ya(set_locals ls(dec_clock x))(strlit "addr")target.
Proof.
intros C T[_<-] (vs&A&L&_).
change(OPT_MMAP(eval x)[Var Local(strlit "target");Var Local(strlit "key")]=Some vs)in A.
unfold Ya in T;cbn[OPT_MMAP eval]in A;rewrite T in A.
destruct(FLOOKUP(locals x)(strlit "key"))as[key|]eqn:K;rewrite ?K in A;try discriminate A.
injection A as<-.
assert(Fn:FLOOKUP Yi(strlit "get_storage")=Some([(strlit "addr",One);(strlit "key",One)],(YfU,Comb[One;One;One;One])))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite C,Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
split;[reflexivity|unfold Ya;cbn[set_locals locals ZIP map fst];lk;reflexivity].
Qed.
End QbNx.
Module QbNy.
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
Import Qjn Qb9g QPQ QaE QaL Qar Qau.
Open Scope N_scope.
  Definition Yhe bs pl bo tx log msg(fence:word 64)L item:=Yau(fun b len=> (b=bs/\len=80) \/(b=tx/\len=72) \/(b=msg/\len=176) \/(b=log/\len=YP) \/ (b=log/\len=w2n fence-w2n log) \/(b=pl/\len=64) \/(b=bo/\len=72) \/exists r,List.In r L/\YV r b len)item.
Lemma YfwS {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first L ws item kb:YbQ s ws item kb bs pl rows n bo arr tx log builder msg fence first ->Yhe bs pl bo tx log msg fence L item ->Yau(Yf3A s bs pl rows n bo arr tx log builder msg fence first L)item.
Proof.
intros(_&_&_&hp&old&fresh&warm&Lay&Sep)Gap b len c k I Seg.
destruct I as[[A|[A|[A|[A|(r& (hq&o2&f2&w2&Lay2&Ext&I) &Sg)]]]]|[A|[A|A]]];try solve[apply(Gap b len c k);[tauto|exact Seg]].
apply in_app_or in I as[Inner|I].
{ apply(Gap b len c k);[do 7 right;exists r;auto|exact Seg]. }
pose proof Lay as(_&_&_&_&_&_&_&_&_&_&Bl&Tl&Wl&Gr&_).
pose proof Lay2 as(_&_&_&_&_&_&_&_&_&_&Bo&To&Wo&Gr2&_).
assert(RdA:forall x,List.In x((old++fresh)++warm) ->Ybj s hp x)by(intros x J;exact(proj1(proj1 Gr x J))).
assert(RdB:forall x,List.In x((o2++f2)++w2) ->Ybj s hq x)by(intros x J;exact(proj1(proj1 Gr2 x J))).
assert(Eo:o2=old)by(apply(Yy3 s bs _ hq hp o2 old Bo Bl);intros x J;[apply RdB|apply RdA];apply in_or_app;left;apply in_or_app;left;exact J).
assert(Ef:f2=fresh)by(apply(Yy3 s tx _ hq hp f2 fresh To Tl);intros x J;[apply RdB|apply RdA];apply in_or_app;left;apply in_or_app;right;exact J).
assert(Ew:w2=warm)by(apply(Yy3 s msg _ hq hp w2 warm Wo Wl);intros x J;[apply RdB|apply RdA];apply in_or_app;right;exact J).
subst o2 f2 w2.
pose proof(Sep r I c k b len(or_intror Seg)Sg)as Away.
unfold YU in*;tauto.
Qed.
End QbNy.
Module QbNz.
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
Import QaC Qb9C QbNI Qb9R Qzw Qb9G QbNK QbNM Qat QZ QT Qa2 QU Qqa Quw QvH Qvk QaE Qm4 QQ Qt5 QhF Qab Qb8e QN Qar Qau QKm QbAE Qae QcI QbC.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Lemma YfwT {F}(s t:state 64 F)r:panSem.code s=Yi ->evaluate(Yh guestFn_record_pre_state_read,s)=(r,t) ->forall key,List.In key[journal_key;strlit "journal";strlit "journal_cap"] ->FLOOKUP(globals t)key=FLOOKUP(globals s)key.
Proof.
intros C Run key K.
exact(YbP _ _(@YnB F key) (Yh guestFn_record_pre_state_read)ltac:(destruct K as[<-|[<-|[<-|[]]]];vm_compute;reflexivity)s t r C Run).
Qed.
Theorem YfwU {F}(head s t:state 64 F)bs pl rows n bo arr tx log buf cell dir msg fence first floor packet endp prior kbuf address lo L key result:let builder:=BuilderKeyBuffer buf in let G:=Yby head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet endp in let R:=fun x=>YbK x bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo L in mapped s ->w2n log+YP<=w2n tx ->Yfm s bs key ->G s ->R s ->Ya s(strlit "addr")key ->evaluate(Yh guestFn_record_pre_state_read,s)=(Some(panSem.Return result),t) -> (forall ptr,88<=w2n ptr ->w2n ptr+8<=w2n bs ->memory t ptr=memory s ptr) /\G t/\R t.
Proof.
intros builder G R M After Ready Before Rows K Run.
pose proof Rows as(_& (_&_&_&_&_&RM&_&Ext&_) &_).
pose proof(Yf1m s bs pl rows n bo arr tx log builder msg fence first L RM Ext)as Tables.
set(O:=YHd(YS bs pl rows n bo arr tx log builder fence first)L).
assert(BsR:O bs 80)by(left;left;left;left;split;reflexivity).
assert(TxR:O tx 72)by(left;left;right;split;reflexivity).
assert(MsgR:O fence(w2n first-w2n fence))by(left;right;split;reflexivity).
pose proof Tables as(hp&os&fs&ws&H&A&Lim&_&_&_&_&_&Bsg&_).
destruct(YfvI s bs key hp H A Ready)as(tab&Slot&Target).
destruct(YpK s t bs tab result(proj1 M)Bsg Slot Run)as(en&fin&ret&addr&Entry&Exit&Input&T&Key&V&Body).
unfold Ya in K,Input;rewrite K in Input;injection Input as<-.
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact M).
assert(SlotE:Yj en bs 72=Word tab)by(change(Yj(Yl en)bs 72=Word tab);rewrite Entry;exact(proj2 Slot)).
assert(TargetE:mark_key en tab key).
{ destruct Target as(h&r&P&Rq&Row&Q);exists h,r;split.
- change(Yn(Yl en)h);now rewrite Entry.
- exact(conj Rq(conj(YiF s en h r Entry Row)Q)). }
destruct(YfvC en fin bs tx msg fence first tab key(n2w 1)ret O BsR TxR MsgR Me(YvA s en bs tx msg fence first O Entry Tables) (or_introl SlotE) (Yfv6 en O tab key TargetE)T Key V Body)as(Final&Protected&_).
pose proof(YvA fin t bs tx msg fence first O Exit Final)as Own.
assert(Keep:forall b len a,O b len ->YA b len a ->memory t a=memory s a).
{ intros b len a U C;change(memory(Yl t)a=memory(Yl s)a);rewrite Exit,<-Entry;exact(Protected b len a U C). }
split.
{ intros ptr Lp Up;apply(Keep(n2w 88)(w2n bs+80-88)ptr).
- left;left;left;unfold Ybz;do 5 right;auto.
- unfold YA;change(w2n(n2w 88:word 64))with 88;lia. }
split;[exact(YfvJ head s t bs pl rows n bo arr tx log buf cell dir floor packet endp msg fence first key result M Before Ready ltac:(unfold Ya;exact K)Run)|].
destruct(Yf65(Yh guestFn_record_pre_state_read)s t hp(Some(panSem.Return result))ltac:(vm_compute;reflexivity)M H A Lim Run Logic.I)as(stop&Ptr&_&Grow&_).
pose proof(Yf2t s t bs tx msg fence first O hp result Tables M Run H)as Mutable.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&B&_).
assert(Inner:forall q b len a,List.In q L ->YV q b len ->YA b len a ->memory t a=memory s a).
{ intros q b len a I Seg Cell;apply(Keep b len a);[right;exists q;auto|exact Cell]. }
pose proof(Yf1n s t bs pl rows n bo arr tx log builder msg fence first L hp stop RM Ext H Ptr Grow Dom B Inner Own)as Et.
destruct RM as(h&old&fresh&warm&Lay).
pose proof(Yde s hp h H(proj1 Lay))as E;subst h.
destruct Own as(top&old' &fresh' &warm' &Pt&Al&Hi&BT&TF&FM&MF&Fh&Bs&Ts&Bl&Tl&Wl&Gr&ND&Bounds).
pose proof(Yde t stop top Ptr Pt)as E;subst top.
pose proof Lay as(_&_&_&_&_&_&_&_&Bs0&Ts0&_).
refine(Yf25 s t bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo hp stop old fresh warm old' fresh' warm' L Rows Lay _ Grow After Dom B _ _ _ Et Mutable _).
+refine(conj Pt(conj Al(conj Hi(conj BT(conj TF(conj FM(conj MF(conj Fh(conj Bs(conj Ts(conj Bl(conj Tl(conj Wl(conj _(conj ND _))))))))))))))).
*exact(Yf06 t stop _ O _(fun b len Own=>or_introl Own)Gr).
*intros b len Own;exact(Bounds b len(or_introl Own)).
+intros name I;destruct I as[<-|[<-|[<-|[<-|[<-|[]]]]]];try congruence;apply(YfwT s t _(proj1 M)Run);cbn;auto.
+intros a Cell;exact(Keep tx 72 a TxR Cell).
+intros a Cell;apply(Keep log YP a);[left;left;left;right;right;right;left;right;split;reflexivity|exact Cell].
+intros q I b len a;exact(Inner q b len a I).
Qed.
End QbNz.
Module QbO0.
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
Import Qez QaC QhH Qct Qb9C QbNI QbNJ Qb9R Qzw Qb9G QbNK Qt4 QbNM Qat QZ Qa2 QU Quw QvH Qvk QaE Qm4 QQ Qa9 QhF Qab Qcv Qb8e QN Qar Qau Qay QKm QaT QbAE QbA Qa0.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
  Lemma YfwV {F}(head s:state 64 F)bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop tab(owns:word 64->N->Prop):Yby head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop s ->Yj s tx 24=Word tab ->owns(YD bs)64 ->Yal bs tx ->Yfv5 s owns tab(YD bs).
Proof.
intros G D O(_&Gap)h r P Eq Ready.
pose proof(proj1 G)as(_& (hp&parts&records&zones&old&fresh&index&H&Dir&Block&Tx&Group&Strong&_) &_).
pose proof(Yde s hp h H P)as E;subst h.
set(spec:=Build_record_table 24 52 56 32).
assert(Member:List.In spec tx_rows)by(unfold spec,tx_rows;cbn[List.In];tauto).
destruct(Ybo s tx _ _ spec Tx Member)as(pre&target&post&Parts& ((_&Slot) &Size&_)).
change(Yj s tx 24=Word(Yq target))in Slot.
assert(I:List.In target(old++fresh))by(apply in_or_app;right;rewrite Parts;apply in_elt).
assert(target=r)by(apply(Ya8 s hp hp target r(proj1(proj1 Group target I))Ready);congruence).
subst target;right;split.
- apply(Strong r I);right;exists 24;split;[cbn;tauto|exact Slot].
- change(Yav r=52)in Size;rewrite Size.
assert(Fit:w2n(YD bs)+52<=dimword 64)by(pose proof(w2n_lt tx);lia).
split;[exact Fit|intros a(j&Jj& ->)].
exists(YD bs),64;split;[exact O|].
unfold YA;rewrite(Yov(YD bs)52 j Fit Jj).
assert(Al:aligned 3(YD bs))by(apply aligned_align);apply aligned_w2n in Al;change(w2n(YD bs)mod 8=0)in Al.
pose proof(N.div_mod(w2n(YD bs))8 ltac:(discriminate));lia.
Qed.
Lemma YfwW {F}(s t:state 64 F)r:panSem.code s=Yi ->evaluate(Yd5 24 "k",s)=(r,t) ->forall key,List.In key[journal_key;strlit "journal";strlit "journal_cap"] ->FLOOKUP(globals t)key=FLOOKUP(globals s)key.
Proof.
intros C Run key K.
exact(YbP _ _(@YnB F key) (Yd5 24 "k")ltac:(destruct K as[<-|[<-|[<-|[]]]];vm_compute;reflexivity)s t r C Run).
Qed.
Theorem YfwX {F}(head s t:state 64 F)bs pl rows n bo arr tx log buf cell dir msg fence first floor packet endp prior kbuf address lo L:let builder:=BuilderKeyBuffer buf in let G:=Yby head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet endp in let R:=fun x=>YbK x bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo L in mapped s ->w2n log+YP<=w2n tx ->Yal bs tx ->G s ->R s ->Ya s(strlit "k")(YD bs) ->evaluate(Yd5 24 "k",s)=(None,t) ->G t/\R t.
Proof.
intros builder G R M After Order Before Rows K Run.
pose proof Rows as(_& (_&_&_&_&_&RM&_&Ext&_) &_).
pose proof(Yf1m s bs pl rows n bo arr tx log builder msg fence first L RM Ext)as Tables.
set(O:=YHd(YS bs pl rows n bo arr tx log builder fence first)L).
assert(BsR:O bs 80)by(left;left;left;left;split;reflexivity).
assert(TxR:O tx 72)by(left;left;right;split;reflexivity).
assert(MsgR:O fence(w2n first-w2n fence))by(left;right;split;reflexivity).
set(spec:=Build_record_table 24 52 56 32).
assert(Member:List.In spec tx_rows)by(unfold spec,tx_rows;cbn[List.In];tauto).
pose proof Tables as(hp&os&fs&ws&H&A&Lim&_&_&_&_&_&_&Tsg&_&Tx&_).
destruct(Ybo s tx _ _ spec Tx Member)as(pre&item&post&Parts& (Slot&_)).
set(tab:=Yq item).
set(key:=YD bs).
destruct(YlX s t 24 "k" tx tab key(proj1 M)Tsg Slot K Run)as(en&fin&ret&T&Key&V&Entry&Body&Exit).
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact M).
assert(SlotE:Yj en tx 24=Word tab)by(change(Yj(Yl en)tx 24=Word tab);rewrite Entry;exact(proj2 Slot)).
pose proof(Yct head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet endp s en Entry Before)as Pre.
assert(Mark:YfvA en bs tx tab)by(right;exists spec;split;[exact Member|split;[cbn;tauto|exact SlotE]]).
pose proof(active_key_region bs pl rows n bo arr tx log builder)as Reg.
split.
- apply(Yct head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet endp fin t Exit).
exact(YfvE head en fin bs pl rows n bo arr tx log buf cell dir floor packet endp msg fence first tab key(n2w 1)ret Me Pre Mark(YfwV head en bs pl rows n bo arr tx log buf cell dir msg fence first floor packet endp tab _ Pre SlotE(or_introl(or_introl Reg))Order)T Key V Body).
- assert(Q:Yfv5 en O tab key).
{ exact(YfwV head en bs pl rows n bo arr tx log buf cell dir msg fence first floor packet endp tab O Pre SlotE(or_introl(or_introl Reg))Order). }
destruct(YfvC en fin bs tx msg fence first tab key(n2w 1)ret O BsR TxR MsgR Me(YvA s en bs tx msg fence first O Entry Tables)Mark Q T Key V Body)as(Final&Protected&_).
pose proof(YvA fin t bs tx msg fence first O Exit Final)as Own.
assert(Keep:forall b len a,O b len ->YA b len a ->memory t a=memory s a).
{ intros b len a U C;change(memory(Yl t)a=memory(Yl s)a);rewrite Exit,<-Entry;exact(Protected b len a U C). }
destruct(Yf65(Yd5 24 "k")s t hp None ltac:(vm_compute;reflexivity)M H A Lim Run Logic.I)as(stop&Ptr&_&Grow&_).
pose proof(Yf2s s t bs tx msg fence first O hp spec "k" key Tables Member M K Run(or_intror(or_introl eq_refl))H)as Mutable.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&B&_).
assert(Inner:forall q b len a,List.In q L ->YV q b len ->YA b len a ->memory t a=memory s a).
{ intros q b len a I Seg Cell;apply(Keep b len a);[right;exists q;auto|exact Cell]. }
pose proof(Yf1n s t bs pl rows n bo arr tx log builder msg fence first L hp stop RM Ext H Ptr Grow Dom B Inner Own)as Et.
destruct RM as(h&old&fresh&warm&Lay).
pose proof(Yde s hp h H(proj1 Lay))as E;subst h.
destruct Own as(top&old' &fresh' &warm' &Pt&Al&Hi&BT&TF&FM&MF&Fh&Bs&Ts&Bl&Tl&Wl&Gr&ND&Bounds).
pose proof(Yde t stop top Ptr Pt)as E;subst top.
pose proof Lay as(_&_&_&_&_&_&_&_&Bs0&Ts0&_).
refine(Yf25 s t bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo hp stop old fresh warm old' fresh' warm' L Rows Lay _ Grow After Dom B _ _ _ Et Mutable _).
+refine(conj Pt(conj Al(conj Hi(conj BT(conj TF(conj FM(conj MF(conj Fh(conj Bs(conj Ts(conj Bl(conj Tl(conj Wl(conj _(conj ND _))))))))))))))).
*exact(Yf06 t stop _ O _(fun b len Own=>or_introl Own)Gr).
*intros b len Own;exact(Bounds b len(or_introl Own)).
+intros name I;destruct I as[<-|[<-|[<-|[<-|[<-|[]]]]]];try congruence;apply(YfwW s t _(proj1 M)Run);cbn;auto.
+intros a Cell;exact(Keep tx 72 a TxR Cell).
+intros a Cell;apply(Keep log YP a);[left;left;left;right;right;right;left;right;split;reflexivity|exact Cell].
+intros q I b len a;exact(Inner q b len a I).
Qed.
End QbO0.
Module QbO1.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import panLang.
Import Qez QhH Qmq QcC QFe Qjn QbNI QbNJ Qzw QbNK Qt4 QbO0 QbNM Qat QZ QT Qag QU Qqa Qav QQ Qa9 Qt5 Qab QN Qau QqV QnX Qay QaT Qae QbA Qa0 QcI.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Example setter_ws:keeps_key(strlit "ws")Ynm(Yh guestFn_htab_set)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma YfwY {F}(s t:state 64 F)ws item kb bs pl rows n bo arr tx log builder msg fence first tab key value ret:YbQ s ws item kb bs pl rows n bo arr tx log builder msg fence first ->YfvA s bs tx tab ->Yfv5 s(Ynh ws item bs pl rows n bo arr tx log builder fence first)tab key ->mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->YbQ t ws item kb bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros P Slot Q M T K V Run.
pose proof(YFS s ws item kb bs pl rows n bo arr tx log builder msg fence first P)as Tables.
set(O:=Ynh ws item bs pl rows n bo arr tx log builder fence first).
assert(BsR:O bs 80)by(left;left;left;left;split;reflexivity).
assert(TxR:O tx 72)by(left;left;right;split;reflexivity).
assert(MsgR:O fence(w2n first-w2n fence))by(left;right;split;reflexivity).
destruct(YfvC s t bs tx msg fence first tab key value ret O BsR TxR MsgR M Tables Slot Q T K V Run)as(Post&Keep&_).
pose proof Tables as(hp&_&_&_&H&Al&Lim&_).
destruct(YpM s t hp ret M H Al Lim Run)as(_&stop&Ptr&_&Grow&Cap).
destruct P as((h&Old&_&_&Low&C) &A&Gap&_).
refine(YP5 t ws item kb bs pl rows n bo arr tx log builder msg fence first _ A Gap Post).
unfold Yn in Old,H;rewrite H in Old;injection Old as<-.
destruct Post as(h' &_&_&_&Hp&Align&_).
unfold Yn in Hp,Ptr;rewrite Ptr in Hp;injection Hp as<-.
exists stop;refine(conj Ptr(conj Align(conj Cap(conj Low _)))).
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
refine(YiR s t hp stop ws item C Grow _ D B _).
- exact(Yap _ _(proj1 decoder_keeps_ws) (_,s)(proj1 M)setter_ws _ _ Run).
- intros b len a Reg Cell;exact(Keep b len a(or_intror Reg)Cell).
Qed.
Lemma YfwZ {F}(head s t:state 64 F)bs pl rows n bo arr tx log buf cell dir msg fence first floor packet endp ws cache kb:let builder:=BuilderKeyBuffer buf in Yby head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet endp s ->YbQ s ws cache kb bs pl rows n bo arr tx log builder msg fence first ->Yal bs tx ->mapped s ->Ya s(strlit "k")(YD bs) ->evaluate(Yd5 24 "k",s)=(None,t) ->YbQ t ws cache kb bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros builder Before Prefix Order M K Run.
pose proof(proj1(proj1 Before))as Tables.
set(spec:=Build_record_table 24 52 56 32).
assert(Member:List.In spec tx_rows)by(unfold spec,tx_rows;cbn[List.In];tauto).
pose proof Tables as(hp&os&fs&warm&H&A&Lim&_&_&_&_&_&_&Tsg&_&Tx&_).
destruct(Ybo s tx _ _ spec Tx Member)as(pre&item&post&Parts& (Slot&_)).
set(tab:=Yq item).
set(key:=YD bs).
destruct(YlX s t 24 "k" tx tab key(proj1 M)Tsg Slot K Run)as(en&fin&ret&T&Key&V&Entry&Body&Exit).
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact M).
assert(SlotE:Yj en tx 24=Word tab)by(change(Yj(Yl en)tx 24=Word tab);rewrite Entry;exact(proj2 Slot)).
pose proof(Yct head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet endp s en Entry Before)as Pre.
assert(Mark:YfvA en bs tx tab)by(right;exists spec;split;[exact Member|split;[cbn;tauto|exact SlotE]]).
pose proof(active_key_region bs pl rows n bo arr tx log builder)as Reg.
apply(YcT fin t ws cache kb bs pl rows n bo arr tx log builder msg fence first Exit).
refine(YfwY en fin ws cache kb bs pl rows n bo arr tx log builder msg fence first tab key(n2w 1)ret(YcT s en ws cache kb bs pl rows n bo arr tx log builder msg fence first Entry Prefix)Mark _ Me T Key V Body).
refine(YfwV head en bs pl rows n bo arr tx log buf cell dir msg fence first floor packet endp tab _ Pre SlotE _ Order).
left;now left.
Qed.
Lemma Yfwa {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first ws cache kb key result:YbQ s ws cache kb bs pl rows n bo arr tx log builder msg fence first ->Yfm s bs key ->mapped s ->Ya s(strlit "addr")key ->evaluate(Yh guestFn_record_pre_state_read,s)=(Some(panSem.Return result),t) ->YbQ t ws cache kb bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros Prefix Ready M K Run.
pose proof(YFS s ws cache kb bs pl rows n bo arr tx log builder msg fence first Prefix)as Tables.
pose proof Tables as(hp&os&fs&warm&H&A&Lim&_&_&_&_&_&Bsg&_).
destruct(YfvI s bs key hp H A Ready)as(tab&Slot&Target).
destruct(YpK s t bs tab result(proj1 M)Bsg Slot Run)as(en&fin&ret&addr&Entry&Exit&Input&T&Key&V&Body).
unfold Ya in K,Input;rewrite K in Input;injection Input as<-.
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact M).
assert(SlotE:Yj en bs 72=Word tab)by(change(Yj(Yl en)bs 72=Word tab);rewrite Entry;exact(proj2 Slot)).
assert(TargetE:mark_key en tab key).
{ destruct Target as(h&r&P&Rq&Row&Q);exists h,r;split.
- change(Yn(Yl en)h);now rewrite Entry.
- exact(conj Rq(conj(YiF s en h r Entry Row)Q)). }
apply(YcT fin t ws cache kb bs pl rows n bo arr tx log builder msg fence first Exit).
exact(YfwY en fin ws cache kb bs pl rows n bo arr tx log builder msg fence first tab key(n2w 1)ret(YcT s en ws cache kb bs pl rows n bo arr tx log builder msg fence first Entry Prefix) (or_introl SlotE) (Yfv6 en _ tab key TargetE)Me T Key V Body).
Qed.
End QbO1.
Module QbO2.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import Parameters.
Import panLang.
Import QbFN QZ QT Qa2 FirstDirectRows Qww Qaa QbL Qao QFv QaG Qhq QdI QQ Qa9 QhF Qcp QJ QN Qay Qbx.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import list.
Import ListNotations.
Local Example warm_globals:forallb(fun k=>call_global_check k(enabled(YGl k))(Yh guestFn_warm_storage_key))frame_keys=true.
Proof. vm_compute;reflexivity. Qed.
Lemma Yfwb {F}(x z:state 64 F)ev rec floor:YH ev ->floor<=w2n ev -> (forall k,List.In k frame_keys ->FLOOKUP(globals z)k=FLOOKUP(globals x)k) -> (forall addr,floor<=w2n addr ->memory z addr=memory x addr) ->Ya6 x ev rec ->Ya6 z ev rec.
Proof.
intros(_&Roof&_)Gap Gk Mem(V&C&B&Stack).
change(w2n ev+280<=2965299200)in Roof.
assert(Upper:forall i,i<=232 ->Yj z ev i=Yj x ev i).
{ intros i Small;unfold Yj;apply Mem;rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia. }
split;[unfold YE;rewrite Gk by(cbn;tauto);exact V|split;[rewrite Gk by(cbn;tauto);exact C|split;[unfold empty_word in*;rewrite Gk by(cbn;tauto);exact B|]]].
destruct Stack as(base&h&cap&fp&top&Facts);exists base,h,cap,fp,top;rewrite !Upper by lia;rewrite !Gk by(cbn;tauto);exact Facts.
Qed.
Lemma Yfwc {F}(x z:state 64 F)bs pl rows n bo arr tx log builder msg fence first ev rec a b args p ls rt v:mapped x ->YH ev ->Ya6 x ev rec ->Ydg x bs pl rows n bo arr tx log builder msg fence first ev a b ->FLOOKUP(globals x)sk_key=Some(ValWord(YD bs)) ->Yal bs tx ->QJ.entry_call x(strlit "warm_storage_key")args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->Ya6 z ev rec.
Proof.
intros M Fr Live(R&_&Links)K Order En Body.
pose proof(proj1 M)as C.
pose proof(Qhq.lookup_body _ _ _ _ _ _ _ _ _ C En YwR)as ->.
refine(Yfwb x z ev rec scratchStart Fr(proj1 Fr)_ _ Live).
- intros k In;exact(YbP k _(@YnB F k)_(proj1(forallb_forall _ _)warm_globals k In) (set_locals ls(dec_clock x))z _ C Body).
- pose proof(Yhd x(set_locals ls(dec_clock x))_ _ _ _ _ _ _ _ _ _ _ _ R eq_refl eq_refl eq_refl eq_refl)as R'.
exact(YfYE(set_locals ls(dec_clock x))z ev bs pl rows n bo arr tx log builder msg fence first v M R' (proj1 Live)Fr Links K Order Body).
Qed.
End QbO2.
Module Qqf.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU Qam Qao Qab Qax QdP QZ QaH.
Import asm.
Import QaM QlW QQ QaR QfC Qqm QJ.
Import alignment.
Import Qbb QaH QaM Qam QU Qao QZ Qa6 Qaa QN QT Qnr QQ.
Import Parameters SourceSemantics.
Import QaZ.
Import QQ Qab Q2b Qac QPh.
Import SourceAllocation.
Import QD2 QbF Qa3 QbZ.
Import QT QN QU Qcd Qa2 Qbd QaP Qao Qaa QZ QaG Qer QaI FrameIterationWork QJ Qab.
Import Parameters.
Import Qbs Qam QZ QfK Qak Qaq QbL QDw Qa3.
Import QeR Ql5 QaH QaM Qbn QbF QaU QaG QUR QkI.
Import ProtectedGlobal QAF.
Import QhC QdY Qas QAk.
Import Qa2 Qcd QqN Qax Qlf QeN Qbf QbD QQ QBu QiQ SiteTracker Qbm Qaj QOi QlQ Qgi QtQ Qfb QzK Qir Qom.
Import QiP Qaa QbI Qfd Qac QmF Qwf QbZ.
Import SourceSemantics.
Import Qgi Qab QbDr QbDx Q6L Qld QBY Qbv QaH QHU Qa60 Qa2 Qbn Qcq QfK QrA QbDu Quz Qsp QOi QlQ QaD.
Import QAF QdY Qas QbI QBu QjG QlC Qqn QgP QkW Qbf QfH QlN QzK Qir Qcd Qfd QbD QaM Qbb QqN QiP SiteTracker.
Import QbDy QGa QaN Qqr.
Import QbDz QkI.
Import QT QN Qam QU QQ QZ Qao Qa3 QnV QaM QaH Qa6 QaZ Qsp QBY Qld QsO QaN Qcz Qaj Ql5 Qbn Qa4 Qax Qlm Qak Quc Qac Qas Qbv Qcq Qaa QbL Qox QG QJ QFy QqG.
Import MessageFields QaG.
Import QTF QkV QzU QfH QbE1 QjN QdY QsP QOi Qfb QbDx QrA.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Local Opaque Yi guestAst evaluate dispatcher.
  Lemma Yfwd {F}(s t o:state 64 F)ev rec:YH ev ->w2n rec+104<=w2n ev ->globals t=globals s -> (forall a,(forall i,List.In i Ykb ->a<>(ev+n2w i)%w) ->memory t a=memory s a) ->YdL o s ev rec ->YdL o t ev rec.
Proof.
intros Fe Gap Gl Keep(Sx&Os).
pose proof Fe as(Pf&Roof&_);change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n ev)in Pf.
pose proof(YcS s ev rec Sx)as Rlo.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply Yo;change(dimword 64)with 18446744073709551616;lia).
assert(Kp:forall a,(w2n a<w2n ev \/w2n ev+280<=w2n a \/exists j,List.In j[8;16;88;136;232] /\a=(ev+n2w j)%w) ->memory t a=memory s a).
{ intros a A;apply Keep;intros i I E;subst a.
assert(Ii:i<=216)by(cbn in I;intuition lia).
destruct A as[A|[A|(j&J&E)]];[rewrite Off in A by lia;lia|rewrite Off in A by lia;lia|].
apply(f_equal(@w2n 64))in E;rewrite !Off in E by(cbn in J;intuition lia);cbn in I,J;intuition lia. }
assert(Ro:forall off,off<64 ->w2n(rec+n2w off)%w=w2n rec+off)by(intros off O;apply Yo;change(dimword 64)with 18446744073709551616;lia).
split.
- apply(YfWE s t ev rec Fe Gap);[intros k _;rewrite Gl;reflexivity|intros i I;apply Kp;right;right;exists i;split;[cbn in*;intuition|reflexivity]|intros off O;apply Kp;left;rewrite Ro by lia;lia|exact Sx].
- intros a A;rewrite Kp;[exact(Os a A)|].
destruct A as([(off&L& ->)|Hi] &_);[left;rewrite Ro by lia;lia|right;left;exact Hi].
Qed.
Lemma Yfwe {F}(s t o:state 64 F)ev rec a e:Ywc Ykb a e=true ->YH ev ->w2n rec+104<=w2n ev ->YdL o s ev rec ->evaluate(panLang.Store a e,s)=(None,t) ->YdL o t ev rec.
Proof.
intros Safe Fe Gap Bs Run;pose proof Run as E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s a)as[[[dst]| |]|]eqn:A,(eval s e)as[v|]eqn:V;try discriminate E.
destruct(mem_stores _ _ _ _)eqn:St in E;try discriminate E.
destruct(YBr _ _ _ s ev dst v Safe(proj1(proj1(proj1 Bs)))A V)as(i&scalar&In& -> & ->).
exact(Yfwd s t o ev rec Fe Gap(proj2(Ybl _ _ _ _ Run)) (fun addr Away=>proj2(proj2(YbS _ _ _ _ _ _ A V Run))addr(Away i In))Bs).
Qed.
Lemma Yfwf {F}(s t o:state 64 F)ev rec:mapped s ->YH ev ->w2n rec+104<=w2n ev ->YdL o s ev rec ->evaluate(Yqy,s)=(None,t) ->YdL o t ev rec.
Proof.
intros M Fr Gap Bs Run;pose proof(proj1(proj1(proj1 Bs)))as Ev.
assert(Gl:globals t=globals s).
{ apply fmap_eq_flookup;intro k;exact(YbP k _(YbL k 3)(Yqy)ltac:(vm_compute;reflexivity)s t None(proj1 M)Run). }
apply(Yfwd s t o ev rec Fr Gap Gl);[|exact Bs].
rewrite evaluate_eqn in Run;cbn[Yqy evaluate_body]in Run;destruct(eval s _)as[[[w]| |]|]eqn:Test;try discriminate Run.
destruct(negb _)in Run;[|rewrite evaluate_eqn in Run;injection Run as<-;reflexivity].
assert(Fn:FLOOKUP(panSem.code s)(strlit "credit_state_gas_refund")=Some([(strlit "amount",One)],(Yh guestFn_credit_state_gas_refund,One)))by(rewrite(proj1 M);vm_compute;reflexivity).
destruct(YXs s t _ _(panLang.Const(n2w 183600))(n2w 183600)_ Fn eq_refl Run)as(out&z&Call& ->).
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in*end.
assert(Dom:forall i,List.In i[64;72;192] ->memaddrs s(ev+n2w i)%w).
{ intros i I;apply(Ycm s ev i M Fr);destruct I as[<-|[<-|[<-|[]]]];lia||reflexivity. }
pose proof(Yay4 entry z ev _ _ _(n2w 183600)out(proj1 M)Ev eq_refl Dom(Ybs entry ev 64)(Ybs entry ev 72)(Ybs entry ev 192)Call)as(_&_&_&Other).
intros addr Away;apply Other;apply Away;cbn[Ykb List.In];auto 8.
Qed.
Lemma Yfwg {F}(s t o:state 64 F)ev rec r:mapped s ->YH ev ->w2n rec+104<=w2n ev ->YdL o s ev rec ->evaluate(YJ0,s)=(r,t) ->YaZ r ->YdL o t ev rec.
Proof.
intros M Fr Gap Qs Run Flow.
set(Q:=fun x=>YdL o x ev rec).
assert(Transfer:forall x y,Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->Q x ->Q y)by(intros x y E _ _ B;exact(Ysc o x y ev rec E B)).
assert(Calls:forall site f args,YcP f=true ->YN site f args ->YcQ YJ0 s Q site f args)by(intros site f args Se Here;exact(YkR YJ0 s o ev rec site f args M Fr Gap Se Here)).
exact(Yu9 YJ0 s Q Transfer _(YpQ YJ0 s Q Transfer YcP Calls M 2)M YJ0 reject_push_effect s r t(reached_root _ _)Qs Run Flow).
Qed.
Lemma Yfwh {F}(s t o:state 64 F)ev rec rv:mapped s ->YH ev ->w2n rec+104<=w2n ev ->YdL o s ev rec ->evaluate(YRO,s)=(Some(panSem.Return rv),t) ->YdL o t ev rec.
Proof.
intros M Fr Gap Is Run;rewrite reject_refund_shape in Run.
destruct(YaE(Yvj 64 "gas")_ _ _ _ eq_refl Run)as(u&A&Rest).
destruct(YaE(Yvj 72 "reservoir")_ _ _ _ eq_refl Rest)as(v&B&End).
destruct(YaE Yqy _ _ _ _ eq_refl End)as(w&Cond&Push).
pose proof(Yfwe s u o ev rec(YfK(strlit "ev")64)(Op Add[Ybb(strlit "ev")64;Var Local(strlit "gas")])eq_refl Fr Gap Is A)as Iu.
pose proof(Yfwe u v o ev rec(YfK(strlit "ev")72)(Op Add[Ybb(strlit "ev")72;Var Local(strlit "reservoir")])eq_refl Fr Gap Iu B)as Iv.
pose proof(YI _ _ _ _ B(YI _ _ _ _ A M))as Mv.
pose proof(Yfwf v w o ev rec Mv Fr Gap Iv Cond)as Iw.
exact(Yfwg w t o ev rec _(YI _ _ _ _ Cond Mv)Fr Gap Iw Push Logic.I).
Qed.
  Theorem Yfwi {F}(s t:state 64 F)ev rec flag:mapped s ->YH ev ->w2n rec+104<=w2n ev ->YaB s ev rec ->evaluate(Ybm,s)=(Some(panSem.Return flag),t) ->flag<>ValWord(n2w 1) ->flag=ValWord(n2w 0) /\YdL s t ev rec.
Proof.
intros M Fr Gap Sx Run Reject.
pose proof Sx as((Ev&Cur& (empty&Empty) &Placed) &_).
destruct(YfQL s t ev empty flag(proj1 M)Ev Empty Run Reject)as(Zero&u&last&At&Branch&End&Gl&Mem).
split;[exact Zero|].
pose proof(path_mapped _ _ _ _ M At)as Mu.
assert(Iu:YdL s u ev rec).
{ apply(Yfwd s u s ev rec Fr Gap Gl);[|exact(conj Sx(fun a _=>eq_refl))].
intros addr Away;apply Mem;intros i In;apply Away;cbn[Ykb List.In]in*;tauto. }
pose proof(Yfwh u last s ev rec flag Mu Fr Gap Iu Branch)as Il.
apply(Ysc s last t ev rec);[|exact Il].
unfold Yx;rewrite(f_equal(@memory 64 F)End:memory t=memory last),(f_equal(@globals 64 F)End:globals t=globals last);reflexivity.
Qed.
Definition rjbL {F}(o:state 64 F)ev rec(x:state 64 F):=YdL o x ev rec/\Yad x ev/\Y7 x.
Lemma rjbL_data {F}(o x y:state 64 F)ev rec:Yx y=Yx x ->rjbL o ev rec x ->rjbL o ev rec y.
Proof.
intros E(Ix&Bf&Ba);split;[exact(Ysc o x y ev rec E Ix)|split].
- exact(Yed x y ev E Bf).
- unfold Y7,YaH in*;rewrite(f_equal snd E:globals y=globals x);exact Ba.
Qed.
Lemma Yfwj {F}(s t o:state 64 F)ev rec:YH ev ->w2n rec+104<=w2n ev ->globals t=globals s -> (forall a,(w2n a<w2n ev \/w2n ev+280<=w2n a \/exists j,List.In j[8;16;24;32;40;88;136;232] /\a=(ev+n2w j)%w) ->memory t a=memory s a) ->YdL o s ev rec ->YdL o t ev rec.
Proof.
intros Fe Gap Gl Kp(Sx&Os).
pose proof Fe as(Pf&Roof&_);change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n ev)in Pf.
pose proof(YcS s ev rec Sx)as Rlo.
assert(Ro:forall off,off<64 ->w2n(rec+n2w off)%w=w2n rec+off)by(intros off O;apply Yo;change(dimword 64)with 18446744073709551616;lia).
split.
- apply(YfWE s t ev rec Fe Gap);[intros k _;rewrite Gl;reflexivity|intros i I;apply Kp;right;right;exists i;split;[cbn in*;intuition|reflexivity]|intros off O;apply Kp;left;rewrite Ro by lia;lia|exact Sx].
- intros a A;rewrite Kp;[exact(Os a A)|].
destruct A as([(off&L& ->)|Hi] &_);[left;rewrite Ro by lia;lia|right;left;exact Hi].
Qed.
Lemma rjbL_write {F}(s t o:state 64 F)ev rec:YH ev ->w2n rec+104<=w2n ev ->globals t=globals s -> (forall a,(w2n a<w2n ev \/w2n ev+280<=w2n a \/exists j,List.In j[8;16;24;32;40;88;136;232] /\a=(ev+n2w j)%w) ->memory t a=memory s a) ->rjbL o ev rec s ->rjbL o ev rec t.
Proof.
intros Fe Gap Gl Kp(Ix&Bf&Ba).
split;[exact(Yfwj s t o ev rec Fe Gap Gl Kp Ix)|split].
- apply(Yjm s t ev);[rewrite Gl;reflexivity| |exact Bf].
intros i I;unfold Yj;apply Kp;right;right;exists i;split;[destruct I as[->|[->| ->]];cbn;tauto|reflexivity].
- unfold Y7,YaH in*;rewrite Gl;exact Ba.
Qed.
Lemma Yfwk {F}(x z o:state 64 F)ev rec a e r:Ywc[72;184]a e=true ->YH ev ->w2n rec+104<=w2n ev ->rjbL o ev rec x ->evaluate(panLang.Store a e,x)=(r,z) ->YaZ r ->rjbL o ev rec z.
Proof.
intros Sq Fe Gap Ix Run Flow.
pose proof Ix as((Sx&_) &_);pose proof(proj1(proj1 Sx))as Ev.
pose proof Fe as(Pf&Rf&_);change scratchEnd with 2965299200 in Rf.
assert(Off:forall i,i<=280 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply Yo;change(dimword 64)with 18446744073709551616;lia).
pose proof Run as E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval x a)as[[[dst]| |]|]eqn:A,(eval x e)as[v|]eqn:V;try(injection E as<- <-;cbn in Flow;contradiction).
destruct(mem_stores _ _ _ _)eqn:St in E;try(injection E as<- <-;cbn in Flow;contradiction).
injection E as<- _.
destruct(YBr _ _ _ x ev dst v Sq Ev A V)as(i&wv&In& -> & ->).
apply(rjbL_write x z o ev rec Fe Gap(proj2(Ybl _ _ _ _ Run)));[|exact Ix].
intros addr Aw;apply(proj2(proj2(YbS _ _ _ _ _ _ A V Run)));intro E0;subst addr.
destruct Aw as[Aw|[Aw|(j&J&E1)]]; [rewrite Off in Aw by(cbn in In;intuition lia);lia|rewrite Off in Aw by(cbn in In;intuition lia);cbn in In;intuition lia|apply(f_equal(@w2n 64))in E1;rewrite !Off in E1 by(cbn in In,J;intuition lia);cbn in In,J;intuition lia].
Qed.
Lemma YGx {F}(start x z o:state 64 F)site ev rec args p ls rt r:panSem.code start=Yi ->reached QG.entry_call start site x ->YN site(strlit "extend_memory")args ->mapped x ->YH ev ->w2n rec+104<=w2n ev ->rjbL o ev rec x ->QJ.entry_call x(strlit "extend_memory")args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(r,z) ->Yah r ->rjbL o ev rec z.
Proof.
intros Cs Root Here Mx Fe Gap((Sx&Ox) &Bf&Ba)Enter Body Fl.
assert(Fn:FLOOKUP Yi(strlit "extend_memory")=Some([(strlit "expand_by",One)],(Ydb,One)))by(vm_compute;reflexivity).
pose proof Enter as(vs&_&Found&_);pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Found)as ->.
set(u:=set_locals ls(dec_clock x))in*.
assert(Hit:reached QG.entry_call start Ydb u).
{ eapply reached_child;[exact Root|];destruct site;cbn[YN]in Here;try contradiction;destruct Here as[-> ->];econstructor;exact Enter. }
assert(Mu:mapped u)by exact Mx.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
exact(Yk2 _(YkB 4)Ydb ltac:(vm_compute;reflexivity)u z _(proj1 Mx)Body). }
destruct(Ysz start u Cs Hit)as(amount&Arg&Small).
destruct(Yqm u z ev rec amount rv Mu Fe Gap Ba Bf Sx Arg Small Body)as(Sz&Bz&Az&_&Hz&_).
split;[split;[exact Sz|]|exact(conj Bz Az)].
intros a A;rewrite(Hz a);[exact(Ox a A)|..].
+destruct A as([(off&L& ->)|Hi] &_);[rewrite Yo by(change(dimword 64)with 18446744073709551616;pose proof Fe as(_&Rf&_);change scratchEnd with 2965299200 in Rf;lia);lia|pose proof(YcS x ev rec Sx);lia].
+intro E;destruct A as([(off&L& ->)|Hi] &_);apply(f_equal(@w2n 64))in E;pose proof Fe as(Pf&Rf&_);change scratchEnd with 2965299200 in Rf;change(scratchStart<=w2n ev)in Pf;rewrite !Yo in E by(change(dimword 64)with 18446744073709551616;lia);lia.
+intro E;destruct A as([(off&L& ->)|Hi] &_);apply(f_equal(@w2n 64))in E;pose proof Fe as(Pf&Rf&_);change scratchEnd with 2965299200 in Rf;change(scratchStart<=w2n ev)in Pf;rewrite !Yo in E by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
  Theorem Yfwl {F}(start e y o:state 64 F)f0 ev rec r: (f0=guestFn_op_staticcall \/f0=guestFn_op_delegatecall) ->panSem.code start=Yi ->reached QG.entry_call start(Yh f0)e ->mapped e ->YH ev ->w2n rec+104<=w2n ev -> (forall site f args,Ydx Yic f=true ->f<>strlit "extend_memory" ->YN site f args ->YcQ(Ydz(Yh f0))e(rjbL o ev rec)site f args) ->rjbL o ev rec e ->evaluate(Ydz(Yh f0),e)=(r,y) ->YaZ r ->rjbL o ev rec y.
Proof.
intros Kind Cs Root M Fe Gap Writers Ie Run Flow.
set(Q:=rjbL o ev rec).
assert(T:forall x z,Yx z=Yx x ->memaddrs z=memaddrs x ->be z=be x ->Q x ->Q z)by(intros x z E _ _;exact(rjbL_data o x z ev rec E)).
assert(Check:Yjs Ynx(effect_function Ytc 5)(Ydz(Yh f0))=true)by(destruct Kind as[-> | ->];[exact(proj1 launch_prefix_checked)|exact(proj2 launch_prefix_checked)]).
refine(YBq _ e Q T _(YpQ _ _ Q T Ytc _ M 5)M Ynx _ _ Check e r y(reached_root _ _)Ie Run Flow).
- intros site f args B Here x p ls rt r0 z At Ix Enter Body Fl.
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof Ix as((Sx&Ox) &Bf&Ba).
pose proof(proj1(proj1 Sx))as Ev.
unfold Ytc in B;repeat rewrite orb_true_iff in B;destruct B as[[[[[Rd|Chg]|Cost]|Pop]|Mask]|Wr].
+assert(Ar:arithmetic_reader 5 f=true).
{ unfold YIG in Rd;apply YmZ in Rd;exact(proj1(forallb_forall _ _)launch_readers f Rd). }
exact(reader_invocation _ e Q f Ar T M site args Here x p ls rt r0 z At Ix Enter Body Fl).
+apply bool_decide_spec in Chg;subst f.
pose proof(YkR _ e o ev rec site(strlit "charge_gas")args M Fe Gap eq_refl Here x p ls rt r0 z At(proj1 Ix)Enter Body Fl)as Bz0.
destruct(Ywg _ e ev rec M Fe site(strlit "charge_gas")args(or_intror(or_introl eq_refl))Here x p ls rt r0 z At(conj Sx(conj Bf Ba))Enter Body Fl)as(_&Bz&Az).
exact(conj Bz0(conj Bz Az)).
+apply bool_decide_spec in Cost;subst f.
pose proof Enter as(vs&_&Found&_).
destruct r0 as[[| | | |rv|tag ex|evt]|];try contradiction.
*assert(Fn:FLOOKUP Yi(strlit "extend_memory_cost2")=Some( [(strlit "s1",Comb[One;One;One;One]);(strlit "n1",Comb[One;One;One;One]);(strlit "s2",Comb[One;One;One;One]);(strlit "n2",Comb[One;One;One;One])], (Yh guestFn_extend_memory_cost2,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Found)as Bq;subst p.
destruct(YSj(set_locals ls(dec_clock x))z ev(Y8(memory x)ev 32)rv(proj1 Mx)Ev(Ybs _ _ _)Body)as(Mf&Gf).
destruct(evaluate_invariants _ _ _ _ Body)as(D&_&B0&_).
apply(T x z);[unfold Yx;rewrite Mf,Gf;reflexivity|exact D|exact B0|exact Ix].
*change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
exact(YjZ(p,set_locals ls(dec_clock x))(proj1 Mx)(Ysq x _ args p ls rt(proj1 Mx)Enter(proj1 cost2_tags))_ _ Body ex eq_refl).
+apply bool_decide_spec in Pop;subst f.
pose proof(YkR _ e o ev rec site(strlit "stack_pop")args M Fe Gap eq_refl Here x p ls rt r0 z At(proj1 Ix)Enter Body Fl)as Bz0.
destruct(Ywg _ e ev rec M Fe site(strlit "stack_pop")args(or_introl eq_refl)Here x p ls rt r0 z At(conj Sx(conj Bf Ba))Enter Body Fl)as(_&Bz&Az).
exact(conj Bz0(conj Bz Az)).
+apply bool_decide_spec in Mask;subst f.
pose proof Enter as(vs&_&Found&_).
assert(Lg:=Found);rewrite(proj1 Mx)in Lg.
destruct r0 as[[| | | |v|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Fl;subst tag;exfalso;exact(YnQ 4(strlit "to_address_masked")ltac:(vm_compute;reflexivity)vs p ls rt Lg(set_locals ls(dec_clock x))z ex(proj1 Mx)Body). }
assert(Fn:FLOOKUP Yi(strlit "to_address_masked")=Some([(strlit "v",Comb[One;One;One;One])],(Yh guestFn_to_address_masked,One)))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Found)as ->.
pose proof Fe as(Pf&Rf&_);change scratchEnd with 2965299200 in Rf.
assert(Roof:w2n ev+280<=dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
destruct(Yxb(set_locals ls(dec_clock x))z ev v(proj1 Mx)Ev ltac:(lia)Body)as(Gl&Mem).
apply(rjbL_write x z o ev rec Fe Gap Gl);[|exact Ix].
assert(Off:forall i,i<=280 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply Yo;change(dimword 64)with 18446744073709551616;lia).
intros a[A|[A|(j&J& ->)]];apply Mem;[left;lia|right;lia|left;rewrite Off by(cbn in J;intuition lia);cbn in J;intuition lia].
+destruct(classic(f=strlit "extend_memory"))as[->|Ne];[|exact(Writers site f args Wr Ne Here x p ls rt r0 z At Ix Enter Body Fl)].
destruct(YgZ YgO _ _ _ _ _ _ _ _ Root At Here)as(site' &Root' &Here').
exact(YGx start x z o site' ev rec args p ls rt r0 Cs Root' Here' Mx Fe Gap Ix Enter Body Fl).
- intros q Sp x r0 z At Ix Body Fl;destruct q;try discriminate Sp.
exact(Yfwk x z o ev rec _ _ r0 Sp Fe Gap Ix Body Fl).
Qed.
Lemma YOh {F}(s t o:state 64 F)ev rec stmt fuel r:Yel(effect_function YcP fuel)stmt=true ->mapped s ->YH ev ->w2n rec+104<=w2n ev ->YdL o s ev rec ->evaluate(stmt,s)=(r,t) ->YaZ r ->YdL o t ev rec.
Proof.
intros Check M Fr Gap Qs Run Flow.
set(Q:=fun x=>YdL o x ev rec).
assert(Transfer:forall x y,Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->Q x ->Q y)by(intros x y E _ _ B;exact(Ysc o x y ev rec E B)).
assert(Calls:forall site f args,YcP f=true ->YN site f args ->YcQ stmt s Q site f args)by(intros site f args Se Here;exact(YkR stmt s o ev rec site f args M Fr Gap Se Here)).
exact(Yu9 stmt s Q Transfer _(YpQ stmt s Q Transfer YcP Calls M fuel)M stmt Check s r t(reached_root _ _)Qs Run Flow).
Qed.
  Theorem Yfwm {F}(start e t:state 64 F)f0 ev rec ret: (f0=guestFn_op_staticcall \/f0=guestFn_op_delegatecall) ->panSem.code start=Yi ->reached QG.entry_call start(Yh f0)e ->mapped e ->YH ev ->w2n rec+104<=w2n ev -> (forall site f args,Ydx Yic f=true ->f<>strlit "extend_memory" ->YN site f args ->YcQ(Ydz(Yh f0))e(rjbL e ev rec)site f args) ->YaB e ev rec ->Yad e ev ->Y7 e ->evaluate(Yh f0,e)=(Some(panSem.Return ret),t) ->exists en mid flag,reached(Yh f0)e(Yh guestFn_generic_call)en/\ evaluate(Yh guestFn_generic_call,en)=(Some(panSem.Return flag),mid) /\Ymy en/\ rjbL e ev rec en/\(flag=ValWord(n2w 1) ->Yl t=Yl mid) /\ (flag<>ValWord(n2w 1) ->YdL e t ev rec/\Yad t ev).
Proof.
intros Kind Cs Root M Fe Gap Writers Sx Bf Ba Run.
assert(K:exists op,(op=244 \/op=250) /\fst(Ylj(Yh f0))=fst(Ylj(Ypn op)))by(destruct Kind as[->| ->];[exists 250|exists 244];auto).
destruct K as(op&Op&Args).
assert(Cut:prefix_target YgO[] (Yh f0)=Some(DecCall(strlit "started")One(strlit "generic_call")(fst(Ylj(Yh f0)))QGa.after_started))by(destruct Kind as[->| ->];reflexivity).
destruct(YfQX op _ e t ret Op Args Cut M Run)as(pre&en&mid&flag&post&fin&Pre&Data&Inner&Call&Qg&One&Fp&Mp&Tail&End).
assert(Ie:rjbL e ev rec e)by(split;[exact(conj Sx(fun a _=>eq_refl))|exact(conj Bf Ba)]).
pose proof(Yfwl start e pre e f0 ev rec None Kind Cs Root M Fe Gap Writers Ie Pre Logic.I)as Ipre.
assert(Ien:rjbL e ev rec en)by exact(rjbL_data e pre en ev rec(eq_sym Data)Ipre).
exists en,mid,flag;split;[exact Inner|split;[exact Call|split;[exact Qg|split;[exact Ien|split;[exact One|]]]]].
intro Rej.
pose proof(path_mapped _ _ _ _ M Inner)as Men.
pose proof Ien as((Sen&Oen) &Ben&_).
destruct(Yfwi en mid ev rec flag Men Fe Gap Sen Call Rej)as(_&Bm).
assert(Im:YdL e mid ev rec)by(split;[exact(proj1 Bm)|intros a A;rewrite(proj2 Bm a A);exact(Oen a A)]).
assert(Ipost:YdL e post ev rec).
{ apply(Ysc e mid post ev rec);[|exact Im].
unfold Yx;rewrite(f_equal(@memory 64 F)Fp:memory post=memory mid),(f_equal(@globals 64 F)Fp:globals post=globals mid);reflexivity. }
pose proof(YOh post fin e ev rec QGa.after_started 1 _ started_tail_checked Mp Fe Gap Ipost Tail Logic.I)as Ifin.
destruct(YfQV en mid ev rec flag Men Fe(conj(proj1 Sen)Ben)Call Rej)as(_&Bmid).
assert(Bpost:Yjj post ev rec).
{ apply(Ytn mid post ev rec);[|exact Bmid].
unfold Yx;rewrite(f_equal(@memory 64 F)Fp:memory post=memory mid),(f_equal(@globals 64 F)Fp:globals post=globals mid);reflexivity. }
pose proof(Ys7 QGa.after_started post fin ev rec 1 _ started_tail_checked Mp Fe Bpost Tail Logic.I)as Bfin.
assert(Et:Yx t=Yx fin)by(unfold Yx;rewrite(f_equal(@memory 64 F)End:memory t=memory fin),(f_equal(@globals 64 F)End:globals t=globals fin);reflexivity).
split;[exact(Ysc e fin t ev rec Et Ifin)|exact(proj2(Ytn fin t ev rec Et Bfin))].
Qed.
Import QbDz QkI.
Local Opaque Yi guestAst evaluate dispatcher.
Import QfH.
Local Example refund_quiet_l:evm_free YeV Yqy=true.
Proof. vm_compute;reflexivity. Qed.
  Lemma Yfwn {F}(s t o:state 64 F)ev rec rv:mapped s ->YH ev ->w2n rec+104<=w2n ev ->YdL o s ev rec ->evaluate(YRO,s)=(Some(Exception evm_tag rv),t) ->YdL o t ev rec.
Proof.
intros M Fr Gap Is Run;rewrite reject_refund_shape in Run.
destruct(YGH(Yvj 64 "gas")_ s t rv(proj1 M)eq_refl Run)as(u&A&Rest).
destruct(YGH(Yvj 72 "reservoir")_ u t rv(proj1(YI _ _ _ _ A M))eq_refl Rest)as(v&B&End).
destruct(YGH Yqy _ v t rv(proj1(YI _ _ _ _ B(YI _ _ _ _ A M)))refund_quiet_l End)as(w&Cond&Push).
pose proof(Yfwe s u o ev rec(YfK(strlit "ev")64)(Op Add[Ybb(strlit "ev")64;Var Local(strlit "gas")])eq_refl Fr Gap Is A)as Iu.
pose proof(Yfwe u v o ev rec(YfK(strlit "ev")72)(Op Add[Ybb(strlit "ev")72;Var Local(strlit "reservoir")])eq_refl Fr Gap Iu B)as Iv.
pose proof(YI _ _ _ _ B(YI _ _ _ _ A M))as Mv.
pose proof(Yfwf v w o ev rec Mv Fr Gap Iv Cond)as Iw.
exact(Yfwg w t o ev rec _(YI _ _ _ _ Cond Mv)Fr Gap Iw Push eq_refl).
Qed.
Lemma Yfwo {F}(x y o:state 64 F)ev rec fp sp m:YH ev ->w2n rec+104<=w2n ev ->Y7 x ->FLOOKUP(globals x)(strlit "frame_mem_ptr")=Some(ValWord fp) ->FLOOKUP(globals x)(strlit "scratch_ptr")=Some(ValWord sp) ->w2n fp<=w2n m ->w2n m<=w2n sp ->w2n sp<=w2n rec ->globals y=globals x|+ (strlit "scratch_ptr",ValWord m) -> (forall a,w2n a<w2n fp \/w2n sp<=w2n a ->memory y a=memory x a) ->YdL o x ev rec ->YdL o y ev rec.
Proof.
intros Fr Gap Ga Fp Sp Lo Hi SpR G Keep(Sx&Ox).
pose proof Fr as(Pf&Roof&_);change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n ev)in Pf.
destruct Ga as(hp&fp' &sp' & (Hpg&Fpg&Spg) & (HpLo&HpHi&FpLo&FS&SpHi&_)).
rewrite Fp in Fpg;injection Fpg as<-;rewrite Sp in Spg;injection Spg as<-.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply Yo;change(dimword 64)with 18446744073709551616;lia).
pose proof(YcS x ev rec Sx)as Rlo.
assert(Ro:forall i,i<64 ->w2n(rec+n2w i)%w=w2n rec+i)by(intros i I;apply Yo;change(dimword 64)with 18446744073709551616;lia).
assert(Hk:forall a,w2n sp<=w2n a ->memory y a=memory x a)by(intros a A;apply Keep;right;exact A).
assert(Kev:forall i,i<=232 ->memory y(ev+n2w i)%w=memory x(ev+n2w i)%w)by(intros i I;apply Hk;rewrite Off by lia;lia).
assert(Krec:forall i,i<64 ->memory y(rec+n2w i)%w=memory x(rec+n2w i)%w)by(intros i I;apply Hk;rewrite Ro by lia;lia).
assert(Gk:forall k,k<>strlit "scratch_ptr" ->FLOOKUP(globals y)k=FLOOKUP(globals x)k).
{ intros k Nk;rewrite G,FLOOKUP_UPDATE;destruct(decide _)as[Eq|_];[contradiction Nk;exact(eq_sym Eq)|reflexivity]. }
assert(Sm:FLOOKUP(globals y)(strlit "scratch_ptr")=Some(ValWord m)).
{ rewrite G,FLOOKUP_UPDATE;destruct(decide _)as[_|Ne];[reflexivity|contradiction Ne;reflexivity]. }
pose proof Sx as((E&Cur&Em&Plc) &Bk&Rc).
assert(Ev':YE y ev)by(unfold YE in*;rewrite Gk by discriminate;exact E).
assert(Cur':FLOOKUP(globals y)(strlit "cur_cont")=Some(ValWord rec))by(rewrite Gk by discriminate;exact Cur).
split.
{ split;[split;[exact Ev'|split;[exact Cur'|split;[unfold empty_word in*;rewrite Gk by discriminate;exact Em|]]]|split].
- destruct Plc as(b&h&c&fp2&top&Bb&H&C&Size&Limit&Floor&Fit&Top&Fpp&Lo2&Order&End).
rewrite Fp in Fpp;injection Fpp as<-.
exists b,h,c,fp,m;unfold Yj in*;rewrite !Kev by lia;rewrite(Gk(strlit "frame_mem_ptr"))by discriminate;rewrite Sm.
repeat split;try assumption;try reflexivity;lia.
- destruct Bk as(base&cap&top' &B8&C232&T&TR&Side).
exists base,cap,m;unfold Yj in*;rewrite !Kev by lia;repeat split;try assumption;lia.
- destruct Rc as(e' &r' &A&C&Fe&Lr&Gr&V).
unfold YE in A,E;rewrite E in A;injection A as<-;rewrite Cur in C;injection C as<-.
exists ev,rec;split;[exact Ev'|split;[exact Cur'|split;[exact Fe|split;[exact Lr|split;[exact Gr|]]]]].
destruct V as[V|V];[left;unfold Yj in*;rewrite Krec by lia;exact V|right;unfold Y8 in*;rewrite !Krec by lia;exact V]. }
intros a A;rewrite Hk;[exact(Ox a A)|].
destruct A as([(off&L& ->)|Hh] &_);[rewrite Ro by lia;lia|lia].
Qed.
Import QT QN Qam QU QQ QZ Qao Qa3 QnV QaM QaH Qa6 QaZ Qsp QBY Qld QsO QaN Qcz Qaj Ql5 Qbn Qa4 Qax Qlm Qak Quc Qac Qas Qbv Qcq Qaa QbL Qox QG QJ QFy QqG.
Import MessageFields QaG.
Import QTF QkV QzU QfH QbE1 QjN QrA QdY.
Local Opaque Yi guestAst evaluate dispatcher.
Lemma Yfwp {F}(s t o:state 64 F)ev rec err:mapped s ->YH ev ->w2n rec+104<=w2n ev ->Y7 s ->child_arena s rec ->YdL o s ev rec ->evaluate(snd Yyt,s)=(Some(Exception evm_tag err),t) ->YdL o t ev rec.
Proof.
intros M Fr Gap Ga Ar Is Run.
assert(Tr:forall x y,Yx y=Yx x ->YdL o x ev rec ->YdL o y ev rec)by(intros x y E;exact(Ysc o x y ev rec E)).
destruct(YEy _ _ _ QFy.child_binding_cut _ _ _ _ _ _(reached_root _ s)Run)as[Early|(v&last&Path&Here&Bind)].
{ exact(Tr s t(Ygj _(@Yd3E F)_ child_prefix_is_read_only s t _(proj1 M)Early)Is). }
destruct(Ykm _ _ _ _ _ Path _ _ Bind)as(z&Back&Exit);rewrite Run in Back;injection Back as<-.
destruct(YfM _ _ _ _ _ Path)as(w&Prefix&Data).
pose proof(Ygj _(@Yd3E F)_ child_prefix_is_read_only s w None(proj1 M)Prefix)as Keep0.
pose proof(path_mapped _ _ _ _ M Here)as Mv.
assert(MGv:Yx v=Yx s)by exact(eq_trans(eq_sym Data)Keep0).
assert(Iv:YdL o v ev rec)by exact(Tr s v MGv Is).
assert(Cv:code v=Yi)by(rewrite(Ymf _ _ _ _ Here);exact(proj1 M)).
unfold child_msg_site,Ybm in Bind,Here;rewrite Yap0 in Bind,Here.
assert(Avoid:@YbNh F(strlit "child_message")).
{ intros vs p ls rt Look x y ex Code Bad;destruct(YKv x vs p ls rt Look)as(-> &_).
exact(YjZ(Yh guestFn_child_message,x)Code ltac:(vm_compute;reflexivity)_ _ Bad ex eq_refl). }
destruct(Yd68 true _ _ _ _(strlit "cm")One(strlit "child_message")Yaoz launch_tail err Cv Avoid Here Bind)as(vs&b&ls&rt&val&mid&fin&Args&Look&R&Body&Launch&Tail&End).
rewrite Cv in Look;destruct(YKv(dec_clock v)vs b ls rt Look)as(-> &gas&bank&Typed).
destruct Ar as(fp&sp&Fp&Sp&Ofs).
assert(Gv:globals v=globals s)by exact(f_equal snd MGv).
assert(Fpv:FLOOKUP(globals v)(strlit "frame_mem_ptr")=Some(ValWord fp))by(rewrite Gv;exact Fp).
assert(Spv:FLOOKUP(globals v)(strlit "scratch_ptr")=Some(ValWord sp))by(rewrite Gv;exact Sp).
destruct(YSf(set_locals ls(dec_clock v))mid fp sp val Cv Spv Fpv ltac:(lia)Body)as(m& -> &Lo&Hi&Gm).
destruct(YXU(set_locals ls(dec_clock v))mid fp sp gas bank(ValWord m)Cv Spv Fpv ltac:(lia)Typed Body)as(region&Rlo&Rhi&Outside).
lazymatch type of Tail with evaluate(_,?u)=_=>set(site:=u)in*end.
assert(Cm:Ya site(strlit "cm")m)by(unfold site,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Cs:code site=Yi)by(rewrite(Ymf _ _ _ _ Launch);exact(proj1 M)).
pose proof(YfQc site fin m err Cs Cm Tail)as Same.
assert(Isite:YdL o site ev rec).
{ apply(Yfwo v site o ev rec fp sp m Fr Gap); [unfold Y7,YaH in*;rewrite Gv;exact Ga|exact Fpv|exact Spv|exact Lo|lia|lia|exact Gm| |exact Iv].
intros a A;apply Outside;unfold Yx2;lia. }
pose proof(Tr site fin Same Isite)as Ifin.
pose proof(eq_trans Exit End)as SF.
apply(Tr fin t);[|exact Ifin].
unfold Yx;rewrite(f_equal(@memory 64 F)SF:memory t=memory fin),(f_equal(@globals 64 F)SF:globals t=globals fin);reflexivity.
Qed.
  Lemma Yfwq {F}(s t:state 64 F)ev rec err:mapped s ->YH ev ->w2n rec+104<=w2n ev ->Y7 s ->child_arena s rec ->YaB s ev rec ->evaluate(Ybm,s)=(Some(Exception evm_tag err),t) ->YdL s t ev rec.
Proof.
intros M Fr Gap Ga Ar Sx Run.
pose proof Sx as((Ev&Cur& (empty&Empty) &_) &_).
destruct(YfQZ s t ev empty err(proj1 M)Ev Empty Run)as(u&last&branch&Cases&At&Branch&End&Gl&Mem).
pose proof(path_mapped _ _ _ _ M At)as Mu.
assert(Iu:YdL s u ev rec).
{ apply(Yfwd s u s ev rec Fr Gap Gl);[|exact(conj Sx(fun a _=>eq_refl))].
intros addr Away;apply Mem;intros i In;apply Away;cbn[Ykb List.In]in*;tauto. }
assert(Il:YdL s last ev rec).
{ destruct Cases as[-> | ->].
- exact(Yfwn u last s ev rec err Mu Fr Gap Iu Branch).
- apply(Yfwp u last s ev rec err Mu Fr Gap);[| |exact Iu|exact Branch].
+unfold Y7,YaH in*;rewrite Gl;exact Ga.
+unfold child_arena in*;rewrite Gl;exact Ar. }
apply(Ysc s last t ev rec);[|exact Il].
unfold Yx;rewrite(f_equal(@memory 64 F)End:memory t=memory last),(f_equal(@globals 64 F)End:globals t=globals last);reflexivity.
Qed.
Import QbHt QbDy.
Local Opaque Yi guestAst evaluate dispatcher.
  Theorem Yfwr {F}(start e t:state 64 F)f0 ev rec exn: (f0=guestFn_op_staticcall \/f0=guestFn_op_delegatecall) ->panSem.code start=Yi ->reached QG.entry_call start(Yh f0)e ->mapped e ->YH ev ->w2n rec+104<=w2n ev -> (forall site f args,Ydx Yic f=true ->f<>strlit "extend_memory" ->YN site f args ->YcQ(Ydz(Yh f0))e(rjbL e ev rec)site f args) ->YaB e ev rec ->Yad e ev ->Y7 e ->evaluate(Yh f0,e)=(Some(Exception(strlit "EvmErr")exn),t) ->YdL e t ev rec/\Yjj t ev rec.
Proof.
intros Kind Cs Root M Fe Gap Writers Sx Bf Ba Run.
assert(K:exists op,(op=244 \/op=250) /\fst(Ylj(Yh f0))=fst(Ylj(Ypn op)))by(destruct Kind as[->| ->];[exists 250|exists 244];auto).
destruct K as(op&Op&Args).
assert(Cut:prefix_target YgO[] (Yh f0)=Some(DecCall(strlit "started")One(strlit "generic_call")(fst(Ylj(Yh f0)))QGa.after_started))by(destruct Kind as[->| ->];reflexivity).
assert(Ie:rjbL e ev rec e)by(split;[exact(conj Sx(fun a _=>eq_refl))|exact(conj Bf Ba)]).
destruct(YfQY op _ e t exn Op Args Cut M Run)as[Early|(pre&en&mid&Prefix&Data&Inner&_&Throw&End)].
- destruct(Yfwl start e t e f0 ev rec _ Kind Cs Root M Fe Gap Writers Ie Early eq_refl)as(Bw&Bt&_).
exact(conj Bw(conj(proj1(proj1 Bw))Bt)).
- pose proof(Yfwl start e pre e f0 ev rec None Kind Cs Root M Fe Gap Writers Ie Prefix Logic.I)as Ipre.
pose proof(rjbL_data e pre en ev rec(eq_sym Data)Ipre)as Ien.
destruct Ien as((Sen&Oen) &Ben&Aen).
assert(Ca:child_arena en rec).
{ destruct Aen as(hp&fp&sp& (_&Fp&Sp) & (_&_&_&Le&_)).
destruct(proj1(proj2 Sen))as(base&cap&top&_&_&Top&TR&_).
rewrite Sp in Top;injection Top as<-.
exists fp,sp;split;[exact Fp|split;[exact Sp|lia]]. }
pose proof(path_mapped _ _ _ _ M Inner)as Men.
pose proof(Yfwq en mid ev rec exn Men Fe Gap Aen Ca Sen Throw)as(Sm&Om).
pose proof(Yfdb en mid ev rec exn Men Fe(conj(proj1 Sen)Ben)Throw)as Bm.
assert(Et:Yx t=Yx mid)by exact(f_equal(@Yx F)End).
split.
+apply(Ysc e mid t ev rec Et);split;[exact Sm|intros a A;rewrite(Om a A);exact(Oen a A)].
+exact(Ytn mid t ev rec Et Bm).
Qed.
End Qqf.
Module Qkt.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaB QT QN QU Qao Qab QdP QZ.
Import asm.
Import QlW QQ QaR QfC Qqm QJ.
Import alignment.
Import Qbb QU Qaz Qao QZ Qa6 Qaa QaB QN QT Qnr QQ.
Import Parameters SourceSemantics.
Import QaZ.
Import QQ Qab Q2b Qac QPh.
Import SourceAllocation.
Import QD2 QbF Qa3 QbZ.
Import QT QN QU Qcd Qbd QaP Qao Qaa QZ Qer QaI FrameIterationWork QJ Qab.
Import Parameters.
Import Qbs QZ QfK Qak Qaq QDw Qa3.
Import QeR Ql5 QbF QUR QkI.
Import ProtectedGlobal QAF.
Import QhC QdY Qas QAk.
Import Qcd QDn Qlf QeN Qbf QbD QQ QBu Qaz QiQ SiteTracker Qbm Qaj QOi QlQ Qgi QtQ Qom.
Import Qaa QbI Qfd Qac QmF Qwf QbZ.
Import SourceSemantics.
Import Qgi Qab QbDx Q6L Qbv QbDw Qcq QfK QrA QOi QlQ QaD.
Import QAF QdY Qas QbI QBu QjG Qqn QgP QkW Qbf QfH QlN Qcd Qfd QbD Qbb SiteTracker.
Import QGa QaN.
Import QnV Qbp Qak.
Import QOi QbHt Qzr QBu QaN Qcd QfH QeN Q1B.
Import QlW QjF Q6L Qau Qa7.
Import QDw QPa Qkh Qbr QG QaR Qa5.
Import Qbm.
Import Qao QZ Qab.
Import QaP Qa6 Qj5 ProtectedGlobal QU Qcq.
Import Qaa Qaz.
Import QBm MessageFields.
Import QbO Qxp Qjt Qjd QjS QN QT QJ Qac Qaq QEO Ql5.
Import QD2 Q2b QkI QRx Qwf Qbv QtQ Qbb QQ QbZ.
Import Qgi FrameIterationWork QlQ.
Import QAk QbF QbF3 Qng QPW QjG QbD QbI Qas.
Import Qa3 QbF4 QsP QaD QTF QlN Qaj Qbf Qcz QjN QSL QDn QbDx Qqf QDV QbDw Qpa QdY QrA QaB QaZ.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate dispatcher.
  Theorem Yfws {F}(start e y o:state 64 F)ev rec r:panSem.code start=Yi ->reached QG.entry_call start(Yh guestFn_op_callcode)e ->mapped e ->YH ev ->w2n rec+104<=w2n ev -> (forall site f args,(Ydx Yic f||bool_decide(f=strlit "get_account"))=true ->f<>strlit "extend_memory" ->YN site f args ->YcQ(before_mark Yb4(Yh guestFn_op_callcode))e(rjbL o ev rec)site f args) ->rjbL o ev rec e ->evaluate(before_mark Yb4(Yh guestFn_op_callcode),e)=(r,y) ->YaZ r ->rjbL o ev rec y.
Proof.
intros Cs Root M Fe Gap Writers Ie Run Flow.
set(Q:=rjbL o ev rec).
assert(T:forall x z,Yx z=Yx x ->memaddrs z=memaddrs x ->be z=be x ->Q x ->Q z)by(intros x z E _ _;exact(rjbL_data o x z ev rec E)).
assert(Check:Yjs Ynx(effect_function cc_bnd 5)(before_mark Yb4(Yh guestFn_op_callcode))=true)by exact cc_prefix_checked.
refine(YBq _ e Q T _(YpQ _ _ Q T cc_bnd _ M 5)M Ynx _ _ Check e r y(reached_root _ _)Ie Run Flow).
- intros site f args B Here x p ls rt r0 z At Ix Enter Body Fl.
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof Ix as((Sx&Ox) &Bf&Ba).
pose proof(proj1(proj1 Sx))as Ev.
unfold cc_bnd,Ytc in B;repeat rewrite orb_true_iff in B;destruct B as[[[[[[[[Rd|Chg]|Cost]|Pop]|Mask]|Wr]|Zr]|Lt]|Ga].
+assert(Ar:arithmetic_reader 5 f=true).
{ unfold YIG in Rd;apply YmZ in Rd;exact(proj1(forallb_forall _ _)launch_readers f Rd). }
exact(reader_invocation _ e Q f Ar T M site args Here x p ls rt r0 z At Ix Enter Body Fl).
+apply bool_decide_spec in Chg;subst f.
pose proof(YkR _ e o ev rec site(strlit "charge_gas")args M Fe Gap eq_refl Here x p ls rt r0 z At(proj1 Ix)Enter Body Fl)as Bz0.
destruct(Ywg _ e ev rec M Fe site(strlit "charge_gas")args(or_intror(or_introl eq_refl))Here x p ls rt r0 z At(conj Sx(conj Bf Ba))Enter Body Fl)as(_&Bz&Az).
exact(conj Bz0(conj Bz Az)).
+apply bool_decide_spec in Cost;subst f.
pose proof Enter as(vs&_&Found&_).
destruct r0 as[[| | | |rv|tag ex|evt]|];try contradiction.
*assert(Fn:FLOOKUP Yi(strlit "extend_memory_cost2")=Some( [(strlit "s1",Comb[One;One;One;One]);(strlit "n1",Comb[One;One;One;One]);(strlit "s2",Comb[One;One;One;One]);(strlit "n2",Comb[One;One;One;One])], (Yh guestFn_extend_memory_cost2,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Found)as Bq;subst p.
destruct(YSj(set_locals ls(dec_clock x))z ev(Y8(memory x)ev 32)rv(proj1 Mx)Ev(Ybs _ _ _)Body)as(Mf&Gf).
destruct(evaluate_invariants _ _ _ _ Body)as(D&_&B0&_).
apply(T x z);[unfold Yx;rewrite Mf,Gf;reflexivity|exact D|exact B0|exact Ix].
*change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
exact(YjZ(p,set_locals ls(dec_clock x))(proj1 Mx)(Ysq x _ args p ls rt(proj1 Mx)Enter(proj1 cost2_tags))_ _ Body ex eq_refl).
+apply bool_decide_spec in Pop;subst f.
pose proof(YkR _ e o ev rec site(strlit "stack_pop")args M Fe Gap eq_refl Here x p ls rt r0 z At(proj1 Ix)Enter Body Fl)as Bz0.
destruct(Ywg _ e ev rec M Fe site(strlit "stack_pop")args(or_introl eq_refl)Here x p ls rt r0 z At(conj Sx(conj Bf Ba))Enter Body Fl)as(_&Bz&Az).
exact(conj Bz0(conj Bz Az)).
+apply bool_decide_spec in Mask;subst f.
pose proof Enter as(vs&_&Found&_).
assert(Lg:=Found);rewrite(proj1 Mx)in Lg.
destruct r0 as[[| | | |v|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Fl;subst tag;exfalso;exact(YnQ 4(strlit "to_address_masked")ltac:(vm_compute;reflexivity)vs p ls rt Lg(set_locals ls(dec_clock x))z ex(proj1 Mx)Body). }
assert(Fn:FLOOKUP Yi(strlit "to_address_masked")=Some([(strlit "v",Comb[One;One;One;One])],(Yh guestFn_to_address_masked,One)))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Found)as ->.
pose proof Fe as(Pf&Rf&_);change scratchEnd with 2965299200 in Rf.
assert(Roof:w2n ev+280<=dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
destruct(Yxb(set_locals ls(dec_clock x))z ev v(proj1 Mx)Ev ltac:(lia)Body)as(Gl&Mem).
apply(rjbL_write x z o ev rec Fe Gap Gl);[|exact Ix].
assert(Off:forall i,i<=280 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply Yo;change(dimword 64)with 18446744073709551616;lia).
intros a[A|[A|(j&J& ->)]];apply Mem;[left;lia|right;lia|left;rewrite Off by(cbn in J;intuition lia);cbn in J;intuition lia].
+destruct(classic(f=strlit "extend_memory"))as[->|Ne];[|exact(Writers site f args ltac:(rewrite Wr;reflexivity)Ne Here x p ls rt r0 z At Ix Enter Body Fl)].
destruct(YgZ Yb4 _ _ _ _ _ _ _ _ Root At Here)as(site' &Root' &Here').
exact(YGx start x z o site' ev rec args p ls rt r0 Cs Root' Here' Mx Fe Gap Ix Enter Body Fl).
+apply bool_decide_spec in Zr;subst f.
assert(Az:arithmetic_reader 5(strlit "u256_is_zero")=true)by(vm_compute;reflexivity).
exact(reader_invocation _ e Q(strlit "u256_is_zero")Az T M site args Here x p ls rt r0 z At Ix Enter Body Fl).
+apply bool_decide_spec in Lt;subst f.
assert(Al:arithmetic_reader 5(strlit "u256_lt")=true)by(vm_compute;reflexivity).
exact(reader_invocation _ e Q(strlit "u256_lt")Al T M site args Here x p ls rt r0 z At Ix Enter Body Fl).
+apply bool_decide_spec in Ga;subst f.
assert(Wg:(Ydx Yic(strlit "get_account") ||bool_decide(strlit "get_account"=strlit "get_account"))=true)by(rewrite Bool.orb_true_iff;right;apply bool_decide_spec;reflexivity).
exact(Writers site(strlit "get_account")args Wg ltac:(discriminate)Here x p ls rt r0 z At Ix Enter Body Fl).
- intros q Sp x r0 z At Ix Body Fl;destruct q;try discriminate Sp.
exact(Yfwk x z o ev rec _ _ r0 Sp Fe Gap Ix Body Fl).
Qed.
Definition qbb {F}(o:state 64 F)ev rec(x:state 64 F):=YdL o x ev rec/\Yad x ev.
  Lemma Yfwt {F}(x z o:state 64 F)ev rec:mapped x ->YH ev ->w2n rec+104<=w2n ev ->qbb o ev rec x ->evaluate(panLang.Call(Some(None,None))(strlit "set_retdata")[Var Local(strlit "empty");panLang.Const(n2w 0)],x)=(None,z) ->qbb o ev rec z.
Proof.
intros Mx Fe Gap((Sx&Ox) &Bx)Run.
pose proof(proj1 Sx)as(Ev&Cur& (empty&Empty) &_).
assert(NR:Qaz.normal_or_return(@None(result 64)))by(cbn;auto).
destruct(YbM _ _ x z None Run NR)as(vs&p&ls&sh&out&u&Args&Look&Body&_& ->).
cbn[extra.OPT_MMAP eval]in Args.
destruct(FLOOKUP(locals x)(strlit "empty"))as[ve|]eqn:Le;[|discriminate Args].
injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "set_retdata")=Some([(strlit "p",One);(strlit "n",One)],(Yh guestFn_set_retdata,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 Mx),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Body with evaluate(_,?entry)=_=>destruct(Y9k entry u ev empty out ltac:(unfold Ya;cbn[set_locals locals];vm_compute;reflexivity)Ev Empty Body)as(G&Keep)end.
split.
- apply(Yfwd x(set_locals(locals x)u)o ev rec Fe Gap G);[|exact(conj Sx Ox)].
intros a Away;apply Keep;intros i In;apply Away;cbn[Ykb List.In]in*;tauto.
- apply(Yjm x(set_locals(locals x)u)ev);[change(FLOOKUP(globals u)(strlit "frame_mem_ptr")=FLOOKUP(globals x)(strlit "frame_mem_ptr"));rewrite G;reflexivity| |exact Bx].
pose proof Fe as(Pf&Roof&_);change scratchEnd with 2965299200 in Roof.
intros i I;unfold Yj;change(memory u(ev+n2w i)%w=memory x(ev+n2w i)%w);apply Keep;intros j J E.
apply(f_equal(@w2n 64))in E;rewrite !Yo in E by(unfold Ynv in I;cbn in J,I;change(dimword 64)with 18446744073709551616;intuition lia).
unfold Ynv in I;cbn in J,I;intuition lia.
Qed.
  Lemma Yfwu {F}(s t o:state 64 F)ev rec:mapped s ->YH ev ->w2n rec+104<=w2n ev ->qbb o ev rec s ->evaluate(YzV,s)=(None,t) ->qbb o ev rec t.
Proof.
intros M Fe Gap(Bs&Bf)Run.
change YzV with(Seq(match YzV with Seq a _=>a|_=>panLang.Skip end)(match YzV with Seq _ b=>b|_=>panLang.Skip end))in Run.
destruct(Ya1 _ _ _ _ Run)as(m1&Push&Rest).
assert(Ck1:Yel(effect_function YcP 1)(match YzV with Seq a _=>a|_=>panLang.Skip end)=true)by(vm_compute;reflexivity).
pose proof(YOh s m1 o ev rec _ 1 None Ck1 M Fe Gap Bs Push Logic.I)as Bm1.
pose proof(Ys7 _ s m1 ev rec 1 None Ck1 M Fe(conj(proj1(proj1 Bs))Bf)Push Logic.I)as Wm1.
pose proof(YI _ _ _ _ Push M)as M1.
change(match YzV with Seq _ b=>b|_=>panLang.Skip end)with(Dec(strlit "empty")One(Var Global(strlit "evm_empty")) (Seq(panLang.Call(Some(None,None))(strlit "set_retdata")[Var Local(strlit "empty");panLang.Const(n2w 0)]) (Seq(match YzV with Seq _(Dec _ _ _(Seq _(Seq a _)))=>a|_=>panLang.Skip end)(match YzV with Seq _(Dec _ _ _(Seq _(Seq _ b)))=>b|_=>panLang.Skip end))))in Rest.
destruct(YdV _ _ _ _ _ _ Rest)as(v&u&V&Eu& ->).
set(d:=set_var(strlit "empty")v m1)in*.
destruct(Ya1 _ _ _ _ Eu)as(m2&Rc&Stores).
assert(Qd:qbb o ev rec d)by exact(conj Bm1(proj2 Wm1)).
pose proof(Yfwt d m2 o ev rec M1 Fe Gap Qd Rc)as Q2.
pose proof(YI _ _ _ _ Rc M1)as M2.
destruct(Ya1 _ _ _ _ Stores)as(m3&St1&St2).
assert(W1:Ywc Ykb(match YzV with Seq _(Dec _ _ _(Seq _(Seq a _)))=>match a with panLang.Store x _=>x|_=>panLang.Const(n2w 0)end|_=>panLang.Const(n2w 0)end) (match YzV with Seq _(Dec _ _ _(Seq _(Seq a _)))=>match a with panLang.Store _ y=>y|_=>panLang.Const(n2w 0)end|_=>panLang.Const(n2w 0)end)=true)by(vm_compute;reflexivity).
assert(W2:Ywc Ykb(match YzV with Seq _(Dec _ _ _(Seq _(Seq _ b)))=>match b with panLang.Store x _=>x|_=>panLang.Const(n2w 0)end|_=>panLang.Const(n2w 0)end) (match YzV with Seq _(Dec _ _ _(Seq _(Seq _ b)))=>match b with panLang.Store _ y=>y|_=>panLang.Const(n2w 0)end|_=>panLang.Const(n2w 0)end)=true)by(vm_compute;reflexivity).
change(match YzV with Seq _(Dec _ _ _(Seq _(Seq a _)))=>a|_=>panLang.Skip end)with(panLang.Store(match YzV with Seq _(Dec _ _ _(Seq _(Seq a _)))=>match a with panLang.Store x _=>x|_=>panLang.Const(n2w 0)end|_=>panLang.Const(n2w 0)end) (match YzV with Seq _(Dec _ _ _(Seq _(Seq a _)))=>match a with panLang.Store _ y=>y|_=>panLang.Const(n2w 0)end|_=>panLang.Const(n2w 0)end))in St1.
change(match YzV with Seq _(Dec _ _ _(Seq _(Seq _ b)))=>b|_=>panLang.Skip end)with(panLang.Store(match YzV with Seq _(Dec _ _ _(Seq _(Seq _ b)))=>match b with panLang.Store x _=>x|_=>panLang.Const(n2w 0)end|_=>panLang.Const(n2w 0)end) (match YzV with Seq _(Dec _ _ _(Seq _(Seq _ b)))=>match b with panLang.Store _ y=>y|_=>panLang.Const(n2w 0)end|_=>panLang.Const(n2w 0)end))in St2.
destruct Q2 as(B2&P2).
pose proof(Yfwe m2 m3 o ev rec _ _ W1 Fe Gap B2 St1)as B3.
pose proof(YfQS m2 m3 ev rec _ _ W1 Fe(conj(proj1(proj1 B2))P2)St1)as P3.
pose proof(Yfwe m3 _ o ev rec _ _ W2 Fe Gap B3 St2)as B4.
pose proof(YfQS m3 _ ev rec _ _ W2 Fe P3 St2)as P4.
assert(E:Yx(YcU m1 u(strlit "empty"))=Yx u)by reflexivity.
split;[exact(Ysc o u _ ev rec E B4)|exact(proj2(Ytn u _ ev rec E P4))].
Qed.
  Lemma Yfwv {F}(s t o:state 64 F)ev rec ex:mapped s ->YH ev ->w2n rec+104<=w2n ev ->qbb o ev rec s ->evaluate(YzV,s)=(Some(Exception evm_tag ex),t) ->qbb o ev rec t.
Proof.
intros M Fe Gap(Bs&Bf)Run.
change YzV with(Seq(match YzV with Seq a _=>a|_=>panLang.Skip end)(match YzV with Seq _ b=>b|_=>panLang.Skip end))in Run.
assert(Ck1:Yel(effect_function YcP 1)(match YzV with Seq a _=>a|_=>panLang.Skip end)=true)by(vm_compute;reflexivity).
destruct(seq_split _ _ _ _ _ Run)as[(m&Push&Rest)|(_&Push)].
- exfalso.
assert(Ck:evm_error_free(evm_safe_callee 16)(match YzV with Seq _ b=>b|_=>panLang.Skip end)=true)by(vm_compute;reflexivity).
exact(YA0 _(YnQ 16)_ Ck m t ex(proj1(YI _ _ _ _ Push M))Rest).
- split;[exact(YOh s t o ev rec _ 1 _ Ck1 M Fe Gap Bs Push eq_refl)|].
exact(proj2(Ys7 _ s t ev rec 1 _ Ck1 M Fe(conj(proj1(proj1 Bs))Bf)Push eq_refl)).
Qed.
  Theorem Yfww {F}(start e t:state 64 F)ev rec ret:panSem.code start=Yi ->reached QG.entry_call start(Yh guestFn_op_callcode)e ->mapped e ->YH ev ->w2n rec+104<=w2n ev -> (forall site f args,(Ydx Yic f||bool_decide(f=strlit "get_account"))=true ->f<>strlit "extend_memory" ->YN site f args ->YcQ(before_mark Yb4(Yh guestFn_op_callcode))e(rjbL e ev rec)site f args) ->YaB e ev rec ->Yad e ev ->Y7 e ->evaluate(Yh guestFn_op_callcode,e)=(Some(panSem.Return ret),t) -> (YdL e t ev rec/\Yad t ev) \/ (exists en mid,reached(Yh guestFn_op_callcode)e(Yh guestFn_generic_call)en/\ evaluate(Yh guestFn_generic_call,en)=(Some(panSem.Return(ValWord(n2w 1))),mid) /\Yl t=Yl mid).
Proof.
intros Cs Root M Fe Gap Writers Sx Bf Ba Run.
destruct cc_cut as(Cut0&Sh&FT).
destruct(Yg9 _ _ _ _ Cut0 _ _ _ _ _(reached_root _ e)Run)as(u&last&Path&Site&_&Bind).
destruct(Ykm _ _ _ _ _ Path _ _ Bind)as(z&Back&Exit);rewrite Run in Back;injection Back as<-.
destruct(YfM _ _ _ _ _ Path)as(pre&Exec&Data).
assert(Ie:rjbL e ev rec e)by(split;[exact(conj Sx(fun a _=>eq_refl))|exact(conj Bf Ba)]).
pose proof(Yfws start e pre e ev rec None Cs Root M Fe Gap Writers Ie Exec Logic.I)as Ipre.
pose proof(rjbL_data e pre u ev rec(eq_sym Data)Ipre)as Iu.
pose proof(path_mapped _ _ _ _ M Site)as Mu.
rewrite Sh in Bind,Site.
destruct(YaE _ _ _ _ _ FT Bind)as(m&IfRun&TailRun).
pose proof(reached_child _ _ _ _ _ _ Site(seq_left_run _ _ _))as SiteIf.
pose proof(reached_child _ _ _ _ _ _ Site(seq_right_run _ _ _ _ IfRun))as SiteT.
pose proof(path_mapped _ _ _ _ M SiteT)as Mm.
rewrite cc_tail_shape in TailRun.
assert(Tail:qbb e ev rec m ->YdL e t ev rec/\Yad t ev).
{ intros(Bm&Pm).
pose proof(YOh m last e ev rec QGa.after_started 1 _ started_tail_checked Mm Fe Gap Bm TailRun Logic.I)as Bl.
pose proof(Ys7 QGa.after_started m last ev rec 1 _ started_tail_checked Mm Fe(conj(proj1(proj1 Bm))Pm)TailRun Logic.I)as Pl.
assert(Et:Yx t=Yx last)by exact(f_equal(@Yx F)Exit).
exact(conj(Ysc e last t ev rec Et Bl)(proj2(Ytn last t ev rec Et Pl))). }
rewrite evaluate_eqn in IfRun;cbn[evaluate_body]in IfRun.
destruct(eval u YAv)as[[[w]| |]|]eqn:G;try discriminate IfRun.
pose proof(reached_child _ _ _ _ _ _ SiteIf(branch_run _ _ _ _ _ G))as SiteB.
destruct(negb(bool_decide(w=n2w 0)))in IfRun,SiteB.
- left;exact(Tail(Yfwu u m e ev rec Mu Fe Gap(conj(proj1 Iu)(proj1(proj2 Iu)))IfRun)).
- destruct(YfXI _ _ _ _(proj1 Mu)SiteB IfRun)as(en&flag&mid&Inner&MGen&Call&SFm&Sm).
pose proof(rjbL_data e u en ev rec MGen Iu)as Ien.
pose proof Ien as((Sen&Oen) &Ben&_).
pose proof(path_mapped _ _ _ _ M Inner)as Men.
destruct(classic(flag=ValWord(n2w 1)))as[F1|F1].
+right;subst flag.
assert(Hs:Ya m(strlit "started")(n2w 1))by(unfold Ya;exact Sm).
pose proof(QGa.started_skip m last ret Hs TailRun)as Lm.
exists en,mid;split;[exact Inner|split;[exact Call|rewrite Exit,Lm;exact SFm]].
+left.
destruct(Yfwi en mid ev rec flag Men Fe Gap Sen Call F1)as(_&Bm).
destruct(YfQV en mid ev rec flag Men Fe(conj(proj1 Sen)Ben)Call F1)as(_&Pm).
assert(Em:Yx m=Yx mid)by exact(f_equal(@Yx F)SFm).
apply Tail;split.
*apply(Ysc e mid m ev rec Em);split;[exact(proj1 Bm)|intros a A;rewrite(proj2 Bm a A);exact(Oen a A)].
*exact(proj2(Ytn mid m ev rec Em Pm)).
Qed.
  Theorem Yfwx {F}(start e t:state 64 F)ev rec exn:panSem.code start=Yi ->reached QG.entry_call start(Yh guestFn_op_callcode)e ->mapped e ->YH ev ->w2n rec+104<=w2n ev -> (forall site f args,(Ydx Yic f||bool_decide(f=strlit "get_account"))=true ->f<>strlit "extend_memory" ->YN site f args ->YcQ(before_mark Yb4(Yh guestFn_op_callcode))e(rjbL e ev rec)site f args) ->YaB e ev rec ->Yad e ev ->Y7 e ->evaluate(Yh guestFn_op_callcode,e)=(Some(Exception(strlit "EvmErr")exn),t) ->YdL e t ev rec/\Yjj t ev rec.
Proof.
intros Cs Root M Fe Gap Writers Sx Bf Ba Run.
destruct cc_cut as(Cut0&Sh&FT).
assert(Ie:rjbL e ev rec e)by(split;[exact(conj Sx(fun a _=>eq_refl))|exact(conj Bf Ba)]).
assert(FromQ:forall x,Yl t=Yl x ->qbb e ev rec x ->YdL e t ev rec/\Yjj t ev rec).
{ intros x SF(Bx&Px);assert(Et:Yx t=Yx x)by exact(f_equal(@Yx F)SF).
exact(conj(Ysc e x t ev rec Et Bx)(Ytn x t ev rec Et(conj(proj1(proj1 Bx))Px))). }
destruct(YEy _ _ _ Cut0 _ _ _ _ _ _(reached_root _ e)Run)as[Early|(u&last&Path&Site&Bind)].
{ destruct(Yfws start e t e ev rec _ Cs Root M Fe Gap Writers Ie Early eq_refl)as(Bt&Pt&_).
exact(conj Bt(conj(proj1(proj1 Bt))Pt)). }
destruct(Ykm _ _ _ _ _ Path _ _ Bind)as(z&Back&Exit);rewrite Run in Back;injection Back as<-.
destruct(YfM _ _ _ _ _ Path)as(pre&Exec&Data).
pose proof(Yfws start e pre e ev rec None Cs Root M Fe Gap Writers Ie Exec Logic.I)as Ipre.
pose proof(rjbL_data e pre u ev rec(eq_sym Data)Ipre)as Iu.
pose proof(path_mapped _ _ _ _ M Site)as Mu.
rewrite Sh in Bind,Site.
pose proof(reached_child _ _ _ _ _ _ Site(seq_left_run _ _ _))as SiteIf.
assert(Ca:forall x,rjbL e ev rec x ->child_arena x rec).
{ intros x((Sx' &_) &_&Ar).
destruct Ar as(hp&fp&sp& (_&Fp&Sp) & (_&_&_&Le' &_)).
destruct(proj1(proj2 Sx'))as(base&cap&top&_&_&Top&TR&_).
rewrite Sp in Top;injection Top as<-.
exists fp,sp;split;[exact Fp|split;[exact Sp|lia]]. }
destruct(seq_split _ _ _ _ _ Bind)as[(m&IfRun&TailRun)|(_&IfThrow)].
- pose proof(reached_child _ _ _ _ _ _ Site(seq_right_run _ _ _ _ IfRun))as SiteT.
pose proof(path_mapped _ _ _ _ M SiteT)as Mm.
rewrite cc_tail_shape in TailRun.
assert(Tail:qbb e ev rec m ->YdL e t ev rec/\Yjj t ev rec).
{ intros(Bm&Pm);apply(FromQ last(f_equal(fun x=>x)Exit));split.
- exact(YOh m last e ev rec QGa.after_started 1 _ started_tail_checked Mm Fe Gap Bm TailRun eq_refl).
- exact(proj2(Ys7 QGa.after_started m last ev rec 1 _ started_tail_checked Mm Fe(conj(proj1(proj1 Bm))Pm)TailRun eq_refl)). }
rewrite evaluate_eqn in IfRun;cbn[evaluate_body]in IfRun.
destruct(eval u YAv)as[[[w]| |]|]eqn:G;try discriminate IfRun.
pose proof(reached_child _ _ _ _ _ _ SiteIf(branch_run _ _ _ _ _ G))as SiteB.
destruct(negb(bool_decide(w=n2w 0)))in IfRun,SiteB.
+exact(Tail(Yfwu u m e ev rec Mu Fe Gap(conj(proj1 Iu)(proj1(proj2 Iu)))IfRun)).
+destruct(YfXI _ _ _ _(proj1 Mu)SiteB IfRun)as(en&flag&mid&Inner&MGen&Call&SFm&Sm).
destruct(classic(flag=ValWord(n2w 1)))as[F1|F1].
*subst flag;assert(Hs:Ya m(strlit "started")(n2w 1))by(unfold Ya;exact Sm).
destruct(Y4t m last _ Hs TailRun)as(v&Bad);discriminate Bad.
*pose proof(rjbL_data e u en ev rec MGen Iu)as Ien.
pose proof Ien as((Sen&Oen) &Ben&_).
pose proof(path_mapped _ _ _ _ M Inner)as Men.
destruct(Yfwi en mid ev rec flag Men Fe Gap Sen Call F1)as(_&Bm).
destruct(YfQV en mid ev rec flag Men Fe(conj(proj1 Sen)Ben)Call F1)as(_&Pm).
assert(Em:Yx m=Yx mid)by exact(f_equal(@Yx F)SFm).
apply Tail;split.
{ apply(Ysc e mid m ev rec Em);split;[exact(proj1 Bm)|intros a A;rewrite(proj2 Bm a A);exact(Oen a A)]. }
{ exact(proj2(Ytn mid m ev rec Em Pm)). }
- rewrite evaluate_eqn in IfThrow;cbn[evaluate_body]in IfThrow.
destruct(eval u YAv)as[[[w]| |]|]eqn:G;try discriminate IfThrow.
pose proof(reached_child _ _ _ _ _ _ SiteIf(branch_run _ _ _ _ _ G))as SiteB.
destruct(negb(bool_decide(w=n2w 0)))in IfThrow,SiteB.
+exact(FromQ last Exit(Yfwv u last e ev rec exn Mu Fe Gap(conj(proj1 Iu)(proj1(proj2 Iu)))IfThrow)).
+destruct(YfXK _ _ _ _ exn(proj1 Mu)SiteB IfThrow)as(en&mid&Inner&MGen&GT&SF).
pose proof(rjbL_data e u en ev rec MGen Iu)as Ien.
pose proof Ien as((Sen&Oen) &Ben&Aen).
pose proof(path_mapped _ _ _ _ M Inner)as Men.
destruct(Yfwq en mid ev rec exn Men Fe Gap Aen(Ca en Ien)Sen GT)as(Sm&Om).
pose proof(Yfdb en mid ev rec exn Men Fe(conj(proj1 Sen)Ben)GT)as Bm.
assert(SFt:Yl t=Yl mid)by(rewrite Exit;exact SF).
apply(FromQ mid SFt);split.
*split;[exact Sm|intros a A;rewrite(Om a A);exact(Oen a A)].
*exact(proj2 Bm).
Qed.
End Qkt.
Module QbO3.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaB QT QN QU Qao Qab QdP QZ.
Import asm.
Import QlW QQ QaR QfC Qqm QJ.
Import alignment.
Import Qbb QU Qao QZ Qa6 Qaa QaB QN QT Qnr QQ.
Import Parameters SourceSemantics.
Import QaZ.
Import QQ Qab Q2b Qac QPh.
Import SourceAllocation.
Import QD2 QbF Qa3 QbZ.
Import QT QN QU Qcd Qa2 Qbz Qbd QaP Qao Qaa QZ Qer QaI FrameIterationWork QJ Qab.
Import Parameters.
Import Qbs QZ QfK Qak Qaq QDw Qa3.
Import QeR Ql5 QbF QUR QkI.
Import ProtectedGlobal QAF.
Import QhC QdY Qas QAk.
Import Qa2 Qcd QDn Qlf QeN Qbf QbD QQ QBu QiQ SiteTracker Qbm Qaj QOi QlQ Qgi QtQ Qom.
Import Qaa QbI Qfd Qac QmF Qwf QbZ.
Import SourceSemantics.
Import Qgi Qab QbDx Q6L Qbv QbDw Qa2 Qcq QfK QrA QOi QlQ QaD.
Import QAF QdY Qas QbI QBu QjG Qqn QgP QkW Qbf QfH QlN Qcd Qfd QbD Qbb SiteTracker.
Import QGa QaN.
Import QnV Qbp.
Import QOi QbHt Qzr QBu QaN QfH QeN Q1B.
Import QlW QjF Q6L Qau Qa7.
Import QDw QPa Qkh Qbr QaR.
Import QaP Qa6 Qcq.
Import Qaa.
Import MessageFields.
Import QbO Qxp Qjt Qjd QjS Qac QEO Ql5.
Import QD2 Q2b QkI QRx Qwf Qbv QtQ Qbb QbZ Qgi QlQ QAk QbF QbF3 Qng QPW QjG QbD QbI Qas.
Import QTF QlN Qbf Qcz QjN QDn QbDx Qqf QbDw QdY QrA QaZ.
Import QN QT QJ QU QO2 QG QPC Qof Qaq Qsu QbJ QZ Qak QBm QQ Qcw Qr6 QUU Qa5 Qab QaB.
Import Qbz Qj5.
Import FrameIterationWork Qbd.
Import Qbm Qa9F Qa3 Qcd Qao QEN.
Import Qa2 QTh ProtectedGlobal Qa3D Qaj.
Import QbF4 QsP QDV QSL QaD Qkt QV6 QGP Q5f.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate dispatcher.
  Lemma Yfwy {F}(x z:state 64 F)ev body leaves r:code x=Yi ->FLOOKUP(globals x)(strlit "ev")=Some(ValWord ev) ->YH ev ->List.forallb(YbNu(Ydx leaves)[64;72;192])leaves=true ->List.forallb(preserves_key(strlit "ev")4)leaves=true ->bound_frame_writes(Ydx leaves)[64;72;192]body=true ->Yqk body=true ->evaluate(body,x)=(r,z) ->forall a,(w2n a<w2n ev \/w2n ev+280<=w2n a \/exists j,List.In j[8;16;24;32;40;88;136;232] /\a=(ev+n2w j)%w) ->memory z a=memory x a.
Proof.
intros C Ev Fe Calls Glob Slots CW Body.
pose proof Fe as(_&Rf&_);change scratchEnd with 2965299200 in Rf.
assert(Off:forall i,i<=280 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply Yo;change(dimword 64)with 18446744073709551616;lia).
pose proof(YHw x z ev body leaves r C Ev Calls Glob Slots CW Body)as Keep.
intros a A;apply Keep;intros i I E;subst a.
destruct A as[A|[A|(j&J&E)]]; [rewrite Off in A by(cbn in I;intuition lia);lia|rewrite Off in A by(cbn in I;intuition lia);cbn in I;intuition lia|apply(f_equal(@w2n 64))in E;rewrite !Off in E by(cbn in I,J;intuition lia);cbn in I,J;intuition lia].
Qed.
  Lemma Yfwz {F} root(start o:state 64 F)ev rec site args:mapped start ->YH ev ->w2n rec+104<=w2n ev ->YN site(strlit "charge_state_gas")args ->YcQ root start(rjbL o ev rec)site(strlit "charge_state_gas")args.
Proof.
intros M Fe Gap Here x p ls rt r z At Ix Enter Body Fl.
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof Enter as(vs&_&Look&_).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Mx)charge_lookup Look)as ->.
pose proof Ix as((Sx&_) &_).
pose proof(proj1(proj1 Sx))as Ev.
pose proof(Yfwy(set_locals ls(dec_clock x))z ev _ YbO0 r(proj1 Mx)Ev Fe(proj1 state_charge_writes_checked)(proj1(proj2 state_charge_writes_checked))(proj2(proj2 state_charge_writes_checked))charge_cw Body)as Kp.
exact(rjbL_write x z o ev rec Fe Gap(YfXM(set_locals ls(dec_clock x))z r(proj1 Mx)Body)Kp Ix).
Qed.
Definition qbbC {F}(o:state 64 F)ev rec(x:state 64 F):=YdL o x ev rec/\Yad x ev.
  Lemma Yfx0 {F} root(start o:state 64 F)ev rec site args:mapped start ->YH ev ->w2n rec+104<=w2n ev ->YN site(strlit "credit_state_gas_refund")args ->YcQ root start(qbbC o ev rec)site(strlit "credit_state_gas_refund")args.
Proof.
intros M Fe Gap Here x p ls rt r z At Ix Enter Body Fl.
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof Enter as(vs&_&Look&_).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Mx)YfXL Look)as ->.
destruct Ix as((Sx&Ox) &Bf).
pose proof(proj1(proj1 Sx))as Ev.
pose proof(Yfwy(set_locals ls(dec_clock x))z ev _[strlit "min"]r(proj1 Mx)Ev Fe(proj1 credit_writes_checked)(proj1(proj2 credit_writes_checked))(proj2(proj2 credit_writes_checked))credit_cw Body)as Kp.
pose proof(YfXN(set_locals ls(dec_clock x))z r(proj1 Mx)Body)as Gl.
split;[exact(Yfwj x z o ev rec Fe Gap Gl Kp(conj Sx Ox))|].
apply(Yjm x z ev);[rewrite Gl;reflexivity| |exact Bf].
intros i I;unfold Yj;apply Kp;right;right;exists i;split;[destruct I as[->|[->| ->]];cbn;tauto|reflexivity].
Qed.
  Theorem Yfx1 {F}(start e y o:state 64 F)ev rec r:panSem.code start=Yi ->reached QG.entry_call start(Yh guestFn_op_call)e ->mapped e ->YH ev ->w2n rec+104<=w2n ev -> (forall site f args,(Ydx Yic f||bool_decide(f=strlit "get_account") ||bool_decide(f=strlit "is_account_alive"))=true ->f<>strlit "extend_memory" ->YN site f args ->YcQ(before_mark Yb4(Yh guestFn_op_call))e(rjbL o ev rec)site f args) ->rjbL o ev rec e ->evaluate(before_mark Yb4(Yh guestFn_op_call),e)=(r,y) ->YaZ r ->rjbL o ev rec y.
Proof.
intros Cs Root M Fe Gap Writers Ie Run Flow.
set(Q:=rjbL o ev rec).
assert(T:forall x z,Yx z=Yx x ->memaddrs z=memaddrs x ->be z=be x ->Q x ->Q z)by(intros x z E _ _;exact(rjbL_data o x z ev rec E)).
assert(Check:Yjs Ynx(effect_function YE9 5)(before_mark Yb4(Yh guestFn_op_call))=true)by exact call_prefix_checked.
refine(YBq _ e Q T _(YpQ _ _ Q T YE9 _ M 5)M Ynx _ _ Check e r y(reached_root _ _)Ie Run Flow).
- intros site f args B Here x p ls rt r0 z At Ix Enter Body Fl.
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof Ix as((Sx&Ox) &Bf&Ba).
pose proof(proj1(proj1 Sx))as Ev.
unfold YE9,cc_bnd,Ytc in B;repeat rewrite orb_true_iff in B;destruct B as[[[[[[[[[[Rd|Chg]|Cost]|Pop]|Mask]|Wr]|Zr]|Lt]|Ga]|Ia]|Cg].
+assert(Ar:arithmetic_reader 5 f=true).
{ unfold YIG in Rd;apply YmZ in Rd;exact(proj1(forallb_forall _ _)launch_readers f Rd). }
exact(reader_invocation _ e Q f Ar T M site args Here x p ls rt r0 z At Ix Enter Body Fl).
+apply bool_decide_spec in Chg;subst f.
pose proof(YkR _ e o ev rec site(strlit "charge_gas")args M Fe Gap eq_refl Here x p ls rt r0 z At(proj1 Ix)Enter Body Fl)as Bz0.
destruct(Ywg _ e ev rec M Fe site(strlit "charge_gas")args(or_intror(or_introl eq_refl))Here x p ls rt r0 z At(conj Sx(conj Bf Ba))Enter Body Fl)as(_&Bz&Az).
exact(conj Bz0(conj Bz Az)).
+apply bool_decide_spec in Cost;subst f.
pose proof Enter as(vs&_&Found&_).
destruct r0 as[[| | | |rv|tag ex|evt]|];try contradiction.
*assert(Fn:FLOOKUP Yi(strlit "extend_memory_cost2")=Some( [(strlit "s1",Comb[One;One;One;One]);(strlit "n1",Comb[One;One;One;One]);(strlit "s2",Comb[One;One;One;One]);(strlit "n2",Comb[One;One;One;One])], (Yh guestFn_extend_memory_cost2,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Found)as Bq;subst p.
destruct(YSj(set_locals ls(dec_clock x))z ev(Y8(memory x)ev 32)rv(proj1 Mx)Ev(Ybs _ _ _)Body)as(Mf&Gf).
destruct(evaluate_invariants _ _ _ _ Body)as(D&_&B0&_).
apply(T x z);[unfold Yx;rewrite Mf,Gf;reflexivity|exact D|exact B0|exact Ix].
*change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
exact(YjZ(p,set_locals ls(dec_clock x))(proj1 Mx)(Ysq x _ args p ls rt(proj1 Mx)Enter(proj1 cost2_tags))_ _ Body ex eq_refl).
+apply bool_decide_spec in Pop;subst f.
pose proof(YkR _ e o ev rec site(strlit "stack_pop")args M Fe Gap eq_refl Here x p ls rt r0 z At(proj1 Ix)Enter Body Fl)as Bz0.
destruct(Ywg _ e ev rec M Fe site(strlit "stack_pop")args(or_introl eq_refl)Here x p ls rt r0 z At(conj Sx(conj Bf Ba))Enter Body Fl)as(_&Bz&Az).
exact(conj Bz0(conj Bz Az)).
+apply bool_decide_spec in Mask;subst f.
pose proof Enter as(vs&_&Found&_).
assert(Lg:=Found);rewrite(proj1 Mx)in Lg.
destruct r0 as[[| | | |v|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Fl;subst tag;exfalso;exact(YnQ 4(strlit "to_address_masked")ltac:(vm_compute;reflexivity)vs p ls rt Lg(set_locals ls(dec_clock x))z ex(proj1 Mx)Body). }
assert(Fn:FLOOKUP Yi(strlit "to_address_masked")=Some([(strlit "v",Comb[One;One;One;One])],(Yh guestFn_to_address_masked,One)))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Found)as ->.
pose proof Fe as(Pf&Rf&_);change scratchEnd with 2965299200 in Rf.
assert(Roof:w2n ev+280<=dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
destruct(Yxb(set_locals ls(dec_clock x))z ev v(proj1 Mx)Ev ltac:(lia)Body)as(Gl&Mem).
apply(rjbL_write x z o ev rec Fe Gap Gl);[|exact Ix].
assert(Off:forall i,i<=280 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply Yo;change(dimword 64)with 18446744073709551616;lia).
intros a[A|[A|(j&J& ->)]];apply Mem;[left;lia|right;lia|left;rewrite Off by(cbn in J;intuition lia);cbn in J;intuition lia].
+destruct(classic(f=strlit "extend_memory"))as[->|Ne];[|exact(Writers site f args ltac:(rewrite Wr;reflexivity)Ne Here x p ls rt r0 z At Ix Enter Body Fl)].
destruct(YgZ Yb4 _ _ _ _ _ _ _ _ Root At Here)as(site' &Root' &Here').
exact(YGx start x z o site' ev rec args p ls rt r0 Cs Root' Here' Mx Fe Gap Ix Enter Body Fl).
+apply bool_decide_spec in Zr;subst f.
assert(Az:arithmetic_reader 5(strlit "u256_is_zero")=true)by(vm_compute;reflexivity).
exact(reader_invocation _ e Q(strlit "u256_is_zero")Az T M site args Here x p ls rt r0 z At Ix Enter Body Fl).
+apply bool_decide_spec in Lt;subst f.
assert(Al:arithmetic_reader 5(strlit "u256_lt")=true)by(vm_compute;reflexivity).
exact(reader_invocation _ e Q(strlit "u256_lt")Al T M site args Here x p ls rt r0 z At Ix Enter Body Fl).
+apply bool_decide_spec in Ga;subst f.
assert(Wg:(Ydx Yic(strlit "get_account") ||bool_decide(strlit "get_account"=strlit "get_account") ||bool_decide(strlit "get_account"=strlit "is_account_alive"))=true)by(rewrite !Bool.orb_true_iff;left;right;apply bool_decide_spec;reflexivity).
exact(Writers site(strlit "get_account")args Wg ltac:(discriminate)Here x p ls rt r0 z At Ix Enter Body Fl).
+apply bool_decide_spec in Ia;subst f.
assert(Wa:(Ydx Yic(strlit "is_account_alive") ||bool_decide(strlit "is_account_alive"=strlit "get_account") ||bool_decide(strlit "is_account_alive"=strlit "is_account_alive"))=true)by(rewrite !Bool.orb_true_iff;right;apply bool_decide_spec;reflexivity).
exact(Writers site(strlit "is_account_alive")args Wa ltac:(discriminate)Here x p ls rt r0 z At Ix Enter Body Fl).
+apply bool_decide_spec in Cg;subst f.
exact(Yfwz _ e o ev rec site args M Fe Gap Here x p ls rt r0 z At Ix Enter Body Fl).
- intros q Sp x r0 z At Ix Body Fl;destruct q;try discriminate Sp.
exact(Yfwk x z o ev rec _ _ r0 Sp Fe Gap Ix Body Fl).
Qed.
Definition Yfx2:=match YCK with Seq a _=>a|_=>panLang.Skip end.
Definition Yfx3:=match YCK with Seq _(Dec _ _ _(Seq _ q))=>q|_=>panLang.Skip end.
Definition cr_s1:=match Yfx3 with Seq a _=>a|_=>panLang.Skip end.
Definition cr_s2:=match Yfx3 with Seq _(Seq a _)=>a|_=>panLang.Skip end.
Definition cr_if:=match Yfx3 with Seq _(Seq _ c)=>c|_=>panLang.Skip end.
Definition st_a(p:panLang.prog 64):=match p with panLang.Store a _=>a|_=>panLang.Const(n2w 0)end.
Definition st_v(p:panLang.prog 64):=match p with panLang.Store _ v=>v|_=>panLang.Const(n2w 0)end.
Example cr_shape:YCK=Seq Yfx2(Dec(strlit "empty")One(Var Global(strlit "evm_empty")) (Seq(panLang.Call(Some(None,None))(strlit "set_retdata")[Var Local(strlit "empty");panLang.Const(n2w 0)])(Seq cr_s1(Seq cr_s2 cr_if)))) /\ cr_s1=panLang.Store(st_a cr_s1)(st_v cr_s1) /\cr_s2=panLang.Store(st_a cr_s2)(st_v cr_s2).
Proof. vm_compute;repeat split;reflexivity. Qed.
Definition Yfx4 f:=bool_decide(f=strlit "credit_state_gas_refund").
Example cr_checks:Yel(effect_function YcP 1)Yfx2=true/\Yel(effect_function Yfx4 5)cr_if=true/\ Ywc Ykb(st_a cr_s1)(st_v cr_s1)=true/\Ywc Ykb(st_a cr_s2)(st_v cr_s2)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
  Lemma Yfx5 {F}(s t o:state 64 F)ev rec:mapped s ->YH ev ->w2n rec+104<=w2n ev ->qbb o ev rec s ->evaluate(YCK,s)=(None,t) ->qbb o ev rec t.
Proof.
intros M Fe Gap(Bs&Bf)Run.
destruct cr_shape as(Sh&S1&S2).
destruct cr_checks as(Ck1&Ckf&W1&W2).
rewrite Sh in Run.
destruct(Ya1 _ _ _ _ Run)as(m1&Push&Rest).
pose proof(YOh s m1 o ev rec _ 1 None Ck1 M Fe Gap Bs Push Logic.I)as Bm1.
pose proof(Ys7 _ s m1 ev rec 1 None Ck1 M Fe(conj(proj1(proj1 Bs))Bf)Push Logic.I)as Wm1.
pose proof(YI _ _ _ _ Push M)as M1.
destruct(YdV _ _ _ _ _ _ Rest)as(v&u&V&Eu& ->).
set(d:=set_var(strlit "empty")v m1)in*.
destruct(Ya1 _ _ _ _ Eu)as(m2&Rc&Stores).
pose proof(Yfwt d m2 o ev rec M1 Fe Gap(conj Bm1(proj2 Wm1))Rc)as(B2&P2).
pose proof(YI _ _ _ _ Rc M1)as M2.
destruct(Ya1 _ _ _ _ Stores)as(m3&St1&Rest2).
destruct(Ya1 _ _ _ _ Rest2)as(m4&St2&IfR).
rewrite S1 in St1;rewrite S2 in St2.
pose proof(YI _ _ _ _ St1 M2)as M3.
pose proof(YI _ _ _ _ St2 M3)as M4.
pose proof(Yfwe m2 m3 o ev rec _ _ W1 Fe Gap B2 St1)as B3.
pose proof(YfQS m2 m3 ev rec _ _ W1 Fe(conj(proj1(proj1 B2))P2)St1)as P3.
pose proof(Yfwe m3 m4 o ev rec _ _ W2 Fe Gap B3 St2)as B4.
pose proof(YfQS m3 m4 ev rec _ _ W2 Fe P3 St2)as P4.
set(Q:=qbbC o ev rec).
assert(T:forall x y,Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->Q x ->Q y)by(intros x y E _ _(Bx&Px);exact(conj(Ysc o x y ev rec E Bx)(Yed x y ev E Px))).
assert(Calls:forall site f args,Yfx4 f=true ->YN site f args ->YcQ cr_if m4 Q site f args)by(intros site f args B Here;apply bool_decide_spec in B;subst f;exact(Yfx0 cr_if m4 o ev rec site args M4 Fe Gap Here)).
pose proof(Yu9 cr_if m4 Q T _(YpQ cr_if m4 Q T Yfx4 Calls M4 5)M4 cr_if Ckf m4 None u(reached_root _ _)(conj B4(proj2 P4))IfR Logic.I)as(B5&P5).
assert(E:Yx(YcU m1 u(strlit "empty"))=Yx u)by reflexivity.
split;[exact(Ysc o u _ ev rec E B5)|exact(Yed u _ ev E P5)].
Qed.
Lemma Yfx6 {F}(s t o:state 64 F)ev rec ex:mapped s ->YH ev ->w2n rec+104<=w2n ev ->qbb o ev rec s ->evaluate(YCK,s)=(Some(Exception evm_tag ex),t) ->qbb o ev rec t.
Proof.
intros M Fe Gap(Bs&Bf)Run.
change YCK with(Seq(match YCK with Seq a _=>a|_=>panLang.Skip end)(match YCK with Seq _ b=>b|_=>panLang.Skip end))in Run.
assert(Ck1:Yel(effect_function YcP 1)(match YCK with Seq a _=>a|_=>panLang.Skip end)=true)by(vm_compute;reflexivity).
destruct(seq_split _ _ _ _ _ Run)as[(m&Push&Rest)|(_&Push)].
- exfalso.
assert(Ck:evm_error_free(evm_safe_callee 16)(match YCK with Seq _ b=>b|_=>panLang.Skip end)=true)by(vm_compute;reflexivity).
exact(YA0 _(YnQ 16)_ Ck m t ex(proj1(YI _ _ _ _ Push M))Rest).
- split;[exact(YOh s t o ev rec _ 1 _ Ck1 M Fe Gap Bs Push eq_refl)|].
exact(proj2(Ys7 _ s t ev rec 1 _ Ck1 M Fe(conj(proj1(proj1 Bs))Bf)Push eq_refl)).
Qed.
Theorem Yfx7 {F}(start e t:state 64 F)ev rec ret:panSem.code start=Yi ->reached QG.entry_call start(Yh guestFn_op_call)e ->mapped e ->YH ev ->w2n rec+104<=w2n ev -> (forall site f args,(Ydx Yic f||bool_decide(f=strlit "get_account") ||bool_decide(f=strlit "is_account_alive"))=true ->f<>strlit "extend_memory" ->YN site f args ->YcQ(before_mark Yb4(Yh guestFn_op_call))e(rjbL e ev rec)site f args) ->YaB e ev rec ->Yad e ev ->Y7 e ->evaluate(Yh guestFn_op_call,e)=(Some(panSem.Return ret),t) -> (YdL e t ev rec/\Yad t ev) \/ (exists en mid,reached(Yh guestFn_op_call)e(Yh guestFn_generic_call)en/\ evaluate(Yh guestFn_generic_call,en)=(Some(panSem.Return(ValWord(n2w 1))),mid) /\Yl t=Yl mid).
Proof.
intros Cs Root M Fe Gap Writers Sx Bf Ba Run.
destruct call_cut as(Cut0&Sh&FT).
destruct(Yg9 _ _ _ _ Cut0 _ _ _ _ _(reached_root _ e)Run)as(u&last&Path&Site&_&Bind).
destruct(Ykm _ _ _ _ _ Path _ _ Bind)as(z&Back&Exit);rewrite Run in Back;injection Back as<-.
destruct(YfM _ _ _ _ _ Path)as(pre&Exec&Data).
assert(Ie:rjbL e ev rec e)by(split;[exact(conj Sx(fun a _=>eq_refl))|exact(conj Bf Ba)]).
pose proof(Yfx1 start e pre e ev rec None Cs Root M Fe Gap Writers Ie Exec Logic.I)as Ipre.
pose proof(rjbL_data e pre u ev rec(eq_sym Data)Ipre)as Iu.
pose proof(path_mapped _ _ _ _ M Site)as Mu.
rewrite Sh in Bind,Site.
destruct(YaE _ _ _ _ _ FT Bind)as(m&IfRun&TailRun).
pose proof(reached_child _ _ _ _ _ _ Site(seq_left_run _ _ _))as SiteIf.
pose proof(reached_child _ _ _ _ _ _ Site(seq_right_run _ _ _ _ IfRun))as SiteT.
pose proof(path_mapped _ _ _ _ M SiteT)as Mm.
rewrite call_tail_shape in TailRun.
assert(Tail:qbb e ev rec m ->YdL e t ev rec/\Yad t ev).
{ intros(Bm&Pm).
pose proof(YOh m last e ev rec QGa.after_started 1 _ started_tail_checked Mm Fe Gap Bm TailRun Logic.I)as Bl.
pose proof(Ys7 QGa.after_started m last ev rec 1 _ started_tail_checked Mm Fe(conj(proj1(proj1 Bm))Pm)TailRun Logic.I)as Pl.
assert(Et:Yx t=Yx last)by exact(f_equal(@Yx F)Exit).
exact(conj(Ysc e last t ev rec Et Bl)(proj2(Ytn last t ev rec Et Pl))). }
rewrite evaluate_eqn in IfRun;cbn[evaluate_body]in IfRun.
destruct(eval u YAv)as[[[w]| |]|]eqn:G;try discriminate IfRun.
pose proof(reached_child _ _ _ _ _ _ SiteIf(branch_run _ _ _ _ _ G))as SiteB.
destruct(negb(bool_decide(w=n2w 0)))in IfRun,SiteB.
- left;exact(Tail(Yfx5 u m e ev rec Mu Fe Gap(conj(proj1 Iu)(proj1(proj2 Iu)))IfRun)).
- destruct(YfXW _ _ _ _(proj1 Mu)SiteB IfRun)as(en&flag&mid&Inner&MGen&Call&SFm&Sm).
pose proof(rjbL_data e u en ev rec MGen Iu)as Ien.
pose proof Ien as((Sen&Oen) &Ben&_).
pose proof(path_mapped _ _ _ _ M Inner)as Men.
destruct(classic(flag=ValWord(n2w 1)))as[F1|F1].
+right;subst flag.
assert(Hs:Ya m(strlit "started")(n2w 1))by(unfold Ya;exact Sm).
pose proof(QGa.started_skip m last ret Hs TailRun)as Lm.
exists en,mid;split;[exact Inner|split;[exact Call|rewrite Exit,Lm;exact SFm]].
+left.
destruct(Yfwi en mid ev rec flag Men Fe Gap Sen Call F1)as(_&Bm).
destruct(YfQV en mid ev rec flag Men Fe(conj(proj1 Sen)Ben)Call F1)as(_&Pm).
assert(Em:Yx m=Yx mid)by exact(f_equal(@Yx F)SFm).
apply Tail;split.
*apply(Ysc e mid m ev rec Em);split;[exact(proj1 Bm)|intros a A;rewrite(proj2 Bm a A);exact(Oen a A)].
*exact(proj2(Ytn mid m ev rec Em Pm)).
Qed.
Theorem Yfx8 {F}(start e t:state 64 F)ev rec exn:panSem.code start=Yi ->reached QG.entry_call start(Yh guestFn_op_call)e ->mapped e ->YH ev ->w2n rec+104<=w2n ev -> (forall site f args,(Ydx Yic f||bool_decide(f=strlit "get_account") ||bool_decide(f=strlit "is_account_alive"))=true ->f<>strlit "extend_memory" ->YN site f args ->YcQ(before_mark Yb4(Yh guestFn_op_call))e(rjbL e ev rec)site f args) ->YaB e ev rec ->Yad e ev ->Y7 e ->evaluate(Yh guestFn_op_call,e)=(Some(Exception(strlit "EvmErr")exn),t) ->YdL e t ev rec/\Yjj t ev rec.
Proof.
intros Cs Root M Fe Gap Writers Sx Bf Ba Run.
destruct call_cut as(Cut0&Sh&FT).
assert(Ie:rjbL e ev rec e)by(split;[exact(conj Sx(fun a _=>eq_refl))|exact(conj Bf Ba)]).
assert(FromQ:forall x,Yl t=Yl x ->qbb e ev rec x ->YdL e t ev rec/\Yjj t ev rec).
{ intros x SF(Bx&Px);assert(Et:Yx t=Yx x)by exact(f_equal(@Yx F)SF).
exact(conj(Ysc e x t ev rec Et Bx)(Ytn x t ev rec Et(conj(proj1(proj1 Bx))Px))). }
destruct(YEy _ _ _ Cut0 _ _ _ _ _ _(reached_root _ e)Run)as[Early|(u&last&Path&Site&Bind)].
{ destruct(Yfx1 start e t e ev rec _ Cs Root M Fe Gap Writers Ie Early eq_refl)as(Bt&Pt&_).
exact(conj Bt(conj(proj1(proj1 Bt))Pt)). }
destruct(Ykm _ _ _ _ _ Path _ _ Bind)as(z&Back&Exit);rewrite Run in Back;injection Back as<-.
destruct(YfM _ _ _ _ _ Path)as(pre&Exec&Data).
pose proof(Yfx1 start e pre e ev rec None Cs Root M Fe Gap Writers Ie Exec Logic.I)as Ipre.
pose proof(rjbL_data e pre u ev rec(eq_sym Data)Ipre)as Iu.
pose proof(path_mapped _ _ _ _ M Site)as Mu.
rewrite Sh in Bind,Site.
pose proof(reached_child _ _ _ _ _ _ Site(seq_left_run _ _ _))as SiteIf.
assert(Ca:forall x,rjbL e ev rec x ->child_arena x rec).
{ intros x((Sx' &_) &_&Ar).
destruct Ar as(hp&fp&sp& (_&Fp&Sp) & (_&_&_&Le' &_)).
destruct(proj1(proj2 Sx'))as(base&cap&top&_&_&Top&TR&_).
rewrite Sp in Top;injection Top as<-.
exists fp,sp;split;[exact Fp|split;[exact Sp|lia]]. }
destruct(seq_split _ _ _ _ _ Bind)as[(m&IfRun&TailRun)|(_&IfThrow)].
- pose proof(reached_child _ _ _ _ _ _ Site(seq_right_run _ _ _ _ IfRun))as SiteT.
pose proof(path_mapped _ _ _ _ M SiteT)as Mm.
rewrite call_tail_shape in TailRun.
assert(Tail:qbb e ev rec m ->YdL e t ev rec/\Yjj t ev rec).
{ intros(Bm&Pm);apply(FromQ last(f_equal(fun x=>x)Exit));split.
- exact(YOh m last e ev rec QGa.after_started 1 _ started_tail_checked Mm Fe Gap Bm TailRun eq_refl).
- exact(proj2(Ys7 QGa.after_started m last ev rec 1 _ started_tail_checked Mm Fe(conj(proj1(proj1 Bm))Pm)TailRun eq_refl)). }
rewrite evaluate_eqn in IfRun;cbn[evaluate_body]in IfRun.
destruct(eval u YAv)as[[[w]| |]|]eqn:G;try discriminate IfRun.
pose proof(reached_child _ _ _ _ _ _ SiteIf(branch_run _ _ _ _ _ G))as SiteB.
destruct(negb(bool_decide(w=n2w 0)))in IfRun,SiteB.
+exact(Tail(Yfx5 u m e ev rec Mu Fe Gap(conj(proj1 Iu)(proj1(proj2 Iu)))IfRun)).
+destruct(YfXW _ _ _ _(proj1 Mu)SiteB IfRun)as(en&flag&mid&Inner&MGen&Call&SFm&Sm).
destruct(classic(flag=ValWord(n2w 1)))as[F1|F1].
*subst flag;assert(Hs:Ya m(strlit "started")(n2w 1))by(unfold Ya;exact Sm).
destruct(Y4t m last _ Hs TailRun)as(v&Bad);discriminate Bad.
*pose proof(rjbL_data e u en ev rec MGen Iu)as Ien.
pose proof Ien as((Sen&Oen) &Ben&_).
pose proof(path_mapped _ _ _ _ M Inner)as Men.
destruct(Yfwi en mid ev rec flag Men Fe Gap Sen Call F1)as(_&Bm).
destruct(YfQV en mid ev rec flag Men Fe(conj(proj1 Sen)Ben)Call F1)as(_&Pm).
assert(Em:Yx m=Yx mid)by exact(f_equal(@Yx F)SFm).
apply Tail;split.
{ apply(Ysc e mid m ev rec Em);split;[exact(proj1 Bm)|intros a A;rewrite(proj2 Bm a A);exact(Oen a A)]. }
{ exact(proj2(Ytn mid m ev rec Em Pm)). }
- rewrite evaluate_eqn in IfThrow;cbn[evaluate_body]in IfThrow.
destruct(eval u YAv)as[[[w]| |]|]eqn:G;try discriminate IfThrow.
pose proof(reached_child _ _ _ _ _ _ SiteIf(branch_run _ _ _ _ _ G))as SiteB.
destruct(negb(bool_decide(w=n2w 0)))in IfThrow,SiteB.
+exact(FromQ last Exit(Yfx6 u last e ev rec exn Mu Fe Gap(conj(proj1 Iu)(proj1(proj2 Iu)))IfThrow)).
+destruct(YfXX _ _ _ _ exn(proj1 Mu)SiteB IfThrow)as(en&mid&Inner&MGen&GT&SF).
pose proof(rjbL_data e u en ev rec MGen Iu)as Ien.
pose proof Ien as((Sen&Oen) &Ben&Aen).
pose proof(path_mapped _ _ _ _ M Inner)as Men.
destruct(Yfwq en mid ev rec exn Men Fe Gap Aen(Ca en Ien)Sen GT)as(Sm&Om).
pose proof(Yfdb en mid ev rec exn Men Fe(conj(proj1 Sen)Ben)GT)as Bm.
assert(SFt:Yl t=Yl mid)by(rewrite Exit;exact SF).
apply(FromQ mid SFt);split.
*split;[exact Sm|intros a A;rewrite(Om a A);exact(Oen a A)].
*exact(proj2 Bm).
Qed.
End QbO3.
Module Qyq.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters SourceSemantics.
Import lemmas.
Import QdP QlW.
Import QaR QfC Qqm.
Import Qnr Q2b QPh QD2.
Import Qbd QaP Qer QaI FrameIterationWork.
Import Qbs.
Import QDw.
Import QbF.
Import QUR.
Import ProtectedGlobal.
Import QhC QAk Qlf QiQ QtQ Qom QmF Qwf Qgi Qab.
Import Qbb SiteTracker.
Import QkI.
Import QT QN Qao Qa3 QnV Qa6 QJ.
Import MessageFields.
Import QaN QeN Q1B.
Import asm.
Import Qau Qa7.
Import QDw QPa Qkh Qbr QaR.
Import QaP.
Import MessageFields.
Import QbO Qxp Qjt Qjd QjS.
Import QD2 Q2b QkI QRx Qa6 Qwf QtQ Qbb Qgi QAk QbF Qng QPW.
Import QbF4.
Import QN QT QJ QO2 QPC Qof Qsu QbJ QBm Qcw Qr6 QUU Qa5 Qab.
Import Qj5.
Import FrameIterationWork Qbd.
Import Qa9F Qa3 Qao QEN.
Import ProtectedGlobal Qa3D.
Import Base.
Import QT QaN QbY QSX QN QJ.
Import alignment.
Import SourceAllocation.
Import Parameters.
Import SourceSemantics.
Import QkL.
Local Opaque Yi guestAst evaluate dispatcher.
  Fixpoint lr2(p:prog 64):option(list(exp 64)):=match p with|panLang.Skip=>Some[] |panLang.Return e=>Some[e] |Seq a b|If _ a b=>match lr2 a,lr2 b with Some xs,Some ys=>Some(xs++ys)%list|_,_=>None end|Dec _ _ _ p|DecCall _ _ _ _ p=>lr2 p|panLang.Store _ _=>Some[] |panLang.Call(Some(None,None))_ _=>Some[] |_=>None end.
Theorem Yfx9 {F} p xs:lr2 p=Some xs ->forall(root:prog 64)(start s t:state 64 F)ret,reached root start p s ->evaluate(p,s)=(Some(panSem.Return ret),t) ->exists expr st,List.In expr xs/\ reached root start(panLang.Return expr)st/\eval st expr=Some ret.
Proof.
revert xs;induction p;intros xs Check;cbn[lr2]in Check;repeat match type of Check with context[match ?x with Some _=>_|None=>_ end]=>match x with lr2 _=>fail 1|_=>destruct x end end;try discriminate Check;intros root start st0 t ret At Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite ?fix_clock_evaluate in Run.
all:try solve[repeat match type of Run with context[match ?x with _=>_ end]=>destruct x end;try discriminate Run;repeat match type of Run with context[if ?c then _ else _]=>destruct c end;try discriminate Run;try(injection Run as Run _;discriminate Run)].
all:lazymatch goal with At:reached _ _(Dec _ _ _ _)_|- _=>destruct(eval st0 e)as[val|]eqn:E;[|discriminate Run];destruct(bool_decide _)eqn:Sh;[apply bool_decide_spec in Sh|discriminate Run];destruct(evaluate(p,_))as[o u]eqn:Body;injection Run as ->_;eapply IHp;[exact Check|eapply reached_child;[exact At|eapply dec_run;[eassumption|first[eassumption|symmetry;eassumption]]]|exact Body] |_=>idtac end.
all:lazymatch goal with At:reached _ _(DecCall _ _ _ _ _)_|- _=>destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A;[|discriminate Run];destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:L;[|discriminate Run];destruct(clock st0=?0)eqn:Cl;[discriminate Run|apply N.eqb_neq in Cl];rewrite fix_clock_evaluate in Run;destruct(evaluate(b,_))as[[r|]u]eqn:B;[destruct r|];try discriminate Run;destruct(_&&_)%bool eqn:Sh;[|discriminate Run];apply andb_true_iff in Sh as[S T];apply bool_decide_spec in S,T;destruct(evaluate(p,_))as[o z]eqn:Body;injection Run as ->_;eapply IHp;[exact Check|eapply reached_child;[exact At|eapply continuation_run;[exists vs;split;[exact A|split;[exact L|exact Cl]]|exact B|exact S|exact T]]|exact Body] |_=>idtac end.
all:try solve[destruct(eval st0 e)as[val|]eqn:E;[|discriminate Run];destruct(bool_decide _)eqn:Sh;[apply bool_decide_spec in Sh|discriminate Run];destruct(evaluate(p,_))as[o u]eqn:Body;injection Run as ->_;eapply IHp;[exact Check|eapply reached_child;[exact At|eapply dec_run;[eassumption|first[eassumption|symmetry;eassumption]]]|exact Body]].
all:try solve[destruct(lr2 p1)as[lefts|];[|discriminate Check];destruct(lr2 p2)as[rights|];[injection Check as<-|discriminate Check];destruct(evaluate(p1,st0))as[[r|]u]eqn:First; [injection Run as -> <-;destruct(IHp1 _ eq_refl _ _ _ _ _(reached_child _ _ _ _ _ _ At(seq_left_run _ _ _))First)as(x&st&In&R&E);exists x,st;split;[apply in_or_app;left;exact In|auto] |destruct(IHp2 _ eq_refl _ _ _ _ _(reached_child _ _ _ _ _ _ At(seq_right_run _ _ _ _ First))Run)as(x&st&In&R&E);exists x,st;split;[apply in_or_app;right;exact In|auto]]].
all:try solve[destruct(lr2 p1)as[lefts|];[|discriminate Check];destruct(lr2 p2)as[rights|];[injection Check as<-|discriminate Check];destruct(eval st0 e)as[[[w]| | ]|]eqn:G;try discriminate Run;pose proof(reached_child _ _ _ _ _ _ At(branch_run _ p1 p2 _ _ G))as Branch;destruct(negb _)eqn:Z in Run,Branch; [destruct(IHp1 _ eq_refl _ _ _ _ _ Branch Run)as(x&st&In&R&E);exists x,st;split;[apply in_or_app;left;exact In|auto] |destruct(IHp2 _ eq_refl _ _ _ _ _ Branch Run)as(x&st&In&R&E);exists x,st;split;[apply in_or_app;right;exact In|auto]]].
all:try solve[destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A;[|discriminate Run];destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:L;[|discriminate Run];destruct(clock st0=?0)eqn:Cl;[discriminate Run|apply N.eqb_neq in Cl];rewrite fix_clock_evaluate in Run;destruct(evaluate(b,_))as[[r|]u]eqn:B;[destruct r|];try discriminate Run;destruct(_&&_)%bool eqn:Sh;[|discriminate Run];apply andb_true_iff in Sh as[S T];apply bool_decide_spec in S,T;destruct(evaluate(p,_))as[o z]eqn:Body;injection Run as ->_;eapply IHp;[exact Check|eapply reached_child;[exact At|eapply continuation_run;[exists vs;auto|exact B|exact S|exact T]]|exact Body]].
all:try solve[injection Check as<-;destruct(eval st0 e)eqn:E;[|discriminate Run];destruct(_<=?_)in Run;[injection Run as ->_|discriminate Run];exists e,st0;split;[now left|auto]].
all:repeat match goal with q:(_*_)%type|- _=>destruct q end;repeat match type of Check with context[match ?x with _=>_ end]=>destruct x end;try discriminate Check;cbn in Run;repeat match type of Run with context[match ?x with _=>_ end]=>destruct x end;try discriminate Run;repeat match type of Run with context[if ?c then _ else _]=>destruct c end;try discriminate Run.
Qed.
  Example gc_rest2_returns:lr2 Yc4=Some[panLang.Const(n2w 1)].
Proof. vm_compute;reflexivity. Qed.
Lemma YfxA {F}(u last:state 64 F)v:evaluate(Yc4,u)=(Some(panSem.Return v),last) ->v=ValWord(n2w 1).
Proof.
intro Run;destruct(Yfx9 _ _ gc_rest2_returns Yc4 u u last v(reached_root _ _)Run)as(e&st& [<-|[]] &_&Read).
cbn in Read;injection Read as<-;reflexivity.
Qed.
  Definition Ytf(p:prog 64):bool:=match p with Seq(panLang.Call _ f _)_=>bool_decide(f=strlit "start_child") |_=>false end.
Definition YfxB:=match prefix_target Ytf[]Yc4 with Some(Seq(panLang.Call _ _ a)_)=>a|_=>[]end.
Definition Yio:prog 64:=panLang.Call(Some(None,None))(strlit "start_child")YfxB.
Example sc_cut:prefix_target Ytf[]Yc4=Some(Seq Yio(panLang.Return(panLang.Const(n2w 1)))).
Proof. vm_compute;reflexivity. Qed.
  End Qyq.
