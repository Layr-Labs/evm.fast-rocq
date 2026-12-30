From Candidate Require Import ProofBatch0000 ProofBatch0023 ProofBatch0025 ProofBatch0045 ProofBatch0012 ProofBatch0007 ProofBatch0026 ProofBatch0073 ProofBatch0013 ProofBatch0077 ProofBatch0054 ProofBatch0006 ProofBatch0056 ProofBatch0002 ProofBatch0055 ProofBatch0057 ProofBatch0076 ProofBatch0040 ProofBatch0047 ProofBatch0058 ProofBatch0011 ProofBatch0062 ProofBatch0044 ProofBatch0003 ProofBatch0035 ProofBatch0088 ProofBatch0074 ProofBatch0051 ProofBatch0024 ProofBatch0028 ProofBatch0021 ProofBatch0022 ProofBatch0018 ProofBatch0046 ProofBatch0039 ProofBatch0060 ProofBatch0036 ProofBatch0009 ProofBatch0042 ProofBatch0080 ProofBatch0053 ProofBatch0034 ProofBatch0001 ProofBatch0065 ProofBatch0066 ProofBatch0005 ProofBatch0082 ProofBatch0014 ProofBatch0041 ProofBatch0084 ProofBatch0081 ProofBatch0064 ProofBatch0087 ProofBatch0069 ProofBatch0071 ProofBatch0086 ProofBatch0059 ProofBatch0038 ProofBatch0061 ProofBatch0010 ProofBatch0067 ProofBatch0020 ProofBatch0075 ProofBatch0049 ProofBatch0029 ProofBatch0032 ProofBatch0037 ProofBatch0050 ProofBatch0043 ProofBatch0052 ProofBatch0072 ProofBatch0004 ProofBatch0008 ProofBatch0063 ProofBatch0068 ProofBatch0030 ProofBatch0070 ProofBatch0031 ProofBatch0033 ProofBatch0019 ProofBatch0079 ProofBatch0078 ProofBatch0085 ProofBatch0083.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.HOL.src.list.src Require list.
From Galette.HOL.src.list.src.list Require extra.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.compiler.encoders.asm Require asm.
From Galette.cakeml.pancake Require panLang.
From Galette.cakeml.pancake.semantics Require panSem panProps pan_commonProps.
From InitE.Guest Require Ast HostMemory.
From InitE.InitE Require Parameters SourceSemantics SourceAllocation.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.HOL.src.coretypes Require option.
From Stdlib Require ZArith.
From Galette.cakeml.semantics.ffi Require ffi.
Module QbLf.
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
Import QT QU Qax Qcl Qdu Qaf Qao QJ QcP QN QFs Qam QCI.
Open Scope N_scope.
Local Abbreviation clear_storage:= (Yi guestFn_destroy_storage).
Local Abbreviation Yus:= (Yi guestFn_sk_make).
Local Definition storage_mark(p:prog 64):bool:=match p with Call(Some(None,None))f[panLang.Load One(Op asm.Add[Var Global g;Const off]);Var Local k;Const v] =>bool_decide(f=strlit "htab_set") &&bool_decide(g=strlit "ts") &&bool_decide(off=n2w 24) &&bool_decide(k=strlit "k") &&bool_decide(v=n2w 1)
|_=>false end.
Local Definition YfuW(p:prog 64):bool:=match p with|Seq a b=>storage_mark a&&negb(storage_mark b)
|DecCall k One f _ b=>storage_mark b&&bool_decide(k=strlit "k")&&bool_decide(f=strlit "sk_make")
|_=>false end.
Local Definition YfuX(p:prog 64):bool:=match p with Seq a _=>storage_mark a|_=>false end.
Local Definition YfuY:=Eval vm_compute in call_closure 5000[](Qdu.callees clear_storage).
Local Definition in_clear f:=existsb(fun k=>bool_decide(k=f))YfuY.
Local Definition YfuZ(p:prog 64):bool:=match p with Call _ f _|DecCall _ _ f _ _=>bool_decide(f=strlit "htab_set")&&negb(storage_mark p)
|_=>false end.
Local Example storage_mark_checked:YzL storage_mark YfuW YlH/\
excludes_site(YhY storage_mark YfuW)(fun _=>true)clear_storage=true/\
forallb(YaG YfuZ in_clear)(functions guestAst)=true/\
excludes_site YfuZ in_clear clear_storage=true/\
forallb(YaG YfuX in_clear)(functions guestAst)=true/\
excludes_site YfuX in_clear clear_storage=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Example storage_key_decl:FLOOKUP Yh(strlit "sk_make")=Some([(strlit "addr",One);(strlit "key",One)],(Yus,One)).
Proof. vm_compute;reflexivity. Qed.
Local Opaque evaluate Yh.
Local Strategy opaque[in_clear].
Local Lemma Yfua {F}(en caller:state 64 F)site args:code en=Yh ->reached clear_storage en site caller ->YN site(strlit "htab_set")args ->storage_mark site=true.
Proof.
intros Code At Call.
destruct storage_mark_checked as(_&_&Sites&Safe&_).
pose proof(YaU _ _ Sites _ _ _ _ Code Safe At)as Good.
destruct site;cbn[YN]in Call;try contradiction;destruct Call as[-> ->];cbn[YfuZ]in Good;apply Bool.negb_false_iff;exact Good.
Qed.
Theorem Yfub {F}(en caller:state 64 F)site args buf:code en=Yh ->FLOOKUP(globals en)(strlit "sk_buf")=Some(ValWord buf) ->w2n buf+52<=dimword 64 ->reached clear_storage en site caller ->YN site(strlit "htab_set")args ->Ya caller(strlit "k")buf.
Proof.
intros Code Buf Fit At Call.
destruct storage_mark_checked as((Decl&Parents) &Root&_&_&Local&Scope).
pose proof(Yfua en caller site args Code At Call)as Mark.
destruct(Yf2 storage_mark YfuW YlH Decl Parents clear_storage en caller site
Code Root eq_refl At Mark)as(p&s&Visit&Edge& [Parent|(f&xs&ls&rt&Bad&_)]);[|discriminate Bad].
pose proof(YaU _ _ Local _ _ _ _ Code Scope Visit)as Only.
pose proof(YP _ _ Code _ _ Visit)as Cs.
destruct p;try discriminate Parent.
- change(storage_mark p1=false)in Only.
change(storage_mark p1&&negb(storage_mark p2)=true)in Parent.
rewrite Only in Parent;discriminate Parent.
- destruct s0;try discriminate Parent.
cbn[YfuW]in Parent;apply andb_true_iff in Parent as[Both Name];apply andb_true_iff in Both as[_ Slot].
apply bool_decide_spec in Name,Slot;subst.
inversion Edge;subst.
+match goal with Entry:QJ.entry_call s(strlit "sk_make")_ _ _ _|-_=>pose proof Entry as(vs&Operands&Lookup&Tick);pose proof(Yaj s _ _ _ _ _ _ _ _ Cs storage_key_decl Lookup)as ->end.
discriminate Mark.
+match goal with Entry:QJ.entry_call s(strlit "sk_make")_ _ _ _|-_=>pose proof Entry as(vs&Operands&Lookup&Tick);pose proof(Yaj s _ _ _ _ _ _ _ _ Cs storage_key_decl Lookup)as ->end.
assert(ReachedKey:reached clear_storage en Yus(set_locals ls(dec_clock s))).
{ refine(reached_child _ _ _ _ _ _ Visit _);eapply bound_run;eassumption. }
assert(Global:FLOOKUP(globals(set_locals ls(dec_clock s)))(strlit "sk_buf")=Some(ValWord buf)).
{ rewrite(Ym9 en _ _ _(or_intror(or_introl eq_refl))Code ReachedKey);
[exact Buf|cbn[transfer_table_bindings List.map List.In];tauto]. }
match goal with KeyRun:evaluate(Yus,set_locals ls(dec_clock s))=(Some(panSem.Return ?ret),_)|-_=>pose proof(YED(set_locals ls(dec_clock s))_ buf ret Cs Global Fit KeyRun)as ->end.
unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
Qed.
Local Lemma Yfuc p args:storage_mark p=true ->YN p(strlit "htab_set")args ->exists field value,args=[field;Var Local(strlit "k");value].
Proof.
intros Mark Call;unfold storage_mark in Mark.
repeat match type of Mark with|context[match ?x with _=>_ end]=>first[is_var x;destruct x;try discriminate Mark|fail 1]end;try discriminate Mark.
cbn[YN]in Call;destruct Call as[-> <-].
apply andb_true_iff in Mark as[Prefix _];apply andb_true_iff in Prefix as[_ Key].
apply bool_decide_spec in Key;subst;eauto.
Qed.
Local Example storage_mark_decl:FLOOKUP Yh(strlit "htab_set")=Some(
[(strlit "t",One);(strlit "key",One);(strlit "value",One)],(Yi guestFn_htab_set,One)).
Proof. vm_compute;reflexivity. Qed.
Theorem Yfud {F}(en caller:state 64 F)site args buf ls rt:code en=Yh ->FLOOKUP(globals en)(strlit "sk_buf")=Some(ValWord buf) ->w2n buf+52<=dimword 64 ->reached clear_storage en site caller ->YN site(strlit "htab_set")args ->QJ.entry_call caller(strlit "htab_set")args(Yi guestFn_htab_set)ls rt ->Ya(set_locals ls(dec_clock caller))(strlit "key")buf.
Proof.
intros Code Buf Fit At Call Enter.
pose proof(Yfub en caller site args buf Code Buf Fit At Call)as Key.
destruct(Yfuc site args(Yfua en caller site args Code At Call)Call)as(field&value& ->).
destruct Enter as(vs&Args&Lookup&Tick).
cbn[extra.OPT_MMAP eval]in Args;rewrite Key in Args.
destruct(eval caller field)as[tab|]in Args;[|discriminate Args].
destruct(eval caller value)as[val|]in Args;[injection Args as<-|discriminate Args].
unfold lookup_code in Lookup;rewrite(YP _ _ Code _ _ At),storage_mark_decl in Lookup.
destruct(_&&_)%bool in Lookup;[|discriminate Lookup].
injection Lookup as<- _.
unfold Ya;cbn[set_locals locals list.ZIP list.MAP List.map].
rewrite FLOOKUP_FUPDATE_LIST;reflexivity.
Qed.
End QbLf.
Module QbLg.
Import Base Classical.
Import words alignment.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QaA QY QjS QT QU QZ QaH QQ QgH Qoy Qbh QaI QJ1 Qb34 QN Qaq Qas QaQ QuY Qae Qa3 QlH QaW QeQ Qcp Qad.
Open Scope N_scope.
Local Lemma transaction_field_fits spec:List.In spec tx_rows ->record_offset spec+8<=72.
Proof.
cbn[tx_rows List.In];intros[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]]];vm_compute;discriminate.
Qed.
Theorem Yfue {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp spec r key value ret:let R:=fun st=>Yao st bs pl rows n bo arr tx log builder msg fence first in
R s ->List.In spec tx_rows ->Yj s tx(record_offset spec)=Word(Yx r) ->YaP s hp r ->Yo s hp ->aligned 3 hp ->w2n hp<=w2n Yz ->YM7 s hp r key ->mapped s ->Ya s(strlit "t")(Yx r) ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(Yi guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->R t/\(forall off,off+8<=72 ->Yj t tx off=Yj s tx off) /\
(forall peer,List.In peer tx_rows ->
(peer=spec \/Yf1 s tx peer) ->Yf1 t tx peer) /\
forall b len a,YS bs pl rows n bo arr tx log builder fence first b len ->YB b len a ->memory t a=memory s a.
Proof.
intros R Layout Member Slot Linked Ptr Align Limit Key Map T K V Run.
destruct(YeYb s t bs pl rows n bo arr tx log builder msg fence first
transaction_fields spec r hp key value ret Layout Member Slot Linked Ptr Align Limit Key Map T K V Run)as(stop&target&Stop&Span&Address&Size&New&Tables&Keep).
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
apply(YqF t hp stop other(proj1 Span)).
destruct(evaluate_invariants _ _ _ _ Run)as(Domain&_&Byte&_).
apply(Yeq s t hp other Row Domain Byte).
assert(Apart:Yaw(YZ other)r).
{ exact(Yeob s bs pl rows n bo arr tx log builder msg fence first
hp spec peer r other Layout Ptr Member InPeer(not_eq_sym Different)Slot(proj1 Linked)Other(proj1 Row)). }
intros b len a Seg Cell.
destruct(proj1 Row)as(Base&Width&Wide&Contents).
destruct(Ycw s hp _ _ _ _ Contents Base Wide b len Seg)as(Low&Len&Top).
exact(Ykr s t hp r key value ret(proj1 Linked)Ptr Limit Map T K V Run
b len a Low Len Top((proj1(Yfk _ _))Apart b len Seg)Cell).
Qed.
Theorem Yfuf {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp spec r key value ret:let R:=fun st=>Yao st bs pl rows n bo arr tx log builder msg fence first in
R s ->List.In spec tx_rows ->Yj s tx(record_offset spec)=Word(Yx r) ->YaP s hp r ->Yo s hp ->aligned 3 hp ->w2n hp<=w2n Yz ->YM7 s hp r key ->mapped s ->Ya s(strlit "t")(Yx r) ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(Yi guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->R t/\(forall off,off+8<=72 ->Yj t tx off=Yj s tx off) /\
(forall peer,List.In peer tx_rows ->
(peer=spec \/Yf1 s tx peer) ->Yf1 t tx peer).
Proof.
intros R Layout Member Slot Linked Ptr Align Limit Key Map T K V Run.
destruct(Yfue s t bs pl rows n bo arr tx log builder msg fence first
hp spec r key value ret Layout Member Slot Linked Ptr Align Limit Key Map T K V Run)as(Tables&Cells&Links&Regions).
exact(conj Tables(conj Cells Links)).
Qed.
Theorem Yfug {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp spec r key value ret:let R:=fun st=>Yao st bs pl rows n bo arr tx log builder msg fence first in
R s ->List.In spec tx_rows ->Yj s tx(record_offset spec)=Word(Yx r) ->YaP s hp r ->Yo s hp ->aligned 3 hp ->w2n hp<=w2n Yz ->YJX(Yx r)(array_order(table_arrays_at r))(YcX(table_arrays_at r))key hp(Yau r) ->mapped s ->Ya s(strlit "t")(Yx r) ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(Yi guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->R t/\(forall off,off+8<=72 ->Yj t tx off=Yj s tx off) /\
(forall peer,List.In peer tx_rows ->
(peer=spec \/Yf1 s tx peer) ->Yf1 t tx peer).
Proof.
intros R Layout Member Slot Linked Ptr Align Limit Key Map T K V Run.
exact(Yfuf s t bs pl rows n bo arr tx log builder msg fence first
hp spec r key value ret Layout Member Slot Linked Ptr Align Limit(or_introl Key)Map T K V Run).
Qed.
End QbLg.
Module QbLh.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qbe QY QT QaA QgJ QbLa QbLb QbLe Qb09 QU Qax QdI QZ Qair QQ Qa6 QgH Qdu Qfb Qa9 QQ2 Qab QdT QHS QeI Qah Qb9 Qaf Qao QacO QJ Qbu QbLf QaI QTW QbLg QN Qaq Qas Qaz Qbv QaQ QuY Qae Qa3 Qea Qam QlH QaW QCI Qcp Qad.
Open Scope N_scope.
Local Abbreviation clear_storage:= (Yi guestFn_destroy_storage).
Local Abbreviation table_set:= (Yi guestFn_htab_set).
Local Abbreviation Yus:= (Yi guestFn_sk_make).
Local Definition mark_call f:=bool_decide(f=strlit "htab_set").
Local Definition key_call f:=bool_decide(f=strlit "sk_make").
Definition storage_clear_summarized_call f:=mark_call f||key_call f||bool_decide(f=strlit "jdel").
Local Definition clear_site(p:prog 64):bool:=match p with Call _ f _|DecCall _ _ f _ _=>storage_clear_summarized_call f|_=>false end.
Local Definition clear_names:=Eval vm_compute in call_closure 5000[](Qdu.callees clear_storage).
Local Definition in_clear f:=existsb(fun k=>bool_decide(k=f))clear_names.
Local Definition prefix_callee f:=arithmetic_reader 10 f||mark_call f||key_call f.
Local Definition prefix_leaf p:=arithmetic_read_only(arithmetic_reader 10)p.
Local Example storage_clear_prefix_checked:forallb(YaG clear_site in_clear)(functions guestAst)=true/\
reached_prefix_check clear_site in_clear prefix_leaf prefix_callee clear_storage=true.
Proof. vm_compute;split;reflexivity. Qed.
Local Example clear_prefix_decls:FLOOKUP Yh(strlit "htab_set")=Some(
[(strlit "t",One);(strlit "key",One);(strlit "value",One)],(table_set,One)) /\
FLOOKUP Yh(strlit "sk_make")=Some([(strlit "addr",One);(strlit "key",One)],(Yus,One)) /\
YeH(strlit "htab_set")=true/\YeH(strlit "sk_make")=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Opaque evaluate Yh arithmetic_reader arithmetic_read_only.
Local Definition storage_mark_row:=Build_record_table 24 52 56 32.
Local Lemma transaction_field_fits spec:List.In spec tx_rows ->record_offset spec+8<=72.
Proof.
cbn[tx_rows List.In];intros[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]]];vm_compute;discriminate.
Qed.
Theorem YTK {F}(en caller:state 64 F)site f args
bs pl rows n bo arr tx log builder msg fence first:let R:=fun st=>Yao st bs pl rows n bo arr tx log builder msg fence first in
mapped en ->R en ->YbZ en bs tx ->Yb1 en tx ->Yak bs tx ->FLOOKUP(globals en)sk_key=Some(ValWord(YE bs)) ->
(forall spec,List.In spec tx_rows ->Yf1 en tx spec) ->reached clear_storage en site caller ->YN site f args ->storage_clear_summarized_call f=true ->R caller/\YbZ caller bs tx/\Yb1 caller tx/\
(forall spec,List.In spec tx_rows ->Yf1 caller tx spec) /\
(forall off,off+8<=72 ->Yj caller tx off=Yj en tx off) /\
(forall a,scratchStart<=w2n a ->memory caller a=memory en a) /\
(forall a,YB msg 176 a ->memory caller a=memory en a).
Proof.
intros R Map Ready Reads Floor Order Key Linked At Call Marker.
set(P:=fun s=>R s/\YbZ s bs tx/\Yb1 s tx/\
(forall spec,List.In spec tx_rows ->Yf1 s tx spec) /\
(forall off,off+8<=72 ->Yj s tx off=Yj en tx off) /\
(forall a,scratchStart<=w2n a ->memory s a=memory en a) /\
(forall a,YB msg 176 a ->memory s a=memory en a)).
assert(MemberMark:List.In storage_mark_row tx_rows)by(right;right;left;reflexivity).
assert(Fit:w2n(YE bs)+52<=dimword 64).
{ pose proof(proj2 Order);pose proof(w2n_lt tx);lia. }
assert(Same:forall s t,Yy t=Yy s ->memaddrs t=memaddrs s ->be t=be s ->P s ->P t).
{ intros s t Data Dom Byte(Tables&Indexes&Ordered&Links&Cells&Scratch&Message);split.
- exact(YzR s t bs pl rows n bo arr tx log builder msg fence first Data Dom Byte Tables).
- split.
+exact(YEz s t bs tx Indexes(f_equal snd Data)Dom Byte(f_equal fst Data)).
+assert(Keep:forall off,Yj t tx off=Yj s tx off)by(intro off;exact(f_equal(fun m=>m(tx+n2w off)%w)(f_equal fst Data))).
split;[apply(YhK s t tx Ordered);intros spec _;apply Keep|].
split.
*intros spec Member;exact(YBi s t tx spec Data Dom Byte(Links spec Member)).
*split.
{ intros off FitOff;rewrite Keep;exact(Cells off FitOff). }
split.
{ intros a High;rewrite(f_equal fst Data:memory t=memory s);exact(Scratch a High). }
intros a Cell;rewrite(f_equal fst Data:memory t=memory s);exact(Message a Cell). }
assert(Mark:clear_site site=true).
{ destruct site;cbn[YN]in Call;try contradiction;destruct Call as[-> ->];exact Marker. }
destruct storage_clear_prefix_checked as(Closed&Prefix).
refine(Ydci clear_storage en P Same Map clear_site in_clear prefix_leaf prefix_callee
clear_storage en site caller _ _ Closed Prefix(reached_root _ _)(conj Ready(conj Reads(conj Floor(conj Linked(conj(fun _ _=>eq_refl)(conj(fun _ _=>eq_refl)(fun _ _=>eq_refl)))))))At Mark).
- intros p Good s r t Visit Live Run Flow.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
exact(Same s t(Ydq _(@YbV F 10)p Good s t r(YP _ _(proj1 Map)_ _ Visit)Run)Dom Byte Live).
- intros p name xs Good Here s body ls rt r t Visit Live Enter Run Flow.
unfold prefix_callee in Good;repeat rewrite orb_true_iff in Good;destruct Good as[[Read|Write]|Make].
all:pose proof(YP _ _(proj1 Map)_ _ Visit)as Code.
all:pose proof Enter as(vs&Operands&Lookup&Tick).
+rewrite Code in Lookup.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
exact(Same s t(@YbV F 10 name Read vs body ls rt Lookup(set_locals ls(dec_clock s))t r Code Run)Dom Byte Live).
+unfold mark_call in Write;apply bool_decide_spec in Write;subst name.
destruct(YcD s t(strlit "htab_set")xs body ls rt r Code(proj1(proj2(proj2 clear_prefix_decls)))Enter Run Flow)as(ret& ->).
pose proof(Yaj s _ _ _ _ _ _ _ _ Code(proj1 clear_prefix_decls)Lookup)as ->.
set(z:=set_locals ls(dec_clock s))in*.
assert(Entered:reached clear_storage en table_set z).
{ refine(reached_child _ _ _ _ _ _ Visit _).
destruct p;cbn[YN]in Here;try contradiction;destruct Here as[-> ->].
- exact(called_run _ _ _ _ _ _ _ Enter).
- exact(bound_run _ _ _ _ _ _ _ _ _ Enter). }
destruct(Same s z eq_refl eq_refl eq_refl Live)as(Tables&Indexes&Ordered&Links&Cells&Scratch&Message).
assert(Operand:Ya z(strlit "key")(YE bs)).
{ exact(Yfud en s p xs(YE bs)ls rt(proj1 Map)Key Fit Visit Here Enter). }
assert(Rows:forall hp row,Yj z tx 24=Word(Yx row) ->Ybd z hp row ->YaP z hp row).
{ intros hp row Slot ReadyRow.
destruct(Links storage_mark_row MemberMark)as(h&current&H&Current&L).
change(Yj z tx 24=Word(Yx current))in Current.
rewrite Slot in Current;injection Current as Address.
assert(Eq:current=row)by(exact(Ya8 z h hp current row(proj1 L)ReadyRow(eq_sym Address))).
subst current;exact(conj ReadyRow(proj2 L)). }
assert(Supported:forall hp row key,Yo z hp ->Yj z tx 24=Word(Yx row) ->Ybd z hp row ->Ya z(strlit "key")key ->YaP z hp row/\
YJX(Yx row)(array_order(table_arrays_at row))
(YcX(table_arrays_at row))key hp(Yau row)).
{ intros hp row key Heap Slot Row KeyRead;split;[exact(Rows hp row Slot Row)|].
assert(Eq:key=YE bs)by(unfold Ya in Operand,KeyRead;rewrite Operand in KeyRead;now injection KeyRead);subst key.
destruct(YyY z bs pl rows n bo arr tx log builder msg fence first
storage_mark_row(Yx row)Tables MemberMark Slot)as(h&actual&Hp&_&Address&Binding&Actual&_).
unfold Yo in Heap,Hp;rewrite Heap in Hp;injection Hp as<-.
assert(SameRow:actual=row)by(exact(Ya8 z hp hp actual row Actual Row Address)).
subst actual;left;left.
apply(YdcW z bs tx storage_mark_row row Ordered MemberMark(proj2 Order)Slot).
rewrite(proj1(proj2 Binding));reflexivity. }
destruct(YfuU en z t bs pl rows n bo arr tx log builder msg fence first
ret Map Tables Indexes Entered Supported Run)as(Next&ReadNext).
pose proof Tables as(hp&old&fresh&warm&Ptr&Align&Hi&_&_&_&_&_&_&Ts&_).
destruct(Y07 en z tx(proj1 Map)Entered Ts)as(tab&key&_&Field&T&K&V).
destruct(YyY z bs pl rows n bo arr tx log builder msg fence first
storage_mark_row tab Tables MemberMark Field)as(h&row&Hp&_&Address&_&ReadyRow&_).
unfold Yo in Ptr,Hp;rewrite Ptr in Hp;injection Hp as<-;subst tab.
destruct(Supported hp row key Ptr Field ReadyRow K)as(Selected&Query).
destruct(Yfug z t bs pl rows n bo arr tx log builder msg fence first
hp storage_mark_row row key(n2w 1)ret Tables MemberMark Field Selected Ptr Align Hi Query(path_mapped _ _ _ _ Map Entered)T K V Run)as(_&RecordCell&RowFrame).
split;[exact Next|split;[exact ReadNext|split]].
{ apply(YhK z t tx Ordered);intros spec MemberSpec.
exact(RecordCell(record_offset spec)(transaction_field_fits spec MemberSpec)). }
split.
*intros spec MemberSpec;exact(RowFrame spec MemberSpec(or_intror(Links spec MemberSpec))).
*split.
{ intros off FitOff;rewrite RecordCell by exact FitOff;exact(Cells off FitOff). }
split.
{ intros a High.
rewrite(YfuM en z t bs pl rows n bo arr tx log builder msg fence first
ret a Map Tables Entered Run High).
exact(Scratch a High). }
intros a Cell.
rewrite(YfuP en z t bs pl rows n bo arr tx log builder msg fence first
ret a Map Tables Entered Run Cell).
exact(Message a Cell).
+unfold key_call in Make;apply bool_decide_spec in Make;subst name.
destruct(YcD s t(strlit "sk_make")xs body ls rt r Code(proj2(proj2(proj2 clear_prefix_decls)))Enter Run Flow)as(ret& ->).
pose proof(Yaj s _ _ _ _ _ _ _ _ Code(proj1(proj2 clear_prefix_decls))Lookup)as ->.
set(z:=set_locals ls(dec_clock s))in*.
assert(Entered:reached clear_storage en Yus z).
{ refine(reached_child _ _ _ _ _ _ Visit _).
destruct p;cbn[YN]in Here;try contradiction;destruct Here as[-> ->].
- exact(called_run _ _ _ _ _ _ _ Enter).
- exact(bound_run _ _ _ _ _ _ _ _ _ Enter). }
destruct(Same s z eq_refl eq_refl eq_refl Live)as(Tables&Indexes&Ordered&Links&Cells&Scratch&Message).
assert(Installed:FLOOKUP(globals z)sk_key=Some(ValWord(YE bs))).
{ rewrite(Ym9 en z clear_storage Yus(or_intror(or_introl eq_refl))(proj1 Map)Entered).
- exact Key.
- cbn[sk_key transfer_table_bindings List.map List.In];tauto. }
destruct(YfuV z t bs pl rows n bo arr tx log builder msg fence first
ret Code Installed Order Tables Indexes Run)as(Next&ReadNext).
destruct(Yjw z t(YE bs)ret Code Installed Fit Run)as(Names&Words).
pose proof Tables as(hp&old&fresh&warm&Ptr&_&Hi&_&TxFence&Fence&Msg&First&_).
assert(Stop:Yo t hp)by(unfold Yo;now rewrite Names).
assert(Buffer:YS bs pl rows n bo arr tx log builder fence first(YE bs)64)by(left;apply active_key_region).
destruct(evaluate_invariants _ _ _ _ Run)as(Domain&_&Byte&_).
assert(Writes:forall a,w2n a+8<=w2n hp ->
(w2n a+8<=w2n(YE bs) \/w2n(YE bs)+64<=w2n a) ->memory t a=memory z a)by(intros a _ Bounds;apply Words;lia).
destruct(YTZ z t bs pl rows n bo arr tx log builder msg fence first
hp hp(YE bs)64 Tables Ptr Stop(N.le_refl _)Buffer(proj2 Order)Domain Byte Writes)as(Keep&RowFrame).
split;[exact Next|split;[exact ReadNext|split]].
{ apply(YhK z t tx Ordered);intros spec MemberSpec.
exact(Keep(record_offset spec)(transaction_field_fits spec MemberSpec)). }
split.
*intros spec MemberSpec;exact(RowFrame spec MemberSpec(Links spec MemberSpec)).
*split.
{ intros off FitOff;rewrite Keep by exact FitOff;exact(Cells off FitOff). }
split.
{ intros a High;rewrite Words;[exact(Scratch a High)|right].
change(w2n hp<=scratchStart)in Hi;pose proof(proj2 Order);lia. }
intros a Cell;rewrite Words;[exact(Message a Cell)|right].
unfold YB in Cell;pose proof(proj2 Order);lia.
Qed.
Theorem Yfuh {F}(en caller:state 64 F)site f args
bs pl rows n bo arr tx log builder msg fence first:let R:=fun st=>Yao st bs pl rows n bo arr tx log builder msg fence first in
mapped en ->R en ->YbZ en bs tx ->Yb1 en tx ->Yak bs tx ->FLOOKUP(globals en)sk_key=Some(ValWord(YE bs)) ->
(forall spec,List.In spec tx_rows ->Yf1 en tx spec) ->reached clear_storage en site caller ->YN site f args ->storage_clear_summarized_call f=true ->R caller/\YbZ caller bs tx/\Yb1 caller tx/\
(forall spec,List.In spec tx_rows ->Yf1 caller tx spec) /\
(forall off,off+8<=72 ->Yj caller tx off=Yj en tx off) /\
(forall a,scratchStart<=w2n a ->memory caller a=memory en a).
Proof.
intros R Map Ready Reads Floor Order Key Linked At Call Marker.
destruct(YTK en caller site f args
bs pl rows n bo arr tx log builder msg fence first Map Ready Reads Floor Order Key Linked At Call Marker)as(Tables&Indexes&Ordered&Links&Cells&Scratch&Message).
exact(conj Tables(conj Indexes(conj Ordered(conj Links(conj Cells Scratch))))).
Qed.
End QbLh.
Module Q0V.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import QaA Qar QY QZ QaD QgU Qbs QeI QEY Qbh QaI Qaq Qas Qae Qad.
Open Scope N_scope.
Theorem Yfui {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp stop:Yao s bs pl rows n bo arr tx log builder msg fence first ->YbZ s bs tx ->Yo s hp ->Yo t stop ->aligned 3 stop ->w2n hp<=w2n stop<=w2n Yz ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") ->memaddrs t=memaddrs s ->be t=be s ->Yxo s t hp log ->Yao t bs pl rows n bo arr tx log builder msg fence first/\YbZ t bs tx.
Proof.
intros Tables Read Ptr Stop Al Span Before After BG TG Domain Byte Write.
split.
- exact(YeXK s t bs pl rows n bo arr tx log builder msg fence first hp stop
Tables Ptr Stop Al Span Before After BG TG Domain Byte Write).
- pose proof Tables as(h&past&fresh&warm&Heap&_&_&BsTx&TxFence&Fence&Msg&First&_).
unfold Yo in Ptr,Heap;rewrite Ptr in Heap;injection Heap as<-.
refine(Ydbu s t bs pl rows n bo arr tx log builder msg fence first hp stop
Tables Read Ptr Stop(proj1 Span)Domain Byte _ _ _).
+unfold Yj;apply Write;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
+unfold Yj;apply Write;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
+intros base off row Which Slot Ready Away b len cell Seg Cell.
assert(J:YS bs pl rows n bo arr tx log builder fence first log YJ).
{ left;left;unfold Ybq;right;right;right;left;right;split;reflexivity. }
destruct(proj1 Ready)as(B&W&Wide&Contents).
destruct(Ycw s hp _ _ _ _ Contents B Wide b len Seg)as(_&_&Top).
specialize(Away log YJ b len J Seg).
unfold YB in Cell;unfold YV in Away;apply Write;lia.
Qed.
End Q0V.
Module QbLi.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QaA QY QT QFQ QU QZ QaD QgU QaH QQ QgH QQ2 Qab Qbs QeI Qgl Qac Qah Qb9 QJ Qi5 Q0V QaI QbLc QJ1 QTW QbLd QbLg Qas QaQ QuY Qae Qa3 Qea QlH QaW Qcp Qad.
Import Qaq.
Open Scope N_scope.
Local Abbreviation commit:= (Yi guestFn_modify_state_commit).
Local Abbreviation jset:= (Yi guestFn_jset).
Local Definition account_row:=Build_record_table 16 20 24 32.
Local Lemma transaction_field_fits spec:List.In spec tx_rows ->record_offset spec+8<=72.
Proof.
cbn[tx_rows List.In];intros[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]]];vm_compute;discriminate.
Qed.
Theorem Yfuj {F}(en s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first ret:let R:=fun st=>Yao st bs pl rows n bo arr tx log builder msg fence first in
mapped en ->R s ->YbZ s bs tx ->Yb1 s tx ->
(forall spec,List.In spec tx_rows ->Yf1 s tx spec) ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbH)) ->reached commit en jset s ->
(forall z hp row key,Ya s(strlit "key")key ->reached jset s(Yi guestFn_htab_set)z ->Yo z hp ->Yj z tx 16=Word(Yx row) ->Ybd z hp row ->Ya z(strlit "key")key ->Yau row=20 ->w2n tx+72<=w2n(Yx row) ->YM7 z hp row key) ->evaluate(jset,s)=(Some(panSem.Return ret),t) ->R t/\YbZ t bs tx/\Yb1 t tx/\
(forall spec,List.In spec tx_rows ->Yf1 t tx spec) /\
forall a,YB msg 176 a ->memory t a=memory s a.
Proof.
intros R Map Tables Reads Floor Links Before After Log Cap Visit Supported Run.
pose proof Tables as(hp&old&fresh&warm&Ptr&Al&Limit&BsTx&TxFence&Fence&Msg&First&Block&Ts&_).
destruct(YyK en s tx(proj1 Map)Visit Ts)as(tab&key&value&_&Field&T&K&V).
destruct(YDE jset s s t hp log tab key value ret(path_mapped _ _ _ _ Map Visit)Ptr Limit ltac:(pose proof(w2n_lt hp);lia)Log Cap T K V(reached_root _ _)Run)as(z&last&rv&stop&count&At&Eval&End&_&Tab&Key&Value&Align&Span&_&Names&Domain&Byte&Write).
assert(Stop:Yo z stop)by(unfold Yo;rewrite Names,!FLOOKUP_UPDATE;reflexivity).
assert(Layout:R z/\YbZ z bs tx).
{ apply(Yfui s z bs pl rows n bo arr tx log builder msg fence first
hp stop Tables Reads Ptr Stop Align Span Before After);try assumption.
- rewrite Names,!FLOOKUP_UPDATE;reflexivity.
- rewrite Names,!FLOOKUP_UPDATE;reflexivity.
- intros addr Low Away;exact(Write addr(or_introl Low)Away). }
assert(Own:YS bs pl rows n bo arr tx log builder fence first log YJ).
{ left;left;unfold Ybq;right;right;right;left;right;split;reflexivity. }
destruct(YTZ s z bs pl rows n bo arr tx log builder msg fence first
hp stop log YJ Tables Ptr Stop(proj1 Span)Own After Domain Byte(fun addr Low Away=>Write addr(or_introl Low)ltac:(lia)))as(Cells&RowFrame).
assert(Slot:Yj z tx 16=Word tab)by(rewrite Cells by(lia);exact Field).
assert(Member:List.In account_row tx_rows)by(right;left;reflexivity).
destruct(YyY z bs pl rows n bo arr tx log builder msg fence first
account_row tab(proj1 Layout)Member Slot)as(h&row&Hp&Hi&Address&RowBinding&Ready&Apart).
unfold Yo in Stop,Hp;rewrite Stop in Hp;injection Hp as<-;subst tab.
assert(Size:Yau row=20)by(exact(proj1(proj2 RowBinding))).
assert(Lower:w2n tx+72<=w2n(Yx row))by(exact(Floor account_row _ Member Field)).
pose proof(Supported z stop row key K At Stop Slot Ready Key Size Lower)as Query.
pose proof(path_mapped _ _ _ _(path_mapped _ _ _ _ Map Visit)At)as MapZ.
assert(Row:YaP z stop row).
{ destruct(RowFrame account_row Member(Links account_row Member))as(h&current&H&Current&Linked).
change(Yj z tx 16=Word(Yx current))in Current.
rewrite Slot in Current;injection Current as Address.
assert(Eq:current=row)by(exact(Ya8 z h stop current row(proj1 Linked)Ready(eq_sym Address))).
subst current;exact(conj Ready(proj2 Linked)). }
assert(Keep:forall base off q,(base=bs/\off=72 \/base=tx/\off=8) ->Yan z base off(Yx q) ->YaP z stop q ->Yaw(YS bs pl rows n bo arr tx log builder fence first)q ->Yaw(YZ q)row).
{ intros base off q Which ReadSlot ReadRow _.
exact(YfuT z bs pl rows n bo arr tx log builder msg fence first
stop account_row row(proj1 Layout)Stop Member ltac:(discriminate)Slot Ready base off q Which ReadSlot ReadRow). }
destruct(YfuR z last bs pl rows n bo arr tx log builder msg fence first
transaction_fields account_row row stop key value rv(proj1 Layout)Member Slot Row Stop Align Hi
Query(proj2 Layout)Keep MapZ Tab Key Value Eval)as(TablesLast&ReadsLast).
destruct(Yfue z last bs pl rows n bo arr tx log builder msg fence first
stop account_row row key value rv(proj1 Layout)Member Slot Row Stop Align Hi
Query MapZ Tab Key Value Eval)as(_&CellsLast&LinkedLast&Message).
split;[exact(Ycm last t bs pl rows n bo arr tx log builder msg fence first End TablesLast)|].
split;[exact(YdO last t bs tx End ReadsLast)|split;[|split]].
- apply(YhK s t tx Floor);intros spec MemberSpec.
change(Yj(Yl t)tx(record_offset spec)=Yj s tx(record_offset spec)).
rewrite End;change(Yj last tx(record_offset spec)=Yj s tx(record_offset spec)).
now rewrite CellsLast,Cells by(exact(transaction_field_fits spec MemberSpec)).
- intros spec MemberSpec.
exact(YBi last t tx spec(f_equal(@Yy F)End)
(f_equal(@memaddrs 64 F)End)(f_equal(@be 64 F)End)
(LinkedLast spec MemberSpec(or_intror(RowFrame spec MemberSpec(Links spec MemberSpec))))).
- intros a Cell.
assert(OwnMsg:YS bs pl rows n bo arr tx log builder fence first fence(w2n first-w2n fence))by(right;split;reflexivity).
assert(Within:YB fence(w2n first-w2n fence)a)by(unfold YB in*;lia).
change(memory(Yl t)a=memory s a);rewrite End.
change(memory last a=memory s a);rewrite(Message _ _ _ OwnMsg Within).
unfold YB in Cell;apply Write;[left;lia|lia].
Qed.
End QbLi.
Module QbLj.
Import Base.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaA QY QT QU QZ QaP Qo0 QQ QgH Qa9 QeI Qb9 Qkt Qfh Ql5 QaI QbLd Qaq Qas QaQ Qae Qa3 QaW Qcp.
Open Scope N_scope.
Theorem Yfuk {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first spec hp selected ret:let R:=fun st=>Yao st bs pl rows n bo arr tx log builder msg fence first in
let owns:=YS bs pl rows n bo arr tx log builder fence first in
R s ->YbZ s bs tx ->List.In spec tx_rows ->record_offset spec<>8 ->Yj s tx(record_offset spec)=Word(Yx selected) ->YaP s hp selected ->Yo s hp ->mapped s ->Ya s(strlit "t")(Yx selected) ->evaluate(Yi guestFn_htab_del,s)=(Some(panSem.Return ret),t) ->R t/\YbZ t bs tx.
Proof.
intros R owns Tables Reads Member Different Field Row Ptr Map Tab Run.
pose proof(proj1 Map)as Code.
assert(Contents:ret=ValWord(n2w 1) ->forall frontier row,Yo s frontier ->YaR s tx spec row ->Ybd s frontier row ->YYI t frontier(Yx row)(Yau row)(table_stride row)(table_arrays_at row)).
{ intros _ frontier row Heap Bind Ready.
unfold Yo in Ptr,Heap;rewrite Ptr in Heap;injection Heap as<-.
destruct Bind as((_&Cell) &_&_).
assert(Eq:row=selected)by(apply(Ya8 s hp hp row selected Ready(proj1 Row));congruence).
subst row;exact(proj1(Yd60 s t hp selected ret(proj1 Row)(proj2 Row)Code Tab Run)). }
destruct(Yd52 s t bs pl rows n bo arr tx log builder msg fence first transaction_fields
spec(Yx selected)ret Tables Member Field Map Tab Run Contents)as(TablesT&Keep&High).
split;[exact TablesT|].
pose proof Tables as(h&past&fresh&warm&Heap&_&_&BsTx&TxFence&Fence&Msg&First&_).
unfold Yo in Ptr,Heap;rewrite Ptr in Heap;injection Heap as<-.
pose proof(evaluate_invariants _ _ _ _ Run)as(Domain&_&Byte&_).
assert(PtrT:Yo t hp)by(unfold Yo;rewrite(delete_global_read s t(strlit "heap_ptr")ret ltac:(cbn;auto)Code Run);exact Ptr).
refine(Ydbu s t bs pl rows n bo arr tx log builder msg fence first hp hp
Tables Reads Ptr PtrT(N.le_refl _)Domain Byte _ _ _).
- unfold Yj;apply(Keep tx 72);[unfold owns;left;right;auto|].
unfold YB;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
- unfold Yj;apply(Keep bs 80);[unfold owns;left;left;left;auto|].
unfold YB;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
- intros base off q Which Slot Live _ b len cell Seg Cell.
pose proof(YfuT s bs pl rows n bo arr tx log builder msg fence first
hp spec selected Tables Ptr Member Different Field(proj1 Row)base off q Which Slot Live)as ApartRows.
apply(YvN s t selected hp ret(proj1 Row)Code Tab Run).
intros(addr&size&Target&CellIn).
pose proof(ApartRows b len addr size Seg Target)as Disjoint.
unfold YV in Disjoint;unfold YB in*;lia.
Qed.
End QbLj.
Module QbLk.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QaA QY QT QU QZ QaH Qo0 QQ QgH Qa9 Qb9 Qfh Qkt Ql5 QaI Qb34 QN Qaq Qas QaQ Qae QlH QaW QeQ Qcp Qad.
Open Scope N_scope.
Local Lemma transaction_field_fits spec:List.In spec tx_rows ->record_offset spec+8<=72.
Proof.
cbn[tx_rows List.In];intros[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]]];vm_compute;discriminate.
Qed.
Theorem Yful {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp spec r ret:let R:=fun st=>Yao st bs pl rows n bo arr tx log builder msg fence first in
R s ->List.In spec tx_rows ->Yj s tx(record_offset spec)=Word(Yx r) ->YaP s hp r ->Yo s hp ->mapped s ->Ya s(strlit "t")(Yx r) ->evaluate(Yi guestFn_htab_del,s)=(Some(panSem.Return ret),t) ->R t/\(forall off,off+8<=72 ->Yj t tx off=Yj s tx off) /\
(forall peer,List.In peer tx_rows ->
(peer=spec \/Yf1 s tx peer) ->Yf1 t tx peer).
Proof.
intros R Layout Member Slot Linked Ptr Map T Run.
pose proof(proj1 Map)as Code.
destruct(Yd60 s t hp r ret(proj1 Linked)(proj2 Linked)Code T Run)as(Deleted&Links).
assert(Contents:ret=ValWord(n2w 1) ->forall frontier row,Yo s frontier ->YaR s tx spec row ->Ybd s frontier row ->YYI t frontier(Yx row)(Yau row)(table_stride row)(table_arrays_at row)).
{ intros _ frontier row Heap Bind Ready.
unfold Yo in Ptr,Heap;rewrite Ptr in Heap;injection Heap as<-.
destruct Bind as((_&Cell) &_&_).
assert(Eq:row=r)by(apply(Ya8 s hp hp row r Ready(proj1 Linked));congruence).
now subst row. }
destruct(Yd52 s t bs pl rows n bo arr tx log builder msg fence first
transaction_fields spec(Yx r)ret Layout Member Slot Map T Run Contents)as(Tables&Keep&High).
pose proof Layout as(cap&old&fresh&warm&Heap&_&_&BsTx&TxFence&Fence&Msg&First&_).
unfold Yo in Ptr,Heap;rewrite Ptr in Heap;injection Heap as<-.
assert(Stop:Yo t hp)by(unfold Yo;rewrite(delete_global_read s t(strlit "heap_ptr")ret ltac:(cbn;auto)Code Run);exact Ptr).
assert(RecordCell:forall off,off+8<=72 ->Yj t tx off=Yj s tx off).
{ intros off Fit;unfold Yj;apply(Keep tx 72).
- left;right;split;reflexivity.
- unfold YB;rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
split;[exact Tables|split;[exact RecordCell|]].
intros peer InPeer Own.
pose proof(transaction_field_fits peer InPeer)as Offset.
destruct(classic(peer=spec))as[->|Different].
- exists hp,r;split;[exact Stop|split;[now rewrite RecordCell|]].
destruct(proj1 Linked)as(Base&Width&Wide&_);exact(conj(conj Base(conj Width(conj Wide Deleted)))Links).
- destruct Own as[Impossible|(cap&other&Heap&Other&Row)];[contradiction|].
unfold Yo in Ptr,Heap;rewrite Ptr in Heap;injection Heap as<-.
exists hp,other;split;[exact Stop|split;[now rewrite RecordCell|]].
destruct(evaluate_invariants _ _ _ _ Run)as(Domain&_&Byte&_).
apply(Yeq s t hp other Row Domain Byte).
assert(Apart:Yaw(YZ other)r).
{ exact(Yeob s bs pl rows n bo arr tx log builder msg fence first
hp spec peer r other Layout Ptr Member InPeer(not_eq_sym Different)Slot(proj1 Linked)Other(proj1 Row)). }
intros b len a Seg Cell;apply(YvN s t r hp ret(proj1 Linked)Code T Run).
intros(addr&size&Target&CellIn).
pose proof(Apart b len addr size Seg Target)as Disjoint.
unfold YV in Disjoint;unfold YB in*;lia.
Qed.
End QbLk.
Module QbLl.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QaA QY QT QSL QU QaD QgU QQ QQ2 Qab Qbs QHS QeI Qac Qah Qb9 QJ QbLj Qb00 Q0V QaI QbLk QTW Qas QaQ Qae Qea QlH QaW Qcp Qad.
Open Scope N_scope.
Local Abbreviation clear_storage:= (Yi guestFn_destroy_storage).
Local Abbreviation journal_del:= (Yi guestFn_jdel).
Local Definition storage_outer_row:=Build_record_table 32 20 24 8.
Local Lemma transaction_field_fits spec:List.In spec tx_rows ->record_offset spec+8<=72.
Proof.
cbn[tx_rows List.In];intros[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]]];vm_compute;discriminate.
Qed.
Theorem Yfum {F}(en s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first ret:let R:=fun st=>Yao st bs pl rows n bo arr tx log builder msg fence first in
mapped en ->R s ->YbZ s bs tx ->Yb1 s tx ->
(forall spec,List.In spec tx_rows ->Yf1 s tx spec) ->FLOOKUP(globals en)(strlit "ts")=Some(ValWord tx) ->Yj s tx 32=Yj en tx 32 ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbH)) ->reached clear_storage en journal_del s ->evaluate(journal_del,s)=(Some(panSem.Return ret),t) ->R t/\YbZ t bs tx/\Yb1 t tx/\
(forall spec,List.In spec tx_rows ->Yf1 t tx spec).
Proof.
intros R Map Layout Indexes Floor Links Ts Outer Before After Log Cap Visit Run.
set(P:=fun st=>R st/\YbZ st bs tx/\Yb1 st tx/\
(forall spec,List.In spec tx_rows ->Yf1 st tx spec)).
assert(Same:forall u v,Yy v=Yy u ->memaddrs v=memaddrs u ->be v=be u ->P u ->P v).
{ intros u v Data Dom Byte(Tables&Reads&Ordered&Link);split.
- exact(YzR u v bs pl rows n bo arr tx log builder msg fence first Data Dom Byte Tables).
- split.
+exact(YEz u v bs tx Reads(f_equal snd Data)Dom Byte(f_equal fst Data)).
+split.
*apply(YhK u v tx Ordered);intros spec _.
exact(f_equal(fun m=>m(tx+n2w(record_offset spec))%w)(f_equal fst Data)).
*intros spec Member;exact(YBi u v tx spec Data Dom Byte(Link spec Member)). }
destruct(YXD en s tx(proj1 Map)Visit Ts)as(tab&key&_&Field&Table&Operand).
destruct(Yecx clear_storage en s t bs pl rows n bo arr tx log builder
msg fence first tab key ret Map Layout Before After Log Cap Table Operand Visit Run)as[Early|(z&last&value&Seen&Eval&Exit&Tables&T&K&Fields&Keep&hp&stop&Ptr&Stop&Align&Span&Bs&Tx&Domain&Byte&Writes)].
- destruct(evaluate_invariants _ _ _ _ Run)as(Domain&_&Byte&_).
exact(Same s t Early Domain Byte(conj Layout(conj Indexes(conj Floor Links)))).
- assert(Frame:Yxo s z hp log).
{ intros a Low Away;exact(Writes a(or_introl Low)Away). }
destruct(Yfui s z bs pl rows n bo arr tx log builder msg fence first hp stop
Layout Indexes Ptr Stop Align Span Before After Bs Tx Domain Byte Frame)as(_&ReadsZ).
assert(Own:YS bs pl rows n bo arr tx log builder fence first log YJ).
{ left;left;unfold Ybq;right;right;right;left;right;split;reflexivity. }
destruct(YTZ s z bs pl rows n bo arr tx log builder msg fence first
hp stop log YJ Layout Ptr Stop(proj1 Span)Own After Domain Byte(fun a Low Outside=>Frame a Low ltac:(lia)))as(Old&RowFrame).
assert(Ordered:Yb1 z tx).
{ apply(YhK s z tx Floor);intros spec Member;exact(Old _(transaction_field_fits spec Member)). }
assert(Slot:Yj z tx 32=Word tab)by(rewrite Fields by lia;now rewrite Outer,Field).
assert(Member:List.In storage_outer_row tx_rows)by(right;right;right;left;reflexivity).
destruct(YyY z bs pl rows n bo arr tx log builder msg fence first
storage_outer_row tab Tables Member Slot)as(h&row&Hp&Hi&Address&_&Ready&Apart).
unfold Yo in Stop,Hp;rewrite Stop in Hp;injection Hp as<-;subst tab.
assert(Selected:YaP z stop row).
{ destruct(RowFrame storage_outer_row Member(Links storage_outer_row Member))as(h&current&H&Current&Linked).
change(Yj z tx 32=Word(Yx current))in Current.
rewrite Slot in Current;injection Current as Address.
assert(Eq:current=row)by(exact(Ya8 z h stop current row(proj1 Linked)Ready(eq_sym Address))).
subst current;exact(conj Ready(proj2 Linked)). }
pose proof(path_mapped _ _ _ _ Map Seen)as M.
destruct(Yfuk z last bs pl rows n bo arr tx log builder msg fence first
storage_outer_row stop row value Tables ReadsZ Member ltac:(discriminate)Slot
Selected Stop M T Eval)as(TablesLast&ReadsLast).
destruct(Yful z last bs pl rows n bo arr tx log builder msg fence first
stop storage_outer_row row value Tables Member Slot Selected Stop M T Eval)as(_&CellsLast&LinkedLast).
apply(Same last t(f_equal(@Yy F)Exit)(f_equal(@memaddrs 64 F)Exit)(f_equal(@be 64 F)Exit)).
split;[exact TablesLast|split;[exact ReadsLast|split]].
+apply(YhK z last tx Ordered);intros spec MemberSpec;exact(CellsLast _(transaction_field_fits spec MemberSpec)).
+intros spec MemberSpec;exact(LinkedLast spec MemberSpec(or_intror(RowFrame spec MemberSpec(Links spec MemberSpec)))).
Qed.
End QbLl.
Module QbLm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qbe QaB Qcf QjF QT Qbp QaN Qac Qah Qaf QJ Qbm QN Qda Qay.
Open Scope N_scope.
Local Abbreviation clear_storage:= (Yi guestFn_destroy_storage).
Local Abbreviation journal_del:= (Yi guestFn_jdel).
Definition Y6z:list(exp 64):=[Var Local(strlit "outer");Var Local(strlit "addr")].
Definition YIr:=Call(Some(None,None))(strlit "jdel")Y6z.
Local Definition Yfun:prog 64:=panLang.Return(Const(n2w 0)).
Local Definition Yfuo:=Seq YIr Yfun.
Local Definition after_lookup:=match clear_storage with Dec _ _ _(DecCall _ _ _ _ body)=>body|_=>Skip end.
Local Definition Yfup:=match after_lookup with Seq p _=>p|_=>Skip end.
Local Definition on_hit:=match after_lookup with Seq _ q=>q|_=>Skip end.
Local Definition lookup_mark(p:prog 64):=match p with Seq(If _(panLang.Return _)Skip)(Dec _ _ _ _)=>true|_=>false end.
Local Definition Yfuq(p:prog 64):=match p with Seq(Call _ f _)(panLang.Return _) =>bool_decide(f=strlit "jdel")|_=>false end.
Local Example clear_prefix_checked:prefix_target lookup_mark[]clear_storage=Some after_lookup/\
prefix_target Yfuq[]on_hit=Some Yfuo/\
arithmetic_read_only(arithmetic_reader 10)(before_mark lookup_mark clear_storage)=true/\
arithmetic_read_only(arithmetic_reader 10)Yfup=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Example after_lookup_shape:after_lookup=Seq Yfup on_hit.
Proof. reflexivity. Qed.
Local Example journal_delete_decl:FLOOKUP Yh(strlit "jdel")=Some(
[(strlit "t",One);(strlit "key",One)],(journal_del,One)).
Proof. vm_compute;reflexivity. Qed.
Local Opaque evaluate Yh.
Theorem Yfur {F}(s t:state 64 F)ret:code s=Yh ->evaluate(clear_storage,s)=(Some(panSem.Return ret),t) ->Yy t=Yy s \/exists caller en last value,reached clear_storage s YIr caller/\
reached clear_storage s journal_del en/\Yl en=Yl caller/\
evaluate(journal_del,en)=(Some(panSem.Return value),last) /\Yl t=Yl last.
Proof.
intros Code Run.
destruct clear_prefix_checked as(Lookup&Delete&Pure&Guard).
destruct(YgK _ _ _ _ Lookup _ _ _ _ _(reached_root _ _)Run)as(u&result&Path&At&_&Suffix).
destruct(YjU _ _ _ _ _ Path _ _ Suffix)as(v&Full&Frame).
rewrite Run in Full;injection Full as<-.
rewrite after_lookup_shape in At,Suffix.
rewrite evaluate_eqn in Suffix;cbn[evaluate_body]in Suffix;rewrite fix_clock_evaluate in Suffix.
destruct(evaluate(Yfup,u))as[[out|]z]eqn:Gate.
- left;assert(Out:out=panSem.Return ret)by(congruence);assert(EndState:z=result)by(congruence).
subst out z.
destruct(YfJ _ _ _ _ _ Path)as(mid&Prefix&Entry).
pose proof(Ydq _(@YbV F 10)_ Pure s mid None Code Prefix)as Begin.
pose proof(Ydq _(@YbV F 10)_ Guard u result(Some(panSem.Return ret))
(YP _ _ Code _ _ At)Gate)as End.
change(Yy(Yl t)=Yy s).
rewrite Frame;change(Yy result=Yy s).
now rewrite End,<-Entry,Begin.
- pose proof(reached_child _ _ _ _ _ _ At(seq_right_run _ _ _ _ Gate))as Hit.
destruct(YgK _ _ _ _ Delete _ _ _ _ _ Hit Suffix)as(caller&stop&Cut&Tail&_&Exec).
destruct(YjU _ _ _ _ _ Cut _ _ Exec)as(w&Whole&Same).
rewrite Suffix in Whole;injection Whole as<-.
destruct(YaD YIr Yfun caller stop ret eq_refl Exec)as(after&Call&Return).
unfold Yfun in Return;rewrite evaluate_eqn in Return;cbn[evaluate_body eval]in Return.
injection Return as<- <-.
pose proof(reached_child _ _ _ _ _ _ Tail(seq_left_run _ _ _))as Seen.
destruct(YbE _ _ _ _ _ Call Logic.I)as(vs&body&ls&rt&value&last&Args&Look&Body&_& ->).
assert(Entered:entry_call caller(strlit "jdel")Y6z body ls rt).
{ exists vs;split;[exact Args|split;[exact Look|eapply YkH;exact Call]]. }
pose proof(YP _ _ Code _ _ Seen)as C.
unfold lookup_code in Look;rewrite C,journal_delete_decl in Look.
destruct(_&&_)%bool in Look;[injection Look as<- _ _|discriminate Look].
right;exists caller,(set_locals ls(dec_clock caller)),last,value.
split;[exact Seen|split;[|split;[reflexivity|split;[exact Body|]]]].
+exact(reached_child _ _ _ _ _ _ Seen(called_run _ _ _ _ _ _ _ Entered)).
+now rewrite Frame,Same.
Qed.
End QbLm.
Module QbLn.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QY QT QbLl QbLa QbLb QbLh QaD QQ Qa6 QHS QeI Qac Qah QaI QN Qaq Qaz QbLm Qbv QaQ Qea QlH QaW QCI.
Open Scope N_scope.
Local Abbreviation clear_storage:= (Yi guestFn_destroy_storage).
Local Abbreviation journal_del:= (Yi guestFn_jdel).
Theorem Y39 {F}(en t:state 64 F)bs pl rows n bo arr tx log builder msg fence first ret:let R:=fun st=>Yao st bs pl rows n bo arr tx log builder msg fence first in
mapped en ->R en ->YbZ en bs tx ->Yb1 en tx ->
(forall spec,List.In spec tx_rows ->Yf1 en tx spec) ->Yak bs tx ->FLOOKUP(globals en)sk_key=Some(ValWord(YE bs)) ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w YbH)) ->evaluate(clear_storage,en)=(Some(panSem.Return ret),t) ->R t/\YbZ t bs tx/\Yb1 t tx/\
(forall spec,List.In spec tx_rows ->Yf1 t tx spec) /\
(forall a,scratchStart<=w2n a ->memory t a=memory en a) /\
(forall a,YB msg 176 a ->memory t a=memory en a).
Proof.
intros R Map Ready Reads Floor Links Order Key Before After Log Cap Run.
set(P:=fun st=>R st/\YbZ st bs tx/\Yb1 st tx/\
(forall spec,List.In spec tx_rows ->Yf1 st tx spec)).
assert(Same:forall u v,Yy v=Yy u ->memaddrs v=memaddrs u ->be v=be u ->P u ->P v).
{ intros u v Data Dom Byte(Tables&Indexes&Ordered&Linked);split.
- exact(YzR u v bs pl rows n bo arr tx log builder msg fence first Data Dom Byte Tables).
- split.
+exact(YEz u v bs tx Indexes(f_equal snd Data)Dom Byte(f_equal fst Data)).
+split.
*apply(YhK u v tx Ordered);intros spec _.
exact(f_equal(fun m=>m(tx+n2w(record_offset spec))%w)(f_equal fst Data)).
*intros spec Member;exact(YBi u v tx spec Data Dom Byte(Linked spec Member)). }
destruct(Yfur en t ret(proj1 Map)Run)as[Early|(caller&z&last&value&At&Seen&Entry&Eval&Exit)].
- destruct(evaluate_invariants _ _ _ _ Run)as(Domain&_&Byte&_).
destruct(Same en t Early Domain Byte(conj Ready(conj Reads(conj Floor Links))))as(Live&Indexes&Ordered&Linked).
exact(conj Live(conj Indexes(conj Ordered(conj Linked(conj(fun a _=>f_equal(fun d=>fst d a)Early)(fun a _=>f_equal(fun d=>fst d a)Early)))))).
- destruct(YTK en caller(YIr)(strlit "jdel")Y6z
bs pl rows n bo arr tx log builder msg fence first Map Ready Reads Floor Order Key Links At
ltac:(split;reflexivity)ltac:(vm_compute;reflexivity))as(Tables&Indexes&Ordered&Linked&Whole&Scratch&Message).
destruct(Same caller z(f_equal(@Yy F)Entry)(f_equal(@memaddrs 64 F)Entry)
(f_equal(@be 64 F)Entry)(conj Tables(conj Indexes(conj Ordered Linked))))as(TablesZ&IndexesZ&OrderedZ&LinkedZ).
assert(Outer:Yj z tx 32=Yj en tx 32).
{ change(Yj(Yl z)tx 32=Yj en tx 32);rewrite Entry;exact(Whole 32 ltac:(lia)). }
pose proof Ready as(hp&old&fresh&warm&Ptr&Align&Hi&BsTx&TxFence&Fence&Msg&First&Bs&Ts&_).
pose proof(Ym9 en z clear_storage journal_del(or_intror(or_introl eq_refl))(proj1 Map)Seen)as Binding.
assert(J:FLOOKUP(globals z)(strlit "journal")=Some(ValWord log))by(rewrite Binding;[exact Log|cbn[transfer_table_bindings List.map List.In];tauto]).
assert(C:FLOOKUP(globals z)(strlit "journal_cap")=Some(ValWord(n2w YbH)))by(rewrite Binding;[exact Cap|cbn[transfer_table_bindings List.map List.In];tauto]).
destruct(Same last t(f_equal(@Yy F)Exit)(f_equal(@memaddrs 64 F)Exit)(f_equal(@be 64 F)Exit)
(Yfum en z last bs pl rows n bo arr tx log builder msg fence first value
Map TablesZ IndexesZ OrderedZ LinkedZ Ts Outer Before After J C Seen Eval))as(Live&IndexesLast&OrderedLast&LinkedLast).
split;[exact Live|split;[exact IndexesLast|split;[exact OrderedLast|split;[exact LinkedLast|]]]].
split.
+intros a High;change(memory(Yl t)a=memory en a);rewrite Exit.
change(memory last a=memory en a).
rewrite(YfuN en z last bs pl rows n bo arr tx log builder msg fence first value a
Map TablesZ Ts Outer Before After J C Seen Eval High).
change(memory(Yl z)a=memory en a);rewrite Entry;exact(Scratch a High).
+intros a Cell;change(memory(Yl t)a=memory en a);rewrite Exit.
change(memory last a=memory en a).
rewrite(YfuQ en z last bs pl rows n bo arr tx log builder msg fence first value a
Map TablesZ Ts Outer Before After J C Seen Eval Cell).
change(memory(Yl z)a=memory en a);rewrite Entry;exact(Message a Cell).
Qed.
Theorem Yfus {F}(en t:state 64 F)bs pl rows n bo arr tx log builder msg fence first ret:let R:=fun st=>Yao st bs pl rows n bo arr tx log builder msg fence first in
mapped en ->R en ->YbZ en bs tx ->Yb1 en tx ->
(forall spec,List.In spec tx_rows ->Yf1 en tx spec) ->Yak bs tx ->FLOOKUP(globals en)sk_key=Some(ValWord(YE bs)) ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w YbH)) ->evaluate(clear_storage,en)=(Some(panSem.Return ret),t) ->R t/\YbZ t bs tx/\Yb1 t tx/\
(forall spec,List.In spec tx_rows ->Yf1 t tx spec) /\
(forall a,scratchStart<=w2n a ->memory t a=memory en a).
Proof.
intros R Map Ready Reads Floor Links Order Key Before After Log Cap Run.
destruct(Y39 en t bs pl rows n bo arr tx log builder msg fence first ret
Map Ready Reads Floor Links Order Key Before After Log Cap Run)as(Tables&Indexes&Ordered&Linked&Scratch&Message).
exact(conj Tables(conj Indexes(conj Ordered(conj Linked Scratch)))).
Qed.
End QbLn.
Module QbLo.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qbe QY QT QbKu QbLi QU QaD QQ Qa6 Qab QHS QeI Qac Qah Qaf QJ Qew QbLn QaI QJ1 QN Qas Qaz Qbv QaQ QuY Qae Qa3 Qea QlH QaW QCI.
Open Scope N_scope.
Local Abbreviation commit:= (Yi guestFn_modify_state_commit).
Local Abbreviation clear_storage:= (Yi guestFn_destroy_storage).
Local Abbreviation jset:= (Yi guestFn_jset).
Local Definition commit_writer f:=bool_decide(f=strlit "jset")||bool_decide(f=strlit "destroy_storage").
Local Fixpoint indexed_commit_callee(fuel:nat)(f:funname):bool:=commit_writer f||arithmetic_reader 10 f||match fuel with|O=>false|S k=>match FLOOKUP Yh f with|Some(_,(p,_))=>checked_frame_control(fun _=>false)(indexed_commit_callee k)p|None=>false
end
end.
Local Example commit_control:checked_frame_control(fun _=>false)(indexed_commit_callee 4)commit=true.
Proof. vm_compute;reflexivity. Qed.
Local Example commit_writer_decls:FLOOKUP Yh(strlit "jset")=Some(
[(strlit "t",One);(strlit "key",One);(strlit "value",One)],(jset,One)) /\
FLOOKUP Yh(strlit "destroy_storage")=Some([(strlit "addr",One)],(clear_storage,One)).
Proof. vm_compute;split;reflexivity. Qed.
Local Opaque evaluate Yh arithmetic_reader.
Import Qaq.
Theorem Y0o {F}(en t:state 64 F)ret(P:state 64 F->Prop):code en=Yh ->
(forall u v,Yy v=Yy u ->memaddrs v=memaddrs u ->be v=be u ->P u ->P v) ->Yxj commit en P commit_writer ->evaluate(commit,en)=(Some(panSem.Return ret),t) ->P en ->P t.
Proof.
intros Code Same Writers Run Seed.
assert(Callees:forall fuel,Yxj commit en P(indexed_commit_callee fuel)).
{ induction fuel as[|fuel IH];intros f vs body ls rt Check Lookup u v value Visit Eval Inv;cbn[indexed_commit_callee]in Check;repeat rewrite orb_true_iff in Check;destruct Check as[[Write|Pure]|Nested].
all:try solve[exact(Writers f vs body ls rt Write Lookup u v value Visit Eval Inv)].
all:try solve[pose proof(YP _ _ Code _ _ Visit)as C;destruct(evaluate_invariants _ _ _ _ Eval)as(D&_&B&_);exact(Same(Yl u)(Yl v)
(@YbV F 10 f Pure vs body ls rt Lookup u v _ C Eval)D B Inv)].
- discriminate Nested.
- unfold lookup_code in Lookup;destruct(FLOOKUP Yh f)as[[ps[p sh]]|]eqn:Decl;[|discriminate Lookup].
lazymatch type of Lookup with context[if ?guard then _ else _]=>destruct guard in Lookup end;
[injection Lookup as<- _ _|discriminate Lookup].
exact(YLL commit en P Code(fun _=>false)(indexed_commit_callee fuel)IH ltac:(intros p' Impossible;discriminate Impossible)p Nested u v _ Visit Eval Logic.I Inv). }
apply(Same(Yl t)t eq_refl eq_refl eq_refl).
exact(YLL commit en P Code(fun _=>false)(indexed_commit_callee 4)
(Callees 4%nat)ltac:(intros p Impossible;discriminate Impossible)commit commit_control en t _(reached_root _ _)Run Logic.I(Same en(Yl en)eq_refl eq_refl eq_refl Seed)).
Qed.
Theorem Yfut {F}(en t:state 64 F)bs pl rows n bo arr tx log builder msg fence first ret:let R:=fun st=>Yao st bs pl rows n bo arr tx log builder msg fence first in
mapped en ->R en ->YbZ en bs tx ->Yb1 en tx ->
(forall spec,List.In spec tx_rows ->Yf1 en tx spec) ->Yak bs tx ->FLOOKUP(globals en)sk_key=Some(ValWord(YE bs)) ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w YbH)) ->
(forall before z hp row key,reached commit en jset before ->Ya before(strlit "key")key ->reached jset before(Yi guestFn_htab_set)z ->Yo z hp ->Yj z tx 16=Word(Yx row) ->Ybd z hp row ->Ya z(strlit "key")key ->Yau row=20 ->w2n tx+72<=w2n(Yx row) ->YM7 z hp row key) ->evaluate(commit,en)=(Some(panSem.Return ret),t) ->R t/\YbZ t bs tx/\Yb1 t tx/\
(forall spec,List.In spec tx_rows ->Yf1 t tx spec) /\
(forall a,scratchStart<=w2n a ->memory t a=memory en a) /\
(forall a,YB msg 176 a ->memory t a=memory en a).
Proof.
intros R Map Ready Reads Floor Links Order Key Before After Log Cap Supported Run.
pose proof(proj1 Map)as Code.
set(P:=fun st=>R st/\YbZ st bs tx/\Yb1 st tx/\
(forall spec,List.In spec tx_rows ->Yf1 st tx spec) /\
(forall a,scratchStart<=w2n a ->memory st a=memory en a) /\
(forall a,YB msg 176 a ->memory st a=memory en a)).
assert(Same:forall u v,Yy v=Yy u ->memaddrs v=memaddrs u ->be v=be u ->P u ->P v).
{ intros u v Data Dom Byte(Tables&Indexes&Ordered&Linked&Scratch&Message);split.
- exact(YzR u v bs pl rows n bo arr tx log builder msg fence first Data Dom Byte Tables).
- split.
+exact(YEz u v bs tx Indexes(f_equal snd Data)Dom Byte(f_equal fst Data)).
+split.
*apply(YhK u v tx Ordered);intros spec _.
exact(f_equal(fun m=>m(tx+n2w(record_offset spec))%w)(f_equal fst Data)).
*split.
{ intros spec Member;exact(YBi u v tx spec Data Dom Byte(Linked spec Member)). }
split.
{ intros a High;rewrite(f_equal fst Data:memory v=memory u);exact(Scratch a High). }
intros a Cell;rewrite(f_equal fst Data:memory v=memory u);exact(Message a Cell). }
assert(Writers:Yxj commit en P commit_writer).
{ intros f vs body ls rt Check Lookup u v value Visit Eval Inv.
destruct(Same(Yl u)u eq_refl eq_refl eq_refl Inv)as(Tables&Indexes&Ordered&Linked&Scratch&Message).
pose proof(Ym9 en u commit body(or_introl eq_refl)Code Visit)as Bind.
assert(J:FLOOKUP(globals u)(strlit "journal")=Some(ValWord log))by(rewrite Bind;[exact Log|cbn[transfer_table_bindings List.map List.In];tauto]).
assert(C:FLOOKUP(globals u)(strlit "journal_cap")=Some(ValWord(n2w YbH)))by(rewrite Bind;[exact Cap|cbn[transfer_table_bindings List.map List.In];tauto]).
unfold commit_writer in Check;apply orb_true_iff in Check as[Write|Destroy].
- apply bool_decide_spec in Write;subst f;unfold lookup_code in Lookup;rewrite(proj1 commit_writer_decls)in Lookup.
destruct(_&&_)%bool in Lookup;[injection Lookup as<- _ _|discriminate Lookup].
destruct(Yfuj en u v bs pl rows n bo arr tx log builder msg fence first value
Map Tables Indexes Ordered Linked Before After J C Visit(fun z hp row key=>Supported u z hp row key Visit)Eval)as(New&NewIndexes&NewOrder&NewLinks&KeepMessage).
apply(Same v(Yl v)eq_refl eq_refl eq_refl).
split;[exact New|split;[exact NewIndexes|split;[exact NewOrder|split;[exact NewLinks|]]]].
split.
{ intros a High.
rewrite(YfsO en u v bs pl rows n bo arr tx log builder msg fence first
value a Map Tables Before After J C Visit Eval High);exact(Scratch a High). }
intros a Cell;rewrite(KeepMessage a Cell);exact(Message a Cell).
- apply bool_decide_spec in Destroy;subst f;unfold lookup_code in Lookup;rewrite(proj2 commit_writer_decls)in Lookup.
destruct(_&&_)%bool in Lookup;[injection Lookup as<- _ _|discriminate Lookup].
assert(K:FLOOKUP(globals u)sk_key=Some(ValWord(YE bs)))by(rewrite Bind;[exact Key|cbn[sk_key transfer_table_bindings List.map List.In];tauto]).
destruct(Y39 u v bs pl rows n bo arr tx log builder msg fence first value(path_mapped _ _ _ _ Map Visit)Tables Indexes Ordered Linked Order K Before After J C Eval)as(New&NewIndexes&NewOrder&NewLinks&Keep&KeepMessage).
apply(Same v(Yl v)eq_refl eq_refl eq_refl).
split;[exact New|split;[exact NewIndexes|split;[exact NewOrder|split;[exact NewLinks|]]]].
split.
{ intros a High;rewrite Keep by exact High;exact(Scratch a High). }
intros a Cell;rewrite(KeepMessage a Cell);exact(Message a Cell). }
exact(Y0o en t ret P Code Same Writers Run(conj Ready(conj Reads(conj Floor(conj Links(conj(fun _ _=>eq_refl)(fun _ _=>eq_refl))))))).
Qed.
Theorem Yfuu {F}(en t:state 64 F)bs pl rows n bo arr tx log builder msg fence first ret:let R:=fun st=>Yao st bs pl rows n bo arr tx log builder msg fence first in
mapped en ->R en ->YbZ en bs tx ->Yb1 en tx ->
(forall spec,List.In spec tx_rows ->Yf1 en tx spec) ->Yak bs tx ->FLOOKUP(globals en)sk_key=Some(ValWord(YE bs)) ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w YbH)) ->
(forall before z hp row key,reached commit en jset before ->Ya before(strlit "key")key ->reached jset before(Yi guestFn_htab_set)z ->Yo z hp ->Yj z tx 16=Word(Yx row) ->Ybd z hp row ->Ya z(strlit "key")key ->Yau row=20 ->w2n tx+72<=w2n(Yx row) ->YM7 z hp row key) ->evaluate(commit,en)=(Some(panSem.Return ret),t) ->R t/\YbZ t bs tx/\Yb1 t tx/\
(forall spec,List.In spec tx_rows ->Yf1 t tx spec) /\
(forall a,scratchStart<=w2n a ->memory t a=memory en a).
Proof.
intros R Map Ready Reads Floor Links Order Key Before After Log Cap Supported Run.
destruct(Yfut en t bs pl rows n bo arr tx log builder msg fence first ret
Map Ready Reads Floor Links Order Key Before After Log Cap Supported Run)as(Tables&Indexes&Ordered&Linked&Scratch&Message).
exact(conj Tables(conj Indexes(conj Ordered(conj Linked Scratch)))).
Qed.
End QbLo.
Module QCZ.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import Parameters.
Import QY QT QFt QU QaD QQ Qa6 QeI QbLo QaI QN Qas Qaz Qbv QuY Qea QlH QaW Qad.
Open Scope N_scope.
Definition YoB tx(key:word 64):=w2n key+27<=w2n(tx:word 64)+72 \/(w2n Yz<=w2n key/\w2n key+20<=dimword 64).
Theorem Yfuv {F}(en t:state 64 F)bs pl rows n bo arr tx log builder msg fence first ret address:let R:=fun st=>Yao st bs pl rows n bo arr tx log builder msg fence first in
mapped en ->R en ->YbZ en bs tx ->Yb1 en tx ->
(forall spec,List.In spec tx_rows ->Yf1 en tx spec) ->Yak bs tx ->FLOOKUP(globals en)sk_key=Some(ValWord(YE bs)) ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w YbH)) ->Ya en(strlit "addr")address ->YoB tx address ->evaluate(Yi guestFn_modify_state_commit,en)=(Some(panSem.Return ret),t) ->R t/\YbZ t bs tx/\Yb1 t tx/\
(forall spec,List.In spec tx_rows ->Yf1 t tx spec) /\
(forall a,scratchStart<=w2n a ->memory t a=memory en a).
Proof.
intros R Map Layout Indexes Floor Links Order Buffer Before After Log Cap Addr Bounds Run.
refine(Yfuu en t bs pl rows n bo arr tx log builder msg fence first ret
Map Layout Indexes Floor Links Order Buffer Before After Log Cap _ Run).
intros from z hp row k At Key _ _ _ _ _ Width Lower.
pose proof(Yx8 en from address(proj1 Map)Addr At)as Exact.
change(FLOOKUP(locals from)(strlit "key")=Some(ValWord address))in Exact.
assert(Eq:k=address)by(unfold Ya in Key;rewrite Exact in Key;now injection Key).
subst k;left;rewrite Width.
destruct Bounds as[Low|High].
- left;left;lia.
- right;exact High.
Qed.
End QCZ.
Module QbLp.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QPP QagP QT Qvc QQ QeI QaI QN Qae Qbo Qea QlH QaW Qad.
Open Scope N_scope.
Local Abbreviation copy_body:= (Yi guestFn_acct_copy).
Theorem Yfuw {F}(s t:state 64 F)hp ret:mapped s ->Yo s hp ->aligned 3 hp ->w2n hp<=w2n Yz ->evaluate(copy_body,s)=(Some(panSem.Return ret),t) ->table_heap_frame s t hp(Yab hp(n2w 56)).
Proof.
intros Map Ptr Al Hi Run.
destruct(YdVs s t hp ret Map Ptr Hi Run)as(_&Span&G&Keep).
set(next:=Yab hp(n2w 56))in*.
assert(Aligned:aligned 3 next).
{ apply aligned_iff in Al;apply aligned_iff.
change(w2n hp mod 8=0)in Al.
unfold next;change 56 with(8*7);rewrite YcPm by(try exact Al;change(w2n Yz)with 2952790016 in Hi;change(dimword 64)with 18446744073709551616;lia).
change((w2n hp+56)mod 8=0);lia. }
destruct(evaluate_invariants _ _ _ _ Run)as(Domain&_&Byte&_).
constructor.
- exact Ptr.
- unfold Yo;rewrite G,FLOOKUP_UPDATE;reflexivity.
- exact Aligned.
- lia.
- rewrite G,FLOOKUP_UPDATE;reflexivity.
- rewrite G,FLOOKUP_UPDATE;reflexivity.
- exact Domain.
- exact Byte.
- exact Keep.
Qed.
Theorem Yfux {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first ret:let R:=fun st=>Yao st bs pl rows n bo arr tx log builder msg fence first in
mapped s ->R s ->YbZ s bs tx ->Yb1 s tx ->
(forall spec,List.In spec tx_rows ->Yf1 s tx spec) ->evaluate(copy_body,s)=(Some(panSem.Return ret),t) ->R t/\YbZ t bs tx/\Yb1 t tx/\
(forall spec,List.In spec tx_rows ->Yf1 t tx spec).
Proof.
intros R Map Layout Indexes Floor Links Run.
pose proof Layout as(hp&old&fresh&warm&Ptr&Align&Hi&_).
exact(Yse s t bs pl rows n bo arr tx log builder msg fence first
hp(Yab hp(n2w 56))Layout Indexes Floor Links(Yfuw s t hp ret Map Ptr Align Hi Run)).
Qed.
End QbLp.
Module QbLq.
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
Import QT QU QHP Qax Qcl Qdu Qaf Qao QJ QcP QN QaA8.
Local Abbreviation move:= (Yi guestFn_move_ether).
Local Abbreviation commit:= (Yi guestFn_modify_state_commit).
Local Abbreviation Yfuy:= (strlit "modify_state_commit").
Local Definition Yfuz(p:prog 64):bool:=match p with Seq a(DecCall _ _ f _(Seq(If _ _ _) (panLang.Return _))) =>invokes_name(strlit "set_account")a&&bool_decide(f=strlit "acct_is_empty")
|_=>false end.
Local Definition Yfv0 key account(p:prog 64):bool:=match p with panLang.Call(Some(None,None))f[Var Local k;Var Local v] =>bool_decide(f=Yfuy) &&bool_decide(k=key) &&bool_decide(v=account)
|_=>false end.
Local Definition Yfv1:=Yfv0(strlit "sender")(strlit "s").
Local Definition Yfv2:=Yfv0(strlit "recipient")(strlit "r").
Local Definition transfer_names:=Eval vm_compute in call_closure 5000[](Qdu.callees move).
Local Definition transfer_callee f:=existsb(fun k=>bool_decide(k=f))transfer_names.
Local Definition other_commit p:=invokes_name Yfuy p&&negb(Yfv1 p||Yfv2 p).
Local Definition Yfv3 mark(p:prog 64):bool:=match p with Seq a b=>mark a&&negb(mark b)|_=>false end.
Local Example commit_origins_checked:YzL Yfuz YlH(fun f=>bool_decide(f=Yfuy)) /\
excludes_site(YhY Yfuz YlH)(fun _=>true)move=true/\
forallb(YaG other_commit transfer_callee)(functions guestAst)=true/\
excludes_site other_commit transfer_callee move=true/\
YzL Yfv1(Yfv3 Yfv1)YlH/\
excludes_site(YhY Yfv1(Yfv3 Yfv1))(fun _=>true)move=true/\
forallb(YaG(Yfv3 Yfv1)transfer_callee)(functions guestAst)=true/\
scoped_slot(strlit "sender")(Yfv3 Yfv1)transfer_callee move=true/\
YzL Yfv2(Yfv3 Yfv2)YlH/\
excludes_site(YhY Yfv2(Yfv3 Yfv2))(fun _=>true)move=true/\
forallb(YaG(Yfv3 Yfv2)transfer_callee)(functions guestAst)=true/\
scoped_slot(strlit "recipient")(Yfv3 Yfv2)transfer_callee move=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Example commit_decl:FLOOKUP Yh Yfuy=Some([(strlit "addr",One);(strlit "a",One)],(commit,One)).
Proof. vm_compute;reflexivity. Qed.
Local Opaque evaluate Yh.
Local Strategy opaque[transfer_callee].
Local Lemma Yfv4 key account site args:Yfv0 key account site=true ->YN site Yfuy args ->args=[Var Local key;Var Local account].
Proof.
intros Mark Call;unfold Yfv0 in Mark.
repeat match type of Mark with|context[match ?x with _=>_ end]=>first[is_var x;destruct x;try discriminate Mark|fail 1]end;try discriminate Mark.
cbn[YN]in Call;destruct Call as[-> <-].
apply andb_true_iff in Mark as[Prefix V];apply andb_true_iff in Prefix as[_ K].
apply bool_decide_spec in K,V;subst;reflexivity.
Qed.
Local Lemma Yfv5 {F}(s:state 64 F)operand account key ls rt:code s=Yh ->Ya s operand key ->QJ.entry_call s Yfuy[Var Local operand;Var Local account]commit ls rt ->Ya(set_locals ls(dec_clock s))(strlit "addr")key.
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
Local Lemma Yfv6 {F}(en caller:state 64 F)mark site:YzL mark(Yfv3 mark)YlH ->excludes_site(YhY mark(Yfv3 mark))(fun _=>true)move=true ->mark move=false ->code en=Yh ->reached move en site caller ->mark site=true ->exists p,reached move en p caller/\Yfv3 mark p=true.
Proof.
intros(Decl&Parents)Root Off Code At Mark.
destruct(Yf2 mark(Yfv3 mark)YlH Decl Parents move en caller site
Code Root Off At Mark)as(p&s&Visit&Edge& [Good|(f&args&ls&rt&Bad&_)]);[|discriminate Bad].
destruct p;try discriminate Good.
cbn[Yfv3]in Good;apply andb_true_iff in Good as[Left Right].
inversion Edge;subst.
- exists(Seq site p2);split;[exact Visit|unfold Yfv3;now rewrite Left,Right].
- rewrite Mark in Right;discriminate Right.
Qed.
Theorem YNd {F}(en seen:state 64 F)sender recipient:code en=Yh ->Ya en(strlit "sender")sender ->Ya en(strlit "recipient")recipient ->reached move en commit seen ->Ya seen(strlit "addr")sender \/Ya seen(strlit "addr")recipient.
Proof.
intros Code Sender Recipient Visit.
destruct commit_origins_checked as((Decl&Parents) &Root&Only&InRoot&SenderOrigin&SenderRoot&StableSender&ScopedSender&RecipientOrigin&RecipientRoot&StableRecipient&ScopedRecipient).
destruct(Yf2 Yfuz YlH(fun f=>bool_decide(f=Yfuy))Decl Parents move en seen commit Code Root eq_refl Visit eq_refl)as(site&caller&At&_& [Off|(f&args&ls&rt&Name&Call&Entry& ->)]);[discriminate Off|].
apply bool_decide_spec in Name;subst f.
assert(Invoke:invokes_name Yfuy site=true).
{ destruct site;cbn[YN]in Call;try contradiction;destruct Call as[->_];reflexivity. }
pose proof(YaU _ _ Only _ _ _ _ Code InRoot At)as Safe.
unfold other_commit in Safe;rewrite Invoke in Safe.
assert(C:code caller=Yh)by exact(YP _ _ Code _ _ At).
destruct(Yfv1 site)eqn:From.
- rewrite(Yfv4 _ _ _ _ From Call)in Entry.
left;refine(Yfv5 caller(strlit "sender")(strlit "s")sender ls rt C _ Entry).
destruct(Yfv6 en caller Yfv1 site SenderOrigin SenderRoot eq_refl Code At From)as(p&P&Mark).
unfold Ya;rewrite(YbQh(strlit "sender")(Yfv3 Yfv1)transfer_callee
StableSender move ScopedSender en caller p Code P Mark);exact Sender.
- assert(To:Yfv2 site=true)by(destruct(Yfv2 site);[reflexivity|discriminate Safe]).
rewrite(Yfv4 _ _ _ _ To Call)in Entry.
right;refine(Yfv5 caller(strlit "recipient")(strlit "r")recipient ls rt C _ Entry).
destruct(Yfv6 en caller Yfv2 site RecipientOrigin RecipientRoot eq_refl Code At To)as(p&P&Mark).
unfold Ya;rewrite(YbQh(strlit "recipient")(Yfv3 Yfv2)transfer_callee
StableRecipient move ScopedRecipient en caller p Code P Mark);exact Recipient.
Qed.
End QbLq.
Module Q7r.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QT QCZ QU QbLp QaD QQ Qa6 Qfb Qab QdT Q43 Qaf Qao QJ Qbu QN QdC Qaz Qbv Qam QCI QbLq.
Open Scope N_scope.
Local Abbreviation move_body:= (Yi guestFn_move_ether).
Local Abbreviation copy_body:= (Yi guestFn_acct_copy).
Local Abbreviation commit:= (Yi guestFn_modify_state_commit).
Local Example transfer_writers_checked:FLOOKUP Yh(strlit "acct_copy")=Some([(strlit "a",One)],(copy_body,One)) /\
FLOOKUP Yh(strlit "modify_state_commit")=Some([(strlit "addr",One);(strlit "a",One)],(commit,One)) /\
YeH(strlit "acct_copy")=true/\YeH(strlit "modify_state_commit")=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Opaque evaluate Yh.
Theorem Yfv7 {F}(en z t:state 64 F)bs pl rows n bo arr tx log builder msg fence first sender recipient ret:let R:=fun s=>Ybv s bs pl rows n bo arr tx log builder msg fence first in
mapped en ->R z ->Ya en(strlit "sender")sender ->Ya en(strlit "recipient")recipient ->YoB tx sender ->YoB tx recipient ->Yak bs tx ->FLOOKUP(globals en)sk_key=Some(ValWord(YE bs)) ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w YbH)) ->reached move_body en commit z ->evaluate(commit,z)=(Some(panSem.Return ret),t) ->R t/\ forall a,Parameters.scratchStart<=w2n a ->memory t a=memory z a.
Proof.
intros R Map Live Sender Recipient SenderRange RecipientRange Order Buffer Before After Log Cap Entered Run.
pose proof(path_mapped _ _ _ _ Map Entered)as Ms.
destruct Live as(Layout&Indexes&Floor&Links).
pose proof(Ym9 en z move_body commit(or_intror(or_intror eq_refl))(proj1 Map)Entered)as Bind.
assert(B:FLOOKUP(globals z)sk_key=Some(ValWord(YE bs)))by(rewrite Bind;[exact Buffer|cbn[sk_key transfer_table_bindings List.map List.In];tauto]).
assert(J:FLOOKUP(globals z)(strlit "journal")=Some(ValWord log))by(rewrite Bind;[exact Log|cbn[transfer_table_bindings List.map List.In];tauto]).
assert(C:FLOOKUP(globals z)(strlit "journal_cap")=Some(ValWord(n2w YbH)))by(rewrite Bind;[exact Cap|cbn[transfer_table_bindings List.map List.In];tauto]).
assert(Key:exists address,Ya z(strlit "addr")address/\YoB tx address).
{ destruct(YNd en z sender recipient(proj1 Map)Sender Recipient Entered)as[From|To].
- exists sender;auto.
- exists recipient;auto. }
destruct Key as(address&Addr&Range).
destruct(Yfuv z t bs pl rows n bo arr tx log builder msg fence first
ret address Ms Layout Indexes Floor Links Order B Before After J C Addr Range Run)as(New&NewIndexes&NewFloor&NewLinks&High).
exact(conj(conj New(conj NewIndexes(conj NewFloor NewLinks)))High).
Qed.
Theorem Yfv8 {F}(en z t:state 64 F)bs pl rows n bo arr tx log builder msg fence first sender recipient ret:let R:=fun s=>Ybv s bs pl rows n bo arr tx log builder msg fence first in
mapped en ->R z ->Ya en(strlit "sender")sender ->Ya en(strlit "recipient")recipient ->YoB tx sender ->YoB tx recipient ->Yak bs tx ->FLOOKUP(globals en)sk_key=Some(ValWord(YE bs)) ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w YbH)) ->reached move_body en commit z ->evaluate(commit,z)=(Some(panSem.Return ret),t) ->R t.
Proof.
intros R M Live Sender Recipient SRange RRange Order Buffer Before After Log Cap Visit Run.
exact(proj1(Yfv7 en z t bs pl rows n bo arr tx log builder msg fence first sender recipient ret
M Live Sender Recipient SRange RRange Order Buffer Before After Log Cap Visit Run)).
Qed.
Theorem Yfv9 {F}(en caller:state 64 F)site bs pl rows n bo arr tx log builder msg fence first sender recipient:let R:=fun s=>Ybv s bs pl rows n bo arr tx log builder msg fence first in
mapped en ->R en ->Ya en(strlit "sender")sender ->Ya en(strlit "recipient")recipient ->YoB tx sender ->YoB tx recipient ->Yak bs tx ->FLOOKUP(globals en)sk_key=Some(ValWord(YE bs)) ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w YbH)) ->
(forall p args,YN p(strlit "get_account")args ->YcF move_body en R p(strlit "get_account")args) ->reached move_body en site caller ->Ydcl site=true ->R caller.
Proof.
intros R Map Ready Sender Recipient SenderRange RecipientRange Order Buffer Before After Log Cap Read At Mark.
refine(Ydcs en caller site R Map Ready _(fun p Good=>YddP en p bs pl rows n bo arr tx log builder msg fence first Map Ready Read Good)_ At Mark).
- intros s t;exact(Yel s t bs pl rows n bo arr tx log builder msg fence first).
- intros p f args Allowed Here.
unfold transfer_writer in Allowed;repeat rewrite orb_true_iff in Allowed.
destruct Allowed as[[ReadName|CopyName]|WriteName].
+apply bool_decide_spec in ReadName;subst f;exact(Read p args Here).
+apply bool_decide_spec in CopyName;subst f.
intros s body ls rt r t Visit Live Enter Run Flow.
pose proof(path_mapped _ _ _ _ Map Visit)as Ms.
destruct(YcD s t(strlit "acct_copy")args body ls rt r(proj1 Ms)
(proj1(proj2(proj2 transfer_writers_checked)))Enter Run Flow)as(ret& ->).
pose proof Enter as(vs&Operands&Lookup&Tick).
pose proof(Yaj s _ _ _ _ _ _ _ _(proj1 Ms)(proj1 transfer_writers_checked)Lookup)as ->.
set(z:=set_locals ls(dec_clock s))in*.
destruct(Yel s z bs pl rows n bo arr tx log builder msg fence first
eq_refl eq_refl eq_refl Live)as(Layout&Indexes&Floor&Links).
exact(Yfux z t bs pl rows n bo arr tx log builder msg fence first
ret Ms Layout Indexes Floor Links Run).
+apply bool_decide_spec in WriteName;subst f.
intros s body ls rt r t Visit Live Enter Run Flow.
pose proof(path_mapped _ _ _ _ Map Visit)as Ms.
destruct(YcD s t(strlit "modify_state_commit")args body ls rt r(proj1 Ms)
(proj2(proj2(proj2 transfer_writers_checked)))Enter Run Flow)as(ret& ->).
pose proof Enter as(vs&Operands&Lookup&Tick).
pose proof(Yaj s _ _ _ _ _ _ _ _(proj1 Ms)(proj1(proj2 transfer_writers_checked))Lookup)as ->.
set(z:=set_locals ls(dec_clock s))in*.
assert(Entered:reached move_body en commit z).
{ refine(reached_child _ _ _ _ _ _ Visit _).
destruct p;cbn[YN]in Here;try contradiction;destruct Here as[-> ->].
- exact(called_run _ _ _ _ _ _ _ Enter).
- exact(bound_run _ _ _ _ _ _ _ _ _ Enter). }
exact(Yfv8 en z t bs pl rows n bo arr tx log builder msg fence first
sender recipient ret Map(Yel s z bs pl rows n bo arr tx log builder msg fence first
eq_refl eq_refl eq_refl Live)Sender Recipient SenderRange RecipientRange Order Buffer Before After Log Cap Entered Run).
Qed.
End Q7r.
Module QbLr.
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
Import Qais QfI Qbe QaB QY QT QU Qvc QQ QaWS Qab Qac Qah Qaf QJ Qbm QN QdC Qa2b Qae Qbo Qam Qait Qay Qad.
Open Scope N_scope.
Local Abbreviation getter:=(Yi guestFn_get_account).
Local Abbreviation commit:=(Yi guestFn_modify_state_commit).
Local Abbreviation fields:=(Comb[One;One;One;One]).
Local Abbreviation end_return:=(panLang.Return(Const(n2w 0))).
Local Definition add_amount:prog 64:=panLang.Call(Some(Some(Local,strlit "nb"),None))(strlit "u256_add")
[panLang.Load fields(Op asm.Add[Var Local(strlit "r");Const(n2w 8)]);Var Local(strlit "amount")].
Local Definition commit_receiver:prog 64:=panLang.Call(Some(None,None))(strlit "modify_state_commit")
[Var Local(strlit "recipient");Var Local(strlit "r")].
Definition receiver_balance_suffix:prog 64:=DecCall(strlit "r")One(strlit "get_account")[Var Local(strlit "recipient")]
(Seq(Y9B(strlit "r"))
(Seq add_amount(Seq(Ydcz(strlit "r"))(Seq commit_receiver end_return)))).
Local Example receiver_callees:FLOOKUP Yh(strlit "get_account")=Some([(strlit "addr",One)],(getter,One)) /\
FLOOKUP Yh(strlit "u256_add")=Some([(strlit "a",fields);(strlit "b",fields)],
(Yi guestFn_u256_add,fields)) /\
FLOOKUP Yh(strlit "modify_state_commit")=Some([(strlit "addr",One);(strlit "a",One)],(commit,One)).
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Opaque evaluate Yh.
Theorem YfvA {F}(s t:state 64 F)(R:state 64 F->Prop)ret:
(forall u v,Yl v=Yl u ->R u ->R v) ->
(forall u,R u ->exists hp,Yo u hp/\alignment.aligned 3 hp/\w2n hp<=w2n Yz) ->
(forall u v hp top,mapped u ->mapped v ->R u ->table_heap_frame u v hp top ->(forall a,scratchStart<=w2n a ->memory v a=memory u a) ->FLOOKUP(globals v)(strlit "bal_accounts")=FLOOKUP(globals u)(strlit "bal_accounts") ->FLOOKUP(globals v)(strlit "bal_idx_accts")=FLOOKUP(globals u)(strlit "bal_idx_accts") ->R v) ->mapped s ->R s ->
(forall ls rt last v,entry_call s(strlit "get_account")[Var Local(strlit "recipient")]getter ls rt ->evaluate(getter,set_locals ls(dec_clock s))=(Some(panSem.Return v),last) ->R last) ->
(forall en last v,reached receiver_balance_suffix s commit en ->R en ->evaluate(commit,en)=(Some(panSem.Return v),last) ->R last) ->evaluate(receiver_balance_suffix,s)=(Some(panSem.Return ret),t) ->R t.
Proof.
intros Same GetHeap Carry Map Ready Read Commit Run.
unfold receiver_balance_suffix at 1 in Run.
destruct(YRv _ _ _ _ _ receiver_balance_suffix s s t ret(reached_root _ _)Run)as(vs&body&ls&shape&value&loaded&finish&Args&Lookup&_&ReadRun&AtCopy&Tail& ->).
pose proof(Yaj s _ _ _ _ _ _ _ _(proj1 Map)(proj1 receiver_callees)Lookup)as ->.
assert(EnterRead:entry_call s(strlit "get_account")[Var Local(strlit "recipient")]getter ls shape).
{ exists vs;refine(conj Args(conj Lookup _));intro Zero.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite Args,Lookup,Zero in Run;discriminate. }
lazymatch type of Tail with evaluate(_,?pre)=_=>set(before:=pre)in*end.
assert(Live:R before)by exact(Same loaded before eq_refl(Read _ _ _ _ EnterRead ReadRun)).
destruct(GetHeap _ Live)as(hp&Ptr&Align&Hi).
destruct(YaD(Y9B(strlit "r"))_ before finish ret eq_refl Tail)as(copied&Copy&Suffix).
destruct(Ydd2 before copied(strlit "r")hp(path_mapped _ _ _ _ Map AtCopy)Ptr Align Hi Copy)as(Address&Fit&GlCopy&Heap&CopyHigh).
pose proof(reached_child _ _ _ _ _ _ AtCopy(seq_right_run _ _ _ _ Copy))as AtAdd.
destruct(YaD add_amount _ copied finish ret eq_refl Suffix)as(sum&Add&Rest).
destruct(Yc5 copied sum(Some(strlit "nb"))(strlit "u256_add")_ Add)as(fn&ls' &sh&v&out& (vals&Operands&L&Tick) &Calc&Data&Bind).
pose proof(YP _ _(proj1 Map)_ _ AtAdd)as C.
rewrite C in L.
pose proof(@Ytn F 8(strlit "u256_add")eq_refl vals fn ls' sh
L(set_locals ls'(dec_clock copied))out _ C Calc)as Pure.
assert(Arithmetic:Yy sum=Yy copied).
{ change(Yy(Yl sum)=Yy copied);rewrite Data;exact Pure. }
assert(SumPtr:Ya sum(strlit "r")hp).
{ unfold Ya in*;rewrite Bind;cbn[YD7];rewrite FLOOKUP_UPDATE;exact Address. }
destruct(YaUL copied sum(strlit "nb")(strlit "u256_add")_ _ _ _
ltac:(rewrite C;exact(proj1(proj2 receiver_callees)))Add)as(word&Bound&Width).
destruct(YaD(Ydcz(strlit "r"))_ sum finish ret eq_refl Rest)as(updated&Write&CommitTail).
assert(Room:w2n hp+56<dimword 64).
{ pose proof(proj2(table_heap_span _ _ _ _ Heap))as Limit.
change(w2n Yz)with 2952790016 in Limit.
change(dimword 64)with 18446744073709551616;lia. }
destruct(Ydd4 sum updated(strlit "r")hp word SumPtr Bound Width Room Write)as(Globals&Older).
destruct(evaluate_invariants _ _ _ _ Add)as(D1&_&E1&_).
destruct(evaluate_invariants _ _ _ _ Write)as(D2&_&E2&_).
destruct Heap as[Old Next Al Span Block Tx Dom Byte CopyKeep].
assert(Frame:table_heap_frame before updated hp(Yab hp(n2w 56))).
{ constructor.
- exact Old.
- unfold Yo;rewrite Globals,(f_equal snd Arithmetic:globals sum=globals copied);exact Next.
- exact Al.
- exact Span.
- rewrite Globals,(f_equal snd Arithmetic:globals sum=globals copied);exact Block.
- rewrite Globals,(f_equal snd Arithmetic:globals sum=globals copied);exact Tx.
- rewrite D2,D1;exact Dom.
- rewrite E2,E1;exact Byte.
- intros a Low;rewrite(Older a Low),(f_equal fst Arithmetic:memory sum=memory copied);exact(CopyKeep a Low). }
assert(Names:globals updated=globals before|+(strlit "heap_ptr",ValWord(Yab hp(n2w 56)))).
{ rewrite Globals,(f_equal snd Arithmetic:globals sum=globals copied);exact GlCopy. }
assert(HighFrame:forall a,scratchStart<=w2n a ->memory updated a=memory before a).
{ intros a High;rewrite(Ydd0 sum updated(strlit "r")hp word a SumPtr Bound Width ltac:(change(w2n hp+56<=w2n Yz);lia)High Write).
rewrite(f_equal fst Arithmetic:memory sum=memory copied);exact(CopyHigh a High). }
assert(Updated:R updated).
{ apply(Carry before updated hp _(path_mapped _ _ _ _ Map AtCopy) (YQ _ _ _ _ Write(YQ _ _ _ _ Add(YQ _ _ _ _ Copy(path_mapped _ _ _ _ Map AtCopy))))Live Frame HighFrame);rewrite Names,FLOOKUP_UPDATE;reflexivity. }
pose proof(reached_child _ _ _ _ _ _ AtAdd(seq_right_run _ _ _ _ Add))as AtStore.
pose proof(reached_child _ _ _ _ _ _ AtStore(seq_right_run _ _ _ _ Write))as AtCommit.
destruct(YaD commit_receiver end_return updated finish ret eq_refl CommitTail)as(saved&Committed&Return).
apply Ypj in Return;subst finish.
destruct(Yc5 updated saved None(strlit "modify_state_commit")_ Committed)as(proc&locals' &result_shape&res&final&Entry&Call&Exit&_).
pose proof Entry as(argv&_&Look&_).
pose proof(Yaj updated _ _ _ _ _ _ _ _(YP _ _(proj1 Map)_ _ AtCommit)
(proj2(proj2 receiver_callees))Look)as ->.
assert(Entered:reached receiver_balance_suffix s commit(set_locals locals'(dec_clock updated))).
{ eapply reached_child;[eapply reached_child;[exact AtCommit|apply seq_left_run]|eapply called_run;exact Entry]. }
refine(Same final _ _(Commit _ _ _ Entered(Same updated(set_locals locals'(dec_clock updated))eq_refl Updated)Call)).
exact Exit.
Qed.
End QbLr.
Module Q9O.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QCZ QU QbLr Q7r QaD QQw QaN QQ Qa6 Qab Qe8 QdT Qah Q43 Qaf Qao QJ Qbu Qaa QN QdC Qaz Qbv Qam.
Open Scope N_scope.
Local Abbreviation move:= (Yi guestFn_move_ether).
Local Abbreviation commit:= (Yi guestFn_modify_state_commit).
Local Abbreviation getter:= (strlit "get_account").
Local Abbreviation recipient_args:= ([Var Local(strlit "recipient")]).
Local Example recipient_suffix_checked:prefix_target Ydcj[]move=Some receiver_balance_suffix/\
Ydcj receiver_balance_suffix=true/\YN receiver_balance_suffix getter recipient_args.
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Opaque evaluate Yh.
End Q9O.
Module QbLs.
Import Base.
Import words.
Import string.
Import mlstring.
Import panSem.
Import Qeb QaA QY QT QCZ QU Qaip QNG QaH QQ QeI Qgl Qac Qah Qb9 QaI QJ1 QTW QbLg QN QdC Qaq Qas QaQ QuY Qae Qa3 Qea QlH QXJ QaW Qcp.
Open Scope N_scope.
Local Definition account_reads:=Build_record_table 8 20 24 32.
Local Example read_row:List.In account_reads tx_rows.
Proof. left;reflexivity. Qed.
Local Lemma field_fit spec:List.In spec tx_rows ->record_offset spec+8<=72.
Proof.
cbn[tx_rows List.In];intros[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]]];vm_compute;discriminate.
Qed.
Lemma YfvB {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first:Yao s bs pl rows n bo arr tx log builder msg fence first ->Yf1 s tx account_reads ->YZP s tx.
Proof.
intros Tables(hp&row&Ptr&Field&Linked).
destruct(YyY s bs pl rows n bo arr tx log builder msg fence first
account_reads(Yx row)Tables read_row Field)as(h&actual&Heap&_&Address& (Slot&Width&_) &Ready&_).
assert(Eq:actual=row)by(exact(Ya8 s h hp actual row Ready(proj1 Linked)Address)).
subst actual;exists hp,row;exact(conj Ptr(conj Slot(conj Linked Width))).
Qed.
Theorem YfvC {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first addr:let R:=fun st=>Ybv st bs pl rows n bo arr tx log builder msg fence first in
mapped s ->R s ->Ya s(strlit "addr")addr ->
(forall hp row,Yo s hp ->Yan s tx 8(Yx row) ->YaP s hp row ->Yau row=20 ->YM7 s hp row addr) ->evaluate(YdZ 8 "addr",s)=(None,t) ->R t/\
forall b len a,YS bs pl rows n bo arr tx log builder fence first b len ->YB b len a ->memory t a=memory s a.
Proof.
intros R Map Ready Addr KeyRange Run.
pose proof Ready as(Tables& (Read&Block) &Floor&Links).
destruct Read as(hp&row&Ptr&Slot&Linked&Width).
pose proof Tables as(cap&old&fresh&warm&Heap&Align&Hi&_&_&_&_&_&_&Ts&_).
unfold Yo in Ptr,Heap;rewrite Ptr in Heap;injection Heap as<-.
destruct(Ylk s t 8 "addr" tx(Yx row)addr(proj1 Map)Ts Slot Addr Run)as(en&fin&ret&T&K&V&Entry&Body&Exit).
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact Map).
destruct(Yel s en bs pl rows n bo arr tx log builder msg fence first(f_equal(@Yy F)Entry)(f_equal(@memaddrs 64 F)Entry)(f_equal(@be 64 F)Entry)Ready)as(TablesE&IndexesE&OrderE&LinksE).
assert(Field:Yj en tx(record_offset account_reads)=Word(Yx row)).
{ change(Yj(Yl en)tx 8=Word(Yx row));rewrite Entry;exact(proj2 Slot). }
assert(PtrE:Yo en hp)by(change(Yo(Yl en)hp);rewrite Entry;exact Ptr).
assert(Safe:YM7 en hp row addr).
{ destruct(KeyRange hp row Ptr Slot Linked Width)as[Sep|Resident].
- left;exact Sep.
- right;exact(YdcT s en hp row addr Entry Resident). }
destruct(Yfue en fin bs pl rows n bo arr tx log builder msg fence first
hp account_reads row addr(n2w 1)ret TablesE read_row Field(Yib s en hp row Entry Linked)PtrE Align Hi Safe Me T K V Body)as(New&Cells&Kept&Regions).
assert(Layout:Yao t bs pl rows n bo arr tx log builder msg fence first)by(exact(Ycm fin t bs pl rows n bo arr tx log builder msg fence first Exit New)).
assert(LinksT:forall spec,List.In spec tx_rows ->Yf1 t tx spec).
{ intros spec Member;exact(YBi fin t tx spec(f_equal(@Yy F)Exit)
(f_equal(@memaddrs 64 F)Exit)(f_equal(@be 64 F)Exit)
(Kept spec Member(or_intror(LinksE spec Member)))). }
split.
- split;[exact Layout|split;[split|split]].
+exact(YfvB t bs pl rows n bo arr tx log builder msg fence first Layout(LinksT _ read_row)).
+exact(Y6K s t bs pl rows n bo arr tx log builder msg fence first
account_reads "addr" addr Tables Block read_row Map Addr Run).
+apply(YhK en t tx OrderE);intros spec Member.
change(Yj(Yl t)tx(record_offset spec)=Yj en tx(record_offset spec)).
rewrite Exit;exact(Cells _(field_fit spec Member)).
+exact LinksT.
- intros b len a Own Cell.
change(memory(Yl t)a=memory(Yl s)a);rewrite Exit,<-Entry.
exact(Regions b len a Own Cell).
Qed.
End QbLs.
Module QbLt.
Import Base.
Import words.
Import list.
Import string.
Import mlstring.
Import panSem panProps pan_commonProps.
Import Ast.
Import QaA Qbd QY QjS QT QU QnK QZ Qaip QgT QbLs QaH QQ QgH Qa9 Qac Qah Qb9 Qoy Qbh QaI QJ1 QN Qaq QdC Qas QaQ QuY Qae Qa3 Qea Qbq QlH QaW QeQ Qcp.
Open Scope N_scope.
Local Lemma field_fit spec:List.In spec tx_rows ->record_offset spec+8<=72.
Proof.
cbn[tx_rows List.In];intros[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]]];vm_compute;discriminate.
Qed.
Local Lemma block_read_apart_from_transaction {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp item spec peer:Yao s bs pl rows n bo arr tx log builder msg fence first ->Yo s hp ->Yj s bs 72=Word(Yx item) ->Ybd s hp item ->List.In spec tx_rows ->Yj s tx(record_offset spec)=Word(Yx peer) ->Ybd s hp peer ->Yaw(YZ peer)item.
Proof.
intros(h&old&fresh&warm&Ptr&_&_&_&_&_&_&_&_&_&Block&Tx&_&Group&Unique&_)Hp Fld BlockItem Member Slot TxItem.
unfold Yo in Ptr,Hp;rewrite Hp in Ptr;injection Ptr as<-.
assert(MemberBlock:List.In YaF(block_rows++[YaF]))by(apply in_or_app;right;left;reflexivity).
destruct(Ybn s bs _ old YaF Block MemberBlock)as(pre&selected&post&Old& ((_&Cell) &_)).
destruct(Ybn s tx _ fresh spec Tx Member)as(earlier&kept&later&Fresh& ((_&Other) &_)).
assert(Selected:List.In selected old)by(rewrite Old;apply in_elt).
assert(Kept:List.In kept fresh)by(rewrite Fresh;apply in_elt).
assert(InSel:List.In selected((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;left;exact Selected).
assert(InKept:List.In kept((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;right;exact Kept).
change(Yj s bs 72=Word(Yx selected))in Cell.
assert(First:selected=item).
{ apply(Ya8 s hp hp selected item(proj1(proj1 Group selected InSel))BlockItem);congruence. }
assert(Second:kept=peer).
{ apply(Ya8 s hp hp kept peer(proj1(proj1 Group kept InKept))TxItem);congruence. }
subst selected kept.
apply(proj2 Group item peer InSel InKept);intro Equal.
rewrite !map_app in Unique;apply NoDup_app_remove_r in Unique.
exact(NoDup_app_disj(map Yx old)(map Yx fresh)Unique(Yx item)
(in_map Yx old item Selected)ltac:(rewrite Equal;exact(in_map Yx fresh peer Kept))).
Qed.
Theorem YfvD {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first addr ret:let R:=fun st=>Ybv st bs pl rows n bo arr tx log builder msg fence first in
mapped s ->R s ->Ya s(strlit "addr")addr ->
(forall hp row,Yo s hp ->Yan s bs 72(Yx row) ->YaP s hp row ->Yau row=20 ->YM7 s hp row addr) ->evaluate(Yi guestFn_record_pre_state_read,s)=(Some(panSem.Return ret),t) ->R t/\
forall b len a,YS bs pl rows n bo arr tx log builder fence first b len ->YB b len a ->memory t a=memory s a.
Proof.
intros R Map Ready Addr Supported Run.
pose proof Ready as(Tables& (_&Block) &Floor&Links).
destruct Block as(hp&row&Ptr&Slot&Linked&Width).
pose proof Tables as(cap&old&fresh&warm&Heap&Align&Hi&BsTx&TxFence&Fence&Msg&First&Bs&_).
unfold Yo in Ptr,Heap;rewrite Ptr in Heap;injection Heap as<-.
destruct(YoV s t bs(Yx row)ret(proj1 Map)Bs Slot Run)as(en&fin&value&key&Entry&Exit&Input&T&K&V&Body).
unfold Ya in Input,Addr;rewrite Addr in Input;injection Input as<-.
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact Map).
destruct(Yel s en bs pl rows n bo arr tx log builder msg fence first(f_equal(@Yy F)Entry)(f_equal(@memaddrs 64 F)Entry)(f_equal(@be 64 F)Entry)Ready)as(TablesE&IndexesE&OrderE&LinksE).
assert(Field:Yj en bs 72=Word(Yx row)).
{ change(Yj(Yl en)bs 72=Word(Yx row));rewrite Entry;exact(proj2 Slot). }
assert(PtrE:Yo en hp)by(change(Yo(Yl en)hp);rewrite Entry;exact Ptr).
assert(RowE:YaP en hp row)by(exact(Yib s en hp row Entry Linked)).
assert(MemberBlock:List.In YaF(block_rows++[YaF]))by(apply in_or_app;right;left;reflexivity).
assert(Safe:YM7 en hp row addr).
{ destruct(Supported hp row Ptr Slot Linked Width)as[Sep|Resident].
- left;exact Sep.
- right;exact(YdcT s en hp row addr Entry Resident). }
destruct(YeYb en fin bs pl rows n bo arr tx log builder msg fence first
block_fields YaF row hp addr(n2w 1)value TablesE MemberBlock Field RowE
PtrE Align Hi Safe Me T K V Body)as(stop&target&Next&Span&Address&Size&New&TablesF&Keep).
destruct(evaluate_invariants _ _ _ _ Body)as(Domain&_&Byte&_).
assert(Cells:forall off,off+8<=72 ->Yj fin tx off=Yj en tx off).
{ intros off Fit;unfold Yj;apply(Keep tx 72).
- left;right;split;reflexivity.
- unfold YB;rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
assert(LinksF:forall spec,List.In spec tx_rows ->Yf1 fin tx spec).
{ intros spec Member;destruct(LinksE spec Member)as(h&peer&H&Peer&Row).
unfold Yo in PtrE,H;rewrite PtrE in H;injection H as<-.
exists stop,peer;split;[exact Next|split;[rewrite Cells by(exact(field_fit spec Member));exact Peer|]].
apply(YqF fin hp stop peer(proj1 Span)).
apply(Yeq en fin hp peer Row Domain Byte).
assert(Apart:Yaw(YZ peer)row).
{ exact(block_read_apart_from_transaction en bs pl rows n bo arr tx log builder msg fence first
hp row spec peer TablesE PtrE Field(proj1 RowE)Member Peer(proj1 Row)). }
intros b len a Seg Cell;destruct(proj1 Row)as(Base&W&Wide&Contents).
destruct(Ycw en hp _ _ _ _ Contents Base Wide b len Seg)as(Low&Len&Top).
exact(Ykr en fin hp row addr(n2w 1)value(proj1 RowE)PtrE Hi Me T K V Body
b len a Low Len Top((proj1(Yfk _ _))Apart b len Seg)Cell). }
assert(BlockF:YcG fin bs).
{ exists stop,target;split;[exact Next|split;[split|exact(conj New(eq_trans Size Width))]].
- rewrite Domain;change(memaddrs(Yl en)(bs+n2w 72)%w);rewrite Entry;exact(proj1 Slot).
- rewrite Address;unfold Yj;rewrite(Keep bs 80).
+exact Field.
+left;left;left;split;reflexivity.
+unfold YB;rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
split.
- exact(Yel fin t bs pl rows n bo arr tx log builder msg fence first(f_equal(@Yy F)Exit)(f_equal(@memaddrs 64 F)Exit)(f_equal(@be 64 F)Exit)
(conj TablesF(conj(conj(YfvB fin bs pl rows n bo arr tx log builder msg fence first
TablesF(LinksF(Build_record_table 8 20 24 32)(or_introl eq_refl)))BlockF)
(conj(YhK en fin tx OrderE(fun spec Member=>Cells _(field_fit spec Member)))LinksF)))).
- intros b len a Own Cell.
change(memory(Yl t)a=memory(Yl s)a);rewrite Exit,<-Entry.
exact(Keep b len a Own Cell).
Qed.
End QbLt.
Module QbLu.
Import Base.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qeb QaA QaB Qcy Qar QT QCZ QU QbLt QbLs QaH QQ Qn5 QML Qab Qac Qah QiQ QJ QJ1 QN Qaq QdC Qas QuY Qae Qa3 Qcp.
Open Scope N_scope.
Local Abbreviation optional:= (Yi guestFn_get_account_optional).
Local Abbreviation block_mark:= (Yi guestFn_record_pre_state_read).
Section OptionalAccountFrame.
Context {F}(root:panLang.prog 64)(start:state 64 F)(bs pl rows n bo arr tx log:word 64)
(builder:builder_region)(msg fence first addr:word 64)(tracked:word 64->Prop).
Local Abbreviation R:= (fun st=>Ybv st bs pl rows n bo arr tx log builder msg fence first).
Hypothesis Map:mapped start.
Local Lemma YfvE(s t:state 64 F):Yl t=Yl s ->R s ->R t.
Proof.
intro Frame;exact(Yel s t bs pl rows n bo arr tx log builder msg fence first(f_equal(@Yy F)Frame)(f_equal(@memaddrs 64 F)Frame)(f_equal(@be 64 F)Frame)).
Qed.
Hypothesis TxKey:forall(s:state 64 F)hp row,R s ->Yo s hp ->Yan s tx 8(Yx row) ->YaP s hp row ->Yau row=20 ->YM7 s hp row addr.
Hypothesis BlockKey:forall s hp row,reached root start block_mark s ->R s ->Yo s hp ->Yan s bs 72(Yx row) ->YaP s hp row ->Yau row=20 ->YM7 s hp row addr.
Hypothesis Owned:forall(s:state 64 F),R s ->forall a,tracked a ->exists b len,YS bs pl rows n bo arr tx log builder fence first b len/\YB b len a.
Hypothesis Witness:forall s t value,reached root start after_block_read s ->R s ->evaluate(after_block_read,s)=(Some(panSem.Return value),t) ->R t/\forall a,tracked a ->memory t a=memory s a.
Local Lemma YfvF(s t:state 64 F):R s ->(forall b len a,YS bs pl rows n bo arr tx log builder fence first b len ->YB b len a ->memory t a=memory s a) ->forall a,tracked a ->memory t a=memory s a.
Proof.
intros Ready Frame a Track;destruct(Owned s Ready a Track)as(b&len&Region&Cell).
exact(Frame b len a Region Cell).
Qed.
Local Lemma YfvG(s t:state 64 F):Yl t=Yl s ->forall a,tracked a ->memory t a=memory s a.
Proof. intros Frame a _;exact(f_equal(fun st=>memory st a)Frame). Qed.
Local Lemma YfvH s t ret:reached root start block_lookup_tail s ->R s ->Ya s(strlit "addr")addr ->evaluate(block_lookup_tail,s)=(Some(panSem.Return ret),t) ->R t/\forall a,tracked a ->memory t a=memory s a.
Proof.
intros At Live Ptr Run.
destruct(Ypq root start s t addr ret At(proj1(path_mapped _ _ _ _ Map At))Ptr Run)as[Same|(mark&marked&before&last&value&AtMark&Entry&Key&Write&ReadEntry&_&AtRead&Read&Exit)].
- exact(conj(YfvE s t Same Live)(YfvG s t Same)).
- pose proof(YfvE s mark Entry Live)as Rm.
destruct(YfvD mark marked bs pl rows n bo arr tx log builder msg fence first
addr value(path_mapped _ _ _ _ Map AtMark)Rm Key(fun hp row=>BlockKey mark hp row AtMark Rm)Write)as(Updated&KeepMark).
destruct(Witness before last ret AtRead(YfvE marked before ReadEntry Updated)Read)as(Rlast&KeepRead).
split;[exact(YfvE last t Exit Rlast)|].
intros a Track.
rewrite(YfvG last t Exit a Track), (KeepRead a Track),
(YfvG marked before ReadEntry a Track), (YfvF mark marked Rm KeepMark a Track).
exact(YfvG s mark Entry a Track).
Qed.
Theorem YfvI s t ret:reached root start optional s ->R s ->Ya s(strlit "addr")addr ->evaluate(optional,s)=(Some(panSem.Return ret),t) ->R t/\forall a,tracked a ->memory t a=memory s a.
Proof.
intros At Live Ptr Run.
pose proof(path_mapped _ _ _ _ Map At)as Ms.
rewrite(proj1 installed_account_marks)in At,Run.
destruct(YaD(YdZ 8 "addr") (YmT optional)s t ret eq_refl Run)as(u&Mark&Tail).
destruct(YfvC s u bs pl rows n bo arr tx log builder msg fence first addr
Ms Live Ptr(fun hp row=>TxKey s hp row Live)Mark)as(Ru&KeepFirst).
pose proof(reached_child _ _ _ _ _ _ At(seq_right_run _ _ _ _ Mark))as AtTail.
pose proof(path_mapped _ _ _ _ Map AtTail)as Mu.
pose proof(YDM s u addr Ptr Mark)as Au.
destruct(Yya _ _ u t addr ret AtTail(proj1 Mu)Au Tail)as[Same|(mark&marked&last&value&AddrM&Entry&MarkM&AtBlock&Read&Exit)].
- split;[exact(YfvE u t Same Ru)|].
intros a Track;rewrite(YfvG u t Same a Track).
exact(YfvF s u Live KeepFirst a Track).
- pose proof(YfvE u mark Entry Ru)as Rm.
assert(Mm:mapped mark).
{ change(mapped(Yl mark));rewrite Entry;exact Mu. }
destruct(YfvC mark marked bs pl rows n bo arr tx log builder msg fence first
addr Mm Rm AddrM(fun hp row=>TxKey mark hp row Rm)MarkM)as(Rmarked&KeepSecond).
destruct(YfvH marked last value
AtBlock Rmarked(YDM mark marked addr AddrM MarkM)Read)as(Rlast&KeepRead).
split;[exact(YfvE last t Exit Rlast)|].
intros a Track;rewrite(YfvG last t Exit a Track), (KeepRead a Track),
(YfvF mark marked Rm KeepSecond a Track), (YfvG u mark Entry a Track).
exact(YfvF s u Live KeepFirst a Track).
Qed.
End OptionalAccountFrame.
Section OptionalAccount.
Context {F}(root:panLang.prog 64)(start:state 64 F)(bs pl rows n bo arr tx log:word 64)
(builder:builder_region)(msg fence first addr:word 64).
Local Abbreviation R:= (fun st=>Ybv st bs pl rows n bo arr tx log builder msg fence first).
Hypothesis Map:mapped start.
Hypothesis TxKey:forall(s:state 64 F)hp row,R s ->Yo s hp ->Yan s tx 8(Yx row) ->YaP s hp row ->Yau row=20 ->YM7 s hp row addr.
Hypothesis BlockKey:forall s hp row,reached root start block_mark s ->R s ->Yo s hp ->Yan s bs 72(Yx row) ->YaP s hp row ->Yau row=20 ->YM7 s hp row addr.
Hypothesis Witness:forall s t value,reached root start after_block_read s ->R s ->evaluate(after_block_read,s)=(Some(panSem.Return value),t) ->R t.
Theorem YfvJ s t ret:reached root start optional s ->R s ->Ya s(strlit "addr")addr ->evaluate(optional,s)=(Some(panSem.Return ret),t) ->R t.
Proof.
intros At Live Ptr Run.
refine(proj1(YfvI root start bs pl rows n bo arr tx log builder msg fence first addr(fun _:word 64=>False)Map TxKey BlockKey _ _ s t ret At Live Ptr Run)).
- intros u Ready a[].
- intros st fin value Visit Ready Read;split;[exact(Witness st fin value Visit Ready Read)|intros a[]].
Qed.
End OptionalAccount.
End QbLu.
Module Qm5.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QaA Qcy Qbd QY QT QCZ QU Qan Qaj QbLu QOL QaH QQ QbS Qcz Qab Qai Qbs Qb9 QJ Qaa QaI QJ1 QNe QN Qaq QdC Qas QG QaQ QuY Qae Qa3 Qbq Qcp Qad.
Open Scope N_scope.
Local Abbreviation optional:= (Yi guestFn_get_account_optional).
Definition YcL(bs addr:word 64):=w2n addr+27<=w2n bs+80 \/(w2n Yz<=w2n addr/\w2n addr+20<=dimword 64).
Local Lemma block_read_table_after_record {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp row:Yao s bs pl rows n bo arr tx log builder msg fence first ->Yo s hp ->Yan s bs 72(Yx row) ->YaP s hp row ->w2n bs+80<=w2n(Yx row).
Proof.
intros(h&old&fresh&warm&Ptr&_&_&_&_&_&_&_&_&_&Block&_&_&Group&_&Bounds)Heap Slot Linked.
unfold Yo in Ptr,Heap;rewrite Heap in Ptr;injection Ptr as<-.
assert(Member:List.In YaF(block_rows++[YaF]))by(apply in_or_app;right;left;reflexivity).
destruct(Ybn s bs _ old YaF Block Member)as(pre&chosen&post&Old& ((_&Cell) &_)).
assert(InRow:List.In chosen((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;left;rewrite Old;apply in_elt).
destruct(proj1 Group chosen InRow)as(Ready&Apart).
assert(Same:chosen=row).
{ apply(Ya8 s hp hp chosen row Ready(proj1 Linked));change(Yj s bs 72=Word(Yx chosen))in Cell;pose proof(proj2 Slot)as Field;congruence. }
subst chosen.
assert(Gap:YS bs pl rows n bo arr tx log builder fence first(n2w 88) (w2n bs+80-88)).
{ left;left;unfold Ybq;right;right;right;right;right;auto. }
assert(Head:YZ row(Yx row)88)by(left;split;reflexivity).
pose proof(Apart _ _ _ _ Gap Head)as BoundsHead.
pose proof(proj1(Bounds bs 80 ltac:(left;left;left;split;reflexivity)))as Low.
pose proof(proj1 Ready)as Source.
unfold YV in BoundsHead;change(w2n(n2w 88:word 64))with 88 in BoundsHead;unfold sourceBase in Source;lia.
Qed.
Theorem YfvK input ctxt initial k s t ret lower bs pl rows n bo arr tx log builder msg fence first addr:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let start:=set_clock k initial in
reached QG.entry_call start optional s ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock t ->Ybv s bs pl rows n bo arr tx log builder msg fence first ->w2n YG<=w2n bs ->Ya s(strlit "addr")addr ->YcL bs addr ->evaluate(optional,s)=(Some(panSem.Return ret),t) ->Ybv t bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros D start At Releases Saved Low Live Sponge Key KeyRange Run.
assert(Map:mapped start)by(split;[exact(evaluate_decls_functions _ _ _ D)|exact(YR _ _ _ D)]).
pose proof(path_mapped _ _ _ _ Map At)as Ms.
pose proof(proj1 Live)as(hp&old&fresh&warm&Ptr&Align&Hi&BsTx&_).
assert(TxRange:YoB tx addr).
{ destruct KeyRange as[Older|High];[left;lia|right;exact High]. }
refine(YfvJ optional s bs pl rows n bo arr tx log builder msg fence first addr
Ms _ _ _ s t ret(reached_root _ _)Live Key Run).
- intros u cap row Ready _ Slot _ Width;left;rewrite Width.
destruct TxRange as[Older|High];[left;left|right;exact High].
pose proof(proj1(proj2(proj2 Ready)) (Build_record_table 8 20 24 32)
(Yx row)(or_introl eq_refl)(proj2 Slot));lia.
- intros u cap row _ Ready Heap Slot Linked Width.
left;rewrite Width.
destruct KeyRange as[Older|High];[left;left|right;exact High].
pose proof(block_read_table_after_record u bs pl rows n bo arr tx log builder msg fence first cap row(proj1 Ready)Heap Slot Linked);lia.
- intros u v value Witness Ready Read.
pose proof(Yn _ _ _ _ _ _ At Witness)as Visit.
destruct(indexed_witness_nibble_order input ctxt initial k u D Visit)as(other&nib&B&Nib&Before).
pose proof(proj1 Ready)as(h&older&new&hot&H&A&Limit&BsBefore&TxFence&Fence&Msg&First&Block&_).
rewrite Block in B;injection B as<-.
exact(YddS input ctxt initial k u v lower bs pl rows n bo arr tx log builder msg fence first
nib value D Visit Releases Saved(N.le_trans _ _ _ Low(Ya6 _ _ _ _ _ _ _ _ Witness Run Read))Ready Sponge Nib Before Read).
Qed.
Import QaH QJ1 Qaq.
Theorem YfvL input ctxt initial k s t ret lower
bs pl rows n bo arr tx log builder msg fence first addr:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let start:=set_clock k initial in
let R:=fun st=>Ybv st bs pl rows n bo arr tx log builder msg fence first in
reached QG.entry_call start optional s ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock t ->R s ->w2n YG<=w2n bs ->Ya s(strlit "addr")addr ->
(forall u hp row,R u ->Yo u hp ->Yan u tx 8(Yx row) ->YaP u hp row ->Yau row=20 ->YM7 u hp row addr) ->
(forall u hp row,reached optional s(Yi guestFn_record_pre_state_read)u ->R u ->Yo u hp ->Yan u bs 72(Yx row) ->YaP u hp row ->Yau row=20 ->YM7 u hp row addr) ->evaluate(optional,s)=(Some(panSem.Return ret),t) ->R t/\forall a,YB msg 176 a ->memory t a=memory s a.
Proof.
intros D start R At Releases Saved Low Live Sponge Key TxKey BlockKey Run.
assert(Map:mapped start)by(split;[exact(evaluate_decls_functions _ _ _ D)|exact(YR _ _ _ D)]).
pose proof(path_mapped _ _ _ _ Map At)as Ms.
refine(YfvI optional s bs pl rows n bo arr tx log builder msg fence first addr(YB msg 176)Ms TxKey BlockKey _ _ s t ret(reached_root _ _)Live Key Run).
- intros u Ready a Cell.
pose proof(proj1 Ready)as(h&older&new&hot&H&A&Limit&BsBefore&TxFence&Fence&Msg&_).
exists fence,(w2n first-w2n fence);split;[right;split;reflexivity|].
unfold YB in*;lia.
- intros u v value Witness Ready Read.
pose proof(Yn _ _ _ _ _ _ At Witness)as Visit.
destruct(indexed_witness_nibble_order input ctxt initial k u D Visit)as(other&nib&B&Nib&Before).
pose proof(proj1 Ready)as(h&older&new&hot&H&A&Limit&BsBefore&TxFence&Fence&Msg&First&Block&_).
rewrite Block in B;injection B as<-.
exact(YddR input ctxt initial k u v lower
bs pl rows n bo arr tx log builder msg fence first nib value D Visit Releases Saved(N.le_trans _ _ _ Low(Ya6 _ _ _ _ _ _ _ _ Witness Run Read))Ready Sponge Nib Before Read).
Qed.
End Qm5.
Module QbLv.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QT QU QHP Qax Qcl Qbj Qbw Qdu Qac Qaf Qao QJ QcP QN Qam.
Local Abbreviation move:= (Yi guestFn_move_ether).
Local Abbreviation account:= (Yi guestFn_get_account).
Local Abbreviation optional:= (Yi guestFn_get_account_optional).
Local Abbreviation get:= (strlit "get_account").
Local Abbreviation get_optional:= (strlit "get_account_optional").
Local Definition YfvM f b key(p:prog 64):bool:=match p with DecCall x One n[Var Local k]_=>bool_decide(x=b) &&bool_decide(n=f) &&bool_decide(k=key)
|_=>false end.
Local Definition sender_site:=YfvM get(strlit "s") (strlit "sender").
Local Definition recipient_site:=YfvM get(strlit "r") (strlit "recipient").
Local Definition YfvN(p:prog 64):bool:=YfvM get_optional(strlit "a") (strlit "addr")p&&match p with DecCall _ _ _ _(Seq(If _ call _) (panLang.Return _)) =>invokes_name(strlit "acct_empty")call|_=>false end.
Local Definition YfvO(p:prog 64):bool:=match p with Seq(panLang.Call _ f[panLang.Load One(Op asm.Add[Var Global x;Const off]);Var Local k;Const one])
(DecCall _ _ g[panLang.Load One(Op asm.Add[Var Global y;Const next]);_]_) =>bool_decide(f=strlit "htab_set") &&bool_decide(g=strlit "htab_get") &&bool_decide(y=strlit "ts") &&bool_decide(next=n2w 16) &&bool_decide(x=strlit "ts") &&bool_decide(off=n2w 8) &&bool_decide(k=strlit "addr") &&bool_decide(one=n2w 1)
|_=>false end.
Local Definition transfer_names:=Eval vm_compute in call_closure 5000[](Qdu.callees move).
Local Definition transfer_callee f:=existsb(fun k=>bool_decide(k=f))transfer_names.
Local Definition YfvP p:=
(invokes_name get_optional p&&negb(YfvN p)) ||
(invokes_name get p&&negb(sender_site p||recipient_site p)).
Local Definition sender_tail:=match move with DecCall _ _ _ _ p=>p|_=>panLang.Skip end.
Local Example read_origins_checked:YzL YfvO YlH(fun f=>bool_decide(f=get_optional)) /\
YzL YfvN YlH(fun f=>bool_decide(f=get)) /\
excludes_site(YhY YfvO YlH)(fun _=>true)move=true/\
excludes_site(YhY YfvN YlH)(fun _=>true)move=true/\
forallb(YaG YfvP transfer_callee)(functions guestAst)=true/\
excludes_site YfvP transfer_callee move=true/\
forallb(YaG sender_site transfer_callee)(functions guestAst)=true/\
excludes_site sender_site transfer_callee sender_tail=true/\
transfer_callee get=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Example sender_binding:move=DecCall(strlit "s")One get[Var Local(strlit "sender")]sender_tail.
Proof. reflexivity. Qed.
Local Opaque evaluate Yh.
Local Strategy opaque[transfer_callee].
Local Lemma YfvQ f site args:YN site f args ->invokes_name f site=true.
Proof.
destruct site;cbn[YN];try contradiction;intros[->_];apply bool_decide_spec;reflexivity.
Qed.
Local Lemma YfvR f b key p args:YfvM f b key p=true ->YN p f args ->exists tail,p=DecCall b One f[Var Local key]tail/\args=[Var Local key].
Proof.
destruct p;try discriminate;destruct s;try discriminate.
destruct l as[|e[|? es]];try discriminate.
all:destruct e;try discriminate;destruct v;try discriminate.
cbn[YfvM YN];intros Pass[-> <-].
apply andb_true_iff in Pass as[Left Key];apply andb_true_iff in Left as[Bind _].
apply bool_decide_spec in Bind;apply bool_decide_spec in Key;subst.
eexists;split;reflexivity.
Qed.
Local Lemma YfvS {F}(en caller:state 64 F)site:code en=Yh ->reached move en site caller ->sender_site site=true ->site=move/\caller=en.
Proof.
intros Code Visit Mark.
destruct read_origins_checked as(_&_&_&_&_&_&Closed&Tail&Get).
destruct(Ya2 _ _ _ _ Visit)as[(-> & ->)|(? & ? &Step&Rest)];[auto|].
rewrite sender_binding in Step;inversion Step;subst.
- match goal with Entry:QJ.entry_call en get _ _ _ _|-_=>pose proof(Yer _ _ Closed _ _ _ _ _ _ Code Entry Get)as Safe
end.
pose proof(YaU _ _ Closed _ _ _ _(Yfi _ _ _ _ Code Step)Safe Rest)as No;congruence.
- pose proof(YaU _ _ Closed _ _ _ _(Yfi _ _ _ _ Code Step)Tail Rest)as No;congruence.
Qed.
Theorem YfvT {F}(en on:state 64 F)p:code en=Yh ->reached move en p on ->YfvN p=true ->exists site caller args ls rt,reached move en site caller/\YN site get args/\
QJ.entry_call caller get args account ls rt/\p=account/\on=set_locals ls(dec_clock caller) /\
((caller=en/\args=[Var Local(strlit "sender")]) \/exists tail,site=DecCall(strlit "r")One get[Var Local(strlit "recipient")]tail/\args=[Var Local(strlit "recipient")]).
Proof.
intros Code AtOp Wrapper;destruct read_origins_checked as(_& (DeclGet&ParentsGet) &_&RootGet&NoBad&NoRootBad&_).
destruct(Yf2 YfvN YlH(fun f=>bool_decide(f=get))DeclGet ParentsGet
move en on p Code RootGet eq_refl AtOp Wrapper)as(site&caller&AtRead&_& [Off|(f&args&ls&rt&Name&Call&Entry& ->)]);[discriminate Off|].
apply bool_decide_spec in Name;subst f.
assert(Decl:FLOOKUP Yh get=Some([(strlit "addr",One)],(account,One)))by(vm_compute;reflexivity).
pose proof Entry as(vs&E&Lookup&Tick).
pose proof(Yaj caller _ _ _ _ _ _ _ _(YP _ _ Code _ _ AtRead)Decl Lookup)as ->.
do 5 eexists;repeat first[eassumption|reflexivity|split].
pose proof(YaU _ _ NoBad _ _ _ _ Code NoRootBad AtRead)as Safe.
unfold YfvP in Safe;rewrite(YfvQ _ _ _ Call)in Safe.
destruct(sender_site site)eqn:Sender.
- destruct(YfvS en caller site Code AtRead Sender)as(_& ->).
destruct(YfvR _ _ _ _ _ Sender Call)as(_&_& ->);left;auto.
- assert(Recipient:recipient_site site=true)by(destruct(recipient_site site);[reflexivity|apply orb_false_iff in Safe as[_ Bad];discriminate Bad]).
right;exact(YfvR _ _ _ _ _ Recipient Call).
Qed.
Theorem YfvU {F}(en seen:state 64 F):code en=Yh ->reached move en optional seen ->exists site caller args ls rt op_ls op_rt,reached move en site caller/\
YN site get args/\
QJ.entry_call caller get args account ls rt/\
QJ.entry_call(set_locals ls(dec_clock caller))get_optional[Var Local(strlit "addr")]optional op_ls op_rt/\
seen=set_locals op_ls(dec_clock(set_locals ls(dec_clock caller))) /\
((caller=en/\ args=[Var Local(strlit "sender")]) \/exists tail,site=DecCall(strlit "r")One get[Var Local(strlit "recipient")]tail/\
args=[Var Local(strlit "recipient")]).
Proof.
intros Code Visit.
destruct read_origins_checked as((DeclOp&ParentsOp) & (DeclGet&ParentsGet) &RootOp&RootGet&NoBad&NoRootBad&_).
destruct(Yf2 YfvO YlH(fun f=>bool_decide(f=get_optional))DeclOp ParentsOp
move en seen optional Code RootOp eq_refl Visit eq_refl)as(p&on&AtOp&_& [Off|(f&xs&ols&ort&Name&CallOp&EnterOp& ->)]);[discriminate Off|].
apply bool_decide_spec in Name;subst f.
pose proof(YaU _ _ NoBad _ _ _ _ Code NoRootBad AtOp)as Form.
unfold YfvP in Form;rewrite(YfvQ _ _ _ CallOp)in Form.
assert(Wrapper:YfvN p=true).
{ destruct(YfvN p);[reflexivity|discriminate Form]. }
assert(Operands:xs=[Var Local(strlit "addr")]).
{ assert(Mark:YfvM get_optional(strlit "a")(strlit "addr")p=true).
{ unfold YfvN in Wrapper;apply andb_true_iff in Wrapper;tauto. }
destruct(YfvR _ _ _ _ _ Mark CallOp)as(_&_&Args);exact Args.
}
subst xs.
destruct(YfvT en on p Code AtOp Wrapper)as(site&caller&args&ls&rt&AtRead&Call&Entry& -> & -> &Role).
do 7 eexists;repeat first[eassumption|reflexivity|split].
Qed.
End QbLv.
Module QbLw.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QPP QagP QT QQ Qfb Qab QdT Qgl QJ Qbu Qbh QaI QN Qae Qam Qad.
Open Scope N_scope.
Local Abbreviation copy_body:= (Yi guestFn_acct_copy).
Local Example copy_decl:FLOOKUP Yh(strlit "acct_copy")=Some([(strlit "a",One)],(copy_body,One)) /\
YeH(strlit "acct_copy")=true.
Proof. vm_compute;split;reflexivity. Qed.
End QbLw.
Module QbLx.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import QbLw QPQ QT QU Qax Qan QQ Qdu Qfb Qab QdT Qgl Qaf Qao QJ Qbu Q43 QaI QN QaA8 Qaiv Qaa QG Qam.
Open Scope N_scope.
Local Abbreviation move_body:= (Yi guestFn_move_ether).
Local Abbreviation account_body:= (Yi guestFn_get_account).
Local Abbreviation optional_body:= (Yi guestFn_get_account_optional).
Local Definition YfvV:=Eval vm_compute in call_closure 5000[](Qdu.callees move_body).
Local Definition YfvW f:=existsb(fun k=>bool_decide(k=f))YfvV.
Local Example recipient_binding_checked:forallb(YaG Ydcj YfvW)(functions guestAst)=true/\
scoped_slot(strlit "recipient")Ydcj YfvW move_body=true.
Proof. vm_compute;split;reflexivity. Qed.
Theorem YfvX {F}(en caller:state 64 F)site key:code en=Yh ->reached move_body en site caller ->Ydcj site=true ->Ya en(strlit "recipient")key ->Ya caller(strlit "recipient")key.
Proof.
intros Code Visit Mark Key;unfold Ya.
rewrite(YbQh(strlit "recipient")Ydcj YfvW(proj1 recipient_binding_checked)move_body(proj2 recipient_binding_checked)en caller site Code Visit Mark).
exact Key.
Qed.
Local Opaque evaluate.
End QbLx.
Module Q1Y.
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
Import QT QU Qn5 Qac Qaf QJ Qgl QPA QNG Qbh QaI QN QbLv QbLx.
Local Abbreviation move:= (Yi guestFn_move_ether).
Local Abbreviation account:= (Yi guestFn_get_account).
Local Abbreviation optional:= (Yi guestFn_get_account_optional).
Local Abbreviation get:= (strlit "get_account").
Local Abbreviation get_optional:= (strlit "get_account_optional").
Local Example read_declarations:FLOOKUP Yh get=Some([(strlit "addr",One)],(account,One)) /\
FLOOKUP Yh get_optional=Some([(strlit "addr",One)],(optional,One)).
Proof. vm_compute;split;reflexivity. Qed.
Local Opaque Yh.
Local Lemma YfvY {F}(s:state 64 F)f body read_key key ls rt:code s=Yh ->FLOOKUP Yh f=Some([(strlit "addr",One)],(body,One)) ->Ya s read_key key ->QJ.entry_call s f[Var Local read_key]body ls rt ->Ya(set_locals ls(dec_clock s))(strlit "addr")key.
Proof.
intros Code Decl Key(vs&Args&Lookup&Tick).
cbn[extra.OPT_MMAP eval]in Args;rewrite Key in Args;injection Args as<-.
unfold lookup_code in Lookup;rewrite Code,Decl in Lookup.
destruct(_&&_)%bool in Lookup;[|discriminate Lookup].
injection Lookup as<- _.
unfold Ya;cbn[set_locals locals list.ZIP list.MAP List.map].
first[reflexivity|rewrite FLOOKUP_FUPDATE_LIST;reflexivity].
Qed.
Theorem YfvZ {F}(en seen:state 64 F)bs pl rows n bo arr tx log builder msg fence first sender:let R:=fun s=>Yao s bs pl rows n bo arr tx log builder msg fence first in
code en=Yh ->reached move en optional seen ->Ya en(strlit "sender")sender ->R en ->account_key_phase true en tx sender ->
(forall caller tail,reached move en(DecCall(strlit "r")One get[Var Local(strlit "recipient")]tail)caller ->exists key,Ya caller(strlit "recipient")key/\R caller/\account_key_phase true caller tx key) ->exists key,R seen/\account_key_phase true seen tx key/\Ya seen(strlit "addr")key.
Proof.
intros R Code Visit Sender Start SenderPhase Recipient.
destruct(YfvU en seen Code Visit)as(site&caller&args&ls&rt&op_ls&op_rt&At&Called&Entry&Read& -> &Role).
assert(C:code caller=Yh)by exact(YP _ _ Code _ _ At).
set(a:=set_locals ls(dec_clock caller))in*.
set(s:=set_locals op_ls(dec_clock a))in*.
assert(Same:Yl s=Yl caller)by reflexivity.
assert(Ca:code a=Yh)by exact C.
assert(Handoff:forall operand key,Ya caller operand key ->QJ.entry_call caller get[Var Local operand]account ls rt ->R caller ->account_key_phase true caller tx key ->R s/\account_key_phase true s tx key/\Ya s(strlit "addr")key).
{ intros operand key Key Call Tables Phase;split.
- exact(Ycm caller s bs pl rows n bo arr tx log builder msg fence first Same Tables).
- split.
+destruct Phase as[(Linked&Lo&Hi)|Heap].
*left;exact(conj(Y2F caller s tx Same Linked)(conj Lo Hi)).
*right;exact(YKg true caller s tx key Same Heap).
+exact(YfvY a get_optional optional(strlit "addr")key op_ls op_rt
Ca(proj2 read_declarations)
(YfvY caller get account operand key ls rt C(proj1 read_declarations)Key Call)Read). }
destruct Role as[(-> & ->)|(tail& -> & ->)].
- exists sender;exact(Handoff(strlit "sender")sender Sender Entry Start SenderPhase).
- destruct(Recipient caller tail At)as(key&Addr&Tables&Phase).
exists key;exact(Handoff(strlit "recipient")key Addr Entry Tables Phase).
Qed.
Theorem YRG {F}(en seen:state 64 F)sender recipient:code en=Yh ->reached move en account seen ->Ya en(strlit "sender")sender ->Ya en(strlit "recipient")recipient ->Ya seen(strlit "addr")sender \/Ya seen(strlit "addr")recipient.
Proof.
intros Code Visit Sender Recipient.
destruct(YfvT en seen account Code Visit eq_refl)as(site&caller&args&ls&rt&At&Here&Enter&_& -> &Role).
destruct Role as[(-> & ->)|(tail& -> & ->)].
- left;exact(YfvY en get account(strlit "sender")sender ls rt Code(proj1 read_declarations)Sender Enter).
- right;exact(YfvY caller get account(strlit "recipient")recipient ls rt(YP _ _ Code _ _ At)(proj1 read_declarations)
(YfvX en caller _ recipient Code At eq_refl Recipient)Enter).
Qed.
Theorem Yfva {F}(en seen:state 64 F)sender recipient:code en=Yh ->reached move en optional seen ->Ya en(strlit "sender")sender ->Ya en(strlit "recipient")recipient ->Ya seen(strlit "addr")sender \/Ya seen(strlit "addr")recipient.
Proof.
intros Code Visit Sender Recipient.
destruct(YfvU en seen Code Visit)as(site&caller&args&ls&rt&op_ls&op_rt&At&Called&Entry&Read& -> &Role).
assert(C:code caller=Yh)by exact(YP _ _ Code _ _ At).
set(a:=set_locals ls(dec_clock caller))in*.
assert(Ca:code a=Yh)by exact C.
assert(Handoff:forall operand key,Ya caller operand key ->QJ.entry_call caller get[Var Local operand]account ls rt ->Ya(set_locals op_ls(dec_clock a))(strlit "addr")key).
{ intros operand key Key Call.
exact(YfvY a get_optional optional(strlit "addr")key op_ls op_rt
Ca(proj2 read_declarations)
(YfvY caller get account operand key ls rt C(proj1 read_declarations)Key Call)Read). }
destruct Role as[(-> & ->)|(tail& -> & ->)].
- left;exact(Handoff(strlit "sender")sender Sender Entry).
- right;apply(Handoff(strlit "recipient")recipient);[|exact Entry].
exact(YfvX en caller _ recipient Code At eq_refl Recipient).
Qed.
End Q1Y.
Module QbLy.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import QPQ QT QCZ QU Qan Qaj Q7r Q9O Qm5 QaD QQ QbS Qa6 Qfb Qab Qai QdT Q43 Qaf Qao QJ Qbu Qaa QN QdC QG Qaz Qbv Qam Q1Y.
Open Scope N_scope.
Local Abbreviation move:= (Yi guestFn_move_ether).
Local Abbreviation get:= (strlit "get_account").
Local Abbreviation account:= (Yi guestFn_get_account).
Local Example get_declaration:FLOOKUP Yh get=Some([(strlit "addr",One)],(account,One)) /\YeH get=true.
Proof. vm_compute;split;reflexivity. Qed.
Local Opaque evaluate.
Theorem Yfvb input ctxt initial k en fin outcome lower site args
bs pl rows n bo arr tx log builder msg fence first sender recipient:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let start:=set_clock k initial in
let R:=fun s=>Ybv s bs pl rows n bo arr tx log builder msg fence first in
reached QG.entry_call start move en ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->evaluate(move,en)=(outcome,fin) ->lower<=clock fin ->w2n YG<=w2n bs ->Ya en(strlit "sender")sender ->Ya en(strlit "recipient")recipient ->YcL bs sender ->YcL bs recipient ->YN site get args ->YcF move en R site get args.
Proof.
intros D start R Root Releases Saved Whole Low Sponge Sender Recipient SenderRange RecipientRange
Here s body ls rt r t At Live Enter Run Flow.
assert(Map:mapped start)by(split;[exact(evaluate_decls_functions _ _ _ D)|exact(YR _ _ _ D)]).
pose proof(path_mapped _ _ _ _ Map Root)as M.
pose proof(YP _ _(proj1 M)_ _ At)as Code.
destruct(YcD s t get args body ls rt r Code(proj2 get_declaration)Enter Run Flow)as(ret& ->).
pose proof Enter as(vs&Operands&Lookup&Tick).
pose proof(Yaj s _ _ _ _ _ _ _ _ Code(proj1 get_declaration)Lookup)as ->.
set(z:=set_locals ls(dec_clock s))in*.
assert(Entered:reached move en account z).
{ refine(reached_child _ _ _ _ _ _ At _).
destruct site;cbn[YN]in Here;try contradiction;destruct Here as[-> ->].
- exact(called_run _ _ _ _ _ _ _ Enter).
- exact(bound_run _ _ _ _ _ _ _ _ _ Enter). }
refine(Yf5q input ctxt initial k move en z t ret bs pl rows n bo arr tx log builder msg fence first
D Root Entered(Yel s z bs pl rows n bo arr tx log builder msg fence first eq_refl eq_refl eq_refl Live)Sponge _ Run).
intros u v value Visit Ready Read.
destruct(Yfva en u sender recipient(proj1 M)Visit Sender Recipient)as[From|To].
- exact(YfvK input ctxt initial k u v value lower bs pl rows n bo arr tx log builder msg
fence first sender D(Yn _ _ _ _ _ _ Root Visit)Releases Saved(N.le_trans _ _ _ Low(Ya6 _ _ _ _ _ _ _ _ Visit Whole Read))Ready Sponge From SenderRange Read).
- exact(YfvK input ctxt initial k u v value lower bs pl rows n bo arr tx log builder msg
fence first recipient D(Yn _ _ _ _ _ _ Root Visit)Releases Saved(N.le_trans _ _ _ Low(Ya6 _ _ _ _ _ _ _ _ Visit Whole Read))Ready Sponge To RecipientRange Read).
Qed.
Theorem Yfvc input ctxt initial k en fin outcome lower site caller
bs pl rows n bo arr tx log builder msg fence first sender recipient:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let start:=set_clock k initial in
let R:=fun s=>Ybv s bs pl rows n bo arr tx log builder msg fence first in
reached QG.entry_call start move en ->R en ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->evaluate(move,en)=(outcome,fin) ->lower<=clock fin ->w2n YG<=w2n bs ->Ya en(strlit "sender")sender ->Ya en(strlit "recipient")recipient ->YcL bs sender ->YcL bs recipient ->Yak bs tx ->FLOOKUP(globals en)sk_key=Some(ValWord(YE bs)) ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w YbH)) ->reached move en site caller ->Ydcl site=true ->R caller.
Proof.
intros D start R Root Live Releases Saved Whole Low Sponge Sender Recipient SenderRange RecipientRange Order Buffer
Before After Log Cap At Mark.
assert(Map:mapped start)by(split;[exact(evaluate_decls_functions _ _ _ D)|exact(YR _ _ _ D)]).
pose proof(proj1 Live)as(hp&old&fresh&warm&Ptr&Align&Hi&BsTx&_).
assert(Range:forall addr,YcL bs addr ->YoB tx addr).
{ intros addr[Older|High];[left;lia|right;exact High]. }
exact(Yfv9 en caller site bs pl rows n bo arr tx log builder msg fence first sender recipient(path_mapped _ _ _ _ Map Root)Live Sender Recipient(Range _ SenderRange)(Range _ RecipientRange)Order Buffer Before After Log Cap(fun p args Here=>Yfvb input ctxt initial k en fin outcome lower p args
bs pl rows n bo arr tx log builder msg fence first sender recipient D Root Releases Saved Whole Low Sponge
Sender Recipient SenderRange RecipientRange Here)At Mark).
Qed.
End QbLy.
Module QbLz.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import QPQ QT QCZ QU Qan Qaj Q7r Q9O Qm5 QaD QQ QbS Qa6 Qfb Qab Qai QdT Q43 Qaf Qao QJ Qbu Qaa QN QdC QG Qaz Qbv Qam Q1Y.
Open Scope N_scope.
Local Abbreviation move:= (Yi guestFn_move_ether).
Local Abbreviation get:= (strlit "get_account").
Local Abbreviation account:= (Yi guestFn_get_account).
Import QbLy Qn5 QeI QNG QPA Qain QtF QaA Qea QaQ Qgl QaH Qa3 Qaq Qae QbLx QaI Qas.
Import Parameters.
Local Opaque evaluate Yh guestAst.
Lemma Yfvd {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first addr:Ybv s bs pl rows n bo arr tx log builder msg fence first ->YcL bs addr ->account_key_phase true s tx addr.
Proof.
intros(Layout& (Read&_) &Floor&Links) [Older|High];[right|left;exact(conj Read High)].
pose proof Layout as(h&old&fresh&warm&Ptr&Al&Max&BsTx&_).
destruct Read as(hp&row&H&Slot&Ready&Width).
exists hp,row;refine(conj H(conj Slot(conj Ready(conj Width _)))).
unfold YdcJ,Y7t,YdCs;left;rewrite Width.
pose proof(Floor(Build_record_table 8 20 24 32)(Yx row)
(or_introl eq_refl)(proj2 Slot))as Sep;clear - Older BsTx Sep;lia.
Qed.
Theorem Yfve input ctxt initial k en fin outcome lower seen
bs pl rows n bo arr tx log builder msg fence first sender recipient:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let start:=set_clock k initial in
let R:=fun s=>Ybv s bs pl rows n bo arr tx log builder msg fence first in
reached QG.entry_call start move en ->R en ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->evaluate(move,en)=(outcome,fin) ->lower<=clock fin ->w2n YG<=w2n bs ->Ya en(strlit "sender")sender ->Ya en(strlit "recipient")recipient ->YcL bs sender ->YcL bs recipient ->Yak bs tx ->FLOOKUP(globals en)sk_key=Some(ValWord(YE bs)) ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w YbH)) ->reached move en(Yi guestFn_get_account_optional)seen ->exists addr,Yao seen bs pl rows n bo arr tx log builder msg fence first/\
account_key_phase true seen tx addr/\Ya seen(strlit "addr")addr.
Proof.
intros D start R Root Live Releases Saved Whole Low Sponge Sender Recipient SenderRange RecipientRange
Order Buffer Before After Log Cap Visit.
assert(Map:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst initial D)|exact(Qaj.YR guestAst(set_structs ctxt(sourceInitialState input))initial D)]).
pose proof(YP _ _(proj1 Map)_ _ Root)as Code.
apply(YfvZ en seen bs pl rows n bo arr tx log builder msg fence first sender Code Visit Sender(proj1 Live)(Yfvd en bs pl rows n bo arr tx log builder msg fence first sender Live SenderRange)).
intros caller tail At;exists recipient.
split;[exact(YfvX en caller _ recipient Code At eq_refl Recipient)|].
pose proof(Yfvc input ctxt initial k en fin outcome lower _ caller
bs pl rows n bo arr tx log builder msg fence first sender recipient D Root Live Releases Saved Whole Low Sponge
Sender Recipient SenderRange RecipientRange Order Buffer Before After Log Cap At eq_refl)as Ready.
exact(conj(proj1 Ready)(Yfvd caller bs pl rows n bo arr tx log builder msg fence first recipient Ready RecipientRange)).
Qed.
End QbLz.
Module QbM0.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QagO QT QCZ QU QbLr Q7r QaD QQw QaN QQ Qa6 Qab Qe8 QdT Qah Q43 Qaf Qao QJ Qbu Qaa QN QdC Qaz Qbv Qam.
Open Scope N_scope.
Local Abbreviation move:= (Yi guestFn_move_ether).
Local Abbreviation commit:= (Yi guestFn_modify_state_commit).
Local Abbreviation getter:= (strlit "get_account").
Local Abbreviation recipient_args:= ([Var Local(strlit "recipient")]).
Local Example recipient_suffix_checked:prefix_target Ydcj[]move=Some receiver_balance_suffix/\
Ydcj receiver_balance_suffix=true/\YN receiver_balance_suffix getter recipient_args.
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Opaque evaluate.
Import QagP QbLp Qaiv Qaiu Qbo Qae Qad QcR Qfb QaU.
Import alignment.
Local Example move_writer_decls:FLOOKUP Yh(strlit "acct_copy")=Some([(strlit "a",One)],(Yi guestFn_acct_copy,One)) /\
FLOOKUP Yh(strlit "modify_state_commit")=Some([(strlit "addr",One);(strlit "a",One)],(commit,One)) /\
YeH(strlit "acct_copy")=true/\YeH(strlit "modify_state_commit")=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Import QjF Qac.
Local Opaque Yh.
Theorem Yfvf {F}(en t:state 64 F)(R:state 64 F->Prop)ret:mapped en ->R en ->
(forall u v,Yy v=Yy u ->memaddrs v=memaddrs u ->be v=be u ->R u ->R v) ->
(forall u,R u ->exists hp,Yo u hp/\aligned 3 hp/\w2n hp<=w2n Yz) ->
(forall u v hp top,mapped u ->mapped v ->R u ->table_heap_frame u v hp top ->(forall a,scratchStart<=w2n a ->memory v a=memory u a) ->FLOOKUP(globals v)(strlit "bal_accounts")=FLOOKUP(globals u)(strlit "bal_accounts") ->FLOOKUP(globals v)(strlit "bal_idx_accts")=FLOOKUP(globals u)(strlit "bal_idx_accts") ->R v) ->
(forall p args,YN p getter args ->YcF move en R p getter args) ->
(forall u v value,reached move en commit u ->R u ->evaluate(commit,u)=(Some(panSem.Return value),v) ->R v) ->evaluate(move,en)=(Some(panSem.Return ret),t) ->R t.
Proof.
intros M Init Same Heap Carry Read Commit Run.
destruct recipient_suffix_checked as(Check&Mark&Call).
destruct(YgK _ _ _ _ Check move en en t ret(reached_root _ _)Run)as(s&last&Path&Found&_&Suffix).
assert(Live:R s).
{ refine(Ydcs en s receiver_balance_suffix R M Init Same _ _ Found(orb_true_intro _ _(or_intror Mark))).
- intros p Store x outcome y Site _ StoreRun Flow.
pose proof(fun pre At=>YddM en pre R M Init Same Read At)as Before.
destruct(YddN en x y p outcome M(fun pre At=>Heap _(Before pre At))Store Site StoreRun Flow)as(pre&hp&Entry&Gl&High&Frame).
apply(Carry pre y hp _(path_mapped _ _ _ _ M Entry) (YQ _ _ _ _ StoreRun(path_mapped _ _ _ _ M Site)) (Before _ Entry)Frame High);rewrite Gl,FLOOKUP_UPDATE;reflexivity.
- intros p f args Kind Here;unfold transfer_writer in Kind;repeat rewrite orb_true_iff in Kind.
destruct Kind as[[A|A]|A];apply bool_decide_spec in A;subst f;[exact(Read p args Here)| |].
all:intros x b ls rt r y Site Rx Enter Body Flow;pose proof(path_mapped _ _ _ _ M Site)as Mx.
+destruct(YcD x y _ args b ls rt r(proj1 Mx)(proj1(proj2(proj2 move_writer_decls)))Enter Body Flow)as(v& ->).
pose proof Enter as(vs&_&L&_);pose proof(Yaj x _ _ _ _ _ _ _ _(proj1 Mx)(proj1 move_writer_decls)L)as ->.
set(u:=set_locals ls(dec_clock x))in*;assert(Ru:R u)by(exact(Same x u eq_refl eq_refl eq_refl Rx)).
destruct(Heap _ Ru)as(h&Ptr&Al&Max).
pose proof(Yfuw u y h v Mx Ptr Al Max Body)as Frame.
destruct(YdVq u y h v Mx Ptr Max Body)as(_&Span&Gl&Range).
assert(High:forall a,scratchStart<=w2n a ->memory y a=memory u a).
{ intros a A;apply Range;right;change(w2n Yz<=w2n a)in A;lia. }
apply(Carry u y h _ Mx(YQ _ _ _ _ Body Mx)Ru Frame High);rewrite Gl,FLOOKUP_UPDATE;reflexivity.
+destruct(YcD x y _ args b ls rt r(proj1 Mx)(proj2(proj2(proj2 move_writer_decls)))Enter Body Flow)as(v& ->).
pose proof Enter as(vs&_&L&_);pose proof(Yaj x _ _ _ _ _ _ _ _(proj1 Mx)(proj1(proj2 move_writer_decls))L)as ->.
exact(Commit _ y v(YbN _ _ _ _ _ _ _ _ _ Site Here Enter)(Same x(set_locals ls(dec_clock x))eq_refl eq_refl eq_refl Rx)Body). }
assert(End:R last).
{ refine(YfvA s last R ret _ Heap Carry(path_mapped _ _ _ _ M Found)Live _ _ Suffix).
- intros u v E;exact(Same u v(f_equal(@Yy F)E)(f_equal(@memaddrs 64 F)E)(f_equal(@be 64 F)E)).
- intros ls rt out v Enter Body;exact(Read _ _ Call s _ ls rt _ out Found Live Enter Body Logic.I).
- intros u out v At;exact(Commit u out v(Yn _ _ _ _ _ _ Found At)). }
destruct(YjU _ _ _ _ _ Path _ _ Suffix)as(done&Back&Frame);rewrite Run in Back;injection Back as<-.
exact(Same last t(f_equal(@Yy F)Frame)(f_equal(@memaddrs 64 F)Frame)(f_equal(@be 64 F)Frame)End).
Qed.
End QbM0.
Module Q95.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import QPQ QT QCZ QU Qan Qaj Q7r Q9O Qm5 QaD QQ QbS Qa6 Qfb Qab Qai QdT Q43 Qaf Qao QJ Qbu Qaa QN QdC QG Qaz Qbv Qam Q1Y.
Open Scope N_scope.
Local Abbreviation move:= (Yi guestFn_move_ether).
Local Abbreviation get:= (strlit "get_account").
Local Abbreviation account:= (Yi guestFn_get_account).
Local Example get_declaration:FLOOKUP Yh get=Some([(strlit "addr",One)],(account,One)) /\YeH get=true.
Proof. vm_compute;split;reflexivity. Qed.
Local Opaque evaluate Yh guestAst.
Import QbLy QbLz QbM0 Qvc QcR Qn5 QbK8 QbS Qcy Qah Qac.
Import Parameters.
Theorem Yfvg input ctxt initial k en fin value lower a
bs pl rows n bo arr tx log builder msg fence first sender recipient:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let start:=set_clock k initial in
let R:=fun s=>Ybv s bs pl rows n bo arr tx log builder msg fence first in
reached QG.entry_call start move en ->R en ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->evaluate(move,en)=(Some(panSem.Return value),fin) ->lower<=clock fin ->w2n YG<=w2n bs ->Ya en(strlit "sender")sender ->Ya en(strlit "recipient")recipient ->YcL bs sender ->YcL bs recipient ->Yak bs tx ->FLOOKUP(globals en)sk_key=Some(ValWord(YE bs)) ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w YbH)) ->scratchStart<=w2n a ->YST move en a ->R fin/\memory fin a=memory en a.
Proof.
intros D start R Root Live Releases Saved Whole Low Sponge Sender Recipient SenderRange RecipientRange
Order Buffer Before After Log Cap High Witness.
assert(Map:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst initial D)|exact(Qaj.YR guestAst(set_structs ctxt(sourceInitialState input))initial D)]).
pose proof(path_mapped _ _ _ _ Map Root)as M.
set(P:=fun x=>R x/\ memory x a=memory en a).
assert(Range:forall addr,YcL bs addr ->YoB tx addr).
{ pose proof(proj1 Live)as(h&old&fresh&warm&Ptr&Al&Max&BsTx&_).
intros addr[Older|Upper];[left;lia|right;exact Upper]. }
apply(Yfvf en fin P value M(conj Live eq_refl));[| | | | |exact Whole].
- intros x y Same Domain Byte(Tables&Word);split.
+exact(Yel x y bs pl rows n bo arr tx log builder msg fence first Same Domain Byte Tables).
+now rewrite(f_equal fst Same:memory y=memory x).
- intros x((Tables&_) &_);destruct Tables as(hp&old&fresh&warm&Ptr&Al&Max&_);exists hp;auto.
- intros x y hp top Mx My((Tables&Idx&Floor&Links) &Word)Frame Upper _ _;split.
+exact(Yse x y bs pl rows n bo arr tx log builder msg fence first hp top Tables Idx Floor Links Frame).
+now rewrite(Upper a High).
- intros site args Here x body ls rt r y At(Tables&Word)Enter Run Flow;split.
+exact(Yfvb input ctxt initial k en fin _ lower site args bs pl rows n bo arr tx log builder msg fence first
sender recipient D Root Releases Saved Whole Low Sponge Sender Recipient SenderRange RecipientRange Here x body ls rt r y At Tables Enter Run Flow).
+pose proof(YP _ _(proj1 M)_ _ At)as C.
destruct(YcD x y get args body ls rt r C(proj2 get_declaration)Enter Run Flow)as[v ->].
pose proof Enter as(vs&_&Lookup&_);pose proof(Yaj x _ _ _ _ _ _ _ _ C(proj1 get_declaration)Lookup)as ->.
assert(Optional:YfqL move en a).
{ intros u last rv Seen Read.
destruct(Yfve input ctxt initial k en fin _ lower u bs pl rows n bo arr tx log builder msg fence first sender recipient
D Root Live Releases Saved Whole Low Sponge Sender Recipient SenderRange RecipientRange Order Buffer Before After Log Cap Seen)as(key&Ready&Phase&Addr).
exact(Yf5Z move en u last key rv a bs pl rows n bo arr tx log builder msg fence first
M Seen Ready Phase Addr High Witness Read). }
exact(eq_trans(YfqM input ctxt initial k move en(set_locals ls(dec_clock x))y v a D Root Optional(YbN _ _ _ _ _ _ _ _ _ At Here Enter)High Run)Word).
- intros u last rv Seen(Ready&Word)Run.
destruct(Yfv7 en u last bs pl rows n bo arr tx log builder msg fence first sender recipient rv M Ready
Sender Recipient(Range _ SenderRange)(Range _ RecipientRange)Order Buffer Before After Log Cap Seen Run)as(New&Upper).
exact(conj New(eq_trans(Upper a High)Word)).
Qed.
End Q95.
Module QzQ.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QY QT QU QQ Qab QdG Q4w Qah Qaf Qao QJ QN.
Local Lemma Yfvh {F}(s:state 64 F)msg offset value:Ya s(strlit "msg")msg ->memaddrs s(msg+n2w offset)%w ->Yj s msg offset=panSem.Word value ->eval s(panLang.Load One(increment(strlit "msg")(n2w offset)))=Some(ValWord value).
Proof.
intros Msg Domain Cell.
cbn[eval];rewrite(Ybe _ _ _ _ Msg);cbn[ValWord mem_load mem_load_f is_wf_shape].
destruct(classical_dec _);[|contradiction].
unfold Yj in Cell;rewrite Cell;reflexivity.
Qed.
Local Example prologue_move_decl:exists amount,FLOOKUP Yh(strlit "move_ether")=Some([(strlit "sender",One);(strlit "recipient",One);(strlit "amount",amount)],
(Yi guestFn_move_ether,One)).
Proof. eexists;vm_compute;reflexivity. Qed.
Theorem Y8j {F}(en caller:state 64 F)site args body ls rt ev msg from dst:mapped en ->reached prologue en site caller ->YN site(strlit "move_ether")args ->FLOOKUP(globals en)(strlit "ev")=Some(ValWord ev) ->memaddrs en(ev+n2w 112)%w ->Yj en ev 112=panSem.Word msg ->memaddrs en(msg+n2w 16)%w ->Yj en msg 16=panSem.Word from ->memaddrs en(msg+n2w 32)%w ->Yj en msg 32=panSem.Word dst ->QJ.entry_call caller(strlit "move_ether")args body ls rt ->let entry:=set_locals ls(dec_clock caller)in
body=Yi guestFn_move_ether/\Yy entry=Yy en/\
Ya entry(strlit "sender")from/\Ya entry(strlit "recipient")dst.
Proof.
intros Map At Called Ev Domain Msg FromDomain Sender ToDomain Recipient Enter entry.
pose proof(path_mapped _ _ _ _ Map At)as Mc.
pose proof(YdcZ en caller site args(proj1 Map)At Called)as Same.
pose proof(Ydcc en caller site args(proj1 Map)At Called)as ->.
assert(Loc:Ya caller(strlit "msg")msg).
{ exact(Ydch en caller site _ msg(proj1 Map)At Called(YW1 _ _ _ Ev Domain Msg)). }
assert(Dom:memaddrs caller=memaddrs en)by(rewrite(proj2 Mc),(proj2 Map);reflexivity).
assert(Mem:memory caller=memory en)by exact(f_equal fst Same).
assert(A:eval caller(panLang.Load One(increment(strlit "msg")(n2w 16)))=Some(ValWord from)).
{ apply(Yfvh _ msg 16);[exact Loc|now rewrite Dom|unfold Yj;now rewrite Mem]. }
assert(B:eval caller(panLang.Load One(increment(strlit "msg")(n2w 32)))=Some(ValWord dst)).
{ apply(Yfvh _ msg 32);[exact Loc|now rewrite Dom|unfold Yj;now rewrite Mem]. }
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
End QzQ.
Module QAZ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qkp Qcy QT Qc7 Qcs Qax Qix QbL Qi3 Qbj QkV QcU QQ Qdu Qaw QfR QdG Qaf QJ QN Qmz QNw QG Qj1 Qad.
Open Scope N_scope.
Import Qaqc.
Import Qc8 Qav QaEp Qaj Quf Qcz Qai QZ9 Qaa.
Theorem Yfvi input ctxt initial k en s t value a lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let start:=set_clock k initial in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock t ->reached QG.entry_call start prologue en ->reached prologue en after_block_read s ->scratchStart<=w2n a ->Yd8(w2n a)(globals en) ->evaluate(after_block_read,s)=(Some(panSem.Return value),t) ->memory t a=memory s a.
Proof.
intros D start Releases Pairs Low Pro Read Above Order Run.
assert(Map:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst initial D)|exact(YR _ _ _ D)]).
pose proof(YP _ _(proj1 Map)_ _ Pro)as Code.
pose proof(Qav.Yae _ _ _ D)as Base.
pose proof(Yn _ _ _ _ _ _ Pro Read)as Visit.
destruct(Ye0h en s(w2n a)Code Order Read)as(fp&sp&Fp&Sp&Range).
destruct(Ye0i start s Map Base Visit)as(hp&Heap&_&Fit&_).
destruct nibble_global_sources as(Only&Observe&Callees).
assert(Small:64<=scratchStart)by(change(64<=2952790016);lia).
pose proof(Ybns YOW 64 Small eq_refl _ _ D)as Init.
destruct(Ybnr YOW 64 Small Only Observe Callees start Map Base Init
after_block_read s Visit)as(buf&Buf&End).
exact(Ye0g input ctxt initial k s t value buf a hp sp lower D Visit Above
Heap Fit Sp(proj2 Range)Releases Pairs Low Buf ltac:(lia)Run).
Qed.
End QAZ.
Module QbM1.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QaA Qbe QY QT QSL Qb09 QU Qax QdI QZ QQ Qdu Qbb Qfb Qab QdT Qac Qah Qaf Qao QacO QJ Qbu Qoy QaI QTW QN Qaq Qas Qaz Qbv QaQ Qae Qam QaW Qad.
Open Scope N_scope.
Local Abbreviation clear_storage:= (Yi guestFn_destroy_storage).
Local Abbreviation table_set:= (Yi guestFn_htab_set).
Local Abbreviation journal_del:= (Yi guestFn_jdel).
Local Abbreviation sk_make:= (Yi guestFn_sk_make).
Local Definition storage_mark_row:=Build_record_table 24 52 56 32.
Theorem Yfvj {F}(en s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first ret off:mapped en ->Yao s bs pl rows n bo arr tx log builder msg fence first ->reached clear_storage en table_set s ->evaluate(table_set,s)=(Some(panSem.Return ret),t) ->off+8<=72 ->Yj t tx off=Yj s tx off.
Proof.
intros Map Layout Visit Run Fit.
pose proof Layout as(h&past&fresh&warm&Ptr&Al&Hi0&Bs&Tx&Fence&Msg&First&Block&Ts&_&_&_&_&_&Bounds).
destruct(Y07 en s tx(proj1 Map)Visit Ts)as(tab&key&_&Field&T&K&V).
destruct(YyY s bs pl rows n bo arr tx log builder msg fence first
storage_mark_row tab Layout ltac:(unfold storage_mark_row;cbn[tx_rows List.In];tauto)Field)as(hp&row&Hp&Hi&Address&_&Ready&Apart).
unfold Yo in Ptr,Hp;rewrite Hp in Ptr;injection Ptr as<-.
assert(Own:YS bs pl rows n bo arr tx log builder fence first tx 72).
{ left;right;split;reflexivity. }
destruct(Bounds tx 72 Own)as(Low&Width&End).
subst tab;unfold Yj.
apply(Ykr s t hp row key(n2w 1)ret Ready Hp Hi(path_mapped _ _ _ _ Map Visit)T K V Run tx 72);try assumption.
- exact(proj1(Yfk _ _)Apart tx 72 Own).
- unfold YB;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
Qed.
Local Definition clear_callees:=Eval vm_compute in call_closure 5000[](Qdu.callees clear_storage).
Local Definition in_clear f:=existsb(fun k=>bool_decide(k=f))clear_callees.
Local Definition mark_call f:=bool_decide(f=strlit "htab_set").
Local Definition key_call f:=bool_decide(f=strlit "sk_make").
Local Definition clear_prefix_call f:=arithmetic_reader 10 f||mark_call f||key_call f.
Local Definition clear_prefix_leaf p:=arithmetic_read_only(arithmetic_reader 10)p.
Local Example clear_prefix_checked:forallb(YaG Y9I in_clear)(functions guestAst)=true/\
reached_prefix_check Y9I in_clear clear_prefix_leaf clear_prefix_call clear_storage=true.
Proof. vm_compute;split;reflexivity. Qed.
Local Example clear_prefix_decls:FLOOKUP Yh(strlit "htab_set")=Some(
[(strlit "t",One);(strlit "key",One);(strlit "value",One)],(table_set,One)) /\
FLOOKUP Yh(strlit "sk_make")=Some([(strlit "addr",One);(strlit "key",One)],(sk_make,One)) /\
YeH(strlit "htab_set")=true/\YeH(strlit "sk_make")=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Opaque evaluate Yh arithmetic_reader arithmetic_read_only.
Theorem Yfvk {F}(en s:state 64 F)bs pl rows n bo arr tx log builder msg fence first:mapped en ->Yao en bs pl rows n bo arr tx log builder msg fence first ->w2n(YE bs)+64<=w2n tx ->
(forall z,reached clear_storage en table_set z ->Yao z bs pl rows n bo arr tx log builder msg fence first) ->
(forall z,reached clear_storage en sk_make z ->FLOOKUP(globals z)sk_key=Some(ValWord(YE bs))) ->reached clear_storage en journal_del s ->Yj s tx 32=Yj en tx 32.
Proof.
intros Map Layout Buffer Tables Key Visit.
assert(TxFit:w2n tx+72<=dimword 64).
{ destruct Layout as(hp&xs&ys&zs&Ptr&Align&Hi&Bs&Tx&Fence&Msg&First&_).
pose proof(w2n_lt hp);lia. }
destruct(YedA en s(proj1 Map)Visit)as(site&caller&At&Mark&Entry).
set(P:=fun z:state 64 F=>Yj z tx 32=Yj en tx 32).
assert(Same:forall u v,Yy v=Yy u ->P u ->P v).
{ intros u v Data Old;unfold P,Yj in*;rewrite(f_equal fst Data:memory v=memory u);exact Old. }
destruct clear_prefix_checked as(Closed&Check).
assert(Before:P caller).
{ refine(reached_prefix_sound Y9I in_clear clear_prefix_leaf clear_prefix_call clear_storage en P
Same _ _ Closed clear_storage Check en site caller(proj1 Map)(reached_root _ _)eq_refl At Mark).
- intros p Good u out v Seen Live Run _;refine(Same u v _ Live).
exact(Ydq _(@YbV F 10)p Good u v out(YP _ _(proj1 Map)_ _ Seen)Run).
- intros p f args Allowed Here u body ls rt out v Seen Live Call Run Flow.
unfold clear_prefix_call in Allowed;repeat rewrite orb_true_iff in Allowed.
pose proof(YP _ _(proj1 Map)_ _ Seen)as Code.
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
exact(@YbV F 10 f Pure vs body ls rt Lookup z v out Code Run).
+unfold mark_call in Write;apply bool_decide_spec in Write;subst f.
destruct(YcD u v(strlit "htab_set")args body ls rt out
Code SetQuiet Call Run Flow)as(ret& ->).
pose proof(Yaj u _ _ _ _ _ _ _ _ Code SetDecl Lookup)as ->.
unfold P;rewrite(Yfvj en z v bs pl rows n bo arr tx
log builder msg fence first ret 32 Map(Tables z AtBody)AtBody Run ltac:(lia));exact Live.
+unfold key_call in Make;apply bool_decide_spec in Make;subst f.
destruct(YcD u v(strlit "sk_make")args body ls rt out
Code KeyQuiet Call Run Flow)as(ret& ->).
pose proof(Yaj u _ _ _ _ _ _ _ _ Code KeyDecl Lookup)as ->.
destruct(Yjw z v(YE bs)ret Code(Key z AtBody)ltac:(pose proof(w2n_lt tx);lia)Run)as(_&Words).
unfold P,Yj;rewrite Words.
*exact Live.
*right;rewrite Yq by lia;lia. }
change(Yj(Yl s)tx 32=Yj en tx 32);rewrite Entry;exact Before.
Qed.
End QbM1.
Module QbM2.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qew QJ Qac Qah Qbe Qaf QN QT.
Open Scope N_scope.
Local Definition set_body:=Yi guestFn_set_account.
Local Definition delete_storage_body:=Yi guestFn_destroy_storage.
Local Definition destroy_body:=Yi guestFn_destroy_account.
Local Definition commit_body:=Yi guestFn_modify_state_commit.
Local Definition account_writes f:bool:=bool_decide(f=strlit "set_account")||bool_decide(f=strlit "destroy_storage").
Local Definition commit_calls f:bool:=account_writes f||bool_decide(f=strlit "destroy_account")||arithmetic_reader 8 f.
Local Example commit_control_checked:checked_frame_control(fun _=>false)account_writes destroy_body=true/\
checked_frame_control(fun _=>false)commit_calls commit_body=true.
Proof. vm_compute;split;reflexivity. Qed.
Local Example commit_leaf_declarations:FLOOKUP Yh(strlit "set_account")=Some([(strlit "addr",One);(strlit "a",One)],(set_body,One)) /\
FLOOKUP Yh(strlit "destroy_storage")=Some([(strlit "addr",One)],(delete_storage_body,One)) /\
FLOOKUP Yh(strlit "destroy_account")=Some([(strlit "addr",One)],(destroy_body,One)).
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Opaque Yh evaluate.
Definition Yfvl {F} root(start:state 64 F)a:Prop:=forall body s t value,
(body=set_body \/body=delete_storage_body) ->reached root start body s ->evaluate(body,s)=(Some(panSem.Return value),t) ->memory t a=memory s a.
Theorem Yfvm {F} root(start s t:state 64 F)a ret:code start=Yh ->Yfvl root start a ->reached root start commit_body s ->evaluate(commit_body,s)=(Some(panSem.Return ret),t) ->memory t a=memory s a.
Proof.
intros Code Writes Visit Run.
set(P:=fun u:state 64 F=>memory u a=memory s a).
destruct commit_leaf_declarations as(SetDecl&StorageDecl&DestroyDecl).
assert(Leaf:Yxj root start P account_writes).
{ intros f vs body ls rt Allowed Lookup u v value At Eval Before.
unfold account_writes in Allowed;apply orb_true_iff in Allowed as[Name|Name];apply bool_decide_spec in Name;subst f;unfold lookup_code in Lookup;
[rewrite SetDecl in Lookup|rewrite StorageDecl in Lookup];destruct(_&&_)%bool in Lookup;[injection Lookup as<- _ _|discriminate Lookup|injection Lookup as<- _ _|discriminate Lookup];unfold P in*;change(memory v a=memory s a).
- rewrite(Writes _ _ _ _(or_introl eq_refl)At Eval);exact Before.
- rewrite(Writes _ _ _ _(or_intror eq_refl)At Eval);exact Before. }
assert(Commit:Yxj root start P commit_calls).
{ intros f vs body ls rt Allowed Lookup u v value At Eval Before.
unfold commit_calls in Allowed;repeat rewrite orb_true_iff in Allowed;destruct Allowed as[[LeafName|Destroy]|Pure].
- exact(Leaf _ _ _ _ _ LeafName Lookup _ _ _ At Eval Before).
- apply bool_decide_spec in Destroy;subst f;unfold lookup_code in Lookup;rewrite DestroyDecl in Lookup.
destruct(_&&_)%bool in Lookup;[injection Lookup as<- _ _|discriminate Lookup].
exact(YLL root start P Code(fun _=>false)account_writes Leaf
ltac:(intros p No;discriminate No)destroy_body(proj1 commit_control_checked)u v _ At Eval Logic.I Before).
- pose proof(YP _ _ Code _ _ At)as Cu.
pose proof(YbV 8 f Pure vs body ls rt Lookup u v _ Cu Eval)as Same.
unfold P in*;change(memory v a=memory s a).
pose proof(f_equal fst Same)as Mem;change(memory v=memory u)in Mem;rewrite Mem;exact Before. }
exact(YLL root start P Code(fun _=>false)commit_calls Commit
ltac:(intros p No;discriminate No)commit_body(proj2 commit_control_checked)s t _ Visit Run Logic.I eq_refl).
Qed.
Import SourceSemantics Parameters.
Import QG Qav QQ Qaj Qab Qbv QwY Qbt Qam Qaa.
Local Transparent Yh.
End QbM2.
Module QbM3.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Parameters.
Import Qbe QY QT QbKu QbLa QbM1 QU QdI QaD QQ Qbb Qab Qac Qah Qaf QJ Qew QaI Qaa QN Qaz Qbv Qam QbM2 Qad.
Open Scope N_scope.
Local Abbreviation commit:= (Yi guestFn_modify_state_commit).
Local Abbreviation clear_storage:= (Yi guestFn_destroy_storage).
Local Abbreviation set_account:= (Yi guestFn_set_account).
Local Abbreviation table_set:= (Yi guestFn_htab_set).
Local Abbreviation journal_del:= (Yi guestFn_jdel).
Local Abbreviation journal_set:= (Yi guestFn_jset).
Local Abbreviation Yus:= (Yi guestFn_sk_make).
Definition Yfvn {F}(s:state 64 F)log:Prop:=FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) /\
FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbH)).
Definition Yfvo {F}(s:state 64 F)(R:state 64 F->Prop)bs log:Prop:=R s/\(forall z,reached clear_storage s table_set z ->R z) /\
(forall z,reached clear_storage s Yus z ->FLOOKUP(globals z)sk_key=Some(ValWord(YE bs))) /\
(forall z,reached clear_storage s journal_del z ->R z/\Yfvn z log).
Local Definition is_mark f:=bool_decide(f=strlit "htab_set").
Local Definition is_key f:=bool_decide(f=strlit "sk_make").
Local Definition Yfvp f:=bool_decide(f=strlit "jdel").
Local Definition is_jset f:=bool_decide(f=strlit "jset").
Local Definition clear_callee f:=arithmetic_reader 10 f||is_mark f||is_key f||Yfvp f.
Local Example commit_high_control:checked_frame_control(fun _=>false)clear_callee clear_storage=true/\
checked_frame_control(fun _=>false)is_jset set_account=true.
Proof. vm_compute;split;reflexivity. Qed.
Local Example commit_high_decls:FLOOKUP Yh(strlit "htab_set")=Some(
[(strlit "t",One);(strlit "key",One);(strlit "value",One)],(table_set,One)) /\
FLOOKUP Yh(strlit "sk_make")=Some([(strlit "addr",One);(strlit "key",One)],(Yus,One)) /\
FLOOKUP Yh(strlit "jdel")=Some([(strlit "t",One);(strlit "key",One)],(journal_del,One)) /\
FLOOKUP Yh(strlit "jset")=Some(
[(strlit "t",One);(strlit "key",One);(strlit "value",One)],(journal_set,One)).
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Opaque evaluate Yh arithmetic_reader.
Theorem Yfvq {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first ret a:let R:=fun state=>Yao state bs pl rows n bo arr tx log builder msg fence first in
mapped s ->Yfvo s R bs log ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->w2n(YE bs)+64<=w2n tx ->scratchStart<=w2n a ->evaluate(clear_storage,s)=(Some(panSem.Return ret),t) ->memory t a=memory s a.
Proof.
intros R Map(Layout&Marks&Key&Deletes)Before After Buffer High Run.
pose proof Layout as(hp&xs&ys&zs&H&Al&Hi&Bs&Tx&Fence&Msg&First&_&Ts&_).
set(P:=fun u:state 64 F=>memory u a=memory s a).
destruct commit_high_decls as(SetDecl&KeyDecl&DeleteDecl&_).
assert(Callees:Yxj clear_storage s P clear_callee).
{ intros f vs body ls sh Allowed Lookup u v value Visit Eval Keep.
unfold clear_callee in Allowed;repeat rewrite orb_true_iff in Allowed.
destruct Allowed as[[[Pure|Mark]|Make]|Delete].
- pose proof(YP _ _(proj1 Map)_ _ Visit)as Code.
pose proof(@YbV F 10 f Pure vs body ls sh Lookup u v _ Code Eval)as Same.
change(memory v a=memory s a);rewrite(f_equal fst Same:memory v=memory u);exact Keep.
- unfold is_mark in Mark;apply bool_decide_spec in Mark;subst f.
unfold lookup_code in Lookup;rewrite SetDecl in Lookup.
lazymatch type of Lookup with context[if ?guard then _ else _]=>destruct guard in Lookup end;
[injection Lookup as<- _ _|discriminate Lookup].
change(memory v a=memory s a).
rewrite(YfuM s u v bs pl rows n bo arr tx log builder msg
fence first value a Map(Marks u Visit)Visit Eval High);exact Keep.
- unfold is_key in Make;apply bool_decide_spec in Make;subst f.
unfold lookup_code in Lookup;rewrite KeyDecl in Lookup.
lazymatch type of Lookup with context[if ?guard then _ else _]=>destruct guard in Lookup end;
[injection Lookup as<- _ _|discriminate Lookup].
pose proof(YP _ _(proj1 Map)_ _ Visit)as Code.
destruct(Yjw u v(YE bs)value Code(Key u Visit)ltac:(pose proof(w2n_lt hp);lia)Eval)as(_&Words).
change(memory v a=memory s a);rewrite Words;[exact Keep|right;change scratchStart with(w2n Yz)in High;lia].
- unfold Yfvp in Delete;apply bool_decide_spec in Delete;subst f.
unfold lookup_code in Lookup;rewrite DeleteDecl in Lookup.
lazymatch type of Lookup with context[if ?guard then _ else _]=>destruct guard in Lookup end;
[injection Lookup as<- _ _|discriminate Lookup].
destruct(Deletes u Visit)as(Tables&Log&Cap).
pose proof(Yfvk s u bs pl rows n bo arr tx log builder msg fence first
Map Layout Buffer Marks Key Visit)as Outer.
change(memory v a=memory s a).
rewrite(YfuN s u v bs pl rows n bo arr tx log builder msg
fence first value a Map Tables Ts Outer Before After Log Cap Visit Eval High);exact Keep. }
exact(YLL clear_storage s P(proj1 Map)(fun _=>false)clear_callee
Callees ltac:(intros p No;discriminate No)clear_storage(proj1 commit_high_control)s t _(reached_root _ _)Run Logic.I eq_refl).
Qed.
Definition Yfvr {F}(en:state 64 F)(R:state 64 F->Prop)bs log:Prop:=
(forall u,reached commit en journal_set u ->R u/\Yfvn u log) /\
(forall u,reached commit en clear_storage u ->Yfvo u R bs log).
Theorem Yfvs {F}(en t:state 64 F)bs pl rows n bo arr tx log builder msg fence first ret a:let R:=fun state=>Yao state bs pl rows n bo arr tx log builder msg fence first in
mapped en ->Yfvr en R bs log ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->w2n(YE bs)+64<=w2n tx ->scratchStart<=w2n a ->evaluate(commit,en)=(Some(panSem.Return ret),t) ->memory t a=memory en a.
Proof.
intros R Map(Journal&Clear)Before After Buffer High Run.
refine(Yfvm commit en en t a ret(proj1 Map)_(reached_root _ _)Run).
intros body u v value[->| ->]Visit Eval.
- set(P:=fun z:state 64 F=>memory z a=memory u a).
assert(Setter:Yxj set_account u P is_jset).
{ intros f vs p ls rt Allowed Lookup s z rv At Run' Keep.
unfold is_jset in Allowed;apply bool_decide_spec in Allowed;subst f.
unfold lookup_code in Lookup;rewrite(proj2(proj2(proj2 commit_high_decls)))in Lookup.
lazymatch type of Lookup with context[if ?guard then _ else _]=>destruct guard in Lookup end;
[injection Lookup as<- _ _|discriminate Lookup].
pose proof(Yn _ _ _ _ _ _ Visit At)as Within.
destruct(Journal s Within)as(Tables&Log&Cap).
change(memory z a=memory u a).
rewrite(YfsO en s z bs pl rows n bo arr tx log builder msg fence
first rv a Map Tables Before After Log Cap Within Run' High);exact Keep. }
exact(YLL set_account u P(YP _ _(proj1 Map)_ _ Visit)
(fun _=>false)is_jset Setter ltac:(intros p No;discriminate No)set_account(proj2 commit_high_control)u v _(reached_root _ _)Eval Logic.I eq_refl).
- exact(Yfvq u v bs pl rows n bo arr tx log builder msg fence
first value a(path_mapped _ _ _ _ Map Visit)(Clear u Visit)Before After Buffer High Eval).
Qed.
End QbM3.
Module Qer.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qcy QT Qc7 QU Qaj QbM3 QaD QQ QbS QbAU Qn5 Qab Qai Qj8 QdG QAZ Qaf Qao QJ QaI Qaz Qaa QN QG Qam QbK8.
Open Scope N_scope.
Local Abbreviation move_body:= (Yi guestFn_move_ether).
Local Abbreviation optional_body:= (Yi guestFn_get_account_optional).
Local Abbreviation commit:= (Yi guestFn_modify_state_commit).
Definition Yfvt {F}(en:state 64 F):Prop:=
(forall s t value,reached move_body en commit s ->evaluate(commit,s)=(Some(panSem.Return value),t) ->exists bs pl rows n bo arr tx log builder msg fence first,Yfvr s(fun z=>Yao z bs pl rows n bo arr tx log builder msg fence first)bs log/\
w2n bs+80<=w2n log/\w2n log+YJ<=w2n tx/\w2n(YE bs)+64<=w2n tx) /\
(forall s t value,reached move_body en optional_body s ->evaluate(optional_body,s)=(Some(panSem.Return value),t) ->exists key bs pl rows n bo arr tx log builder msg fence first,Yao s bs pl rows n bo arr tx log builder msg fence first/\
account_key_phase true s tx key/\Ya s(strlit "addr")key).
Definition Yfvu {F}(en:state 64 F):Prop:=forall move,reached prologue en move_body move ->Yfvt move.
Local Example prologue_move_decl:exists amount,FLOOKUP Yh(strlit "move_ether")=Some([(strlit "sender",One);(strlit "recipient",One);(strlit "amount",amount)],(move_body,One)).
Proof. eexists;vm_compute;reflexivity. Qed.
Theorem Yfvv input ctxt initial k en r fin a lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let start:=set_clock k initial in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start prologue en ->evaluate(prologue,en)=(r,fin) ->lower<=clock fin ->scratchStart<=w2n a ->Yd8(w2n a)(globals en) ->Yfvu en ->YfCj start en a.
Proof.
intros D start Earlier Saved Pro Whole Low Above Order Rows site s args body ls rt At Called Entry Global.
assert(Map:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst initial D)|exact(YR _ _ _ D)]).
pose proof(YP _ _(proj1 Map)_ _ Pro)as Code.
destruct prologue_move_decl as(amount&Decl).
pose proof Entry as(vs&Args&Look&Tick).
pose proof(Yaj s _ _ _ _ _ _ _ _(YP _ _ Code _ _ At)Decl Look)as ->.
set(move:=set_locals ls(dec_clock s))in*.
assert(Within:reached prologue en move_body move).
{ refine(reached_child _ _ _ _ _ _ At _).
destruct site;cbn[YN]in Called;try contradiction;destruct Called as[-> ->].
- exact(called_run _ _ _ _ _ _ _ Entry).
- exact(bound_run _ _ _ _ _ _ _ _ _ Entry). }
pose proof(path_mapped _ _ _ _ Map Global)as Mm.
destruct(Rows move Within)as(Commit&Optional).
assert(Witness:YST move_body move a).
{ intros u v value Visit Run.
pose proof(Yn _ _ _ _ _ _ Within Visit)as Actual.
pose proof(Ya6 _ _ _ _ _ _ _ _ Actual Whole Run)as Time.
exact(Yfvi input ctxt initial k en u v value a lower
D Earlier Saved ltac:(lia)Pro Actual Above Order Run). }
intros fn u v value[->| ->]Visit Run.
- refine(YfqM input ctxt initial k move_body move u v value a
D Global _ Visit Above Run).
intros entry last result ReadAt Eval.
destruct(Optional entry last result ReadAt Eval)as(key&bs&pl&rows&n&bo&arr&tx&log&builder&msg&fence&first&Tables&Phase&Addr).
exact(Yf5Z move_body move entry last key result a bs pl rows n bo arr tx
log builder msg fence first Mm ReadAt Tables Phase Addr Above Witness Eval).
- destruct(Commit u v value Visit Run)as(bs&pl&rows&n&bo&arr&tx&log&builder&msg&fence&first&Layout&Before&After&Buffer).
exact(Yfvs u v bs pl rows n bo arr tx log builder msg fence
first value a(path_mapped _ _ _ _ Mm Visit)Layout Before After Buffer Above Run).
Qed.
End Qer.
Module Q9P.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QY QT QU Qax Qak Qde Qbj Qdu Qaw Qj8 QdG Qaf Qao QJ QbE QN.
Open Scope N_scope.
Local Definition move_site(p:prog 64):bool:=match p with panLang.Call _ f _|DecCall _ _ f _ _=>bool_decide(f=strlit "move_ether")|_=>false end.
Local Definition dispatch_callees:=Eval vm_compute in call_closure 5000[](Qdu.callees Ykq).
Local Definition dispatch_name f:=existsb(fun k=>bool_decide(k=f))dispatch_callees.
Local Example no_move_away_from_transfer_branch:forallb(YaG move_site dispatch_name)(functions guestAst)=true/\
excludes_site move_site dispatch_name Ykq=true.
Proof. vm_compute;split;reflexivity. Qed.
Local Example prologue_shape:prologue=Seq panLang.Skip(Dec(strlit "msg")One(Ya9(strlit "ev")112)(Seq YuR Ykq)).
Proof. reflexivity. Qed.
Local Definition transfer_guard:exp 64:=Cmp asm.NotEqual(panLang.Load One(QU.increment(strlit "msg")(n2w 136)))(Const(n2w 0)).
Local Definition guarded_transfer:=match YuR with If _ p _=>p|_=>panLang.Skip end.
Local Example prologue_prefix_shape:YuR=If transfer_guard guarded_transfer panLang.Skip.
Proof. reflexivity. Qed.
Local Opaque evaluate Yh.
Local Lemma zero_transfer_guard {F}(en:state 64 F)msg:memaddrs en(msg+n2w 136)%w ->Yj en msg 136=Word(n2w 0) ->eval(YC2 en msg)transfer_guard=Some(ValWord(n2w 0)).
Proof.
intros Domain Zero;set(s:=YC2 en msg).
pose proof(Ybe s(strlit "msg")msg(n2w 136)eq_refl)as Addr.
pose proof(YLf s _ _ _ Addr Domain Zero)as Read.
unfold transfer_guard;change(match eval s(panLang.Load One(QU.increment(strlit "msg")(n2w 136)))with Some(Val(Word w))=>Some(ValWord(if asm.word_cmp asm.NotEqual w(n2w 0)then n2w 1 else n2w 0))
|_=>None end=Some(ValWord(n2w 0):v 64)).
rewrite Read;reflexivity.
Qed.
Theorem Yfvw {F}(en caller:state 64 F)site args ev msg:code en=Yh ->FLOOKUP(globals en)(strlit "ev")=Some(ValWord ev) ->memaddrs en(ev+n2w 112)%w ->Yj en ev 112=Word msg ->memaddrs en(msg+n2w 136)%w ->Yj en msg 136=Word(n2w 0) ->reached prologue en site caller ->YN site(strlit "move_ether")args ->False.
Proof.
intros Code Ev Domain Message DomainFlag Zero Visit Call.
assert(Move:move_site site=true).
{ destruct site;cbn[YN]in Call;try contradiction;destruct Call as[-> ->];reflexivity. }
destruct no_move_away_from_transfer_branch as(Closed&Dispatch).
rewrite prologue_shape in Visit.
destruct(Ya2 _ _ _ _ Visit)as[(<- & <-)|(body&mid&Step&Rest)];[discriminate Move|].
destruct(seq_child_cases _ _ _ _ _ Step)as[(-> & ->)|(-> &First)].
{ pose proof(YaU move_site dispatch_name Closed panLang.Skip en site caller Code eq_refl Rest)as No.
congruence. }
rewrite evaluate_eqn in First;injection First as<-.
destruct(Ya2 _ _ _ _ Rest)as[(<- & <-)|(body&entry&Step' &Rest')];[discriminate Move|].
pose proof(YW1 en ev msg Ev Domain Message)as LoadValue.
inversion Step';subst.
match goal with Eq:eval en(Ya9 _ _)=Some _|-_=>rewrite LoadValue in Eq;injection Eq as<- end.
set(s:=YC2 en msg)in*.
destruct(Ya2 _ _ _ _ Rest')as[(<- & <-)|(body&at_body&Edge&Within)];[discriminate Move|].
destruct(seq_child_cases _ _ _ _ _ Edge)as[(-> & ->)|(-> &Before)].
- rewrite prologue_prefix_shape in Within.
destruct(Ya2 _ _ _ _ Within)as[(<- & <-)|(body&selected&Branch&After)];[discriminate Move|].
inversion Branch;subst.
pose proof(zero_transfer_guard en msg DomainFlag Zero)as Off.
change(eval s transfer_guard=Some(ValWord(n2w 0)))in Off.
match goal with Tested:eval _ _=Some(ValWord ?w)|-_=>is_var w;change(eval s transfer_guard=Some(ValWord w))in Tested;rewrite Off in Tested;injection Tested as<-
end.
change(reached panLang.Skip s site caller)in After.
pose proof(YaU move_site dispatch_name Closed panLang.Skip s site caller Code eq_refl After)as No.
congruence.
- pose proof(eq_trans(evaluate_code_invariant _ _ _ _ Before)Code)as Dcode.
pose proof(YaU move_site dispatch_name Closed Ykq at_body site caller Dcode Dispatch Within)as No.
congruence.
Qed.
End Q9P.
Module QbM4.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QjG QaqV QjW QjA Qdj Qn3 QKd QqG QBc Qga QCM QrE QJx Qt4 QXw QNZ QtK QNJ QbY Qap Qd5 QY QbX Qcc Qag QQ Qaj Qav Qam Qab Qaa QG QJ Qaf Qao QN QT.
Open Scope N_scope.
Local Example Yfvx:FLOOKUP Yh(strlit "set_delegation")=Some([],(Yct,One)).
Proof. vm_compute;reflexivity. Qed.
Import QaEw Qi0 QaMq Qc7 QaF6 QVN Qau Qbt QaU.
End QbM4.
Module Q2D.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QY QT Qd5 Qap Qak QnA Qai QdG QpW Qer Qaf QJ Qac Qb4 Qq5 QN QG QjG QXI QjM Q9P.
Open Scope N_scope.
Import QbM4 QX5 Q6f Qct Qn3 Qdj QbY QjA QjW Qi0 QdF QZp Qga QQ Qaj Qab Qao Qw7.
Import QkT Qj4 QoB Qj8 Qc7.
Definition Yfvy {F}(en:state 64 F):=forall a,scratchStart<=w2n a ->Yd8(w2n a)(globals en) ->YwM en a.
End Q2D.
Module QmZ.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import QPQ QT QCZ QU Qan Qaj Q7r Q9O Qm5 QaD QQ QbS Qa6 Qfb Qab Qai QdT Q43 Qaf Qao QJ Qbu Qaa QN QdC QG Qaz Qbv Qam Q1Y.
Open Scope N_scope.
Local Abbreviation move:= (Yi guestFn_move_ether).
Local Abbreviation get:= (strlit "get_account").
Local Abbreviation account:= (Yi guestFn_get_account).
Import Qn5 Q95 QY Qap Qbl QaF QdG QzQ Qj8 Qde QcR Qc7 QAZ Qcy Qah.
Import Parameters.
Local Opaque evaluate Yh guestAst.
Import extra.
Import Qac QQd Q4w Qbg.
Local Lemma loaded_transfer_domains {F}(en caller:state 64 F)site args body ls rt ev msg:mapped en ->YF en ev ->YH ev ->Yj en ev 112=panSem.Word msg ->reached prologue en site caller ->YN site(strlit "move_ether")args ->QJ.entry_call caller(strlit "move_ether")args body ls rt ->memaddrs en(msg+n2w 16)%w/\memaddrs en(msg+n2w 32)%w.
Proof.
intros M E Fr Cell At Here(vs&Args&_).
pose proof(Ydch en caller site args msg(proj1 M)At Here(YW1 en ev msg E(Ycg en ev 112 M Fr ltac:(lia)eq_refl)Cell))as Msg.
rewrite(Ydcc en caller site args(proj1 M)At Here)in Args.
change(extra.OPT_MMAP(eval caller)[panLang.Load One(increment(strlit "msg")(n2w 16));panLang.Load One(increment(strlit "msg")(n2w 32));Var Local(strlit "v")]=Some vs)in Args.
cbn[extra.OPT_MMAP]in Args.
destruct(eval caller(panLang.Load One(increment(strlit "msg")(n2w 16))))as[from|]eqn:A;[|discriminate].
destruct(eval caller(panLang.Load One(increment(strlit "msg")(n2w 32))))as[to|]eqn:B;[|discriminate].
rewrite(proj2 M),<-(proj2(path_mapped _ _ _ _ M At));split;
[exact(Ydqt caller _ _ from(Ybe _ _ _ _ Msg)A)
|exact(Ydqt caller _ _ to(Ybe _ _ _ _ Msg)B)].
Qed.
Import Qer Q2D QZs Qct Qq5 QdF Qw7 QjM.
End QmZ.
Module QbM5.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QbKj QEy Qts Qa7 Qbi QaT QG Qaf QJ QQ QT QN Qao Qaz Qav Qaj QaI Qad QdC Qa6 QgK Qb09 QbLh Qcl QHS Qab Qaa.
Open Scope N_scope.
Local Opaque evaluate.
Import QEy Qts Qb7 QxR Qa7 Qbi QeL QaT Qc9 Qag QG Qaf QJ QQ QT QN Qaz Qbv QeH Qav Qaj QaI Qad QdG QmZ QdC Qm5 QgK Qa6 QcE QbLY QbIT QSL QaxA QbIN Qam QtK QbIC QbIO QaR QaD QaW QaQ QaxB QaH QY QiA QaA Qbs.
Definition Yfvz {F}(en:state 64 F):=exists bs pl rows n bo arr tx log builder msg fence first,Ybv en bs pl rows n bo arr tx log builder msg fence first/\
FLOOKUP(globals en)(strlit "journal")=Some(ValWord log).
End QbM5.
Module QbM6.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QbIO QbIN QbID QbI5 QbI6 QtK QbIC QcR Qm8 SiteEm SiteTracker Qci QJ Qao Qaf QG QQ QT QN Qab QmI Qd0.
Open Scope N_scope.
Local Opaque evaluate.
Import QbIP QbIS QaxA QaxB Qcl Qax Qam QiA Qaa.
Import QbLY QbM5 QbIU Qak QbI2 Qnq Qd0 QmI QaI QaA QaR QEy.
Definition Yfw0(p:prog 64):=match p with|panLang.Call _ f xs|DecCall _ _ f xs _=>match xs with|panLang.Load One(Op asm.Add[Var Global g;Const off])::_=>bool_decide(f=strlit "htab_set") &&bool_decide(g=strlit "ts") &&(w2n off=?24)
|_=>false end|_=>false end.
Example destruction_mark_scope:forallb(fun p=>negb(Yfw0 p))(subs Yct)=true/\
forallb(fun g=>bool_decide(g=strlit "destroy_storage") ||forallb(fun p=>negb(Yfw0 p))(subs(bodyof g)))YPb=true.
Proof. vm_compute;split;reflexivity. Qed.
End QbM6.
Module QbM7.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QbKj Qts Qb7 Qa7 Qbi QeL QaT Qc9 Qag QG Qaf QJ QQ QT QN Qaa Qao Qaz Qbv Qc4 Qdx QbBm QbBn QaD QeH Qav Qaj QaI Qad.
Open Scope N_scope.
Local Opaque evaluate.
Import QtK QEy.
Example delegation_requires_initialized_tables:Yfc Yd4 ProofBatch0087.Qts.Y1D
ProofBatch0087.Qts.Yfjn Yct=false.
Proof. vm_compute;reflexivity. Qed.
Theorem Yfw1 input ctxt s0 k en p u bs tx:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yct en ->reached Yct en p u ->FLOOKUP(globals u)(strlit "bs")=Some(ValWord bs) ->FLOOKUP(globals u)(strlit "ts")=Some(ValWord tx) ->w2n bs+80<=w2n tx ->FLOOKUP(globals u)sk_key=Some(ValWord(YE bs)) /\w2n(YE bs)+64<=w2n tx.
Proof.
intros D start Root Local Bs Ts Pos;assert(C:code start=Yh)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct ProofBatch0087.Qts.journal_entry_checks as(_&_&_&Closed&Good).
destruct(Yfo _ _ _ Closed _ _ _ _ C Good delegation_requires_initialized_tables Root)as(q&st&Q&At&Path).
pose proof(Yc4 Yd4 _ _ _ _ C At Q)as In;rewrite unique_initialized_tail in In;destruct In as[<-|[]].
pose proof(Yn _ _ _ _ _ _ Path Local)as Full.
destruct(YCy input ctxt s0 k st p u bs tx D At Full Bs Ts Pos)as(log&Lo&Hi&_).
destruct(initialized_block_key_address input ctxt s0 k st D At)as(base&BG&Key).
pose proof(YP _ _ C _ _ At)as Cs.
destruct initialized_tail_checked as(_&_&_&_&Stable&Keeps&_).
rewrite(proj2(Yal _ _(proj1 block_pointer_after_init)_ _ _ _ Cs(proj2 block_pointer_after_init)Full)),BG in Bs;injection Bs as<-.
rewrite(proj2(Yal _ _ Keeps _ _ _ _ Cs Stable Full));split;[exact Key|lia].
Qed.
End QbM7.
Module QbM8.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaN QtI Qd0 Qeq Qbc Qab Q0O Qah Qbe QJ Qaf QN QT SiteTracker Qci Qor QMS QdI Qam Qeb QsL Qaa QQ Qbb Qae QaC Qaw QbQ.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst arithmetic_reader arithmetic_read_only.
Import Qnq QbKi Qas QoX QbI2 Qao Q5O QaR Ql7 Qae QmI QaI QaW Qbq QAe QbT Qoy QZ Qaq Qak QY QaH Qab QaQ QU Qad Qb1 Qbo Qa9 QWY Qar QbF.
Local Abbreviation getcode:=(Yi guestFn_get_code).
Theorem Yfw2 {F}(s u:state 64 F)q args buf bs tx msg fence first owns bytes b ls rt:mapped s ->Y7 s bs tx msg fence first owns ->owns buf bytes ->52<=bytes ->FLOOKUP(globals s)(strlit "sk_buf")=Some(ValWord buf) ->w2n buf+52<=w2n tx ->lreach getcode s q u ->YN q(strlit "htab_set")args ->QJ.entry_call u(strlit "htab_set")args b ls rt ->exists hp r,YLr(set_locals ls(dec_clock u))hp r.
Proof.
intros M Tables O Len Sk Gap At Here Enter.
destruct(Yfrn s u q args buf M Sk ltac:(pose proof(w2n_lt tx);lia)At Here)as(-> &K&G&D&B&Write).
destruct Here as(_& <-).
destruct Tables as(hp&os&fs&ws&H&Al&Cap&_&Room&_&_&_&_&Ts&_&Tx&_&Rows&_).
set(spec:=Build_record_table 40 52 56 8).
assert(I:List.In spec tx_rows)by(cbn;tauto).
destruct(Ybn s tx _ _ spec Tx I)as(pre&target&post&Where& (Slot&_)).
assert(T:List.In target((os++fs)++ws))by(apply List.in_or_app;left;apply List.in_or_app;right;rewrite Where;apply List.in_or_app;right;now left).
destruct(proj1 Rows target T)as((Base&Width&Wide&Live) &Away).
assert(SlotU:Yan u tx 40(Yx target)).
{ destruct Slot as(Dom&Cell);split;[now rewrite D|]. unfold Yj;rewrite Write;[exact Cell|right;rewrite Yq by(pose proof(w2n_lt fence);lia);lia]. }
pose proof(path_mapped _ _ _ _ M(Yac _ _ _ _ At))as Mu.
destruct(Ydl u _ _ b ls rt _ _ _ 0%nat(strlit "t")(YcPb(strlit "ts")40)
(proj1 Mu)Enter YfjF eq_refl eq_refl)as(tab&_&Rd&Tab).
rewrite(YcPc u(strlit "ts")tx 40 _ ltac:(rewrite G;exact Ts)SlotU)in Rd;injection Rd as<-.
exists hp,target;split;[exact Mu|split;[exact Tab|split;[change(Yo u hp);unfold Yo;now rewrite G|split;[exact Cap|]]]].
split;[exact Base|split;[exact Width|split;[exact Wide|]]].
apply(YlA s _ hp hp _ _ _(table_lanes target)_ Live(N.le_refl _)Width eq_refl);[exact D|exact B|].
intros c n a Seg Cell;apply Write;specialize(Away buf bytes c n O Seg);unfold YB in Cell;unfold YV in Away;lia.
Qed.
End QbM8.
Module QbM9.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QbKj Qts Qb7 Qa7 Qbi QeL QaT Qc9 Qag QG Qaf QJ QQ QT QN Qaa Qao Qaz Qbv Qc4 Qdx QbBm QbBn QaD QeH Qav Qaj QaI Qad.
Open Scope N_scope.
Local Opaque evaluate.
Import QtK QEy.
Import QbM7 QbKn QbM8 Qab QmI Qak QaR QbIC SiteTracker.
Definition Yfw3 {F}(en:state 64 F):=forall u,reached Yct en(Yi guestFn_get_code)u ->exists bs tx msg fence first owns bytes,Y7 u bs tx msg fence first owns/\
owns(YE bs)bytes/\52<=bytes.
Theorem Yfw4 input ctxt s0 k en site s key value b ls rt:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yct en ->Yfw3 en ->reached Yct en site s ->YN site(strlit "htab_set")[Ya9(strlit "ts")40;key;value] ->QJ.entry_call s(strlit "htab_set")[Ya9(strlit "ts")40;key;value]b ls rt ->exists hp row,YLr(set_locals ls(dec_clock s))hp row.
Proof.
intros D start Root Rows At Here Enter.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR _ _ _ D)).
pose proof(path_mapped _ _ _ _ M Root)as Me.
assert(Mark:Yfrv site=true)by(destruct site;cbn[YN]in Here;try contradiction;destruct Here as[-> ->];reflexivity).
destruct(Yfrw Yfrv en s site(proj1 delegated_code_check)(proj2 delegated_code_check)(proj1 Me)At Mark)as(u&Prior&Path).
destruct(Rows u Prior)as(bs&tx&msg&fence&first&owns&len&Tables&O&Fit).
pose proof Tables as(hp&os&fs&ws&_&_&_&Pos&_&_&_&_&Bs&Ts&_).
destruct(Yfw1 input ctxt s0 k en _ u bs tx D Root Prior Bs Ts Pos)as(Sk&End).
exact(Yfw2 u s site _(YE bs)bs tx msg fence first owns len b ls rt(path_mapped _ _ _ _ Me Prior)Tables O Fit Sk ltac:(lia)Path Here Enter).
Qed.
End QbM9.
Module QbMA.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QbLT QbJ7 QbLR QbIb QbIa QbLX QbIX QbIA QbM6 Qak QbM5 QbLY QEy QbIQ QbIU QbIT QbIP QbI5 QbI6 QtK QbIC QJ Qao Qaf QG QaR QaD QQ QT QN Qaa Qab.
Open Scope N_scope.
Local Opaque evaluate.
Import QbM9.
Definition Yfw5 {F}(en:state 64 F)(needs_row:exp 64->Prop):=forall site s x key value b ls rt,reached Yct en site s ->YN site(strlit "htab_set")[x;key;value] ->YfkX site=false ->YfjR site=false ->Yfjb site=false ->QJ.entry_call s(strlit "htab_set")[x;key;value]b ls rt ->Yfku site=false ->x<>Ya9(strlit "ts")24 ->x<>Ya9(strlit "ev")168 ->needs_row x ->Yfkp s(set_locals ls(dec_clock s))x.
Definition Yfw6 {F}(en:state 64 F):=
(forall u,reached Yct en(YKY false)u ->exists bs tx msg fence first owns log,Y7 u bs tx msg fence first owns/\
owns log YJ/\FLOOKUP(globals u)(strlit "journal")=Some(ValWord log)) /\
(forall writer,reached Yct en(Yi guestFn_destroy_storage)writer ->Yfvz writer) /\
Yfn1 en/\Yftc en/\
(Yfw5 en(fun _=>True) \/Yfw3 en/\Yfw5 en(fun x=>x<>Ya9(strlit "ts")40)).
Import SourceSemantics Parameters.
Import QjC Qav Qaj Qvu Qya Qau.
End QbMA.
Module QbMB.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QbLT QbJ7 QbLR QbIb QbIa QbLX QbIX QbIA QbM6 Qak QbM5 QbLY QEy QbIQ QbIU QbIT QbIP QbI5 QbI6 QtK QbIC QJ Qao Qaf QG QaR QaD QQ QT QN Qaa Qab.
Open Scope N_scope.
Local Opaque evaluate.
Import QbM9.
Import QbKg QbMA QbIR Qvd Qae Qao SiteTracker Qci Qnq Qd0.
Definition Yfw7 {F}(en:state 64 F):=forall g u,In g Yfre ->reached Yct en(bodyof g)u ->exists bs tx msg fence first owns,Y7 u bs tx msg fence first owns.
Theorem Yfw8 {F}(en:state 64 F):code en=Yh ->Yfw7 en ->Yfw5 en(fun x=>x<>Ya9(strlit "ts")40).
Proof.
intros C Rows site s x key val b ls rt V Here Fw S R Enter Pair NotStorage NotWarm NotCode.
destruct(Yfkh en s site _ C V Here Fw S R)as(y&k&v& [= <- <- <-] &Cases).
assert(Handles:x=Ya9(strlit "bs")72 \/x=Ya9(strlit "ts")8).
{ destruct Cases as[->|[->|[A|[A|[A|[A|A]]]]]];try tauto;destruct site;try contradiction;destruct Here as[-> ->];discriminate Pair. }
assert(Mark:account_mark site=true)by(destruct Handles as[->| ->];destruct site;try contradiction;destruct Here as[-> ->];reflexivity).
destruct(Yfrh en s site C V Mark)as(g&Member&At).
destruct(Rows g s Member At)as(bs&tx&msg&fence&first&owns&Tables).
pose proof Tables as(hp&os&fs&ws&H&A&Cap&_).
assert(T:Y7(set_locals ls(dec_clock s))bs tx msg fence first owns).
{ apply(YFN s(set_locals ls(dec_clock s))bs tx msg fence first hp hp owns Tables H H A ltac:(lia));reflexivity. }
destruct Handles as[->| ->];exists bs,tx,msg,fence,first,owns;split;[exact T|discriminate|exact T|discriminate].
Qed.
End QbMB.
Module QbMC.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qbi QbI5 QbI8 QbKg QbKd QtK Q2B QaT Qax Qaf QJ QN QT Qci SiteTracker.
Import QbKh QbJ7 QbJ4.
Definition warm_body_mark(p:prog 64):=match p with Seq a _=>Yfn2 a|_=>false end.
Example warm_gate_checks:forallb(cut_entry Yfri warm_body_mark Yfrk)(functions guestAst)=true/\
Yfc Yfri warm_body_mark Yfrk Yct=true/\
Yfc Yfri warm_body_mark Yfrk(Yi guestFn_warm_address)=false.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem Yfw9 {F}(en e:state 64 F):code en=Yh ->reached Yct en(Yi guestFn_warm_address)e ->exists gate,lreach Yct en Yjz gate/\reached Yjz gate(Yi guestFn_warm_address)e.
Proof.
intros C At;destruct warm_gate_checks as(Closed&Init&Bad).
destruct(Yfo _ _ _ Closed _ _ _ _ C Init Bad At)as(q&gate&On&Pre&Post).
destruct reader_gate_checks as(_&_&_&_&Lex&Unique).
pose proof(YfjT Yfri en gate q Lex C Pre On)as Path.
assert(InQ:In q(filter Yfri(subs Yct)))by(apply filter_In;split;[exact(lreach_sub _ _ _ _ Path)|exact On]).
rewrite Unique in InQ;destruct InQ as[<-|[]];exists gate;auto.
Qed.
End QbMC.
Module QbMD.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import QbKh QbLV QbLS QbKf QM3 QbMB QbM9 QbI8 QtK QbKg QbKd QbLU QaA QgJ Qar QaR QG Qaf QJ SiteTracker Qci QT QN QU Qd0 Qaz Qao.
Open Scope N_scope.
Import QcR Qad QaK QY QbMC QbJ7 Qky Qb9 QbIT Qax9 QaA Qas Ql7 QbF Qa9 QaH Qbq Qjn Qaq Qae QbA QCc QGM QeJ QaI QaF QaQ Qao Qaa QQ Qdc.
Lemma YfwA {F}(e:state 64 F)bs tx msg fence first owns child:Y7 e bs tx msg fence first owns ->Ydf e child msg ->exists hp row,Yo e hp/\w2n hp<=w2n Yz/\YF e child/\Yj e child 168=Word(Yx row) /\
Ybd e hp row/\Yaw owns row.
Proof.
intros Cat(tab&Ev&Slot&Cell).
pose proof Cat as(h&os&fs&ws&_&_&_&_&_&_&_&_&_&_&_&_&Warm&_).
destruct(Ybn _ _ _ _ _ Warm ltac:(left;reflexivity))as(pre&item&post&Eq& ((Dom&Field) &_)).
change(Yj e msg 152=Word(Yx item))in Field;rewrite Cell in Field;injection Field as Id.
assert(Member:YeLu e bs tx msg tab).
{ exists msg,message_access_rows,(Build_record_table 152 20 24 4);split;[right;right;auto|split;[now left|exact(conj Dom Cell)]]. }
destruct(Yfkm e bs tx msg fence first owns tab Cat Member)as(hp&row&H&Max& <- &Ready&Apart).
exists hp,row;auto 8.
Qed.
End QbMD.
Module QRh.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import SourceSemantics Parameters.
Import QCc QIw Qdc Qas QbA Qa3 Qaq Qjn QU QaB Qad Qae QGM QY QQ QJ QQW Qcp QbQ QaU Qnm Q0h Qax QN QT.
Import extra.
Import panLang.
Import panSem panProps.
Import lemmas.
Import QN QT Qae Qad QQ Qah Qac QJ QQW Q2A Qoy Qcp Qas Qaq Qnq QaB Qhv QY QU QZ Qlx QiN QjS QeQ QcK Qbd.
Import alignment.
Import QbQ Qaz Qbs QaV Qgs Qai QfD QZ Qha Qg3.
Import words.
Import QN QT QJ Qaf QaN Qeu Qag QcG Qe6 Qfk Qc1 Qdq QbN Qbr QdJ QU QaS Qdx Qc4 ProtectedGlobal Qbv Qck Qax.
Import Parameters.
Import Qa7 Qbi Qf3 QbC QbE QfC Qay Qam QaZ Qah Qak QQ Qaa Qbz QaT Qda Qfy Qf2 Qdg QeG Qbw QaX QG Qa4 Qae Qad Qao QbL.
Import SourceSemantics.
Import Qaj QcU QeB Qbd QbQ Qd4 QaQ QaH Qdn QG Qc6 QdQ QeK QcC Qem Qav QY QU Qaw Qak Qdl Qc9 QcE QfB QaT Qbi QeL QbC Qft Qf8 QdS Qgb Qbj Qab Qam QcV Qah Qhb Qgm Qg6 Qge Qhj QfY Qhl Qg0 Qhn Qhg Qg4 Qho Qhf QgD QgL QeV QfW QgW Qan Qhu Qhw QaM Qhk Qhq Qcn QhE QhA QhB Qgi QaB QhG Qhx QcO Qg9 QdK Qay QhJ Qht Qg7 QgX QgY Qbp Qcf Qd9 Qbz Qfj Qau Qag QhM QbW QeC Qhp Qgz QbT QhY Qb2 QhR Qd7 Qhh QhV Qhc QhX QhZ QhP QeR Qfx Qcq QhL Qdw Qdp Qex Qac Qaz QfA Qff Qas Qb7 QeS Qev Qf0 QaD QbA QaW Qdc Qdy Qa3 QGa Qcm Qbq QCB QbF Qb1 Qfh Qby Qo0 Qcp QCD Qa9 QaA QaI Qae QZ QaAl Qacq QjS QZW QAJ Qbh Qaq QhF Qap Qb9f Qb9 Qb5 QdE Qk3 QbJ5 QIw QiK.
Import asm.
Import QiF QFp Qmd Qi3 Qax QfE Qcn QaS QIj Qbr QbX.
Import list.
Import alist.
Import Base.
Import QT QN QU QbU Qa2 Qbt Qbk QdL Qi7 QaP QoW Qap.
Import QZ QY QaF Qjx Qeh QaK QaJ FrameIterationWork QJ Qac QkP QaA.
Import Qc0 Qbo QQ Qag ProtectedGlobal Qae Qad Qaa Qdv Qlv Qe5 QbD.
Import Qf5 Qat QaE Qak QeU QjV QaU Qkz QkM QdH Qhy QeF Qe0 Qam Qbu Qao Qbg Qa6 Qab QhI Qe3 Qaf.
Import Qei Qki Qbn Qah Qka QkX QdZ QiX Qbe Qmo Qq3 PlacedSites.
Import Quq QrG QsH Qgk Qqe Qc7 Qa5 QcY Qbl Qum RunInvCont QsE.
Import Qfb Qot SiteEm Qs2 Qs7 Qtd Qux Qh7 Qhv.
Import Qsr Qtw Qm8 Qr0 Qtj QsF Qix Qkp QkV Qmz Qdu Qtk.
Import QoZ HandlerFam3 Qs3 CoreSites2 QsB Qtg Qnr QqR QoI QlP CoreSites3.
Import QqX QhK Qbb QhN Qtr Qau Qaw QbI QsN QcA Qbw SiteTracker.
Import Qti Qo5 QnY Qsp Qih Qrt Qio QrX Qeq QnV Qor Qkb QtO QsK QfH QeA QaZ QtB Qmg QaY QaB Qd0 QsA Ql3 Qy1 Qy9 Qoj QE6 QBS QbN QFC Qdx QcG QbL QG Qc4 Qco Qfl QH0 QEd QHw QHJ QxS Qdm QHR QIi Qzv Qya QzG Qgg Qc6 QBA QfI Qgo QbT Qjw QEf QC9 QDr QDJ QyF Qvr Qbc Qvg QvC Qe6 Qan QaT Qaj QaM Qcl Qa7 Qvu Qbj Qsa Quf QbG Qcd Qdn Qiw QdR QqF QdJ QsC Qfk QAd QmJ Qcz QDw Qeu QEH Qai Qrh QjO QfZ Qdq QfC QEu Qmn QbE QDW Qfw Qfu QbC QgP QaI QgO QxK QwY QDB Qc1 QlI QHz QFn QHD Qrx Qay Qtq Qzk QDq Qii QEo QER QHe QbB QdU Qdr Qgd QcJ Qs0 Qpb QaO QcZ Qpx QkY Qgw QbY Qmy Qd5 Qcc QAL QwH QyC Qut QyG QEa Qno Qsc Qss QAY QEV QEb QE8 Qgp QEm Qcx Qv9.
Import QA2 QA5 QEW QGv Qkw QGQ LowCells QGU QGV QGw QGB QiZ.
Import Qby QFU QG4 QFL QiV QA9 QHv Qav Qdg QeG QH6 QH1 QG2 QG5 Qo9 QmT QAB QIh QIg Qc2 QeS Qbs Qb1 Qcm Qar Qaz QgK Qbm Qfc Qkh QaV QgG QG7 QE9 Qcy Qvj Qep Qhz Qb7 Qbi Qbv Qsh QrH QAR QCi Qtx Qqq QD1 QFd Qez QsO QsG Qd8 QdW Qdh Qig Qfd QAD Qeb QDk QiQ QuU QCn Qog Qbq Qaq QiS QaW Qbd QaQ Qa9 QCP Qwt QDa Qas QaH Qb3 QH4 Qgs QfD Qha Qg3 QaN Qck Qf3 Qbz Qda Qfy Qf2 QaX Qa4 QcU QeB QbQ Qd4 QdQ QeK QcC Qem Qdl Qc9 QcE QfB QeL Qft Qf8 QdS Qgb QcV QeC Qhb Qgm Qg6 QgW Qge Qhj QfY Qhl Qg0 Qhn Qhg Qg4 Qho Qhf QgD QgL QeV QfW Qhu Qhw Qhk Qhq QhE QhA QhB Qgi Qfj QhG Qhx QcO Qg9 QdK QhJ Qht Qg7 QgX QgY Qbp Qcf Qd9 QhM QbW Qhp Qgz QhY Qb2 QhR Qd7 Qhh QhV Qhc QhX QhZ QhP QeR Qfx Qcq QhL Qdw Qdp Qex QfA Qff Qev Qf0 QaD QbA Qdc Qdy Qa3 QfV Qh3 Qf6 Qgr QcK Qkn QfX Qcs QdA Qgc Qgn Qj5 QgN QlU QdD Qu7 QbJ QH5 Qob QHA Qwr Qh2.
Import panProps.
Import finite_map alist.
Import QH3 QIF QIQ QIC QJI QKg QI5 QJT QCQ QJV QKh QJW QKr Qm2 QKz QuQ QJU QKf QKn Qmv QJG QJF QKe QiW Qjq Qik QbH Qkl Qcw QIB QeM QnP Qiy Qdk Qf4 QaC QlR QhW Qj9 Qnf QiP Qnw Qh1 QnI QlV Qlb Qlf Qd1 QbR Qir QeD Qhm Qm7 Qk8 QoE Qng QaL QfT Qdf QnN QaG QpO Qqg Qa0 QdP QcX Qn8 Qmb Qji Qfv Qpd Qo7 Qok Qp0 QpZ QqH Qp1 Qqc Qp4 QjP Qqr Qpk Qmx Qfz Qp8 Qpo Qjy QnL QoC Qp9 Qo2 Ql4 QoK Qrm Qpl Qrp QrP QrQ QrZ QqC Qoi Qkc Qj1 QmV Qld Qll QpR Qy4 Qpw QjL Qxe Qx6 QfR Qba QyB QxU Qy6 QzU QAE QIJ QIO Qx5 QIV QkU QIP QJn QKo Qj0 QiT QJY QKx Qkf Qb4 QdM QcP QgE Qfe Qc5 QcH QlW Qa8 Qfn Qhi Qnh QoL QoV QiY Qdd QmS QkR Qfs QqM QpN QAH Qp3 QpV QqW QiH QvS Quk Qvt Qew Qe8 QuT QrL QKV QKP QJ8 QAz QAg QKs QKy QoJ QJo QIR Qqj QKt Qq6 QjC QfK Qyv Qua QpB QKW QpI.
Import Parameters SourceSemantics.
Import option.
Import QJZ Qun QJf Qci QIt QIb QHC QGP QAA QHY QtQ QoM Qbf QFM QBV QBw QIa QcD Qyo QJX Qgu QnG QyL QmB QCr QGL QJD QJ3 Qwx QxA Qxk QFi QI3 QeB QdK Qq6 Qa7 QjC QpI QKX Qjg Qg1 Qlj QgM QlG QmD QmE Qjf QfU QcQ Qdi QdO Qjm Qgj QiU QhS QfF QmC Qip Ql6 QmK QeW Qg8 QkH Ql1 QmM QmN Qma Qfp Qgh QdB Qef Qnt Qeo Qk0 QgZ QjQ Qmc Qnb Qlu QjY Qlm Qjl Qiv Qol Qqh QnH QmF Qws QlD QvQ Qlh Qsb QfS QA3 Quo QDH QDY QDZ QD8 QDy QDz QK4 QrB Qxg QcO Qyl QxM Qxj QuX QGj QLd.
Import QKQ Qqp Qow QqO QlJ QKA LinRel QEp QBB QD2 QE7 LinDom.
Import QEZ QGJ QKu QLl QBu QxV QIv QoJ.
Import ZArith.
Import QxP QgC Qv4 QFq QFr QCA QGk QG9 QHK Qnq QvF QDM.
Import QdT QqK QwQ QBd QJJ QIK RmdEffect ShaEffect.
Import QLm QLe QJQ QpI QrB Qxg QcO QuQ QCl QFG QFk QpH QJH QKG Qqs QCH Qvh QFJ Qsv QtE QFx QFK QKi QIc QJ5 QFD QKH QJ4 QKI QGb QK8 QIU QvT QHI QK7 QzN QKO QKk QLn QtW QAf QLh QLp QJ0 QLw QE5 QLA QvR QLq.
Import Qun QiF Qoj Qkb QcA SiteTracker Qd0 Qkw.
Import Qdi Qph Qs1 Qmk Qnl QdO Qae QaH QlC QeP Qeo Qef QY QdR QqF Qa2 Qax Qbt Qdu.
Import Classical.
Import QJ Qao QU QA1 Qad Qaw QaZ Qi6 QdI QbB Qj0 Qeq QtW Qd0 QcA QlJ.
Import Qcd QpB QfH QeA Qan QeU Qih QnV Qmg Qak QhK Qbe QES QLr Qbd QGZ QGc QAS QlP Qax Qbr QIS QN Qa6 Qbv QJ1 QB4 QFY QKJ QFs QBQ Qay QhF QuY QtF Qbb QzJ Quw.
Import Qvl QCy Qn6 FirstDirectRows QvR Qci QmI Qar QgH.
Import QNB QJa QNf SiteTracker QaC QHZ Qds QKw QKm QKU Qab QI4.
Import QEY Qac Qcm Qbs QaR Qb9 QMj QJS Qbm QfS Qi5 QFw QHl QEg QeH Qa7 Qag QBf QMO Qw5 QQ QaB QDo QNa QAu QHH QyJ QnQ QNo QGS QOu Qa9 QjS QGl QLu QFF QIf Qp2.
Import QMU QOo.
Import QO8 QLX QJ7 QIX QIm QNV QPr QH7 QOJ Qme QNb QgU QpA QOK QPs QIu QtH Qah QOY Ql5 Qo0 Qkt QaP QQf QPx QPg QPd Qt6 Qd4 QaQ QcC QaW Quo QQj QKR QsD QQy QCX QEX QDL QQE Qjq QzE QNH QOR QBg QxL QazQ QO9 Qas Qae Qd6 Qxm QzO Qsq QkZ QaD.
Import Qc0 Qaq QaI Qfh Ql7 Qbo Qbh Qbq QaH QbF QaA QY QZ QiK QeQ Qcp QiN Qb5 Qby Qap.
Import ffi.
Import QbI QcX Qdr Qkg Qzj Qca Qbc QcC Qax Qb0f Qb0i Qb0h Qb0w Q2B Qan QcA QdU Qc4 Qdx QcG QaM Qds Qcd QaN Qaw Q5h Qeu QaC Qv6 QnD Qa0 QbJ QbQ Qgh Qa4 Qdd Qc1 Qam QiB Qrj Qb1o QFE QiY Qamr Qjn Qay Qiv QcQ QarY QiK QbKH QazR QYR QbKI Qd6 QeQ QIw QzI Qar QA7 QbA QZ Qcm Qbs QaW Qa9 QcK Qbq QaQ Qbd QwT Qb1 Qdu QoX Qig Qfd Qk4 QbP QawE QG8 Qez.
Import QZX QeJ Qb3k QtL Qep Qb3j QQr QfG Qb36 QbKJ QiG QbKK QbKL QbKM QawA Qf6 Qjs QdW QkS Qdh Qq7 QZE Qhz Qoh QBD QDK Qag Qaf Qab Q2N QWL QawB QA6 Qb4I Qas Ql7 Qa3 Qatq Qh3 Qbh QfV Qaq Qae QJ QY Qad QaH Qaa Qac QQ QG QN QT QU QaP QFF Qp2 Qoy QI9 QH7 QKc Qfp Qdy Qfh QnQ Qb2v Qb4J.
Import Qw5 QaR QaI QaA QC7 Q21 Qcj QbF QDs Q5t Qb3 QdB QSn Qn0 QbKN Qb4K Qcp Qme Qo0 QbKO QbKP QL8 QjH Qj7 Q63 QbKQ Q2A Qb9 Qn1 QXo.
Import pan_commonProps.
Import Qaz Qca QeR Qan Qb1 Qar Qfd Qig QmQ Qib QkB Qev Qcm QnF Qk4 QeS Qys Qkt QCw Ql5 QOk Qaa Qaf QbP Qjs QdW Qm0 Qd8 QT Qcq QaD QgU QQ Qab Qgl Qac Qi5 QN.
Import Qj7 QC7 QQr Qhz Qzn Ql7 QbF.
Import Qn0 Qb7C Qb7B Qay9 QeJ QBG Qdh QaQ QbQ QaW Qa9 Qbq Qae QaP Qaq QaH Qef QY QU Qad QzZ Qoh QC8 Q8G QtL Qez QkS Qep Qbs QHb Qd6 QRu Qd4 Qak QZ QbA QfG Qb3L.
Import QbIf QbId QbKF Q7g Q1u QbIe QCc QbIc QGM Qao SiteTracker QO0 QvB QaU Qa2 QqE Qly Qh0 Qbt Qb3 Qb8P QG Qag ProtectedGlobal Qbr Qam Qiw Qjn Q3G QcQ QJ Qa3 Qaw QbKE.
Import QWM QL8 QcK Qbd Qb9 Qbh QR6.
Import Qdc Qas Qfh QaI Qc0 QbKb QbKa QbKH Q63 QaR QaA QM3 Qcp QjH Qn1 Qcj QbKf QbMD Qky.
Open Scope N_scope.
Lemma YlQ {F}(s:state 64 F)(a b:word 64):Yo s a ->Yo s b ->a=b.
Proof. unfold Yo;intros A B;rewrite A in B;injection B as E;exact E. Qed.
 
End QRh.
Module QbME.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import SourceSemantics Parameters.
Import QCc QIw Qdc Qas QbA Qa3 Qaq Qjn QU QaB Qad Qae QGM QY QQ QJ QQW Qcp QbQ QaU Qnm Q0h Qax QN QT.
Import extra.
Import panLang.
Import panSem panProps.
Import lemmas.
Import QN QT Qae Qad QQ Qah Qac QJ QQW Q2A Qoy Qcp Qas Qaq Qnq QaB Qhv QY QU QZ Qlx QiN QjS QeQ QcK Qbd.
Import alignment.
Import QbQ Qaz Qbs QaV Qgs Qai QfD QZ Qha Qg3.
Import words.
Import QN QT QJ Qaf QaN Qeu Qag QcG Qe6 Qfk Qc1 Qdq QbN Qbr QdJ QU QaS Qdx Qc4 ProtectedGlobal Qbv Qck Qax.
Import Parameters.
Import Qa7 Qbi Qf3 QbC QbE QfC Qay Qam QaZ Qah Qak QQ Qaa Qbz QaT Qda Qfy Qf2 Qdg QeG Qbw QaX QG Qa4 Qae Qad Qao QbL.
Import SourceSemantics.
Import Qaj QcU QeB Qbd QbQ Qd4 QaQ QaH Qdn QG Qc6 QdQ QeK QcC Qem Qav QY QU Qaw Qak Qdl Qc9 QcE QfB QaT Qbi QeL QbC Qft Qf8 QdS Qgb Qbj Qab Qam QcV Qah Qhb Qgm Qg6 Qge Qhj QfY Qhl Qg0 Qhn Qhg Qg4 Qho Qhf QgD QgL QeV QfW QgW Qan Qhu Qhw QaM Qhk Qhq Qcn QhE QhA QhB Qgi QaB QhG Qhx QcO Qg9 QdK Qay QhJ Qht Qg7 QgX QgY Qbp Qcf Qd9 Qbz Qfj Qau Qag QhM QbW QeC Qhp Qgz QbT QhY Qb2 QhR Qd7 Qhh QhV Qhc QhX QhZ QhP QeR Qfx Qcq QhL Qdw Qdp Qex Qac Qaz QfA Qff Qas Qb7 QeS Qev Qf0 QaD QbA QaW Qdc Qdy Qa3 QGa Qcm Qbq QCB QbF Qb1 Qfh Qby Qo0 Qcp QCD Qa9 QaA QaI Qae QZ QaAl Qacq QjS QZW QAJ Qbh Qaq QhF Qap Qb9f Qb9 Qb5 QdE Qk3 QbJ5 QIw QiK.
Import asm.
Import QiF QFp Qmd Qi3 Qax QfE Qcn QaS QIj Qbr QbX.
Import list.
Import alist.
Import Base.
Import QT QN QU QbU Qa2 Qbt Qbk QdL Qi7 QaP QoW Qap.
Import QZ QY QaF Qjx Qeh QaK QaJ FrameIterationWork QJ Qac QkP QaA.
Import Qc0 Qbo QQ Qag ProtectedGlobal Qae Qad Qaa Qdv Qlv Qe5 QbD.
Import Qf5 Qat QaE Qak QeU QjV QaU Qkz QkM QdH Qhy QeF Qe0 Qam Qbu Qao Qbg Qa6 Qab QhI Qe3 Qaf.
Import Qei Qki Qbn Qah Qka QkX QdZ QiX Qbe Qmo Qq3 PlacedSites.
Import Quq QrG QsH Qgk Qqe Qc7 Qa5 QcY Qbl Qum RunInvCont QsE.
Import Qfb Qot SiteEm Qs2 Qs7 Qtd Qux Qh7 Qhv.
Import Qsr Qtw Qm8 Qr0 Qtj QsF Qix Qkp QkV Qmz Qdu Qtk.
Import QoZ HandlerFam3 Qs3 CoreSites2 QsB Qtg Qnr QqR QoI QlP CoreSites3.
Import QqX QhK Qbb QhN Qtr Qau Qaw QbI QsN QcA Qbw SiteTracker.
Import Qti Qo5 QnY Qsp Qih Qrt Qio QrX Qeq QnV Qor Qkb QtO QsK QfH QeA QaZ QtB Qmg QaY QaB Qd0 QsA Ql3 Qy1 Qy9 Qoj QE6 QBS QbN QFC Qdx QcG QbL QG Qc4 Qco Qfl QH0 QEd QHw QHJ QxS Qdm QHR QIi Qzv Qya QzG Qgg Qc6 QBA QfI Qgo QbT Qjw QEf QC9 QDr QDJ QyF Qvr Qbc Qvg QvC Qe6 Qan QaT Qaj QaM Qcl Qa7 Qvu Qbj Qsa Quf QbG Qcd Qdn Qiw QdR QqF QdJ QsC Qfk QAd QmJ Qcz QDw Qeu QEH Qai Qrh QjO QfZ Qdq QfC QEu Qmn QbE QDW Qfw Qfu QbC QgP QaI QgO QxK QwY QDB Qc1 QlI QHz QFn QHD Qrx Qay Qtq Qzk QDq Qii QEo QER QHe QbB QdU Qdr Qgd QcJ Qs0 Qpb QaO QcZ Qpx QkY Qgw QbY Qmy Qd5 Qcc QAL QwH QyC Qut QyG QEa Qno Qsc Qss QAY QEV QEb QE8 Qgp QEm Qcx Qv9.
Import QA2 QA5 QEW QGv Qkw QGQ LowCells QGU QGV QGw QGB QiZ.
Import Qby QFU QG4 QFL QiV QA9 QHv Qav Qdg QeG QH6 QH1 QG2 QG5 Qo9 QmT QAB QIh QIg Qc2 QeS Qbs Qb1 Qcm Qar Qaz QgK Qbm Qfc Qkh QaV QgG QG7 QE9 Qcy Qvj Qep Qhz Qb7 Qbi Qbv Qsh QrH QAR QCi Qtx Qqq QD1 QFd Qez QsO QsG Qd8 QdW Qdh Qig Qfd QAD Qeb QDk QiQ QuU QCn Qog Qbq Qaq QiS QaW Qbd QaQ Qa9 QCP Qwt QDa Qas QaH Qb3 QH4 Qgs QfD Qha Qg3 QaN Qck Qf3 Qbz Qda Qfy Qf2 QaX Qa4 QcU QeB QbQ Qd4 QdQ QeK QcC Qem Qdl Qc9 QcE QfB QeL Qft Qf8 QdS Qgb QcV QeC Qhb Qgm Qg6 QgW Qge Qhj QfY Qhl Qg0 Qhn Qhg Qg4 Qho Qhf QgD QgL QeV QfW Qhu Qhw Qhk Qhq QhE QhA QhB Qgi Qfj QhG Qhx QcO Qg9 QdK QhJ Qht Qg7 QgX QgY Qbp Qcf Qd9 QhM QbW Qhp Qgz QhY Qb2 QhR Qd7 Qhh QhV Qhc QhX QhZ QhP QeR Qfx Qcq QhL Qdw Qdp Qex QfA Qff Qev Qf0 QaD QbA Qdc Qdy Qa3 QfV Qh3 Qf6 Qgr QcK Qkn QfX Qcs QdA Qgc Qgn Qj5 QgN QlU QdD Qu7 QbJ QH5 Qob QHA Qwr Qh2.
Import panProps.
Import finite_map alist.
Import QH3 QIF QIQ QIC QJI QKg QI5 QJT QCQ QJV QKh QJW QKr Qm2 QKz QuQ QJU QKf QKn Qmv QJG QJF QKe QiW Qjq Qik QbH Qkl Qcw QIB QeM QnP Qiy Qdk Qf4 QaC QlR QhW Qj9 Qnf QiP Qnw Qh1 QnI QlV Qlb Qlf Qd1 QbR Qir QeD Qhm Qm7 Qk8 QoE Qng QaL QfT Qdf QnN QaG QpO Qqg Qa0 QdP QcX Qn8 Qmb Qji Qfv Qpd Qo7 Qok Qp0 QpZ QqH Qp1 Qqc Qp4 QjP Qqr Qpk Qmx Qfz Qp8 Qpo Qjy QnL QoC Qp9 Qo2 Ql4 QoK Qrm Qpl Qrp QrP QrQ QrZ QqC Qoi Qkc Qj1 QmV Qld Qll QpR Qy4 Qpw QjL Qxe Qx6 QfR Qba QyB QxU Qy6 QzU QAE QIJ QIO Qx5 QIV QkU QIP QJn QKo Qj0 QiT QJY QKx Qkf Qb4 QdM QcP QgE Qfe Qc5 QcH QlW Qa8 Qfn Qhi Qnh QoL QoV QiY Qdd QmS QkR Qfs QqM QpN QAH Qp3 QpV QqW QiH QvS Quk Qvt Qew Qe8 QuT QrL QKV QKP QJ8 QAz QAg QKs QKy QoJ QJo QIR Qqj QKt Qq6 QjC QfK Qyv Qua QpB QKW QpI.
Import Parameters SourceSemantics.
Import option.
Import QJZ Qun QJf Qci QIt QIb QHC QGP QAA QHY QtQ QoM Qbf QFM QBV QBw QIa QcD Qyo QJX Qgu QnG QyL QmB QCr QGL QJD QJ3 Qwx QxA Qxk QFi QI3 QeB QdK Qq6 Qa7 QjC QpI QKX Qjg Qg1 Qlj QgM QlG QmD QmE Qjf QfU QcQ Qdi QdO Qjm Qgj QiU QhS QfF QmC Qip Ql6 QmK QeW Qg8 QkH Ql1 QmM QmN Qma Qfp Qgh QdB Qef Qnt Qeo Qk0 QgZ QjQ Qmc Qnb Qlu QjY Qlm Qjl Qiv Qol Qqh QnH QmF Qws QlD QvQ Qlh Qsb QfS QA3 Quo QDH QDY QDZ QD8 QDy QDz QK4 QrB Qxg QcO Qyl QxM Qxj QuX QGj QLd.
Import QKQ Qqp Qow QqO QlJ QKA LinRel QEp QBB QD2 QE7 LinDom.
Import QEZ QGJ QKu QLl QBu QxV QIv QoJ.
Import ZArith.
Import QxP QgC Qv4 QFq QFr QCA QGk QG9 QHK Qnq QvF QDM.
Import QdT QqK QwQ QBd QJJ QIK RmdEffect ShaEffect.
Import QLm QLe QJQ QpI QrB Qxg QcO QuQ QCl QFG QFk QpH QJH QKG Qqs QCH Qvh QFJ Qsv QtE QFx QFK QKi QIc QJ5 QFD QKH QJ4 QKI QGb QK8 QIU QvT QHI QK7 QzN QKO QKk QLn QtW QAf QLh QLp QJ0 QLw QE5 QLA QvR QLq.
Import Qun QiF Qoj Qkb QcA SiteTracker Qd0 Qkw.
Import Qdi Qph Qs1 Qmk Qnl QdO Qae QaH QlC QeP Qeo Qef QY QdR QqF Qa2 Qax Qbt Qdu.
Import Classical.
Import QJ Qao QU QA1 Qad Qaw QaZ Qi6 QdI QbB Qj0 Qeq QtW Qd0 QcA QlJ.
Import Qcd QpB QfH QeA Qan QeU Qih QnV Qmg Qak QhK Qbe QES QLr Qbd QGZ QGc QAS QlP Qax Qbr QIS QN Qa6 Qbv QJ1 QB4 QFY QKJ QFs QBQ Qay QhF QuY QtF Qbb QzJ Quw.
Import Qvl QCy Qn6 FirstDirectRows QvR Qci QmI Qar QgH.
Import QNB QJa QNf SiteTracker QaC QHZ Qds QKw QKm QKU Qab QI4.
Import QEY Qac Qcm Qbs QaR Qb9 QMj QJS Qbm QfS Qi5 QFw QHl QEg QeH Qa7 Qag QBf QMO Qw5 QQ QaB QDo QNa QAu QHH QyJ QnQ QNo QGS QOu Qa9 QjS QGl QLu QFF QIf Qp2.
Import QMU QOo.
Import QO8 QLX QJ7 QIX QIm QNV QPr QH7 QOJ Qme QNb QgU QpA QOK QPs QIu QtH Qah QOY Ql5 Qo0 Qkt QaP QQf QPx QPg QPd Qt6 Qd4 QaQ QcC QaW Quo QQj QKR QsD QQy QCX QEX QDL QQE Qjq QzE QNH QOR QBg QxL QazQ QO9 Qas Qae Qd6 Qxm QzO Qsq QkZ QaD.
Import Qc0 Qaq QaI Qfh Ql7 Qbo Qbh Qbq QaH QbF QaA QY QZ QiK QeQ Qcp QiN Qb5 Qby Qap.
Import ffi.
Import QbI QcX Qdr Qkg Qzj Qca Qbc QcC Qax Qb0f Qb0i Qb0h Qb0w Q2B Qan QcA QdU Qc4 Qdx QcG QaM Qds Qcd QaN Qaw Q5h Qeu QaC Qv6 QnD Qa0 QbJ QbQ Qgh Qa4 Qdd Qc1 Qam QiB Qrj Qb1o QFE QiY Qamr Qjn Qay Qiv QcQ QarY QiK QbKH QazR QYR QbKI Qd6 QeQ QIw QzI Qar QA7 QbA QZ Qcm Qbs QaW Qa9 QcK Qbq QaQ Qbd QwT Qb1 Qdu QoX Qig Qfd Qk4 QbP QawE QG8 Qez.
Import QZX QeJ Qb3k QtL Qep Qb3j QQr QfG Qb36 QbKJ QiG QbKK QbKL QbKM QawA Qf6 Qjs QdW QkS Qdh Qq7 QZE Qhz Qoh QBD QDK Qag Qaf Qab Q2N QWL QawB QA6 Qb4I Qas Ql7 Qa3 Qatq Qh3 Qbh QfV Qaq Qae QJ QY Qad QaH Qaa Qac QQ QG QN QT QU QaP QFF Qp2 Qoy QI9 QH7 QKc Qfp Qdy Qfh QnQ Qb2v Qb4J.
Import Qw5 QaR QaI QaA QC7 Q21 Qcj QbF QDs Q5t Qb3 QdB QSn Qn0 QbKN Qb4K Qcp Qme Qo0 QbKO QbKP QL8 QjH Qj7 Q63 QbKQ Q2A Qb9 Qn1 QXo.
Import pan_commonProps.
Import Qaz Qca QeR Qan Qb1 Qar Qfd Qig QmQ Qib Qev Qcm QnF Qk4 QeS Qys Qkt QCw Ql5 QOk Qaf QbP Qjs Qm0 Qd8 QaA Qcq QaD QgU Qab Qgl Qi5.
Import Qj7 QC7 QQr Ql7 QbF.
Import Qn0 Qb7C Qb7B Qay9 QeJ QBG QaI QaR QaW Qa9 Qbq Qfh Qef QC8 Q8G QtL Qez QkS Qep Qbs QHb Qd6 QRu Qd4 QbA QjH.
Import QbIf QbId QbKF Q7g Q1u QbIe QCc QbIc QGM Qao SiteTracker QO0 QvB QaU Qa2 QqE Qly Qh0 Qbt Qb3 Qb8P QG ProtectedGlobal Qbr Qam Qiw Qjn Q3G QcQ Qa3.
Import QbKa QWM QcK Qbd Qb9 QR6.
Import Qdc Qas QN QT QU QaY QaL Qlk Qa5 QjU QsU QMh Qaw QQ Qae Qad Qbb Qpm Qay QaC QQi QaB QVB QVQ QaP Qf7 QsX Qzm QTj QtX QgO QF4 QaG Qak QY Qwa QJ Qbm Qac QgM QaQ QbQ QcC QaH QgA QZ QVa Qdq QUA QWf.
Import QarN QuP Qlh QYs Qaa QzZ QSu QSe Qaq QBD Q1K Qol Q6b QarS Qoh QarT Q6Y.
Import QatG Qasp QatH Qat3 QatI QatJ QatL QatK QatR QatW QatZ Qatc Qatj QA6 QeE Qag Qatk Qat7 QatC QsL QatB QkB QatX Qato Qatp QdI Qah QwL Qdh Qhz Qzn Qb5D QL8 QfG Qb3L QbKb QdW QbKE Qcj Qbh.
Open Scope N_scope.
 
Definition band_region(X:word 64->N->Prop)(lo:N)(hp:word 64)(b:word 64)(n:N):Prop:=lo<=w2n b/\w2n b+n<=w2n hp/\(X b n \/(n=8/\exists p k,X p k/\YB p k b)).
Lemma YfwB X lo hp b n:band_region X lo hp b n ->24<=n ->X b n.
Proof. intros(_&_& [Xb|(-> &_)])W;[exact Xb|lia]. Qed.
 
Lemma YfwC {F}(t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns X lo hp:YwY t bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns(band_region X lo hp) ->YwY t bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns X.
Proof.
intros(Tables&h0&parts&records&zones&old&fresh&index&H0&Dir&B&T&Group&Strong&Sep&Name&Width&Start&Ready&Apart&Scratch&Safe&Floor&Bound&Regions& (Heat0&DirCover) &IX).
split;[exact Tables|exists h0,parts,records,zones,old,fresh,index].
do 17(split;[assumption|]);split;[split;[exact Heat0|]|exact IX].
intros b len P;apply(YfwB X lo hp b len(DirCover b len P)).
exact(proj1(proj2(Ynk t h0 dir parts records zones Dir b len P))).
Qed.
 
Lemma YfwD {F}(t:state 64 F)bs tx msg owns X lo hp:Yjy t bs tx msg owns(band_region X lo hp) ->Yjy t bs tx msg owns X.
Proof.
intros C h old fresh warm H B T W G a At.
destruct(C h old fresh warm H B T W G a At)as(b&len& (_&_& [Xb|(-> &p&k&Xp&Cp)]) &Cb).
- exists b,len;exact(conj Xb Cb).
- assert(E:a=b)by(apply w2n_11;unfold YB in Cb;lia).
subst a;exists p,k;exact(conj Xp Cp).
Qed.
 
Lemma YfwE {F}(t:state 64 F)top X lo hp:Y5X t top(band_region X lo hp) ->Y5X t top X.
Proof.
intros C ix N R b len S;apply(YfwB X lo hp b len(C ix N R b len S)).
destruct(YaQ t top ix R)as(Bi&Wi&Si&Ri).
exact(proj1(proj2(Ycw t top _ _ _ _ Ri Bi Si b len S))).
Qed.
End QbME.
Module QNT.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qb31 QeJ QZa Q1i QaR QQ QG Qaa Qac Qab QN QT Qaf QJ Qob QbT Qaz QxR QE3 Qew QdR QAR Qjw Qak Qa6 Qaj.
Open Scope N_scope.
Local Abbreviation body:= (Yi guestFn_get_code).
Import QaH Qaap Qar QaA QaI Qbh Qas2 Qc6 Qgg Qb34 Qoy Qaq Qas QaW Qa9 QbA Qb9 Qae QY Qa3 QZ QaQ QU QbF Ql5 Qbq QbQ QaP.
Import lemmas.
Import Qb71 Qau5 Qq7 QwY Q4x QJR QWY Qau7 QgJ Qbs Qcm Qb3 Qb1 Qar QZ Qeb.
Import alignment.
Import Qoy Ql7 Qip Qfp QsX Qau5.
Import SourceSemantics Parameters.
Import QaH Qad QdO Qag QA6 Qb72 Qb73 Qb75 Qb76 Qb74 QjH QBG QpA QrI Qpr Qep Qb77 Qby Qaxl QbP QeE QdB.
Lemma Yt4 {F}(s:state 64 F)hp r b n:Ybd s hp r ->YZ r b n ->w2n(Yx r)<=w2n b.
Proof.
intros(_&_&_&_&_&_&_&_&pos&z&live&slots&Lay&_)Seg.
destruct Lay as((Head&NodeEnd&OrdEnd) &Key&KeyEnd&_).
destruct Seg as[(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]];lia.
Qed.
Theorem YfwF {F}(s t:state 64 F)bs pl rows count bo arr tx log buf cell dir floor packet stop msg fence first hp ix rv:let owns:=Yah(YS bs pl rows count bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
mapped s ->FLOOKUP(globals s)(strlit "sk_buf")=Some(ValWord(YE bs)) ->registered_scan_tables s bs pl rows count bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns ->Yo s hp ->FLOOKUP(globals s)(Yag true)=Some(ValWord(Yx ix)) ->YaB s hp ix ->
(forall b n,YZ ix b n ->w2n dir<=w2n b/\ w2n b+n<=w2n buf) ->w2n(YE bs)+52<=w2n dir ->w2n dir<=w2n buf ->w2n buf<=w2n tx ->w2n buf<=w2n(Yaa(memory s)tx 40) ->evaluate(body,s)=(Some(panSem.Return rv),t) ->exists top,Yo t top/\aligned 3 top/\w2n hp<=w2n top<=w2n Yz/\
FLOOKUP(globals t)(Yag true)=Some(ValWord(Yx ix)) /\ YaB t top ix/\
forall b n a,YZ ix b n ->YB b n a ->memory t a=memory s a.
Proof.
intros owns M Sk(Runtime&h&parts&records&zones&old&fresh&index&H&Dir&B&T&G&Rest)P Named Ready Span Early Dbuf Btx ReadFloor Run.
unfold Yo in H,P;rewrite P in H;injection H as<-.
destruct Runtime as(h&os&fs&ws&Ptr&A&L&BT&TF&_&_&_&_&Ts&_).
unfold Yo in Ptr;rewrite P in Ptr;injection Ptr as<-.
set(spec:=Build_record_table 40 52 56 8).
destruct(Ybn s tx _ _ spec T ltac:(unfold spec;cbn;tauto))as(xs&q&ys&Eq&Slot&W&Str).
assert(InQ:List.In q(old++fresh))by(apply in_or_app;right;rewrite Eq;apply in_or_app;right;now left).
destruct(proj1 G q InQ)as(Row&Apart).
assert(Safe:forall p size,YZ q p size ->YV(YE bs)52 p size).
{ intros p size S;pose proof(Apart _ 64 p size ltac:(apply QgJ.active_key_region)S);unfold YV in*;lia. }
destruct(Yezp s t hp tx _ q rv M P A L Sk ltac:(lia)ltac:(pose proof(w2n_lt fence);lia)Ts Slot Row Safe Run)as((top&Hp&Al&Grow) &_&Keep).
assert(Addr:Yaa(memory s)tx 40=Yx q).
{ unfold Yaa;pose proof(proj2 Slot)as V;change(memory s(tx+n2w 40)%w=Word(Yx q))in V;now rewrite V. }
rewrite Addr in ReadFloor.
assert(Words:forall b n a,YZ ix b n ->YB b n a ->memory t a=memory s a).
{ intros b n a S C;destruct Ready as(Base&Width&Wide&Live).
destruct(Yhi _ _ _ _ _ _ Live Base Wide b n S)as(Lo&Size&End).
destruct(Span b n S)as(Left&Right);apply(Keep b n a Lo Size End);[right;lia| |exact C].
intros c k Src;pose proof(Yt4 s hp q c k Row Src);left;lia. }
exists top;split;[exact Hp|split;[exact Al|split;[exact Grow|split;[|split;[|exact Words]]]]].
- rewrite(Yar _ _(proj1 storage_index_global_closed)(body,s)(proj1 M)ltac:(vm_compute;reflexivity)_ _ Run);exact Named.
- destruct Ready as(Base&Width&Wide&Live);split;[exact Base|split;[exact Width|split;[exact Wide|]]].
exact(YfL s t hp top _ _ _(table_lanes ix)_ Live(proj1 Grow)Width eq_refl(proj1(evaluate_invariants _ _ _ _ Run))(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Run))))Words).
Qed.
End QNT.
Module QbMF.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import SourceSemantics Parameters.
Import QCc QIw Qdc Qas QbA Qa3 Qaq Qjn QU QaB Qad Qae QGM QY QQ QJ QQW Qcp QbQ QaU Qnm Q0h Qax QN QT.
Import extra.
Import panLang.
Import panSem panProps.
Import lemmas.
Import QN QT Qae Qad QQ Qah Qac QJ QQW Q2A Qoy Qcp Qas Qaq Qnq QaB Qhv QY QU QZ Qlx QiN QjS QeQ QcK Qbd.
Import alignment.
Import QbQ Qaz Qbs QaV Qgs Qai QfD QZ Qha Qg3.
Import words.
Import QN QT QJ Qaf QaN Qeu Qag QcG Qe6 Qfk Qc1 Qdq QbN Qbr QdJ QU QaS Qdx Qc4 ProtectedGlobal Qbv Qck Qax.
Import Parameters.
Import Qa7 Qbi Qf3 QbC QbE QfC Qay Qam QaZ Qah Qak QQ Qaa Qbz QaT Qda Qfy Qf2 Qdg QeG Qbw QaX QG Qa4 Qae Qad Qao QbL.
Import SourceSemantics.
Import Qaj QcU QeB Qbd QbQ Qd4 QaQ QaH Qdn QG Qc6 QdQ QeK QcC Qem Qav QY QU Qaw Qak Qdl Qc9 QcE QfB QaT Qbi QeL QbC Qft Qf8 QdS Qgb Qbj Qab Qam QcV Qah Qhb Qgm Qg6 Qge Qhj QfY Qhl Qg0 Qhn Qhg Qg4 Qho Qhf QgD QgL QeV QfW QgW Qan Qhu Qhw QaM Qhk Qhq Qcn QhE QhA QhB Qgi QaB QhG Qhx QcO Qg9 QdK Qay QhJ Qht Qg7 QgX QgY Qbp Qcf Qd9 Qbz Qfj Qau Qag QhM QbW QeC Qhp Qgz QbT QhY Qb2 QhR Qd7 Qhh QhV Qhc QhX QhZ QhP QeR Qfx Qcq QhL Qdw Qdp Qex Qac Qaz QfA Qff Qas Qb7 QeS Qev Qf0 QaD QbA QaW Qdc Qdy Qa3 QGa Qcm Qbq QCB QbF Qb1 Qfh Qby Qo0 Qcp QCD Qa9 QaA QaI Qae QZ QaAl Qacq QjS QZW QAJ Qbh Qaq QhF Qap Qb9f Qb9 Qb5 QdE Qk3 QbJ5 QIw QiK.
Import asm.
Import QiF QFp Qmd Qi3 Qax QfE Qcn QaS QIj Qbr QbX.
Import list.
Import alist.
Import Base.
Import QT QN QU QbU Qa2 Qbt Qbk QdL Qi7 QaP QoW Qap.
Import QZ QY QaF Qjx Qeh QaK QaJ FrameIterationWork QJ Qac QkP QaA.
Import Qc0 Qbo QQ Qag ProtectedGlobal Qae Qad Qaa Qdv Qlv Qe5 QbD.
Import Qf5 Qat QaE Qak QeU QjV QaU Qkz QkM QdH Qhy QeF Qe0 Qam Qbu Qao Qbg Qa6 Qab QhI Qe3 Qaf.
Import Qei Qki Qbn Qah Qka QkX QdZ QiX Qbe Qmo Qq3 PlacedSites.
Import Quq QrG QsH Qgk Qqe Qc7 Qa5 QcY Qbl Qum RunInvCont QsE.
Import Qfb Qot SiteEm Qs2 Qs7 Qtd Qux Qh7 Qhv.
Import Qsr Qtw Qm8 Qr0 Qtj QsF Qix Qkp QkV Qmz Qdu Qtk.
Import QoZ HandlerFam3 Qs3 CoreSites2 QsB Qtg Qnr QqR QoI QlP CoreSites3.
Import QqX QhK Qbb QhN Qtr Qau Qaw QbI QsN QcA Qbw SiteTracker.
Import Qti Qo5 QnY Qsp Qih Qrt Qio QrX Qeq QnV Qor Qkb QtO QsK QfH QeA QaZ QtB Qmg QaY QaB Qd0 QsA Ql3 Qy1 Qy9 Qoj QE6 QBS QbN QFC Qdx QcG QbL QG Qc4 Qco Qfl QH0 QEd QHw QHJ QxS Qdm QHR QIi Qzv Qya QzG Qgg Qc6 QBA QfI Qgo QbT Qjw QEf QC9 QDr QDJ QyF Qvr Qbc Qvg QvC Qe6 Qan QaT Qaj QaM Qcl Qa7 Qvu Qbj Qsa Quf QbG Qcd Qdn Qiw QdR QqF QdJ QsC Qfk QAd QmJ Qcz QDw Qeu QEH Qai Qrh QjO QfZ Qdq QfC QEu Qmn QbE QDW Qfw Qfu QbC QgP QaI QgO QxK QwY QDB Qc1 QlI QHz QFn QHD Qrx Qay Qtq Qzk QDq Qii QEo QER QHe QbB QdU Qdr Qgd QcJ Qs0 Qpb QaO QcZ Qpx QkY Qgw QbY Qmy Qd5 Qcc QAL QwH QyC Qut QyG QEa Qno Qsc Qss QAY QEV QEb QE8 Qgp QEm Qcx Qv9.
Import QA2 QA5 QEW QGv Qkw QGQ LowCells QGU QGV QGw QGB QiZ.
Import Qby QFU QG4 QFL QiV QA9 QHv Qav Qdg QeG QH6 QH1 QG2 QG5 Qo9 QmT QAB QIh QIg Qc2 QeS Qbs Qb1 Qcm Qar Qaz QgK Qbm Qfc Qkh QaV QgG QG7 QE9 Qcy Qvj Qep Qhz Qb7 Qbi Qbv Qsh QrH QAR QCi Qtx Qqq QD1 QFd Qez QsO QsG Qd8 QdW Qdh Qig Qfd QAD Qeb QDk QiQ QuU QCn Qog Qbq Qaq QiS QaW Qbd QaQ Qa9 QCP Qwt QDa Qas QaH Qb3 QH4 Qgs QfD Qha Qg3 QaN Qck Qf3 Qbz Qda Qfy Qf2 QaX Qa4 QcU QeB QbQ Qd4 QdQ QeK QcC Qem Qdl Qc9 QcE QfB QeL Qft Qf8 QdS Qgb QcV QeC Qhb Qgm Qg6 QgW Qge Qhj QfY Qhl Qg0 Qhn Qhg Qg4 Qho Qhf QgD QgL QeV QfW Qhu Qhw Qhk Qhq QhE QhA QhB Qgi Qfj QhG Qhx QcO Qg9 QdK QhJ Qht Qg7 QgX QgY Qbp Qcf Qd9 QhM QbW Qhp Qgz QhY Qb2 QhR Qd7 Qhh QhV Qhc QhX QhZ QhP QeR Qfx Qcq QhL Qdw Qdp Qex QfA Qff Qev Qf0 QaD QbA Qdc Qdy Qa3 QfV Qh3 Qf6 Qgr QcK Qkn QfX Qcs QdA Qgc Qgn Qj5 QgN QlU QdD Qu7 QbJ QH5 Qob QHA Qwr Qh2.
Import panProps.
Import finite_map alist.
Import QH3 QIF QIQ QIC QJI QKg QI5 QJT QCQ QJV QKh QJW QKr Qm2 QKz QuQ QJU QKf QKn Qmv QJG QJF QKe QiW Qjq Qik QbH Qkl Qcw QIB QeM QnP Qiy Qdk Qf4 QaC QlR QhW Qj9 Qnf QiP Qnw Qh1 QnI QlV Qlb Qlf Qd1 QbR Qir QeD Qhm Qm7 Qk8 QoE Qng QaL QfT Qdf QnN QaG QpO Qqg Qa0 QdP QcX Qn8 Qmb Qji Qfv Qpd Qo7 Qok Qp0 QpZ QqH Qp1 Qqc Qp4 QjP Qqr Qpk Qmx Qfz Qp8 Qpo Qjy QnL QoC Qp9 Qo2 Ql4 QoK Qrm Qpl Qrp QrP QrQ QrZ QqC Qoi Qkc Qj1 QmV Qld Qll QpR Qy4 Qpw QjL Qxe Qx6 QfR Qba QyB QxU Qy6 QzU QAE QIJ QIO Qx5 QIV QkU QIP QJn QKo Qj0 QiT QJY QKx Qkf Qb4 QdM QcP QgE Qfe Qc5 QcH QlW Qa8 Qfn Qhi Qnh QoL QoV QiY Qdd QmS QkR Qfs QqM QpN QAH Qp3 QpV QqW QiH QvS Quk Qvt Qew Qe8 QuT QrL QKV QKP QJ8 QAz QAg QKs QKy QoJ QJo QIR Qqj QKt Qq6 QjC QfK Qyv Qua QpB QKW QpI.
Import Parameters SourceSemantics.
Import option.
Import QJZ Qun QJf Qci QIt QIb QHC QGP QAA QHY QtQ QoM Qbf QFM QBV QBw QIa QcD Qyo QJX Qgu QnG QyL QmB QCr QGL QJD QJ3 Qwx QxA Qxk QFi QI3 QeB QdK Qq6 Qa7 QjC QpI QKX Qjg Qg1 Qlj QgM QlG QmD QmE Qjf QfU QcQ Qdi QdO Qjm Qgj QiU QhS QfF QmC Qip Ql6 QmK QeW Qg8 QkH Ql1 QmM QmN Qma Qfp Qgh QdB Qef Qnt Qeo Qk0 QgZ QjQ Qmc Qnb Qlu QjY Qlm Qjl Qiv Qol Qqh QnH QmF Qws QlD QvQ Qlh Qsb QfS QA3 Quo QDH QDY QDZ QD8 QDy QDz QK4 QrB Qxg QcO Qyl QxM Qxj QuX QGj QLd.
Import QKQ Qqp Qow QqO QlJ QKA LinRel QEp QBB QD2 QE7 LinDom.
Import QEZ QGJ QKu QLl QBu QxV QIv QoJ.
Import ZArith.
Import QxP QgC Qv4 QFq QFr QCA QGk QG9 QHK Qnq QvF QDM.
Import QdT QqK QwQ QBd QJJ QIK RmdEffect ShaEffect.
Import QLm QLe QJQ QpI QrB Qxg QcO QuQ QCl QFG QFk QpH QJH QKG Qqs QCH Qvh QFJ Qsv QtE QFx QFK QKi QIc QJ5 QFD QKH QJ4 QKI QGb QK8 QIU QvT QHI QK7 QzN QKO QKk QLn QtW QAf QLh QLp QJ0 QLw QE5 QLA QvR QLq.
Import Qun QiF Qoj Qkb QcA SiteTracker Qd0 Qkw.
Import Qdi Qph Qs1 Qmk Qnl QdO Qae QaH QlC QeP Qeo Qef QY QdR QqF Qa2 Qax Qbt Qdu.
Import Classical.
Import QJ Qao QU QA1 Qad Qaw QaZ Qi6 QdI QbB Qj0 Qeq QtW Qd0 QcA QlJ.
Import Qcd QpB QfH QeA Qan QeU Qih QnV Qmg Qak QhK Qbe QES QLr Qbd QGZ QGc QAS QlP Qax Qbr QIS QN Qa6 Qbv QJ1 QB4 QFY QKJ QFs QBQ Qay QhF QuY QtF Qbb QzJ Quw.
Import Qvl QCy Qn6 FirstDirectRows QvR Qci QmI Qar QgH.
Import QNB QJa QNf SiteTracker QaC QHZ Qds QKw QKm QKU Qab QI4.
Import QEY Qac Qcm Qbs QaR Qb9 QMj QJS Qbm QfS Qi5 QFw QHl QEg QeH Qa7 Qag QBf QMO Qw5 QQ QaB QDo QNa QAu QHH QyJ QnQ QNo QGS QOu Qa9 QjS QGl QLu QFF QIf Qp2.
Import QMU QOo.
Import QO8 QLX QJ7 QIX QIm QNV QPr QH7 QOJ Qme QNb QgU QpA QOK QPs QIu QtH Qah QOY Ql5 Qo0 Qkt QaP QQf QPx QPg QPd Qt6 Qd4 QaQ QcC QaW Quo QQj QKR QsD QQy QCX QEX QDL QQE Qjq QzE QNH QOR QBg QxL QazQ QO9 Qas Qae Qd6 Qxm QzO Qsq QkZ QaD.
Import Qc0 Qaq QaI Qfh Ql7 Qbo Qbh Qbq QaH QbF QaA QY QZ QiK QeQ Qcp QiN Qb5 Qby Qap.
Import ffi.
Import QbI QcX Qdr Qkg Qzj Qca Qbc QcC Qax Qb0f Qb0i Qb0h Qb0w Q2B Qan QcA QdU Qc4 Qdx QcG QaM Qds Qcd QaN Qaw Q5h Qeu QaC Qv6 QnD Qa0 QbJ QbQ Qgh Qa4 Qdd Qc1 Qam QiB Qrj Qb1o QFE QiY Qamr Qjn Qay Qiv QcQ QarY QiK QbKH QazR QYR QbKI Qd6 QeQ QIw QzI Qar QA7 QbA QZ Qcm Qbs QaW Qa9 QcK Qbq QaQ Qbd QwT Qb1 Qdu QoX Qig Qfd Qk4 QbP QawE QG8 Qez.
Import QZX QeJ Qb3k QtL Qep Qb3j QQr QfG Qb36 QbKJ QiG QbKK QbKL QbKM QawA Qf6 Qjs QdW QkS Qdh Qq7 QZE Qhz Qoh QBD QDK Qag Qaf Qab Q2N QWL QawB QA6 Qb4I Qas Ql7 Qa3 Qatq Qh3 Qbh QfV Qaq Qae QJ QY Qad QaH Qaa Qac QQ QG QN QT QU QaP QFF Qp2 Qoy QI9 QH7 QKc Qfp Qdy Qfh QnQ Qb2v Qb4J.
Import Qw5 QaR QaI QaA QC7 Q21 Qcj QbF QDs Q5t Qb3 QdB QSn Qn0 QbKN Qb4K Qcp Qme Qo0 QbKO QbKP QL8 QjH Qj7 Q63 QbKQ Q2A Qb9 Qn1 QXo.
Import pan_commonProps.
Import Qaz Qca QeR Qan Qb1 Qar Qfd Qig QmQ Qib Qev Qcm QnF Qk4 QeS Qys Qkt QCw Ql5 QOk Qaf QbP Qjs Qm0 QaA Qcq QaD QgU Qab Qgl Qi5.
Import Qj7 QC7 QQr Ql7 QbF.
Import Qn0 Qb7C Qb7B Qay9 QeJ QBG QaI QaR QaW Qa9 Qbq Qfh Qef QC8 Q8G QtL Qez QkS Qep Qbs QHb Qd6 QRu Qd4 QbA QjH.
Import QbIf QbId QbKF Q7g Q1u QbIe QCc QbIc QGM Qao SiteTracker QO0 QvB QaU Qa2 QqE Qly Qh0 Qbt Qb3 Qb8P QG ProtectedGlobal Qbr Qam Qiw Qjn Q3G QcQ Qa3.
Import QbKa QWM QcK Qbd QR6.
Import Qdc Qas QN QT QU QaY QaL Qlk Qa5 QjU QsU QMh Qaw QQ Qae Qad Qbb Qpm Qay QaC QQi QaB QVB QVQ QaP Qf7 QsX Qzm QTj QtX QgO QF4 QaG Qak QY Qwa QJ Qbm Qac QgM QaQ QbQ QcC QaH QgA QZ QVa Qdq QUA QWf.
Import QarN QuP Qlh QYs Qaa QzZ QSu QSe Qaq QBD Q1K Qol Q6b QarS Qoh QarT Q6Y.
Import QatG Qasp QatH Qat3 QatI QatJ QatL QatK QatR QatW QatZ Qatc Qatj QA6 QeE Qag Qatk Qat7 QatC QsL QatB QkB QatX Qato Qatp QdI Qah QwL Qdh Qhz Qzn Qb5D QL8 QfG Qb3L QdW QbKE Qcj Qbh QbME QbKb QRh Qd8 QNT Qb9.
Open Scope N_scope.
 
Theorem YfwG {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet(stop:word 64)msg fence first(hp top:word 64)(owns X:word 64->N->Prop)(lo:N):mapped s ->YwY s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X ->YbA s msg ->Yo s hp ->Yo t top ->aligned 3 top ->w2n hp<=w2n top<=w2n Yz ->Yjy s bs tx msg owns X ->Y5X s hp X ->
(forall old fresh warm,List.Forall2(YaR s bs)(block_rows++[YaF])old ->List.Forall2(YaR s tx)tx_rows fresh ->List.Forall2(YaR s msg)message_access_rows warm ->Yc1 s hp owns((old++fresh)++warm) ->forall a,Yh8 bs tx msg((old++fresh)++warm)a ->lo<=w2n a/\w2n a+8<=w2n hp) ->lo<=floor ->lo<=w2n arr+128 ->
(forall k,List.In k[strlit "bs";strlit "ts";strlit "bal_accounts";Yag false] ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->memaddrs t=memaddrs s ->be t=be s ->(forall a,lo<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a) ->YwY t bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X/\YbA t msg/\
Yjy t bs tx msg owns X/\Y5X t top X.
Proof.
intros M RC Ix H Ht Al Span Cov IxCov LkB DirB IxB Names D B Band.
assert(IxL:forall ix,FLOOKUP(globals s)(Yag false)=Some(ValWord(Yx ix)) ->YaB s hp ix ->forall b len,YZ ix b len ->lo<=w2n b).
{ pose proof RC as(_&h0&parts&records&zones&old&fresh&index&H0&_&_&_&_&_&_&Name&_&Start&Ready&_).
pose proof(YlQ s h0 hp H0 H)as E;subst h0.
intros ix Nm R b len S.
rewrite Name in Nm;injection Nm as Ea.
pose proof(Ya8 s hp hp index ix(YaQ s hp index Ready)(YaQ s hp ix R)Ea)as Ei;subst ix.
pose proof(Yt4 s hp index b len(YaQ s hp index Ready)S);lia. }
set(Y:=band_region X lo hp).
assert(RCY:YwY s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns Y).
{ destruct RC as(Tables&h0&parts&records&zones&old&fresh&index&H0&Dir&Bl&Tl&Group&Strong&Sep&Name&Width&Start&Ready&Apart&Scratch&Safe&Floor&Bound&Regions& (Heat0&DirCover) &IX).
pose proof(YlQ s h0 hp H0 H)as E;subst h0.
split;[exact Tables|exists hp,parts,records,zones,old,fresh,index].
do 17(split;[assumption|]);split;[split;[exact Heat0|]|exact IX].
intros b len P;split;[pose proof(Yu2 s hp dir parts records zones floor(proj2(proj2(proj2(proj2(proj2 Dir)))))Floor b len P);lia|split;[|left;exact(DirCover b len P)]].
exact(proj2(proj2(Ynk s hp dir parts records zones Dir b len P))). }
assert(CovY:Yjy s bs tx msg owns Y).
{ intros h old fresh warm Hh Bl Tl Wl G a At.
pose proof(YlQ s h hp Hh H)as E;subst h.
destruct(Cov hp old fresh warm Hh Bl Tl Wl G a At)as(b&len&Xb&Cb).
destruct(LkB old fresh warm Bl Tl Wl G a At)as(La&Ha).
exists a,8;split;[split;[exact La|split;[exact Ha|right;split;[reflexivity|exists b,len;exact(conj Xb Cb)]]]|].
unfold YB;lia. }
assert(IxY:Y5X s hp Y).
{ intros ix Nm R b len S;split;[exact(IxL ix Nm R b len S)|split;[|left;exact(IxCov ix Nm R b len S)]].
destruct(YaQ s hp ix R)as(Bi&Wi&Si&Ri).
exact(proj2(proj2(Ycw s hp _ _ _ _ Ri Bi Si b len S))). }
assert(KeepY:forall b len a,Y b len ->YB b len a ->memory t a=memory s a).
{ intros b len a(Lb&Hb&_)Ca;unfold YB in Ca;apply Band;lia. }
destruct(YfqW s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first hp top owns Y
M RCY Ix H Ht Al Span CovY IxY Names D B KeepY)as(RCt&Ixt&Covt&IxCt).
split;[exact(YfwC t bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X lo hp RCt)|split;[exact Ixt|split]].
- exact(YfwD t bs tx msg owns X lo hp Covt).
- exact(YfwE t top X lo hp IxCt).
Qed.
End QbMF.
Module QbMG.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import SourceSemantics Parameters.
Import QCc QIw Qdc Qas QbA Qa3 Qaq Qjn QU QaB Qad Qae QGM QY QQ QJ QQW Qcp QbQ QaU Qnm Q0h Qax QN QT.
Import extra.
Import panLang.
Import panSem panProps.
Import lemmas.
Import QN QT Qae Qad QQ Qah Qac QJ QQW Q2A Qoy Qcp Qas Qaq Qnq QaB Qhv QY QU QZ Qlx QiN QjS QeQ QcK Qbd.
Import alignment.
Import QbQ Qaz Qbs QaV Qgs Qai QfD QZ Qha Qg3.
Import words.
Import QN QT QJ Qaf QaN Qeu Qag QcG Qe6 Qfk Qc1 Qdq QbN Qbr QdJ QU QaS Qdx Qc4 ProtectedGlobal Qbv Qck Qax.
Import Parameters.
Import Qa7 Qbi Qf3 QbC QbE QfC Qay Qam QaZ Qah Qak QQ Qaa Qbz QaT Qda Qfy Qf2 Qdg QeG Qbw QaX QG Qa4 Qae Qad Qao QbL.
Import SourceSemantics.
Import Qaj QcU QeB Qbd QbQ Qd4 QaQ QaH Qdn QG Qc6 QdQ QeK QcC Qem Qav QY QU Qaw Qak Qdl Qc9 QcE QfB QaT Qbi QeL QbC Qft Qf8 QdS Qgb Qbj Qab Qam QcV Qah Qhb Qgm Qg6 Qge Qhj QfY Qhl Qg0 Qhn Qhg Qg4 Qho Qhf QgD QgL QeV QfW QgW Qan Qhu Qhw QaM Qhk Qhq Qcn QhE QhA QhB Qgi QaB QhG Qhx QcO Qg9 QdK Qay QhJ Qht Qg7 QgX QgY Qbp Qcf Qd9 Qbz Qfj Qau Qag QhM QbW QeC Qhp Qgz QbT QhY Qb2 QhR Qd7 Qhh QhV Qhc QhX QhZ QhP QeR Qfx Qcq QhL Qdw Qdp Qex Qac Qaz QfA Qff Qas Qb7 QeS Qev Qf0 QaD QbA QaW Qdc Qdy Qa3 QGa Qcm Qbq QCB QbF Qb1 Qfh Qby Qo0 Qcp QCD Qa9 QaA QaI Qae QZ QaAl Qacq QjS QZW QAJ Qbh Qaq QhF Qap Qb9f Qb9 Qb5 QdE Qk3 QbJ5 QIw QiK.
Import asm.
Import QiF QFp Qmd Qi3 Qax QfE Qcn QaS QIj Qbr QbX.
Import list.
Import alist.
Import Base.
Import QT QN QU QbU Qa2 Qbt Qbk QdL Qi7 QaP QoW Qap.
Import QZ QY QaF Qjx Qeh QaK QaJ FrameIterationWork QJ Qac QkP QaA.
Import Qc0 Qbo QQ Qag ProtectedGlobal Qae Qad Qaa Qdv Qlv Qe5 QbD.
Import Qf5 Qat QaE Qak QeU QjV QaU Qkz QkM QdH Qhy QeF Qe0 Qam Qbu Qao Qbg Qa6 Qab QhI Qe3 Qaf.
Import Qei Qki Qbn Qah Qka QkX QdZ QiX Qbe Qmo Qq3 PlacedSites.
Import Quq QrG QsH Qgk Qqe Qc7 Qa5 QcY Qbl Qum RunInvCont QsE.
Import Qfb Qot SiteEm Qs2 Qs7 Qtd Qux Qh7 Qhv.
Import Qsr Qtw Qm8 Qr0 Qtj QsF Qix Qkp QkV Qmz Qdu Qtk.
Import QoZ HandlerFam3 Qs3 CoreSites2 QsB Qtg Qnr QqR QoI QlP CoreSites3.
Import QqX QhK Qbb QhN Qtr Qau Qaw QbI QsN QcA Qbw SiteTracker.
Import Qti Qo5 QnY Qsp Qih Qrt Qio QrX Qeq QnV Qor Qkb QtO QsK QfH QeA QaZ QtB Qmg QaY QaB Qd0 QsA Ql3 Qy1 Qy9 Qoj QE6 QBS QbN QFC Qdx QcG QbL QG Qc4 Qco Qfl QH0 QEd QHw QHJ QxS Qdm QHR QIi Qzv Qya QzG Qgg Qc6 QBA QfI Qgo QbT Qjw QEf QC9 QDr QDJ QyF Qvr Qbc Qvg QvC Qe6 Qan QaT Qaj QaM Qcl Qa7 Qvu Qbj Qsa Quf QbG Qcd Qdn Qiw QdR QqF QdJ QsC Qfk QAd QmJ Qcz QDw Qeu QEH Qai Qrh QjO QfZ Qdq QfC QEu Qmn QbE QDW Qfw Qfu QbC QgP QaI QgO QxK QwY QDB Qc1 QlI QHz QFn QHD Qrx Qay Qtq Qzk QDq Qii QEo QER QHe QbB QdU Qdr Qgd QcJ Qs0 Qpb QaO QcZ Qpx QkY Qgw QbY Qmy Qd5 Qcc QAL QwH QyC Qut QyG QEa Qno Qsc Qss QAY QEV QEb QE8 Qgp QEm Qcx Qv9.
Import QA2 QA5 QEW QGv Qkw QGQ LowCells QGU QGV QGw QGB QiZ.
Import Qby QFU QG4 QFL QiV QA9 QHv Qav Qdg QeG QH6 QH1 QG2 QG5 Qo9 QmT QAB QIh QIg Qc2 QeS Qbs Qb1 Qcm Qar Qaz QgK Qbm Qfc Qkh QaV QgG QG7 QE9 Qcy Qvj Qep Qhz Qb7 Qbi Qbv Qsh QrH QAR QCi Qtx Qqq QD1 QFd Qez QsO QsG Qd8 QdW Qdh Qig Qfd QAD Qeb QDk QiQ QuU QCn Qog Qbq Qaq QiS QaW Qbd QaQ Qa9 QCP Qwt QDa Qas QaH Qb3 QH4 Qgs QfD Qha Qg3 QaN Qck Qf3 Qbz Qda Qfy Qf2 QaX Qa4 QcU QeB QbQ Qd4 QdQ QeK QcC Qem Qdl Qc9 QcE QfB QeL Qft Qf8 QdS Qgb QcV QeC Qhb Qgm Qg6 QgW Qge Qhj QfY Qhl Qg0 Qhn Qhg Qg4 Qho Qhf QgD QgL QeV QfW Qhu Qhw Qhk Qhq QhE QhA QhB Qgi Qfj QhG Qhx QcO Qg9 QdK QhJ Qht Qg7 QgX QgY Qbp Qcf Qd9 QhM QbW Qhp Qgz QhY Qb2 QhR Qd7 Qhh QhV Qhc QhX QhZ QhP QeR Qfx Qcq QhL Qdw Qdp Qex QfA Qff Qev Qf0 QaD QbA Qdc Qdy Qa3 QfV Qh3 Qf6 Qgr QcK Qkn QfX Qcs QdA Qgc Qgn Qj5 QgN QlU QdD Qu7 QbJ QH5 Qob QHA Qwr Qh2.
Import panProps.
Import finite_map alist.
Import QH3 QIF QIQ QIC QJI QKg QI5 QJT QCQ QJV QKh QJW QKr Qm2 QKz QuQ QJU QKf QKn Qmv QJG QJF QKe QiW Qjq Qik QbH Qkl Qcw QIB QeM QnP Qiy Qdk Qf4 QaC QlR QhW Qj9 Qnf QiP Qnw Qh1 QnI QlV Qlb Qlf Qd1 QbR Qir QeD Qhm Qm7 Qk8 QoE Qng QaL QfT Qdf QnN QaG QpO Qqg Qa0 QdP QcX Qn8 Qmb Qji Qfv Qpd Qo7 Qok Qp0 QpZ QqH Qp1 Qqc Qp4 QjP Qqr Qpk Qmx Qfz Qp8 Qpo Qjy QnL QoC Qp9 Qo2 Ql4 QoK Qrm Qpl Qrp QrP QrQ QrZ QqC Qoi Qkc Qj1 QmV Qld Qll QpR Qy4 Qpw QjL Qxe Qx6 QfR Qba QyB QxU Qy6 QzU QAE QIJ QIO Qx5 QIV QkU QIP QJn QKo Qj0 QiT QJY QKx Qkf Qb4 QdM QcP QgE Qfe Qc5 QcH QlW Qa8 Qfn Qhi Qnh QoL QoV QiY Qdd QmS QkR Qfs QqM QpN QAH Qp3 QpV QqW QiH QvS Quk Qvt Qew Qe8 QuT QrL QKV QKP QJ8 QAz QAg QKs QKy QoJ QJo QIR Qqj QKt Qq6 QjC QfK Qyv Qua QpB QKW QpI.
Import Parameters SourceSemantics.
Import option.
Import QJZ Qun QJf Qci QIt QIb QHC QGP QAA QHY QtQ QoM Qbf QFM QBV QBw QIa QcD Qyo QJX Qgu QnG QyL QmB QCr QGL QJD QJ3 Qwx QxA Qxk QFi QI3 QeB QdK Qq6 Qa7 QjC QpI QKX Qjg Qg1 Qlj QgM QlG QmD QmE Qjf QfU QcQ Qdi QdO Qjm Qgj QiU QhS QfF QmC Qip Ql6 QmK QeW Qg8 QkH Ql1 QmM QmN Qma Qfp Qgh QdB Qef Qnt Qeo Qk0 QgZ QjQ Qmc Qnb Qlu QjY Qlm Qjl Qiv Qol Qqh QnH QmF Qws QlD QvQ Qlh Qsb QfS QA3 Quo QDH QDY QDZ QD8 QDy QDz QK4 QrB Qxg QcO Qyl QxM Qxj QuX QGj QLd.
Import QKQ Qqp Qow QqO QlJ QKA LinRel QEp QBB QD2 QE7 LinDom.
Import QEZ QGJ QKu QLl QBu QxV QIv QoJ.
Import ZArith.
Import QxP QgC Qv4 QFq QFr QCA QGk QG9 QHK Qnq QvF QDM.
Import QdT QqK QwQ QBd QJJ QIK RmdEffect ShaEffect.
Import QLm QLe QJQ QpI QrB Qxg QcO QuQ QCl QFG QFk QpH QJH QKG Qqs QCH Qvh QFJ Qsv QtE QFx QFK QKi QIc QJ5 QFD QKH QJ4 QKI QGb QK8 QIU QvT QHI QK7 QzN QKO QKk QLn QtW QAf QLh QLp QJ0 QLw QE5 QLA QvR QLq.
Import Qun QiF Qoj Qkb QcA SiteTracker Qd0 Qkw.
Import Qdi Qph Qs1 Qmk Qnl QdO Qae QaH QlC QeP Qeo Qef QY QdR QqF Qa2 Qax Qbt Qdu.
Import Classical.
Import QJ Qao QU QA1 Qad Qaw QaZ Qi6 QdI QbB Qj0 Qeq QtW Qd0 QcA QlJ.
Import Qcd QpB QfH QeA Qan QeU Qih QnV Qmg Qak QhK Qbe QES QLr Qbd QGZ QGc QAS QlP Qax Qbr QIS QN Qa6 Qbv QJ1 QB4 QFY QKJ QFs QBQ Qay QhF QuY QtF Qbb QzJ Quw.
Import Qvl QCy Qn6 FirstDirectRows QvR Qci QmI Qar QgH.
Import QNB QJa QNf SiteTracker QaC QHZ Qds QKw QKm QKU Qab QI4.
Import QEY Qac Qcm Qbs QaR Qb9 QMj QJS Qbm QfS Qi5 QFw QHl QEg QeH Qa7 Qag QBf QMO Qw5 QQ QaB QDo QNa QAu QHH QyJ QnQ QNo QGS QOu Qa9 QjS QGl QLu QFF QIf Qp2.
Import QMU QOo.
Import QO8 QLX QJ7 QIX QIm QNV QPr QH7 QOJ Qme QNb QgU QpA QOK QPs QIu QtH Qah QOY Ql5 Qo0 Qkt QaP QQf QPx QPg QPd Qt6 Qd4 QaQ QcC QaW Quo QQj QKR QsD QQy QCX QEX QDL QQE Qjq QzE QNH QOR QBg QxL QazQ QO9 Qas Qae Qd6 Qxm QzO Qsq QkZ QaD.
Import Qc0 Qaq QaI Qfh Ql7 Qbo Qbh Qbq QaH QbF QaA QY QZ QiK QeQ Qcp QiN Qb5 Qby Qap.
Import ffi.
Import QbI QcX Qdr Qkg Qzj Qca Qbc QcC Qax Qb0f Qb0i Qb0h Qb0w Q2B Qan QcA QdU Qc4 Qdx QcG QaM Qds Qcd QaN Qaw Q5h Qeu QaC Qv6 QnD Qa0 QbJ QbQ Qgh Qa4 Qdd Qc1 Qam QiB Qrj Qb1o QFE QiY Qamr Qjn Qay Qiv QcQ QarY QiK QbKH QazR QYR QbKI Qd6 QeQ QIw QzI Qar QA7 QbA QZ Qcm Qbs QaW Qa9 QcK Qbq QaQ Qbd QwT Qb1 Qdu QoX Qig Qfd Qk4 QbP QawE QG8 Qez.
Import QZX QeJ Qb3k QtL Qep Qb3j QQr QfG Qb36 QbKJ QiG QbKK QbKL QbKM QawA Qf6 Qjs QdW QkS Qdh Qq7 QZE Qhz Qoh QBD QDK Qag Qaf Qab Q2N QWL QawB QA6 Qb4I Qas Ql7 Qa3 Qatq Qh3 Qbh QfV Qaq Qae QJ QY Qad QaH Qaa Qac QQ QG QN QT QU QaP QFF Qp2 Qoy QI9 QH7 QKc Qfp Qdy Qfh QnQ Qb2v Qb4J.
Import Qw5 QaR QaI QaA QC7 Q21 Qcj QbF QDs Q5t Qb3 QdB QSn Qn0 QbKN Qb4K Qcp Qme Qo0 QbKO QbKP QL8 QjH Qj7 Q63 QbKQ Q2A Qb9 Qn1 QXo.
Import pan_commonProps.
Import Qca QeR Qan Qb1 Qar Qfd Qig QmQ Qib Qev Qcm QnF Qk4 QeS Qys Qkt QCw Ql5 QOk Qaf QbP Qjs Qm0 Qcq QaD QgU Qab Qgl Qi5.
Import Qj7 QC7 QQr Ql7 QbF.
Import Qn0 Qb7C Qb7B Qay9 QeJ QBG Qfh Qef QC8 Q8G QtL Qez QkS Qep Qbs QHb QRu Qd4 QbA QjH.
Import QbIf QbId QbKF Q7g Q1u QbIe QCc QbIc QGM Qao SiteTracker QO0 QvB QaU Qa2 QqE Qly Qh0 Qbt Qb3 Qb8P QG ProtectedGlobal Qbr Qam Qiw Qjn Q3G QcQ.
Import QbKa QWM Qb9 QR6.
Import QN QT QU QaY QaL Qlk Qa5 QjU QsU QMh Qaw QQ Qpm Qay QaC QQi QaB QVB QVQ QaP Qf7 QsX Qzm QTj QtX QgO QF4 QaG Qak QY Qwa QJ Qbm Qac QgM QbQ QcC QaH QgA QZ QVa Qdq QUA QWf.
Import QarN QuP Qlh QYs Qaa QzZ QSu QSe QBD Q1K Qol Q6b QarS Qoh QarT Q6Y.
Import QatG Qasp QatH Qat3 QatI QatJ QatL QatK QatR QatW QatZ Qatc Qatj QA6 QeE Qag Qatk Qat7 QatC QsL QatB QkB QatX Qato Qatp QdI Qah QwL Qdh Qhz Qzn Qb5D QL8 QfG Qb3L QdW QbKE Qcj QbME QbKb Qd8 QgJ Qaz Qbb Qk2 QaA Qbd QcK Qa9 Qaq Qas QaI QaQ Qae Qa3 Qdc Qbq QaW Qad QbMF QqS Qd6 Qbh QRh QaR.
Open Scope N_scope.
 
Lemma YWM {F}(s:state 64 F)(bs tx msg fence first hp:word 64)owns old fresh warm:Y7 s bs tx msg fence first owns ->owns(n2w 88)(w2n bs+80-88) ->Yo s hp ->Yc1 s hp owns((old++fresh)++warm) ->forall a,Yh8 bs tx msg((old++fresh)++warm)a ->w2n bs<=w2n a/\w2n a+8<=w2n hp.
Proof.
intros RT Pre H G a At.
pose proof RT as(h&os&fs&ws&Ptr&_&Lim&L1&L2&L3&L4&L5&_).
pose proof(YlQ s h hp Ptr H)as E;subst h.
unfold Yh8 in At;destruct At as[C|[C|[C|(r&b&len&I&Seg&C)]]];unfold YB in C;try lia.
destruct(proj1 G r I)as(R&Ap).
pose proof(Yet6 s hp r bs b len R Seg(Ap _ _ b len Pre Seg))as Lb.
destruct R as(Bi&Wi&Si&Ri).
destruct(Ycw s hp _ _ _ _ Ri Bi Si b len Seg)as(_&_&Hb).
lia.
Qed.
End QbMG.
Module QbMH.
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
Import QT QN Qaa QJ QY0 QlJ QqJ QwG Qa9a QuX.
Import words alignment.
Import panSem.
Import SourceSemantics Parameters.
Import QCc QIw Qdc Qas QbA Qa3 Qaq Qjn QU QaB Qad Qae QGM QY QQ QJ QQW Qcp QbQ QaU Qnm Q0h Qax QN QT.
Import lemmas.
Import QN QT Qae Qad QQ Qah Qac QJ QQW Q2A Qoy Qcp Qas Qaq Qnq QaB Qhv QY QU QZ Qlx QiN QjS QeQ QcK Qbd.
Import alignment.
Import QbQ Qaz Qbs QaV Qgs Qai QfD QZ Qha Qg3.
Import QN QT QJ Qaf QaN Qeu Qag QcG Qe6 Qfk Qc1 Qdq QbN Qbr QdJ QU QaS Qdx Qc4 ProtectedGlobal Qbv Qck Qax.
Import Parameters.
Import Qa7 Qbi Qf3 QbC QbE QfC Qay Qam QaZ Qah Qak QQ Qaa Qbz QaT Qda Qfy Qf2 Qdg QeG Qbw QaX QG Qa4 Qae Qad Qao QbL.
Import SourceSemantics.
Import Qaj QcU QeB Qbd QbQ Qd4 QaQ QaH Qdn QG Qc6 QdQ QeK QcC Qem Qav QY QU Qaw Qak Qdl Qc9 QcE QfB QaT Qbi QeL QbC Qft Qf8 QdS Qgb Qbj Qab Qam QcV Qah Qhb Qgm Qg6 Qge Qhj QfY Qhl Qg0 Qhn Qhg Qg4 Qho Qhf QgD QgL QeV QfW QgW Qan Qhu Qhw QaM Qhk Qhq Qcn QhE QhA QhB Qgi QaB QhG Qhx QcO Qg9 QdK Qay QhJ Qht Qg7 QgX QgY Qbp Qcf Qd9 Qbz Qfj Qau Qag QhM QbW QeC Qhp Qgz QbT QhY Qb2 QhR Qd7 Qhh QhV Qhc QhX QhZ QhP QeR Qfx Qcq QhL Qdw Qdp Qex Qac Qaz QfA Qff Qas Qb7 QeS Qev Qf0 QaD QbA QaW Qdc Qdy Qa3 QGa Qcm Qbq QCB QbF Qb1 Qfh Qby Qo0 Qcp QCD Qa9 QaA QaI Qae QZ QaAl Qacq QjS QZW QAJ Qbh Qaq QhF Qap Qb9f Qb9 Qb5 QdE Qk3 QbJ5 QIw QiK.
Import asm.
Import QiF QFp Qmd Qi3 Qax QfE Qcn QaS QIj Qbr QbX.
Import list.
Import alist.
Import Base.
Import QT QN QU QbU Qa2 Qbt Qbk QdL Qi7 QaP QoW Qap.
Import QZ QY QaF Qjx Qeh QaK QaJ FrameIterationWork QJ Qac QkP QaA.
Import Qc0 Qbo QQ Qag ProtectedGlobal Qae Qad Qaa Qdv Qlv Qe5 QbD.
Import Qf5 Qat QaE Qak QeU QjV QaU Qkz QkM QdH Qhy QeF Qe0 Qam Qbu Qao Qbg Qa6 Qab QhI Qe3 Qaf.
Import Qei Qki Qbn Qah Qka QkX QdZ QiX Qbe Qmo Qq3 PlacedSites.
Import Quq QrG QsH Qgk Qqe Qc7 Qa5 QcY Qbl Qum RunInvCont QsE.
Import Qfb Qot SiteEm Qs2 Qs7 Qtd Qux Qh7 Qhv.
Import Qsr Qtw Qm8 Qr0 Qtj QsF Qix Qkp QkV Qmz Qdu Qtk.
Import QoZ HandlerFam3 Qs3 CoreSites2 QsB Qtg Qnr QqR QoI QlP CoreSites3.
Import QqX QhK Qbb QhN Qtr Qau Qaw QbI QsN QcA Qbw SiteTracker.
Import Qti Qo5 QnY Qsp Qih Qrt Qio QrX Qeq QnV Qor Qkb QtO QsK QfH QeA QaZ QtB Qmg QaY QaB Qd0 QsA Ql3 Qy1 Qy9 Qoj QE6 QBS QbN QFC Qdx QcG QbL QG Qc4 Qco Qfl QH0 QEd QHw QHJ QxS Qdm QHR QIi Qzv Qya QzG Qgg Qc6 QBA QfI Qgo QbT Qjw QEf QC9 QDr QDJ QyF Qvr Qbc Qvg QvC Qe6 Qan QaT Qaj QaM Qcl Qa7 Qvu Qbj Qsa Quf QbG Qcd Qdn Qiw QdR QqF QdJ QsC Qfk QAd QmJ Qcz QDw Qeu QEH Qai Qrh QjO QfZ Qdq QfC QEu Qmn QbE QDW Qfw Qfu QbC QgP QaI QgO QxK QwY QDB Qc1 QlI QHz QFn QHD Qrx Qay Qtq Qzk QDq Qii QEo QER QHe QbB QdU Qdr Qgd QcJ Qs0 Qpb QaO QcZ Qpx QkY Qgw QbY Qmy Qd5 Qcc QAL QwH QyC Qut QyG QEa Qno Qsc Qss QAY QEV QEb QE8 Qgp QEm Qcx Qv9.
Import QA2 QA5 QEW QGv Qkw QGQ LowCells QGU QGV QGw QGB QiZ.
Import Qby QFU QG4 QFL QiV QA9 QHv Qav Qdg QeG QH6 QH1 QG2 QG5 Qo9 QmT QAB QIh QIg Qc2 QeS Qbs Qb1 Qcm Qar Qaz QgK Qbm Qfc Qkh QaV QgG QG7 QE9 Qcy Qvj Qep Qhz Qb7 Qbi Qbv Qsh QrH QAR QCi Qtx Qqq QD1 QFd Qez QsO QsG Qd8 QdW Qdh Qig Qfd QAD Qeb QDk QiQ QuU QCn Qog Qbq Qaq QiS QaW Qbd QaQ Qa9 QCP Qwt QDa Qas QaH Qb3 QH4 Qgs QfD Qha Qg3 QaN Qck Qf3 Qbz Qda Qfy Qf2 QaX Qa4 QcU QeB QbQ Qd4 QdQ QeK QcC Qem Qdl Qc9 QcE QfB QeL Qft Qf8 QdS Qgb QcV QeC Qhb Qgm Qg6 QgW Qge Qhj QfY Qhl Qg0 Qhn Qhg Qg4 Qho Qhf QgD QgL QeV QfW Qhu Qhw Qhk Qhq QhE QhA QhB Qgi Qfj QhG Qhx QcO Qg9 QdK QhJ Qht Qg7 QgX QgY Qbp Qcf Qd9 QhM QbW Qhp Qgz QhY Qb2 QhR Qd7 Qhh QhV Qhc QhX QhZ QhP QeR Qfx Qcq QhL Qdw Qdp Qex QfA Qff Qev Qf0 QaD QbA Qdc Qdy Qa3 QfV Qh3 Qf6 Qgr QcK Qkn QfX Qcs QdA Qgc Qgn Qj5 QgN QlU QdD Qu7 QbJ QH5 Qob QHA Qwr Qh2.
Import panProps.
Import finite_map alist.
Import QH3 QIF QIQ QIC QJI QKg QI5 QJT QCQ QJV QKh QJW QKr Qm2 QKz QuQ QJU QKf QKn Qmv QJG QJF QKe QiW Qjq Qik QbH Qkl Qcw QIB QeM QnP Qiy Qdk Qf4 QaC QlR QhW Qj9 Qnf QiP Qnw Qh1 QnI QlV Qlb Qlf Qd1 QbR Qir QeD Qhm Qm7 Qk8 QoE Qng QaL QfT Qdf QnN QaG QpO Qqg Qa0 QdP QcX Qn8 Qmb Qji Qfv Qpd Qo7 Qok Qp0 QpZ QqH Qp1 Qqc Qp4 QjP Qqr Qpk Qmx Qfz Qp8 Qpo Qjy QnL QoC Qp9 Qo2 Ql4 QoK Qrm Qpl Qrp QrP QrQ QrZ QqC Qoi Qkc Qj1 QmV Qld Qll QpR Qy4 Qpw QjL Qxe Qx6 QfR Qba QyB QxU Qy6 QzU QAE QIJ QIO Qx5 QIV QkU QIP QJn QKo Qj0 QiT QJY QKx Qkf Qb4 QdM QcP QgE Qfe Qc5 QcH QlW Qa8 Qfn Qhi Qnh QoL QoV QiY Qdd QmS QkR Qfs QqM QpN QAH Qp3 QpV QqW QiH QvS Quk Qvt Qew Qe8 QuT QrL QKV QKP QJ8 QAz QAg QKs QKy QoJ QJo QIR Qqj QKt Qq6 QjC QfK Qyv Qua QpB QKW QpI.
Import Parameters SourceSemantics.
Import option.
Import QJZ Qun QJf Qci QIt QIb QHC QGP QAA QHY QtQ QoM Qbf QFM QBV QBw QIa QcD Qyo QJX Qgu QnG QyL QmB QCr QGL QJD QJ3 Qwx QxA Qxk QFi QI3 QeB QdK Qq6 Qa7 QjC QpI QKX Qjg Qg1 Qlj QgM QlG QmD QmE Qjf QfU QcQ Qdi QdO Qjm Qgj QiU QhS QfF QmC Qip Ql6 QmK QeW Qg8 QkH Ql1 QmM QmN Qma Qfp Qgh QdB Qef Qnt Qeo Qk0 QgZ QjQ Qmc Qnb Qlu QjY Qlm Qjl Qiv Qol Qqh QnH QmF Qws QlD QvQ Qlh Qsb QfS QA3 Quo QDH QDY QDZ QD8 QDy QDz QK4 QrB Qxg QcO Qyl QxM Qxj QuX QGj QLd.
Import QKQ Qqp Qow QqO QlJ QKA LinRel QEp QBB QD2 QE7 LinDom.
Import QEZ QGJ QKu QLl QBu QxV QIv QoJ.
Import ZArith.
Import QxP QgC Qv4 QFq QFr QCA QGk QG9 QHK Qnq QvF QDM.
Import QdT QqK QwQ QBd QJJ QIK RmdEffect ShaEffect.
Import QLm QLe QJQ QpI QrB Qxg QcO QuQ QCl QFG QFk QpH QJH QKG Qqs QCH Qvh QFJ Qsv QtE QFx QFK QKi QIc QJ5 QFD QKH QJ4 QKI QGb QK8 QIU QvT QHI QK7 QzN QKO QKk QLn QtW QAf QLh QLp QJ0 QLw QE5 QLA QvR QLq.
Import Qun QiF Qoj Qkb QcA SiteTracker Qd0 Qkw.
Import Qdi Qph Qs1 Qmk Qnl QdO Qae QaH QlC QeP Qeo Qef QY QdR QqF Qa2 Qax Qbt Qdu.
Import Classical.
Import Qao QA1 QaZ Qi6 QdI QbB Qj0 Qeq QtW Qd0 QlJ.
Import QpB QfH QeA QeU Qih QnV Qmg Qak QhK Qbe QES QLr QGZ QGc QAS QlP Qbr QIS Qa6 Qbv QJ1 QB4 QFY QKJ QFs QBQ QhF QuY QtF Qbb QzJ Quw.
Import Qvl QCy Qn6 FirstDirectRows QvR Qci QmI QgH.
Import QNB QJa QNf SiteTracker QHZ QKw QKm QKU QI4.
Import QEY.
Import QMj QJS Qbm QfS Qi5 QFw QHl QEg QeH Qa7 QBf QMO QaB QDo QNa QAu QHH QyJ QNo QGS QOu QjS QGl QLu QIf.
Import QMU QOo.
Import QO8 QLX QJ7 QIX QIm QNV QPr QOJ QNb QgU QpA QOK QPs QIu QtH Qah QOY Ql5 Qkt QQf QPx QPg QPd Qt6 Qd4 Quo QQj QKR QsD QQy QCX QEX QDL QQE Qjq QzE QNH QOR QBg QxL QazQ QO9 Qxm QzO Qsq QkZ QaD.
Import Qc0.
Import Qbo.
Import QiN Qb5 Qby Qap QbI QcX Qdr Qkg Qzj Qca Qbc QcC Qax Qb0f Qb0i Qb0h Qb0w Q2B Qan QcA QdU Qc4 Qdx QcG QaM Qds Qcd QaN Qaw Q5h Qeu QaC Qv6 QnD Qa0 QbJ QbQ Qgh Qa4 Qdd Qc1 Qam QiB Qrj Qb1o QFE QiY Qamr Qjn Qay Qiv QcQ QarY QiK QbKH QazR QYR QbKI Qd6 QeQ QIw QzI Qar QA7 QbA QZ Qcm Qbs QaW Qa9 QcK Qbq QaQ Qbd QwT Qb1 Qdu QoX Qig Qfd Qk4 QbP QawE QG8 Qez.
Import QZX QeJ Qb3k QtL Qep Qb3j QQr QfG Qb36 QbKJ QiG QbKK QbKL QbKM QawA Qf6 Qjs QdW QkS Qdh Qq7 QZE Qhz Qoh QBD QDK Qag Qaf Qab Q2N QWL QawB QA6 Qb4I Qas Ql7 Qa3 Qatq Qh3 Qbh QfV Qaq Qae QJ QY Qad QaH Qaa Qac QQ QG QN QT QU QaP QFF Qp2 Qoy QI9 QH7 QKc Qfp Qdy Qfh QnQ Qb2v Qb4J.
Import Qw5 QaR QaI QaA QC7 Q21 Qcj QbF QDs Q5t Qb3 QdB QSn Qn0 QbKN Qb4K Qcp Qme Qo0 QbKO QbKP QL8 QjH Qj7 Q63 QbKQ Q2A Qb9 Qn1 QXo.
Import pan_commonProps.
Import Qaz Qca QeR Qan Qez Qb1 Qar Qfd Qig Qcj Qb9 Qas QbA QmQ Qib Qep QkB Qev Qcm QnF Qk4 QeS Qys QaQ Qkt QCw Ql5 QOk Qaa Qaf QaH QaP QbQ QbP Qjs QdW Qdh Qm0 Qd8 QaA QY QT QU Qcq QZ QaD QgU QQ Qab Qbs Qgl Qac QJ Qi5 QaI QN Qaq Qae Qad Qbh Qa9 Qbd Qbq QcK Qdc QaW Qa3 QaR Qn0 QkS Qj7 QC7 QQr Qhz Qzn QeJ QtL QRu Qd6 Ql7 QbF QHb.
Import QL8 QjH Qo3 QwG QqJ QaU.
Open Scope N_scope.
Example warm_cannot_raise_evm:primitive_evm_error_free(primitive_evm_safe_callee 11)(Yi guestFn_warm_address)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma YfwH {F}:@YDO F(Yi guestFn_warm_address).
Proof. exact(Ykm _(YjV 11)_ warm_cannot_raise_evm). Qed.
 
Lemma YfwI {F}(s t:state 64 F)o:code s=Yh ->evaluate(Yi guestFn_warm_address,s)=(o,t) ->Yaf o ->exists ret,o=Some(panSem.Return ret).
Proof.
intros C E Fin;destruct o as[res|];cbn in Fin;[|contradiction].
destruct res;cbn in Fin;try contradiction.
all:lazymatch goal with|E:evaluate(_,_)=(Some(panSem.Return ?w),_)|-_=>exists w;reflexivity|E:evaluate(_,_)=(Some(Exception ?g ?x),_)|-_=>subst g;destruct(YfwH s t x C E)end.
Qed.
End QbMH.
Module QbMI.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import SourceSemantics Parameters.
Import QCc QIw Qdc Qas QbA Qa3 Qaq Qjn QU QaB Qad Qae QGM QY QQ QJ QQW Qcp QbQ QaU Qnm Q0h Qax QN QT.
Import extra.
Import panLang.
Import panSem panProps.
Import lemmas.
Import QN QT Qae Qad QQ Qah Qac QJ QQW Q2A Qoy Qcp Qas Qaq Qnq QaB Qhv QY QU QZ Qlx QiN QjS QeQ QcK Qbd.
Import alignment.
Import QbQ Qaz Qbs QaV Qgs Qai QfD QZ Qha Qg3.
Import words.
Import QN QT QJ Qaf QaN Qeu Qag QcG Qe6 Qfk Qc1 Qdq QbN Qbr QdJ QU QaS Qdx Qc4 ProtectedGlobal Qbv Qck Qax.
Import Parameters.
Import Qa7 Qbi Qf3 QbC QbE QfC Qay Qam QaZ Qah Qak QQ Qaa Qbz QaT Qda Qfy Qf2 Qdg QeG Qbw QaX QG Qa4 Qae Qad Qao QbL.
Import SourceSemantics.
Import Qaj QcU QeB Qbd QbQ Qd4 QaQ QaH Qdn QG Qc6 QdQ QeK QcC Qem Qav QY QU Qaw Qak Qdl Qc9 QcE QfB QaT Qbi QeL QbC Qft Qf8 QdS Qgb Qbj Qab Qam QcV Qah Qhb Qgm Qg6 Qge Qhj QfY Qhl Qg0 Qhn Qhg Qg4 Qho Qhf QgD QgL QeV QfW QgW Qan Qhu Qhw QaM Qhk Qhq Qcn QhE QhA QhB Qgi QaB QhG Qhx QcO Qg9 QdK Qay QhJ Qht Qg7 QgX QgY Qbp Qcf Qd9 Qbz Qfj Qau Qag QhM QbW QeC Qhp Qgz QbT QhY Qb2 QhR Qd7 Qhh QhV Qhc QhX QhZ QhP QeR Qfx Qcq QhL Qdw Qdp Qex Qac Qaz QfA Qff Qas Qb7 QeS Qev Qf0 QaD QbA QaW Qdc Qdy Qa3 QGa Qcm Qbq QCB QbF Qb1 Qfh Qby Qo0 Qcp QCD Qa9 QaA QaI Qae QZ QaAl Qacq QjS QZW QAJ Qbh Qaq QhF Qap Qb9f Qb9 Qb5 QdE Qk3 QbJ5 QIw QiK.
Import asm.
Import QiF QFp Qmd Qi3 Qax QfE Qcn QaS QIj Qbr QbX.
Import list.
Import alist.
Import Base.
Import QT QN QU QbU Qa2 Qbt Qbk QdL Qi7 QaP QoW Qap.
Import QZ QY QaF Qjx Qeh QaK QaJ FrameIterationWork QJ Qac QkP QaA.
Import Qc0 Qbo QQ Qag ProtectedGlobal Qae Qad Qaa Qdv Qlv Qe5 QbD.
Import Qf5 Qat QaE Qak QeU QjV QaU Qkz QkM QdH Qhy QeF Qe0 Qam Qbu Qao Qbg Qa6 Qab QhI Qe3 Qaf.
Import Qei Qki Qbn Qah Qka QkX QdZ QiX Qbe Qmo Qq3 PlacedSites.
Import Quq QrG QsH Qgk Qqe Qc7 Qa5 QcY Qbl Qum RunInvCont QsE.
Import Qfb Qot SiteEm Qs2 Qs7 Qtd Qux Qh7 Qhv.
Import Qsr Qtw Qm8 Qr0 Qtj QsF Qix Qkp QkV Qmz Qdu Qtk.
Import QoZ HandlerFam3 Qs3 CoreSites2 QsB Qtg Qnr QqR QoI QlP CoreSites3.
Import QqX QhK Qbb QhN Qtr Qau Qaw QbI QsN QcA Qbw SiteTracker.
Import Qti Qo5 QnY Qsp Qih Qrt Qio QrX Qeq QnV Qor Qkb QtO QsK QfH QeA QaZ QtB Qmg QaY QaB Qd0 QsA Ql3 Qy1 Qy9 Qoj QE6 QBS QbN QFC Qdx QcG QbL QG Qc4 Qco Qfl QH0 QEd QHw QHJ QxS Qdm QHR QIi Qzv Qya QzG Qgg Qc6 QBA QfI Qgo QbT Qjw QEf QC9 QDr QDJ QyF Qvr Qbc Qvg QvC Qe6 Qan QaT Qaj QaM Qcl Qa7 Qvu Qbj Qsa Quf QbG Qcd Qdn Qiw QdR QqF QdJ QsC Qfk QAd QmJ Qcz QDw Qeu QEH Qai Qrh QjO QfZ Qdq QfC QEu Qmn QbE QDW Qfw Qfu QbC QgP QaI QgO QxK QwY QDB Qc1 QlI QHz QFn QHD Qrx Qay Qtq Qzk QDq Qii QEo QER QHe QbB QdU Qdr Qgd QcJ Qs0 Qpb QaO QcZ Qpx QkY Qgw QbY Qmy Qd5 Qcc QAL QwH QyC Qut QyG QEa Qno Qsc Qss QAY QEV QEb QE8 Qgp QEm Qcx Qv9.
Import QA2 QA5 QEW QGv Qkw QGQ LowCells QGU QGV QGw QGB QiZ.
Import Qby QFU QG4 QFL QiV QA9 QHv Qav Qdg QeG QH6 QH1 QG2 QG5 Qo9 QmT QAB QIh QIg Qc2 QeS Qbs Qb1 Qcm Qar Qaz QgK Qbm Qfc Qkh QaV QgG QG7 QE9 Qcy Qvj Qep Qhz Qb7 Qbi Qbv Qsh QrH QAR QCi Qtx Qqq QD1 QFd Qez QsO QsG Qd8 QdW Qdh Qig Qfd QAD Qeb QDk QiQ QuU QCn Qog Qbq Qaq QiS QaW Qbd QaQ Qa9 QCP Qwt QDa Qas QaH Qb3 QH4 Qgs QfD Qha Qg3 QaN Qck Qf3 Qbz Qda Qfy Qf2 QaX Qa4 QcU QeB QbQ Qd4 QdQ QeK QcC Qem Qdl Qc9 QcE QfB QeL Qft Qf8 QdS Qgb QcV QeC Qhb Qgm Qg6 QgW Qge Qhj QfY Qhl Qg0 Qhn Qhg Qg4 Qho Qhf QgD QgL QeV QfW Qhu Qhw Qhk Qhq QhE QhA QhB Qgi Qfj QhG Qhx QcO Qg9 QdK QhJ Qht Qg7 QgX QgY Qbp Qcf Qd9 QhM QbW Qhp Qgz QhY Qb2 QhR Qd7 Qhh QhV Qhc QhX QhZ QhP QeR Qfx Qcq QhL Qdw Qdp Qex QfA Qff Qev Qf0 QaD QbA Qdc Qdy Qa3 QfV Qh3 Qf6 Qgr QcK Qkn QfX Qcs QdA Qgc Qgn Qj5 QgN QlU QdD Qu7 QbJ QH5 Qob QHA Qwr Qh2.
Import panProps.
Import finite_map alist.
Import QH3 QIF QIQ QIC QJI QKg QI5 QJT QCQ QJV QKh QJW QKr Qm2 QKz QuQ QJU QKf QKn Qmv QJG QJF QKe QiW Qjq Qik QbH Qkl Qcw QIB QeM QnP Qiy Qdk Qf4 QaC QlR QhW Qj9 Qnf QiP Qnw Qh1 QnI QlV Qlb Qlf Qd1 QbR Qir QeD Qhm Qm7 Qk8 QoE Qng QaL QfT Qdf QnN QaG QpO Qqg Qa0 QdP QcX Qn8 Qmb Qji Qfv Qpd Qo7 Qok Qp0 QpZ QqH Qp1 Qqc Qp4 QjP Qqr Qpk Qmx Qfz Qp8 Qpo Qjy QnL QoC Qp9 Qo2 Ql4 QoK Qrm Qpl Qrp QrP QrQ QrZ QqC Qoi Qkc Qj1 QmV Qld Qll QpR Qy4 Qpw QjL Qxe Qx6 QfR Qba QyB QxU Qy6 QzU QAE QIJ QIO Qx5 QIV QkU QIP QJn QKo Qj0 QiT QJY QKx Qkf Qb4 QdM QcP QgE Qfe Qc5 QcH QlW Qa8 Qfn Qhi Qnh QoL QoV QiY Qdd QmS QkR Qfs QqM QpN QAH Qp3 QpV QqW QiH QvS Quk Qvt Qew Qe8 QuT QrL QKV QKP QJ8 QAz QAg QKs QKy QoJ QJo QIR Qqj QKt Qq6 QjC QfK Qyv Qua QpB QKW QpI.
Import Parameters SourceSemantics.
Import option.
Import QJZ Qun QJf Qci QIt QIb QHC QGP QAA QHY QtQ QoM Qbf QFM QBV QBw QIa QcD Qyo QJX Qgu QnG QyL QmB QCr QGL QJD QJ3 Qwx QxA Qxk QFi QI3 QeB QdK Qq6 Qa7 QjC QpI QKX Qjg Qg1 Qlj QgM QlG QmD QmE Qjf QfU QcQ Qdi QdO Qjm Qgj QiU QhS QfF QmC Qip Ql6 QmK QeW Qg8 QkH Ql1 QmM QmN Qma Qfp Qgh QdB Qef Qnt Qeo Qk0 QgZ QjQ Qmc Qnb Qlu QjY Qlm Qjl Qiv Qol Qqh QnH QmF Qws QlD QvQ Qlh Qsb QfS QA3 Quo QDH QDY QDZ QD8 QDy QDz QK4 QrB Qxg QcO Qyl QxM Qxj QuX QGj QLd.
Import QKQ Qqp Qow QqO QlJ QKA LinRel QEp QBB QD2 QE7 LinDom.
Import QEZ QGJ QKu QLl QBu QxV QIv QoJ.
Import ZArith.
Import QxP QgC Qv4 QFq QFr QCA QGk QG9 QHK Qnq QvF QDM.
Import QdT QqK QwQ QBd QJJ QIK RmdEffect ShaEffect.
Import QLm QLe QJQ QpI QrB Qxg QcO QuQ QCl QFG QFk QpH QJH QKG Qqs QCH Qvh QFJ Qsv QtE QFx QFK QKi QIc QJ5 QFD QKH QJ4 QKI QGb QK8 QIU QvT QHI QK7 QzN QKO QKk QLn QtW QAf QLh QLp QJ0 QLw QE5 QLA QvR QLq.
Import Qun QiF Qoj Qkb QcA SiteTracker Qd0 Qkw.
Import Qdi Qph Qs1 Qmk Qnl QdO Qae QaH QlC QeP Qeo Qef QY QdR QqF Qa2 Qax Qbt Qdu.
Import Classical.
Import QJ Qao QU QA1 Qad Qaw QaZ Qi6 QdI QbB Qj0 Qeq QtW Qd0 QcA QlJ.
Import Qcd QpB QfH QeA Qan QeU Qih QnV Qmg Qak QhK Qbe QES QLr Qbd QGZ QGc QAS QlP Qax Qbr QIS QN Qa6 Qbv QJ1 QB4 QFY QKJ QFs QBQ Qay QhF QuY QtF Qbb QzJ Quw.
Import Qvl QCy Qn6 FirstDirectRows QvR Qci QmI Qar QgH.
Import QNB QJa QNf SiteTracker QaC QHZ Qds QKw QKm QKU Qab QI4.
Import QEY Qac Qcm Qbs QaR Qb9 QMj QJS Qbm QfS Qi5 QFw QHl QEg QeH Qa7 Qag QBf QMO Qw5 QQ QaB QDo QNa QAu QHH QyJ QnQ QNo QGS QOu Qa9 QjS QGl QLu QFF QIf Qp2.
Import QMU QOo.
Import QO8 QLX QJ7 QIX QIm QNV QPr QH7 QOJ Qme QNb QgU QpA QOK QPs QIu QtH Qah QOY Ql5 Qo0 Qkt QaP QQf QPx QPg QPd Qt6 Qd4 QaQ QcC QaW Quo QQj QKR QsD QQy QCX QEX QDL QQE Qjq QzE QNH QOR QBg QxL QazQ QO9 Qas Qae Qd6 Qxm QzO Qsq QkZ QaD.
Import Qc0 Qaq QaI Qfh Ql7 Qbo Qbh Qbq QaH QbF QaA QY QZ QiK QeQ Qcp QiN Qb5 Qby Qap.
Import ffi.
Import QbI QcX Qdr Qkg Qzj Qca Qbc QcC Qax Qb0f Qb0i Qb0h Qb0w Q2B Qan QcA QdU Qc4 Qdx QcG QaM Qds Qcd QaN Qaw Q5h Qeu QaC Qv6 QnD Qa0 QbJ QbQ Qgh Qa4 Qdd Qc1 Qam QiB Qrj Qb1o QFE QiY Qamr Qjn Qay Qiv QcQ QarY QiK QbKH QazR QYR QbKI Qd6 QeQ QIw QzI Qar QA7 QbA QZ Qcm Qbs QaW Qa9 QcK Qbq QaQ Qbd QwT Qb1 Qdu QoX Qig Qfd Qk4 QbP QawE QG8 Qez.
Import QZX QeJ Qb3k QtL Qep Qb3j QQr QfG Qb36 QbKJ QiG QbKK QbKL QbKM QawA Qf6 Qjs QdW QkS Qdh Qq7 QZE Qhz Qoh QBD QDK Qag Qaf Qab Q2N QWL QawB QA6 Qb4I Qas Ql7 Qa3 Qatq Qh3 Qbh QfV Qaq Qae QJ QY Qad QaH Qaa Qac QQ QG QN QT QU QaP QFF Qp2 Qoy QI9 QH7 QKc Qfp Qdy Qfh QnQ Qb2v Qb4J.
Import Qw5 QaR QaI QaA QC7 Q21 Qcj QbF QDs Q5t Qb3 QdB QSn Qn0 QbKN Qb4K Qcp Qme Qo0 QbKO QbKP QL8 QjH Qj7 Q63 QbKQ Q2A Qb9 Qn1 QXo.
Import pan_commonProps.
Import Qaz Qca QeR Qan Qar Qfd Qig QmQ Qib QkB Qev QnF Qk4 QeS Qys Qkt QCw Ql5 QOk Qaa Qaf QbP Qjs QdW Qm0 Qd8 Qcq QaD QgU Qab Qgl Qac Qi5.
Import Qj7 QC7 QQr Qhz Qzn Ql7 QbF.
Import Qn0 Qb7C Qb7B Qay9 QeJ QBG Qdh QaQ QbQ QaW Qa9 Qae QaP QaH Qef Qad QzZ Qoh QC8 Q8G QtL Qez QkS Qep QHb Qd6 QRu Qd4 QbA QfG Qb3L.
Import QbIf QbId QbKF Q7g Q1u QbIe QCc QbIc QGM SiteTracker QO0 QvB Qa2 QqE Qly Qh0 Qbt Qb8P QG Qag ProtectedGlobal Qbr Qam Qiw Qjn Q3G QcQ QJ QbKE.
Import QWM QL8 Qbd Qb9 Qbh QR6.
Import Qdc Qas Qfh Qc0 QbKb QbKH QaR QM3 Qcp QjH Qn1 Qcj.
Import QT QN QU QkK QqD QQ QIY QFV Qa0 QaZ QlQ Qqj Qec QLE QnG Qfi QyX QoA Qo8 Qsg QbH QsR QbR Qqd Qoe QcB Qat QaE QbM QaY Qaw QeY Qak QaG QaL Qa5 QjU QpU.
Import QhO QY Qiy Qau Qhi Qio QaO QfN Qwx QxA QbMH Q63 QYR QZ QbKf QbMD Qky QaU QQD QaA Qa3 QfV Qh3 Qb3 Qcm Qbs Qf6 Qeb Qbq Qb1 Qgr QcK QiS Qkn QfX Qao Qco Qcs QdA Qcn Qcz Qcy Qj5 QgN QFI QsV QiQ QOW QI7 Qgc Qgn QacJ Qi0 Qga Qaq QhF Qap QRh QbKa QaI Qb5 QiK Qby.
Open Scope N_scope.
Lemma YfwJ {F}(s:state 64 F)(msg:word 64)wl:List.Forall2(YaR s msg)QaA.message_access_rows wl ->exists w1,List.In w1 wl/\Yj s msg 152=Word(Yx w1) /\Yau w1=20.
Proof.
intros W;unfold QaA.message_access_rows in W;inversion W as[|x y l l' R1 W'];subst.
exists y;split;[left;reflexivity|split;[exact(proj2(proj1 R1))|exact(proj1(proj2 R1))]].
Qed.
 
Lemma YfwK {F}(s t:state 64 F)(child:word 64)ret:mapped s ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord child) ->evaluate(Yi guestFn_warm_address,s)=(Some(panSem.Return ret),t) ->exists tab,Yj s child 168=Word tab.
Proof.
intros M Ev Run.
destruct warm_address_facts as(Bd&Tset).
rewrite Bd in Run.
pose proof(fun Hf=>YaD _ _ s t ret Hf Run)as RS;destruct(RS eq_refl)as(u&Call&Rt).
destruct(call_none _ _ s u Call)as(b&ls&rt&v&z&En&Body&Eu).
destruct(Ydl s(strlit "htab_set")_ b ls rt _ _ _ 0%nat(strlit "t")
(panLang.Load One(Op asm.Add[Var Global(strlit "ev");panLang.Const(n2w 168)]))(proj1 M)En Tset eq_refl eq_refl)as(tab&_&Etab&_).
exists tab;exact(YeeL s _ child 168 tab Ev Etab).
Qed.
 
Lemma YfwL {F}(s t:state 64 F)(child:word 64)ret bs pl rows n bo arr tx log builder msg fence first:mapped s ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord child) ->evaluate(Yi guestFn_warm_address,s)=(Some(panSem.Return ret),t) ->Yup s bs pl rows n bo arr tx log builder msg fence first child ->exists r,Yj s msg 152=Word(Yx r) /\Yj s child 168=Word(Yx r) /\Yau r<=24/\
forall hp,Yo s hp ->YaP s hp r.
Proof.
intros M Ev Run(RM& (L168&_) &W152&_).
destruct(YfwK s t child ret M Ev Run)as(tab&Wt).
destruct W152 as(h1&r&G152&Tr1).
assert(Et:tab=Yx r).
{ unfold Yaa in L168;unfold Yj in Wt,G152;rewrite Wt,G152 in L168;exact L168. }
subst tab.
destruct RM as(h0&old&fresh&warm&H0&_&_&_&_&_&_&_&_&_&_&_&Wl&G&_&_).
destruct(YfwJ s msg warm Wl)as(w1&Iw&Ew1&Bw).
assert(Iw':List.In w1((old++fresh)++warm))by(apply in_or_app;right;exact Iw).
assert(Aw:Yx w1=Yx r)by(rewrite G152 in Ew1;injection Ew1 as Ea;exact(eq_sym Ea)).
pose proof(Ya8 s h0 h1 w1 r(proj1(proj1 G w1 Iw'))(proj1 Tr1)Aw)as Ew;subst w1.
exists r;split;[exact G152|split;[exact Wt|split]].
- rewrite Bw;lia.
- intros hp H;pose proof(YlQ s hp h0 H H0)as E;subst hp.
exact(conj(proj1(proj1 G r Iw'))(proj2 Tr1)).
Qed.
End QbMI.
Module QbMJ.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import SourceSemantics Parameters.
Import QCc QIw Qdc Qas QbA Qa3 Qaq Qjn QU QaB Qad Qae QGM QY QQ QJ QQW Qcp QbQ QaU Qnm Q0h Qax QN QT.
Import extra.
Import panLang.
Import panSem panProps.
Import lemmas.
Import QN QT Qae Qad QQ Qah Qac QJ QQW Q2A Qoy Qcp Qas Qaq Qnq QaB Qhv QY QU QZ Qlx QiN QjS QeQ QcK Qbd.
Import alignment.
Import QbQ Qaz Qbs QaV Qgs Qai QfD QZ Qha Qg3.
Import words.
Import QN QT QJ Qaf QaN Qeu Qag QcG Qe6 Qfk Qc1 Qdq QbN Qbr QdJ QU QaS Qdx Qc4 ProtectedGlobal Qbv Qck Qax.
Import Parameters.
Import Qa7 Qbi Qf3 QbC QbE QfC Qay Qam QaZ Qah Qak QQ Qaa Qbz QaT Qda Qfy Qf2 Qdg QeG Qbw QaX QG Qa4 Qae Qad Qao QbL.
Import SourceSemantics.
Import Qaj QcU QeB Qbd QbQ Qd4 QaQ QaH Qdn QG Qc6 QdQ QeK QcC Qem Qav QY QU Qaw Qak Qdl Qc9 QcE QfB QaT Qbi QeL QbC Qft Qf8 QdS Qgb Qbj Qab Qam QcV Qah Qhb Qgm Qg6 Qge Qhj QfY Qhl Qg0 Qhn Qhg Qg4 Qho Qhf QgD QgL QeV QfW QgW Qan Qhu Qhw QaM Qhk Qhq Qcn QhE QhA QhB Qgi QaB QhG Qhx QcO Qg9 QdK Qay QhJ Qht Qg7 QgX QgY Qbp Qcf Qd9 Qbz Qfj Qau Qag QhM QbW QeC Qhp Qgz QbT QhY Qb2 QhR Qd7 Qhh QhV Qhc QhX QhZ QhP QeR Qfx Qcq QhL Qdw Qdp Qex Qac Qaz QfA Qff Qas Qb7 QeS Qev Qf0 QaD QbA QaW Qdc Qdy Qa3 QGa Qcm Qbq QCB QbF Qb1 Qfh Qby Qo0 Qcp QCD Qa9 QaA QaI Qae QZ QaAl Qacq QjS QZW QAJ Qbh Qaq QhF Qap Qb9f Qb9 Qb5 QdE Qk3 QbJ5 QIw QiK.
Import asm.
Import QiF QFp Qmd Qi3 Qax QfE Qcn QaS QIj Qbr QbX.
Import list.
Import alist.
Import Base.
Import QT QN QU QbU Qa2 Qbt Qbk QdL Qi7 QaP QoW Qap.
Import QZ QY QaF Qjx Qeh QaK QaJ FrameIterationWork QJ Qac QkP QaA.
Import Qc0 Qbo QQ Qag ProtectedGlobal Qae Qad Qaa Qdv Qlv Qe5 QbD.
Import Qf5 Qat QaE Qak QeU QjV QaU Qkz QkM QdH Qhy QeF Qe0 Qam Qbu Qao Qbg Qa6 Qab QhI Qe3 Qaf.
Import Qei Qki Qbn Qah Qka QkX QdZ QiX Qbe Qmo Qq3 PlacedSites.
Import Quq QrG QsH Qgk Qqe Qc7 Qa5 QcY Qbl Qum RunInvCont QsE.
Import Qfb Qot SiteEm Qs2 Qs7 Qtd Qux Qh7 Qhv.
Import Qsr Qtw Qm8 Qr0 Qtj QsF Qix Qkp QkV Qmz Qdu Qtk.
Import QoZ HandlerFam3 Qs3 CoreSites2 QsB Qtg Qnr QqR QoI QlP CoreSites3.
Import QqX QhK Qbb QhN Qtr Qau Qaw QbI QsN QcA Qbw SiteTracker.
Import Qti Qo5 QnY Qsp Qih Qrt Qio QrX Qeq QnV Qor Qkb QtO QsK QfH QeA QaZ QtB Qmg QaY QaB Qd0 QsA Ql3 Qy1 Qy9 Qoj QE6 QBS QbN QFC Qdx QcG QbL QG Qc4 Qco Qfl QH0 QEd QHw QHJ QxS Qdm QHR QIi Qzv Qya QzG Qgg Qc6 QBA QfI Qgo QbT Qjw QEf QC9 QDr QDJ QyF Qvr Qbc Qvg QvC Qe6 Qan QaT Qaj QaM Qcl Qa7 Qvu Qbj Qsa Quf QbG Qcd Qdn Qiw QdR QqF QdJ QsC Qfk QAd QmJ Qcz QDw Qeu QEH Qai Qrh QjO QfZ Qdq QfC QEu Qmn QbE QDW Qfw Qfu QbC QgP QaI QgO QxK QwY QDB Qc1 QlI QHz QFn QHD Qrx Qay Qtq Qzk QDq Qii QEo QER QHe QbB QdU Qdr Qgd QcJ Qs0 Qpb QaO QcZ Qpx QkY Qgw QbY Qmy Qd5 Qcc QAL QwH QyC Qut QyG QEa Qno Qsc Qss QAY QEV QEb QE8 Qgp QEm Qcx Qv9.
Import QA2 QA5 QEW QGv Qkw QGQ LowCells QGU QGV QGw QGB QiZ.
Import Qby QFU QG4 QFL QiV QA9 QHv Qav Qdg QeG QH6 QH1 QG2 QG5 Qo9 QmT QAB QIh QIg Qc2 QeS Qbs Qb1 Qcm Qar Qaz QgK Qbm Qfc Qkh QaV QgG QG7 QE9 Qcy Qvj Qep Qhz Qb7 Qbi Qbv Qsh QrH QAR QCi Qtx Qqq QD1 QFd Qez QsO QsG Qd8 QdW Qdh Qig Qfd QAD Qeb QDk QiQ QuU QCn Qog Qbq Qaq QiS QaW Qbd QaQ Qa9 QCP Qwt QDa Qas QaH Qb3 QH4 Qgs QfD Qha Qg3 QaN Qck Qf3 Qbz Qda Qfy Qf2 QaX Qa4 QcU QeB QbQ Qd4 QdQ QeK QcC Qem Qdl Qc9 QcE QfB QeL Qft Qf8 QdS Qgb QcV QeC Qhb Qgm Qg6 QgW Qge Qhj QfY Qhl Qg0 Qhn Qhg Qg4 Qho Qhf QgD QgL QeV QfW Qhu Qhw Qhk Qhq QhE QhA QhB Qgi Qfj QhG Qhx QcO Qg9 QdK QhJ Qht Qg7 QgX QgY Qbp Qcf Qd9 QhM QbW Qhp Qgz QhY Qb2 QhR Qd7 Qhh QhV Qhc QhX QhZ QhP QeR Qfx Qcq QhL Qdw Qdp Qex QfA Qff Qev Qf0 QaD QbA Qdc Qdy Qa3 QfV Qh3 Qf6 Qgr QcK Qkn QfX Qcs QdA Qgc Qgn Qj5 QgN QlU QdD Qu7 QbJ QH5 Qob QHA Qwr Qh2.
Import panProps.
Import finite_map alist.
Import QH3 QIF QIQ QIC QJI QKg QI5 QJT QCQ QJV QKh QJW QKr Qm2 QKz QuQ QJU QKf QKn Qmv QJG QJF QKe QiW Qjq Qik QbH Qkl Qcw QIB QeM QnP Qiy Qdk Qf4 QaC QlR QhW Qj9 Qnf QiP Qnw Qh1 QnI QlV Qlb Qlf Qd1 QbR Qir QeD Qhm Qm7 Qk8 QoE Qng QaL QfT Qdf QnN QaG QpO Qqg Qa0 QdP QcX Qn8 Qmb Qji Qfv Qpd Qo7 Qok Qp0 QpZ QqH Qp1 Qqc Qp4 QjP Qqr Qpk Qmx Qfz Qp8 Qpo Qjy QnL QoC Qp9 Qo2 Ql4 QoK Qrm Qpl Qrp QrP QrQ QrZ QqC Qoi Qkc Qj1 QmV Qld Qll QpR Qy4 Qpw QjL Qxe Qx6 QfR Qba QyB QxU Qy6 QzU QAE QIJ QIO Qx5 QIV QkU QIP QJn QKo Qj0 QiT QJY QKx Qkf Qb4 QdM QcP QgE Qfe Qc5 QcH QlW Qa8 Qfn Qhi Qnh QoL QoV QiY Qdd QmS QkR Qfs QqM QpN QAH Qp3 QpV QqW QiH QvS Quk Qvt Qew Qe8 QuT QrL QKV QKP QJ8 QAz QAg QKs QKy QoJ QJo QIR Qqj QKt Qq6 QjC QfK Qyv Qua QpB QKW QpI.
Import Parameters SourceSemantics.
Import option.
Import QJZ Qun QJf Qci QIt QIb QHC QGP QAA QHY QtQ QoM Qbf QFM QBV QBw QIa QcD Qyo QJX Qgu QnG QyL QmB QCr QGL QJD QJ3 Qwx QxA Qxk QFi QI3 QeB QdK Qq6 Qa7 QjC QpI QKX Qjg Qg1 Qlj QgM QlG QmD QmE Qjf QfU QcQ Qdi QdO Qjm Qgj QiU QhS QfF QmC Qip Ql6 QmK QeW Qg8 QkH Ql1 QmM QmN Qma Qfp Qgh QdB Qef Qnt Qeo Qk0 QgZ QjQ Qmc Qnb Qlu QjY Qlm Qjl Qiv Qol Qqh QnH QmF Qws QlD QvQ Qlh Qsb QfS QA3 Quo QDH QDY QDZ QD8 QDy QDz QK4 QrB Qxg QcO Qyl QxM Qxj QuX QGj QLd.
Import QKQ Qqp Qow QqO QlJ QKA LinRel QEp QBB QD2 QE7 LinDom.
Import QEZ QGJ QKu QLl QBu QxV QIv QoJ.
Import ZArith.
Import QxP QgC Qv4 QFq QFr QCA QGk QG9 QHK Qnq QvF QDM.
Import QdT QqK QwQ QBd QJJ QIK RmdEffect ShaEffect.
Import QLm QLe QJQ QpI QrB Qxg QcO QuQ QCl QFG QFk QpH QJH QKG Qqs QCH Qvh QFJ Qsv QtE QFx QFK QKi QIc QJ5 QFD QKH QJ4 QKI QGb QK8 QIU QvT QHI QK7 QzN QKO QKk QLn QtW QAf QLh QLp QJ0 QLw QE5 QLA QvR QLq.
Import Qun QiF Qoj Qkb QcA SiteTracker Qd0 Qkw.
Import Qdi Qph Qs1 Qmk Qnl QdO Qae QaH QlC QeP Qeo Qef QY QdR QqF Qa2 Qax Qbt Qdu.
Import Classical.
Import QJ Qao QU QA1 Qad Qaw QaZ Qi6 QdI QbB Qj0 Qeq QtW Qd0 QcA QlJ.
Import Qcd QpB QfH QeA Qan QeU Qih QnV Qmg Qak QhK Qbe QES QLr Qbd QGZ QGc QAS QlP Qax Qbr QIS QN Qa6 Qbv QJ1 QB4 QFY QKJ QFs QBQ Qay QhF QuY QtF Qbb QzJ Quw.
Import Qvl QCy Qn6 FirstDirectRows QvR Qci QmI Qar QgH.
Import QNB QJa QNf SiteTracker QaC QHZ Qds QKw QKm QKU Qab QI4.
Import QEY Qac Qcm Qbs QaR Qb9 QMj QJS Qbm QfS Qi5 QFw QHl QEg QeH Qa7 Qag QBf QMO Qw5 QQ QaB QDo QNa QAu QHH QyJ QnQ QNo QGS QOu Qa9 QjS QGl QLu QFF QIf Qp2.
Import QMU QOo.
Import QO8 QLX QJ7 QIX QIm QNV QPr QH7 QOJ Qme QNb QgU QpA QOK QPs QIu QtH Qah QOY Ql5 Qo0 Qkt QaP QQf QPx QPg QPd Qt6 Qd4 QaQ QcC QaW Quo QQj QKR QsD QQy QCX QEX QDL QQE Qjq QzE QNH QOR QBg QxL QazQ QO9 Qas Qae Qd6 Qxm QzO Qsq QkZ QaD.
Import Qc0 Qaq QaI Qfh Ql7 Qbo Qbh Qbq QaH QbF QaA QY QZ QiK QeQ Qcp QiN Qb5 Qby Qap.
Import ffi.
Import QbI QcX Qdr Qkg Qzj Qca Qbc QcC Qax Qb0f Qb0i Qb0h Qb0w Q2B Qan QcA QdU Qc4 Qdx QcG QaM Qds Qcd QaN Qaw Q5h Qeu QaC Qv6 QnD Qa0 QbJ QbQ Qgh Qa4 Qdd Qc1 Qam QiB Qrj Qb1o QFE QiY Qamr Qjn Qay Qiv QcQ QarY QiK QbKH QazR QYR QbKI Qd6 QeQ QIw QzI Qar QA7 QbA QZ Qcm Qbs QaW Qa9 QcK Qbq QaQ Qbd QwT Qb1 Qdu QoX Qig Qfd Qk4 QbP QawE QG8 Qez.
Import QZX QeJ Qb3k QtL Qep Qb3j QQr QfG Qb36 QbKJ QiG QbKK QbKL QbKM QawA Qf6 Qjs QdW QkS Qdh Qq7 QZE Qhz Qoh QBD QDK Qag Qaf Qab Q2N QWL QawB QA6 Qb4I Qas Ql7 Qa3 Qatq Qh3 Qbh QfV Qaq Qae QJ QY Qad QaH Qaa Qac QQ QG QN QT QU QaP QFF Qp2 Qoy QI9 QH7 QKc Qfp Qdy Qfh QnQ Qb2v Qb4J.
Import Qw5 QaR QaI QaA QC7 Q21 Qcj QbF QDs Q5t Qb3 QdB QSn Qn0 QbKN Qb4K Qcp Qme Qo0 QbKO QbKP QL8 QjH Qj7 Q63 QbKQ Q2A Qb9 Qn1 QXo.
Import pan_commonProps.
Import Qaz Qca QeR Qan Qar Qfd Qig QmQ Qib QkB Qev QnF Qk4 QeS Qys Qkt QCw Ql5 QOk Qaa Qaf QbP Qjs QdW Qm0 Qd8 Qcq QaD QgU Qab Qgl Qac Qi5.
Import Qj7 QC7 QQr Qhz Qzn Ql7 QbF.
Import Qn0 Qb7C Qb7B Qay9 QeJ QBG Qdh QaQ QbQ QaW Qa9 Qae QaP QaH Qef Qad QzZ Qoh QC8 Q8G QtL Qez QkS Qep QHb Qd6 QRu Qd4 QbA QfG Qb3L.
Import QbIf QbId QbKF Q7g Q1u QbIe QCc QbIc QGM SiteTracker QO0 QvB Qa2 QqE Qly Qh0 Qbt Qb8P QG Qag ProtectedGlobal Qbr Qam Qiw Qjn Q3G QcQ QJ QbKE.
Import QWM QL8 Qbd Qb9 Qbh QR6.
Import Qdc Qas Qfh Qc0 QbKb QbKH QaR QM3 Qcp QjH Qn1 Qcj.
Import QT QN QU QkK QqD QQ QIY QFV Qa0 QaZ QlQ Qqj Qec QLE QnG Qfi QyX QoA Qo8 Qsg QbH QsR QbR Qqd Qoe QcB Qat QaE QbM QaY Qaw QeY Qak QaG QaL Qa5 QjU QpU.
Import QhO QY Qiy Qau Qhi Qio QaO QfN Qwx QxA Q63 QYR QZ QbKf QbMD Qky QaU QQD QaA Qa3 QfV Qh3 Qb3 Qcm Qbs Qf6 Qeb Qbq Qb1 Qgr QcK QiS Qkn QfX Qao Qco Qcs QdA Qcn Qcz Qcy Qj5 QgN QFI QsV QiQ QOW QI7 Qgc Qgn QacJ Qi0 Qga Qaq QhF Qap QRh QbKa QaI Qb5 QiK Qby QbMI QbMH.
Open Scope N_scope.
 
Lemma YfwM {F}(s t:state 64 F)ret:mapped s ->evaluate(Yi guestFn_warm_address,s)=(Some(panSem.Return ret),t) ->exists key,Ya s(strlit "addr")key.
Proof.
intros M Run.
destruct warm_address_facts as(Bd&Tset).
rewrite Bd in Run.
pose proof(fun Hf=>YaD _ _ s t ret Hf Run)as RS;destruct(RS eq_refl)as(u&Call&Rt).
destruct(call_none _ _ s u Call)as(b&ls&rt&v&z&En&Body&Eu).
destruct(Ydl s(strlit "htab_set")_ b ls rt _ _ _ 1%nat(strlit "key")(Var Local(strlit "addr"))(proj1 M)En Tset eq_refl eq_refl)as(kw&_&Ek&_).
exists kw;cbn[eval lookup_kvar]in Ek;unfold Ya;exact Ek.
Qed.
 
End QbMJ.
Module QbMK.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QbI3 QbHj QVw QbI4 QbHi QtK QbQ QbI5 Q6O QGM Qbe Qae Qad QmI Qd0 QG Qaa Qaf QJ Qao SiteTracker QbEA Qeq QU Qax Qbj Qci QDb QDC Q2B QQ QN QT Qab Qav Qaj.
Import extra.
Import Qay QbI6 QbI9 QCc QbI8 QcA QbIA QbIU Qjn QbA Qas Qaq Qiv Qa3 QbIW QbIX QbIY Q9n QbIZ QcD QgI QdN QhC Qah Qac Qbn Qbg QbI Qbt QbIa QqG QrE QCM Qag Qcc Qdy QZ QbU Q1p QpQ QbIb QIw Qcp QQW QY Qdc Q9E QbIz QbJ0 QbJ1 QbJ7 QdK QbJc QbJf QbJ9 QbJT QbJU QbJV QbJW QbJY QaU QNw Qan Qkc QfE Qmd Qqs Qdx Qfl QaS QyG Q18 QbJa.
Import words.
Import lemmas.
Import asm.
Import Parameters.
Import QG QJ Qax Qbj Qaf QN QT Qad Qaw Qay QU Qab QdA Qfu Qam QbI QCl QaZ Qbw Qb14.
Import alignment.
Import QahH QaX QayM Qb1A QSY QFk QbC Qcl QaT QAA QcV QFD QaKi QayJ Qb1D QFG Qb1F Qb1G Qmg Qb1H Qb1I Qb1B Qb1C QbJd QbJe Qb1J QGb QFK Qb1E QdK QjC QdR QayI QCl QyG Qnq Qo3 Qkx QwG.
Import QNw QN QT QJ Qaf Qao Qaa Qad QbX Qab QvR QbEA QaCv SiteTracker QuQ Qam QbEG QYa QbEH Qae QZ Qci QU QY.
Import QDb QDC Qhv Qeq Qm7 QBu QQ Qj0 Qap QE5 QayB QbEK QbE0 QaO QaL QbL QgC Qd0 Qaw Qc1 QcA Qdx Qeu QcG Qc4 QaS Qalg Qax Qbj Q18 Qj1 Qqs QG QcU Qan Qaj Qkc Qcd Qmd QfE QdN QhC QpQ Qah QaU Qbn QbJR QbJS QbJ8 QbJ9 QAL Qbt QbJg QbJf QbJT QbJU.
Open Scope N_scope.
 
Theorem YfwN {F}(start en:state 64 F)cell ws:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Ykx en ->YaJ(w2n cell+8)(globals en) ->w2n YG<=w2n cell ->w2n ws+640<=w2n cell ->
(forall p z,reached Ykx en p z ->FLOOKUP(globals z)Yhy=Some(ValWord ws)) ->forall out t,evaluate(Ykx,en)=(out,t) ->YaX out ->memory t cell=memory en cell.
Proof.
intros M Base Full Floor Low WsLe Keep out t Run Good.
pose proof(YP _ _(proj1 M)_ _ Full)as C.
eapply(YfoK start en cell M Base Full Floor Low).
- intros q f args pre body loc ret rr fin Pending Lex Call Entry Eval Flow.
destruct(classic(f=strlit "rlp_encode_list_header"))as[->|Other].
+exact(YfoM en _ _ _ _ _ _ _ _ _ C Floor Lex Call Entry Eval Flow).
+destruct(classic(f=strlit "rlp_encode_bytes"))as[->|OtherBytes].
*exact(YfoO en _ _ _ _ _ _ _ _ _ C Floor Lex Call Entry Eval Flow).
*destruct(classic(f=strlit "rlp_encode_word"))as[->|OtherWord].
-- exact(YfoQ en _ _ _ _ _ _ _ _ _ C Floor Lex Call Entry Eval Flow).
-- destruct(classic(f=strlit "rlp_put_u256"))as[->|OtherScalar].
++exact(YfoS en _ _ _ _ _ _ _ _ _ C Floor Lex Call Entry Eval Flow).
++assert(Id:f=strlit "secp256k1_recover").
{ unfold YfoJ in Pending;repeat rewrite Bool.orb_true_iff in Pending;repeat rewrite bool_decide_spec in Pending;tauto. }
subst f;exact(Yfoh start en pre fin q args body loc ret rr cell ws M Full Floor WsLe Keep Lex Call Entry Eval Flow).
- exact Run.
- exact Good.
Qed.
End QbMK.
Module QbML.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Parameters.
Import QaI QaA Qb5 Qby Qaq QaR Qas QaW QaQ QY Qa3 Qbh Qcm Qbs QbF.
Open Scope N_scope.
Theorem YfwO {F}(s:state 64 F)bs tx msg fence first owns child:Y7 s bs tx msg fence first owns ->owns(n2w 88)(w2n bs+80-88) ->Ybg s child msg ->forall off,off=168 \/off=176 ->w2n bs+80<=w2n(Yaa(memory s)child off).
Proof.
intros(h&old&fresh&warm&H&Al&Limit&Bs&Tx&Fence&Msg&Top&Bg&Tg&Block&Tr&Warm&Group&Unique&Bounds)Low(Ac&St).
inversion Warm as[|? ? ? ? Ba Tail];subst;inversion Tail as[|? ? ? ? Bb End];subst;inversion End;subst.
destruct Ba as((_&Sa) &_),Bb as((_&Sb) &_).
cbn[record_offset]in Sa,Sb.
lazymatch type of Group with Yc1 _ _ _ ?all=>assert(Bound:forall r,List.In r all ->w2n bs+80<=w2n(Yx r))end.
{ intros r Mem;destruct(proj1 Group r Mem)as((Base&_) &Apart).
specialize(Apart _ _ _ _ Low(or_introl(conj eq_refl eq_refl))).
unfold YV in Apart;change(w2n(n2w 88:word 64))with 88 in Apart;assert(88<=sourceBase)by(vm_compute;discriminate);lia. }
intros off[->| ->];[rewrite Ac|rewrite St];unfold Yaa;unfold Yj in Sa,Sb;[rewrite Sa|rewrite Sb];cbn[theWord];apply Bound;apply in_or_app;right;cbn;auto.
Qed.
Corollary YfwP {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first child:Yao s bs pl rows n bo arr tx log builder msg fence first ->Ybg s child msg ->forall off,off=168 \/off=176 ->w2n bs+80<=w2n(Yaa(memory s)child off).
Proof.
intros Tables Links;apply(YfwO s bs tx msg fence first(YS bs pl rows n bo arr tx log builder fence first)child Tables);[|exact Links].
left;left;right;right;right;right;right;split;reflexivity.
Qed.
End QbML.
Module QbMM.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QYO Qbg QZ QaF Qac Qaa Qad QQB QaU Q9h QqG QgI Qbe Qah QcD Qdj Qn3 QdN Qbu QQ7 Qbn QbY Qap Qd5 QaG QaL Qak QY QU Qcc Qag QJ Qao Qaf Qab QQ Qbt QG QN QT QbX Qdd QcY Qam Qb3C QOv Qn1 QeJ QfG QaR Qic QfJ Qaq Qga QBc QrE QVq Qb3E QcR QdT Qb0I Qjn QbP Qg2 Qa2 Qae QbA Qa9 QJs QJx Qt4 Qb3F Qb3G Qb3H Qb3J Qbb QiI QbF.
Import Base.
Import words.
Import Qhm QaO QaN Qab QbEL.
Import Qmw Qao Qag ProtectedGlobal Qbr Qbp Qbe QcD QG Qad Qaw Qyk QdA QU QjF Qac QQ Qaj Qaf.
Import QN QT Qam Qa2 Qfu QaeX Qbm QaB Qae QZ Qaa QJ QbI.
Import alignment.
Import QHU Q18.
Open Scope N_scope.
Example recovery_names_checked:forallb(fun key=>call_global_check key(preserves_key key 8)Ykx)dispatch_names=true.
Proof. vm_compute;reflexivity. Qed.
 
Lemma YfwQ {F}(e t:state 64 F)o:code e=Yh ->evaluate(Ykx,e)=(o,t) ->forall key,List.In key dispatch_names ->FLOOKUP(globals t)key=FLOOKUP(globals e)key.
Proof.
intros C Run key I.
pose proof(proj1(forallb_forall _ _)recovery_names_checked key I)as Check;cbv beta in Check.
exact(YbI key _(Ybx key 8)Ykx Check e t o C Run).
Qed.
Import QcK Qbd Qbs QbQ Qaz QaV Qgs Qai QfD QZ Qha Qg3.
Import QN QT QJ Qaf QaN Qeu Qag QcG Qe6 Qfk Qc1 Qdq QbN Qbr QdJ QU QaS Qdx Qc4 ProtectedGlobal Qbv Qck Qax.
Import Parameters.
Import Qa7 Qbi Qf3 QbC QbE QfC Qay Qam QaZ Qah Qak QQ Qaa Qbz QaT Qda Qfy Qf2 Qdg QeG Qbw QaX QG Qa4 Qae Qad Qao QbL.
Import SourceSemantics.
Import Qab Qaj QcU QeB Qbd QbQ Qd4 QaQ QaH Qdn QZ Qbj QG Qc6 QdQ QeK QcC Qem.
Import lemmas.
Import Qav QU Qaw Qak Qdl Qc9 QcE QfB QaT Qbi QeL QbC Qft Qf8 QdS Qgb Qbj Qab Qam QcV Qah Qhb Qgm Qg6 Qge Qhj QfY Qhl Qg0 Qhn Qhg Qg4 Qho Qhf QgD QgL QeV QfW QgW Qan Qhu Qhw QaM Qhk Qhq Qcn QhE QhA QhB Qgi QaB QhG Qhx QcO Qg9 QdK Qay QhJ Qht Qg7 QgX QgY Qbp Qcf Qd9 Qbz Qfj Qau Qag QhM QbW QeC Qhp Qgz QbT QhY Qb2 QhR Qd7 Qhh QhV Qhc QhX QhZ QhP QeR Qfx Qcq QhL Qdw Qdp Qex Qac Qaz QfA Qff Qas Qb7 QeS Qev Qf0 QaD QbA QaW Qdc Qdy Qa3 QGa Qcm QCB Qa9 Qb1.
Import Qc0 Qaq QaI Qfh Ql7 Qbo Qbh Qbq QaH QbF QaA QY QZ QiK QeQ Qcp QiN Qb5 Qby Qap.
Import panSem.
Import QCc QIw Qdc Qas QbA Qa3 Qaq Qjn QU QaB Qad Qae QGM QY QQ QJ QQW Qcp QbQ QaU Qnm Q0h Qax QN QT.
Import extra.
Import QN QT Qad QQ Qah Qac QJ QQW Q2A Qoy Qas Qnq QaB Qhv QY QU Qlx QiN QeQ Qbs Qfh Qby Qo0 Qcp QCD Qa9 QaA QaI Qae QZ QaAl Qacq QjS QZW QAJ Qbh Qaq QhF Qap Qb9f Qb9 Qb5 QdE Qk3 QbJ5 QIw QiK.
Import asm.
Import QiF QFp Qmd Qi3 Qax QfE Qcn QaS QIj Qbr QbX.
Import list.
Import alist.
Import QT QN QU QbU Qa2 Qbt Qbk QdL Qi7 QaP QoW Qap.
Import QZ QY QaF Qjx Qeh QaK QaJ FrameIterationWork QJ Qac QkP QaA.
Import Qc0 Qbo QQ Qag ProtectedGlobal Qae Qad Qaa Qdv Qlv Qe5 QbD.
Import Qf5 Qat QaE Qak QeU QjV QaU Qkz QkM QdH Qhy QeF Qe0 Qam Qbu Qao Qbg Qa6 Qab QhI Qe3 Qaf.
Import Qei Qki Qbn Qah Qka QkX QdZ QiX Qbe Qmo Qq3 PlacedSites.
Import Quq QrG QsH Qgk Qqe Qc7 Qa5 QcY Qbl Qum RunInvCont QsE.
Import Qfb Qot SiteEm Qs2 Qs7 Qtd Qux Qh7 Qhv.
Import Qsr Qtw Qm8 Qr0 Qtj QsF Qix Qkp QkV Qmz Qdu Qtk.
Import QoZ HandlerFam3 Qs3 CoreSites2 QsB Qtg Qnr QqR QoI QlP CoreSites3.
Import QqX QhK Qbb QhN Qtr Qau Qaw QbI QsN QcA Qbw SiteTracker.
Import Qti Qo5 QnY Qsp Qih Qrt Qio QrX Qeq QnV Qor Qkb QtO QsK QfH QeA QaZ QtB Qmg QaY QaB Qd0 QsA Ql3 Qy1 Qy9 Qoj QE6 QBS QbN QFC Qdx QcG QbL QG Qc4 Qco Qfl QH0 QEd QHw QHJ QxS Qdm QHR QIi Qzv Qya QzG Qgg Qc6 QBA QfI Qgo QbT Qjw QEf QC9 QDr QDJ QyF Qvr Qbc Qvg QvC Qe6 Qan QaT Qaj QaM Qcl Qa7 Qvu Qbj Qsa Quf QbG Qcd Qdn Qiw QdR QqF QdJ QsC Qfk QAd QmJ Qcz QDw Qeu QEH Qai Qrh QjO QfZ Qdq QfC QEu Qmn QbE QDW Qfw Qfu QbC QgP QaI QgO QxK QwY QDB Qc1 QlI QHz QFn QHD Qrx Qay Qtq Qzk QDq Qii QEo QER QHe QbB QdU Qdr Qgd QcJ Qs0 Qpb QaO QcZ Qpx QkY Qgw QbY Qmy Qd5 Qcc QAL QwH QyC Qut QyG QEa Qno Qsc Qss QAY QEV QEb QE8 Qgp QEm Qcx Qv9.
Import QA2 QA5 QEW QGv Qkw QGQ LowCells QGU QGV QGw QGB QiZ.
Import Qby QFU QG4 QFL QiV QA9 QHv Qav Qdg QeG QH6 QH1 QG2 QG5 Qo9 QmT QAB QIh QIg Qc2 QeS Qbs Qb1 Qcm Qar Qaz QgK Qbm Qfc Qkh QaV QgG QG7 QE9 Qcy Qvj Qep Qhz Qb7 Qbi Qbv Qsh QrH QAR QCi Qtx Qqq QD1 QFd Qez QsO QsG Qd8 QdW Qdh Qig Qfd QAD Qeb QDk QiQ QuU QCn Qog Qbq Qaq QiS QaW Qbd QaQ Qa9 QCP Qwt QDa Qas QaH Qb3 QH4 Qgs QfD Qha Qg3 QaN Qck Qf3 Qbz Qda Qfy Qf2 QaX Qa4 QcU QeB QbQ Qd4 QdQ QeK QcC Qem Qdl Qc9 QcE QfB QeL Qft Qf8 QdS Qgb QcV QeC Qhb Qgm Qg6 QgW Qge Qhj QfY Qhl Qg0 Qhn Qhg Qg4 Qho Qhf QgD QgL QeV QfW Qhu Qhw Qhk Qhq QhE QhA QhB Qgi Qfj QhG Qhx QcO Qg9 QdK QhJ Qht Qg7 QgX QgY Qbp Qcf Qd9 QhM QbW Qhp Qgz QhY Qb2 QhR Qd7 Qhh QhV Qhc QhX QhZ QhP QeR Qfx Qcq QhL Qdw Qdp Qex QfA Qff Qev Qf0 QaD QbA Qdc Qdy Qa3 QfV Qh3 Qf6 Qgr QcK Qkn QfX Qcs QdA Qgc Qgn Qj5 QgN QlU QdD Qu7 QbJ QH5 Qob QHA Qwr Qh2.
Import panProps.
Import finite_map alist.
Import QH3 QIF QIQ QIC QJI QKg QI5 QJT QCQ QJV QKh QJW QKr Qm2 QKz QuQ QJU QKf QKn Qmv QJG QJF QKe QiW Qjq Qik QbH Qkl Qcw QIB QeM QnP Qiy Qdk Qf4 QaC QlR QhW Qj9 Qnf QiP Qnw Qh1 QnI QlV Qlb Qlf Qd1 QbR Qir QeD Qhm Qm7 Qk8 QoE Qng QaL QfT Qdf QnN QaG QpO Qqg Qa0 QdP QcX Qn8 Qmb Qji Qfv Qpd Qo7 Qok Qp0 QpZ QqH Qp1 Qqc Qp4 QjP Qqr Qpk Qmx Qfz Qp8 Qpo Qjy QnL QoC Qp9 Qo2 Ql4 QoK Qrm Qpl Qrp QrP QrQ QrZ QqC Qoi Qkc Qj1 QmV Qld Qll QpR Qy4 Qpw QjL Qxe Qx6 QfR Qba QyB QxU Qy6 QzU QAE QIJ QIO Qx5 QIV QkU QIP QJn QKo Qj0 QiT QJY QKx Qkf Qb4 QdM QcP QgE Qfe Qc5 QcH QlW Qa8 Qfn Qhi Qnh QoL QoV QiY Qdd QmS QkR Qfs QqM QpN QAH Qp3 QpV QqW QiH QvS Quk Qvt Qew Qe8 QuT QrL QKV QKP QJ8 QAz QAg QKs QKy QoJ QJo QIR Qqj QKt Qq6 QjC QfK Qyv Qua QpB QKW QpI.
Import Parameters SourceSemantics.
Import option.
Import QJZ Qun QJf Qci QIt QIb QHC QGP QAA QHY QtQ QoM Qbf QFM QBV QBw QIa QcD Qyo QJX Qgu QnG QyL QmB QCr QGL QJD QJ3 Qwx QxA Qxk QFi QI3 QeB QdK Qq6 Qa7 QjC QpI QKX Qjg Qg1 Qlj QgM QlG QmD QmE Qjf QfU QcQ Qdi QdO Qjm Qgj QiU QhS QfF QmC Qip Ql6 QmK QeW Qg8 QkH Ql1 QmM QmN Qma Qfp Qgh QdB Qef Qnt Qeo Qk0 QgZ QjQ Qmc Qnb Qlu QjY Qlm Qjl Qiv Qol Qqh QnH QmF Qws QlD QvQ Qlh Qsb QfS QA3 Quo QDH QDY QDZ QD8 QDy QDz QK4 QrB Qxg QcO Qyl QxM Qxj QuX QGj QLd.
Import QKQ Qqp Qow QqO QlJ QKA LinRel QEp QBB QD2 QE7 LinDom.
Import QEZ QGJ QKu QLl QBu QxV QIv QoJ.
Import ZArith.
Import QxP QgC Qv4 QFq QFr QCA QGk QG9 QHK Qnq QvF QDM.
Import QdT QqK QwQ QBd QJJ QIK RmdEffect ShaEffect.
Import QLm QLe QJQ QpI QrB Qxg QcO QuQ QCl QFG QFk QpH QJH QKG Qqs QCH Qvh QFJ Qsv QtE QFx QFK QKi QIc QJ5 QFD QKH QJ4 QKI QGb QK8 QIU QvT QHI QK7 QzN QKO QKk QLn QtW QAf QLh QLp QJ0 QLw QE5 QLA QvR QLq.
Import Qun QiF Qoj Qkb QcA SiteTracker Qd0 Qkw.
Import Qdi Qph Qs1 Qmk Qnl QdO Qae QaH QlC QeP Qeo Qef QY QdR QqF Qa2 Qax Qbt Qdu.
Import Classical.
Import QJ Qao QU QA1 Qad Qaw QaZ Qi6 QdI QbB Qj0 Qeq QtW Qd0 QcA QlJ.
Import Qcd QpB QfH QeA Qan QeU Qih QnV Qmg Qak QhK Qbe QES QLr Qbd QGZ QGc QAS Qb5 Qby Qap QlP Qax Qbr QIS QN Qa6 Qbv QJ1 QB4 QFY QKJ QFs QBQ Qay QhF QuY QtF Qbb QzJ Quw.
Import Qvl QCy Qn6 FirstDirectRows QvR Qci QmI QZ Qar QgH.
Import QNB QJa QNf SiteTracker QaC QHZ Qds QKw QKm QKU QiN Qab QI4.
Import QEY Qac QaA QbF Qcm Qbs QaR Qb9 Qcp QMj QJS Qbm QfS Qi5 QFw QHl QEg QeH Qa7 Qag QBf QMO Qw5 QQ QaB QDo QNa QAu QHH QyJ QnQ QNo QGS QOu Qa9 QaH QeQ QjS QGl QLu QFF QIf Qp2.
Import QMU QOo Qbq.
Import QO8 QLX QJ7 QIX QIm QNV QPr QH7 QOJ Qme QNb QgU QpA QOK QPs QIu QtH Qah QOY Ql5 Qo0 Qkt QaP QQf QPx QPg QPd Qt6 Qd4 QaQ QcC QaW Quo QQj QKR QsD QQy QCX QEX QDL QQE Qjq QzE QNH QOR QBg QaI QxL QazQ QO9 Qaq Qas Qae Qd6 Qbh Qxm QzO Qsq QkZ QaD.
Import ffi.
Import QbI QcX Qdr Qkg Qzj Qca Qbc QcC Qax Qb0f Qb0i Qb0h Qb0w Q2B Qan QcA QdU Qc4 Qdx QcG QaM Qds Qcd QaN Qaw Q5h Qeu QaC Qv6 QnD Qa0 QbJ QbQ Qgh Qa4 Qdd Qc1 Qam QiB Qrj Qb1o QFE QiY Qamr Qjn Qay Qiv QcQ QarY QiK QbKH QazR QYR QbKI Qd6 QeQ QIw QzI Qar QA7 QbA QZ Qcm Qbs QaW Qa9 QcK Qbq QaQ Qbd QwT Qb1 Qdu QoX Qig Qfd Qk4 QbP QawE QG8 Qez.
Import QZX QeJ Qb3k QtL Qep Qb3j QQr QfG Qb36 QbKJ QiG QbKK QbKL QbKM QawA Qf6 Qjs QdW QkS Qdh Qq7 QZE Qhz Qoh QBD QDK Qag Qaf Qab Q2N QWL QawB QA6 Qb4I Qas Ql7 Qa3 Qatq Qh3 Qbh QfV Qaq Qae QJ QY Qad QaH Qaa Qac QQ QG QN QT QU QaP QFF Qp2 Qoy QI9 QH7 QKc Qfp Qdy Qfh QnQ Qb2v Qb4J.
Import Qw5 QaR QaI QaA QC7 Q21 Qcj QbF QDs Q5t Qb3 QdB QSn Qn0 QbKN Qb4K Qcp Qme Qo0 QbKO QbKP QL8 QjH Qj7 Q63 QbKQ Q2A Qb9 Qn1 QXo.
Import pan_commonProps.
Import Qca QeR Qan Qb1 Qar Qfd Qig QmQ Qib Qev Qcm QnF Qk4 QeS Qys Qkt QCw Ql5 QOk Qaf QbP Qjs Qm0 Qcq QaD QgU Qab Qgl Qi5.
Import Qj7 QC7 QQr Ql7 QbF.
Import Qn0 Qb7C Qb7B Qay9 QeJ QBG Qef QC8 Q8G QtL Qez QkS Qep Qbs QHb Qd4 QbA QjH.
Import QbIf QbId QbKF Q7g Q1u QbIe QCc QbIc QGM Qao SiteTracker QO0 QvB QaU Qa2 QqE Qly Qh0 Qbt Qb3 Qb8P QG ProtectedGlobal Qbr Qam Qiw Qjn Q3G QcQ.
Import QbKa QWM QR6.
Import QN QT QU QaY QaL Qlk Qa5 QjU QsU QMh Qaw QQ Qpm Qay QaC QQi QaB QVB QVQ QaP Qf7 QsX Qzm QTj QtX QgO QF4 QaG Qak QY Qwa QJ Qbm Qac QgM QbQ QcC QaH QgA QZ QVa Qdq QUA QWf.
Import QarN QuP Qlh QYs Qaa QzZ QSu QSe QBD Q1K Qol Q6b QarS Qoh QarT Q6Y.
Import QatG Qasp QatH Qat3 QatI QatJ QatL QatK QatR QatW QatZ Qatc Qatj QA6 QeE Qag Qatk Qat7 QatC QsL QatB QkB QatX Qato Qatp QdI Qah QwL Qdh Qhz Qzn Qb5D QL8 QfG Qb3L QdW QbKE Qcj QbME QbKb Qd8 QgJ Qaz Qbb Qk2 QaA Qbd QcK Qa9 Qaq Qas QaI Qae Qa3 Qdc Qbq QaW Qad QbMF Qd6 Qbh QaR Qb9 QaQ Qfh QYR QbMG QRu QqS QiK Qcp QRh.
 
Lemma YfwR {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first(hp stop:word 64):Yao s bs pl rows n bo arr tx log builder msg fence first ->Yo s hp ->Yo t stop ->aligned 3 stop ->w2n hp<=w2n stop<=w2n Yz ->FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") ->memaddrs t=memaddrs s ->be t=be s ->(forall a,w2n bs<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a) ->Yao t bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros RM H Ht A Sp Gb Gt D B Band.
change(Y7 s bs tx msg fence first(YS bs pl rows n bo arr tx log builder fence first))in RM.
change(Y7 t bs tx msg fence first(YS bs pl rows n bo arr tx log builder fence first)).
destruct(Yzp s bs tx msg fence first hp _ RM H)as(old&fresh&warm&Bl&Tl&Wl&G&Fr).
apply(Fr t stop Ht A Sp Gb Gt D B).
intros a C;destruct(YWM s bs tx msg fence first hp _ old fresh warm RM(Yki bs pl rows n bo arr tx log builder fence first)H G a C)as(Lo&Hi).
exact(Band a Lo Hi).
Qed.
 
Lemma YfwS {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp:Yao s bs pl rows n bo arr tx log builder msg fence first ->Yo s hp ->YbW s msg 152 ->YbW s msg 160 ->memaddrs t=memaddrs s ->be t=be s ->
(forall a,w2n bs<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a) ->YbW t msg 152/\YbW t msg 160.
Proof.
intros(h&old&fresh&warm&H&Ah&Hi&BsFit&TxFit&Floor&Top&First&Bs&Ts&Block&Tx&W&G&Unique&Bounds)Ptr L1 L2 Dom Byte Keep.
unfold Yo in H;rewrite Ptr in H;injection H as<-.
pose proof(w2n_lt hp)as HL.
inversion W as[|? a ? tl RA Rest];subst;inversion Rest as[|? b ? e RB End];subst;inversion End;subst.
destruct RA as((Da&Sa) &Wa&Ta),RB as((Db&Sb) &Wb&Tb).
change(Yj s msg 152=Word(Yx a))in Sa;change(Yj s msg 160=Word(Yx b))in Sb.
assert(Ia:List.In a((old++fresh)++[a;b]))by(apply in_or_app;right;cbn;tauto).
assert(Ib:List.In b((old++fresh)++[a;b]))by(apply in_or_app;right;cbn;tauto).
assert(Move:forall r,List.In r((old++fresh)++[a;b]) ->forall off,Yj s msg off=Word(Yx r) ->(off=152 \/off=160) ->YbW s msg off ->YbW t msg off).
{ intros r I off Sr Off Lr.
destruct(proj1 G r I)as(Ready&Ap).
pose proof(conj Ready(Yf8D s msg off hp r Lr Sr Ready))as T.
exists hp,r;split.
- unfold Yj in*;rewrite Keep;[exact Sr| |];rewrite Yq by(destruct Off as[-> | ->];lia);destruct Off as[-> | ->];lia.
- apply(Yeq s t hp r T Dom Byte).
intros b0 len cell Seg(C1&C2);pose proof(YiS s hp r b0 len T Seg)as Hb.
pose proof(Yet6 s hp r bs b0 len Ready Seg(Ap _ _ b0 len(Yki bs pl rows n bo arr tx log builder fence first)Seg))as Lb.
apply Keep;lia. }
exact(conj(Move a Ia 152 Sa(or_introl eq_refl)L1)(Move b Ib 160 Sb(or_intror eq_refl)L2)).
Qed.
End QbMM.
Module QbMN.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import SourceSemantics Parameters.
Import QCc QIw Qdc Qas QbA Qa3 Qaq Qjn QU QaB Qad Qae QGM QY QQ QJ QQW Qcp QbQ QaU Qnm Q0h Qax QN QT.
Import extra.
Import panLang.
Import panSem panProps.
Import lemmas.
Import QN QT Qae Qad QQ Qah Qac QJ QQW Q2A Qoy Qcp Qas Qaq Qnq QaB Qhv QY QU QZ Qlx QiN QjS QeQ QcK Qbd.
Import alignment.
Import QbQ Qaz Qbs QaV Qgs Qai QfD QZ Qha Qg3.
Import words.
Import QN QT QJ Qaf QaN Qeu Qag QcG Qe6 Qfk Qc1 Qdq QbN Qbr QdJ QU QaS Qdx Qc4 ProtectedGlobal Qbv Qck Qax.
Import Parameters.
Import Qa7 Qbi Qf3 QbC QbE QfC Qay Qam QaZ Qah Qak QQ Qaa Qbz QaT Qda Qfy Qf2 Qdg QeG Qbw QaX QG Qa4 Qae Qad Qao QbL.
Import SourceSemantics.
Import Qaj QcU QeB Qbd QbQ Qd4 QaQ QaH Qdn QG Qc6 QdQ QeK QcC Qem Qav QY QU Qaw Qak Qdl Qc9 QcE QfB QaT Qbi QeL QbC Qft Qf8 QdS Qgb Qbj Qab Qam QcV Qah Qhb Qgm Qg6 Qge Qhj QfY Qhl Qg0 Qhn Qhg Qg4 Qho Qhf QgD QgL QeV QfW QgW Qan Qhu Qhw QaM Qhk Qhq Qcn QhE QhA QhB Qgi QaB QhG Qhx QcO Qg9 QdK Qay QhJ Qht Qg7 QgX QgY Qbp Qcf Qd9 Qbz Qfj Qau Qag QhM QbW QeC Qhp Qgz QbT QhY Qb2 QhR Qd7 Qhh QhV Qhc QhX QhZ QhP QeR Qfx Qcq QhL Qdw Qdp Qex Qac Qaz QfA Qff Qas Qb7 QeS Qev Qf0 QaD QbA QaW Qdc Qdy Qa3 QGa Qcm Qbq QCB QbF Qb1 Qfh Qby Qo0 Qcp QCD Qa9 QaA QaI Qae QZ QaAl Qacq QjS QZW QAJ Qbh Qaq QhF Qap Qb9f Qb9 Qb5 QdE Qk3 QbJ5 QIw QiK.
Import asm.
Import QiF QFp Qmd Qi3 Qax QfE Qcn QaS QIj Qbr QbX.
Import list.
Import alist.
Import Base.
Import QT QN QU QbU Qa2 Qbt Qbk QdL Qi7 QaP QoW Qap.
Import QZ QY QaF Qjx Qeh QaK QaJ FrameIterationWork QJ Qac QkP QaA.
Import Qc0 Qbo QQ Qag ProtectedGlobal Qae Qad Qaa Qdv Qlv Qe5 QbD.
Import Qf5 Qat QaE Qak QeU QjV QaU Qkz QkM QdH Qhy QeF Qe0 Qam Qbu Qao Qbg Qa6 Qab QhI Qe3 Qaf.
Import Qei Qki Qbn Qah Qka QkX QdZ QiX Qbe Qmo Qq3 PlacedSites.
Import Quq QrG QsH Qgk Qqe Qc7 Qa5 QcY Qbl Qum RunInvCont QsE.
Import Qfb Qot SiteEm Qs2 Qs7 Qtd Qux Qh7 Qhv.
Import Qsr Qtw Qm8 Qr0 Qtj QsF Qix Qkp QkV Qmz Qdu Qtk.
Import QoZ HandlerFam3 Qs3 CoreSites2 QsB Qtg Qnr QqR QoI QlP CoreSites3.
Import QqX QhK Qbb QhN Qtr Qau Qaw QbI QsN QcA Qbw SiteTracker.
Import Qti Qo5 QnY Qsp Qih Qrt Qio QrX Qeq QnV Qor Qkb QtO QsK QfH QeA QaZ QtB Qmg QaY QaB Qd0 QsA Ql3 Qy1 Qy9 Qoj QE6 QBS QbN QFC Qdx QcG QbL QG Qc4 Qco Qfl QH0 QEd QHw QHJ QxS Qdm QHR QIi Qzv Qya QzG Qgg Qc6 QBA QfI Qgo QbT Qjw QEf QC9 QDr QDJ QyF Qvr Qbc Qvg QvC Qe6 Qan QaT Qaj QaM Qcl Qa7 Qvu Qbj Qsa Quf QbG Qcd Qdn Qiw QdR QqF QdJ QsC Qfk QAd QmJ Qcz QDw Qeu QEH Qai Qrh QjO QfZ Qdq QfC QEu Qmn QbE QDW Qfw Qfu QbC QgP QaI QgO QxK QwY QDB Qc1 QlI QHz QFn QHD Qrx Qay Qtq Qzk QDq Qii QEo QER QHe QbB QdU Qdr Qgd QcJ Qs0 Qpb QaO QcZ Qpx QkY Qgw QbY Qmy Qd5 Qcc QAL QwH QyC Qut QyG QEa Qno Qsc Qss QAY QEV QEb QE8 Qgp QEm Qcx Qv9.
Import QA2 QA5 QEW QGv Qkw QGQ LowCells QGU QGV QGw QGB QiZ.
Import Qby QFU QG4 QFL QiV QA9 QHv Qav Qdg QeG QH6 QH1 QG2 QG5 Qo9 QmT QAB QIh QIg Qc2 QeS Qbs Qb1 Qcm Qar Qaz QgK Qbm Qfc Qkh QaV QgG QG7 QE9 Qcy Qvj Qep Qhz Qb7 Qbi Qbv Qsh QrH QAR QCi Qtx Qqq QD1 QFd Qez QsO QsG Qd8 QdW Qdh Qig Qfd QAD Qeb QDk QiQ QuU QCn Qog Qbq Qaq QiS QaW Qbd QaQ Qa9 QCP Qwt QDa Qas QaH Qb3 QH4 Qgs QfD Qha Qg3 QaN Qck Qf3 Qbz Qda Qfy Qf2 QaX Qa4 QcU QeB QbQ Qd4 QdQ QeK QcC Qem Qdl Qc9 QcE QfB QeL Qft Qf8 QdS Qgb QcV QeC Qhb Qgm Qg6 QgW Qge Qhj QfY Qhl Qg0 Qhn Qhg Qg4 Qho Qhf QgD QgL QeV QfW Qhu Qhw Qhk Qhq QhE QhA QhB Qgi Qfj QhG Qhx QcO Qg9 QdK QhJ Qht Qg7 QgX QgY Qbp Qcf Qd9 QhM QbW Qhp Qgz QhY Qb2 QhR Qd7 Qhh QhV Qhc QhX QhZ QhP QeR Qfx Qcq QhL Qdw Qdp Qex QfA Qff Qev Qf0 QaD QbA Qdc Qdy Qa3 QfV Qh3 Qf6 Qgr QcK Qkn QfX Qcs QdA Qgc Qgn Qj5 QgN QlU QdD Qu7 QbJ QH5 Qob QHA Qwr Qh2.
Import panProps.
Import finite_map alist.
Import QH3 QIF QIQ QIC QJI QKg QI5 QJT QCQ QJV QKh QJW QKr Qm2 QKz QuQ QJU QKf QKn Qmv QJG QJF QKe QiW Qjq Qik QbH Qkl Qcw QIB QeM QnP Qiy Qdk Qf4 QaC QlR QhW Qj9 Qnf QiP Qnw Qh1 QnI QlV Qlb Qlf Qd1 QbR Qir QeD Qhm Qm7 Qk8 QoE Qng QaL QfT Qdf QnN QaG QpO Qqg Qa0 QdP QcX Qn8 Qmb Qji Qfv Qpd Qo7 Qok Qp0 QpZ QqH Qp1 Qqc Qp4 QjP Qqr Qpk Qmx Qfz Qp8 Qpo Qjy QnL QoC Qp9 Qo2 Ql4 QoK Qrm Qpl Qrp QrP QrQ QrZ QqC Qoi Qkc Qj1 QmV Qld Qll QpR Qy4 Qpw QjL Qxe Qx6 QfR Qba QyB QxU Qy6 QzU QAE QIJ QIO Qx5 QIV QkU QIP QJn QKo Qj0 QiT QJY QKx Qkf Qb4 QdM QcP QgE Qfe Qc5 QcH QlW Qa8 Qfn Qhi Qnh QoL QoV QiY Qdd QmS QkR Qfs QqM QpN QAH Qp3 QpV QqW QiH QvS Quk Qvt Qew Qe8 QuT QrL QKV QKP QJ8 QAz QAg QKs QKy QoJ QJo QIR Qqj QKt Qq6 QjC QfK Qyv Qua QpB QKW QpI.
Import Parameters SourceSemantics.
Import option.
Import QJZ Qun QJf Qci QIt QIb QHC QGP QAA QHY QtQ QoM Qbf QFM QBV QBw QIa QcD Qyo QJX Qgu QnG QyL QmB QCr QGL QJD QJ3 Qwx QxA Qxk QFi QI3 QeB QdK Qq6 Qa7 QjC QpI QKX Qjg Qg1 Qlj QgM QlG QmD QmE Qjf QfU QcQ Qdi QdO Qjm Qgj QiU QhS QfF QmC Qip Ql6 QmK QeW Qg8 QkH Ql1 QmM QmN Qma Qfp Qgh QdB Qef Qnt Qeo Qk0 QgZ QjQ Qmc Qnb Qlu QjY Qlm Qjl Qiv Qol Qqh QnH QmF Qws QlD QvQ Qlh Qsb QfS QA3 Quo QDH QDY QDZ QD8 QDy QDz QK4 QrB Qxg QcO Qyl QxM Qxj QuX QGj QLd.
Import QKQ Qqp Qow QqO QlJ QKA LinRel QEp QBB QD2 QE7 LinDom.
Import QEZ QGJ QKu QLl QBu QxV QIv QoJ.
Import ZArith.
Import QxP QgC Qv4 QFq QFr QCA QGk QG9 QHK Qnq QvF QDM.
Import QdT QqK QwQ QBd QJJ QIK RmdEffect ShaEffect.
Import QLm QLe QJQ QpI QrB Qxg QcO QuQ QCl QFG QFk QpH QJH QKG Qqs QCH Qvh QFJ Qsv QtE QFx QFK QKi QIc QJ5 QFD QKH QJ4 QKI QGb QK8 QIU QvT QHI QK7 QzN QKO QKk QLn QtW QAf QLh QLp QJ0 QLw QE5 QLA QvR QLq.
Import Qun QiF Qoj Qkb QcA SiteTracker Qd0 Qkw.
Import Qdi Qph Qs1 Qmk Qnl QdO Qae QaH QlC QeP Qeo Qef QY QdR QqF Qa2 Qax Qbt Qdu.
Import Classical.
Import QJ Qao QU QA1 Qad Qaw QaZ Qi6 QdI QbB Qj0 Qeq QtW Qd0 QcA QlJ.
Import Qcd QpB QfH QeA Qan QeU Qih QnV Qmg Qak QhK Qbe QES QLr Qbd QGZ QGc QAS QlP Qax Qbr QIS QN Qa6 Qbv QJ1 QB4 QFY QKJ QFs QBQ Qay QhF QuY QtF Qbb QzJ Quw.
Import Qvl QCy Qn6 FirstDirectRows QvR Qci QmI Qar QgH.
Import QNB QJa QNf SiteTracker QaC QHZ Qds QKw QKm QKU Qab QI4.
Import QEY Qac Qcm Qbs QaR Qb9 QMj QJS Qbm QfS Qi5 QFw QHl QEg QeH Qa7 Qag QBf QMO Qw5 QQ QaB QDo QNa QAu QHH QyJ QnQ QNo QGS QOu Qa9 QjS QGl QLu QFF QIf Qp2.
Import QMU QOo.
Import QO8 QLX QJ7 QIX QIm QNV QPr QH7 QOJ Qme QNb QgU QpA QOK QPs QIu QtH Qah QOY Ql5 Qo0 Qkt QaP QQf QPx QPg QPd Qt6 Qd4 QaQ QcC QaW Quo QQj QKR QsD QQy QCX QEX QDL QQE Qjq QzE QNH QOR QBg QxL QazQ QO9 Qas Qae Qd6 Qxm QzO Qsq QkZ QaD.
Import Qc0 Qaq QaI Qfh Ql7 Qbo Qbh Qbq QaH QbF QaA QY QZ QiK QeQ Qcp QiN Qb5 Qby Qap.
Import ffi.
Import QbI QcX Qdr Qkg Qzj Qca Qbc QcC Qax Qb0f Qb0i Qb0h Qb0w Q2B Qan QcA QdU Qc4 Qdx QcG QaM Qds Qcd QaN Qaw Q5h Qeu QaC Qv6 QnD Qa0 QbJ QbQ Qgh Qa4 Qdd Qc1 Qam QiB Qrj Qb1o QFE QiY Qamr Qjn Qay Qiv QcQ QarY QiK QbKH QazR QYR QbKI Qd6 QeQ QIw QzI Qar QA7 QbA QZ Qcm Qbs QaW Qa9 QcK Qbq QaQ Qbd QwT Qb1 Qdu QoX Qig Qfd Qk4 QbP QawE QG8 Qez.
Import QZX QeJ Qb3k QtL Qep Qb3j QQr QfG Qb36 QbKJ QiG QbKK QbKL QbKM QawA Qf6 Qjs QdW QkS Qdh Qq7 QZE Qhz Qoh QBD QDK Qag Qaf Qab Q2N QWL QawB QA6 Qb4I Qas Ql7 Qa3 Qatq Qh3 Qbh QfV Qaq Qae QJ QY Qad QaH Qaa Qac QQ QG QN QT QU QaP QFF Qp2 Qoy QI9 QH7 QKc Qfp Qdy Qfh QnQ Qb2v Qb4J.
Import Qw5 QaR QaI QaA QC7 Q21 Qcj QbF QDs Q5t Qb3 QdB QSn Qn0 QbKN Qb4K Qcp Qme Qo0 QbKO QbKP QL8 QjH Qj7 Q63 QbKQ Q2A Qb9 Qn1 QXo.
Import pan_commonProps.
Import Qca QeR Qb1 Qar Qfd Qig QmQ Qib Qev Qcm QnF Qk4 QeS Qys Qkt QCw Ql5 QOk Qaf QbP Qjs Qm0 Qcq QaD QgU Qab Qgl Qi5.
Import Qj7 QC7 QQr Ql7 QbF.
Import Qn0 Qb7C Qb7B Qay9 QeJ QBG Qfh Qef QC8 Q8G QtL Qez QkS Qep Qbs QHb QRu Qd4.
Import QjH.
Import QbIf QbId QbKF Q7g Q1u QbIe QbIc QGM Qao SiteTracker QO0 QaU Qa2 Qh0 Qbt Qb8P ProtectedGlobal Qbr Qam Qiw Qjn Q3G.
Import QbKa QWM Qb9 QR6.
Import QaY QaL Qlk Qa5 QjU QsU QMh Qpm Qay QaC QQi QVB QVQ QaP Qf7 QsX Qzm QTj QtX QgO QF4 Qak Qwa QgM QgA QVa Qdq QUA QWf.
Import QarN QuP QYs Qaa QzZ QSu QSe QBD Q1K Qol Q6b QarS Qoh QarT Q6Y.
Import QatG Qasp QatH Qat3 QatI QatJ QatL QatK QatR QatW QatZ Qatc Qatj QA6 QeE Qatk Qat7 QatC QsL QatB QkB QatX Qato Qatp QdI Qah QwL Qdh Qhz Qzn Qb5D QL8 QfG Qb3L QdW QbKE Qcj QbME QbKb Qd8 QgJ Qaz Qbb QaA Qbd QcK Qa9 QaI Qbq QqS Qd6 Qbh QRh QaR QN QT QJ QG QQ Qeb QbQ QeW Qae Qad Qac QU QZ QY Qdn QfU Qgj Qg8 Qjf QCg Qdy Qgg Qc6 QaG QqE Qp5 QfF Qbm QaB Qfs Qaw Qv2 Qly Qag QvB Qfn QaX QiH Qcy QAe Qdm QaW QeK Qaq Qem QnK Qgh Qme Qan QcE Q79 Q8U QHX Qb3 QfV Q8t Q4Z Q8V QaNl Qiv Qlh QdO QcQ Qfp Qdi QaH Qa3 Qh3 Qk2 QaQ QcC Qas QbMG QbMF QM3 Qdc QbA QCc.
Open Scope N_scope.
 
Theorem YfwT {F}(s t:state 64 F)(written second bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(packet stop msg fence first:word 64)(owns:word 64->N->Prop)(hp top:word 64)(lo:N):Yk2 written second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns s(fun _ _=>False) ->YbA s msg ->mapped s ->Yo s hp ->Yo t top ->aligned 3 top ->w2n hp<=w2n top<=w2n Yz ->
(forall old fresh warm,List.Forall2(YaR s bs)(block_rows++[YaF])old ->List.Forall2(YaR s tx)tx_rows fresh ->List.Forall2(YaR s msg)message_access_rows warm ->Yc1 s hp owns((old++fresh)++warm) ->forall a,Yh8 bs tx msg((old++fresh)++warm)a ->lo<=w2n a/\w2n a+8<=w2n hp) ->lo<=floor ->lo<=w2n arr+128 ->lo<=w2n written ->w2n written<=w2n second ->
(forall k,List.In k[strlit "bs";strlit "ts";strlit "bal_accounts";Yag false] ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->memaddrs t=memaddrs s ->be t=be s ->(forall a,lo<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a) ->Yk2 written second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns t(fun _ _=>False) /\
YbA t msg.
Proof.
intros(h&a0&b0&X&H0&A0&Cap0&Gr&Bound&Prefix&Cover&Dir&Index)Ix M H Ht Al Span LkB Fl Ar Lw Ord Names D B Band.
pose proof(YlQ s h hp H0 H)as E;subst h.
destruct(YfwG s t bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first hp top owns X lo
M Dir Ix H Ht Al Span Cover Index LkB Fl Ar Names D B Band)as(RCt&Ixt&Covt&IxCt).
split;[|exact Ixt].
exists top,a0,b0,X;split;[exact Ht|split;[exact Al|split;[exact(proj2 Span)|split]]].
- apply(Yxd s t hp top _ _ Gr(proj1 Span)D B).
intros r b len c I Seg C.
destruct(Yde s hp r b len(proj1(proj1 Gr r I))Seg)as(Lb&Hb).
assert(Ra:w2n written<=w2n(Yx r))by(destruct I as[<-|[<-|[]]];cbn;lia).
unfold YB in C;apply Band;lia.
- split;[intros p k O;destruct(Bound p k O)as(L&Sz&En);split;[exact L|split;[exact Sz|lia]]|].
exact(conj Prefix(conj Covt(conj RCt IxCt))).
Qed.
End QbMN.
Module QbMO.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QbT Qag Qax QaT QcG Qa7 Qbi QQ Qaf QJ Qaa QG Qbv Qc1 QeL Qae.
Import Parameters.
Import SourceSemantics.
Import lemmas.
Import alignment.
Import QbJa QbI3 QVw QM3 QbKf QbKe QCc QGM QbI8 Qjn QbJ0 QtK QEy QgJ QaR QaD QeH Qaz Qcl Qb7 Qts SiteTracker Qa6 QaA Qaq Qas Qar.
Import QbKk Qd0.
Import QN QT QJ Qaf QaN Qeu Qag QcG Qe6 Qfk Qc1 Qdq QbN Qbr QdJ QaS Qdx Qc4 ProtectedGlobal Qbv Qck Qax.
Import Qa7 Qf3 QbE QfC Qay Qam QaZ Qah QQ Qaa Qbz Qda Qfy Qf2 Qdg QeG Qbw QaX Qa4 Qae Qad Qao QbL Qab Qaj QcU QeB Qbd QbQ Qd4 QaQ QaH Qdn Qbj QG Qc6 QdQ QeK QcC Qem Qav QY QU Qaw Qak QZ Qan Qc9 QcE Qyl QjC QdK Qdl Qbi QaT QeL QbC QaB QcO QaJ.
Import words alignment.
Import panSem.
Import SourceSemantics Parameters.
Import QCc QIw Qdc Qas QbA Qa3 Qaq Qjn QU QaB Qad Qae QGM QY QQ QJ QQW Qcp QbQ QaU Qnm Q0h Qax QN QT.
Import extra.
Import QN QT Qad QQ QJ QQW Q2A Qoy Qnq Qhv QY QU Qlx QiN QeQ QcK Qbd QbQ Qbs QaV Qgs Qai QfD Qha Qg3 QcE QfB QaT Qbi QeL QbC Qft Qf8 QdS Qgb Qbj Qab Qam QcV Qah Qhb Qgm Qg6 Qge Qhj QfY Qhl Qg0 Qhn Qhg Qg4 Qho Qhf QgD QgL QeV QfW QgW Qan Qhu Qhw QaM Qhk Qhq Qcn QhE QhA QhB Qgi QaB QhG Qhx QcO Qg9 QdK Qay QhJ Qht Qg7 QgX QgY Qbp Qcf Qd9 Qbz Qfj Qau Qag QhM QbW QeC Qhp Qgz QbT QhY Qb2 QhR Qd7 Qhh QhV Qhc QhX QhZ QhP QeR Qfx Qcq QhL Qdw Qdp Qex Qac Qaz QfA Qff Qas Qb7 QeS Qev Qf0 QaD QbA QaW Qdc Qdy Qa3 QGa Qcm Qbq QCB QbF Qb1 Qfh Qby Qo0 Qcp QCD Qa9 QaA QaI Qae QZ QaAl Qacq QjS QZW QAJ Qbh Qaq QhF Qap Qb9f Qb9 Qb5 QdE Qk3 QbJ5 QIw QiK.
Import asm.
Import QiF QFp Qmd Qi3 Qax QfE Qcn QaS QIj Qbr QbX.
Import list.
Import alist.
Import Base.
Import QT QN QU QbU Qa2 Qbt Qbk QdL Qi7 QaP QoW Qap.
Import QZ QY QaF Qjx Qeh QaK QaJ FrameIterationWork QJ Qac QkP QaA.
Import Qc0 Qbo QQ Qag ProtectedGlobal Qae Qad Qaa Qdv Qlv Qe5 QbD.
Import Qf5 Qat QaE Qak QeU QjV QaU Qkz QkM QdH Qhy QeF Qe0 Qam Qbu Qao Qbg Qa6 Qab QhI Qe3 Qaf.
Import Qei Qki Qbn Qah Qka QkX QdZ QiX Qbe Qmo Qq3 PlacedSites.
Import Quq QrG QsH Qgk Qqe Qc7 Qa5 QcY Qbl Qum RunInvCont QsE.
Import Qfb Qot SiteEm Qs2 Qs7 Qtd Qux Qh7 Qhv.
Import Qsr Qtw Qm8 Qr0 Qtj QsF Qix Qkp QkV Qmz Qdu Qtk.
Import QoZ HandlerFam3 Qs3 CoreSites2 QsB Qtg Qnr QqR QoI QlP CoreSites3.
Import QqX QhK Qbb QhN Qtr Qau Qaw QbI QsN QcA Qbw SiteTracker.
Import Qti Qo5 QnY Qsp Qih Qrt Qio QrX Qeq QnV Qor Qkb QtO QsK QfH QeA QaZ QtB Qmg QaY QaB Qd0 QsA Ql3 Qy1 Qy9 Qoj QE6 QBS QbN QFC Qdx QcG QbL QG Qc4 Qco Qfl QH0 QEd QHw QHJ QxS Qdm QHR QIi Qzv Qya QzG Qgg Qc6 QBA QfI Qgo QbT Qjw QEf QC9 QDr QDJ QyF Qvr Qbc Qvg QvC Qe6 Qan QaT Qaj QaM Qcl Qa7 Qvu Qbj Qsa Quf QbG Qcd Qdn Qiw QdR QqF QdJ QsC Qfk QAd QmJ Qcz QDw Qeu QEH Qai Qrh QjO QfZ Qdq QfC QEu Qmn QbE QDW Qfw Qfu QbC QgP QaI QgO QxK QwY QDB Qc1 QlI QHz QFn QHD Qrx Qay Qtq Qzk QDq Qii QEo QER QHe QbB QdU Qdr Qgd QcJ Qs0 Qpb QaO QcZ Qpx QkY Qgw QbY Qmy Qd5 Qcc QAL QwH QyC Qut QyG QEa Qno Qsc Qss QAY QEV QEb QE8 Qgp QEm Qcx Qv9.
Import QA2 QA5 QEW QGv Qkw QGQ LowCells QGU QGV QGw QGB QiZ.
Import Qby QFU QG4 QFL QiV QA9 QHv Qav Qdg QeG QH6 QH1 QG2 QG5 Qo9 QmT QAB QIh QIg Qc2 QeS Qbs Qb1 Qcm Qar Qaz QgK Qbm Qfc Qkh QaV QgG QG7 QE9 Qcy Qvj Qep Qhz Qb7 Qbi Qbv Qsh QrH QAR QCi Qtx Qqq QD1 QFd Qez QsO QsG Qd8 QdW Qdh Qig Qfd QAD Qeb QDk QiQ QuU QCn Qog Qbq Qaq QiS QaW Qbd QaQ Qa9 QCP Qwt QDa Qas QaH Qb3 QH4 Qgs QfD Qha Qg3 QaN Qck Qf3 Qbz Qda Qfy Qf2 QaX Qa4 QcU QeB QbQ Qd4 QdQ QeK QcC Qem Qdl Qc9 QcE QfB QeL Qft Qf8 QdS Qgb QcV QeC Qhb Qgm Qg6 QgW Qge Qhj QfY Qhl Qg0 Qhn Qhg Qg4 Qho Qhf QgD QgL QeV QfW Qhu Qhw Qhk Qhq QhE QhA QhB Qgi Qfj QhG Qhx QcO Qg9 QdK QhJ Qht Qg7 QgX QgY Qbp Qcf Qd9 QhM QbW Qhp Qgz QhY Qb2 QhR Qd7 Qhh QhV Qhc QhX QhZ QhP QeR Qfx Qcq QhL Qdw Qdp Qex QfA Qff Qev Qf0 QaD QbA Qdc Qdy Qa3 QfV Qh3 Qf6 Qgr QcK Qkn QfX Qcs QdA Qgc Qgn Qj5 QgN QlU QdD Qu7 QbJ QH5 Qob QHA Qwr Qh2.
Import panProps.
Import finite_map alist.
Import QH3 QIF QIQ QIC QJI QKg QI5 QJT QCQ QJV QKh QJW QKr Qm2 QKz QuQ QJU QKf QKn Qmv QJG QJF QKe QiW Qjq Qik QbH Qkl Qcw QIB QeM QnP Qiy Qdk Qf4 QaC QlR QhW Qj9 Qnf QiP Qnw Qh1 QnI QlV Qlb Qlf Qd1 QbR Qir QeD Qhm Qm7 Qk8 QoE Qng QaL QfT Qdf QnN QaG QpO Qqg Qa0 QdP QcX Qn8 Qmb Qji Qfv Qpd Qo7 Qok Qp0 QpZ QqH Qp1 Qqc Qp4 QjP Qqr Qpk Qmx Qfz Qp8 Qpo Qjy QnL QoC Qp9 Qo2 Ql4 QoK Qrm Qpl Qrp QrP QrQ QrZ QqC Qoi Qkc Qj1 QmV Qld Qll QpR Qy4 Qpw QjL Qxe Qx6 QfR Qba QyB QxU Qy6 QzU QAE QIJ QIO Qx5 QIV QkU QIP QJn QKo Qj0 QiT QJY QKx Qkf Qb4 QdM QcP QgE Qfe Qc5 QcH QlW Qa8 Qfn Qhi Qnh QoL QoV QiY Qdd QmS QkR Qfs QqM QpN QAH Qp3 QpV QqW QiH QvS Quk Qvt Qew Qe8 QuT QrL QKV QKP QJ8 QAz QAg QKs QKy QoJ QJo QIR Qqj QKt Qq6 QjC QfK Qyv Qua QpB QKW QpI.
Import Parameters SourceSemantics.
Import option.
Import QJZ Qun QJf Qci QIt QIb QHC QGP QAA QHY QtQ QoM Qbf QFM QBV QBw QIa QcD Qyo QJX Qgu QnG QyL QmB QCr QGL QJD QJ3 Qwx QxA Qxk QFi QI3 QeB QdK Qq6 Qa7 QjC QpI QKX Qjg Qg1 Qlj QgM QlG QmD QmE Qjf QfU QcQ Qdi QdO Qjm Qgj QiU QhS QfF QmC Qip Ql6 QmK QeW Qg8 QkH Ql1 QmM QmN Qma Qfp Qgh QdB Qef Qnt Qeo Qk0 QgZ QjQ Qmc Qnb Qlu QjY Qlm Qjl Qiv Qol Qqh QnH QmF Qws QlD QvQ Qlh Qsb QfS QA3 Quo QDH QDY QDZ QD8 QDy QDz QK4 QrB Qxg QcO Qyl QxM Qxj QuX QGj QLd.
Import QKQ Qqp Qow QqO QlJ QKA LinRel QEp QBB QD2 QE7 LinDom.
Import QEZ QGJ QKu QLl QBu QxV QIv QoJ.
Import ZArith.
Import QxP QgC Qv4 QFq QFr QCA QGk QG9 QHK Qnq QvF QDM.
Import QdT QqK QwQ QBd QJJ QIK RmdEffect ShaEffect.
Import QLm QLe QJQ QpI QrB Qxg QcO QuQ QCl QFG QFk QpH QJH QKG Qqs QCH Qvh QFJ Qsv QtE QFx QFK QKi QIc QJ5 QFD QKH QJ4 QKI QGb QK8 QIU QvT QHI QK7 QzN QKO QKk QLn QtW QAf QLh QLp QJ0 QLw QE5 QLA QvR QLq.
Import Qun QiF Qoj Qkb QcA SiteTracker Qd0 Qkw.
Import Qdi Qph Qs1 Qmk Qnl QdO Qae QaH QlC QeP Qeo Qef QY QdR QqF Qa2 Qax Qbt Qdu.
Import Classical.
Import QJ Qao QU QA1 Qad Qaw QaZ Qi6 QdI QbB Qj0 Qeq QtW Qd0 QcA QlJ.
Import Qcd QpB QfH QeA Qan QeU Qih QnV Qmg Qak QhK Qbe QES QLr Qbd QGZ QGc QAS QlP Qax Qbr QIS QN Qa6 Qbv QJ1 QB4 QFY QKJ QFs QBQ Qay QhF QuY QtF Qbb QzJ Quw.
Import Qvl QCy Qn6 FirstDirectRows QvR Qci QmI Qar QgH.
Import QNB QJa QNf SiteTracker QaC QHZ Qds QKw QKm QKU Qab QI4.
Import QEY Qac Qcm Qbs QaR Qb9 QMj QJS Qbm QfS Qi5 QFw QHl QEg QeH Qa7 Qag QBf QMO Qw5 QQ QaB QDo QNa QAu QHH QyJ QnQ QNo QGS QOu Qa9 QjS QGl QLu QFF QIf Qp2.
Import QMU QOo.
Import QO8 QLX QJ7 QIX QIm QNV QPr QH7 QOJ Qme QNb QgU QpA QOK QPs QIu QtH Qah QOY Ql5 Qo0 Qkt QaP QQf QPx QPg QPd Qt6 Qd4 QaQ QcC QaW Quo QQj QKR QsD QQy QCX QEX QDL QQE Qjq QzE QNH QOR QBg QxL QazQ QO9 Qas Qae Qd6 Qxm QzO Qsq QkZ QaD.
Import Qc0 Qaq QaI Qfh Ql7 Qbo Qbh Qbq QaH QbF QaA QY QZ QiK QeQ Qcp QiN Qb5 Qby Qap.
Import ffi.
Import QbI QcX Qdr Qkg Qzj Qca Qbc QcC Qax Qb0f Qb0i Qb0h Qb0w Q2B Qan QcA QdU Qc4 Qdx QcG QaM Qds Qcd QaN Qaw Q5h Qeu QaC Qv6 QnD Qa0 QbJ QbQ Qgh Qa4 Qdd Qc1 Qam QiB Qrj Qb1o QFE QiY Qamr Qjn Qay Qiv QcQ QarY QiK QbKH QazR QYR QbKI Qd6 QeQ QIw QzI Qar QA7 QbA QZ Qcm Qbs QaW Qa9 QcK Qbq QaQ Qbd QwT Qb1 Qdu QoX Qig Qfd Qk4 QbP QawE QG8 Qez.
Import QZX QeJ Qb3k QtL Qep Qb3j QQr QfG Qb36 QbKJ QiG QbKK QbKL QbKM QawA Qf6 Qjs QdW QkS Qdh Qq7 QZE Qhz Qoh QBD QDK Qag Qaf Qab Q2N QWL QawB QA6 Qb4I Qas Ql7 Qa3 Qatq Qh3 Qbh QfV Qaq Qae QJ QY Qad QaH Qaa Qac QQ QG QN QT QU QaP QFF Qp2 Qoy QI9 QH7 QKc Qfp Qdy Qfh QnQ Qb2v Qb4J.
Import Qw5 QaR QaI QaA QC7 Q21 Qcj QbF QDs Q5t Qb3 QdB QSn Qn0 QbKN Qb4K Qcp Qme Qo0 QbKO QbKP QL8 QjH Qj7 Q63 QbKQ Q2A Qb9 Qn1 QXo.
Import pan_commonProps.
Import Qaz Qca QeR Qan Qar Qfd Qig QmQ Qib QkB Qev QnF Qk4 QeS Qys Qkt QCw Ql5 QOk Qaa Qaf QbP Qjs QdW Qm0 Qd8 Qcq QaD QgU Qab Qgl Qac Qi5.
Import Qj7 QC7 QQr Qhz Qzn Ql7 QbF.
Import Qn0 Qb7C Qb7B Qay9 QeJ QBG Qdh QaQ QbQ QaW Qa9 Qae QaP QaH Qef Qad QzZ Qoh QC8 Q8G QtL Qez QkS Qep QHb Qd6 QRu Qd4 QbA QfG Qb3L.
Import QbIf QbId QbKF Q7g Q1u QbIe QCc QbIc QGM SiteTracker QO0 QvB Qa2 QqE Qly Qh0 Qbt Qb8P QG Qag ProtectedGlobal Qbr Qam Qiw Qjn Q3G QcQ QJ QbKE.
Import QWM QL8 Qbd Qb9 Qbh QR6.
Import Qdc Qas Qfh Qc0 QbKb QbKH QaR QM3 Qcp QjH Qn1 Qcj.
Import QT QN QU QkK QqD QQ QIY QFV Qa0 QaZ QlQ Qqj Qec QLE QnG Qfi QyX QoA Qo8 Qsg QbH QsR QbR Qqd Qoe QcB Qat QaE QbM QaY Qaw QeY Qak QaG QaL Qa5 QjU QpU.
Import QhO QY Qiy Qau Qhi Qio QaO QfN Qwx QxA Q63 QYR QZ QbKf QbMD Qky QaU QQD QaA Qa3 QfV Qh3 Qb3 Qcm Qbs Qf6 Qeb Qbq Qb1 Qgr QcK QiS Qkn QfX Qao Qco Qcs QdA Qcn Qcz Qcy Qj5 QgN QFI QsV QiQ QOW QI7 Qgc Qgn QacJ Qi0 Qga Qaq QhF Qap QRh QbKa QaI Qb5 QiK Qby QbMI QbMH.
Import Qor QO0 QtI QbIx QbIy QaC Qa0 QUS Qqo QtW Qb3 QbE QbJ3 QHG QbJ2 QcR Qhm QaN QbEL.
Import Qmw ProtectedGlobal Qbr Qbp Qyk QjF.
Import Qa2 QaeX Qbm QaB QbMJ QbMI QbJ4 QWM QR6 QbI3 QbHj QVw QbI4 QbHi QtK QbQ QbI5 Q6O QGM Qbe QmI Q2B Qav QbI6 QbI9 QCc QbI8 QbIA QbIU Qjn QbA Qiv QbIW QbIX QbIY Q9n QbIZ QcD QgI Qac Qbg QbIa QqG QrE QCM Qag Qcc Qdy QbU Q1p QbIb QIw Qcp QQW Qdc Q9E QbIz QbJ0 QbJ1 QbJ7 QbJc QbJV QbJW QbJY Qfl QbJa Qay QdA Qfu QbI QaZ Qbw Qb14 QahH QaX QayM Qb1A QSY QFk QbC Qcl QaT QAA QcV QFD QaKi QayJ Qb1D QFG Qb1F Qb1G Qmg Qb1H Qb1I Qb1B Qb1C QbJd QbJe Qb1J QGb QFK Qb1E QjC QdR QayI QCl QyG Qnq Qo3 Qkx QwG.
Import QNw QN QT QJ Qaf Qao Qaa Qad QbX Qab QvR QbEA QaCv SiteTracker QuQ Qam QbEG QYa QbEH Qae QZ QU.
Import QDb QDC Qhv Qeq Qm7 QBu QQ Qj0 Qap QE5 QayB QbEK QbE0 QaO QaL QbL QgC Qd0 Qaw Qc1 QcA Qdx Qeu QcG Qc4 QaS Qalg Qax Qbj Q18 Qj1 Qqs QG QcU Qan Qaj Qkc Qcd Qmd QfE QdN QhC QpQ Qah QaU Qbn QbJR QbJS QbJ8 QbJ9 QAL Qbt QbJg QbJf QbJT QbJU QaI QaA Qaq QaR Qas QaW QaQ QY Qa3 Qcm Qbs QbF QbMK QbML Qb5 Qby QcO QcE Qc9 QdK Qbi Qts Q1u Qci Qbh QRh.
Local Opaque Yfc.
Open Scope N_scope.
Example deleg_after_initialization:Yfc Yd4 ProofBatch0087.Qts.Y1D ProofBatch0087.Qts.Yfjn Yct=false.
Proof. Local Transparent Yfc. vm_compute;reflexivity. Qed.
 
Theorem YfwU input ctxt s0 k(callD:state 64 HostMemory.HostMemory):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yct callD ->exists st(bs ws:word 64),reached QG.entry_call start Yeo st/\reached Yeo st Yct callD/\
w2n ws+640<=w2n bs/\w2n YG<=w2n bs/\
forall p u,reached Yeo st p u ->FLOOKUP(globals u)(strlit "bs")=Some(ValWord bs) /\FLOOKUP(globals u)Yhy=Some(ValWord ws).
Proof.
intros D start Root;assert(C:code start=Yh)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct ProofBatch0087.Qts.journal_entry_checks as(_&_&_&Closed&Good).
destruct(Yfo _ _ _ Closed _ _ _ _ C Good deleg_after_initialization Root)as(q&st&Q&Visit&From).
pose proof(Yc4 Yd4 _ _ _ _ C Visit Q)as In;rewrite unique_initialized_tail in In;destruct In as[<-|[]].
destruct(Ycsh input ctxt s0 k st D Visit)as(bs&ws&B&W&Room).
destruct(YcTH input ctxt s0 k st D Visit)as(hp&_&_& (bs' &tab&B' &_&Sp&_)).
rewrite B in B';injection B' as<-.
pose proof(YP _ _ C _ _ Visit)as Cs.
exists st,bs,ws;split;[exact Visit|split;[exact From|split;[exact Room|split;[exact Sp|]]]].
intros p u R;split.
- rewrite(proj2(Yal _ _(proj1 Qc9.block_pointer_after_init)_ st _ u Cs(proj2 Qc9.block_pointer_after_init)R));exact B.
- rewrite(proj2(Yal _ _ workspace_table_checked Yeo st _ u Cs eq_refl R));exact W.
Qed.
 
Theorem YfwV {F}(start st s z:state 64 F)(bs ws:word 64)body1 ls1 rt1 rv
bsR pl rows n bo arr tx log builder msg fence first child:mapped start ->base_addr start=n2w sourceBase ->w2n ws+640<=w2n bs ->w2n YG<=w2n bs ->
(forall p u,reached Yeo st p u ->FLOOKUP(globals u)(strlit "bs")=Some(ValWord bs) /\FLOOKUP(globals u)Yhy=Some(ValWord ws)) ->reached Yeo st YlT s ->reached QG.entry_call start YlT s ->Yup s bsR pl rows n bo arr tx log builder msg fence first child ->QJ.entry_call s(strlit "recover_authority")[Ysy]body1 ls1 rt1 ->evaluate(body1,set_locals ls1(dec_clock s))=(Some(panSem.Return rv),z) ->forall hp r0,Yo s hp ->YaP s hp r0 ->Yj s msg 152=Word(Yx r0) ->YRH s z(Yx r0).
Proof.
intros M Base Room Sp Keys Rs Rstart PL Enr Er hp r0 H Tr S0 c Cc.
pose proof(YP _ _(proj1 M)_ _ Rstart)as Cs.
pose proof(entry_body _ _ _ _ _ _ Cs Enr)as Id;change(body1=Ykx)in Id;subst body1.
assert(Rec:YN YlT(strlit "recover_authority")[Ysy])by(split;reflexivity).
pose proof(YbN _ _ _ _ _ _ _ _ _ Rstart Rec Enr)as Re1.
pose proof(YbN _ _ _ _ _ _ _ _ _ Rs Rec Enr)as Re1st.
destruct PL as(RM&Links&_).
pose proof RM as(h0&_&_&_&H0&_&Lim&_&_&_&_&_&Gbs&_).
assert(Eb:bsR=bs).
{ pose proof(proj1(Keys _ _ Rs))as Kb;rewrite Gbs in Kb;injection Kb as E;exact E. }
subst bsR.
pose proof(YfwP s bs pl rows n bo arr tx log builder msg fence first child RM Links 168(or_introl eq_refl))as Above.
assert(La:Yaa(memory s)child 168=Yx r0).
{ rewrite(proj1 Links);unfold Yaa;unfold Yj in S0;rewrite S0;reflexivity. }
rewrite La in Above.
pose proof(YlQ s hp h0 H H0)as E0;subst h0.
destruct(proj1 Tr)as(Bi&Wi&Si&Ri).
destruct(Ycw s hp _ _ _ _ Ri Bi Si(Yx r0)88(or_introl(conj eq_refl eq_refl)))as(H88&_&Hh).
destruct Cc as(Lo&Hi).
change(memory z c=memory(set_locals ls1(dec_clock s))c).
assert(Cl:w2n c+8<=w2n hp)by lia.
assert(Cs1:w2n YG<=w2n c)by lia.
assert(Cw:w2n ws+640<=w2n c)by lia.
exact(YfwN start(set_locals ls1(dec_clock s))c ws M Base Re1(ex_intro _ hp(conj H(conj Cl Lim)))Cs1 Cw(fun p u R=>proj2(Keys p u(Yn _ _ _ _ _ _ Re1st R)))_ z Er I).
Qed.
End QbMO.
Module QbMP.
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
Import Qao QgP Qa7 Qsa Quf QvC Qii Qcz QZ QdJ Qbb QaP QgO.
Import QDJ QPw QAm Qkj Qjg Qag ProtectedGlobal Qe6 Qam.
Import QagV QbJb QbJa QbHk Qnm Q0h Qay Qew QaeL Qfw QaU.
Import QbI1 QbJ9 QbJg QaZ Qan Qkc QbI4 QVw Q18 SiteTracker QtK QbI8.
Import QT QN QJ Qaf QG QQ Qaa QbC QaT Qcl Qax Qbr QzG Qya QsC Qaw Qae Qad QU QcG QbE Qbi QbN QC9 Qc1 Qc4 Qdx Qeu.
Import alignment.
Import Qao QvC Qvr QEo QaZ Qzk QeA QfH Qcd Qan QZ QgP QaP QgO QDr QagU Qkj Qkc Qag QdJ QmO QJy QED Qagg QagV QahF QbJh QbI1 QzG.
Import words alignment.
Import SourceSemantics Parameters.
Import QYO Qbg QZ QaF Qac Qaa Qad QQB QaU Q9h QqG QgI Qbe Qah QcD Qdj Qn3 QdN Qbu QQ7 Qbn QbY Qap Qd5 QaG QaL Qak QY QU Qcc Qag QJ Qao Qaf Qab QQ Qbt QG QN QT QbX Qdd QcY Qam Qb3C QOv Qn1 QeJ QfG QaR Qic QfJ Qaq Qga QBc QrE QVq Qb3E QcR QdT Qb0I Qjn QbP Qg2 Qa2 Qae QbA Qa9 QJs QJx Qt4 Qb3F Qb3G Qb3H Qb3J Qbb QiI QbF.
Import Base.
Import Qhm QaO Qab QbEL Qmw Qbp Qbe QcD Qaw Qyk QdA QjF Qac Qaj Qa2 Qfu QaeX Qbm QaB QbI QHU Q18 QcK Qbd Qbs QbQ Qaz QaV Qgs Qai QfD QZ Qha Qg3.
Import QN QT QJ Qaf QaN Qeu Qag QcG Qe6 Qfk Qc1 Qdq QbN Qbr QdJ QU QaS Qdx Qc4 ProtectedGlobal Qbv Qck Qax.
Import Qa7 Qbi Qf3 QbC QbE QfC Qay Qam QaZ Qah Qak QQ Qaa Qbz QaT Qda Qfy Qf2 Qdg QeG Qbw QaX QG Qa4 Qae Qad Qao QbL.
Import SourceSemantics.
Import Qab Qaj QcU QeB Qbd QbQ Qd4 QaQ QaH Qdn QZ Qbj QG Qc6 QdQ QeK QcC Qem.
Import lemmas.
Import Qav QU Qaw Qak Qdl Qc9 QcE QfB QaT Qbi QeL QbC Qft Qf8 QdS Qgb Qbj Qab Qam QcV Qah Qhb Qgm Qg6 Qge Qhj QfY Qhl Qg0 Qhn Qhg Qg4 Qho Qhf QgD QgL QeV QfW QgW Qan Qhu Qhw QaM Qhk Qhq Qcn QhE QhA QhB Qgi QaB QhG Qhx QcO Qg9 QdK Qay QhJ Qht Qg7 QgX QgY Qbp Qcf Qd9 Qbz Qfj Qau Qag QhM QbW QeC Qhp Qgz QbT QhY Qb2 QhR Qd7 Qhh QhV Qhc QhX QhZ QhP QeR Qfx Qcq QhL Qdw Qdp Qex Qac Qaz QfA Qff Qas Qb7 QeS Qev Qf0 QaD QbA QaW Qdc Qdy Qa3 QGa Qcm QCB Qa9 Qb1.
Import Qc0 Qaq QaI Qfh Ql7 Qbo Qbh Qbq QaH QbF QaA QY QZ QiK QeQ Qcp QiN Qb5 Qby Qap.
Import panSem.
Import QCc Qdc QbA Qa3 Qjn QGM QbQ QaU Qnm Q0h Qax QN QT Qad QQ Qah Qac QJ QQW Q2A Qoy Qas Qnq QaB Qhv QY QU Qlx QiN QeQ Qbs Qfh Qby Qo0 Qcp QCD Qa9 QaA QaI Qae QZ QaAl Qacq QjS QZW QAJ Qbh Qaq QhF Qap Qb9f Qb9 Qb5 QdE Qk3 QbJ5 QIw QiK.
Import asm.
Import QiF QFp Qmd Qi3 Qax QfE Qcn QaS QIj Qbr QbX.
Import list.
Import alist.
Import QT QN QU QbU Qa2 Qbt Qbk QdL Qi7 QaP QoW Qap.
Import QZ QY QaF Qjx Qeh QaK QaJ FrameIterationWork QJ Qac QkP QaA.
Import Qc0 Qbo QQ Qag ProtectedGlobal Qae Qad Qaa Qdv Qlv Qe5 QbD.
Import Qf5 Qat QaE Qak QeU QjV QaU Qkz QkM QdH Qhy QeF Qe0 Qam Qbu Qao Qbg Qa6 Qab QhI Qe3 Qaf.
Import Qei Qki Qbn Qah Qka QkX QdZ QiX Qbe Qmo Qq3 PlacedSites.
Import Quq QrG QsH Qgk Qqe Qc7 Qa5 QcY Qbl Qum RunInvCont QsE.
Import Qfb Qot SiteEm Qs2 Qs7 Qtd Qux Qh7 Qhv.
Import Qsr Qtw Qm8 Qr0 Qtj QsF Qix Qkp QkV Qmz Qdu Qtk.
Import QoZ HandlerFam3 Qs3 CoreSites2 QsB Qtg Qnr QqR QoI QlP CoreSites3.
Import QqX QhK Qbb QhN Qtr Qau Qaw QbI QsN QcA Qbw SiteTracker.
Import Qti Qo5 QnY Qsp Qih Qrt Qio QrX Qeq QnV Qor Qkb QtO QsK QfH QeA QaZ QtB Qmg QaY QaB Qd0 QsA Ql3 Qy1 Qy9 Qoj QE6 QBS QbN QFC Qdx QcG QbL QG Qc4 Qco Qfl QH0 QEd QHw QHJ QxS Qdm QHR QIi Qzv Qya QzG Qgg Qc6 QBA QfI Qgo QbT Qjw QEf QC9 QDr QDJ QyF Qvr Qbc Qvg QvC Qe6 Qan QaT Qaj QaM Qcl Qa7 Qvu Qbj Qsa Quf QbG Qcd Qdn Qiw QdR QqF QdJ QsC Qfk QAd QmJ Qcz QDw Qeu QEH Qai Qrh QjO QfZ Qdq QfC QEu Qmn QbE QDW Qfw Qfu QbC QgP QaI QgO QxK QwY QDB Qc1 QlI QHz QFn QHD Qrx Qay Qtq Qzk QDq Qii QEo QER QHe QbB QdU Qdr Qgd QcJ Qs0 Qpb QaO QcZ Qpx QkY Qgw QbY Qmy Qd5 Qcc QAL QwH QyC Qut QyG QEa Qno Qsc Qss QAY QEV QEb QE8 Qgp QEm Qcx Qv9.
Import QA2 QA5 QEW QGv Qkw QGQ LowCells QGU QGV QGw QGB QiZ.
Import Qby QFU QG4 QFL QiV QA9 QHv Qav Qdg QeG QH6 QH1 QG2 QG5 Qo9 QmT QAB QIh QIg Qc2 QeS Qbs Qb1 Qcm Qar Qaz QgK Qbm Qfc Qkh QaV QgG QG7 QE9 Qcy Qvj Qep Qhz Qb7 Qbi Qbv Qsh QrH QAR QCi Qtx Qqq QD1 QFd Qez QsO QsG Qd8 QdW Qdh Qig Qfd QAD Qeb QDk QiQ QuU QCn Qog Qbq Qaq QiS QaW Qbd QaQ Qa9 QCP Qwt QDa Qas QaH Qb3 QH4 Qgs QfD Qha Qg3 QaN Qck Qf3 Qbz Qda Qfy Qf2 QaX Qa4 QcU QeB QbQ Qd4 QdQ QeK QcC Qem Qdl Qc9 QcE QfB QeL Qft Qf8 QdS Qgb QcV QeC Qhb Qgm Qg6 QgW Qge Qhj QfY Qhl Qg0 Qhn Qhg Qg4 Qho Qhf QgD QgL QeV QfW Qhu Qhw Qhk Qhq QhE QhA QhB Qgi Qfj QhG Qhx QcO Qg9 QdK QhJ Qht Qg7 QgX QgY Qbp Qcf Qd9 QhM QbW Qhp Qgz QhY Qb2 QhR Qd7 Qhh QhV Qhc QhX QhZ QhP QeR Qfx Qcq QhL Qdw Qdp Qex QfA Qff Qev Qf0 QaD QbA Qdc Qdy Qa3 QfV Qh3 Qf6 Qgr QcK Qkn QfX Qcs QdA Qgc Qgn Qj5 QgN QlU QdD Qu7 QbJ QH5 Qob QHA Qwr Qh2.
Import panProps.
Import finite_map alist.
Import QH3 QIF QIQ QIC QJI QKg QI5 QJT QCQ QJV QKh QJW QKr Qm2 QKz QuQ QJU QKf QKn Qmv QJG QJF QKe QiW Qjq Qik QbH Qkl Qcw QIB QeM QnP Qiy Qdk Qf4 QaC QlR QhW Qj9 Qnf QiP Qnw Qh1 QnI QlV Qlb Qlf Qd1 QbR Qir QeD Qhm Qm7 Qk8 QoE Qng QaL QfT Qdf QnN QaG QpO Qqg Qa0 QdP QcX Qn8 Qmb Qji Qfv Qpd Qo7 Qok Qp0 QpZ QqH Qp1 Qqc Qp4 QjP Qqr Qpk Qmx Qfz Qp8 Qpo Qjy QnL QoC Qp9 Qo2 Ql4 QoK Qrm Qpl Qrp QrP QrQ QrZ QqC Qoi Qkc Qj1 QmV Qld Qll QpR Qy4 Qpw QjL Qxe Qx6 QfR Qba QyB QxU Qy6 QzU QAE QIJ QIO Qx5 QIV QkU QIP QJn QKo Qj0 QiT QJY QKx Qkf Qb4 QdM QcP QgE Qfe Qc5 QcH QlW Qa8 Qfn Qhi Qnh QoL QoV QiY Qdd QmS QkR Qfs QqM QpN QAH Qp3 QpV QqW QiH QvS Quk Qvt Qew Qe8 QuT QrL QKV QKP QJ8 QAz QAg QKs QKy QoJ QJo QIR Qqj QKt Qq6 QjC QfK Qyv Qua QpB QKW QpI.
Import Parameters SourceSemantics.
Import option.
Import QJZ Qun QJf Qci QIt QIb QHC QGP QAA QHY QtQ QoM Qbf QFM QBV QBw QIa QcD Qyo QJX Qgu QnG QyL QmB QCr QGL QJD QJ3 Qwx QxA Qxk QFi QI3 QeB QdK Qq6 Qa7 QjC QpI QKX Qjg Qg1 Qlj QgM QlG QmD QmE Qjf QfU QcQ Qdi QdO Qjm Qgj QiU QhS QfF QmC Qip Ql6 QmK QeW Qg8 QkH Ql1 QmM QmN Qma Qfp Qgh QdB Qef Qnt Qeo Qk0 QgZ QjQ Qmc Qnb Qlu QjY Qlm Qjl Qiv Qol Qqh QnH QmF Qws QlD QvQ Qlh Qsb QfS QA3 Quo QDH QDY QDZ QD8 QDy QDz QK4 QrB Qxg QcO Qyl QxM Qxj QuX QGj QLd.
Import QKQ Qqp Qow QqO QlJ QKA LinRel QEp QBB QD2 QE7 LinDom.
Import QEZ QGJ QKu QLl QBu QxV QIv QoJ.
Import ZArith.
Import QxP QgC Qv4 QFq QFr QCA QGk QG9 QHK Qnq QvF QDM.
Import QdT QqK QwQ QBd QJJ QIK RmdEffect ShaEffect.
Import QLm QLe QJQ QpI QrB Qxg QcO QuQ QCl QFG QFk QpH QJH QKG Qqs QCH Qvh QFJ Qsv QtE QFx QFK QKi QIc QJ5 QFD QKH QJ4 QKI QGb QK8 QIU QvT QHI QK7 QzN QKO QKk QLn QtW QAf QLh QLp QJ0 QLw QE5 QLA QvR QLq.
Import Qun QiF Qoj Qkb QcA SiteTracker Qd0 Qkw.
Import Qdi Qph Qs1 Qmk Qnl QdO Qae QaH QlC QeP Qeo Qef QY QdR QqF Qa2 Qax Qbt Qdu.
Import Classical.
Import QJ Qao QU QA1 Qad Qaw QaZ Qi6 QdI QbB Qj0 Qeq QtW Qd0 QcA QlJ.
Import Qcd QpB QfH QeA Qan QeU Qih QnV Qmg Qak QhK Qbe QES QLr Qbd QGZ QGc QAS Qb5 Qby Qap QlP Qax Qbr QIS QN Qa6 Qbv QJ1 QB4 QFY QKJ QFs QBQ Qay QhF QuY QtF Qbb QzJ Quw.
Import Qvl QCy Qn6 FirstDirectRows QvR Qci QmI QZ Qar QgH.
Import QNB QJa QNf SiteTracker QaC QHZ Qds QKw QKm QKU QiN Qab QI4.
Import QEY Qac QaA QbF Qcm Qbs QaR Qb9 Qcp QMj QJS Qbm QfS Qi5 QFw QHl QEg QeH Qa7 Qag QBf QMO Qw5 QQ QaB QDo QNa QAu QHH QyJ QnQ QNo QGS QOu Qa9 QaH QeQ QjS QGl QLu QFF QIf Qp2.
Import QMU QOo Qbq.
Import QO8 QLX QJ7 QIX QIm QNV QPr QH7 QOJ Qme QNb QgU QpA QOK QPs QIu QtH Qah QOY Ql5 Qo0 Qkt QaP QQf QPx QPg QPd Qt6 Qd4 QaQ QcC QaW Quo QQj QKR QsD QQy QCX QEX QDL QQE Qjq QzE QNH QOR QBg QaI QxL QazQ QO9 Qaq Qas Qae Qd6 Qbh Qxm QzO Qsq QkZ QaD.
Import ffi.
Import QbI QcX Qdr Qkg Qzj Qca Qbc QcC Qax Qb0f Qb0i Qb0h Qb0w Q2B Qan QcA QdU Qc4 Qdx QcG QaM Qds Qcd QaN Qaw Q5h Qeu QaC Qv6 QnD Qa0 QbJ QbQ Qgh Qa4 Qdd Qc1 Qam QiB Qrj Qb1o QFE QiY Qamr Qjn Qay Qiv QcQ QarY QiK QbKH QazR QYR QbKI Qd6 QeQ QIw QzI Qar QA7 QbA QZ Qcm Qbs QaW Qa9 QcK Qbq QaQ Qbd QwT Qb1 Qdu QoX Qig Qfd Qk4 QbP QawE QG8 Qez.
Import QZX QeJ Qb3k QtL Qep Qb3j QQr QfG Qb36 QbKJ QiG QbKK QbKL QbKM QawA Qf6 Qjs QdW QkS Qdh Qq7 QZE Qhz Qoh QBD QDK Qag Qaf Qab Q2N QWL QawB QA6 Qb4I Qas Ql7 Qa3 Qatq Qh3 Qbh QfV Qaq Qae QJ QY Qad QaH Qaa Qac QQ QG QN QT QU QaP QFF Qp2 Qoy QI9 QH7 QKc Qfp Qdy Qfh QnQ Qb2v Qb4J.
Import Qw5 QaR QaI QaA QC7 Q21 Qcj QbF QDs Q5t Qb3 QdB QSn Qn0 QbKN Qb4K Qcp Qme Qo0 QbKO QbKP QL8 QjH Qj7 Q63 QbKQ Q2A Qb9 Qn1 QXo.
Import pan_commonProps.
Import Qca QeR Qan Qb1 Qar Qfd Qig QmQ Qib Qev Qcm QnF Qk4 QeS Qys Qkt QCw Ql5 QOk Qaf QbP Qjs Qm0 Qcq QaD QgU Qab Qgl Qi5.
Import Qj7 QC7 QQr Ql7 QbF.
Import Qn0 Qb7C Qb7B Qay9 QeJ QBG Qef QC8 Q8G QtL Qez QkS Qep Qbs QHb Qd4 QbA QjH.
Import QbIf QbId QbKF Q7g Q1u QbIe QCc QbIc QGM Qao SiteTracker QO0 QvB QaU Qa2 QqE Qly Qh0 Qbt Qb3 Qb8P QG ProtectedGlobal Qbr Qam Qiw Qjn Q3G QcQ.
Import QbKa QWM QR6.
Import QN QT QU QaY QaL Qlk Qa5 QjU QsU QMh Qaw QQ Qpm Qay QaC QQi QaB QVB QVQ QaP Qf7 QsX Qzm QTj QtX QgO QF4 QaG Qak QY Qwa QJ Qbm Qac QgM QbQ QcC QaH QgA QZ QVa Qdq QUA QWf.
Import QarN QuP Qlh QYs Qaa QzZ QSu QSe QBD Q1K Qol Q6b QarS Qoh QarT Q6Y.
Import QatG Qasp QatH Qat3 QatI QatJ QatL QatK QatR QatW QatZ Qatc Qatj QA6 QeE Qag Qatk Qat7 QatC QsL QatB QkB QatX Qato Qatp QdI Qah QwL Qdh Qhz Qzn Qb5D QL8 QfG Qb3L QdW QbKE Qcj QbME QbKb Qd8 QgJ Qaz Qbb Qk2 QaA Qbd QcK Qa9 Qaq Qas QaI Qae Qa3 Qdc Qbq QaW Qad QbMF Qd6 Qbh QaR Qb9 QaQ Qfh QYR QbMG QRu QqS QiK Qcp QRh QbJj QbMM QHU QbJh.
Open Scope N_scope.
Example witness_names_checked:forallb(fun key=>call_global_check key(preserves_key key 14)YvP)dispatch_names=true.
Proof. vm_compute;reflexivity. Qed.
 
Lemma YfwW {F}(e t:state 64 F)o:code e=Yh ->evaluate(YvP,e)=(o,t) ->forall key,List.In key dispatch_names ->FLOOKUP(globals t)key=FLOOKUP(globals e)key.
Proof.
intros C Run key I.
pose proof(proj1(forallb_forall _ _)witness_names_checked key I)as Check;cbv beta in Check.
exact(YbI key _(Ybx key 14)YvP Check e t o C Run).
Qed.
End QbMP.
Module QbMQ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qad Qaw QN QU.
Import panLang.
Import QeM QnP QaY Qiy QbI Qdk QbH QQ QT Qf4 QaC QlR QhW Qj9 Qnf QiP QJ Qnw Qh1 QnI QlV Qlb Qlf Qd1 Qat QbR Qir Qay QeD.
Import Ast.
Import QdU Qhm Qm7.
Import lemmas.
Import QaO.
Import alist.
Import panProps.
Import QbJ Qk8 QoE Qng QaL QfT Qdf.
Import asm.
Import QnN Qak QaG Qap Qbb QpO Qqg QfI Qa0 QaZ Qj9 QdP QcX Qmb Qah Qji Qa5 QZ Qfv Qpd Qo7 Qn8.
Import Parameters.
Import Qok Qp0 QpZ QqH Qp1 Qqc Qpx Qp4 QjP Qqr Qpk Qmx Qfz Qa2 Qp8 Qpo Qjy QnL QoC Qp9 Qo2 QaN Ql4 QoK Qau Qrm Qpl Qrp QrP QrQ QrZ QqC Qoi Qbj Qan Qkc Qcd Qj1 QmV QG QcU Qaj Qav.
Import Qi3 QfX QfR QsC Qbr.
Import QN QJ QbX Qaf Qbt ProtectedGlobal.
Import Qag Qcs Qco Qqp QaM Qow QqO Qao QbL Qld Qll Qax Qaa Qae Qad Qv6 QMQ QiU Qfl Qy8 Qrj.
Import alignment.
Import Qan Qkc QcU Qcd Qvi Qga QwQ QbC QaT Qaw Qqs Qvr QgP QzG Q4g Qzk QeA QfH QaP QaZ Qkx QqJ QwG QaU.
Import list.
Import extra.
Import QaEu QC9 QiV Qbr Qam QY QQ7 Qbu.
Import panSem panProps.
Import QT QN QJ Qaf Qao QgP Qa7 Qsa Qax Qcl Quf QvC Qii Qcz QG Qaa QQ QdJ Qbr QU Qbb QaP QgO Qad QDq QbG Qya Qai QbE QyF Qvu QfZ Qvr Qi0 QDw QQv Qbu QQ7 QiV QaK Qaj QaYU Qga Qau QZ Qae Qav.
Import SourceSemantics.
Import Qzv QQv QQ7 Qbu Qag Qb4 QY QaU QrE QaEx Qkx Qab Qcy QaYV Qcw QfZ QT QN Qaf QG QQ Qaa QbC QaT Qcl Qax Qbr Qya QsC Qaw Qae QU QcG QbE Qbi QbN QC9 Qc1 Qc4 Qdx Qeu QbHk Qagg QDw QDq QbG Qew QaP Q3z QvE Qa4 QaeL QbJh Qau Qvu QaMn QyF QEf Qao Qad QzG Qcf Qvr QJ.
Import words alignment.
Import SourceSemantics Parameters.
Import Qb3C Qwu Qn3 QyM QqG QQB QcR Qcc QJh QPb QtA QbY Qbl QoD Qn1 QeJ QfG QBZ QiG QcN QiL QaR QIG QbJl Qic Qar QgF QfJ Qe2 QdL Qky QXv QD9 Qg2 Qabv Qeg Qb4 Qdj QaK Qe9 Qbg Qbf Qcb Qa2 QzP Qb3H QbJt QFj QEF QbJs QbJv Qgg Qyd Qb3R QdX QgK QDD QTE QaF QbJw QacF QQN QHU QrE QBc QJs QJx QbJx QYQ QbKD QbI0 QbK4 QbK6 QbK2 QacP QQ7 Qbu QLF QbJz QbJy QbK1 QLi Qt4 Qb3I QO0 Q6O QVw QtK Qjz Qbn QcY QOe QbKG Q9n QCM Qbt QM3.
Import QaV Qgs Qai QfD Qha Qg3.
Import Qaf QaN Qeu QcG Qe6 Qfk Qc1 Qdq QbN QdJ Qdx Qc4 ProtectedGlobal Qbv Qck.
Import Qa7 Qf3 QbE QfC QaZ Qaa Qda Qfy Qf2 Qdg QeG Qbw QaX Qa4 QbL Qaj QcU QeB Qbd Qd4 QaQ Qdn QG Qc6 QdQ QeK QcC Qem Qav Qaw Qak Qdl Qc9 QcE QfB QaT Qbi QeL QbC Qft Qf8 QdS Qgb Qbj Qab Qam QcV Qhb Qgm Qg6 Qge Qhj QfY Qhl Qg0 Qhn Qhg Qg4 Qho Qhf QgD QgL QeV QfW QgW Qan Qhu Qhw QaM Qhk Qhq QhE QhA QhB Qgi QhG Qhx QcO Qg9 QdK Qay QhJ Qht Qg7 QgX QgY Qbp Qcf Qd9 Qbz Qfj Qau Qag QhM QbW QeC Qhp Qgz QbT QhY Qb2 QhR Qd7 Qhh QhV Qhc QhX QhZ QhP QeR Qfx Qcq QhL Qdw Qdp Qex Qaz QfA Qff Qb7 QeS Qev Qf0 QaD QaW Qdy QGa QCB.
Import Qc0 Ql7 Qbo QaH QbF.
Import QQD QfV Qh3 Qb3 Qcm Qf6 Qeb Qbq Qb1 Qgr QcK QiS Qkn QfX Qao Qco Qcs QdA Qcz Qcy Qj5 QgN QFI QsV QiQ QOW QI7 Qgc Qgn QacJ Qi0 Qga.
Import QCc Qdc QbA Qa3 Qjn QGM QbQ QaU Qnm Q0h QN QT Qad QQ Qah Qac QJ QQW Q2A Qoy Qas Qnq QaB Qhv QY QU Qlx QiN QeQ Qbs Qfh Qby Qo0 Qcp QCD Qa9 QaA QaI Qae QZ QaAl Qacq QjS QZW QAJ Qbh Qaq QhF Qap Qb9f Qb9 Qb5 QdE Qk3 QbJ5 QIw QiK QiF QFp Qmd Qi3 Qax QfE Qcn QaS QIj Qbr QbX.
Import Base.
Import QT QN QU QbU Qa2 Qbt Qbk QdL Qi7 QaP QoW Qap.
Import QZ QY QaF Qjx Qeh QaK QaJ FrameIterationWork QJ Qac QkP QaA.
Import Qc0 Qbo QQ Qag ProtectedGlobal Qae Qad Qaa Qdv Qlv Qe5 QbD.
Import Qf5 Qat QaE Qak QeU QjV QaU Qkz QkM QdH Qhy QeF Qe0 Qam Qbu Qao Qbg Qa6 Qab QhI Qe3 Qaf.
Import Qei Qki Qbn Qah Qka QkX QdZ QiX Qbe Qmo Qq3 PlacedSites.
Import Quq QrG QsH Qgk Qqe Qc7 Qa5 QcY Qbl Qum RunInvCont QsE.
Import Qfb Qot SiteEm Qs2 Qs7 Qtd Qux Qh7 Qhv.
Import Qsr Qtw Qm8 Qr0 Qtj QsF Qix Qkp QkV Qmz Qdu Qtk.
Import QoZ HandlerFam3 Qs3 CoreSites2 QsB Qtg Qnr QqR QoI QlP CoreSites3.
Import QqX QhK Qbb QhN Qtr Qau Qaw QbI QsN QcA Qbw SiteTracker.
Import Qti Qo5 QnY Qsp Qih Qrt Qio QrX Qeq QnV Qor Qkb QtO QsK QfH QeA QaZ QtB Qmg QaY QaB Qd0 QsA Ql3 Qy1 Qy9 Qoj QE6 QBS QbN QFC Qdx QcG QbL QG Qc4 Qco Qfl QH0 QEd QHw QHJ QxS Qdm QHR QIi Qzv Qya QzG Qgg Qc6 QBA QfI Qgo QbT Qjw QEf QC9 QDr QDJ QyF Qvr Qbc Qvg QvC Qe6 Qan QaT Qaj QaM Qcl Qa7 Qvu Qbj Qsa Quf QbG Qcd Qdn Qiw QdR QqF QdJ QsC Qfk QAd QmJ Qcz QDw Qeu QEH Qai Qrh QjO QfZ Qdq QfC QEu Qmn QbE QDW Qfw Qfu QbC QgP QaI QgO QxK QwY QDB Qc1 QlI QHz QFn QHD Qrx Qay Qtq Qzk QDq Qii QEo QER QHe QbB QdU Qdr Qgd QcJ Qs0 Qpb QaO QcZ Qpx QkY Qgw QbY Qmy Qd5 Qcc QAL QwH QyC Qut QyG QEa Qno Qsc Qss QAY QEV QEb QE8 Qgp QEm Qcx Qv9.
Import QA2 QA5 QEW QGv Qkw QGQ LowCells QGU QGV QGw QGB QiZ.
Import Qby QFU QG4 QFL QiV QA9 QHv Qav Qdg QeG QH6 QH1 QG2 QG5 Qo9 QmT QAB QIh QIg Qc2 QeS Qbs Qb1 Qcm Qar Qaz QgK Qbm Qfc Qkh QaV QgG QG7 QE9 Qcy Qvj Qep Qhz Qb7 Qbi Qbv Qsh QrH QAR QCi Qtx Qqq QD1 QFd Qez QsO QsG Qd8 QdW Qdh Qig Qfd QAD Qeb QDk QiQ QuU QCn Qog Qbq Qaq QiS QaW Qbd QaQ Qa9 QCP Qwt QDa Qas QaH Qb3 QH4 Qgs QfD Qha Qg3 QaN Qck Qf3 Qbz Qda Qfy Qf2 QaX Qa4 QcU QeB QbQ Qd4 QdQ QeK QcC Qem Qdl Qc9 QcE QfB QeL Qft Qf8 QdS Qgb QcV QeC Qhb Qgm Qg6 QgW Qge Qhj QfY Qhl Qg0 Qhn Qhg Qg4 Qho Qhf QgD QgL QeV QfW Qhu Qhw Qhk Qhq QhE QhA QhB Qgi Qfj QhG Qhx QcO Qg9 QdK QhJ Qht Qg7 QgX QgY Qbp Qcf Qd9 QhM QbW Qhp Qgz QhY Qb2 QhR Qd7 Qhh QhV Qhc QhX QhZ QhP QeR Qfx Qcq QhL Qdw Qdp Qex QfA Qff Qev Qf0 QaD QbA Qdc Qdy Qa3 QfV Qh3 Qf6 Qgr QcK Qkn QfX Qcs QdA Qgc Qgn Qj5 QgN QlU QdD Qu7 QbJ QH5 Qob QHA Qwr Qh2.
Import finite_map alist.
Import QH3 QIF QIQ QIC QJI QKg QI5 QJT QCQ QJV QKh QJW QKr Qm2 QKz QuQ QJU QKf QKn Qmv QJG QJF QKe QiW Qjq Qik QbH Qkl Qcw QIB QeM QnP Qiy Qdk Qf4 QaC QlR QhW Qj9 Qnf QiP Qnw Qh1 QnI QlV Qlb Qlf Qd1 QbR Qir QeD Qhm Qm7 Qk8 QoE Qng QaL QfT Qdf QnN QaG QpO Qqg Qa0 QdP QcX Qn8 Qmb Qji Qfv Qpd Qo7 Qok Qp0 QpZ QqH Qp1 Qqc Qp4 QjP Qqr Qpk Qmx Qfz Qp8 Qpo Qjy QnL QoC Qp9 Qo2 Ql4 QoK Qrm Qpl Qrp QrP QrQ QrZ QqC Qoi Qkc Qj1 QmV Qld Qll QpR Qy4 Qpw QjL Qxe Qx6 QfR Qba QyB QxU Qy6 QzU QAE QIJ QIO Qx5 QIV QkU QIP QJn QKo Qj0 QiT QJY QKx Qkf Qb4 QdM QcP QgE Qfe Qc5 QcH QlW Qa8 Qfn Qhi Qnh QoL QoV QiY Qdd QmS QkR Qfs QqM QpN QAH Qp3 QpV QqW QiH QvS Quk Qvt Qew Qe8 QuT QrL QKV QKP QJ8 QAz QAg QKs QKy QoJ QJo QIR Qqj QKt Qq6 QjC QfK Qyv Qua QpB QKW QpI.
Import Parameters SourceSemantics.
Import option.
Import QJZ Qun QJf Qci QIt QIb QHC QGP QAA QHY QtQ QoM Qbf QFM QBV QBw QIa QcD Qyo QJX Qgu QnG QyL QmB QCr QGL QJD QJ3 Qwx QxA Qxk QFi QI3 QeB QdK Qq6 Qa7 QjC QpI QKX Qjg Qg1 Qlj QgM QlG QmD QmE Qjf QfU QcQ Qdi QdO Qjm Qgj QiU QhS QfF QmC Qip Ql6 QmK QeW Qg8 QkH Ql1 QmM QmN Qma Qfp Qgh QdB Qef Qnt Qeo Qk0 QgZ QjQ Qmc Qnb Qlu QjY Qlm Qjl Qiv Qol Qqh QnH QmF Qws QlD QvQ Qlh Qsb QfS QA3 Quo QDH QDY QDZ QD8 QDy QDz QK4 QrB Qxg QcO Qyl QxM Qxj QuX QGj QLd.
Import QKQ Qqp Qow QqO QlJ QKA LinRel QEp QBB QD2 QE7 LinDom.
Import QEZ QGJ QKu QLl QBu QxV QIv QoJ.
Import ZArith.
Import QxP QgC Qv4 QFq QFr QCA QGk QG9 QHK Qnq QvF QDM.
Import QdT QqK QwQ QBd QJJ QIK RmdEffect ShaEffect.
Import QLm QLe QJQ QpI QrB Qxg QcO QuQ QCl QFG QFk QpH QJH QKG Qqs QCH Qvh QFJ Qsv QtE QFx QFK QKi QIc QJ5 QFD QKH QJ4 QKI QGb QK8 QIU QvT QHI QK7 QzN QKO QKk QLn QtW QAf QLh QLp QJ0 QLw QE5 QLA QvR QLq.
Import Qun QiF Qoj Qkb QcA SiteTracker Qd0 Qkw.
Import Qdi Qph Qs1 Qmk Qnl QdO Qae QaH QlC QeP Qeo Qef QY QdR QqF Qa2 Qax Qbt Qdu.
Import Classical.
Import QJ Qao QU QA1 Qad Qaw QaZ Qi6 QdI QbB Qj0 Qeq QtW Qd0 QcA QlJ.
Import Qcd QpB QfH QeA Qan QeU Qih QnV Qmg Qak QhK Qbe QES QLr Qbd QGZ QGc QAS Qb5 Qby Qap QlP Qax Qbr QIS QN Qa6 Qbv QJ1 QB4 QFY QKJ QFs QBQ Qay QhF QuY QtF Qbb QzJ Quw.
Import Qvl QCy Qn6 FirstDirectRows QvR Qci QmI QZ Qar QgH.
Import QNB QJa QNf SiteTracker QaC QHZ Qds QKw QKm QKU QiN Qab QI4.
Import QEY Qac QaA QbF Qcm Qbs QaR Qb9 Qcp QMj QJS Qbm QfS Qi5 QFw QHl QEg QeH Qa7 Qag QBf QMO Qw5 QQ QaB QDo QNa QAu QHH QyJ QnQ QNo QGS QOu Qa9 QaH QeQ QjS QGl QLu QFF QIf Qp2.
Import QMU QOo Qbq.
Import QO8 QLX QJ7 QIX QIm QNV QPr QH7 QOJ Qme QNb QgU QpA QOK QPs QIu QtH Qah QOY Ql5 Qo0 Qkt QaP QQf QPx QPg QPd Qt6 Qd4 QaQ QcC QaW Quo QQj QKR QsD QQy QCX QEX QDL QQE Qjq QzE QNH QOR QBg QaI QxL QazQ QO9 Qaq Qas Qae Qd6 Qbh Qxm QzO Qsq QkZ QaD.
Import ffi.
Import QbI QcX Qdr Qkg Qzj Qca Qbc QcC Qax Qb0f Qb0i Qb0h Qb0w Q2B Qan QcA QdU Qc4 Qdx QcG QaM Qds Qcd QaN Qaw Q5h Qeu QaC Qv6 QnD Qa0 QbJ QbQ Qgh Qa4 Qdd Qc1 Qam QiB Qrj Qb1o QFE QiY Qamr Qjn Qay Qiv QcQ QarY QiK QbKH QazR QYR QbKI Qd6 QeQ QIw QzI Qar QA7 QbA QZ Qcm Qbs QaW Qa9 QcK Qbq QaQ Qbd QwT Qb1 Qdu QoX Qig Qfd Qk4 QbP QawE QG8 Qez.
Import QZX QeJ Qb3k QtL Qep Qb3j QQr QfG Qb36 QbKJ QiG QbKK QbKL QbKM QawA Qf6 Qjs QdW QkS Qdh Qq7 QZE Qhz Qoh QBD QDK Qag Qaf Qab Q2N QWL QawB QA6 Qb4I Qas Ql7 Qa3 Qatq Qh3 Qbh QfV Qaq Qae QJ QY Qad QaH Qaa Qac QQ QG QN QT QU QaP QFF Qp2 Qoy QI9 QH7 QKc Qfp Qdy Qfh QnQ Qb2v Qb4J.
Import Qw5 QaR QaI QaA QC7 Q21 Qcj QbF QDs Q5t Qb3 QdB QSn Qn0 QbKN Qb4K Qcp Qme Qo0 QbKO QbKP QL8 QjH Qj7 Q63 QbKQ Q2A Qb9 Qn1 QXo.
Import pan_commonProps.
Import Qca QeR Qb1 Qar Qfd Qig QmQ Qib Qev Qcm QnF Qk4 QeS Qys Qkt QCw Ql5 QOk Qjs Qm0 Qcq QaD QgU Qgl Qi5.
Import Qj7 QC7 QQr Ql7.
Import Qn0 Qb7C Qb7B Qay9 QBG Qef QC8 Q8G QtL Qez QkS Qep Qbs QHb Qd4.
Import QbIf QbId QbKF Q7g Q1u QbIe QbIc QO0 Qh0 Qb8P Qiw Q3G QWM QR6.
Import Qc0 QbKa QbKH Q63 QjH QbKf QbMD Qky Qb5 Qby QYO QaF QQB Q9h Qdj Qn3 Qbu QQ7 QbY Qd5 Qdd QcY Qb3C QOv Qn1 QeJ Qic QfJ Qga QBc QVq Qb3E QcR QdT Qb0I QbP Qg2 QJs QJx Qt4 Qb3F Qb3G Qb3H Qb3J QiI QbF Qhm QaN QbEL.
Import Qmw ProtectedGlobal Qbr Qbp Qyk QjF.
Import Qa2 QaeX QHU QaY Qlk Qa5 QjU QsU QMh Qpm QaC QQi QVB QVQ QaP Qf7 QsX Qzm QTj QtX QgO QF4 Qak Qwa QgM QgA QVa Qdq QUA QWf.
Import QarN QuP QYs QzZ QSu QSe QBD Q1K Qol Q6b QarS Qoh QarT Q6Y.
Import QatG Qasp QatH Qat3 QatI QatJ QatL QatK QatR QatW QatZ Qatc Qatj QA6 QeE Qatk Qat7 QatC QsL QatB QkB QatX Qato Qatp QdI QwL Qdh Qhz Qzn Qb5D QL8 QfG Qb3L QdW QbKE Qcj QbME QbKb Qd8 QgJ Qaz Qbb QaA Qbd QcK Qa9 QaI Qbq Qd6 Qbh QaR Qb9 Qfh QYR QRu QqS QiK QRh Qeb QeW Qdn QfU Qgj Qg8 Qjf QCg Qgg Qc6 QaG QqE Qp5 QfF Qbm QaB Qfs Qv2 Qly QvB Qfn QiH Qcy QAe Qdm QaW QeK Qem QnK Qgh Qme QcE Q79 Q8U QHX Qb3 QfV Q8t Q4Z Q8V QaNl Qlh QdO QcQ Qfp Qdi QaH.
Import Qh3 Qk2 QaQ QcC.
Import QbMG QbMF QM3 QbI3 QbHj QVw QbI4 QbHi QtK QbQ QbI5 Q6O QGM Qbe QmI Q2B Qav QbI6 QbI9 QCc QbI8 QbIA QbIU Qjn QbA Qas Qaq Qiv Qa3 QbIW QbIX QbIY Q9n QbIZ QcD QgI Qac Qbg QbIa QqG QrE QCM Qag Qcc Qdy QbU Q1p QbIb QIw Qcp QQW Qdc Q9E QbIz QbJ0 QbJ1 QbJ7 QbJc QbJV QbJW QbJY Qfl QbJa Qay QdA Qfu QbI QaZ Qbw Qb14 QahH QaX QayM Qb1A QSY QFk QbC Qcl QaT QAA QcV QFD QaKi QayJ Qb1D QFG Qb1F Qb1G Qmg Qb1H Qb1I Qb1B Qb1C QbJd QbJe Qb1J QGb QFK Qb1E QdK QjC QdR QayI QCl QyG Qnq Qo3 Qkx QwG.
Import QNw QN QT QJ Qaf Qao Qaa Qad QbX Qab QvR QbEA QaCv SiteTracker QuQ Qam QbEG QYa QbEH Qae QZ Qci QU QY.
Import QDb QDC Qhv Qeq Qm7 QBu QQ Qj0 Qap QE5 QayB QbEK QbE0 QaO QaL QbL QgC Qd0 Qaw Qc1 QcA Qdx Qeu QcG Qc4 QaS Qalg Qax Qbj Q18 Qj1 Qqs QG QcU Qan Qaj Qkc Qcd Qmd QfE QdN QhC QpQ Qah QaU Qbn QbJR QbJS QbJ8 QbJ9 QAL Qbt QbJg QbJf QbJT QbJU.
Import QbJJ QyG QbJN QbJQ QbJM QPU QbJF QbJH QbEI QbDx QbDw QbEF Qdc QQW Qhv Qcp QbQ Qoy Qip Qlx Qah Ql7 Qfh Qb73 Qbq Qa9 QaH Qax9 QqJ QwG Qcs Qi3 QaM QdA Qbj QfR QhC QpD Qco QbL Qfl QfE QaS QbT Qa7 Qbv Qc1 QbI3 QM3 QbKe QCc QGM QbJ0 QEy QgJ QaD QeH Qav Qaj Qaz Qb7 Qa6 Qar QbKk Qyl QjC Qdl QeL QaB QaJ QkK QqD QIY QFV QlQ Qqj Qec QLE QnG Qfi QyX QoA Qo8 Qsg QbH QsR QbR Qqd Qoe QcB Qat QaE QbM QaY QeY Qak QaG QaL Qa5 QjU QpU.
Import QhO Qiy Qau Qhi Qio QaO QfN Qwx QxA Q63 QYR Qap QbKf QbMD Qky QbKa QiK QbMH Qor Qalg QcA Qeq Qd0 QO0 QaN QtI QbIx QpQ QbIy QaC Qa0 Qjn QUS Qqo QtW Qab Qac QbEL Qb3 QbJ3 QHG QbJ2 QcR Qnq QbMJ QbMI QbJ4 QIw QWM QR6 QaI QaA Qaq QaR Qas QaW QaQ QY Qa3 Qcm Qbs QbF QbML QcO QcE Qc9 QdK Qts Q1u Qbh QbMN QbMG QbMK QbJR Q9E QRP QbA Qci QRh Qb5 Qby QjH.
Import QDJ QPw QAm ProtectedGlobal Qe6 Qam.
Import QbJb QbJa Qnm Q0h Qay Qew QaeL Qfw QaU.
Import QbJ9 QbJg Qc4 Qdx QbI4 QVw Q18 SiteTracker QtK QbI8.
Import QT QN QJ Qaf QG QQ Qaa QbC QaT Qcl Qax Qbr Qya QsC Qaw Qae Qad QU QcG QbE QbN Qao QvC Qvr QEo QaZ Qzk QeA QfH Qcd Qan QZ QgP QaP QgO QDr QagU Qkj Qkc Qag QdJ QmO QJy QED Qagg QagV QahF.
Import QbMM QHU QxM Qxj Qp3 QqW Qrh Qfy Qbi Qm2 Qjg Qii Qj5 QbMO QQK QbJj QbMP QbHk QbJh QbI1 QzG Qcz QaYX QbJi QfZ Qvu.
Open Scope N_scope.
 
Import QbI1 QzG QbJh.
 
Lemma YfwX {F}(start en:state 64 F):mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start YvP en ->forall v,reached(Yi guestFn_ws_get_account_optional)en YJ5 v ->Yb5 v Yc9 Yc8 YG.
Proof.
intros M B Re v P;exact(proj2(YfnG start v QzG.YJ5 M B eq_refl(Yn _ _ _ _ _ _ Re P))).
Qed.
End QbMQ.
Module QbMR.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Qya Qix Qbe QbHk QbEj QbHd QbHz QT Qag Qax Qb9C QRq QzE Qan Qc4 Qdx Qvu Qh2 Qj5 Quf QQ Qab Qai Qcw QfR QiF Qaf QfZ Qao QJ QaV Qah QJe Qaa QN SiteTracker QG QJO Qau Qad QbJk QbMQ QDq.
Open Scope N_scope.
Local Opaque Yh evaluate.
Import asm.
Import Ast.
Import Parameters.
Import SourceSemantics.
Local Definition leaf_site:=YZH(strlit "ws_account_leaf").
Local Example leaf_excluded:forallb(YaG leaf_site Yl4)(functions guestAst)=true/\
forallb(YaG leaf_site Yjn)(functions guestAst)=true.
Proof. vm_compute;split;reflexivity. Qed.
Local Example nibble_same:forallb(Qag.entry_ok YOW Yf5R)(functions guestAst)=true/\
Qag.keeps_key YOW Yf5R YvP=true.
Proof. vm_compute;split;reflexivity. Qed.
Theorem YfwY input ctxt s0 k sys s t sp lower v base:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yi guestFn_process_unchecked_system_transaction in
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start main sys ->reached main sys YvP s ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->FLOOKUP(globals sys)(strlit "bs")=Some(ValWord base) ->w2n base<=w2n Yz ->YlP sp(globals s) ->lower<=clock t ->evaluate(YvP,s)=(Some(panSem.Return v),t) ->forall a,scratchStart<=w2n a ->w2n sp<=w2n a ->memory t a=memory s a.
Proof.
intros D start main M B Sys Path U P Base BsBound Ptr Time Run a High Cap.
pose proof(Yn _ _ _ _ _ _ Sys Path)as Root.
pose proof(YP _ _(proj1 M)_ _ Root)as C.
assert(Arena:Y8 s).
{ pose proof(evaluate_clock _ _ _ _ Run)as Clock.
refine(YkO leaf_site start s YvP lower(proj1 leaf_excluded)(proj2 leaf_excluded)eq_refl eq_refl _ _ _ M B U P eq_refl Root ltac:(lia)).
- vm_compute;reflexivity.
- destruct tag;reflexivity.
- intros tag tail;destruct tag;reflexivity. }
destruct(Arena)as(hp&fp&top& (H&_) &_&L&_).
destruct(Ycx3 input ctxt s0 k sys YvP s D Sys Path)as(bs&nib&G&N&Below).
assert(Nib:forall p u,reached YvP s p u ->FLOOKUP(globals u)YOW=Some(ValWord nib)).
{ intros p u A;rewrite(proj2(Yal _ _(proj1 nibble_same)_ _ _ _ C(proj2 nibble_same)A));exact N. }
assert(Fl:YjJ(Yky 0)s)by(exists hp;split;[exact H|split;[lia|exact L]]).
assert(Sponge:w2n YG<=scratchStart)by(apply N.leb_le;vm_compute;reflexivity).
assert(Top:w2n Yz<=w2n a)by exact High.
assert(Fit:w2n bs<=w2n Yz).
{ destruct(YHj input ctxt s0 k sys D Sys)as(b0&Bg&All).
destruct(All _ _ Path)as(G' &_);rewrite G in G';injection G' as<-.
rewrite Base in Bg;injection Bg as<-;exact BsBound. }
refine(Yfp1 s t a nib _ 0 C ltac:(lia)ltac:(lia)Top Nib Fl(YfwX start s M B Root)_ Run Logic.I).
refine(witness_decoder_high start s a sp M B(YZG input ctxt s0 k D)Root Ptr Cap High _).
intros u At.
pose proof(Ywm _ _ _ _ At)as Ex;rewrite Run in Ex;cbn[snd]in Ex.
refine(YkO YHt start u YvV lower decoder_call_writers decoder_call_setup
eq_refl eq_refl _ _ _ M B U P eq_refl(Yn _ _ _ _ _ _ Root At)ltac:(lia)).
- vm_compute;reflexivity.
- destruct tag;reflexivity.
- intros tag tail;destruct tag;reflexivity.
Qed.
Theorem YfwZ input ctxt s0 k sys s t sp lower v base:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yi guestFn_process_unchecked_system_transaction in
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start main sys ->reached main sys(Yi guestFn_ws_storage_root_of)s ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->FLOOKUP(globals sys)(strlit "bs")=Some(ValWord base) ->w2n base<=w2n Yz ->YlP sp(globals s) ->lower<=clock t ->evaluate(Yi guestFn_ws_storage_root_of,s)=(Some(panSem.Return v),t) ->forall a,scratchStart<=w2n a ->w2n sp<=w2n a ->memory t a=memory s a.
Proof.
intros D start main M B Sys Path U P Base Limit Ptr Time Run a High Cap.
pose proof(YP _ _(proj1 M)_ _(Yn _ _ _ _ _ _ Sys Path))as C.
cbn[Yi guestFn_ws_storage_root_of body]in Run.
destruct(YwB _ s s t _ _ _ _ _ v(lr0 _ _)Run)as(b&ls&rt&val&z&last&En&Body&L&Post& ->).
assert(Fn:FLOOKUP Yh(strlit "ws_get_account_optional")=Some([(strlit "addr",One)],(YvP,One)))by(vm_compute;reflexivity).
pose proof(Qh2.lookup_body _ _ _ _ _ _ _ _ _ C En Fn)as ->.
assert(Visit:reached main sys YvP(set_locals ls(dec_clock s))).
{ eapply reached_child;[exact Path|exact(bound_run _ _ _ _ _ _ _ _ _ En)]. }
assert(T:lower<=clock z).
{ pose proof(evaluate_clock _ _ _ _ Post)as E;change(clock last<=clock z)in E;exact(N.le_trans _ _ _ Time E). }
lazymatch type of Post with evaluate(?q,?y)=_=>pose proof(Yf7 _(YbV 8)q ltac:(vm_compute;reflexivity)y last _(Yc2 _ _ _ _ C L)Post)as Data;change(memory last a=memory s a);rewrite(f_equal fst Data:memory last=memory y)end.
exact(YfwY input ctxt s0 k sys _ z sp lower val base D M B Sys Visit U P Base Limit Ptr T Body a High Cap).
Qed.
Definition Yfwa {F}(x:state 64 F)sp lower floor:=forall site y args b ls rt z v,lreach YJe x site y ->YN site(strlit "ws_storage_trie")args ->QJ.entry_call y(strlit "ws_storage_trie")args b ls rt ->YlP sp(globals y) ->lower<=clock z ->evaluate(b,set_locals ls(dec_clock y))=(Some(panSem.Return v),z) ->Yu9 y z floor.
Theorem Yfwb input ctxt s0 k sys x t sp lower v base floor:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yi guestFn_process_unchecked_system_transaction in
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start main sys ->reached main sys YJe x ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->FLOOKUP(globals sys)(strlit "bs")=Some(ValWord base) ->w2n base<=w2n Yz ->YlP sp(globals x) ->lower<=clock t ->evaluate(YJe,x)=(Some(panSem.Return v),t) ->scratchStart<=floor ->w2n sp<=floor ->Yfwa x sp lower floor ->Yfiv x floor.
Proof.
intros D start main M B Sys Path U P Base Limit Ptr Time Run High Bound Trie site y f args b ls rt z val At Here Cases En Body.
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Sys Path))as Mx.
pose proof(Yfhi x y YJe sp site Mx Ptr(proj1(proj2 storage_cursor_checks))At)as K.
pose proof(reached_child _ _ _ _ _ _(Yac _ _ _ _ At)(QiF.call_child _ _ _ _ _ _ _ Here En))as Call.
pose proof(YaO _ _ _ _ Call)as T;rewrite Run,Body in T;cbn[snd]in T.
destruct Cases as[->| ->];[|exact(Trie site y args b ls rt z val At Here En K(N.le_trans _ _ _ Time T)Body)].
assert(Fn:FLOOKUP Yh(strlit "ws_storage_root_of")=Some([(strlit "addr",One)],(Yi guestFn_ws_storage_root_of,One)))by(vm_compute;reflexivity).
pose proof(Qh2.lookup_body _ _ _ _ _ _ _ _ _(Yc2 _ _ _ _(proj1 Mx)At)En Fn)as ->.
intros a A;exact(YfwZ input ctxt s0 k sys _ z sp lower val base D M B Sys(Yn _ _ _ _ _ _ Path Call)U P Base Limit K(N.le_trans _ _ _ Time T)Body a(N.le_trans _ _ _ High A)(N.le_trans _ _ _ Bound A)).
Qed.
End QbMR.
Module QbMS.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Qix QbHd QbHg QT Qax Qh2 QQ Qab Qai Qcw QfR QiF QJ Qaa QN SiteTracker QG Qaqh QbHa Qae Qau QcF QJe QbMR.
Open Scope N_scope.
Local Opaque Yh evaluate.
Import asm.
Import Ast.
Import Parameters SourceSemantics.
Import panProps.
Definition Yfwc {F}(h:state 64 F)(rec:word 64)lower:=forall x z v sp,reached(Yi guestFn_op_sload)h YJe x ->YlP sp(globals x) ->w2n sp<=w2n rec ->evaluate(YJe,x)=(Some(panSem.Return v),z) ->lower<=clock z ->Yfwa x sp lower(w2n rec).
Example trie_entry_excluded:forallb(YaG YfhG Yl4)(functions guestAst)=true/\
forallb(YaG YfhG Yjn)(functions guestAst)=true.
Proof. vm_compute;split;reflexivity. Qed.
Definition Yfwd {F}(h:state 64 F)lower:=forall en z v,reached(Yi guestFn_op_sload)h YvT en ->evaluate(YvT,en)=(Some(panSem.Return v),z) ->lower<=clock z ->exists hp ws item,Yo en hp/\sourceBase<=w2n ws/\YbX en hp ws item.
Theorem Yfwe {F}(start h:state 64 F)rec lower:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start(Yi guestFn_op_sload)h ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->Yfwd h lower ->Yfwc h rec lower.
Proof.
intros M Base H U P Cache x t r sp At Ptr Bound Run Time site y args b ls rt z v L Here En K T Body.
pose proof(Yn _ _ _ _ _ _ At(Yac _ _ _ _ L))as Site.
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ H Site))as My.
pose proof(Qh2.lookup_body _ _ _ _ _ _ _ _ _(proj1 My)En cache_decl)as ->.
pose proof(reached_child _ _ _ _ _ _ Site(QiF.call_child _ _ _ _ _ _ _ Here En))as Call.
set(e:=set_locals ls(dec_clock y))in*.
pose proof(Yn _ _ _ _ _ _ H Call)as Path.
destruct(Cache e z v Call Body T)as(hp&ws&item&Heap&Low&Ready).
assert(A:Y8 e).
{ refine(YkO YfhG start e YvT lower(proj1 trie_entry_excluded)(proj2 trie_entry_excluded)eq_refl eq_refl _ _ _ M Base U P _ Path _).
- vm_compute;reflexivity.
- destruct tag;reflexivity.
- intros tag tail;destruct tag;reflexivity.
- vm_compute;reflexivity.
- exact(N.le_trans _ _ _ T(evaluate_clock _ _ _ _ Body)). }
destruct A as(h0&fp&sp0&Pt&O).
assert(E:Yo e h0)by exact(proj1 Pt).
unfold Yo in E,Heap;rewrite Heap in E;injection E as<-.
change(FLOOKUP(globals e)(strlit "scratch_ptr")=Some(ValWord sp))in K.
rewrite(proj2(proj2 Pt))in K;injection K as ->.
intros a High;exact(Yfi6 e z hp fp sp ws item v(path_mapped _ _ _ _ M Path)Pt O Low Ready Body a(N.le_trans _ _ _ Bound High)).
Qed.
End QbMS.
Module QbMT.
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
Import QT QN QJ Qaf QG QQ Qaa QbC QaT Qcl Qax Qbr QzG Qya QsC Qaw Qae Qad QU QcG QbE Qbi QbN QC9 Qcy Qc1 QyE Qc4 Qdx Qeu QeM QnP QaY Qiy QbI Qdk QbH Qf4 QaC QlR QhW Qj9 Qnf QiP Qnw Qh1 QnI QlV Qlb Qlf Qd1 Qat QbR Qir Qay QeD QdU Qhm Qm7 QaO QbJ Qk8 QoE Qng QaL QfT Qdf QnN Qak QaG Qap Qbb QpO Qqg QfI Qa0 QaZ QdP QcX Qn8 Qmb Qah Qji Qa5 QZ Qfv Qpd Qo7 Qok Qp0 QpZ.
Import QqH Qp1 Qqc Qpx Qp4 QjP Qqr Qpk ProtectedGlobal Qmx Qfz Qa2.
Import Qp8 Qpo Qjy QnL QoC Qp9 Qo2 QaN Ql4 QoK Qau Qrm Qpl Qrp QrP QrQ QrZ QqC Qoi Qbj Qan Qkc Qcd Qj1 QmV QcU Qaj Qav QbL Qld Qll Qi3 Qao QaM Qcs Qco QfX QfR QbX Qbt Qag Qqp Qow QqO Qv6 QMQ QiU Qfl Qy8 Qrj Qqs Qvi Qga QwQ Qvr QgP Q4g Qzk QeA QfH QaP Qkx QqJ QwG QaU QaEu QiV Qam QY QQ7 Qbu Qa7 Qsa Quf QvC Qii Qcz QdJ QgO QDq QbG QDw Qai QyF Qvu QfZ Qi0 QQv QaK QaYU Qzv Qb4 QrE QaEx Qab Qcw Qeb QbQ QaQ QcC QeW Qac QaH Qaq Qfp Qdn QfU Qgj Qgh Qg8 Qdi Qjf QCg Qdy QdO QcQ Qgg Qc6 QqE Qp5 Qly QfF Qbm QaB Qfs Qv2 QnK Qb3 QvB Qfn QaX QiH QAe Qdm QaW QgI QcD Qbe QeK QdN QjO QjC QaCw Qsc Qbd QbB QaEp QaEt QBc Qbv QaYR QUh QeL QwY QlU QOh Qb8 QcF Qne Qcn QaS QfB QdD QaWw QCP Qb3P Qbs Qaap QaA QaV Qgs QfD Qha Qg3 Qe6 Qfk Qdq Qck Qf3 QfC Qbz Qda Qfy Qf2 Qdg QeG Qbw Qa4 QeB Qd4 QdQ Qem Qdl Qc9 QcE Qft Qf8 QdS Qgb QcV QeC Qhb Qgm Qg6 QgW Qge Qhj QfY Qhl Qg0 Qhn Qhg Qg4 Qho Qhf QgD QgL QeV QfW Qhu Qhw Qhk Qhq QhE QhA QhB Qgi Qfj QhG Qhx QcO Qg9 QdK QhJ Qht Qg7 QgX QgY Qbp Qcf Qd9 QhM QbW Qhp Qgz QbT QhY Qb2 QhR Qd7 Qhh QhV Qhc QhX QhZ QhP QeR Qfx Qcq QhL Qdw Qdp Qex Qaz QfA Qff Qa9 Qas Qb7 QeS Qev Qf0 QaD QbA Qdc Qa3 QfV Qh3 Qcm Qf6 Qbq Qb1 Qgr QcK QiS Qkn QdA Qgc Qgn Qj5 QgN Qc0 Qbh QaI Qard QeQ Qcp QjS Qare Qart Qars Qarr Q2M QiQ Qaru QuY Qarx Qark Qarj Qaro Qarp Qaqh Qarq QaeL Qew QdR Qiw Qoy Qgu QlG Qg1 Qdd Qbc Qbf Qlj QgM QmD QmE QlI Qjm QhS QmC Qip Ql6 QmK QkH Ql1 QmM QmN Qma QdB Qef Qnt Qeo Qk0 QgZ QjQ Qmc Qnb Qlu QjY Qlm Qjl Qiv QXB QXj Qme QKc Q3y Qlh QaY2 QkR QlD Qhi QaY3 QaY4 QfS QaCE QarV QNl QyJ QbP Qk4 Qfh Ql7 Qatr QauA Qc5 QgA Qri Q6a QcJ QfN Q4L Qou QsX Qaqj Qlk QsU Qf7 Q4i Qfc Q7c Qdr Qacp Qaql QN9 Qaqm QeE Q6E Qarv Qxz Qass QyY Qau8 QGn Qau9 Qast Qary QLz QuP QKN Qarz QaYI Qp2 QZW Qmd Qrh QAd QDB QEu QDW Qmn Qg5 QRN Qh0 QaE QjU QMh Qpm QQi QVB QVQ Qzm QTj QtX QF4 Qwa QSe QVa QUA QSu QWf QsL QVZ Qik QJO Q78 QrU Qa0a Qa0L Q5q Qa0o Qa0X Qa0G Qa0M Qa0x Qa0y Q6K Q4d QwB Qpc Qa11 QeY Qa0W Qfi Qy2 QaHm Qfw QaE1 QPf QvQ QaE2 Q3x QaE3 QXA QaER QgQ QGA QqF Q8R QaES Qos QaCL QYq QaET Q79 Q8U QHX Q8t Qk2 Q4Z Q8V QaNl Qb9 Qcj Qkm Qxa QnU QeP QbM Ql2 QdI Qi6 Qmk Qgy QlC QiO Qnl Qvk QxB Qph Qy3 QPu QLC QuW QSs QRW QSF QSG QyO QLR Qs6 QPK QSp Qx4 QTa Qs1 QSH QTI Ql5 QKb QTB QgH QQL QJC QK3 QT6 QTQ QTC QTp Qy5 QCG Qkt QIE QWT QWU QCD QUi QXl QXx QXu Qo0 QD0 QX7 QXm QX4 QabV QSl QYN Q3G QVz Qabb Qabf Qabc QoX Qof Qec QQc Quc QQA QSd QIp Qa1 Qr5 QQ6 QaAq QaAy QaJU QaJd QMZ QaJb QaJe QaJf QaJg QaJi QaAw QaJh QaAt QaJl Qby QaJm QaJn QaJt QaZQ QaJq QaJk QaZR QaZS QaZT QYh QaJo QaJr QaZV QaZU QaZW QaBs Q58 Qaat Qaav Qaaw QXt QaZp QaZk QaZd QaZg Qaax QaJV Qaay Qaaz Qab2 Qgo Qkr QjL QaXH Qix QTd QmO QDX QJy QaXz Qah7 Qqt Qaxl Qaxn Qaxp Qaxr Qaxo Qaxs QaNK QA3 Qvt Qpw Qpj QLf QLb QpR Qxw QLS QLJ Q8s Qcv Qanr QaXX Qbg Q7Z QaWx Qu7 Qaxu QbHa QaWv QaVI Qaxq QSq Qauo QRm QatU QWg QW3 QWX QXC Qawf QmF QtF Q7e QI9 Q0a QnH Qawd QatP Qat1 Qqh QBM Qawe QarL Q1f QiN Qhv Q0j Qawi QQe Q8n QOa QaAi QaB7 Q3w QaBB Q4Y Q3d QaB6 QyL QcT QaCb Q1a Q3n Q27 Q4t Q4f Q56 Q57 Q7l QLU Q2e QZV QZQ QaCM QaC6 QaCQ Q6n QaZy QaZz QaCR Qx0 Q7N QaCU QaCa QaCZ QabE Qab3 QabF QabH QaCc QabI Q8j QaBS QabG QabJ Qab4 Qab5 QabC QabD QabK QaCd QaCh Qaa1 QabL QabM QaBo QwP QAQ QOB QZv Q4I QabN Qawj Qawc QaC8 QaCF QJk QMB QaCK QRf QaCf Qawb QabO QawY Q9u QawX Qaxd Qol Qws Qsb Qaxe Qpr Q7Y QaEd QaE5 QBN QarM QYs QaDh QQp QOV QnO Qaxf Qaxg Q1K QA6 QcH Qa2b QrI Qtl QmJ QZB QZP Qe8 QzF QbD Qe9 QlJ Qpb QpA Qaxh Qjw QgV Qaxi QdH Qaxj Qaxk Qaxm Qaxw Qaxv Qaxx Qaxy Qaxz Qay1 Qay0 QlZ Qay2 Qay3 Qay4 Qay5 Qay6.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Definition Yfwf:=Eval vm_compute in grow_preparation 18(List.map strlit["ws_storage_root_of";"memeq";"htab_get";"decode_witness_to_mpt";"htab_set";"heap_mark";"alloc";
"keccak256";"trie_lookup";"heap_release";"rlp_decode_fully";"u256_from_be"]).
Definition Yfwg f:=existsb(fun k=>bool_decide(f=k))Yfwf.
Example cache_free_checked:forallb(YaG YfhG Yfwg)(functions guestAst)=true/\YfhG YvT=true.
Proof. vm_compute;split;reflexivity. Qed.
 
Lemma Yfwh {F}p(s u:state 64 F):code s=Yh ->excludes_site YfhG Yfwg p=true ->reached p s YvT u ->False.
Proof.
intros C X R;pose proof(YaU YfhG Yfwg(proj1 cache_free_checked)p s YvT u C X R)as Bad.
rewrite(proj2 cache_free_checked)in Bad;discriminate Bad.
Qed.
Lemma Yfwi {F}(s t:state 64 F)g e:evaluate(If g(panLang.Return e)Skip,s)=(None,t) ->t=s.
Proof.
intro E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;destruct(eval s g)as[[[test]| | ]|]in E;try discriminate E.
destruct(negb _)in E;[rewrite(evaluate_eqn(panLang.Return _))in E;cbn[evaluate_body]in E;destruct(eval s e)in E;[destruct(_<=?_)in E|];discriminate E|rewrite(evaluate_eqn Skip)in E;now injection E].
Qed.
Local Lemma entries_return_clock {F} root(s:state 64 F)p u:reached root s p u ->clock(snd(evaluate(root,s)))<=clock(snd(evaluate(p,u))).
Proof. intro Path;induction Path;[reflexivity|eapply N.le_trans;[exact IHPath|eapply YEn;eassumption]]. Qed.
Local Lemma storage_get_binding:Ycq=DecCall(strlit "r")(Comb[One;One;One;One])(strlit "ws_get_storage")[Var Local(strlit "addr");Var Local(strlit "key")](panLang.Return(Var Local(strlit "r"))).
Proof. reflexivity. Qed.
 
Theorem Yfwj input ctxt s0 k sys before cache h lower ws item:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yi guestFn_process_unchecked_system_transaction)sys ->reached(Yi guestFn_process_unchecked_system_transaction)sys Ycq before ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->Yba start ws ->Yo before h ->w2n h<=w2n Yz ->YbX before h ws item ->lower<=clock(snd(evaluate(Ycq,before))) ->reached Ycq before YvT cache ->exists h',Yo cache h' /\YbX cache h' ws item.
Proof.
intros D start Sys Pre U P Work H Hi WC Time Path.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Sys Pre))as Mb.
pose proof(proj1 Mb)as Cb.
rewrite storage_get_binding in Path,Time.
destruct(Ya2 _ _ _ _ Path)as[(Bad&_)|(p&u&Edge&Tail)];[discriminate Bad|].
pose proof Edge as Edge0;inversion Edge;subst.
2:{ exfalso;destruct(Ya2 _ _ _ _ Tail)as[(Bad&_)|(q&e&No&_)];[discriminate Bad|inversion No]. }
match goal with Enter:QJ.entry_call before _ _ _ _ _|-_=>pose proof Enter as(vs&_&Lookup&_)end.
assert(Decl:FLOOKUP Yh(strlit "ws_get_storage")=Some([(strlit "addr",One);(strlit "key",One)],(YxW,Comb[One;One;One;One])))by(vm_compute;reflexivity).
unfold lookup_code in Lookup;rewrite Cb,Decl in Lookup;destruct(_&&_)%bool in Lookup;[injection Lookup as<- _ _|discriminate Lookup].
pose proof(reached_child _ _ _ _ _ _(reached_root _ _)Edge0)as R1.
lazymatch type of Tail with reached _ ?en _ _=>set(en1:=en)in*end.
assert(C1:code en1=Yh)by exact Cb.
unfold YxW in Tail,R1;cbn[Yi guestFn_ws_get_storage body]in Tail,R1.
 
destruct(Ya2 _ _ _ _ Tail)as[(Bad&_)|(p1&u1&E1&T1)];[discriminate Bad|].
pose proof E1 as E1c;inversion E1;subst.
all:try solve[exfalso;refine(Yfwh _ _ _ _ _ T1);first[exact C1|match goal with Enter:QJ.entry_call _ ?f _ _ _ _|-_=>let A:=fresh in assert(A:Yfwg f=true)by(vm_compute;reflexivity);exact(Yer _ _(proj1 cache_free_checked)_ _ _ _ _ _ C1 Enter A)end]].
match goal with|Enter:QJ.entry_call en1 _ _ ?b _ _,Run:evaluate(?b,?x)=(Some(panSem.Return _),?y)|-_=>rename Enter into Enter1;rename Run into RootRun;set(e0:=x)in*;set(z0:=y)in*end.
pose proof Enter1 as(vs1&_&Look1&_).
assert(RootDecl:FLOOKUP Yh(strlit "ws_storage_root_of")=Some([(strlit "addr",One)],(Yi guestFn_ws_storage_root_of,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look1;rewrite C1,RootDecl in Look1;destruct(_&&_)%bool in Look1;[injection Look1 as Eb _ _|discriminate Look1].
rewrite<-Eb in RootRun;change(evaluate(Yi guestFn_ws_storage_root_of,e0)=(Some(panSem.Return val),z0))in RootRun.
assert(R2:reached(DecCall(strlit "r")(Comb[One;One;One;One])(strlit "ws_get_storage")[Var Local(strlit "addr");Var Local(strlit "key")](panLang.Return(Var Local(strlit "r"))))before(Yi guestFn_ws_storage_root_of)e0).
{ rewrite<-Eb in Enter1;refine(Yn _ _ _ _ _ _ R1(reached_child _ _ _ _ _ _(reached_root _ _)_));eapply bound_run;exact Enter1. }
assert(Clock:lower<=clock z0).
{ pose proof(entries_return_clock _ _ _ _ R2)as Cl;rewrite RootRun in Cl;cbn[snd]in Cl;lia. }
rewrite<-storage_get_binding in R2.
destruct(YeqQ input ctxt s0 k sys e0 z0 lower h h ws item _ D Sys(Yn _ _ _ _ _ _ Pre R2)U P
H(conj(N.le_refl _)Hi)Work(YwO before e0 h ws item eq_refl WC)RootRun Clock)as(stop&Hz&Bz&Wz&_).
lazymatch type of T1 with reached _ ?x _ _=>set(u1:=x)in*end.
assert(Me0:mapped e0)by exact(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Sys(Yn _ _ _ _ _ _ Pre R2))).
assert(Cu1:code u1=Yh)by exact(proj1(YQ _ _ _ _ RootRun Me0)).
 
destruct(Ya2 _ _ _ _ T1)as[(Bad&_)|(p2&v2&E2&T2)];[discriminate Bad|].
inversion E2;subst.
all:try solve[exfalso;refine(Yfwh _ _ _ _ _ T2);first[exact Cu1|match goal with Enter:QJ.entry_call _ ?f _ _ _ _|-_=>let A:=fresh in assert(A:Yfwg f=true)by(vm_compute;reflexivity);exact(Yer _ _(proj1 cache_free_checked)_ _ _ _ _ _ Cu1 Enter A)end]].
match goal with|Enter:QJ.entry_call u1 _ _ ?b _ _,Run:evaluate(?b,?x)=(Some(panSem.Return _),?y)|-_=>rename Enter into Enter2;rename Run into EqRun;set(e1:=x)in*;set(z2:=y)in*end.
pose proof Enter2 as(vs2&_&Look2&_).
assert(EqDecl:exists ps sh,FLOOKUP Yh(strlit "memeq")=Some(ps,(Yi guestFn_memeq,sh)))by(eexists;eexists;vm_compute;reflexivity).
destruct EqDecl as(ps&sh&EqD).
unfold lookup_code in Look2;rewrite Cu1,EqD in Look2;destruct(_&&_)%bool in Look2;[injection Look2 as Eb2 _ _|discriminate Look2].
rewrite<-Eb2 in EqRun.
assert(EqFr:Yl z2=Yl e1)by exact(Y09 e1 z2 _ Cu1 EqRun).
lazymatch type of T2 with reached _ ?x _ _=>set(u2:=x)in*end.
assert(Cu2:code u2=Yh).
{ change(code(Yl u2)=Yh);change(code(Yl z2)=Yh);rewrite EqFr;exact Cu1. }
 
destruct(Ya2 _ _ _ _ T2)as[(Bad&_)|(p3&v3&E3&T3)];[discriminate Bad|].
inversion E3;subst.
all:try solve[exfalso;refine(Yfwh _ _ _ _ _ T3);first[exact Cu2|(match goal with R:evaluate(_,?e)=(_,?z)|-code _=Yh=>change(code z=Yh);rewrite(proj1(proj2(proj2(proj2(proj2(proj2(proj2(evaluate_invariants _ _ _ _ R))))))));exact Cu2 end)|(lazymatch goal with|-excludes_site _ _ _=true=>vm_compute;reflexivity end)]].
match goal with Skip:evaluate(If _ _ _,u2)=(None,?w)|-_=>pose proof(Yfwi _ _ _ _ Skip)as Same;subst w end.
 
destruct(Ya2 _ _ _ _ T3)as[(Bad&_)|(p4&v4&E4&T4)];[discriminate Bad|].
inversion E4;subst.
all:try solve[exfalso;refine(Yfwh _ _ _ _ _ T4);first[exact Cu2|(match goal with R:evaluate(_,?e)=(_,?z)|-code _=Yh=>change(code z=Yh);rewrite(proj1(proj2(proj2(proj2(proj2(proj2(proj2(evaluate_invariants _ _ _ _ R))))))));exact Cu2 end)|(lazymatch goal with|-excludes_site _ _ _=true=>vm_compute;reflexivity end)|match goal with Enter:QJ.entry_call _ ?f _ _ _ _|-_=>let A:=fresh in assert(A:Yfwg f=true)by(vm_compute;reflexivity);exact(Yer _ _(proj1 cache_free_checked)_ _ _ _ _ _ Cu2 Enter A)end]].
match goal with Enter:QJ.entry_call u2 _ _ ?b _ _|-_=>rename Enter into Enter4 end.
pose proof Enter4 as(vs4&_&Look4&_).
unfold lookup_code in Look4;rewrite Cu2,cache_decl in Look4;destruct(_&&_)%bool in Look4;[injection Look4 as<- _ _|discriminate Look4].
assert(Fr:forall x,Yl x=Yl u2 ->Yl x=Yl z0).
{ intros x Ex;rewrite Ex;change(Yl z2=Yl z0);rewrite EqFr;reflexivity. }
destruct(Ya2 _ _ _ _ T4)as[(_& <-)|(p5&v5&E5&T5)].
- lazymatch goal with|-exists _,Yo ?c _/\_=>assert(F0:Yl c=Yl z0)by(apply Fr;reflexivity);exists stop;split;[change(Yo(Yl c)stop);rewrite F0;exact Hz|exact(YwO z0 c stop ws item F0 Wz)]end.
- exfalso;unfold YvT in E5;cbn[Yi guestFn_ws_storage_trie body]in E5.
inversion E5;subst;refine(Yfwh _ _ _ _ _ T5);first[exact Cu2|(match goal with R:evaluate(_,?e)=(_,?z)|-code _=Yh=>change(code z=Yh);rewrite(proj1(proj2(proj2(proj2(proj2(proj2(proj2(evaluate_invariants _ _ _ _ R))))))));exact Cu2 end)|(lazymatch goal with|-excludes_site _ _ _=true=>vm_compute;reflexivity end)].
Qed.
 
Local Abbreviation index_body:=(Yi guestFn_idx_start_storage).
End QbMT.
Module QbMU.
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
Import Qao Qam Qax Q2M Qaqh QbHa.
Definition Yfwk(p:prog 64):=YfhG p||match p with|panLang.Call _ f _|DecCall _ _ f _ _=>bool_decide(f=strlit "ws_get_storage") &&negb(bool_decide(p=Ycq))
|_=>false end.
Definition Yfwl f:=negb(bool_decide(f=strlit "ws_storage_trie")).
Definition Yfwm:=excludes_site Yfwk Yfwl.
Definition Yfwn(d:funname*(list(varname*shape)*(prog 64*shape))):=bool_decide(fst d=strlit "ws_get_storage")||YaG Yfwk Yfwl d.
Example checked_reader_table:forallb Yfwn(functions guestAst)=true.
Proof. vm_compute;match goal with|-context[?d(?a= ?b)]=>destruct(d(a=b));[reflexivity|congruence]end. Qed.
Lemma Yfwo fs f ps b sh:FLOOKUP(FUPDATE_LIST FEMPTY fs)f=Some(ps,(b,sh)) ->forallb Yfwn fs=true ->f<>strlit "ws_get_storage" ->Yfwl f=true ->Yfwm b=true.
Proof.
intros L T N A;rewrite FLOOKUP_FUPDATE_LIST in L;destruct(ALOOKUP _ _)as[v|]eqn:V;[|discriminate L];injection L as ->.
apply ALOOKUP_In in V;apply List.in_rev in V;rewrite forallb_forall in T;specialize(T _ V).
unfold Yfwn,YaG in T;cbn[fst snd]in T;rewrite A in T;destruct(bool_decide _)eqn:B;[apply bool_decide_spec in B;contradiction|exact T].
Qed.
Local Opaque guestAst.
Lemma Yfwp {F} p(s:state 64 F)f args b ls rt:code s=Yh ->QJ.entry_call s f args b ls rt ->YN p f args ->negb(Yfwk p)=true ->Yfwl f=true ->Yfwm b=true \/p=Ycq.
Proof.
intros C(vs&_&L&_)Here Good A.
destruct(decide(f=strlit "ws_get_storage"))as[->|N].
- right;apply Bool.negb_true_iff in Good;apply Bool.orb_false_iff in Good as[_ Test].
destruct p;cbn[YN]in Here;try contradiction;destruct Here as[->_];change(bool_decide(strlit "ws_get_storage"=strlit "ws_get_storage"))with true in Test;rewrite Bool.andb_true_l in Test;apply Bool.negb_false_iff in Test;now apply bool_decide_spec in Test.
- left;unfold lookup_code in L;rewrite C in L.
destruct(FLOOKUP Yh f)as[[ps[q sh]]|]eqn:D;[|discriminate L].
destruct(_&&_)%bool in L;[injection L as<- _ _|discriminate L].
exact(Yfwo _ _ _ _ _ D checked_reader_table N A).
Qed.
Lemma Yfwq {F} p(s:state 64 F)q u:code s=Yh ->child_run p s q u ->Yfwm p=true ->Yfwm q=true \/p=Ycq.
Proof.
intros C Step;destruct Step;unfold Yfwm;cbn[excludes_site];intros Q;try solve[left;exact Q];apply andb_true_iff in Q as[Good Q];try solve[left;exact Q].
- apply andb_true_iff in Q;tauto.
- apply andb_true_iff in Q;tauto.
- apply andb_true_iff in Q;left. clear Good;destruct(negb _);tauto.
- apply(Yfwp(panLang.Call kind f args)_ _ _ _ _ _ C H(conj eq_refl eq_refl)Good).
destruct kind as[[dst[[tag[k h]]|]]|];try exact Q;apply andb_true_iff in Q;tauto.
- apply(Yfwp(DecCall key sh f args q)_ _ _ _ _ _ C H(conj eq_refl eq_refl)Good);apply andb_true_iff in Q;tauto.
- apply andb_true_iff in Q;tauto.
- apply andb_true_iff in Q;tauto.
Qed.
Theorem Yfwr {F}(h en:state 64 F):code h=Yh ->reached(Yi guestFn_op_sload)h YvT en ->exists before,reached(Yi guestFn_op_sload)h Ycq before/\
reached Ycq before YvT en.
Proof.
intros C R;assert(All:forall p u,reached(Yi guestFn_op_sload)h p u ->Yfwm p=true \/exists before,reached(Yi guestFn_op_sload)h Ycq before/\
reached Ycq before p u).
{ intros p u Site;induction Site;[left;vm_compute;reflexivity|].
destruct IHSite as[Safe|(v&At&Within)].
- destruct(Yfwq _ _ _ _(YP _ _ C _ _ Site)H Safe)as[S| ->];[left;exact S|].
right;eexists;split;[exact Site|eapply reached_child;[apply reached_root|exact H]].
- right;exists v;split;[exact At|eapply reached_child;eassumption]. }
destruct(All _ _ R)as[Bad|Ok];[discriminate Bad|exact Ok].
Qed.
Import SourceSemantics Parameters.
Import QbMS QbMT Qb8 QQ QG Qai Qab Qae Qad QcF Qan QaV Qaa.
Definition Yfws {F}(start h:state 64 F):=forall before,reached(Yi guestFn_op_sload)h Ycq before ->exists hp ws item,Yo before hp/\w2n hp<=w2n Yz/\
Yba start ws/\YbX before hp ws item.
Theorem Yfwt input ctxt s0 k sys h lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yi guestFn_process_unchecked_system_transaction in
mapped start ->reached QG.entry_call start main sys ->reached main sys(Yi guestFn_op_sload)h ->lower<=clock(snd(evaluate(main,sys))) ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->Yfws start h ->Yfwd h lower.
Proof.
intros D start main M Sys At Time U P Before en z v Cache Run End.
destruct(Yfwr h en(YP _ _(proj1 M)_ _(Yn _ _ _ _ _ _ Sys At))Cache)as(x&Mark&Tail).
destruct(Before x Mark)as(hp&ws&item&Heap&Limit&Work&Ready).
pose proof(Yn _ _ _ _ _ _ At Mark)as Site.
destruct(Yfwj input ctxt s0 k sys x en hp lower ws item D Sys Site U P Work Heap Limit Ready(N.le_trans _ _ _ Time(YaO _ _ _ _ Site))Tail)as(next&H&R).
exists next,ws,item;split;[exact H|split;[|exact R]].
exact(N.le_trans sourceBase(w2n YG)_ ltac:(vm_compute;discriminate)(proj1 Work)).
Qed.
End QbMU.
Module QbMV.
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
Import QbU Qao QN QT QJ Qaf Qax Q4z QjO SiteTracker QaF.
Import QQX Q8z QZI Qaa QzE QbEA Q2M QbEl Qci Qh2 QcI QbMU QZ4 Qb8 Qbv Qaz Qa6 QQ QcF.
Definition world_mark:=YZH(strlit "ws_get_storage").
Definition read_helpers:=Eval vm_compute in grow_preparation 20(source_callees Yfz).
Definition read_member:=Ydx read_helpers.
Definition Yfwu:=Eval vm_compute in grow_preparation 20(List.filter(fun f=>negb(bool_decide(f=strlit "get_storage")))(callees(Yi guestFn_op_sload))).
Definition Yfwv:=Ydx Yfwu.
Example storage_scope_checks:forallb(YaG world_mark read_member)(functions guestAst)=true/\
forallb(YaG(fun _=>false)read_member)(functions guestAst)=true/\
excludes_site(fun _=>false)read_member Yfz=true/\
forallb(YaG world_mark Yfwv)(functions guestAst)=true/\
forallb(fun f=>bool_decide(f=strlit "get_storage")||Yfwv f)(callees(Yi guestFn_op_sload))=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem Yfww {F}(h y:state 64 F):code h=Yh ->reached(Yi guestFn_op_sload)h Ycq y ->exists site x args ls rt,lreach(Yi guestFn_op_sload)h site x/\
YN site(strlit "get_storage")args/\
QJ.entry_call x(strlit "get_storage")args Yfz ls rt/\
lreach Yfz(set_locals ls(dec_clock x))Ycq y.
Proof.
intros C At.
destruct storage_scope_checks as(M&G&B&Outside&All).
destruct(YfX5 _ _ _ _ At)as[L|(site&x&f&args&b&ls&rt&L&Here&En&Rest)].
{ exfalso;refine(YmK _ _ _ _(strlit "ws_get_storage") [Var Local(strlit "addr");Var Local(strlit "key")]_ L(conj eq_refl eq_refl));vm_compute;reflexivity. }
pose proof(Yc2 _ _ _ _ C L)as Cx.
pose proof(YKc _ _ _ _(Qci.lreach_sub _ _ _ _ L)Here)as In.
pose proof(proj1(forallb_forall _ _)All f In)as Cases.
apply orb_true_iff in Cases as[Get|Other].
- apply bool_decide_spec in Get;subst f.
assert(Fn:FLOOKUP Yh(strlit "get_storage")=Some([(strlit "addr",One);(strlit "key",One)],(Yfz,Comb[One;One;One;One])))by(vm_compute;reflexivity).
pose proof(Qh2.lookup_body _ _ _ _ _ _ _ _ _ Cx En Fn)as ->.
exists site,x,args,ls,rt;split;[exact L|split;[exact Here|split;[exact En|]]].
exact(YM3 _ _ _(set_locals ls(dec_clock x))_ _ M G B Cx Rest eq_refl).
- pose proof(Yer _ _ Outside _ _ _ _ _ _ Cx En Other)as Check.
pose proof(YaU _ _ Outside _(set_locals ls(dec_clock x))_ _ Cx Check Rest)as Bad.
discriminate Bad.
Qed.
Import QbMS Qai Qab QG.
Import SourceSemantics Parameters.
Definition Yfwx {F}(start h:state 64 F)bs pl rows n bo arr tx log builder msg fence first:=forall site x args ls rt,lreach(Yi guestFn_op_sload)h site x ->YN site(strlit "get_storage")args ->QJ.entry_call x(strlit "get_storage")args Yfz ls rt ->FLOOKUP(globals x)sk_key=Some(ValWord(YE bs)) /\
exists ws item,Yba start ws/\Yfal ws item bs/\
Yfad ws item(set_locals ls(dec_clock x))bs pl rows n bo arr tx log builder msg fence first.
Theorem Yfwy {F}(start h:state 64 F)bs pl rows n bo arr tx log builder msg fence first:mapped h ->Yak bs tx ->Yfwx start h bs pl rows n bo arr tx log builder msg fence first ->Yfws start h.
Proof.
intros M Order Get y At.
destruct(Yfww h y(proj1 M)At)as(site&x&args&ls&rt&L&Call&En&Inside).
destruct(Get site x args ls rt L Call En)as(Sk&ws&item&Work&Key&Layout).
pose proof(path_mapped _ _ _ _ M(Yac _ _ _ _ L))as Mx.
destruct(Yfan(set_locals ls(dec_clock x))y ws item bs pl rows n bo arr tx log builder msg fence first
Ycq[Var Local(strlit "addr");Var Local(strlit "key")]Mx Key Layout Sk Order Inside(conj eq_refl eq_refl))as(hp&Heap&_&Limit&_&Cache).
exists hp,ws,item;exact(conj Heap(conj Limit(conj Work Cache))).
Qed.
Theorem Yfwz input ctxt s0 k sys h lower bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yi guestFn_process_unchecked_system_transaction in
mapped start ->reached QG.entry_call start main sys ->reached main sys(Yi guestFn_op_sload)h ->lower<=clock(snd(evaluate(main,sys))) ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->Yak bs tx ->Yfwx start h bs pl rows n bo arr tx log builder msg fence first ->Yfwd h lower.
Proof.
intros D start main M Sys At Time U P Order Get.
exact(Yfwt input ctxt s0 k sys h lower D M Sys At Time U P(Yfwy start h bs pl rows n bo arr tx log builder msg fence first(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Sys At))Order Get)).
Qed.
End QbMV.
Module QbMW.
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
Import Qeb QPQ QaB Qcy Qar QT QU Qan Qaj QU2 QgT QlU QQ QbS Qaj8 Qs4 Qn5 QML Qxn Q5I QSw QWq Qab Qai QiQ QJ Qb8 Qgl Qac Qaa Qbh QaI QaR QNe QG QaQ Qae Qbo QxJ.
Open Scope N_scope.
 
Section AccountWatch.
Variable base:word 64.
Theorem Yfx0 {F} root(start s t s0:state 64 F)key ret bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qar.builder_region)msg fence first(owns:word 64->N->Prop):let RM:=fun u=>Yao u bs pl rows n bo arr tx log builder msg fence first in
let RO:=fun u=>Y7 u bs tx msg fence first owns in
mapped start ->reached root start block_lookup_tail s ->RM s ->RO s ->frozen owns base s0 s ->owns bs 80 ->owns tx 72 ->owns fence(w2n first-w2n fence) ->YeW s bs key ->Ya s(strlit "addr")key ->YGF root start(fun u=>RM u/\RO u/\frozen owns base s0 u) ->evaluate(block_lookup_tail,s)=(Some(panSem.Return ret),t) ->RM t/\RO t/\frozen owns base s0 t.
Proof.
intros RM RO Map Visit Tables TablesO Fz BsR TxR MsgR Phase Addr Witness Run.
pose proof(path_mapped _ _ _ _ Map Visit)as Ms.
destruct(Ypq _ _ s t key ret Visit(proj1 Ms)Addr Run)as[Frame|(mark&marked&before&done_&value&AtMark&Entry&Key&Write&Next&_&AtWitness&Read&Exit)].
- exact(conj(Ycm s t _ _ _ _ _ _ _ _ _ _ _ _ Frame Tables)(conj(Yhg s t _ _ _ _ _ _ Frame TablesO)(frozen_frame owns base s0 s t Frame Fz))).
- assert(Mm:mapped mark)by(change(mapped(Yl mark));rewrite Entry;exact Ms).
pose proof(Ycm s mark _ _ _ _ _ _ _ _ _ _ _ _ Entry Tables)as Tm.
pose proof(Yhg s mark _ _ _ _ _ _ Entry TablesO)as TmO.
pose proof(frozen_frame owns base s0 s mark Entry Fz)as Fm.
assert(Tz:RM marked/\RO marked).
{ destruct(Yio s mark bs key Entry Phase)as[(Linked&Lo&Hi)|Heap].
- split;[exact(proj1(Y7B mark marked bs pl rows n bo arr tx log builder msg fence first
key value Tm Linked Lo Hi Mm Key Write))|].
exact(proj1(Yf5t mark marked bs pl rows n bo arr tx log builder msg fence first owns
key value TmO BsR TxR MsgR Linked Lo Hi Mm Key Write)).
- split;[exact(YdcR mark marked bs pl rows n bo arr tx log builder msg fence first
key value Tm Heap Mm Key Write)|].
exact(Yf5u mark marked bs pl rows n bo arr tx log builder msg fence first owns
key value TmO BsR TxR MsgR Heap Mm Key Write). }
pose proof(frozen_owned owns base s0 mark marked(Yfa9 mark marked bs tx msg fence first owns value TmO Mm Write)Fm)as Fz2.
destruct Tz as(Tz&TzO).
pose proof(Ycm marked before _ _ _ _ _ _ _ _ _ _ _ _ Next Tz)as Tb.
pose proof(Yhg marked before _ _ _ _ _ _ Next TzO)as TbO.
destruct(Witness before done_ ret AtWitness(conj Tb(conj TbO(frozen_frame owns base s0 marked before Next Fz2)))Read)as(Wd&WdO&WdF).
exact(conj(Ycm done_ t _ _ _ _ _ _ _ _ _ _ _ _ Exit Wd)(conj(Yhg done_ t _ _ _ _ _ _ Exit WdO)(frozen_frame owns base s0 done_ t Exit WdF))).
Qed.
Local Definition optional_tail_t:=YmT(Yi guestFn_get_account_optional).
Theorem Yfx1 {F} root(start s t s0:state 64 F)key ret bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qar.builder_region)msg fence first(owns:word 64->N->Prop):let RM:=fun u=>Yao u bs pl rows n bo arr tx log builder msg fence first in
let RO:=fun u=>Y7 u bs tx msg fence first owns in
mapped start ->reached root start(Yi guestFn_get_account_optional)s ->RM s ->RO s ->frozen owns base s0 s ->owns bs 80 ->owns tx 72 ->owns fence(w2n first-w2n fence) ->account_key_phase true s tx key ->YeW s bs key ->Ya s(strlit "addr")key ->YGF root start(fun u=>RM u/\RO u/\frozen owns base s0 u) ->evaluate(Yi guestFn_get_account_optional,s)=(Some(panSem.Return ret),t) ->RM t/\RO t/\frozen owns base s0 t.
Proof.
intros RM RO Map Visit Tables TablesO Fz BsR TxR MsgR Phase Block Addr Witness Run.
pose proof(path_mapped _ _ _ _ Map Visit)as Ms.
rewrite(proj1 installed_account_marks)in Run.
destruct(YaD(YdZ 8 "addr")optional_tail_t s t ret eq_refl Run)as(u&Mark&Tail).
destruct(account_mark_step true s u bs pl rows n bo arr tx log builder msg fence first key
Tables Phase Ms Addr Mark)as(Ru&PhaseU).
destruct(Yf5k true s u bs pl rows n bo arr tx log builder msg fence first owns key
TablesO BsR TxR MsgR Phase Ms Addr Mark)as(RuO&_).
pose proof(frozen_owned owns base s0 s u(Yfa8 s u bs tx msg fence first owns(Build_record_table 8 20 24 32)"addr" key TablesO(or_introl eq_refl)Ms Addr Mark)Fz)as Fu.
pose proof(YZS s u bs pl rows n bo arr tx log builder msg fence first key
Tables Block Ms Addr Mark)as BlockU.
assert(AtTail:reached root start optional_tail_t u).
{ rewrite(proj1 installed_account_marks)in Visit;exact(reached_child _ _ _ _ _ _ Visit(seq_right_run _ _ _ _ Mark)). }
pose proof(path_mapped _ _ _ _ Map AtTail)as Mu.
pose proof(YDM s u key Addr Mark)as Au.
destruct(Yya _ _ u t key ret AtTail(proj1 Mu)Au Tail)as[Same|(mark&marked&last&value&AddrM&Entry&MarkM&AtBlock&Read&Exit)].
- exact(conj(Ycm u t _ _ _ _ _ _ _ _ _ _ _ _ Same Ru)(conj(Yhg u t _ _ _ _ _ _ Same RuO)(frozen_frame owns base s0 u t Same Fu))).
- assert(Mm:mapped mark)by(change(mapped(Yl mark));rewrite Entry;exact Mu).
pose proof(Ycm u mark _ _ _ _ _ _ _ _ _ _ _ _ Entry Ru)as Rm.
pose proof(Yhg u mark _ _ _ _ _ _ Entry RuO)as RmO.
pose proof(frozen_frame owns base s0 u mark Entry Fu)as Fm.
destruct(account_mark_step false mark marked bs pl rows n bo arr tx log builder msg fence first key
Rm(account_key_phase_frame false u mark tx key Entry(PhaseU eq_refl))Mm AddrM MarkM)as(Rmark&_).
destruct(Yf5k false mark marked bs pl rows n bo arr tx log builder msg fence first owns key
RmO BsR TxR MsgR(account_key_phase_frame false u mark tx key Entry(PhaseU eq_refl))Mm AddrM MarkM)as(RmarkO&_).
pose proof(frozen_owned owns base s0 mark marked(Yfa8 mark marked bs tx msg fence first owns(Build_record_table 8 20 24 32)"addr" key RmO(or_introl eq_refl)Mm AddrM MarkM)Fm)as Fmk.
pose proof(YZS mark marked bs pl rows n bo arr tx log builder msg fence first key
Rm(Yio u mark bs key Entry BlockU)Mm AddrM MarkM)as BlockZ.
destruct(Yfx0 root start marked last s0 key value bs pl rows n bo arr tx log
builder msg fence first owns Map AtBlock Rmark RmarkO Fmk BsR TxR MsgR BlockZ(YDM mark marked key AddrM MarkM)Witness Read)as(Lm&Lo&Lf).
exact(conj(Ycm last t _ _ _ _ _ _ _ _ _ _ _ _ Exit Lm)(conj(Yhg last t _ _ _ _ _ _ Exit Lo)(frozen_frame owns base s0 last t Exit Lf))).
Qed.
Lemma Yfx2 {F}(u:state 64 F)bs tx msg fence first owns hp a:Y7 u bs tx msg fence first owns ->Yo u hp ->tracked owns base a ->w2n a+8<=w2n hp.
Proof.
intros(h&old&fresh&warm&H&_&_&_&_&_&_&_&_&_&_&_&_&_&_&Bounds)Hp(_&b&len&O&C1&C2).
unfold Yo in H,Hp;rewrite Hp in H;injection H as ->.
destruct(Bounds b len O)as(_&_&E);lia.
Qed.
 
Lemma Yfx3 input ctxt initial k sys s t ret0 lower bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qar.builder_region)msg fence first(owns:word 64->N->Prop)(s0:state 64 HostMemory.HostMemory):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let start:=set_clock k initial in
reached QG.entry_call start(Yi guestFn_get_account)s ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->evaluate(Yi guestFn_get_account,s)=(Some(panSem.Return ret0),t) ->lower<=clock t ->reached QG.entry_call start(Yi guestFn_process_unchecked_system_transaction)sys ->reached(Yi guestFn_process_unchecked_system_transaction)sys(Yi guestFn_get_account)s ->Yba start base ->owns base 40 ->w2n YG<=w2n bs ->owns(n2w 88)(w2n bs+80-88) ->YGF(Yi guestFn_get_account)s(fun u=>Yao u bs pl rows n bo arr tx log builder msg fence first/\Y7 u bs tx msg fence first owns/\frozen owns base s0 u).
Proof.
intros D start Root U P Run Low Sys At Work Below Sponge P88 en last v AtW(Rm&Ro&Fz)Read.
destruct(Yf60 input ctxt initial k s t ret0 lower bs pl rows n bo arr tx log builder msg fence first owns D Root U P Run Low Sponge P88 en last v AtW(conj Rm Ro)Read)as(Rl&Rol).
split;[exact Rl|split;[exact Rol|]].
pose proof(Qaa.Yn _ _ _ _ _ _ Root AtW)as Visit.
destruct Work as(Front&_&_&nib&Nib&Before).
pose proof(eq_trans(Ykk input ctxt initial k sys after_block_read en D Sys(Qaa.Yn _ _ _ _ _ _ At AtW))Nib)as NibNow.
pose proof Rm as(hp&old&fresh&warm&H&Al&Hi&BsTx&TxF&Fence&Msg&First&Bs&_).
pose proof Ro as(h&os&fs&ws&Hh&_&_&_&_&_&_&_&_&_&_&_&_&_&_&Bounds).
unfold Yo in Hh,H;rewrite H in Hh;injection Hh as<-.
pose proof(Bounds base 40 Below)as Fit.
pose proof(Ya6 _ _ _ _ _ _ _ _ AtW Run Read)as Tl.
destruct(Yxk input ctxt initial k en last lower base hp nib v D Visit U P ltac:(lia)H Al ltac:(lia)Front NibNow Before Read)as(next&Hn&Aln&Span&BG&TG&Dom&Be&Keep).
intros a T;rewrite(Keep a(proj1 T)(Yfx2 en bs tx msg fence first owns hp a Ro H T));exact(Fz a T).
Qed.
 
End AccountWatch.
End QbMW.
Module QlS.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import panLang.
Import QaA QZ4 QcI Qjp QY QT Qag QU Qax QQ QgH QSw QaR QN Qaq Qas Qne QaQ QuY Qae Qa3 Qcp Qad.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Import extra.
Import ListNotations.
Import alignment.
Definition Ymu ws item bs pl rows n bo arr tx log builder fence first b len:=YS bs pl rows n bo arr tx log builder fence first b len \/YnZ ws item b len.
Lemma YEW {F}(s:state 64 F)ws item kb bs pl rows n bo arr tx log builder msg fence first:YbG s ws item kb bs pl rows n bo arr tx log builder msg fence first ->Y7 s bs tx msg fence first(Ymu ws item bs pl rows n bo arr tx log builder fence first).
Proof.
intros((h&Ptr&_&_&Low&C) &_&_&hp&old&fresh&warm&
(H&Al&Lim&BT&TF&FM&MF&FH&Bs&Ts&Bl&Tx&W& (Items&Pairs) &ND&Bounds) &Sep).
unfold Yo in Ptr,H;rewrite H in Ptr;injection Ptr as<-.
exists hp,old,fresh,warm.
refine(conj H(conj Al(conj Lim(conj BT(conj TF(conj FM(conj MF(conj FH(conj Bs(conj Ts(conj Bl(conj Tx(conj W(conj(conj _ Pairs)(conj ND _))))))))))))))).
- intros q I;destruct(Items q I)as(R&A);split;[exact R|].
intros b len c k[Old|New]Seg;[exact(A _ _ _ _ Old Seg)|exact(Sep q I _ _ _ _ New Seg)].
- intros b len[Old|New];[exact(Bounds b len Old)|exact(Yk3 s hp ws item Low C b len New)].
Qed.
Lemma YPq {F}(s:state 64 F)ws item kb bs pl rows n bo arr tx log builder msg fence first:YaC s ws item ->Yfal ws item bs ->
(forall b len,YnZ ws item b len ->YV b len kb 32) ->Y7 s bs tx msg fence first(Ymu ws item bs pl rows n bo arr tx log builder fence first) ->YbG s ws item kb bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros L A K(hp&old&fresh&warm&H&Al&Lim&BT&TF&FM&MF&FH&Bs&Ts&Bl&Tx&W& (Items&Pairs) &ND&Bounds).
refine(conj L(conj A(conj K _)));exists hp,old,fresh,warm;split.
- refine(conj H(conj Al(conj Lim(conj BT(conj TF(conj FM(conj MF(conj FH(conj Bs(conj Ts(conj Bl(conj Tx(conj W(conj(conj _ Pairs)(conj ND _))))))))))))))).
+intros q I;destruct(Items q I)as(R&Apart);split;[exact R|].
intros b len c k Old Seg;exact(Apart _ _ _ _(or_introl Old)Seg).
+intros b len Old;exact(Bounds b len(or_introl Old)).
- intros q I b len c k New Seg;exact(proj2(Items q I)_ _ _ _(or_intror New)Seg).
Qed.
Local Example setter_ws:keeps_key(strlit "ws")Ynm(Yi guestFn_htab_set)=true.
Proof. vm_compute;reflexivity. Qed.
Theorem Yfx4 {F}(s t:state 64 F)ws item kb bs pl rows n bo arr tx log builder msg fence first o row r hp key value ret:YbG s ws item kb bs pl rows n bo arr tx log builder msg fence first ->List.In row(owner_rows o) ->Yj s(owner_record o bs tx msg)(record_offset row)=Word(Yx r) ->YaP s hp r ->Yo s hp ->aligned 3 hp ->w2n hp<=w2n Yz ->YJX(Yx r)(array_order(table_arrays_at r))(YcX(table_arrays_at r))key hp(Yau r) ->mapped s ->Ya s(strlit "t")(Yx r) ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(Yi guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->YbG t ws item kb bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros P Member Field Row H Al Lim Sup M T K V Run.
pose proof(YEW s ws item kb bs pl rows n bo arr tx log builder msg fence first P)as Tables.
set(O:=Ymu ws item bs pl rows n bo arr tx log builder fence first).
assert(BsR:O bs 80)by(left;left;left;left;split;reflexivity).
assert(TxR:O tx 72)by(left;left;right;split;reflexivity).
assert(MsgR:O fence(w2n first-w2n fence))by(left;right;split;reflexivity).
destruct(Yf5f s t bs pl rows n bo arr tx log builder msg fence first O o row r hp key value ret
Tables BsR TxR MsgR Member Field Row H Al Lim Sup M T K V Run)as(stop&target&Ptr& (Grow&Cap) &_&_&_&Post&Keep).
destruct P as((h&Old&_&_&Low&C) &A&Gap&_).
refine(YPq t ws item kb bs pl rows n bo arr tx log builder msg fence first _ A Gap Post).
unfold Yo in Old,H;rewrite H in Old;injection Old as<-.
destruct Post as(h' &_&_&_&Hp&Align&_).
unfold Yo in Hp,Ptr;rewrite Ptr in Hp;injection Hp as<-.
exists stop;refine(conj Ptr(conj Align(conj Cap(conj Low _)))).
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
refine(Yiz s t hp stop ws item C Grow _ D B _).
- exact(Yar _ _(proj1 decoder_keeps_ws) (_,s)(proj1 M)setter_ws _ _ Run).
- intros b len a Reg Cell;exact(Keep b len a(or_intror Reg)Cell).
Qed.
End QlS.
Module QbMX.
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
Import Qjh QbMW Qij QlS QcI Qjp Qar QT Qag QU Qan QS1 Qaj QQ Qs4 Qn5 Qxn Q5I QSw Qab Qai QmQ Qaf QJ Qb8 Qgl Qaa Qbh QaI QaR QN QG Qae Qbo QxJ.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Local Lemma tracked_account(base:word 64)input ctxt initial k root scope s t ret bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qar.builder_region)msg fence first(owns:word 64->N->Prop):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let start:=set_clock k initial in
let RM:=fun u=>Yao u bs pl rows n bo arr tx log builder msg fence first in
let RO:=fun u=>Y7 u bs tx msg fence first owns in
reached QG.entry_call start root scope ->reached root scope(Yi guestFn_get_account)s ->RM s ->RO s ->owns bs 80 ->owns tx 72 ->owns fence(w2n first-w2n fence) ->w2n YG<=w2n bs ->forall key,account_key_phase true s tx key ->YeW s bs key ->Ya s(strlit "addr")key ->YGF root scope(fun u=>RM u/\RO u/\frozen owns base s u) ->evaluate(Yi guestFn_get_account,s)=(Some(panSem.Return ret),t) ->RM t/\RO t/\frozen owns base s t.
Proof.
intros D start RM RO Root Visit Tables TablesO BsR TxR MsgR Sponge key Kp Kb Ka Witness Run.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst initial D)|exact(YR guestAst _ initial D)]).
pose proof(path_mapped _ _ _ _ M Root)as Ms.
refine(YMa input ctxt initial k root scope s t ret(fun u=>RM u/\RO u/\frozen owns base s u)D Root Visit(conj Tables(conj TablesO(fun a _=>eq_refl)))_ _ _ _ Run).
- intros u v E(A&B&C);exact(conj(Ycm u v bs pl rows n bo arr tx log builder msg fence first E A)(conj(Yhg u v bs tx msg fence first owns E B)(frozen_frame owns base s u v E C))).
- intros u(Live&_);destruct Live as(hp&old&fresh&warm&Ptr&Align&Hi&BsFit&TxFit&Fence&Msg&First&_).
exists hp;split;[exact Ptr|split;[exact Align|lia]].
- intros u v hp next(A&B&C)Fr;split;[exact(YIn u v bs pl rows n bo arr tx log builder msg fence first hp next A Fr)|split;[exact(Ytw u v bs tx msg fence first owns hp next B Fr)|]].
intros a T;rewrite(table_older_words _ _ _ _ Fr a(Yfx2 base u bs tx msg fence first owns hp a B(table_heap_before _ _ _ _ Fr)T));exact(C a T).
- intros en last v At Fr Ad(A&B&C)Opt.
pose proof(account_key_phase_frame true s en tx key Fr Kp)as Phase.
pose proof(Yio s en bs key Fr Kb)as Block.
pose proof(Ad key Ka)as Addr.
exact(Yfx1 base root scope en last s key v bs pl rows n bo arr tx log builder msg fence first owns Ms At A B C BsR TxR MsgR Phase Block Addr Witness Opt).
Qed.
Theorem Yfx5 input ctxt initial k sys s t ret lower ws item kb bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let start:=set_clock k initial in
reached QG.entry_call start(Yi guestFn_process_unchecked_system_transaction)sys ->reached(Yi guestFn_process_unchecked_system_transaction)sys(Yi guestFn_get_account)s ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->evaluate(Yi guestFn_get_account,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->Yba start ws ->w2n YG<=w2n bs ->forall key,account_key_phase true s tx key ->YeW s bs key ->Ya s(strlit "addr")key ->YbG s ws item kb bs pl rows n bo arr tx log builder msg fence first ->YbG t ws item kb bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros D start Sys At U P Run Time Work Sponge key Kp Kb Ka Prefix.
pose proof(Qaa.Yn _ _ _ _ _ _ Sys At)as Visit.
pose proof(YP _ start(evaluate_decls_functions _ guestAst initial D)_ _ Visit)as Code.
pose proof(YEW s ws item kb bs pl rows n bo arr tx log builder msg fence first Prefix)as Tables.
set(O:=Ymu ws item bs pl rows n bo arr tx log builder fence first).
assert(BsR:O bs 80)by(left;left;left;left;split;reflexivity).
assert(TxR:O tx 72)by(left;left;right;split;reflexivity).
assert(MsgR:O fence(w2n first-w2n fence))by(left;right;split;reflexivity).
assert(P88:O(n2w 88)(w2n bs+80-88))by(left;left;left;right;right;right;right;right;split;reflexivity).
assert(WsR:O ws 40)by(right;left;split;reflexivity).
destruct Prefix as((hp&H&Al&Lim&Low&C) &Gap&Buf&h&old&fresh&warm&Layout&_).
assert(RM:Yao s bs pl rows n bo arr tx log builder msg fence first)by(exists h,old,fresh,warm;exact Layout).
destruct(tracked_account ws input ctxt initial k(Yi guestFn_get_account)s s t ret bs pl rows n bo arr tx log builder msg fence first O
D Visit(reached_root _ _)RM Tables BsR TxR MsgR Sponge key Kp Kb Ka(Yfx3 ws input ctxt initial k sys s t ret lower bs pl rows n bo arr tx log builder msg fence first O s
D Visit U P Run Time Sys At Work WsR Sponge P88)Run)as((stop&_&_&_&Ptr&A&Cap&_) &Post&Keep).
refine(YPq t ws item kb bs pl rows n bo arr tx log builder msg fence first _ Gap Buf Post).
exists stop;refine(conj Ptr(conj A(conj Cap(conj Low _)))).
destruct(YfaC s t(w2n hp)ret Code(ex_intro _ hp(conj H(conj(N.le_refl _)Lim)))Run)as(next&N&Grow&_).
unfold Yo in Ptr;rewrite Ptr in N;injection N as<-.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&B&_).
refine(Yiz s t hp stop ws item C Grow _ Dom B _).
- exact(Yar _ _(proj1 ws_pointer_after_init) (Yi guestFn_get_account,s)Code eq_refl _ _ Run).
- intros b len a Reg Cell;apply Keep;split;[|exists b,len;exact(conj(or_intror Reg)Cell)].
destruct Cell as(L&_);destruct Reg as[(-> & ->)|Seg];[exact L|].
destruct C as(_&_&_&Bound&Ready).
pose proof(YtY s hp item Ready b len Seg);lia.
Qed.
End QbMX.
Module Q0x.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QiX Qei QcI Qjp Qar Qe0 Qa2 Qap Qbn Qd6 QQ Qbk QeF Qab Qce QJ Qah QN Qaq Qas Qdv QEL Qae Qad.
Open Scope N_scope.
Local Opaque evaluate.
Local Example stack_ws:forallb(preserves_key(strlit "ws")7)Y28=true.
Proof. vm_compute;reflexivity. Qed.
Lemma Yfx6 {F} stmt(s t:state 64 F)fuel r:Yeh(effect_function YcH fuel)stmt=true ->mapped s ->evaluate(stmt,s)=(r,t) ->YaX r ->FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals s)(strlit "ws").
Proof.
intros Static M Run Flow.
set(P:=fun x:state 64 F=>FLOOKUP(globals x)(strlit "ws")=FLOOKUP(globals s)(strlit "ws")).
assert(Transport:forall x y,Yy y=Yy x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y).
{ intros x y Eq D B K;unfold P;rewrite(f_equal snd Eq:globals y=globals x);exact K. }
refine(Yux stmt s P Transport _(Yo1 stmt s P Transport YcH _ M fuel)M stmt Static s r t(reached_root _ _)eq_refl Run Flow).
intros site f args Check Here x p ls rt o z Visit Kx Enter Body Good.
pose proof(path_mapped _ _ _ _ M Visit)as Mx.
destruct Enter as(vs&_&L&_);rewrite(proj1 Mx)in L.
exact(eq_trans(Ybx _ 7 f((proj1(forallb_forall _ _))stack_ws f(YBf f Check))vs p ls rt L(set_locals ls(dec_clock x))z o(proj1 Mx)Body)Kx).
Qed.
Section Cache.
Context {F:Type} (ws:word 64)(item:table_instance)(kb bs pl rows n bo arr tx log:word 64)(builder:builder_region)(msg fence first:word 64).
Local Abbreviation C:=(fun x:state 64 F=>YbG x ws item kb bs pl rows n bo arr tx log builder msg fence first).
Lemma YxV(s t:state 64 F):
(forall k,List.In k Yl2 ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals s)(strlit "ws") ->memaddrs t=memaddrs s ->be t=be s ->
(forall a,w2n a+8<=scratchStart ->memory t a=memory s a) ->C s ->C t.
Proof.
intros Keys Ws D B Keep((h&H&A&Cap&Low&R) &KeyAway&BufAway&hp&old&fresh&warm&Layout&Sep).
assert(Ptr:forall p,Yo s p ->Yo t p)by(intros p P;unfold Yo;rewrite Keys;[exact P|cbn;tauto]).
split.
- exists h;refine(conj(Ptr h H)(conj A(conj Cap(conj Low _)))).
refine(Yiz s t h h ws item R(N.le_refl _)Ws D B _).
intros c len q Seg Fit;apply Keep.
pose proof(Yk3 s h ws item Low R c len Seg)as(_&_&End).
change(w2n Yz)with scratchStart in Cap;unfold YB in Fit;lia.
- split;[exact KeyAway|split;[exact BufAway|]].
exists hp,old,fresh,warm;split;[|exact Sep].
pose proof Layout as(P&Al&Max&_).
refine(YqZ s t bs pl rows n bo arr tx log builder msg fence first hp hp old fresh warm Layout(Ptr hp P)Al(conj(N.le_refl _)Max)_ _ D B _).
+apply Keys;cbn;tauto.
+apply Keys;cbn;tauto.
+intros q Cell;apply Keep.
exact(N.le_trans _ _ _(Ytc s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm Layout q Cell)Max).
Qed.
Lemma Yfx7 stmt(s t:state 64 F)ev rec fuel r:Yeh(effect_function YcH fuel)stmt=true ->mapped s ->YH ev ->Ya5 s ev rec ->evaluate(stmt,s)=(r,t) ->YaX r ->C s ->C t.
Proof.
intros Check M Fr St Run Flow.
destruct(Ytj stmt s t ev rec fuel r Check M Fr St Run Flow)as(_&Keys&Keep).
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
refine(YxV s t _(Yfx6 stmt s t fuel r Check M Run Flow)D B Keep).
intros k I;apply Keys;apply in_or_app;right;apply in_or_app;now left.
Qed.
End Cache.
End Q0x.
Module QGo.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qjh QbEt QbMX Q0x Qjp QY QT Qkd Qan Qaj QnW QgB QaU Qqv QdE QdV Qyh QQ Qa6 QbO Qfq Qab Qai QJ QaV Qb8 Qac Qaa QN QkC QbEv QG Qad.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yh.
Lemma YcK {F}(x y:state 64 F)ws item kb bs pl rows n bo arr tx log builder msg fence first:Yl y=Yl x ->YbG x ws item kb bs pl rows n bo arr tx log builder msg fence first ->YbG y ws item kb bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros Eq Live.
refine(YxV ws item kb bs pl rows n bo arr tx log builder msg fence first x y _ _ _ _ _ Live).
- intros k _;rewrite(f_equal(@globals 64 _)Eq:globals y=globals x);reflexivity.
- rewrite(f_equal(@globals 64 _)Eq:globals y=globals x);reflexivity.
- exact(f_equal(@memaddrs 64 _)Eq).
- exact(f_equal(@be 64 _)Eq).
- intros a _;rewrite(f_equal(@memory 64 _)Eq:memory y=memory x);reflexivity.
Qed.
Theorem Yfx8 input ctxt s0 k sys h t r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first cm target a b ws item kb:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yi guestFn_process_unchecked_system_transaction in
let body:=Yi guestFn_op_selfbalance in
reached QG.entry_call start main sys ->reached main sys body h ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yak bs tx ->nested_frames root stack((ev,rec)::tail) ->w2n cm+40<=scratchStart ->Yj h ev 112=Word cm ->Yj h cm 32=Word target ->
(w2n target+20<=w2n bs \/(w2n Yz<=w2n target/\w2n target+20<=dimword 64) \/forall en,reached body h(Yi guestFn_get_account)en ->Yd6 en bs tx target) ->Yba start ws ->let P:=fun s=>YbG s ws item kb bs pl rows n bo arr tx log builder msg fence first/\ rj_inv h ev rec tail l bs tx msg fence first s/\
Yet s bs pl rows n bo arr tx log builder msg fence first/\
Ydc s bs pl rows n bo arr tx log builder msg fence first ev a b in
P h ->evaluate(body,h)=(r,t) ->Yaf r ->P t.
Proof.
intros D start main body Sys At U V Time Floor Order N Lim C Target TK Work P Live Run End.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR _ _ _ D)]).
pose proof(Yn _ _ _ _ _ _ Sys At)as Root.
destruct(YaN _ _ _ N)as((Fr&Gap&_) &_).
refine(Yfb5 body h h t ev cm target r P(reached_root _ _)
(path_mapped _ _ _ _ M Root)Fr Lim C Target _ _ _ _ Live Run End).
- intros x(_&J&_);exact(proj1(proj1(proj1(proj1 J)))).
- intros x y F(Cc&J&Ix&L).
pose proof(proj1(proj1(proj1 J)))as St.
split;[exact(YcK x y ws item kb bs pl rows n bo arr tx log builder msg fence first F Cc)|].
exact(conj(Yjq x y h root stack ev rec tail l bs tx msg fence first N F J)
(conj(proj2(YjZ x y ev rec bs pl rows n bo arr tx log builder msg fence first F(conj St Ix)))
(proj2(Yik x y ev rec bs pl rows n bo arr tx log builder msg fence first a b F(conj St L))))).
- intros stmt x y o fuel Check Mx(Cc&J&Ix&L)Call Flow.
pose proof(proj1(proj1(proj1 J)))as St.
split;[exact(Yfx7 ws item kb bs pl rows n bo arr tx log builder msg fence first stmt x y ev rec fuel o Check Mx Fr St Call Flow Cc)|].
exact(conj(Ytp x y h root stack ev rec tail l bs tx msg fence first stmt fuel o Check Mx N J Call Flow)
(conj(proj2(YqR stmt x y ev rec fuel o bs pl rows n bo arr tx log builder msg fence first Check Mx Fr(conj St Ix)Call Flow))
(proj2(Ysr stmt x y ev rec fuel o bs pl rows n bo arr tx log builder msg fence first a b Check Mx Fr(conj St L)Call Flow)))).
- intros en z v Site Key(Cc&J&Ix&L)Get.
pose proof(Yn _ _ _ _ _ _ At Site)as Visit.
pose proof(YaO _ _ _ _ Visit)as T;rewrite Get in T;cbn[snd]in T.
destruct(YeX en ev rec(proj1(proj1 J)))as(sp&Sp&Low&Cap).
assert(Mode:Yd6 en bs tx target).
{ destruct TK as[Lo|[Hi|Gen]];[exact(YdfS en bs pl rows n bo arr tx log builder msg fence first target(proj1 Ix)Lo)|now left|exact(Gen en Site)]. }
destruct(Yf5 en bs tx target(proj2(proj2(proj1 Ix)))Mode)as(Kp&Kb).
split;[exact(Yfx5 input ctxt s0 k sys en z v lower ws item kb bs pl rows n bo arr tx log builder msg fence first
D Sys Visit U V Get(N.le_trans _ _ _ Time T)Work Floor target Kp Kb Key Cc)|].
split.
+exact(YNN input ctxt s0 k en z v lower h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first sp D(Yn _ _ _ _ _ _ Sys Visit)U V Get(N.le_trans _ _ _ Time T)N J(proj1 L)Floor target Kp Kb Key Sp Low Cap).
+exact(Yfb2 input ctxt s0 k sys en z target v ev sp lower bs pl rows n bo arr tx log builder msg fence first a b D
Sys Visit U V Time Floor Order Ix Key Mode Fr L Sp ltac:(lia)Get).
Qed.
End QGo.
Module QbMY.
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
Import QDN Qar QT Qag QU Qe5 QBF Qf5 Qr8 QaJ Qap QaD QaU QkZ QQ QbO Qbk QaE Qce QJ Qac Qah QoF Qil QN Qas QGf Qdv Qat Qae QbP.
Open Scope N_scope.
Import Ast.
Local Opaque evaluate Yh dispatcher guestAst.
Definition YTB {F}(x y:state 64 F):Prop:=Yl y=Yl x \/
(mapped x/\memaddrs y=memaddrs x/\be y=be x/\
(forall k,List.In k YiF ->FLOOKUP(globals y)k=FLOOKUP(globals x)k) /\
FLOOKUP(globals y)(Yag true)=FLOOKUP(globals x)(Yag true)).
Section RowsDispatch.
Context {F:Type}(bs pl rows n bo arr tx:word 64)(floor:word 64)(log kbuf address:word 64)
(builder:builder_region)(msg fence first:word 64)(lo:N)(items:list table_instance).
Local Abbreviation P:= (fun x:state 64 F=>Ybw x bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items).
Hypothesis Before:w2n bs+80<=w2n log.
Hypothesis After:w2n log+YJ<=w2n tx.
Lemma Yfx9(s t:state 64 F)stmt r:P s ->evaluate(stmt,s)=(r,t) ->
(forall k,List.In k Yl2 ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->
(forall k,List.In k[journal_key;strlit "journal";strlit "journal_cap"] ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->
(forall a,w2n a+8<=scratchStart ->memory t a=memory s a) ->P t.
Proof.
intros Live Run Keys Journal Words.
pose proof Live as(prior& (rn&_&_&_&_& (hp&old&fresh&warm&H&Al&Max&_) &_) &_).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
refine(YwG s t hp hp bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items Live _ Journal Before After).
constructor;[exact H|unfold Yo;rewrite Keys by(cbn;tauto);exact H|exact Al|exact(conj(N.le_refl _)Max)|apply Keys;cbn;tauto|apply Keys;cbn;tauto|exact Dom|exact Byte|].
intros a End;apply Words;exact(N.le_trans _ _ _ End Max).
Qed.
Theorem YfxA(Q:state 64 F->Prop)
(Keep:forall x y,YTB x y ->(forall a,w2n a+8<=scratchStart ->memory y a=memory x a) ->Q x ->Q y)
(s t:state 64 F)(op:word 64)ev rec:eval s Yaq=Some(ValWord op) ->mapped s ->YH ev ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->
(forall z r,evaluate(dispatcher,YaZ s op)=(r,z) ->Yaf r ->P z/\Q z/\Ya5 z ev rec) ->evaluate(YA,s)=(None,t) ->P t/\Q t/\Ya5 t ev rec.
Proof.
intros Fetch M Fr Low Gap Transfer Call;set(en:=YaZ s op)in*.
destruct(YaL YI YA s)as(k&W).
destruct(Yha s t op k(proj1 M)Fetch Call W)as(z&j&J& [(rv&Run& -> &_)|(exn&h&Run&Handler&H&_)]).
- destruct(Transfer z _ Run Logic.I)as(L&Qz&St).
split;[|exact(conj(Keep z(set_locals(locals s)z) (or_introl eq_refl) (fun _ _=>eq_refl)Qz)(Yh7 z(set_locals(locals s)z)ev rec eq_refl St))].
exact(YcN z(set_locals(locals s)z)bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items Before After eq_refl L).
- destruct(Transfer z _ Run eq_refl)as(L&Qz&Ez&Cz&Bz&Sz).
pose proof(YQ _ en _ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in*end.
destruct(Yhz caught t exn(proj1 Mz)eq_refl Handler)as(err&ls&u&v&_&Arg&Body&End).
set(entry:=set_locals ls(dec_clock caught))in*.
destruct(YtI entry u ev rec err v Mz Bz Ez Fr Cz Low Gap Arg Body)as(Keys&Words).
split.
2:{ split.
- refine(Keep z t _ _ Qz).
+right;destruct(evaluate_invariants _ _ _ _ Body)as(D&_&B&_).
refine(conj Mz(conj(eq_trans(f_equal(@memaddrs 64 _)End)D)(conj(eq_trans(f_equal(@be 64 _)End)B)_))).
rewrite(f_equal(@globals 64 _)End:globals t=globals u);split;[exact Keys|].
set(allow:=fun f=>bool_decide(f=strlit "refill_frame_state_gas") ||bool_decide(f=strlit "frame_halt")).
refine(Yar(Yag true)allow _(YmF,entry)(proj1 Mz)_ _ _ Body);vm_compute;reflexivity.
+intros a LowA;rewrite(f_equal(@memory 64 _)End:memory t=memory u);apply Words;lia.
- exact(Yh7 u t ev rec(f_equal(@Yy _)End)
(YWw entry u ev rec err v Mz Bz Ez Fr Cz Gap Sz Arg Body)). }
apply(YcN u t bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items Before After End).
apply(Yfx9 entry u YmF _(YcN z entry bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items Before After eq_refl L)Body).
+intros key In;apply Keys;apply in_or_app;now left.
+intros key In;set(allow:=fun f=>bool_decide(f=strlit "refill_frame_state_gas") ||bool_decide(f=strlit "frame_halt")).
refine(Yar key allow _(YmF,entry)(proj1 Mz)_ _ _ Body);destruct In as[<-|[<-|[<-|[]]]];vm_compute;reflexivity.
+intros a E;apply Words;lia.
Qed.
End RowsDispatch.
Lemma Y8e {F} (Q:state 64 F->Prop)
(Keep:forall x y,YTB x y ->(forall a,w2n a+8<=scratchStart ->memory y a=memory x a) ->Q x ->Q y)main(start a out:state 64 F)ev rec op bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items:List.In op YA5 ->reached main start YA a ->eval a Yaq=Some(ValWord(n2w op)) ->mapped a ->YH ev ->w2n rec+104<=w2n ev ->scratchStart<=w2n rec ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->let P:=fun z:state 64 F=>Ybw z bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items in(forall h y r,reached main start(Yi(Yt7 op))h ->Yl h=Yl a ->evaluate(Yi(Yt7 op),h)=(r,y) ->Yaf r ->P y/\Q y/\Ya5 y ev rec) ->evaluate(YA,a)=(None,out) ->P out/\Q out/\Ya5 out ev rec.
Proof.
intros Byte Site Fetch M Fe Gap Low Before After P Body Call.
apply(YfxA bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items Before After Q Keep a out _ ev rec Fetch M Fe Low Gap);[|exact Call].
set(en_d:=YaZ a(n2w op)).
pose proof(YiN main start a out _(proj1 M)Site Fetch Call)as Dispatch.
assert(Pcl:forall x y,Yl y=Yl x ->P x/\Q x/\Ya5 x ev rec ->P y/\Q y/\Ya5 y ev rec).
{ intros x y SF(I&Qx&St);split;[exact(YcN x y bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items Before After SF I)|].
split;[refine(Keep x y(or_introl SF)_ Qx);intros;rewrite(f_equal(@memory 64 _)SF:memory y=memory x);reflexivity|].
exact(Yh7 x y ev rec(f_equal(@Yy _)SF)St). }
intros z r Run Good.
assert(Hop:Ya en_d(strlit "op")(n2w op)).
{ unfold Ya,en_d,YaZ;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|Nq];[reflexivity|contradiction Nq;reflexivity]. }
destruct r as[[| | | |ret|tag exn|evt]|];try contradiction.
- destruct(YzH main start en_d z op _ _ ret(YFW op Byte)(YFV op Byte)(proj1 M)Hop Dispatch Run)as(h&y&val&Visit&Eq&Eval&Fin).
exact(Pcl y z Fin(Body h y _ Visit Eq Eval Logic.I)).
- change(tag=strlit "EvmErr")in Good;subst tag.
destruct(YzG main start en_d z op _ _ exn(YFW op Byte)(YFV op Byte)(proj1 M)Hop Dispatch Run)as(h&y&Visit&Eq&Eval&Fin).
exact(Pcl y z Fin(Body h y _ Visit Eq Eval eq_refl)).
Qed.
Lemma YfxB {F} main(start a out:state 64 F)root stack ev rec tail op bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items:List.In op YA5 ->reached main start YA a ->eval a Yaq=Some(ValWord(n2w op)) ->mapped a ->nested_frames root stack((ev,rec)::tail) ->scratchStart<=w2n rec ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->let P:=fun z:state 64 F=>Ybw z bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items in(forall h y r,reached main start(Yi(Yt7 op))h ->Yl h=Yl a ->evaluate(Yi(Yt7 op),h)=(r,y) ->Yaf r ->P y/\Ya5 y ev rec) ->evaluate(YA,a)=(None,out) ->P out.
Proof.
intros Byte Site Fetch M N Low Before After.
destruct(YaN _ _ _ N)as((Fe&Gap&_) &_).
intros P Body Call.
refine(proj1(Y8e(fun _=>True) (fun _ _ _ _ I=>I)main start a out ev rec op bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items
Byte Site Fetch M Fe Gap Low Before After _ Call)).
intros h y r Hit Eq Run Good;destruct(Body h y r Hit Eq Run Good)as(R&St);exact(conj R(conj Logic.I St)).
Qed.
End QbMY.
Module QbMZ.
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
Import QY QT QU QcQ Qadi Q3d Qadh QXu Qaif Qadg Qo0 QYN QQ QXm QX7 Qs1 Qail QWp Qfh QaI QN QfF Qas Qae Qa3 Qcp Qad Qain Qaig QtF.
Open Scope N_scope.
Local Opaque evaluate Yh.
 
Lemma YfxC {F}(s:state 64 F)tab nodes next live slots:Yj s tab 72=Word(n2w 0) ->Yvf s tab nodes next live slots ->slots=[].
Proof.
intros Zero((_&Cell) &_&Valid&_).
destruct slots as[|a rest];[reflexivity|].
change(Yj s tab 72=Word a)in Cell;rewrite Zero in Cell;injection Cell as<-.
inversion Valid as[|? ? ((Lo&_) &_)_];change(0<0)in Lo;lia.
Qed.
Lemma YfxD {F}(s:state 64 F)hp r:Ybd s hp r ->Yj s(Yx r)72=Word(n2w 0) ->YaB s hp r.
Proof.
intros(Base&W&Wide&Min&Ak&An&Ao&End&pos&next&live&slots&Lay&Head&Pool&Bal&Bound&Idx&Shape)Zero.
rewrite(YfxC _ _ _ _ _ _ Zero Pool)in Head,Bal.
refine(conj Base(conj W(conj Wide(conj Min(conj Ak(conj An(conj Ao(conj End _)))))))).
destruct Shape as[(-> &Empty&_)|(Pos&root&tag&Route)].
- change(w2n next=1)in Bal.
assert(E:next=n2w 1)by(rewrite<-(n2w_w2n next);now rewrite Bal).
subst next;left;auto.
- right;exists pos,next;split.
+split;[exact(conj Lay Head)|exists root,live,tag;auto].
+split;[exact Bound|].
unfold YtN in Bal;rewrite(proj2(N.eqb_neq(w2n pos)0)ltac:(lia))in Bal.
change(w2n next=2*w2n pos+0)in Bal;lia.
Qed.
Lemma YfxE {F}(s:state 64 F)hp r:YaB s hp r ->YCU s r ->Yd7 s(Yx r) \/Ydc3 s r.
Proof.
intros(_&_&_&C)[E|(pos&next&live&tag&slots&root&Pos&Row)];[now left|right].
pose proof Row as(_&_&Pool&_).
rewrite(YfxC _ _ _ _ _ _(YcTg _ _ _ _ _ _ C)Pool)in Row.
exists pos,next,live,tag,root;auto.
Qed.
 
Theorem YfxF {F}(s t:state 64 F)hp r key value ret:YaB s hp r ->YaP s hp r ->Yo s hp ->aligned 3 hp ->w2n hp<=w2n Yz ->YIZ hp r key ->mapped s ->Ya s(strlit "t")(Yx r) ->Ya s(strlit "key")key ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->evaluate(Yi guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->Yj t(Yx r)72=Word(n2w 0).
Proof.
intros Fresh(Ready&Linked)Hp Al Lim Query M T K V Run.
destruct(YfxE s hp r Fresh Linked)as[Empty|Front].
- destruct(Yd65 s t r hp value ret(proj2(proj2(proj2 Fresh)))Empty M T V Run)as(_&_&_&Pool&_).
exact(proj2(proj1 Pool)).
- destruct(YdcF s t hp r key value ret Ready Front Hp Al Lim Query M T K V Run)as[(_&pos&next&live&tag&root&_&_&_&Pool&_)|
(nodes&order&stop&_&_&_&pos&next&live&tag&root&_&_&_&Pool&_)];exact(proj2(proj1 Pool)).
Qed.
Theorem YfxG {F}(s t:state 64 F)hp r key value ret:let a:=table_arrays_at r in let tab:=Yx r in let size:=Yau r in
YaB s hp r ->YaP s hp r ->Yo s hp ->aligned 3 hp ->w2n hp<=w2n Yz ->w2n Yz<=w2n key ->w2n key+size<=dimword 64 ->mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->evaluate(Yi guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->Yj t tab 72=Word(n2w 0).
Proof.
intros a tab size Fresh(Ready&Shape)Heap Al Lim High KeyFit M T K V Run.
pose proof Ready as(_&_&_&_&_&_&_&End0&pos0&z&ls&free&Lay0&_).
assert(Q:YdG8 tab hp(array_keys a)(array_nodes a)(array_order a)(YcX a)(Qas.table_stride r)key size).
{ split;[right;auto|apply(YdG5 tab(array_keys a) (array_nodes a) (array_order a) (YcX a) (Qas.table_stride r)key size);[right;auto|exact(proj1 Lay0)|exact(proj1(proj2(proj2 Lay0))) ] ]. }
assert(Sep:YzT tab(array_order a)(YcX a)key size)by(left;unfold YbYz;exact(N.le_trans _ _ _ End0(N.le_trans _ _ _ Lim High))).
destruct(YfxE s hp r Fresh Shape)as[Empty|(pos&frontier&live&tag&root&Pos&Row)].
{ destruct(Yd65 s t r hp value ret(proj2(proj2(proj2 Fresh)))Empty M T V Run)as(_&_&_&Pool&_).
exact(proj2(proj1 Pool)). }
set(cap:=YcX a).
destruct(classical_dec(w2n frontier=cap))as[AtCap|Spare].
- destruct Ready as(Base&Width&Wide&Min&Ak&An&Ao&End&Rep).
pose proof(Yd6C s r pos frontier live tag root Row)as Rdy.
pose proof Row as(Lay&Head&Pool&Bal&Nx&Bound&Journal&Part&Prefix).
pose proof Lay as((Lo&NR&OR) &KLo&_).
assert(E:(w2n pos=?0)=false)by(apply N.eqb_neq;lia);pose proof Bal as B;unfold YtN in B;rewrite E in B;change(w2n frontier=2*w2n pos+0)in B.
assert(Room:w2n pos<cap)by lia.
change(sourceBase<=w2n tab)in Base.
assert(KBase:sourceBase<=w2n(array_keys a))by(change(w2n tab+88<=w2n(array_keys a))in KLo;lia).
assert(Cap:2<=cap)by(unfold cap,YcX,a;lia).
destruct(YdGD s t tab hp(array_keys a)(array_nodes a)(array_order a)pos size(Qas.table_stride r)(table_lanes r)cap frontier value key ret Rdy(proj1 Nx)AtCap Room Heap Lim KBase Ak An Ao Al End eq_refl Cap Q M T V K Width Run)as[Same|(ns&ord&New&_)].
+exact(proj2(proj2(proj1 Same)72 _(or_introl eq_refl))).
+exact(proj2(proj2(proj1 New)72 _(or_introl eq_refl))).
- pose proof Row as(Lay&Head&Pool&Bal&Nx&Rest);change(0<w2n frontier<=cap)in Nx.
assert(Room:Yd6h frontier[]cap).
{ intros _;unfold YtN in Bal;assert(Z:(w2n pos=?0)=false)by(apply N.eqb_neq;lia);rewrite Z in Bal;change(w2n frontier=2*w2n pos+0)in Bal;unfold cap,YcX in*;lia. }
destruct Ready as(Base&Width&Step&Min&Ak&An&Ao&End&Rep).
destruct(Yd6o s t r pos frontier live tag[]root value key ret Base An Pos Row Room Sep KeyFit M T V K Width Run)as[Old|(p&d&New)].
+exact(proj2(proj1(proj1(proj2(proj2 Old))))).
+exact(proj2(proj1(proj1(proj2(proj2 New))))).
Qed.
End QbMZ.
Module QbMa.
Import Base Classical.
Import words alignment.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import panLang.
Import Qdh Qb3 QbMZ Qb8d QkS Qhz QY QT QU QdW QawB QQ Qb3j QdB Qb9 QaI Qaq Qas Qae Qa3 Qcp Qad.
Open Scope N_scope.
Local Abbreviation body:=(Yi guestFn_htab_set).
Definition mark_key {F}(s:state 64 F)(dst key:word 64):=exists hp r,Yo s hp/\Yx r=dst/\YaP s hp r/\YYu hp r key.
Lemma YfxH {F}(s:state 64 F)dst key hp r:mark_key s dst key ->Yo s hp ->Yx r=dst ->Ybd s hp r ->YaP s hp r/\YYu hp r key.
Proof.
intros(h&q&H&A&R&K)P E I.
assert(q=r)by(apply(Ya8 s h hp q r(proj1 R)I);congruence).
unfold Yo in H,P;rewrite P in H;injection H as<-;now subst q.
Qed.
Lemma YfxI {F}(s t:state 64 F)hp r key value ret:YaB s hp r ->YaP s hp r ->Yo s hp ->aligned 3 hp ->w2n hp<=w2n Yz ->YYu hp r key ->mapped s ->Ya s(strlit "t")(Yx r) ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(body,s)=(Some(panSem.Return ret),t) ->Yj t(Yx r)72=Word(n2w 0).
Proof.
intros Fresh Row H Al Lim[(Hi&Fit)|Q]M T K V Run.
- exact(YfxG s t hp r key(Word value)ret Fresh Row H Al Lim Hi Fit M T K V Run).
- exact(YfxF s t hp r key(Word value)ret Fresh Row H Al Lim Q M T K V Run).
Qed.
 
Definition YfxJ {F}(s:state 64 F)hp owns r key:Prop:=
(YaP s hp r/\YYu hp r key) \/
(YaB s hp r/\Yb6(Yau r)owns key).
Definition YfxK {F}(s:state 64 F)owns dst key:Prop:=forall hp r,Yo s hp ->Yx r=dst ->Ybd s hp r ->YfxJ s hp owns r key.
Lemma YfxL {F}(s:state 64 F)owns dst key:mark_key s dst key ->YfxK s owns dst key.
Proof. intros Mk h r H T R;left;exact(YfxH s dst key h r Mk H T R). Qed.
Lemma YfxM {F}(s:state 64 F)hp(small large:word 64->N->Prop)r key:
(forall b n,small b n ->large b n) ->YfxJ s hp small r key ->YfxJ s hp large r key.
Proof.
intros Inc[L|(Strong&Fit&Q)];[now left|right;split;[exact Strong|split;[exact Fit|]]].
intros x W;destruct(Q x W)as(b&n&O&C);exists b,n;auto.
Qed.
Theorem YfxN {F}(s t:state 64 F)hp owns r rows key value ret:YfxJ s hp owns r key ->Yc1 s hp owns(r::rows) ->(forall q,List.In q rows ->Yx r<>Yx q) ->
(forall b n,owns b n ->88<=w2n b/\24<=n/\w2n b+n<=w2n hp) ->Yo s hp ->aligned 3 hp ->w2n hp<=w2n Yz ->mapped s ->Ya s(strlit "t")(Yx r) ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(Yi guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->exists stop new,Yo t stop/\aligned 3 stop/\w2n hp<=w2n stop<=w2n Yz/\
(YdD r new=r \/w2n hp<=w2n(array_keys new)) /\Yc1 t stop owns(YdD r new::rows) /\
forall b n a,Ym0 owns rows b n ->YB b n a ->memory t a=memory s a.
Proof.
intros[ (R&J) | (R&Fit&Owned) ]G Ne Bounds H A Max M T K V Run.
- destruct(Yf3m s t hp owns r rows key value ret R G Ne Bounds J H A Max M T K V Run)as(stop&new&P&Al&Span&Origin&_&Gr&Keep).
exists stop,new;exact(conj P(conj Al(conj Span(conj Origin(conj Gr Keep))))).
- assert(Q:forall x,Ycz key(Yau r)x ->exists b n,Ym0 owns rows b n/\YB b n x).
{ intros x W;destruct(Owned x W)as(b&n&O&C);exists b,n;exact(conj(or_introl O)C). }
destruct(YeI7 s t hp owns r rows key value ret R G Ne Bounds Q Fit H A Max M T K V Run)as(stop&new&P&Al&Span&Origin&_&Gr&Keep).
exists stop,new;exact(conj P(conj Al(conj Span(conj Origin(conj Gr Keep))))).
Qed.
Theorem YfxO {F}(s t:state 64 F)hp owns dst rows key value directory segments records zones rv:mapped s ->Ya s(strlit "t")(Yx dst) ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->YfxJ s hp owns dst key ->(forall q,List.In q rows ->Yx dst<>Yx q) ->
(forall b len,owns b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n hp) ->YcM s hp directory segments records zones ->aligned 3 hp ->w2n hp<=w2n Yz ->YaB s hp dst ->Yc1 s hp owns(dst::rows) ->
(forall r,List.In r(dst::rows) ->Yud segments records zones r) ->evaluate(body,s)=(Some(panSem.Return rv),t) ->exists top arrays,let more:=Ywc segments hp top in
Yo t top/\aligned 3 top/\w2n hp<=w2n top<=w2n Yz/\
YcM t top directory more records zones/\Ypc hp segments records zones more records zones/\
YaB t top(YdD dst arrays) /\Yc1 t top owns(YdD dst arrays::rows) /\
(forall r,List.In r(YdD dst arrays::rows) ->Yud more records zones r) /\
(forall b len a,Yen s hp directory segments records zones b len ->YB b len a ->memory t a=memory s a) /\
(forall b len a,Ym0 owns rows b len ->YB b len a ->memory t a=memory s a).
Proof.
intros M T K V[(R&J)|(_&Fit&Owned)]Ne Bounds Dir Al Limit Strong G Sep Run.
- destruct(Yf3n s t hp owns dst rows key value directory segments records zones rv M T K V J Ne Bounds Dir Al Limit R G Sep Run)as(top&arrays&P&A&Span&_&Final&Growth&New&Gr&Away&Words&Keep).
exists top,arrays;split;[exact P|split;[exact A|split;[exact Span|split;[exact Final|split;[exact Growth|]]]]].
split;[|exact(conj Gr(conj Away(conj Words Keep)))].
exact(YfxD t top _(proj1 New)(YfxI s t hp dst key value rv Strong R(proj1 Dir)Al Limit J M T K V Run)).
- refine(Yer5 s t hp owns dst rows key value directory segments records zones rv M T K V _ Fit Ne Bounds Dir Al Limit Strong G Sep Run).
intros x W;destruct(Owned x W)as(b&n&O&C);exists b,n;exact(conj(or_introl O)C).
Qed.
End QbMa.
Module QbMb.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Qbd QY QT Qa9 Qas QaQ Qbq QaW.
Open Scope N_scope.
Import alignment.
Local Abbreviation union_body:= (Yi guestFn_htab_union_into).
Local Abbreviation setter:= (Yi guestFn_htab_set).
 
Definition YfxP {F}(s:state 64 F)bs tx dst:Prop:=Yj s bs 72=Word dst \/exists spec,List.In spec tx_rows/\List.In(record_offset spec)[8;24;40;56] /\
Yj s tx(record_offset spec)=Word dst.
Lemma YfxQ {F}(s:state 64 F)bs tx dst old fresh:List.Forall2(YaR s bs)(block_rows++[YaF])old ->List.Forall2(YaR s tx)tx_rows fresh ->YfxP s bs tx dst ->exists front item post,old++fresh=front++item::post/\Yx item=dst/\
(List.In item old \/exists i,List.In i[8;24;40;56] /\Yj s tx i=Word(Yx item)) /\
forall a,exists old' fresh',old'++fresh'=front++YdD item a::post/\
(forall t:state 64 F,List.Forall2(YaR t bs)(block_rows++[YaF])old ->List.Forall2(YaR t tx)tx_rows fresh ->List.Forall2(YaR t bs)(block_rows++[YaF])old' /\
List.Forall2(YaR t tx)tx_rows fresh') /\
(forall r,List.In r old' ->r=YdD item a \/List.In r old).
Proof.
intros Block Tx[D|(spec&Tin&Mut&D)].
- assert(I:List.In YaF(block_rows++[YaF]))by(apply in_or_app;right;now left).
destruct(Ybn s bs _ _ _ Block I)as(pre&item&rest&E& ((_&Slot) &_)).
change(Yj s bs 72=Word(Yx item))in Slot.
exists pre,item,(rest++fresh);split;[rewrite E,<-app_assoc;reflexivity|split;[congruence|split]].
+left;rewrite E;apply in_elt.
+intro a;exists(pre++YdD item a::rest),fresh;split;[rewrite<-app_assoc;reflexivity|split].
*intros t B T;split;[apply YUA;now rewrite<-E|exact T].
*intros r J;apply in_app_or in J as[J|[<-|J]];[right;rewrite E;apply in_or_app;now left|now left|].
right;rewrite E;apply in_or_app;right;now right.
- destruct(Ybn s tx _ _ spec Tx Tin)as(pre&item&rest&E& ((_&Slot) &_)).
exists(old++pre),item,rest;split;[rewrite E,<-app_assoc;reflexivity|split;[congruence|split]].
+right;exists(record_offset spec);auto.
+intro a;exists old,(pre++YdD item a::rest);split;[rewrite<-app_assoc;reflexivity|split].
*intros t B T;split;[exact B|apply YUA;now rewrite<-E].
*auto.
Qed.
End QbMb.
Module QbMc.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import QaA QbMZ Qb8d Qbd QSn QcK QY QT QU QQ Qw5 Qa9 Qb9 Qn0 QaI QaR Qaq Qas Qf6 QaQ Qae Qbq QaW Qcp Qad QbMb QbMa.
Open Scope N_scope.
Import alignment.
Local Abbreviation union_body:= (Yi guestFn_htab_union_into).
Local Abbreviation setter:= (Yi guestFn_htab_set).
Theorem YfxR {F}(s t:state 64 F)bs tx msg fence first dst key value ret(owns:word 64->N->Prop):owns bs 80 ->owns tx 72 ->owns fence(w2n first-w2n fence) ->mapped s ->Y7 s bs tx msg fence first owns ->YfxP s bs tx dst ->YfxK s owns dst key ->Ya s(strlit "t")dst ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(setter,s)=(Some(panSem.Return ret),t) ->Y7 t bs tx msg fence first owns/\
(forall b len a,owns b len ->YB b len a ->memory t a=memory s a) /\
forall h ws,List.Forall2(YaR s msg)message_access_rows ws ->(forall r,List.In r ws ->Ybd s h r) ->forall r,List.In r ws ->forall b len a,YZ r b len ->YB b len a ->memory t a=memory s a.
Proof.
intros BsOwn TxOwn FenceOwn M(hp&old&fresh&warm&Ptr&A&Max&BL&TL&MF&Fst&Limit&Bs&Ts&Block&Tx&Warm&Gr&ND&Bounds)Slot Supported ArgD Key Val Run.
destruct(YfxQ s bs tx dst old fresh Block Tx Slot)as(front&target&post&Rows&Di&_&Replace).
set(tail:=post++warm).
assert(Eq:(old++fresh)++warm=front++target::tail)by(unfold tail;rewrite Rows,<-app_assoc;reflexivity).
rewrite Eq in Gr,ND.
pose proof(proj1(proj1 Gr target ltac:(apply in_elt)))as Rt.
pose proof(Supported hp target Ptr ltac:(congruence)Rt)as Rq.
assert(Ne:forall q,List.In q(front++tail) ->Yx target<>Yx q).
{ intros q I E;rewrite map_app in ND;cbn[map]in ND.
apply(List.NoDup_remove_2(map Yx front)(map Yx tail)(Yx target)ND);rewrite<-map_app,E;apply in_map;exact I. }
pose proof(YA2 s hp owns _(target::front++tail)
(fun r=>proj2(middle_members front tail target r))Gr)as Group.
destruct(YfxN s t hp owns target(front++tail)key value ret Rq Group Ne Bounds Ptr A Max M ltac:(congruence)Key Val Run)as(top&arrays&P&Al&Span&Origin&Members&Keep).
pose proof(YA2 t top owns _ _(fun r=>proj1(middle_members front tail(YdD target arrays)r))Members)as Final.
assert(W:forall b len a,owns b len ->YB b len a ->memory t a=memory s a)by(intros b len a O Cell;exact(Keep b len a(or_introl O)Cell)).
split.
2:{ split;[exact W|intros h ws Bind Live r InR b len a Region Cell].
assert(Inside:forall q,List.In q warm ->List.In q(front++tail)).
{ intros q I;unfold tail;apply in_or_app;right;apply in_or_app;auto. }
assert(Same:ws=warm).
{ apply(Yhx s h hp msg _ _ _ Bind Warm Live).
intros q I;exact(proj1(proj1 Gr q(proj2(middle_members front tail target q)(or_intror(Inside q I))))). }
subst ws;exact(Keep b len a(or_intror(ex_intro _ r(conj(Inside r InR)Region)))Cell). }
pose proof(proj1(evaluate_invariants _ _ _ _ Run))as Dom.
pose proof(YB9 s t ret M Run)as Gl.
destruct(Replace arrays)as(os&fs&New&Bind&_).
exists top,os,fs,warm.
split;[exact P|split;[exact Al|split;[lia|split;[exact BL|split;[exact TL|split;[exact MF|split;[exact Fst|split;[lia|]]]]]]]].
split;[rewrite Gl by(cbn;tauto);exact Bs|split;[rewrite Gl by(cbn;tauto);exact Ts|]].
assert(B:List.Forall2(YaR t bs)(block_rows++[YaF])old).
{ apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x C;apply(W bs 80 x);[exact BsOwn|exact C]]|exact Block].
intros row I;apply in_app_or in I as[I|[<-|[]]];[exact(YiG _ _ block_rows_checked _ I)|reflexivity]. }
assert(TxB:List.Forall2(YaR t tx)tx_rows fresh).
{ apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x C;apply(W tx 72 x);[exact TxOwn|exact C]]|exact Tx].
intros row I;unfold tx_rows in I;cbn[List.In]in I;repeat destruct I as[<-|I];try contradiction;reflexivity|| (vm_compute;discriminate). }
destruct(Bind t B TxB)as[OldB FstB];split;[exact OldB|split;[exact FstB|]]. split.
*apply(transfer_table_bindings s t msg _ _ 176 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x[L U];apply(W fence(w2n first-w2n fence)x);[exact FenceOwn|unfold YB;lia]]|exact Warm].
intros row[<-|[<-|[]]];vm_compute;discriminate.
*assert(After:(os++fs)++warm=front++YdD target arrays::tail)by(unfold tail;rewrite New,<-app_assoc;reflexivity).
rewrite After;split;[exact Final|split;[rewrite map_app in ND|-*;exact ND|intros b len O;specialize(Bounds b len O);lia]].
Qed.
End QbMc.
Module QbMd.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import QaA QbMZ Qb8d QbMa QbMc Qb81 Qbd QSn QbP Qar QkS Qep Qm0 QZE QcK QY QT Qa2 QU QbF QZ Qcm QQ Qw5 Qa9 Qbs Qb9 Qn0 QaI Qaq Qas Qf6 QaQ Qae Qa3 Qbq QaW Qcj QbMb.
Open Scope N_scope.
Import alignment.
Local Abbreviation union_body:= (Yi guestFn_htab_union_into).
Local Abbreviation setter:= (Yi guestFn_htab_set).
Theorem YfxS {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell directory floor msg fence first packet stop dst key value ret(owns:word 64->N->Prop):let regular:=Ydo(Ybq bs pl rows n log bo arr(BuilderKeyBuffer buf)tx)tx in
let base:=Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in(forall b len,base b len ->owns b len) ->mapped s ->YDm bs pl rows n bo arr tx log buf cell directory msg fence first floor owns s ->YfxP s bs tx dst ->YfxK s owns dst key ->Ya s(strlit "t")dst ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(setter,s)=(Some(panSem.Return ret),t) ->YDm bs pl rows n bo arr tx log buf cell directory msg fence first floor owns t/\
forall b len a,owns b len ->YB b len a ->memory t a=memory s a.
Proof.
intros regular base BaseCover M(Runtime&Cat&Prot&hs&st&Hs&Nx&Rst&Upper)Slot Supported Dst Key Value Run.
assert(Reg:forall b len,regular b len ->owns b len)by(intros;apply BaseCover;left;now left).
assert(BsO:owns bs 80)by(apply Reg;left;left;auto).
assert(TxO:owns tx 72)by(apply Reg;right;auto).
assert(FenceO:owns fence(w2n first-w2n fence))by(apply BaseCover;left;right;auto).
destruct(YfxR s t bs tx msg fence first dst key value ret owns BsO TxO FenceO M Runtime Slot Supported Dst Key Value Run)as(FinalRuntime&Protected&WarmRead).
split;[split;[exact FinalRuntime|]|exact Protected].
destruct Runtime as(h&os&fs&warm&Ptr&Al&Limit&BsFit&TxFit&MF&Fst&Top&Bs&Ts&Bl&Tr&Warm&Gr&ND&Bounds).
destruct Cat as(hp&parts&records&zones&old&fresh&index&H&Dir&Block&Tx&Group&Strong&SX&IndexName&IndexWidth&IndexOrder&IndexReady&IndexApart&IndexBuf&IndexCatalog&Floor&Bound&Regions&Reads).
assert(hs=hp)by(unfold Yo in Hs,H;rewrite H in Hs;now injection Hs);subst hs.
destruct(Prot hp old fresh st H Block Tx(fun q J=>proj1(proj1 Group q J))Nx Rst)as(SOrder&SApart&SBuf).
unfold Yo in Ptr,H;rewrite H in Ptr;injection Ptr as<-.
assert(OS:old=os).
{ apply(Yhx s hp hp bs _ _ _ Block Bl);intros q I;[apply(proj1(proj1 Group q(in_or_app _ _ _(or_introl I))))|apply(proj1(proj1 Gr q(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_introl I))))))]. }
assert(FS:fresh=fs).
{ apply(Yhx s hp hp tx _ _ _ Tx Tr);intros q I;[apply(proj1(proj1 Group q(in_or_app _ _ _(or_intror I))))|apply(proj1(proj1 Gr q(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_intror I))))))]. }
subst os fs.
rewrite map_app in ND;pose proof(NoDup_app_remove_r _ _ ND)as Unique.
set(extended:=fun b len=>owns b len \/YZ index b len \/YZ st b len).
assert(WithIndex:Yc1 s hp extended(old++fresh)).
{ split;[|exact(proj2 Group)].
intros r I;destruct(proj1 Group r I)as(Rdy&Apart);split;[exact Rdy|intros b len p bytes[O|[Ix|Ix]]Part].
- exact(proj2(proj1 Gr r(in_or_app _ _ _(or_introl I)))b len p bytes O Part).
- pose proof(IndexApart p bytes b len ltac:(right;right;exists r;exact(conj I Part))Ix);unfold YV in*;tauto.
- pose proof(SApart p bytes b len ltac:(right;right;exists r;exact(conj I Part))Ix);unfold YV in*;tauto. }
assert(ExtBounds:forall b len,extended b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n hp).
{ intros b len[O|[Part|Part]];[exact(Bounds b len O)| |].
- destruct IndexReady as(L&W&Wide&Live);exact(Yhi _ _ _ _ _ _ Live L Wide b len Part).
- destruct Rst as(L&W&Wide&Live);exact(Yhi _ _ _ _ _ _ Live L Wide b len Part). }
destruct(YfxQ s bs tx dst old fresh Block Tx Slot)as(front&item&post&ListEq&Di&WhichItem&Replace).
set(peers:=front++post).
assert(Item:List.In item(old++fresh))by(rewrite ListEq;apply in_elt).
pose proof(proj1(proj1 Group item Item))as RR.
pose proof(YfxM s hp owns extended item key(fun b len Own=>or_introl Own)(Supported hp item H ltac:(congruence)RR))as JK.
pose proof Unique as Unique0;rewrite map_app in Unique0;apply NoDup_app_remove_l in Unique0.
rewrite ListEq in WithIndex,Unique,SX.
assert(Ne:forall q,List.In q peers ->Yx item<>Yx q).
{ intros q I E;rewrite map_app in Unique;cbn[map]in Unique;apply(List.NoDup_remove_2(map Yx front)(map Yx post)(Yx item)Unique);rewrite<-map_app,E;apply in_map;exact I. }
pose proof(fun r=>proj2(middle_members front post item r))as Incl.
destruct(YfxO s t hp extended item peers key value directory parts records zones ret M ltac:(congruence)Key Value JK Ne ExtBounds Dir Al Limit(Strong item Item WhichItem)
(YA2 s hp extended _ _ Incl WithIndex)(fun r I=>SX r(Incl r I))Run)as(top&arrays&P&Align&Span&FinalDir&Growth&New&GrNew&SepNew&ReadCells&Keep).
set(more:=Ywc parts hp top)in*.
set(new:=YdD item arrays)in*.
destruct(Replace arrays)as(oldNew&freshNew&NewList&Bind&FromOld).
fold new in NewList,FromOld.
assert(InclNew:forall r,List.In r(oldNew++freshNew) ->List.In r(new::peers))by(intros r I;rewrite NewList in I;exact(proj1(middle_members _ _ _ _)I)).
pose proof(YA2 t top extended _ _ InclNew GrNew)as WideGroup.
assert(W:forall b len a,regular b len ->YB b len a ->memory t a=memory s a)by(intros b len a O Cell;exact(Keep b len a(or_introl(or_introl(Reg b len O)))Cell)).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
assert(Bframe:YnI s t bs 80).
{ split;[exact Dom|intros a C;apply(W bs 80 a);[left;left;auto|exact C]]. }
assert(Tframe:YnI s t tx 72).
{ split;[exact Dom|intros a C;apply(W tx 72 a);[right;auto|exact C]]. }
assert(Ix:YaB t top index).
{ destruct IndexReady as(L&Wd&Wide&Live);split;[exact L|split;[exact Wd|split;[exact Wide|]]].
apply(YfL s t hp top _ _ _(table_lanes index)_ Live(proj1 Span)Wd eq_refl Dom Byte).
intros b len a Seg Cell;exact(Keep b len a(or_introl(or_intror(or_introl Seg)))Cell). }
assert(St:YaB t top st).
{ destruct Rst as(L&Wd&Wide&Live);split;[exact L|split;[exact Wd|split;[exact Wide|]]].
apply(YfL s t hp top _ _ _(table_lanes st)_ Live(proj1 Span)Wd eq_refl Dom Byte).
intros b len a Seg Cell;exact(Keep b len a(or_introl(or_intror(or_intror Seg)))Cell). }
assert(Nt:FLOOKUP(globals t)(Yag true)=Some(ValWord(Yx st))).
{ rewrite(YbI(Yag true)_(Ybx _ 10)(Yi guestFn_htab_set)ltac:(vm_compute;reflexivity)s t _(proj1 M)Run);exact Nx. }
assert(Bot:List.Forall2(YaR t bs)(block_rows++[YaF])old).
{ apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|exact Bframe|exact Block].
intros r In;apply in_app_or in In as[I|[<-|[]]];[exact(YiG _ _ block_rows_checked _ I)|reflexivity]. }
assert(Bft:List.Forall2(YaR t tx)tx_rows fresh).
{ apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|exact Tframe|exact Tx].
intros r I;unfold tx_rows in I;cbn[List.In]in I;repeat destruct I as[<-|I];try contradiction;reflexivity|| (vm_compute;discriminate). }
destruct(Bind t Bot Bft)as[BoN TxN].
split.
2:{ split;[|exists top,st;exact(conj P(conj Nt(conj St Upper)))].
intros hp' old' fresh' ix H' B' T' R' G' I'.
assert(ix=st)by(apply(Ya8 t hp' top ix st(YaQ t hp' ix I')(YaQ t top st St));rewrite Nt in G';now injection G').
subst ix.
assert(old'=oldNew)by(apply(Yhx t hp' top bs _ _ _ B' BoN);intros q I;[apply R';apply in_or_app;now left|apply(proj1(proj1 WideGroup q(in_or_app _ _ _(or_introl I))))]).
assert(fresh'=freshNew)by(apply(Yhx t hp' top tx _ _ _ T' TxN);intros q I;[apply R';apply in_or_app;now right|apply(proj1(proj1 WideGroup q(in_or_app _ _ _(or_intror I))))]).
subst old' fresh';split;[exact SOrder|split;[|exact SBuf]].
intros b len p bytes[Prefix|[TxPart|(r&I&R)]]Part.
- exact(SApart b len p bytes(or_introl Prefix)Part).
- exact(SApart b len p bytes(or_intror(or_introl TxPart))Part).
- pose proof(proj2(proj1 WideGroup r I)p bytes b len(or_intror(or_intror Part))R);unfold YV in*;tauto. }
exists top,more,records,zones,oldNew,freshNew,index.
split;[exact P|split;[exact FinalDir|split;[exact BoN|split;[exact TxN|]]]].
split.
*split;[|exact(proj2 WideGroup)];intros r I;destruct(proj1 WideGroup r I)as(Ready&Apart).
exact(conj Ready(fun b len p bytes O R=>Apart b len p bytes(or_introl(Reg b len O))R)).
*split.
-- intros r I Which;destruct(InclNew r I)as[<-|PeerR].
{ exact New. }
assert(OldPeer:List.In r(old++fresh))by(rewrite ListEq;apply Incl;now right).
assert(Orig:List.In r old \/exists i,List.In i[8;24;40;56] /\Yj s tx i=Word(Yx r)).
{ destruct Which as[OldR|(i&Off&SlotAfter)].
- destruct(FromOld r OldR)as[->|OldIn];[exfalso;exact(Ne new PeerR eq_refl)|now left].
- right;exists i;split;[exact Off|]. unfold Yj in*;rewrite<-SlotAfter;symmetry;apply(proj2 Tframe);unfold YB;destruct Off as[<-|[<-|[<-|[<-|[]]]]];rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
destruct(Strong r OldPeer Orig)as(L&Wd&Wide&Live);split;[exact L|split;[exact Wd|split;[exact Wide|]]].
apply(YfL s t hp top _ _ _(table_lanes r)_ Live(proj1 Span)Wd eq_refl Dom Byte).
intros b len a Seg C;exact(Keep b len a(or_intror(ex_intro _ r(conj PeerR Seg)))C).
-- split;[intros r I;exact(SepNew r(InclNew r I))|].
split;[rewrite(YB9 s t ret M Run(Yag false)ltac:(cbn;tauto));exact IndexName|].
split;[exact IndexWidth|split;[exact IndexOrder|split;[exact Ix|split]]].
++intros b len p bytes[Prefix|[TxPart|(r&I&R)]]Part.
**exact(IndexApart b len p bytes(or_introl Prefix)Part).
**exact(IndexApart b len p bytes(or_intror(or_introl TxPart))Part).
**pose proof(proj2(proj1 WideGroup r I)p bytes b len(or_intror(or_introl Part))R);unfold YV in*;tauto.
++split;[exact IndexBuf|split;[exact(YY8 s t hp top directory parts records zones index index Dir IndexCatalog Ix eq_refl(or_introl eq_refl))|split;[exact Floor|split;[lia|split]]]].
**assert(Ext:forall b len,Ycx parts records zones b len ->Ycx more records zones b len).
{ intros b len((p&size&Cover&L&R) &Separated);split;[exists p,size;split;[exact(proj1 Growth p size Cover)|lia]|exact Separated]. }
destruct Regions as(B&T&C&K&S0).
exact(conj(Ext _ _ B)(conj(Ext _ _ T)(conj(Ext _ _ C)(conj(Ext _ _ K)(Ext _ _ S0))))).
**refine(YeFZ s t hp top directory parts more records zones(w2n fence)index Dir Reads _ IndexName(YB9 s t ret M Run(Yag false)ltac:(cbn;tauto))IndexReady Ix).
intros b len Piece a C;exact(ReadCells b len a Piece C).
Qed.
End QbMd.
Module QbMe.
Import Qb88 Qb87 Qb86 Qan.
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
Import Qeb QaA Qwc Qb8d QbMd QbMa QbMc Qqz Qar QY QT QU QbF QZ Qcm QaH QQ QmA Qn5 Qbs Qac QN Qaq Qas QyD QaQ QfJ Qae Qea QaW Qcp QbMb QnK Qs4.
Open Scope N_scope.
Local Opaque Yh evaluate.
Theorem YfxT {F}(head s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first tab key value ret:let G:=Ybr head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
mapped s ->G s ->YfxP s bs tx tab ->YfxK s(Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop)tab key ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(Yi guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->G t.
Proof.
intros G M(Pair& (Warm0&Fields) &Old)Slot Target T K V Run.
set(owns:=Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop)in*.
set(reg:=Ydo(Ybq bs pl rows n log bo arr(BuilderKeyBuffer buf)tx)tx).
assert(Cover:forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len)by(intros;now left).
destruct(YfxS s t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop tab key value ret owns(fun b len O=>O)M Pair Slot Target T K V Run)as(After&Words).
pose proof(proj1 Pair)as(hp&os&fs&ws&Hp&Align&Lim&BsEnd&TxEnd&Fence&Msg&Top&Bs&Ts&Bl&Tr&Warm&Gr&Unique&Bounds).
pose proof(w2n_lt hp)as Hdim.
split;[exact After|].
split.
+split.
*apply(Yrv s t msg ltac:(lia));[|exact Warm0].
intros x A;apply(Words fence(w2n first-w2n fence));[apply Cover;right;auto|unfold YB in*;lia].
*apply(YhK s t tx Fields).
intros q J;pose proof(Yf1g q J);unfold Yj;apply(Words tx 72);[apply Cover;left;right;auto|].
unfold YB;rewrite Yq by lia;lia.
+intros x E.
assert(C:forall b len,Ybq bs pl rows n log bo arr(BuilderKeyBuffer buf)tx b len ->owns b len)by(intros b len Reg;apply Cover;left;left;exact Reg).
pose proof(Bounds pl 64(C pl 64 ltac:(right;left;auto)))as P.
pose proof(Bounds bo 72(C bo 72 ltac:(right;right;right;left;left;right;left;auto)))as Bo.
destruct(Yf2B head bs pl rows n log bo arr(BuilderKeyBuffer buf)tx x ltac:(lia)ltac:(lia)E)as(b&len&Rg&Within).
exact(eq_trans(Words b len x(C b len Rg)Within)(Old x E)).
Qed.
Theorem YfxU {F}(head s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first tab key value ret:let G:=Ybr head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
mapped s ->G s ->YfxP s bs tx tab ->mark_key s tab key ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(Yi guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->G t.
Proof.
intros G M Before Slot Mark.
exact(YfxT head s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first tab key value ret M Before Slot(YfxL s _ tab key Mark)).
Qed.
Lemma YfxV {F}phase(s:state 64 F)tx key hp:Yo s hp ->aligned 3 hp ->account_key_phase phase s tx key ->exists tab,Yan s tx 8 tab/\mark_key s tab key.
Proof.
intros Hp Al[((h&r&H&Slot&R&W) &Hi&Fit)|(h&r&H&Slot&R&W&Q)];exists(Yx r);split;[exact Slot| |exact Slot|];exists h,r;refine(conj H(conj eq_refl(conj R _))).
- left;rewrite W;auto.
- unfold Yo in Hp,H;rewrite Hp in H;injection H as<-.
exact(Yf3l phase s hp r key R Al Q).
Qed.
Theorem YfxW {F}phase(head s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first name key:let G:=Ybr head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
mapped s ->G s ->account_key_phase phase s tx key ->Ya s(strlit name)key ->evaluate(YdZ 8 name,s)=(None,t) ->G t.
Proof.
intros G M Before Ready K Run.
pose proof(proj1(proj1 Before))as(hp&os&fs&ws&H&A&_&_&_&_&_&_&_&Ts&_).
destruct(YfxV phase s tx key hp H A Ready)as(tab&Slot&Target).
destruct(Ylk s t 8 name tx tab key(proj1 M)Ts Slot K Run)as(en&fin&ret&T&Key&V&Entry&Body&Exit).
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact M).
assert(SlotE:Yj en tx 8=Word tab)by(change(Yj(Yl en)tx 8=Word tab);rewrite Entry;exact(proj2 Slot)).
assert(TargetE:mark_key en tab key).
{ destruct Target as(h&r&P&R&Row&Q);exists h,r;split.
- change(Yo(Yl en)h);now rewrite Entry.
- exact(conj R(conj(Yib s en h r Entry Row)Q)). }
pose proof(Yco head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop s en Entry Before)as Pre.
apply(Yco head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop fin t Exit).
exact(YfxU head en fin bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first
tab key(n2w 1)ret Me Pre(or_intror(ex_intro _(Build_record_table 8 20 24 32)(conj(or_introl eq_refl)(conj(or_introl eq_refl)SlotE))))TargetE T Key V Body).
Qed.
Lemma YfxX {F}(s:state 64 F)bs key hp:Yo s hp ->aligned 3 hp ->YeW s bs key ->exists tab,Yan s bs 72 tab/\mark_key s tab key.
Proof.
intros Hp Al[((h&r&H&Slot&R&W) &Hi&Fit)|(h&r&H&Slot&R&W&Q)];exists(Yx r);split;[exact Slot| |exact Slot|];exists h,r;refine(conj H(conj eq_refl(conj R _))).
- left;rewrite W;auto.
- unfold Yo in Hp,H;rewrite Hp in H;injection H as<-.
exact(Yf3l true s hp r key R Al Q).
Qed.
Theorem YfxY {F}(head s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first key result:let G:=Ybr head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
mapped s ->G s ->YeW s bs key ->Ya s(strlit "addr")key ->evaluate(Yi guestFn_record_pre_state_read,s)=(Some(panSem.Return result),t) ->G t.
Proof.
intros G M Before Ready K Run.
pose proof(proj1(proj1 Before))as(hp&os&fs&ws&H&A&_&_&_&_&_&_&Bs&_).
destruct(YfxX s bs key hp H A Ready)as(tab&Slot&Target).
destruct(YoV s t bs tab result(proj1 M)Bs Slot Run)as(en&fin&ret&addr&Entry&Exit&Input&T&Key&V&Body).
unfold Ya in K,Input;rewrite K in Input;injection Input as<-.
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact M).
assert(SlotE:Yj en bs 72=Word tab)by(change(Yj(Yl en)bs 72=Word tab);rewrite Entry;exact(proj2 Slot)).
assert(TargetE:mark_key en tab key).
{ destruct Target as(h&r&P&R&Row&Q);exists h,r;split.
- change(Yo(Yl en)h);now rewrite Entry.
- exact(conj R(conj(Yib s en h r Entry Row)Q)). }
pose proof(Yco head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop s en Entry Before)as Pre.
apply(Yco head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop fin t Exit).
exact(YfxU head en fin bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first
tab key(n2w 1)ret Me Pre(or_introl SlotE)TargetE T Key V Body).
Qed.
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
Import Parameters.
Import SourceSemantics.
Import lemmas.
Import alignment.
Import asm.
Import Qeb Qwc Qb8d QbMa QbMc Qqz QbMe QY QU Qr1 QQ Qac QN Qas QaQ Qae Qcp.
Open Scope N_scope.
Local Opaque Yh evaluate.
Theorem YfxZ {F}(head s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first key:let G:=Ybr head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
mapped s ->G s ->YfR s tx key ->Ya s(strlit "k")key ->evaluate(YdZ 40 "k",s)=(None,t) ->G t.
Proof.
intros G M Before(h&item&P&Slot&Tr&Width&Bound)K Run.
pose proof(proj1(proj1 Before))as(hp&os&fs&ws&H&A&_&_&_&_&_&_&_&Ts&_).
assert(h=hp)by(unfold Yo in H,P;rewrite H in P;now injection P);subst h.
set(tab:=Yx item)in*.
assert(Target:mark_key s tab key).
{ exists hp,item;split;[exact H|split;[reflexivity|split;[exact Tr|]]].
apply(Yf3l true s hp item key Tr A).
left;rewrite Width;fold tab;lia. }
destruct(Ylk s t 40 "k" tx tab key(proj1 M)Ts Slot K Run)as(en&fin&ret&T&Key&V&Entry&Body&Exit).
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact M).
assert(SlotE:Yj en tx 40=Word tab)by(change(Yj(Yl en)tx 40=Word tab);rewrite Entry;exact(proj2 Slot)).
assert(TargetE:mark_key en tab key).
{ destruct Target as(h&r&Ptr&R&Row&Q);exists h,r;split.
- change(Yo(Yl en)h);now rewrite Entry.
- exact(conj R(conj(Yib s en h r Entry Row)Q)). }
pose proof(Yco head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop s en Entry Before)as Pre.
apply(Yco head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop fin t Exit).
exact(YfxU head en fin bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first
tab key(n2w 1)ret Me Pre(or_intror(ex_intro _(Build_record_table 40 52 56 8)(conj(or_intror(or_intror(or_intror(or_intror(or_introl eq_refl)))))(conj(or_intror(or_intror(or_introl eq_refl)))SlotE))))TargetE T Key V Body).
Qed.
End QbMf.
Module QbMg.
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
Import Qeb QaA Qb91 Qb8q Qar QY QT QU Qsq QZ QQ Qn5 Qgl Qac QaI QN Qaq QaQ Qae QxJ.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Section Effects.
Context {F:Type}.
Variables bs pl rows n bo arr tx log:word 64.
Variable builder:Qar.builder_region.
Variables msg fence first:word 64.
Local Abbreviation RM:=(fun x:state 64 F=>Yao x bs pl rows n bo arr tx log builder msg fence first).
Local Abbreviation owns:=(YS bs pl rows n bo arr tx log builder fence first).
Definition Yfxa(s t:state 64 F):Prop:=RM t/\memaddrs t=memaddrs s/\be t=be s/\
(forall off,List.In off[16;32;48;64] ->Yj t tx off=Yj s tx off) /\
forall hp,Yo s hp ->Yf4O s t tx hp.
Lemma Yfxb(s u t:state 64 F):Yfxa s u ->Yfxa u t ->Yfxa s t.
Proof.
intros(R&D&B&Slots&P)(T&Dt&Bt&St&Q).
refine(conj T(conj(eq_trans Dt D)(conj(eq_trans Bt B)(conj(fun i I=>eq_trans(St i I)(Slots i I))_)))).
pose proof R as(h&_&_&_&H&_).
intros hp Ptr;exact(Yf5F s u t bs pl rows n bo arr tx log builder msg fence first hp h(P hp Ptr)D B Slots R H(Q h H)).
Qed.
Lemma Yfxc(s t:state 64 F):RM s ->Yl t=Yl s ->Yfxa s t.
Proof.
intros R E.
refine(conj(Ycm s t _ _ _ _ _ _ _ _ _ _ _ _ E R)
(conj(f_equal(@memaddrs 64 F)E)(conj(f_equal(@be 64 F)E)(conj _ _)))).
- intros i _;exact(f_equal(fun x=>Yj x tx i)E).
- intros hp _ off r _ _ _ b len a _ _;exact(f_equal(fun x=>memory x a)E).
Qed.
Lemma Yfxd(s t:state 64 F):RM s ->RM t ->memaddrs t=memaddrs s ->be t=be s ->
(forall a,YB tx 72 a ->memory t a=memory s a) ->
(forall hp,Yo s hp ->Yf4O s t tx hp) ->Yfxa s t.
Proof.
intros(h&_&_&_&_&_&_&_&F0&F1&F2&F3&_)R D B Keep Step.
refine(conj R(conj D(conj B(conj _ Step)))).
pose proof(w2n_lt h);intros i I;unfold Yj;apply Keep;unfold YB.
destruct I as[<-|[<-|[<-|[<-|[]]]]];rewrite Yq by lia;lia.
Qed.
Lemma Yfxe(s t:state 64 F)hp:RM s ->RM t ->Yo s hp ->memaddrs t=memaddrs s ->be t=be s ->
(forall a,w2n bs<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a) ->Yfxa s t.
Proof.
intros R T H D B Keep.
apply(Yfxd s t R T D B).
- destruct R as(q&_&_&_&P&_&_&A&C&E&G&J&_).
pose proof(Yc3 s hp q H P)as Eq;subst q.
intros a L;unfold YB in L;apply Keep;lia.
- intros q P;pose proof(Yc3 s hp q H P)as Eq;subst q.
exact(Yf5G s t bs pl rows n bo arr tx log builder msg fence first hp R H Keep).
Qed.
Lemma Yfxf phase(s t:state 64 F)key:RM s ->account_key_phase phase s tx key ->mapped s ->Ya s(strlit "addr")key ->evaluate(YdZ 8 "addr",s)=(None,t) ->Yfxa s t/\(phase=true ->account_key_phase false t tx key).
Proof.
intros R Phase M A Run.
destruct(account_mark_step phase s t bs pl rows n bo arr tx log builder msg fence first key R Phase M A Run)as(T&K).
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
split;[apply(Yfxd s t R T D B)|exact K].
- intro addr;exact(Yfa8 s t bs tx msg fence first owns(Build_record_table 8 20 24 32)"addr" key R(or_introl eq_refl)M A Run tx 72 addr(or_introl(or_intror(conj eq_refl eq_refl)))).
- intros hp;exact(Yf5C s t bs tx msg fence first owns hp(Build_record_table 8 20 24 32)"addr" key R(or_introl eq_refl)M A Run(or_introl eq_refl)).
Qed.
Lemma Yfxg(s t:state 64 F)ret:RM s ->RM t ->mapped s ->evaluate(Yi guestFn_record_pre_state_read,s)=(Some(panSem.Return ret),t) ->Yfxa s t.
Proof.
intros R T M Run.
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
apply(Yfxd s t R T D B).
- intro addr;exact(Yfa9 s t bs tx msg fence first owns ret R M Run tx 72 addr(or_introl(or_intror(conj eq_refl eq_refl)))).
- intros hp;exact(Yf5D s t bs tx msg fence first owns hp ret R M Run).
Qed.
End Effects.
End QbMg.
Module QbMh.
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
Import Qeb QaB Qwc QbMg Qqz QbMe Qcy Qar QT QU QQ Qs4 Qn5 QML Q5I Qab QiQ QJ Qac QaI QaR QN.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Section Account.
Context {F:Type}.
Variables bs pl rows n bo arr tx log:word 64.
Variables buf cell dir msg fence first:word 64.
Variable floor:N.
Variables packet stop:word 64.
Variable head:state 64 F.
Let builder:=BuilderKeyBuffer buf.
Let G:=Ybr head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop.
Let Move:=Yco head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop.
Let RM:=fun x:state 64 F=>Yao x bs pl rows n bo arr tx log builder msg fence first.
Lemma Yj0(s:state 64 F):G s ->RM s.
Proof.
intros A;exact(Yqh s bs pl rows n bo arr tx log builder msg fence first packet stop(proj1(proj1 A))).
Qed.
Variables(root:prog 64)(start:state 64 F).
Hypothesis Map:mapped start.
Hypothesis Witness:forall en t v,reached root start after_block_read en ->G en ->evaluate(after_block_read,en)=(Some(panSem.Return v),t) ->G t.
Lemma Yfxh(s t:state 64 F)key ret:reached root start block_lookup_tail s ->G s ->YeW s bs key ->Ya s(strlit "addr")key ->evaluate(block_lookup_tail,s)=(Some(panSem.Return ret),t) ->G t.
Proof.
intros Visit Tables Phase Addr Run.
pose proof(path_mapped _ _ _ _ Map Visit)as Ms.
destruct(Ypq _ _ s t key ret Visit(proj1 Ms)Addr Run)as[Frame|(mark&marked&before&done_&value&AtMark&Entry&Key&Write&Next&_&AtWitness&Read&Exit)].
- exact(Move s t Frame Tables).
- assert(Mm:mapped mark)by(change(mapped(Yl mark));rewrite Entry;exact Ms).
pose proof(Move s mark Entry Tables)as Start.
pose proof(YfxY head mark marked bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first key value
Mm Start(Yio s mark bs key Entry Phase)Key Write)as W.
exact(Move done_ t Exit(Witness before done_ ret AtWitness(Move marked before Next W)Read)).
Qed.
Lemma Yfxi(s t:state 64 F)key ret:reached root start(Yi guestFn_get_account_optional)s ->G s ->account_key_phase true s tx key ->YeW s bs key ->Ya s(strlit "addr")key ->evaluate(Yi guestFn_get_account_optional,s)=(Some(panSem.Return ret),t) ->G t.
Proof.
intros Visit State Phase Block Addr Run.
pose proof(Yj0 s State)as Tables.
pose proof(path_mapped _ _ _ _ Map Visit)as Ms.
rewrite(proj1 installed_account_marks)in Run.
set(tail:=YmT(Yi guestFn_get_account_optional)).
destruct(YaD(YdZ 8 "addr")tail s t ret eq_refl Run)as(u&Mark&Tail).
destruct(Yfxf bs pl rows n bo arr tx log builder msg fence first true s u key Tables Phase Ms Addr Mark)as(A&PhaseU).
pose proof(YfxW true head s u bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first
"addr" key Ms State Phase Addr Mark)as Gu.
pose proof(proj1 A)as Ru.
pose proof(YZS s u bs pl rows n bo arr tx log builder msg fence first key Tables Block Ms Addr Mark)as BlockU.
assert(AtTail:reached root start tail u).
{ rewrite(proj1 installed_account_marks)in Visit;exact(reached_child _ _ _ _ _ _ Visit(seq_right_run _ _ _ _ Mark)). }
pose proof(path_mapped _ _ _ _ Map AtTail)as Mu.
pose proof(YDM s u key Addr Mark)as Au.
destruct(Yya _ _ u t key ret AtTail(proj1 Mu)Au Tail)as[Same|(mark&marked&last&value&AddrM&Entry&MarkM&AtBlock&Read&Exit)].
- exact(Move u t Same Gu).
- assert(Mm:mapped mark)by(change(mapped(Yl mark));rewrite Entry;exact Mu).
pose proof(Move u mark Entry Gu)as B.
pose proof(Yj0 mark B)as Rm.
pose proof(YfxW false head mark marked bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first
"addr" key Mm B(account_key_phase_frame false u mark tx key Entry(PhaseU eq_refl))AddrM MarkM)as C.
pose proof(YZS mark marked bs pl rows n bo arr tx log builder msg fence first key
Rm(Yio u mark bs key Entry BlockU)Mm AddrM MarkM)as BlockZ.
pose proof(Yfxh marked last key value AtBlock C BlockZ(YDM mark marked key AddrM MarkM)Read)as D.
exact(Move last t Exit D).
Qed.
End Account.
End QbMh.
Module QbMi.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import panLang.
Import Qeb QgJ Qbe QaB QbMf Qb8p QOZ QbMh Qwc Qqz QY QT QU Qbc QdI QZ Qbg QMS Qr1 QQ Qvv QcH QmA Qbb Qaw Qab QbB Qah Q5O Q0O QN Qaz Qea Qam Qad.
Open Scope N_scope.
Import extra.
Local Opaque evaluate Yh guestAst.
Section Getter.
Context {F:Type}(head:state 64 F)(bs pl rows n bo arr tx log buf cell dir msg fence first:word 64)(floor:N)(packet stop:word 64).
Let G:=Ybr head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop.
Let kb:=YE bs.
Lemma YX0(s t:state 64 F):mapped s ->G s ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n kb ->w2n kb+64<=w2n log ->w2n log<=w2n tx ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->globals t=globals s ->memaddrs t=memaddrs s ->be t=be s ->YdH s t(w2n kb)52 ->G t.
Proof.
intros M Before PL Lo Hi L O BA Low Glo D B W.
pose proof Before as(Pair& (Warm&Fields) &Early).
pose proof(Yj0 bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop head s Before)as RM.
pose proof RM as(hp&os&fs&ws&H&A&Max&BT&TF&FM&MF&FH&_).
split.
- refine(Yf4N s t bs pl rows n bo arr tx log buf cell dir msg fence first floor _ kb 52
M Pair RM Low ltac:(lia)L ltac:(lia)ltac:(right;lia)_ Glo D B W).
exists kb,64;split;[left;apply active_key_region|lia].
- pose proof(w2n_lt hp);pose proof(w2n_lt arr);split.
+split.
*apply(Yrv s t msg ltac:(lia));[intros a[Start Limit];apply W;lia|exact Warm].
*apply(YhK s t tx Fields);intros spec I;pose proof(YCz spec I).
unfold Yj;apply W;rewrite Yq by lia;lia.
+intros a E;rewrite<-(Early a E);apply W.
destruct E as[[<-|[<-|[<-|[<-|[]]]]]|[Lword _]];try rewrite Yq by lia;lia.
Qed.
Lemma YNB(s t:state 64 F):mapped s ->Yln s t ->G s ->G t.
Proof.
intros M(Eq&D&B&W).
apply(Yvb head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop s t M D B);
[intros;now rewrite Eq|now rewrite Eq|exact W].
Qed.
Theorem Yfxj(s t:state 64 F)ret:G s ->YfR s tx kb ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n kb ->w2n kb+64<=w2n log ->w2n log<=w2n tx ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->mapped s ->FLOOKUP(globals s)(strlit "sk_buf")=Some(ValWord kb) ->evaluate(Yi guestFn_get_code,s)=(Some(panSem.Return ret),t) ->G t.
Proof.
intros Prefix Cache PL Lo Hi After O BA Low M Buf Run.
pose proof(proj1(proj1 Prefix))as(hp&_&_&_&Ptr&Al&Lim&BsFit&TxFit&Fence&Msg&First&_).
assert(Floor:w2n kb+64<=w2n tx)by lia.
assert(BeforeLog:w2n bs+80<=w2n log)by lia.
destruct(YN7 _(YbV 8)_ _ _(proj1 get_code_read_prefix)s t ret(proj1 M)Run)as[Data|(en&last&At&Body&Before&Final)].
- pose proof(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
refine(YNB s t M _ Prefix).
exact(conj(f_equal snd Data)(conj D(conj B(fun c _=>f_equal(fun m=>m c)(f_equal fst Data))))).
- pose proof(path_mapped _ _ _ _ M At)as Me.
assert(Ge:globals en=globals s)by exact(f_equal snd Before).
assert(De:memaddrs en=memaddrs s)by(rewrite(proj2 Me);exact(eq_sym(proj2 M))).
assert(Be:be en=be s)by exact(reached_byte_order _ _ _ _ At).
assert(Pre:G en).
{ refine(YNB s en M _ Prefix).
exact(conj Ge(conj De(conj Be(fun c _=>f_equal(fun m=>m c)(f_equal fst Before))))). }
assert(Ce:YfR en tx kb)by(apply(Yxf s en _ _ Cache Ge);[exact De|exact Be|exact(f_equal fst Before)]).
rewrite(proj1 code_insert_suffix)in Body.
destruct(Ybb _ _ _ _ _ _ _ _ Body)as(vs&b&ls&rt&val&z&last' &A&L&Make&Tail&Close).
destruct(Yfh val(Yo8 _ _ _ _ _ _ _ _ _ _ _ _ _ Body A L Make))as[key ->].
assert(Fn:FLOOKUP Yh(strlit "sk_make")=Some([(strlit "addr",One);(strlit "key",One)],(Yi guestFn_sk_make,One)))by(vm_compute;reflexivity).
pose proof(Yaj _ _ _ _ _ _ _ _ _(proj1 Me)Fn L)as ->.
lazymatch type of Make with evaluate(_,?st)=_=>set(entry:=st)in*end.
assert(Sk:FLOOKUP(globals entry)(strlit "sk_buf")=Some(ValWord kb))by(change(FLOOKUP(globals en)(strlit "sk_buf")=Some(ValWord kb));rewrite Ge;exact Buf).
pose proof(YQh entry z kb(ValWord key)(proj1 Me)Sk ltac:(pose proof(w2n_lt Yz);lia)Make)as Id;assert(EqualKey:key=kb)by(now injection Id).
destruct(Yjw entry z kb(ValWord key)(proj1 Me)Sk ltac:(pose proof(w2n_lt Yz);lia)Make)as(Gz&Around).
pose proof(YX0 entry z Me(Yco head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop en entry eq_refl Pre)PL Lo Hi After O BA Low Gz(proj1(evaluate_invariants _ _ _ _ Make))(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Make))))Around)as Ck.
assert(Centry:YfR entry tx kb)by(exact(Yxf en entry _ _ Ce eq_refl eq_refl eq_refl eq_refl)).
pose proof(Ydbp entry z tx kb Centry Floor ltac:(pose proof(w2n_lt hp);lia)Gz(proj1(evaluate_invariants _ _ _ _ Make))(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Make))))Around)as Cz.
lazymatch type of Tail with evaluate(_,?bound)=_=>set(u:=bound)in*end.
destruct(YaD(YdZ 40 "k")_ _ _ _ eq_refl Tail)as(mid&Write&Last).
assert(Mu:mapped u)by exact(YQ _ _ _ _ Make Me).
assert(Key:Ya u(strlit "k")kb)by(rewrite<-EqualKey;unfold u;apply YaS).
pose proof(YQ _ _ _ _ Write Mu)as Mm;pose proof(YQ _ _ _ _ Run M)as Mt.
pose proof(Ydq _(YbV 8)YIy(proj2 code_insert_suffix)_ _ _(proj1 Mm)Last)as LastData.
assert(All:Yy t=Yy mid)by(rewrite Final,Close;exact LastData).
assert(Cu:YfR u tx kb)by(exact(Yxf z u _ _ Cz eq_refl eq_refl eq_refl eq_refl)).
pose proof(YfxZ head u mid bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first kb Mu(Yco head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop z u eq_refl Ck)Cu Key Write)as Imid.
assert(D:memaddrs t=memaddrs mid)by(rewrite(proj2 Mt);exact(eq_sym(proj2 Mm))).
assert(B:be t=be mid).
{ rewrite(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Run)))),(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Write)))).
change(be s=be z);rewrite(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Make))));exact(eq_sym(reached_byte_order _ _ _ _ At)). }
refine(YNB mid t Mm _ Imid).
exact(conj(f_equal snd All)(conj D(conj B(fun c _=>f_equal(fun m=>m c)(f_equal fst All))))).
Qed.
End Getter.
End QbMi.
Module QbMj.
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
Import Qaz Qca Qcq QeR QY Qan.
Open Scope N_scope.
Import alignment.
Import Qez Qb1 Qar Qfd Qig Qcj Qb9 Qas QbA Qa9 QmQ Qib Qbs QaW Qep QkB Qev Qcm QnF Qk4 Qaq QeS Qae QaI Qys QaA QaQ Qkt QCw Ql5 QOk Qa3 QU Qaa QQ QN QT Qaf QJ QaH QY QaP QbQ QbP Qjs QdW Qbh QaR QaD QgU Qdh Qbd Qbq QcK Qdc Qm0 Qd8.
Theorem Yfxk {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor ceiling hp top:mapped s ->YFd s bs pl rows n bo arr tx log buf cell dir floor ceiling ->Yo s hp ->Yo t top ->w2n hp<=w2n top ->w2n tx+72<=w2n hp ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->w2n log+YJ<=w2n arr+128 ->w2n log+YJ<=floor ->FLOOKUP(globals t)(strlit "bal_accounts")=FLOOKUP(globals s)(strlit "bal_accounts") ->FLOOKUP(globals t)(Yag false)=FLOOKUP(globals s)(Yag false) ->memaddrs t=memaddrs s ->be t=be s ->Yxo s t hp log ->YFd t bs pl rows n bo arr tx log buf cell dir floor ceiling.
Proof.
intros M(h&parts&records&zones&old&fresh&index&H&Dir&B&T&Group&Strong&Sep&Name&Width&Start&Ready&Apart&Scratch&Safe&Floor&Bound&Regions&Reads)Ptr Stop Grow TxEnd Before After IdxLo FloorLo Accounts K Dom Byte Write.
unfold Yo in H,Ptr;rewrite Ptr in H;injection H as<-.
set(reg:=Ydo(Ybq bs pl rows n log bo arr(BuilderKeyBuffer buf)tx)tx)in*.
assert(Own:reg log YJ)by(left;right;right;right;left;right;split;reflexivity).
assert(RowWords:forall r,List.In r(old++fresh) ->forall b len a,YZ r b len ->YB b len a ->memory t a=memory s a).
{ intros r I b len a Seg[L U];destruct(proj1 Group r I)as((Base&W&Wide&Live) &Far).
destruct(Ycw s hp _ _ _ _ Live Base Wide b len Seg)as(_&_&End).
specialize(Far log YJ b len Own Seg);unfold YV in Far;apply Write;lia. }
assert(Parts:forall b len,Yen s hp dir parts records zones b len ->forall a,YB b len a ->memory t a=memory s a).
{ intros b len Piece a[L U];pose proof Dir as(_&_&_&_&_&Cat).
pose proof(Yu2 s hp dir parts records zones floor Cat Floor b len Piece).
destruct(Ynk s hp dir parts records zones Dir b len Piece)as(_&_&End);apply Write;lia. }
assert(Ix:YaB t top index).
{ destruct Ready as(Base&W&Wide&Live);split;[exact Base|split;[exact W|split;[exact Wide|]]].
apply(YfL s t hp top _ _ _(table_lanes index)_ Live Grow W eq_refl Dom Byte).
intros b len a Seg[L U];destruct(Yde s hp index b len(conj Base(conj W(conj Wide Live)))Seg);apply Write;lia. }
exists top,parts,records,zones,old,fresh,index;split;[exact Stop|split].
- exact(Yps s t hp top dir parts parts records zones Dir M Dom Byte Stop Grow(or_introl eq_refl)Accounts Parts).
- split.
+apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros a[L U];apply Write;lia]|exact B].
intros spec I;apply in_app_or in I as[I|[<-|[]]];[exact(YiG _ _ block_rows_checked _ I)|reflexivity].
+split.
*apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros a[L U];apply Write;lia]|exact T].
intros spec I;unfold tx_rows in I;cbn[List.In]in I;repeat destruct I as[<-|I];try contradiction;reflexivity|| (vm_compute;discriminate).
*split;[exact(YkI s t hp top reg _ Group Grow Dom Byte(fun r b len a I=>RowWords r I b len a))|split].
-- intros r I Case;assert(Pre:List.In r old \/exists i,List.In i[8;24;40;56] /\Yj s tx i=Word(Yx r)).
{ destruct Case as[Old|(i&Off&Slot)];[now left|right;exists i;split;[exact Off|]].
unfold Yj in*;rewrite<-Slot;symmetry;apply Write;destruct Off as[<-|[<-|[<-|[<-|[]]]]];rewrite w2n_add,w2n_n2w;change(dimword 64)with 18446744073709551616 in*;pose proof(w2n_lt hp);change(dimword 64)with 18446744073709551616 in*;repeat rewrite N.mod_small by lia;lia. }
destruct(Strong r I Pre)as(Base&W&Wide&Live);split;[exact Base|split;[exact W|split;[exact Wide|]]].
apply(YfL s t hp top _ _ _(table_lanes r)_ Live Grow W eq_refl Dom Byte);exact(RowWords r I).
-- split;[exact Sep|split;[now rewrite K|split;[exact Width|split;[exact Start|split;[exact Ix|split;[exact Apart|split;[exact Scratch|split;[exact Safe|split;[exact Floor|split;[lia|split;[exact Regions|]]]]]]]]]]].
exact(YeFZ s t hp top dir parts parts records zones ceiling index Dir Reads Parts Name K Ready Ix).
Qed.
End QbMj.
Module QbMk.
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
Import QbA Qb81 Qbd QbP QcK QaD QgU QbMj QQ Qb9 Qb2y Qbh QaI Qaq Qas QyD Qae Qa3 Qbq QaW Qcj Qad.
Open Scope N_scope.
Import alignment.
Theorem Yfxl {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir msg fence first floor owns hp top:mapped s ->YDm bs pl rows n bo arr tx log buf cell dir msg fence first floor owns s ->Yo s hp ->Yo t top ->aligned 3 top ->w2n hp<=w2n top<=w2n Yz ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->w2n log+YJ<=w2n arr+128 ->w2n log+YJ<=floor ->owns log YJ ->FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") ->FLOOKUP(globals t)(strlit "bal_accounts")=FLOOKUP(globals s)(strlit "bal_accounts") ->
(forall flag,FLOOKUP(globals t)(Yag flag)=FLOOKUP(globals s)(Yag flag)) ->memaddrs t=memaddrs s ->be t=be s ->Yxo s t hp log ->YDm bs pl rows n bo arr tx log buf cell dir msg fence first floor owns t.
Proof.
intros M(Rt&Cat&P&h&st&H&Nx&Rst&Upper)Ptr Stop Al Span Before After IdxLo FloorLo Own BG TG Accounts Names Dom Byte Write.
split;[exact(YVB s t bs tx msg fence first hp top owns log Rt Ptr Stop Al Span Before After Own BG TG Dom Byte Write)|].
destruct Rt as(h0&old&fresh&warm&H0&_&_&_&TxFit&FM&MF&FH&_&_&B&T&_&Gr&_).
pose proof(eq_trans(eq_sym Ptr)H0)as E0;injection E0 as<-.
pose proof(eq_trans(eq_sym Ptr)H)as E;injection E as<-.
split;[exact(Yfxk s t bs pl rows n bo arr tx log buf cell dir floor(w2n fence)hp top M Cat Ptr Stop(proj1 Span)ltac:(lia)Before After IdxLo FloorLo Accounts(Names false)Dom Byte Write)|].
assert(Ready:forall r,List.In r(old++fresh) ->Ybd s hp r).
{ intros r I;exact(proj1(proj1 Gr r(in_or_app _ _ _(or_introl I)))). }
pose proof(proj1(P hp old fresh st Ptr B T Ready Nx Rst))as IxLow.
assert(RstV:YaB t top st).
{ destruct Rst as(Base&W&Wide&Live);split;[exact Base|split;[exact W|split;[exact Wide|]]].
apply(YfL s t hp top _ _ _(table_lanes st)_ Live(proj1 Span)W eq_refl Dom Byte).
intros b len a Seg[L U];destruct(Yde s hp st b len(conj Base(conj W(conj Wide Live)))Seg);apply Write;lia. }
split;[|exists top,st;rewrite Names;exact(conj Stop(conj Nx(conj RstV Upper)))].
intros hp' old' fresh' ix H' B' T' R' G' I'.
assert(ix=st)by(apply(Ya8 t hp' top ix st(YaQ t hp' ix I')(YaQ t top st RstV));rewrite Names,Nx in G';now injection G').
subst ix.
pose proof(YkI s t hp top owns _ Gr(proj1 Span)Dom Byte)as Frame.
assert(Rv:forall r,List.In r(old++fresh) ->Ybd t top r).
{ assert(Keep:forall r b len a,List.In r((old++fresh)++warm) ->YZ r b len ->YB b len a ->memory t a=memory s a).
{ intros r b len a I Seg[L U];destruct(proj1 Gr r I)as((Base&W&Wide&Live) &Far).
destruct(Ycw s hp _ _ _ _ Live Base Wide b len Seg)as(_&_&End).
specialize(Far log YJ b len Own Seg);unfold YV in Far;apply Write;lia. }
intros r I;exact(proj1(proj1(Frame Keep)r(in_or_app _ _ _(or_introl I)))). }
assert(old'=old).
{ apply(YsJ t hp' top bs _ old' old B');[|intros r I;apply R';apply in_or_app;now left|intros r I;apply Rv;apply in_or_app;now left].
apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros a[L U];apply Write;lia]|exact B].
intros spec I;apply in_app_or in I as[I|[<-|[]]];[exact(YiG _ _ block_rows_checked _ I)|reflexivity]. }
assert(fresh'=fresh).
{ apply(YsJ t hp' top tx _ fresh' fresh T');[|intros r I;apply R';apply in_or_app;now right|intros r I;apply Rv;apply in_or_app;now right].
apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros a[L U];apply Write;lia]|exact T].
intros spec I;unfold tx_rows in I;cbn[List.In]in I;repeat destruct I as[<-|I];try contradiction;reflexivity|| (vm_compute;discriminate). }
subst old' fresh';exact(P hp old fresh st Ptr B T Ready Nx Rst).
Qed.
End QbMk.
Module QbMl.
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
Import QaA Qb81 Qbd QbP Qar QY QT Qa2 QU Qb8B Qou QbF Qcm Qo0 QQ QgH Qb8A Qa9 Qbs Qb9 QPm Qb89 Qkt Ql7 Qfh QaI QCw QN Qaq Qas QyD QaQ Qae Qa3 Qbq QaW Qcp Qcj.
Open Scope N_scope.
Local Opaque Yh evaluate.
Theorem Yfxm {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first spec tab ret:let G:=YDm bs pl rows n bo arr tx log buf cell dir msg fence first floor(Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop)in
mapped s ->G s ->List.In spec tx_rows ->~List.In(record_offset spec)[8;24;40;56] ->Yj s tx(record_offset spec)=Word tab ->
(exists h row,Yo s h/\Yx row=tab/\YaP s h row) ->Ya s(strlit "t")tab ->evaluate(Yi guestFn_htab_del,s)=(Some(panSem.Return ret),t) ->G t.
Proof.
intros G M(Tables&Cat&Prot&hs&st&Hs&Nx&Rst&Upper)Spec Mut Slot(hq&row&Hq&Erow&Trunc)Arg Run.
set(owns:=Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop)in*.
set(reg:=Ydo(Ybq bs pl rows n log bo arr(BuilderKeyBuffer buf)tx)tx).
assert(Cover:forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len)by(intros;now left).
assert(Links:ret=ValWord(n2w 1) ->forall hp r,Yo s hp ->YaR s tx spec r ->Ybd s hp r ->YCU s r).
{ intros _ hp r _((_&At) &_)Ready;rewrite Slot in At.
assert(r=row)by(apply(Ya8 s hp hq r row Ready(proj1 Trunc));congruence).
subst r;exact(proj2 Trunc). }
destruct(Yf2G s t bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first transaction_fields spec tab ret owns Cover Tables Spec Slot M Arg Run Links)as(After&Words&_).
destruct Tables as(hp&os&fs&ws&Hp&Align&Lim&BsEnd&TxEnd&Fence&Msg&Top&Bs&Ts&Bl&Tr&Warm&Gr&Unique&Bounds).
destruct Cat as(h&parts&records&zones&old&fresh&index&H&Dir&B&T&Group&Strong&Sep&Name&Width&Start&Ready&Apart&Scratch&Safe&Floor&Bound&Regions&Reads).
unfold Yo in H,Hp;rewrite Hp in H;injection H as<-.
assert(OS:os=old).
{ apply(Yvz s hp hp bs _ os old Bl B);intros q I.
- exact(proj1(proj1 Gr q(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_introl I)))))).
- exact(proj1(proj1 Group q(in_or_app _ _ _(or_introl I)))). }
assert(FS:fs=fresh).
{ apply(Yvz s hp hp tx _ fs fresh Tr T);intros q I.
- exact(proj1(proj1 Gr q(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_intror I)))))).
- exact(proj1(proj1 Group q(in_or_app _ _ _(or_intror I)))). }
subst os fs;rewrite map_app in Unique;apply NoDup_app_remove_r in Unique.
destruct(Ybn s tx _ _ spec T Spec)as(pre&r&post&Eq&Bind).
assert(R:List.In r fresh)by(rewrite Eq;apply in_or_app;right;now left).
pose proof(in_or_app old fresh r(or_intror R))as I.
pose proof(proj1(proj1 Group r I))as Live.
pose proof Bind as((_&At) &_);rewrite Slot in At;injection At as Addr.
assert(ArgR:Ya s(strlit "t")(Yx r))by(congruence).
destruct(Yf2I s t hp dir parts records zones r index bs tx(old++fresh)(w2n fence)ret M Dir Reads(Sep r I)I Name Ready Apart Live ArgR Run)as(DirT&IxT&NameT&ReadsT).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
assert(Fit:w2n tx+72<=dimword 64)by(pose proof(w2n_lt hp);lia).
assert(New:YYI t hp(Yx r)(Yau r)(table_stride r)(table_arrays_at r)).
{ destruct(classical_dec(ret=ValWord(n2w 1)))as[Ok|Miss].
- exact(proj1(Yd60 s t hp r ret Live(Links Ok hp r Hp Bind Live)(proj1 M)ArgR Run)).
- pose proof(YaXt s t ret(proj1 M)Run Miss)as E.
destruct Live as(L&W&Wide&Content);apply(YlA s t hp hp _ _ _(table_lanes r)_ Content(N.le_refl _)W eq_refl Dom Byte).
intros;now rewrite(f_equal(@memory 64 F)E:memory t=memory s). }
assert(GroupT:Yc1 t hp reg(old++fresh)).
{ assert(E:old++fresh=(old++pre)++r::post)by(rewrite Eq,<-app_assoc;reflexivity).
rewrite E in Unique,Group|-*.
exact(proj1(Yd50 s t hp reg(old++pre)r post Group Unique Dom Byte(YvN s t r hp ret Live(proj1 M)ArgR Run)New)). }
pose proof(w2n_lt hp)as Hdim.
assert(Bot:List.Forall2(YaR t bs)(block_rows++[YaF])old).
{ apply(Y33 s t bs _ old 80 Dom ltac:(lia)Yf1f);[intros;apply(Words bs 80);[apply Cover;left;left;left;auto|assumption]|exact B]. }
assert(Bft:List.Forall2(YaR t tx)tx_rows fresh).
{ apply(Y33 s t tx _ fresh 72 Dom ltac:(lia)Yf1g);[intros;apply(Words tx 72);[apply Cover;left;right;auto|assumption]|exact T]. }
assert(hs=hp)by(unfold Yo in Hs;rewrite Hp in Hs;now injection Hs);subst hs.
pose proof(Prot hp old fresh st Hp B T(fun q J=>proj1(proj1 Group q J))Nx Rst)as(_&Protect&_).
assert(RstV:YaB t hp st).
{ destruct Rst as(L&W&Wide&Content).
split;[exact L|split;[exact W|split;[exact Wide|]]].
apply(YfL s t hp hp _ _ _(table_lanes st)_ Content(N.le_refl _)W eq_refl Dom Byte).
intros b len x Seg Within;apply(YvN s t r hp ret Live(proj1 M)ArgR Run).
intros(c&k&Hit&Cont).
pose proof(Protect c k b len(or_intror(or_intror(ex_intro _ r(conj I Hit))))Seg).
unfold YV,YB in*;lia. }
assert(Nt:FLOOKUP(globals t)(Yag true)=Some(ValWord(Yx st))).
{ rewrite(YbI(Yag true)_(Ybx _ 10)(Yi guestFn_htab_del)ltac:(vm_compute;reflexivity)s t _(proj1 M)Run);exact Nx. }
assert(Storage:Yj2 t bs tx buf arr).
{ intros hp' old' fresh' ix H' B' T' R' G' I'.
assert(ix=st)by(apply(Ya8 t hp' hp ix st(YaQ t hp' ix I')(YaQ t hp st RstV));rewrite Nt in G';now injection G').
subst ix.
assert(Rv:forall r,List.In r(old++fresh) ->Ybd t hp r)by(intros qq II;exact(proj1(proj1 GroupT qq II))).
assert(Eo:old'=old).
{ refine(eq_sym(YsJ t hp hp' bs _ old old' Bot B' _ _));[intros qq II;apply Rv;apply in_or_app;now left|intros qq II;apply R';apply in_or_app;now left]. }
assert(Ef:fresh'=fresh).
{ refine(eq_sym(YsJ t hp hp' tx _ fresh fresh' Bft T' _ _));[intros qq II;apply Rv;apply in_or_app;now right|intros qq II;apply R';apply in_or_app;now right]. }
subst old' fresh'.
exact(Prot hp old fresh st Hp B T(fun r I=>proj1(proj1 Group r I))Nx Rst). }
split;[exact After|split;[|split;[exact Storage|exists hp,st;exact(conj(proj1 DirT)(conj Nt(conj RstV Upper)))]]].
exists hp,parts,records,zones,old,fresh,index.
refine(conj(proj1 DirT)(conj DirT(conj Bot(conj Bft(conj GroupT(conj _ _)))))).
+exact(Yf2H s t hp tx old fresh reg r spec ret Group Unique T R Spec Bind Mut Strong(or_intror(conj eq_refl eq_refl))Fit(proj1 M)ArgR Run).
+exact(conj Sep(conj NameT(conj Width(conj Start(conj IxT(conj Apart(conj Scratch(conj Safe(conj Floor(conj Bound(conj Regions ReadsT))))))))))).
Qed.
End QbMl.
Module QbMm.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaA QbMk Qb81 Qar QY QbF QLX Qsq QZ QaD QgU QkZ QQ Qbs QiN QajH QN Qaq Qas Qae QeQ Qcp Qad.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Lemma Yfxn {F}(s en:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop hp top nj rn tab:let owns:=Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let G:=YDm bs pl rows n bo arr tx log buf cell dir msg fence first floor owns in
mapped s ->G s ->Yo s hp ->aligned 3 top ->w2n hp<=w2n top<=w2n Yz ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->w2n log+YJ<=w2n arr+128 ->w2n log+YJ<=floor ->Yt2 s tx log ->FLOOKUP(globals s)journal_key=Some(ValWord rn) ->Yj s tx 64=Word tab ->globals en=(globals s|+(strlit "heap_ptr",ValWord top))|+(strlit "journal_n",ValWord nj) ->memaddrs en=memaddrs s ->be en=be s ->YQ4 s en hp top log ->G en/\Yo en top/\Yj en tx 64=Word tab/\exists r,Yx r=tab/\YaP en top r.
Proof.
intros owns G M P H Al Span Before After IdxLo FloorLo O N Slot Ge De Be Jf.
pose proof(proj1 P)as(h&_&_&_&Ptr&_&_&_&TxEnd&FM&MF&FH&_).
pose proof(Yc3 s hp h H Ptr)as Eq;subst h.
assert(Own:owns log YJ)by(left;left;left;unfold Ybq;right;right;right;left;right;split;reflexivity).
assert(Hen:Yo en top).
{ unfold Yo;rewrite Ge,!FLOOKUP_UPDATE;destruct(decide _)as[E|_];[discriminate E|];destruct(decide _)as[_|Ne];[reflexivity|exfalso;exact(Ne eq_refl)]. }
assert(Keys:forall k,k<>strlit "heap_ptr" ->k<>strlit "journal_n" ->FLOOKUP(globals en)k=FLOOKUP(globals s)k).
{ intros k A B;rewrite Ge,!FLOOKUP_UPDATE;repeat destruct(decide _);congruence. }
split.
- refine(Yfxl s en bs pl rows n bo arr tx log buf cell dir msg fence first floor owns hp top
M P H Hen Al Span Before After IdxLo FloorLo Own _ _ _ _ De Be(fun a Bound=>Jf a(or_introl Bound))).
+apply Keys;discriminate.
+apply Keys;discriminate.
+apply Keys;discriminate.
+intros[];apply Keys;discriminate.
- split;[exact Hen|split].
+unfold Yj;rewrite Jf;[exact Slot|left;rewrite Yq by(pose proof(w2n_lt hp);lia);lia|rewrite Yq by(pose proof(w2n_lt hp);lia);lia].
+destruct(O hp rn H N 64 ltac:(cbn;tauto))as(r&Sr&Tr&Far&_).
rewrite Slot in Sr;injection Sr as A;exists r;split;[symmetry;exact A|].
apply(YXg en hp top r);[|exact(proj1 Span)].
apply(Yeq s en hp r Tr De Be).
intros b len a Seg C.
pose proof(YiS s hp r b len Tr Seg).
pose proof(Far log YJ b len(conj eq_refl eq_refl)Seg).
apply Jf;unfold YB,YV in*;lia.
Qed.
End QbMm.
Module QbMn.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import QaA Qb81 Qb8T QXe Qar QY QT QU QbF QZ Qcm QQ Qbs Qb9 QaxY QaR Qaq Qas Qaz QaQ Qae Qcp.
Open Scope N_scope.
Import alignment.
Local Abbreviation setter:= (Yi guestFn_htab_set).
Lemma Yfxo {F}(s:state 64 F)bs tx msg fence first owns tab hp r:Y7 s bs tx msg fence first owns ->owns(YE bs)64 ->Yj s tx 64=Word tab ->Yo s hp ->Yx r=tab ->YaP s hp r ->undo_key s tab(YE bs).
Proof.
intros(h&old&fresh&warm&Ptr&_&_&_&_&_&_&_&_&_&_&Tx&_&Gr&_&Bounds)Buf Slot H E Tr.
unfold Yo in Ptr,H;rewrite H in Ptr;injection Ptr as<-.
destruct(YDQ _ _ _ 7%nat(Build_record_table 64 52 56 8)Tx eq_refl)as(q&AtQ& (_&Val) &Width&_).
change(Yj s tx 64=Word(Yx q))in Val;rewrite Slot in Val;injection Val as A.
assert(Iq:List.In q((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;right;eapply List.nth_error_In;exact AtQ).
assert(Eq:r=q)by(eapply(Ya8 s hp hp);[exact(proj1 Tr)|exact(proj1(proj1 Gr q Iq))|congruence]).
subst q;change(Yau r=52)in Width.
exists hp,r;refine(conj H(conj E(conj Tr _))).
pose proof(proj2(proj2(Bounds _ _ Buf)))as End.
set(k:=YE bs)in*.
assert(Al:aligned 3 k)by(unfold k;apply aligned_align).
assert(Adr:w2n(k+n2w 64)%w=w2n k+64)by(rewrite Yq by(pose proof(w2n_lt hp);lia);reflexivity).
exists(k+n2w 64)%w;split;[exact Al|split].
- apply aligned_iff in Al;apply aligned_iff;change(w2n k mod 8=0)in Al.
change(w2n(k+n2w 64)%w mod 8=0);rewrite Adr,N.add_mod by discriminate;rewrite Al;reflexivity.
- split;[lia|split;[lia|]].
intros b len Seg;rewrite Adr;exact(proj2(proj1 Gr r Iq)k 64 b len Buf Seg).
Qed.
Theorem Yfxp {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell directory floor msg fence first packet stop dst value ret hp r(owns:word 64->N->Prop):let regular:=Ydo(Ybq bs pl rows n log bo arr(BuilderKeyBuffer buf)tx)tx in
let base:=Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in(forall b len,base b len ->owns b len) ->mapped s ->YDm bs pl rows n bo arr tx log buf cell directory msg fence first floor owns s ->Yo s hp ->Yx r=dst ->YaP s hp r ->Yj s tx 64=Word dst ->Ya s(strlit "t")dst ->Ya s(strlit "key")(YE bs) ->Ya s(strlit "value")value ->evaluate(setter,s)=(Some(panSem.Return ret),t) ->YDm bs pl rows n bo arr tx log buf cell directory msg fence first floor owns t/\
forall b len a,owns b len ->YB b len a ->memory t a=memory s a.
Proof.
intros regular base Cover M Pair Hp Addr Tr Slot T K V Run.
assert(Buf:owns(YE bs)64).
{ apply Cover;left;left;left;unfold Ybq;right;right;right;left;left;left;split;reflexivity. }
exact(Yf3D s t bs pl rows n bo arr tx log buf cell directory floor msg fence first packet stop(Build_record_table 64 52 56 8)dst(YE bs)value ret owns Cover M Pair
ltac:(cbn;auto 10)ltac:(cbn;intuition discriminate)
(Yfxo s bs tx msg fence first owns dst hp r(proj1 Pair)Buf Slot Hp Addr Tr)Slot T K V Run).
Qed.
End QbMn.
Module QbMo.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaA QbMk Qb81 QbMl QbMm QbMn Qar QY QT QU QbF Qr8 QaD QQ Qab Qbs QJ QbL4 Qi5 QN QG Qaz QaQ Qae.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Theorem Yfxq {F}(start s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop
rowfloor kbuf address lo L tab ret:let owns:=Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let G:=YDm bs pl rows n bo arr tx log buf cell dir msg fence first floor owns in
mapped start ->G s ->Ybw s bs pl rows n bo arr tx rowfloor log kbuf address(BuilderKeyBuffer buf)msg fence first lo L ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->w2n log+YJ<=w2n arr+128 ->w2n log+YJ<=floor ->Yj s tx 64=Word tab ->Ya s(strlit "t")tab ->Ya s(strlit "key")(YE bs) ->
((exists value,Ya s(strlit "value")value/\reached QG.entry_call start(Yi guestFn_jset)s/\
evaluate(Yi guestFn_jset,s)=(Some(panSem.Return ret),t)) \/
(reached QG.entry_call start(Yi guestFn_jdel)s/\
evaluate(Yi guestFn_jdel,s)=(Some(panSem.Return ret),t))) ->G t.
Proof.
intros owns G Ms Pair(prior& (rn&N&_&D&_&R&O&_) &_)Before After IdxLo FloorLo Slot T K Cases.
pose proof R as(hp&old&fresh&warm&H&Al&Lim&_).
pose proof D as(_&_&_&_&_&_& (_&_&_&_&_&_&J&Cap&_) &_).
assert(Fit:w2n log+YJ<=dimword 64)by(pose proof(w2n_lt tx);lia).
destruct Cases as[(value&V&At&Run)|(At&Run)].
- pose proof(path_mapped _ _ _ _ Ms At)as M.
destruct(YDE QG.entry_call start s t hp log tab(YE bs)value ret M H Lim Fit J Cap T K V At Run)as(en&fin&rv&next&nj&AtE&Ev&Ft&_&Te&Ke&Ve&Aln&Span&_&Ge&De&Be&Jf).
destruct(Yfxn s en bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop hp next _ rn tab
M Pair H Aln Span Before After IdxLo FloorLo O N Slot Ge De Be Jf)as(Pen&Hen&Se&r&A&Tr).
destruct(Yfxp en fin bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop tab value rv next r owns(fun _ _ W=>W)(path_mapped _ _ _ _ Ms AtE)Pen Hen A Tr Se Te Ke Ve Ev)as(Pfin&_).
exact(Yf1m fin t bs pl rows n bo arr tx log buf cell dir msg fence first floor owns Ft Pfin).
- pose proof(path_mapped _ _ _ _ Ms At)as M.
destruct(Yfse QG.entry_call start s t hp log tab(YE bs)rn ret M H Lim Fit J Cap T K N At Run)as[Same|(en&fin&rv&next&AtE&Ev&Ft&Te&Ke&Aln&Span&Ge&De&Be&Jf)].
+injection Same as Mem Glob.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
assert(Own:owns log YJ)by(left;left;left;unfold Ybq;right;right;right;left;right;split;reflexivity).
refine(Yfxl s t bs pl rows n bo arr tx log buf cell dir msg fence first floor owns hp hp
M Pair H _ Al(conj(N.le_refl _)Lim)Before After IdxLo FloorLo Own _ _ _ _ Dom Byte _).
*unfold Yo;rewrite Glob;exact H.
*now rewrite Glob.
*now rewrite Glob.
*now rewrite Glob.
*intros;now rewrite Glob.
*intros a _ _;now rewrite Mem.
+destruct(Yfxn s en bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop hp next _ rn tab
M Pair H Aln Span Before After IdxLo FloorLo O N Slot Ge De Be Jf)as(Pen&Hen&Se&r&A&Tr).
apply(Yf1m fin t bs pl rows n bo arr tx log buf cell dir msg fence first floor owns Ft).
exact(Yfxm en fin bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first(Build_record_table 64 52 56 8)tab rv(path_mapped _ _ _ _ Ms AtE)Pen ltac:(cbn;auto 10)ltac:(cbn;intuition discriminate)Se(ex_intro _ next(ex_intro _ r(conj Hen(conj A Tr))))Te Ev).
Qed.
End QbMo.
Module QbMp.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaA QT QU QbF Qcq Qcm QaD Qd6 QQ Qab Qbs QJ Qi5 Qoy Qbh QaI QN Qaq Qas Qae.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Theorem Yfxr {F} root(start s t:state 64 F)(r:table_instance)key value ret bs pl rows n bo arr tx log builder msg fence first hp old fresh warm L:let owns:=YS bs pl rows n bo arr tx log builder fence first in
Ygq s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ->Yc1 s hp owns(L++(old++fresh)++warm) ->List.In r(L++(old++fresh)++warm) ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->mapped start ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbH)) ->Ya s(strlit "t")(Yx r) ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->reached root start(Yi guestFn_jset)s ->evaluate(Yi guestFn_jset,s)=(Some(panSem.Return ret),t) ->forall b len x,owns b len ->YB b len x ->
~(w2n log<=w2n x<w2n log+YJ) ->memory t x=memory s x.
Proof.
intros owns Lay Gr Ir Before After Ms J Cap T K V At Run b len x Reg Cell Away.
pose proof(path_mapped _ _ _ _ Ms At)as M.
pose proof Lay as(H&Al&Lim&BsTx&TxF&FM&MF&FH&_&_&_&_&_&_&_&Bnd).
assert(Fit:w2n log+YJ<=dimword 64)by(pose proof(w2n_lt hp);lia).
destruct(YDE root start s t hp log(Yx r)key value ret M H Lim Fit J Cap T K V At Run)as(en&fin&rv&next&nj&AtE&Ev&Ft&_&Te&Ke&Ve&Aln&Span&_&Ge&De&Be&Jf).
set(G:=L++(old++fresh)++warm)in*.
assert(Ol:owns log YJ)by(unfold owns,YS,Yah,Ydo,Ybq,journal_output_regions;left;left;right;right;right;left;right;split;reflexivity).
assert(Rq:forall q,List.In q G ->forall c k,YZ q c k ->88<=w2n c/\24<=k/\w2n c+k<=w2n hp).
{ intros q I c k Sg;destruct(proj1(proj1 Gr q I))as(Bq&Wq&Wide&Rep);exact(Ycw s hp _ _ _ _ Rep Bq Wide c k Sg). }
assert(SegKeep:forall q c k y,List.In q G ->YZ q c k ->YB c k y ->memory en y=memory s y).
{ intros q c k y I Sg Cy;destruct(Rq q I c k Sg)as(L1&L2&L3).
pose proof(proj2(proj1 Gr q I)log YJ c k Ol Sg)as Sp.
apply Jf;unfold YB,YV in*;lia. }
assert(Gen:Yc1 en next owns G).
{ apply(YkI s en hp next owns G Gr(proj1 Span)De Be).
intros q c k y I Sg Cy;exact(SegKeep q c k y I Sg Cy). }
assert(Hen:Yo en next).
{ unfold Yo;rewrite Ge,!FLOOKUP_UPDATE;destruct(decide _)as[E|_];[discriminate E|];destruct(decide _)as[_|Ne];[reflexivity|exfalso;exact(Ne eq_refl)]. }
pose proof(Bnd b len Reg)as Bds.
pose proof(proj1(Yfk _ _)(proj2(proj1 Gr r Ir))b len Reg)as Out.
assert(Mfin:memory fin x=memory en x).
{ destruct Bds as(L1&L2&L3).
exact(Ykr en fin next r key value rv(proj1(proj1 Gen r Ir))Hen(proj2 Span)(path_mapped _ _ _ _ Ms AtE)Te Ke Ve Ev b len x L1 L2 ltac:(lia)Out Cell). }
assert(Men:memory en x=memory s x).
{ apply Jf;unfold YB in Cell;lia. }
rewrite(f_equal(@memory 64 F)Ft:memory t=memory fin),Mfin;exact Men.
Qed.
End QbMp.
Module QbMq.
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
Import QY Qak QU QN QT QJ QtH QA1 Qawg Qt6 Qas.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Import alignment.
Import QQ Qawk Q0a Qcp QmF QnH Qme QcQ Qad QZ QaP QawU Qab Qae QiN Qac Qp2 QbA Qa9 Qbh Qawq QIX QzO Qag Qxm Ql7 QnQ QZW Ql5 QeH Qa7 QI9 QeQ Qax2 QIf QGS QaD QkZ Qax3.
Import QKm Qax4 Qawh QJa Qa0 ProtectedGlobal Qi6.
Import QKw Qds Qaf QaB QJ7 QI4 Qax5 Qaq Qaa.
Import QKU QEX QIm.
Import QaQ QaH.
Import QHZ Qbf.
Import QaxR.
Import QaxS QaxT.
Import Qax6 Qax8 QaxU QaxV Qax7.
Import QCX QDL Qax9 QaR QaW Qa3 QazT QaxQ QaxL QazU.
Import Parameters.
Import QazV QJS QFw QDo Qxm QzO QazW QaI Qbm QfS Qag QazX Qaaj QazY Qawu Qazd Qazf Qazg Qazh Qazj Qax1 Qazl QvJ QeH Qvd Qazv Qazw QEg Qawr Qaws QaS Qaww QUe QK9 Qax0 Qcn QG QgU QIX Qb07 Qi5 QI4 Qb08 Qb0B Qb0D Qb0E QTX QyJ QbL4 Qkt Qah Qb0F QbL9 QaxZ QaxB QaxA QbB.
Import list.
Import QbLA QxL QBg QQy Qb9 QaR QaI QMj Qayd QCX QQe Qcp Qax0 Qb0B Qawg Qt6 QDL QaA Qaq Qd6.
 
Lemma Yfxs {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp buf outer members L:YmL s tx hp log buf outer members ->Yao s bs pl rows n bo arr tx log builder msg fence first ->Yum s bs pl rows n bo arr tx log builder msg fence first L ->
(forall r,List.In r members ->exists q,List.In q L/\Yx q=Yx r) ->exists owns,Y7 s bs tx msg fence first owns/\owns tx 72/\
(YS bs pl rows n bo arr tx log builder fence first log YJ ->owns log YJ) /\
forall r,List.In r members ->forall b len,YZ r b len ->owns b len.
Proof.
intros D(h&old&fresh&warm&Layout)Ext Cover.
pose proof D as(_&_&_&_&Hp&_&_&_& (_&_&Members&_) &_).
pose proof Layout as(H&Al&Max&BsEnd&TxEnd&Before&Bound&FirstEnd&Bs&Ts&Bl&Tr&W&Group&Nodup&Bounds).
destruct(Ext h old fresh warm Layout)as(G&Ne).
set(owns:=fun b len=>YS bs pl rows n bo arr tx log builder fence first b len \/exists r,List.In r members/\YZ r b len).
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
unfold Yo in H,Hp;rewrite Hp in H;injection H as<-.
exact(YB0 s hp r b len(proj1(Members r Ir))Seg).
- split;[left;left;right;auto|split;[now left|]].
intros r I b len B;right;exists r;auto.
Qed.
 
Import Qb4z.
Lemma Yfxt {F}(s t:state 64 F)bs pl rows n bo arr tx floor log buf address builder msg fence first rn prior L h old fresh warm(alternative:Prop):Yeuw s bs pl rows n bo arr tx floor log buf address builder msg fence first rn prior L h old fresh warm ->YS bs pl rows n bo arr tx log builder fence first log YJ ->
(forall hp outer members owns,Y7 s bs tx msg fence first owns ->owns tx 72 ->owns log YJ ->
(forall r,List.In r members ->forall b len,YZ r b len ->owns b len) ->YmL s tx hp log buf outer members ->YedM s tx hp log outer members rn ->
(exists top c,w2n hp<=w2n top/\(c=rn \/w2n c=w2n rn+1) /\
YmL t tx top log buf outer members/\ YedM t tx top log outer members c) \/alternative) ->
(exists c,(c=rn \/w2n c=w2n rn+1) /\FLOOKUP(globals t)journal_key=Some(ValWord c) /\w2n c<=YbH/\
YOI t tx floor log buf address prior(w2n c) /\
YsE t log(w2n c)(Ywg t tx address prior)) \/alternative.
Proof.
intros(N&Cap&Dir&Targets&Layout&Hist&Ext&RegL)Log Update.
destruct(YeZf s tx floor log buf address prior(w2n rn)Dir)as(hp&outer&members&Reg&Grow&Id&Ds&Ptr&Keys&Inner&Width).
assert(Tables:Yao s bs pl rows n bo arr tx log builder msg fence first)by(exists h,old,fresh,warm;exact Layout).
destruct(Yfxs s bs pl rows n bo arr tx log builder msg fence first hp buf outer members L Ds Tables Ext)as(owns&Group&RegionTx&RegionLog&Coverage).
{ intros r I;apply RegL;apply(proj1(Reg _));exists r;auto. }
assert(History:YedM s tx hp log outer members rn).
{ refine(conj N(conj Cap(conj _(conj Ptr(conj Keys Inner))))).
intros i I;destruct(Targets i I)as(tab&key&prev&W0&W8&W24&K).
exists tab,key,prev;refine(conj W0(conj W8(conj W24 _))).
unfold Ywg in*;rewrite Id;destruct K as[Off|[A|R]];
[now left|right;now left|right;right;exact(proj2(Reg _)R)]. }
destruct(Update hp outer members owns Group RegionTx(RegionLog Log)Coverage Ds History)as[(top&c&After&C&Dt&Past)|Other];[left|now right].
destruct Past as(Nt&Ct&T&P&K&I).
exists c;split;[exact C|split;[exact Nt|split;[exact Ct|split]]].
- exists top,outer,members;refine(conj Reg(conj _(conj Id(conj Dt(conj P(conj K I))))));lia.
- intros i Below;destruct(T i Below)as(tab&key&prev&W0&W8&W24&Kn).
exists tab,key,prev;refine(conj W0(conj W8(conj W24 _))).
unfold Ywg in*;rewrite<-Id;destruct Kn as[Off|[A|R]];
[now left|right;now left|right;right;exact(proj1(Reg _)R)].
Qed.
Import QLX.
End QbMq.
Module QbMr.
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
Import QN QT QU QY Qax Qcl QaT Qdm QJ Qaf Qac QbN Qdu QgP Qao QgO QaP Qjf QbQ QcC Qgh Q6b.
Open Scope N_scope.
Local Opaque evaluate.
 
Definition Yfxu(p:prog 64):bool:=match p with|Dec k _ _(Dec s _ _(DecCall l _ f _(Seq _ _)))=>bool_decide(k=strlit "klen" /\s=strlit "stride" /\l=strlit "leaf" /\f=strlit "htab_find_leaf")
|_=>false end.
Definition Yfxv f:=bool_decide(f=strlit "htab_del").
Definition Yfxw(p:prog 64):bool:=match p with|Call(Some(None,None))f[Var Local a;Var Local b]=>bool_decide(f=strlit "htab_del" /\a=strlit "t" /\b=strlit "slot")
|_=>false end.
Definition Yfxx p:=Qdm.invokes_name(strlit "htab_del")p&&negb(Yfxw p).
Definition incorporation_functions:=Eval vm_compute in call_closure 5000[](Qdu.callees Ybm).
Definition Yfxy f:=existsb(fun g=>bool_decide(g=f))incorporation_functions.
Example incorporation_delete_checked:forallb(YqQ Yfxu Yfxv)(functions guestAst)=true/\
forallb(YaG(YhY Yfxu(fun _=>false))(fun _=>true))(functions guestAst)=true/\
forallb(YaG Yfxx Yfxy)(functions guestAst)=true/\
excludes_site Yfxx Yfxy Ybm=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Opaque Yh.
 
End QbMr.
Module QbMs.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QJ Qaf QT QN Qax Qcl QQX QjO QaF SiteTracker Qao QbU Qiw QbMr QzE Q4z.
Definition journal_body(del:bool):=Yi(if del then guestFn_jdel else guestFn_jset).
Definition update_body(del:bool):=Yi(if del then guestFn_htab_del else guestFn_htab_set).
Definition Yfxz(del:bool):=if del then strlit "htab_del" else strlit "htab_set".
Definition Yfy0(del:bool):=if del then Yfxu else YFT.
Definition journal_helpers:=Eval vm_compute in grow_preparation 16(source_callees(journal_body true)++source_callees(journal_body false)).
Definition Yfy1:=Ydx journal_helpers.
Local Lemma Yfy2 del writer:let mark:=YZH(Yfxz writer)in
forallb(YaG mark Yfy1)(functions guestAst)=true/\
forallb(YaG(fun _=>false)Yfy1)(functions guestAst)=true/\
excludes_site(fun _=>false)Yfy1(journal_body del)=true.
Proof. destruct del,writer;vm_compute;repeat split;reflexivity. Qed.
Theorem Yfy3 {F} del writer(s en:state 64 F):code s=Yh ->reached(journal_body del)s(update_body writer)en ->del=writer/\ exists site caller args ls rt,lreach(journal_body del)s site caller/\YN site(Yfxz writer)args/\
QJ.entry_call caller(Yfxz writer)args(update_body writer)ls rt/\en=set_locals ls(dec_clock caller).
Proof.
intros C At.
assert(Origins:forallb(YqQ(Yfy0 writer)(fun f=>bool_decide(f=Yfxz writer)))(functions guestAst)=true/\
forallb(YaG(YhY(Yfy0 writer)(fun _=>false))(fun _=>true))(functions guestAst)=true).
{ destruct writer;[exact(conj(proj1 incorporation_delete_checked)(proj1(proj2 incorporation_delete_checked)))|exact setter_incoming_checked]. }
destruct(Yf2(Yfy0 writer)(fun _=>false)(fun f=>bool_decide(f=Yfxz writer))
(proj1 Origins)(proj2 Origins)(journal_body del)s en(update_body writer)C
ltac:(destruct writer,del;reflexivity)ltac:(destruct writer,del;reflexivity)At ltac:(destruct writer;reflexivity))as(site&caller&Path&_& [No|(f&args&ls&rt&Name&Call&Enter&Eq)]);[discriminate No|].
apply bool_decide_spec in Name;subst f.
destruct(Yfy2 del writer)as(Marks&Calls&Root).
assert(M:YZH(Yfxz writer)site=true).
{ destruct site;cbn[YN]in Call;try contradiction;destruct Call as[->_];apply bool_decide_spec;reflexivity. }
pose proof(YM3 _ _ _ _ _ _ Marks Calls Root C Path M)as L.
split;[|exists site,caller,args,ls,rt;auto].
destruct del,writer;try reflexivity;exfalso;refine(YmK _ _ _ _ _ _ _ L Call);vm_compute;reflexivity.
Qed.
End QbMs.
Module QbMt.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QbMs QzE QIS QLX QJ Qaf QT QN Qcp QeQ Qa3 Qaq QQe Qas QaI QaxZ QaW QaxY QapK Qax9 QgH Qb9 QkZ QgU QaP Qa9 QaH QvR Qiw QQw Qbf Qd6 Qak QZ Qad QaxH QaxL QA1 QtH SiteTracker Qae QaD Qao QQ QY QU QIX QeH Q4z.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Theorem Yfy4 {F} del(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp rn off tab:mapped s ->Yao s bs pl rows n bo arr tx log builder msg fence first ->Yt2 s tx log ->Yo s hp ->FLOOKUP(globals s)journal_key=Some(ValWord rn) ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbH)) ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->List.In off[16;48;64] ->Yan s tx off tab ->Ya s(strlit "t")tab ->w2n log+YJ<=w2n tab ->YAz(QbMs.journal_body del)s log.
Proof.
intros M R Hist H N J Cap Before After Ix Slot T Floor.
destruct(Hist hp rn H N off Ix)as(r&Cell&Tr&Apart&_).
rewrite(proj2 Slot)in Cell;injection Cell as Adr.
assert(Layout:forall writer en,reached(QbMs.journal_body del)s(update_body writer)en ->if writer then YeML en log else YeMK en log).
{ intros writer en At.
destruct(Yfy3 del writer s en(proj1 M)At)as(<- &site&y&args&ls&rt&L&Call&Enter& ->).
assert(Prefix:Yao y bs pl rows n bo arr tx log builder msg fence first/\
Ya y(strlit "t")tab/\Yxo s y hp log/\mapped y).
{ destruct del;[eapply YeXR|eapply YeXQ];eassumption. }
destruct Prefix as(Ry&Ty&Frame&My).
destruct(targ(QbMs.journal_body del)s site y(Yfxz del)args
ltac:(destruct del;[exact(proj2 journal_targs)|exact(proj1 journal_targs)])L Call)as(rest& ->).
pose proof(YeVw y(Yfxz del)(strlit "t")rest _ ls rt ltac:(destruct del;cbn;tauto)(proj1 My)Enter)as Tc.
assert(Te:Ya(set_locals ls(dec_clock y))(strlit "t")(Yx r)).
{ unfold Ya in*;rewrite Tc,<-Adr;exact Ty. }
destruct Ry as(top&old&fresh&warm&Lay).
pose proof Lay as(Hp&_&Max&_&BoundTx&BoundFence&BoundMsg&BoundFirst&_&_&_&TxRows&_&Gr&_).
destruct(YeMr off Ix)as(i&spec&AtSpec&Off&_).
destruct(YDQ _ _ _ i spec TxRows AtSpec)as(q&AtQ&SlotQ&_).
assert(Same:Yj y tx off=Yj s tx off).
{ rewrite<-Off;exact(YeXT s y bs pl rows n bo arr tx log builder msg fence first hp transaction_fields spec R H Before After(List.nth_error_In _ _ AtSpec)Frame). }
destruct SlotQ as(_&CQ);rewrite Off,Same,(proj2 Slot)in CQ;injection CQ as AQ.
assert(TrY:YaP y hp r).
{ eapply(Yeq s y hp r Tr(YbD _ _ _ _(Yac _ _ _ _ L))
(QQw.reached_byte_order _ _ _ _(Yac _ _ _ _ L))).
intros b len a Seg W;pose proof(YB0 s hp r b len Tr Seg)as(_&_&End).
pose proof(Apart log YJ b len(conj eq_refl eq_refl)Seg)as Gap.
unfold YV in Gap;unfold YB in W;apply Frame;lia. }
assert(Member:List.In q((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;right;eapply List.nth_error_In;exact AtQ).
pose proof(proj1(proj1 Gr q Member))as Ready.
assert(Eq:r=q)by(apply(Ya8 y hp top r q(proj1 TrY)Ready);congruence).
subst q.
assert(TrE:YaP(set_locals ls(dec_clock y))top r)by(exact(YhF y(set_locals ls(dec_clock y))top r eq_refl eq_refl eq_refl(conj Ready(proj2 TrY)))).
destruct del.
- exists top,r;split;[exact TrE|split;[exact Te|congruence]].
- destruct Enter as(vs&_&Lookup&_);rewrite(proj1 My)in Lookup.
destruct(Y0y vs ls rt Lookup)as(_&key&value&_&_&K&V).
exists top,r,key,value;split;[exact TrE|split;[exact Hp|split;[exact Max|split;[exact Te|]]]].
split;[exact K|split;[exact V|split;[congruence|lia]]]. }
split;[exact(Layout false)|exact(Layout true)].
Qed.
End QbMt.
Module QbMu.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QbMq QbMt QbMs Qb4z QxL QLX QBg QaI QaA QaR Qd6 Qxm QbLA QJ QQ QG QN QT QaxZ Qb0F QbL9 QkZ QDL Qae QaH Qt6 QKm QaD Qac QU QY Qas Qab QEX QCX QaxL Qa3.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Theorem Yfy5 {F} (del:bool) (start s t:state 64 F)bs pl rows n bo arr tx floor log buf address builder msg fence first ret rn prior L h old fresh warm off tab:let body:=if del then Yi guestFn_jdel else Yi guestFn_jset in
mapped start ->reached QG.entry_call start body s ->Yeuw s bs pl rows n bo arr tx floor log buf address builder msg fence first rn prior L h old fresh warm ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->List.In off[16;48;64] ->Yan s tx off tab ->Ya s(strlit "t")tab ->w2n log+YJ<=w2n tab ->evaluate(body,s)=(Some(panSem.Return ret),t) ->exists c,(c=rn \/w2n c=w2n rn+1) /\FLOOKUP(globals t)journal_key=Some(ValWord c) /\w2n c<=YbH/\
YOI t tx floor log buf address prior(w2n c) /\
YsE t log(w2n c)(Ywg t tx address prior).
Proof.
intros body M At Live Before End Ix Slot T Floor Run.
assert(Region:YS bs pl rows n bo arr tx log builder fence first log YJ)by(left;left;right;right;right;left;right;auto).
match goal with|- ?Goal=>enough(Choice:Goal \/False)by tauto end.
refine(Yfxt s t bs pl rows n bo arr tx floor log buf address builder msg fence first rn prior L h old fresh warm False Live Region _).
intros hp outer members owns Group Tx Log Coverage D History.
pose proof(YeMs s bs tx hp log buf outer members msg fence first owns off tab Group Tx Log Coverage D T Ix Slot)as Target.
assert(Good:Ywg s tx(Yx outer)members tab hp)by(left;exists off;auto).
pose proof D as(_&_&_&_&Hp&_&J&Cap&_).
pose proof Live as(N&_&_&_&Layout&OH&_).
assert(Tables:Yao s bs pl rows n bo arr tx log builder msg fence first)by(exists h,old,fresh,warm;exact Layout).
pose proof(path_mapped _ _ _ _ M At)as Ms.
pose proof(Yfy4 del s bs pl rows n bo arr tx log builder msg fence first hp rn off tab
Ms Tables OH Hp N J Cap Before End Ix Slot T Floor)as Updates.
destruct(Yfsk del start s(proj1 M)At)as(tab0&key&_&K&V).
pose proof Group as(top&_&_&_&H&_&_&_&_&_&_&_&_&_&_&_&_&_&_&Bounds).
unfold Yo in H,Hp;rewrite Hp in H;injection H as<-.
destruct(Bounds tx 72 Tx)as(Low&_&Bound);destruct(Bounds log YJ Log)as(LogLow&_).
left;destruct del.
- exact(Yfsj s t tx hp log buf outer members rn tab key ret Ms Bound Low LogLow End D History T K Good Target Updates Run).
- destruct(V eq_refl)as(value&Value).
destruct(YedU s t tx hp log buf outer members rn tab key value ret Ms Bound Low LogLow End D History T K Value Good Target Updates Run)as(stop&c&Grow&Inc&Dir&Last).
exists stop,c;exact(conj Grow(conj(or_intror Inc)(conj Dir Last))).
Qed.
End QbMu.
Module QbMv.
Import QbMp QaA Qaq.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QY QJ QQ Qae Qad Qab QG QaI Qaq QaH QaD Qa3 QeQ Qcp QiN Qb9 Qme QLX QGl QNb QOK QPs QQW QajH Qb0G QxL QazR QbMu Qb4z QaxZ Qb0L Qaxd QgH QaQ Qsq FirstDirectRows QkZ Qak QIS Qas.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Import Qbh QQf Qcq Qbs QaA QbF Qcm Ql5 Qo0 Qkt QIX QajH QgU QaxY Qag Qb0K Qi6 Qah QCX QkZ Qcp QZ Qr8 Qb4G.
Theorem Yfy6 {F}(start s t:state 64 F)off tab key ret bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L:let P:=fun x:state 64 F=>Ybw x bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L in
mapped start ->88<=w2n tx ->88<=w2n log ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->reached QG.entry_call start(Yi guestFn_jdel)s ->evaluate(Yi guestFn_jdel,s)=(Some(panSem.Return ret),t) ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->List.In off[16;48;64] ->Yan s tx off tab ->P s ->w2n log+YJ<=w2n tab ->P t/\(forall b len a,YS bs pl rows n bo arr tx log builder fence first b len ->YB b len a ->~(w2n log<=w2n a<w2n log+YJ) ->memory t a=memory s a).
Proof.
intros P Ms Tx Low Before After At Run T K Ioff Slot Live Floor.
pose proof(path_mapped _ _ _ _ Ms At)as M.
destruct Live as(prior& (rn&N&Cap&D&Tg&R&O&E&Cv) &Pfloor).
pose proof R as(hp&old&fresh&warm&Lay).
pose proof Lay as(H&Al&Lim&BsTx&TxF&FM&MF&FH&_&_&_&_&_&_&_&Bnd).
destruct(E hp old fresh warm Lay)as(Gr&Ne).
assert(W:Yeuw s bs pl rows n bo arr tx floor log kbuf address builder msg fence first rn prior L hp old fresh warm)by(exact(conj N(conj Cap(conj D(conj Tg(conj Lay(conj O(conj E Cv)))))))).
destruct(Yfy5 true start s t bs pl rows n bo arr tx floor log kbuf address builder msg fence first ret rn prior L hp old fresh warm off tab
Ms At W Before After Ioff Slot T Floor Run)as(c&_&Nt&Capt&Dt&Tgt).
destruct D as(h0&outerMap&rws&Reg&Grow&Id&Dir&Ptr&Keys&Inner).
pose proof Dir as(Ts&_&_&_&H0&_&Jl&Jc&_).
pose proof(Yc3 s hp h0 H H0)as ->.
assert(Fit1:w2n rn+1<dimword 64)by(change YbH with 524288 in Cap;change(dimword 64)with 18446744073709551616;lia).
assert(TxHp:w2n tx+72<=w2n hp)by lia.
destruct(O hp rn H N off Ioff)as(r&Sr&Trw&Apl&_).
assert(Ar:Yx r=tab)by(destruct Slot as(_&Sl);rewrite Sr in Sl;injection Sl as E0;exact E0).
pose proof(Y3M s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm off r Lay Ioff Sr Trw)as Ir.
set(owns:=YS bs pl rows n bo arr tx log builder fence first)in*.
set(G:=L++(old++fresh)++warm)in*.
assert(IoG:List.In r G)by(apply in_or_app;right;exact Ir).
set(Region:=fun b len=>(b=bs/\len=80) \/(b=tx/\len=72) \/(b=fence/\len=w2n first-w2n fence) \/exists q,List.In q G/\Yx q<>Yx r/\YZ q b len).
assert(Ol:owns log YJ)by(unfold owns,YS,Yah,Ydo,Ybq,journal_output_regions;left;left;right;right;right;left;right;split;reflexivity).
assert(Otx:owns tx 72)by(unfold owns,YS,Yah,Ydo,Ybq;left;right;split;reflexivity).
assert(Rq:forall q,List.In q G ->forall c0 k,YZ q c0 k ->88<=w2n c0/\24<=k/\w2n c0+k<=w2n hp).
{ intros q I c0 k Sg;destruct(proj1(proj1 Gr q I))as(Bq&Wq&Wide&Rep);exact(Ycw s hp _ _ _ _ Rep Bq Wide c0 k Sg). }
assert(Below:forall b len x,Region b len ->YB b len x ->w2n x+8<=w2n hp/\~(w2n log<=w2n x<w2n log+YJ)).
{ intros b len x Rg Cx;destruct Rg as[(-> & ->)|[(-> & ->)|[(-> & ->)|(q&I&_&Sg)]]].
- destruct(Bnd bs 80 ltac:(unfold owns,YS,Yah,Ydo,Ybq;left;left;left;split;reflexivity))as(_&_&B3).
unfold YB in Cx;split;lia.
- destruct(Bnd tx 72 Otx)as(_&_&B3);unfold YB in Cx;split;lia.
- destruct(Bnd fence(w2n first-w2n fence)ltac:(unfold owns,YS,Yah,Ydo,Ybq;right;split;reflexivity))as(_&_&B3).
unfold YB in Cx;split;lia.
- destruct(Rq q I b len Sg)as(_&_&B3).
pose proof(proj2(proj1 Gr q I)log YJ b len Ol Sg)as Sp.
unfold YB,YV in*;split;lia. }
assert(OutO:forall b len x,Region b len ->YB b len x ->~YD2 r x).
{ intros b len x Rg Cx(b' &n' &Sg&C').
destruct Rg as[(-> & ->)|[(-> & ->)|[(-> & ->)|(q&I&Nq&Sq)]]].
- pose proof(proj2(proj1 Gr r IoG)bs 80 b' n' ltac:(unfold owns,YS,Yah,Ydo,Ybq;left;left;left;split;reflexivity)Sg)as Sp.
unfold YB,YV in*;lia.
- pose proof(proj2(proj1 Gr r IoG)tx 72 b' n' Otx Sg)as Sp;unfold YB,YV in*;lia.
- pose proof(proj2(proj1 Gr r IoG)fence(w2n first-w2n fence)b' n' ltac:(unfold owns,YS,Yah,Ydo,Ybq;right;split;reflexivity)Sg)as Sp.
unfold YB,YV in*;lia.
- pose proof(proj2 Gr r q IoG I(fun E0=>Nq(eq_sym E0))b len b' n' Sq Sg)as Sp;unfold YB,YV in*;lia. }
set(Q:=fun u:state 64 F=>Yt2 u tx log/\(forall b len x,Region b len \/(owns b len/\~(w2n log<=w2n x<w2n log+YJ)) ->YB b len x ->memory u x=memory s x) /\
exists stop,Yo u stop/\aligned 3 stop/\w2n hp<=w2n stop<=w2n Yz/\YaP u stop r).
assert(QEq:forall x y:state 64 F,memory y=memory x ->globals y=globals x ->memaddrs y=memaddrs x ->be y=be x ->Q x ->Q y).
{ intros x y Mm Gg Dd Bb(Ox&Kx&stop&Px&Ax&Sx&Trx);split;[exact(YeZr x y tx log Mm Gg Dd Bb Ox)|split].
- intros b len a Rg Ca;rewrite Mm;exact(Kx b len a Rg Ca).
- exists stop;split;[unfold Yo;rewrite Gg;exact Px|split;[exact Ax|split;[exact Sx|exact(YhF x y stop r Mm Dd Bb Trx)]]]. }
assert(Qs:Q s)by(split;[exact O|split;[intros b len x _ _;reflexivity|exists hp;exact(conj H(conj Al(conj(conj(N.le_refl _)Lim)Trw)))]]).
destruct(Yedo Q QG.entry_call start s t bs pl rows n bo arr tx log builder msg fence first hp rn tab key ret Ms R O H Al Jl Jc N Fit1 T K At Run Before After QEq Qs)as(Ot&Kt&stop&Pt&At' &Span&Trt).
{ intros en u v Ncap OldEn DEn BEn(top0&H0e&A0e&S0e)Ren OHen Cen Men Tn Kn Run2 Cu.
assert(Tre:YaP en top0 r).
{ apply(YXg en hp top0 r);[|exact(proj1 S0e)].
apply(Yeq s en hp r Trw DEn BEn).
intros b len cell Sg C;pose proof(YiS s hp r b len Trw Sg)as Bl.
apply OldEn;[unfold YB in C;lia|].
pose proof(Apl log YJ b len(conj eq_refl eq_refl)Sg)as Sp;unfold YV,YB in*;lia. }
assert(Tn':Ya en(strlit "t")(Yx r))by(rewrite Ar;exact Tn).
assert(TxTop:w2n tx+72<=w2n top0)by lia.
assert(LogTop:w2n log+YJ<=w2n top0)by lia.
assert(Cc:w2n(rn+n2w 1)%w<=YbH).
{ rewrite w2n_add_small by exact Fit1;lia. }
assert(TxCell:forall j,j+8<=72 ->Yj en tx j=Yj s tx j).
{ intros j Lo;unfold Yj.
assert(Wa:w2n(tx+n2w j)%w=w2n tx+j)by(apply w2n_add_small;pose proof(w2n_lt hp);lia).
apply OldEn;rewrite Wa;lia. }
assert(SlotEn:Yj en tx off=Word tab).
{ rewrite TxCell;[exact(proj2 Slot)|cbn[List.In]in Ioff;destruct Ioff as[<-|[<-|[<-|[]]]];lia]. }
split;[|split].
- exact(proj2(Yea2 en u bs pl rows n bo arr tx log builder msg fence first(rn+n2w 1)%w v off
Ren OHen After Cc Cen Ioff ltac:(rewrite SlotEn;exact Tn)Men Run2 Cu)).
- pose proof(YvN en u r top0 v(proj1 Tre)(proj1 Men)Tn' Run2)as Wd.
intros b len x[Rg|(Owned&Away)]Cx.
+rewrite(Wd x(OutO b len x Rg Cx)).
destruct(Below b len x Rg Cx)as(B1&B2);exact(OldEn x B1 B2).
+rewrite(Wd x).
*apply OldEn;[pose proof(Bnd b len Owned);unfold YB in Cx;lia|exact Away].
*intros(b' &n' &Sg&C').
pose proof(proj2(proj1 Gr r IoG)b len b' n' Owned Sg)as Sp.
unfold YB,YV in*;lia.
- destruct(Yd60 en u top0 r v(proj1 Tre)(proj2 Tre)(proj1 Men)Tn' Run2)as(Ct&Lt).
exists top0;split;[unfold Yo in*;rewrite(delete_global_read en u(strlit "heap_ptr")v ltac:(cbn;tauto)(proj1 Men)Run2);exact H0e|].
split;[exact A0e|split;[exact S0e|]].
destruct(proj1 Tre)as(Bq&Wq&Wide&_);split;[exact(conj Bq(conj Wq(conj Wide Ct)))|exact Lt]. }
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byt&_).
assert(Gbs:FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs")).
{ pose proof jdel_bs_keeps as Ck;apply andb_true_iff in Ck as[Closed Checked].
exact(Qag.Yar _ _ Closed(_,s)(proj1 M)Checked _ _ Run). }
assert(Gts:FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts"))by(destruct Dt as(_&_&_&_&_&_& (Ts2&_) &_);rewrite Ts,Ts2;reflexivity).
destruct(YecE s t bs pl rows n bo arr tx log builder msg fence first hp old fresh warm L r r stop Lay Gr Ne Ir Pt At' Span Gbs Gts Dom Byt(fun b len a Reg=>Kt b len a(or_introl Reg))eq_refl eq_refl eq_refl(proj1 Trt)(fun X A _=>A))as(Rt&Et).
split.
2:{ intros b len a Owned Cell Away;exact(Kt b len a(or_intror(conj Owned Away))Cell). }
exists prior;split;[exists c|exact Pfloor]. exact(conj Nt(conj Capt(conj Dt(conj Tgt(conj Rt(conj Ot(conj Et Cv))))))).
Qed.
End QbMv.
Module QbMw.
Import QbMp QaA Qaq.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QY QJ QQ Qae Qad Qab QG QaI Qaq QaH QaD Qa3 QeQ Qcp QiN Qb9 Qme QLX QGl QNb QOK QPs QQW QajH Qb0G QxL QazR QbMu Qb4z QaxZ Qb0L Qaxd QgH QaQ Qsq FirstDirectRows QkZ Qak QIS Qas.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Import QZ Qr8 Qb4G.
Theorem Yfy7 {F}(start s t:state 64 F)off tab key value ret bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L:let P:=fun x:state 64 F=>Ybw x bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L in
mapped start ->88<=w2n tx ->88<=w2n log ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->reached QG.entry_call start(Yi guestFn_jset)s ->evaluate(Yi guestFn_jset,s)=(Some(panSem.Return ret),t) ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->List.In off[16;48;64] ->Yan s tx off tab ->P s ->w2n log+YJ<=w2n tab ->
(forall hp r,Yo s hp ->Yx r=tab ->YaP s hp r ->YoU tab hp(array_keys(table_arrays_at r))(array_nodes(table_arrays_at r))(array_order(table_arrays_at r))
(YcX(table_arrays_at r))(table_stride r)key(Yau r)) ->P t/\(forall b len a,YS bs pl rows n bo arr tx log builder fence first b len ->YB b len a ->~(w2n log<=w2n a<w2n log+YJ) ->memory t a=memory s a).
Proof.
intros P Ms Tx Low Before After At Run T K V Ioff Slot Live Floor RQ.
pose proof(path_mapped _ _ _ _ Ms At)as M.
destruct Live as(prior& (rn&N&Cap&D&Tg&R&O&E&Cv) &Pfloor).
pose proof R as(hp&old&fresh&warm&Lay).
pose proof Lay as(H&Al&Lim&BsTx&TxF&FM&MF&FH&_&_&_&_&_&_&_&Bnd).
destruct(E hp old fresh warm Lay)as(Gr&Ne).
assert(W:Yeuw s bs pl rows n bo arr tx floor log kbuf address builder msg fence first rn prior L hp old fresh warm)by(exact(conj N(conj Cap(conj D(conj Tg(conj Lay(conj O(conj E Cv)))))))).
destruct(Yfy5 false start s t bs pl rows n bo arr tx floor log kbuf address builder msg fence first ret rn prior L hp old fresh warm off tab
Ms At W Before After Ioff Slot T Floor Run)as(c&_&Nt&Capt&Dt&Tgt).
destruct D as(h0&outer&rws&Reg&Grow&Id&Dir&Ptr&Keys&Inner).
pose proof Dir as(Ts&_&_&_&H0&_&Jl&Jc&_).
pose proof(Yc3 s hp h0 H H0)as ->.
assert(Fit1:w2n rn+1<dimword 64)by(change YbH with 524288 in Cap;change(dimword 64)with 18446744073709551616;lia).
assert(TxHp:w2n tx+72<=w2n hp)by lia.
destruct(O hp rn H N off Ioff)as(r&Sr&Trw&Apl&_).
assert(Ar:Yx r=tab)by(destruct Slot as(_&Sl);rewrite Sr in Sl;injection Sl as E0;exact E0).
pose proof(Y3M s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm off r Lay Ioff Sr Trw)as Ir.
pose proof(RQ hp r H Ar Trw)as Query;rewrite<-Ar in Query.
destruct(Yea0 QG.entry_call start s t hp log rn tab ret M H Lim ltac:(lia)Jl Jc N T Al At Run)as(_&_&_&_&_&_&Room&_).
set(Q:=fun u:state 64 F=>(Yao u bs pl rows n bo arr tx log builder msg fence first/\Yt2 u tx log) /\
exists stop r',Yo u stop/\aligned 3 stop/\w2n hp<=w2n stop<=w2n Yz/\
Yx r'=Yx r/\Yau r'=Yau r/\table_stride r'=table_stride r/\YaP u stop r' /\
(forall X,Yaw X r ->(forall b n0,X b n0 ->w2n b+n0<=w2n hp) ->Yaw X r')).
assert(QEq:forall x y:state 64 F,memory y=memory x ->globals y=globals x ->memaddrs y=memaddrs x ->be y=be x ->Q x ->Q y).
{ intros x y Mm Gg Dd Bb((Rx&Ox) &stop&r1&Px&Ax&Sx&E1&E2&E3&Tx1&Apx).
split;[split;[exact(YhM x y _ _ _ _ _ _ _ _ _ _ _ _ Rx Mm Gg Dd Bb)|exact(YeZr x y tx log Mm Gg Dd Bb Ox)]|].
exists stop,r1;refine(conj _(conj Ax(conj Sx(conj E1(conj E2(conj E3(conj(YhF x y stop r1 Mm Dd Bb Tx1)Apx))))))).
unfold Yo;rewrite Gg;exact Px. }
destruct(Yec7 Q QG.entry_call start s t bs pl rows n bo arr tx log builder msg fence first hp rn tab key value ret Ms R O H Al Jl Jc N Fit1 T K V At Run Before After QEq)as((Rt&Ot) &stop&r' &Pt&At' &Span&Ea&Eb&Es&Rd0&ApT).
{ intros en u v OldEn DEn BEn(top0&H0e&A0e&S0e)Ren OHen Cen Men Tn Kn Vn Run2 Cu.
assert(Tre:YaP en top0 r).
{ apply(YXg en hp top0 r);[|exact(proj1 S0e)].
apply(Yeq s en hp r Trw DEn BEn).
intros b len cell Sg C;pose proof(YiS s hp r b len Trw Sg)as Bl.
apply OldEn;[unfold YB in C;lia|].
pose proof(Apl log YJ b len(conj eq_refl eq_refl)Sg)as Sp;unfold YV,YB in*;lia. }
assert(Tn':Ya en(strlit "t")(Yx r))by(rewrite Ar;exact Tn).
assert(QueryEn:YoU(Yx r)top0(array_keys(table_arrays_at r))(array_nodes(table_arrays_at r))(array_order(table_arrays_at r))
(YcX(table_arrays_at r))(table_stride r)key(Yau r))by(eapply YeNC;[exact Query|exact(proj1 S0e)]).
assert(SlotEn:Yj en tx off=Word(Yx r)).
{ destruct(YeMr off Ioff)as(i&spec&S&Off&_).
pose proof(YeXT s en bs pl rows n bo arr tx log builder msg fence first hp transaction_fields spec R H Before After(List.nth_error_In _ _ S)OldEn)as Keep.
change(Yj en tx(record_offset spec)=Yj s tx(record_offset spec))in Keep;rewrite Off in Keep;now rewrite Keep. }
split.
{ assert(Capacity:w2n(rn+n2w 1)%w<=YbH)by(rewrite w2n_add_small by exact Fit1;lia).
apply(YeZn en u bs pl rows n bo arr tx log builder msg fence first(rn+n2w 1)%w v off key value Ren OHen Before After Low Capacity Cen Ioff).
- intros h2 q H2 AtQ Tq;rewrite SlotEn in AtQ;injection AtQ as AQ.
pose proof(Yc3 en top0 h2 H0e H2)as SameHeap;subst h2.
assert(Eq:r=q)by(eapply(Ya8 en top0 top0);[exact(proj1 Tre)|exact(proj1 Tq)|exact AQ]).
now subst q.
- rewrite SlotEn;exact Tn'.
- exact Kn.
- exact Vn.
- exact Men.
- exact Run2.
- exact Cu. }
destruct(Yec5 en u r top0 key value v Tre H0e A0e(proj2 S0e)QueryEn Men Tn' Kn Vn Run2)as(stop&r1&P1&A1&S1&E1&E2&E3&T1&Ap1).
assert(Sp1:w2n hp<=w2n stop<=w2n Yz)by(split;[exact(N.le_trans _ _ _(proj1 S0e)(proj1 S1))|exact(proj2 S1)]).
exists stop,r1;refine(conj P1(conj A1(conj Sp1(conj E1(conj E2(conj E3(conj T1 _))))))).
intros X AX BX;apply Ap1;[exact AX|intros b n0 Xb;eapply N.le_trans;[exact(BX b n0 Xb)|exact(proj1 S0e)]]. }
pose proof(proj1 Rd0)as Rd.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byt&_).
pose proof Rt as(h2&o2&f2&w2&Lay2).
pose proof Lay2 as(_&_&_&_&_&_&_&_&Gb2&Gt2&_).
pose proof Lay as(_&_&_&_&_&_&_&_&Gb1&Gt1&_).
assert(Tr:Ya s(strlit "t")(Yx r))by(rewrite Ar;exact T).
assert(IrG:List.In r(L++(old++fresh)++warm))by(apply in_or_app;right;exact Ir).
pose proof(YedV QG.entry_call start s t r key value ret bs pl rows n bo arr tx log builder msg fence first hp old fresh warm L Lay Gr IrG Before After Ms Jl Jc Tr K V At Run)as Kt.
destruct(YecE s t bs pl rows n bo arr tx log builder msg fence first hp old fresh warm L r r' stop Lay Gr Ne Ir Pt At' Span
ltac:(rewrite Gb2,Gb1;reflexivity)ltac:(rewrite Gt2,Gt1;reflexivity)Dom Byt
Kt
Ea Eb Es Rd ApT)as(_&Et).
split.
2:{ exact(Yfxr QG.entry_call start s t r key value ret bs pl rows n bo arr tx log builder msg fence first hp old fresh warm L
Lay Gr IrG Before After Ms Jl Jc Tr K V At Run). }
exists prior;split;[exists c|exact Pfloor]. exact(conj Nt(conj Capt(conj Dt(conj Tgt(conj Rt(conj Ot(conj Et Cv))))))).
Qed.
End QbMw.
Module QbMx.
Import QbMp QaA Qaq.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import QbMw QxL Qsq Qb98 QN QT QJ QQ QG QY QU Qae Qaz QaD Qd6 Qak Qas QaH QaxY QaW QaQ Qa9 Qb9 QaI Qcp.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Import Qr8.
Theorem Yfy8 {F}(start s t:state 64 F)tab value ret
bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L:let P:=fun x=>Ybw x bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L in
mapped start ->w2n bs+80<=w2n log ->88<=w2n log ->w2n log+YJ<=w2n tx ->reached QG.entry_call start(Yi guestFn_jset)s ->evaluate(Yi guestFn_jset,s)=(Some(panSem.Return ret),t) ->Ya s(strlit "t")tab ->Ya s(strlit "key")(YE bs) ->Ya s(strlit "value")value ->Yan s tx 64 tab ->w2n log+YJ<=w2n tab ->P s ->P t/\(forall b len a,YS bs pl rows n bo arr tx log builder fence first b len ->YB b len a ->~(w2n log<=w2n a<w2n log+YJ) ->memory t a=memory s a).
Proof.
intros P M Before Low After At Run T K V Slot Floor Live.
refine(Yfy7 start s t 64 tab(YE bs)value ret bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L
M ltac:(lia)Low Before After At Run T K V ltac:(cbn;tauto)Slot Live Floor _).
intros hp r Hp Adr Tr.
destruct Live as(_& (_&_&_&_&_& (top&old&fresh&warm&Lay) &_) &_).
pose proof Lay as(H&_&_&_&_&_&_&_&_&_&_&Tx&_&Group&_).
pose proof(Yc3 s hp top Hp H)as Eq;subst top.
destruct(YDQ _ _ _ 7%nat(Build_record_table 64 52 56 8)Tx eq_refl)as(q&AtQ& (_&Val) &Width&_).
change(Yj s tx 64=Word(Yx q))in Val;rewrite(proj2 Slot)in Val;injection Val as A.
assert(Iq:List.In q((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;right;eapply List.nth_error_In;exact AtQ).
assert(E:r=q)by(eapply(Ya8 s hp hp);[exact(proj1 Tr)|exact(proj1(proj1 Group q Iq))|congruence]).
subst q;rewrite<-Adr.
apply(Yf5O s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm r Lay Iq).
change(Yau r=52)in Width;lia.
Qed.
End QbMx.
Module QbMy.
Import QbMp QaA Qaq.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import panLang.
Import QDN QY QT QU QIS Qvl Qr8 Qh2 QaD QaH QQ QbMv QiF Qaf Qao QbLA QJ QaxY QN QG Qaz QaQ QbMx Qay Qamr.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Import extra.
Import ListNotations.
Import list.
Import alist.
Import ListNotations.
Lemma Yfy9 {F}(u:state 64 F)f arg rest b ls rt key:code u=Yh ->f=strlit "jset" \/f=strlit "jdel" ->Ya u(strlit "k")key ->QJ.entry_call u f(arg::Var Local(strlit "k")::rest)b ls rt ->Ya(set_locals ls(dec_clock u))(strlit "key")key.
Proof.
intros C Kind K(vs&A&L&_).
cbn[extra.OPT_MMAP]in A.
destruct(eval u arg)as[v|];[|discriminate].
unfold Ya in K;cbn[eval]in A;rewrite K in A.
destruct(extra.OPT_MMAP(eval u)rest)as[vr|];cbn in A;[|discriminate];injection A as<-.
unfold lookup_code in L;rewrite C in L.
assert(S:FLOOKUP Yh(strlit "jset")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(Yi guestFn_jset,One)))by(vm_compute;reflexivity).
assert(D:FLOOKUP Yh(strlit "jdel")=Some([(strlit "t",One);(strlit "key",One)],(Yi guestFn_jdel,One)))by(vm_compute;reflexivity).
destruct Kind as[->| ->];[rewrite S in L|rewrite D in L].
all:destruct(_&&_)%bool eqn:Sh in L;[injection L as _<- _|discriminate L].
all:apply andb_true_iff in Sh as(_&R);apply bool_decide_spec in R.
all:repeat match goal with H:list.LIST_REL _(_::_)_|- _=>inversion H;clear H;subst end.
all:match goal with H:list.LIST_REL _[]_|- _=>inversion H;clear H;subst end.
all:unfold Ya;cbn[set_locals locals list.ZIP list.MAP List.map fst];rewrite FLOOKUP_FUPDATE_LIST;reflexivity.
Qed.
Definition YfyA:exp 64:=panLang.Load One(Op asm.Add[Var Global(strlit "ts");Const(n2w 64)]).
Theorem YfyB {F}(start u t:state 64 F)f rest ret bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L:let args:=YfyA::Var Local(strlit "k")::rest in
let site:=panLang.Call(Some(None,None))f args in
let P:=fun s=>Ybw s bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L in
mapped start ->reached QG.entry_call start site u ->f=strlit "jset" \/f=strlit "jdel" ->w2n bs+80<=w2n log ->88<=w2n log ->w2n log+YJ<=w2n tx ->Ya u(strlit "k")(YE bs) ->
(forall tab,Yj u tx 64=Word tab ->w2n log+YJ<=w2n tab) ->P u ->evaluate(Seq site(panLang.Return(panLang.Const(n2w 0))),u)=(Some(panSem.Return ret),t) ->P t/\(forall b len a,YS bs pl rows n bo arr tx log builder fence first b len ->YB b len a ->~(w2n log<=w2n a<w2n log+YJ) ->memory t a=memory u a).
Proof.
intros args site P M At Kind Before Low After Key Floor Rows Run.
destruct(seq_call_ret _ _ _ _ _ _ Run)as(mid&Call&End).
rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;injection End as _<-.
destruct(YbE _ _ u mid None Call Logic.I)as(vs&b&ls&rt&v&z&A&D&Body&_& ->).
assert(En:QJ.entry_call u f args b ls rt).
{ exists vs;exact(conj A(conj D(Y2U _ _ _ _ _ Call))). }
pose proof(YP _ _(proj1 M)_ _ At)as C.
pose proof Rows as(_& (_&_&_&_&_& (hp&old&fresh&warm&Lay) &_) &_).
pose proof Lay as(_&_&_&_&_&_&_&_&_&Ts&_&Tx&_).
destruct(YeXY u f tx 64 _ b ls rt C Kind Ts En)as(tab&T&Slot).
pose proof(Yfy9 u f YfyA rest b ls rt _ C Kind Key En)as K.
destruct(YDQ _ _ _ 7%nat(Build_record_table 64 52 56 8)Tx eq_refl)as(q&_& (Dom&_) &_).
set(en:=set_locals ls(dec_clock u))in*.
assert(SlotE:Yan en tx 64 tab)by exact(conj Dom Slot).
pose proof(YcN u en bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L Before After eq_refl Rows)as Inp.
assert(Back:P z ->P(empty_locals(set_locals(locals u)z)))by exact(YcN z(empty_locals(set_locals(locals u)z))bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L Before After eq_refl).
assert(Post:P z/\(forall b len a,YS bs pl rows n bo arr tx log builder fence first b len ->YB b len a ->~(w2n log<=w2n a<w2n log+YJ) ->memory z a=memory en a));[|exact(conj(Back(proj1 Post))(proj2 Post))].
assert(Here:YN site f args)by(split;reflexivity).
pose proof(reached_child _ _ _ _ _ _ At(QiF.call_child _ _ _ _ _ _ _ Here En))as Visit.
destruct Kind as[->| ->].
- pose proof(Qh2.lookup_body _ _ _ _ _ _ _ _ _ C En YeXa)as ->.
destruct(Yfsk false start en(proj1 M)Visit)as(_&_&_&_&Value).
destruct(Value eq_refl)as(val&V).
exact(Yfy8 start en z tab val v bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L
M Before Low After Visit Body T K V SlotE(Floor tab Slot)Inp).
- pose proof(Qh2.lookup_body _ _ _ _ _ _ _ _ _ C En YeXb)as ->.
exact(Yfy6 start en z 64 tab(YE bs)v bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L
M ltac:(lia)Low Before After Visit Body T K ltac:(cbn;tauto)SlotE Inp(Floor tab Slot)).
Qed.
End QbMy.
Module QbMz.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import panLang.
Import QaA Qb81 QDN QbMo QbMy Qar QU QbF QIS Qvl Qr8 Qh2 QaD QQ QiF Qaf Qao QbLA QJ QN QG Qaz Qay Qamr.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Import extra.
Import ListNotations.
Import list.
Import alist.
Import ListNotations.
Theorem YfyC {F}(start u t:state 64 F)f rest ret bs pl rows n bo arr tx floor log kbuf address buf msg fence first lo L cell dir lower packet stop:let args:=YfyA::Var Local(strlit "k")::rest in
let site:=panLang.Call(Some(None,None))f args in
let builder:=BuilderKeyBuffer buf in
let owns:=Yah(YS bs pl rows n bo arr tx log builder fence first)packet stop in
let G:=YDm bs pl rows n bo arr tx log buf cell dir msg fence first lower owns in
mapped start ->reached QG.entry_call start site u ->f=strlit "jset" \/f=strlit "jdel" ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->w2n log+YJ<=w2n arr+128 ->w2n log+YJ<=lower ->Ya u(strlit "k")(YE bs) ->Ybw u bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L ->G u ->evaluate(Seq site(panLang.Return(panLang.Const(n2w 0))),u)=(Some(panSem.Return ret),t) ->G t.
Proof.
intros args site builder owns G M At Kind Before After IdxLo FloorLo Key Rows Pair Run.
destruct(seq_call_ret _ _ _ _ _ _ Run)as(mid&Call&End).
rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;injection End as _<-.
destruct(YbE _ _ u mid None Call Logic.I)as(vs&b&ls&rt&v&z&A&D&Body&_& ->).
assert(En:QJ.entry_call u f args b ls rt).
{ exists vs;exact(conj A(conj D(Y2U _ _ _ _ _ Call))). }
pose proof(YP _ _(proj1 M)_ _ At)as C.
pose proof Rows as(_& (_&_&_&_&_& (hp&old&fresh&warm&Lay) &_) &_).
pose proof Lay as(_&_&_&_&_&_&_&_&_&Ts&_&Tx&_).
destruct(YeXY u f tx 64 _ b ls rt C Kind Ts En)as(tab&T&Slot).
pose proof(Yfy9 u f YfyA rest b ls rt _ C Kind Key En)as K.
set(en:=set_locals ls(dec_clock u))in*.
pose proof(YcN u en bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L Before After eq_refl Rows)as Inp.
pose proof(Yf1m u en bs pl rows n bo arr tx log buf cell dir msg fence first lower owns eq_refl Pair)as Pe.
apply(Yf1m z(empty_locals(set_locals(locals u)z))bs pl rows n bo arr tx log buf cell dir msg fence first lower owns eq_refl).
refine(Yfxq start en z bs pl rows n bo arr tx log buf cell dir lower msg fence first packet stop
floor kbuf address lo L tab v M Pe Inp Before After IdxLo FloorLo Slot T K _).
assert(Here:YN site f args)by(split;reflexivity).
pose proof(reached_child _ _ _ _ _ _ At(QiF.call_child _ _ _ _ _ _ _ Here En))as Visit.
destruct Kind as[->| ->].
- pose proof(Qh2.lookup_body _ _ _ _ _ _ _ _ _ C En YeXa)as ->.
destruct(Yfsk false start en(proj1 M)Visit)as(_&_&_&_&Value).
destruct(Value eq_refl)as(val&V).
left;exists val;exact(conj V(conj Visit Body)).
- pose proof(Qh2.lookup_body _ _ _ _ _ _ _ _ _ C En YeXb)as ->.
right;exact(conj Visit Body).
Qed.
End QbMz.
Module QbN0.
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
Import Qb91 Qb8q Qb99 Qsq QO9 Qr8 QaD Qbb QN Qaz Qae.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Theorem YDw {F}(s t:state 64 F)bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L:let buf:=YE bs in
w2n bs+80<=w2n buf ->w2n buf+64<=w2n log ->w2n log+YJ<=w2n tx ->globals t=globals s ->memaddrs t=memaddrs s ->be t=be s ->YdH s t(w2n buf)52 ->Ybw s bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L ->Ybw t bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L.
Proof.
intros buf Low High After G D B W Rows.
pose proof Rows as(_& (_&_&_&_&_&RM&_&Ext&_) &_).
pose proof RM as(hp&old&fresh&warm&Lay).
pose proof Lay as(H&A&Max&_&_&_&_&_&_&_&_&Tx&_&Group&_).
assert(Keep:forall a,Yec9 s bs pl rows n bo arr tx log builder msg fence first kbuf a ->memory t a=memory s a).
{ intros a I;pose proof(Yf5P s bs pl rows n bo arr tx log builder msg fence first kbuf a RM Low High ltac:(lia)I)as Away.
apply W;fold buf in Away;lia. }
assert(Pt:Yo t hp)by(unfold Yo;now rewrite G).
destruct(YecB s t bs pl rows n bo arr tx log kbuf builder msg fence first hp hp H Pt A(conj(N.le_refl _)Max)D B Keep L ltac:(now rewrite G)ltac:(now rewrite G)RM Ext)as((top&old' &fresh' &warm' &New) &Et).
pose proof(Yc3 t hp top Pt(proj1 New))as E;subst top.
refine(Yf4P s t bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo hp hp old fresh warm old' fresh' warm' L
Rows Lay New(N.le_refl _)After D B _ _ _ Et _ _).
- intros;now rewrite G.
- intros a C;apply Keep;right;now left.
- intros a C;apply Keep;right;right;right;now left.
- intros off r I Slot Tr b len a Seg C.
pose proof(Yf5E s tx hp hp off r old fresh warm _ Tx Group I Slot Tr)as InR.
apply Keep;right;right;right;right;exists r,b,len;split;[|auto].
left;exists hp,old,fresh,warm,L;exact(conj Lay(conj Ext(in_or_app _ _ _(or_intror InR)))).
- intros r I b len a Seg C;apply Keep;right;right;right;right;exists r,b,len;split;[|auto].
left;exists hp,old,fresh,warm,L;exact(conj Lay(conj Ext(in_or_app _ _ _(or_introl I)))).
Qed.
End QbN0.
Module QbN1.
Import Qb8p QbMk QbMz Qb81 Qar QbF Qbs QaA Qaq.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import panLang.
Import QbI Qbe QaB QDN QbN0 QbHo QbEj QbMy Qd0 QY QT QU QtW QdI Qsq Qr8 QZ QmI QzJ Qh2 QaD QQ Qa6 Qaw Qab QFp QiF QJ Qac Qaa QN SiteTracker QG Qaz Qbv QFs Qae Qad.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Import extra.
Import ListNotations.
Import lemmas.
Import alignment.
Definition beacon_pair_step {F}bs pl rows n bo arr tx log builder msg fence first(s t:state 64 F):Prop:=forall buf cell dir lower packet last,builder=BuilderKeyBuffer buf ->w2n log+YJ<=w2n arr+128 ->w2n log+YJ<=lower ->let owns:=Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet last in
let G:=YDm bs pl rows n bo arr tx log buf cell dir msg fence first lower owns in
G s ->G t.
Theorem YfyD {F}(start e t:state 64 F)bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L ret:let P:=fun s=>Ybw s bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L in
mapped start ->reached QG.entry_call start YAj e ->Yak bs tx ->w2n(YE bs)+64<=w2n log ->w2n log+YJ<=w2n tx ->FLOOKUP(globals e)sk_key=Some(ValWord(YE bs)) ->
(forall tab,Yj e tx 64=Word tab ->w2n log+YJ<=w2n tab) ->sok(params(strlit "set_transient_storage"))e ->P e ->evaluate(YAj,e)=(Some(panSem.Return ret),t) ->P t/\beacon_pair_step bs pl rows n bo arr tx log builder msg fence first e t/\(forall b len a,YS bs pl rows n bo arr tx log builder fence first b len ->YB b len a ->~(w2n log<=w2n a<w2n log+YJ) ->
(w2n a+8<=w2n(YE bs) \/w2n(YE bs)+52<=w2n a) ->memory t a=memory e a).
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
assert(Fit:w2n(YE bs)+52<=scratchStart)by(change scratchStart with 2952790016;rewrite YE2 in Hi;lia).
cbn[YAj Yi guestFn_set_transient_storage body]in Run.
destruct(YwB YAj e e t _ _ _ _ _ ret(lr0 _ _)Run)as(b1&ls1&rt1&v1&z1&t1&En1&Run1&L1&Post1& ->).
pose proof(Qh2.lookup_body e _ _ _ _ _ _ _ _ C En1 YeXe)as ->.
destruct(Yjw(set_locals ls1(dec_clock e))z1(YE bs)v1 C Sk
ltac:(change scratchStart with 2952790016 in Fit;change(dimword 64)with 18446744073709551616;lia)Run1)as(G1&W1).
pose proof(YED(set_locals ls1(dec_clock e))z1(YE bs)v1 C Sk ltac:(pose proof(w2n_lt tx);lia)Run1)as Ekey.
set(x1:=set_var(strlit "k")v1(set_locals(locals e)z1))in*.
destruct(YwB _ _ _ _ _ _ _ _ _ _ L1 Post1)as(b2&ls2&rt2&v2&z2&t2&En2&Run2&L2&Post2& ->).
pose proof(Yc2 _ _ _ _ C L1)as C1.
destruct En2 as(vs2&_&D2&_);rewrite C1 in D2.
pose proof(YbV 8(strlit "u256_is_zero")ltac:(vm_compute;reflexivity)vs2 b2 ls2 rt2 D2(set_locals ls2(dec_clock x1))z2 _ C1 Run2)as Data.
injection Data as W2 G2.
set(x2:=set_var(strlit "z")v2(set_locals(locals x1)z2))in*.
destruct(evaluate_invariants _ _ _ _ Run1)as(D1&_&B1&_).
destruct(evaluate_invariants _ _ _ _ Run2)as(Dom2&_&B2&_).
assert(W:forall a,w2n a+8<=w2n(YE bs) \/w2n(YE bs)+52<=w2n a ->memory x2 a=memory e a).
{ intros a Good;change(memory z2 a=memory e a);rewrite W2;exact(W1 a Good). }
assert(R2:P x2).
{ exact(YDw e x2 bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L
Early KeyGap After(eq_trans G2 G1) (eq_trans Dom2 D1) (eq_trans B2 B1)W Rows). }
assert(Pair2:beacon_pair_step bs pl rows n bo arr tx log builder msg fence first e x2).
{ intros buf cell dir lower packet last ->IdxLo FloorLo owns Inv Pair.
refine(Yf4N e x2 bs pl rows n bo arr tx log buf cell dir msg fence first lower owns(YE bs)52 M Pair R ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia) (or_intror Early)_(eq_trans G2 G1) (eq_trans Dom2 D1) (eq_trans B2 B1)W).
exists(YE bs),64;split;[left;left;unfold Ybq;right;right;right;left;left;left;split;reflexivity|lia]. }
assert(K2:Ya x2(strlit "k")(YE bs)).
{ unfold Ya,x2,x1;lk;now rewrite Ekey. }
assert(Adr:w2n(tx+n2w 64)%w=w2n tx+64)by(rewrite Yq by(pose proof(w2n_lt fence);lia);reflexivity).
assert(F2:forall tab,Yj x2 tx 64=Word tab ->w2n log+YJ<=w2n tab).
{ intros tab S;apply Floor;unfold Yj in*;rewrite W in S by(right;lia);exact S. }
set(Post:=fun u:state 64 F=>P u/\beacon_pair_step bs pl rows n bo arr tx log builder msg fence first e u/\(forall b len a,YS bs pl rows n bo arr tx log builder fence first b len ->YB b len a ->~(w2n log<=w2n a<w2n log+YJ) ->
(w2n a+8<=w2n(YE bs) \/w2n(YE bs)+52<=w2n a) ->memory u a=memory e a)).
assert(Move:forall x y,Yl y=Yl x ->Post x ->Post y).
{ intros x y Eq(R0&PairX&Cells);split;[exact(YcN x y bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L Before After Eq R0)|].
split.
- intros buf cell dir lower packet last E IdxLo FloorLo owns Inv Pair.
exact(Yf1m x y bs pl rows n bo arr tx log buf cell dir msg fence first lower owns Eq(PairX buf cell dir lower packet last E IdxLo FloorLo Pair)).
- intros b len a Rg Cell Away Gap;rewrite(f_equal(@memory 64 _)Eq:memory y=memory x);exact(Cells b len a Rg Cell Away Gap). }
lazymatch goal with|- P ?st/\ _=>change(Post st)end.
eapply(Move t2);[reflexivity|].
destruct(YfiX _ _ _ _ _ _ _ L2 Post2)as[(Ly&Ey)|[(Ln&En)|(u&Bad)]].
- destruct(YfyB start x2 t2(strlit "jdel") []ret bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L
M0 ltac:(exact(Yn _ _ _ _ _ _ At(Yac _ _ _ _(lrs _ _ _ _ _ _ Ly(l_seql _ _ _))))) (or_intror eq_refl)Before Low After K2 F2 R2 Ey)as(Done&Cells).
split;[exact Done|split;[|intros b len a Rg Cell Away Gap;exact(eq_trans(Cells b len a Rg Cell Away)(W a Gap))]].
intros buf cell dir lower packet last E IdxLo FloorLo owns Inv Pair.
pose proof(Pair2 buf cell dir lower packet last E IdxLo FloorLo Pair)as I2;subst builder.
exact(YfyC start x2 t2(strlit "jdel") []ret bs pl rows n bo arr tx floor log kbuf address buf msg fence first lo L cell dir lower packet last
M0 ltac:(exact(Yn _ _ _ _ _ _ At(Yac _ _ _ _(lrs _ _ _ _ _ _ Ly(l_seql _ _ _))))) (or_intror eq_refl)Before After IdxLo FloorLo K2 R2 I2 Ey).
- pose proof(Yc2 _ _ _ _ C Ln)as C2.
destruct(YwB _ _ _ _ _ _ _ _ _ _ Ln En)as(b4&ls4&rt4&v4&z4&t4& (vs4&A4&D4&_) &Run4&L4&Post4& ->).
rewrite C2 in D4.
destruct(Yd2 _ _ _ _ _ _ _ _ Yew D4)as(size& -> &N4& ->).
cbn[extra.OPT_MMAP eval]in A4;injection A4 as<-.
destruct(YdU(set_locals ls4(dec_clock x2))z4(n2w 32)v4 C2 N4 Run4)as(p0&Pp&Room&Lim& -> &Mem&G4).
change(FLOOKUP(globals z2)(strlit "heap_ptr")=Some(ValWord p0))in Pp;rewrite G2 in Pp.
change(FLOOKUP(globals z1)(strlit "heap_ptr")=Some(ValWord p0))in Pp;rewrite G1 in Pp.
change(Yo e p0)in Pp;unfold Yo in Hp,Pp;rewrite Hp in Pp;injection Pp as<-.
specialize(Room Hi);change(w2n(n2w 32:word 64))with 32 in Room.
set(x4:=set_var(strlit "v")(ValWord h)(set_locals(locals x2)z4))in*.
destruct(YaD(panLang.Store(Var Local(strlit "v")) (Var Local(strlit "value")))_ x4 t4 ret eq_refl Post4)as(x5&E5&Rest).
pose proof(lrs _ _ _ _ _ _ L4(l_seqr _ _ _ _ E5))as L5.
destruct(Y8S _ _ _ _ E5)as(Names&G5&_&Writes).
assert(Keep:forall a,w2n a+8<=w2n h ->memory x5 a=memory x2 a).
{ intros a Earlier.
rewrite Writes;[change(memory z4 a=memory x2 a);rewrite Mem;reflexivity|].
assert(V:FLOOKUP(locals x4)(strlit "value")=Some(panSem.RStruct[Val w1;Val w2;Val w3;Val w4]))by(unfold x4,x2,x1;lk;exact Lv).
intros dst v D E;cbn[eval]in D,E;rewrite V in E;unfold x4 in D;rewrite YnN in D.
injection D as<-;injection E as<-;apply YeN7;[exact Earlier|].
change(w2n h+8*4<dimword 64);pose proof(w2n_lt(Yab h(n2w 32)));lia. }
set(stop:=Yab h(n2w 32))in*.
assert(G:globals x5=globals x2|+ (strlit "heap_ptr",ValWord stop))by exact(eq_trans G5 G4).
assert(RestG:forall k,k<>strlit "heap_ptr" ->FLOOKUP(globals x5)k=FLOOKUP(globals x2)k).
{ intros k Ne;rewrite G,FLOOKUP_UPDATE;destruct(decide _);congruence. }
destruct(evaluate_invariants _ _ _ _ Run4)as(D4' &_&B4&_).
destruct(evaluate_invariants _ _ _ _ E5)as(D5&_&B5&_).
assert(R5:P x5).
{ refine(YwG x2 x5 h stop bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L R2 _ _ Before After).
- constructor.
+unfold Yo;change(FLOOKUP(globals z2)(strlit "heap_ptr")=Some(ValWord h));rewrite G2;change(FLOOKUP(globals z1)(strlit "heap_ptr")=Some(ValWord h));rewrite G1;exact Hp.
+unfold Yo;rewrite G,FLOOKUP_UPDATE;destruct(decide _);congruence.
+unfold stop,Yab;apply aligned_align.
+lia.
+apply RestG;discriminate.
+apply RestG;discriminate.
+exact(eq_trans D5 D4').
+exact(eq_trans B5 B4).
+exact Keep.
- intros k In;apply RestG;destruct In as[<-|[<-|[<-|[]]]];discriminate. }
eapply(Move t4);[reflexivity|].
assert(F5:forall tab,Yj x5 tx 64=Word tab ->w2n log+YJ<=w2n tab).
{ intros tab S;apply F2;unfold Yj in*;rewrite Keep in S by lia;exact S. }
assert(K5:Ya x5(strlit "k")(YE bs))by(unfold Ya;rewrite Names;unfold x4;lk;exact K2).
destruct(YfyB start x5 t4(strlit "jset") [Var Local(strlit "v")]ret bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L
M0 ltac:(exact(Yn _ _ _ _ _ _ At(Yac _ _ _ _(lrs _ _ _ _ _ _ L5(l_seql _ _ _))))) (or_introl eq_refl)Before Low After K5 F5 R5 Rest)as(Done&Cells).
+split;[exact Done|split].
{ intros buf cell dir lower packet last E IdxLo FloorLo owns Inv Pair.
pose proof(Pair2 buf cell dir lower packet last E IdxLo FloorLo Pair)as I2;subst builder.
assert(P2:Yo x2 h).
{ unfold Yo;change(FLOOKUP(globals z2)(strlit "heap_ptr")=Some(ValWord h));rewrite G2;change(FLOOKUP(globals z1)(strlit "heap_ptr")=Some(ValWord h));rewrite G1;exact Hp. }
assert(P5:Yo x5 stop)by(unfold Yo;rewrite G,FLOOKUP_UPDATE;destruct(decide _);congruence).
assert(M2:mapped x2)by exact(path_mapped _ _ _ _ M(Yac _ _ _ _ L2)).
assert(I5:Inv x5).
{ refine(Yfxl x2 x5 bs pl rows n bo arr tx log buf cell dir msg fence first lower owns h stop
M2 I2 P2 P5 _ ltac:(lia)Before After IdxLo FloorLo _ _ _ _ _(eq_trans D5 D4') (eq_trans B5 B4) (fun a B _=>Keep a B)).
- unfold stop,Yab;apply aligned_align.
- left;left;left;unfold Ybq;right;right;right;left;right;split;reflexivity.
- apply RestG;discriminate.
- apply RestG;discriminate.
- apply RestG;discriminate.
- intros[];apply RestG;discriminate. }
exact(YfyC start x5 t4(strlit "jset") [Var Local(strlit "v")]ret bs pl rows n bo arr tx floor log kbuf address buf msg fence first lo L cell dir lower packet last
M0 ltac:(exact(Yn _ _ _ _ _ _ At(Yac _ _ _ _(lrs _ _ _ _ _ _ L5(l_seql _ _ _))))) (or_introl eq_refl)Before After IdxLo FloorLo K5 R5 I5 Rest). }
intros b len a Rg Cell Away Gap.
rewrite(Cells b len a Rg Cell Away),<-(W a Gap);apply Keep.
pose proof(Bnd b len Rg);unfold YB in Cell;lia.
- rewrite evaluate_eqn in Bad;cbn[evaluate_body]in Bad;rewrite fix_clock_evaluate in Bad.
destruct(evaluate _)as[[o|]z]in Bad;[discriminate|rewrite evaluate_eqn in Bad;discriminate].
Qed.
End QbN1.
Module QbN2.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbU Qa2 Qbt Qbk QdL Qi7 QaP Qap QZ QY QaF Qjx Qeh QaK QaJ FrameIterationWork QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QkP QaA Qc0 Qbo QQ Qag ProtectedGlobal QbX Qae Qad Qaa.
Import Qbe Qah QcD QdN Qbu QDU Qbn QaU Qbg Qa6 Qao Qab Qaf.
Import QhC SiteTracker.
Section effect_proof.
Context {F:Type}(root:prog 64)(start:state 64 F)(P:state 64 F->Prop).
Variable transfer:forall x y,mapped x ->Yy y=Yy x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y.
Variable allow:funname->bool.
Hypothesis calls:forall site f args,allow f=true ->YN site f args ->Yhn root start P site f args.
Hypothesis mapped_start:mapped start.
Theorem Y06:YeN Yqe allow root=true ->forall r t,P start ->evaluate(root,start)=(r,t) ->YaX r ->P t.
Proof using Type*.
intro Check;set(Lift:=fun x:state 64 F=>exists u,P u/\mapped u/\memaddrs u=memaddrs start/\be u=be start/\Yy x=Yy u).
assert(Same:forall x y:state 64 F,Yy y=Yy x ->Lift x ->Lift y).
{ intros x y E(u&Pu&Mu&Du&Bu&Eq);exists u;split;[exact Pu|split;[exact Mu|split;[exact Du|split;[exact Bu|exact(eq_trans E Eq)]]]]. }
assert(Get:forall x:state 64 F,memaddrs x=memaddrs start ->be x=be start ->Lift x ->P x).
{ intros x D B(u&Pu&Mu&Du&Bu&Eq);eapply transfer;[exact Mu|exact Eq|exact(eq_trans D(eq_sym Du))|exact(eq_trans B(eq_sym Bu))|exact Pu]. }
assert(Run:forall q x r t,reached root start q x ->evaluate(q,x)=(r,t) ->memaddrs t=memaddrs start/\be t=be start).
{ intros q x r t At E;pose proof(path_mapped root start q x mapped_start At)as M;pose proof(YQ q x t r E M)as Mt;split;[rewrite(proj2 Mt),(proj2 mapped_start);reflexivity|].
rewrite(proj1(proj2(proj2(evaluate_invariants _ _ _ _ E))));exact(reached_byte_order _ _ _ _ At). }
assert(Calls:forall site f args,allow f=true ->YN site f args ->Yhn root start Lift site f args).
{ intros site f args Write Here x b ls rt r t At L Enter E Flow.
pose proof(Yac _ _ _ _ At)as Reach.
pose proof(path_mapped _ _ _ _ mapped_start Reach)as Mx.
assert(Px:P x)by(apply Get;[rewrite(proj2 Mx),(proj2 mapped_start);reflexivity|exact(reached_byte_order _ _ _ _ Reach)|exact L]).
pose proof(calls site f args Write Here x b ls rt r t At Px Enter E Flow)as Pt.
exists t;split;[exact Pt|]. pose proof(YQ _ _ _ _ E(Mx:mapped(set_locals ls(dec_clock x))))as Mt.
split;[exact Mt|].
split;[rewrite(proj2 Mt),(proj2 mapped_start);reflexivity|split;[rewrite(proj1(proj2(proj2(evaluate_invariants _ _ _ _ E))));exact(reached_byte_order _ _ _ _ Reach)|reflexivity]]. }
intros r t Init E Flow.
destruct(Run root start r t(reached_root _ _)E)as(D&B);apply(Get t D B).
eapply(ProofBatch0063.QhC.YdiH root start Lift Same(proj1 mapped_start)allow Calls root Check start r t).
- constructor.
- exists start;repeat split;try reflexivity;try exact Init;apply mapped_start.
- exact E.
- exact Flow.
Qed.
End effect_proof.
Import QbMk QbN1 Qb81 QbP Qbs QaD QoF Qac.
Lemma YfyE {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first:mapped s ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->memaddrs t=memaddrs s ->be t=be s ->
(forall k,List.In k YiF ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->FLOOKUP(globals t)(Yag true)=FLOOKUP(globals s)(Yag true) ->
(forall a,w2n a+8<=scratchStart ->memory t a=memory s a) ->beacon_pair_step bs pl rows n bo arr tx log builder msg fence first s t.
Proof.
intros M Before After Dom Byte Keys Index Words buf cell dir floor packet stop ->IdxLo FloorLo owns G Pair.
pose proof(proj1 Pair)as(hp&_&_&_&H&A&Max&_).
refine(Yfxl s t bs pl rows n bo arr tx log buf cell dir msg fence first floor owns hp hp
M Pair H _ A(conj(N.le_refl _)Max)Before After IdxLo FloorLo _ _ _ _ _ Dom Byte _).
- unfold Yo;rewrite Keys by(cbn;tauto);exact H.
- left;left;left;unfold Ybq;right;right;right;left;right;split;reflexivity.
- apply Keys;cbn;tauto.
- apply Keys;cbn;tauto.
- apply Keys;cbn;tauto.
- intros[];[exact Index|apply Keys;cbn;tauto].
- intros a Bound _;apply Words;exact(N.le_trans _ _ _ Bound Max).
Qed.
Lemma YfyF {F}(x y z:state 64 F)bs pl rows n bo arr tx log builder msg fence first:let P:=beacon_pair_step bs pl rows n bo arr tx log builder msg fence first(F:=F)in
P x y ->P y z ->P x z.
Proof.
intros P A B buf cell dir floor packet stop E I L owns G Pair.
exact(B buf cell dir floor packet stop E I L(A buf cell dir floor packet stop E I L Pair)).
Qed.
Lemma YfyG {F}(x y:state 64 F)bs pl rows n bo arr tx log builder msg fence first:Yl y=Yl x ->beacon_pair_step bs pl rows n bo arr tx log builder msg fence first x y.
Proof.
intros Frame buf cell dir floor packet stop E I L owns G Pair.
exact(Yf1m x y bs pl rows n bo arr tx log buf cell dir msg fence first floor owns Frame Pair).
Qed.
End QbN2.
Module QbN3.
Import Base.
Import words.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import QPl QanQ QmO QT QtI QzE Qet Qj0 Qao Qac QN SiteTracker.
Open Scope N_scope.
Import string.
Import Ast.
Local Opaque evaluate Yh guestAst.
Definition YF4 f:=List.existsb(fun n=>bool_decide(f=n))
(List.map strlit["stack_pop";"u256_to_be32";"is_warm_storage_key";"charge_gas";"warm_storage_key"]).
Definition YfyH:=Yu0(strlit "v").
Definition YfyI:=Eval vm_compute in match first_mark_before_call YfyH(strlit "get_storage")
(Yi guestFn_op_sload)with Some p=>p|None=>Skip end.
Local Example before_storage_checked:contextual_prefix_check(fun _=>false)YfyH YF4(Yi guestFn_op_sload)=true.
Proof. vm_compute;reflexivity. Qed.
 
Theorem YfyJ {F}(h x:state 64 F)(P:state 64 F->Prop)site args:code h=Yh ->P(Yl h) ->YlF(Yi guestFn_op_sload)h P YF4 ->lreach(Yi guestFn_op_sload)h site x ->YN site(strlit "get_storage")args ->P(Yl x) /\site=YfyI.
Proof.
intros C Init Calls At Here.
destruct(Yyn YfyH(strlit "get_storage") (Yi guestFn_op_sload)YfyI h x site args eq_refl At Here)as(mid&Prefix&Rest).
pose proof(Ydtl _ h P(fun _=>false)YfyH YF4 _ _ _ _ C
ltac:(intros p Bad;discriminate)Calls Prefix before_storage_checked(lr0 _ _)Init)as Ready.
unfold YfyI in Rest.
apply YgU in Rest;destruct Rest as[[-> ->]|(b&ls&rt&v&u&_&_&_&_&Later)].
- split;[exact Ready|reflexivity].
- exfalso;refine(YmK _ _ _ _ _ _ _ Later Here);vm_compute;reflexivity.
Qed.
End QbN3.
Module QbN4.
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
Import QaA Qb91 Qb8q QGl Qsq QO9 Qr8 QaD Qd6 Qbb Qbs QaI QN Qaq Qas Qae Qcp.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Theorem YfyK {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first kbuf a(buf:word 64):Yao s bs pl rows n bo arr tx log builder msg fence first ->88<=w2n buf ->w2n buf+32<=w2n bs ->w2n bs+80<=w2n log ->w2n log<=w2n tx ->Yec9 s bs pl rows n bo arr tx log builder msg fence first kbuf a ->w2n a+8<=w2n buf \/w2n buf+32<=w2n a.
Proof.
intros(hp&old&fresh&warm&Layout)Low BsBuf Log Tx Fp.
change(Ygq s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm)in Layout.
pose proof Layout as(H&_&_&_&TxEnd&Fence&_&_&_&_&_&_&_&Group&_).
assert(Buf:YS bs pl rows n bo arr tx log builder fence first(n2w 88) (w2n bs+80-88)).
{ left;left;unfold Ybq;right;right;right;right;right;split;reflexivity. }
destruct Fp as[B|[T|[M|[J|(r&b&len&Row&Seg&Cell)]]]];unfold YB in*;try lia.
assert(Away:YV(n2w 88) (w2n bs+80-88)b len);[|unfold YV in Away;change(w2n(n2w 88:word 64))with 88 in Away;lia].
destruct Row as[(h&os&fs&ws&L&Lay&Ext&I)|[(h&off&Ptr&O&Field&Trunc)|(h&outer&peers&Dir&InRow)]].
- destruct(Ext h os fs ws Lay)as(G&_);exact(proj2(proj1 G r I)_ _ b len Buf Seg).
- unfold Yo in Ptr,H;rewrite H in Ptr;injection Ptr as<-.
pose proof(Y3M s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm off r Layout O Field Trunc)as I.
exact(proj2(proj1 Group r I)_ _ b len Buf Seg).
- destruct Dir as(_&_&_&_&_&_&_&_& (Outer&Bound&Rows&_) &_).
assert(Head:w2n log<=w2n(Yx r) /\YaP s h r).
{ destruct InRow as[->|I];[split;[lia|exact Outer]|destruct(Rows r I)as(R&_&B&_);split;[lia|exact R]]. }
destruct Head as(B& ((_&_&_&_&_&_&_&_&pos&z&ls&free&Lay&_) &_)).
destruct Lay as((K&Nend&Oend) &Key&KeyEnd&_).
unfold YV;change(w2n(n2w 88:word 64))with 88;left;destruct Seg as[(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]];lia.
Qed.
Theorem Y7n {F}(s t:state 64 F)bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L(buf:word 64):88<=w2n buf ->w2n buf+32<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->globals t=globals s ->memaddrs t=memaddrs s ->be t=be s ->YdH s t(w2n buf)32 ->Ybw s bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L ->Ybw t bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L.
Proof.
intros Low High Before After G D B W Rows.
pose proof Rows as(_& (_&_&_&_&_&RM&_&Ext&_) &_).
pose proof RM as(hp&old&fresh&warm&Lay).
pose proof Lay as(H&A&Max&_&_&_&_&_&_&_&_&Tx&_&Group&_).
assert(Keep:forall a,Yec9 s bs pl rows n bo arr tx log builder msg fence first kbuf a ->memory t a=memory s a).
{ intros a I;pose proof(YfyK s bs pl rows n bo arr tx log builder msg fence first kbuf a buf RM Low High Before ltac:(lia)I)as Away.
exact(W a Away). }
assert(Pt:Yo t hp)by(unfold Yo;now rewrite G).
destruct(YecB s t bs pl rows n bo arr tx log kbuf builder msg fence first hp hp H Pt A(conj(N.le_refl _)Max)D B Keep L ltac:(now rewrite G)ltac:(now rewrite G)RM Ext)as((top&old' &fresh' &warm' &New) &Et).
pose proof(Yc3 t hp top Pt(proj1 New))as E;subst top.
refine(Yf4P s t bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo hp hp old fresh warm old' fresh' warm' L
Rows Lay New(N.le_refl _)After D B _ _ _ Et _ _).
- intros;now rewrite G.
- intros a C;apply Keep;right;now left.
- intros a C;apply Keep;right;right;right;now left.
- intros off r I Slot Tr b len a Seg C.
pose proof(Yf5E s tx hp hp off r old fresh warm _ Tx Group I Slot Tr)as InR.
apply Keep;right;right;right;right;exists r,b,len;split;[|auto].
left;exists hp,old,fresh,warm,L;exact(conj Lay(conj Ext(in_or_app _ _ _(or_intror InR)))).
- intros r I b len a Seg C;apply Keep;right;right;right;right;exists r,b,len;split;[|auto].
left;exists hp,old,fresh,warm,L;exact(conj Lay(conj Ext(in_or_app _ _ _(or_introl I)))).
Qed.
End QbN4.
Module QbN5.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaA QgJ Qbd QY QZ QaH Qd6 Qa6 Qs4 Qb9 QaI QN Qaq Qas Qaz Qae Qbq QeQ Qcp Qad.
Open Scope N_scope.
Local Opaque evaluate Yh.
Lemma YfyL {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first addr(kb:word 64):Yao s bs pl rows n bo arr tx log builder msg fence first ->88<=w2n kb ->w2n kb+128<=w2n bs ->Yak bs tx ->globals t=globals s ->memaddrs t=memaddrs s ->be t=be s ->
(forall a,w2n a+8<=w2n Yz ->
(w2n a+8<=w2n kb \/w2n kb+32<=w2n a) ->
(w2n a+8<=w2n(YE bs) \/w2n(YE bs)+52<=w2n a) ->memory t a=memory s a) ->YeW s bs addr ->YeW t bs addr.
Proof.
intros(h&old&fresh&warm&Layout)K88 Fit(Lo&End)Gl Dom Byte W.
pose proof Layout as(H&Al&Lim&BsLo&TxLo&Fence&Msg&Hi&BG&TG&Block&Tx&Warm&Gr&ND&Bounds).
assert(Keep:forall hp q,Yo s hp ->Yan s bs 72(Yx q) ->YaP s hp q ->Yo t hp/\Yan t bs 72(Yx q) /\YaP t hp q).
{ intros hp q Ptr Slot Row.
assert(Mem:List.In YaF(block_rows++[YaF]))by(apply in_or_app;right;left;reflexivity).
destruct(Ybn s bs _ old YaF Block Mem)as(p&actual&z&Eo& ((_&Cell) &_)).
assert(Ia:List.In actual((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;left;rewrite Eo;apply in_elt).
destruct(proj1 Gr actual Ia)as(Ready&Away).
assert(q=actual)by(apply(Ya8 s hp h q actual(proj1 Row)Ready);pose proof(proj2 Slot);change(Yj s bs 72=Word(Yx actual))in Cell;congruence).
subst q;split;[unfold Yo;now rewrite Gl|split].
- split;[rewrite Dom;exact(proj1 Slot)|unfold Yj;rewrite W;[exact(proj2 Slot)| | |]].
all:rewrite Yq by(pose proof(w2n_lt tx);lia);lia.
- apply(Yeq s t hp actual Row Dom Byte).
intros b len a Seg Point.
pose proof(Ytc s bs pl rows n bo arr tx log builder msg fence first h old fresh warm Layout a(or_intror(or_intror(or_intror(ex_intro _ actual(ex_intro _ b(ex_intro _ len(conj Ia(conj Seg Point)))))))))as Below.
assert(Early:YS bs pl rows n bo arr tx log builder fence first(n2w 88)(w2n bs+80-88))by(left;left;right;right;right;right;right;split;reflexivity).
pose proof(Away _ _ _ _ Early Seg)as Before.
specialize(Away _ _ b len(or_introl(active_key_region bs pl rows n bo arr tx log builder))Seg).
unfold YB,YV in*;change(w2n(n2w 88:word 64))with 88 in Before;apply W;lia. }
intros[((hp&q&P&S&Tr&Size) &Low&High)|(hp&q&P&S&Tr&Size&Pos)];destruct(Keep hp q P S Tr)as(Pt&St&Tt).
- left;split;[exists hp,q;auto|auto].
- right;exists hp,q;auto 7.
Qed.
End QbN5.
Module QbN6.
Import QUe.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import panLang.
Import Qjp QbMi QbN4 Qb8p QOZ QbMh Qwc QbN5 QbN0 Qar QY Qr8 QZ QaD QQ Qvv Qa6 QmA Qbb Qs4 QN Qaz Qea Qad.
Open Scope N_scope.
Import extra.
Local Opaque evaluate Yh guestAst.
Section Getter.
Context {F:Type}(head:state 64 F)(bs pl rows n bo arr tx log buf cell dir msg fence first:word 64)(floor:N)(packet stop:word 64).
Let G:=Ybr head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop.
Lemma YfyM(s t:state 64 F)(kb:word 64):mapped s ->G s ->w2n pl+64<=w2n bs ->FLOOKUP(globals head)Yef=Some(ValWord kb) ->88<=w2n kb ->w2n kb+32<=w2n pl ->w2n bs+80<=w2n log ->w2n log<=w2n tx ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->globals t=globals s ->memaddrs t=memaddrs s ->be t=be s ->YdH s t(w2n kb)32 ->G t.
Proof.
intros M Before PL KH Lo Hi BeforeLog L O BA Low Glo D B W.
pose proof Before as(Pair& (Warm&Fields) &Early).
pose proof(Yj0 bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop head s Before)as RM.
pose proof RM as(hp&os&fs&ws&H&A&Max&BT&TF&FM&MF&FH&_).
split.
- refine(Yf4N s t bs pl rows n bo arr tx log buf cell dir msg fence first floor _ kb 32
M Pair RM Low ltac:(lia)L ltac:(lia)ltac:(left;lia)_ Glo D B W).
exists(n2w 88),(w2n bs+80-88);split;[left;left;right;right;right;right;right;split;reflexivity|change(w2n(n2w 88:word 64))with 88;lia].
- pose proof(w2n_lt hp);pose proof(w2n_lt arr);split.
+split.
*apply(Yrv s t msg ltac:(lia));[intros a[Start Limit];apply W;lia|exact Warm].
*apply(YhK s t tx Fields);intros spec I;pose proof(YCz spec I).
unfold Yj;apply W;rewrite Yq by lia;lia.
+intros a E;rewrite<-(Early a E);apply W.
destruct E as[[<-|[<-|[<-|[<-|[]]]]]|[_[_[_[[_ Key]_]]]]];try rewrite Yq by lia;try lia.
specialize(Key kb KH);lia.
Qed.
 
Lemma YfyN(x y:state 64 F)prior kbuf address lo items(kb:word 64):let builder:=BuilderKeyBuffer buf in
let R:=fun s=>Ybw s bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items in
mapped x ->G x ->R x ->FLOOKUP(globals head)Yef=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n pl ->Yak bs tx ->w2n pl+64<=w2n bs ->w2n(YE bs)+64<=w2n log ->w2n log+YJ<=w2n tx ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->globals y=globals x ->memaddrs y=memaddrs x ->be y=be x ->
((forall a,w2n a+8<=w2n Yz ->memory y a=memory x a) \/YdH x y(w2n kb)32 \/YdH x y(w2n(YE bs))52) ->G y/\R y/\
(forall addr,YeW x bs addr ->YeW y bs addr) /\
forall ws cache,YbG x ws cache kb bs pl rows n bo arr tx log builder msg fence first ->YbG y ws cache kb bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros builder R M Gx Rx KH K88 Kpl Order PL Gap After O BA Low Gl D B Foot.
pose proof(proj1 Order)as BL.
assert(Before:w2n bs+80<=w2n log)by lia.
assert(W:forall a,w2n a+8<=w2n Yz ->(w2n a+8<=w2n kb \/w2n kb+32<=w2n a) ->
(w2n a+8<=w2n(YE bs) \/w2n(YE bs)+52<=w2n a) ->memory y a=memory x a).
{ intros a A K S;destruct Foot as[H|[H|H]];[exact(H a A)|exact(H a K)|exact(H a S)]. }
assert(Base:G y/\R y).
{ destruct Foot as[H|[H|H]];split.
- exact(YNB head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x y M(conj Gl(conj D(conj B H)))Gx).
- exact(Yyr x y bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After(conj Gl(conj D(conj B H)))Rx).
- exact(YfyM x y kb M Gx PL KH K88 ltac:(lia)Before ltac:(lia)O BA Low Gl D B H).
- exact(Y7n x y bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items kb K88 ltac:(lia)Before After Gl D B H Rx).
- exact(YX0 head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x y M Gx PL BL Gap ltac:(lia)O BA Low Gl D B H).
- exact(YDw x y bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items BL Gap After Gl D B H Rx). }
split;[exact(proj1 Base)|split;[exact(proj2 Base)|split]].
- intros addr;exact(YfyL x y bs pl rows n bo arr tx log builder msg fence first addr kb(Yj0 bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop head x Gx)K88 ltac:(lia)Order Gl D B W).
- intros ws cache C;exact(Yfaq x y ws cache kb bs pl rows n bo arr tx log builder msg fence first C K88 ltac:(lia)Order Gl D B W).
Qed.
End Getter.
End QbN6.
Module QbN7.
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
Import QaA Qb8q Qb8H Qbd QSn Qadd QcK QY QT QU Qsq Qp2 QQ Qb9 Qade Qoy QI9 Qb8E Qbh QaI QaR QN Qaq Qas QnQ QaQ QuY Qae Qa3 Qbq QaW Qcp.
Open Scope N_scope.
Local Abbreviation setter:= (Yi guestFn_htab_set).
Local Opaque evaluate Yh guestAst.
 
Definition warm_binding {F}(s:state 64 F)msg r:Prop:=Yj s msg 152=Word(Yx r) \/Yj s msg 160=Word(Yx r).
Lemma YfyO {F}(s:state 64 F)msg r:warm_binding s msg r ->exists spec,List.In spec message_access_rows/\Yj s msg(record_offset spec)=Word(Yx r).
Proof.
intros[A|K].
- exists(Build_record_table 152 20 24 4);split;[now left|exact A].
- exists(Build_record_table 160 52 56 4);split;[right;now left|exact K].
Qed.
 
Import Qme QFF.
Definition YfyP r hp key:=YJX(Yx r)(array_order(table_arrays_at r))(YcX(table_arrays_at r))key hp(Yau r) \/YoU(Yx r)hp(array_keys(table_arrays_at r))(array_nodes(table_arrays_at r))
(array_order(table_arrays_at r))(YcX(table_arrays_at r))(table_stride r)key(Yau r).
Theorem YfyQ {F}(s t:state 64 F)bs tx msg fence first r hp key value ret(owns:word 64->N->Prop):owns bs 80 ->owns tx 72 ->owns fence(w2n first-w2n fence) ->mapped s ->Y7 s bs tx msg fence first owns ->warm_binding s msg r ->YaP s hp r ->Yo s hp ->YfyP r hp key ->Ya s(strlit "t")(Yx r) ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(setter,s)=(Some(panSem.Return ret),t) ->Y7 t bs tx msg fence first owns/\
(forall b len a,owns b len ->YB b len a ->memory t a=memory s a) /\
Yf4O s t tx hp/\exists top,Yo t top/\w2n hp<=w2n top.
Proof.
intros BsOwn TxOwn FenceOwn M(h0&old&fresh&warm&Ptr&A&Max&BL&TL&MF&Fst&Limit&Bs&Ts&Block&Tx&Warm&Gr&ND&Bounds)Slot Row H Q ArgD Key Val Run.
pose proof(Yc3 s hp h0 H Ptr)as E;subst h0.
destruct(YfyO s msg r Slot)as(spec&Member&AtSlot).
destruct(Ybn s msg _ _ spec Warm Member)as(pre&target&post&WarmEq& ((_&Dptr) &_)).
rewrite AtSlot in Dptr;injection Dptr as Di.
set(front:=(old++fresh)++pre).
assert(Eq:(old++fresh)++warm=front++target::post)by(unfold front;rewrite WarmEq;repeat rewrite<-app_assoc;reflexivity).
assert(Iw:List.In target warm)by(rewrite WarmEq;apply in_elt).
assert(It:List.In target((old++fresh)++warm))by(apply in_or_app;now right).
assert(target=r)by exact(Ya8 s hp hp target r(proj1(proj1 Gr target It))(proj1 Row)(eq_sym Di)).
subst target.
pose proof(Ykr s t hp r key value ret(proj1 Row)H Max M ArgD Key Val Run)as Keep.
assert(Mutable:Yf4O s t tx hp).
{ intros off q I SlotQ Tr b len a Seg Cell.
destruct(YWG off I)as(specQ&InSpec&Mut&E);subst off.
destruct(Ybn s tx tx_rows fresh specQ Tx InSpec)as(preR&row&postR&Parts& (Sq&_)).
assert(Iq:List.In row(old++fresh))by(apply in_or_app;right;rewrite Parts;apply in_elt).
assert(Im:List.In row((old++fresh)++warm))by(apply in_or_app;now left).
assert(row=q)by(apply(Ya8 s hp hp row q(proj1(proj1 Gr row Im))(proj1 Tr));pose proof(proj2 Sq);congruence).
subst row.
assert(Ne:Yx r<>Yx q)by(intro Bad;exact(Yf2W(old++fresh)warm q r ND Iq Iw(eq_sym Bad))).
pose proof(proj2 Gr r q It Im Ne)as Peer.
destruct(proj1 Tr)as(Base&_&Str&Rep).
destruct(Ycw s hp _ _ _ _ Rep Base Str b len Seg)as(Low&Size&End).
exact(Keep b len a Low Size End(proj1(Yfk _ _)Peer b len Seg)Cell). }
rewrite Eq in Gr,ND.
destruct(YoX s t hp ret M H A Max Run)as(_&top&P&Al&Span).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
assert(Next:exists arrays,Yc1 t top owns(front++YdD r arrays::post) /\
forall b len a,owns b len ->YB b len a ->memory t a=memory s a).
{ assert(Cases:YaP t hp r \/exists nodes order stop,Yo t stop/\aligned 3 stop/\YaP t stop(relocated_row r hp nodes order)).
{ destruct Q as[Regular|Resident].
- exact(YdGH s t hp r key(Word value)ret Row H A Max Regular M ArgD Key Val Run).
- exact(YeKl s t hp r key value ret Row H A Max Resident M ArgD Key Val Run). }
destruct Cases
as[Same|(ns&ord&stop&Ps&_&Grown)].
- exists(table_arrays_at r);replace(YdD r(table_arrays_at r))with r by(destruct r;reflexivity).
pose proof(YqT _ _ _ _ Same(proj1 Span))as New.
exact(YdFt s t hp top owns front r post Gr ND(proj1 Span)Bounds Dom Byte(fun b n a Bound=>Keep b n a(proj1 Bound)(proj1(proj2 Bound))(proj2(proj2 Bound))) (proj2(proj2(proj2(proj1 New))))).
- pose proof(Yc3 t top stop P Ps)as E;subst stop.
exists(table_arrays_at(relocated_row r hp ns ord)).
exact(YdFv s t hp top owns front r post ns ord Gr ND(proj1 Span)Bounds Dom Byte(fun b n a Bound=>Keep b n a(proj1 Bound)(proj1(proj2 Bound))(proj2(proj2 Bound))) (proj1 Grown)). }
destruct Next as(arrays&Group&W).
split;[|split;[exact W|split;[exact Mutable|exists top;exact(conj P(proj1 Span))]]].
pose proof(YB9 s t ret M Run)as Gl.
exists top,old,fresh,(pre++YdD r arrays::post).
split;[exact P|split;[exact Al|split;[lia|split;[exact BL|split;[exact TL|split;[exact MF|split;[exact Fst|split;[lia|]]]]]]]].
split;[rewrite Gl by(cbn;tauto);exact Bs|split;[rewrite Gl by(cbn;tauto);exact Ts|]].
split.
- apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x C;apply(W bs 80 x);[exact BsOwn|exact C]]|exact Block].
intros row I;apply in_app_or in I as[I|[<-|[]]];[exact(YiG _ _ block_rows_checked _ I)|reflexivity].
- split.
+apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x C;apply(W tx 72 x);[exact TxOwn|exact C]]|exact Tx].
intros row I;unfold tx_rows in I;cbn[List.In]in I;repeat destruct I as[<-|I];try contradiction;reflexivity|| (vm_compute;discriminate).
+split.
*apply(YUA t msg _ pre r post arrays);rewrite<-WarmEq.
apply(transfer_table_bindings s t msg _ _ 176 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x[L U];apply(W fence(w2n first-w2n fence)x);[exact FenceOwn|unfold YB;lia]]|exact Warm].
intros row[<-|[<-|[]]];vm_compute;discriminate.
*replace((old++fresh)++(pre++YdD r arrays::post))with(front++YdD r arrays::post)by(unfold front;repeat rewrite<-app_assoc;reflexivity).
split;[exact Group|split;[rewrite map_app in ND|-*;exact ND|intros b len O;specialize(Bounds b len O);lia]].
Qed.
Theorem YfyR {F}(s t:state 64 F)bs tx msg fence first r hp key value ret(owns:word 64->N->Prop):owns bs 80 ->owns tx 72 ->owns fence(w2n first-w2n fence) ->mapped s ->Y7 s bs tx msg fence first owns ->warm_binding s msg r ->YaP s hp r ->Yo s hp ->YJX(Yx r)(array_order(table_arrays_at r))(YcX(table_arrays_at r))key hp(Yau r) ->Ya s(strlit "t")(Yx r) ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(setter,s)=(Some(panSem.Return ret),t) ->Y7 t bs tx msg fence first owns/\
(forall b len a,owns b len ->YB b len a ->memory t a=memory s a) /\
Yf4O s t tx hp/\exists top,Yo t top/\w2n hp<=w2n top.
Proof.
intros B T F0 M Tables Slot Row H Q ArgD Key Val Run.
exact(YfyQ s t bs tx msg fence first r hp key value ret owns B T F0 M Tables Slot Row H(or_introl Q)ArgD Key Val Run).
Qed.
End QbN7.
Module QbN8.
Import Qb88 Qb87 Qb86 Qan.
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
Import QaA QbA Qb8p Qwc QbN7 Qbd QbP Qar QcK QY QT Qa2 QU QbF Qsq QZ QQ QmA Qw5 Qa9 Qbs Qb9 Qby Qoy Qb8E Qbh QaI QN Qaq Qas QyD QuY QfJ Qae Qa3 Qea Qbq QaW Qcp Qcj QIk.
Open Scope N_scope.
Local Opaque Yh evaluate.
Theorem YfyS {F}(head s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first r hp key value ret:let G:=Ybr head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
mapped s ->G s ->w2n bs+80<=w2n log ->w2n log<=floor ->w2n log<=w2n arr+128 ->w2n log<=w2n tx ->warm_binding s msg r ->YaP s hp r ->Yo s hp ->YJX(Yx r)(array_order(table_arrays_at r))(YcX(table_arrays_at r))key hp(Yau r) ->Ya s(strlit "t")(Yx r) ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(Yi guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->G t.
Proof.
intros G M(Pair& (Warm0&Fields) &Old)BL DirLo IxLo TxLo Slot Tr Hs Q T K V Run.
set(owns:=Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop)in*.
assert(Cover:forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len)by(intros;now left).
assert(BsO:owns bs 80)by(apply Cover;left;left;left;auto).
assert(TxO:owns tx 72)by(apply Cover;left;right;auto).
assert(FenceO:owns fence(w2n first-w2n fence))by(apply Cover;right;auto).
destruct(YfyR s t bs tx msg fence first r hp key value ret owns BsO TxO FenceO M(proj1 Pair)Slot Tr Hs Q T K V Run)as(Post&Words&_&top&Hst&Grow).
pose proof Pair as((h0&old&fresh&warm&Ptr&A&Lim&BsTx&TxEnd&FM&MF&FH&Bs&Ts&L1&L2&L3&GrL&ND&Bounds) &Cat&P&h&st&H&Nx&Rst&Upper).
assert(h0=hp)by exact(Yc3 s hp h0 Hs Ptr);subst h0.
pose proof(w2n_lt hp)as Hdim.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Be&_).
assert(Names:forall flag,FLOOKUP(globals t)(Yag flag)=FLOOKUP(globals s)(Yag flag)).
{ intros flag;exact(YbI(Yag flag)_(Ybx _ 10)(Yi guestFn_htab_set)ltac:(destruct flag;vm_compute;reflexivity)s t _(proj1 M)Run). }
pose proof(YbI(strlit "bal_accounts")_(Ybx _ 10)(Yi guestFn_htab_set)ltac:(vm_compute;reflexivity)s t _(proj1 M)Run)as Ac.
pose proof(Ykr s t hp r key value ret(proj1 Tr)Hs Lim M T K V Run)as Keep.
assert(Ir:List.In r warm).
{ destruct(YfyO s msg r Slot)as(spec&Member&AtSlot).
destruct(Ybn s msg _ _ spec L3 Member)as(pre&item&post&Eq& ((_&Dptr) &_)).
rewrite AtSlot in Dptr;injection Dptr as Di.
assert(I:List.In item warm)by(rewrite Eq;apply in_elt).
assert(item=r)by exact(Ya8 s hp hp item r(proj1(proj1 GrL item(in_or_app _ _ _(or_intror I))))(proj1 Tr)(eq_sym Di)).
congruence. }
assert(Early:forall a,w2n log<=w2n a ->w2n a+8<=w2n fence ->memory t a=memory s a).
{ pose proof(YGN s msg warm L3(proj1 Warm0)(proj2 Warm0)r Ir)as Low.
pose proof(Bounds bs 80 BsO).
intros a L U;apply(Keep bs(w2n fence-w2n bs)a);try lia;[|unfold YB;lia].
apply(proj1(Yfk(fun b len=>b=bs/\len=w2n fence-w2n bs)r));[|split;reflexivity].
intros b len c k0[-> ->]Seg;pose proof(Ypx s hp r c k0(proj1 Tr)Seg);unfold YV;lia. }
assert(Ready:forall q,List.In q(old++fresh) ->Ybd s hp q)by(intros q I;exact(proj1(proj1 GrL q(in_or_app _ _ _(or_introl I))))).
assert(Bt:List.Forall2(YaR t bs)(block_rows++[YaF])old).
{ apply(transfer_table_bindings s t bs _ _ 80 ltac:(lia));[|exact(conj Dom(fun a=>Words bs 80 a BsO))|exact L1].
intros row I;apply in_app_or in I as[I|[<-|[]]];[exact(YiG _ _ block_rows_checked _ I)|reflexivity]. }
assert(Tt:List.Forall2(YaR t tx)tx_rows fresh).
{ apply(transfer_table_bindings s t tx _ _ 72 ltac:(lia));[|exact(conj Dom(fun a=>Words tx 72 a TxO))|exact L2].
intros row I;unfold tx_rows in I;cbn[List.In]in I;repeat destruct I as[<-|I];try contradiction;reflexivity|| (vm_compute;discriminate). }
assert(Peers:forall q,List.In q(old++fresh) ->forall b len a,YZ q b len ->YB b len a ->memory t a=memory s a).
{ intros q I b len a Seg C.
pose proof(Yf2W _ _ q r ND I Ir)as Ne.
pose proof(proj2 GrL r q(in_or_app _ _ _(or_intror Ir))(in_or_app _ _ _(or_introl I)) (not_eq_sym Ne))as Peer.
destruct(Ready q I)as(Base&_&Str&Rep).
destruct(Ycw s hp _ _ _ _ Rep Base Str b len Seg)as(Low&Size&End).
exact(Keep b len a Low Size End(proj1(Yfk _ _)Peer b len Seg)C). }
split.
2:{ split.
+split.
*apply(Yrv s t msg ltac:(lia));[|exact Warm0].
intros x CellX;apply(Words fence(w2n first-w2n fence));[apply Cover;right;auto|unfold YB in*;lia].
*apply(YhK s t tx Fields).
intros q J;pose proof(Yf1g q J);unfold Yj;apply(Words tx 72);[apply Cover;left;right;auto|].
unfold YB;rewrite Yq by lia;lia.
+intros x E.
assert(C:forall b len,Ybq bs pl rows n log bo arr(BuilderKeyBuffer buf)tx b len ->owns b len)by(intros b len Reg;apply Cover;left;left;exact Reg).
pose proof(Bounds pl 64(C pl 64 ltac:(right;left;auto)))as Ppl.
pose proof(Bounds bo 72(C bo 72 ltac:(right;right;right;left;left;right;left;auto)))as Bo.
destruct(Yf2B head bs pl rows n log bo arr(BuilderKeyBuffer buf)tx x ltac:(lia)ltac:(lia)E)as(b&len&Rg&Within).
exact(eq_trans(Words b len x(C b len Rg)Within)(Old x E)).
}
split;[exact Post|split].
- exact(Yf4K s t bs pl rows n bo arr tx log buf cell dir floor(w2n fence)hp top old fresh M Cat Hs Hst Grow ltac:(lia)BsTx Ac(Names false)Dom Be DirLo IxLo TxLo Bt Early TxEnd L1 L2 Ready Peers).
- assert(h=hp)by(unfold Yo in H,Hs;rewrite Hs in H;now injection H);subst h.
pose proof(proj1(P hp old fresh st Hs L1 L2 Ready Nx Rst))as Start.
assert(RstV:YaB t top st).
{ destruct Rst as(L&W&Wide&Live).
split;[exact L|split;[exact W|split;[exact Wide|]]].
apply(YfL s t hp top _ _ _(table_lanes st)_ Live Grow W eq_refl Dom Be).
intros b len a Seg C;destruct(Yde s hp st b len(conj L(conj W(conj Wide Live)))Seg);specialize(Upper b len Seg);unfold YB in C;apply Early;lia. }
split;[|exists top,st;rewrite Names;exact(conj Hst(conj Nx(conj RstV Upper)))].
intros hp' old' fresh' ix H' B' T' R' G' I'.
assert(ix=st)by(apply(Ya8 t hp' top ix st(YaQ t hp' ix I')(YaQ t top st RstV));rewrite Names,Nx in G';now injection G').
subst ix.
assert(Rv:forall q,List.In q(old++fresh) ->Ybd t top q).
{ intros q I;exact(proj1(proj1(YkI s t hp top owns(old++fresh)
(YA2 s hp owns _ _(fun x J=>in_or_app _ _ _(or_introl J))GrL)Grow Dom Be(fun x b len a J=>Peers x J b len a))q I)). }
assert(old'=old)by(apply(YsJ t hp' top bs _ old' old B' Bt);intros q I;[apply R'|apply Rv];apply in_or_app;now left).
assert(fresh'=fresh)by(apply(YsJ t hp' top tx _ fresh' fresh T' Tt);intros q I;[apply R'|apply Rv];apply in_or_app;now right).
subst old' fresh';exact(P hp old fresh st Hs L1 L2 Ready Nx Rst).
Qed.
End QbN8.
Module QbN9.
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
Import QaA Qb8m Qb8q QbN7 QY QT Qa2 QU QsD Qsq Qr8 QaD QkZ QQ Qg2 Qb8E QN Qaq Qas QuY Qae Qa3 Qcp.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Lemma YfyT {F}(s t:state 64 F)r:panSem.code s=Yh ->evaluate(Yi guestFn_htab_set,s)=(r,t) ->forall key,List.In key[journal_key;strlit "journal";strlit "journal_cap"] ->FLOOKUP(globals t)key=FLOOKUP(globals s)key.
Proof.
intros C Run key K.
exact(YbI _ _(@YmU F key) (Yi guestFn_htab_set)ltac:(destruct K as[<-|[<-|[<-|[]]]];vm_compute;reflexivity)s t r C Run).
Qed.
Lemma YfyU {F}(s t:state 64 F)bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L r hp key value ret:mapped s ->w2n log+YJ<=w2n tx ->Ybw s bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L ->warm_binding s msg r ->YaP s hp r ->Yo s hp ->YfyP r hp key ->Ya s(strlit "t")(Yx r) ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(Yi guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->Ybw t bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L.
Proof.
intros M After Rows Slot Tr H Q T K V Run.
pose proof Rows as(_& (_&_&_&_&_&RM&_&Ext&_) &_).
pose proof(Yf46 s bs pl rows n bo arr tx log builder msg fence first L RM Ext)as Tables.
set(O:=YGq(YS bs pl rows n bo arr tx log builder fence first)L).
assert(BsR:O bs 80)by(left;left;left;left;split;reflexivity).
assert(TxR:O tx 72)by(left;left;right;split;reflexivity).
assert(MsgR:O fence(w2n first-w2n fence))by(left;right;split;reflexivity).
destruct(YfyQ s t bs tx msg fence first r hp key value ret O BsR TxR MsgR M Tables Slot Tr H Q T K V Run)as(Own&Keep&Mutable&stop&Ptr&Grow).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&B&_).
assert(Inner:forall q b len a,List.In q L ->YZ q b len ->YB b len a ->memory t a=memory s a).
{ intros q b len a I Seg Cell;apply(Keep b len a);[right;exists q;auto|exact Cell]. }
pose proof(Yf47 s t bs pl rows n bo arr tx log builder msg fence first L hp stop RM Ext H Ptr Grow Dom B Inner Own)as Et.
destruct RM as(h&old&fresh&warm&Lay).
pose proof(Yc3 s hp h H(proj1 Lay))as E;subst h.
destruct Own as(top&old' &fresh' &warm' &Pt&Al&Hi&BT&TF&FM&MF&Fh&Bs&Ts&Bl&Tl&Wl&Gr&ND&Bounds).
pose proof(Yc3 t stop top Ptr Pt)as E;subst top.
pose proof Lay as(_&_&_&_&_&_&_&_&Bs0&Ts0&_).
refine(Yf4P s t bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo hp stop old fresh warm old' fresh' warm' L
Rows Lay _ Grow After Dom B _ _ _ Et Mutable _).
- refine(conj Pt(conj Al(conj Hi(conj BT(conj TF(conj FM(conj MF(conj Fh(conj Bs(conj Ts(conj Bl(conj Tl(conj Wl(conj _(conj ND _))))))))))))))).
+exact(Yf2S t stop _ O _(fun b len Own=>or_introl Own)Gr).
+intros b len Own;exact(Bounds b len(or_introl Own)).
- intros name I;destruct I as[<-|[<-|[<-|[<-|[<-|[]]]]]];try congruence;apply(YfyT s t _(proj1 M)Run);cbn;auto.
- intros a Cell;exact(Keep tx 72 a TxR Cell).
- intros a Cell;apply(Keep log YJ a);[left;left;left;right;right;right;left;right;split;reflexivity|exact Cell].
- intros q I b len a;exact(Inner q b len a I).
Qed.
Lemma YfyV {F}(s t:state 64 F)bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L r hp key value ret:mapped s ->w2n log+YJ<=w2n tx ->Ybw s bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L ->warm_binding s msg r ->YaP s hp r ->Yo s hp ->YJX(Yx r)(array_order(table_arrays_at r))(YcX(table_arrays_at r))key hp(Yau r) ->Ya s(strlit "t")(Yx r) ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(Yi guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->Ybw t bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L.
Proof.
intros M After Rows Slot Tr H Q T K V Run.
exact(YfyU s t bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L r hp key value ret
M After Rows Slot Tr H(or_introl Q)T K V Run).
Qed.
End QbN9.
Module QbNA.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qbd QY QT QU QO4 QaH Qd6 QQ Qs4 Qb9 Qb8E QaI QN Qas Qbq Qaio Qcp.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Lemma YfyW {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first addr hp old fresh warm r key value ret:Ygq s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ->List.In r warm ->YeW s bs addr ->mapped s ->Ya s(strlit "t")(Yx r) ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(Yi guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->YeW t bs addr.
Proof.
intros Lay I Key M T K V Run.
pose proof Lay as(H&_&_&_&_&_&_&_&_&_&Block&_&_&Gr&ND&_).
assert(RM:Yao s bs pl rows n bo arr tx log builder msg fence first)by(exists hp,old,fresh,warm;exact Lay).
assert(Ir:List.In r((old++fresh)++warm))by(apply in_or_app;now right).
destruct(proj1 Gr r Ir)as(R&Apart).
assert(Peer:forall q,YaP s hp q ->Yan s bs 72(Yx q) ->Yaw(YZ q)r).
{ intros q Row Slot.
assert(Mem:List.In YaF(block_rows++[YaF]))by(apply in_or_app;right;now left).
destruct(Ybn s bs _ old YaF Block Mem)as(p&actual&z&Eo& ((_&Cell) &_)).
assert(Io:List.In actual(old++fresh))by(apply in_or_app;left;rewrite Eo;apply in_elt).
assert(Ia:List.In actual((old++fresh)++warm))by(apply in_or_app;now left).
assert(q=actual)by(apply(Ya8 s hp hp q actual(proj1 Row)(proj1(proj1 Gr actual Ia)));pose proof(proj2 Slot);change(Yj s bs 72=Word(Yx actual))in Cell;congruence).
subst q;apply(proj2 Gr r actual Ir Ia);intro Eq;exact(Yf2W _ _ _ _ ND Io I(eq_sym Eq)). }
destruct Key as[(Idx&Lo&Hi)|Heap].
- left;split;[|auto].
exact(YdcM s t bs pl rows n bo arr tx log builder msg fence first hp r key value ret RM Idx H R Apart Peer M T K V Run).
- right;exact(YdcP s t bs pl rows n bo arr tx log builder msg fence first addr hp r key value ret RM Heap H R Apart Peer M T K V Run).
Qed.
End QbNA.
Module QbNB.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qeb QgJ Qbd QY QU QZ QO4 QaH QQ Qa6 Qbb Qs4 Qgl Qac Qb9 QaI QN Qaq Qas Qaz QaQ Qae Qbq QXJ QaW QeQ Qcp.
Open Scope N_scope.
Local Opaque evaluate Yh.
 
Lemma YfyX {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first addr:Yao s bs pl rows n bo arr tx log builder msg fence first ->Yak bs tx ->globals t=globals s ->memaddrs t=memaddrs s ->be t=be s ->YdH s t(w2n(YE bs))52 ->YeW s bs addr ->YeW t bs addr.
Proof.
intros(h&old&fresh&warm&H&Al&Lim&BsLo&TxLo&Fence&Msg&Hi&BG&TG&Block&Tx&Warm&Gr&ND&Bounds)
(Lo&End)Gl Dom Byte W.
assert(Keep:forall hp q,Yo s hp ->Yan s bs 72(Yx q) ->YaP s hp q ->Yo t hp/\Yan t bs 72(Yx q) /\YaP t hp q).
{ intros hp q Ptr Slot Row.
assert(Mem:List.In YaF(block_rows++[YaF]))by(apply in_or_app;right;left;reflexivity).
destruct(Ybn s bs _ old YaF Block Mem)as(p&actual&z&Eo& ((_&Cell) &_)).
assert(Ia:List.In actual((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;left;rewrite Eo;apply in_elt).
destruct(proj1 Gr actual Ia)as(Ready&Away).
assert(q=actual)by(apply(Ya8 s hp h q actual(proj1 Row)Ready);pose proof(proj2 Slot);change(Yj s bs 72=Word(Yx actual))in Cell;congruence).
subst q;split;[unfold Yo;now rewrite Gl|split].
- split;[rewrite Dom;exact(proj1 Slot)|unfold Yj;rewrite W;[exact(proj2 Slot)|]].
left;rewrite Yq by(pose proof(w2n_lt tx);lia);lia.
- apply(Yeq s t hp actual Row Dom Byte).
intros b len a Seg[L U].
specialize(Away _ _ b len(or_introl(active_key_region bs pl rows n bo arr tx log builder))Seg).
unfold YV in Away;apply W;lia. }
intros[((hp&q&P&S&Tr&Size) &Low&High)|(hp&q&P&S&Tr&Size&Pos)];destruct(Keep hp q P S Tr)as(Pt&St&Tt).
- left;split;[exists hp,q;auto|auto].
- right;exists hp,q;auto 7.
Qed.
Lemma YfyY {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first addr key:Yao s bs pl rows n bo arr tx log builder msg fence first ->YeW s bs addr ->mapped s ->Ya s(strlit "k")key ->evaluate(YdZ 24 "k",s)=(None,t) ->YeW t bs addr.
Proof.
intros G C M Key Run.
set(row:=Build_record_table 24 52 56 32).
assert(Member:List.In row tx_rows)by(unfold row,tx_rows;cbn[List.In];tauto).
destruct C as[(Linked&Lo&Hi)|C].
- left;split;[|auto].
exact(Y6K s t bs pl rows n bo arr tx log builder msg fence first row "k" key G Linked Member M Key Run).
- right.
pose proof G as(hp&old&fresh&warm&H&Al&Lim&BsLo&TxLo&Fence&Msg&Hi&BG&TG&Block&Tx&Warm&Group&ND&Bounds).
destruct(Ybn s tx tx_rows fresh row Tx Member)as(pre&item&post&_& (Slot&_)).
destruct(Ylk s t(record_offset row) "k" tx(Yx item)key(proj1 M)TG Slot Key Run)as(en&fin&rv&T&K&V&Entry&Body&Exit).
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact M).
assert(SlotE:Yj en tx(record_offset row)=Word(Yx item))by(change(Yj(Yl en)tx(record_offset row)=Word(Yx item));rewrite Entry;exact(proj2 Slot)).
apply(YDY fin t _ _ Exit).
exact(YdcQ en fin bs pl rows n bo arr tx log builder msg fence first addr row _ key(n2w 1)rv(Ycm s en _ _ _ _ _ _ _ _ _ _ _ _ Entry G)(YDY s en _ _ Entry C)Member SlotE Me T K V Body).
Qed.
End QbNB.
Module QbNC.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import panLang.
Import Qeb QaA Qbe QaB QlS QcI QGo Q0x Qjp QY QT QU Qbc QdI Qbg QMS Qr1 Qd6 QQ QcH Qa6 QgH Qbb Qaw Qab QbB Qac Qah Q5O Q0O QN Qaq Qas Qaz QaQ Qae Qam QaW Qcp Qad.
Open Scope N_scope.
Import extra.
Local Opaque evaluate Yh guestAst.
Lemma YfyZ {F}(s t:state 64 F)ws row kb bs pl rows n bo arr tx log builder msg fence first:Yy t=Yy s ->memaddrs t=memaddrs s ->be t=be s ->YbG s ws row kb bs pl rows n bo arr tx log builder msg fence first ->YbG t ws row kb bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros Eq D B;refine(YxV ws row kb bs pl rows n bo arr tx log builder msg fence first s t _ _ D B _).
- intros k _;now rewrite(f_equal snd Eq:globals t=globals s).
- now rewrite(f_equal snd Eq:globals t=globals s).
- intros q _;now rewrite(f_equal fst Eq:memory t=memory s).
Qed.
Lemma Y2T {F}(x y:state 64 F)ws item kb bs pl rows n bo arr tx log builder msg fence first:YbG x ws item kb bs pl rows n bo arr tx log builder msg fence first ->Yak bs tx ->globals y=globals x ->memaddrs y=memaddrs x ->be y=be x ->YdH x y(w2n(YE bs))52 ->YbG y ws item kb bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros((h&H&A&Cap&Low&Ready) &Clear&Gap&hp&old&fresh&warm&Layout&Sep)
(Lo&Hi)G D B W.
split.
- exists h;split;[unfold Yo;rewrite G;exact H|].
split;[exact A|split;[exact Cap|split;[exact Low|]]].
refine(Yiz x y h h ws item Ready(N.le_refl _)ltac:(now rewrite G)D B _).
intros b len a R C;specialize(Clear b len R);unfold YB,YV in*;apply W;lia.
- split;[exact Clear|split;[exact Gap|]].
exists hp,old,fresh,warm;split;[|exact Sep].
pose proof Layout as(P&Al&Lim&_&TF&FM&_&_&_&_&_&_&_&Gr&_).
assert(Py:Yo y hp)by(unfold Yo;rewrite G;exact P).
refine(YqZ x y bs pl rows n bo arr tx log builder msg fence first hp hp old fresh warm Layout
Py Al(conj(N.le_refl _)Lim)ltac:(now rewrite G)ltac:(now rewrite G)D B _).
intros a[C|[C|[C|(r&b&len&I&S&C)]]];apply W;unfold YB in C;try lia.
assert(Key:YS bs pl rows n bo arr tx log builder fence first(YE bs)64)by(left;left;right;right;right;left;left;left;split;reflexivity).
pose proof(proj2(proj1 Gr r I)_ _ _ _ Key S)as Away;unfold YV in Away;lia.
Qed.
Lemma Yfya {F}(s t:state 64 F)ws row kb bs pl rows n bo arr tx log builder msg fence first buf:YbG s ws row kb bs pl rows n bo arr tx log builder msg fence first ->YfR s tx buf ->mapped s ->Ya s(strlit "k")buf ->evaluate(YdZ 40 "k",s)=(None,t) ->YbG t ws row kb bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros Prefix(hp&item&Ptr&Slot&Row&Size&Older)M K Run.
pose proof Prefix as(_&_&_&h&old&fresh&warm& (H&Al&Limit&_&_&_&_&_&_&TG&_) &_).
unfold Yo in H;rewrite Ptr in H;injection H as<-.
assert(Member:List.In(Build_record_table 40 52 56 8)tx_rows)by(unfold tx_rows;cbn[List.In];tauto).
destruct(Ylk s t 40 "k" tx(Yx item)buf(proj1 M)TG Slot K Run)as(en&fin&ret&T&Key&V&Entry&Body&Exit).
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact M).
assert(Pe:Yo en hp)by(change(Yo(Yl en)hp);rewrite Entry;exact Ptr).
assert(Field:Yj en tx 40=Word(Yx item))by(change(Yj(Yl en)tx 40=Word(Yx item));rewrite Entry;exact(proj2 Slot)).
refine(YcK fin t ws row kb bs pl rows n bo arr tx log builder msg fence first Exit _).
refine(Yfx4 en fin ws row kb bs pl rows n bo arr tx log builder msg fence first transaction_fields(Build_record_table 40 52 56 8)item hp buf(n2w 1)ret(YcK s en ws row kb bs pl rows n bo arr tx log builder msg fence first Entry Prefix)Member Field(Yib s en hp item Entry Row)Pe Al Limit _ Me T Key V Body).
left;left;rewrite Size;lia.
Qed.
Theorem Yfyb {F}(s t:state 64 F)ws row kb bs pl rows n bo arr tx log builder msg fence first ret:let buf:=YE bs in
YbG s ws row kb bs pl rows n bo arr tx log builder msg fence first ->YfR s tx buf ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->mapped s ->FLOOKUP(globals s)(strlit "sk_buf")=Some(ValWord buf) ->evaluate(Yi guestFn_get_code,s)=(Some(panSem.Return ret),t) ->YbG t ws row kb bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros buf Prefix Cache Lo Floor M Buf Run.
pose proof Prefix as(_&_&_&hp&_&_&_& (Ptr&Al&Lim&BsFit&TxFit&Fence&Msg&First&_) &_).
destruct(YN7 _(YbV 8)_ _ _(proj1 get_code_read_prefix)s t ret(proj1 M)Run)as[Data|(en&last&At&Body&Before&Final)].
- pose proof(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
exact(YfyZ s t ws row kb bs pl rows n bo arr tx log builder msg fence first Data D B Prefix).
- pose proof(path_mapped _ _ _ _ M At)as Me.
assert(Ge:globals en=globals s)by exact(f_equal snd Before).
assert(De:memaddrs en=memaddrs s)by(rewrite(proj2 Me);exact(eq_sym(proj2 M))).
assert(Be:be en=be s)by exact(reached_byte_order _ _ _ _ At).
pose proof(YfyZ s en ws row kb bs pl rows n bo arr tx log builder msg fence first Before De Be Prefix)as Pre.
assert(Ce:YfR en tx buf)by(apply(Yxf s en _ _ Cache Ge);[exact De|exact Be|exact(f_equal fst Before)]).
rewrite(proj1 code_insert_suffix)in Body.
destruct(Ybb _ _ _ _ _ _ _ _ Body)as(vs&b&ls&rt&val&z&last' &A&L&Make&Tail&Close).
destruct(Yfh val(Yo8 _ _ _ _ _ _ _ _ _ _ _ _ _ Body A L Make))as[key ->].
assert(Fn:FLOOKUP Yh(strlit "sk_make")=Some([(strlit "addr",One);(strlit "key",One)],(Yi guestFn_sk_make,One)))by(vm_compute;reflexivity).
pose proof(Yaj _ _ _ _ _ _ _ _ _(proj1 Me)Fn L)as ->.
lazymatch type of Make with evaluate(_,?st)=_=>set(entry:=st)in*end.
assert(Sk:FLOOKUP(globals entry)(strlit "sk_buf")=Some(ValWord buf))by(change(FLOOKUP(globals en)(strlit "sk_buf")=Some(ValWord buf));rewrite Ge;exact Buf).
pose proof(YQh entry z buf(ValWord key)(proj1 Me)Sk ltac:(pose proof(w2n_lt Yz);lia)Make)as Id;assert(EqualKey:key=buf)by(now injection Id).
destruct(Yjw entry z buf(ValWord key)(proj1 Me)Sk ltac:(pose proof(w2n_lt Yz);lia)Make)as(Gz&Around).
pose proof(Y2T entry z ws row kb bs pl rows n bo arr tx log builder msg fence first(YcK en entry ws row kb bs pl rows n bo arr tx log builder msg fence first eq_refl Pre)
(conj Lo Floor)Gz(proj1(evaluate_invariants _ _ _ _ Make))(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Make))))Around)as Ck.
assert(Centry:YfR entry tx buf)by(exact(Yxf en entry _ _ Ce eq_refl eq_refl eq_refl eq_refl)).
pose proof(Ydbp entry z tx buf Centry Floor ltac:(pose proof(w2n_lt hp);lia)Gz(proj1(evaluate_invariants _ _ _ _ Make))(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Make))))Around)as Cz.
lazymatch type of Tail with evaluate(_,?bound)=_=>set(u:=bound)in*end.
destruct(YaD(YdZ 40 "k")_ _ _ _ eq_refl Tail)as(mid&Write&Last).
assert(Mu:mapped u)by exact(YQ _ _ _ _ Make Me).
assert(Key:Ya u(strlit "k")buf)by(rewrite<-EqualKey;unfold u;apply YaS).
pose proof(YQ _ _ _ _ Write Mu)as Mm;pose proof(YQ _ _ _ _ Run M)as Mt.
pose proof(Ydq _(YbV 8)YIy(proj2 code_insert_suffix)_ _ _(proj1 Mm)Last)as LastData.
assert(All:Yy t=Yy mid)by(rewrite Final,Close;exact LastData).
assert(Cu:YfR u tx buf)by(exact(Yxf z u _ _ Cz eq_refl eq_refl eq_refl eq_refl)).
pose proof(Yfya u mid ws row kb bs pl rows n bo arr tx log builder msg fence first buf(YcK z u ws row kb bs pl rows n bo arr tx log builder msg fence first eq_refl Ck)Cu Mu Key Write)as Imid.
assert(D:memaddrs t=memaddrs mid)by(rewrite(proj2 Mt);exact(eq_sym(proj2 Mm))).
assert(B:be t=be mid).
{ rewrite(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Run)))),(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Write)))).
change(be s=be z);rewrite(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Make))));exact(eq_sym(reached_byte_order _ _ _ _ At)). }
exact(YfyZ mid t ws row kb bs pl rows n bo arr tx log builder msg fence first All D B Imid).
Qed.
End QbNC.
Module QbND.
Import QzJ.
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
Import QbMi QbMh Qwc Qqz QDN QbN0 QbN8 QbN9 Qar QB4 QhF Qb5 QY QT QBQ Quw QdI FirstDirectRows Qvl QCy Qr8 Qap QaD QFY QQ Qa6 QgH Qaw QaC Qac Qby QaI QN Qas Qaz Qbv QFs QaQ QuY Qa3 Qay.
Import QbNA QbNB Q5I Qs4 Qjp QlS QGo QbNC Qoy Qaq QaA Qbs.
Open Scope N_scope.
Import ListNotations.
Local Opaque Yh guestAst evaluate.
 
Lemma Yfyc {F}(head c t:state 64 F)bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
ev fl a b prior kbuf address lo items v:let builder:=BuilderKeyBuffer buf in
let G:=Ybr head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let R:=fun x=>Ybw x bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items in
mapped c ->YH ev ->FLOOKUP(globals c)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals c)sk_key=Some(ValWord(YE bs)) ->YeV c fl ev a b ->Ybg c ev msg ->Yak bs tx ->w2n pl+64<=w2n bs ->w2n(YE bs)+64<=w2n log ->w2n log+YJ<=w2n tx ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->G c ->R c ->evaluate(Yi guestFn_warm_storage_key,c)=(Some(panSem.Return v),t) ->
(forall ptr,88<=w2n ptr ->w2n ptr+8<=w2n bs ->memory t ptr=memory c ptr) /\
G t/\R t/\
(forall addr,YeW c bs addr ->YeW t bs addr) /\
forall ws cache kb,YbG c ws cache kb bs pl rows n bo arr tx log builder msg fence first ->YbG t ws cache kb bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros builder G R M Fr Ev Sk Car Links Order PL Gap After O BA Low Gc Rc Run.
pose proof(proj1 M)as C.
pose proof Car as(_&_&_&Wb0&_).
pose proof(Yj0 bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop head c Gc)as Rx.
pose proof(proj1 Order)as BL.
assert(Before:w2n bs+80<=w2n log)by lia.
cbn[Yi guestFn_warm_storage_key body]in Run.
destruct(Ybb _ _ _ _ _ _ _ _ Run)as(vs1&b1&ls1&rt1&v1&z1&u1&_&L1&Run1&Tail& ->).
assert(Cc:code c=Yh)by exact C.
unfold lookup_code in L1;lazymatch type of L1 with context[code ?st]=>assert(Cst:code st=Yh)by exact C;rewrite Cst,YDa in L1 end;destruct(_&&_)%bool in L1;[injection L1 as<- <- <-|discriminate L1].
set(c1:=set_locals(FEMPTY|++list.ZIP(map fst[(strlit "addr",One);(strlit "key",One)],vs1))(dec_clock c))in*.
assert(Sk1:FLOOKUP(globals c1)sk_key=Some(ValWord(YE bs)))by exact Sk.
assert(Fit:w2n(YE bs)+52<=dimword 64)by(destruct Order;pose proof(w2n_lt tx);lia).
pose proof(YED c1 z1 _ v1 C Sk1 Fit Run1)as ->.
destruct(Yjw c1 z1 _ _ C Sk1 Fit Run1)as(G1&U1).
destruct(evaluate_invariants _ _ _ _ Run1)as(D1&_&B1&_).
assert(C1:code z1=Yh)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Run1)C).
pose proof(YhM c c1 _ _ _ _ _ _ _ _ _ _ _ _ Rx eq_refl eq_refl eq_refl eq_refl)as Rc1.
pose proof(YHe c1 z1 bs pl rows n bo arr tx log builder msg fence first _ C Sk1 Order Rc1 Run1)as Rz1.
destruct(YdD9 c1 z1 bs pl rows n bo arr tx log builder msg fence first ev fl a b Rc1(Yiv c c1 fl ev a b eq_refl Car)Links Fr Order D1 B1 U1)as(Car1&Lz1).
set(x1:=set_var(strlit "k")(ValWord(YE bs))(set_locals(locals c)z1))in Tail.
destruct(seq_call_ret _ _ _ _ _ _ Tail)as(m&Em&Er).
destruct(YbE _ _ x1 m None Em Logic.I)as(vs2&p2&ls2&rt2&v2&u2&A2&Lk2&Run2&_& ->).
assert(Cx1:code x1=Yh)by exact C1.
assert(Ev1:FLOOKUP(globals x1)(strlit "ev")=Some(ValWord ev))by(change(FLOOKUP(globals z1)(strlit "ev")=Some(ValWord ev));rewrite G1;exact Ev).
assert(Kl:FLOOKUP(locals x1)(strlit "k")=Some(ValWord(YE bs)))by(unfold x1;lk;reflexivity).
destruct(YeZ2 x1 ev(YE bs)vs2 p2 ls2 rt2 Cx1 Ev1 Kl A2 Lk2)as(tab& -> &Slot&T&K&V).
set(e:=set_locals ls2(dec_clock x1))in*.
pose proof Car1 as(_&Pb1&_).
assert(Tb:Yx b=tab)by(rewrite Pb1;unfold Yaa;change(memory z1)with(memory x1);unfold Yj in Slot;rewrite Slot;reflexivity).
assert(Field:Yj e(owner_record warm_fields bs tx msg)(record_offset(Build_record_table 160 52 56 4))=Word(Yx b)).
{ unfold Yj in*;cbn[owner_record record_offset];rewrite Tb;exact(Y8U x1 _ _ tab Slot(proj2 Lz1)). }
assert(Re:Yao e bs pl rows n bo arr tx log builder msg fence first)by exact(YhM z1 e _ _ _ _ _ _ _ _ _ _ _ _ Rz1 eq_refl eq_refl eq_refl eq_refl).
pose proof Re as(hp&old&fresh&warm&Layout).
pose proof Layout as(Hp&Al&Lim&_&_&_&_&_&_&_&_&_&Wm&Gr&_&Bounds).
destruct(YUi e hp fl ev msg old fresh warm a b _ Wm Gr(Yiv z1 e fl ev a b eq_refl Car1)Lz1)as(Warm&_&Tb2).
assert(Me:mapped e)by(split;[exact Cx1|change(memaddrs z1=ordinaryDomain);rewrite D1;exact(proj2 M)]).
assert(Ge:G e).
{ apply(Yco head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop z1 e eq_refl).
exact(YX0 head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop c1 z1 M(Yco head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop c c1 eq_refl Gc)PL BL Gap ltac:(lia)O BA Low G1 D1 B1 U1). }
assert(Rentry:R e).
{ apply(YcN z1 e bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After eq_refl).
exact(YDw c1 z1 bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items BL Gap After G1 D1 B1 U1(YcN c c1 bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After eq_refl Rc)). }
change(Yj e msg 160=Word(Yx b))in Field.
pose proof Ge as(_& (WarmOrder&_) &_).
pose proof(proj1(proj1 Ge))as(_&_&_&_&_&_&_&_&TF&FM&_).
assert(Q:YJX(Yx b)(array_order(table_arrays_at b))(YcX(table_arrays_at b))
(YE bs)hp(Yau b)).
{ destruct WarmOrder as(A&B).
unfold Yaa in B;unfold Yj in Field;rewrite Field in B.
change(w2n(Yaa(memory e)msg 152)+88<=w2n(Yx b))in B.
left;left;rewrite Wb0;lia. }
rewrite<-Tb in T.
assert(Final:Yl(YcQ c u1(strlit "k"))=Yl u2).
{ change(Yl u1=Yl u2).
rewrite evaluate_eqn in Er;cbn[evaluate_body eval]in Er;destruct(_<=?_)in Er;injection Er as _<-;reflexivity. }
split.
{ intros ptr Lo Hi.
change(memory(Yl(YcQ c u1(strlit "k")))ptr=memory c ptr);rewrite Final.
assert(Own:YS bs pl rows n bo arr tx log builder fence first(n2w 88)(w2n bs+80-88)).
{ left;left;unfold Ybq;do 5 right;auto. }
destruct(Bounds _ _ Own)as(Lb&Sz&Top).
assert(I:List.In b((old++fresh)++warm))by(apply in_or_app;right;rewrite Warm;right;now left).
destruct(proj1 Gr b I)as(Rd&Sep).
change(memory u2 ptr=memory c ptr).
rewrite(Ykr e u2 hp b _ _ v2 Rd Hp Lim Me T K V Run2 _ _ ptr Lb Sz Top(proj1(Yfk _ _)Sep _ _ Own)ltac:(unfold YB;change(w2n(n2w 88:word 64))with 88;lia)).
apply U1;left;lia. }
split.
- apply(Yco head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop u2 _ Final).
exact(YfyS head e u2 bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first b hp _ _ v2 Me Ge
Before Low ltac:(lia)ltac:(lia) (or_intror Field)Tb2 Hp Q T K V Run2).
- split;[|split].
+apply(YcN u2 _ bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After Final).
exact(YfyV e u2 bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items b hp _ _ v2 Me After Rentry(or_intror Field)Tb2 Hp Q T K V Run2).
+intros addr Key.
pose proof(YfyX c1 z1 bs pl rows n bo arr tx log builder msg fence first addr Rc1 Order G1 D1 B1 U1(Yio c c1 bs addr eq_refl Key))as Kz.
apply(Yio u2 _ bs addr Final).
exact(YfyW e u2 bs pl rows n bo arr tx log builder msg fence first addr hp old fresh warm b _ _ v2
Layout ltac:(rewrite Warm;right;now left) (Yio z1 e bs addr eq_refl Kz)Me T K V Run2).
+intros ws cache kb Prefix.
pose proof(Y2T c1 z1 ws cache kb bs pl rows n bo arr tx log builder msg fence first(YcK c c1 ws cache kb bs pl rows n bo arr tx log builder msg fence first eq_refl Prefix)Order G1 D1 B1 U1)as Cz.
apply(YcK u2 _ ws cache kb bs pl rows n bo arr tx log builder msg fence first Final).
exact(Yfx4 e u2 ws cache kb bs pl rows n bo arr tx log builder msg fence first warm_fields(Build_record_table 160 52 56 4)b hp _ _ v2(YcK z1 e ws cache kb bs pl rows n bo arr tx log builder msg fence first eq_refl Cz)
(or_intror(or_introl eq_refl))Field Tb2 Hp Al Lim Q Me T K V Run2).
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
Import Parameters.
Import panLang.
Import QGo Qjp QOZ Qwc QbHl Qqz QbN3 QbN6 QbHm QDN QbHn QbND Qar QT Qa2 Quw Qvl QAS Qr8 QZ Qap Qh2 QaD Qet QdE QQ Qa6 Qbb Qs4 Q5I Qab Qih Qao QJ Qac QN SiteTracker Qaz Qbv Qad.
Open Scope N_scope.
Import extra.
Local Opaque evaluate Yh guestAst.
Import ListNotations.
Local Example warm_ev:call_global_check(strlit "ev")(preserves_key(strlit "ev")8)(Yi guestFn_warm_storage_key)=true.
Proof. vm_compute;reflexivity. Qed.
Theorem Yfyd {F}(head h x y:state 64 F)bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b site f args body ls rt v:let builder:=BuilderKeyBuffer buf in
let G:=Ybr head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let R:=fun s=>Ybw s bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items in
mapped h ->Ydc h bs pl rows n bo arr tx log builder msg fence first ev a b ->FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->YH ev ->FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->FLOOKUP(globals head)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n pl ->FLOOKUP(globals h)sk_key=Some(ValWord(YE bs)) ->Yak bs tx ->w2n pl+64<=w2n bs ->w2n(YE bs)+64<=w2n log ->w2n log+YJ<=w2n tx ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->lreach(Yi guestFn_op_sload)h site x ->YN site f args ->YF4 f=true ->QJ.entry_call x f args body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),y) ->FLOOKUP(globals x)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals x)sk_key=Some(ValWord(YE bs)) ->G x ->R x ->FLOOKUP(globals y)(strlit "ev")=Some(ValWord ev) /\G y/\R y/\
(forall ptr,w2n pl<=w2n ptr ->w2n ptr+8<=w2n bs ->memory y ptr=memory x ptr) /\
(forall addr,YeW x bs addr ->YeW y bs addr) /\
forall ws cache,YbG x ws cache kb bs pl rows n bo arr tx log builder msg fence first ->YbG y ws cache kb bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros builder G R M Links Ev Fr Kb KeyHead K88 Kpl Sk Order PL Gap After O BA Low At Here Allow En Run Ex Sx Gx Rx.
assert(KB:w2n kb+128<=w2n bs)by lia.
pose proof(proj1 Order)as BL.
assert(Before:w2n bs+80<=w2n log)by lia.
pose proof(path_mapped _ _ _ _ M(Yac _ _ _ _ At))as Mx.
pose proof(proj1 Mx)as C.
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
set(c:=set_locals ls(dec_clock x))in*.
unfold YF4 in Allow;apply existsb_exists in Allow as(q&I&E);apply bool_decide_spec in E;subst q.
destruct(classic(f=strlit "warm_storage_key"))as[->|Other].
{ pose proof(Qh2.lookup_body _ _ _ _ _ _ _ _ _ C En Yv7)as ->.
pose proof(YX5 h bs pl rows n bo arr tx log builder msg fence first ev kb a b Links K88 KB)as Cold.
destruct(YfiS h bs pl rows n bo arr tx log builder msg fence first ev kb M(proj1 Links)Ev Fr(proj2(proj2 Links))Kb K88 KB Sk Order Cold x site _ args At Here(or_introl eq_refl))as((_&_&_&L) &_&Ready).
destruct(Ready eq_refl)as(fl&a' &b' &Car&_).
destruct(Yfyc head c y bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
ev fl a' b' prior kbuf address lo items v Mx Fr Ex Sx(Yiv x c fl ev a' b' eq_refl Car)L
Order PL Gap After O BA Low(Yco head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x c eq_refl Gx)
(YcN x c bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After eq_refl Rx)Run)as(Warm&Gy&Ry&Key&Cache).
split.
- exact(eq_trans(YbI(strlit "ev")_(Ybx _ 8)_ warm_ev c y _ C Run)Ex).
- split;[exact Gy|split;[exact Ry|split;[intros ptr Lp Up;exact(Warm ptr ltac:(lia)Up)|split]]].
+intros addr K;exact(Key addr(Yio x c bs addr eq_refl K)).
+intros ws cache K;exact(Cache ws cache kb(YcK x c ws cache kb bs pl rows n bo arr tx log builder msg fence first eq_refl K)). }
assert(Foot:globals y=globals x/\
((forall u,w2n u+8<=w2n Yz ->memory y u=memory x u) \/YdH x y(w2n kb)32 \/YdH x y(w2n(YE bs))52)).
{ cbn[List.map List.In]in I.
destruct I as[<-|[<-|[<-|[<-|[<-|[]]]]]];[ | | | |contradiction].
- destruct(YWb x ev(strlit "stack_pop")args 1 _ ls rt _ y eq_refl Mx Fr Ex En Run Logic.I)as(A&_&_&W).
split;[exact A|left;exact W].
- pose proof(proj1 Links)as(hp&_&_&_&_&_&Lim&BT&TF&FM&MF&FH&_).
assert(Fit:w2n kb+32<=scratchStart)by(change(w2n Yz)with scratchStart in Lim;lia).
destruct(Ywr guestFn_op_sload h x y site args body ls rt _ kb(or_introl eq_refl)(proj1 M)Kb Fit At Here En Run Logic.I)as(A&W).
split;[exact A|right;now left].
- pose proof(Qh2.lookup_body _ _ _ _ _ _ _ _ _ C En YJB)as ->.
destruct(YKi c y v(YE bs)C Sx ltac:(pose proof(w2n_lt log);lia)Run)as(A&_&_&_&W&_).
split;[exact A|right;right;exact W].
- pose proof(Qh2.lookup_body _ _ _ _ _ _ _ _ _ C En QAS.charge_lookup)as ->.
destruct(YID c y ev v Ex Run)as(A&W).
split;[exact A|left].
destruct Fr as(Start&Top&_);change scratchEnd with 2965299200 in Top;change scratchStart with(w2n Yz)in Start.
intros u H;apply W;intros ->;rewrite Yq in H by(change(dimword 64)with 18446744073709551616;lia);lia. }
destruct Foot as(Gl&W);split;[now rewrite Gl|].
destruct(YfyN head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x y
prior kbuf address lo items kb Mx Gx Rx KeyHead K88 Kpl Order PL Gap After O BA Low Gl D B W)as(Gy&Ry&Rest).
split;[exact Gy|split;[exact Ry|split;[|exact Rest]]].
intros ptr Lp Up.
destruct W as[Heap|[Key|Block]].
- pose proof(proj1 Links)as(hp&_&_&_&_&_&Lim&BT&TF&FM&MF&FH&_).
apply Heap;lia.
- apply Key;right;lia.
- apply Block;left;lia.
Qed.
Theorem Yfye {F}(head h x:state 64 F)bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b site args ws cache:let builder:=BuilderKeyBuffer buf in
let G:=Ybr head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let R:=fun s=>Ybw s bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items in
mapped h ->Ydc h bs pl rows n bo arr tx log builder msg fence first ev a b ->FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->YH ev ->FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->FLOOKUP(globals head)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n pl ->FLOOKUP(globals h)sk_key=Some(ValWord(YE bs)) ->Yak bs tx ->w2n pl+64<=w2n bs ->w2n(YE bs)+64<=w2n log ->w2n log+YJ<=w2n tx ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->
(forall q u,lreach(Yi guestFn_op_sload)h q u ->FLOOKUP(globals u)sk_key=Some(ValWord(YE bs))) ->G h ->R h ->YbG h ws cache kb bs pl rows n bo arr tx log builder msg fence first ->lreach(Yi guestFn_op_sload)h site x ->YN site(strlit "get_storage")args ->G x/\R x/\YbG x ws cache kb bs pl rows n bo arr tx log builder msg fence first/\
(forall addr,YeW h bs addr ->YeW x bs addr) /\site=YfyI/\
(forall ptr,w2n pl<=w2n ptr ->w2n ptr+8<=w2n bs ->memory x ptr=memory h ptr).
Proof.
intros builder G R M Links Ev Fr Kb KeyHead K88 Kpl Sk Order PL Gap After O BA Low All Gh Rh Ch At Here.
assert(Before:w2n bs+80<=w2n log)by(destruct Order;lia).
set(P:=fun u:state 64 F=>FLOOKUP(globals u)(strlit "ev")=Some(ValWord ev) /\G u/\R u/\
(forall ptr,w2n pl<=w2n ptr ->w2n ptr+8<=w2n bs ->memory u ptr=memory h ptr) /\
YbG u ws cache kb bs pl rows n bo arr tx log builder msg fence first/\
forall addr,YeW h bs addr ->YeW u bs addr).
assert(Move:forall u z,Yl z=Yl u ->P u ->P z).
{ intros u z Eq(E&Gu&Ru&Sl&Cu&K).
split;[rewrite(f_equal(@globals 64 _)Eq:globals z=globals u);exact E|].
split;[exact(Yco head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop u z Eq Gu)|].
split;[exact(YcN u z bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After Eq Ru)|].
split;[rewrite(f_equal(@memory 64 _)Eq:memory z=memory u);exact Sl|].
split;[exact(YcK u z ws cache kb bs pl rows n bo arr tx log builder msg fence first Eq Cu)|].
intros addr A;exact(Yio u z bs addr Eq(K addr A)). }
assert(Initial:P h)by(exact(conj Ev(conj Gh(conj Rh(conj(fun _ _ _=>eq_refl)(conj Ch(fun addr A=>A))))))).
assert(Calls:YlF(Yi guestFn_op_sload)h P YF4).
{ intros q u f argv bdy ls rt Visit Call Allowed En z v Run Pre.
destruct(Move(Yl u)u eq_refl Pre)as(E&Gu&Ru&Sl&Cu&K).
destruct(Yfyd head h u z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b q f argv bdy ls rt v M Links Ev Fr Kb KeyHead K88 Kpl Sk Order PL Gap After O BA Low
Visit Call Allowed En Run E(All q u Visit)Gu Ru)as(Ez&Gz&Rz&Wz&Kz&Cz).
apply(Move z(Yl z)eq_refl);split;[exact Ez|split;[exact Gz|split;[exact Rz|split]]].
- intros ptr Lp Up;rewrite(Wz ptr Lp Up);exact(Sl ptr Lp Up).
- exact(conj(Cz ws cache Cu)(fun addr A=>Kz addr(K addr A))). }
destruct(YfyJ h x P site args(proj1 M)(Move h(Yl h)eq_refl Initial)Calls At Here)as(End&Shape).
destruct(Move(Yl x)x eq_refl End)as(_&Gx&Rx&Sl&Cx&Kx).
exact(conj Gx(conj Rx(conj Cx(conj Kx(conj Shape Sl))))).
Qed.
End QbNE.
Module QbNF.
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
Import QzJ Q1y QbN3 QbEl Qd0 QY QT QU QzE QAS QZ Qap QlP QQ Qj0 Qao QJ Qjq QN SiteTracker.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yh guestAst.
Lemma Yfyf {F}(h x:state 64 F)ev cm target kb:mapped h ->YH ev ->FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->w2n kb+32<=scratchStart ->w2n cm+40<=scratchStart ->(w2n cm+40<=w2n kb \/w2n kb+32<=w2n cm+32) ->Yj h ev 112=Word cm ->Yj h cm 32=Word target ->lreach(Yi guestFn_op_sload)h YfyI x ->Ya x(strlit "target")target.
Proof.
intros M Fr Ev Kb Fit Top Away Ptr Cell L.
pose proof(proj1 M)as C.
pose proof(Yts ev Fr)as(End&Lo).
change scratchEnd with 2965299200 in End.
assert(Small:scratchStart<dimword 64)by(vm_compute;reflexivity).
cbn[Yi guestFn_op_sload body]in L.
apply YgU in L;destruct L as[[E0 _]|(b1&ls1&rt1&v1&z1&En1&Run1&_&_&L)];[discriminate E0|].
destruct(YeXk h b1 ls1 rt1 v1 z1 ev C Ev En1 Run1)as(G1&D1&B1&C1&M1).
set(x1:=set_var(strlit "kv")v1(set_locals(locals h)z1))in L.
apply YlZ in L;destruct L as[[E0 _]|(v2&Ev2&_&L)];[discriminate E0|].
cbn[eval]in Ev2;change(FLOOKUP(globals z1)(strlit "evm_key_buf")=Some v2)in Ev2;rewrite G1,Kb in Ev2;injection Ev2 as<-.
set(x2:=set_var(strlit "key")(ValWord kb)x1)in L.
apply YeD in L;destruct L as[[E0 _]|[L|(x3&E3&L)]];[discriminate E0|destruct(call_leaf _ _ _ _ _ L)as(E0&_);discriminate E0|].
destruct(YeXm x2 x3 _ _ kb(eq_trans C1 C)ltac:(unfold x2;lk;reflexivity)ltac:(lia)E3)as(G3&D3&B3&C3&L3&M3).
assert(Mx:mapped x3).
{ split;[exact(eq_trans C3(eq_trans C1 C))|rewrite D3;change(memaddrs z1=ordinaryDomain);rewrite D1;exact(proj2 M)]. }
assert(Ex:FLOOKUP(globals x3)(strlit "ev")=Some(ValWord ev))by(rewrite G3;change(FLOOKUP(globals z1)(strlit "ev")=Some(ValWord ev));now rewrite G1).
assert(Off:forall i,i<=112 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros;apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Px:Yj x3 ev 112=Word cm).
{ unfold Yj;rewrite M3 by(right;rewrite Off by lia;lia);change(memory z1(ev+n2w 112)%w=Word cm).
rewrite M1;[exact Ptr|intros E;apply(f_equal w2n)in E;rewrite !Off in E by lia;lia]. }
assert(Cx:Yj x3 cm 32=Word target).
{ assert(A:w2n(cm+n2w 32)%w=w2n cm+32)by(rewrite Yq by lia;reflexivity).
unfold Yj;rewrite M3 by(rewrite A;lia);change(memory z1(cm+n2w 32)%w=Word target).
rewrite M1;[exact Cell|intros E;apply(f_equal w2n)in E;rewrite A,Off in E by lia;lia]. }
apply YlZ in L;destruct L as[[E0 _]|(v4&Val&_&L)];[discriminate E0|].
assert(V:[v4]=[ValWord target]).
{ apply(Yfb4 x3 ev cm target _ Mx Fr Ex Px Cx).
change(eval x3 YHZ=Some v4)in Val;cbn[OPT_MMAP];now rewrite Val. }
injection V as ->.
unfold Ya;lazymatch type of L with lreach ?root _ _ _=>rewrite(YiR(strlit "target")root _ _ _ ltac:(vm_compute;reflexivity)L)end.
lk;reflexivity.
Qed.
Lemma Yfyg {F}(x:state 64 F)target args p ls rt:code x=Yh ->Ya x(strlit "target")target ->YN YfyI(strlit "get_storage")args ->QJ.entry_call x(strlit "get_storage")args p ls rt ->p=Yfz/\Ya(set_locals ls(dec_clock x))(strlit "addr")target.
Proof.
intros C T[_<-] (vs&A&L&_).
change(OPT_MMAP(eval x)[Var Local(strlit "target");Var Local(strlit "key")]=Some vs)in A.
unfold Ya in T;cbn[OPT_MMAP eval]in A;rewrite T in A.
destruct(FLOOKUP(locals x)(strlit "key"))as[key|]eqn:K;rewrite ?K in A;try discriminate A.
injection A as<-.
assert(Fn:FLOOKUP Yh(strlit "get_storage")=Some([(strlit "addr",One);(strlit "key",One)],(Yfz,Comb[One;One;One;One])))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite C,Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
split;[reflexivity|unfold Ya;cbn[set_locals locals ZIP map fst];lk;reflexivity].
Qed.
End QbNF.
Module QbNG.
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
Import Qjp Qb9G QMj QaD QaI Qaq Qas.
Open Scope N_scope.
 
Definition YgC bs pl bo tx log msg(fence:word 64)L item:=Yaw(fun b len=>
(b=bs/\len=80) \/(b=tx/\len=72) \/(b=msg/\len=176) \/(b=log/\len=YJ) \/
(b=log/\len=w2n fence-w2n log) \/(b=pl/\len=64) \/(b=bo/\len=72) \/exists r,List.In r L/\YZ r b len)item.
Lemma Yfyh {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first L ws item kb:YbG s ws item kb bs pl rows n bo arr tx log builder msg fence first ->YgC bs pl bo tx log msg fence L item ->Yaw(Yf5U s bs pl rows n bo arr tx log builder msg fence first L)item.
Proof.
intros(_&_&_&hp&old&fresh&warm&Lay&Sep)Gap b len c k I Seg.
destruct I as[[A|[A|[A|[A|(r& (hq&o2&f2&w2&Lay2&Ext&I) &Sg)]]]]|[A|[A|A]]];try solve[apply(Gap b len c k);[tauto|exact Seg]].
apply in_app_or in I as[Inner|I].
{ apply(Gap b len c k);[do 7 right;exists r;auto|exact Seg]. }
pose proof Lay as(_&_&_&_&_&_&_&_&_&_&Bl&Tl&Wl&Gr&_).
pose proof Lay2 as(_&_&_&_&_&_&_&_&_&_&Bo&To&Wo&Gr2&_).
assert(RdA:forall x,List.In x((old++fresh)++warm) ->Ybd s hp x)by(intros x J;exact(proj1(proj1 Gr x J))).
assert(RdB:forall x,List.In x((o2++f2)++w2) ->Ybd s hq x)by(intros x J;exact(proj1(proj1 Gr2 x J))).
assert(Eo:o2=old)by(apply(Yye s bs _ hq hp o2 old Bo Bl);intros x J;[apply RdB|apply RdA];apply in_or_app;left;apply in_or_app;left;exact J).
assert(Ef:f2=fresh)by(apply(Yye s tx _ hq hp f2 fresh To Tl);intros x J;[apply RdB|apply RdA];apply in_or_app;left;apply in_or_app;right;exact J).
assert(Ew:w2=warm)by(apply(Yye s msg _ hq hp w2 warm Wo Wl);intros x J;[apply RdB|apply RdA];apply in_or_app;right;exact J).
subst o2 f2 w2.
pose proof(Sep r I c k b len(or_intror Seg)Sg)as Away.
unfold YV in*;tauto.
Qed.
End QbNG.
Module QbNH.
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
Import QaA Qb8m QbMa Qb91 Qwc Qb8q QbMc QbMe Qar QY QT Qa2 QU QnK QsD Qsq Qr8 QaD QkZ QQ Qs4 Qg2 Qac Qb8E QN Qaq Qas QK9 Qb9k Qae Qcp Qbs.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Lemma Yfyi {F}(s t:state 64 F)r:panSem.code s=Yh ->evaluate(Yi guestFn_record_pre_state_read,s)=(r,t) ->forall key,List.In key[journal_key;strlit "journal";strlit "journal_cap"] ->FLOOKUP(globals t)key=FLOOKUP(globals s)key.
Proof.
intros C Run key K.
exact(YbI _ _(@YmU F key) (Yi guestFn_record_pre_state_read)ltac:(destruct K as[<-|[<-|[<-|[]]]];vm_compute;reflexivity)s t r C Run).
Qed.
Theorem Yfyj {F}(head s t:state 64 F)bs pl rows n bo arr tx log buf cell dir msg fence first floor packet endp prior kbuf address lo L key result:let builder:=BuilderKeyBuffer buf in
let G:=Ybr head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet endp in
let R:=fun x=>Ybw x bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo L in
mapped s ->w2n log+YJ<=w2n tx ->YeW s bs key ->G s ->R s ->Ya s(strlit "addr")key ->evaluate(Yi guestFn_record_pre_state_read,s)=(Some(panSem.Return result),t) ->
(forall ptr,88<=w2n ptr ->w2n ptr+8<=w2n bs ->memory t ptr=memory s ptr) /\G t/\R t.
Proof.
intros builder G R M After Ready Before Rows K Run.
pose proof Rows as(_& (_&_&_&_&_&RM&_&Ext&_) &_).
pose proof(Yf46 s bs pl rows n bo arr tx log builder msg fence first L RM Ext)as Tables.
set(O:=YGq(YS bs pl rows n bo arr tx log builder fence first)L).
assert(BsR:O bs 80)by(left;left;left;left;split;reflexivity).
assert(TxR:O tx 72)by(left;left;right;split;reflexivity).
assert(MsgR:O fence(w2n first-w2n fence))by(left;right;split;reflexivity).
pose proof Tables as(hp&os&fs&ws&H&A&Lim&_&_&_&_&_&Bsg&_).
destruct(YfxX s bs key hp H A Ready)as(tab&Slot&Target).
destruct(YoV s t bs tab result(proj1 M)Bsg Slot Run)as(en&fin&ret&addr&Entry&Exit&Input&T&Key&V&Body).
unfold Ya in K,Input;rewrite K in Input;injection Input as<-.
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact M).
assert(SlotE:Yj en bs 72=Word tab)by(change(Yj(Yl en)bs 72=Word tab);rewrite Entry;exact(proj2 Slot)).
assert(TargetE:mark_key en tab key).
{ destruct Target as(h&r&P&Rq&Row&Q);exists h,r;split.
- change(Yo(Yl en)h);now rewrite Entry.
- exact(conj Rq(conj(Yib s en h r Entry Row)Q)). }
destruct(YfxR en fin bs tx msg fence first tab key(n2w 1)ret O BsR TxR MsgR Me(YuU s en bs tx msg fence first O Entry Tables) (or_introl SlotE) (YfxL en O tab key TargetE)T Key V Body)as(Final&Protected&_).
pose proof(YuU fin t bs tx msg fence first O Exit Final)as Own.
assert(Keep:forall b len a,O b len ->YB b len a ->memory t a=memory s a).
{ intros b len a U C;change(memory(Yl t)a=memory(Yl s)a);rewrite Exit,<-Entry;exact(Protected b len a U C). }
split.
{ intros ptr Lp Up;apply(Keep(n2w 88)(w2n bs+80-88)ptr).
- left;left;left;unfold Ybq;do 5 right;auto.
- unfold YB;change(w2n(n2w 88:word 64))with 88;lia. }
split;[exact(YfxY head s t bs pl rows n bo arr tx log buf cell dir floor packet endp msg fence first key result M Before Ready ltac:(unfold Ya;exact K)Run)|].
destruct(Yf8P(Yi guestFn_record_pre_state_read)s t hp(Some(panSem.Return result))ltac:(vm_compute;reflexivity)M H A Lim Run Logic.I)as(stop&Ptr&_&Grow&_).
pose proof(Yf5D s t bs tx msg fence first O hp result Tables M Run H)as Mutable.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&B&_).
assert(Inner:forall q b len a,List.In q L ->YZ q b len ->YB b len a ->memory t a=memory s a).
{ intros q b len a I Seg Cell;apply(Keep b len a);[right;exists q;auto|exact Cell]. }
pose proof(Yf47 s t bs pl rows n bo arr tx log builder msg fence first L hp stop RM Ext H Ptr Grow Dom B Inner Own)as Et.
destruct RM as(h&old&fresh&warm&Lay).
pose proof(Yc3 s hp h H(proj1 Lay))as E;subst h.
destruct Own as(top&old' &fresh' &warm' &Pt&Al&Hi&BT&TF&FM&MF&Fh&Bs&Ts&Bl&Tl&Wl&Gr&ND&Bounds).
pose proof(Yc3 t stop top Ptr Pt)as E;subst top.
pose proof Lay as(_&_&_&_&_&_&_&_&Bs0&Ts0&_).
refine(Yf4P s t bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo hp stop old fresh warm old' fresh' warm' L
Rows Lay _ Grow After Dom B _ _ _ Et Mutable _).
+refine(conj Pt(conj Al(conj Hi(conj BT(conj TF(conj FM(conj MF(conj Fh(conj Bs(conj Ts(conj Bl(conj Tl(conj Wl(conj _(conj ND _))))))))))))))).
*exact(Yf2S t stop _ O _(fun b len Own=>or_introl Own)Gr).
*intros b len Own;exact(Bounds b len(or_introl Own)).
+intros name I;destruct I as[<-|[<-|[<-|[<-|[<-|[]]]]]];try congruence;apply(Yfyi s t _(proj1 M)Run);cbn;auto.
+intros a Cell;exact(Keep tx 72 a TxR Cell).
+intros a Cell;apply(Keep log YJ a);[left;left;left;right;right;right;left;right;split;reflexivity|exact Cell].
+intros q I b len a;exact(Inner q b len a I).
Qed.
End QbNH.
Module QbNI.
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
Import Qeb QaA QgJ Qb3 Qb8m QbMa QbMb Qb91 Qwc Qb8q QbMc Qqz QbMe Qar QY Qa2 QU QsD Qsq Qr8 QaD QkZ QQ Qa6 Qg2 Qac Qb9 Qb8E QN Qaq Qas Qaz QK9 QaQ Qb9k Qbq QaW.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
 
Lemma Yfyk {F}(head s:state 64 F)bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop tab(owns:word 64->N->Prop):Ybr head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop s ->Yj s tx 24=Word tab ->owns(YE bs)64 ->Yak bs tx ->YfxK s owns tab(YE bs).
Proof.
intros G D O(_&Gap)h r P Eq Ready.
pose proof(proj1 G)as(_& (hp&parts&records&zones&old&fresh&index&H&Dir&Block&Tx&Group&Strong&_) &_).
pose proof(Yc3 s hp h H P)as E;subst h.
set(spec:=Build_record_table 24 52 56 32).
assert(Member:List.In spec tx_rows)by(unfold spec,tx_rows;cbn[List.In];tauto).
destruct(Ybn s tx _ _ spec Tx Member)as(pre&target&post&Parts& ((_&Slot) &Size&_)).
change(Yj s tx 24=Word(Yx target))in Slot.
assert(I:List.In target(old++fresh))by(apply in_or_app;right;rewrite Parts;apply in_elt).
assert(target=r)by(apply(Ya8 s hp hp target r(proj1(proj1 Group target I))Ready);congruence).
subst target;right;split.
- apply(Strong r I);right;exists 24;split;[cbn;tauto|exact Slot].
- change(Yau r=52)in Size;rewrite Size.
assert(Fit:w2n(YE bs)+52<=dimword 64)by(pose proof(w2n_lt tx);lia).
split;[exact Fit|intros a(j&Jj& ->)].
exists(YE bs),64;split;[exact O|].
unfold YB;rewrite(YnA(YE bs)52 j Fit Jj).
assert(Al:aligned 3(YE bs))by(apply aligned_align);apply aligned_w2n in Al;change(w2n(YE bs)mod 8=0)in Al.
pose proof(N.div_mod(w2n(YE bs))8 ltac:(discriminate));lia.
Qed.
Lemma Yfyl {F}(s t:state 64 F)r:panSem.code s=Yh ->evaluate(YdZ 24 "k",s)=(r,t) ->forall key,List.In key[journal_key;strlit "journal";strlit "journal_cap"] ->FLOOKUP(globals t)key=FLOOKUP(globals s)key.
Proof.
intros C Run key K.
exact(YbI _ _(@YmU F key) (YdZ 24 "k")ltac:(destruct K as[<-|[<-|[<-|[]]]];vm_compute;reflexivity)s t r C Run).
Qed.
Theorem Yfym {F}(head s t:state 64 F)bs pl rows n bo arr tx log buf cell dir msg fence first floor packet endp prior kbuf address lo L:let builder:=BuilderKeyBuffer buf in
let G:=Ybr head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet endp in
let R:=fun x=>Ybw x bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo L in
mapped s ->w2n log+YJ<=w2n tx ->Yak bs tx ->G s ->R s ->Ya s(strlit "k")(YE bs) ->evaluate(YdZ 24 "k",s)=(None,t) ->G t/\R t.
Proof.
intros builder G R M After Order Before Rows K Run.
pose proof Rows as(_& (_&_&_&_&_&RM&_&Ext&_) &_).
pose proof(Yf46 s bs pl rows n bo arr tx log builder msg fence first L RM Ext)as Tables.
set(O:=YGq(YS bs pl rows n bo arr tx log builder fence first)L).
assert(BsR:O bs 80)by(left;left;left;left;split;reflexivity).
assert(TxR:O tx 72)by(left;left;right;split;reflexivity).
assert(MsgR:O fence(w2n first-w2n fence))by(left;right;split;reflexivity).
set(spec:=Build_record_table 24 52 56 32).
assert(Member:List.In spec tx_rows)by(unfold spec,tx_rows;cbn[List.In];tauto).
pose proof Tables as(hp&os&fs&ws&H&A&Lim&_&_&_&_&_&_&Tsg&_&Tx&_).
destruct(Ybn s tx _ _ spec Tx Member)as(pre&item&post&Parts& (Slot&_)).
set(tab:=Yx item).
set(key:=YE bs).
destruct(Ylk s t 24 "k" tx tab key(proj1 M)Tsg Slot K Run)as(en&fin&ret&T&Key&V&Entry&Body&Exit).
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact M).
assert(SlotE:Yj en tx 24=Word tab)by(change(Yj(Yl en)tx 24=Word tab);rewrite Entry;exact(proj2 Slot)).
pose proof(Yco head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet endp s en Entry Before)as Pre.
assert(Mark:YfxP en bs tx tab)by(right;exists spec;split;[exact Member|split;[cbn;tauto|exact SlotE]]).
pose proof(active_key_region bs pl rows n bo arr tx log builder)as Reg.
split.
- apply(Yco head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet endp fin t Exit).
exact(YfxT head en fin bs pl rows n bo arr tx log buf cell dir floor packet endp msg fence first
tab key(n2w 1)ret Me Pre Mark(Yfyk head en bs pl rows n bo arr tx log buf cell dir msg fence first floor packet endp tab _ Pre SlotE(or_introl(or_introl Reg))Order)T Key V Body).
- assert(Q:YfxK en O tab key).
{ exact(Yfyk head en bs pl rows n bo arr tx log buf cell dir msg fence first floor packet endp tab O Pre SlotE(or_introl(or_introl Reg))Order). }
destruct(YfxR en fin bs tx msg fence first tab key(n2w 1)ret O BsR TxR MsgR Me(YuU s en bs tx msg fence first O Entry Tables)Mark Q T Key V Body)as(Final&Protected&_).
pose proof(YuU fin t bs tx msg fence first O Exit Final)as Own.
assert(Keep:forall b len a,O b len ->YB b len a ->memory t a=memory s a).
{ intros b len a U C;change(memory(Yl t)a=memory(Yl s)a);rewrite Exit,<-Entry;exact(Protected b len a U C). }
destruct(Yf8P(YdZ 24 "k")s t hp None ltac:(vm_compute;reflexivity)M H A Lim Run Logic.I)as(stop&Ptr&_&Grow&_).
pose proof(Yf5C s t bs tx msg fence first O hp spec "k" key Tables Member M K Run(or_intror(or_introl eq_refl))H)as Mutable.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&B&_).
assert(Inner:forall q b len a,List.In q L ->YZ q b len ->YB b len a ->memory t a=memory s a).
{ intros q b len a I Seg Cell;apply(Keep b len a);[right;exists q;auto|exact Cell]. }
pose proof(Yf47 s t bs pl rows n bo arr tx log builder msg fence first L hp stop RM Ext H Ptr Grow Dom B Inner Own)as Et.
destruct RM as(h&old&fresh&warm&Lay).
pose proof(Yc3 s hp h H(proj1 Lay))as E;subst h.
destruct Own as(top&old' &fresh' &warm' &Pt&Al&Hi&BT&TF&FM&MF&Fh&Bs&Ts&Bl&Tl&Wl&Gr&ND&Bounds).
pose proof(Yc3 t stop top Ptr Pt)as E;subst top.
pose proof Lay as(_&_&_&_&_&_&_&_&Bs0&Ts0&_).
refine(Yf4P s t bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo hp stop old fresh warm old' fresh' warm' L
Rows Lay _ Grow After Dom B _ _ _ Et Mutable _).
+refine(conj Pt(conj Al(conj Hi(conj BT(conj TF(conj FM(conj MF(conj Fh(conj Bs(conj Ts(conj Bl(conj Tl(conj Wl(conj _(conj ND _))))))))))))))).
*exact(Yf2S t stop _ O _(fun b len Own=>or_introl Own)Gr).
*intros b len Own;exact(Bounds b len(or_introl Own)).
+intros name I;destruct I as[<-|[<-|[<-|[<-|[<-|[]]]]]];try congruence;apply(Yfyl s t _(proj1 M)Run);cbn;auto.
+intros a Cell;exact(Keep tx 72 a TxR Cell).
+intros a Cell;apply(Keep log YJ a);[left;left;left;right;right;right;left;right;split;reflexivity|exact Cell].
+intros q I b len a;exact(Inner q b len a I).
Qed.
End QbNI.
Module QbNJ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import panLang.
Import Qeb QgJ QlS QcI QGo Qjp QbMa QbMb Qwc QbMc Qqz QbNI QbMe Qar QY QT Qag QU QnK Qax QQ Qa6 Qs4 Qac QN Qas QnQ Qne Qaz QaQ Qae Qbq QaW Qcp.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Local Example setter_ws:keeps_key(strlit "ws")Ynm(Yi guestFn_htab_set)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma Yfyn {F}(s t:state 64 F)ws item kb bs pl rows n bo arr tx log builder msg fence first tab key value ret:YbG s ws item kb bs pl rows n bo arr tx log builder msg fence first ->YfxP s bs tx tab ->YfxK s(Ymu ws item bs pl rows n bo arr tx log builder fence first)tab key ->mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(Yi guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->YbG t ws item kb bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros P Slot Q M T K V Run.
pose proof(YEW s ws item kb bs pl rows n bo arr tx log builder msg fence first P)as Tables.
set(O:=Ymu ws item bs pl rows n bo arr tx log builder fence first).
assert(BsR:O bs 80)by(left;left;left;left;split;reflexivity).
assert(TxR:O tx 72)by(left;left;right;split;reflexivity).
assert(MsgR:O fence(w2n first-w2n fence))by(left;right;split;reflexivity).
destruct(YfxR s t bs tx msg fence first tab key value ret O BsR TxR MsgR M Tables Slot Q T K V Run)as(Post&Keep&_).
pose proof Tables as(hp&_&_&_&H&Al&Lim&_).
destruct(YoX s t hp ret M H Al Lim Run)as(_&stop&Ptr&_&Grow&Cap).
destruct P as((h&Old&_&_&Low&C) &A&Gap&_).
refine(YPq t ws item kb bs pl rows n bo arr tx log builder msg fence first _ A Gap Post).
unfold Yo in Old,H;rewrite H in Old;injection Old as<-.
destruct Post as(h' &_&_&_&Hp&Align&_).
unfold Yo in Hp,Ptr;rewrite Ptr in Hp;injection Hp as<-.
exists stop;refine(conj Ptr(conj Align(conj Cap(conj Low _)))).
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
refine(Yiz s t hp stop ws item C Grow _ D B _).
- exact(Yar _ _(proj1 decoder_keeps_ws) (_,s)(proj1 M)setter_ws _ _ Run).
- intros b len a Reg Cell;exact(Keep b len a(or_intror Reg)Cell).
Qed.
Lemma Yfyo {F}(head s t:state 64 F)bs pl rows n bo arr tx log buf cell dir msg fence first floor packet endp ws cache kb:let builder:=BuilderKeyBuffer buf in
Ybr head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet endp s ->YbG s ws cache kb bs pl rows n bo arr tx log builder msg fence first ->Yak bs tx ->mapped s ->Ya s(strlit "k")(YE bs) ->evaluate(YdZ 24 "k",s)=(None,t) ->YbG t ws cache kb bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros builder Before Prefix Order M K Run.
pose proof(proj1(proj1 Before))as Tables.
set(spec:=Build_record_table 24 52 56 32).
assert(Member:List.In spec tx_rows)by(unfold spec,tx_rows;cbn[List.In];tauto).
pose proof Tables as(hp&os&fs&warm&H&A&Lim&_&_&_&_&_&_&Tsg&_&Tx&_).
destruct(Ybn s tx _ _ spec Tx Member)as(pre&item&post&Parts& (Slot&_)).
set(tab:=Yx item).
set(key:=YE bs).
destruct(Ylk s t 24 "k" tx tab key(proj1 M)Tsg Slot K Run)as(en&fin&ret&T&Key&V&Entry&Body&Exit).
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact M).
assert(SlotE:Yj en tx 24=Word tab)by(change(Yj(Yl en)tx 24=Word tab);rewrite Entry;exact(proj2 Slot)).
pose proof(Yco head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet endp s en Entry Before)as Pre.
assert(Mark:YfxP en bs tx tab)by(right;exists spec;split;[exact Member|split;[cbn;tauto|exact SlotE]]).
pose proof(active_key_region bs pl rows n bo arr tx log builder)as Reg.
apply(YcK fin t ws cache kb bs pl rows n bo arr tx log builder msg fence first Exit).
refine(Yfyn en fin ws cache kb bs pl rows n bo arr tx log builder msg fence first tab key(n2w 1)ret(YcK s en ws cache kb bs pl rows n bo arr tx log builder msg fence first Entry Prefix)Mark _ Me T Key V Body).
refine(Yfyk head en bs pl rows n bo arr tx log buf cell dir msg fence first floor packet endp tab _ Pre SlotE _ Order).
left;now left.
Qed.
Lemma Yfyp {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first ws cache kb key result:YbG s ws cache kb bs pl rows n bo arr tx log builder msg fence first ->YeW s bs key ->mapped s ->Ya s(strlit "addr")key ->evaluate(Yi guestFn_record_pre_state_read,s)=(Some(panSem.Return result),t) ->YbG t ws cache kb bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros Prefix Ready M K Run.
pose proof(YEW s ws cache kb bs pl rows n bo arr tx log builder msg fence first Prefix)as Tables.
pose proof Tables as(hp&os&fs&warm&H&A&Lim&_&_&_&_&_&Bsg&_).
destruct(YfxX s bs key hp H A Ready)as(tab&Slot&Target).
destruct(YoV s t bs tab result(proj1 M)Bsg Slot Run)as(en&fin&ret&addr&Entry&Exit&Input&T&Key&V&Body).
unfold Ya in K,Input;rewrite K in Input;injection Input as<-.
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact M).
assert(SlotE:Yj en bs 72=Word tab)by(change(Yj(Yl en)bs 72=Word tab);rewrite Entry;exact(proj2 Slot)).
assert(TargetE:mark_key en tab key).
{ destruct Target as(h&r&P&Rq&Row&Q);exists h,r;split.
- change(Yo(Yl en)h);now rewrite Entry.
- exact(conj Rq(conj(Yib s en h r Entry Row)Q)). }
apply(YcK fin t ws cache kb bs pl rows n bo arr tx log builder msg fence first Exit).
exact(Yfyn en fin ws cache kb bs pl rows n bo arr tx log builder msg fence first tab key(n2w 1)ret(YcK s en ws cache kb bs pl rows n bo arr tx log builder msg fence first Entry Prefix)
(or_introl SlotE) (YfxL en _ tab key TargetE)Me T Key V Body).
Qed.
End QbNJ.
Module QbNK.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import Parameters.
Import panLang.
Import QbEk QY QT Qa2 FirstDirectRows Qvl QZ QbD Qap QFy QaF Qh2 QdE QQ Qa6 Qg2 Qce QJ QN Qaz Qbv.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Import list.
Import ListNotations.
Local Example warm_globals:forallb(fun k=>call_global_check k(enabled(YFr k))(Yi guestFn_warm_storage_key))frame_keys=true.
Proof. vm_compute;reflexivity. Qed.
Lemma Yfyq {F}(x z:state 64 F)ev rec floor:YH ev ->floor<=w2n ev ->
(forall k,List.In k frame_keys ->FLOOKUP(globals z)k=FLOOKUP(globals x)k) ->
(forall addr,floor<=w2n addr ->memory z addr=memory x addr) ->Ya5 x ev rec ->Ya5 z ev rec.
Proof.
intros(_&Roof&_)Gap Gk Mem(V&C&B&Stack).
change(w2n ev+280<=2965299200)in Roof.
assert(Upper:forall i,i<=232 ->Yj z ev i=Yj x ev i).
{ intros i Small;unfold Yj;apply Mem;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
split;[unfold YF;rewrite Gk by(cbn;tauto);exact V|split;[rewrite Gk by(cbn;tauto);exact C|split;[unfold Ybh in*;rewrite Gk by(cbn;tauto);exact B|]]].
destruct Stack as(base&h&cap&fp&top&Facts);exists base,h,cap,fp,top;rewrite !Upper by lia;rewrite !Gk by(cbn;tauto);exact Facts.
Qed.
Lemma Yfyr {F}(x z:state 64 F)bs pl rows n bo arr tx log builder msg fence first ev rec a b args p ls rt v:mapped x ->YH ev ->Ya5 x ev rec ->Ydc x bs pl rows n bo arr tx log builder msg fence first ev a b ->FLOOKUP(globals x)sk_key=Some(ValWord(YE bs)) ->Yak bs tx ->QJ.entry_call x(strlit "warm_storage_key")args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->Ya5 z ev rec.
Proof.
intros M Fr Live(R&_&Links)K Order En Body.
pose proof(proj1 M)as C.
pose proof(Qh2.lookup_body _ _ _ _ _ _ _ _ _ C En Yv7)as ->.
refine(Yfyq x z ev rec scratchStart Fr(proj1 Fr)_ _ Live).
- intros k In;exact(YbI k _(@YmU F k)_(proj1(forallb_forall _ _)warm_globals k In)
(set_locals ls(dec_clock x))z _ C Body).
- pose proof(YhM x(set_locals ls(dec_clock x))_ _ _ _ _ _ _ _ _ _ _ _ R eq_refl eq_refl eq_refl eq_refl)as R'.
exact(YfaX(set_locals ls(dec_clock x))z ev bs pl rows n bo arr tx log builder msg fence first v
M R' (proj1 Live)Fr Links K Order Body).
Qed.
End QbNK.
Module QpP.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QdU QaC QT QN QU Qak Qdr Qap Qac QaY Qaw Qfi QgQ QaO Qou Qec QY QaG QcJ.
Import asm.
Import QQc Quc QaL QjU QQA Qg5 Qeo Qbc QSd QIp QQ QbR Qa1 Qat QaE QfN Qr5 QJ QQ6.
Import alignment.
Import QcZ Q5s Q5Z Qjl Qbc Qae QaCn Qad QeP QlC Q6N QgA Qbb QaG QaL Qak QU Qay Qap QdI Qi6 QaH Qaq QY QzS Qa5 QZ Qos QaY QaC QN QT QCG QmI QQ Qb9Y QgZ Qeo.
Import Parameters SourceSemantics.
Import QnU Qmk QaDr Qnl QdO Qa0 QaN0.
Import QaDs QOa QaCO QaAj QRY Q5Q Q6e QayO Qvk QxB Qb9T Qx4 Qbc QLU QdO QQ Qef QaCG QaC3 QMB QJk QwP QOB Qac Qb9Z QRf Qou QuW Qb9X Q2j QXf QlD QaS Q6M QcQ QzS Q6N Qy5 QkH QPf Qab QJ2 QyQ QLs.
Import SourceAllocation.
Import QAT Qb9w QXR Qb9z Q7A Q2j QbAA Qkk QfQ QoS QbO Qaq Qip QzS QOd QbV Qa8 Qs5 QEM QDA QG1 QiJ QHF QdH Qb0 Qce QdZ Qqn.
Import QT QN QU QbU Qa2 Qbt Qbk QdL Qi7 QaP Qap QZ QY QaF Qjx Qeh QaK QaJ FrameIterationWork QJ Qac.
Import Parameters.
Import QkP Qc0 Qbo Qag QbX Qf5 Qak QY Qhy Qe0 Qam Qao Qbg Qa6 QhI Qe3 Qaf Qe5 QbD QaJ Qlv QaE Qat QkX QiX Qnz QlM QdE QQR QSA QdV QVr QVA QVI QBe Qi1 Qjo QpS Qa8 Qd5.
Import QoF Qdv Qki Qei Qx9 QW2 QcZ Qk5 QV5 QIT QpL QPz QJw QaG QaL Qbl QcY Qxb Qo1 Qka QmH Qae9 QSC Qrk QAF QSJ QOd QiJ QbO Qs5 Qaq Qkz QBq Qad6 QGE QaS Qae QDA QG1 QdH Qce QdZ Qqn Qgk QkM Qqe QaU QeU QjV QaF Qgx Qd2 Q5S Qkk Qvd QWw QeN QaR Qbd QaW QaA Qa9 QaI Qd6 Qbh QR8 QkJ QEM.
Import QbCw ProtectedGlobal Q54 QbCv Q1L Qyw Q5K QbD8.
Import Qik Qd3 Qau QSf Qes QwS QPS QoS QfQ.
Import QbD7 QbCy Qa2 QbU QEL QCF Qo3 Qad QbI Qaw Qjn Qeq Qbe Qbu QQ QbD6 QbCx QbAN QyR Qay Qhv Qnq SiteTracker Qbn Qah QJb Qj2 Qgq Qh5 Qqy Qfa Qye Qi2 QC2 QlJ.
Import Qh7 QZ QbK QeF Qab Qaa QEh Qnj QVc Qt2 Qb0.
Import SourceSemantics.
Import QbDA QaJ Qil QqQ Qe5 Qgx QV7 Qgq Qd2 Qac Qvd QeN QaE QbDF QbDJ QbDL Q0E Qks Qyj Qby Qrk QbDK QaG QGi Qa61 Qa2 Qbl Qcx Qe0 Qpi QbDI Qrq QqV Q1L QJb Qbg Qj2 QaB.
Import Qyw Qd3 Qau QbK QyR QjI Qk7 Qot QhN Qkh Qbe Qfb Qkx Qye Qi2 QbU QeF Qbu QaL Qbb QhK Qo3 Qh7 SiteTracker.
Import Q8y QEr QaN Qpa.
Import QbDM QeN QbDC QkJ.
Import Qat QaE QT QN QpL Qgk Qak QaZ QU QQ QY QhO QcY Qap Qa8 Qxd QBX Qmt QiO QaL QaG Qa5 Qa0 QaO Qom QqV Ql8 QaY Qay QeY Qyj Qks Qrl QaN Qbp Qcf Qah QcD QB6 Qk5 Qbl Qa4 Qbf Qaw QeD QcH Qe8 QkU Qam Qth QuB QC3 QDj Qaf Qab Qaa Qau Qby Qcx QgQ Qaj QZ Qgp QiW QbD QnT QG QbG QJ QCz Qqi.
Import MessageFields QnW Qk9 Qdv QOq Qk1 QdZ QaF Qce.
Import QbDN QdV QR9 Qjz QwG Qfb QbDO QjF Qbg QDl Qd3 Qqv QJb Qfa QbDL Qpi.
Open Scope N_scope.
Local Opaque Yh guestAst evaluate.
Local Opaque Yh guestAst evaluate dispatcher.
 
Lemma Yfys {F}(s t o:state 64 F)ev rec:YH ev ->w2n rec+104<=w2n ev ->globals t=globals s ->
(forall a,(forall i,List.In i YjD ->a<>(ev+n2w i)%w) ->memory t a=memory s a) ->YdA o s ev rec ->YdA o t ev rec.
Proof.
intros Fe Gap Gl Keep(Sx&Os).
pose proof Fe as(Pf&Roof&_);change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n ev)in Pf.
pose proof(YcE s ev rec Sx)as Rlo.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Kp:forall a,(w2n a<w2n ev \/w2n ev+280<=w2n a \/exists j,List.In j[8;16;88;136;232] /\a=(ev+n2w j)%w) ->memory t a=memory s a).
{ intros a A;apply Keep;intros i I E;subst a.
assert(Ii:i<=216)by(cbn in I;intuition lia).
destruct A as[A|[A|(j&J&E)]];[rewrite Off in A by lia;lia|rewrite Off in A by lia;lia|].
apply(f_equal(@w2n 64))in E;rewrite !Off in E by(cbn in J;intuition lia);cbn in I,J;intuition lia. }
assert(Ro:forall off,off<64 ->w2n(rec+n2w off)%w=w2n rec+off)by(intros off O;apply Yq;change(dimword 64)with 18446744073709551616;lia).
split.
- apply(YfYW s t ev rec Fe Gap);[intros k _;rewrite Gl;reflexivity|intros i I;apply Kp;right;right;exists i;split;[cbn in*;intuition|reflexivity]|intros off O;apply Kp;left;rewrite Ro by lia;lia|exact Sx].
- intros a A;rewrite Kp;[exact(Os a A)|].
destruct A as([(off&L& ->)|Hi] &_);[left;rewrite Ro by lia;lia|right;left;exact Hi].
Qed.
Lemma Yfyt {F}(s t o:state 64 F)ev rec a e:Yvv YjD a e=true ->YH ev ->w2n rec+104<=w2n ev ->YdA o s ev rec ->evaluate(panLang.Store a e,s)=(None,t) ->YdA o t ev rec.
Proof.
intros Safe Fe Gap Bs Run;pose proof Run as E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s a)as[[[dst]| |]|]eqn:A,(eval s e)as[v|]eqn:V;try discriminate E.
destruct(mem_stores _ _ _ _)eqn:St in E;try discriminate E.
destruct(YAq _ _ _ s ev dst v Safe(proj1(proj1(proj1 Bs)))A V)as(i&scalar&In& -> & ->).
exact(Yfys s t o ev rec Fe Gap(proj2(Ybl _ _ _ _ Run))
(fun addr Away=>proj2(proj2(YbK _ _ _ _ _ _ A V Run))addr(Away i In))Bs).
Qed.
Lemma Yfyu {F}(s t o:state 64 F)ev rec:mapped s ->YH ev ->w2n rec+104<=w2n ev ->YdA o s ev rec ->evaluate(YpL,s)=(None,t) ->YdA o t ev rec.
Proof.
intros M Fr Gap Bs Run;pose proof(proj1(proj1(proj1 Bs)))as Ev.
assert(Gl:globals t=globals s).
{ apply fmap_eq_flookup;intro k;exact(YbI k _(Ybx k 3)(YpL)ltac:(vm_compute;reflexivity)s t None(proj1 M)Run). }
apply(Yfys s t o ev rec Fr Gap Gl);[|exact Bs].
rewrite evaluate_eqn in Run;cbn[YpL evaluate_body]in Run;destruct(eval s _)as[[[w]| |]|]eqn:Test;try discriminate Run.
destruct(negb _)in Run;[|rewrite evaluate_eqn in Run;injection Run as<-;reflexivity].
assert(Fn:FLOOKUP(panSem.code s)(strlit "credit_state_gas_refund")=Some([(strlit "amount",One)],(Yi guestFn_credit_state_gas_refund,One)))by(rewrite(proj1 M);vm_compute;reflexivity).
destruct(YVZ s t _ _(panLang.Const(n2w 183600))(n2w 183600)_ Fn eq_refl Run)as(out&z&Call& ->).
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in*end.
assert(Dom:forall i,List.In i[64;72;192] ->memaddrs s(ev+n2w i)%w).
{ intros i I;apply(Ycg s ev i M Fr);destruct I as[<-|[<-|[<-|[]]]];lia||reflexivity. }
pose proof(Yay5 entry z ev _ _ _(n2w 183600)out(proj1 M)Ev eq_refl Dom(Ybp entry ev 64)(Ybp entry ev 72)(Ybp entry ev 192)Call)as(_&_&_&Other).
intros addr Away;apply Other;apply Away;cbn[YjD List.In];auto 8.
Qed.
Lemma Yfyv {F}(s t o:state 64 F)ev rec r:mapped s ->YH ev ->w2n rec+104<=w2n ev ->YdA o s ev rec ->evaluate(YIX,s)=(r,t) ->YaX r ->YdA o t ev rec.
Proof.
intros M Fr Gap Qs Run Flow.
set(Q:=fun x=>YdA o x ev rec).
assert(Transfer:forall x y,Yy y=Yy x ->memaddrs y=memaddrs x ->be y=be x ->Q x ->Q y)by(intros x y E _ _ B;exact(Yrp o x y ev rec E B)).
assert(Calls:forall site f args,YcH f=true ->YN site f args ->YcF YIX s Q site f args)by(intros site f args Se Here;exact(Ykf YIX s o ev rec site f args M Fr Gap Se Here)).
exact(Yux YIX s Q Transfer _(Yo1 YIX s Q Transfer YcH Calls M 2)M YIX reject_push_effect s r t(reached_root _ _)Qs Run Flow).
Qed.
Lemma Yfyw {F}(s t o:state 64 F)ev rec rv:mapped s ->YH ev ->w2n rec+104<=w2n ev ->YdA o s ev rec ->evaluate(YP7,s)=(Some(panSem.Return rv),t) ->YdA o t ev rec.
Proof.
intros M Fr Gap Is Run;rewrite reject_refund_shape in Run.
destruct(YaD(YuF 64 "gas")_ _ _ _ eq_refl Run)as(u&A&Rest).
destruct(YaD(YuF 72 "reservoir")_ _ _ _ eq_refl Rest)as(v&B&End).
destruct(YaD YpL _ _ _ _ eq_refl End)as(w&Cond&Push).
pose proof(Yfyt s u o ev rec(Yfs(strlit "ev")64)(Op Add[Ya9(strlit "ev")64;Var Local(strlit "gas")])eq_refl Fr Gap Is A)as Iu.
pose proof(Yfyt u v o ev rec(Yfs(strlit "ev")72)(Op Add[Ya9(strlit "ev")72;Var Local(strlit "reservoir")])eq_refl Fr Gap Iu B)as Iv.
pose proof(YQ _ _ _ _ B(YQ _ _ _ _ A M))as Mv.
pose proof(Yfyu v w o ev rec Mv Fr Gap Iv Cond)as Iw.
exact(Yfyv w t o ev rec _(YQ _ _ _ _ Cond Mv)Fr Gap Iw Push Logic.I).
Qed.
 
Theorem Yfyx {F}(s t:state 64 F)ev rec flag:mapped s ->YH ev ->w2n rec+104<=w2n ev ->Yaz s ev rec ->evaluate(Ybo,s)=(Some(panSem.Return flag),t) ->flag<>ValWord(n2w 1) ->flag=ValWord(n2w 0) /\YdA s t ev rec.
Proof.
intros M Fr Gap Sx Run Reject.
pose proof Sx as((Ev&Cur& (empty&Empty) &Placed) &_).
destruct(YfSe s t ev empty flag(proj1 M)Ev Empty Run Reject)as(Zero&u&last&At&Branch&End&Gl&Mem).
split;[exact Zero|].
pose proof(path_mapped _ _ _ _ M At)as Mu.
assert(Iu:YdA s u ev rec).
{ apply(Yfys s u s ev rec Fr Gap Gl);[|exact(conj Sx(fun a _=>eq_refl))].
intros addr Away;apply Mem;intros i In;apply Away;cbn[YjD List.In]in*;tauto. }
pose proof(Yfyw u last s ev rec flag Mu Fr Gap Iu Branch)as Il.
apply(Yrp s last t ev rec);[|exact Il].
unfold Yy;rewrite(f_equal(@memory 64 F)End:memory t=memory last),(f_equal(@globals 64 F)End:globals t=globals last);reflexivity.
Qed.
Definition rjbL {F}(o:state 64 F)ev rec(x:state 64 F):=YdA o x ev rec/\Yad x ev/\Y8 x.
Lemma rjbL_data {F}(o x y:state 64 F)ev rec:Yy y=Yy x ->rjbL o ev rec x ->rjbL o ev rec y.
Proof.
intros E(Ix&Bf&Ba);split;[exact(Yrp o x y ev rec E Ix)|split].
- exact(Yem x y ev E Bf).
- unfold Y8,YaK in*;rewrite(f_equal snd E:globals y=globals x);exact Ba.
Qed.
Lemma Yfyy {F}(s t o:state 64 F)ev rec:YH ev ->w2n rec+104<=w2n ev ->globals t=globals s ->
(forall a,(w2n a<w2n ev \/w2n ev+280<=w2n a \/exists j,List.In j[8;16;24;32;40;88;136;232] /\a=(ev+n2w j)%w) ->memory t a=memory s a) ->YdA o s ev rec ->YdA o t ev rec.
Proof.
intros Fe Gap Gl Kp(Sx&Os).
pose proof Fe as(Pf&Roof&_);change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n ev)in Pf.
pose proof(YcE s ev rec Sx)as Rlo.
assert(Ro:forall off,off<64 ->w2n(rec+n2w off)%w=w2n rec+off)by(intros off O;apply Yq;change(dimword 64)with 18446744073709551616;lia).
split.
- apply(YfYW s t ev rec Fe Gap);[intros k _;rewrite Gl;reflexivity|intros i I;apply Kp;right;right;exists i;split;[cbn in*;intuition|reflexivity]|intros off O;apply Kp;left;rewrite Ro by lia;lia|exact Sx].
- intros a A;rewrite Kp;[exact(Os a A)|].
destruct A as([(off&L& ->)|Hi] &_);[left;rewrite Ro by lia;lia|right;left;exact Hi].
Qed.
Lemma rjbL_write {F}(s t o:state 64 F)ev rec:YH ev ->w2n rec+104<=w2n ev ->globals t=globals s ->
(forall a,(w2n a<w2n ev \/w2n ev+280<=w2n a \/exists j,List.In j[8;16;24;32;40;88;136;232] /\a=(ev+n2w j)%w) ->memory t a=memory s a) ->rjbL o ev rec s ->rjbL o ev rec t.
Proof.
intros Fe Gap Gl Kp(Ix&Bf&Ba).
split;[exact(Yfyy s t o ev rec Fe Gap Gl Kp Ix)|split].
- apply(YiV s t ev);[rewrite Gl;reflexivity| |exact Bf].
intros i I;unfold Yj;apply Kp;right;right;exists i;split;[destruct I as[->|[->| ->]];cbn;tauto|reflexivity].
- unfold Y8,YaK in*;rewrite Gl;exact Ba.
Qed.
Lemma Yfyz {F}(x z o:state 64 F)ev rec a e r:Yvv[72;184]a e=true ->YH ev ->w2n rec+104<=w2n ev ->rjbL o ev rec x ->evaluate(panLang.Store a e,x)=(r,z) ->YaX r ->rjbL o ev rec z.
Proof.
intros Sq Fe Gap Ix Run Flow.
pose proof Ix as((Sx&_) &_);pose proof(proj1(proj1 Sx))as Ev.
pose proof Fe as(Pf&Rf&_);change scratchEnd with 2965299200 in Rf.
assert(Off:forall i,i<=280 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply Yq;change(dimword 64)with 18446744073709551616;lia).
pose proof Run as E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval x a)as[[[dst]| |]|]eqn:A,(eval x e)as[v|]eqn:V;try(injection E as<- <-;cbn in Flow;contradiction).
destruct(mem_stores _ _ _ _)eqn:St in E;try(injection E as<- <-;cbn in Flow;contradiction).
injection E as<- _.
destruct(YAq _ _ _ x ev dst v Sq Ev A V)as(i&wv&In& -> & ->).
apply(rjbL_write x z o ev rec Fe Gap(proj2(Ybl _ _ _ _ Run)));[|exact Ix].
intros addr Aw;apply(proj2(proj2(YbK _ _ _ _ _ _ A V Run)));intro E0;subst addr.
destruct Aw as[Aw|[Aw|(j&J&E1)]];
[rewrite Off in Aw by(cbn in In;intuition lia);lia|rewrite Off in Aw by(cbn in In;intuition lia);cbn in In;intuition lia|apply(f_equal(@w2n 64))in E1;rewrite !Off in E1 by(cbn in In,J;intuition lia);cbn in In,J;intuition lia].
Qed.
Lemma YFA {F}(start x z o:state 64 F)site ev rec args p ls rt r:panSem.code start=Yh ->reached QG.entry_call start site x ->YN site(strlit "extend_memory")args ->mapped x ->YH ev ->w2n rec+104<=w2n ev ->rjbL o ev rec x ->QJ.entry_call x(strlit "extend_memory")args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(r,z) ->Yaf r ->rjbL o ev rec z.
Proof.
intros Cs Root Here Mx Fe Gap((Sx&Ox) &Bf&Ba)Enter Body Fl.
assert(Fn:FLOOKUP Yh(strlit "extend_memory")=Some([(strlit "expand_by",One)],(Yda,One)))by(vm_compute;reflexivity).
pose proof Enter as(vs&_&Found&_);pose proof(Yaj _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Found)as ->.
set(u:=set_locals ls(dec_clock x))in*.
assert(Hit:reached QG.entry_call start Yda u).
{ eapply reached_child;[exact Root|];destruct site;cbn[YN]in Here;try contradiction;destruct Here as[-> ->];econstructor;exact Enter. }
assert(Mu:mapped u)by exact Mx.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
exact(Ykm _(YjV 4)Yda ltac:(vm_compute;reflexivity)u z _(proj1 Mx)Body). }
destruct(Yr0 start u Cs Hit)as(amount&Arg&Small).
destruct(Ypu u z ev rec amount rv Mu Fe Gap Ba Bf Sx Arg Small Body)as(Sz&Bz&Az&_&Hz&_).
split;[split;[exact Sz|]|exact(conj Bz Az)].
intros a A;rewrite(Hz a);[exact(Ox a A)|..].
+destruct A as([(off&L& ->)|Hi] &_);[rewrite Yq by(change(dimword 64)with 18446744073709551616;pose proof Fe as(_&Rf&_);change scratchEnd with 2965299200 in Rf;lia);lia|pose proof(YcE x ev rec Sx);lia].
+intro E;destruct A as([(off&L& ->)|Hi] &_);apply(f_equal(@w2n 64))in E;pose proof Fe as(Pf&Rf&_);change scratchEnd with 2965299200 in Rf;change(scratchStart<=w2n ev)in Pf;rewrite !Yq in E by(change(dimword 64)with 18446744073709551616;lia);lia.
+intro E;destruct A as([(off&L& ->)|Hi] &_);apply(f_equal(@w2n 64))in E;pose proof Fe as(Pf&Rf&_);change scratchEnd with 2965299200 in Rf;change(scratchStart<=w2n ev)in Pf;rewrite !Yq in E by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
 
Theorem Yfz0 {F}(start e y o:state 64 F)f0 ev rec r:
(f0=guestFn_op_staticcall \/f0=guestFn_op_delegatecall) ->panSem.code start=Yh ->reached QG.entry_call start(Yi f0)e ->mapped e ->YH ev ->w2n rec+104<=w2n ev ->
(forall site f args,Ydx Yh4 f=true ->f<>strlit "extend_memory" ->YN site f args ->YcF(YdM(Yi f0))e(rjbL o ev rec)site f args) ->rjbL o ev rec e ->evaluate(YdM(Yi f0),e)=(r,y) ->YaX r ->rjbL o ev rec y.
Proof.
intros Kind Cs Root M Fe Gap Writers Ie Run Flow.
set(Q:=rjbL o ev rec).
assert(T:forall x z,Yy z=Yy x ->memaddrs z=memaddrs x ->be z=be x ->Q x ->Q z)by(intros x z E _ _;exact(rjbL_data o x z ev rec E)).
assert(Check:Yj9 YpH(effect_function YwA 5)(YdM(Yi f0))=true)by(destruct Kind as[-> | ->];[exact(proj1 launch_prefix_checked)|exact(proj2 launch_prefix_checked)]).
refine(YAp _ e Q T _(Yo1 _ _ Q T YwA _ M 5)M YpH _ _ Check e r y(reached_root _ _)Ie Run Flow).
- intros site f args B Here x p ls rt r0 z At Ix Enter Body Fl.
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof Ix as((Sx&Ox) &Bf&Ba).
pose proof(proj1(proj1 Sx))as Ev.
unfold YwA in B;repeat rewrite orb_true_iff in B;destruct B as[[[[[Rd|Chg]|Cost]|Pop]|Mask]|Wr].
+assert(Ar:arithmetic_reader 5 f=true).
{ unfold YHQ in Rd;apply Ymj in Rd;exact(proj1(forallb_forall _ _)launch_readers f Rd). }
exact(reader_invocation _ e Q f Ar T M site args Here x p ls rt r0 z At Ix Enter Body Fl).
+apply bool_decide_spec in Chg;subst f.
pose proof(Ykf _ e o ev rec site(strlit "charge_gas")args M Fe Gap eq_refl Here x p ls rt r0 z At(proj1 Ix)Enter Body Fl)as Bz0.
destruct(YvA _ e ev rec M Fe site(strlit "charge_gas")args(or_intror(or_introl eq_refl))Here x p ls rt r0 z At(conj Sx(conj Bf Ba))Enter Body Fl)as(_&Bz&Az).
exact(conj Bz0(conj Bz Az)).
+apply bool_decide_spec in Cost;subst f.
pose proof Enter as(vs&_&Found&_).
destruct r0 as[[| | | |rv|tag ex|evt]|];try contradiction.
*assert(Fn:FLOOKUP Yh(strlit "extend_memory_cost2")=Some(
[(strlit "s1",Comb[One;One;One;One]);(strlit "n1",Comb[One;One;One;One]);(strlit "s2",Comb[One;One;One;One]);(strlit "n2",Comb[One;One;One;One])],
(Yi guestFn_extend_memory_cost2,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(Yaj _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Found)as Bq;subst p.
destruct(YQC(set_locals ls(dec_clock x))z ev(Yaa(memory x)ev 32)rv(proj1 Mx)Ev(Ybp _ _ _)Body)as(Mf&Gf).
destruct(evaluate_invariants _ _ _ _ Body)as(D&_&B0&_).
apply(T x z);[unfold Yy;rewrite Mf,Gf;reflexivity|exact D|exact B0|exact Ix].
*change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
exact(YjE(p,set_locals ls(dec_clock x))(proj1 Mx)(Yr4 x _ args p ls rt(proj1 Mx)Enter(proj1 cost2_tags))_ _ Body ex eq_refl).
+apply bool_decide_spec in Pop;subst f.
pose proof(Ykf _ e o ev rec site(strlit "stack_pop")args M Fe Gap eq_refl Here x p ls rt r0 z At(proj1 Ix)Enter Body Fl)as Bz0.
destruct(YvA _ e ev rec M Fe site(strlit "stack_pop")args(or_introl eq_refl)Here x p ls rt r0 z At(conj Sx(conj Bf Ba))Enter Body Fl)as(_&Bz&Az).
exact(conj Bz0(conj Bz Az)).
+apply bool_decide_spec in Mask;subst f.
pose proof Enter as(vs&_&Found&_).
assert(Lg:=Found);rewrite(proj1 Mx)in Lg.
destruct r0 as[[| | | |v|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Fl;subst tag;exfalso;exact(Ynd 4(strlit "to_address_masked")ltac:(vm_compute;reflexivity)vs p ls rt Lg(set_locals ls(dec_clock x))z ex(proj1 Mx)Body). }
assert(Fn:FLOOKUP Yh(strlit "to_address_masked")=Some([(strlit "v",Comb[One;One;One;One])],(Yi guestFn_to_address_masked,One)))by(vm_compute;reflexivity).
pose proof(Yaj _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Found)as ->.
pose proof Fe as(Pf&Rf&_);change scratchEnd with 2965299200 in Rf.
assert(Roof:w2n ev+280<=dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
destruct(YwL(set_locals ls(dec_clock x))z ev v(proj1 Mx)Ev ltac:(lia)Body)as(Gl&Mem).
apply(rjbL_write x z o ev rec Fe Gap Gl);[|exact Ix].
assert(Off:forall i,i<=280 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply Yq;change(dimword 64)with 18446744073709551616;lia).
intros a[A|[A|(j&J& ->)]];apply Mem;[left;lia|right;lia|left;rewrite Off by(cbn in J;intuition lia);cbn in J;intuition lia].
+destruct(classic(f=strlit "extend_memory"))as[->|Ne];[|exact(Writers site f args Wr Ne Here x p ls rt r0 z At Ix Enter Body Fl)].
destruct(YgQ Yhd _ _ _ _ _ _ _ _ Root At Here)as(site' &Root' &Here').
exact(YFA start x z o site' ev rec args p ls rt r0 Cs Root' Here' Mx Fe Gap Ix Enter Body Fl).
- intros q Sp x r0 z At Ix Body Fl;destruct q;try discriminate Sp.
exact(Yfyz x z o ev rec _ _ r0 Sp Fe Gap Ix Body Fl).
Qed.
Lemma YMK {F}(s t o:state 64 F)ev rec stmt fuel r:Yeh(effect_function YcH fuel)stmt=true ->mapped s ->YH ev ->w2n rec+104<=w2n ev ->YdA o s ev rec ->evaluate(stmt,s)=(r,t) ->YaX r ->YdA o t ev rec.
Proof.
intros Check M Fr Gap Qs Run Flow.
set(Q:=fun x=>YdA o x ev rec).
assert(Transfer:forall x y,Yy y=Yy x ->memaddrs y=memaddrs x ->be y=be x ->Q x ->Q y)by(intros x y E _ _ B;exact(Yrp o x y ev rec E B)).
assert(Calls:forall site f args,YcH f=true ->YN site f args ->YcF stmt s Q site f args)by(intros site f args Se Here;exact(Ykf stmt s o ev rec site f args M Fr Gap Se Here)).
exact(Yux stmt s Q Transfer _(Yo1 stmt s Q Transfer YcH Calls M fuel)M stmt Check s r t(reached_root _ _)Qs Run Flow).
Qed.
 
Theorem Yfz1 {F}(start e t:state 64 F)f0 ev rec ret:
(f0=guestFn_op_staticcall \/f0=guestFn_op_delegatecall) ->panSem.code start=Yh ->reached QG.entry_call start(Yi f0)e ->mapped e ->YH ev ->w2n rec+104<=w2n ev ->
(forall site f args,Ydx Yh4 f=true ->f<>strlit "extend_memory" ->YN site f args ->YcF(YdM(Yi f0))e(rjbL e ev rec)site f args) ->Yaz e ev rec ->Yad e ev ->Y8 e ->evaluate(Yi f0,e)=(Some(panSem.Return ret),t) ->exists en mid flag,reached(Yi f0)e(Yi guestFn_generic_call)en/\
evaluate(Yi guestFn_generic_call,en)=(Some(panSem.Return flag),mid) /\Ymd en/\
rjbL e ev rec en/\(flag=ValWord(n2w 1) ->Yl t=Yl mid) /\
(flag<>ValWord(n2w 1) ->YdA e t ev rec/\Yad t ev).
Proof.
intros Kind Cs Root M Fe Gap Writers Sx Bf Ba Run.
assert(K:exists op,(op=244 \/op=250) /\fst(YkC(Yi f0))=fst(YkC(Yoy op)))by(destruct Kind as[->| ->];[exists 250|exists 244];auto).
destruct K as(op&Op&Args).
assert(Cut:prefix_target Yhd[] (Yi f0)=Some(DecCall(strlit "started")One(strlit "generic_call")(fst(YkC(Yi f0)))QEr.after_started))by(destruct Kind as[->| ->];reflexivity).
destruct(YfSq op _ e t ret Op Args Cut M Run)as(pre&en&mid&flag&post&fin&Pre&Data&Inner&Call&Qg&One&Fp&Mp&Tail&End).
assert(Ie:rjbL e ev rec e)by(split;[exact(conj Sx(fun a _=>eq_refl))|exact(conj Bf Ba)]).
pose proof(Yfz0 start e pre e f0 ev rec None Kind Cs Root M Fe Gap Writers Ie Pre Logic.I)as Ipre.
assert(Ien:rjbL e ev rec en)by exact(rjbL_data e pre en ev rec(eq_sym Data)Ipre).
exists en,mid,flag;split;[exact Inner|split;[exact Call|split;[exact Qg|split;[exact Ien|split;[exact One|]]]]].
intro Rej.
pose proof(path_mapped _ _ _ _ M Inner)as Men.
pose proof Ien as((Sen&Oen) &Ben&_).
destruct(Yfyx en mid ev rec flag Men Fe Gap Sen Call Rej)as(_&Bm).
assert(Im:YdA e mid ev rec)by(split;[exact(proj1 Bm)|intros a A;rewrite(proj2 Bm a A);exact(Oen a A)]).
assert(Ipost:YdA e post ev rec).
{ apply(Yrp e mid post ev rec);[|exact Im].
unfold Yy;rewrite(f_equal(@memory 64 F)Fp:memory post=memory mid),(f_equal(@globals 64 F)Fp:globals post=globals mid);reflexivity. }
pose proof(YMK post fin e ev rec QEr.after_started 1 _ started_tail_checked Mp Fe Gap Ipost Tail Logic.I)as Ifin.
destruct(YfSo en mid ev rec flag Men Fe(conj(proj1 Sen)Ben)Call Rej)as(_&Bmid).
assert(Bpost:YiQ post ev rec).
{ apply(YsA mid post ev rec);[|exact Bmid].
unfold Yy;rewrite(f_equal(@memory 64 F)Fp:memory post=memory mid),(f_equal(@globals 64 F)Fp:globals post=globals mid);reflexivity. }
pose proof(Ysz QEr.after_started post fin ev rec 1 _ started_tail_checked Mp Fe Bpost Tail Logic.I)as Bfin.
assert(Et:Yy t=Yy fin)by(unfold Yy;rewrite(f_equal(@memory 64 F)End:memory t=memory fin),(f_equal(@globals 64 F)End:globals t=globals fin);reflexivity).
split;[exact(Yrp e fin t ev rec Et Ifin)|exact(proj2(YsA fin t ev rec Et Bfin))].
Qed.
Import QbDM QeN QbDC QkJ.
Local Opaque Yh guestAst evaluate dispatcher.
Import Qfb.
Local Example refund_quiet_l:evm_free YeH YpL=true.
Proof. vm_compute;reflexivity. Qed.
 
Lemma Yfz2 {F}(s t o:state 64 F)ev rec rv:mapped s ->YH ev ->w2n rec+104<=w2n ev ->YdA o s ev rec ->evaluate(YP7,s)=(Some(Exception evm_tag rv),t) ->YdA o t ev rec.
Proof.
intros M Fr Gap Is Run;rewrite reject_refund_shape in Run.
destruct(YFL(YuF 64 "gas")_ s t rv(proj1 M)eq_refl Run)as(u&A&Rest).
destruct(YFL(YuF 72 "reservoir")_ u t rv(proj1(YQ _ _ _ _ A M))eq_refl Rest)as(v&B&End).
destruct(YFL YpL _ v t rv(proj1(YQ _ _ _ _ B(YQ _ _ _ _ A M)))refund_quiet_l End)as(w&Cond&Push).
pose proof(Yfyt s u o ev rec(Yfs(strlit "ev")64)(Op Add[Ya9(strlit "ev")64;Var Local(strlit "gas")])eq_refl Fr Gap Is A)as Iu.
pose proof(Yfyt u v o ev rec(Yfs(strlit "ev")72)(Op Add[Ya9(strlit "ev")72;Var Local(strlit "reservoir")])eq_refl Fr Gap Iu B)as Iv.
pose proof(YQ _ _ _ _ B(YQ _ _ _ _ A M))as Mv.
pose proof(Yfyu v w o ev rec Mv Fr Gap Iv Cond)as Iw.
exact(Yfyv w t o ev rec _(YQ _ _ _ _ Cond Mv)Fr Gap Iw Push eq_refl).
Qed.
Lemma Yfz3 {F}(x y o:state 64 F)ev rec fp sp m:YH ev ->w2n rec+104<=w2n ev ->Y8 x ->FLOOKUP(globals x)(strlit "frame_mem_ptr")=Some(ValWord fp) ->FLOOKUP(globals x)(strlit "scratch_ptr")=Some(ValWord sp) ->w2n fp<=w2n m ->w2n m<=w2n sp ->w2n sp<=w2n rec ->globals y=globals x|+ (strlit "scratch_ptr",ValWord m) ->
(forall a,w2n a<w2n fp \/w2n sp<=w2n a ->memory y a=memory x a) ->YdA o x ev rec ->YdA o y ev rec.
Proof.
intros Fr Gap Ga Fp Sp Lo Hi SpR G Keep(Sx&Ox).
pose proof Fr as(Pf&Roof&_);change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n ev)in Pf.
destruct Ga as(hp&fp' &sp' & (Hpg&Fpg&Spg) & (HpLo&HpHi&FpLo&FS&SpHi&_)).
rewrite Fp in Fpg;injection Fpg as<-;rewrite Sp in Spg;injection Spg as<-.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply Yq;change(dimword 64)with 18446744073709551616;lia).
pose proof(YcE x ev rec Sx)as Rlo.
assert(Ro:forall i,i<64 ->w2n(rec+n2w i)%w=w2n rec+i)by(intros i I;apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Hk:forall a,w2n sp<=w2n a ->memory y a=memory x a)by(intros a A;apply Keep;right;exact A).
assert(Kev:forall i,i<=232 ->memory y(ev+n2w i)%w=memory x(ev+n2w i)%w)by(intros i I;apply Hk;rewrite Off by lia;lia).
assert(Krec:forall i,i<64 ->memory y(rec+n2w i)%w=memory x(rec+n2w i)%w)by(intros i I;apply Hk;rewrite Ro by lia;lia).
assert(Gk:forall k,k<>strlit "scratch_ptr" ->FLOOKUP(globals y)k=FLOOKUP(globals x)k).
{ intros k Nk;rewrite G,FLOOKUP_UPDATE;destruct(decide _)as[Eq|_];[contradiction Nk;exact(eq_sym Eq)|reflexivity]. }
assert(Sm:FLOOKUP(globals y)(strlit "scratch_ptr")=Some(ValWord m)).
{ rewrite G,FLOOKUP_UPDATE;destruct(decide _)as[_|Ne];[reflexivity|contradiction Ne;reflexivity]. }
pose proof Sx as((E&Cur&Em&Plc) &Bk&Rc).
assert(Ev':YF y ev)by(unfold YF in*;rewrite Gk by discriminate;exact E).
assert(Cur':FLOOKUP(globals y)(strlit "cur_cont")=Some(ValWord rec))by(rewrite Gk by discriminate;exact Cur).
split.
{ split;[split;[exact Ev'|split;[exact Cur'|split;[unfold Ybh in*;rewrite Gk by discriminate;exact Em|]]]|split].
- destruct Plc as(b&h&c&fp2&top&Bb&H&C&Size&Limit&Floor&Fit&Top&Fpp&Lo2&Order&End).
rewrite Fp in Fpp;injection Fpp as<-.
exists b,h,c,fp,m;unfold Yj in*;rewrite !Kev by lia;rewrite(Gk(strlit "frame_mem_ptr"))by discriminate;rewrite Sm.
repeat split;try assumption;try reflexivity;lia.
- destruct Bk as(base&cap&top' &B8&C232&T&TR&Side).
exists base,cap,m;unfold Yj in*;rewrite !Kev by lia;repeat split;try assumption;lia.
- destruct Rc as(e' &r' &A&C&Fe&Lr&Gr&V).
unfold YF in A,E;rewrite E in A;injection A as<-;rewrite Cur in C;injection C as<-.
exists ev,rec;split;[exact Ev'|split;[exact Cur'|split;[exact Fe|split;[exact Lr|split;[exact Gr|]]]]].
destruct V as[V|V];[left;unfold Yj in*;rewrite Krec by lia;exact V|right;unfold Yaa in*;rewrite !Krec by lia;exact V]. }
intros a A;rewrite Hk;[exact(Ox a A)|].
destruct A as([(off&L& ->)|Hh] &_);[rewrite Ro by lia;lia|lia].
Qed.
Import Qat QaE QT QN QpL Qgk Qak QaZ QU QQ QY QhO QcY Qap Qa8 Qxd QBX Qmt QiO QaL QaG Qa5 Qa0 QaO Qom QqV Ql8 QaY Qay QeY Qyj Qks Qrl QaN Qbp Qcf Qah QcD QB6 Qk5 Qbl Qa4 Qbf Qaw QeD QcH Qe8 QkU Qam Qth QuB QC3 QDj Qaf Qab Qaa Qau Qby Qcx QgQ Qaj QZ Qgp QiW QbD QnT QG QbG QJ QCz Qqi.
Import MessageFields QnW Qk9 Qdv QOq Qk1 QdZ QaF Qce.
Import QbDN QdV QR9 Qjz QwG Qfb QbDO QjF Qbg Qpi QDl Qd3.
Local Opaque Yh guestAst evaluate dispatcher.
Lemma Yfz4 {F}(s t o:state 64 F)ev rec err:mapped s ->YH ev ->w2n rec+104<=w2n ev ->Y8 s ->child_arena s rec ->YdA o s ev rec ->evaluate(snd YxK,s)=(Some(Exception evm_tag err),t) ->YdA o t ev rec.
Proof.
intros M Fr Gap Ga Ar Is Run.
assert(Tr:forall x y,Yy y=Yy x ->YdA o x ev rec ->YdA o y ev rec)by(intros x y E;exact(Yrp o x y ev rec E)).
destruct(YDJ _ _ _ QCz.child_binding_cut _ _ _ _ _ _(reached_root _ s)Run)as[Early|(v&last&Path&Here&Bind)].
{ exact(Tr s t(Yf7 _(@Yd58 F)_ child_prefix_is_read_only s t _(proj1 M)Early)Is). }
destruct(YjU _ _ _ _ _ Path _ _ Bind)as(z&Back&Exit);rewrite Run in Back;injection Back as<-.
destruct(YfJ _ _ _ _ _ Path)as(w&Prefix&Data).
pose proof(Yf7 _(@Yd58 F)_ child_prefix_is_read_only s w None(proj1 M)Prefix)as Keep0.
pose proof(path_mapped _ _ _ _ M Here)as Mv.
assert(MGv:Yy v=Yy s)by exact(eq_trans(eq_sym Data)Keep0).
assert(Iv:YdA o v ev rec)by exact(Tr s v MGv Is).
assert(Cv:code v=Yh)by(rewrite(Ylt _ _ _ _ Here);exact(proj1 M)).
unfold child_msg_site,Ybo in Bind,Here;rewrite Yaow in Bind,Here.
assert(Avoid:@Y9w F(strlit "child_message")).
{ intros vs p ls rt Look x y ex Code Bad;destruct(YJt x vs p ls rt Look)as(-> &_).
exact(YjE(Yi guestFn_child_message,x)Code ltac:(vm_compute;reflexivity)_ _ Bad ex eq_refl). }
destruct(Yd82 true _ _ _ _(strlit "cm")One(strlit "child_message")Yaov launch_tail err Cv Avoid Here Bind)as(vs&b&ls&rt&val&mid&fin&Args&Look&R&Body&Launch&Tail&End).
rewrite Cv in Look;destruct(YJt(dec_clock v)vs b ls rt Look)as(-> &gas&bank&Typed).
destruct Ar as(fp&sp&Fp&Sp&Ofs).
assert(Gv:globals v=globals s)by exact(f_equal snd MGv).
assert(Fpv:FLOOKUP(globals v)(strlit "frame_mem_ptr")=Some(ValWord fp))by(rewrite Gv;exact Fp).
assert(Spv:FLOOKUP(globals v)(strlit "scratch_ptr")=Some(ValWord sp))by(rewrite Gv;exact Sp).
destruct(YQy(set_locals ls(dec_clock v))mid fp sp val Cv Spv Fpv ltac:(lia)Body)as(m& -> &Lo&Hi&Gm).
destruct(YWj(set_locals ls(dec_clock v))mid fp sp gas bank(ValWord m)Cv Spv Fpv ltac:(lia)Typed Body)as(region&Rlo&Rhi&Outside).
lazymatch type of Tail with evaluate(_,?u)=_=>set(site:=u)in*end.
assert(Cm:Ya site(strlit "cm")m)by(unfold site,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Cs:code site=Yh)by(rewrite(Ylt _ _ _ _ Launch);exact(proj1 M)).
pose proof(YfSv site fin m err Cs Cm Tail)as Same.
assert(Isite:YdA o site ev rec).
{ apply(Yfz3 v site o ev rec fp sp m Fr Gap);
[unfold Y8,YaK in*;rewrite Gv;exact Ga|exact Fpv|exact Spv|exact Lo|lia|lia|exact Gm| |exact Iv].
intros a A;apply Outside;unfold Yxi;lia. }
pose proof(Tr site fin Same Isite)as Ifin.
pose proof(eq_trans Exit End)as SF.
apply(Tr fin t);[|exact Ifin].
unfold Yy;rewrite(f_equal(@memory 64 F)SF:memory t=memory fin),(f_equal(@globals 64 F)SF:globals t=globals fin);reflexivity.
Qed.
 
Lemma Yfz5 {F}(s t:state 64 F)ev rec err:mapped s ->YH ev ->w2n rec+104<=w2n ev ->Y8 s ->child_arena s rec ->Yaz s ev rec ->evaluate(Ybo,s)=(Some(Exception evm_tag err),t) ->YdA s t ev rec.
Proof.
intros M Fr Gap Ga Ar Sx Run.
pose proof Sx as((Ev&Cur& (empty&Empty) &_) &_).
destruct(YfSs s t ev empty err(proj1 M)Ev Empty Run)as(u&last&branch&Cases&At&Branch&End&Gl&Mem).
pose proof(path_mapped _ _ _ _ M At)as Mu.
assert(Iu:YdA s u ev rec).
{ apply(Yfys s u s ev rec Fr Gap Gl);[|exact(conj Sx(fun a _=>eq_refl))].
intros addr Away;apply Mem;intros i In;apply Away;cbn[YjD List.In]in*;tauto. }
assert(Il:YdA s last ev rec).
{ destruct Cases as[-> | ->].
- exact(Yfz2 u last s ev rec err Mu Fr Gap Iu Branch).
- apply(Yfz4 u last s ev rec err Mu Fr Gap);[| |exact Iu|exact Branch].
+unfold Y8,YaK in*;rewrite Gl;exact Ga.
+unfold child_arena in*;rewrite Gl;exact Ar. }
apply(Yrp s last t ev rec);[|exact Il].
unfold Yy;rewrite(f_equal(@memory 64 F)End:memory t=memory last),(f_equal(@globals 64 F)End:globals t=globals last);reflexivity.
Qed.
Import QbHG Q8y.
Local Opaque Yh guestAst evaluate dispatcher.
 
Theorem Yfz6 {F}(start e t:state 64 F)f0 ev rec exn:
(f0=guestFn_op_staticcall \/f0=guestFn_op_delegatecall) ->panSem.code start=Yh ->reached QG.entry_call start(Yi f0)e ->mapped e ->YH ev ->w2n rec+104<=w2n ev ->
(forall site f args,Ydx Yh4 f=true ->f<>strlit "extend_memory" ->YN site f args ->YcF(YdM(Yi f0))e(rjbL e ev rec)site f args) ->Yaz e ev rec ->Yad e ev ->Y8 e ->evaluate(Yi f0,e)=(Some(Exception(strlit "EvmErr")exn),t) ->YdA e t ev rec/\YiQ t ev rec.
Proof.
intros Kind Cs Root M Fe Gap Writers Sx Bf Ba Run.
assert(K:exists op,(op=244 \/op=250) /\fst(YkC(Yi f0))=fst(YkC(Yoy op)))by(destruct Kind as[->| ->];[exists 250|exists 244];auto).
destruct K as(op&Op&Args).
assert(Cut:prefix_target Yhd[] (Yi f0)=Some(DecCall(strlit "started")One(strlit "generic_call")(fst(YkC(Yi f0)))QEr.after_started))by(destruct Kind as[->| ->];reflexivity).
assert(Ie:rjbL e ev rec e)by(split;[exact(conj Sx(fun a _=>eq_refl))|exact(conj Bf Ba)]).
destruct(YfSr op _ e t exn Op Args Cut M Run)as[Early|(pre&en&mid&Prefix&Data&Inner&_&Throw&End)].
- destruct(Yfz0 start e t e f0 ev rec _ Kind Cs Root M Fe Gap Writers Ie Early eq_refl)as(Bw&Bt&_).
exact(conj Bw(conj(proj1(proj1 Bw))Bt)).
- pose proof(Yfz0 start e pre e f0 ev rec None Kind Cs Root M Fe Gap Writers Ie Prefix Logic.I)as Ipre.
pose proof(rjbL_data e pre en ev rec(eq_sym Data)Ipre)as Ien.
destruct Ien as((Sen&Oen) &Ben&Aen).
assert(Ca:child_arena en rec).
{ destruct Aen as(hp&fp&sp& (_&Fp&Sp) & (_&_&_&Le&_)).
destruct(proj1(proj2 Sen))as(base&cap&top&_&_&Top&TR&_).
rewrite Sp in Top;injection Top as<-.
exists fp,sp;split;[exact Fp|split;[exact Sp|lia]]. }
pose proof(path_mapped _ _ _ _ M Inner)as Men.
pose proof(Yfz5 en mid ev rec exn Men Fe Gap Aen Ca Sen Throw)as(Sm&Om).
pose proof(Yffu en mid ev rec exn Men Fe(conj(proj1 Sen)Ben)Throw)as Bm.
assert(Et:Yy t=Yy mid)by exact(f_equal(@Yy F)End).
split.
+apply(Yrp e mid t ev rec Et);split;[exact Sm|intros a A;rewrite(Om a A);exact(Oen a A)].
+exact(YsA mid t ev rec Et Bm).
Qed.
End QpP.
Module QjX.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QdU QaC QT QN QU Qak Qdr Qap Qac QaY Qaw Qfi QgQ QaO Qou Qec QY QaG QcJ.
Import asm.
Import QQc Quc QaL QjU QQA Qg5 Qeo Qbc QSd QIp QQ QbR Qa1 Qat QaE QfN Qr5 QJ QQ6.
Import alignment.
Import QcZ Q5s Q5Z Qjl Qbc Qae QaCn Qad QeP QlC Q6N QgA Qbb QaG QaL Qak QU Qay Qap QdI Qi6 QaH Qaq QY QzS Qa5 QZ Qos QaY QaC QN QT QCG QmI QQ Qb9Y QgZ Qeo.
Import Parameters SourceSemantics.
Import QnU Qmk QaDr Qnl QdO Qa0 QaN0.
Import QaDs QOa QaCO QaAj QRY Q5Q Q6e QayO Qvk QxB Qb9T Qx4 Qbc QLU QdO QQ Qef QaCG QaC3 QMB QJk QwP QOB Qac Qb9Z QRf Qou QuW Qb9X Q2j QXf QlD QaS Q6M QcQ QzS Q6N Qy5 QkH QPf Qab QJ2 QyQ QLs.
Import SourceAllocation.
Import QAT Qb9w QXR Qb9z Q7A Q2j QbAA Qkk QfQ QoS QbO Qaq Qip QzS QOd QbV Qa8 Qs5 QEM QDA QG1 QiJ QHF QdH Qb0 Qce QdZ Qqn.
Import QT QN QU QbU Qa2 Qbt Qbk QdL Qi7 QaP Qap QZ QY QaF Qjx Qeh QaK QaJ FrameIterationWork QJ Qac.
Import Parameters.
Import QkP Qc0 Qbo Qag QbX Qf5 Qak QY Qhy Qe0 Qam Qao Qbg Qa6 QhI Qe3 Qaf Qe5 QbD QaJ Qlv QaE Qat QkX QiX Qnz QlM QdE QQR QSA QdV QVr QVA QVI QBe Qi1 Qjo QpS Qa8 Qd5.
Import QoF Qdv Qki Qei Qx9 QW2 QcZ Qk5 QV5 QIT QpL QPz QJw QaG QaL Qbl QcY Qxb Qo1 Qka QmH Qae9 QSC Qrk QAF QSJ QOd QiJ QbO Qs5 Qaq Qkz QBq Qad6 QGE QaS Qae QDA QG1 QdH Qce QdZ Qqn Qgk QkM Qqe QaU QeU QjV QaF Qgx Qd2 Q5S Qkk Qvd QWw QeN QaR Qbd QaW QaA Qa9 QaI Qd6 Qbh QR8 QkJ QEM.
Import QbCw ProtectedGlobal Q54 QbCv Q1L Qyw Q5K QbD8.
Import Qik Qd3 Qau QSf Qes QwS QPS QoS QfQ.
Import QbD7 QbCy Qa2 QbU QEL QCF Qo3 Qad QbI Qaw Qjn Qeq Qbe Qbu QQ QbD6 QbCx QbAN QyR Qay Qhv Qnq SiteTracker Qbn Qah QJb Qj2 Qgq Qh5 Qqy Qfa Qye Qi2 QC2 QlJ.
Import Qh7 QZ QbK QeF Qab Qaa QEh Qnj QVc Qt2 Qb0.
Import SourceSemantics.
Import QbDA QaJ Qil QqQ Qe5 Qgx QV7 Qgq Qd2 Qac Qvd QeN QaE QbDF QbDJ QbDL Q0E Qks Qyj Qby Qrk QbDK QaG QGi Qa61 Qa2 Qbl Qcx Qe0 Qpi QbDI Qrq QqV Q1L QJb Qbg Qj2 QaB.
Import Qyw Qd3 Qau QbK QyR QjI Qk7 Qot QhN Qkh Qbe Qfb Qkx Qye Qi2 QbU QeF Qbu QaL Qbb QhK Qo3 Qh7 SiteTracker.
Import Q8y QEr QaN Qpa.
Import QbDM.
Import QpL Qgk Qak QhO QcY Qxd QBX Qmt QiO QaO QqV QeY Qyj Qbp QcD QB6 Qa4 Qaw QeD QcH Qe8 QkU Qam Qth QuB QC3 QDj QgQ QnT QCz Qqi.
Import QbDN Qjz QbDO QDl QJb QbHG Qx7 QyR QaN QbU Qfb Qeq QaKv Q2Q Qa7Z.
Import QI0 QI2 QIA QKT QqK QdA QKl QlM QJw QjU Qio QIT QaL Qacs QnW Qk9 Q0E QGi Qrq Qa61 Qi0 QtM QEK QDQ QCL Qbh QwR QCT QDI QdE QhF Qb5 QDE Qas Qa3 Qfh Qcp QbDQ QaiM QBt QdV Qfq Qb43 Qdv QbDC QbDS QiZ QNj Qpa QPc QadU QDA QEM QoD.
Import QBF QGX Qnz Qzq Qrg Qw4 QnZ QbY QbZ QNk QBe QJg QLg QkD Qcw Qai QcM Qbx QG Qaf Qav Qa1 Qaj Qcg Qba Qct Qh4 QAF QOq QXM QDm.
Import QNz QmL QlN Qmz Qkp Qax QkV QNw Qbn Qb4 Qdu QbAy QbAx QN8 Qgw.
Import QlO QMZ QuG Qno Qc7 Qap QY Qac.
Import Qo1 QiW Qgp Qkl QpS Qa2 QaP Qa5 QbD Qkf QBs Qd5 Qbl Qka ProtectedGlobal QaG QU Qcx.
Import Qeg QAn Qil QyC Qdr QkY QaY QZ Qjo QQ1 Qay QwH.
Import Qrl Ql8 QaZ Qx5 QET QxW MessageFields.
Import QbS QaM Qzh QbDT Qxv QjW Qmv Qs5 Q5J QjA QbDV Qj8 QdG QaU QN QT QJ Qag Qcc Qaa Qab Qao QbBQ QsL QqQ QBP Qks Qk5 QbDX QaF.
Import QzS QXR QyQ QAT QXf QRY QdO QaH Qad QkJ QbAD Q5S QG1 QdZ QdH QHF QOX QNR QxX QtV QI8 Qtm QPS QbAE Qaqo QCx Qe5 Qf5 Qgx Qd2 QaJ Qat QaE Qaqf QHE Qxb Qce Qqn Qt2 Qrk Qby Qqy Qbb QQ QOd QaS Qae Qb0.
Import QV7 QFm QkF Qgq FrameIterationWork QcW Qj2 Qfa QbV Qh5 QAw QcZ.
Import QjN QoS QfQ QwS QiJ Qkk Qaq QSf QbO QbEP QbDP QbDW QXS QeN QbEQ QoB QMi Qj4 Qk1 QjI Qk7 Qbu Qes QbK Qau.
Import Qzt Qa8 QbER Qqv Q8y QcJ QaB QbG Qbf Qbg QR9 Qkx QqJ QwG Qa9a Qah Qbe QDf Ql3 Qcf QjF QRl QCF QbDL QpP QEe QbDK Qom Qd3 Qpi QaC Qa0.
Open Scope N_scope.
Local Opaque Yh guestAst evaluate dispatcher.
 
Theorem Yfz7 {F}(start e y o:state 64 F)ev rec r:panSem.code start=Yh ->reached QG.entry_call start(Yi guestFn_op_callcode)e ->mapped e ->YH ev ->w2n rec+104<=w2n ev ->
(forall site f args,(Ydx Yh4 f||bool_decide(f=strlit "get_account"))=true ->f<>strlit "extend_memory" ->YN site f args ->YcF(before_mark Yb0(Yi guestFn_op_callcode))e(rjbL o ev rec)site f args) ->rjbL o ev rec e ->evaluate(before_mark Yb0(Yi guestFn_op_callcode),e)=(r,y) ->YaX r ->rjbL o ev rec y.
Proof.
intros Cs Root M Fe Gap Writers Ie Run Flow.
set(Q:=rjbL o ev rec).
assert(T:forall x z,Yy z=Yy x ->memaddrs z=memaddrs x ->be z=be x ->Q x ->Q z)by(intros x z E _ _;exact(rjbL_data o x z ev rec E)).
assert(Check:Yj9 YpH(effect_function cc_bnd 5)(before_mark Yb0(Yi guestFn_op_callcode))=true)by exact cc_prefix_checked.
refine(YAp _ e Q T _(Yo1 _ _ Q T cc_bnd _ M 5)M YpH _ _ Check e r y(reached_root _ _)Ie Run Flow).
- intros site f args B Here x p ls rt r0 z At Ix Enter Body Fl.
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof Ix as((Sx&Ox) &Bf&Ba).
pose proof(proj1(proj1 Sx))as Ev.
unfold cc_bnd,YwA in B;repeat rewrite orb_true_iff in B;destruct B as[[[[[[[[Rd|Chg]|Cost]|Pop]|Mask]|Wr]|Zr]|Lt]|Ga].
+assert(Ar:arithmetic_reader 5 f=true).
{ unfold YHQ in Rd;apply Ymj in Rd;exact(proj1(forallb_forall _ _)launch_readers f Rd). }
exact(reader_invocation _ e Q f Ar T M site args Here x p ls rt r0 z At Ix Enter Body Fl).
+apply bool_decide_spec in Chg;subst f.
pose proof(Ykf _ e o ev rec site(strlit "charge_gas")args M Fe Gap eq_refl Here x p ls rt r0 z At(proj1 Ix)Enter Body Fl)as Bz0.
destruct(YvA _ e ev rec M Fe site(strlit "charge_gas")args(or_intror(or_introl eq_refl))Here x p ls rt r0 z At(conj Sx(conj Bf Ba))Enter Body Fl)as(_&Bz&Az).
exact(conj Bz0(conj Bz Az)).
+apply bool_decide_spec in Cost;subst f.
pose proof Enter as(vs&_&Found&_).
destruct r0 as[[| | | |rv|tag ex|evt]|];try contradiction.
*assert(Fn:FLOOKUP Yh(strlit "extend_memory_cost2")=Some(
[(strlit "s1",Comb[One;One;One;One]);(strlit "n1",Comb[One;One;One;One]);(strlit "s2",Comb[One;One;One;One]);(strlit "n2",Comb[One;One;One;One])],
(Yi guestFn_extend_memory_cost2,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(Yaj _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Found)as Bq;subst p.
destruct(YQC(set_locals ls(dec_clock x))z ev(Yaa(memory x)ev 32)rv(proj1 Mx)Ev(Ybp _ _ _)Body)as(Mf&Gf).
destruct(evaluate_invariants _ _ _ _ Body)as(D&_&B0&_).
apply(T x z);[unfold Yy;rewrite Mf,Gf;reflexivity|exact D|exact B0|exact Ix].
*change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
exact(YjE(p,set_locals ls(dec_clock x))(proj1 Mx)(Yr4 x _ args p ls rt(proj1 Mx)Enter(proj1 cost2_tags))_ _ Body ex eq_refl).
+apply bool_decide_spec in Pop;subst f.
pose proof(Ykf _ e o ev rec site(strlit "stack_pop")args M Fe Gap eq_refl Here x p ls rt r0 z At(proj1 Ix)Enter Body Fl)as Bz0.
destruct(YvA _ e ev rec M Fe site(strlit "stack_pop")args(or_introl eq_refl)Here x p ls rt r0 z At(conj Sx(conj Bf Ba))Enter Body Fl)as(_&Bz&Az).
exact(conj Bz0(conj Bz Az)).
+apply bool_decide_spec in Mask;subst f.
pose proof Enter as(vs&_&Found&_).
assert(Lg:=Found);rewrite(proj1 Mx)in Lg.
destruct r0 as[[| | | |v|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Fl;subst tag;exfalso;exact(Ynd 4(strlit "to_address_masked")ltac:(vm_compute;reflexivity)vs p ls rt Lg(set_locals ls(dec_clock x))z ex(proj1 Mx)Body). }
assert(Fn:FLOOKUP Yh(strlit "to_address_masked")=Some([(strlit "v",Comb[One;One;One;One])],(Yi guestFn_to_address_masked,One)))by(vm_compute;reflexivity).
pose proof(Yaj _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Found)as ->.
pose proof Fe as(Pf&Rf&_);change scratchEnd with 2965299200 in Rf.
assert(Roof:w2n ev+280<=dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
destruct(YwL(set_locals ls(dec_clock x))z ev v(proj1 Mx)Ev ltac:(lia)Body)as(Gl&Mem).
apply(rjbL_write x z o ev rec Fe Gap Gl);[|exact Ix].
assert(Off:forall i,i<=280 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply Yq;change(dimword 64)with 18446744073709551616;lia).
intros a[A|[A|(j&J& ->)]];apply Mem;[left;lia|right;lia|left;rewrite Off by(cbn in J;intuition lia);cbn in J;intuition lia].
+destruct(classic(f=strlit "extend_memory"))as[->|Ne];[|exact(Writers site f args ltac:(rewrite Wr;reflexivity)Ne Here x p ls rt r0 z At Ix Enter Body Fl)].
destruct(YgQ Yb0 _ _ _ _ _ _ _ _ Root At Here)as(site' &Root' &Here').
exact(YFA start x z o site' ev rec args p ls rt r0 Cs Root' Here' Mx Fe Gap Ix Enter Body Fl).
+apply bool_decide_spec in Zr;subst f.
assert(Az:arithmetic_reader 5(strlit "u256_is_zero")=true)by(vm_compute;reflexivity).
exact(reader_invocation _ e Q(strlit "u256_is_zero")Az T M site args Here x p ls rt r0 z At Ix Enter Body Fl).
+apply bool_decide_spec in Lt;subst f.
assert(Al:arithmetic_reader 5(strlit "u256_lt")=true)by(vm_compute;reflexivity).
exact(reader_invocation _ e Q(strlit "u256_lt")Al T M site args Here x p ls rt r0 z At Ix Enter Body Fl).
+apply bool_decide_spec in Ga;subst f.
assert(Wg:(Ydx Yh4(strlit "get_account") ||bool_decide(strlit "get_account"=strlit "get_account"))=true)by(rewrite Bool.orb_true_iff;right;apply bool_decide_spec;reflexivity).
exact(Writers site(strlit "get_account")args Wg ltac:(discriminate)Here x p ls rt r0 z At Ix Enter Body Fl).
- intros q Sp x r0 z At Ix Body Fl;destruct q;try discriminate Sp.
exact(Yfyz x z o ev rec _ _ r0 Sp Fe Gap Ix Body Fl).
Qed.
Definition qbb {F}(o:state 64 F)ev rec(x:state 64 F):=YdA o x ev rec/\Yad x ev.
 
Lemma Yfz8 {F}(x z o:state 64 F)ev rec:mapped x ->YH ev ->w2n rec+104<=w2n ev ->qbb o ev rec x ->evaluate(panLang.Call(Some(None,None))(strlit "set_retdata")[Var Local(strlit "empty");panLang.Const(n2w 0)],x)=(None,z) ->qbb o ev rec z.
Proof.
intros Mx Fe Gap((Sx&Ox) &Bx)Run.
pose proof(proj1 Sx)as(Ev&Cur& (empty&Empty) &_).
assert(NR:Qay.normal_or_return(@None(result 64)))by(cbn;auto).
destruct(YbE _ _ x z None Run NR)as(vs&p&ls&sh&out&u&Args&Look&Body&_& ->).
cbn[extra.OPT_MMAP eval]in Args.
destruct(FLOOKUP(locals x)(strlit "empty"))as[ve|]eqn:Le;[|discriminate Args].
injection Args as<-.
assert(Fn:FLOOKUP Yh(strlit "set_retdata")=Some([(strlit "p",One);(strlit "n",One)],(Yi guestFn_set_retdata,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 Mx),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Body with evaluate(_,?entry)=_=>destruct(Y65 entry u ev empty out ltac:(unfold Ya;cbn[set_locals locals];vm_compute;reflexivity)Ev Empty Body)as(G&Keep)end.
split.
- apply(Yfys x(set_locals(locals x)u)o ev rec Fe Gap G);[|exact(conj Sx Ox)].
intros a Away;apply Keep;intros i In;apply Away;cbn[YjD List.In]in*;tauto.
- apply(YiV x(set_locals(locals x)u)ev);[change(FLOOKUP(globals u)(strlit "frame_mem_ptr")=FLOOKUP(globals x)(strlit "frame_mem_ptr"));rewrite G;reflexivity| |exact Bx].
pose proof Fe as(Pf&Roof&_);change scratchEnd with 2965299200 in Roof.
intros i I;unfold Yj;change(memory u(ev+n2w i)%w=memory x(ev+n2w i)%w);apply Keep;intros j J E.
apply(f_equal(@w2n 64))in E;rewrite !Yq in E by(unfold YmO in I;cbn in J,I;change(dimword 64)with 18446744073709551616;intuition lia).
unfold YmO in I;cbn in J,I;intuition lia.
Qed.
 
Lemma Yfz9 {F}(s t o:state 64 F)ev rec:mapped s ->YH ev ->w2n rec+104<=w2n ev ->qbb o ev rec s ->evaluate(Yy5,s)=(None,t) ->qbb o ev rec t.
Proof.
intros M Fe Gap(Bs&Bf)Run.
change Yy5 with(Seq(match Yy5 with Seq a _=>a|_=>panLang.Skip end)(match Yy5 with Seq _ b=>b|_=>panLang.Skip end))in Run.
destruct(Ya3 _ _ _ _ Run)as(m1&Push&Rest).
assert(Ck1:Yeh(effect_function YcH 1)(match Yy5 with Seq a _=>a|_=>panLang.Skip end)=true)by(vm_compute;reflexivity).
pose proof(YMK s m1 o ev rec _ 1 None Ck1 M Fe Gap Bs Push Logic.I)as Bm1.
pose proof(Ysz _ s m1 ev rec 1 None Ck1 M Fe(conj(proj1(proj1 Bs))Bf)Push Logic.I)as Wm1.
pose proof(YQ _ _ _ _ Push M)as M1.
change(match Yy5 with Seq _ b=>b|_=>panLang.Skip end)with(Dec(strlit "empty")One(Var Global(strlit "evm_empty"))
(Seq(panLang.Call(Some(None,None))(strlit "set_retdata")[Var Local(strlit "empty");panLang.Const(n2w 0)])
(Seq(match Yy5 with Seq _(Dec _ _ _(Seq _(Seq a _)))=>a|_=>panLang.Skip end)(match Yy5 with Seq _(Dec _ _ _(Seq _(Seq _ b)))=>b|_=>panLang.Skip end))))in Rest.
destruct(YdV _ _ _ _ _ _ Rest)as(v&u&V&Eu& ->).
set(d:=set_var(strlit "empty")v m1)in*.
destruct(Ya3 _ _ _ _ Eu)as(m2&Rc&Stores).
assert(Qd:qbb o ev rec d)by exact(conj Bm1(proj2 Wm1)).
pose proof(Yfz8 d m2 o ev rec M1 Fe Gap Qd Rc)as Q2.
pose proof(YQ _ _ _ _ Rc M1)as M2.
destruct(Ya3 _ _ _ _ Stores)as(m3&St1&St2).
assert(W1:Yvv YjD(match Yy5 with Seq _(Dec _ _ _(Seq _(Seq a _)))=>match a with panLang.Store x _=>x|_=>panLang.Const(n2w 0)end|_=>panLang.Const(n2w 0)end)
(match Yy5 with Seq _(Dec _ _ _(Seq _(Seq a _)))=>match a with panLang.Store _ y=>y|_=>panLang.Const(n2w 0)end|_=>panLang.Const(n2w 0)end)=true)by(vm_compute;reflexivity).
assert(W2:Yvv YjD(match Yy5 with Seq _(Dec _ _ _(Seq _(Seq _ b)))=>match b with panLang.Store x _=>x|_=>panLang.Const(n2w 0)end|_=>panLang.Const(n2w 0)end)
(match Yy5 with Seq _(Dec _ _ _(Seq _(Seq _ b)))=>match b with panLang.Store _ y=>y|_=>panLang.Const(n2w 0)end|_=>panLang.Const(n2w 0)end)=true)by(vm_compute;reflexivity).
change(match Yy5 with Seq _(Dec _ _ _(Seq _(Seq a _)))=>a|_=>panLang.Skip end)with(panLang.Store(match Yy5 with Seq _(Dec _ _ _(Seq _(Seq a _)))=>match a with panLang.Store x _=>x|_=>panLang.Const(n2w 0)end|_=>panLang.Const(n2w 0)end)
(match Yy5 with Seq _(Dec _ _ _(Seq _(Seq a _)))=>match a with panLang.Store _ y=>y|_=>panLang.Const(n2w 0)end|_=>panLang.Const(n2w 0)end))in St1.
change(match Yy5 with Seq _(Dec _ _ _(Seq _(Seq _ b)))=>b|_=>panLang.Skip end)with(panLang.Store(match Yy5 with Seq _(Dec _ _ _(Seq _(Seq _ b)))=>match b with panLang.Store x _=>x|_=>panLang.Const(n2w 0)end|_=>panLang.Const(n2w 0)end)
(match Yy5 with Seq _(Dec _ _ _(Seq _(Seq _ b)))=>match b with panLang.Store _ y=>y|_=>panLang.Const(n2w 0)end|_=>panLang.Const(n2w 0)end))in St2.
destruct Q2 as(B2&P2).
pose proof(Yfyt m2 m3 o ev rec _ _ W1 Fe Gap B2 St1)as B3.
pose proof(YfSl m2 m3 ev rec _ _ W1 Fe(conj(proj1(proj1 B2))P2)St1)as P3.
pose proof(Yfyt m3 _ o ev rec _ _ W2 Fe Gap B3 St2)as B4.
pose proof(YfSl m3 _ ev rec _ _ W2 Fe P3 St2)as P4.
assert(E:Yy(YcQ m1 u(strlit "empty"))=Yy u)by reflexivity.
split;[exact(Yrp o u _ ev rec E B4)|exact(proj2(YsA u _ ev rec E P4))].
Qed.
 
Lemma YfzA {F}(s t o:state 64 F)ev rec ex:mapped s ->YH ev ->w2n rec+104<=w2n ev ->qbb o ev rec s ->evaluate(Yy5,s)=(Some(Exception evm_tag ex),t) ->qbb o ev rec t.
Proof.
intros M Fe Gap(Bs&Bf)Run.
change Yy5 with(Seq(match Yy5 with Seq a _=>a|_=>panLang.Skip end)(match Yy5 with Seq _ b=>b|_=>panLang.Skip end))in Run.
assert(Ck1:Yeh(effect_function YcH 1)(match Yy5 with Seq a _=>a|_=>panLang.Skip end)=true)by(vm_compute;reflexivity).
destruct(seq_split _ _ _ _ _ Run)as[(m&Push&Rest)|(_&Push)].
- exfalso.
assert(Ck:evm_error_free(evm_safe_callee 16)(match Yy5 with Seq _ b=>b|_=>panLang.Skip end)=true)by(vm_compute;reflexivity).
exact(YAt _(Ynd 16)_ Ck m t ex(proj1(YQ _ _ _ _ Push M))Rest).
- split;[exact(YMK s t o ev rec _ 1 _ Ck1 M Fe Gap Bs Push eq_refl)|].
exact(proj2(Ysz _ s t ev rec 1 _ Ck1 M Fe(conj(proj1(proj1 Bs))Bf)Push eq_refl)).
Qed.
 
Theorem YfzB {F}(start e t:state 64 F)ev rec ret:panSem.code start=Yh ->reached QG.entry_call start(Yi guestFn_op_callcode)e ->mapped e ->YH ev ->w2n rec+104<=w2n ev ->
(forall site f args,(Ydx Yh4 f||bool_decide(f=strlit "get_account"))=true ->f<>strlit "extend_memory" ->YN site f args ->YcF(before_mark Yb0(Yi guestFn_op_callcode))e(rjbL e ev rec)site f args) ->Yaz e ev rec ->Yad e ev ->Y8 e ->evaluate(Yi guestFn_op_callcode,e)=(Some(panSem.Return ret),t) ->
(YdA e t ev rec/\Yad t ev) \/
(exists en mid,reached(Yi guestFn_op_callcode)e(Yi guestFn_generic_call)en/\
evaluate(Yi guestFn_generic_call,en)=(Some(panSem.Return(ValWord(n2w 1))),mid) /\Yl t=Yl mid).
Proof.
intros Cs Root M Fe Gap Writers Sx Bf Ba Run.
destruct cc_cut as(Cut0&Sh&FT).
destruct(YgK _ _ _ _ Cut0 _ _ _ _ _(reached_root _ e)Run)as(u&last&Path&Site&_&Bind).
destruct(YjU _ _ _ _ _ Path _ _ Bind)as(z&Back&Exit);rewrite Run in Back;injection Back as<-.
destruct(YfJ _ _ _ _ _ Path)as(pre&Exec&Data).
assert(Ie:rjbL e ev rec e)by(split;[exact(conj Sx(fun a _=>eq_refl))|exact(conj Bf Ba)]).
pose proof(Yfz7 start e pre e ev rec None Cs Root M Fe Gap Writers Ie Exec Logic.I)as Ipre.
pose proof(rjbL_data e pre u ev rec(eq_sym Data)Ipre)as Iu.
pose proof(path_mapped _ _ _ _ M Site)as Mu.
rewrite Sh in Bind,Site.
destruct(YaD _ _ _ _ _ FT Bind)as(m&IfRun&TailRun).
pose proof(reached_child _ _ _ _ _ _ Site(seq_left_run _ _ _))as SiteIf.
pose proof(reached_child _ _ _ _ _ _ Site(seq_right_run _ _ _ _ IfRun))as SiteT.
pose proof(path_mapped _ _ _ _ M SiteT)as Mm.
rewrite cc_tail_shape in TailRun.
assert(Tail:qbb e ev rec m ->YdA e t ev rec/\Yad t ev).
{ intros(Bm&Pm).
pose proof(YMK m last e ev rec QEr.after_started 1 _ started_tail_checked Mm Fe Gap Bm TailRun Logic.I)as Bl.
pose proof(Ysz QEr.after_started m last ev rec 1 _ started_tail_checked Mm Fe(conj(proj1(proj1 Bm))Pm)TailRun Logic.I)as Pl.
assert(Et:Yy t=Yy last)by exact(f_equal(@Yy F)Exit).
exact(conj(Yrp e last t ev rec Et Bl)(proj2(YsA last t ev rec Et Pl))). }
rewrite evaluate_eqn in IfRun;cbn[evaluate_body]in IfRun.
destruct(eval u YzC)as[[[w]| |]|]eqn:G;try discriminate IfRun.
pose proof(reached_child _ _ _ _ _ _ SiteIf(branch_run _ _ _ _ _ G))as SiteB.
destruct(negb(bool_decide(w=n2w 0)))in IfRun,SiteB.
- left;exact(Tail(Yfz9 u m e ev rec Mu Fe Gap(conj(proj1 Iu)(proj1(proj2 Iu)))IfRun)).
- destruct(YfZa _ _ _ _(proj1 Mu)SiteB IfRun)as(en&flag&mid&Inner&MGen&Call&SFm&Sm).
pose proof(rjbL_data e u en ev rec MGen Iu)as Ien.
pose proof Ien as((Sen&Oen) &Ben&_).
pose proof(path_mapped _ _ _ _ M Inner)as Men.
destruct(classic(flag=ValWord(n2w 1)))as[F1|F1].
+right;subst flag.
assert(Hs:Ya m(strlit "started")(n2w 1))by(unfold Ya;exact Sm).
pose proof(QEr.started_skip m last ret Hs TailRun)as Lm.
exists en,mid;split;[exact Inner|split;[exact Call|rewrite Exit,Lm;exact SFm]].
+left.
destruct(Yfyx en mid ev rec flag Men Fe Gap Sen Call F1)as(_&Bm).
destruct(YfSo en mid ev rec flag Men Fe(conj(proj1 Sen)Ben)Call F1)as(_&Pm).
assert(Em:Yy m=Yy mid)by exact(f_equal(@Yy F)SFm).
apply Tail;split.
*apply(Yrp e mid m ev rec Em);split;[exact(proj1 Bm)|intros a A;rewrite(proj2 Bm a A);exact(Oen a A)].
*exact(proj2(YsA mid m ev rec Em Pm)).
Qed.
 
Theorem YfzC {F}(start e t:state 64 F)ev rec exn:panSem.code start=Yh ->reached QG.entry_call start(Yi guestFn_op_callcode)e ->mapped e ->YH ev ->w2n rec+104<=w2n ev ->
(forall site f args,(Ydx Yh4 f||bool_decide(f=strlit "get_account"))=true ->f<>strlit "extend_memory" ->YN site f args ->YcF(before_mark Yb0(Yi guestFn_op_callcode))e(rjbL e ev rec)site f args) ->Yaz e ev rec ->Yad e ev ->Y8 e ->evaluate(Yi guestFn_op_callcode,e)=(Some(Exception(strlit "EvmErr")exn),t) ->YdA e t ev rec/\YiQ t ev rec.
Proof.
intros Cs Root M Fe Gap Writers Sx Bf Ba Run.
destruct cc_cut as(Cut0&Sh&FT).
assert(Ie:rjbL e ev rec e)by(split;[exact(conj Sx(fun a _=>eq_refl))|exact(conj Bf Ba)]).
assert(FromQ:forall x,Yl t=Yl x ->qbb e ev rec x ->YdA e t ev rec/\YiQ t ev rec).
{ intros x SF(Bx&Px);assert(Et:Yy t=Yy x)by exact(f_equal(@Yy F)SF).
exact(conj(Yrp e x t ev rec Et Bx)(YsA x t ev rec Et(conj(proj1(proj1 Bx))Px))). }
destruct(YDJ _ _ _ Cut0 _ _ _ _ _ _(reached_root _ e)Run)as[Early|(u&last&Path&Site&Bind)].
{ destruct(Yfz7 start e t e ev rec _ Cs Root M Fe Gap Writers Ie Early eq_refl)as(Bt&Pt&_).
exact(conj Bt(conj(proj1(proj1 Bt))Pt)). }
destruct(YjU _ _ _ _ _ Path _ _ Bind)as(z&Back&Exit);rewrite Run in Back;injection Back as<-.
destruct(YfJ _ _ _ _ _ Path)as(pre&Exec&Data).
pose proof(Yfz7 start e pre e ev rec None Cs Root M Fe Gap Writers Ie Exec Logic.I)as Ipre.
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
assert(Tail:qbb e ev rec m ->YdA e t ev rec/\YiQ t ev rec).
{ intros(Bm&Pm);apply(FromQ last(f_equal(fun x=>x)Exit));split.
- exact(YMK m last e ev rec QEr.after_started 1 _ started_tail_checked Mm Fe Gap Bm TailRun eq_refl).
- exact(proj2(Ysz QEr.after_started m last ev rec 1 _ started_tail_checked Mm Fe(conj(proj1(proj1 Bm))Pm)TailRun eq_refl)). }
rewrite evaluate_eqn in IfRun;cbn[evaluate_body]in IfRun.
destruct(eval u YzC)as[[[w]| |]|]eqn:G;try discriminate IfRun.
pose proof(reached_child _ _ _ _ _ _ SiteIf(branch_run _ _ _ _ _ G))as SiteB.
destruct(negb(bool_decide(w=n2w 0)))in IfRun,SiteB.
+exact(Tail(Yfz9 u m e ev rec Mu Fe Gap(conj(proj1 Iu)(proj1(proj2 Iu)))IfRun)).
+destruct(YfZa _ _ _ _(proj1 Mu)SiteB IfRun)as(en&flag&mid&Inner&MGen&Call&SFm&Sm).
destruct(classic(flag=ValWord(n2w 1)))as[F1|F1].
*subst flag;assert(Hs:Ya m(strlit "started")(n2w 1))by(unfold Ya;exact Sm).
destruct(Y2q m last _ Hs TailRun)as(v&Bad);discriminate Bad.
*pose proof(rjbL_data e u en ev rec MGen Iu)as Ien.
pose proof Ien as((Sen&Oen) &Ben&_).
pose proof(path_mapped _ _ _ _ M Inner)as Men.
destruct(Yfyx en mid ev rec flag Men Fe Gap Sen Call F1)as(_&Bm).
destruct(YfSo en mid ev rec flag Men Fe(conj(proj1 Sen)Ben)Call F1)as(_&Pm).
assert(Em:Yy m=Yy mid)by exact(f_equal(@Yy F)SFm).
apply Tail;split.
{ apply(Yrp e mid m ev rec Em);split;[exact(proj1 Bm)|intros a A;rewrite(proj2 Bm a A);exact(Oen a A)]. }
{ exact(proj2(YsA mid m ev rec Em Pm)). }
- rewrite evaluate_eqn in IfThrow;cbn[evaluate_body]in IfThrow.
destruct(eval u YzC)as[[[w]| |]|]eqn:G;try discriminate IfThrow.
pose proof(reached_child _ _ _ _ _ _ SiteIf(branch_run _ _ _ _ _ G))as SiteB.
destruct(negb(bool_decide(w=n2w 0)))in IfThrow,SiteB.
+exact(FromQ last Exit(YfzA u last e ev rec exn Mu Fe Gap(conj(proj1 Iu)(proj1(proj2 Iu)))IfThrow)).
+destruct(YfZc _ _ _ _ exn(proj1 Mu)SiteB IfThrow)as(en&mid&Inner&MGen&GT&SF).
pose proof(rjbL_data e u en ev rec MGen Iu)as Ien.
pose proof Ien as((Sen&Oen) &Ben&Aen).
pose proof(path_mapped _ _ _ _ M Inner)as Men.
destruct(Yfz5 en mid ev rec exn Men Fe Gap Aen(Ca en Ien)Sen GT)as(Sm&Om).
pose proof(Yffu en mid ev rec exn Men Fe(conj(proj1 Sen)Ben)GT)as Bm.
assert(SFt:Yl t=Yl mid)by(rewrite Exit;exact SF).
apply(FromQ mid SFt);split.
*split;[exact Sm|intros a A;rewrite(Om a A);exact(Oen a A)].
*exact(proj2 Bm).
Qed.
End QjX.
Module QbNL.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QdU QaC QT QN QU Qak Qdr Qap Qac QaY Qaw Qfi QgQ QaO Qou Qec QY QaG QcJ.
Import asm.
Import QQc Quc QaL QjU QQA Qg5 Qeo Qbc QSd QIp QQ QbR Qa1 Qat QaE QfN Qr5 QJ QQ6.
Import alignment.
Import QcZ Q5s Q5Z Qjl Qbc Qae QaCn Qad QeP QlC Q6N QgA Qbb QaG QaL Qak QU Qay Qap QdI Qi6 QaH Qaq QY QzS Qa5 QZ Qos QaY QaC QN QT QCG QmI QQ Qb9Y QgZ Qeo.
Import Parameters SourceSemantics.
Import QnU Qmk QaDr Qnl QdO Qa0 QaN0.
Import QaDs QOa QaCO QaAj QRY Q5Q Q6e QayO Qvk QxB Qb9T Qx4 Qbc QLU QdO QQ Qef QaCG QaC3 QMB QJk QwP QOB Qac Qb9Z QRf Qou QuW Qb9X Q2j QXf QlD QaS Q6M QcQ QzS Q6N Qy5 QkH QPf Qab QJ2 QyQ QLs.
Import SourceAllocation.
Import QAT Qb9w QXR Qb9z Q7A Q2j QbAA Qkk QfQ QoS QbO Qaq Qip QzS QOd QbV Qa8 Qs5 QEM QDA QG1 QiJ QHF QdH Qb0 Qce QdZ Qqn.
Import QT QN QU QbU Qa2 Qbt Qbk QdL Qi7 QaP Qap QZ QY QaF Qjx Qeh QaK QaJ FrameIterationWork QJ Qac.
Import Parameters.
Import QkP Qc0 Qbo Qag QbX Qf5 Qak QY Qhy Qe0 Qam Qao Qbg Qa6 QhI Qe3 Qaf Qe5 QbD QaJ Qlv QaE Qat QkX QiX Qnz QlM QdE QQR QSA QdV QVr QVA QVI QBe Qi1 Qjo QpS Qa8 Qd5.
Import QoF Qdv Qki Qei Qx9 QW2 QcZ Qk5 QV5 QIT QpL QPz QJw QaG QaL Qbl QcY Qxb Qo1 Qka QmH Qae9 QSC Qrk QAF QSJ QOd QiJ QbO Qs5 Qaq Qkz QBq Qad6 QGE QaS Qae QDA QG1 QdH Qce QdZ Qqn Qgk QkM Qqe QaU QeU QjV QaF Qgx Qd2 Q5S Qkk Qvd QWw QeN QaR Qbd QaW QaA Qa9 QaI Qd6 Qbh QR8 QkJ QEM.
Import QbCw ProtectedGlobal Q54 QbCv Q1L Qyw Q5K QbD8.
Import Qik Qd3 Qau QSf Qes QwS QPS QoS QfQ.
Import QbD7 QbCy Qa2 QbU QEL QCF Qo3 Qad QbI Qaw Qjn Qeq Qbe Qbu QQ QbD6 QbCx QbAN QyR Qay Qhv Qnq SiteTracker Qbn Qah QJb Qj2 Qgq Qh5 Qqy Qfa Qye Qi2 QC2 QlJ.
Import Qh7 QZ QbK QeF Qab Qaa QEh Qnj QVc Qt2 Qb0.
Import SourceSemantics.
Import QbDA QaJ Qil QqQ Qe5 Qgx QV7 Qgq Qd2 Qac Qvd QeN QaE QbDF QbDJ QbDL Q0E Qks Qyj Qby Qrk QbDK QaG QGi Qa61 Qa2 Qbl Qcx Qe0 Qpi QbDI Qrq QqV Q1L QJb Qbg Qj2 QaB.
Import Qyw Qd3 Qau QbK QyR QjI Qk7 Qot QhN Qkh Qbe Qfb Qkx Qye Qi2 QbU QeF Qbu QaL Qbb QhK Qo3 Qh7 SiteTracker.
Import Q8y QEr QaN Qpa.
Import QbDM.
Import QpL Qgk Qxd QBX Qmt QiO QqV QeY Qyj Qbp QcD QB6 Qa4 Qaw QeD QcH Qe8 QkU Qth QuB QC3 QDj QgQ QnT QCz Qqi.
Import QbDN Qjz QbDO QDl QJb QbHG Qx7 QyR QaN Qfb Qeq QaKv Q2Q Qa7Z.
Import QI0 QI2 QIA QKT QqK QKl QlM QJw QjU Qio QIT QaL Qacs QnW Qk9 Q0E QGi Qa61 Qi0 QtM QEK QDQ QCL Qbh QwR QCT QDI QdE QhF Qb5 QDE Qas Qa3 Qfh Qcp QbDQ QaiM QBt QdV Qfq Qb43 Qdv QbDC QbDS QiZ QNj Qpa QPc QadU QDA QEM QoD.
Import QBF QGX Qnz Qzq Qrg Qw4 QnZ QbY.
Import QNk QBe QJg QLg QkD Qcw Qai QcM Qbx Qav Qa1 Qaj Qcg Qct Qh4 QAF QOq QXM.
Import QNz QmL QlN Qmz Qkp Qax QkV QNw Qb4 Qdu QbAy QbAx.
Import QlO QMZ QuG Qno Qc7 Qo1 QiW Qgp Qkl QpS QaP Qa5 QBs Qka Qcx.
Import Qeg QAn Qil QyC Qdr QkY QaY QZ.
Import QQ1 Qay QwH.
Import Qrl Ql8 QaZ MessageFields.
Import QbS QaM Qzh QbDT Qxv QjW Qmv Qs5 Q5J QjA QbDV Qj8 QdG Qab QbBQ QsL QqQ QBP Qks Qk5 QbDX QaF.
Import QzS QXR QyQ QAT QXf QRY QdO QaH Qad QkJ QbAD Q5S QG1 QdZ QdH QHF QOX QNR QxX QtV QI8 Qtm QPS QbAE Qaqo QCx Qe5 Qf5 Qgx Qd2 Qat QaE Qaqf QHE Qxb Qce Qqn Qt2 Qrk Qby Qqy Qbb QOd QaS Qae Qb0 QV7 QFm QkF Qgq QcW Qj2 Qfa Qh5 QAw QjN QoS QfQ QwS QiJ Qkk Qaq QSf QbO QbEP QbDP QbDW QXS QeN QbEQ QoB QMi Qj4 Qk1 QjI Qk7 Qbu Qes QbK Qau.
Import Qzt.
Import QR9 Qkx QqJ QwG Qa9a Qbe QDf Ql3 Qcf QjF QCF QbDL QpP QbDK Qom Qd3 Qpi Qa0.
Import QN QT QJ Qaf QU Qvt QaO QbL Qpj QdA QLf Qcs QLb QG QpR Qxw QLS Qmn Qao Qpw Qkr QbB QLJ QY QdU QxW Qam Qx5 Qgw QQ QET QN8 QbD Qcv Qpz QcZ QDm Qja QSk Qjr QdM Qbj Qaa Qba QqB QdY QbZ QN9 Qpy Qje Qhr Qac QaC.
Import QaU Qag Qbt Qrx QbX Qkf.
Import Qa9Q QnJ FrameIterationWork Qbk QaJ.
Import Qa9R QCS.
Import Qbn QDU Qa9T Qa9U Qa9V QXX Qf1 Qa9W Qa8 QiD Qf9 QbU QpU QcY Qjo Qd5 Qbl Qap QaG Qak QLT QhO Q6E Qy7 Qv3 QmG QCO QJv Qrq QUT Qcc Qui.
Import Qa2 QQo ProtectedGlobal Q2w QCp Qa60 Q6l QCo Qah QbV QBW.
Import QbER Qqv Q8y QEe QRl QcJ QaB QbG Qbf Qbg QjX QUH QJc Q4s.
Open Scope N_scope.
Local Opaque Yh guestAst evaluate dispatcher.
 
Lemma YfzD {F}(x z:state 64 F)ev body leaves r:code x=Yh ->FLOOKUP(globals x)(strlit "ev")=Some(ValWord ev) ->YH ev ->List.forallb(YbNt(Ydx leaves)[64;72;192])leaves=true ->List.forallb(preserves_key(strlit "ev")4)leaves=true ->bound_frame_writes(Ydx leaves)[64;72;192]body=true ->Ypt body=true ->evaluate(body,x)=(r,z) ->forall a,(w2n a<w2n ev \/w2n ev+280<=w2n a \/exists j,List.In j[8;16;24;32;40;88;136;232] /\a=(ev+n2w j)%w) ->memory z a=memory x a.
Proof.
intros C Ev Fe Calls Glob Slots CW Body.
pose proof Fe as(_&Rf&_);change scratchEnd with 2965299200 in Rf.
assert(Off:forall i,i<=280 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply Yq;change(dimword 64)with 18446744073709551616;lia).
pose proof(YGH x z ev body leaves r C Ev Calls Glob Slots CW Body)as Keep.
intros a A;apply Keep;intros i I E;subst a.
destruct A as[A|[A|(j&J&E)]];
[rewrite Off in A by(cbn in I;intuition lia);lia|rewrite Off in A by(cbn in I;intuition lia);cbn in I;intuition lia|apply(f_equal(@w2n 64))in E;rewrite !Off in E by(cbn in I,J;intuition lia);cbn in I,J;intuition lia].
Qed.
 
Lemma YfzE {F} root(start o:state 64 F)ev rec site args:mapped start ->YH ev ->w2n rec+104<=w2n ev ->YN site(strlit "charge_state_gas")args ->YcF root start(rjbL o ev rec)site(strlit "charge_state_gas")args.
Proof.
intros M Fe Gap Here x p ls rt r z At Ix Enter Body Fl.
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof Enter as(vs&_&Look&_).
pose proof(Yaj _ _ _ _ _ _ _ _ _(proj1 Mx)charge_lookup Look)as ->.
pose proof Ix as((Sx&_) &_).
pose proof(proj1(proj1 Sx))as Ev.
pose proof(YfzD(set_locals ls(dec_clock x))z ev _ YbNz r(proj1 Mx)Ev Fe(proj1 state_charge_writes_checked)(proj1(proj2 state_charge_writes_checked))(proj2(proj2 state_charge_writes_checked))charge_cw Body)as Kp.
exact(rjbL_write x z o ev rec Fe Gap(YfZe(set_locals ls(dec_clock x))z r(proj1 Mx)Body)Kp Ix).
Qed.
Definition qbbC {F}(o:state 64 F)ev rec(x:state 64 F):=YdA o x ev rec/\Yad x ev.
 
Lemma YfzF {F} root(start o:state 64 F)ev rec site args:mapped start ->YH ev ->w2n rec+104<=w2n ev ->YN site(strlit "credit_state_gas_refund")args ->YcF root start(qbbC o ev rec)site(strlit "credit_state_gas_refund")args.
Proof.
intros M Fe Gap Here x p ls rt r z At Ix Enter Body Fl.
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof Enter as(vs&_&Look&_).
pose proof(Yaj _ _ _ _ _ _ _ _ _(proj1 Mx)YfZd Look)as ->.
destruct Ix as((Sx&Ox) &Bf).
pose proof(proj1(proj1 Sx))as Ev.
pose proof(YfzD(set_locals ls(dec_clock x))z ev _[strlit "min"]r(proj1 Mx)Ev Fe(proj1 credit_writes_checked)(proj1(proj2 credit_writes_checked))(proj2(proj2 credit_writes_checked))credit_cw Body)as Kp.
pose proof(YfZf(set_locals ls(dec_clock x))z r(proj1 Mx)Body)as Gl.
split;[exact(Yfyy x z o ev rec Fe Gap Gl Kp(conj Sx Ox))|].
apply(YiV x z ev);[rewrite Gl;reflexivity| |exact Bf].
intros i I;unfold Yj;apply Kp;right;right;exists i;split;[destruct I as[->|[->| ->]];cbn;tauto|reflexivity].
Qed.
 
Theorem YfzG {F}(start e y o:state 64 F)ev rec r:panSem.code start=Yh ->reached QG.entry_call start(Yi guestFn_op_call)e ->mapped e ->YH ev ->w2n rec+104<=w2n ev ->
(forall site f args,(Ydx Yh4 f||bool_decide(f=strlit "get_account") ||bool_decide(f=strlit "is_account_alive"))=true ->f<>strlit "extend_memory" ->YN site f args ->YcF(before_mark Yb0(Yi guestFn_op_call))e(rjbL o ev rec)site f args) ->rjbL o ev rec e ->evaluate(before_mark Yb0(Yi guestFn_op_call),e)=(r,y) ->YaX r ->rjbL o ev rec y.
Proof.
intros Cs Root M Fe Gap Writers Ie Run Flow.
set(Q:=rjbL o ev rec).
assert(T:forall x z,Yy z=Yy x ->memaddrs z=memaddrs x ->be z=be x ->Q x ->Q z)by(intros x z E _ _;exact(rjbL_data o x z ev rec E)).
assert(Check:Yj9 YpH(effect_function YNy 5)(before_mark Yb0(Yi guestFn_op_call))=true)by exact call_prefix_checked.
refine(YAp _ e Q T _(Yo1 _ _ Q T YNy _ M 5)M YpH _ _ Check e r y(reached_root _ _)Ie Run Flow).
- intros site f args B Here x p ls rt r0 z At Ix Enter Body Fl.
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof Ix as((Sx&Ox) &Bf&Ba).
pose proof(proj1(proj1 Sx))as Ev.
unfold YNy,cc_bnd,YwA in B;repeat rewrite orb_true_iff in B;destruct B as[[[[[[[[[[Rd|Chg]|Cost]|Pop]|Mask]|Wr]|Zr]|Lt]|Ga]|Ia]|Cg].
+assert(Ar:arithmetic_reader 5 f=true).
{ unfold YHQ in Rd;apply Ymj in Rd;exact(proj1(forallb_forall _ _)launch_readers f Rd). }
exact(reader_invocation _ e Q f Ar T M site args Here x p ls rt r0 z At Ix Enter Body Fl).
+apply bool_decide_spec in Chg;subst f.
pose proof(Ykf _ e o ev rec site(strlit "charge_gas")args M Fe Gap eq_refl Here x p ls rt r0 z At(proj1 Ix)Enter Body Fl)as Bz0.
destruct(YvA _ e ev rec M Fe site(strlit "charge_gas")args(or_intror(or_introl eq_refl))Here x p ls rt r0 z At(conj Sx(conj Bf Ba))Enter Body Fl)as(_&Bz&Az).
exact(conj Bz0(conj Bz Az)).
+apply bool_decide_spec in Cost;subst f.
pose proof Enter as(vs&_&Found&_).
destruct r0 as[[| | | |rv|tag ex|evt]|];try contradiction.
*assert(Fn:FLOOKUP Yh(strlit "extend_memory_cost2")=Some(
[(strlit "s1",Comb[One;One;One;One]);(strlit "n1",Comb[One;One;One;One]);(strlit "s2",Comb[One;One;One;One]);(strlit "n2",Comb[One;One;One;One])],
(Yi guestFn_extend_memory_cost2,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(Yaj _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Found)as Bq;subst p.
destruct(YQC(set_locals ls(dec_clock x))z ev(Yaa(memory x)ev 32)rv(proj1 Mx)Ev(Ybp _ _ _)Body)as(Mf&Gf).
destruct(evaluate_invariants _ _ _ _ Body)as(D&_&B0&_).
apply(T x z);[unfold Yy;rewrite Mf,Gf;reflexivity|exact D|exact B0|exact Ix].
*change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
exact(YjE(p,set_locals ls(dec_clock x))(proj1 Mx)(Yr4 x _ args p ls rt(proj1 Mx)Enter(proj1 cost2_tags))_ _ Body ex eq_refl).
+apply bool_decide_spec in Pop;subst f.
pose proof(Ykf _ e o ev rec site(strlit "stack_pop")args M Fe Gap eq_refl Here x p ls rt r0 z At(proj1 Ix)Enter Body Fl)as Bz0.
destruct(YvA _ e ev rec M Fe site(strlit "stack_pop")args(or_introl eq_refl)Here x p ls rt r0 z At(conj Sx(conj Bf Ba))Enter Body Fl)as(_&Bz&Az).
exact(conj Bz0(conj Bz Az)).
+apply bool_decide_spec in Mask;subst f.
pose proof Enter as(vs&_&Found&_).
assert(Lg:=Found);rewrite(proj1 Mx)in Lg.
destruct r0 as[[| | | |v|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Fl;subst tag;exfalso;exact(Ynd 4(strlit "to_address_masked")ltac:(vm_compute;reflexivity)vs p ls rt Lg(set_locals ls(dec_clock x))z ex(proj1 Mx)Body). }
assert(Fn:FLOOKUP Yh(strlit "to_address_masked")=Some([(strlit "v",Comb[One;One;One;One])],(Yi guestFn_to_address_masked,One)))by(vm_compute;reflexivity).
pose proof(Yaj _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Found)as ->.
pose proof Fe as(Pf&Rf&_);change scratchEnd with 2965299200 in Rf.
assert(Roof:w2n ev+280<=dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
destruct(YwL(set_locals ls(dec_clock x))z ev v(proj1 Mx)Ev ltac:(lia)Body)as(Gl&Mem).
apply(rjbL_write x z o ev rec Fe Gap Gl);[|exact Ix].
assert(Off:forall i,i<=280 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply Yq;change(dimword 64)with 18446744073709551616;lia).
intros a[A|[A|(j&J& ->)]];apply Mem;[left;lia|right;lia|left;rewrite Off by(cbn in J;intuition lia);cbn in J;intuition lia].
+destruct(classic(f=strlit "extend_memory"))as[->|Ne];[|exact(Writers site f args ltac:(rewrite Wr;reflexivity)Ne Here x p ls rt r0 z At Ix Enter Body Fl)].
destruct(YgQ Yb0 _ _ _ _ _ _ _ _ Root At Here)as(site' &Root' &Here').
exact(YFA start x z o site' ev rec args p ls rt r0 Cs Root' Here' Mx Fe Gap Ix Enter Body Fl).
+apply bool_decide_spec in Zr;subst f.
assert(Az:arithmetic_reader 5(strlit "u256_is_zero")=true)by(vm_compute;reflexivity).
exact(reader_invocation _ e Q(strlit "u256_is_zero")Az T M site args Here x p ls rt r0 z At Ix Enter Body Fl).
+apply bool_decide_spec in Lt;subst f.
assert(Al:arithmetic_reader 5(strlit "u256_lt")=true)by(vm_compute;reflexivity).
exact(reader_invocation _ e Q(strlit "u256_lt")Al T M site args Here x p ls rt r0 z At Ix Enter Body Fl).
+apply bool_decide_spec in Ga;subst f.
assert(Wg:(Ydx Yh4(strlit "get_account") ||bool_decide(strlit "get_account"=strlit "get_account") ||bool_decide(strlit "get_account"=strlit "is_account_alive"))=true)by(rewrite !Bool.orb_true_iff;left;right;apply bool_decide_spec;reflexivity).
exact(Writers site(strlit "get_account")args Wg ltac:(discriminate)Here x p ls rt r0 z At Ix Enter Body Fl).
+apply bool_decide_spec in Ia;subst f.
assert(Wa:(Ydx Yh4(strlit "is_account_alive") ||bool_decide(strlit "is_account_alive"=strlit "get_account") ||bool_decide(strlit "is_account_alive"=strlit "is_account_alive"))=true)by(rewrite !Bool.orb_true_iff;right;apply bool_decide_spec;reflexivity).
exact(Writers site(strlit "is_account_alive")args Wa ltac:(discriminate)Here x p ls rt r0 z At Ix Enter Body Fl).
+apply bool_decide_spec in Cg;subst f.
exact(YfzE _ e o ev rec site args M Fe Gap Here x p ls rt r0 z At Ix Enter Body Fl).
- intros q Sp x r0 z At Ix Body Fl;destruct q;try discriminate Sp.
exact(Yfyz x z o ev rec _ _ r0 Sp Fe Gap Ix Body Fl).
Qed.
Definition YfzH:=match YBI with Seq a _=>a|_=>panLang.Skip end.
Definition YfzI:=match YBI with Seq _(Dec _ _ _(Seq _ q))=>q|_=>panLang.Skip end.
Definition cr_s1:=match YfzI with Seq a _=>a|_=>panLang.Skip end.
Definition cr_s2:=match YfzI with Seq _(Seq a _)=>a|_=>panLang.Skip end.
Definition cr_if:=match YfzI with Seq _(Seq _ c)=>c|_=>panLang.Skip end.
Definition st_a(p:panLang.prog 64):=match p with panLang.Store a _=>a|_=>panLang.Const(n2w 0)end.
Definition st_v(p:panLang.prog 64):=match p with panLang.Store _ v=>v|_=>panLang.Const(n2w 0)end.
Example cr_shape:YBI=Seq YfzH(Dec(strlit "empty")One(Var Global(strlit "evm_empty"))
(Seq(panLang.Call(Some(None,None))(strlit "set_retdata")[Var Local(strlit "empty");panLang.Const(n2w 0)])(Seq cr_s1(Seq cr_s2 cr_if)))) /\
cr_s1=panLang.Store(st_a cr_s1)(st_v cr_s1) /\cr_s2=panLang.Store(st_a cr_s2)(st_v cr_s2).
Proof. vm_compute;repeat split;reflexivity. Qed.
Definition YfzJ f:=bool_decide(f=strlit "credit_state_gas_refund").
Example cr_checks:Yeh(effect_function YcH 1)YfzH=true/\Yeh(effect_function YfzJ 5)cr_if=true/\
Yvv YjD(st_a cr_s1)(st_v cr_s1)=true/\Yvv YjD(st_a cr_s2)(st_v cr_s2)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
 
Lemma YfzK {F}(s t o:state 64 F)ev rec:mapped s ->YH ev ->w2n rec+104<=w2n ev ->qbb o ev rec s ->evaluate(YBI,s)=(None,t) ->qbb o ev rec t.
Proof.
intros M Fe Gap(Bs&Bf)Run.
destruct cr_shape as(Sh&S1&S2).
destruct cr_checks as(Ck1&Ckf&W1&W2).
rewrite Sh in Run.
destruct(Ya3 _ _ _ _ Run)as(m1&Push&Rest).
pose proof(YMK s m1 o ev rec _ 1 None Ck1 M Fe Gap Bs Push Logic.I)as Bm1.
pose proof(Ysz _ s m1 ev rec 1 None Ck1 M Fe(conj(proj1(proj1 Bs))Bf)Push Logic.I)as Wm1.
pose proof(YQ _ _ _ _ Push M)as M1.
destruct(YdV _ _ _ _ _ _ Rest)as(v&u&V&Eu& ->).
set(d:=set_var(strlit "empty")v m1)in*.
destruct(Ya3 _ _ _ _ Eu)as(m2&Rc&Stores).
pose proof(Yfz8 d m2 o ev rec M1 Fe Gap(conj Bm1(proj2 Wm1))Rc)as(B2&P2).
pose proof(YQ _ _ _ _ Rc M1)as M2.
destruct(Ya3 _ _ _ _ Stores)as(m3&St1&Rest2).
destruct(Ya3 _ _ _ _ Rest2)as(m4&St2&IfR).
rewrite S1 in St1;rewrite S2 in St2.
pose proof(YQ _ _ _ _ St1 M2)as M3.
pose proof(YQ _ _ _ _ St2 M3)as M4.
pose proof(Yfyt m2 m3 o ev rec _ _ W1 Fe Gap B2 St1)as B3.
pose proof(YfSl m2 m3 ev rec _ _ W1 Fe(conj(proj1(proj1 B2))P2)St1)as P3.
pose proof(Yfyt m3 m4 o ev rec _ _ W2 Fe Gap B3 St2)as B4.
pose proof(YfSl m3 m4 ev rec _ _ W2 Fe P3 St2)as P4.
set(Q:=qbbC o ev rec).
assert(T:forall x y,Yy y=Yy x ->memaddrs y=memaddrs x ->be y=be x ->Q x ->Q y)by(intros x y E _ _(Bx&Px);exact(conj(Yrp o x y ev rec E Bx)(Yem x y ev E Px))).
assert(Calls:forall site f args,YfzJ f=true ->YN site f args ->YcF cr_if m4 Q site f args)by(intros site f args B Here;apply bool_decide_spec in B;subst f;exact(YfzF cr_if m4 o ev rec site args M4 Fe Gap Here)).
pose proof(Yux cr_if m4 Q T _(Yo1 cr_if m4 Q T YfzJ Calls M4 5)M4 cr_if Ckf m4 None u(reached_root _ _)(conj B4(proj2 P4))IfR Logic.I)as(B5&P5).
assert(E:Yy(YcQ m1 u(strlit "empty"))=Yy u)by reflexivity.
split;[exact(Yrp o u _ ev rec E B5)|exact(Yem u _ ev E P5)].
Qed.
Lemma YfzL {F}(s t o:state 64 F)ev rec ex:mapped s ->YH ev ->w2n rec+104<=w2n ev ->qbb o ev rec s ->evaluate(YBI,s)=(Some(Exception evm_tag ex),t) ->qbb o ev rec t.
Proof.
intros M Fe Gap(Bs&Bf)Run.
change YBI with(Seq(match YBI with Seq a _=>a|_=>panLang.Skip end)(match YBI with Seq _ b=>b|_=>panLang.Skip end))in Run.
assert(Ck1:Yeh(effect_function YcH 1)(match YBI with Seq a _=>a|_=>panLang.Skip end)=true)by(vm_compute;reflexivity).
destruct(seq_split _ _ _ _ _ Run)as[(m&Push&Rest)|(_&Push)].
- exfalso.
assert(Ck:evm_error_free(evm_safe_callee 16)(match YBI with Seq _ b=>b|_=>panLang.Skip end)=true)by(vm_compute;reflexivity).
exact(YAt _(Ynd 16)_ Ck m t ex(proj1(YQ _ _ _ _ Push M))Rest).
- split;[exact(YMK s t o ev rec _ 1 _ Ck1 M Fe Gap Bs Push eq_refl)|].
exact(proj2(Ysz _ s t ev rec 1 _ Ck1 M Fe(conj(proj1(proj1 Bs))Bf)Push eq_refl)).
Qed.
Theorem YfzM {F}(start e t:state 64 F)ev rec ret:panSem.code start=Yh ->reached QG.entry_call start(Yi guestFn_op_call)e ->mapped e ->YH ev ->w2n rec+104<=w2n ev ->
(forall site f args,(Ydx Yh4 f||bool_decide(f=strlit "get_account") ||bool_decide(f=strlit "is_account_alive"))=true ->f<>strlit "extend_memory" ->YN site f args ->YcF(before_mark Yb0(Yi guestFn_op_call))e(rjbL e ev rec)site f args) ->Yaz e ev rec ->Yad e ev ->Y8 e ->evaluate(Yi guestFn_op_call,e)=(Some(panSem.Return ret),t) ->
(YdA e t ev rec/\Yad t ev) \/
(exists en mid,reached(Yi guestFn_op_call)e(Yi guestFn_generic_call)en/\
evaluate(Yi guestFn_generic_call,en)=(Some(panSem.Return(ValWord(n2w 1))),mid) /\Yl t=Yl mid).
Proof.
intros Cs Root M Fe Gap Writers Sx Bf Ba Run.
destruct call_cut as(Cut0&Sh&FT).
destruct(YgK _ _ _ _ Cut0 _ _ _ _ _(reached_root _ e)Run)as(u&last&Path&Site&_&Bind).
destruct(YjU _ _ _ _ _ Path _ _ Bind)as(z&Back&Exit);rewrite Run in Back;injection Back as<-.
destruct(YfJ _ _ _ _ _ Path)as(pre&Exec&Data).
assert(Ie:rjbL e ev rec e)by(split;[exact(conj Sx(fun a _=>eq_refl))|exact(conj Bf Ba)]).
pose proof(YfzG start e pre e ev rec None Cs Root M Fe Gap Writers Ie Exec Logic.I)as Ipre.
pose proof(rjbL_data e pre u ev rec(eq_sym Data)Ipre)as Iu.
pose proof(path_mapped _ _ _ _ M Site)as Mu.
rewrite Sh in Bind,Site.
destruct(YaD _ _ _ _ _ FT Bind)as(m&IfRun&TailRun).
pose proof(reached_child _ _ _ _ _ _ Site(seq_left_run _ _ _))as SiteIf.
pose proof(reached_child _ _ _ _ _ _ Site(seq_right_run _ _ _ _ IfRun))as SiteT.
pose proof(path_mapped _ _ _ _ M SiteT)as Mm.
rewrite call_tail_shape in TailRun.
assert(Tail:qbb e ev rec m ->YdA e t ev rec/\Yad t ev).
{ intros(Bm&Pm).
pose proof(YMK m last e ev rec QEr.after_started 1 _ started_tail_checked Mm Fe Gap Bm TailRun Logic.I)as Bl.
pose proof(Ysz QEr.after_started m last ev rec 1 _ started_tail_checked Mm Fe(conj(proj1(proj1 Bm))Pm)TailRun Logic.I)as Pl.
assert(Et:Yy t=Yy last)by exact(f_equal(@Yy F)Exit).
exact(conj(Yrp e last t ev rec Et Bl)(proj2(YsA last t ev rec Et Pl))). }
rewrite evaluate_eqn in IfRun;cbn[evaluate_body]in IfRun.
destruct(eval u YzC)as[[[w]| |]|]eqn:G;try discriminate IfRun.
pose proof(reached_child _ _ _ _ _ _ SiteIf(branch_run _ _ _ _ _ G))as SiteB.
destruct(negb(bool_decide(w=n2w 0)))in IfRun,SiteB.
- left;exact(Tail(YfzK u m e ev rec Mu Fe Gap(conj(proj1 Iu)(proj1(proj2 Iu)))IfRun)).
- destruct(YfZo _ _ _ _(proj1 Mu)SiteB IfRun)as(en&flag&mid&Inner&MGen&Call&SFm&Sm).
pose proof(rjbL_data e u en ev rec MGen Iu)as Ien.
pose proof Ien as((Sen&Oen) &Ben&_).
pose proof(path_mapped _ _ _ _ M Inner)as Men.
destruct(classic(flag=ValWord(n2w 1)))as[F1|F1].
+right;subst flag.
assert(Hs:Ya m(strlit "started")(n2w 1))by(unfold Ya;exact Sm).
pose proof(QEr.started_skip m last ret Hs TailRun)as Lm.
exists en,mid;split;[exact Inner|split;[exact Call|rewrite Exit,Lm;exact SFm]].
+left.
destruct(Yfyx en mid ev rec flag Men Fe Gap Sen Call F1)as(_&Bm).
destruct(YfSo en mid ev rec flag Men Fe(conj(proj1 Sen)Ben)Call F1)as(_&Pm).
assert(Em:Yy m=Yy mid)by exact(f_equal(@Yy F)SFm).
apply Tail;split.
*apply(Yrp e mid m ev rec Em);split;[exact(proj1 Bm)|intros a A;rewrite(proj2 Bm a A);exact(Oen a A)].
*exact(proj2(YsA mid m ev rec Em Pm)).
Qed.
Theorem YfzN {F}(start e t:state 64 F)ev rec exn:panSem.code start=Yh ->reached QG.entry_call start(Yi guestFn_op_call)e ->mapped e ->YH ev ->w2n rec+104<=w2n ev ->
(forall site f args,(Ydx Yh4 f||bool_decide(f=strlit "get_account") ||bool_decide(f=strlit "is_account_alive"))=true ->f<>strlit "extend_memory" ->YN site f args ->YcF(before_mark Yb0(Yi guestFn_op_call))e(rjbL e ev rec)site f args) ->Yaz e ev rec ->Yad e ev ->Y8 e ->evaluate(Yi guestFn_op_call,e)=(Some(Exception(strlit "EvmErr")exn),t) ->YdA e t ev rec/\YiQ t ev rec.
Proof.
intros Cs Root M Fe Gap Writers Sx Bf Ba Run.
destruct call_cut as(Cut0&Sh&FT).
assert(Ie:rjbL e ev rec e)by(split;[exact(conj Sx(fun a _=>eq_refl))|exact(conj Bf Ba)]).
assert(FromQ:forall x,Yl t=Yl x ->qbb e ev rec x ->YdA e t ev rec/\YiQ t ev rec).
{ intros x SF(Bx&Px);assert(Et:Yy t=Yy x)by exact(f_equal(@Yy F)SF).
exact(conj(Yrp e x t ev rec Et Bx)(YsA x t ev rec Et(conj(proj1(proj1 Bx))Px))). }
destruct(YDJ _ _ _ Cut0 _ _ _ _ _ _(reached_root _ e)Run)as[Early|(u&last&Path&Site&Bind)].
{ destruct(YfzG start e t e ev rec _ Cs Root M Fe Gap Writers Ie Early eq_refl)as(Bt&Pt&_).
exact(conj Bt(conj(proj1(proj1 Bt))Pt)). }
destruct(YjU _ _ _ _ _ Path _ _ Bind)as(z&Back&Exit);rewrite Run in Back;injection Back as<-.
destruct(YfJ _ _ _ _ _ Path)as(pre&Exec&Data).
pose proof(YfzG start e pre e ev rec None Cs Root M Fe Gap Writers Ie Exec Logic.I)as Ipre.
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
assert(Tail:qbb e ev rec m ->YdA e t ev rec/\YiQ t ev rec).
{ intros(Bm&Pm);apply(FromQ last(f_equal(fun x=>x)Exit));split.
- exact(YMK m last e ev rec QEr.after_started 1 _ started_tail_checked Mm Fe Gap Bm TailRun eq_refl).
- exact(proj2(Ysz QEr.after_started m last ev rec 1 _ started_tail_checked Mm Fe(conj(proj1(proj1 Bm))Pm)TailRun eq_refl)). }
rewrite evaluate_eqn in IfRun;cbn[evaluate_body]in IfRun.
destruct(eval u YzC)as[[[w]| |]|]eqn:G;try discriminate IfRun.
pose proof(reached_child _ _ _ _ _ _ SiteIf(branch_run _ _ _ _ _ G))as SiteB.
destruct(negb(bool_decide(w=n2w 0)))in IfRun,SiteB.
+exact(Tail(YfzK u m e ev rec Mu Fe Gap(conj(proj1 Iu)(proj1(proj2 Iu)))IfRun)).
+destruct(YfZo _ _ _ _(proj1 Mu)SiteB IfRun)as(en&flag&mid&Inner&MGen&Call&SFm&Sm).
destruct(classic(flag=ValWord(n2w 1)))as[F1|F1].
*subst flag;assert(Hs:Ya m(strlit "started")(n2w 1))by(unfold Ya;exact Sm).
destruct(Y2q m last _ Hs TailRun)as(v&Bad);discriminate Bad.
*pose proof(rjbL_data e u en ev rec MGen Iu)as Ien.
pose proof Ien as((Sen&Oen) &Ben&_).
pose proof(path_mapped _ _ _ _ M Inner)as Men.
destruct(Yfyx en mid ev rec flag Men Fe Gap Sen Call F1)as(_&Bm).
destruct(YfSo en mid ev rec flag Men Fe(conj(proj1 Sen)Ben)Call F1)as(_&Pm).
assert(Em:Yy m=Yy mid)by exact(f_equal(@Yy F)SFm).
apply Tail;split.
{ apply(Yrp e mid m ev rec Em);split;[exact(proj1 Bm)|intros a A;rewrite(proj2 Bm a A);exact(Oen a A)]. }
{ exact(proj2(YsA mid m ev rec Em Pm)). }
- rewrite evaluate_eqn in IfThrow;cbn[evaluate_body]in IfThrow.
destruct(eval u YzC)as[[[w]| |]|]eqn:G;try discriminate IfThrow.
pose proof(reached_child _ _ _ _ _ _ SiteIf(branch_run _ _ _ _ _ G))as SiteB.
destruct(negb(bool_decide(w=n2w 0)))in IfThrow,SiteB.
+exact(FromQ last Exit(YfzL u last e ev rec exn Mu Fe Gap(conj(proj1 Iu)(proj1(proj2 Iu)))IfThrow)).
+destruct(YfZp _ _ _ _ exn(proj1 Mu)SiteB IfThrow)as(en&mid&Inner&MGen&GT&SF).
pose proof(rjbL_data e u en ev rec MGen Iu)as Ien.
pose proof Ien as((Sen&Oen) &Ben&Aen).
pose proof(path_mapped _ _ _ _ M Inner)as Men.
destruct(Yfz5 en mid ev rec exn Men Fe Gap Aen(Ca en Ien)Sen GT)as(Sm&Om).
pose proof(Yffu en mid ev rec exn Men Fe(conj(proj1 Sen)Ben)GT)as Bm.
assert(SFt:Yl t=Yl mid)by(rewrite Exit;exact SF).
apply(FromQ mid SFt);split.
*split;[exact Sm|intros a A;rewrite(Om a A);exact(Oen a A)].
*exact(proj2 Bm).
Qed.
End QbNL.
Module QyZ.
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
Import QdU Qdr Qfi Qec QcJ QQc Quc QjU QQA Qg5.
Import QSd QIp QbR Qa1 QfN Qr5 QQ6.
Import Q5s Q5Z Qjl QaCn QeP QlC QgA QdI Qi6 QaH Qos QaC QCG QmI Qb9Y QgZ Qeo QnU Qmk QaDr Qnl QaN0 QaDs QOa QaCO QaAj QRY Q5Q Q6e QayO Qvk QxB Qb9T Qx4 Qbc QLU QdO Qef QaCG QaC3 QMB QJk QwP QOB Qb9Z QRf Qou QuW Qb9X QXf QlD Q6M QcQ Q6N Qy5 QkH QPf QJ2 QyQ QLs QAT Qb9w QXR Qb9z Q7A Q2j QbAA Qip QzS QbV.
Import QHF.
Import Qbt Qbk QdL Qi7 QaP Qjx Qeh QaK FrameIterationWork.
Import QkP Qc0 Qbo Qag QbX Qf5.
Import Qhy Qao Qa6 QhI Qe3 Qlv QkX QiX Qnz QlM QdE QQR QSA.
Import QVr QVA QVI QBe Qi1 Qjo QpS Qd5.
Import QoF Qki Qei Qx9 QW2 QcZ QV5 QIT QPz QJw Qxb Qo1 Qka QmH Qae9 QSC QAF QSJ QOd QiJ QbO Qs5 Qaq Qkz QBq Qad6 QGE QaS Qae QDA QG1 QdH Qqn QkM Qqe QaU QeU QjV.
Import Q5S Qkk QWw QaR Qbd QaW QaA Qa9 QaI Qd6 Qbh QR8 QEM.
Import QbCw ProtectedGlobal Q54 QbCv Q5K QbD8.
Import Qik QSf Qes QwS QPS QoS QfQ QbD7 QbCy QEL QCF Qad QbI Qjn QbD6 QbCx QbAN Qhv Qnq Qbn Qh5 Qqy Qfa QC2 QlJ QEh Qnj QVc Qt2 Qb0 QbDA QaJ Qil QqQ Qe5 Qgx QV7 Qgq Qd2 Qac Qvd QbDF QbDJ QbDL Q0E Qrk QbDK QGi Qa61 Qa2 Qe0 QbDI Qrq Q1L QJb Qj2 QaB.
Import Qyw QbK Qk7 Qot QhN Qkh Qye Qi2 QeF Qbu Qbb QhK Qo3 Qh7 SiteTracker.
Import Q8y QEr Qpa QbDM QeN QbDC QkJ.
Import Qat QaE QT QN QpL Qgk Qak QaZ QU QQ QY QhO QcY Qap Qa8 Qxd QBX Qmt QiO QaL QaG Qa5 Qa0 QaO QqV Ql8 QaY QeY Qyj Qks Qrl Qbp Qah QcD QB6 Qk5 Qbl Qa4 Qbf Qaw QeD QcH Qe8 QkU Qam Qth QuB QC3 QDj Qaf Qab Qaa Qau Qby Qcx QgQ Qaj QZ Qgp QiW QbD QnT QG QbG QJ QCz Qqi.
Import MessageFields QnW Qk9 Qdv QOq Qk1 QdZ QaF Qce.
Import QbDN QdV QR9 Qjz QbDO Qbg Qpi QDl Qd3 Qqv Qx7 QyR QjI Qbe QaN Qcf QbU Qom Qay Qkx Qfb QqJ QwG Qa9a Qeq Ql3 QaKv Q2Q Qa7Z QjF QDf.
Import asm.
Import QtM QEK QDQ QCL Qbh QwR QCT QDI QdE QhF Qb5 QDE Qas Qa3 Qfh Qcp QbDQ QaiM QBt QdV Qfq Qb43 Qdv QbDC QbDS QiZ QNj Qpa QPc QadU QDA QEM QoD.
Import QBF QGX Qnz Qzq Qrg Qw4 QnZ QbY.
Import QNk QBe QJg QLg QkD Qcw Qai QcM Qbx Qav Qa1 Qaj Qcg Qct Qh4 QAF QOq QXM.
Import QNz QmL QlN Qmz Qkp Qax QkV QNw Qb4 Qdu QbAy QbAx.
Import QlO QMZ QuG Qno Qc7 Qo1 QiW Qgp Qkl QpS QaP QBs Qka Qcx.
Import Qeg QAn Qil QyC Qdr QkY QaY QZ.
Import QQ1 Qay QwH.
Import Qrl Ql8 QaZ MessageFields.
Import QbS QaM Qzh QbDT Qxv QjW Qmv Qs5 Q5J QjA QbDV Qj8 QdG Qab QbBQ QsL QqQ QBP Qks Qk5 QbDX QaF.
Import QzS QXR QyQ QAT QXf QRY QdO QaH Qad QkJ QbAD Q5S QG1 QdZ QdH QHF QOX QNR QxX QtV QI8 Qtm QPS QbAE Qaqo QCx Qe5 Qf5 Qgx Qd2 Qat QaE QI0 QI2 QIA QKT QqK QKl Qa5 QlM Qaqf QHE Qxb Qce Qqn Qt2 Qrk Qby Qqy Qbb QOd QaS Qae Qb0 QV7 QFm QkF Qgq QcW Qj2 Qfa Qh5 QAw QjN QoS QfQ QwS QiJ Qkk Qaq QSf QbO QbEP QbDP QbDW QXS QeN QbEQ QoB QMi Qj4 Qk1 QjI Qk7 Qbu Qes QbK Qau.
Import Qzt.
Import QR9 Qkx QqJ QwG Qa9a Qbe QDf Ql3 Qcf QjF QbER Qqv Q8y QRl QUH QcJ QaB Qbf Qbg.
Import QN QT QJ Qaf QU Qvt QaO QbL Qpj QdA QLf Qcs QLb QG QpR Qxw QLS Qmn Qao Qpw Qkr QbB QLJ QY QdU QxW Qam Qx5 Qgw QbG QQ QET QN8 QbD Qcv Qpz QcZ QDm Qja QSk Qjr QdM Qbj Qaa Qba QqB QdY QbZ QN9 Qpy Qje Qhr Qac QaC.
Import QaU Qag Qbt Qrx QbX Qkf.
Import Qa9Q QnJ FrameIterationWork Qbk QaJ.
Import Qa9R QCS.
Import Qbn QDU Qa9T Qa9U Qa9V QXX Qf1 Qa9W Qa8 QiD Qf9 QbU QpU QcY Qjo Qd5 Qbl Qap QaG Qak QLT QhO Q6E Qy7 Qv3 QmG QCO QJv Qrq QUT Qcc Qui.
Import Qa2 QQo ProtectedGlobal Q2w QCp Qa60 Q6l QCo Qah QbV QBW.
Import QEe Q4s.
Import Base.
Import Qyj Qa56 QNn Qa55 Qa53 Qbp QT QaN Qat QaE QcS QQ QcB QbM Qqd QP6 QN Qk7 QJ Qa4 Qbf QEe QYH.
Import alignment.
Import SourceAllocation.
Import Parameters.
Import SourceSemantics.
Import QEe QRl QUH QJc QYH QbEX QCF Qkd QaER.
Local Opaque Yh guestAst evaluate dispatcher.
 
Fixpoint lr2(p:prog 64):option(list(exp 64)):=match p with|panLang.Skip=>Some[]
|panLang.Return e=>Some[e]
|Seq a b|If _ a b=>match lr2 a,lr2 b with Some xs,Some ys=>Some(xs++ys)%list|_,_=>None end|Dec _ _ _ p|DecCall _ _ _ _ p=>lr2 p|panLang.Store _ _=>Some[]
|panLang.Call(Some(None,None))_ _=>Some[]
|_=>None end.
Theorem YfzO {F} p xs:lr2 p=Some xs ->forall(root:prog 64)(start s t:state 64 F)ret,reached root start p s ->evaluate(p,s)=(Some(panSem.Return ret),t) ->exists expr st,List.In expr xs/\ reached root start(panLang.Return expr)st/\eval st expr=Some ret.
Proof.
revert xs;induction p;intros xs Check;cbn[lr2]in Check;repeat match type of Check with context[match ?x with Some _=>_|None=>_ end]=>match x with lr2 _=>fail 1|_=>destruct x end end;try discriminate Check;intros root start st0 t ret At Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite ?fix_clock_evaluate in Run.
all:try solve[repeat match type of Run with context[match ?x with _=>_ end]=>destruct x end;try discriminate Run;repeat match type of Run with context[if ?c then _ else _]=>destruct c end;try discriminate Run;try(injection Run as Run _;discriminate Run)].
all:lazymatch goal with At:reached _ _(Dec _ _ _ _)_|- _=>destruct(eval st0 e)as[val|]eqn:E;[|discriminate Run];destruct(bool_decide _)eqn:Sh;[apply bool_decide_spec in Sh|discriminate Run];destruct(evaluate(p,_))as[o u]eqn:Body;injection Run as ->_;eapply IHp;[exact Check|eapply reached_child;[exact At|eapply dec_run;[eassumption|first[eassumption|symmetry;eassumption]]]|exact Body] |_=>idtac end.
all:lazymatch goal with At:reached _ _(DecCall _ _ _ _ _)_|- _=>destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A;[|discriminate Run];destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:L;[|discriminate Run];destruct(clock st0=?0)eqn:Cl;[discriminate Run|apply N.eqb_neq in Cl];rewrite fix_clock_evaluate in Run;destruct(evaluate(b,_))as[[r|]u]eqn:B;[destruct r|];try discriminate Run;destruct(_&&_)%bool eqn:Sh;[|discriminate Run];apply andb_true_iff in Sh as[S T];apply bool_decide_spec in S,T;destruct(evaluate(p,_))as[o z]eqn:Body;injection Run as ->_;eapply IHp;[exact Check|eapply reached_child;[exact At|eapply continuation_run;[exists vs;split;[exact A|split;[exact L|exact Cl]]|exact B|exact S|exact T]]|exact Body] |_=>idtac end.
all:try solve[destruct(eval st0 e)as[val|]eqn:E;[|discriminate Run];destruct(bool_decide _)eqn:Sh;[apply bool_decide_spec in Sh|discriminate Run];destruct(evaluate(p,_))as[o u]eqn:Body;injection Run as ->_;eapply IHp;[exact Check|eapply reached_child;[exact At|eapply dec_run;[eassumption|first[eassumption|symmetry;eassumption]]]|exact Body]].
all:try solve[destruct(lr2 p1)as[lefts|];[|discriminate Check];destruct(lr2 p2)as[rights|];[injection Check as<-|discriminate Check];destruct(evaluate(p1,st0))as[[r|]u]eqn:First;
[injection Run as -> <-;destruct(IHp1 _ eq_refl _ _ _ _ _(reached_child _ _ _ _ _ _ At(seq_left_run _ _ _))First)as(x&st&In&R&E);exists x,st;split;[apply in_or_app;left;exact In|auto]
|destruct(IHp2 _ eq_refl _ _ _ _ _(reached_child _ _ _ _ _ _ At(seq_right_run _ _ _ _ First))Run)as(x&st&In&R&E);exists x,st;split;[apply in_or_app;right;exact In|auto]]].
all:try solve[destruct(lr2 p1)as[lefts|];[|discriminate Check];destruct(lr2 p2)as[rights|];[injection Check as<-|discriminate Check];destruct(eval st0 e)as[[[w]| | ]|]eqn:G;try discriminate Run;pose proof(reached_child _ _ _ _ _ _ At(branch_run _ p1 p2 _ _ G))as Branch;destruct(negb _)eqn:Z in Run,Branch;
[destruct(IHp1 _ eq_refl _ _ _ _ _ Branch Run)as(x&st&In&R&E);exists x,st;split;[apply in_or_app;left;exact In|auto]
|destruct(IHp2 _ eq_refl _ _ _ _ _ Branch Run)as(x&st&In&R&E);exists x,st;split;[apply in_or_app;right;exact In|auto]]].
all:try solve[destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A;[|discriminate Run];destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:L;[|discriminate Run];destruct(clock st0=?0)eqn:Cl;[discriminate Run|apply N.eqb_neq in Cl];rewrite fix_clock_evaluate in Run;destruct(evaluate(b,_))as[[r|]u]eqn:B;[destruct r|];try discriminate Run;destruct(_&&_)%bool eqn:Sh;[|discriminate Run];apply andb_true_iff in Sh as[S T];apply bool_decide_spec in S,T;destruct(evaluate(p,_))as[o z]eqn:Body;injection Run as ->_;eapply IHp;[exact Check|eapply reached_child;[exact At|eapply continuation_run;[exists vs;auto|exact B|exact S|exact T]]|exact Body]].
all:try solve[injection Check as<-;destruct(eval st0 e)eqn:E;[|discriminate Run];destruct(_<=?_)in Run;[injection Run as ->_|discriminate Run];exists e,st0;split;[now left|auto]].
all:repeat match goal with q:(_*_)%type|- _=>destruct q end;repeat match type of Check with context[match ?x with _=>_ end]=>destruct x end;try discriminate Check;cbn in Run;repeat match type of Run with context[match ?x with _=>_ end]=>destruct x end;try discriminate Run;repeat match type of Run with context[if ?c then _ else _]=>destruct c end;try discriminate Run.
Qed.
 
Example gc_rest2_returns:lr2 YcT=Some[panLang.Const(n2w 1)].
Proof. vm_compute;reflexivity. Qed.
Lemma YfzP {F}(u last:state 64 F)v:evaluate(YcT,u)=(Some(panSem.Return v),last) ->v=ValWord(n2w 1).
Proof.
intro Run;destruct(YfzO _ _ gc_rest2_returns YcT u u last v(reached_root _ _)Run)as(e&st& [<-|[]] &_&Read).
cbn in Read;injection Read as<-;reflexivity.
Qed.
 
Definition Ysu(p:prog 64):bool:=match p with Seq(panLang.Call _ f _)_=>bool_decide(f=strlit "start_child") |_=>false end.
Definition YfzQ:=match prefix_target Ysu[]YcT with Some(Seq(panLang.Call _ _ a)_)=>a|_=>[]end.
Definition YhV:prog 64:=panLang.Call(Some(None,None))(strlit "start_child")YfzQ.
Example sc_cut:prefix_target Ysu[]YcT=Some(Seq YhV(panLang.Return(panLang.Const(n2w 1)))).
Proof. vm_compute;reflexivity. Qed.
 
End QyZ.
Module QrR.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QdU QaC QT QN QU Qak Qdr Qap Qac QaY Qaw Qfi QgQ QaO Qou Qec QY QaG QcJ.
Import asm.
Import QQc Quc QaL QjU QQA Qg5 Qeo Qbc QSd QIp QQ QbR Qa1 Qat QaE QfN Qr5 QJ QQ6.
Import alignment.
Import QcZ Q5s Q5Z Qjl Qbc Qae QaCn Qad QeP QlC Q6N QgA Qbb QaG QaL Qak QU Qay Qap QdI Qi6 QaH Qaq QY QzS Qa5 QZ Qos QaY QaC QN QT QCG QmI QQ Qb9Y QgZ Qeo.
Import Parameters SourceSemantics.
Import QnU Qmk QaDr Qnl QdO Qa0 QaN0.
Import QaDs QOa QaCO QaAj QRY Q5Q Q6e QayO Qvk QxB Qb9T Qx4 Qbc QLU QdO QQ Qef QaCG QaC3 QMB QJk QwP QOB Qac Qb9Z QRf Qou QuW Qb9X Q2j QXf QlD QaS Q6M QcQ QzS Q6N Qy5 QkH QPf Qab QJ2 QyQ QLs.
Import SourceAllocation.
Import QAT Qb9w QXR Qb9z Q7A Q2j QbAA Qkk QfQ QoS QbO Qaq Qip QzS QOd QbV Qa8 Qs5 QEM QDA QG1 QiJ QHF QdH Qb0 Qce QdZ Qqn.
Import QT QN QU QbU Qa2 Qbt Qbk QdL Qi7 QaP Qap QZ QY QaF Qjx Qeh QaK QaJ FrameIterationWork QJ Qac.
Import Parameters.
Import QkP Qc0 Qbo Qag QbX Qf5 Qak QY Qhy Qe0 Qam Qao Qbg Qa6 QhI Qe3 Qaf Qe5 QbD QaJ Qlv QaE Qat QkX QiX Qnz QlM QdE QQR QSA QdV QVr QVA QVI QBe Qi1 Qjo QpS Qa8 Qd5.
Import QoF Qdv Qki Qei Qx9 QW2 QcZ Qk5 QV5 QIT QpL QPz QJw QaG QaL Qbl QcY Qxb Qo1 Qka QmH Qae9 QSC Qrk QAF QSJ QOd QiJ QbO Qs5 Qaq Qkz QBq Qad6 QGE QaS Qae QDA QG1 QdH Qce QdZ Qqn Qgk QkM Qqe QaU QeU QjV QaF Qgx Qd2 Q5S Qkk Qvd QWw QeN QaR Qbd QaW QaA Qa9 QaI Qd6 Qbh QR8 QkJ QEM.
Import QbCw ProtectedGlobal Q54 QbCv Q1L Qyw Q5K QbD8.
Import Qik Qd3 Qau QSf Qes QwS QPS QoS QfQ.
Import QbD7 QbCy Qa2 QbU QEL QCF Qo3 Qad QbI Qaw Qjn Qeq Qbe Qbu QQ QbD6 QbCx QbAN QyR Qay Qhv Qnq SiteTracker Qbn Qah QJb Qj2 Qgq Qh5 Qqy Qfa Qye Qi2 QC2 QlJ.
Import Qh7 QZ QbK QeF Qab Qaa QEh Qnj QVc Qt2 Qb0.
Import SourceSemantics.
Import QbDA QaJ Qil QqQ Qe5 Qgx QV7 Qgq Qd2 Qac Qvd QeN QaE QbDF QbDJ QbDL Q0E Qks Qyj Qby Qrk QbDK QaG QGi Qa61 Qa2 Qbl Qcx Qe0 Qpi QbDI Qrq QqV Q1L QJb Qbg Qj2 QaB.
Import Qyw Qd3 Qau QbK QyR QjI Qk7 Qot QhN Qkh Qbe Qfb Qkx Qye Qi2 QbU QeF Qbu QaL Qbb QhK Qo3 Qh7 SiteTracker.
Import Q8y QEr QaN Qpa.
Import QbDM.
Import QpL Qgk Qxd QBX Qmt QiO QqV QeY Qyj Qbp QcD QB6 Qa4 Qaw QeD QcH Qe8 QkU Qth QuB QC3 QDj QgQ QnT QCz Qqi.
Import QbDN Qjz QbDO QDl QJb QbHG Qx7 QyR QaN Qfb Qeq QaKv Q2Q Qa7Z.
Import QI0 QI2 QIA QKT QqK QKl QlM QJw QjU Qio QIT QaL Qacs QnW Qk9 Q0E QGi Qa61 Qi0 QtM QEK QDQ QCL Qbh QwR QCT QDI QdE QhF Qb5 QDE Qas Qa3 Qfh Qcp QbDQ QaiM QBt QdV Qfq Qb43 Qdv QbDC QbDS QiZ QNj Qpa QPc QadU QDA QEM QoD.
Import QBF QGX Qnz Qzq Qrg Qw4 QnZ QbY.
Import QNk QBe QJg QLg QkD Qcw Qai QcM Qbx Qav Qa1 Qaj Qcg Qct Qh4 QAF QOq QXM.
Import QNz QmL QlN Qmz Qkp Qax QkV QNw Qb4 Qdu QbAy QbAx.
Import QlO QMZ QuG Qno Qc7 Qo1 QiW Qgp Qkl QpS QaP Qa5 QBs Qka Qcx.
Import Qeg QAn Qil QyC Qdr QkY QaY QZ.
Import QQ1 Qay QwH.
Import Qrl Ql8 QaZ MessageFields.
Import QbS QaM Qzh QbDT Qxv QjW Qmv Qs5 Q5J QjA QbDV Qj8 QdG Qab QbBQ QsL QqQ QBP Qks Qk5 QbDX QaF.
Import QzS QXR QyQ QAT QXf QRY QdO QaH Qad QkJ QbAD Q5S QG1 QdZ QdH QHF QOX QNR QxX QtV QI8 Qtm QPS QbAE Qaqo QCx Qe5 Qf5 Qgx Qd2 Qat QaE Qaqf QHE Qxb Qqn Qt2 Qrk Qby Qqy Qbb QOd QaS Qae Qb0 QV7 QFm QkF Qgq QcW Qj2 Qfa Qh5 QAw QjN QoS QfQ QwS QiJ Qkk Qaq QSf QbO QbEP QbDP QbDW QXS QeN QbEQ QoB QMi Qj4 Qk1 QjI Qk7 Qbu Qes Qau.
Import Qzt.
Import QR9 Qkx QqJ QwG Qa9a Qbe QDf Ql3 Qcf QjF QCF QbDL QpP QbDK Qom Qpi Qa0.
Import QN QT QJ Qaf QU Qvt QaO QbL Qpj QdA QLf Qcs QLb QG QpR Qxw QLS Qmn Qao Qpw Qkr QbB QLJ QY QdU QxW Qam Qx5 Qgw QQ QET QN8 QbD Qcv Qpz QcZ QDm Qja QSk Qjr QdM Qbj Qaa Qba QqB QdY QbZ QN9 Qpy Qje Qhr Qac QaC.
Import QaU Qag Qbt Qrx QbX Qkf.
Import Qa9Q QnJ FrameIterationWork Qbk QaJ.
Import Qa9R QCS.
Import Qbn QDU Qa9T Qa9U Qa9V QXX Qf1 Qa9W Qa8 QiD Qf9 QbU QpU QcY Qjo Qd5 Qbl Qap QaG Qak QLT QhO Q6E Qy7 Qv3 QmG QCO QJv Qrq QUT Qcc Qui.
Import Qa2 QQo ProtectedGlobal Q2w QCp Qa60 Q6l QCo Qah QbV QBW.
Import QbER Qqv Q8y QEe QRl QcJ QaB QbG Qbf Qbg QjX QUH QJc Q4s Qd3 QbK Qce.
Import Base.
Import Qyj Qa56 QNn Qa55 Qa53 Qbp QT QaN Qat QaE QcS QQ QcB QbM Qqd QP6 QN Qk7 QJ Qa4 Qbf.
Import QEe QUH QJc QYH QCF QaER.
Import QbNL QjX Qpi Qkd QyZ QbEX QWN QRl.
Open Scope N_scope.
Local Opaque Yh guestAst evaluate dispatcher.
Lemma Ypi {F}(o x y:state 64 F)ev rec:Yy y=Yy x ->qbb o ev rec x ->qbb o ev rec y.
Proof. intros E(B&P);exact(conj(Yrp o x y ev rec E B)(Yem x y ev E P)). Qed.
Lemma Yg6 {F}(o x y:state 64 F)ev rec:Yl y=Yl x ->qbb o ev rec x ->qbb o ev rec y.
Proof. intro E;exact(Ypi o x y ev rec(f_equal(@Yy F)E)). Qed.
 
Lemma YfzR {F}(s t o:state 64 F)ev rec:YH ev ->w2n rec+104<=w2n ev ->globals t=globals s ->
(forall a,(w2n a<w2n ev \/w2n ev+280<=w2n a \/exists j,List.In j[8;16;24;32;40;88;136;232] /\a=(ev+n2w j)%w) ->memory t a=memory s a) ->qbb o ev rec s ->qbb o ev rec t.
Proof.
intros Fe Gap Gl Kp(Bx&Bf).
split;[exact(Yfyy s t o ev rec Fe Gap Gl Kp Bx)|].
apply(YiV s t ev);[rewrite Gl;reflexivity| |exact Bf].
intros i I;unfold Yj;apply Kp;right;right;exists i;split;[destruct I as[->|[->| ->]];cbn;tauto|reflexivity].
Qed.
 
Lemma YfzS {F} root(start:state 64 F)ev rec site f args:mapped start ->YH ev ->YcH f=true ->YN site f args ->YcF root start(fun x=>YiQ x ev rec)site f args.
Proof.
intros M Fr Check Here x body ls rt o z Visit((Ex&Cur&Empty&Sx) &Gx)Enter Body Good;pose proof(path_mapped _ _ _ _ M Visit)as Mx.
pose proof Enter as(vs&_&L&_);rewrite(proj1 Mx)in L.
assert(Keys:forall key,List.In key YdAO ->FLOOKUP(globals z)key=FLOOKUP(globals x)key).
{ intros key I;pose proof((proj1(forallb_forall _ _))effect_handler_keys key I)as A.
pose proof((proj1(forallb_forall _ _))A f(YBf f Check))as K.
exact(Ybx key 7 f K vs body ls rt L(set_locals ls(dec_clock x))z o(proj1 Mx)Body). }
assert(Global:YF z ev/\FLOOKUP(globals z)(strlit "cur_cont")=Some(ValWord rec) /\Ybh z).
{ split;[unfold YF;rewrite Keys by(left;reflexivity);exact Ex|split;[rewrite Keys by(right;left;reflexivity);exact Cur|destruct Empty as(w&Val);exists w;rewrite Keys by(right;right;left;reflexivity);exact Val]]. }
assert(Finish:Ygu z ev ->Yad z ev ->YiQ z ev rec)by(intros St Buf;split;[unfold Ya5;tauto|exact Buf]).
unfold YcH in Check;repeat rewrite orb_true_iff in Check;destruct Check as[[Slot|Pop]|Push].
+apply Finish;[exact(YdAi x z f args body ls rt ev o Slot Mx Ex Sx Enter Body)|exact(Yddp x z f args body ls rt ev o Slot Mx Ex Enter Body Gx)].
+apply bool_decide_spec in Pop;subst f.
assert(D:FLOOKUP Yh(strlit "stack_pop")=Some([],(Yi guestFn_stack_pop,Comb[One;One;One;One])))by(vm_compute;reflexivity).
pose proof Enter as(_vs&_&Look&_);pose proof(Yaj _ _ _ _ _ _ _ _ _(proj1 Mx)D Look)as ->.
apply Finish;[exact(YdAh(set_locals ls(dec_clock x))z ev o Mx Fr Ex Sx Body Good)|exact(Yddq(set_locals ls(dec_clock x))z ev o Mx Fr Ex Body Good(Yem x _ ev eq_refl Gx))].
+apply bool_decide_spec in Push;subst f;destruct(YDe x args body ls rt(proj1 Mx)Enter)as(-> &Width).
apply Finish;[exact(YdAg(set_locals ls(dec_clock x))z ev o Mx Fr Ex Sx Width Body Good)|].
exact(Yddr(set_locals ls(dec_clock x))z ev o Mx Fr Ex Sx Width Body Good(Yem x _ ev eq_refl Gx)).
Qed.
Lemma YVV {F} root(start o:state 64 F)ev rec site f args:mapped start ->YH ev ->w2n rec+104<=w2n ev ->YcH f=true ->YN site f args ->YcF root start(qbb o ev rec)site f args.
Proof.
intros M Fe Gap Se Here x p ls rt r z At(Bx&Px)Enter Body Fl.
pose proof(Ykf root start o ev rec site f args M Fe Gap Se Here x p ls rt r z At Bx Enter Body Fl)as Bz.
pose proof(YfzS root start ev rec site f args M Fe Se Here x p ls rt r z At(conj(proj1(proj1 Bx))Px)Enter Body Fl)as Pz.
exact(conj Bz(proj2 Pz)).
Qed.
 
Lemma YfzT {F} root(start o:state 64 F)ev rec site args:mapped start ->YH ev ->w2n rec+104<=w2n ev ->YN site(strlit "charge_state_gas")args ->YcF root start(qbb o ev rec)site(strlit "charge_state_gas")args.
Proof.
intros M Fe Gap Here x p ls rt r z At Ix Enter Body Fl.
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof Enter as(vs&_&Look&_).
pose proof(Yaj _ _ _ _ _ _ _ _ _(proj1 Mx)charge_lookup Look)as ->.
pose proof Ix as((Sx&_) &_).
pose proof(proj1(proj1 Sx))as Ev.
pose proof(YfzD(set_locals ls(dec_clock x))z ev _ YbNz r(proj1 Mx)Ev Fe(proj1 state_charge_writes_checked)(proj1(proj2 state_charge_writes_checked))(proj2(proj2 state_charge_writes_checked))charge_cw Body)as Kp.
exact(YfzR x z o ev rec Fe Gap(YfZe(set_locals ls(dec_clock x))z r(proj1 Mx)Body)Kp Ix).
Qed.
 
Lemma YfzU {F}(x z o:state 64 F)ev rec r:mapped x ->YH ev ->w2n rec+104<=w2n ev ->qbb o ev rec x ->evaluate(panLang.Call(Some(None,None))(strlit "set_retdata")[Var Local(strlit "empty");panLang.Const(n2w 0)],x)=(r,z) ->YaX r ->qbb o ev rec z.
Proof.
intros Mx Fe Gap((Sx&Ox) &Bx)Run Flow.
pose proof(proj1 Sx)as(Ev&Cur& (empty&Empty) &_).
assert(Safe:@YDO F(panLang.Call(Some(None,None))(strlit "set_retdata")[Var Local(strlit "empty");panLang.Const(n2w 0)])).
{ assert(Ck:evm_error_free(evm_safe_callee 16)(panLang.Call(Some(None,None))(strlit "set_retdata")[Var Local(strlit "empty");panLang.Const(n2w 0)])=true)by(vm_compute;reflexivity).
exact(YAt _(Ynd 16)(panLang.Call(Some(None,None))(strlit "set_retdata")[Var Local(strlit "empty");panLang.Const(n2w 0)])Ck). }
assert(NR:Qay.normal_or_return r).
{ destruct r as[[| | | |rv|tag ex|evt]|];cbn;auto;try contradiction Flow.
change(tag=strlit "EvmErr")in Flow;subst tag;exfalso;exact(Safe x z ex(proj1 Mx)Run). }
destruct(YbE _ _ x z r Run NR)as(vs&p&ls&sh&out&u&Args&Look&Body&_& ->).
cbn[extra.OPT_MMAP eval]in Args.
destruct(FLOOKUP(locals x)(strlit "empty"))as[ve|]eqn:Le;[|discriminate Args].
injection Args as<-.
assert(Fn:FLOOKUP Yh(strlit "set_retdata")=Some([(strlit "p",One);(strlit "n",One)],(Yi guestFn_set_retdata,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 Mx),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Body with evaluate(_,?entry)=_=>destruct(Y65 entry u ev empty out ltac:(unfold Ya;cbn[set_locals locals];vm_compute;reflexivity)Ev Empty Body)as(G&Keep)end.
split.
- apply(Yfys x(set_locals(locals x)u)o ev rec Fe Gap G);[|exact(conj Sx Ox)].
intros a Away;apply Keep;intros i In;apply Away;cbn[YjD List.In]in*;tauto.
- apply(YiV x(set_locals(locals x)u)ev);[change(FLOOKUP(globals u)(strlit "frame_mem_ptr")=FLOOKUP(globals x)(strlit "frame_mem_ptr"));rewrite G;reflexivity| |exact Bx].
pose proof Fe as(Pf&Roof&_);change scratchEnd with 2965299200 in Roof.
intros i I;unfold Yj;change(memory u(ev+n2w i)%w=memory x(ev+n2w i)%w);apply Keep;intros j J E.
apply(f_equal(@w2n 64))in E;rewrite !Yq in E by(unfold YmO in I;cbn in J,I;change(dimword 64)with 18446744073709551616;intuition lia).
unfold YmO in I;cbn in J,I;intuition lia.
Qed.
 
Lemma YfzV {F}(x z o:state 64 F)ev rec a e r:Yvv[64;72;184]a e=true ->YH ev ->w2n rec+104<=w2n ev ->qbb o ev rec x ->evaluate(panLang.Store a e,x)=(r,z) ->YaX r ->qbb o ev rec z.
Proof.
intros Sq Fe Gap Ix Run Flow.
pose proof Ix as((Sx&_) &_);pose proof(proj1(proj1 Sx))as Ev.
pose proof Fe as(Pf&Rf&_);change scratchEnd with 2965299200 in Rf.
assert(Off:forall i,i<=280 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply Yq;change(dimword 64)with 18446744073709551616;lia).
pose proof Run as E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval x a)as[[[dst]| |]|]eqn:A,(eval x e)as[v|]eqn:V;try(injection E as<- <-;cbn in Flow;contradiction).
destruct(mem_stores _ _ _ _)eqn:St in E;try(injection E as<- <-;cbn in Flow;contradiction).
injection E as<- _.
destruct(YAq _ _ _ x ev dst v Sq Ev A V)as(i&wv&In& -> & ->).
apply(YfzR x z o ev rec Fe Gap(proj2(Ybl _ _ _ _ Run)));[|exact Ix].
intros addr Aw;apply(proj2(proj2(YbK _ _ _ _ _ _ A V Run)));intro E0;subst addr.
destruct Aw as[Aw|[Aw|(j&J&E1)]];
[rewrite Off in Aw by(cbn in In;intuition lia);lia|rewrite Off in Aw by(cbn in In;intuition lia);cbn in In;intuition lia|apply(f_equal(@w2n 64))in E1;rewrite !Off in E1 by(cbn in In,J;intuition lia);cbn in In,J;intuition lia].
Qed.
 
Definition gcw {F}(o:state 64 F)ev rec(q:panLang.prog 64)(s:state 64 F):=forall site f args,gc_wr f=true ->YN site f args ->YcF q s(qbb o ev rec)site f args.
 
Lemma YfzW {F}(s t o:state 64 F)ev rec stmt r:Yj9 YfZx(effect_function gc_bnd 5)stmt=true ->mapped s ->YH ev ->w2n rec+104<=w2n ev ->gcw o ev rec stmt s ->qbb o ev rec s ->evaluate(stmt,s)=(r,t) ->YaX r ->qbb o ev rec t.
Proof.
intros Check M Fr Gap W Qs Run Flow.
set(Q:=qbb o ev rec).
assert(Transfer:forall x y,Yy y=Yy x ->memaddrs y=memaddrs x ->be y=be x ->Q x ->Q y)by(intros x y E _ _;exact(Ypi o x y ev rec E)).
assert(Calls:forall site f args,gc_bnd f=true ->YN site f args ->YcF stmt s Q site f args).
{ intros site f args B Here.
unfold gc_bnd in B;rewrite !Bool.orb_true_iff in B;destruct B as[[[[Se|Lt]|Cg]|Cr]|Wg].
- exact(YVV stmt s o ev rec site f args M Fr Gap Se Here).
- apply bool_decide_spec in Lt;subst f.
assert(Al:arithmetic_reader 5(strlit "u256_lt")=true)by(vm_compute;reflexivity).
exact(reader_invocation stmt s Q(strlit "u256_lt")Al Transfer M site args Here).
- apply bool_decide_spec in Cg;subst f;exact(YfzT stmt s o ev rec site args M Fr Gap Here).
- apply bool_decide_spec in Cr;subst f;exact(YfzF stmt s o ev rec site args M Fr Gap Here).
- exact(W site f args Wg Here). }
refine(YAp stmt s Q Transfer _(Yo1 stmt s Q Transfer gc_bnd Calls M 5)M YfZx _ stmt Check s r t(reached_root _ _)Qs Run Flow).
intros q Sp x r0 z At Ix Body Fl.
pose proof(path_mapped _ _ _ _ M At)as Mx.
unfold YfZx,YfZX in Sp;rewrite !Bool.orb_true_iff in Sp;destruct Sp as[[Rc|Sp]|Sp].
- apply YfZV in Rc;subst q.
exact(YfzU x z o ev rec r0 Mx Fr Gap Ix Body Fl).
- destruct q;try discriminate Sp.
assert(R0:r0=None).
{ pose proof Body as E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval x e)as[[[dst]| |]|],(eval x e0);try(injection E as<- <-;cbn in Fl;contradiction).
destruct(mem_stores _ _ _ _);try(injection E as<- <-;cbn in Fl;contradiction).
injection E as<- _;reflexivity. }
subst r0;destruct Ix as(Bx&Px).
split;[exact(Yfyt x z o ev rec _ _ Sp Fr Gap Bx Body)|exact(proj2(YfSl x z ev rec _ _ Sp Fr(conj(proj1(proj1 Bx))Px)Body))].
- destruct q;try discriminate Sp.
exact(YfzV x z o ev rec _ _ r0 Sp Fr Gap Ix Body Fl).
Qed.
 
Lemma YfzX {F}(en u last o:state 64 F)ev rec c a b ret:Yj9 YfZx(effect_function gc_bnd 5)a=true ->mapped u ->YH ev ->w2n rec+104<=w2n ev ->reached YbF en(Seq(If c a panLang.Skip)b)u ->(forall s,reached YbF en a s ->gcw o ev rec a s) ->qbb o ev rec u ->evaluate(Seq(If c a panLang.Skip)b,u)=(Some(panSem.Return ret),last) ->qbb o ev rec last \/exists m,evaluate(If c a panLang.Skip,u)=(None,m) /\qbb o ev rec m/\evaluate(b,m)=(Some(panSem.Return ret),last).
Proof.
intros Ck Mu Fe Gap Site Wa Iu Run.
pose proof(reached_child _ _ _ _ _ _ Site(seq_left_run _ _ _))as SiteIf.
destruct(seq_split _ _ _ _ _ Run)as[(m&IfRun&Rest)|(_&IfRun)].
- right;exists m;split;[exact IfRun|split;[|exact Rest]].
pose proof IfRun as E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval u c)as[[[w]| |]|]eqn:G;try discriminate E.
pose proof(reached_child _ _ _ _ _ _ SiteIf(branch_run _ _ _ _ _ G))as SiteB.
destruct(negb(bool_decide(w=n2w 0)))in E,SiteB.
+exact(YfzW u m o ev rec a None Ck Mu Fe Gap(Wa u SiteB)Iu E Logic.I).
+rewrite evaluate_eqn in E;cbn[evaluate_body]in E;injection E as<-;exact Iu.
- left;pose proof IfRun as E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval u c)as[[[w]| |]|]eqn:G;try discriminate E.
pose proof(reached_child _ _ _ _ _ _ SiteIf(branch_run _ _ _ _ _ G))as SiteB.
destruct(negb(bool_decide(w=n2w 0)))in E,SiteB.
+exact(YfzW u last o ev rec a _ Ck Mu Fe Gap(Wa u SiteB)Iu E Logic.I).
+rewrite evaluate_eqn in E;cbn[evaluate_body]in E;discriminate E.
Qed.
Lemma YfzY {F}(en u last o:state 64 F)ev rec c a b ex:Yj9 YfZx(effect_function gc_bnd 5)a=true ->mapped u ->YH ev ->w2n rec+104<=w2n ev ->reached YbF en(Seq(If c a panLang.Skip)b)u ->(forall s,reached YbF en a s ->gcw o ev rec a s) ->qbb o ev rec u ->evaluate(Seq(If c a panLang.Skip)b,u)=(Some(Exception(strlit "EvmErr")ex),last) ->qbb o ev rec last \/exists m,evaluate(If c a panLang.Skip,u)=(None,m) /\qbb o ev rec m/\evaluate(b,m)=(Some(Exception(strlit "EvmErr")ex),last).
Proof.
intros Ck Mu Fe Gap Site Wa Iu Run.
pose proof(reached_child _ _ _ _ _ _ Site(seq_left_run _ _ _))as SiteIf.
destruct(seq_split _ _ _ _ _ Run)as[(m&IfRun&Rest)|(_&IfRun)].
- right;exists m;split;[exact IfRun|split;[|exact Rest]].
pose proof IfRun as E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval u c)as[[[w]| |]|]eqn:G;try discriminate E.
pose proof(reached_child _ _ _ _ _ _ SiteIf(branch_run _ _ _ _ _ G))as SiteB.
destruct(negb(bool_decide(w=n2w 0)))in E,SiteB.
+exact(YfzW u m o ev rec a None Ck Mu Fe Gap(Wa u SiteB)Iu E Logic.I).
+rewrite evaluate_eqn in E;cbn[evaluate_body]in E;injection E as<-;exact Iu.
- left;pose proof IfRun as E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval u c)as[[[w]| |]|]eqn:G;try discriminate E.
pose proof(reached_child _ _ _ _ _ _ SiteIf(branch_run _ _ _ _ _ G))as SiteB.
destruct(negb(bool_decide(w=n2w 0)))in E,SiteB.
+exact(YfzW u last o ev rec a _ Ck Mu Fe Gap(Wa u SiteB)Iu E eq_refl).
+rewrite evaluate_eqn in E;cbn[evaluate_body]in E;discriminate E.
Qed.
 
Definition YfzZ {F}(o:state 64 F)ev rec(en:state 64 F):=gcw o ev rec(before_mark gc_m1 YbF)en/\
(forall q s,reached YbF en q s ->gcw o ev rec q s) /\
(forall s,reached YbF en YgO s ->gcw o ev rec(before_mark gc_m2 YgO)s).
 
Theorem Yfza {F}(en t o:state 64 F)ev rec ret:mapped en ->YH ev ->w2n rec+104<=w2n ev ->YfzZ o ev rec en ->qbb o ev rec en ->evaluate(YbF,en)=(Some(panSem.Return ret),t) ->qbb o ev rec t \/exists u last,reached YbF en YcT u/\qbb o ev rec u/\
evaluate(YcT,u)=(Some(panSem.Return ret),last) /\Yl t=Yl last.
Proof.
intros M Fe Gap(W1&Wr&W2)Ien Run.
destruct gc_checked as(K1&K2&K3&K4).
destruct gc_cut1 as(C1&S1).
destruct(YgK _ _ _ _ C1 _ _ _ _ _(reached_root YbF en)Run)as(u&last&Path&Site&_&Bind).
destruct(YjU _ _ _ _ _ Path _ _ Bind)as(z&Back&Exit);rewrite Run in Back;injection Back as<-.
destruct(YfJ _ _ _ _ _ Path)as(pre&Exec&Data).
pose proof(YfzW en pre o ev rec _ None K1 M Fe Gap W1 Ien Exec Logic.I)as Ipre.
pose proof(Ypi o pre u ev rec(eq_sym Data)Ipre)as Iu.
pose proof(path_mapped _ _ _ _ M Site)as Mu.
rewrite S1 in Bind,Site.
destruct(YfzX en u last o ev rec _ _ _ _ K2 Mu Fe Gap Site(fun s R=>Wr _ s R)Iu Bind)as[Il|(m&IfRun&Im&Rest)].
{ left;exact(Yg6 o last t ev rec Exit Il). }
pose proof(reached_child _ _ _ _ _ _ Site(seq_right_run _ _ _ _ IfRun))as SiteR.
pose proof(path_mapped _ _ _ _ M SiteR)as Mm.
destruct gc_cut2 as(C2&S2).
destruct(YgK _ _ _ _ C2 _ _ _ _ _ SiteR Rest)as(u2&last2&Path2&Site2&_&Bind2).
destruct(YjU _ _ _ _ _ Path2 _ _ Bind2)as(z2&Back2&Exit2);rewrite Rest in Back2;injection Back2 as<-.
destruct(YfJ _ _ _ _ _ Path2)as(pre2&Exec2&Data2).
pose proof(YfzW m pre2 o ev rec _ None K3 Mm Fe Gap(W2 m SiteR)Im Exec2 Logic.I)as Ipre2.
pose proof(Ypi o pre2 u2 ev rec(eq_sym Data2)Ipre2)as Iu2.
pose proof(path_mapped _ _ _ _ M Site2)as Mu2.
rewrite S2 in Bind2,Site2.
assert(Ex:Yl t=Yl last2)by(rewrite Exit;exact Exit2).
destruct(YfzX en u2 last2 o ev rec _ _ _ _ K4 Mu2 Fe Gap Site2(fun s R=>Wr _ s R)Iu2 Bind2)as[Il|(m2&IfRun2&Im2&Rest2)].
{ left;exact(Yg6 o last2 t ev rec Ex Il). }
right;exists m2,last2;split;[exact(reached_child _ _ _ _ _ _ Site2(seq_right_run _ _ _ _ IfRun2))|split;[exact Im2|split;[exact Rest2|exact Ex]]].
Qed.
 
Theorem Yfzb {F}(en t o:state 64 F)ev rec ex:mapped en ->YH ev ->w2n rec+104<=w2n ev ->YfzZ o ev rec en ->qbb o ev rec en ->evaluate(YbF,en)=(Some(Exception(strlit "EvmErr")ex),t) ->qbb o ev rec t \/exists u last,reached YbF en YcT u/\qbb o ev rec u/\
evaluate(YcT,u)=(Some(Exception(strlit "EvmErr")ex),last) /\Yl t=Yl last.
Proof.
intros M Fe Gap(W1&Wr&W2)Ien Run.
destruct gc_checked as(K1&K2&K3&K4).
destruct gc_cut1 as(C1&S1).
destruct(YDJ _ _ _ C1 YbF en en t _ ex(reached_root YbF en)Run)as[Pre|(u&last&Path&Site&Bind)].
{ left;exact(YfzW en t o ev rec _ _ K1 M Fe Gap W1 Ien Pre eq_refl). }
destruct(YjU _ _ _ _ _ Path _ _ Bind)as(z&Back&Exit);rewrite Run in Back;injection Back as<-.
destruct(YfJ _ _ _ _ _ Path)as(pre&Exec&Data).
pose proof(YfzW en pre o ev rec _ None K1 M Fe Gap W1 Ien Exec Logic.I)as Ipre.
pose proof(Ypi o pre u ev rec(eq_sym Data)Ipre)as Iu.
pose proof(path_mapped _ _ _ _ M Site)as Mu.
rewrite S1 in Bind,Site.
destruct(YfzY en u last o ev rec _ _ _ _ K2 Mu Fe Gap Site(fun s R=>Wr _ s R)Iu Bind)as[Il|(m&IfRun&Im&Rest)].
{ left;exact(Yg6 o last t ev rec Exit Il). }
pose proof(reached_child _ _ _ _ _ _ Site(seq_right_run _ _ _ _ IfRun))as SiteR.
pose proof(path_mapped _ _ _ _ M SiteR)as Mm.
destruct gc_cut2 as(C2&S2).
destruct(YDJ _ _ _ C2 YbF en m last _ ex SiteR Rest)as[Pre2|(u2&last2&Path2&Site2&Bind2)].
{ left;exact(Yg6 o last t ev rec Exit(YfzW m last o ev rec _ _ K3 Mm Fe Gap(W2 m SiteR)Im Pre2 eq_refl)). }
destruct(YjU _ _ _ _ _ Path2 _ _ Bind2)as(z2&Back2&Exit2);rewrite Rest in Back2;injection Back2 as<-.
destruct(YfJ _ _ _ _ _ Path2)as(pre2&Exec2&Data2).
pose proof(YfzW m pre2 o ev rec _ None K3 Mm Fe Gap(W2 m SiteR)Im Exec2 Logic.I)as Ipre2.
pose proof(Ypi o pre2 u2 ev rec(eq_sym Data2)Ipre2)as Iu2.
pose proof(path_mapped _ _ _ _ M Site2)as Mu2.
rewrite S2 in Bind2,Site2.
assert(Ex:Yl t=Yl last2)by(rewrite Exit;exact Exit2).
destruct(YfzY en u2 last2 o ev rec _ _ _ _ K4 Mu2 Fe Gap Site2(fun s R=>Wr _ s R)Iu2 Bind2)as[Il|(m2&IfRun2&Im2&Rest2)].
{ left;exact(Yg6 o last2 t ev rec Ex Il). }
right;exists m2,last2;split;[exact(reached_child _ _ _ _ _ _ Site2(seq_right_run _ _ _ _ IfRun2))|split;[exact Im2|split;[exact Rest2|exact Ex]]].
Qed.
 
Theorem Yfzc {F}(start e y o:state 64 F)ev rec r:panSem.code start=Yh ->reached QG.entry_call start(Yi guestFn_op_create)e ->mapped e ->YH ev ->w2n rec+104<=w2n ev ->
(forall site f args,(Ydx Yh4 f||bool_decide(f=strlit "get_account"))=true ->f<>strlit "extend_memory" ->YN site f args ->YcF(before_mark Yjk(Yi guestFn_op_create))e(rjbL o ev rec)site f args) ->
(forall site f args,YfZu f=true ->YN site f args ->YcF(before_mark Yjk(Yi guestFn_op_create))e(rjbL o ev rec)site f args) ->rjbL o ev rec e ->evaluate(before_mark Yjk(Yi guestFn_op_create),e)=(r,y) ->YaX r ->rjbL o ev rec y.
Proof.
intros Cs Root M Fe Gap Writers Fresh Ie Run Flow.
set(Q:=rjbL o ev rec).
assert(T:forall x z,Yy z=Yy x ->memaddrs z=memaddrs x ->be z=be x ->Q x ->Q z)by(intros x z E _ _;exact(rjbL_data o x z ev rec E)).
assert(Check:Yj9 YpH(effect_function YfZv 5)(before_mark Yjk(Yi guestFn_op_create))=true)by exact create_prefix_checked.
refine(YAp _ e Q T _(Yo1 _ _ Q T YfZv _ M 5)M YpH _ _ Check e r y(reached_root _ _)Ie Run Flow).
- intros site f args B Here x p ls rt r0 z At Ix Enter Body Fl.
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof Ix as((Sx&Ox) &Bf&Ba).
pose proof(proj1(proj1 Sx))as Ev.
unfold YfZv in B;rewrite !orb_true_iff in B;destruct B as[[B|Cr]|Cw].
3:exact(Fresh site f args Cw Here x p ls rt r0 z At Ix Enter Body Fl).
2:{ assert(Ar:arithmetic_reader 5 f=true)by(unfold YfZt in Cr;rewrite !orb_true_iff in Cr;destruct Cr as[[C|C]|C];apply bool_decide_spec in C;subst f;vm_compute;reflexivity).
exact(reader_invocation _ e Q f Ar T M site args Here x p ls rt r0 z At Ix Enter Body Fl). }
unfold cc_bnd,YwA in B;repeat rewrite orb_true_iff in B;destruct B as[[[[[[[[Rd|Chg]|Cost]|Pop]|Mask]|Wr]|Zr]|Lt]|Ga].
+assert(Ar:arithmetic_reader 5 f=true).
{ unfold YHQ in Rd;apply Ymj in Rd;exact(proj1(forallb_forall _ _)launch_readers f Rd). }
exact(reader_invocation _ e Q f Ar T M site args Here x p ls rt r0 z At Ix Enter Body Fl).
+apply bool_decide_spec in Chg;subst f.
pose proof(Ykf _ e o ev rec site(strlit "charge_gas")args M Fe Gap eq_refl Here x p ls rt r0 z At(proj1 Ix)Enter Body Fl)as Bz0.
destruct(YvA _ e ev rec M Fe site(strlit "charge_gas")args(or_intror(or_introl eq_refl))Here x p ls rt r0 z At(conj Sx(conj Bf Ba))Enter Body Fl)as(_&Bz&Az).
exact(conj Bz0(conj Bz Az)).
+apply bool_decide_spec in Cost;subst f.
pose proof Enter as(vs&_&Found&_).
destruct r0 as[[| | | |rv|tag ex|evt]|];try contradiction.
*assert(Fn:FLOOKUP Yh(strlit "extend_memory_cost2")=Some(
[(strlit "s1",Comb[One;One;One;One]);(strlit "n1",Comb[One;One;One;One]);(strlit "s2",Comb[One;One;One;One]);(strlit "n2",Comb[One;One;One;One])],
(Yi guestFn_extend_memory_cost2,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(Yaj _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Found)as Bq;subst p.
destruct(YQC(set_locals ls(dec_clock x))z ev(Yaa(memory x)ev 32)rv(proj1 Mx)Ev(Ybp _ _ _)Body)as(Mf&Gf).
destruct(evaluate_invariants _ _ _ _ Body)as(D&_&B0&_).
apply(T x z);[unfold Yy;rewrite Mf,Gf;reflexivity|exact D|exact B0|exact Ix].
*change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
exact(YjE(p,set_locals ls(dec_clock x))(proj1 Mx)(Yr4 x _ args p ls rt(proj1 Mx)Enter(proj1 cost2_tags))_ _ Body ex eq_refl).
+apply bool_decide_spec in Pop;subst f.
pose proof(Ykf _ e o ev rec site(strlit "stack_pop")args M Fe Gap eq_refl Here x p ls rt r0 z At(proj1 Ix)Enter Body Fl)as Bz0.
destruct(YvA _ e ev rec M Fe site(strlit "stack_pop")args(or_introl eq_refl)Here x p ls rt r0 z At(conj Sx(conj Bf Ba))Enter Body Fl)as(_&Bz&Az).
exact(conj Bz0(conj Bz Az)).
+apply bool_decide_spec in Mask;subst f.
pose proof Enter as(vs&_&Found&_).
assert(Lg:=Found);rewrite(proj1 Mx)in Lg.
destruct r0 as[[| | | |v|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Fl;subst tag;exfalso;exact(Ynd 4(strlit "to_address_masked")ltac:(vm_compute;reflexivity)vs p ls rt Lg(set_locals ls(dec_clock x))z ex(proj1 Mx)Body). }
assert(Fn:FLOOKUP Yh(strlit "to_address_masked")=Some([(strlit "v",Comb[One;One;One;One])],(Yi guestFn_to_address_masked,One)))by(vm_compute;reflexivity).
pose proof(Yaj _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Found)as ->.
pose proof Fe as(Pf&Rf&_);change scratchEnd with 2965299200 in Rf.
assert(Roof:w2n ev+280<=dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
destruct(YwL(set_locals ls(dec_clock x))z ev v(proj1 Mx)Ev ltac:(lia)Body)as(Gl&Mem).
apply(rjbL_write x z o ev rec Fe Gap Gl);[|exact Ix].
assert(Off:forall i,i<=280 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply Yq;change(dimword 64)with 18446744073709551616;lia).
intros a[A|[A|(j&J& ->)]];apply Mem;[left;lia|right;lia|left;rewrite Off by(cbn in J;intuition lia);cbn in J;intuition lia].
+destruct(classic(f=strlit "extend_memory"))as[->|Ne];[|exact(Writers site f args ltac:(rewrite Wr;reflexivity)Ne Here x p ls rt r0 z At Ix Enter Body Fl)].
destruct(YgQ Yjk _ _ _ _ _ _ _ _ Root At Here)as(site' &Root' &Here').
exact(YFA start x z o site' ev rec args p ls rt r0 Cs Root' Here' Mx Fe Gap Ix Enter Body Fl).
+apply bool_decide_spec in Zr;subst f.
assert(Az:arithmetic_reader 5(strlit "u256_is_zero")=true)by(vm_compute;reflexivity).
exact(reader_invocation _ e Q(strlit "u256_is_zero")Az T M site args Here x p ls rt r0 z At Ix Enter Body Fl).
+apply bool_decide_spec in Lt;subst f.
assert(Al:arithmetic_reader 5(strlit "u256_lt")=true)by(vm_compute;reflexivity).
exact(reader_invocation _ e Q(strlit "u256_lt")Al T M site args Here x p ls rt r0 z At Ix Enter Body Fl).
+apply bool_decide_spec in Ga;subst f.
assert(Wg:(Ydx Yh4(strlit "get_account") ||bool_decide(strlit "get_account"=strlit "get_account"))=true)by(rewrite Bool.orb_true_iff;right;apply bool_decide_spec;reflexivity).
exact(Writers site(strlit "get_account")args Wg ltac:(discriminate)Here x p ls rt r0 z At Ix Enter Body Fl).
- intros q Sp x r0 z At Ix Body Fl;destruct q;try discriminate Sp.
exact(Yfyz x z o ev rec _ _ r0 Sp Fe Gap Ix Body Fl).
Qed.
 
Theorem Yfzd {F}(start e t:state 64 F)ev rec ret:panSem.code start=Yh ->reached QG.entry_call start(Yi guestFn_op_create)e ->mapped e ->YH ev ->w2n rec+104<=w2n ev ->
(forall site f args,(Ydx Yh4 f||bool_decide(f=strlit "get_account"))=true ->f<>strlit "extend_memory" ->YN site f args ->YcF(before_mark Yjk(Yi guestFn_op_create))e(rjbL e ev rec)site f args) ->
(forall site f args,YfZu f=true ->YN site f args ->YcF(before_mark Yjk(Yi guestFn_op_create))e(rjbL e ev rec)site f args) ->
(forall en,reached(Yi guestFn_op_create)e YbF en ->YfzZ e ev rec en) ->Yaz e ev rec ->Yad e ev ->Y8 e ->evaluate(Yi guestFn_op_create,e)=(Some(panSem.Return ret),t) ->qbb e ev rec t \/
(exists u2 last2,reached(Yi guestFn_op_create)e YcT u2/\qbb e ev rec u2/\
evaluate(YcT,u2)=(Some(panSem.Return(ValWord(n2w 1))),last2) /\Yl t=Yl last2).
Proof.
intros Cs Root M Fe Gap Writers Fresh WG Sx Bf Ba Run.
assert(Ie:rjbL e ev rec e)by(split;[exact(conj Sx(fun a _=>eq_refl))|exact(conj Bf Ba)]).
destruct(YgK _ _ _ _ YfZr _ _ _ _ _(reached_root _ e)Run)as(u&last&Path&Site&_&Bind).
destruct(YjU _ _ _ _ _ Path _ _ Bind)as(z&Back&Exit);rewrite Run in Back;injection Back as<-.
destruct(YfJ _ _ _ _ _ Path)as(pre&Exec&Data).
pose proof(Yfzc start e pre e ev rec None Cs Root M Fe Gap Writers Fresh Ie Exec Logic.I)as Ipre.
pose proof(rjbL_data e pre u ev rec(eq_sym Data)Ipre)as Iu.
pose proof(path_mapped _ _ _ _ M Site)as Mu.
destruct(dcall_ret _ _ _ _ _ _ _ _ Bind)as(b&ls&rt&z0&v&w' &En&Body&Sh1&Sh2&TailRun&SFw).
pose proof(Yfa0 u b ls rt(proj1 Mu)En)as ->.
set(en:=set_locals ls(dec_clock u))in*.
pose proof(reached_child _ _ _ _ _ _ Site(bound_run _ _ _ _ _ u _ _ _ En))as SiteG.
pose proof(path_mapped _ _ _ _ M SiteG)as Men.
assert(Ien:qbb e ev rec en)by exact(Ypi e u en ev rec eq_refl(conj(proj1 Iu)(proj1(proj2 Iu)))).
assert(SFt:Yl t=Yl w')by(rewrite Exit;exact SFw).
destruct(Yfza en z0 e ev rec v Men Fe Gap(WG en SiteG)Ien Body)as[Iz|(u2&last2&At2&Iu2&Rest&SF2)].
- left.
set(post:=set_var(strlit "started")v(set_locals(locals u)z0))in*.
assert(Ip:qbb e ev rec post)by exact(Yg6 e z0 post ev rec(frame_set_var z0 _ v _)Iz).
assert(Mp:mapped post)by exact(path_mapped _ _ _ _ M(reached_child _ _ _ _ _ _ Site(continuation_run _ _ _ _ _ u _ _ _ _ _ En Body Sh1 Sh2))).
destruct Ip as(Bp&Pp).
pose proof(YMK post w' e ev rec QEr.after_started 1 _ started_tail_checked Mp Fe Gap Bp TailRun Logic.I)as Bw.
pose proof(Ysz QEr.after_started post w' ev rec 1 _ started_tail_checked Mp Fe(conj(proj1(proj1 Bp))Pp)TailRun Logic.I)as Pw.
exact(Yg6 e w' t ev rec SFt(conj Bw(proj2 Pw))).
- right.
pose proof(YfzP u2 last2 v Rest)as ->.
assert(Hs:Ya(set_var(strlit "started")(ValWord(n2w 1))(set_locals(locals u)z0))(strlit "started")(n2w 1))by(unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
pose proof(QEr.started_skip _ _ ret Hs TailRun)as Lw.
exists u2,last2;split;[exact(Yn _ _ _ _ _ _ SiteG At2)|split;[exact Iu2|split;[exact Rest|rewrite SFt,Lw;exact SF2]]].
Qed.
 
Theorem Yfze {F}(start e t:state 64 F)ev rec ex:panSem.code start=Yh ->reached QG.entry_call start(Yi guestFn_op_create)e ->mapped e ->YH ev ->w2n rec+104<=w2n ev ->
(forall site f args,(Ydx Yh4 f||bool_decide(f=strlit "get_account"))=true ->f<>strlit "extend_memory" ->YN site f args ->YcF(before_mark Yjk(Yi guestFn_op_create))e(rjbL e ev rec)site f args) ->
(forall site f args,YfZu f=true ->YN site f args ->YcF(before_mark Yjk(Yi guestFn_op_create))e(rjbL e ev rec)site f args) ->
(forall en,reached(Yi guestFn_op_create)e YbF en ->YfzZ e ev rec en) ->Yaz e ev rec ->Yad e ev ->Y8 e ->
(forall u2 last2 exn,reached(Yi guestFn_op_create)e YcT u2 ->qbb e ev rec u2 ->evaluate(YcT,u2)=(Some(Exception(strlit "EvmErr")exn),last2) ->qbb e ev rec last2) ->evaluate(Yi guestFn_op_create,e)=(Some(Exception(strlit "EvmErr")ex),t) ->qbb e ev rec t.
Proof.
intros Cs Root M Fe Gap Writers Fresh WG Sx Bf Ba CX Run.
assert(Ie:rjbL e ev rec e)by(split;[exact(conj Sx(fun a _=>eq_refl))|exact(conj Bf Ba)]).
destruct(YDJ _ _ _ YfZr _ _ _ _ _ _(reached_root _ e)Run)as[Early|(u&last&Path&Site&Bind)].
{ destruct(Yfzc start e t e ev rec _ Cs Root M Fe Gap Writers Fresh Ie Early eq_refl)as(Bt&Pt&_);exact(conj Bt Pt). }
destruct(YjU _ _ _ _ _ Path _ _ Bind)as(z&Back&Exit);rewrite Run in Back;injection Back as<-.
destruct(YfJ _ _ _ _ _ Path)as(pre&Exec&Data).
pose proof(Yfzc start e pre e ev rec None Cs Root M Fe Gap Writers Fresh Ie Exec Logic.I)as Ipre.
pose proof(rjbL_data e pre u ev rec(eq_sym Data)Ipre)as Iu.
pose proof(path_mapped _ _ _ _ M Site)as Mu.
destruct(YfZz _ _ _ _ _ _ _ _ _ Bind)as(b&ls&rt&z0&En&Cases).
pose proof(Yfa0 u b ls rt(proj1 Mu)En)as ->.
set(en:=set_locals ls(dec_clock u))in*.
pose proof(reached_child _ _ _ _ _ _ Site(bound_run _ _ _ _ _ u _ _ _ En))as SiteG.
pose proof(path_mapped _ _ _ _ M SiteG)as Men.
assert(Ien:qbb e ev rec en)by exact(Ypi e u en ev rec eq_refl(conj(proj1 Iu)(proj1(proj2 Iu)))).
destruct Cases as[(Body&SFw)|(v&w' &Body&Sh1&Sh2&TailRun&SFw)].
- assert(SFt:Yl t=Yl z0)by(rewrite Exit;exact SFw).
destruct(Yfzb en z0 e ev rec ex Men Fe Gap(WG en SiteG)Ien Body)as[Iz|(u2&last2&At2&Iu2&Rest&SF2)].
+exact(Yg6 e z0 t ev rec SFt Iz).
+assert(SF3:Yl t=Yl last2)by(rewrite SFt;exact SF2).
exact(Yg6 e last2 t ev rec SF3(CX u2 last2 ex(Yn _ _ _ _ _ _ SiteG At2)Iu2 Rest)).
- assert(SFt:Yl t=Yl w')by(rewrite Exit;exact SFw).
destruct(Yfza en z0 e ev rec v Men Fe Gap(WG en SiteG)Ien Body)as[Iz|(u2&last2&At2&Iu2&Rest&SF2)].
+set(post:=set_var(strlit "started")v(set_locals(locals u)z0))in*.
assert(Ip:qbb e ev rec post)by exact(Yg6 e z0 post ev rec(frame_set_var z0 _ v _)Iz).
assert(Mp:mapped post)by exact(path_mapped _ _ _ _ M(reached_child _ _ _ _ _ _ Site(continuation_run _ _ _ _ _ u _ _ _ _ _ En Body Sh1 Sh2))).
destruct Ip as(Bp&Pp).
pose proof(YMK post w' e ev rec QEr.after_started 1 _ started_tail_checked Mp Fe Gap Bp TailRun eq_refl)as Bw.
pose proof(Ysz QEr.after_started post w' ev rec 1 _ started_tail_checked Mp Fe(conj(proj1(proj1 Bp))Pp)TailRun eq_refl)as Pw.
exact(Yg6 e w' t ev rec SFt(conj Bw(proj2 Pw))).
+pose proof(YfzP u2 last2 v Rest)as ->.
assert(Hs:Ya(set_var(strlit "started")(ValWord(n2w 1))(set_locals(locals u)z0))(strlit "started")(n2w 1))by(unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(Y2q _ _ _ Hs TailRun)as(v' &Bad);discriminate Bad.
Qed.
End QrR.
Module QbNM.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QdU QaC QT QN QU Qak Qdr Qap Qac QaY Qaw Qfi QgQ QaO Qou Qec QY QaG QcJ.
Import asm.
Import QQc Quc QaL QjU QQA Qg5 Qeo Qbc QSd QIp QQ QbR Qa1 Qat QaE QfN Qr5 QJ QQ6.
Import alignment.
Import QcZ Q5s Q5Z Qjl Qbc Qae QaCn Qad QeP QlC Q6N QgA Qbb QaG QaL Qak QU Qay Qap QdI Qi6 QaH Qaq QY QzS Qa5 QZ Qos QaY QaC QN QT QCG QmI QQ Qb9Y QgZ Qeo.
Import Parameters SourceSemantics.
Import QnU Qmk QaDr Qnl Qa0 QaN0 QaDs QOa QaCO QaAj QRY Q5Q Q6e QayO Qvk QxB Qb9T Qx4 Qbc QLU QdO QQ Qef QaCG QaC3 QMB QJk QwP QOB Qac Qb9Z QRf Qou QuW Qb9X Q2j QXf QlD QaS Q6M QcQ QzS Q6N Qy5 QkH QPf Qab QJ2 QyQ QLs.
Import SourceAllocation.
Import QAT Qb9w QXR Qb9z Q7A Q2j QbAA Qkk QfQ QoS QbO Qaq Qip QzS QOd QbV Qa8 Qs5 QEM QDA QG1 QiJ QHF QdH Qb0 Qce QdZ Qqn.
Import QT QN QU QbU Qa2 Qbt Qbk QdL Qi7 QaP Qap QZ QY QaF Qjx Qeh QaK QaJ FrameIterationWork QJ Qac.
Import Parameters.
Import QkP Qc0 QbX Qf5 Qak QY Qhy Qe0 Qam Qao Qbg Qa6 QhI Qe3 Qaf Qe5 QbD QaJ Qlv QaE Qat QkX QiX Qnz QdE QQR QSA QdV QVr QVA QVI QBe Qi1 Qjo QpS Qa8 Qd5.
Import QoF Qdv Qki Qei Qx9 QW2 QcZ Qk5 QV5 QIT QpL QPz QJw QaG QaL Qbl QcY Qo1 Qka QmH Qae9 QSC QAF QSJ QOd QiJ QbO Qs5 Qaq Qkz QBq Qad6 QGE QaS Qae QDA QG1 QdH QdZ Qgk QkM Qqe QaU QeU QjV QaF Qgx Qd2 Q5S Qkk.
Import Qbo.
Import QI0 QI2 QIA QKT QqK QdA Qbb QKl Qa5 QlM Qxb Qqn Qrk Qby.
Import QaZ Qgd QYr Q0M Q1b Qag Qce Qaqf QHE Qaqg QGX Qzq QcW QbZ Qvd QWw QeN QaR Qbd QaW QaA Qa9 QaI Qd6 Qbh QR8 QkJ QEM.
Import QbCw ProtectedGlobal Q54 QbCv Q1L Qyw Q5K QbD8.
Import Qik Qd3 Qau QSf Qes QwS QPS QoS QfQ.
Import QbD7 QbCy Qa2 QbU QEL QCF Qo3 Qad QbI Qaw Qjn Qeq Qbe Qbu QQ QbD6 QbCx QbAN QyR Qay Qhv Qnq SiteTracker Qbn Qah QJb Qj2 Qgq Qh5 Qqy Qfa Qye Qi2 QC2 QlJ.
Import Qh7 QZ QbK QeF Qab Qaa QEh Qnj QVc Qt2 Qb0.
Import SourceSemantics.
Import QbDA Qil Qac Qvd QbDF QbDJ QbDL Q0E.
Import QbDK QGi Qa61 Qa2 Qe0 QbDI Qrq Q1L QJb.
Import QaB.
Import Qyw QbK QyR QjI Qk7 Qot QhN Qkh Qbe Qye Qi2 QbU QeF Qbu QhK Qo3 Qh7 SiteTracker.
Import Q8y QEr Qpa QbDM QbDC.
Import QT QN QpL Qgk Qak QaZ QU QY QhO QcY Qap Qxd QBX Qmt QiO QaL Qa0 QaO Qom QqV Ql8 QaY Qay QeY Qyj Qks Qrl QaN Qbp Qcf Qah QcD QB6 Qk5 Qa4 Qbf Qaw QeD QcH Qe8 QkU Qam Qth QuB QC3 QDj Qab Qby Qcx QgQ QZ Qgp QiW QbD QnT QJ QCz Qqi.
Import MessageFields QnW Qk9 Qdv QOq Qk1 QaF.
Import QbDN QdV QR9 Qjz QwG Qfb QbDO QjF Qbg Qpi QDl Qd3 QkJ QbAD Q5S QG1 QdZ QdH QBF QGX Qnz Qzq Qrg Qw4 Qxb QbG QaG Qcc QnZ Qce QBs QbY Qbl Qqn QHE QbZ Qa5 QNk QBe Qrk Qt2 Qkf Qd5 QJg QLg QkD QcM Qaf Qav Qa1 Qcg Qba QHF QOX QNR QxX QtV Qkx QqJ QI8 Qtm QPS QbAE Qaqo QCx Qe5 Qf5 Qgx Qd2 QaJ Qat Qbb QOd QaS Qae Qb0.
Import QV7 FrameIterationWork QcW Qj2 Qfa QAw QcZ.
Import QjN QoS QfQ QwS QiJ Qkk Qaq QSf QbO Qes QbDP QFm QkF Qgq Qau QbV Qa8 Qh5 Qqy Qbx Qcw Qai QG Qaa Qaj QQ QaE Qzt QeN QqQ.
Import SourceSemantics Parameters.
Import QtM QEK QDQ QCL QbY Qbh QwR QCT QDI QdE QhF QDE Qas Qa3 Qfh Qcp QbDQ QaiM QBt QdV Qfq Qb43 Qdv QbDC QbDS QiZ QbDT Qxv QjW Q5J QjA QbDV Qj8 Qab QqQ QBP Qks Qk5.
Import QbET QbES QzX QdL Qat QaE Qcg Q3g QcW QoT Qb5 QIe QVl QYX QJE QzT Qh5 Qj2 Qgv QxD QSD Qgq QO6 QJ9 Qm9 QbDa Q3W Qwk QaR Qm3 QHL Q45 QTY QbDb QSg Qaz Qnu QTR QCq Qcw QnC QEN QC5 Qi2 QiC Qnj QTy Qpt QbEO Qps QVj.
Import QbD8 Q5K Q54 QbCv SiteTracker.
Import QNj Qpa QPc QadU QiJ Qs5 QDA QEM QG1 Qae QbBQ QoS QoD QsL QV7.
Import QFm Qct Qh4 QAF QOq Qmv QXM Qgx QNz QmL QlN Qmz Qkp Qax QkV QNw Qb4 Qdu QdG QbAy QbAx.
Import QlO Qqy QMZ Qby QuG Qno Qc7 Qqn QAw Qo1 QiW Qgp Qkl QpS Qce QaP Qa5 QBs Qka Qcx.
Import Qeg QAn Qil QyC Qdr QkY QaY QZ.
Import QQ1 QwH.
Import Qrl Ql8 QaZ MessageFields.
Import QbS QaM Qzh QdZ Qrk QfQ QkF QbDX QSf Qb0 QaF.
Import QOd QzS QXR QyQ QAT QXf QRY QdO QaH QaS Qad QbO QbEP QbDP QbDW QXS QeN QbEQ QoB QMi Qj4 Qk1 Qk7 Qbu Qes QbK Qau.
Import Qzt QyR QjI QaN Qom Qay Qfb Qeq QaKv Q2Q Qa7Z.
Import QR9 Qkx QqJ QwG Qa9a Qbe QDf Ql3 Qcf QjF Qx7 Qbp QbER Q8y QRl QcJ QaB Qbf Qbg.
Import QN QT QJ Qaf QU Qvt QaO QbL Qpj QdA QLf Qcs QLb QG QpR Qxw QLS Qmn Qao Qpw Qkr QbB QLJ QY QdU QxW Qam Qx5 Qgw QbG QQ QET QN8 QbD Qcv Qpz QcZ QDm Qja QSk Qjr QdM Qbj Qaa Qba QqB QdY QbZ QN9 Qpy Qje Qhr Qac QaC.
Import QaU Qag Qbt Qrx QbX Qkf.
Import Qa9Q QnJ FrameIterationWork Qbk QaJ.
Import Qa9R QCS.
Import Qbn QDU Qa9T Qa9U Qa9V QXX Qf1 Qa9W Qa8 QiD Qf9 QbU QpU QcY Qjo Qd5 Qbl Qap QaG Qak QLT QhO Q6E Qy7 Qv3 QmG QCO QJv Qrq QUT Qcc Qui.
Import Qa2 QQo ProtectedGlobal Q2w QCp Qa60 Q6l QCo Qah QbV QBW.
Import QEe Q4s QbEV QUH QJc QbEW QWN QbEX QYH QbEY QbEZ Qkd Qyw Qfa QwS Qqv.
Local Opaque Yh guestAst evaluate dispatcher.
Import QFy Qj2 Qd3 QbK Qh5 Qqy.
Open Scope N_scope.
 
Lemma YCh {F}(origin s t:state 64 F)ev rec:YH ev ->w2n rec+104<=w2n ev ->
(forall k,List.In k frame_keys ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->(forall addr,w2n rec<=w2n addr ->memory t addr=memory s addr) ->YdA origin s ev rec ->Yad s ev ->YdA origin t ev rec/\Yad t ev.
Proof.
intros Fr Gap Gk Mem(Sx&Ob)Buf.
pose proof(proj1(proj2 Fr))as Roof;change(w2n ev+280<=2965299200)in Roof.
split;[split|].
- exact(YJy s t ev rec Fr Gap Gk Mem Sx).
- intros a A;rewrite Mem;[exact(Ob a A)|].
destruct A as([(off&L& ->)|Hi] &_);[rewrite Yq by(pose proof(w2n_lt ev);change(dimword 64)with 18446744073709551616;lia);lia|lia].
- apply(YiV s t ev);[apply Gk;cbn;tauto| |exact Buf].
intros i I;unfold YmO in I;unfold Yj;apply Mem;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
End QbNM.
