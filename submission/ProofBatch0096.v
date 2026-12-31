From Candidate Require Import ProofBatch0046 ProofBatch0054 ProofBatch0055 ProofBatch0035 ProofBatch0021 ProofBatch0095 ProofBatch0000 ProofBatch0083 ProofBatch0010 ProofBatch0086 ProofBatch0011 ProofBatch0053 ProofBatch0062 ProofBatch0036 ProofBatch0003 ProofBatch0080 ProofBatch0024 ProofBatch0012 ProofBatch0002 ProofBatch0056 ProofBatch0057 ProofBatch0047 ProofBatch0040 ProofBatch0013 ProofBatch0044 ProofBatch0073 ProofBatch0090 ProofBatch0006 ProofBatch0089 ProofBatch0074 ProofBatch0023 ProofBatch0045 ProofBatch0025 ProofBatch0007 ProofBatch0058 ProofBatch0077 ProofBatch0067 ProofBatch0026 ProofBatch0014 ProofBatch0004 ProofBatch0085 ProofBatch0094 ProofBatch0060 ProofBatch0022 ProofBatch0078 ProofBatch0063 ProofBatch0059 ProofBatch0082 ProofBatch0038 ProofBatch0064 ProofBatch0081 ProofBatch0041 ProofBatch0001 ProofBatch0034 ProofBatch0039 ProofBatch0066 ProofBatch0076 ProofBatch0084 ProofBatch0043 ProofBatch0093 ProofBatch0072 ProofBatch0018 ProofBatch0092 ProofBatch0091 ProofBatch0037 ProofBatch0028 ProofBatch0070 ProofBatch0065 ProofBatch0075 ProofBatch0051 ProofBatch0061 ProofBatch0088 ProofBatch0087 ProofBatch0052 ProofBatch0069 ProofBatch0049 ProofBatch0005 ProofBatch0068.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.pancake.semantics Require panSem panProps pan_commonProps.
From InitE.Guest Require Ast HostMemory.
From InitE.InitE Require Parameters SourceSemantics SourceAllocation.
From Galette.cakeml.pancake Require panLang.
From Galette.HOL.src.list.src.list Require extra.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.cakeml.compiler.encoders.asm Require asm.
From Galette.HOL.src.list.src Require list.
Module QDG.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import panLang.
Import QeF QaC QhV Qbc QaD Qlz QT Q8d QU Qbe QbHz Qec Qbj QQu QaE QtD QQ QcU Qax QxJ QYK Qac QbL Qaj Q9V Q6t QaK QaQ QN Qay QaT Qae Qak Qa0 Qad.
Open Scope N_scope.
Import extra.
Local Opaque evaluate Yi guestAst.
Lemma YTa {F}(s t:state 64 F)bs tx msg fence first owns:Y7 s bs tx msg fence first owns ->Yx t=Yx s ->memaddrs t=memaddrs s ->be t=be s ->Y7 t bs tx msg fence first owns.
Proof.
intros R Data D B.
pose proof R as(hp&_&_&_&P&A&Max&_).
pose proof(f_equal snd Data:globals t=globals s)as G.
refine(Yt7 s t bs tx msg fence first owns hp hp R _).
constructor;[exact P|unfold Yn;rewrite G;exact P|exact A|exact(conj(N.le_refl _)Max)|now rewrite G|now rewrite G|exact D|exact B|].
intros a End;exact(f_equal(fun m=>m a)(f_equal fst Data)).
Qed.
Theorem YgPi {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first ret:let buf:=YD bs in Yam s bs pl rows n bo arr tx log builder msg fence first ->Ygb s tx buf ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n log ->w2n log+YP<=w2n tx ->mapped s ->FLOOKUP(globals s)(strlit "sk_buf")=Some(ValWord buf) ->evaluate(Yh guestFn_get_code,s)=(Some(panSem.Return ret),t) ->Yfm s t bs tx msg fence first.
Proof.
intros buf Prefix Cache Lo Hi After M Buf Run owns Rt.
assert(Floor:w2n buf+64<=w2n tx)by lia.
assert(BeforeLog:w2n bs+80<=w2n log)by lia.
set(O:=fun b len=>owns b len \/YS bs pl rows n bo arr tx log builder fence first b len).
assert(RO:Y7 s bs tx msg fence first O)by exact(Yrm s bs tx msg fence first owns _ Rt Prefix).
exists O;split;[|intros q len I;now left].
assert(BsR:O bs 80)by(right;left;left;left;split;reflexivity).
assert(TxR:O tx 72)by(right;left;right;split;reflexivity).
assert(MsgR:O fence(w2n first-w2n fence))by(right;right;split;reflexivity).
assert(BufR:O buf 64)by(right;left;apply active_key_region).
pose proof RO as(hp&_&_&_&Ptr&Al&Lim&BsFit&TxFit&Fence&Msg&First&_).
destruct(YPW _(Yb3 8)_ _ _(proj1 get_code_read_prefix)s t ret(proj1 M)Run)as[Data|(en&last&At&Body&Before&Final)].
- pose proof(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
exact(YTa s t _ _ _ _ _ _ RO Data D B).
- pose proof(path_mapped _ _ _ _ M At)as Me.
assert(Ge:globals en=globals s)by exact(f_equal snd Before).
assert(De:memaddrs en=memaddrs s)by(rewrite(proj2 Me);exact(eq_sym(proj2 M))).
assert(Be:be en=be s)by exact(reached_byte_order _ _ _ _ At).
pose proof(YTa s en _ _ _ _ _ _ RO Before De Be)as Pre.
assert(Ce:Ygb en tx buf)by(apply(Yxa s en _ _ Cache Ge);[exact De|exact Be|exact(f_equal fst Before)]).
rewrite(proj1 code_insert_suffix)in Body.
destruct(Ybc _ _ _ _ _ _ _ _ Body)as(vs&b&ls&rt&val&z&last' &A&L&Make&Tail&Close).
destruct(YfD val(YpG _ _ _ _ _ _ _ _ _ _ _ _ _ Body A L Make))as[key ->].
assert(Fn:FLOOKUP Yi(strlit "sk_make")=Some([(strlit "addr",One);(strlit "key",One)],(Yh guestFn_sk_make,One)))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Me)Fn L)as ->.
lazymatch type of Make with evaluate(_,?st)=_=>set(entry:=st)in*end.
assert(Sk:FLOOKUP(globals entry)(strlit "sk_buf")=Some(ValWord buf))by(change(FLOOKUP(globals en)(strlit "sk_buf")=Some(ValWord buf));rewrite Ge;exact Buf).
pose proof(YRb entry z buf(ValWord key)(proj1 Me)Sk ltac:(pose proof(w2n_lt Yy);lia)Make)as Id;assert(EqualKey:key=buf)by(now injection Id).
destruct(YjT entry z buf(ValWord key)(proj1 Me)Sk ltac:(pose proof(w2n_lt Yy);lia)Make)as(Gz&Around).
pose proof(Yfee entry z bs tx msg fence first O(YhO en entry _ _ _ _ _ _ eq_refl Pre)BufR Lo Floor Gz(proj1(evaluate_invariants _ _ _ _ Make))(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Make))))Around)as Ck.
assert(Centry:Ygb entry tx buf)by(exact(Yxa en entry _ _ Ce eq_refl eq_refl eq_refl eq_refl)).
pose proof(YdZx entry z tx buf Centry Floor ltac:(pose proof(w2n_lt hp);lia)Gz(proj1(evaluate_invariants _ _ _ _ Make))(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Make))))Around)as Cz.
lazymatch type of Tail with evaluate(_,?bound)=_=>set(u:=bound)in*end.
destruct(YaE(Yec 40 "k")_ _ _ _ eq_refl Tail)as(mid&Write&Last).
assert(Mu:mapped u)by exact(YI _ _ _ _ Make Me).
assert(Key:Ya u(strlit "k")buf)by(rewrite<-EqualKey;unfold u;apply YaT).
pose proof(YI _ _ _ _ Write Mu)as Mm;pose proof(YI _ _ _ _ Run M)as Mt.
pose proof(YdD _(Yb3 8)YI0(proj2 code_insert_suffix)_ _ _(proj1 Mm)Last)as LastData.
assert(All:Yx t=Yx mid)by(rewrite Final,Close;exact LastData).
assert(Cu:Ygb u tx buf)by(exact(Yxa z u _ _ Cz eq_refl eq_refl eq_refl eq_refl)).
destruct Cu as(h&item&P&Slot&Row&Size&Older).
assert(Member:List.In(Build_record_table 40 52 56 8)tx_rows)by(unfold tx_rows;cbn[List.In];tauto).
pose proof(proj1(Yf3l u mid bs pl rows n bo arr tx log builder msg fence first O(Build_record_table 40 52 56 8) "k" buf item h(YhO z u _ _ _ _ _ _ eq_refl Ck)BsR TxR MsgR Member Slot P Row ltac:(left;left;rewrite Size;lia)Mu Key Write))as Imid.
assert(D:memaddrs t=memaddrs mid)by(rewrite(proj2 Mt);exact(eq_sym(proj2 Mm))).
assert(B:be t=be mid).
{ rewrite(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Run)))),(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Write)))).
change(be s=be z);rewrite(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Make))));exact(eq_sym(reached_byte_order _ _ _ _ At)). }
exact(YTa mid t _ _ _ _ _ _ Imid All D B).
Qed.
End QDG.
Module QFl.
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
Import QDG Qv8 QxJ Qab Qaj QaQ Qat Qbs.
Open Scope N_scope.
  Definition YsS {F}(x y:state 64 F)bs tx msg fence first:=forall owns,Y7 x bs tx msg fence first owns ->Y7 y bs tx msg fence first owns/\ forall b len,owns b len ->w2n msg+176<=w2n b ->forall p,YC b len p ->memory y p=memory x p.
Lemma YgPj {F}(x y:state 64 F)bs tx msg fence first:Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->YsS x y bs tx msg fence first.
Proof.
intros D A B owns R;split;[exact(YTa x y bs tx msg fence first owns R D A B)|].
now rewrite(f_equal fst D:memory y=memory x).
Qed.
Lemma YwG {F}(x y:state 64 F)bs tx msg fence first:Yj y=Yj x ->YsS x y bs tx msg fence first.
Proof.
intro E;exact(YgPj x y bs tx msg fence first(f_equal(@Yx _)E) (f_equal(@memaddrs 64 _)E)(f_equal(@be 64 _)E)).
Qed.
Lemma Yq2 {F}(s x y:state 64 F)bs tx msg fence first:YsS s x bs tx msg fence first ->YsS x y bs tx msg fence first ->YsS s y bs tx msg fence first.
Proof.
intros A B owns R;destruct(A owns R)as(Rx&X);destruct(B owns Rx)as(Ry&Y).
split;[exact Ry|intros b len I L p W;exact(eq_trans(Y b len I L p W)(X b len I L p W))].
Qed.
Lemma Yxh {F}(s t:state 64 F)bs tx msg fence first hp stop:table_heap_frame s t hp stop ->YsS s t bs tx msg fence first.
Proof.
intros Frame owns R;split;[exact(Yt7 s t bs tx msg fence first owns hp stop R Frame)|].
intros b len I L p W.
destruct Frame as[Ptr _ _ _ _ _ _ _ Keep].
destruct R as(h&_&_&_&H&_&_&_&_&_&_&_&_&_&_&_&_&_&_&Bound).
pose proof(Ydf s hp h Ptr H)as Eq;subst h.
destruct(Bound b len I)as(_&_&End);unfold YC in W;apply Keep;lia.
Qed.
End QFl.
Module QbYC.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QaC QhV Qbc QbY9 QbYB Qro QZ QT QbMK QbMN Qb0a QU Qav Qec Qaj8 QQ Qa9 Qd2 QfO Qac QdK QEf Qaf Qaq QacV QJ QbML Qeh Qaj Qcy QaK QVo QN Qat Qau Qay Qby QaT Qx7 Qae Qa8 QdJ Qak Qkh Qa0 QE7 QcN QFl Qb3 Qkf QbHz QYK Qg7.
Open Scope N_scope.
Local Abbreviation clear_storage:= (Yh guestFn_destroy_storage).
Local Abbreviation table_set:= (Yh guestFn_htab_set).
Local Abbreviation Yve:= (Yh guestFn_sk_make).
Local Definition mark_call f:=bool_decide(f=strlit "htab_set").
Local Definition key_call f:=bool_decide(f=strlit "sk_make").
Definition storage_clear_summarized_call f:=mark_call f||key_call f||bool_decide(f=strlit "jdel").
Local Definition clear_site(p:prog 64):bool:=match p with Call _ f _|DecCall _ _ f _ _=>storage_clear_summarized_call f|_=>false end.
Local Definition clear_names:=Eval vm_compute in call_closure 5000[](Qd2.callees clear_storage).
Local Definition in_clear f:=existsb(fun k=>bool_decide(k=f))clear_names.
Local Definition prefix_callee f:=arithmetic_reader 10 f||mark_call f||key_call f.
Local Definition prefix_leaf p:=arithmetic_read_only(arithmetic_reader 10)p.
Local Example storage_clear_prefix_checked:forallb(YaF clear_site in_clear)(functions guestAst)=true/\ reached_prefix_check clear_site in_clear prefix_leaf prefix_callee clear_storage=true.
Proof. vm_compute;split;reflexivity. Qed.
Local Example clear_prefix_decls:FLOOKUP Yi(strlit "htab_set")=Some( [(strlit "t",One);(strlit "key",One);(strlit "value",One)],(table_set,One)) /\ FLOOKUP Yi(strlit "sk_make")=Some([(strlit "addr",One);(strlit "key",One)],(Yve,One)) /\ YeY(strlit "htab_set")=true/\YeY(strlit "sk_make")=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Opaque evaluate Yi arithmetic_reader arithmetic_read_only.
Local Definition storage_mark_row:=Build_record_table 24 52 56 32.
Lemma marked_links {F}(s:state 64 F)tx: (forall spec,List.In spec tx_rows ->Ygy s tx spec) ->Ygm s tx.
Proof. intro L;split;apply L;cbn[tx_rows List.In];tauto. Qed.
Theorem YgPk {F}(en caller:state 64 F)site f args bs pl rows n bo arr tx log builder msg fence first:let R:=fun st=>Yam st bs pl rows n bo arr tx log builder msg fence first in mapped en ->R en ->Yb2 en bs tx ->Yb7 en tx ->Yal bs tx ->FLOOKUP(globals en)sk_key=Some(ValWord(YD bs)) -> (forall spec,List.In spec tx_rows ->Ygy en tx spec) ->reached clear_storage en site caller ->YN site f args ->storage_clear_summarized_call f=true ->covered_step en caller tx msg/\YsS en caller bs tx msg fence first.
Proof.
intros R Map Ready Reads Floor Order Key Linked At Call Marker.
set(P:=fun s=>covered_step en s tx msg/\YsS en s bs tx msg fence first).
assert(Same:forall s t,Yx t=Yx s ->memaddrs t=memaddrs s ->be t=be s ->P s ->P t).
{ intros s t Data Dom Byte(Cov&Rel);split.
- exact(YHg en s t tx msg Cov(YOi s t tx msg Data Dom Byte)).
- exact(Yq2 en s t bs tx msg fence first Rel(YgPj s t _ _ _ _ _ Data Dom Byte)). }
assert(Seed:P en)by exact(conj(YOi en en tx msg eq_refl eq_refl eq_refl)(YwG en en _ _ _ _ _ eq_refl)).
assert(MemberMark:List.In storage_mark_row tx_rows)by(right;right;left;reflexivity).
assert(Fit:w2n(YD bs)+52<=dimword 64).
{ pose proof(proj2 Order);pose proof(w2n_lt tx);lia. }
set(Q:=fun s=>R s/\Yb2 s bs tx/\Yb7 s tx/\ (forall spec,List.In spec tx_rows ->Ygy s tx spec) /\ (forall off,off+8<=72 ->Yl s tx off=Yl en tx off) /\ (forall a,scratchStart<=w2n a ->memory s a=memory en a) /\ (forall a,YC msg 176 a ->memory s a=memory en a)).
assert(Transfer:forall s t,Yx t=Yx s ->memaddrs t=memaddrs s ->be t=be s ->Q s ->Q t).
{ intros s t Data Dom Byte(Tables&Indexes&Ordered&Links&Cells&Scratch&Message);split.
- exact(Yzj s t bs pl rows n bo arr tx log builder msg fence first Data Dom Byte Tables).
- split.
+exact(YFF s t bs tx Indexes(f_equal snd Data)Dom Byte(f_equal fst Data)).
+assert(Keep:forall off,Yl t tx off=Yl s tx off)by(intro off;exact(f_equal(fun m=>m(tx+n2w off)%w)(f_equal fst Data))).
split;[apply(Yih s t tx Ordered);intros spec _;apply Keep|].
split.
*intros spec Member;exact(YCw s t tx spec Data Dom Byte(Links spec Member)).
*split.
{ intros off FitOff;rewrite Keep;exact(Cells off FitOff). }
split.
{ intros a High;rewrite(f_equal fst Data:memory t=memory s);exact(Scratch a High). }
intros a Cell;rewrite(f_equal fst Data:memory t=memory s);exact(Message a Cell). }
assert(Mark:clear_site site=true).
{ destruct site;cbn[YN]in Call;try contradiction;destruct Call as[-> ->];exact Marker. }
destruct storage_clear_prefix_checked as(Closed&Prefix).
refine(Ydas clear_storage en P Same Map clear_site in_clear prefix_leaf prefix_callee clear_storage en site caller _ _ Closed Prefix(reached_root _ _)Seed At Mark).
- intros p Good s r t Visit Live Run Flow.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
exact(Same s t(YdD _(@Yb3 F 10)p Good s t r(YJ _ _(proj1 Map)_ _ Visit)Run)Dom Byte Live).
- intros p name xs Good Here s body ls rt r t Visit Live Enter Run Flow.
unfold prefix_callee in Good;repeat rewrite orb_true_iff in Good;destruct Good as[[Read|Write]|Make].
all:pose proof(YJ _ _(proj1 Map)_ _ Visit)as Code.
all:pose proof Enter as(vs&Operands&Lookup&Tick).
+rewrite Code in Lookup.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
exact(Same s t(@Yb3 F 10 name Read vs body ls rt Lookup(set_locals ls(dec_clock s))t r Code Run)Dom Byte Live).
+unfold mark_call in Write;apply bool_decide_spec in Write;subst name.
destruct(YcN s t(strlit "htab_set")xs body ls rt r Code(proj1(proj2(proj2 clear_prefix_decls)))Enter Run Flow)as(ret& ->).
pose proof(Yak s _ _ _ _ _ _ _ _ Code(proj1 clear_prefix_decls)Lookup)as ->.
set(z:=set_locals ls(dec_clock s))in*.
assert(Entered:reached clear_storage en table_set z).
{ refine(reached_child _ _ _ _ _ _ Visit _).
destruct p;cbn[YN]in Here;try contradiction;destruct Here as[-> ->].
- exact(called_run _ _ _ _ _ _ _ Enter).
- exact(bound_run _ _ _ _ _ _ _ _ _ Enter). }
pose proof(YVB en s p(strlit "htab_set")xs bs pl rows n bo arr tx log builder msg fence first Map Ready Reads Floor Order Key Linked Visit Here ltac:(vm_compute;reflexivity))as Init.
destruct(Transfer s z eq_refl eq_refl eq_refl Init)as(Tables&Indexes&Ordered&Links&_).
assert(Operand:Ya z(strlit "key")(YD bs)).
{ exact(Yfsr en s p xs(YD bs)ls rt(proj1 Map)Key Fit Visit Here Enter). }
assert(Rows:forall hp row,Yl z tx 24=Word(Yq row) ->Ybi z hp row ->YaR z hp row).
{ intros hp row Slot ReadyRow.
destruct(Links storage_mark_row MemberMark)as(h&current&H&Current&L).
change(Yl z tx 24=Word(Yq current))in Current.
rewrite Slot in Current;injection Current as Address.
assert(Eq:current=row)by(exact(Ya9 z h hp current row(proj1 L)ReadyRow(eq_sym Address))).
subst current;exact(conj ReadyRow(proj2 L)). }
assert(Supported:forall hp row key,Yn z hp ->Yl z tx 24=Word(Yq row) ->Ybi z hp row ->Ya z(strlit "key")key ->YaR z hp row/\ YLp(Yq row)(array_order(table_arrays_at row)) (Yc5(table_arrays_at row))key hp(Yau row)).
{ intros hp row key Heap Slot Row KeyRead;split;[exact(Rows hp row Slot Row)|].
assert(Eq:key=YD bs)by(unfold Ya in Operand,KeyRead;rewrite Operand in KeyRead;now injection KeyRead);subst key.
destruct(Yz3 z bs pl rows n bo arr tx log builder msg fence first storage_mark_row(Yq row)Tables MemberMark Slot)as(h&actual&Hp&_&Address&Binding&Actual&_).
unfold Yn in Heap,Hp;rewrite Heap in Hp;injection Hp as<-.
assert(SameRow:actual=row)by(exact(Ya9 z hp hp actual row Actual Row Address)).
subst actual;left;left.
apply(Ydag z bs tx storage_mark_row row Ordered MemberMark(proj2 Order)Slot).
rewrite(proj1(proj2 Binding));reflexivity. }
pose proof Tables as(hp&old&fresh&warm&Ptr&Align&Hi&_&_&_&_&_&_&Ts&_).
destruct(Y3h en z tx(proj1 Map)Entered Ts)as(tab&key&_&Field&T&K&V).
destruct(Yz3 z bs pl rows n bo arr tx log builder msg fence first storage_mark_row tab Tables MemberMark Field)as(h&row&Hp&_&Address&_&ReadyRow&_).
unfold Yn in Ptr,Hp;rewrite Ptr in Hp;injection Hp as<-;subst tab.
destruct(Supported hp row key Ptr Field ReadyRow K)as(Selected&Query).
destruct(Same s z eq_refl eq_refl eq_refl Live)as(Cov&Rel).
split;[refine(YHg en z t tx msg Cov _)|refine(Yq2 en z t bs tx msg fence first Rel _)].
2:{ intros X RX.
set(base:=YS bs pl rows n bo arr tx log builder fence first).
set(O:=fun ptr len=>base ptr len \/X ptr len).
pose proof(YiT z bs tx msg fence first base X Tables RX)as Group.
assert(BsR:O bs 80)by(left;left;left;left;split;reflexivity).
assert(TxR:O tx 72)by(left;left;right;split;reflexivity).
assert(MsgR:O fence(w2n first-w2n fence))by(left;right;split;reflexivity).
destruct(Yf3k z t bs pl rows n bo arr tx log builder msg fence first O transaction_fields storage_mark_row row hp key(n2w 1)ret Group BsR TxR MsgR MemberMark Field Selected Ptr Align Hi Query(path_mapped _ _ _ _ Map Entered)T K V Run)as(_&_&_&_&_&_&_&Post&Keep).
split;[exact(Yd3 t bs tx msg fence first O X(fun ptr len I=>or_intror I)Post)|].
intros ptr len I _ p0 W;exact(Keep ptr len p0(or_intror I)W). }
exact(YgPc z t bs pl rows n bo arr tx log builder msg fence first hp storage_mark_row row key(n2w 1)ret Tables MemberMark Field Selected Ptr Align Hi Query(path_mapped _ _ _ _ Map Entered)T K V Run(marked_links z tx Links)).
+unfold key_call in Make;apply bool_decide_spec in Make;subst name.
destruct(YcN s t(strlit "sk_make")xs body ls rt r Code(proj2(proj2(proj2 clear_prefix_decls)))Enter Run Flow)as(ret& ->).
pose proof(Yak s _ _ _ _ _ _ _ _ Code(proj1(proj2 clear_prefix_decls))Lookup)as ->.
set(z:=set_locals ls(dec_clock s))in*.
assert(Entered:reached clear_storage en Yve z).
{ refine(reached_child _ _ _ _ _ _ Visit _).
destruct p;cbn[YN]in Here;try contradiction;destruct Here as[-> ->].
- exact(called_run _ _ _ _ _ _ _ Enter).
- exact(bound_run _ _ _ _ _ _ _ _ _ Enter). }
pose proof(YVB en s p(strlit "sk_make")xs bs pl rows n bo arr tx log builder msg fence first Map Ready Reads Floor Order Key Linked Visit Here ltac:(vm_compute;reflexivity))as Init.
destruct(Transfer s z eq_refl eq_refl eq_refl Init)as(Tables&Indexes&Ordered&Links&_).
assert(Installed:FLOOKUP(globals z)sk_key=Some(ValWord(YD bs))).
{ rewrite(YnC en z clear_storage Yve(or_intror(or_introl eq_refl))(proj1 Map)Entered).
- exact Key.
- cbn[sk_key transfer_table_bindings List.map List.In];tauto. }
destruct(Yfsj z t bs pl rows n bo arr tx log builder msg fence first ret Code Installed Order Tables Indexes Run)as(Next&ReadNext).
destruct(YjT z t(YD bs)ret Code Installed Fit Run)as(Names&Words).
pose proof Tables as(hp&old&fresh&warm&Ptr&_&Hi&_&TxFence&Fence&Msg&First&_).
assert(Stop:Yn t hp)by(unfold Yn;now rewrite Names).
assert(Buffer:YS bs pl rows n bo arr tx log builder fence first(YD bs)64)by(left;apply active_key_region).
destruct(evaluate_invariants _ _ _ _ Run)as(Domain&_&Byte&_).
assert(Writes:forall a,w2n a+8<=w2n hp -> (w2n a+8<=w2n(YD bs) \/w2n(YD bs)+64<=w2n a) ->memory t a=memory z a)by(intros a _ Bounds;apply Words;lia).
destruct(Same s z eq_refl eq_refl eq_refl Live)as(Cov&Rel).
split;[refine(YHg en z t tx msg Cov _)|refine(Yq2 en z t bs tx msg fence first Rel _)].
2:{ intros X RX.
set(base:=YS bs pl rows n bo arr tx log builder fence first).
set(O:=fun ptr len=>base ptr len \/X ptr len).
pose proof(YiT z bs tx msg fence first base X Tables RX)as Group.
pose proof(Yfee z t bs tx msg fence first O Group(or_introl Buffer) (proj1 Order)(proj2 Order)Names Domain Byte Words)as Post.
split;[exact(Yd3 t bs tx msg fence first O X(fun ptr len I=>or_intror I)Post)|].
intros ptr len I Bound p0 W;apply Words;right;pose proof(proj2 Order);unfold YC in W;lia. }
apply(Y7A z t tx msg hp hp Ptr Stop(N.le_refl _)Domain Byte(marked_links z tx Links)).
exact(YgPg z t bs pl rows n bo arr tx log builder msg fence first hp(YD bs)64 Tables Next Ptr Buffer(proj2 Order)Domain Byte Writes).
Qed.
End QbYC.
Module QbYD.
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
Import QLN Qcj QZ Qaa Qbi Qat QaT Qae Qkh Qfk.
Open Scope N_scope.
  Lemma YgPl {F}(s t:state 64 F)tx msg:w2n tx+72<=scratchStart ->w2n msg+176<=scratchStart ->YgH s ->memaddrs t=memaddrs s ->be t=be s ->FLOOKUP(globals t)(strlit "heap_ptr")=FLOOKUP(globals s)(strlit "heap_ptr") -> (forall a,w2n a+8<=scratchStart ->memory t a=memory s a) ->YfW s t tx msg.
Proof.
intros Tx Msg(hp&H&_&Cap&_)D B G W.
assert(Fit:scratchStart<dimword 64)by(vm_compute;reflexivity).
split;[unfold Yl;apply W;rewrite Yo by lia;lia|].
assert(Pass:forall spec,call_mark spec ->Ygy s tx spec ->Ygy t tx spec).
{ intros spec Kind(q&r&Ptr&Slot&Row).
unfold Yn in Ptr;rewrite H in Ptr;injection Ptr as<-.
exists hp,r;split;[unfold Yn;now rewrite G|split].
- assert(Off:record_offset spec<=56)by(destruct Kind as[->| ->];cbn;lia).
unfold Yl;rewrite W;[exact Slot|rewrite Yo by lia;lia].
- refine(YeU s t hp r Row D B _).
intros b len a Seg Cell.
destruct(proj1 Row)as(Base&_&Str&Rep).
destruct(YcI s hp _ _ _ _ Rep Base Str b len Seg)as(_&_&End).
apply W;unfold YC in Cell;lia. }
intros(A&C);exact(conj(Pass _(or_introl eq_refl)A)(Pass _(or_intror eq_refl)C)).
Qed.
End QbYD.
Module QbYE.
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
Import QLN QbYD Qcj QT Qag QU QSA Qf6 Qck QaF QbK Qao QaG Qch QaU QQ Qbd Qaz Qcn QJ Qab QsB QgH QN QKi Qap.
Open Scope N_scope.
Import ListNotations.
Import Ast.
Local Opaque evaluate Yi dispatcher guestAst.
Import QbFX.
  Lemma YgPm {F} (op:N) (Kind:List.In op YfZJ)main(start a out:state 64 F)ev rec tx msg:Ya7 a ev rec ->reached main start Yz a ->eval a Yaq=Some(ValWord(n2w op)) ->mapped a ->YH ev ->w2n rec+104<=w2n ev ->scratchStart<=w2n rec ->w2n tx+72<=scratchStart ->w2n msg+176<=scratchStart ->let Q:=fun y=>YfW a y tx msg/\YgH y/\YF y ev/\ FLOOKUP(globals y)(strlit "cur_cont")=Some(ValWord rec) /\empty_word y in(forall h y r,reached main start(Yh(Yvr op))h ->Yj h=Yj a ->evaluate(Yh(Yvr op),h)=(r,y) ->Yah r ->YfW a y tx msg/\YgH y) ->evaluate(Yz,a)=(None,out) ->YfW a out tx msg.
Proof.
intros Live Site Fetch M Fe Gap Low Tx Msg Q Body Call.
set(en:=YaY a(n2w op)).
pose proof(YiG main start a out _(proj1 M)Site Fetch Call)as Dispatch.
assert(Pcl:forall x y,Yj y=Yj x ->Q x ->Q y).
{ intros x y SF(I&R&St).
split;[exact(Yho a x y tx msg I(YgV x y tx msg SF))|].
split;[apply(Yb2d x y);[now rewrite(f_equal globals SF:globals y=globals x)|exact R]|].
unfold YF,empty_word in*;now rewrite(f_equal(@globals 64 _)SF:globals y=globals x). }
assert(Post:forall h y r,reached main start(Yh(Yvr op))h ->Yj h=Yj a ->evaluate(Yh(Yvr op),h)=(r,y) ->Yah r ->Q y).
{ intros h y r Visit Eq Eval Good.
destruct(Body h y r Visit Eq Eval Good)as(C&H).
split;[exact C|split;[exact H|]].
destruct Live as(Ev&Cur& (w&W) &_).
pose proof(f_equal(@globals 64 _)Eq:globals h=globals a)as G.
assert(Code:code h=Yi)by(rewrite(f_equal(@code 64 _)Eq:code h=code a);exact(proj1 M)).
unfold YF in*.
assert(Keep:forall(key:mlstring)allow,List.forallb(entry_ok key allow)(functions guestAst)=true ->keeps_key key allow(Yh(Yvr op))=true ->FLOOKUP(globals y)key=FLOOKUP(globals h)key).
{ intros key allow Table Ok;exact(Yap _ _ Table(Yh(Yvr op),h)Code Ok r y Eval). }
split;[rewrite(Keep _ _(proj1 active_writer_table)ltac:(destruct Kind as[<-|[<-|[]]];reflexivity));cbn[snd];rewrite G;exact Ev|].
split;[rewrite(Keep _ _(proj2 active_writer_table)ltac:(destruct Kind as[<-|[<-|[]]];reflexivity));cbn[snd];rewrite G;exact Cur|].
exists w;rewrite(Keep _ _ empty_key_call_graph ltac:(destruct Kind as[<-|[<-|[]]];reflexivity));cbn[snd];rewrite G;exact W. }
assert(Act:forall z r,evaluate(dispatcher,en)=(r,z) ->Yah r ->Q z).
{ intros z r Run Good.
assert(Hop:Ya en(strlit "op")(n2w op)).
{ unfold Ya,en,YaY;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|Nq];[reflexivity|contradiction Nq;reflexivity]. }
destruct r as[[| | | |ret|tag exn|evt]|];try contradiction.
- destruct(YAR main start en z op _ _ ret(YWg op Kind) (YWf op Kind)(proj1 M)Hop Dispatch Run)as(h&y&val&Visit&Eq&Eval&Fin).
exact(Pcl y z Fin(Post h y _ Visit Eq Eval Logic.I)).
- change(tag=strlit "EvmErr")in Good;subst tag.
destruct(YAQ main start en z op _ _ exn(YWg op Kind) (YWf op Kind)(proj1 M)Hop Dispatch Run)as(h&y&Visit&Eq&Eval&Fin).
exact(Pcl y z Fin(Post h y _ Visit Eq Eval eq_refl)).
}
destruct(YaC YE Yz a)as(k&W).
destruct(Yg2 a out _ k(proj1 M)Fetch Call W)as(z&j&J& [(rv&Run& -> &_)|(exn&h&Run&Handler&H&_)]).
- exact(proj1(Pcl z(set_locals(locals a)z)eq_refl(Act z _ Run Logic.I))).
- destruct(Act z _ Run eq_refl)as(Qz&Range&Ez&Cz&Bz).
pose proof(YI _ en _ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in*end.
destruct(Yie caught out exn(proj1 Mz)eq_refl Handler)as(err&ls&u&v&_&Arg&Exec&End).
set(entry:=set_locals ls(dec_clock caught))in*.
destruct(Yux entry u ev rec err v Mz Bz Ez Fe Cz Low Gap Arg Exec)as(Keys&Words).
destruct(evaluate_invariants _ _ _ _ Exec)as(D&_&B&_).
refine(Yho a z out tx msg Qz _).
refine(Yho z u out tx msg _(YgV u out tx msg End)).
refine(YgPl z u tx msg Tx Msg Range D B _ _).
+apply Keys;cbn;tauto.
+intros loc Hi;apply Words;lia.
Qed.
Local Example store_in_simple2:List.In 85 YfZJ. Proof. now left. Qed.
Definition YgPn {F}:=@YgPm F 85 store_in_simple2.
End QbYE.
Module QAV.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qbc QLN QbYD QNq QbUt QbYE Qh1 Qcj QT Qag Qck QaF Qaa Qao QaN QaI Qb9 Qch QaU Qbn QzL QpM QQ QbM QfO Qac QdK Qcn Qaq QJ QaV Qab Qaj Qdu QfM QN SiteTracker.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Local Abbreviation opcode:=(Yh guestFn_op_selfdestruct).
Definition YMv p:=Yqd p||match p with Store a e=>Ywn[104]a e|_=>false end.
Definition YOm:=List.map strlit["warm_address";"is_account_alive";"get_account";
"move_ether";"emit_transfer_log";"htab_set"].
Definition YA9 f:=arithmetic_reader 8 f||YdB(List.map strlit["stack_pop";"charge_gas";"pc_add";"credit_state_gas_refund";"charge_state_gas"])f||bool_decide(f=strlit "to_address_masked") ||YdB YOm f.
Lemma destruct_checked:Ye8 YMv YA9 opcode=true.
Proof. vm_compute;reflexivity. Qed.
Lemma YgPo {F}(h x z:state 64 F)ev q r:code h=Yi ->FLOOKUP(globals x)(strlit "ev")=Some(ValWord ev) ->YH ev ->YMv q=true ->lreach opcode h q x ->evaluate(q,x)=(r,z) ->YaZ r ->YlS x z.
Proof.
intros C Ev(Lo&Hi&_)Check At Run Flow.
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
apply orb_true_iff in Check as[Check|Sq].
- assert(Read:Ymw(fun _=>false)q=true).
{ destruct q;cbn[Yqd]in Check;try discriminate Check;cbn[Qaj.Ymw Qab.Ymw];try reflexivity.
destruct v;[reflexivity|discriminate Check]. }
assert(NoCalls:@read_env F(fun _=>false))by(intros f Impossible;discriminate Impossible).
pose proof(Ygp _ NoCalls q Read x z r(Ydb _ _ _ _ C At)Run)as Eq.
refine(conj(f_equal snd Eq)(conj D(conj B _)));intros;now rewrite(f_equal fst Eq:memory z=memory x).
- destruct q;try discriminate Sq.
lazymatch type of Sq with Ywn _ ?a ?e=true=>rename a into dstExp;rename e into valExp end.
pose proof Run as E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval x dstExp)as[[[dst]| |]|]eqn:A,(eval x valExp)as[v|]eqn:V;try(injection E as<- <-;cbn in Flow;contradiction).
destruct(mem_stores _ _ _ _)eqn:St in E;try(injection E as<- <-;cbn in Flow;contradiction).
injection E as<- _.
destruct(YBC _ _ _ x ev dst v Sq Ev A V)as(i&wv&In& -> & ->).
refine(conj(proj2(Ybm _ _ _ _ Run))(conj D(conj B _))).
intros addr End;apply(proj2(proj2(YbQ _ _ _ _ _ _ A V Run)));intro Eq;subst addr.
destruct In as[<-|[]];change scratchEnd with 2965299200 in Hi.
rewrite Yo in End by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
Lemma Yv8:keeps_key(strlit "ev")Ynj opcode=true.
Proof. vm_compute;reflexivity. Qed.
Lemma YgPp:List.forallb YeY YOm=true.
Proof. vm_compute;reflexivity. Qed.
Theorem YgPq {F}(h t:state 64 F)ev(P:state 64 F->Prop)r lower:mapped h ->FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->YH ev -> (forall x y,mapped x ->YlS x y ->P x ->P y) -> (forall site f args x body ls rt v z,List.In f YOm ->lreach opcode h site x ->YN site f args ->P x ->QJ.entry_call x f args body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->P z) ->P h ->evaluate(opcode,h)=(r,t) ->Yah r ->lower<=clock t ->P t.
Proof.
intros M Ev Fr Move Write Init Run Good Time.
assert(Active:forall q x,lreach opcode h q x ->FLOOKUP(globals x)(strlit "ev")=Some(ValWord ev)).
{ intros q x L;exact(eq_trans(proj2(YpD _ _(proj1 active_writer_table)_ _ _ _(proj1 M)Yv8 L))Ev). }
refine(YEy opcode h P YMv YA9 M _ _ _ destruct_checked r t Init Run _).
- intros x y Mx Eq D B;apply(Move x y Mx).
refine(conj(f_equal snd Eq)(conj D(conj B _)));intros;now rewrite(f_equal fst Eq:memory y=memory x).
- intros q Check x o z L Px Body Flow.
exact(Move x z(path_mapped _ _ _ _ M(Yaa _ _ _ _ L)) (YgPo h x z ev q o(proj1 M)(Active q x L)Fr Check L Body Flow)Px).
- intros site f args Check Here x body ls rt o z L Px En Body Flow.
pose proof(Yaa _ _ _ _ L)as At.
pose proof(path_mapped _ _ _ _ M At)as Mx.
unfold YA9 in Check;repeat rewrite orb_true_iff in Check;destruct Check as[[[Read|Gas]|Mask]|W].
+destruct En as(vs&_&Lk&_);rewrite(proj1 Mx)in Lk.
pose proof(Yb3 8 f Read vs body ls rt Lk(set_locals ls(dec_clock x))z o(proj1 Mx)Body)as Eq.
destruct(evaluate_invariants _ _ _ _ Body)as(D&_&B&_).
refine(Move x z Mx(conj(f_equal snd Eq)(conj D(conj B _)))Px);intros;now rewrite(f_equal fst Eq:memory z=memory x).
+exact(Move x z Mx(Y0K x z ev f args body ls rt o Mx Fr(Active site x L)Gas En Body Flow)Px).
+apply bool_decide_spec in Mask;subst f.
exact(Move x z Mx(YVa x ev(strlit "to_address_masked")args 0 body ls rt o z eq_refl Mx Fr(Active site x L)En Body Flow)Px).
+apply Ym0 in W.
pose proof((proj1(List.forallb_forall _ _))YgPp f W)as Quiet.
destruct(YcN _ _ _ _ _ _ _ _(proj1 Mx)Quiet En Body Flow)as(v& ->).
pose proof(YeX _ _ _ _ _ _ _ _ _ At Here En)as Enter.
pose proof(Ya8 _ _ _ _ _ _ _ _ Enter Run Body)as Bound.
exact(Write site f args x body ls rt v z W L Here Px En Body ltac:(lia)).
- destruct r;exact Good||contradiction.
Qed.
  Theorem YgPr {F} main(start s t:state 64 F)ev rec tx msg lower:mapped start ->Ya7 s ev rec ->reached main start Yz s ->eval s Yaq=Some(ValWord(n2w 255)) ->YH ev ->w2n rec+104<=w2n ev ->scratchStart<=w2n rec ->w2n tx+72<=scratchStart ->w2n msg+176<=scratchStart ->YgH s ->lower<=clock(snd(evaluate(main,start))) -> (forall h site f args x body ls rt v z,reached main start opcode h ->Yj h=Yj s ->List.In f YOm ->lreach opcode h site x ->YN site f args ->YgH x ->YfW s x tx msg ->QJ.entry_call x f args body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->YgH z/\YfW s z tx msg) ->evaluate(Yz,s)=(None,t) ->YfW s t tx msg.
Proof.
intros M Stack Site Fetch Fr Gap Low Tx Msg Range Time Writers Run.
refine(YgPm 255(or_intror(or_introl eq_refl))main start s t ev rec tx msg Stack Site Fetch(path_mapped _ _ _ _ M Site)Fr Gap Low Tx Msg _ Run).
intros h y r Hit Eq Eval Good.
change(reached main start opcode h)in Hit.
change(evaluate(opcode,h)=(r,y))in Eval.
pose proof(N.le_trans _ _ _ Time(YaP _ _ _ _ Hit))as End;rewrite Eval in End.
pose proof(f_equal(@globals 64 _)Eq:globals h=globals s)as Gl.
assert(Ev:FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev))by(rewrite Gl;exact(proj1 Stack)).
enough(YgH y/\YfW s y tx msg)by tauto.
refine(YgPq h y ev(fun u=>YgH u/\YfW s u tx msg)r lower(path_mapped _ _ _ _ M Hit)Ev Fr _ _ _ Eval Good End).
- intros x z Mx(G&D&B&W) (Hx&Rx).
split;[apply(Yb2d x z);[now rewrite G|exact Hx]|].
exact(Yho s x z tx msg Rx(YgPl x z tx msg Tx Msg Hx D B ltac:(now rewrite G)W)).
- intros q f args x p ls rt v z In At Here(Hx&Rx).
exact(Writers h q f args x p ls rt v z Hit Eq In At Here Hx Rx).
- split;[apply(Yb2d s h);[now rewrite Gl|exact Range]|exact(YgV s h tx msg Eq)].
Qed.
End QAV.
Module QbYF.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QbBO QbXE Qpa QqD QZ QT Qag QbBQ QbBP Qav Qck Qaa Qao QaG QQ QB6 Qac Qfj Qgi Qaf Qaq QJ QN QbAV QG Qae Qad.
Open Scope N_scope.
Local Abbreviation emitter:=(Yh guestFn_emit_transfer_log).
Local Opaque evaluate Yi guestAst.
  Theorem YgPs input ctxt s0 k en t ev hp ret a:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in mapped start ->reached QG.entry_call start emitter en ->YH ev ->YF en ev ->Yn en hp ->w2n hp<=w2n Yy ->(w2n a+8<=w2n hp \/scratchStart<=w2n a) ->Yjl en ev(fun p=>p=a \/p=(ev+n2w 88)%w) ->evaluate(emitter,en)=(Some(panSem.Return ret),t) ->memory t a=memory en a.
Proof.
intros D start M Enter Fr Ev H Hi[Low|HighA]Layout Run.
{ exact(Y1o input ctxt s0 k en t ev hp ret a D M Enter Fr Ev H Hi Low Layout Run). }
pose proof(path_mapped _ _ _ _ M Enter)as Me.
destruct(YfDs en t ret Me Run)as[Same|(x&b&ls&rt&v&y&At&E&Ex&Same)].
{ now rewrite(f_equal fst Same:memory t=memory en). }
assert(Here:YN ProofBatch0082.QbBQ.log_site(strlit "log_append")ProofBatch0082.QbBQ.log_args)by(split;reflexivity).
pose proof(YJ _ _(proj1 Me)_ _ At)as Cx.
destruct(ProofBatch0082.QbBQ.heap_checks)as(Table&Marks&Pure&NoInit).
assert(NoReset:forall q y args,reached emitter en q y ->YN q(strlit "mem_init")args ->False).
{ intros q y' args Visit Here';pose proof(YaU _ _(proj1 permanent_sponge_checks)_ _ _ _(proj1 Me)NoInit Visit)as Off.
destruct q;cbn[YN]in Here';try contradiction;destruct Here' as[->_];discriminate Off. }
destruct(YnQ emitter en(w2n hp)(proj1 Me)NoReset YfDq Table Marks Pure(ex_intro _ hp(conj H(conj(N.le_refl _)Hi)))ProofBatch0082.QbBQ.log_site x At eq_refl)as(h&Ptr&Bound).
pose proof(eq_trans(proj2(Yai _ _(proj1 active_writer_table)_ _ _ _(proj1 Me)ProofBatch0082.QbBQ.ev_check At))Ev)as Owner.
pose proof(path_mapped _ _ _ _ Me At)as Mx.
assert(Keep:forall p,scratchStart<=w2n p ->memory x p=memory en p).
{ intros p High;exact(YfDr input ctxt s0 k en x _ _ p D(proj1 M)Enter High At Here). }
pose proof Fr as(Pf&Roof&_);change scratchEnd with 2965299200 in Roof.
assert(Off:w2n(ev+n2w 88)%w=w2n ev+88)by(apply Yo;change(dimword 64)with 18446744073709551616;lia).
set(P:=fun p=>p=a \/p=(ev+n2w 88)%w).
assert(Px:Yjl x ev P).
{ destruct Layout as(l&data&n&cap&Slot& (Data&Len&Size) &Above&Gap&Rest).
exists l,data,n,cap;split;[|split;[|exact(conj Above(conj Gap Rest))]].
- unfold Yl;rewrite Keep by(rewrite Off;change(scratchStart<=w2n ev)in Pf;lia);exact Slot.
- unfold Yfa,Yl;repeat split;rewrite Keep by(rewrite Yo by(pose proof(w2n_lt ev);lia);lia);assumption. }
destruct(Ydv x _ _ _ _ _ _ _ _ 0%nat _ _ Cx E ProofBatch0082.QbBQ.append_decl eq_refl eq_refl)as(w& -> &Read&Name).
change(FLOOKUP(globals x)(strlit "ev")=Some(ValWord w))in Read;rewrite Owner in Read;injection Read as<-.
destruct(Ydv x _ _ _ _ _ _ _ _ 1%nat _ _ Cx E ProofBatch0082.QbBQ.append_decl eq_refl eq_refl)as(entry&_&_&Log).
assert(Band:forall p,P p ->w2n p+8<=w2n h \/scratchStart<=w2n p).
{ intros p[->| ->];right;[exact HighA|rewrite Off;change(scratchStart<=w2n ev)in Pf;lia]. }
rewrite(f_equal fst Same:memory t=memory y).
rewrite(proj2(Yf83(set_locals ls(dec_clock x))y ev entry h v P Mx Fr Ptr(proj2 Bound)Band(or_intror eq_refl)Px Name Log Ex)a(or_introl eq_refl)).
exact(Keep a HighA).
Qed.
End QbYF.
Module QbYG.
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
Import QbY9 QbY6 QbXC QbY5 QbXF QbXE QbYF Qro Qcj QZ QT QG3 Qv8 Qaa Qao QfB QaG QQ Qac Qgi QJ QN QG Qae.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Theorem YgPt input ctxt s0 k s en t ev rec tx msg hp ret:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in mapped start ->reached QG.entry_call start(Yh guestFn_emit_transfer_log)en ->YH ev ->YF en ev ->YcF s ev rec ->Yn s hp ->w2n msg+176<=w2n hp ->w2n tx+72<=w2n hp ->YgPO s ev tx msg ->YgPS s en ev ->covered_step s en tx msg ->Ygm en tx ->YgH en ->evaluate(Yh guestFn_emit_transfer_log,en)=(Some(panSem.Return ret),t) ->covered_step s t tx msg/\ (forall tab,Yl s ev 136=Word tab ->forall p,Yy1 s tab ev p ->memory t p=memory en p).
Proof.
intros D start M Enter Fr Ev Packet H Msg Tx Seed Header Step Links(h&Ph&Lo&Max&Al)Run.
destruct(Step hp H)as(z&Z&Le&Cover).
pose proof(Ydf en h z Ph Z)as Id;subst z.
pose proof(path_mapped _ _ _ _ M Enter)as Me.
split.
- destruct(YgMu en t _ h ret(or_introl eq_refl)Me Ph Al Max Run)as(top&Stop&Align&More&Limit).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
pose proof(YgPU s en ev tx msg hp rec Fr Packet H Seed Header Cover)as Layout.
assert(Keep:forall p,record_word en tx msg p ->memory t p=memory en p).
{ intros p Watch.
refine(Y1o input ctxt s0 k en t ev h ret p D M Enter Fr Ev Ph Max(YgMw en tx msg h Ph ltac:(lia)ltac:(lia)p Watch)_ Run).
destruct Layout as(l&data&n&cap&Slot&Vec&Low&Gap&Pos&Size&End&Clear).
exists l,data,n,cap;refine(conj Slot(conj Vec(conj Low(conj Gap(conj Pos(conj Size(conj End _))))))).
intros a[->| ->];apply Clear;auto. }
apply(YHg s en t tx msg Step).
intros u Pu;pose proof(Ydf en h u Ph Pu)as Eq;subst u.
exists top;refine(conj Stop(conj More _)).
intros p W;left;exact(YgPR en t tx msg h Links Ph Dom Byte Keep p W).
- intros tab Pub p Cell.
destruct Packet as(tab' &ok&on&oo&oc&size&stride&Pub' &R&Order&Own&_).
rewrite Pub in Pub';injection Pub' as<-.
refine(YgPs input ctxt s0 k en t ev h ret p D M Enter Fr Ev Ph Max _ _ Run).
+pose proof Fr as(Pf&Roof&_);change scratchEnd with 2965299200 in Roof.
destruct Cell as[->|[->|B]];try(right;rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia).
destruct(Y7G s ev hp tab ok on oo oc size stride H R Order p B)as[Low|High];[left|right];lia.
+destruct Own as(l&data&n&cap&Slot& (Data&Len&Size) &Low&Gap&Pos&Fit&End&Clear).
destruct Header as(A&Words).
exists l,data,n,cap;rewrite A;split;[exact Slot|split].
*unfold Yfa;rewrite !Words by(first[exact Slot|cbn;auto]);auto.
*refine(conj Low(conj Gap(conj Pos(conj Fit(conj End _))))).
intros a[->| ->];apply Clear;[exact Cell|now left].
Qed.
End QbYG.
Module QbYH.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import extra.
Import QbYC QbY9 QAV QbYG QbY6 QbY5 QbXB Qh1 Qcj QZ QT Qag QG3 Qck Qao QfB QaG Qah QQ Qac Qaq QJ Qaj QY QN Qdf SiteTracker QG Qae.
Import QbXC.
Open Scope N_scope.
Local Abbreviation emitter:=(Yh guestFn_emit_transfer_log).
Local Opaque evaluate Yi guestAst.
Local Abbreviation opcode:=(Yh guestFn_op_selfdestruct).
Definition YgPu {F}(s x:state 64 F)ev tx msg:=covered_step s x tx msg/\ (forall tab,Yl s ev 136=Word tab ->forall p,Yy1 s tab ev p ->memory x p=memory s p).
Lemma YgPv {F}(s x y:state 64 F)ev tx msg:Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->YgPu s x ev tx msg ->YgPu s y ev tx msg.
Proof.
intros D A B(Cov&Cells);split.
- exact(YHg s x y tx msg Cov(YOi x y tx msg D A B)).
- rewrite(f_equal fst D:memory y=memory x);exact Cells.
Qed.
Lemma YgPw input ctxt s0 k s h x z hp ev rec bs pl rows n bo arr tx log builder msg fence first q args body ls rt v:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start opcode h ->YH ev ->YF h ev ->Yn s hp ->w2n msg+176<=w2n hp ->w2n tx+72<=w2n hp ->YcF s ev rec ->YgPO s ev tx msg ->YgPS s x ev ->sourceBase<=w2n bs ->Ybu x bs pl rows n bo arr tx log builder msg fence first ->lreach opcode h q x ->YN q(strlit "emit_transfer_log")args ->QJ.entry_call x(strlit "emit_transfer_log")args body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->YgPu s x ev tx msg ->YgH z/\YgPu s z ev tx msg.
Proof.
intros D start Root Fr Ev H Msg Tx Packet Seed Header Floor Tables Trail Here En Call Pre.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M Root)as Mh.
pose proof(Yaa _ _ _ _ Trail)as At.
pose proof(path_mapped _ _ _ _ Mh At)as Mx.
pose proof(YeX _ _ _ _ _ _ _ _ _ At Here En)as Into.
pose proof(eq_trans(proj2(Yai _ _(proj1 active_writer_table)_ _ _ _(proj1 Mh)Yv8 At))Ev)as Ex.
destruct En as(vs&_&L&_).
assert(Fn:FLOOKUP Yi(strlit "emit_transfer_log")=Some([(strlit "sender",One);(strlit "recipient",One);(strlit "amount",Comb[One;One;One;One])],(emitter,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mx),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- _|discriminate L].
lazymatch type of Call with evaluate(_,?st)=_=>set(y:=st)in*end.
destruct Tables as((top&old&fresh&warm&Ptr&A&Hi&BT&TF&FM&MF&FH&_) &_&_&Links).
assert(Range:YgH y).
{ exists top;split;[exact Ptr|split;[lia|exact(conj Hi A)]]. }
destruct(YgPv s x y ev tx msg eq_refl eq_refl eq_refl Pre)as(Cov&Cells).
destruct(YgPt input ctxt s0 k s y z ev rec tx msg hp v D M(reached_trans _ _ _ _ _ _ Root Into)Fr Ex Packet H Msg Tx Seed Header Cov(Y8h x y tx eq_refl eq_refl eq_refl(marked_links x tx Links))Range Call)as(Post&Keep).
destruct(YgMu y z _ top v(or_introl eq_refl)Mx Ptr A Hi Call)as(fin&Stop&Align&More&Limit).
split;[exists fin;split;[exact Stop|split;[lia|exact(conj Limit Align)]]|].
split;[exact Post|intros tab Pub a Cell].
exact(eq_trans(Keep tab Pub a Cell)(Cells tab Pub a Cell)).
Qed.
End QbYH.
Module QbYI.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QiP Ql7 QcX QT QcQ Qaw Qav QaEg Qah Qxq QmR QQ QbM Qd2 Qn9 Qai Qaqy Qaf QJ Q6d QY QN Qo6 QG.
Open Scope N_scope.
Local Abbreviation opcode:=(Yh guestFn_op_selfdestruct).
Local Definition observe_account_witness(p:prog 64):bool:=match p with DecCall k One f[Var Local addr] (panLang.Return(Var Local x)) =>bool_decide(k=strlit "a")&&bool_decide(f=strlit "ws_get_account_optional")&&bool_decide(addr=strlit "addr")&&bool_decide(x=strlit "a") |_=>false end.
Local Example witness_observer_checked:forallb(YaF observe_account_witness YmW)(functions guestAst)=true/\ observe_account_witness after_block_read=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Example opcode_scratch_checker:excludes_site YEi neutral opcode=true/\ check_live false opcode=true/\Yq8 opcode.
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Opaque Yi guestAst evaluate.
Theorem YgPx {F}(en st:state 64 F)cap:code en=Yi ->Yeq cap(globals en) ->reached opcode en after_block_read st ->Yeq cap(globals st).
Proof.
intros Code Order Visit.
destruct witness_observer_checked as(Closed&Mark).
destruct opcode_scratch_checker as(Stable&Live&Safe).
exact(Yd9x opcode en st cap after_block_read observe_account_witness Closed Code Stable Live Safe Order Visit Mark).
Qed.
Theorem YgPy input ctxt initial k en s t value a lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let start:=set_clock k initial in YB QG.entry_call start lower ->YA QG.entry_call start lower ->lower<=clock t ->reached QG.entry_call start opcode en ->reached opcode en after_block_read s ->scratchStart<=w2n a ->Yeq(w2n a)(globals en) ->evaluate(after_block_read,s)=(Some(panSem.Return value),t) ->memory t a=memory s a.
Proof.
intros D start Releases Pairs Low Pro Read Above Order Run.
assert(Map:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst initial D)|exact(Qah.YQ guestAst(set_structs ctxt(sourceInitialState input))initial D)]).
pose proof(YJ _ _(proj1 Map)_ _ Pro)as Code.
pose proof(Qaw.Yac _ _ _ D)as Base.
pose proof(reached_trans _ _ _ _ _ _ Pro Read)as Visit.
destruct(YgPx en s(w2n a)Code Order Read)as(fp&sp&Fp&Sp&Range).
destruct(Ydyb start s Map Base Visit)as(hp&Heap&_&Fit&_).
destruct nibble_global_sources as(Only&Observe&Callees).
assert(Small:64<=scratchStart)by(change(64<=2952790016);lia).
pose proof(YboL YQM 64 Small eq_refl _ _ D)as Init.
destruct(YboK YQM 64 Small Only Observe Callees start Map Base Init after_block_read s Visit)as(buf&Buf&End).
exact(YdyZ input ctxt initial k s t value buf a hp sp lower D Visit Above Heap Fit Sp(proj2 Range)Releases Pairs Low Buf ltac:(lia)Run).
Qed.
Theorem YgPz input ctxt initial k en a lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let start:=set_clock k initial in YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start opcode en ->scratchStart<=w2n a ->Yeq(w2n a)(globals en) ->forall root s t result,reached opcode en root s ->evaluate(root,s)=(result,t) ->lower<=clock t ->YUJ root s a.
Proof.
intros D start U P At High Order root s t result Site Run Cut x y rv Path Read.
exact(YgPy input ctxt initial k en x y rv a lower D U P(N.le_trans _ _ _ Cut(Ya8 _ _ _ _ _ _ _ _ Path Run Read))At(reached_trans _ _ _ _ _ _ Site Path)High Order Read).
Qed.
End QbYI.
Module QbYJ.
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
Import Qjc QbYI QbY6 QZ QT QqA Qaw QaF Qaa Qah QQ QbM Qbz Qn9 Qai QJ Qab QY QN QG.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation opcode:=(Yh guestFn_op_selfdestruct).
Definition YgQ0(ev l p:word 64):=p=(ev+n2w 88)%w \/exists i,List.In i[0;8;16] /\p=(l+n2w i)%w.
Lemma YG8 {F}(s t:state 64 F)ev l:Yl s ev 88=Word l -> (forall p,YgQ0 ev l p ->memory t p=memory s p) ->YgPS s t ev.
Proof.
intros Slot Keep;split;[apply Keep;now left|].
intros q Q i I;rewrite Slot in Q;injection Q as<-;apply Keep;right;exists i;auto.
Qed.
Definition YgQ1(ev rec l p:word 64):=YgQ0 ev l p \/p=(ev+n2w 136)%w \/ (scratchStart<=w2n p/\w2n rec<=w2n p/\w2n p+8<=w2n ev).
Lemma YgQ2 input ctxt initial k main start(h o:S)root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let boot:=set_clock k initial in reached QG.entry_call boot main start ->reached main start opcode h ->YB QG.entry_call boot lower ->YA QG.entry_call boot lower ->reached main start Yz o ->Yj h=Yj o ->Yck o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b o ->lower<=clock(snd(evaluate(main,start))) ->forall p,YgQ1 ev rec l p ->scratchStart<=w2n p/\(w2n p+8<=w2n ev \/p=(ev+n2w 88)%w \/p=(ev+n2w 136)%w) /\ forall q x y r,reached opcode h q x ->evaluate(q,x)=(r,y) ->lower<=clock y ->YUJ q x p.
Proof.
intros D boot Sys Hit U P Site Eq(N& ((Exec&Packet&Bank&Slot) &_) &_)Time p Watch.
assert(M:mapped boot)by exact(conj(evaluate_decls_functions _ guestAst initial D) (Qah.YQ guestAst(set_structs ctxt(sourceInitialState input))initial D)).
assert(Cut:lower<=clock o).
{ destruct(evaluate(main,start))as[r last]eqn:R;cbn in Time.
destruct(evaluate(Yz,o))as[v z]eqn:E.
exact(N.le_trans _ _ _ Time(N.le_trans _ _ _(Ya8 _ _ _ _ _ _ _ _ Site R E)(evaluate_clock _ _ _ _ E))). }
destruct(YvP boot o lower M(Yac _ _ _ D)U P(reached_trans _ _ _ _ _ _ Sys Site)Cut)as(hp&fp&sp& (_&Fp&Sp) &_&_&_&Ord&_).
destruct Exec as(_& (base&cap&top&_&_&T&Le&_) &_).
rewrite Sp in T;injection T as<-.
destruct Packet as((tab&keys&nodes&ord&max&size&stride&_&_& (Low&O&Nk&Kt&Te) & (l0&data&n0&count&Read&_&High&Gap&_) &Rec&Head&_) &_).
rewrite Slot in Read;injection Read as<-;specialize(Head l Slot).
destruct(YaL _ _ _ N)as(((Pf&Roof&_) &_) &_).
change scratchEnd with 2965299200 in Roof.
assert(Band:w2n sp<=w2n p/\scratchStart<=w2n p/\(w2n p+8<=w2n ev \/p=(ev+n2w 88)%w \/p=(ev+n2w 136)%w)).
{ destruct Watch as[[->|(i&I& ->)]|[->|(Hp&Rp&Ep)]].
- rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);split;[lia|split;[lia|right;now left]].
- assert(Bd:i<=16)by(cbn in I;intuition lia).
rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);split;[lia|split;[lia|left;lia]].
- rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);split;[lia|split;[lia|right;now right]].
- split;[lia|split;[exact Hp|left;exact Ep]]. }
destruct Band as(Below&Hi&Place);split;[exact Hi|split;[exact Place|]].
apply(YgPz input ctxt initial k h p lower D U P(reached_trans _ _ _ _ _ _ Sys Hit)Hi).
rewrite(f_equal(@globals 64 _)Eq:globals h=globals o);exists fp,sp;auto.
Qed.
End QbYJ.
Module QbYK.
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
Import QbYJ QZ QG3 Qao QfB Qma Qat Qae.
Open Scope N_scope.
  Lemma YgQ3 {F}(s:state 64 F)ev rec l hp tab a:YcF s ev rec ->YH ev ->Yn s hp ->Yl s ev 88=Word l ->Yl s ev 136=Word tab ->Yy1 s tab ev a ->YgQ1 ev rec l a \/exists b len,YeO s ev b len/\YC b len a.
Proof.
intros P Fr H Slot Pub Cell.
pose proof P as(tab0&ok&on&oo&oc&size&stride&Pub0&R&Order&Own&Rec&Head&_).
rewrite Pub in Pub0;injection Pub0 as<-.
destruct Cell as[->|[->|B]];[left;left;now left|left;right;now left|].
destruct(Y7G s ev hp tab ok on oo oc size stride H R Order a B)as[Low|High].
- right;refine(YK6 s ev rec hp a(Yfh s ev rec P)Fr H _ Low).
left;exists tab;exact(conj Pub(or_intror(or_intror B))).
- left;right;right.
destruct Own as(l' &data&n&cap&Read&_&_&Gap&_).
rewrite Slot in Read;injection Read as<-;specialize(Head l Slot).
destruct Order as(Lo&ON&NK&KT&TE).
destruct B as[Header|(ns&c&Small&V&C&Range)];[lia|].
destruct R as(keys&nodes&ord&pos&next&root&tag&cap' & (_&Hd&Lay&_) &_&_&_&_&_&_&Cb&_&_&_&_&_&_&Place).
pose proof Lay as(_&_&_&_&_&_&_&_&_& (_&V40) &_).
assert(VN:Yl s tab 40=panSem.Word nodes)by exact V40.
rewrite VN in V;injection V as<-.
destruct Place as[(_& -> &_)|(_&_&End&h&Ptr&Bound&Max)].
+lia.
+change(w2n h<=scratchStart)in Max.
assert(V80:Yl s tab 80=panSem.Word(n2w cap'))by exact(proj2(Hd 80 _(or_intror(or_intror(or_introl eq_refl))))).
rewrite V80 in C;injection C as Eq.
rewrite !N.mod_small in Eq by(change(dimword 64)with 18446744073709551616;lia).
lia.
Qed.
End QbYK.
Module QbYL.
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
Import QeF QaC QLN Qbl QZ QT QU QqS QKh Qaa QaL QeG QQ Qab Qcy QsM Qb8c Qbi QaK QN Qat Qau Qb9O QaT Qae QbC Qa0.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Lemma YgQ4 {F}(s t en fin:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp old fresh warm item key value ret:Yg0 s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ->Yam t bs pl rows n bo arr tx log builder msg fence first -> (List.In item old \/List.In item warm \/exists spec,List.In spec tx_rows/\(record_offset spec=8 \/record_offset spec=40) /\ List.In item fresh/\Yao s tx(record_offset spec)(Yq item)) ->mapped s ->Yj en=Yj s ->Yj t=Yj fin ->Ya en(strlit "t")(Yq item) ->Ya en(strlit "key")key ->Ya en(strlit "value")value ->evaluate(Yh guestFn_htab_set,en)=(Some(panSem.Return ret),fin) ->YfW s t tx msg.
Proof.
intros(H&Al&Lim&BT&TF&FM&Top&Fit&BG&TG&Block&Tx&Warm&Group&ND&Bounds)Post Where M Entry Exit T K V Body.
assert(In:List.In item((old++fresh)++warm)).
{ destruct Where as[O|[W|(spec&_&_&I&_)]];apply in_or_app;[left;apply in_or_app;auto|auto|left;apply in_or_app;auto]. }
assert(Me:mapped en)by(change(mapped(Yj en));rewrite Entry;exact M).
assert(Ptr:Yn en hp)by(change(Yn(Yj en)hp);rewrite Entry;exact H).
assert(Re:Ybi en hp item).
{ pose proof(Ylx s en hp hp _ _ Group(N.le_refl _) (f_equal(@memaddrs 64 F)Entry) (f_equal(@be 64 F)Entry) (fun r b n a _ _ _=>f_equal(fun st:state 64 F=>memory st a)Entry))as Eg.
exact(proj1(proj1 Eg item In)). }
pose proof(Yla en fin hp item key value ret Re Ptr Lim Me T K V Body)as Keep.
set(O:=YS bs pl rows n bo arr tx log builder fence first).
assert(Owned:forall b len a,O b len ->YC b len a ->memory t a=memory s a).
{ intros b len a Ob Cell;destruct(Bounds b len Ob)as(Low&Size&End).
change(memory(Yj t)a=memory(Yj s)a);rewrite Exit,<-Entry.
exact(Keep b len a Low Size End(proj1(YfK _ _)(proj2(proj1 Group item In))b len Ob)Cell). }
destruct(evaluate_invariants _ _ _ _ Body)as(D&_&B&_).
refine(YgMs s t bs pl rows n bo arr tx log builder msg fence first Post _ _ _ _ _).
- change(memaddrs(Yj t)=memaddrs(Yj s));rewrite Exit,<-Entry;exact D.
- change(be(Yj t)=be(Yj s));rewrite Exit,<-Entry;exact B.
- unfold Yl;apply(Owned fence(w2n first-w2n fence));[right;split;reflexivity|].
unfold YC;rewrite Yo by(pose proof(w2n_lt hp);lia);lia.
- intros spec Kind;assert(Small:record_offset spec<=56)by(destruct Kind as[->| ->];cbn;lia).
unfold Yl;apply(Owned tx 72);[left;right;split;reflexivity|].
unfold YC;rewrite Yo by(pose proof(w2n_lt hp);lia);lia.
- intros spec Kind h r Ph Slot Tr b len a Seg Cell.
assert(Member:List.In spec tx_rows)by(destruct Kind as[->| ->];cbn[tx_rows List.In];tauto).
destruct(Ybq _ _ _ _ spec Tx Member)as(pre&q&rest&Eq&Binding).
assert(Iq:List.In q fresh)by(rewrite Eq;apply in_elt).
assert(I:List.In q((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;auto).
pose proof(proj2(proj1 Binding))as Read;rewrite Slot in Read;injection Read as Same.
pose proof(Ya9 s h hp r q(proj1 Tr) (proj1(proj1 Group q I))Same)as Id;subst r.
assert(Ne:Yq item<>Yq q).
{ destruct Where as[Old|[W|(sp&Sp&Off&It&Sl)]].
- rewrite map_app in ND;exact(Yf0a old fresh item q(proj1(YOF _ _ ND))Old Iq).
- intro E;apply(Yf0a(old++fresh)warm q item ND(in_or_app _ _ _(or_intror Iq))W);symmetry;exact E.
- rewrite map_app in ND;pose proof(proj1(YOF _ _ ND))as Dist;rewrite map_app in Dist.
refine(Yf3E s tx _ _ Tx(proj2(YOF _ _ Dist))sp spec _ _ Sp Member _ Sl(proj1 Binding)).
destruct Kind as[->| ->];cbn;lia. }
pose proof(proj2 Group item q In I Ne)as Peer.
destruct(proj1(proj1 Group q I))as(Base&_&Str&Rep).
destruct(YcI s hp _ _ _ _ Rep Base Str b len Seg)as(Low&Size&End).
change(memory(Yj t)a=memory(Yj s)a);rewrite Exit,<-Entry.
exact(Keep b len a Low Size End(proj1(YfK _ _)Peer b len Seg)Cell).
Qed.
Lemma YgQ5 {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first spec name key:Yam s bs pl rows n bo arr tx log builder msg fence first ->Yam t bs pl rows n bo arr tx log builder msg fence first ->List.In spec tx_rows ->(record_offset spec=8 \/record_offset spec=40) ->mapped s ->Ya s(strlit name)key ->evaluate(Yec(record_offset spec)name,s)=(None,t) ->YfW s t tx msg.
Proof.
intros(hp&old&fresh&warm&Lay)Post Member Off M A Run.
pose proof Lay as(_&_&_&_&_&_&_&_&_&TG&_&Tx&_).
destruct(Ybq _ _ _ _ spec Tx Member)as(pre&item&rest&Eq& (Slot&_)).
destruct(Yl4 s t _ name tx(Yq item)key(proj1 M)TG Slot A Run)as(en&fin&ret&T&K&V&Entry&Body&Exit).
refine(YgQ4 s t en fin bs pl rows n bo arr tx log builder msg fence first hp old fresh warm item key _ ret Lay Post _ M Entry Exit T K V Body).
right;right;exists spec;refine(conj Member(conj Off(conj _ Slot)));rewrite Eq;apply in_elt.
Qed.
Lemma YgQ6 {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first ret:Yam s bs pl rows n bo arr tx log builder msg fence first ->Yam t bs pl rows n bo arr tx log builder msg fence first ->mapped s ->evaluate(Yh guestFn_record_pre_state_read,s)=(Some(panSem.Return ret),t) ->YfW s t tx msg.
Proof.
intros(hp&old&fresh&warm&Lay)Post M Run.
pose proof Lay as(_&_&_&_&_&_&_&_&BG&_&Block&_).
assert(Member:List.In YaJ(block_rows++[YaJ]))by(apply in_or_app;right;left;reflexivity).
destruct(Ybq _ _ _ _ _ Block Member)as(pre&item&rest&Eq& (Slot&_)).
destruct(YpV s t bs(Yq item)ret(proj1 M)BG Slot Run)as(en&fin&rv&key&Entry&Exit&Input&T&K&V&Body).
refine(YgQ4 s t en fin bs pl rows n bo arr tx log builder msg fence first hp old fresh warm item key _ rv Lay Post _ M Entry Exit T K V Body).
left;rewrite Eq;apply in_elt.
Qed.
End QbYL.
Module QbYM.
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
Import QjI QeF QaD QLN QbYL QbNM QcX Qas QT QU Qan Qah Q1u Qg2 QSQ QQ QbM QtS Qn9 QQf Qb9j Qac Qai Qj9 QJ Qab QY Qbi QaK QQ8 QN QG QaT Qae.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Section Account.
Context {F:Type}.
Variables bs pl rows n bo arr tx log:word 64.
Variable builder:Qas.builder_region.
Variables msg fence first:word 64.
Local Abbreviation RM:=(fun x:state 64 F=>Yam x bs pl rows n bo arr tx log builder msg fence first).
Definition YHz(s t:state 64 F):=RM t/\YfW s t tx msg.
Lemma YgQ7(s t:state 64 F):RM s ->Yj t=Yj s ->YHz s t.
Proof. intros R E;exact(conj(proj1(Yfvr bs pl rows n bo arr tx log builder msg fence first s t R E))(YgV s t tx msg E)). Qed.
Lemma Y4y(s u t:state 64 F):YHz s u ->YHz u t ->YHz s t.
Proof. intros(_&A)(B&C);exact(conj B(Yho s u t tx msg A C)). Qed.
Lemma YgQ8(s t:state 64 F)hp:RM s ->RM t ->Yn s hp ->memaddrs t=memaddrs s ->be t=be s -> (forall a,w2n bs<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a) ->YHz s t.
Proof. intros A B H D E Keep;exact(conj B(YgMt s t bs pl rows n bo arr tx log builder msg fence first hp A B H D E Keep)). Qed.
Lemma YgQ9 phase(s t:state 64 F)key:RM s ->account_key_phase phase s tx key ->mapped s ->Ya s(strlit "addr")key ->evaluate(Yec 8 "addr",s)=(None,t) ->YHz s t/\(phase=true ->account_key_phase false t tx key).
Proof.
intros R Phase M A Run.
destruct(Yfvu bs pl rows n bo arr tx log builder msg fence first phase s t key R Phase M A Run)as((T&_) &K).
split;[split;[exact T|]|exact K].
exact(YgQ5 s t bs pl rows n bo arr tx log builder msg fence first(Build_record_table 8 20 24 32) "addr" key R T(or_introl eq_refl) (or_introl eq_refl)M A Run).
Qed.
Local Abbreviation Q:=YHz.
Local Abbreviation Move:=YgQ7.
Local Abbreviation Join:=Y4y.
Variables(root:prog 64)(start:state 64 F).
Hypothesis Map:mapped start.
Hypothesis Witness:forall en t v,reached root start after_block_read en ->RM en ->evaluate(after_block_read,en)=(Some(panSem.Return v),t) ->Q en t.
Lemma YgQA(s t:state 64 F)key ret:reached root start block_lookup_tail s ->RM s ->Yfn s bs key ->Ya s(strlit "addr")key ->evaluate(block_lookup_tail,s)=(Some(panSem.Return ret),t) ->Q s t.
Proof.
intros Visit Tables Phase Addr Run.
pose proof(path_mapped _ _ _ _ Map Visit)as Ms.
destruct(Yqm _ _ s t key ret Visit(proj1 Ms)Addr Run)as[Frame|(mark&marked&before&done_&value&AtMark&Entry&Key&Write&Next&_&AtWitness&Read&Exit)].
- exact(Move s t Tables Frame).
- assert(Mm:mapped mark)by(change(mapped(Yj mark));rewrite Entry;exact Ms).
pose proof(Move s mark Tables Entry)as Start.
pose proof(proj1 Start)as Tm.
assert(Tz:RM marked).
{ destruct(YiX s mark bs key Entry Phase)as[(Linked&Lo&Hi)|Heap].
- exact(proj1(Yda1 mark marked bs pl rows n bo arr tx log builder msg fence first key value Tm Linked Lo Hi Mm Key Write)).
- exact(Ydaa mark marked bs pl rows n bo arr tx log builder msg fence first key value Tm Heap Mm Key Write). }
pose proof(conj Tz(YgQ6 mark marked bs pl rows n bo arr tx log builder msg fence first value Tm Tz Mm Write))as W.
pose proof(Move marked before Tz Next)as B.
pose proof(Witness before done_ ret AtWitness(proj1 B)Read)as End.
exact(Join s mark t Start(Join mark marked t W(Join marked before t B(Join before done_ t End(Move done_ t(proj1 End)Exit))))).
Qed.
Lemma YgQB(s t:state 64 F)key ret:reached root start(Yh guestFn_get_account_optional)s ->RM s ->account_key_phase true s tx key ->Yfn s bs key ->Ya s(strlit "addr")key ->evaluate(Yh guestFn_get_account_optional,s)=(Some(panSem.Return ret),t) ->Q s t.
Proof.
intros Visit Tables Phase Block Addr Run.
pose proof(path_mapped _ _ _ _ Map Visit)as Ms.
rewrite(proj1 installed_account_marks)in Run.
set(tail:=YnI(Yh guestFn_get_account_optional)).
destruct(YaE(Yec 8 "addr")tail s t ret eq_refl Run)as(u&Mark&Tail).
destruct(YgQ9 true s u key Tables Phase Ms Addr Mark)as(A&PhaseU).
apply(Join s u t A).
pose proof(proj1 A)as Ru.
pose proof(Y1Y s u bs pl rows n bo arr tx log builder msg fence first key Tables Block Ms Addr Mark)as BlockU.
assert(AtTail:reached root start tail u).
{ rewrite(proj1 installed_account_marks)in Visit;exact(reached_child _ _ _ _ _ _ Visit(seq_right_run _ _ _ _ Mark)). }
pose proof(path_mapped _ _ _ _ Map AtTail)as Mu.
pose proof(YEP s u key Addr Mark)as Au.
destruct(Yzc _ _ u t key ret AtTail(proj1 Mu)Au Tail)as[Same|(mark&marked&last&value&AddrM&Entry&MarkM&AtBlock&Read&Exit)].
- exact(Move u t Ru Same).
- assert(Mm:mapped mark)by(change(mapped(Yj mark));rewrite Entry;exact Mu).
pose proof(Move u mark Ru Entry)as B.
pose proof(proj1 B)as Rm.
destruct(YgQ9 false mark marked key Rm(account_key_phase_frame false u mark tx key Entry(PhaseU eq_refl))Mm AddrM MarkM)as(C&_).
pose proof(Y1Y mark marked bs pl rows n bo arr tx log builder msg fence first key Rm(YiX u mark bs key Entry BlockU)Mm AddrM MarkM)as BlockZ.
pose proof(YgQA marked last key value AtBlock(proj1 C)BlockZ(YEP mark marked key AddrM MarkM)Read)as D.
exact(Join u mark t B(Join mark marked t C(Join marked last t D(Move last t(proj1 D)Exit)))).
Qed.
End Account.
Theorem YgQC input ctxt initial k s t ret lower bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let start:=set_clock k initial in reached QG.entry_call start(Yh guestFn_get_account)s ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->evaluate(Yh guestFn_get_account,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->w2n YG<=w2n bs ->forall key,account_key_phase true s tx key ->Yfn s bs key ->Ya s(strlit "addr")key ->Yam s bs pl rows n bo arr tx log builder msg fence first ->YHz bs pl rows n bo arr tx log builder msg fence first s t.
Proof.
intros D start Visit U P Run Time Sponge key Kp Kb Ka RM.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst initial D)|exact(YQ guestAst _ initial D)]).
pose proof(path_mapped _ _ _ _ M Visit)as Ms.
refine(YNW input ctxt initial k(Yh guestFn_get_account)s s t ret(YHz bs pl rows n bo arr tx log builder msg fence first s)D Visit(reached_root _ _)(YgQ7 bs pl rows n bo arr tx log builder msg fence first s s RM eq_refl)_ _ _ _ Run).
- intros u v E A;exact(Y4y bs pl rows n bo arr tx log builder msg fence first s u v A(YgQ7 bs pl rows n bo arr tx log builder msg fence first u v(proj1 A)E)).
- intros u((hp&_&_&_&H&Al&Hi&B&T&Fm&Mf&End&_) &_).
exists hp;split;[exact H|split;[exact Al|lia]].
- intros u v hp next A Fr.
pose proof(YJu u v bs pl rows n bo arr tx log builder msg fence first hp next(proj1 A)Fr)as Rv.
destruct Fr as[H _ _ _ _ _ Dom Byte Keep].
refine(Y4y bs pl rows n bo arr tx log builder msg fence first s u v A(YgQ8 bs pl rows n bo arr tx log builder msg fence first u v hp(proj1 A)Rv H Dom Byte _)).
intros addr _;exact(Keep addr).
- intros en last v At Fr Ad A Opt.
refine(Y4y bs pl rows n bo arr tx log builder msg fence first s en last A _).
refine(YgQB bs pl rows n bo arr tx log builder msg fence first(Yh guestFn_get_account)s Ms _ en last key v At(proj1 A) (account_key_phase_frame true s en tx key Fr Kp) (YiX s en bs key Fr Kb)(Ad key Ka)Opt).
intros x y rv AtW Rm Read.
pose proof(QY.reached_trans _ _ _ _ _ _ Visit AtW)as Where.
destruct(indexed_witness_nibble_order input ctxt initial k x D Where)as(bs' &nib&B&Nib&Before).
pose proof Rm as(hp&old&fresh&warm&H&Al&Hi&BsTx&TxF&Fence&Msg&First&Bs&_).
rewrite Bs in B;injection B as<-.
pose proof(Ya8 _ _ _ _ _ _ _ _ AtW Run Read)as Tl.
destruct(Yyh input ctxt initial k x y lower bs hp nib rv D Where U P ltac:(lia)H Al ltac:(lia)Sponge Nib Before Read)as(next&Hn&Aln&Span&BG&TG&Dom&Be&Keep).
exact(YgQ8 bs pl rows n bo arr tx log builder msg fence first x y hp Rm(YXr input ctxt initial k x y lower bs pl rows n bo arr tx log builder msg fence first nib rv D Where U P ltac:(lia)Rm Sponge Nib Before Read)H Dom Be Keep).
Qed.
End QbYM.
Module QbYN.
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
Import Qbc QbYM QT QU Qan Qah QSQ QQ QbM QtS Qn9 Qb9j Qac Qai QJ QY Q3H QaK QQ8 QN QG.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Theorem YgQD input ctxt initial k en t ret lower bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let start:=set_clock k initial in reached QG.entry_call start(Yh guestFn_is_account_alive)en ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->evaluate(Yh guestFn_is_account_alive,en)=(Some(panSem.Return ret),t) ->lower<=clock t ->w2n YG<=w2n bs ->forall key,account_key_phase true en tx key ->Yfn en bs key ->Ya en(strlit "addr")key ->Yam en bs pl rows n bo arr tx log builder msg fence first ->YHz bs pl rows n bo arr tx log builder msg fence first en t.
Proof.
intros D start Visit U P Run Time Sponge key Kp Kb Addr RM.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst initial D)|exact(YQ guestAst _ initial D)]).
pose proof(path_mapped _ _ _ _ M Visit)as Me.
pose proof Run as Whole.
rewrite evaluate_eqn in Run;cbn[Yh body guestFn_is_account_alive evaluate_body]in Run.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A in Run;[|discriminate Run].
destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:L in Run;[|discriminate Run].
destruct(clock en=?0)eqn:Tick in Run;[discriminate Run|apply N.eqb_neq in Tick].
rewrite fix_clock_evaluate in Run.
assert(Enter:QJ.entry_call en(strlit "get_account_optional")[Var Local(strlit "addr")]b ls rt)by(exists vs;auto).
cbn[extra.OPT_MMAP eval]in A;rewrite Addr in A;injection A as<-.
assert(Fn:FLOOKUP Yi(strlit "get_account_optional")=Some([(strlit "addr",One)],(Yh guestFn_get_account_optional,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Me),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Enter with QJ.entry_call _ _ _ _ ?bindings _=>set(x:=set_locals bindings(dec_clock en))in Run end.
assert(At:reached(Yh guestFn_is_account_alive)en(Yh guestFn_get_account_optional)x)by(eapply reached_child;[apply reached_root|cbn[Yh body guestFn_is_account_alive];econstructor;exact Enter]).
lazymatch type of Run with context[evaluate(?b,x)]=>change b with(Yh guestFn_get_account_optional)in Run end.
destruct(evaluate(Yh guestFn_get_account_optional,x))as[[r|]y]eqn:B in Run;[destruct r|];try discriminate Run.
destruct(_&&_)%bool in Run;[|discriminate Run].
assert(Mid:YHz bs pl rows n bo arr tx log builder msg fence first en y).
{ pose proof(YgQ7 bs pl rows n bo arr tx log builder msg fence first en x RM eq_refl)as Ex.
refine(Y4y bs pl rows n bo arr tx log builder msg fence first en x y Ex _).
refine(YgQB bs pl rows n bo arr tx log builder msg fence first(Yh guestFn_is_account_alive)en Me _ x y key _ At(proj1 Ex) (account_key_phase_frame true en x tx key eq_refl Kp) (YiX en x bs key eq_refl Kb)eq_refl B).
intros xx yy rv AtW Rm Read.
pose proof(QY.reached_trans _ _ _ _ _ _ Visit AtW)as Where.
destruct(indexed_witness_nibble_order input ctxt initial k xx D Where)as(bs' &nib&Found&Nib&Before).
pose proof Rm as(hp&old&fresh&warm&H&Al&Hi&BsTx&TxF&Fence&Msg&First&Bs&_).
rewrite Bs in Found;injection Found as<-.
pose proof(Ya8 _ _ _ _ _ _ _ _ AtW Whole Read)as Tl.
destruct(Yyh input ctxt initial k xx yy lower bs hp nib rv D Where U P ltac:(lia)H Al ltac:(lia)Sponge Nib Before Read)as(next&Hn&Aln&Span&BG&TG&Dom&Be&Keep).
exact(YgQ8 bs pl rows n bo arr tx log builder msg fence first xx yy hp Rm(YXr input ctxt initial k xx yy lower bs pl rows n bo arr tx log builder msg fence first nib rv D Where U P ltac:(lia)Rm Sponge Nib Before Read)H Dom Be Keep).
}
lazymatch type of Run with context[evaluate(?q,?st)]=>set(u:=st)in Run;set(tail:=q)in Run end.
destruct(evaluate(tail,u))as[result last]eqn:Rest in Run;injection Run as -> <-.
pose proof(YI _ _ _ _ B Me)as My.
assert(Check:arithmetic_read_only(arithmetic_reader 12)tail=true)by(vm_compute;reflexivity).
pose proof(YdD _(Yb3 12)_ Check u last _(proj1 My)Rest)as Data.
destruct(evaluate_invariants _ _ _ _ Rest)as(Dom&_&Byte&_).
refine(Y4y bs pl rows n bo arr tx log builder msg fence first en y _ Mid _).
pose proof(proj1 Mid)as(hp&_&_&_&Hp&_).
pose proof(YTo y last bs pl rows n bo arr tx log builder msg fence first(proj1 Mid)Data Dom Byte)as Tlast.
lazymatch goal with|- YHz _ _ _ _ _ _ _ _ _ _ _ _ _ ?fin=>refine(Y4y bs pl rows n bo arr tx log builder msg fence first y last fin _(YgQ7 bs pl rows n bo arr tx log builder msg fence first last fin Tlast eq_refl))end.
refine(YgQ8 bs pl rows n bo arr tx log builder msg fence first y _ hp(proj1 Mid)Tlast Hp Dom Byte _).
intros loc _ _;exact(f_equal(fun d=>fst d loc)Data).
Qed.
Import QbI0 Qgo Qa9 Qad.
Theorem YgQE input ctxt initial k en t ret lower bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let start:=set_clock k initial in reached QG.entry_call start(Yh guestFn_is_account_alive)en ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->evaluate(Yh guestFn_is_account_alive,en)=(Some(panSem.Return ret),t) ->lower<=clock t ->w2n YG<=w2n bs ->forall key,Yal bs tx ->w2n Yy<=w2n key ->w2n key+20<=dimword 64 ->Ya en(strlit "addr")key ->Yd7 en bs pl rows n bo arr tx log builder msg fence first ->Yd7 t bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros D start Visit U P Run Time Sponge key Order Hi Fit Addr RM.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst initial D)|exact(YQ guestAst _ initial D)]).
pose proof(path_mapped _ _ _ _ M Visit)as Me.
pose proof Run as Whole.
rewrite evaluate_eqn in Run;cbn[Yh body guestFn_is_account_alive evaluate_body]in Run.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A in Run;[|discriminate Run].
destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:L in Run;[|discriminate Run].
destruct(clock en=?0)eqn:Tick in Run;[discriminate Run|apply N.eqb_neq in Tick].
rewrite fix_clock_evaluate in Run.
assert(Enter:QJ.entry_call en(strlit "get_account_optional")[Var Local(strlit "addr")]b ls rt)by(exists vs;auto).
cbn[extra.OPT_MMAP eval]in A;rewrite Addr in A;injection A as<-.
assert(Fn:FLOOKUP Yi(strlit "get_account_optional")=Some([(strlit "addr",One)],(Yh guestFn_get_account_optional,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Me),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Enter with QJ.entry_call _ _ _ _ ?bindings _=>set(x:=set_locals bindings(dec_clock en))in Run end.
assert(At:reached(Yh guestFn_is_account_alive)en(Yh guestFn_get_account_optional)x)by(eapply reached_child;[apply reached_root|cbn[Yh body guestFn_is_account_alive];econstructor;exact Enter]).
lazymatch type of Run with context[evaluate(?b,x)]=>change b with(Yh guestFn_get_account_optional)in Run end.
destruct(evaluate(Yh guestFn_get_account_optional,x))as[[r|]y]eqn:B in Run;[destruct r|];try discriminate Run.
destruct(_&&_)%bool in Run;[|discriminate Run].
pose proof(Ya8 _ _ _ _ _ _ _ _ At Whole B)as Tl.
pose proof(Yi1 en x bs pl rows n bo arr tx log builder msg fence first RM eq_refl eq_refl eq_refl)as(R&Cache&I).
pose proof(Yfel input ctxt initial k x y _ key lower bs pl rows n bo arr tx log builder msg fence first D(QY.reached_trans _ _ _ _ _ _ Visit At)U P ltac:(lia)Sponge R Cache I Order eq_refl Hi Fit B)as Mid.
lazymatch type of Run with context[evaluate(?q,?st)]=>set(u:=st)in Run;set(tail:=q)in Run end.
destruct(evaluate(tail,u))as[result last]eqn:Rest in Run;injection Run as -> <-.
pose proof(YI _ _ _ _ B Me)as My.
assert(Check:arithmetic_read_only(arithmetic_reader 12)tail=true)by(vm_compute;reflexivity).
pose proof(YdD _(Yb3 12)_ Check u last _(proj1 My)Rest)as Data.
destruct(evaluate_invariants _ _ _ _ Rest)as(Dom&_&Byte&_).
apply(Yi1 y);assumption.
Qed.
End QbYN.
Module QbYO.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QeU QgS Qjc Qas QNz QfX QT Qky Qaa QqO QsY QSG QdD Q3O QQ QWm Qbz Qff QRj QeY QoC QJ QN Qak.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Import ListNotations.
Lemma YgQF {F} (s z o:state 64 F)root stack ev rec tail l bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qas.builder_region)msg fence first a b key bd ls rt v:mapped s ->Yck o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b s ->QJ.entry_call s(strlit "stack_pop")[]bd ls rt ->evaluate(bd,set_locals ls(dec_clock s))=(Some(panSem.Return v),z) ->Yck o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b(set_var key v(set_locals(locals s)z)).
Proof.
intros Ms(N&Ix&LF&LH)Entry Body.
destruct(YaL _ _ _ N)as((Fr&Gap&_) &_).
assert(Se:YcP(strlit "stack_pop")=true)by(vm_compute;reflexivity).
assert(Iz:rj_inv o ev rec tail l bs tx msg fence first z).
{ destruct Ix as(Lx&Cx&Ox).
destruct(YfGy(panLang.DecCall key One(strlit "stack_pop")[]panLang.Skip)s root stack ev rec tail l bs tx msg fence first Ms N(panLang.DecCall key One(strlit "stack_pop")[]panLang.Skip)(strlit "stack_pop")[]Se(conj eq_refl eq_refl)s bd ls rt(Some(panSem.Return v))z(reached_root _ _)(conj Lx Cx)Entry Body Logic.I)as(Lz&Cz).
destruct(YkT(panLang.DecCall key One(strlit "stack_pop")[]panLang.Skip)s o ev rec(panLang.DecCall key One(strlit "stack_pop")[]panLang.Skip)(strlit "stack_pop")[]Ms Fr Gap Se(conj eq_refl eq_refl)s bd ls rt(Some(panSem.Return v))z(reached_root _ _)(conj(proj1 Lx)Ox)Entry Body Logic.I)as(_&Oz).
exact(conj Lz(conj Cz Oz)). }
set(u:=set_var key v(set_locals(locals s)z))in*.
assert(Bind:YyB s u key(strlit "stack_pop")[]).
{ destruct Entry as(vs&A&L&_);exists vs,bd,ls,rt,v,z;split;[exact A|split;[exact L|split;[exact Body|reflexivity]]]. }
assert(Price:YsM(strlit "stack_pop")=Some 1)by(vm_compute;reflexivity).
destruct(YZY s u key(strlit "stack_pop")[]ev rec 1 bs pl rows n bo arr tx log builder msg fence first a b Price Ms Fr LF Bind)as(LFu&_&_).
pose proof(Y16 s u key(strlit "stack_pop")[]ev 1 bs pl rows n bo arr tx log builder msg fence first Price Ms Fr(proj1(proj1 LF))Bind LH)as LHu.
exact(conj N(conj(Yj0 z u o root stack ev rec tail l bs tx msg fence first N eq_refl Iz)(conj LFu LHu))).
Qed.
Lemma YgQG {F} (s z o:state 64 F)root stack ev rec tail l bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qas.builder_region)msg fence first a b key es bd ls rt v:mapped s ->Yck o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b s ->QJ.entry_call s(strlit "to_address_masked")es bd ls rt ->evaluate(bd,set_locals ls(dec_clock s))=(Some(panSem.Return v),z) ->Yck o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b(set_var key v(set_locals(locals s)z)) /\v=ValWord(ev+n2w 240)%w.
Proof.
intros Ms(N&Ix&LF&LH)Entry Body.
destruct(YaL _ _ _ N)as((Fr&Gap&_) &_).
pose proof Entry as(vs&A&L&_).
assert(Fn:FLOOKUP Yi(strlit "to_address_masked")=Some([(strlit "v",Comb[One;One;One;One])],(Yh guestFn_to_address_masked,One)))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Ms)Fn L)as Eb;subst bd.
assert(Ev:FLOOKUP(globals(set_locals ls(dec_clock s)))(strlit "ev")=Some(ValWord ev))by exact(proj1(proj1 LF)).
pose proof(YdEE(set_locals ls(dec_clock s))z ev v Ev Body)as ->.
pose proof Fr as(Pf&Rf&_);change scratchEnd with 2965299200 in Rf.
assert(Roof:w2n ev+260<=dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
destruct(Yxl(set_locals ls(dec_clock s))z ev _(proj1 Ms)Ev Roof Body)as(Gl&Mem).
destruct(evaluate_invariants _ _ _ _ Body)as(D&_&B0&_).
pose proof(Yj0 s(set_locals ls(dec_clock s))o root stack ev rec tail l bs tx msg fence first N eq_refl Ix)as(Lx&Cx&Ox).
assert(Off:forall i,i<=280 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply Yo;change(dimword 64)with 18446744073709551616;lia).
destruct(YfWq(set_locals ls(dec_clock s))z o root stack ev rec tail l bs tx msg fence first N Gl D B0 ltac:(intros x[X|[X|(j&J& ->)]];apply Mem;[left;lia|right;lia|left;rewrite Off by(cbn in J;intuition lia);cbn in J;intuition lia])Lx Cx Ox)as(Lz&Cz&Oz).
assert(Iz:rj_inv o ev rec tail l bs tx msg fence first z)by exact(conj Lz(conj Cz Oz)).
set(u:=set_var key(ValWord(ev+n2w 240)%w)(set_locals(locals s)z))in*.
assert(Bind:YyB s u key(strlit "to_address_masked")es).
{ exists vs,(Yh guestFn_to_address_masked),ls,rt,(ValWord(ev+n2w 240)%w),z;split;[exact A|split;[exact L|split;[exact Body|reflexivity]]]. }
assert(Price:YsM(strlit "to_address_masked")=Some 0)by(vm_compute;reflexivity).
destruct(YZY s u key(strlit "to_address_masked")es ev rec 0 bs pl rows n bo arr tx log builder msg fence first a b Price Ms Fr LF Bind)as(LFu&_&_).
pose proof(Y16 s u key(strlit "to_address_masked")es ev 0 bs pl rows n bo arr tx log builder msg fence first Price Ms Fr(proj1(proj1 LF))Bind LH)as LHu.
split;[|reflexivity].
exact(conj N(conj(Yj0 z u o root stack ev rec tail l bs tx msg fence first N eq_refl Iz)(conj LFu LHu))).
Qed.
Lemma YgQH {F} (s z o:state 64 F)root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b p:Yeh(effect_function YcP 2)p=true ->mapped s ->Yck o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b s ->evaluate(p,s)=(None,z) ->mapped z/\Yck o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b z.
Proof.
intros C M(N&I&LF&LH)E.
destruct(YaL _ _ _ N)as((Fr&_) &_).
pose proof(Yue s z o root stack ev rec tail l bs tx msg fence first p 2 None C M N I E Logic.I)as J.
pose proof(YrM p s z ev rec 2 None bs pl rows n bo arr tx log builder msg fence first C M Fr(conj(proj1 LF)LH)E Logic.I)as K.
pose proof(Ytl p s z ev rec 2 None bs pl rows n bo arr tx log builder msg fence first a b C M Fr LF E Logic.I)as L.
exact(conj(YI _ _ _ _ E M)(conj N(conj J(conj L(proj2 K))))).
Qed.
End QbYO.
Module QbYP.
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
Import Qlk QaD Qjc QLN QbYL QbHy Qas QZ QT QU QCb Qcl Qao QaG QQ Qbz Qbm Qab Qbu Qbk QaK QN Qau QaT Qc2 QiF QbC.
Open Scope N_scope.
Import ListNotations.
Local Opaque Yi guestAst evaluate.
Import extra.
Import alignment.
Definition YgQI {F}(s t:state 64 F)tab addr:Prop:=Yj t=Yj s \/exists en fin rv,Yj en=Yj s/\Yj t=Yj fin/\ Ya en(strlit "t")tab/\Ya en(strlit "key")addr/\Ya en(strlit "value")(n2w 1) /\ evaluate(Yh guestFn_htab_set,en)=(Some(panSem.Return rv),fin).
Lemma YgQJ {F}(s t en fin:state 64 F)tab addr:Yj en=Yj s ->Yj t=Yj fin ->YgQI en fin tab addr ->YgQI s t tab addr.
Proof. unfold YgQI;intros E Fm;rewrite<-E,Fm;trivial. Qed.
Lemma YgQK {F}(s t:state 64 F)ev r addr ret:YH ev ->mapped s ->YF s ev ->Yl s ev 168=Word(Yq r) ->Ya s(strlit "addr")addr ->evaluate(Yh guestFn_warm_address,s)=(Some(panSem.Return ret),t) ->YgQI s t(Yq r)addr.
Proof.
intros Fr M Ev S168 Addr Run.
set(tab:=Yq r)in*.
assert(D:memaddrs s(ev+n2w 168)%w)by(apply(Ycn s ev 168 M Fr);[lia|reflexivity]).
assert(Slot:Yl s ev 168=Word(Y8(memory s)ev 168))by apply Ybt.
assert(Tab:Y8(memory s)ev 168=tab)by(rewrite S168 in Slot;injection Slot as E;exact(eq_sym E)).
change(evaluate(Seq warm_mark(panLang.Return(panLang.Const(n2w 0))),s)=(Some(panSem.Return ret),t))in Run;destruct(YaE warm_mark _ s t ret eq_refl Run)as(mid&Write&End).
assert(EndFrame:Yj t=Yj mid).
{ rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;destruct(_<=?_)in End;injection End as _<-;reflexivity. }
destruct(Ydi s mid None _ _ Write)as(pc&l0&rt&rv&fin& (vals&Read&L&_) &SetCall&Inner&_).
change(extra.OPT_MMAP(eval s)[YgZ 168;Var Local(strlit "addr");panLang.Const(n2w 1)]=Some vals)in Read.
cbn[extra.OPT_MMAP]in Read;rewrite(Ye4 s ev 168(Y8(memory s)ev 168)Ev D(Ybt s ev 168))in Read.
rewrite Tab in Read.
change(eval s(Var Local(strlit "addr")))with(FLOOKUP(locals s)(strlit "addr"))in Read;unfold Ya in Addr;rewrite Addr in Read;injection Read as<-.
assert(Fs:FLOOKUP Yi(strlit "htab_set")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(Yh guestFn_htab_set,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fs in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of SetCall with evaluate(_,?st)=_=>set(en:=st)in*end.
right;exists en,fin,rv;exact(conj eq_refl(conj(eq_trans EndFrame Inner)(conj eq_refl(conj eq_refl(conj eq_refl SetCall))))).
Qed.
Lemma YgQL {F}(s t:state 64 F)ev r addr c ret:YH ev ->mapped s ->YF s ev ->Yl s ev 168=Word(Yq r) ->Ya s(strlit "addr")addr ->Ya s(strlit "c")c ->evaluate(Yh guestFn_warm_after_charge,s)=(Some(panSem.Return ret),t) ->YgQI s t(Yq r)addr.
Proof.
intros Fr M Ev S168 Addr C Run.
change(evaluate(Seq(If YKz Y06 panLang.Skip)(panLang.Return(panLang.Const(n2w 0))),s)=(Some(panSem.Return ret),t))in Run.
destruct(YaE(If YKz Y06 panLang.Skip)_ s t ret eq_refl Run)as(u&Guard&End).
assert(EndFrame:Yj t=Yj u).
{ rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;destruct(_<=?_)in End;injection End as _<-;reflexivity. }
rewrite evaluate_eqn in Guard;cbn[evaluate_body]in Guard.
cbn[YKz eval]in Guard;unfold Ya in C;rewrite C in Guard;cbn[ValWord word_cmp]in Guard.
destruct(bool_decide(c=n2w 3000)).
- change(negb(bool_decide((n2w 1:word 64)=n2w 0)))with true in Guard.
destruct(Ydi s u None _ _ Guard)as(pc&l0&rt&rv&fin& (vals&Read&L&_) &WCall&Inner&_).
cbn[extra.OPT_MMAP eval]in Read;unfold Ya in Addr;rewrite Addr in Read;injection Read as<-.
assert(Fn:FLOOKUP Yi(strlit "warm_address")=Some([(strlit "addr",One)],(Yh guestFn_warm_address,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- _|discriminate L].
lazymatch type of WCall with evaluate(_,?st)=_=>set(en:=st)in*end.
exact(YgQJ s t en fin _ _ eq_refl(eq_trans EndFrame Inner) (YgQK en fin ev r addr rv Fr M Ev S168 eq_refl WCall)).
- change(negb(bool_decide((n2w 0:word 64)=n2w 0)))with false in Guard.
rewrite evaluate_eqn in Guard;cbn[evaluate_body]in Guard;injection Guard as<-;now left.
Qed.
Lemma YgQM {F}(s t o:state 64 F)root stack ev rec tail l bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qas.builder_region)msg fence first a b c ck:mapped s ->Yck o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b s ->Ya s(strlit "addr")(ev+n2w 240)%w ->Ya s ck c ->evaluate(YzK ck,s)=(None,t) ->Yam t bs pl rows n bo arr tx log builder msg fence first ->YfW s t tx msg.
Proof.
intros M(N&Ix&LF&LH)Addr C E Post.
destruct(YaL _ _ _ N)as((Fr&_&_) &_).
pose proof LF as((Act&_) & (hp&old&fresh&warm&Lay) & (fl&Rows) &Links).
pose proof Rows as(TA&_).
assert(S168:Yl s ev 168=Word(Yq a))by(rewrite TA;apply Ybt).
assert(S152:Yl s msg 152=Word(Yq a))by(rewrite TA,(proj1 Links);apply Ybt).
destruct(Ydi s t None _ _ E)as(bd&ls&sh&rv&z& (vals&Read&L&_) &Body&Ft&Loc).
cbn[extra.OPT_MMAP eval]in Read;unfold Ya in Addr,C;rewrite Addr,C in Read;injection Read as<-.
assert(Fn:FLOOKUP Yi(strlit "warm_after_charge")=Some([(strlit "addr",One);(strlit "c",One)],(Yh guestFn_warm_after_charge,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- _|discriminate L].
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in*end.
destruct(YgQJ s t en z _ _ eq_refl Ft(YgQL en z ev a(ev+n2w 240)%w c rv Fr M Act S168 eq_refl eq_refl Body))as[Frame|(entry&fin&ret&Start&End&T&K&V&SetCall)].
- exact(YgV s t tx msg Frame).
- pose proof Lay as(_&_&_&_&_&_&_&_&_&_&_&_&Warm&_).
destruct(Ybq _ _ _ _(Build_record_table 152 20 24 4)Warm(or_introl eq_refl))as(pre&item&rest&Eq& ((_&Slot) &_)).
change(Yl s msg 152=Word(Yq item))in Slot.
rewrite S152 in Slot;injection Slot as Same.
rewrite Same in T.
refine(YgQ4 s t entry fin bs pl rows n bo arr tx log builder msg fence first hp old fresh warm item _ _ ret Lay Post _ M Start End T K V SetCall).
right;left;rewrite Eq;apply in_elt.
Qed.
End QbYP.
Module QbYQ.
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
Import Qjc QLN QbYL QGz QbYP Qas QZ QT QU Qcl Qaa QQ Qbz QkQ QN Qau QbHx QaT QbC Qad QVM Qgo Qay.
Open Scope N_scope.
Import ListNotations.
Local Opaque Yi guestAst evaluate.
Import extra.
Import alignment.
Lemma YgQN {F}(s t o:state 64 F)root stack ev rec tail l bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qas.builder_region)msg fence first a b rv:mapped s ->Yck o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b s ->Ya s(strlit "addr")(ev+n2w 240)%w ->evaluate(Yh guestFn_warm_address,s)=(Some(panSem.Return rv),t) ->Yd7 t bs pl rows n bo arr tx log builder msg fence first/\YfW s t tx msg/\ (forall x,w2n Yy<=w2n x ->memory t x=memory s x).
Proof.
intros M(N&Ix&LF&LH)Addr E.
destruct(YaL _ _ _ N)as((Fr&_&_) &_).
pose proof Fr as(Pf&Rf&_);change scratchEnd with 2965299200 in Rf.
assert(Off:w2n(ev+n2w 240)%w=w2n ev+240)by(apply Yo;change(dimword 64)with 18446744073709551616;lia).
assert(Hi:w2n Yy<=w2n(ev+n2w 240)%w)by(rewrite Off;change(w2n Yy)with scratchStart;lia).
assert(Fit:w2n(ev+n2w 240)%w+20<=dimword 64)by(rewrite Off;change(dimword 64)with 18446744073709551616;lia).
pose proof LF as((Act&_) &RM& (fl&Rows) &Links).
pose proof RM as(hp&old&fresh&warm&Lay).
pose proof Lay as(Hp&Al&Lim&_).
pose proof(YyQ s bs tx hp msg fence first _ ev fl a b RM Hp Rows(proj1 Links)(proj2 Links))as Rows'.
pose proof Rows' as(TA&_&Bytes&_&Row&_&_).
assert(S168:Yl s ev 168=Word(Yq a))by(rewrite TA;apply Ybt).
assert(S152:Yl s msg 152=Word(Yq a))by(rewrite TA,(proj1 Links);apply Ybt).
pose proof(proj2(proj2(proj1 LH)))as Idx.
destruct(YfeE s t o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a hp(ev+n2w 240)%w rv N Fr Ix RM M Act S168 S152 Row Hp Al Lim Bytes Hi Fit Addr Idx E)as(_&Post&It).
pose proof(Yfep s t ev bs pl rows n bo arr tx log builder msg fence first(YD bs)a _ rv Fr RM(proj1(proj2(proj1 LH)))M Act S168 S152 Addr E)as Cache.
refine(conj(conj Post(conj Cache It))(conj _(warm_address_above s t ev a hp _ rv Fr M Act S168 Row Hp Lim Addr E))).
destruct(YgQK s t ev a _ rv Fr M Act S168 Addr E)as[Frame|(entry&fin&ret&Start&End&T&K&V&SetCall)].
- exact(YgV s t tx msg Frame).
- pose proof Lay as(_&_&_&_&_&_&_&_&_&_&_&_&Warm&_).
destruct(Ybq _ _ _ _(Build_record_table 152 20 24 4)Warm(or_introl eq_refl))as(pre&item&rest&Eq& ((_&Slot) &_)).
change(Yl s msg 152=Word(Yq item))in Slot.
rewrite S152 in Slot;injection Slot as Same.
rewrite Same in T.
refine(YgQ4 s t entry fin bs pl rows n bo arr tx log builder msg fence first hp old fresh warm item _ _ ret Lay Post _ M Start End T K V SetCall).
right;left;rewrite Eq;apply in_elt.
Qed.
End QbYQ.
Module QbYR.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QeU Qjc QLN QbYN QAV QbYO QbYQ Qh1 Qey Qcj QfX QT QU Qe0 QCF Qan QaF Qaa QcV QrD QQ QdL Qbz Qff Qac Qai Qkm QeL Qaq QJ Qeh QgT Qab Qaj Qbk QjN QY QN SiteTracker QG Qad.
Import Qgo.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Import ListNotations.
Local Abbreviation opcode:=(Yh guestFn_op_selfdestruct).
Import ListNotations.
Definition YgQO:=Eval cbv[QdL.site Yh guestFn_op_selfdestruct body]in QdL.site[right_seq;nested;nested;nested;nested;right_seq;right_seq]opcode.
Import Qbc QN4 QDD QgY QjF QaG.
Lemma YgQP {F}(m d:state 64 F)ev args:mapped m ->YF m ev ->evaluate(Call(Some(None,None))(strlit "charge_gas")args,m)=(None,d) ->forall x,x<>(ev+n2w 64)%w ->x<>(ev+n2w 184)%w ->memory d x=memory m x.
Proof.
intros M A Pay x H1 H2.
destruct(Ydi m d None _ _ Pay)as(p&ls&rt&v&z&En&Run&Eq&_).
pose proof(QgY.lookup_body _ _ _ _ _ _ _ _ _(proj1 M)En QDD.charge_lookup)as ->.
rewrite(f_equal(@memory 64 _)Eq:memory d=memory z).
exact(proj2(YI6(set_locals ls(dec_clock m))z ev v A Run)x H1 H2).
Qed.
Lemma YgQQ {F} (h x o:state 64 F)root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b site args f:mapped h ->Yck o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b h ->lreach opcode h site x ->YN site f args ->List.In f YOm ->exists d,mapped d/\Yck o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b d/\ Ya d(strlit "beneficiary")(ev+n2w 240)%w/\ (forall loc,w2n loc+8<=scratchStart \/loc=(ev+n2w 112)%w ->memory d loc=memory h loc) /\reached opcode h YgQO d/\lreach YgQO d site x.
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
exists d;refine(conj Md(conj Bd(conj Ad(conj _(conj Path Next))))).
destruct(YaL _ _ _(proj1 B))as((Fr&_) &_).
pose proof Fr as(Pf&Rf&_);change scratchEnd with 2965299200 in Rf.
assert(Es:YF s ev)by exact(proj1(proj1(proj1(proj2(proj2 Bs))))).
assert(Eu:YF u ev)by exact(proj1(proj1(proj1(proj2(proj2 B1))))).
assert(Em:YF m ev)by exact(proj1(proj1(proj1(proj2(proj2 Bm))))).
pose proof(proj2(Y36 s ev(strlit "stack_pop") []1 _ _ _ _ _ eq_refl Ms Fr Es En Call Logic.I))as PopW.
pose proof(proj2(Y36 u ev(strlit "to_address_masked")_ 0 _ _ _ _ _ eq_refl M1 Fr Eu En1 Call1 Logic.I))as MaskW.
assert(Hs:memory s=memory h).
{ lazymatch type of Stat with evaluate(?q,_)=_=>exact(f_equal fst(YdD _(Yb3 8)q ltac:(vm_compute;reflexivity)h s _(proj1 M)Stat))end. }
assert(Hm:memory m=memory y).
{ lazymatch type of Adj with evaluate(?q,_)=_=>exact(f_equal fst(YdD _(Yb3 8)q ltac:(vm_compute;reflexivity)y m _(proj1 My)Adj))end. }
assert(Off:forall i,i<=280 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros;apply Yo;change(dimword 64)with 18446744073709551616;lia).
intros loc KindLoc.
assert(Away:forall i,i=16 \/i=64 \/i=184 ->loc<>(ev+n2w i)%w).
{ intros i I ->;destruct KindLoc as[Low|E];[rewrite Off in Low by lia;lia|apply(f_equal(@w2n 64))in E;rewrite !Off in E by lia;lia]. }
assert(Unt:YNO ev loc).
{ split;[apply Away;tauto|destruct KindLoc as[Low| ->];[lia|rewrite Off by lia;lia]]. }
rewrite(YgQP m d ev _ Mm Em Pay loc(Away 64 ltac:(tauto))(Away 184 ltac:(tauto))),Hm.
change(memory z2 loc=memory h loc);rewrite Mem.
change(memory z1 loc=memory h loc);rewrite(MaskW loc Unt).
change(memory z loc=memory h loc);rewrite(PopW loc Unt),Hs;reflexivity.
Qed.
Lemma destruct_warm_site {F} (h x o:state 64 F)root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b site args:mapped h ->Yck o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b h ->lreach opcode h site x ->YN site(strlit "warm_address")args ->Yck o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b x/\ Ya x(strlit "beneficiary")(ev+n2w 240)%w/\args=[Var Local(strlit "beneficiary")].
Proof.
intros M B At Here.
destruct(YgQQ h x o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b site args _ M B At Here(or_introl eq_refl))as(d&Md&Bd&Ad&Keep&Path&Next).
unfold YgQO in Next.
apply YeE in Next;destruct Next as[[->_]|[Branch|(later&_&No)]];[contradiction| |].
2:{ exfalso;refine(YkU _ _ _ _ _ _ _ No Here);vm_compute;reflexivity. }
apply YE3 in Branch;destruct Branch as[[->_]|(flag&_&Step)];[contradiction|].
destruct(negb _)in Step.
- destruct(call_leaf _ _ _ _ _ Step)as(-> & ->).
exact(conj Bd(conj Ad(eq_sym(proj2 Here)))).
- exfalso;refine(YkU _ _ _ _ _ _ _ Step Here);vm_compute;reflexivity.
Qed.
Lemma YgQR {F} (x o:state 64 F)root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b body ls rt v z:mapped x ->Yck o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b x ->w2n YG<=w2n bs ->Ya x(strlit "beneficiary")(ev+n2w 240)%w ->QJ.entry_call x(strlit "warm_address")[Var Local(strlit "beneficiary")]body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->YgH z/\YfW x z tx msg/\ Yd7 z bs pl rows n bo arr tx log builder msg fence first/\(forall p,w2n Yy<=w2n p ->memory z p=memory x p).
Proof.
intros Mx Bx Floor Addr En Run.
destruct En as(vs&Read&L&_).
cbn[extra.OPT_MMAP eval]in Read;unfold Ya in Addr;rewrite Addr in Read;injection Read as<-.
assert(Fn:FLOOKUP Yi(strlit "warm_address")=Some([(strlit "addr",One)],(Yh guestFn_warm_address,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mx),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- _|discriminate L].
lazymatch type of Run with evaluate(_,?st)=_=>set(y:=st)in*end.
destruct(YgQN y z o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b v Mx(Ygq o x y root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b eq_refl Bx)eq_refl Run)as(R&W&High).
refine(conj _(conj(Yho x y z tx msg(YgV x y tx msg eq_refl)W)(conj R High))).
destruct(proj1 R)as(hp&_&_&_&Hp&Al&Lim&BT&TF&FM&MF&FH&_).
exists hp;split;[exact Hp|split;[change(2701132496<=w2n bs)in Floor;unfold sourceBase;lia|auto]].
Qed.
Lemma YgQS {F} (h x o:state 64 F)root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b site args body ls rt v z:mapped h ->Yck o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b h ->w2n YG<=w2n bs ->lreach opcode h site x ->YN site(strlit "warm_address")args ->QJ.entry_call x(strlit "warm_address")args body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->YgH z/\YfW x z tx msg/\ Yd7 z bs pl rows n bo arr tx log builder msg fence first/\(forall p,w2n Yy<=w2n p ->memory z p=memory x p).
Proof.
intros M B Floor At Here En Run.
destruct(destruct_warm_site h x o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b site args M B At Here)as(Bx&Addr& ->).
exact(YgQR x o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b body ls rt v z(path_mapped _ _ _ _ M(Yaa _ _ _ _ At))Bx Floor Addr En Run).
Qed.
Theorem YgQT {F} main(start s t:state 64 F)root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower:mapped start ->reached main start Yz s ->eval s Yaq=Some(ValWord(n2w 255)) ->Yck s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b s ->w2n YG<=w2n bs ->lower<=clock(snd(evaluate(main,start))) -> (forall h site f args x body ls rt v z,reached main start opcode h ->Yj h=Yj s ->List.In f(List.tl YOm) ->lreach opcode h site x ->YN site f args ->YgH x ->YfW s x tx msg ->QJ.entry_call x f args body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->YgH z/\YfW s z tx msg) ->evaluate(Yz,s)=(None,t) ->YfW s t tx msg.
Proof.
intros M Site Fetch B Floor Time Writers Run.
pose proof B as(N& (X&_) & (Stack&RM&_) &_).
destruct(YaL _ _ _ N)as((Fr&Gap&_) &_).
destruct RM as(hp&_&_&_&Hp&Al&Lim&BT&TF&FM&MF&FH&_).
assert(Range:YgH s).
{ exists hp;split;[exact Hp|split;[change(2701132496<=w2n bs)in Floor;unfold sourceBase;lia|auto]]. }
change(w2n hp<=scratchStart)in Lim.
refine(YgPr main start s t ev rec tx msg lower M Stack Site Fetch Fr Gap(YcS s ev rec(proj1 X))ltac:(lia)ltac:(lia)Range Time _ Run).
intros h site f args x body ls rt v z Hit Eq[<-|Other]At Here Hx Rx En Call Bound.
- destruct(YgQS h x s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b site args body ls rt v z(path_mapped _ _ _ _ M Hit)(Ygq s s h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b Eq B)Floor At Here En Call)as(H&R&_).
exact(conj H(Yho s x z tx msg Rx R)).
- exact(Writers h site f args x body ls rt v z Hit Eq Other At Here Hx Rx En Call Bound).
Qed.
Lemma YVj {F} (h x o:state 64 F)root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b site args:mapped h ->Yck o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b h ->w2n YG<=w2n bs ->lreach opcode h site x ->YN site(strlit "is_account_alive")args ->Yd7 x bs pl rows n bo arr tx log builder msg fence first/\Ya x(strlit "beneficiary")(ev+n2w 240)%w/\args=[Var Local(strlit "beneficiary")].
Proof.
intros M B Floor At Here.
destruct(YgQQ h x o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b site args _ M B At Here(or_intror(or_introl eq_refl)))as(d&Md&Bd&Ad&Keep&Path&Next).
unfold YgQO in Next.
apply YeE in Next;destruct Next as[[->_]|[No|(u&Warm&Later)]];[contradiction| |].
{ exfalso;refine(YkU _ _ _ _ _ _ _ No Here);vm_compute;reflexivity. }
assert(Post:Yd7 u bs pl rows n bo arr tx log builder msg fence first/\Ya u(strlit "beneficiary")(ev+n2w 240)%w).
{ destruct(YdO2 _ _ _ _ Warm)as(flag&_& [(_&Call)|(_& ->)]).
- destruct(Ydi d u None _ _ Call)as(p&ls&rt&v&z&En&Run&Eq&Loc).
destruct(YgQR d o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b p ls rt v z Md Bd Floor Ad En Run)as(_&_&R&_).
split;[apply(Yi1 z);[exact R|exact(f_equal(@Yx _)Eq)|exact(f_equal(@memaddrs 64 _)Eq)|exact(f_equal(@be 64 _)Eq)]|].
unfold Ya;rewrite Loc;exact Ad.
- destruct Bd as(_&_& (_&R&_) &LH).
exact(conj(proj1 LH)Ad). }
apply QrD.lreach_dec in Later;destruct Later as[[->_]|(orig&_&Alive)];[contradiction|].
apply Ygc in Alive;destruct Alive as[[-> ->]|(p&ls&rt&v&z&_&_&_&_&No)].
- destruct Post as(R&Key).
split;[apply(Yi1 u);[exact R|reflexivity|reflexivity|reflexivity]|].
split;[|exact(eq_sym(proj2 Here))].
exact(YfeH u u(strlit "originator") (strlit "beneficiary")orig _ ltac:(discriminate)Key).
- exfalso;refine(YkU _ _ _ _ _ _ _ No Here);vm_compute;reflexivity.
Qed.
Theorem YgQU input ctxt initial k main start s t root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let boot:=set_clock k initial in reached QG.entry_call boot main start ->YB QG.entry_call boot lower ->YA QG.entry_call boot lower ->mapped start ->reached main start Yz s ->eval s Yaq=Some(ValWord(n2w 255)) ->Yck s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b s ->w2n YG<=w2n bs ->lower<=clock(snd(evaluate(main,start))) -> (forall h site f args x body ls rt v z,reached main start opcode h ->Yj h=Yj s ->List.In f(List.tl(List.tl YOm)) ->lreach opcode h site x ->YN site f args ->YgH x ->YfW s x tx msg ->QJ.entry_call x f args body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->YgH z/\YfW s z tx msg) ->evaluate(Yz,s)=(None,t) ->YfW s t tx msg.
Proof.
intros D boot Sys U P M Site Fetch B Floor Time Writers Run.
refine(YgQT main start s t root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower M Site Fetch B Floor Time _ Run).
intros h site f args x body ls rt v z Hit Eq[<-|Other]At Here Hx Rx En Call Bound.
2:{ exact(Writers h site f args x body ls rt v z Hit Eq Other At Here Hx Rx En Call Bound). }
pose proof(path_mapped _ _ _ _ M Hit)as Mh.
destruct(YVj h x s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b site args Mh(Ygq s s h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b Eq B)Floor At Here)as((R&Cache&I) &Addr& ->).
pose proof(Yaa _ _ _ _ At)as Atx.
pose proof(path_mapped _ _ _ _ Mh Atx)as Mx.
pose proof(YeX _ _ _ _ _ _ _ _ _ Atx Here En)as Into.
destruct En as(vs&Read&L&_).
cbn[extra.OPT_MMAP eval]in Read;unfold Ya in Addr;rewrite Addr in Read;injection Read as<-.
assert(Fn:FLOOKUP Yi(strlit "is_account_alive")=Some([(strlit "addr",One)],(Yh guestFn_is_account_alive,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mx),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- _|discriminate L].
lazymatch type of Call with evaluate(_,?st)=_=>set(y:=st)in*end.
pose proof(reached_trans _ _ _ _ _ _ Sys(reached_trans _ _ _ _ _ _ Hit Into))as Visit.
destruct(YaL _ _ _(proj1 B))as(((Pf&Rf&_) &_) &_).
change scratchEnd with 2965299200 in Rf.
assert(Off:w2n(ev+n2w 240)%w=w2n ev+240)by(apply Yo;change(dimword 64)with 18446744073709551616;lia).
assert(Hi:w2n Yy<=w2n(ev+n2w 240)%w)by(rewrite Off;change(w2n Yy)with scratchStart;lia).
assert(Fit:w2n(ev+n2w 240)%w+20<=dimword 64)by(rewrite Off;change(dimword 64)with 18446744073709551616;lia).
destruct(Yd1 x y bs tx eq_refl I)as(Tx&Bl).
destruct(YgQD input ctxt initial k y z v lower bs pl rows n bo arr tx log builder msg fence first D Visit U P Call Bound Floor(ev+n2w 240)%w(or_introl(conj Tx(conj Hi Fit))) (or_introl(conj Bl(conj Hi Fit)))eq_refl(Ycs x y _ _ _ _ _ _ _ _ _ _ _ _ eq_refl R))as(Post&W).
split;[|exact(Yho s x z tx msg Rx(Yho x y z tx msg(YgV x y tx msg eq_refl)W))].
destruct Post as(hp&_&_&_&Hp&Al&Lim&BT&TF&FM&MF&FH&_).
exists hp;split;[exact Hp|split;[change(2701132496<=w2n bs)in Floor;unfold sourceBase;lia|auto]].
Qed.
End QbYR.
Module QbYS.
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
Import Qjc QAV QbYR QbWk Qey QZ QT Qag QU Qck QCF Qan Qaa QaG Qm2 Qgo Qb9H QrD QQ QdL Qbz Qbm Qaq QJ Qab Qaj Qbk QjN QN SiteTracker Qc2 QiF Qad.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation opcode:=(Yh guestFn_op_selfdestruct).
Definition destruct_alive:=Eval cbv[QdL.site YgQO]in QdL.site[right_seq;nested]YgQO.
Lemma YgQV(h x o:S)root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b site args f:mapped h ->Yj h=Yj o ->Yck o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b h ->Yzm o ev msg bs ->w2n YG<=w2n bs ->lreach opcode h site x ->YN site f args ->List.In f(List.tl YOm) ->exists y key,mapped y/\Yd7 y bs pl rows n bo arr tx log builder msg fence first/\ Ya y(strlit "beneficiary")(ev+n2w 240)%w/\Ya y(strlit "originator")key/\ YcG bs key/\reached opcode h destruct_alive y/\lreach destruct_alive y site x.
Proof.
intros M Eq B(pm&key&Ptr&Cell&Key&Loc)Floor At Here In.
destruct(YgQQ h x o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b site args f M B At Here(or_intror In))as(d&Md&Bd&Ad&Keep&Path&Next).
unfold YgQO in Next.
apply YeE in Next;destruct Next as[[->_]|[No|(u&Warm&Later)]];[contradiction| |].
{ exfalso;refine(YkU _ _ _ _ _ _ _ No Here);destruct In as[<-|[<-|[<-|[<-|[<-|[]]]]]];vm_compute;reflexivity. }
pose proof(YI _ _ _ _ Warm Md)as Mu.
pose proof Bd as(N& (_&_&Obs) & ((Act&_) &R&_) &LH).
destruct(YaL _ _ _ N)as((Fr&Gap&_) &_).
assert(Eu:YF u ev).
{ unfold YF in*.
lazymatch type of Warm with evaluate(?q,_)=_=>rewrite(Yap _ _(proj1 active_writer_table)(q,d)(proj1 Md)eq_refl None u Warm);exact Act end. }
assert(Post:Yd7 u bs pl rows n bo arr tx log builder msg fence first/\ Ya u(strlit "beneficiary")(ev+n2w 240)%w/\Yl u msg 32=Yl d msg 32/\ (forall p,w2n Yy<=w2n p ->memory u p=memory d p)).
{ destruct(YdO2 _ _ _ _ Warm)as(flag&_& [(_&Call)|(_& ->)]).
- destruct(Ydi d u None _ _ Call)as(p&ls&rt&v&z&En&Run&End&Locals).
destruct(YgQR d o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b p ls rt v z Md Bd Floor Ad En Run)as(_&W&J&High).
split;[apply(Yi1 z);[exact J|exact(f_equal(@Yx _)End)|exact(f_equal(@memaddrs 64 _)End)|exact(f_equal(@be 64 _)End)]|].
split;[unfold Ya;rewrite Locals;exact Ad|].
unfold Yl;rewrite(f_equal(@memory 64 _)End:memory u=memory z);exact(conj(proj1 W)High).
- exact(conj(proj1 LH)(conj Ad(conj eq_refl(fun _ _=>eq_refl)))). }
destruct Post as(J&Au&Msg&High).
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
refine(conj _(conj _(conj Key(conj _ Alive)))).
3:{ unfold YgQO in Path.
lazymatch type of Path with reached _ _(Seq ?q(Dec ?name ?sh ?e ?tl))_=>pose proof(reached_child _ _ _ _ _ _ Path(seq_right_run _ _ _ _ Warm))as Next;exact(reached_child _ _ _ _ _ _ Next(dec_run name sh e tl u _ LoadOrig eq_refl))end. }
- exact(YfeH u u(strlit "originator") (strlit "beneficiary") (ValWord key)_ ltac:(discriminate)Au).
- exact(YfeG u u _ _).
Qed.
End QbYS.
Module QbYT.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QjI Qxx QeF QaD QajF QT QU QbI0 Qan Q7s Qah QR0 QRg Q1u QajJ QTC Qgo QtD QQ QbM Qa9 QQf QbPQ Qac Qai Qj9 QJ QajH Qeh QgT Qab Qbk QY Qbi QaK QN QG Qay QaT Qae Qbs.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Theorem YgQW input ctxt s0 k st last lower bs pl rows n bo arr tx log builder msg fence first buf target rv:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start block_lookup_tail st ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->let R:=fun u=>Yam u bs pl rows n bo arr tx log builder msg fence first in R st ->Y1T st tx ->YZQ st bs target ->Ygb st tx buf ->w2n bs<=w2n buf ->w2n YG<=w2n bs ->Ya st(strlit "addr")target ->evaluate(block_lookup_tail,st)=(Some(panSem.Return rv),last) ->lower<=clock last ->R last/\Ygb last tx buf/\Yb2 last bs tx.
Proof.
intros D start At0 U P R Tables Acc Block Cache Low Floor Addr Run Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M At0)as Ms.
destruct(Yqm _ _ st last target rv(reached_root block_lookup_tail st) (proj1 Ms)Addr Run)as[Eq|(en&fin&before&done_&v&AtMark&Entry&Key&Mark&Next&_&AtW&Read&Exit)].
- split;[eapply Ycs;[exact Eq|exact Tables]|exact(conj(YjJ st last _ _ Eq Cache)(Yd1 st last _ _ Eq(conj Acc(Ydbm st bs target Block))))].
- pose proof(Ycs st en _ _ _ _ _ _ _ _ _ _ _ _ Entry Tables)as Re.
assert(Me:mapped en)by(change(mapped(Yj en));rewrite Entry;exact Ms).
destruct(Ydbk en fin bs pl rows n bo arr tx log builder msg fence first target v Re(YEZ st en bs target Entry Block)Me Key Mark)as(Rf&Bf).
pose proof(Ydbf en fin bs pl rows n bo arr tx log builder msg fence first v Re(Y43 st en tx Entry Acc)Me Mark)as Af.
pose proof(Yda0 en fin bs pl rows n bo arr tx log builder msg fence first buf v Re(YjJ st en _ _ Entry Cache)Me Mark)as Cf.
pose proof(Ya8 _ _ _ _ _ _ _ _ AtW Run Read)as End.
destruct(Yfej input ctxt s0 k before done_ lower bs pl rows n bo arr tx log builder msg fence first buf rv D(QY.reached_trans _ _ _ _ _ _ At0 AtW)U P(Ycs fin before _ _ _ _ _ _ _ _ _ _ _ _ Next Rf)(Yd1 fin before _ _ Next(conj Af Bf))(YjJ fin before _ _ Next Cf)Low Floor Read ltac:(lia))as(Rw&Cw&Iw).
split;[eapply Ycs;[exact Exit|exact Rw]|exact(conj(YjJ done_ last _ _ Exit Cw)(Yd1 done_ last _ _ Exit Iw))].
Qed.
  Theorem YgQX input ctxt s0 k ex result rv target lower bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_get_account_optional)ex ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->lower<=clock result ->w2n YG<=w2n bs ->let buf:=YD bs in Yam ex bs pl rows n bo arr tx log builder msg fence first ->Ygb ex tx buf ->Ydae true ex tx target ->YZQ ex bs target ->Yal bs tx ->Ya ex(strlit "addr")target ->evaluate(Yh guestFn_get_account_optional,ex)=(Some(panSem.Return rv),result) ->Yam result bs pl rows n bo arr tx log builder msg fence first/\Ygb result tx buf/\Yb2 result bs tx.
Proof.
intros D start At U P Time Floor buf Tables C A B Order Addr Run.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions(set_structs ctxt(sourceInitialState input))guestAst s0 D)|exact(Qah.YQ guestAst(set_structs ctxt(sourceInitialState input))s0 D)]).
pose proof(path_mapped _ _ _ _ M At)as Me.
pose proof Run as Run1;rewrite(proj1 installed_account_marks)in Run1.
destruct(YaE(Yec 8 "addr")_ ex result rv eq_refl Run1)as(after&Mark&Tail).
assert(AtA:reached QG.entry_call start(YnI(Yh guestFn_get_account_optional))after).
{ eapply reached_child;[exact At|rewrite(proj1 installed_account_marks)at 2;exact(seq_right_run _ _ _ _ Mark)]. }
assert(After:reached(Yh guestFn_get_account_optional)ex(YnI(Yh guestFn_get_account_optional))after).
{ eapply reached_child;[exact(reached_root _ _)|rewrite(proj1 installed_account_marks)at 2;exact(seq_right_run _ _ _ _ Mark)]. }
set(mark:=ex).
assert(Entry:Yj mark=Yj ex)by reflexivity.
assert(Ca:Ygb after tx buf).
{ exact(Y42 mark after bs pl rows n bo arr tx log builder msg fence first buf(Build_record_table 8 20 24 32)"addr" target Tables C(or_introl eq_refl)eq_refl Me Addr Mark). }
assert(Ex:mapped ex)by exact Me.
assert(Mm:mapped mark)by(change(mapped(Yj mark));rewrite Entry;exact Me).
destruct(Ydaf true mark after bs pl rows n bo arr tx log builder msg fence first target(Ycs ex mark _ _ _ _ _ _ _ _ _ _ _ _ Entry Tables)(YLL true ex mark tx target Entry A)Mm Addr Mark)as(Ra&Aa).
pose proof(Ydab mark after bs pl rows n bo arr tx log builder msg fence first(Build_record_table 8 20 24 32) "addr" target(Ycs ex mark _ _ _ _ _ _ _ _ _ _ _ _ Entry Tables)(YEZ ex mark _ _ Entry B)(or_introl eq_refl)Mm Addr Mark)as Ba.
pose proof(path_mapped _ _ _ _ Me After)as Ma.
assert(Ka:Ya after(strlit "addr")target)by(destruct(Ydi mark after None _ _ Mark)as(pc&ls&sh&v&fin&En&Ev&Eq&Names);unfold Ya;rewrite Names;exact Addr).
destruct(Yzc _ _ after result target rv After(proj1 Ma)Ka Tail)as[Hit|(m&z&last&v&K2&Fm&Write&Where&Read&Final)].
- split;[eapply Ycs;[exact Hit|exact Ra]|exact(conj(YjJ after result _ _ Hit Ca)(Yd1 after result _ _ Hit(conj(Ydbl false after tx target Aa)(Ydbm after bs target Ba))))].
- assert(M2:mapped m)by(change(mapped(Yj m));rewrite Fm;exact Ma).
pose proof(Ycs after m _ _ _ _ _ _ _ _ _ _ _ _ Fm Ra)as Rm.
destruct(Ydaf false m z bs pl rows n bo arr tx log builder msg fence first target Rm(YLL false after m tx target Fm Aa)M2 K2 Write)as(Rz&Az).
pose proof(Y42 m z bs pl rows n bo arr tx log builder msg fence first buf(Build_record_table 8 20 24 32) "addr" target Rm(YjJ after m _ _ Fm Ca) (or_introl eq_refl)eq_refl M2 K2 Write)as Cz.
assert(K3:Ya z(strlit "addr")target)by(destruct(Ydi m z None _ _ Write)as(pc&ls&sh&w&fin&En&Ev&Eq&Names);unfold Ya;rewrite Names;exact K2).
pose proof(Ydab m z bs pl rows n bo arr tx log builder msg fence first(Build_record_table 8 20 24 32) "addr" target Rm(YEZ after m _ _ Fm Ba)(or_introl eq_refl)M2 K2 Write)as Bz.
pose proof(Ya8 _ _ _ _ _ _ _ _ Where Run Read)as Ck.
assert(TimeIn:lower<=clock last)by lia.
destruct(YgQW input ctxt s0 k z last lower bs pl rows n bo arr tx log builder msg fence first buf target v D(QY.reached_trans _ _ _ _ _ _ At Where)U P Rz Az Bz Cz ltac:(unfold buf;pose proof(proj1 Order);lia)Floor K3 Read TimeIn)as(Rf&Cf&Ifin).
split;[eapply Ycs;[exact Final|exact Rf]|exact(conj(YjJ last result _ _ Final Cf)(Yd1 last result _ _ Final Ifin))].
Qed.
  Theorem Y5D input ctxt s0 k s t ret target lower bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_get_account)s ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->lower<=clock t ->w2n YG<=w2n bs ->let buf:=YD bs in Yam s bs pl rows n bo arr tx log builder msg fence first ->Ygb s tx buf ->Yb2 s bs tx ->Yal bs tx ->Ya s(strlit "addr")target ->Yem s bs tx target ->evaluate(Yh guestFn_get_account,s)=(Some(panSem.Return ret),t) ->Yam t bs pl rows n bo arr tx log builder msg fence first/\Ygb t tx buf/\Yb2 t bs tx.
Proof.
intros D start At U P Time Sponge buf Tables C Idx Order Addr Mode Run.
set(R:=fun u:state 64 HostMemory.HostMemory=>Yam u bs pl rows n bo arr tx log builder msg fence first/\Ygb u tx buf/\Yb2 u bs tx).
change(R t).
refine(YNW input ctxt s0 k(Yh guestFn_get_account)s s t ret R D At(reached_root _ _)(conj Tables(conj C Idx))_ _ _ _ Run).
- intros u v E(Ru&Cu&Iu);split;[exact(Ycs u v _ _ _ _ _ _ _ _ _ _ _ _ E Ru)|split;[exact(YjJ u v _ _ E Cu)|exact(Yd1 u v _ _ E Iu)]].
- intros u(Ru&_&_).
pose proof Ru as(hp&old&fresh&warm&H&Al&Lim&BsFit&TxFit&Fence&Msg&First&_).
exists hp;split;[exact H|split;[exact Al|split;[lia|exact Lim]]].
- intros u v hp next(Ru&Cu&Iu)HF.
pose proof Ru as(h0&old&fresh&warm&H0&Al&Lim&BsFit&TxFit&Fence&Msg&First&_).
pose proof(table_heap_before _ _ _ _ HF)as Hb.
unfold Yn in H0,Hb;rewrite Hb in H0;injection H0 as<-.
split;[exact(YJu u v _ _ _ _ _ _ _ _ _ _ _ _ hp next Ru HF)|split].
+exact(Yda4 u v hp next tx buf Cu Hb(table_heap_after _ _ _ _ HF)(proj1(table_heap_span _ _ _ _ HF))ltac:(lia) (table_memory_domain _ _ _ _ HF)(table_byte_order _ _ _ _ HF)(table_older_words _ _ _ _ HF)).
+exact(Ydbi u v bs pl rows n bo arr tx log builder msg fence first hp next Ru Iu Hb(table_heap_after _ _ _ _ HF)(proj1(table_heap_span _ _ _ _ HF)) (table_memory_domain _ _ _ _ HF)(table_byte_order _ _ _ _ HF)(fun a _ Ha=>table_older_words _ _ _ _ HF a Ha)).
- intros en last v Reach Eq AddrP(Re&Ce&Ie)OptRun.
pose proof(Ya8 _ _ _ _ _ _ _ _ Reach Run OptRun)as Ck.
destruct Mode as[(High&Fit)|(A&B)].
2:{ exact(YgQX input ctxt s0 k en last v target lower bs pl rows n bo arr tx log builder msg fence first D(QY.reached_trans _ _ _ _ _ _ At Reach)U P ltac:(lia)Sponge Re Ce(YLL true s en tx target Eq A)(YEZ s en bs target Eq B)Order(AddrP target Addr)OptRun). }
exact(Yfel input ctxt s0 k en last v target lower bs pl rows n bo arr tx log builder msg fence first D(QY.reached_trans _ _ _ _ _ _ At Reach)U P ltac:(lia)Sponge Re Ce Ie Order(AddrP target Addr)High Fit OptRun).
Qed.
End QbYT.
Module QbYU.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QaC Qro QZ Qlc QT QU Qaa QQ Qcy QsM Qbi QaK QN Qat Qau QrE QaT Qae QdJ QbC Qkh Qa0 Qfk QDq.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import lemmas.
Import panLang.
Import Parameters.
Import alignment.
Import Qbl Qb3S Qb51.
Definition YgQY {F}(s:state 64 F)bs tx tab:Prop:=Yl s bs 72=Word tab \/Yl s tx 8=Word tab \/Yl s tx 40=Word tab.
Lemma YgQZ {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first tab key value ret:Yam s bs pl rows n bo arr tx log builder msg fence first ->Yb7 s tx ->Ygm s tx ->YgQY s bs tx tab ->mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->Yl t msg 32=Yl s msg 32/\ (forall a,scratchStart<=w2n a ->memory t a=memory s a) /\ Yb7 t tx/\Ygm t tx.
Proof.
intros Tables Order(St&Cr)Field M T K V Run.
pose proof Tables as(hp&old&fresh&warm&H&Al&Lim&BsLo&TxLo&Fence&Msg&Hi&BG&TG&Block&Tx&Warm&Group&ND&Bounds).
assert(Pick:exists r,List.In r((old++fresh)++warm) /\Yq r=tab/\ (List.In r old \/exists spec,List.In spec tx_rows/\(record_offset spec=8 \/record_offset spec=40) /\ Yl s tx(record_offset spec)=Word(Yq r))).
{ destruct Field as[B|T0].
- destruct(Ybq s bs(block_rows++[YaJ])old YaJ Block ltac:(apply in_or_app;right;cbn;auto))as(p&r&z&Eq& ((_&Sc) &_)).
assert(In:List.In r old)by(rewrite Eq;apply in_elt).
exists r;split;[apply in_or_app;left;apply in_or_app;auto|].
change(Yl s bs 72=Word(Yq r))in Sc;split;[congruence|auto].
- assert(Spec:exists spec,List.In spec tx_rows/\(record_offset spec=8 \/record_offset spec=40) /\Yl s tx(record_offset spec)=Word tab).
{ destruct T0 as[A|A];[exists(Build_record_table 8 20 24 32)|exists(Build_record_table 40 52 56 8)];cbn[tx_rows List.In record_offset];auto 10. }
destruct Spec as(spec&I&Off&Cell).
destruct(Ybq s tx tx_rows fresh spec Tx I)as(p&r&z&Eq& ((_&Sc) &_)).
exists r;split;[apply in_or_app;left;apply in_or_app;right;rewrite Eq;apply in_elt|].
split;[congruence|right;exists spec;auto]. }
destruct Pick as(r&Ir& <- &Place).
destruct(proj1 Group r Ir)as(Ready&Away).
destruct(YpX s t hp ret M H Al Lim Run)as(_&stop&Hp&Ast&Span).
pose proof(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
pose proof(Yla s t hp r key value ret Ready H Lim M T K V Run)as W.
assert(Record:forall base len off,YS bs pl rows n bo arr tx log builder fence first base len ->off+8<=len ->Yl t base off=Yl s base off).
{ intros base len off Own Fit;destruct(Bounds base len Own)as(L&Le&End);unfold Yl.
apply(W base len _ L Le End(proj1(YfK _ _)Away base len Own));unfold YC;rewrite Yo by(pose proof(w2n_lt hp);lia);lia. }
split.
{ assert(Own:YS bs pl rows n bo arr tx log builder fence first fence(w2n first-w2n fence))by(right;split;reflexivity).
destruct(Bounds _ _ Own)as(L&Le&End).
unfold Yl;apply(W _ _ _ L Le End(proj1(YfK _ _)Away _ _ Own)).
unfold YC;rewrite Yo by(pose proof(w2n_lt hp);lia);lia. }
split;[exact(YM2 s t hp r key value ret Ready H Lim M T K V Run)|].
assert(Fit:forall spec,List.In spec tx_rows ->record_offset spec+8<=72).
{ cbn[tx_rows List.In];intros spec[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]]];vm_compute;discriminate. }
assert(Cells:forall spec,List.In spec tx_rows ->Yl t tx(record_offset spec)=Yl s tx(record_offset spec)).
{ intros spec In;apply(Record tx 72);[left;right;auto|exact(Fit spec In)]. }
split;[exact(Yih s t tx Order Cells)|].
assert(Keep:forall spec,List.In spec tx_rows ->(record_offset spec=24 \/record_offset spec=56) ->Ygy s tx spec ->Ygy t tx spec).
{ intros spec Member Offset(cap&q&P&Slot&Row).
unfold Yn in P,H;rewrite H in P;injection P as<-.
exists stop,q;split;[exact Hp|split;[rewrite Cells by exact Member;exact Slot|]].
apply(Yrw t hp stop q(proj1 Span)).
apply(YeU s t hp q Row Dom Byte).
intros b len a Seg C.
destruct(Ybq s tx tx_rows fresh spec Tx Member)as(p&actual&z&Eq& ((_&Sc) &_&_)).
assert(InFresh:List.In actual fresh)by(rewrite Eq;apply in_elt).
assert(Iq:List.In actual((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;auto).
assert(q=actual)by(apply(Ya9 s hp hp q actual(proj1 Row)(proj1(proj1 Group actual Iq)));congruence).
subst actual.
assert(Apart:Yav(YV q)r).
{ destruct Place as[Old|(tag&Tag&Off&FieldR)].
- apply(proj2 Group r q Ir Iq);intro Same.
rewrite !map_app in ND;apply NoDup_app_remove_r in ND.
apply(YesP _ _(Yq r)ND);[apply in_map;exact Old|rewrite Same;apply in_map;exact InFresh].
- refine(Yemf s bs pl rows n bo arr tx log builder msg fence first hp tag spec r q Tables H Tag Member _ FieldR Ready Slot(proj1 Row)).
intros ->;lia. }
pose proof Row as((Base&Wi&Str&Rep) &_);destruct(YcI s hp _ _ _ _ Rep Base Str b len Seg)as(L&N&End).
exact(W b len a L N End(proj1(YfK _ _)Apart b len Seg)C).
}
split;[refine(Keep _ _ _ St)|refine(Keep _ _ _ Cr)];cbn[tx_rows List.In record_offset];auto 10.
Qed.
End QbYU.
Module QbYV.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import panLang.
Import QeF QhV Qbc QaD QT QU Qbe Qec Qbj QQu QaE QtD QQ QcU Qax Qac QbL Qaj Q9V Q6t QaK QN Qay QaT Qae Qak Qa0 Qad.
Open Scope N_scope.
Import extra.
Local Opaque evaluate Yi guestAst.
Import Qau QbYU Qro QZ Qaa Q3H Qaiq QP5 QdJ Qkh.
Definition YgQa {F}(x y:state 64 F)tx msg:Prop:=Yl y msg 32=Yl x msg 32/\Yb7 y tx/\Ygm y tx.
Lemma YgQb {F}(x y z:state 64 F)tx msg:YgQa x y tx msg ->Yx z=Yx y ->memaddrs z=memaddrs y ->be z=be y ->YgQa x z tx msg.
Proof.
intros(E&Order&St&Cr)Data D B.
pose proof(f_equal fst Data:memory z=memory y)as W.
split;[unfold Yl;rewrite W;exact E|split].
- unfold Yb7,Yl;rewrite W;exact Order.
- split;[eapply YCw;[| | |exact St]|eapply YCw;[| | |exact Cr]];assumption.
Qed.
Theorem YgQc {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first ret:let buf:=YD bs in Yam s bs pl rows n bo arr tx log builder msg fence first ->Ygb s tx buf ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n log ->w2n log+YP<=w2n tx ->mapped s ->FLOOKUP(globals s)(strlit "sk_buf")=Some(ValWord buf) ->evaluate(Yh guestFn_get_code,s)=(Some(panSem.Return ret),t) ->Yb7 s tx ->Ygm s tx ->YgQa s t tx msg.
Proof.
intros buf Prefix Cache Lo Hi After M Buf Run Order Links.
assert(Floor:w2n buf+64<=w2n tx)by lia.
assert(BeforeLog:w2n bs+80<=w2n log)by lia.
pose proof Prefix as(hp&_&_&_&Ptr&Al&Lim&BsFit&TxFit&Fence&Msg&First&_).
destruct(YPW _(Yb3 8)_ _ _(proj1 get_code_read_prefix)s t ret(proj1 M)Run)as[Data|(en&last&At&Body&Before&Final)].
- pose proof(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
exact(YgQb s s t tx msg(conj eq_refl(conj Order Links))Data D B).
- pose proof(path_mapped _ _ _ _ M At)as Me.
assert(Ge:globals en=globals s)by exact(f_equal snd Before).
assert(De:memaddrs en=memaddrs s)by(rewrite(proj2 Me);exact(eq_sym(proj2 M))).
assert(Be:be en=be s)by exact(reached_byte_order _ _ _ _ At).
pose proof(YTo s en _ _ _ _ _ _ _ _ _ _ _ _ Prefix Before De Be)as Pre.
assert(Ce:Ygb en tx buf)by(apply(Yxa s en _ _ Cache Ge);[exact De|exact Be|exact(f_equal fst Before)]).
rewrite(proj1 code_insert_suffix)in Body.
destruct(Ybc _ _ _ _ _ _ _ _ Body)as(vs&b&ls&rt&val&z&last' &A&L&Make&Tail&Close).
destruct(YfD val(YpG _ _ _ _ _ _ _ _ _ _ _ _ _ Body A L Make))as[key ->].
assert(Fn:FLOOKUP Yi(strlit "sk_make")=Some([(strlit "addr",One);(strlit "key",One)],(Yh guestFn_sk_make,One)))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Me)Fn L)as ->.
lazymatch type of Make with evaluate(_,?st)=_=>set(entry:=st)in*end.
assert(Sk:FLOOKUP(globals entry)(strlit "sk_buf")=Some(ValWord buf))by(change(FLOOKUP(globals en)(strlit "sk_buf")=Some(ValWord buf));rewrite Ge;exact Buf).
pose proof(YRb entry z buf(ValWord key)(proj1 Me)Sk ltac:(pose proof(w2n_lt Yy);lia)Make)as Id;assert(EqualKey:key=buf)by(now injection Id).
destruct(YjT entry z buf(ValWord key)(proj1 Me)Sk ltac:(pose proof(w2n_lt Yy);lia)Make)as(Gz&Around).
pose proof(YTo en entry _ _ _ _ _ _ _ _ _ _ _ _ Pre eq_refl eq_refl eq_refl)as Re.
destruct(evaluate_invariants _ _ _ _ Make)as(Dz&_&Bz&_).
pose proof(YdZw entry z _ _ _ _ _ _ _ _ _ _ _ _ Re Lo Floor Gz Dz Bz Around)as Ck.
destruct(YgQb s s entry tx msg(conj eq_refl(conj Order Links))Before De Be)as(MsgE&Oe&St&Cr).
assert(He:Yn entry hp)by(unfold Yn;change(FLOOKUP(globals en)(strlit "heap_ptr")=Some(ValWord hp));rewrite Ge;exact Ptr).
assert(Hz:Yn z hp)by(unfold Yn;rewrite Gz;exact He).
destruct(YVN entry z bs pl rows n bo arr tx log builder msg fence first hp hp buf 64 Re He Hz(N.le_refl _) (or_introl(active_key_region _ _ _ _ _ _ _ _ _))Floor Dz Bz ltac:(intros a _ Out;apply Around;lia))as(Cells&Transfer).
assert(Z:YgQa s z tx msg).
{ split;[unfold Yl;rewrite Around;[exact MsgE|right;rewrite Yo by(pose proof(w2n_lt hp);lia);lia]|split].
- apply(Yih entry z tx Oe);intros spec Member;apply Cells.
cbn[tx_rows List.In]in Member;destruct Member as[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]]];vm_compute;discriminate.
- split;[refine(Transfer _ _ St)|refine(Transfer _ _ Cr)];cbn[tx_rows List.In];auto 10. }
assert(Centry:Ygb entry tx buf)by(exact(Yxa en entry _ _ Ce eq_refl eq_refl eq_refl eq_refl)).
pose proof(YdZx entry z tx buf Centry Floor ltac:(pose proof(w2n_lt hp);lia)Gz(proj1(evaluate_invariants _ _ _ _ Make))(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Make))))Around)as Cz.
lazymatch type of Tail with evaluate(_,?bound)=_=>set(u:=bound)in*end.
destruct(YaE(Yec 40 "k")_ _ _ _ eq_refl Tail)as(mid&Write&Last).
assert(Mu:mapped u)by exact(YI _ _ _ _ Make Me).
assert(Key:Ya u(strlit "k")buf)by(rewrite<-EqualKey;unfold u;apply YaT).
pose proof(YI _ _ _ _ Write Mu)as Mm;pose proof(YI _ _ _ _ Run M)as Mt.
pose proof(YdD _(Yb3 8)YI0(proj2 code_insert_suffix)_ _ _(proj1 Mm)Last)as LastData.
assert(All:Yx t=Yx mid)by(rewrite Final,Close;exact LastData).
assert(Cu:Ygb u tx buf)by(exact(Yxa z u _ _ Cz eq_refl eq_refl eq_refl eq_refl)).
destruct Cu as(h&item&P&Slot&Row&Size&Older).
pose proof(YTo z u _ _ _ _ _ _ _ _ _ _ _ _ Ck eq_refl eq_refl eq_refl)as Ru.
pose proof Ru as(_&_&_&_&_&_&_&_&_&_&_&_&_&Ts&_).
destruct(Yl4 u mid 40 "k" tx _ buf(proj1 Mu)Ts Slot Key Write)as(e&f&v&T&K&V&E&Call&Fm).
assert(Me0:mapped e)by(unfold mapped;rewrite(f_equal code E:code e=code u),(f_equal memaddrs E:memaddrs e=memaddrs u);exact Mu).
pose proof(YTo u e _ _ _ _ _ _ _ _ _ _ _ _ Ru(f_equal(@Yx F)E)(f_equal(@memaddrs 64 _)E)(f_equal(@be 64 _)E))as R0.
destruct(YgQb s z e tx msg Z(f_equal(@Yx F)E)(f_equal(@memaddrs 64 _)E)(f_equal(@be 64 _)E))as(M0&O0&L0).
assert(Slot0:YgQY e bs tx(Yq item)).
{ right;right;unfold Yl;rewrite(f_equal memory E:memory e=memory u);exact(proj2 Slot). }
destruct(YgQZ e f _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ R0 O0 L0 Slot0 Me0 T K V Call)as(W&_&Rest).
pose proof(YgQb s f mid tx msg(conj(eq_trans W M0)Rest) (f_equal(@Yx F)Fm)(f_equal(@memaddrs 64 _)Fm)(f_equal(@be 64 _)Fm))as Imid.
assert(D:memaddrs t=memaddrs mid)by(rewrite(proj2 Mt);exact(eq_sym(proj2 Mm))).
assert(B:be t=be mid).
{ rewrite(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Run)))),(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Write)))).
change(be s=be z);rewrite(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Make))));exact(eq_sym(reached_byte_order _ _ _ _ At)). }
exact(YgQb s mid t tx msg Imid All D B).
Qed.
End QbYV.
Module QbYW.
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
Import QeF QaC Qas QZ QT QU Qv8 Qaa QQ Qn9 QgT Qab QaK QN Qat QaT Qae Qbi Qaj QbYV QbYU Qro Qbl QqS Qb9F Qcy Qau QbC Qkh QdJ Qa0 Qfk QcN.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Section Effects.
Context {F:Type}.
Variables bs pl rows n bo arr tx log:word 64.
Variable builder:Qas.builder_region.
Variables msg fence first:word 64.
Local Abbreviation RM:=(fun x:state 64 F=>Yam x bs pl rows n bo arr tx log builder msg fence first).
Local Abbreviation owns:=(YS bs pl rows n bo arr tx log builder fence first).
Definition YgQd(s t:state 64 F):Prop:=RM t/\(Yb7 s tx ->Ygm s tx ->YgQa s t tx msg).
Lemma paid_trans(s u t:state 64 F):YgQd s u ->YgQd u t ->YgQd s t.
Proof.
intros(_&A)(T&B);split;[exact T|intros O L].
destruct(A O L)as(W&Ou&Lu);destruct(B Ou Lu)as(V&Rest);exact(conj(eq_trans V W)Rest).
Qed.
Lemma paid_frame(s t:state 64 F):RM s ->Yj t=Yj s ->YgQd s t.
Proof.
intros R E;split;[exact(Ycs s t _ _ _ _ _ _ _ _ _ _ _ _ E R)|].
intros O L;exact(YgQb s s t tx msg(conj eq_refl(conj O L)) (f_equal(@Yx F)E)(f_equal(@memaddrs 64 F)E)(f_equal(@be 64 F)E)).
Qed.
Lemma YgQe(s t:state 64 F)hp:RM s ->RM t ->Yn s hp ->memaddrs t=memaddrs s ->be t=be s -> (forall a,w2n bs<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a) ->YgQd s t.
Proof.
intros R T H D B Keep;split;[exact T|intros Order(St&Cr)].
destruct R as(q&old&fresh&warm&P&_&_&A&C&E&G&J&_&_&_&Tx&_&Group&_).
pose proof(Ydf s hp q H P)as Eq;subst q.
destruct T as(stop&os&fs&ws&Pt&_&_&_&_&_&_&_&_&_&_&Tt&_&Gt&_).
assert(Cells:forall off,off+8<=72 ->Yl t tx off=Yl s tx off).
{ intros off Fit;unfold Yl;apply Keep;rewrite Yo by(pose proof(w2n_lt hp);lia);lia. }
split;[unfold Yl;apply Keep;rewrite Yo by(pose proof(w2n_lt hp);lia);lia|].
assert(Fit:forall spec,List.In spec tx_rows ->record_offset spec+8<=72).
{ cbn[tx_rows List.In];intros spec[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]]];vm_compute;discriminate. }
split;[apply(Yih s t tx Order);intros spec I;exact(Cells _(Fit spec I))|].
assert(Transfer:forall spec,List.In spec tx_rows ->Ygy s tx spec ->Ygy t tx spec).
{ intros spec I(h&r&Ph&Slot&Tr).
pose proof(Ydf s hp h H Ph)as Eq;subst h.
assert(SlotT:Yl t tx(record_offset spec)=Word(Yq r))by(now rewrite Cells by exact(Fit spec I)).
exists stop,r;split;[exact Pt|split;[exact SlotT|]].
assert(Mid:YaR t hp r).
{ apply(YeU s t hp r Tr D B).
destruct(Ybq s tx tx_rows fresh spec Tx I)as(pre&item&post&Eq& ((_&S0) &_)).
assert(In:List.In item((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;right;rewrite Eq;apply in_elt).
assert(item=r)by(apply(Ya9 s hp hp item r(proj1(proj1 Group item In))(proj1 Tr));congruence).
subst item;intros b len a Seg Cell.
pose proof(Yf2W s bs pl rows n bo arr tx log builder fence first hp _ r b len Group In Seg)as Low.
destruct(proj1 Tr)as(Base&_&Str&Rep).
pose proof(YcI s hp _ _ _ _ Rep Base Str b len Seg)as(_&_&End).
unfold YC in Cell;apply Keep;lia. }
destruct(Ybq t tx tx_rows fs spec Tt I)as(pre&item&post&Eq& ((_&S0) &_)).
assert(In:List.In item((os++fs)++ws))by(apply in_or_app;left;apply in_or_app;right;rewrite Eq;apply in_elt).
assert(item=r)by(apply(Ya9 t stop hp item r(proj1(proj1 Gt item In))(proj1 Mid));congruence).
subst item;exact(conj(proj1(proj1 Gt r In))(proj2 Mid)). }
split;[refine(Transfer _ _ St)|refine(Transfer _ _ Cr)];cbn[tx_rows List.In];auto 10.
Qed.
Lemma YgQf(s t e f:state 64 F)tab key rv:RM s ->RM t ->mapped s ->Yj e=Yj s ->Yj t=Yj f ->YgQY s bs tx tab ->Ya e(strlit "t")tab ->Ya e(strlit "key")key ->Ya e(strlit "value")(n2w 1) ->evaluate(Yh guestFn_htab_set,e)=(Some(panSem.Return rv),f) ->YgQd s t.
Proof.
intros R T M E Z Slot Tab K V Run;split;[exact T|intros O L].
destruct(paid_frame s e R E)as(Re&A);destruct(A O L)as(W&Oe&Le).
assert(Me:mapped e)by(change(mapped(Yj e));rewrite E;exact M).
assert(SlotE:YgQY e bs tx tab)by(change(YgQY(Yj e)bs tx tab);rewrite E;exact Slot).
destruct(YgQZ e f _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Re Oe Le SlotE Me Tab K V Run)as(U&_&Rest).
exact(YgQb s f t tx msg(conj(eq_trans U W)Rest) (f_equal(@Yx F)Z)(f_equal(@memaddrs 64 F)Z)(f_equal(@be 64 F)Z)).
Qed.
Lemma YgQg phase(s t:state 64 F)key:RM s ->account_key_phase phase s tx key ->mapped s ->Ya s(strlit "addr")key ->evaluate(Yec 8 "addr",s)=(None,t) ->YgQd s t/\(phase=true ->account_key_phase false t tx key).
Proof.
intros R Phase M A Run.
destruct(account_mark_step phase s t bs pl rows n bo arr tx log builder msg fence first key R Phase M A Run)as(T&K).
split;[|exact K].
pose proof R as(hp&old&fresh&warm&_&_&_&_&_&_&_&_&_&TG&_&Tx&_).
destruct(Ybq s tx tx_rows fresh(Build_record_table 8 20 24 32)Tx(or_introl eq_refl))as(pre&item&post&Eq& (Slot&_)).
destruct(Yl4 s t 8 "addr" tx(Yq item)key(proj1 M)TG Slot A Run)as(en&fin&ret&Tab&Key&V&Entry&Body&Exit).
exact(YgQf s t en fin _ _ _ R T M Entry Exit(or_intror(or_introl(proj2 Slot)))Tab Key V Body).
Qed.
Lemma YgQh(s t:state 64 F)ret:RM s ->RM t ->mapped s ->evaluate(Yh guestFn_record_pre_state_read,s)=(Some(panSem.Return ret),t) ->YgQd s t.
Proof.
intros R T M Run.
pose proof R as(hp&old&fresh&warm&_&_&_&_&_&_&_&_&BG&_&Block&_).
assert(Member:List.In YaJ(block_rows++[YaJ]))by(apply in_or_app;right;left;reflexivity).
destruct(Ybq s bs _ old YaJ Block Member)as(pre&item&post&Parts& (Slot&_)).
destruct(YpV s t bs(Yq item)ret(proj1 M)BG Slot Run)as(en&fin&rv&key&Entry&Exit&Input&Tab&K&V&Body).
exact(YgQf s t en fin _ _ _ R T M Entry Exit(or_introl(proj2 Slot))Tab K V Body).
Qed.
End Effects.
End QbYW.
Module QbYX.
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
Import QeF QaD QbYW QcX Qas Q1u Qg2 QQf Qj9 Qab QjI QT QU Qan Qah QSQ QQ QbM QtS Qn9 Qb9j Qac Qai QJ QY Qbi QaK QQ8 QN QG.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Section Account.
Context {F:Type}.
Variables bs pl rows n bo arr tx log:word 64.
Variable builder:Qas.builder_region.
Variables msg fence first:word 64.
Local Abbreviation RM:=(fun x:state 64 F=>Yam x bs pl rows n bo arr tx log builder msg fence first).
Local Abbreviation Q:=(@YgQd F bs pl rows n bo arr tx log builder msg fence first).
Local Abbreviation Move:=(@paid_frame F bs pl rows n bo arr tx log builder msg fence first).
Local Abbreviation Join:=(@paid_trans F bs pl rows n bo arr tx log builder msg fence first).
Variables(root:prog 64)(start:state 64 F).
Hypothesis Map:mapped start.
Hypothesis Witness:forall en t v,reached root start after_block_read en ->RM en ->evaluate(after_block_read,en)=(Some(panSem.Return v),t) ->Q en t.
Lemma YgQi(s t:state 64 F)key ret:reached root start block_lookup_tail s ->RM s ->Yfn s bs key ->Ya s(strlit "addr")key ->evaluate(block_lookup_tail,s)=(Some(panSem.Return ret),t) ->Q s t.
Proof.
intros Visit Tables Phase Addr Run.
pose proof(path_mapped _ _ _ _ Map Visit)as Ms.
destruct(Yqm _ _ s t key ret Visit(proj1 Ms)Addr Run)as[Frame|(mark&marked&before&done_&value&AtMark&Entry&Key&Write&Next&_&AtWitness&Read&Exit)].
- exact(Move s t Tables Frame).
- assert(Mm:mapped mark)by(change(mapped(Yj mark));rewrite Entry;exact Ms).
pose proof(Move s mark Tables Entry)as Start.
pose proof(proj1 Start)as Tm.
assert(Tz:RM marked).
{ destruct(YiX s mark bs key Entry Phase)as[(Linked&Lo&Hi)|Heap].
- exact(proj1(Yda1 mark marked bs pl rows n bo arr tx log builder msg fence first key value Tm Linked Lo Hi Mm Key Write)).
- exact(Ydaa mark marked bs pl rows n bo arr tx log builder msg fence first key value Tm Heap Mm Key Write). }
pose proof(YgQh bs pl rows n bo arr tx log builder msg fence first mark marked value Tm Tz Mm Write)as W.
pose proof(Move marked before Tz Next)as B.
pose proof(Witness before done_ ret AtWitness(proj1 B)Read)as End.
exact(Join s mark t Start(Join mark marked t W(Join marked before t B(Join before done_ t End(Move done_ t(proj1 End)Exit))))).
Qed.
Lemma YgQj(s t:state 64 F)key ret:reached root start(Yh guestFn_get_account_optional)s ->RM s ->account_key_phase true s tx key ->Yfn s bs key ->Ya s(strlit "addr")key ->evaluate(Yh guestFn_get_account_optional,s)=(Some(panSem.Return ret),t) ->Q s t.
Proof.
intros Visit Tables Phase Block Addr Run.
pose proof(path_mapped _ _ _ _ Map Visit)as Ms.
rewrite(proj1 installed_account_marks)in Run.
set(tail:=YnI(Yh guestFn_get_account_optional)).
destruct(YaE(Yec 8 "addr")tail s t ret eq_refl Run)as(u&Mark&Tail).
destruct(YgQg bs pl rows n bo arr tx log builder msg fence first true s u key Tables Phase Ms Addr Mark)as(A&PhaseU).
apply(Join s u t A).
pose proof(proj1 A)as Ru.
pose proof(Y1Y s u bs pl rows n bo arr tx log builder msg fence first key Tables Block Ms Addr Mark)as BlockU.
assert(AtTail:reached root start tail u).
{ rewrite(proj1 installed_account_marks)in Visit;exact(reached_child _ _ _ _ _ _ Visit(seq_right_run _ _ _ _ Mark)). }
pose proof(path_mapped _ _ _ _ Map AtTail)as Mu.
pose proof(YEP s u key Addr Mark)as Au.
destruct(Yzc _ _ u t key ret AtTail(proj1 Mu)Au Tail)as[Same|(mark&marked&last&value&AddrM&Entry&MarkM&AtBlock&Read&Exit)].
- exact(Move u t Ru Same).
- assert(Mm:mapped mark)by(change(mapped(Yj mark));rewrite Entry;exact Mu).
pose proof(Move u mark Ru Entry)as B.
pose proof(proj1 B)as Rm.
destruct(YgQg bs pl rows n bo arr tx log builder msg fence first false mark marked key Rm(account_key_phase_frame false u mark tx key Entry(PhaseU eq_refl))Mm AddrM MarkM)as(C&_).
pose proof(Y1Y mark marked bs pl rows n bo arr tx log builder msg fence first key Rm(YiX u mark bs key Entry BlockU)Mm AddrM MarkM)as BlockZ.
pose proof(YgQi marked last key value AtBlock(proj1 C)BlockZ(YEP mark marked key AddrM MarkM)Read)as D.
exact(Join u mark t B(Join mark marked t C(Join marked last t D(Move last t(proj1 D)Exit)))).
Qed.
End Account.
Theorem YgQk input ctxt initial k s t ret lower bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let start:=set_clock k initial in reached QG.entry_call start(Yh guestFn_get_account)s ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->evaluate(Yh guestFn_get_account,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->w2n YG<=w2n bs ->forall key,account_key_phase true s tx key ->Yfn s bs key ->Ya s(strlit "addr")key ->Yam s bs pl rows n bo arr tx log builder msg fence first ->YgQd bs pl rows n bo arr tx log builder msg fence first s t.
Proof.
intros D start Visit U P Run Time Sponge key Kp Kb Ka RM.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst initial D)|exact(YQ guestAst _ initial D)]).
pose proof(path_mapped _ _ _ _ M Visit)as Ms.
refine(YNW input ctxt initial k(Yh guestFn_get_account)s s t ret(YgQd bs pl rows n bo arr tx log builder msg fence first s)D Visit(reached_root _ _)(paid_frame bs pl rows n bo arr tx log builder msg fence first s s RM eq_refl)_ _ _ _ Run).
- intros u v E A;exact(paid_trans bs pl rows n bo arr tx log builder msg fence first s u v A(paid_frame bs pl rows n bo arr tx log builder msg fence first u v(proj1 A)E)).
- intros u((hp&_&_&_&H&Al&Hi&B&T&Fm&Mf&End&_) &_).
exists hp;split;[exact H|split;[exact Al|lia]].
- intros u v hp next A Fr.
pose proof(YJu u v bs pl rows n bo arr tx log builder msg fence first hp next(proj1 A)Fr)as Rv.
destruct Fr as[H _ _ _ _ _ Dom Byte Keep].
refine(paid_trans bs pl rows n bo arr tx log builder msg fence first s u v A(YgQe bs pl rows n bo arr tx log builder msg fence first u v hp(proj1 A)Rv H Dom Byte _)).
intros addr _;exact(Keep addr).
- intros en last v At Fr Ad A Opt.
refine(paid_trans bs pl rows n bo arr tx log builder msg fence first s en last A _).
refine(YgQj bs pl rows n bo arr tx log builder msg fence first(Yh guestFn_get_account)s Ms _ en last key v At(proj1 A) (account_key_phase_frame true s en tx key Fr Kp) (YiX s en bs key Fr Kb)(Ad key Ka)Opt).
intros x y rv AtW Rm Read.
pose proof(QY.reached_trans _ _ _ _ _ _ Visit AtW)as Where.
destruct(indexed_witness_nibble_order input ctxt initial k x D Where)as(bs' &nib&B&Nib&Before).
pose proof Rm as(hp&old&fresh&warm&H&Al&Hi&BsTx&TxF&Fence&Msg&First&Bs&_).
rewrite Bs in B;injection B as<-.
pose proof(Ya8 _ _ _ _ _ _ _ _ AtW Run Read)as Tl.
destruct(Yyh input ctxt initial k x y lower bs hp nib rv D Where U P ltac:(lia)H Al ltac:(lia)Sponge Nib Before Read)as(next&Hn&Aln&Span&BG&TG&Dom&Be&Keep).
exact(YgQe bs pl rows n bo arr tx log builder msg fence first x y hp Rm(YXr input ctxt initial k x y lower bs pl rows n bo arr tx log builder msg fence first nib rv D Where U P ltac:(lia)Rm Sponge Nib Before Read)H Dom Be Keep).
Qed.
End QbYX.
Module QbYY.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QeU Qbc Q71 QCi QNq QN4 QI2 QN5 QBj QT Qa2 QqB QdZ Qcl Qao Qb9 Qfs Qbn QsY QAe QQ Qjy QfO Qff Qjh Qac Qaq QJ QbD Qaj Qbu QlW Qly QN QLm Qkj Qak QZ Qqh QbE Qar QgS Qaa QnC.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Import ListNotations.
Section Prefix.
Context {F:Type}(o:state 64 F)(bs tx msg fence first ev rec a:word 64).
Local Abbreviation Watch:=(fun x=>Ylr o x bs tx msg fence first ev rec a).
Hypotheses(Fr:YH ev)(Gap:w2n rec+104<=w2n ev)(Clear:YeR ev rec a) (Hand:Ye9 ev rec a).
Context(P:state 64 F->Prop)(Move:forall x y,Ypj x y ev ->P x ->P y).
Local Abbreviation Q:=(fun x=>Watch x/\P x).
Lemma YgQl stmt(e:state 64 F)site f args:mapped e ->(f=strlit "charge_gas" \/f=strlit "stack_pop") ->YN site f args ->YcR stmt e Q site f args.
Proof.
intros M Kind Here x p ls rt r z At((Reg&Cell) &Px)Enter Run Flow.
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof(proj1(proj1(proj1 Cell)))as Ev.
assert(Check:YcP f=true)by(destruct Kind as[->| ->];reflexivity).
assert(Heap:YlS x z).
{ destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
destruct Kind as[->| ->].
- split;[|exact(conj D(conj B(Ye0W x z(strlit "charge_gas")args p ls rt ev r eq_refl Mx Ev Fr Enter Run)))].
destruct Enter as(vs&_&Look&_);rewrite(proj1 Mx)in Look.
apply fmap_eq_flookup;intro k;exact(YbK k 5(strlit "charge_gas")ltac:(vm_compute;reflexivity)vs p ls rt Look(set_locals ls(dec_clock x))z r(proj1 Mx)Run).
- destruct(Y36 x ev(strlit "stack_pop")args 1 p ls rt r z eq_refl Mx Fr Ev Enter Run Flow)as(G&W).
refine(conj G(conj D(conj B _)));intros q Low;apply W;split.
+apply Yq3;[exact Fr|lia|lia].
+pose proof(proj1 Fr)as L;change(scratchStart<=w2n ev)in L;lia. }
assert(Plain:Ypj x z ev).
{ split;[exact Heap|split].
2:{ destruct Kind as[->| ->].
- exact(YdDo x z(strlit "charge_gas")args p ls rt ev r eq_refl Mx Ev Enter Run).
- destruct Enter as(vs&_&Found&_).
assert(Fn:FLOOKUP Yi(strlit "stack_pop")=Some([],(Yh guestFn_stack_pop,Comb[One;One;One;One])))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Found)as ->.
exact(YdDp(set_locals ls(dec_clock x))z ev r Mx Ev Fr Run Flow). }
intros i I.
pose proof(proj1(proj2 Fr))as Hi;change(w2n ev+280<=2965299200)in Hi.
assert(Off:forall j,j<280 ->w2n(ev+n2w j)%w=w2n ev+j)by(intros;apply Yo;change(dimword 64)with 18446744073709551616;lia).
assert(Cls:YmS ev rec(ev+n2w i)%w).
{ split;[right;rewrite Off by lia;lia|].
intros j J Eq;apply(f_equal(@w2n 64))in Eq;rewrite !Off in Eq by(cbn in J;intuition lia);cbn in J;intuition lia. }
assert(Ba:YuS x ev(ev+n2w i)%w).
{ pose proof(proj1(proj1 Cell))as(_&_&_&b&sp&cap&fp&top&B&_&C&_&_&_&Fit&_).
intros base c Hb Hc;rewrite B in Hb;rewrite C in Hc;injection Hb as<-;injection Hc as<-;right;rewrite Off by lia;lia. }
exact(proj2(proj2(YDC stmt e ev rec(ev+n2w i)%w(Yl x ev i)M Fr Gap Cls site f args Check Here x p ls rt r z At(conj(proj1 Cell)(conj Ba eq_refl))Enter Run Flow))). }
exact(conj(conj(YXk o x z _ _ _ _ _ Heap Reg) (YDC stmt e ev rec a _ M Fr Gap(proj1 Clear)site f args Check Here x p ls rt r z At Cell Enter Run Flow)) (Move x z Plain Px)).
Qed.
Local Abbreviation Live:=(fun x=>Q x/\Yae x ev/\YZ x).
Theorem YgQm(e y:state 64 F)stmt bnd extra special r:Yjp special(effect_function bnd 5)stmt=true -> (forall f,bnd f=true ->YsJ f=true \/arithmetic_reader 5 f=true \/extra f=true) ->mapped e -> (forall site f args,(YdB Yia f=true \/extra f=true) ->YN site f args ->YcR stmt e Live site f args) -> (forall q,special q=true ->Yni q=false -> (forall x z,Yx z=Yx x ->memaddrs z=memaddrs x ->be z=be x ->Live x ->Live z) ->Yej stmt e Live q) ->Live e ->evaluate(stmt,e)=(r,y) ->YaZ r ->Live y.
Proof.
intros Check Class M Writers Special Ie Run Flow.
assert(T:forall x z,Yx z=Yx x ->memaddrs z=memaddrs x ->be z=be x ->Live x ->Live z).
{ intros x z E D B(((Reg&Cell) &Px) &Bf&Ga).
assert(H:YlS x z)by(refine(conj(f_equal snd E)(conj D(conj B _)));intros;now rewrite(f_equal fst E:memory z=memory x)).
split;[|exact(proj2(rjbL_data x x z ev rec E(conj(conj(proj1 Cell)(fun _ _=>eq_refl))(conj Bf Ga))))].
refine(conj(conj(YXk o x z _ _ _ _ _ H Reg)(cellP_data x z ev rec a _ E Cell))(Move x z(conj H _)Px));split;try unfold YpH;intros;unfold Yl;now rewrite(f_equal fst E:memory z=memory x). }
refine(YBB _ e Live T _(YpZ _ _ Live T bnd _ M 5)M special _ _ Check e r y(reached_root _ _)Ie Run Flow).
- intros site f args B Here x p ls rt r0 z At Ix Enter Body Fl.
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof Ix as(((_&Sx&_) &Px) &Bf&Ga).
pose proof(proj1(proj1 Sx))as Ev.
destruct(Class f B)as[Base|[Rd|Ext]].
2:{ exact(reader_invocation _ e Live f Rd T M site args Here x p ls rt r0 z At Ix Enter Body Fl). }
2:{ exact(Writers site f args(or_intror Ext)Here x p ls rt r0 z At Ix Enter Body Fl). }
clear B;rename Base into B.
unfold YsJ in B;repeat rewrite orb_true_iff in B;destruct B as[[[[[Rd|Chg]|Cost]|Pop]|Mask]|Wr].
+assert(Ar:arithmetic_reader 5 f=true).
{ unfold YIQ in Rd;apply Ym0 in Rd;exact(proj1(forallb_forall _ _)launch_readers f Rd). }
exact(reader_invocation _ e Live f Ar T M site args Here x p ls rt r0 z At Ix Enter Body Fl).
+apply bool_decide_spec in Chg;split.
*exact(YgQl _ e site f args M(or_introl Chg)Here x p ls rt r0 z At(proj1 Ix)Enter Body Fl).
*exact(proj2(Ywr _ e ev rec M Fr site f args ltac:(tauto)Here x p ls rt r0 z At(conj Sx(conj Bf Ga))Enter Body Fl)).
+apply bool_decide_spec in Cost;subst f.
pose proof Enter as(vs&_&Found&_).
destruct r0 as[[| | | |rv|tag ex|evt]|];try contradiction.
*assert(Fn:FLOOKUP Yi(strlit "extend_memory_cost2")=Some( [(strlit "s1",Comb[One;One;One;One]);(strlit "n1",Comb[One;One;One;One]);(strlit "s2",Comb[One;One;One;One]);(strlit "n2",Comb[One;One;One;One])], (Yh guestFn_extend_memory_cost2,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Found)as Bq;subst p.
destruct(YSw(set_locals ls(dec_clock x))z ev(Y8(memory x)ev 32)rv(proj1 Mx)Ev(Ybt _ _ _)Body)as(Mf&Gf).
destruct(evaluate_invariants _ _ _ _ Body)as(D&_&B0&_).
apply(T x z);[unfold Yx;rewrite Mf,Gf;reflexivity|exact D|exact B0|exact Ix].
*change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
exact(Yj1(p,set_locals ls(dec_clock x))(proj1 Mx)(Ysy x _ args p ls rt(proj1 Mx)Enter(proj1 cost2_tags))_ _ Body ex eq_refl).
+apply bool_decide_spec in Pop;split.
*exact(YgQl _ e site f args M(or_intror Pop)Here x p ls rt r0 z At(proj1 Ix)Enter Body Fl).
*exact(proj2(Ywr _ e ev rec M Fr site f args ltac:(tauto)Here x p ls rt r0 z At(conj Sx(conj Bf Ga))Enter Body Fl)).
+apply bool_decide_spec in Mask;subst f.
pose proof Enter as(vs&_&Found&_).
assert(Lg:=Found);rewrite(proj1 Mx)in Lg.
destruct r0 as[[| | | |v|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Fl;subst tag;exfalso;exact(Yn2 4(strlit "to_address_masked")ltac:(vm_compute;reflexivity)vs p ls rt Lg(set_locals ls(dec_clock x))z ex(proj1 Mx)Body). }
assert(Fn:FLOOKUP Yi(strlit "to_address_masked")=Some([(strlit "v",Comb[One;One;One;One])],(Yh guestFn_to_address_masked,One)))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Found)as ->.
split.
2:{ pose proof Fr as(Pf&Rf&_);change scratchEnd with 2965299200 in Rf.
assert(Roof:w2n ev+280<=dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
destruct(Yxl(set_locals ls(dec_clock x))z ev v(proj1 Mx)Ev ltac:(lia)Body)as(Gl&Mem).
refine(proj2(rjbL_write x z x ev rec Fr Gap Gl _(conj(conj Sx(fun _ _=>eq_refl))(conj Bf Ga)))).
assert(Off:forall i,i<=280 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros;apply Yo;change(dimword 64)with 18446744073709551616;lia).
intros q[A|[A|(j&J& ->)]];apply Mem;[left;lia|right;lia|left;rewrite Off by(cbn in J;intuition lia);cbn in J;intuition lia]. }
set(en:=set_locals ls(dec_clock x))in*.
destruct(YgMA o bs tx msg fence first ev rec a Fr Gap Clear en z v Mx(watch_frame o x en _ _ _ _ _ _ _ _ eq_refl(proj1(proj1 Ix)))Body)as(W&Step).
exact(conj W(Move x z Step Px)).
+exact(Writers site f args(or_introl Wr)Here x p ls rt r0 z At Ix Enter Body Fl).
- intros q Sp x r0 z At Ix Body Fl;destruct(Yni q)eqn:Store.
2:{ exact(Special q Sp Store T x r0 z At Ix Body Fl). }
clear Sp;rename Store into Sp;destruct q;try discriminate Sp.
destruct(setup_store o bs tx msg fence first ev rec a Fr Gap Hand x z _ _ r0 Sp(proj1(proj1 Ix))Body Fl)as(W&Step).
split;[exact(conj W(Move x z Step(proj2(proj1 Ix))))|].
exact(proj2(YfxE x z x ev rec _ _ r0 Sp Fr Gap(conj(conj(proj1(proj2(proj1(proj1 Ix))))(fun _ _=>eq_refl))(proj2 Ix))Body Fl)).
Qed.
Theorem YgQn(e y:state 64 F)stmt bnd extra r:Yjp Yni(effect_function bnd 5)stmt=true -> (forall f,bnd f=true ->YsJ f=true \/arithmetic_reader 5 f=true \/extra f=true) ->mapped e -> (forall site f args,(YdB Yia f=true \/extra f=true) ->YN site f args ->YcR stmt e Live site f args) ->Live e ->evaluate(stmt,e)=(r,y) ->YaZ r ->Live y.
Proof.
intros Check Class M Writers.
refine(YgQm e y stmt bnd extra Yni r Check Class M Writers _).
intros q Yes No;congruence.
Qed.
Theorem YgQo(e y:state 64 F)f0 r: (f0=guestFn_op_staticcall \/f0=guestFn_op_delegatecall) ->mapped e -> (forall site f args,YdB Yia f=true ->YN site f args ->YcR(Ydw(Yh f0))e Live site f args) ->Live e ->evaluate(Ydw(Yh f0),e)=(r,y) ->YaZ r ->Live y.
Proof.
intros Kind M Writers.
refine(YgQn e y _ YsJ(fun _=>false)r _(fun f B=>or_introl B)M _).
- destruct Kind as[->| ->];[exact(proj1 launch_prefix_checked)|exact(proj2 launch_prefix_checked)].
- intros site f args[W|Bad]Here;[exact(Writers site f args W Here)|discriminate].
Qed.
End Prefix.
End QbYY.
Module QbYZ.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QCi QN5 QbYY QyV QBj QT QdZ Qaa Qao Qb9 Qbo QbE QVd QDc Qbn QsY QbO1 QQ Qjy Qff Qac Q3F Qaq QbD QN Qak Qar.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Import ListNotations.
Section Prefix.
Context {F:Type}(o:state 64 F)(bs tx msg fence first ev rec a:word 64).
Local Abbreviation Watch:=(fun x=>Ylr o x bs tx msg fence first ev rec a).
Hypotheses(Fr:YH ev)(Gap:w2n rec+104<=w2n ev)(Clear:YeR ev rec a) (Hand:Ye9 ev rec a).
Context(P:state 64 F->Prop)(Move:forall x y,Ypj x y ev ->P x ->P y).
Local Abbreviation Q:=(fun x=>Watch x/\P x).
Local Abbreviation Live:=(fun x=>Q x/\Yae x ev/\YZ x).
Lemma setup_state_charge stmt(e:state 64 F)site args:mapped e ->YN site(strlit "charge_state_gas")args ->YcR stmt e Live site(strlit "charge_state_gas")args.
Proof.
intros M Here x p ls rt r z At Ix En Run Flow.
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof Ix as(((Reg&Cell) &Px) &Bf&Ga).
pose proof(proj1(proj1(proj1 Cell)))as Ev.
pose proof(YfxT stmt e x ev rec site args M Fr Gap Here x p ls rt r z At(conj(conj(proj1 Cell)(fun _ _=>eq_refl))(conj Bf Ga))En Run Flow)as(_&Buf).
split;[|exact Buf].
pose proof En as(vs&_&Look&_).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Mx)QVd.charge_lookup Look)as ->.
destruct state_charge_writes_checked as(A&K&W).
pose proof(YHG(set_locals ls(dec_clock x))z ev _ _ r(proj1 Mx)Ev A K W charge_cw Run)as Keep.
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
enough(Watch z/\Ypj x z ev)as(Wz&Step)by exact(conj Wz(Move x z Step Px)).
refine(YgM9 o bs tx msg fence first ev rec a Fr Gap x z(YfXq(set_locals ls(dec_clock x))z r(proj1 Mx)Run)D B _ _(conj Reg Cell)).
- pose proof Fr as(_&Rf&_);change scratchEnd with 2965299200 in Rf.
assert(Off:forall i,i<=280 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros;apply Yo;change(dimword 64)with 18446744073709551616;lia).
intros q H;apply Keep;intros i I E;subst q.
destruct H as[L|[L|(j&J&Eq)]].
+rewrite Off in L by(cbn in I;intuition lia);lia.
+rewrite Off in L by(cbn in I;intuition lia);cbn in I;intuition lia.
+apply(f_equal(@w2n 64))in Eq;rewrite !Off in Eq by(cbn in I,J;intuition lia);cbn in I,J;intuition lia.
- apply Keep;intros i I;apply(proj1 Hand);cbn in I|-*;tauto.
Qed.
Definition funds_extra(f:mlstring):=bool_decide(f=strlit "get_account")||bool_decide(f=strlit "is_account_alive")||bool_decide(f=strlit "charge_state_gas").
Theorem YgQp(e y:state 64 F)f0 r: (f0=guestFn_op_call \/f0=guestFn_op_callcode) ->mapped e -> (forall site f args,(YdB Yia f=true \/f=strlit "get_account" \/f=strlit "is_account_alive") ->YN site f args ->YcR(before_mark Yb5(Yh f0))e Live site f args) ->Live e ->evaluate(before_mark Yb5(Yh f0),e)=(r,y) ->YaZ r ->Live y.
Proof.
intros Kind M Writers.
assert(Check:exists bnd,Yjp Yni(effect_function bnd 5)(before_mark Yb5(Yh f0))=true/\ forall f,bnd f=true ->YFj f=true).
{ destruct Kind as[->| ->].
- exists YFj;split;[exact call_prefix_checked|auto].
- exists cc_bnd;split;[exact cc_prefix_checked|intros f B;unfold YFj;rewrite B;reflexivity]. }
destruct Check as(bnd&Check&Inc).
refine(YgQn o bs tx msg fence first ev rec a Fr Gap Clear Hand P Move e y _ bnd funds_extra r Check _ M _).
- intros f B;apply Inc in B;unfold YFj,cc_bnd in B;unfold funds_extra;rewrite !orb_true_iff in*.
destruct B as[[[[[H|H]|H]|H]|H]|H];try tauto;apply bool_decide_spec in H;subst f;right;left;vm_compute;reflexivity.
- intros site f args[Wr|Ext]Here;[exact(Writers site f args(or_introl Wr)Here)|].
unfold funds_extra in Ext;rewrite !orb_true_iff in Ext.
destruct Ext as[[G|A]|C].
+exact(Writers site f args(or_intror(or_introl(proj1(bool_decide_spec _)G)))Here).
+exact(Writers site f args(or_intror(or_intror(proj1(bool_decide_spec _)A)))Here).
+apply bool_decide_spec in C;subst f;exact(setup_state_charge _ e site args M Here).
Qed.
End Prefix.
End QbYZ.
Module QbYa.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import asm.
Import lemmas.
Import SourceSemantics.
Import QN4 Q94 QUO QdZ Qe0 QdU Qaa QfB Qfs Qbz Qbd QwD QAt QN Qkj Qae.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst dispatcher.
Import ListNotations.
Lemma YFB {F}(a:state 64 F)root stack ev rec tail l hp:nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l a ->Yn a hp ->w2n hp<=scratchStart ->forall x,Yev a ev x ->scratchStart<=w2n x ->YmS ev rec x/\Ye9 ev rec x/\YNO ev x/\ w2n rec<=w2n x/\cellP a ev rec x(memory a x).
Proof.
intros N Live Hp LimitHp.
destruct(YaL _ _ _ N)as((Fe&Gap&_) &_).
pose proof Live as(Sx&Ps&Pl&L88).
pose proof(YcS a ev rec Sx)as Low.
pose proof Ps as(Act&Tl&_).
pose proof Sx as((Ev&Cur&Empty&St) &Bank&Rx).
pose proof St as(base&sp&cap&fp&top&B0&S&C0&Size&Limit&Lw&Fitb&Hpt&Lo&Floor&Ordered&Top).
pose proof Fe as(Pf&Roof&_);change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n ev)in Pf.
assert(R32:w2n(rec+n2w 32)%w=w2n rec+32)by(apply Yo;change(dimword 64)with 18446744073709551616;lia).
assert(Ba:forall x,(w2n x+8<=w2n base \/w2n base+32*w2n cap<=w2n x) ->YuS a ev x).
{ intros x X b c Bb Cc;rewrite B0 in Bb;injection Bb as<-;rewrite C0 in Cc;injection Cc as<-;exact X. }
intros x A High.
destruct(YzO a ev rec hp x(Yfh a ev rec Act)Fe Hp A)as[X|X];[lia|].
pose proof(YTI a ev rec base(w2n cap)hp(Yfh a ev rec Act)Fe Hp Lw Fitb ltac:(destruct(Pl base cap B0 C0)as[P|P];[left;intros l' L';rewrite L88 in L';injection L' as<-;exact P|right;exact P])x A)as Bm.
destruct(YfLi ev rec x Fe Low Gap X)as(Cls&Hd&Sa).
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply Yo;change(dimword 64)with 18446744073709551616;lia).
refine(conj Cls(conj Hd(conj _(conj _(conj Sx(conj(Ba x Bm)eq_refl)))))).
- split.
+exact(proj2 Cls 16 ltac:(cbn;tauto)).
+destruct X as[X|[->| ->]];rewrite ?Off by lia;lia.
- destruct X as[X|[->| ->]];rewrite ?Off by lia;lia.
Qed.
End QbYa.
Module QbYb.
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
Import QlV QZ Qpl QU Qsu QCe Qaa Qao Qam QxX QkN QJ Qab QN Qa1 Qk4 QmO QaA.
Open Scope N_scope.
Import extra.
Import panLang.
Local Opaque evaluate Yi.
Lemma YgQq {F}(s:state 64 F)msg w:Ya s(strlit "msg")msg ->eval s(fst(fst YyG))=Some(ValWord w) ->negb(bool_decide(w=n2w 0))=true ->exists d,Yl s msg 128=panSem.Word d/\1024<=w2n d.
Proof.
intros M E N0.
assert(Nz:w<>n2w 0)by(intros ->;discriminate N0).
change(eval s(Cmp Lower(Const(n2w 1024))(Op Add[YaeE(strlit "msg");Const(n2w 1)]))=Some(ValWord w))in E.
destruct(QxX.lower_true _ _ _ _ E Nz)as(a&b& [= <-] &R&Lt).
change(1024<w2n b)in Lt.
cbn[eval OPT_MMAP]in R.
destruct(eval s(YaeE(strlit "msg")))as[[[d]| |]|]eqn:Read;try discriminate R.
exists d;split;[exact(YmE _ _ _ _(QU.Ybg s _ _ _ M)Read)|].
change(Some(ValWord(d+(n2w 1+n2w 0))%w)=Some(ValWord b))in R.
injection R as<-;rewrite(proj1 WORD_ADD_0)in Lt.
destruct(N.lt_ge_cases(w2n d)1024)as[Small|Big];[|lia].
rewrite Yo in Lt by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
Definition YgQr {F}(s t:state 64 F)ev flag:=flag=ValWord(n2w 0) /\exists u last msg d,reached Ybl s YR3 u/\ evaluate(YR3,u)=(Some(panSem.Return flag),last) /\Yj t=Yj last/\globals u=globals s/\ (forall a,(forall off,List.In off[144;152;216] ->a<>(ev+n2w off)%w) ->memory u a=memory s a) /\ Yl u ev 112=panSem.Word msg/\Yl u msg 128=panSem.Word d/\1024<=w2n d.
Theorem YgQs {F}(s t:state 64 F)ev empty flag:code s=Yi ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals s)(strlit "evm_empty")=Some(ValWord empty) ->evaluate(Ybl,s)=(Some(panSem.Return flag),t) ->flag<>ValWord(n2w 1) ->YgQr s t ev flag.
Proof.
intros Code Ev Empty Run Nonone.
pose proof(reached_root Ybl s)as Root;rewrite begin_generic_shape in Run;change(reached Ybl s(Dec(strlit "empty")One(Var Global(strlit "evm_empty")) (Seq YF6(Dec(strlit "msg")One(Ybb(strlit "ev")112)Yap6)))s)in Root.
destruct(returned_decl _ _ _ _ _ _ _ Run)as(e&z&Read&Next&End).
change(FLOOKUP(globals s)(strlit "evm_empty")=Some e)in Read;rewrite Empty in Read;injection Read as<-.
set(x:=set_var(strlit "empty")(ValWord empty)s)in*.
assert(At:=reached_child _ _ _ _ _ _ Root(dec_run(strlit "empty")One(Var Global(strlit "evm_empty"))_ s(ValWord empty)Empty eq_refl)).
destruct(YdA _ _ _ _ _(Ynh YF6 eq_refl)Next)as(y&Clear&Body).
assert(Local:Ya x(strlit "empty")empty)by(unfold x,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(YcNJ x y ev empty Code Local Ev Empty Clear)as(G&Foot).
assert(AtY:=reached_child _ _ _ _ _ _ At(seq_right_run _ _ _ _ Clear)).
destruct(returned_decl _ _ _ _ _ _ _ Body)as(v&last&V&Tail&End2).
destruct(QkN.YTj _ _ _ V)as([msg] & ->).
set(u:=set_var(strlit "msg")(ValWord msg)y)in*.
pose proof(reached_child _ _ _ _ _ _ AtY(dec_run(strlit "msg")One(Ybb(strlit "ev")112)_ y(ValWord msg)V eq_refl))as D.
change(evaluate(Seq YWZ(snd YyG),u)=(Some(panSem.Return flag),last))in Tail.
rewrite(evaluate_eqn(Seq _ _))in Tail;cbn[evaluate_body]in Tail;rewrite fix_clock_evaluate in Tail.
destruct(evaluate(YWZ,u))as[[r|]mid]eqn:Guard.
2:{ exfalso;exact(Nonone(Yap9 _ _ _ Tail)). }
injection Tail as -> ->;split;[exact(YapZ _ _ _ Guard)|].
unfold YWZ in Guard;rewrite evaluate_eqn in Guard;cbn[evaluate_body]in Guard.
destruct(eval u(fst(fst YyG)))as[[[w]| |]|]eqn:Test;try discriminate Guard.
destruct(negb(bool_decide(w=n2w 0)))eqn:On;[|rewrite evaluate_eqn in Guard;discriminate].
assert(Key:Ya u(strlit "msg")msg)by(unfold u,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(YgQq u msg w Key Test On)as(d&ReadD&Limit).
assert(Ey:FLOOKUP(globals y)(strlit "ev")=Some(ValWord ev))by(rewrite G;exact Ev).
pose proof(YmE _ _ _ _(YdJ y _ _ 112 Ey)V)as M.
exists u,last,msg,d;split.
- eapply reached_child;[eapply reached_child;[exact D|apply seq_left_run]|pose proof(branch_run(fst(fst YyG))YR3 panLang.Skip u w Test)as Br;now rewrite On in Br].
- split;[exact Guard|split;[rewrite End,End2;reflexivity|exact(conj G(conj Foot(conj M(conj ReadD Limit))))]].
Qed.
End QbYb.
Module QbYc.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QNq QI2 QaD Q71 QCi QbYa QbYb QUO QH5 QZ QT Qa2 Qsu QdU Qcl Qaa Qao QaN QaI Qb9 QfB Qam Qbj QFI Q61 QbDs Qfs Qqh QQ Qbz Qjh QuO QwD Qac Qbm QJ Qab Qaj Qa60 Qly QN Qk4 Qae Qa6.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Import ListNotations.
Section Rejection.
Context {F:Type}(h initial:state 64 F)(bs tx msg fence first ev rec a:word 64).
Local Abbreviation W:=(fun x=>Ylr h x bs tx msg fence first ev rec a/\refund_path initial x).
Hypotheses(Fr:YH ev)(Gap:w2n rec+104<=w2n ev)(Clear:YeR ev rec a) (Away:forall i,List.In i Ykg ->a<>(ev+n2w i)%w).
Lemma YgQt(s t:state 64 F):globals t=globals s ->memaddrs t=memaddrs s ->be t=be s -> (forall x,(forall i,List.In i Ykg ->x<>(ev+n2w i)%w) ->memory t x=memory s x) ->W s ->W t.
Proof.
intros G D B Keep((R&X&Apart&Old) &Path).
split.
2:{ refine(refund_trans initial s t Path(refund_memory s t(conj G(conj D(conj B _))))).
intros x Low;apply Keep;intros i I;apply Yq3;[exact Fr|cbn[Ykg List.In]in I;intuition lia|lia]. }
split.
- refine(YXk h s t _ _ _ _ _(conj G(conj D(conj B _)))R).
intros x Low;apply Keep;intros i I;apply Yq3;[exact Fr|cbn[Ykg List.In]in I;intuition lia|lia].
- split;[exact(proj1(Yfx7 s t s ev rec Fr Gap G Keep(conj X(fun _ _=>eq_refl))))|split].
+assert(K:forall j,List.In j[8;232] ->Yl t ev j=Yl s ev j).
{ intros j J;unfold Yl;apply Keep;intros i I Eq;apply YdC in Eq;cbn[Ykg List.In]in*;change(dimword 64)with 18446744073709551616 in*;intuition lia. }
intros b c L8 L232;rewrite K in L8,L232 by(cbn;auto);exact(Apart b c L8 L232).
+rewrite(Keep a Away);exact Old.
Qed.
Lemma YgQu(s t:state 64 F)dst val:Ywn Ykg dst val=true ->W s ->evaluate(panLang.Store dst val,s)=(None,t) ->W t.
Proof.
intros Safe Q Run;pose proof(proj1(proj1(proj1(proj2(proj1 Q)))))as Ev.
pose proof Run as E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s dst)as[[[ptr]| |]|]eqn:A,(eval s val)as[v|]eqn:V;try discriminate E.
destruct(mem_stores _ _ _ _)eqn:St in E;try discriminate E.
destruct(YBC _ _ _ s ev ptr v Safe Ev A V)as(i&scalar&In& -> & ->).
pose proof(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
exact(YgQt s t(proj2(Ybm _ _ _ _ Run))D B(fun addr NotWritten=>proj2(proj2(YbQ _ _ _ _ _ _ A V Run))addr(NotWritten i In))Q).
Qed.
Lemma YgQv(s t:state 64 F):mapped s ->W s ->evaluate(Yqy,s)=(None,t) ->W t.
Proof.
intros M Q Run;pose proof(proj1(proj1(proj1(proj2(proj1 Q)))))as Ev.
pose proof(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
assert(Gl:globals t=globals s).
{ apply fmap_eq_flookup;intro k;exact(YbN k _(YbK k 3)(Yqy)ltac:(vm_compute;reflexivity)s t None(proj1 M)Run). }
apply(YgQt s t Gl D B);[|exact Q].
rewrite evaluate_eqn in Run;cbn[Yqy evaluate_body]in Run;destruct(eval s _)as[[[w]| |]|]eqn:Test;try discriminate Run.
destruct(negb _)in Run;[|rewrite evaluate_eqn in Run;injection Run as<-;reflexivity].
assert(Fn:FLOOKUP(panSem.code s)(strlit "credit_state_gas_refund")=Some([(strlit "amount",One)],(Yh guestFn_credit_state_gas_refund,One)))by(rewrite(proj1 M);vm_compute;reflexivity).
destruct(YXH s t _ _(panLang.Const(n2w 183600))(n2w 183600)_ Fn eq_refl Run)as(out&z&Call& ->).
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in*end.
assert(Dom:forall i,List.In i[64;72;192] ->memaddrs s(ev+n2w i)%w).
{ intros i I;apply(Ycn s ev i M Fr);destruct I as[<-|[<-|[<-|[]]]];lia||reflexivity. }
pose proof(YayZ entry z ev _ _ _(n2w 183600)out(proj1 M)Ev eq_refl Dom(Ybt entry ev 64)(Ybt entry ev 72)(Ybt entry ev 192)Call)as(_&_&_&Other).
intros addr Free;apply Other;apply Free;cbn[Ykg List.In];auto 8.
Qed.
Lemma watch_move(s t:state 64 F):Yj t=Yj s ->W s ->W t.
Proof.
intros E(C&Path);exact(conj(watch_frame h s t _ _ _ _ _ _ _ _ E C)(refund_trans _ _ _ Path(YC6 _ _ E))).
Qed.
Theorem YgQw(s t:state 64 F)flag:mapped s ->W s ->YgQr s t ev flag ->W t.
Proof.
intros M W0(_&x&last&cm&depth&Site&Run&End&G&K&_).
pose proof(path_mapped _ _ _ _ M Site)as Mx.
assert(Wx:W x).
{ apply(YgQt s x G);[now rewrite(proj2 Mx),(proj2 M)|exact(Qbj.reached_byte_order _ _ _ _ Site)| |exact W0].
intros addr Safe;apply K;intros i I;apply Safe;cbn[Ykg List.In]in*;tauto. }
refine(watch_move last t End _).
rewrite reject_refund_shape in Run.
destruct(YaE(Yvo 64 "gas")_ _ _ _ eq_refl Run)as(u&A&Rest).
destruct(YaE(Yvo 72 "reservoir")_ _ _ _ eq_refl Rest)as(v&B&Final).
destruct(YaE Yqy _ _ _ _ eq_refl Final)as(w&Cond&Push).
pose proof(YgQu x u(YfH(strlit "ev")64)(Op asm.Add[Ybb(strlit "ev")64;Var Local(strlit "gas")])eq_refl Wx A)as Wu.
pose proof(YgQu u v(YfH(strlit "ev")72)(Op asm.Add[Ybb(strlit "ev")72;Var Local(strlit "reservoir")])eq_refl Wu B)as Wv.
pose proof(YI _ _ _ _ B(YI _ _ _ _ A Mx))as Mv.
destruct(YgQv v w Mv Wv Cond)as(Qw&Path).
split.
2:{ refine(refund_trans initial w last Path _).
exact(refund_stack _ w last ev rec 2 _ reject_push_effect(YI _ _ _ _ Cond Mv)Fr(proj1(proj1(proj2 Qw)))Push Logic.I). }
exact(watch_stack YKe h w last ev rec 2 _ bs tx msg fence first a reject_push_effect(YI _ _ _ _ Cond Mv)Fr Gap Clear Push Logic.I Qw).
Qed.
Lemma YgQx(en mid post fin y:state 64 F)flag value:mapped en ->W en ->YgQr en mid ev flag ->Yj post=Yj mid ->mapped post ->evaluate(QFI.after_started,post)=(Some(panSem.Return value),fin) ->Yj y=Yj fin ->W y.
Proof.
intros M Q Depth Fp Mp Tail Fy.
refine(watch_move fin y Fy _).
destruct(watch_move mid post Fp(YgQw en mid flag M Q Depth))as(Qp&Path).
split.
2:{ refine(refund_trans initial post fin Path _).
exact(refund_stack _ post fin ev rec 1 _ started_tail_checked Mp Fr(proj1(proj1(proj2 Qp)))Tail Logic.I). }
exact(watch_stack _ h post fin ev rec 1 _ bs tx msg fence first a started_tail_checked Mp Fr Gap Clear Tail Logic.I Qp).
Qed.
End Rejection.
Lemma Y8N {F}(s:state 64 F)root stack ev rec tail l hp a:nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l s ->Yn s hp ->w2n hp<=scratchStart ->Yev s ev a ->scratchStart<=w2n a ->YeR ev rec a/\(forall i,List.In i Ykg ->a<>(ev+n2w i)%w) /\ cellP s ev rec a(memory s a).
Proof.
intros N Live Hp Limit Own High.
destruct(YFB s root stack ev rec tail l hp N Live Hp Limit a Own High)as(C&_&O&R&P).
destruct(YaL _ _ _ N)as((Fe&Gap&_) &_).
pose proof Fe as(_&Roof&_);change scratchEnd with 2965299200 in Roof.
destruct(YzO s ev rec hp a(Yfh s ev rec(proj1(proj1(proj2 Live))))Fe Hp Own)as[X|X];[lia|].
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply Yo;change(dimword 64)with 18446744073709551616;lia).
assert(Apart:forall i,i<=232 ->i<>88 ->i<>136 ->a<>(ev+n2w i)%w).
{ intros i I D E Eq;apply(f_equal(@w2n 64))in Eq;destruct X as[X|[->| ->]];rewrite !Off in Eq by lia;lia. }
split;[exact(conj C(conj O(conj R(conj(Apart 32 ltac:(lia)ltac:(lia)ltac:(lia))(Apart 40 ltac:(lia)ltac:(lia)ltac:(lia))))))|].
split;[|exact P];intros i I;apply Apart;cbn[Ykg List.In]in I;intuition lia.
Qed.
Definition YsR {F}(pre y:state 64 F)ev:Prop:=forall origin bs tx msg fence first rec a,YH ev ->w2n rec+104<=w2n ev ->YeR ev rec a ->(forall i,List.In i Ykg ->a<>(ev+n2w i)%w) ->Ylr origin pre bs tx msg fence first ev rec a ->Ylr origin y bs tx msg fence first ev rec a/\refund_path pre y.
Lemma YgQy {F}(h pre en mid post fin y:state 64 F)f ev flag value:mapped h ->evaluate(Ydw(Yh f),h)=(None,pre) ->Yx pre=Yx en ->reached(Yh f)h Ybl en ->YgQr en mid ev flag ->Yj post=Yj mid ->mapped post ->evaluate(QFI.after_started,post)=(Some(panSem.Return value),fin) ->Yj y=Yj fin ->YsR pre y ev.
Proof.
intros M Run Eq R Depth Fp Mp Tail Fy o bs tx msg fence first rec a Fr Gap Clear Away(Regions&Cell).
pose proof(path_mapped _ _ _ _ M R)as Me.
pose proof(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
refine(YgQx o pre bs tx msg fence first ev rec a Fr Gap Clear Away en mid post fin y flag value Me _ Depth Fp Mp Tail Fy).
assert(Heap:YlS pre en).
2:{ exact(conj(conj(YXk o pre en _ _ _ _ _ Heap Regions) (cellP_data pre en ev rec a _(eq_sym Eq)Cell))(refund_memory pre en Heap)). }
split;[exact(f_equal snd(eq_sym Eq))|split;[rewrite D,(proj2 M),(proj2 Me);reflexivity|split]].
- rewrite B;exact(reached_byte_order _ _ _ _ R).
- intros b _;rewrite(f_equal fst Eq:memory pre=memory en);reflexivity.
Qed.
End QbYc.
Module QbYd.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qjo QCi Qas Qvx QN.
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
Definition setup_data(x:S):Prop:= (forall L,YbL s bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo L ->YbL x bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo L) /\ (forall ws item kb,YbS s ws item kb bs pl rows n bo arr tx log builder msg fence first ->YbS x ws item kb bs pl rows n bo arr tx log builder msg fence first).
Definition Yxi ev rec a(x:S):=Ylr s x bs tx msg fence first ev rec a/\setup_data x.
End Loss.
End QbYd.
Module QbYe.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qml QdH Qlz QhU QY2 Q1g QCi QbYd QFj Qq0 Qas QZ Qag QiH Qaa Qao QbE Qzn QaE QaU QQ QhK QxJ Qaq QJ QN Qds QG Qae Qak Qar Qad.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Lemma YY2(start x t o:state 64 HostMemory.HostMemory)ev rec bs pl rows n bo arr tx log buf address msg fence first lo addr site args p ls rt r:panSem.code start=Yi ->reached QG.entry_call start site x ->YN site(strlit "extend_memory")args ->mapped x ->YH ev ->w2n rec+104<=w2n ev ->YeR ev rec addr ->Yae x ev ->YZ x ->QJ.entry_call x(strlit "extend_memory")args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(r,t) ->Yah r ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->YkA x bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ev ->Yxi o bs pl rows n bo arr tx log buf address msg fence first lo ev rec addr x ->YkA t bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ev/\ Yxi o bs pl rows n bo arr tx log buf address msg fence first lo ev rec addr t.
Proof.
intros Cs Root Here M Fe Gap Clear Bf Ba Enter Body Fl Before After(aa&ak&Linked) ((R&Sx&Bank&Cell) &Rows0&Cache).
assert(Fn:FLOOKUP Yi(strlit "extend_memory")=Some([(strlit "expand_by",One)],(Ydc,One)))by(vm_compute;reflexivity).
pose proof Enter as(vs&_&Found&_);pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 M)Fn Found)as ->.
set(u:=set_locals ls(dec_clock x))in*.
assert(Hit:reached QG.entry_call start Ydc u).
{ eapply reached_child;[exact Root|];destruct site;cbn[YN]in Here;try contradiction;destruct Here as[-> ->];econstructor;exact Enter. }
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
exact(Yk6 _(YkE 4)Ydc ltac:(vm_compute;reflexivity)u t _(proj1 M)Body). }
destruct(YsH start u Cs Hit)as(amount&Arg&Small).
destruct(Yqo u t ev rec amount rv M Fe Gap Ba Bf Sx Arg Small Body)as(Sz&_&_&Keys&Hz&Low).
destruct(evaluate_invariants _ _ _ _ Body)as(Dom&_&Be&_).
assert(K:forall k,List.In k YmU ->FLOOKUP(globals t)k=FLOOKUP(globals x)k)by(intros k I;apply Keys;cbn in I|-*;tauto).
pose proof Fe as(_&Roof&_);change scratchEnd with 2965299200 in Roof.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros;apply Yo;change(dimword 64)with 18446744073709551616;lia).
assert(B:forall i,i=8 \/i=232 \/i=168 \/i=176 ->Yl t ev i=Yl x ev i).
{ intros i I;apply Hz;[rewrite Off by lia;lia| |];intro E;apply(f_equal(@w2n 64))in E;rewrite !Off in E by lia;lia. }
split.
{ exists aa,ak;refine(YzU x t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Linked K Dom Be _ _).
- intros loc Bound;apply Low;change(w2n Yy)with scratchStart;lia.
- intros;apply B;tauto. }
destruct Clear as(_&_&Rx&N32&N40).
split.
2:{ split.
- intros items Input;pose proof(Rows0 items Input)as Rows.
pose proof Rows as(prior& (rn&_&_&_&_& (hp&old&fresh&warm&H&A&Max&_) &_) &_).
refine(YxE x t hp hp bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first lo items Rows _ _ Before After).
+constructor;[exact H| |exact A|exact(conj(N.le_refl _)Max)|apply K;cbn;tauto|apply K;cbn;tauto|exact Dom|exact Be|].
*unfold Yn;rewrite(K(strlit "heap_ptr")ltac:(cbn;tauto));exact H.
*intros loc End;apply Low;exact(N.le_trans _ _ _ End Max).
+intros key I;destruct(proj1(Forall_forall _ _)expand_counter_frame key I)as(Closed&Ok).
exact(Yap key YdFT Closed(Ydc,u) (proj1 M)Ok _ t Body).
- intros ws item kb Input.
refine(YyZ ws item kb bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first x t K _ Dom Be _(Cache ws item kb Input)).
+exact(Yap _ _(proj1 ws_pointer_after_init) (Ydc,u) (proj1 M)eq_refl _ _ Body).
+intros loc Bound;apply Low;change(w2n Yy)with scratchStart;lia. }
split.
- refine(Yqz o x t _ _ _ _ _ R _).
intros owns G;exists owns;split;[|auto].
pose proof G as(hp&_&_&_&H&A&Max&_).
refine(Yt7 x t bs tx msg fence first owns hp hp G _).
constructor;[exact H| |exact A|exact(conj(N.le_refl _)Max)|apply K;cbn;tauto|apply K;cbn;tauto|exact Dom|exact Be|].
+unfold Yn;rewrite(K(strlit "heap_ptr")ltac:(cbn;tauto));exact H.
+intros q End;apply Low;exact(N.le_trans _ _ _ End Max).
- split;[exact Sz|split;[|exact(eq_trans(Hz addr Rx N32 N40)Cell)]].
intros p c P C;rewrite B in P,C by tauto;exact(Bank p c P C).
Qed.
End QbYe.
Module QbYf.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QbS6 QT Qp6 QU Qao QQ Qjy Q0h QF6 QbS5 Qac ReachKey Qaq QJ Qly QN QCI QAR QbS4.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
  Lemma YgQz {F} op(e:state 64 F)ev rec bs pl rows n bo arr tx log builder msg fence first: (op=244 \/op=250) ->mapped e ->YH ev ->Ygh e ev rec ev bs pl rows n bo arr tx log builder msg fence first ->forall site x args p ls rt,reached(Ydw(Yh(YfX op)))e site x ->YN site(strlit "warm_address")args ->wmark(Yhu op)site=true ->QJ.entry_call x(strlit "warm_address")args p ls rt ->Ya(set_locals ls(dec_clock x))(strlit "addr")(ev+n2w 240)%w.
Proof.
intros Op M Fr Pe site x args p ls rt At Here Mk Enter.
destruct(Yg9y wcall wcx(Yhu op)wcall_closed ev rec ev bs pl rows n bo arr tx log builder msg fence first 7 Fr Fr(or_introl eq_refl)_ _ e x site false(cut_setup op Op)(cut_donly op Op)M Pe(fun B=>False_ind _(Bool.diff_false_true B))At(Yg9v site _ args Here eq_refl))as(z&Rz&Rs&Mz&Pz&Kz).
pose proof(proj2(Yg9p(wmark(Yhu op))(wax op)(wlf op)wal(Yhu op)(Yot op)z(fun _=>True)(ev+n2w 240)%w(fun _ _ _ _=>I)(fun _ _ _ _ _ _ _ _=>I)ltac:(unfold YdEz;intros;exact I)(warm_closed op Op)(Yot op)(warm_check op Op)z site x(proj1 Mz)(reached_root _ _)I(Kz(cut_scanned op Op))Rs Mk))as Key.
pose proof(path_mapped _ _ _ _ M At)as Mx.
apply Yg9s in Mk;subst site;destruct Here as(_& <-).
exact(Y9l x _ _ _ _ _ Mx Key Enter).
Qed.
End QbYf.
Module QbYg.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qcx QjP Qk9 Qql QT Ql3 QU Qsu QFS QtG QQ QAp QfO Qax QsO QbDz Qac Qlh QJ Qaj Qa5 QN Qk4 QSE Qn2 Qar.
Open Scope N_scope.
Import Parameters SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Lemma YgR0 {F}(s t:state 64 F) (rec:word 64)err:mapped s ->YZ s ->child_arena s rec ->evaluate(snd YyG,s)=(Some(Exception evm_tag err),t) -> (forall k,k<>strlit "scratch_ptr" ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) /\ (forall a,w2n a<scratchStart \/w2n rec<=w2n a ->memory t a=memory s a).
Proof.
intros M Ga Ar Run.
destruct(YEL _ _ _ QFS.child_binding_cut _ _ _ _ _ _(reached_root _ s)Run)as[Early|(v&last&Path&Here&Bind)].
{ pose proof(Ygp _(@Yd3e F)_ child_prefix_is_read_only s t _(proj1 M)Early)as Same.
split;intros;[now rewrite(f_equal snd Same:globals t=globals s)|now rewrite(f_equal fst Same:memory t=memory s)]. }
destruct(Ykp _ _ _ _ _ Path _ _ Bind)as(z&Back&Exit);rewrite Run in Back;injection Back as<-.
destruct(YfM _ _ _ _ _ Path)as(w&Prefix&Data).
pose proof(Ygp _(@Yd3e F)_ child_prefix_is_read_only s w None(proj1 M)Prefix)as Keep0.
pose proof(path_mapped _ _ _ _ M Here)as Mv.
assert(MGv:Yx v=Yx s)by exact(eq_trans(eq_sym Data)Keep0).
assert(Cv:code v=Yi)by(rewrite(YlT _ _ _ _ Here);exact(proj1 M)).
unfold QFS.child_msg_site,Ybl in Bind,Here;rewrite YapW in Bind,Here.
assert(Avoid:@YbOB F(strlit "child_message")).
{ intros vs p ls rt Look x y ex Code Bad;destruct(YKJ x vs p ls rt Look)as(-> &_).
exact(Yj1(Yh guestFn_child_message,x)Code ltac:(vm_compute;reflexivity)_ _ Bad ex eq_refl). }
destruct(Yd6X true _ _ _ _(strlit "cm")One(strlit "child_message")YapV launch_tail err Cv Avoid Here Bind)as(vs&b&ls&rt&val&mid&fin&Args&Look&R&Body&Launch&Tail&End).
rewrite Cv in Look;destruct(YKJ(dec_clock v)vs b ls rt Look)as(-> &gas&bank&Typed).
destruct Ar as(fp&sp&Fp&Sp&Ofs).
assert(Gv:globals v=globals s)by exact(f_equal snd MGv).
assert(Fpv:FLOOKUP(globals v)(strlit "frame_mem_ptr")=Some(ValWord fp))by(rewrite Gv;exact Fp).
assert(Spv:FLOOKUP(globals v)(strlit "scratch_ptr")=Some(ValWord sp))by(rewrite Gv;exact Sp).
destruct(YSt(set_locals ls(dec_clock v))mid fp sp val Cv Spv Fpv ltac:(lia)Body)as(m& -> &Lo&Hi&Gm).
destruct(YX6(set_locals ls(dec_clock v))mid fp sp gas bank(ValWord m)Cv Spv Fpv ltac:(lia)Typed Body)as(region&Rlo&Rhi&Outside).
lazymatch type of Tail with evaluate(_,?u)=_=>set(site:=u)in*end.
assert(Cm:Ya site(strlit "cm")m)by(unfold site,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Cs:code site=Yi)by(rewrite(YlT _ _ _ _ Launch);exact(proj1 M)).
pose proof(YfR6 site fin m err Cs Cm Tail)as Same.
pose proof(eq_trans Exit End)as SF.
assert(Final:Yx t=Yx mid)by(exact(eq_trans(f_equal(@Yx F)SF)Same)).
split.
- intros k Ne;cbn[set_locals dec_clock set_clock globals]in Gm;rewrite(f_equal snd Final:globals t=globals mid),Gm,Gv,FLOOKUP_UPDATE.
destruct(decide _)as[E|_];[contradiction Ne;exact(eq_sym E)|reflexivity].
- destruct Ga as(hp&f&p& (_&Fp0&_) & (_&_&Low&_)).
rewrite Fp in Fp0;injection Fp0 as<-.
intros a A;rewrite(f_equal fst Final:memory t=memory mid),<-(f_equal fst MGv:memory v=memory s).
apply Outside;unfold Yye;lia.
Qed.
End QbYg.
Module QbYh.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Q71 QCi QNq QI2 QbYc QT Qsu QCe QbK Qao Qam Qbj QaG Q61 QbDs Qfs QQ QfO QuO Qac QJ Qab Qaj QN Qk4 QbDx.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Import ListNotations.
Section Rejection.
Context {F:Type}(h initial:state 64 F)(bs tx msg fence first ev rec a:word 64).
Local Abbreviation W:=(fun x=>Ylr h x bs tx msg fence first ev rec a/\refund_path initial x).
Hypotheses(Fr:YH ev)(Gap:w2n rec+104<=w2n ev)(Clear:YeR ev rec a) (Away:forall i,List.In i Ykg ->a<>(ev+n2w i)%w).
Lemma YgR1(s t:state 64 F)err:mapped s ->W s ->evaluate(YR3,s)=(Some(Exception evm_tag err),t) ->W t.
Proof.
intros M Wx Run;rewrite reject_refund_shape in Run.
destruct(YGX(Yvo 64 "gas")_ s t err(proj1 M)eq_refl Run)as(u&A&Rest).
destruct(YGX(Yvo 72 "reservoir")_ u t err(proj1(YI _ _ _ _ A M))eq_refl Rest)as(v&B&End).
destruct(YGX Yqy _ v t err(proj1(YI _ _ _ _ B(YI _ _ _ _ A M)))ltac:(vm_compute;reflexivity)End)as(w&Cond&Push).
pose proof(YgQu h initial bs tx msg fence first ev rec a Fr Gap Away s u(YfH(strlit "ev")64)(Op asm.Add[Ybb(strlit "ev")64;Var Local(strlit "gas")])eq_refl Wx A)as Wu.
pose proof(YgQu h initial bs tx msg fence first ev rec a Fr Gap Away u v(YfH(strlit "ev")72)(Op asm.Add[Ybb(strlit "ev")72;Var Local(strlit "reservoir")])eq_refl Wu B)as Wv.
pose proof(YI _ _ _ _ B(YI _ _ _ _ A M))as Mv.
destruct(YgQv h initial bs tx msg fence first ev rec a Fr Gap Away v w Mv Wv Cond)as(Qw&Path).
split.
2:{ refine(refund_trans initial w t Path _).
exact(refund_stack _ w t ev rec 2 _ reject_push_effect(YI _ _ _ _ Cond Mv)Fr(proj1(proj1(proj2 Qw)))Push eq_refl). }
exact(watch_stack YKe h w t ev rec 2 _ bs tx msg fence first a reject_push_effect(YI _ _ _ _ Cond Mv)Fr Gap Clear Push eq_refl Qw).
Qed.
End Rejection.
Lemma YgR2 {F}(h pre en mid t:state 64 F)f prefix ev err:mapped h ->evaluate(prefix,h)=(None,pre) ->Yx pre=Yx en ->reached(Yh f)h Ybl en ->YF en ev ->empty_word en ->evaluate(Ybl,en)=(Some(Exception evm_tag err),mid) ->Yj t=Yj mid ->YsR pre t ev \/ (exists u last,globals u=globals en/\YsR pre u ev/\reached Ybl en(snd YyG)u/\ evaluate(snd YyG,u)=(Some(Exception evm_tag err),last) /\Yj t=Yj last).
Proof.
intros M Run Eq R Ev(empty&Empty)Throw Exit.
pose proof(path_mapped _ _ _ _ M R)as Me.
pose proof(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
destruct(YfR3 en mid ev empty err(proj1 Me)Ev Empty Throw)as(u&last&branch&Cases&At&Branch&End&Gl&Mem).
pose proof(path_mapped _ _ _ _ Me At)as Mu.
assert(Heap:YlS pre en).
{ split;[exact(f_equal snd(eq_sym Eq))|split;[rewrite D,(proj2 M),(proj2 Me);reflexivity|split]].
- rewrite B;exact(reached_byte_order _ _ _ _ R).
- intros b _;rewrite(f_equal fst Eq:memory pre=memory en);reflexivity. }
assert(Head:YsR pre u ev).
{ intros o bs tx msg fence first rec a Fr Gap Cls Away(Regions&Cell).
refine(YgQt o pre bs tx msg fence first ev rec a Fr Gap Away en u Gl _ _ _ _).
- now rewrite(proj2 Me),(proj2 Mu).
- exact(Qbj.reached_byte_order _ _ _ _ At).
- intros addr Safe;apply Mem;intros i I;apply Safe;cbn[Ykg List.In]in*;tauto.
- exact(conj(conj(YXk o pre en _ _ _ _ _ Heap Regions) (cellP_data pre en ev rec a _(eq_sym Eq)Cell))(refund_memory pre en Heap)). }
destruct Cases as[->| ->].
- left;intros o bs tx msg fence first rec a Fr Gap Cls Away Q.
exact(watch_move o pre bs tx msg fence first ev rec a last t(eq_trans Exit End) (YgR1 o pre bs tx msg fence first ev rec a Fr Gap Cls Away u last err Mu(Head o bs tx msg fence first rec a Fr Gap Cls Away Q)Branch)).
- right;exists u,last;exact(conj Gl(conj Head(conj At(conj Branch(eq_trans Exit End))))).
Qed.
End QbYh.
Module QbYi.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qlz QI2 QbYc QbYg QbYh QZ QT Ql3 Qaa QbK QaG Qqh QQ QfO QxJ Qac QJ Qab Qaj Qly QN Qk4 Qae Qar.
Open Scope N_scope.
Import Parameters SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Theorem YgR3 {F}(h pre en mid t:state 64 F)f prefix ev err:mapped h ->evaluate(prefix,h)=(None,pre) ->Yx pre=Yx en ->reached(Yh f)h Ybl en ->YF en ev ->empty_word en ->YZ en ->evaluate(Ybl,en)=(Some(Exception evm_tag err),mid) ->Yj t=Yj mid ->YsR pre t ev.
Proof.
intros M Run Eq R Ev Empty Ga Throw Exit.
destruct(YgR2 h pre en mid t f prefix ev err M Run Eq R Ev Empty Throw Exit)as[Done|(u&last&G&Head&At&Branch&End)];[exact Done|].
pose proof(path_mapped _ _ _ _(path_mapped _ _ _ _ M R)At)as Mu.
assert(Gu:YZ u)by(unfold YZ,YaI in*;rewrite G;exact Ga).
intros o bs tx msg fence first rec a Fr Gap Cls Away Q.
destruct(Head o bs tx msg fence first rec a Fr Gap Cls Away Q)as((Reg&Sx&Bank&Old) &Path).
assert(Ar:child_arena u rec).
{ destruct Sx as((_&_&_&b&sp&c&fp&top&_&_&_&_&_&_&_&T&Fp&Low&Ord&_) & (b1&c1&t1&_&_&T1&Tr&_) &_).
rewrite T in T1;injection T1 as<-;exists fp,top;auto. }
destruct(YgR0 u last rec err Mu Gu Ar Branch)as(Keys&Words).
destruct(evaluate_invariants _ _ _ _ Branch)as(Dom&_&Be&_).
refine(watch_move o pre bs tx msg fence first ev rec a last t End _).
split.
2:{ refine(refund_trans pre u last Path(refund_scratch _ _ _ _ Branch Keys _));intros;apply Words;lia. }
split.
- refine(Yqz o u last _ _ _ _ _ Reg _).
intros owns O;exists owns;split;[|auto].
pose proof O as(hp&_&_&_&Hp&Al&Max&_).
refine(Yt7 u last _ _ _ _ _ owns hp hp O _).
constructor;[exact Hp|unfold Yn;rewrite Keys by discriminate;exact Hp|exact Al|exact(conj(N.le_refl _)Max)|apply Keys;discriminate|apply Keys;discriminate|exact Dom|exact Be|].
intros loc Bound;apply Words;change(w2n hp<=scratchStart)in Max;lia.
- split;[exact(proj1(YfxJ u last u ev rec err Mu Fr Gap Gu Ar(conj Sx(fun _ _=>eq_refl))Branch))|split].
+pose proof Fr as(Pf&Roof&_);change scratchEnd with 2965299200 in Roof.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros;apply Yo;change(dimword 64)with 18446744073709551616;lia).
intros base cap L8 L232;unfold Yl in L8,L232;rewrite Words in L8,L232 by(right;rewrite Off by lia;lia).
exact(Bank base cap L8 L232).
+rewrite Words;[exact Old|right;exact(proj1(proj2(proj2 Cls)))].
Qed.
Lemma Y0u {F}(s:state 64 F)ev:YsR s s ev.
Proof. intros o bs tx msg fence first rec a Fr Gap Cls Away Q;exact(conj Q(YC6 s s eq_refl)). Qed.
Theorem YgR4 {F}(h pre en mid t:state 64 F)f ev err:mapped h ->evaluate(Ydw(Yh f),h)=(None,pre) ->Yx pre=Yx en ->reached(Yh f)h Ybl en ->YF en ev ->empty_word en ->YZ en ->evaluate(Ybl,en)=(Some(Exception evm_tag err),mid) ->Yj t=Yj mid ->YsR pre t ev.
Proof. exact(YgR3 h pre en mid t f(Ydw(Yh f))ev err). Qed.
End QbYi.
Module QPc.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qbr QiP QT Qag Qaw Qav QMm Qck Qda QaG Qah QQ Qai Qci QfT QJ Qaj Qly QEv QN QG Qk4 Qar.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import ListNotations.
Definition YgR5(p:prog 64):=match p with|Dec k _(Var Global g) (Seq(Call _ f _)_) =>bool_decide(k=strlit "empty") &&bool_decide(g=strlit "evm_empty") &&bool_decide(f=strlit "set_retdata") |_=>false end.
Example generic_observer:YgR5 Ybl=true.
Proof. reflexivity. Qed.
Example generic_closed:forallb(YaF YgR5 YmW)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Example generic_init:forallb(YaF YgR5 YjX)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Definition YgR6 f:=bool_decide(f=strlit "frame_mem_alloc" \/f=strlit "trap_with").
Example extra_closed:forallb(Qag.entry_ok scratch_key YgR6)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Definition YgR7 f:=YgR6 f||YdcD f.
Lemma YgR8 {F} sp:@YsZ(YmF sp)F YgR7.
Proof.
intros f Q;unfold YgR7 in Q;apply orb_true_iff in Q as[Pure|Ext];[|exact(YdcE sp f Ext)].
intros vs pc ls sh L s t v M S E.
destruct(FLOOKUP Yi f)as[[args[b shape]]|]eqn:Decl;unfold lookup_code in L;rewrite Decl in L;[|discriminate L].
destruct(_&&_)%bool in L;[injection L as<- _ _|discriminate L].
unfold YmF in*;rewrite(Yap _ _ extra_closed(_,set_locals ls s)(proj1 M)(YazV _ _ _ _ _ _ extra_closed Decl Pure)_ _ E);exact S.
Qed.
Definition YgR9:=YdcF++List.map strlit["stack_pop";"st_be32";"bswap64";"st_be64";"to_address_masked";"u256_is_zero";"sat_word";"add_sat";"ceil32";"words_of";"mul64x64";"memory_gas_cost";"extend_memory_cost1";"extend_memory_cost2";"htab_has";"is_warm_address";"charge_gas";"warm_address";"ext_code_of";"is_valid_delegation";"calculate_delegation_cost";"calculate_message_call_gas";"frame_mem_alloc";"extend_memory"].
Definition YgRA:=Eval vm_compute in fold_left YqW YgR9 YgR7.
Definition YgRB f:=arena_check YgRA(Ydw(Yh f)) &&keeps_key(strlit "ev")Ynj(Ydw(Yh f)).
Lemma YgRC:YgRB guestFn_op_staticcall=true/\YgRB guestFn_op_delegatecall=true.
Proof. vm_compute;split;reflexivity. Qed.
Lemma Ywc input ctxt s0 k lower en:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start Ybl en ->lower<=clock en ->YZ en.
Proof.
intros D start U P R Time.
refine(Yli YgR5 start en Ybl lower generic_closed generic_init _ _ _ _ _ _(Yac guestAst _ s0 D)U P generic_observer R Time).
- reflexivity.
- reflexivity.
- vm_compute;reflexivity.
- intros;reflexivity.
- intros;reflexivity.
- exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
Qed.
Lemma prefix_room {F} f(h pre en:state 64 F)ev(rec:word 64): (f=guestFn_op_staticcall \/f=guestFn_op_delegatecall) ->mapped h ->YF h ev -> (exists sp,FLOOKUP(globals h)(strlit "scratch_ptr")=Some(ValWord sp) /\w2n sp<=w2n rec) ->evaluate(Ydw(Yh f),h)=(None,pre) ->Yx pre=Yx en ->YZ en ->exists fp sp,YF en ev/\FLOOKUP(globals en)(strlit "frame_mem_ptr")=Some(ValWord fp) /\ FLOOKUP(globals en)(strlit "scratch_ptr")=Some(ValWord sp) /\ w2n fp<=w2n sp<=w2n rec.
Proof.
intros K M Ev(sp&Sp&Side)E Data(hp&f1&s1& (_&Fp1&Sp1) & (_&_&_&Bound&_)).
assert(Ok:YgRB f=true)by(destruct K as[->| ->];apply YgRC).
unfold YgRB in Ok;apply andb_true_iff in Ok as(A&B).
pose proof(Ypm YqW(@YsZ(YmF sp)F) (@YDq(YmF sp)(YWb sp)F)YgR9 YgR7(YgR8 sp))as Env.
assert(Keep:YmF sp(globals pre))by exact(Ypr _(YWb sp)_ Env _ A h pre _ M Sp E Logic.I).
change(FLOOKUP(globals pre)(strlit "scratch_ptr")=Some(ValWord sp))in Keep.
rewrite(f_equal snd Data:globals pre=globals en),Sp1 in Keep;injection Keep as<-.
exists f1,s1;split;[|split;[exact Fp1|split;[exact Sp1|lia]]].
unfold YF;rewrite<-(f_equal snd Data:globals pre=globals en).
exact(eq_trans(Yap _ _(proj1 active_writer_table)(Ydw(Yh f),h)(proj1 M)B _ _ E)Ev).
Qed.
End QPc.
Module QbYj.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qbn QbYi QbYc QbDw QFI QPc QbWa QbYb QbWf QT QU QaF Qao QaG Qfo QbJ QaM QQ QbM Qjy Qbd Qac Qai Qaz Qqp QbF3 QJ Qab Qaj Qly QgH QY QN QG Qap Qk4 QFf.
Open Scope N_scope.
Local Opaque evaluate Yi dispatcher guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Definition YgRD(start s y:S)op(Fail:S->word 64->Prop):Prop:=exists h f t,(f=guestFn_op_staticcall \/f=guestFn_op_delegatecall) /\ Yh(Yax op)=Yh f/\ (reached QG.entry_call start(Yh f)h/\reached Yz s(Yh f)h) /\ Yj h=Yj(YaY s(n2w op)) /\ ((exists exn ev0,YF s ev0/\evaluate(Yh f,h)=(Some(Exception(strlit "EvmErr")exn),t) /\ ((evaluate(Ydw(Yh f),h)=(Some(Exception(strlit "EvmErr")exn),t) /\Fail t ev0) \/exists pre en mid,evaluate(Ydw(Yh f),h)=(None,pre) /\Yx pre=Yx en/\ reached(Yh f)h Ybl en/\Ymv en/\ evaluate(Ybl,en)=(Some(Exception(strlit "EvmErr")exn),mid) /\Yj t=Yj mid/\ YsR pre t ev0/\Fail pre ev0) /\ exists z u,Yj z=Yj t/\evaluate(YwR,set_var(strlit "err")exn(set_locals(locals s)z))=(None,u) /\Yj y=Yj u) \/ (exists value en mid flag,evaluate(Yh f,h)=(Some(panSem.Return value),t) /\ Yj y=Yj t/\reached(Yh f)h Ybl en/\ evaluate(Ybl,en)=(Some(panSem.Return flag),mid) /\Ymv en/\ (exists ev pre,YF s ev/\YF en ev/\YgQr en mid ev flag/\ evaluate(Ydw(Yh f),h)=(None,pre) /\Yx pre=Yx en/\ YsR pre y ev/\Fail pre ev))).
Lemma YgRE input ctxt s0 k s u y op j ev rec lower(Fail:S->word 64->Prop):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->lower<=clock u ->YF s ev ->YH ev ->w2n(rec:word 64)+104<=w2n ev -> (exists sp,FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) /\w2n sp<=w2n rec) -> (op=244 \/op=250) ->reached QG.entry_call start Yz s ->mapped s ->eval s Yaq=Some(ValWord(n2w op)) ->evaluate(Yz,s)=(None,u) ->source_work YE Yz s=Some j ->Yj y=Yj u ->YIG y ->(forall pre,YsR pre y ev ->Fail pre ev) -> (forall pre t z u exn,YsR pre t ev ->mapped t ->Yj z=Yj t ->FLOOKUP(locals z)(strlit "err")=Some exn ->evaluate(YwR,z)=(None,u) ->Yj y=Yj u ->Fail pre ev) ->YgRD start s y op Fail.
Proof.
intros D start U P Time Ev Fr Gap Scratch Op Root M Fetch Call W End Bad Loss Caught.
pose proof(YiG _ s s u(n2w op)(proj1 M)(reached_root _ _)Fetch Call)as DL.
assert(Hop:Ya(YaY s(n2w op))(strlit "op")(n2w op)).
{ unfold Ya,YaY;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|Nq];[reflexivity|contradiction Nq;reflexivity]. }
assert(Cen:code(YaY s(n2w op))=Yi)by exact(proj1 M).
assert(B:exists f,(f=guestFn_op_staticcall \/f=guestFn_op_delegatecall) /\Yh(Yax op)=Yh f)by(destruct Op as[->| ->];[exists guestFn_op_delegatecall|exists guestFn_op_staticcall];auto).
destruct B as(f&Kind&Fb).
destruct(Yg2 s u _ j(proj1 M)Fetch Call W)as(z&jj&J& [(rv&Run& -> &_)|(exn&hh&Run&Handler&HH&_)]).
- destruct(YerF _ s _ z op rv Op Cen Hop DL Run)as(h&t&value&AtH&En&HRun&HEnd).
rewrite Fb in AtH,HRun.
exists h,f,t;split;[exact Kind|split;[exact Fb|split;[exact(conj(reached_trans _ _ _ _ _ _ Root AtH)AtH)|split;[exact En|right]]]].
assert(Mh:mapped h)by(change(mapped(Yj h));rewrite En;exact M).
assert(K:exists op,(op=244 \/op=250) /\fst(Ylp(Yh f))=fst(Ylp(Ypt op)))by(destruct Kind as[->| ->];[exists 250|exists 244];auto).
destruct K as(op0&Op0&Args).
assert(Cut:prefix_target YgC[] (Yh f)=Some(DecCall(strlit "started")One(strlit "generic_call")(fst(Ylp(Yh f)))QFI.after_started))by(destruct Kind as[->| ->];reflexivity).
destruct(YfR1 op0 _ h t value Op0 Args Cut Mh HRun)as(pre&en&mid&flag&post&fin&Prefix&Data&R&E&Q&One&Fp0&Mp&Tail&Exit).
assert(F:Yj y=Yj t)by(rewrite End;exact HEnd).
exists value,en,mid,flag;split;[exact HRun|split;[exact F|split;[exact R|split;[exact E|split;[exact Q|]]]]].
pose proof(reached_trans _ _ _ _ _ _ AtH R)as Inside.
pose proof(reached_trans _ _ _ _ _ _ Root Inside)as ReachG.
pose proof(Ya8 _ _ _ _ _ _ _ _ Inside Call E)as Le.
pose proof(evaluate_clock _ _ _ _ E)as Le'.
pose proof(Ywc input ctxt s0 k lower en D U P ReachG ltac:(lia))as Ga.
assert(G:globals h=globals s)by exact(f_equal globals En).
destruct(prefix_room f h pre en ev rec Kind Mh ltac:(unfold YF;rewrite G;exact Ev)ltac:(rewrite G;exact Scratch)Prefix Data Ga)as(fp&sp&A&Fp&Sp&Bound).
destruct(YeV input ctxt s0 k _ _ en(strlit "evm_empty")D ReachG(or_introl eq_refl))as(empty&Empty).
exists ev,pre;split;[exact Ev|split;[exact A|]].
assert(Depth:YgQr en mid ev flag).
2:{ split;[exact Depth|split;[exact Prefix|split;[exact Data|]]].
pose proof(YgQy h pre en mid post fin y f ev flag value Mh Prefix Data R Depth Fp0 Mp Tail(eq_trans F Exit))as Rt;exact(conj Rt(Loss pre Rt)). }
apply(YgQs en mid ev empty flag(proj1(path_mapped _ _ _ _ Mh R))A Empty E).
intro H;pose proof(One H)as Eq;rewrite H in E.
refine(YgLt input ctxt s0 k en mid ev rec[]D ReachG A Ga(ex_intro _ fp(ex_intro _ sp(conj Fp(conj Sp Bound)))) (conj Fr(conj Gap _)) (or_introl Q)E(YgLp y mid _ Bad)).
+intros a I;inversion I.
+exact(f_equal(@Yx _)(eq_trans F Eq)).
- destruct(YfXV _ s _ z op exn Op Cen Hop DL Run)as(h&t&AtH&En&HRun&HEnd).
rewrite Fb in AtH,HRun.
exists h,f,t;split;[exact Kind|split;[exact Fb|split;[exact(conj(reached_trans _ _ _ _ _ _ Root AtH)AtH)|split;[exact En|left]]]].
assert(Mh:mapped h)by(change(mapped(Yj h));rewrite En;exact M).
assert(Lost:forall pre,YsR pre t ev ->Fail pre ev).
{ intros pre Rt;exact(Caught pre t(set_var(strlit "err")exn(set_locals(locals s)z))u exn Rt(YI _ _ _ _ HRun Mh)HEnd eq_refl Handler End). }
exists exn,ev;split;[exact Ev|split;[exact HRun|split;[|exists z,u;exact(conj HEnd(conj Handler End))]]].
assert(K:exists op,(op=244 \/op=250) /\fst(Ylp(Yh f))=fst(Ylp(Ypt op)))by(destruct Kind as[->| ->];[exists 250|exists 244];auto).
destruct K as(op0&Op0&Args).
assert(Cut:prefix_target YgC[] (Yh f)=Some(DecCall(strlit "started")One(strlit "generic_call")(fst(Ylp(Yh f)))QFI.after_started))by(destruct Kind as[->| ->];reflexivity).
destruct(YfR2 op0 _ h t exn Op0 Args Cut Mh HRun)as[Early|(pre&en&mid&Prefix&Data&R&Q&E&F)].
+left;exact(conj Early(Lost t(Y0u t ev))).
+right;exists pre,en,mid;refine(conj Prefix(conj Data(conj R(conj Q(conj E(conj F _)))))).
pose proof(reached_trans _ _ _ _ _ _ AtH R)as Inside.
pose proof(reached_trans _ _ _ _ _ _ Root Inside)as ReachG.
pose proof(Ya8 _ _ _ _ _ _ _ _ Inside Call E)as Le.
pose proof(evaluate_clock _ _ _ _ E)as Le'.
pose proof(Ywc input ctxt s0 k lower en D U P ReachG ltac:(lia))as Ga.
assert(G:globals h=globals s)by exact(f_equal globals En).
destruct(prefix_room f h pre en ev rec Kind Mh ltac:(unfold YF;rewrite G;exact Ev)ltac:(rewrite G;exact Scratch)Prefix Data Ga)as(fp&sp&A&_).
destruct(YeV input ctxt s0 k _ _ en(strlit "evm_empty")D ReachG(or_introl eq_refl))as(empty&Empty).
pose proof(YgR4 h pre en mid t f ev exn Mh Prefix Data R A(ex_intro _ empty Empty)Ga E F)as Rt.
exact(conj Rt(Lost pre Rt)).
Qed.
  Lemma YgRF start s y op Fail:YgRD start s y op Fail ->exists h f ev pre r,(f=guestFn_op_staticcall \/f=guestFn_op_delegatecall) /\ Yh(Yax op)=Yh f/\ (reached QG.entry_call start(Yh f)h/\reached Yz s(Yh f)h) /\ Yj h=Yj(YaY s(n2w op)) /\YF s ev/\ evaluate(Ydw(Yh f),h)=(r,pre) /\YaZ r/\Fail pre ev.
Proof.
intros(h&f&t&Kind&Fn&Hit&Eq&Cases).
destruct Cases as[(exn&ev&E&_& [(Early&Bad)|(pre&en&mid&Prefix&_&_&_&_&_&_&Bad)] &_)| (v&en&mid&flag&_&_&_&_&_&ev&pre&E&_&_&Prefix&_&_&Bad)].
- exists h,f,ev,t,(Some(Exception(strlit "EvmErr")exn)).
exact(conj Kind(conj Fn(conj Hit(conj Eq(conj E(conj Early(conj eq_refl Bad))))))).
- exists h,f,ev,pre,None;exact(conj Kind(conj Fn(conj Hit(conj Eq(conj E(conj Prefix(conj Logic.I Bad))))))).
- exists h,f,ev,pre,None;exact(conj Kind(conj Fn(conj Hit(conj Eq(conj E(conj Prefix(conj Logic.I Bad))))))).
Qed.
End QbYj.
Module QbYk.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import asm.
Import lemmas.
Import SourceSemantics.
Import QZ QmN Qaa Qao QfB Qbd QwD QeC QN.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst dispatcher.
Import ListNotations.
Lemma YgRG {F}(a out:state 64 F)ev rec:YH ev ->YcF a ev rec -> (forall x,Yev a ev x ->scratchStart<=w2n x ->memory out x=memory a x) ->forall b len,YcH out ev b len ->YcH a ev b len.
Proof.
intros(Pf&Roof&_)Act K.
change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n ev)in Pf.
destruct Act as(tab&keys&nodes&ord&max&size&stride&Name&_& (O&NN&KK&T&Room) & (v&d&n&m&Slot&_&Hv&Lv&_) &_).
assert(Off:forall u i,w2n u+i<dimword 64 ->w2n(u+n2w i)%w=w2n u+i)by(intros;apply Yo;lia).
intros b len[Del|(q&c&P&D&Z&Rest)].
- left;refine(YCb a out ev tab b len Name _ _ Del).
+apply K;[left;exists tab;split;[exact Name|right;now left]|rewrite Off by(change(dimword 64)with 18446744073709551616;lia);lia].
+intros i I;assert(Sm:i<88)by(cbn in I;intuition lia).
apply K;[left;exists tab;split;[exact Name|right;right;left]|];rewrite Off by(change(dimword 64)with 18446744073709551616;lia);lia.
- right;unfold Yl in P,D,Z.
rewrite K in P by(first[left;exists tab;split;[exact Name|now left]|rewrite Off by(change(dimword 64)with 18446744073709551616;lia);lia]).
unfold Yl in Slot;rewrite Slot in P;injection P as<-.
assert(Header:forall i,List.In i[0;16] ->memory out(v+n2w i)%w=memory a(v+n2w i)%w).
{ intros i I;apply K;[right;exists v;split;[exact Slot|exists i;cbn in I|-*;tauto]|].
assert(i<=16)by(cbn in I;intuition lia);rewrite Off by(change(dimword 64)with 18446744073709551616;lia);lia. }
rewrite Header in D,Z by(cbn;auto).
exists v,c;exact(conj Slot(conj D(conj Z Rest))).
Qed.
End QbYk.
Module QbYl.
Import Parameters.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import Qlz Qjo QCi QbOX QbYk Qfg QbWX QbSI QI2 QbYc QDp Qas QdU Qvx QbQw QmN Qaa Qao QaG QaE Qfs Qbz Qbd QwD QeC QaQ QN QbYa QdZ Q61.
Open Scope N_scope.
Local Opaque evaluate Yi dispatcher guestAst.
Import ListNotations.
Section Prefix.
Context {F:Type}(s pre:state 64 F)(ev bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Definition YEa:Prop:= (forall rec a,YH ev ->w2n rec+104<=w2n ev ->YeR ev rec a ->Ye9 ev rec a ->cellP s ev rec a(memory s a) ->Ylr s pre bs tx msg fence first ev rec a) /\ (forall L,YbL s bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo L ->YbL pre bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo L) /\ (forall ws item kb,YbS s ws item kb bs pl rows n bo arr tx log builder msg fence first ->YbS pre ws item kb bs pl rows n bo arr tx log builder msg fence first).
Definition YgRH(t:state 64 F):Prop:=forall rec a,YH ev ->w2n rec+104<=w2n ev ->YeR ev rec a -> (forall i,List.In i Ykg ->a<>(ev+n2w i)%w) ->Ye9 ev rec a ->Ylr s pre bs tx msg fence first ev rec a ->Yfm s t bs tx msg fence first/\memory t a=memory s a/\YF t ev/\ (forall L,YbL pre bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo L ->YbL t bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo L) /\ (forall ws item kb,YbS pre ws item kb bs pl rows n bo arr tx log builder msg fence first ->YbS t ws item kb bs pl rows n bo arr tx log builder msg fence first).
Lemma YgRI start t root stack rec tail l kb:w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l s ->Ycx s bs tx msg fence first((ev,rec)::tail) ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->YfY s bs pl rows n bo arr tx log buf address msg fence first lo ->YgRH t ->YEa ->YfY t bs pl rows n bo arr tx log buf address msg fence first lo.
Proof.
intros Before After N X C(ws&item&L0&Work&PW&Placed&Loc&Prefix&Gap0&Live) ((Res&Pack) &Clear&Capacity)Tail(Watch&Preserve&CacheStep).
pose proof(proj1(proj1 X))as(E&R&_).
destruct(YaL _ _ _ N)as((Fr&Gap&_) &_).
destruct(proj1 Prefix)as(hp&Hp&_&Hi&_).
pose proof Fr as(Pf&Roof&_);change scratchEnd with 2965299200 in Roof.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros;apply Yo;change(dimword 64)with 18446744073709551616;lia).
pose proof(proj1(proj1(proj2 X)))as Full.
assert(Keep:forall x,Yev s ev x ->scratchStart<=w2n x ->Yfm s t bs tx msg fence first/\memory t x=memory s x/\YF t ev/\ (forall L,YbL pre bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo L ->YbL t bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo L) /\ (forall w q k,YbS pre w q k bs pl rows n bo arr tx log builder msg fence first ->YbS t w q k bs pl rows n bo arr tx log builder msg fence first)).
{ intros x Own High.
destruct(Y8N s root stack ev rec tail l hp x N X Hp Hi Own High)as(Cls&Away&Cell).
destruct(YFB s root stack ev rec tail l hp N X Hp Hi x Own High)as(_&Hand&_).
exact(Tail rec x Fr Gap Cls Away Hand(Watch rec x Fr Gap Cls Hand Cell)). }
assert(Header:Yev s ev(ev+n2w 88)%w).
{ destruct Full as(tab&keys&nodes&ord&max&size&stride&Name&_).
left;exists tab;split;[exact Name|now left]. }
destruct(Keep _ Header ltac:(rewrite Off by lia;lia))as(Transfer&_&Et&Row&CacheEnd).
assert(Id:forall e,YF t e ->e=ev).
{ intros e Ae;unfold YF in Ae,Et;rewrite Et in Ae;now injection Ae. }
pose proof(YgRG s t ev rec Fr Full(fun x A H=>proj1(proj2(Keep x A H))))as Stable.
pose proof(CacheEnd ws item kb(CacheStep ws item kb Prefix))as Ct.
split;[split|split].
4:{ exact(Yfz7 s t ev rec E Id Capacity Fr Full(fun x A H=>proj1(proj2(Keep x A H)))). }
- intros e Ae header data cap Slot Data Size Small Heap;rewrite(Id e Ae)in Slot.
assert(Alloc:YcH t ev data(8*cap)).
{ right;exists header,cap;auto 8. }
pose proof(Stable _ _ Alloc)as Old.
assert(Owned:exists owns,Y7 s bs tx msg fence first owns/\owns data(8*cap)).
{ destruct Old as[Del|(q&c&S&D0&Z&Low&High&Eq)].
- destruct C as(owns&Rt&O);exists owns;exact(conj Rt(proj1(O ev rec(or_introl eq_refl)_ _ Del))).
- rewrite Eq;exact(proj2(Res ev E q data c S D0 Z Low High)). }
destruct Owned as(owns&Rt&Own).
destruct(Transfer owns Rt)as(more&T&Add).
split;[|exists more;exact(conj T(Add _ _ Own))].
destruct Old as[Del|(q&c&S&D0&Z&Low&High&Eq)].
+destruct C as(other&Ro&O);exact(proj2(O ev rec(or_introl eq_refl)_ _ Del)).
+exact(proj1(Res ev E q data c S D0 Z Low High)).
- intros e Ae;rewrite(Id e Ae).
destruct(YMQ s s ev bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo(Pack ev E))as(items&Rows&Apart).
refine(Y6d t ev bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo items _ _).
+exact(Row items(Preserve items Rows)).
+intros r I b len c z Alloc Seg;exact(Apart r I b len c z(Stable b len Alloc)Seg).
- intros e Ae(w&q&b&len&c&z&Cache&Alloc&Seg&Rest);rewrite(Id e Ae)in Alloc.
destruct(live_cache_unique t ws item w q(proj1 Ct)Cache)as(Ew&Eq);subst w q.
apply(Clear ev E);exists ws,item,b,len,c,z;exact(conj(proj1 Prefix)(conj(Stable b len Alloc)(conj Seg Rest))).
Qed.
Lemma YgRJ start t root stack rec tail l kb:w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l s ->Ycx s bs tx msg fence first((ev,rec)::tail) ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->YfY s bs pl rows n bo arr tx log buf address msg fence first lo ->YsR pre t ev ->YEa ->YfY t bs pl rows n bo arr tx log buf address msg fence first lo.
Proof.
intros Before After N X C Live Head Tail.
refine(YgRI start t root stack rec tail l kb Before After N X C Live Head _).
intros r a Fr Gap Cls Away Hand Watch.
destruct(Tail s bs tx msg fence first r a Fr Gap Cls Away Watch)as((Regions& ((Et&_) &_) &_&Eq) &Path).
refine(conj Regions(conj Eq(conj Et(conj _ _)))).
- intro L;exact(YIa pre t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Path).
- intros ws item key;exact(YH9 pre t ws item key bs pl rows n bo arr tx log builder msg fence first Path).
Qed.
End Prefix.
End QbYl.
Module QbYm.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QeU Qbc QgS Qjc QNq QN4 Qas QNz QT QU Qky Qaa QbE QaU QsY QSG QAe Q3O QQ QWm Qbz QbFh QRj QeY Qac QjF QlM QoC QeL QJ Qab Qaj QlW QN QdS QHJ Qak.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Definition YgRK {F}(s t:state 64 F)ev:=forall a,YNO ev a ->memory t a=memory s a.
Lemma YgRL {F} body(start s t o:state 64 F)root stack ev rec tail l bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qas.builder_region)msg fence first a b key sh q r:mapped start ->reached body start(panLang.DecCall key sh(strlit "stack_pop")[]q)s ->Yck o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b s ->evaluate(panLang.DecCall key sh(strlit "stack_pop")[]q,s)=(r,t) ->Yah r ->Yck o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b t/\(YgRK s t ev/\YlS s t) /\(Yae s ev ->Yae t ev) \/exists u last v,reached body start q u/\mapped u/\Yck o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b u/\ (YgRK s u ev/\YlS s u) /\(Yae s ev ->Yae u ev) /\locals u=locals s|+ (key,v) /\evaluate(q,u)=(r,last) /\Yj t=Yj last.
Proof.
intros Mst Site(N&Ix&LF&LH)E Fl.
pose proof(path_mapped _ _ _ _ Mst Site)as Ms.
destruct(YaL _ _ _ N)as((Fr&Gap&_) &_).
destruct(Yiz body start s t key sh _[]q r Site E Fl)as(bd&ls&rt&r0&z&Entry&In&Body&Fl0&Cases).
assert(Se:YcP(strlit "stack_pop")=true)by(vm_compute;reflexivity).
assert(Iz:rj_inv o ev rec tail l bs tx msg fence first z).
{ destruct Ix as(Lx&Cx&Ox).
destruct(YfGy body start root stack ev rec tail l bs tx msg fence first Mst N(panLang.DecCall key sh(strlit "stack_pop")[]q)(strlit "stack_pop")[]Se(conj eq_refl eq_refl)s bd ls rt r0 z Site(conj Lx Cx)Entry Body Fl0)as(Lz&Cz).
destruct(YkT body start o ev rec(panLang.DecCall key sh(strlit "stack_pop")[]q)(strlit "stack_pop")[]Mst Fr Gap Se(conj eq_refl eq_refl)s bd ls rt r0 z Site(conj(proj1 Lx)Ox)Entry Body Fl0)as(_&Oz).
exact(conj Lz(conj Cz Oz)). }
pose proof(YVa s ev(strlit "stack_pop") []1 bd ls rt r0 z eq_refl Ms Fr(proj1(proj1 LF))Entry Body Fl0)as Heap.
assert(Cells:YgRK s z ev).
{ exact(proj2(Y36 s ev(strlit "stack_pop") []1 bd ls rt r0 z eq_refl Ms Fr(proj1(proj1 LF))Entry Body Fl0)). }
destruct Cases as[(v& -> &Next&last&Tail&Ft)|(tag&ex& -> & -> &Ft)];[right|left].
2:{
destruct Entry as(vs&A&Look&_).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Ms)YGu Look)as Eb;subst bd.
pose proof(YQX(set_locals ls(dec_clock s))z tag ex(proj1 Ms)Body)as Mem.
split;[|split;[split;[intros i I;rewrite(f_equal(@memory 64 _)Ft:memory t=memory z);exact(Cells i I)|exact(YfeV s z t Ft Heap)]|]].
2:{ exact(Yee s t ev(eq_trans(f_equal(@Yx _)Ft)Mem)). }
destruct(evaluate_invariants _ _ _ _ Body)as(D&_&B&_).
apply(Ygq o z t root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b Ft).
exact(Y7g o s z root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b Mem D B(conj N(conj Ix(conj LF LH)))). }
set(u:=set_var key v(set_locals(locals s)z))in*.
assert(Bind:YyB s u key(strlit "stack_pop")[]).
{ destruct Entry as(vs&A&L&_);exists vs,bd,ls,rt,v,z;split;[exact A|split;[exact L|split;[exact Body|reflexivity]]]. }
assert(Price:YsM(strlit "stack_pop")=Some 1)by(vm_compute;reflexivity).
destruct(YZY s u key(strlit "stack_pop")[]ev rec 1 bs pl rows n bo arr tx log builder msg fence first a b Price Ms Fr LF Bind)as(LFu&_&_).
pose proof(Y16 s u key(strlit "stack_pop")[]ev 1 bs pl rows n bo arr tx log builder msg fence first Price Ms Fr(proj1(proj1 LF))Bind LH)as LHu.
exists u,last,v;split;[exact Next|split;[exact(YTL _ _ _ _ _ Ms Bind)|split;[|split;[exact(conj Cells Heap)|exact(conj(YfZj s u key _[]ev 1 Price Ms Fr(proj1(proj1 LF))Bind) (conj eq_refl(conj Tail Ft)))]]]].
exact(conj N(conj(Yj0 z u o root stack ev rec tail l bs tx msg fence first N eq_refl Iz)(conj LFu LHu))).
Qed.
Lemma YgRM {F} body(start s t o:state 64 F)root stack ev rec tail l bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qas.builder_region)msg fence first a b key sh es q r:mapped start ->reached body start(panLang.DecCall key sh(strlit "access_gas_cost")es q)s ->Yck o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b s ->evaluate(panLang.DecCall key sh(strlit "access_gas_cost")es q,s)=(r,t) ->Yah r ->Yck o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b t/\(YgRK s t ev/\YlS s t) /\(Yae s ev ->Yae t ev) \/exists u last w,reached body start q u/\mapped u/\Yck o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b u/\ (YgRK s u ev/\YlS s u) /\(Yae s ev ->Yae u ev) /\locals u=locals s|+ (key,ValWord w) /\evaluate(q,u)=(r,last) /\Yj t=Yj last.
Proof.
intros Mst Site Bs E Fl.
pose proof(path_mapped _ _ _ _ Mst Site)as Ms.
pose proof Bs as(N&_).
destruct(Yiz body start s t key sh _ es q r Site E Fl)as(bd&ls&rt&r0&z&Entry&In&Body&Fl0&Cases).
set(Q:=Yck o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b).
assert(T:forall x y,Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->Q x ->Q y)by(intros x y Ex Dx Bx;exact(Y7g o x y root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b Ex Dx Bx)).
assert(Ar:arithmetic_reader 5(strlit "access_gas_cost")=true)by(vm_compute;reflexivity).
pose proof(reader_invocation body start Q(strlit "access_gas_cost")Ar T Mst(panLang.DecCall key sh(strlit "access_gas_cost")es q)es(conj eq_refl eq_refl)s bd ls rt r0 z Site Bs Entry Body Fl0)as Qz.
pose proof(YfeW s _ _ bd ls rt _ z Ar Ms Entry Body)as Heap.
assert(Cells:YgRK s z ev).
{ refine(reader_invocation body start(fun u=>YgRK s u ev)(strlit "access_gas_cost")Ar _ Mst(panLang.DecCall key sh(strlit "access_gas_cost")es q)es(conj eq_refl eq_refl)s bd ls rt r0 z Site(fun _ _=>eq_refl)Entry Body Fl0).
intros x y Eq _ _ C i I;rewrite(f_equal fst Eq:memory y=memory x);exact(C i I). }
destruct Cases as[(v& -> &Next&last&Tail&Ft)|(tag&ex& -> & -> &Ft)];[right|left;split;[exact(Ygq o z t root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b Ft Qz)|split;[split;[intros i I;rewrite(f_equal(@memory 64 _)Ft:memory t=memory z);exact(Cells i I)|exact(YfeV s z t Ft Heap)]|]]].
2:{ destruct(YAm s z _ _ bd ls rt _ Ar(proj1 Ms)Entry Body)as(Mz&Gz).
apply(Yee s t ev);rewrite(f_equal(@Yx _)Ft:Yx t=Yx z).
unfold Yx;now rewrite Mz,Gz. }
assert(W:exists w,v=ValWord w).
{ pose proof Entry as(vs&_&L&_).
assert(Fn:FLOOKUP Yi(strlit "access_gas_cost")=Some([(strlit "addr",One)],(Yh guestFn_access_gas_cost,One)))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Ms)Fn L)as Eb;subst bd.
destruct(YafD _ _ v Body)as[Ev|Ev];eexists;exact Ev. }
destruct W as(w& ->).
set(u:=set_var key(ValWord w)(set_locals(locals s)z))in*.
destruct(YAm s z _ _ bd ls rt _ Ar(proj1 Ms)Entry Body)as(Mz&Gz).
assert(Buf:Yae s ev ->Yae u ev).
{ apply(Yee s z ev);unfold Yx;now rewrite Mz,Gz. }
assert(Mu:mapped u).
{ assert(Bind:YyB s u key(strlit "access_gas_cost")es)by(destruct Entry as(vs&A&L&_);exists vs,bd,ls,rt,(ValWord w),z;split;[exact A|split;[exact L|split;[exact Body|reflexivity]]]).
exact(YTL _ _ _ _ _ Ms Bind). }
exists u,last,w;split;[exact Next|split;[exact Mu|split;[exact(Ygq o z u root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b eq_refl Qz)|split;[exact(conj Cells Heap)|exact(conj Buf(conj eq_refl(conj Tail Ft)))]]]].
Qed.
Lemma YgRN {F} body(start s t o:state 64 F)root stack ev rec tail l bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qas.builder_region)msg fence first a b key sh es q r:mapped start ->reached body start(panLang.DecCall key sh(strlit "to_address_masked")es q)s ->Yck o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b s ->evaluate(panLang.DecCall key sh(strlit "to_address_masked")es q,s)=(r,t) ->Yah r ->exists u last,reached body start q u/\mapped u/\Yck o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b u/\ (YgRK s u ev/\YlS s u) /\(Yae s ev ->Yae u ev) /\Ya u key(ev+n2w 240)%w/\locals u=locals s|+ (key,ValWord(ev+n2w 240)%w) /\ evaluate(q,u)=(r,last) /\Yj t=Yj last.
Proof.
intros Mst Site(N&Ix&LF&LH)E Fl.
pose proof(path_mapped _ _ _ _ Mst Site)as Ms.
destruct(YaL _ _ _ N)as((Fr&Gap&_) &_).
destruct(Yiz body start s t key sh _ es q r Site E Fl)as(bd&ls&rt&r0&z&Entry&In&Body&Fl0&Cases).
pose proof Entry as(vs&A&L&_).
assert(Lg:=L);rewrite(proj1 Ms)in Lg.
pose proof(YVa s ev(strlit "to_address_masked")es 0 bd ls rt r0 z eq_refl Ms Fr(proj1(proj1 LF))Entry Body Fl0)as Heap.
assert(Cells:YgRK s z ev).
{ exact(proj2(Y36 s ev(strlit "to_address_masked")es 0 bd ls rt r0 z eq_refl Ms Fr(proj1(proj1 LF))Entry Body Fl0)). }
destruct Cases as[(v& -> &Next&last&Tail&Ft)|(tag&ex& -> & -> &Ft)].
2:{ change(tag=strlit "EvmErr")in Fl0;subst tag;exfalso.
assert(Sf:evm_safe_callee 4(strlit "to_address_masked")=true)by(vm_compute;reflexivity).
exact(Yn2 4(strlit "to_address_masked")Sf vs bd ls rt Lg(set_locals ls(dec_clock s))z ex(proj1 Ms)Body). }
assert(Fn:FLOOKUP Yi(strlit "to_address_masked")=Some([(strlit "v",Comb[One;One;One;One])],(Yh guestFn_to_address_masked,One)))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Ms)Fn L)as Eb;subst bd.
assert(Ev:FLOOKUP(globals(set_locals ls(dec_clock s)))(strlit "ev")=Some(ValWord ev))by exact(proj1(proj1 LF)).
pose proof(YdEE(set_locals ls(dec_clock s))z ev v Ev Body)as ->.
pose proof Fr as(Pf&Rf&_);change scratchEnd with 2965299200 in Rf.
assert(Roof:w2n ev+260<=dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
destruct(Yxl(set_locals ls(dec_clock s))z ev _(proj1 Ms)Ev Roof Body)as(Gl&Mem).
destruct(evaluate_invariants _ _ _ _ Body)as(D&_&B0&_).
pose proof(Yj0 s(set_locals ls(dec_clock s))o root stack ev rec tail l bs tx msg fence first N eq_refl Ix)as(Lx&Cx&Ox).
assert(Off:forall i,i<=280 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply Yo;change(dimword 64)with 18446744073709551616;lia).
destruct(YfWq(set_locals ls(dec_clock s))z o root stack ev rec tail l bs tx msg fence first N Gl D B0 ltac:(intros x[X|[X|(j&J& ->)]];apply Mem;[left;lia|right;lia|left;rewrite Off by(cbn in J;intuition lia);cbn in J;intuition lia])Lx Cx Ox)as(Lz&Cz&Oz).
assert(Iz:rj_inv o ev rec tail l bs tx msg fence first z)by exact(conj Lz(conj Cz Oz)).
set(u:=set_var key(ValWord(ev+n2w 240)%w)(set_locals(locals s)z))in*.
assert(Bind:YyB s u key(strlit "to_address_masked")es).
{ exists vs,(Yh guestFn_to_address_masked),ls,rt,(ValWord(ev+n2w 240)%w),z;split;[exact A|split;[exact L|split;[exact Body|reflexivity]]]. }
assert(Price:YsM(strlit "to_address_masked")=Some 0)by(vm_compute;reflexivity).
destruct(YZY s u key(strlit "to_address_masked")es ev rec 0 bs pl rows n bo arr tx log builder msg fence first a b Price Ms Fr LF Bind)as(LFu&_&_).
pose proof(Y16 s u key(strlit "to_address_masked")es ev 0 bs pl rows n bo arr tx log builder msg fence first Price Ms Fr(proj1(proj1 LF))Bind LH)as LHu.
exists u,last;split;[exact Next|split;[exact(YTL _ _ _ _ _ Ms Bind)|split;[|split;[exact(conj Cells Heap)|split;[exact(YfZj s u key _ es ev 0 Price Ms Fr(proj1(proj1 LF))Bind)|];split;[exact(YfeG s z key _)|split;[reflexivity|exact(conj Tail Ft)]]]]]].
exact(conj N(conj(Yj0 z u o root stack ev rec tail l bs tx msg fence first N eq_refl Iz)(conj LFu LHu))).
Qed.
End QbYm.
Module QbYn.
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
Import QjI Qxx Qjc Qas QT QU Qky QbI0 QbI1 Qan Qah Qgo QsY QtD QQ QbM Qa9 Qbz Qbd Qac Qai QJ Qeh QgT QY QajV QaK QN Qkl QG Qay Qak Qad.
Open Scope N_scope.
Import ListNotations.
Local Opaque Yi guestAst evaluate dispatcher.
Import extra.
Import alignment.
Theorem YgRO input ctxt s0 k ex ef v lower o root stack ev rec tail l bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qas.builder_region)msg fence first target:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_ext_code_of)ex ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->lower<=clock ef ->w2n YG<=w2n bs ->nested_frames root stack((ev,rec)::tail) ->rj_inv o ev rec tail l bs tx msg fence first ex ->Yam ex bs pl rows n bo arr tx log builder msg fence first ->Ygb ex tx(YD bs) ->Yb2 ex bs tx ->Yal bs tx ->Ya ex(strlit "addr")target ->w2n Yy<=w2n target ->w2n target+20<=dimword 64 ->evaluate(Yh guestFn_ext_code_of,ex)=(Some(panSem.Return v),ef) ->forall addr,w2n rec<=w2n addr ->memory ef addr=memory ex addr.
Proof.
intros D start At U P Time Sponge N Ix RM C Idx Order Addr High Fit Run addr Above.
destruct(YaL _ _ _ N)as((_&Gap&_) &_).
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 At)as Mx.
pose proof At as AtF.
assert(Sh:exists q,Yh guestFn_ext_code_of=panLang.DecCall(strlit "a")One(strlit "get_account")[panLang.Var Local(strlit "addr")]q)by(eexists;reflexivity).
destruct Sh as(q&Sh).
rewrite Sh in At,Run.
pose proof Run as Run0.
lazymatch type of Run with evaluate(?Q0,_)=_=>pose proof(reached_root Q0 ex)as S0 end.
destruct(Yiz _ ex ex ef _ _ _ _ q _ S0 Run Logic.I)as(bd&ls&rt&r0&z&Entry&In&Body&Fl0&Cases).
destruct Cases as[(v1& -> &Next&last1&Tail&Ft1)|(tag&ex' &E0&E1&_)];[|rewrite E0 in E1;discriminate E1].
pose proof Entry as(vs&Av&L&_).
cbn[extra.OPT_MMAP eval]in Av;unfold Ya in Addr;rewrite Addr in Av;injection Av as<-.
assert(Fn:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mx),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- _|discriminate L].
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in*end.
pose proof(Yj0 ex en o root stack ev rec tail l bs tx msg fence first N eq_refl Ix)as Ien.
destruct(Yfq en ev rec(proj1(proj1 Ien)))as(sp&Spen&SpLo&SpRec).
assert(Idxen:Yb2 en bs tx)by exact(Yd1 ex en _ _ eq_refl Idx).
assert(Key:Yem en bs tx target)by(left;exact(conj High Fit)).
destruct(Ygr en bs tx _ Idxen Key)as(Kp&Kb).
assert(Kaddr:Ya en(strlit "addr")target)by exact eq_refl.
pose proof(Ya8 _ _ _ _ _ _ _ _ In Run0 Body)as Tz.
assert(RMen:Yam en bs pl rows n bo arr tx log builder msg fence first)by exact(Ycs ex en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM).
pose proof(Y5B input ctxt s0 k en z v1 addr sp lower bs pl rows n bo arr tx log builder msg fence first D(QY.reached_trans _ _ _ _ _ _ At In)RMen _ Kp Kaddr Spen ltac:(lia)ltac:(lia)U P Body ltac:(lia))as Kz.
destruct(Yfem input ctxt s0 k en z v1 target lower bs pl rows n bo arr tx log builder msg fence first D(QY.reached_trans _ _ _ _ _ _ At In)U P ltac:(lia)Sponge RMen(YjJ ex en _ _ eq_refl C)Idxen Order Kaddr High Fit Body)as(RMz&Cz&_).
lazymatch type of Tail with evaluate(_,?st)=_=>set(u1:=st)in*end.
assert(RM1:Yam u1 bs pl rows n bo arr tx log builder msg fence first)by exact(Ycs z u1 _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RMz).
pose proof(path_mapped _ _ _ _ Mx Next)as M1.
assert(Sh2:exists r2,q=panLang.DecCall(strlit "c")(Comb[One;One])(strlit "get_code")r2(panLang.Return(panLang.Var Local(strlit "c")))).
{ assert(Q:Yh guestFn_ext_code_of=Yh guestFn_ext_code_of)by reflexivity.
rewrite Sh in Q at 1;injection Q as Eq;rewrite Eq;eexists;reflexivity. }
destruct Sh2 as(r2& ->).
destruct(Yiz _ ex u1 last1 _ _ _ _ _ _ Next Tail Logic.I)as(bd2&ls2&rt2&r02&z2&Entry2&In2&Body2&Fl2&Cases2).
destruct Cases2 as[(v2& -> &Next2&last2&Tail2&Ft2)|(tag&ex' &E0&E1&_)];[|rewrite E0 in E1;discriminate E1].
pose proof Entry2 as(vs2&A2&L2&_).
assert(Fn2:exists ps,FLOOKUP Yi(strlit "get_code")=Some(ps,(Yh guestFn_get_code,Comb[One;One])))by(eexists;vm_compute;reflexivity).
destruct Fn2 as(ps&Fn2).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 M1)Fn2 L2)as ->.
lazymatch type of Body2 with evaluate(_,?st)=_=>set(en2:=st)in*end.
assert(Me2:mapped en2)by exact M1.
assert(RM2:Yam en2 bs pl rows n bo arr tx log builder msg fence first)by exact(Ycs u1 en2 _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM1).
assert(In2f:reached(Yh guestFn_ext_code_of)ex(Yh guestFn_get_code)en2)by(rewrite Sh;exact In2).
destruct(YPH input ctxt s0 k ex _ en2 D AtF In2f)as(bs' &Bs' &Sk).
pose proof RM2 as(hp&old&fresh&warm&_&_&_&_&_&_&_&_&Bs2&_).
rewrite Bs2 in Bs';injection Bs' as<-.
pose proof(Ydc2 en2 z2 bs pl rows n bo arr tx log builder msg fence first v2 RM2(proj1 Order)(proj2 Order)Me2 Sk Body2 addr ltac:(change(w2n Yy)with scratchStart;lia))as K2.
assert(E1:memory ef=memory last1)by exact(f_equal(@memory 64 _)Ft1).
assert(E2:memory last1=memory last2)by exact(f_equal(@memory 64 _)Ft2).
rewrite E1,E2.
lazymatch type of Tail2 with evaluate(_,?st)=_=>set(u2:=st)in*end.
rewrite evaluate_eqn in Tail2;cbn[evaluate_body]in Tail2.
repeat match type of Tail2 with context[match ?x with _=>_ end]=>destruct x end;inversion Tail2;subst;change(memory z2 addr=memory ex addr);rewrite K2;exact Kz.
Qed.
End QbYn.
Module QbYo.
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
Import QjI Qxx QeU Qjc QbYm QbYn QN4 QGz Qas QfX QZ QT QU Qky Qod Qwi QVM Qan Qaa Qao QcV Qah QqO Qgo QaU Qfs Qbn QsY QdD QQ QbM Qa9 Qbz Qbd Qff Qac Qai QJ Qeh QgT Qaj QY QN Qkl QG Qkj Qay Qad.
Open Scope N_scope.
Import ListNotations.
Local Opaque Yi guestAst evaluate dispatcher.
Import extra.
Import alignment.
Lemma YgRP {F}(s t:state 64 F)ev rec x v:YH ev ->YNO ev x ->cellP s ev rec x v ->Y3z t ev rec ->YgRK s t ev ->cellP t ev rec x v.
Proof.
intros(_&Roof&_)A(_&Bank&E)St W;change scratchEnd with 2965299200 in Roof.
split;[exact St|split;[|rewrite W by exact A;exact E]].
assert(H:forall i,i=8 \/i=232 ->Yl t ev i=Yl s ev i).
{ intros i I;apply W.
assert(Off:forall j,j<=232 ->w2n(ev+n2w j)%w=w2n ev+j)by(intros;apply Yo;change(dimword 64)with 18446744073709551616;lia).
split;[intro Q;apply(f_equal(@w2n 64))in Q;rewrite !Off in Q by lia;lia|rewrite Off by lia;lia]. }
intros b c B C;rewrite H in B,C by auto;exact(Bank b c B C).
Qed.
Lemma YPK {F}(s t:state 64 F)ev rec x v:YH ev ->w2n rec+104<=w2n ev ->w2n rec<=w2n x ->cellP s ev rec x v ->Y3z t ev rec -> (forall a,w2n rec<=w2n a ->memory t a=memory s a) ->cellP t ev rec x v.
Proof.
intros(_&Roof&_)Gap A(_&Bank&E)St W;change scratchEnd with 2965299200 in Roof.
split;[exact St|split;[|rewrite W by exact A;exact E]].
intros b c B C;unfold Yl in B,C;rewrite W in B,C by(rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia).
exact(Bank b c B C).
Qed.
Theorem YgRQ(ext:bool)input ctxt s0 k fb chg T h t r lower root stack ev rec tail l bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qas.builder_region)msg fence first a b x val0:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in fb=panLang.DecCall(strlit "av")(Comb[One;One;One;One])(strlit "stack_pop")[] (panLang.DecCall(strlit "addr")One(strlit "to_address_masked")[panLang.Var Local(strlit "av")] (panLang.DecCall(strlit "c")One(strlit "access_gas_cost")[panLang.Var Local(strlit "addr")] (panLang.Seq chg(panLang.Seq YxL(if ext then panLang.DecCall(strlit "code")(Comb[One;One])(strlit "ext_code_of")[panLang.Var Local(strlit "addr")]T else panLang.DecCall(strlit "a")One(strlit "get_account")[panLang.Var Local(strlit "addr")]T))))) ->Yeh(effect_function YcP 3)T=true ->Yeh(effect_function YcP 2)chg=true ->keeps_local(strlit "addr")chg=true ->keeps_local(strlit "c")chg=true -> (ext=true ->Yal bs tx) ->reached QG.entry_call start fb h ->Yck h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b h ->w2n YG<=w2n bs ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->evaluate(fb,h)=(r,t) ->Yah r ->lower<=clock t ->YmS ev rec x ->YNO ev x ->w2n rec<=w2n x ->scratchStart<=w2n rec ->cellP h ev rec x val0 ->cellP t ev rec x val0.
Proof.
intros D start Shape Ct Cc Ka Kc Order Root Bh Sponge U P Run Good Low Cls Unt Rx Lo Mh.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 Root)as Ms.
pose proof Bh as(N&_).
destruct(YaL _ _ _ N)as((Fr&Gap&_) &_).
rewrite Shape in Root,Run.
pose proof Run as Run0.
assert(Lf:YaZ r)by(destruct r as[o|];[exact Good|contradiction]).
lazymatch type of Run with evaluate(?Q0,_)=_=>pose proof(reached_root Q0 h)as S0 end.
destruct(YgRL _ h h t h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b _ _ _ r Ms S0 Bh Run Good)as[(Done& (K&_) &_)|(u1&l1&_&S1&M1&B1& (K1&_) &_&_&R1&F1)].
{ exact(YgRP h t ev rec x val0 Fr Unt Mh(proj1(proj1(proj1(proj2 Done))))K). }
apply(cellP_data l1 t ev rec x val0(f_equal(@Yx _)F1)).
pose proof(YgRP h u1 ev rec x val0 Fr Unt Mh(proj1(proj1(proj1(proj2 B1))))K1)as G1.
destruct(YgRN _ h u1 l1 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b _ _ _ _ r Ms S1 B1 R1 Good)as(u2&l2&S2&M2&B2& (K2&_) &_&A2&_&R2&F2).
apply(cellP_data l2 l1 ev rec x val0(f_equal(@Yx _)F2)).
pose proof(YgRP u1 u2 ev rec x val0 Fr Unt G1(proj1(proj1(proj1(proj2 B2))))K2)as G2.
destruct(YgRM _ h u2 l2 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b _ _ _ _ r Ms S2 B2 R2 Good)as[(Done& (K&_) &_)|(u3&l3&c&S3&M3&B3& (K3&_) &_&Loc3&R3&F3)].
{ exact(YgRP u2 l2 ev rec x val0 Fr Unt G2(proj1(proj1(proj1(proj2 Done))))K). }
apply(cellP_data l3 l2 ev rec x val0(f_equal(@Yx _)F3)).
pose proof(YgRP u2 u3 ev rec x val0 Fr Unt G2(proj1(proj1(proj1(proj2 B3))))K3)as G3.
assert(A3:Ya u3(strlit "addr")(ev+n2w 240)%w).
{ unfold Ya in*;rewrite Loc3,FLOOKUP_UPDATE;destruct(decide _)as[E|_];[exfalso;revert E;vm_compute;discriminate|exact A2]. }
assert(C3:Ya u3(strlit "c")c)by(unfold Ya;rewrite Loc3,FLOOKUP_UPDATE;destruct(decide _)as[_|Ne];[reflexivity|exfalso;exact(Ne eq_refl)]).
pose proof B3 as(_&I3&LF3&LH3).
destruct(YlG _ h u3 l3 _ _ r S3 R3)as[(o&E& ->)|(u4&E&S4&R4)].
{ exact(Y4f chg u3 l3 ev rec 2 _ x val0 Cc M3 Fr Gap Cls G3 E Lf). }
pose proof(Y4f chg u3 u4 ev rec 2 None x val0 Cc M3 Fr Gap Cls G3 E Logic.I)as G4.
pose proof(Yue u3 u4 h root stack ev rec tail l bs tx msg fence first chg 2 None Cc M3 N I3 E Logic.I)as I4.
pose proof(YrM chg u3 u4 ev rec 2 None bs pl rows n bo arr tx log builder msg fence first Cc M3 Fr(conj(proj1 LF3)LH3)E Logic.I)as IS4.
pose proof(Ytl chg u3 u4 ev rec 2 None bs pl rows n bo arr tx log builder msg fence first a b Cc M3 Fr LF3 E Logic.I)as LF4.
pose proof(path_mapped _ _ _ _ Ms S4)as M4.
assert(A4:Ya u4(strlit "addr")(ev+n2w 240)%w)by(unfold Ya in*;rewrite(YeN _(chg,u3)Ka None u4 E(or_introl eq_refl));exact A3).
assert(C4:Ya u4(strlit "c")c)by(unfold Ya in*;rewrite(YeN _(chg,u3)Kc None u4 E(or_introl eq_refl));exact C3).
destruct(YlG _ h u4 l3 _ _ r S4 R4)as[(o&E5& ->)|(u5&E5&S5&R5)].
{ exfalso;exact(YWC u4 l3 o M4 E5 Good). }
destruct(YfeL u4 u5 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b c M4(conj N(conj I4(conj LF4(proj2 IS4))))A4 C4 E5)as(I5&RM5&Idx5&Loc5).
pose proof(YgES u4 u5 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b c M4(conj N(conj I4(conj LF4(proj2 IS4))))A4 C4 E5)as Warm.
pose proof Fr as(Floor&Top&_);change scratchEnd with 2965299200 in Top.
assert(G5:cellP u5 ev rec x val0).
{ apply(YPK u4 u5 ev rec x val0 Fr Gap Rx G4(proj1(proj1 I5))).
intros a0 A0;apply Warm;change(w2n Yy)with scratchStart;lia. }
pose proof(path_mapped _ _ _ _ Ms S5)as M5.
assert(A5:Ya u5(strlit "addr")(ev+n2w 240)%w)by(unfold Ya in*;rewrite Loc5;exact A4).
destruct ext.
- specialize(Order eq_refl).
pose proof(Yfer u4 u5 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b c(YD bs)M4(conj N(conj I4(conj LF4(proj2 IS4))))(proj1(proj2(proj1(proj2 IS4))))A4 C4 E5)as Cache5.
destruct(Yiz _ h u5 l3 _ _ _ _ _ r S5 R5 Good)as(bd&ls&rt&r0&z&Entry&In&Body&Fl0&Cases).
pose proof Entry as(vs&Av&L&_).
cbn[extra.OPT_MMAP eval]in Av;unfold Ya in A5;rewrite A5 in Av;injection Av as<-.
assert(Lg:=L);rewrite(proj1 M5)in Lg.
assert(Fn:FLOOKUP Yi(strlit "ext_code_of")=Some([(strlit "addr",One)],(Yh guestFn_ext_code_of,Comb[One;One])))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M5),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- _|discriminate L].
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in*end.
destruct Cases as[(v& -> &Next&last&Tail&Ft)|(tag&ex& -> & -> &Ft)].
2:{ change(tag=strlit "EvmErr")in Fl0;subst tag;exfalso.
assert(Dn:Ypy(strlit "ext_code_of")=true)by(vm_compute;reflexivity).
exact(Yis(strlit "ext_code_of")Dn _ _ _ _ Lg en z ex(proj1 M5)Body). }
apply(cellP_data last l3 ev rec x val0(f_equal(@Yx _)Ft)).
pose proof(Yj0 u5 en h root stack ev rec tail l bs tx msg fence first N eq_refl I5)as Ien.
pose proof Fr as(Pf&Rf&_);change scratchEnd with 2965299200 in Rf.
assert(Off:w2n(ev+n2w 240)%w=w2n ev+240)by(apply Yo;change(dimword 64)with 18446744073709551616;lia).
assert(Hi:w2n Yy<=w2n(ev+n2w 240)%w)by(rewrite Off;change(w2n Yy)with scratchStart;lia).
assert(Fit:w2n(ev+n2w 240)%w+20<=dimword 64)by(rewrite Off;change(dimword 64)with 18446744073709551616;lia).
assert(Kaddr:Ya en(strlit "addr")(ev+n2w 240)%w)by exact eq_refl.
pose proof(Ya8 _ _ _ _ _ _ _ _ In Run0 Body)as Tz.
pose proof(Yfeo input ctxt s0 k en z v lower h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first _ D(QY.reached_trans _ _ _ _ _ _ Root In)U P ltac:(lia)Sponge N Ien(Ycs u5 en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM5) (YjJ u5 en _ _ eq_refl Cache5)(Yd1 u5 en _ _ eq_refl Idx5)Order Kaddr Hi Fit Body)as Iz.
lazymatch type of Tail with evaluate(_,?st)=_=>set(u6:=st)in*end.
assert(Z:cellP z ev rec x val0).
{ apply(YPK en z ev rec x val0 Fr Gap Rx(cellP_data u5 en ev rec x val0 eq_refl G5) (proj1(proj1 Iz))).
intros a0 A0.
exact(YgRO input ctxt s0 k en z v lower h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first _ D(QY.reached_trans _ _ _ _ _ _ Root In)U P ltac:(lia)Sponge N Ien(Ycs u5 en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM5) (YjJ u5 en _ _ eq_refl Cache5)(Yd1 u5 en _ _ eq_refl Idx5)Order Kaddr Hi Fit Body a0 A0). }
pose proof(cellP_data z u6 ev rec x val0 eq_refl Z)as G6.
exact(Y4f T u6 last ev rec 3 r x val0 Ct(path_mapped _ _ _ _ Ms Next)Fr Gap Cls G6 Tail Lf).
- destruct(Yiz _ h u5 l3 _ _ _ _ _ r S5 R5 Good)as(bd&ls&rt&r0&z&Entry&In&Body&Fl0&Cases).
pose proof Entry as(vs&Av&L&_).
cbn[extra.OPT_MMAP eval]in Av;unfold Ya in A5;rewrite A5 in Av;injection Av as<-.
assert(Lg:=L);rewrite(proj1 M5)in Lg.
assert(Fn:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M5),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- _|discriminate L].
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in*end.
destruct Cases as[(v& -> &Next&last&Tail&Ft)|(tag&ex& -> & -> &Ft)].
2:{ change(tag=strlit "EvmErr")in Fl0;subst tag;exfalso.
assert(Dn:Ypy(strlit "get_account")=true)by(vm_compute;reflexivity).
exact(Yis(strlit "get_account")Dn _ _ _ _ Lg en z ex(proj1 M5)Body). }
apply(cellP_data last l3 ev rec x val0(f_equal(@Yx _)Ft)).
pose proof(Yj0 u5 en h root stack ev rec tail l bs tx msg fence first N eq_refl I5)as Ien.
destruct(Yfq en ev rec(proj1(proj1 Ien)))as(sp&Spen&SpLo&SpRec).
pose proof Fr as(Pf&Rf&_);change scratchEnd with 2965299200 in Rf.
assert(Off:w2n(ev+n2w 240)%w=w2n ev+240)by(apply Yo;change(dimword 64)with 18446744073709551616;lia).
assert(Key:Yem en bs tx(ev+n2w 240)%w).
{ left;split;rewrite Off;[change(w2n Yy)with scratchStart;lia|change(dimword 64)with 18446744073709551616;lia]. }
destruct(Ygr en bs tx _(Yd1 u5 en _ _ eq_refl Idx5)Key)as(Kp&Kb).
assert(Kaddr:Ya en(strlit "addr")(ev+n2w 240)%w)by exact eq_refl.
pose proof(Ya8 _ _ _ _ _ _ _ _ In Run0 Body)as Tz.
pose proof(YPJ input ctxt s0 k en z v lower h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first sp D(QY.reached_trans _ _ _ _ _ _ Root In)U P Body ltac:(lia)N Ien(Ycs u5 en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM5)Sponge _ Kp Kb Kaddr Spen SpLo SpRec)as Iz.
lazymatch type of Tail with evaluate(_,?st)=_=>set(u6:=st)in*end.
assert(Z:cellP z ev rec x val0).
{ apply(YPK en z ev rec x val0 Fr Gap Rx(cellP_data u5 en ev rec x val0 eq_refl G5) (proj1(proj1 Iz))).
intros a0 A0.
exact(Y5B input ctxt s0 k en z v a0 sp lower bs pl rows n bo arr tx log builder msg fence first D(QY.reached_trans _ _ _ _ _ _ Root In)(Ycs u5 en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM5)_ Kp Kaddr Spen ltac:(lia)ltac:(lia)U P Body ltac:(lia)). }
pose proof(cellP_data z u6 ev rec x val0 eq_refl Z)as G6.
exact(Y4f T u6 last ev rec 3 r x val0 Ct(path_mapped _ _ _ _ Ms Next)Fr Gap Cls G6 Tail Lf).
Qed.
End QbYo.
Module QbYp.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import Parameters.
Import panLang.
Import QeU Qbc QbYo QtO QzC QbIT QbIO QbIC QbFL QbID QbFM QbIP QbCC QT Qa2 Qe0 FirstDirectRows Qw5 Qao QEJ QgY QaU Qfs QrD QdH QQ Qa9 QzB QfO QhN QdK Qaq QJ QfM QN SiteTracker Qkj Qay Qby Qad.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import list.
Import ListNotations.
Local Example warm_globals:forallb(fun k=>call_global_check k(enabled(YGB k))(Yh guestFn_warm_storage_key))frame_keys=true.
Proof. vm_compute;reflexivity. Qed.
Local Lemma storage_lookup_body:FLOOKUP Yi(strlit "get_storage")=Some([(strlit "addr",One);(strlit "key",One)],(YfV,Comb[One;One;One;One])).
Proof. vm_compute;reflexivity. Qed.
Lemma YgRR {F}(x z:state 64 F)ev rec a val0:YH ev ->w2n rec+104<=w2n ev ->w2n rec<=w2n a ->cellP x ev rec a val0 -> (forall k,List.In k frame_keys ->FLOOKUP(globals z)k=FLOOKUP(globals x)k) -> (forall loc,w2n rec<=w2n loc ->memory z loc=memory x loc) ->cellP z ev rec a val0.
Proof.
intros Fr Gap High W Keys Words.
exact(YPK x z ev rec a val0 Fr Gap High W(YKQ x z ev rec Fr Gap Keys Words(proj1 W))Words).
Qed.
Theorem YgRS {F}(h t:state 64 F)bs pl rows n bo arr tx log builder msg fence first ev rec kb a b0 r watch:mapped h ->Ydh h bs pl rows n bo arr tx log builder msg fence first ev a b0 ->FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->YH ev ->w2n rec+104<=w2n ev ->FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n bs -> (forall p u,reached(Yh guestFn_op_sload)h p u ->FLOOKUP(globals u)sk_key=Some(ValWord(YD bs))) ->Yal bs tx ->YQ0 h rec bs pl rows n bo arr tx log builder msg fence first ev ->Yid h ev rec ->evaluate(Yh guestFn_op_sload,h)=(r,t) ->Yah r ->YmS ev rec watch ->w2n rec<=w2n watch ->cellP h ev rec watch(memory h watch) ->cellP t ev rec watch(memory h watch).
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
exact(YDC _ h ev rec watch _ M Fr Gap Class site f args Stack Here).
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
End QbYp.
Module QbYq.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QaC QaD Qlz QmC QEg QbYd QbYp QFj QbNp QbNn Qas QZ QT Q8d Qp6 QU QCb Qe0 Qcl Qao QaE QQ Qg7 QYK Qbm Qab QAs Qbu Qadw Qbk QDq QaQ QN Qau QrE QaT Qc2 QiF Qae QcN Qad.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Import alignment.
Import ListNotations.
Section Warm.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context(o:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Local Abbreviation Live:=(Yxi o bs pl rows n bo arr tx log buf address msg fence first lo).
Lemma YgRT(s t:S)ev rec a addr ret:YH ev ->w2n rec+104<=w2n ev ->w2n rec<=w2n a ->mapped s ->Ygh s ev rec ev bs pl rows n bo arr tx log builder msg fence first ->Yx5 s(Y8(memory s)ev 168)addr ->Ya s(strlit "addr")addr ->evaluate(Yh guestFn_warm_address,s)=(Some(panSem.Return ret),t) ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->Live ev rec a s ->Live ev rec a t.
Proof.
intros Fr Gap Above M Setup RelKey Addr Run Before After((R&Cell) &Rows0&Cache).
pose proof Setup as(_&_& (Ev&_) &_&r&b&Tables& (floor&Rows) & (A&B)).
destruct(YFH s bs pl rows n bo arr tx log builder msg fence first ev floor r b Tables Rows A B)as(hp&H&Al&Lim&Pa&Pb&Wa&Wb&Row&_).
assert(S168:Yl s ev 168=Word(Yq r))by(rewrite Pa;apply Ybt).
assert(S152:Yl s msg 152=Word(Yq r))by(rewrite Pa,A;apply Ybt).
destruct RelKey as(start&Start&Rel).
rewrite<-Pa in Rel;unfold Yn in Start,H;rewrite H in Start;injection Start as<-.
pose proof(proj1 Row)as Ready;pose proof Ready as(Base&Width&Wide&Contents);pose proof Contents as(_&_&_&_&OrdEnd&_).
destruct Contents as(_&_&_&_&_&pos&next&live&slots&Lay&Header&_).
pose proof Lay as(_&_&_&_&_&_&_&_&_&_&_&Order).
destruct(Header 80 _(or_intror(or_intror(or_introl eq_refl))))as(_&Cap).
unfold Y8 in Rel;unfold Yl in Order,Cap;rewrite Order,Cap in Rel;cbn[theWord]in Rel.
rewrite w2n_n2w,N.mod_small in Rel by(pose proof(w2n_lt hp);lia);rewrite<-Wa in Rel.
set(tab:=Yq r)in*.
assert(D:memaddrs s(ev+n2w 168)%w)by(apply(Ycn s ev 168 M Fr);[lia|reflexivity]).
assert(Slot:Yl s ev 168=Word(Y8(memory s)ev 168))by apply Ybt.
assert(Tab:Y8(memory s)ev 168=tab)by(rewrite S168 in Slot;injection Slot as E;exact(eq_sym E)).
change(evaluate(Seq warm_mark(panLang.Return(panLang.Const(n2w 0))),s)=(Some(panSem.Return ret),t))in Run;destruct(YaE warm_mark _ s t ret eq_refl Run)as(mid&Write&End).
assert(EndFrame:Yj t=Yj mid).
{ rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;destruct(_<=?_)in End;injection End as _<-;reflexivity. }
destruct(Ydi s mid None _ _ Write)as(pc&l0&rt&rv&fin& (vals&Read&L&_) &SetCall&Inner&_).
change(extra.OPT_MMAP(eval s)[YgZ 168;Var Local(strlit "addr");panLang.Const(n2w 1)]=Some vals)in Read.
cbn[extra.OPT_MMAP]in Read;rewrite(Ye4 s ev 168(Y8(memory s)ev 168)Ev D(Ybt s ev 168))in Read.
rewrite Tab in Read.
change(eval s(Var Local(strlit "addr")))with(FLOOKUP(locals s)(strlit "addr"))in Read;unfold Ya in Addr;rewrite Addr in Read;injection Read as<-.
assert(Fs:FLOOKUP Yi(strlit "htab_set")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(Yh guestFn_htab_set,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fs in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of SetCall with evaluate(_,?st)=_=>set(en:=st)in*end.
assert(Men:mapped en)by exact M.
assert(Ft:Yj t=Yj fin)by exact(eq_trans EndFrame Inner).
pose proof(Yij s en hp r eq_refl eq_refl eq_refl Row)as RowEn.
split;[split|split].
- refine(Yqz o s t bs tx msg fence first R _).
intros owns Rt.
set(O:=fun b len=>owns b len \/YS bs pl rows n bo arr tx log builder fence first b len).
assert(RO:Y7 s bs tx msg fence first O)by exact(Yrm s bs tx msg fence first owns _ Rt Tables).
assert(BsR:O bs 80)by(right;left;left;left;split;reflexivity).
assert(TxR:O tx 72)by(right;left;right;split;reflexivity).
assert(MsgR:O fence(w2n first-w2n fence))by(right;right;split;reflexivity).
exists O;split;[|intros q len I;now left].
apply(YhO fin t bs tx msg fence first O Ft).
exact(proj1(Yfwg en fin bs tx msg fence first r hp addr(n2w 1)rv O BsR TxR MsgR Men(YhO s en bs tx msg fence first O eq_refl RO) (or_introl S152)RowEn H Rel eq_refl eq_refl eq_refl SetCall)).
- pose proof(proj1(YpX en fin hp rv Men H Al Lim SetCall))as Keys.
pose proof(YcS s ev rec(proj1 Cell))as Low.
refine(YgRR s t ev rec a _ Fr Gap Above Cell _ _).
+intros k I;rewrite(f_equal globals Ft:globals t=globals fin);apply Keys;cbn in I|-*;tauto.
+intros loc Bound;rewrite(f_equal memory Ft:memory t=memory fin).
exact(YM2 en fin hp r addr(n2w 1)rv(proj1 RowEn)H Lim Men eq_refl eq_refl eq_refl SetCall loc ltac:(change(w2n Yy)with scratchStart;lia)).
- intros L0 I.
apply(YcX fin t bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo L0 Before After Ft).
exact(Yfwk en fin bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo L0 r hp addr(n2w 1)rv Men After(YcX s en bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo L0 Before After eq_refl(Rows0 L0 I)) (or_introl S152)RowEn H Rel eq_refl eq_refl eq_refl SetCall).
- intros ws item kb I.
refine(YcT fin t ws item kb bs pl rows n bo arr tx log builder msg fence first Ft _).
exact(YfvI en fin ws item kb bs pl rows n bo arr tx log builder msg fence first warm_fields(Build_record_table 152 20 24 4)r hp addr(n2w 1)rv(YcT s en ws item kb bs pl rows n bo arr tx log builder msg fence first eq_refl(Cache ws item kb I)) (or_introl eq_refl)S152 RowEn H Al Lim Rel M eq_refl eq_refl eq_refl SetCall).
Qed.
End Warm.
End QbYq.
Module QbYr.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QT Q0w Qav QQ QbS5 Qaq QJ Qly QN QCI QAR QbS4.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Definition YgRU op q:=wcall q&&negb(wmark(Yhu op)q||wmark(strlit "code_address")q).
Lemma YgRV op:(op=244 \/op=250) ->forallb(YaF(YgRU op)wcx)(functions guestAst)=true/\ excludes_site(YgRU op)wcx(Ydw(Yh(YfX op)))=true.
Proof. intros[->| ->];split;vm_compute;reflexivity. Qed.
Theorem YgRW {F} op(e x:state 64 F)site args: (op=244 \/op=250) ->mapped e ->reached(Ydw(Yh(YfX op)))e site x ->YN site(strlit "warm_address")args ->wmark(Yhu op)site=false ->site=delegated_warm/\args=[Var Local(strlit "code_address")].
Proof.
intros Op M At Here No.
destruct(YgRV op Op)as(Closed&Scan).
pose proof(YaU _ _ Closed _ _ _ _(proj1 M)Scan At)as E.
unfold YgRU in E;rewrite(Yg9v _ _ _ Here eq_refl),No in E.
destruct(wmark(strlit "code_address")site)eqn:Hit;[|discriminate E].
apply Yg9s in Hit;subst site;destruct Here as(_& <-);split;reflexivity.
Qed.
End QbYr.
Module QSu.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QCi QbYf QbYa QbYj QbYl QI2 QbYc QbYd QbYe QN5 QbYq QbYY QDp QbYr Qas QT Ql3 Qp6 QU QkX Q0w QdZ Qwi QdU Qaa Qao Qb9 QbHc QaG Qfo QbE QaE QaU Qfs Qqh QsF QdH Qml QQ Qbz QwD Qac Qaq QJ Qab Qaj Qbu Qly Qadw QN QG QCI Qak QAR Qady QbS4 Qajh Qar QaF Qbn.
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
Definition YvW ev x:=Data x/\YkA x bs pl rows n bo arr tx log builder msg fence first ev.
Definition Yvq ev rec a x:=(Ylr s x bs tx msg fence first ev rec a/\YvW ev x) /\Yae x ev/\YZ x.
Definition YGt(en:S)ev:=exists addr,Ya en(strlit "addr")addr/\ Yx5 en(Y8(memory en)ev 168)addr.
Lemma YLl(x en:S)ev rec:Yj en=Yj x ->YZ x ->Y3z x ev rec ->YkA x bs pl rows n bo arr tx log builder msg fence first ev ->Ygh en ev rec ev bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros E Ga Sx Root.
assert(Ar:child_arena x rec).
{ destruct Sx as((_&_&_&b&sp&c&fp&top&_&_&_&_&_&_&_&T&Fp&Low&Ord&_) & (b1&c1&t1&_&_&T1&Tr&_) &_).
rewrite T in T1;injection T1 as<-;exists fp,top;auto. }
apply(Yo0 x en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(f_equal(@Yx _)E)(f_equal memaddrs E)(f_equal be E)).
refine(conj Ga(conj Ar(conj(proj1 Sx)(conj _ Root)))).
destruct Root as(aa&ak&_&_&Links);exact Links.
Qed.
Lemma Y80(x:S)ev ls:YH ev ->YZ x ->Ya(set_locals ls(dec_clock x))(strlit "addr")(ev+n2w 240)%w ->YGt(set_locals ls(dec_clock x))ev.
Proof.
intros(Floor&Roof&_)(hp&fp&top& (Hp&_) &_)Addr.
exists(ev+n2w 240)%w;split;[exact Addr|exists hp;split;[exact Hp|right]].
change(scratchStart<=w2n ev)in Floor;change(w2n ev+280<=2965299200)in Roof.
change(scratchStart<=w2n(ev+n2w 240)%w/\w2n(ev+n2w 240)%w+20<=18446744073709551616).
rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
Lemma Y6K(x z:S)ev rec a args p ls rt r:mapped x ->YH ev ->w2n rec+104<=w2n ev ->YeR ev rec a ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->Yvq ev rec a x ->QJ.entry_call x(strlit "warm_address")args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(r,z) ->Yah r ->YGt(set_locals ls(dec_clock x))ev ->Yvq ev rec a z.
Proof.
intros M Fr Gap Clear Before After((Watch&DataX&Root) &Bf&Ga)Enter Body Fl(addr&Arg&Rel).
pose proof Enter as(vs&_&Look&_).
assert(Fn:FLOOKUP Yi(strlit "warm_address")=Some([(strlit "addr",One)],(Yh guestFn_warm_address,One)))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 M)Fn Look)as ->.
set(en:=set_locals ls(dec_clock x))in*.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Fl;subst tag;exfalso;exact(Y4W en z ex(proj1 M)Body). }
pose proof(proj1(proj2 Watch))as Sx.
pose proof(YLl x en ev rec eq_refl Ga Sx Root)as Setup.
assert(Supported:YdEu en ev)by(right;right;exists addr;auto).
destruct(YdEv en z ev rec ev bs pl rows n bo arr tx log builder msg fence first rv Fr Fr M Setup Supported Body)as(Arena&_&_&_&Linked).
assert(I:LiveAt ev rec a en).
{ split;[exact(watch_frame s x en _ _ _ _ _ _ _ _ eq_refl Watch)|].
destruct DataX as(R&C);split.
- intros L Input;exact(YIa x en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After(YC6 x en eq_refl)(R L Input)).
- intros w q k Input;exact(YH9 x en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(YC6 x en eq_refl)(C w q k Input)). }
destruct(YgRT s bs pl rows n bo arr tx log buf address msg fence first lo en z ev rec a addr rv Fr Gap(proj1(proj2(proj2 Clear)))M Setup Rel Arg Body Before After I)as(W&D).
refine(conj(conj W(conj D Linked))(conj _ Arena)).
exact(YdcT en z ev rec ev bs pl rows n bo arr tx log builder msg fence first rv Fr Fr M Setup Supported Body Bf).
Qed.
Definition YgRX(start d:S)op:Prop:=exists f0 h ev rec a site f args x p ls rt val z, (f0=guestFn_op_staticcall \/f0=guestFn_op_delegatecall) /\ Yh(Yax op)=Yh f0/\ reached QG.entry_call start(Yh f0)h/\reached Yz d(Yh f0)h/\ Yj h=Yj s/\ YF s ev/\YH ev/\w2n rec+104<=w2n ev/\ YeR ev rec a/\Ye9 ev rec a/\cellP s ev rec a(memory s a) /\ (f=strlit "warm_address" \/f=strlit "calculate_delegation_cost" \/f=strlit "ext_code_of") /\YN site f args/\ reached(Ydw(Yh f0))h site x/\Yvq ev rec a x/\ QJ.entry_call x f args p ls rt/\evaluate(p,set_locals ls(dec_clock x))=(Some(panSem.Return val),z) /\ (f=strlit "warm_address" ->~YGt(set_locals ls(dec_clock x))ev) /\ (f=strlit "warm_address" ->site=delegated_warm/\args=[Var Local(strlit "code_address")]) /\~Yvq ev rec a z.
Lemma YgRY start d op ev root stack rec tail l kb:w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->mapped start ->Yae s ev ->YZ s ->mapped s ->Yj d=Yj s ->nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l s ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->YkA s bs pl rows n bo arr tx log builder msg fence first ev ->forall h f0 pre r,(f0=guestFn_op_staticcall \/f0=guestFn_op_delegatecall) ->Yh(Yax op)=Yh f0 ->reached QG.entry_call start(Yh f0)h ->reached Yz d(Yh f0)h ->Yj h=Yj s ->evaluate(Ydw(Yh f0),h)=(r,pre) ->YaZ r -> ~YEa s pre ev bs pl rows n bo arr tx log buf address msg fence first lo ->YgRX start d op.
Proof.
intros Before After M0 Buffer Arena M D N X(ws&item&L0&Work&PW&Placed&Loc&Prefix&Gap0&Live)Init h f0 pre r Kind Fn Hit LocalHit H Run Flow Bad.
assert(Mh:mapped h)by(change(mapped(Yj h));rewrite H;exact M).
pose proof(proj1(proj1 X))as(Ev&_).
assert(Refund:forall x z,refund_path x z ->Data x ->Data z).
{ intros x z Path(R&C);split.
- intros L Input;exact(YIa x z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Path(R L Input)).
- intros w q k Input;exact(YH9 x z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Path(C w q k Input)). }
assert(Move:forall x z,Ypj x z ev ->YvW ev x ->YvW ev z).
{ intros x z(Heap&Slots&_) (DataX&aa&ak&Linked).
split;[exact(Refund x z(refund_memory x z Heap)DataX)|].
destruct Heap as(G&Dom&Byte&Low);exists aa,ak.
exact(YzU x z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Linked ltac:(intros;now rewrite G)Dom Byte Low Slots). }
apply NNPP;intro None0;apply Bad.
assert(Every:forall u a,YH ev ->w2n u+104<=w2n ev ->YeR ev u a ->Ye9 ev u a ->cellP s ev u a(memory s a) ->LiveAt ev u a pre).
{ intros u a Fr Gap Cls Hand Cell.
enough(Yvq ev u a pre)as((Wa&Da&_) &_)by exact(conj Wa Da).
refine(YgQo s bs tx msg fence first ev u a Fr Gap Cls Hand(YvW ev)Move h pre f0 r Kind Mh _ _ Run Flow).
- intros site f args Name Here x p ls rt v z Visit I0 Enter Body Good.
destruct(classic(f=strlit "extend_memory"))as[->|Ne].
{ destruct(YgX YgC _ _ _ _ _ _ _ _ Hit Visit Here)as(site' &Root&Hc).
pose proof(path_mapped _ _ _ _ Mh Visit)as Mx.
destruct I0 as(J&Bf&Ga);split.
- destruct(YY2 start x z s ev u bs pl rows n bo arr tx log buf address msg fence first lo a site' args p ls rt v(proj1 M0)Root Hc Mx Fr Gap Cls Bf Ga Enter Body Good Before After(proj2(proj2 J))(conj(proj1 J)(proj1(proj2 J))))as(Links&Wa&Da).
exact(conj Wa(conj Da Links)).
- exact(proj2(YGN start x z x site' ev u args p ls rt v(proj1 M0)Root Hc Mx Fr Gap(conj(conj(proj1(proj2(proj1 J)))(fun _ _=>eq_refl))(conj Bf Ga))Enter Body Good)). }
assert(Fns:f=strlit "warm_address" \/f=strlit "calculate_delegation_cost" \/f=strlit "ext_code_of").
{ apply Ym0 in Name;cbn in Name;intuition congruence. }
apply NNPP;intro Lost;apply None0.
assert(Cold:f=strlit "warm_address" ->~YGt(set_locals ls(dec_clock x))ev).
{ intros ->Key;apply Lost.
exact(Y6K x z ev u a args p ls rt v(path_mapped _ _ _ _ Mh Visit)Fr Gap Cls Before After I0 Enter Body Good Key). }
assert(Site:f=strlit "warm_address" ->site=delegated_warm/\args=[Var Local(strlit "code_address")]).
{ intros ->.
assert(Handler:exists opcode,(opcode=244 \/opcode=250) /\YfX opcode=f0).
{ destruct Kind as[->| ->];[exists 250;split;[now right|reflexivity]|exists 244;split;[now left|reflexivity]]. }
destruct Handler as(opcode&Op&Fn0);rewrite<-Fn0 in Visit.
refine(YgRW opcode h x site args Op Mh Visit Here _).
destruct(wmark(Yhu opcode)site)eqn:Mk;[|reflexivity].
exfalso;apply(Cold eq_refl);apply(Y80 x ev ls Fr(proj2(proj2 I0))).
exact(YgQz opcode h ev rec bs pl rows n bo arr tx log builder msg fence first Op Mh Fr(YLl s h ev rec H Arena(proj1 X)Init)site x args p ls rt Visit Here Mk Enter). }
destruct v as[[| | | |val|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Good;subst tag;exfalso.
pose proof(path_mapped _ _ _ _ Mh Visit)as Mx.
destruct Enter as(vs&_&Found&_).
destruct Fns as[->|Other].
- assert(Fw:FLOOKUP Yi(strlit "warm_address")=Some([(strlit "addr",One)],(Yh guestFn_warm_address,One)))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Mx)Fw Found)as ->.
exact(Y4W(set_locals ls(dec_clock x))z ex(proj1 Mx)Body).
- rewrite(proj1 Mx)in Found.
exact(Yfdl _ Other vs p ls rt Found(set_locals ls(dec_clock x))z ex(proj1 Mx)Body). }
exists f0,h,ev,u,a,site,f,args,x,p,ls,rt,val,z.
repeat first[assumption|split].
- split.
2:{ exact(proj2(rjbL_data s s h ev u(f_equal(@Yx _)H) (conj(conj(proj1 Cell)(fun _ _=>eq_refl))(conj Buffer Arena)))). }
split.
+refine(watch_frame s s h _ _ _ _ _ _ _ _ H(conj _ Cell));intros owns Rt;exists owns;auto.
+split;[apply(Refund s h(YC6 s h H));split;auto|].
exact(YPZ s h _ _ _ _ _ _ _ _ _ _ _ _ _ H Init). }
split;[intros u a Fr Gap Cls Hand Cell;exact(proj1(Every u a Fr Gap Cls Hand Cell))|].
destruct(YaL _ _ _ N)as((Fr&Gap&_) &_).
destruct(proj1 Prefix)as(hp&Hp&_&Hi&_).
pose proof Fr as(Pf&Roof&_);change scratchEnd with 2965299200 in Roof.
assert(High:scratchStart<=w2n(ev+n2w 88)%w).
{ change(scratchStart<=w2n ev)in Pf;rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia. }
assert(Own:Yev s ev(ev+n2w 88)%w).
{ destruct(proj1(proj1(proj2 X)))as(tab&keys&nodes&ord&max&size&stride&Name&_).
left;exists tab;split;[exact Name|now left]. }
destruct(Y8N s root stack ev rec tail l hp _ N X Hp Hi Own High)as(Cls&_&Cell).
destruct(YFB s root stack ev rec tail l hp N X Hp Hi _ Own High)as(_&Hand&_).
exact(proj2(Every rec _ Fr Gap Cls Hand Cell)).
Qed.
Lemma YgRZ start d y op ev root stack rec tail l kb:w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->mapped start ->Yae s ev ->YZ s ->mapped s ->Yj d=Yj s ->nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l s ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->YkA s bs pl rows n bo arr tx log builder msg fence first ev ->YgRD start d y op(fun pre e=>~YEa s pre e bs pl rows n bo arr tx log buf address msg fence first lo) ->YgRX start d op.
Proof.
intros Before After M0 Buffer Arena M D N X Layout Init Loss.
destruct(YgRF _ _ _ _ _ Loss)as(h&f0&e&pre&r&Kind&Fn& (Hit&LocalHit) &Entry&E&Run&Flow&Bad).
assert(H:Yj h=Yj s)by(rewrite Entry;exact D).
pose proof(proj1(proj1 X))as(Ev&_).
unfold YF in E;rewrite(f_equal globals D:globals d=globals s)in E.
assert(e=ev)by(unfold YF in Ev;rewrite Ev in E;now injection E);subst e.
exact(YgRY start d op ev root stack rec tail l kb Before After M0 Buffer Arena M D N X Layout Init h f0 pre r Kind Fn Hit LocalHit H Run Flow Bad).
Qed.
End Loss.
End QSu.
Module Q13.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QaC Qro QZ Qlc QT QU Qaa QQ Qcy QsM Qbi QaK QN Qat Qau QrE QaT Qae QdJ QbC Qkh Qa0 Qfk QDq.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import lemmas.
Import panLang.
Import Parameters.
Import alignment.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Local Abbreviation getcode:=(Yh guestFn_get_code).
Lemma YgRa {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first tab key value ret:Yam s bs pl rows n bo arr tx log builder msg fence first ->Yb7 s tx ->Ygm s tx ->Yl s msg 152=Word tab ->mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->Yl t msg 32=Yl s msg 32/\ (forall a,scratchStart<=w2n a ->memory t a=memory s a) /\ Yb7 t tx/\Ygm t tx.
Proof.
intros Tables Order(St&Cr)Field M T K V Run.
pose proof Tables as(hp&old&fresh&warm&H&Al&Lim&BsLo&TxLo&Fence&Msg&Hi&BG&TG&Block&Tx&Warm&Group&ND&Bounds).
inversion Warm as[|rw r tail siblings Bind Rest];subst.
destruct Bind as((_&Cell) &_);change(Yl s msg 152=Word(Yq r))in Cell;rewrite Field in Cell;injection Cell as ->.
assert(Ir:List.In r((old++fresh)++r::siblings))by(apply in_or_app;right;cbn;auto).
destruct(proj1 Group r Ir)as(Ready&Away).
destruct(YpX s t hp ret M H Al Lim Run)as(_&stop&Hp&Ast&Span).
pose proof(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
pose proof(Yla s t hp r key value ret Ready H Lim M T K V Run)as W.
assert(Record:forall base len off,YS bs pl rows n bo arr tx log builder fence first base len ->off+8<=len ->Yl t base off=Yl s base off).
{ intros base len off Own Fit;destruct(Bounds base len Own)as(L&Le&End);unfold Yl.
apply(W base len _ L Le End(proj1(YfK _ _)Away base len Own));unfold YC;rewrite Yo by(pose proof(w2n_lt hp);lia);lia. }
split.
{ assert(Own:YS bs pl rows n bo arr tx log builder fence first fence(w2n first-w2n fence))by(right;split;reflexivity).
destruct(Bounds _ _ Own)as(L&Le&End).
unfold Yl;apply(W _ _ _ L Le End(proj1(YfK _ _)Away _ _ Own)).
unfold YC;rewrite Yo by(pose proof(w2n_lt hp);lia);lia. }
split;[exact(YM2 s t hp r key value ret Ready H Lim M T K V Run)|].
assert(Fit:forall spec,List.In spec tx_rows ->record_offset spec+8<=72).
{ cbn[tx_rows List.In];intros spec[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]]];vm_compute;discriminate. }
assert(Cells:forall spec,List.In spec tx_rows ->Yl t tx(record_offset spec)=Yl s tx(record_offset spec)).
{ intros spec In;apply(Record tx 72);[left;right;auto|exact(Fit spec In)]. }
split;[exact(Yih s t tx Order Cells)|].
assert(Keep:forall spec,List.In spec tx_rows ->Ygy s tx spec ->Ygy t tx spec).
{ intros spec Member(cap&q&P&Slot&Row).
unfold Yn in P,H;rewrite H in P;injection P as<-.
exists stop,q;split;[exact Hp|split;[rewrite Cells by exact Member;exact Slot|]].
apply(Yrw t hp stop q(proj1 Span)).
apply(YeU s t hp q Row Dom Byte).
intros b len a Seg C.
destruct(Ybq s tx tx_rows fresh spec Tx Member)as(p&actual&z&Eq& ((_&Sc) &_&_)).
assert(I:List.In actual(old++fresh))by(apply in_or_app;right;rewrite Eq;apply in_elt).
assert(q=actual)by(apply(Ya9 s hp hp q actual(proj1 Row)(proj1(proj1 Group actual(in_or_app _ _ _(or_introl I)))));congruence).
subst actual;rename I into Iq;clear Eq.
assert(Ne:Yq r<>Yq q).
{ rewrite map_app in ND;cbn[map]in ND;intro Eq;apply(List.NoDup_remove_2(map Yq(old++fresh))(map Yq siblings)(Yq r)ND);apply in_or_app;left;rewrite Eq;apply in_map;exact Iq. }
pose proof Row as((Base&Wi&Str&Rep) &_);destruct(YcI s hp _ _ _ _ Rep Base Str b len Seg)as(L&N&End).
exact(W b len a L N End(proj1(YfK _ _)(proj2 Group r q Ir(in_or_app _ _ _(or_introl Iq))Ne)b len Seg)C).
}
split;[refine(Keep _ _ St)|refine(Keep _ _ Cr)];cbn[tx_rows List.In];auto 10.
Qed.
End Q13.
Module QYM.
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
Import QSt Q0p QaD QPb Q13 Qro Qas QZ QT QU QCb Qcl Qao QaL QtD Qml Qyl QQ Qg7 Qbm QJ Qeh QgT Qab Qaj Qbu Qbk QaK QN Qay QaT Qc2 QiF QdJ Qak Qkh Q1I QSK.
Open Scope N_scope.
Import alignment.
Import SourceSemantics Parameters.
Lemma remaining_frame {F}(s t:state 64 F)tx:Yj t=Yj s ->Ygm s tx ->Ygm t tx.
Proof.
intros E(A&B);split;[eapply YCw;[| | |exact A]|eapply YCw;[| | |exact B]];first[exact(f_equal(@Yx F)E)|exact(f_equal(@memaddrs 64 F)E)|exact(f_equal(@be 64 F)E)].
Qed.
Lemma YgRb {F}(s t:state 64 F)child tab addr ret bs pl rows n bo arr tx log buf msg fence first:let builder:=BuilderKeyBuffer buf in mapped s ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord child) ->Yao s child 168 tab ->Yl s msg 152=Word tab ->YkN bs pl rows n bo arr tx log buf msg fence first s ->Ya s(strlit "addr")addr ->Yam t bs pl rows n bo arr tx log builder msg fence first ->evaluate(Yh guestFn_warm_address,s)=(Some(panSem.Return ret),t) ->Yl t msg 32=Yl s msg 32/\ (forall a,scratchStart<=w2n a ->memory t a=memory s a) /\ YkN bs pl rows n bo arr tx log buf msg fence first t.
Proof.
intros builder M Ev(D&Slot)Field0(((Rs&Cache&Idx) &Order) &Floor&Links)Addr Rt Run.
change(evaluate(Seq warm_mark(panLang.Return(panLang.Const(n2w 0))),s)=(Some(panSem.Return ret),t))in Run;destruct(YaE warm_mark _ s t ret eq_refl Run)as(mid&Write&End).
assert(EndFrame:Yj t=Yj mid).
{ rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;destruct(_<=?_)in End;injection End as _<-;reflexivity. }
destruct(Ydi s mid None _ _ Write)as(pc&l&rt&rv&fin& (vals&Read&L&_) &SetCall&Inner&_).
change(extra.OPT_MMAP(eval s)[YgZ 168;Var Local(strlit "addr");panLang.Const(n2w 1)]=Some vals)in Read.
cbn[extra.OPT_MMAP]in Read;rewrite(Ye4 s child 168 tab Ev D Slot)in Read.
change(eval s(Var Local(strlit "addr")))with(FLOOKUP(locals s)(strlit "addr"))in Read;destruct(FLOOKUP(locals s)(strlit "addr"))as[key|]eqn:K in Read;[|discriminate];injection Read as<-.
assert(Fs:FLOOKUP Yi(strlit "htab_set")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(Yh guestFn_htab_set,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fs in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of SetCall with evaluate(_,?st)=_=>set(en:=st)in*end.
assert(Tables:Yam en bs pl rows n bo arr tx log builder msg fence first)by(exact(Ycs s en bs pl rows n bo arr tx log builder msg fence first eq_refl Rs)).
assert(Field:Yl en msg 152=Word tab)by exact Field0.
unfold Ya in Addr;rewrite K in Addr;injection Addr as ->.
assert(FrT:Yj t=Yj fin)by(now rewrite EndFrame,Inner).
pose proof(YdZz en fin bs pl rows n bo arr tx log builder msg fence first(YD bs)warm_fields(Build_record_table 152 20 24 4)tab addr(n2w 1)rv Tables(Yxa s en _ _ Cache eq_refl eq_refl eq_refl eq_refl) (or_introl eq_refl)eq_refl Field M eq_refl eq_refl eq_refl SetCall)as Cf.
pose proof(Ydcz en fin bs pl rows n bo arr tx log builder msg fence first tab addr(n2w 1)rv Tables(Yd1 s en _ _ eq_refl Idx)Field M eq_refl eq_refl eq_refl SetCall)as Ifin.
pose proof(Yddg en fin bs pl rows n bo arr tx log builder msg fence first tab addr(n2w 1)rv Tables Order Field M eq_refl eq_refl eq_refl SetCall)as Ofin.
destruct(YgRa en fin bs pl rows n bo arr tx log builder msg fence first tab addr(n2w 1)rv Tables Floor(remaining_frame s en tx eq_refl Links)Field M eq_refl eq_refl eq_refl SetCall)as(Msg32&High&FloorF&LinksF).
split;[unfold Yl;rewrite(f_equal memory FrT:memory t=memory fin);exact Msg32|].
split;[intros a A;rewrite(f_equal memory FrT:memory t=memory fin);exact(High a A)|].
split.
- split.
+exact(conj Rt(conj(Yxa fin t _ _ Cf(f_equal(@globals 64 F)FrT)(f_equal(@memaddrs 64 F)FrT)(f_equal(@be 64 F)FrT)(f_equal(@memory 64 F)FrT))(Yd1 fin t _ _ FrT Ifin))).
+exact(Ydda fin t bs msg(f_equal(@Yx _)FrT)Ofin).
- split;[apply(Yih fin t tx FloorF)|exact(remaining_frame fin t tx FrT LinksF)].
intros;unfold Yl;now rewrite(f_equal memory FrT:memory t=memory fin).
Qed.
Lemma YgRc {F}(x z:state 64 F)ev args p ls rt rv bs pl rows n bo arr tx log buf msg fence first addr:let builder:=BuilderKeyBuffer buf in mapped x ->YH ev ->FLOOKUP(globals x)(strlit "ev")=Some(ValWord ev) ->YkA x bs pl rows n bo arr tx log builder msg fence first ev ->YkA z bs pl rows n bo arr tx log builder msg fence first ev ->YkN bs pl rows n bo arr tx log buf msg fence first x ->QJ.entry_call x(strlit "warm_address")args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(Some(panSem.Return rv),z) ->Ya(set_locals ls(dec_clock x))(strlit "addr")addr ->Yl z msg 32=Yl x msg 32/\ (forall a,scratchStart<=w2n a ->memory z a=memory x a) /\ YkN bs pl rows n bo arr tx log buf msg fence first z.
Proof.
intros builder M Fr Ev(aa&ak&_&_&E&_) (aa' &ak' &Rt&_) (Ix&Floor&Links) (vs&_&Look&_)Body Arg.
assert(Fn:FLOOKUP Yi(strlit "warm_address")=Some([(strlit "addr",One)],(Yh guestFn_warm_address,One)))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 M)Fn Look)as ->.
set(en:=set_locals ls(dec_clock x))in*.
refine(YgRb en z ev(Y8(memory x)ev 168)addr rv bs pl rows n bo arr tx log buf msg fence first M Ev _ _ _ Arg Rt Body).
- split;[apply(Ycn x ev 168 M Fr);[lia|reflexivity]|exact(Ybt x ev 168)].
- rewrite E;exact(Ybt x msg 152).
- exact(conj(lookup_handles_data x en _ _ _ _ _ _ _ _ _ _ _ _ Ix eq_refl eq_refl eq_refl) (conj Floor(remaining_frame x en tx eq_refl Links))).
Qed.
End QYM.
Module QuQ.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QbYr QyV QbS6 QT Qp6 QU Q0w Qav Qao Qbo Qfo QQ Qjy Q0h QF6 QbS5 Qac ReachKey Qaq QJ QN QCI QbS4.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Definition YeI op:=before_mark Yb5(Yh(Yax op)).
Definition YMA op:=before_mark Yb5(Ypt op).
Definition YgRd(op:N):N:=if op=?242 then 244 else 250.
Lemma YgRe op:(op=241 \/op=242) ->nsuffix 8(YeI op)=Some(YMA op) /\ donly wcall wcx 8(YeI op)=true/\ scanned_to(Yhu op)8(YeI op)false=true/\ rrk_check(wmark(Yhu op))(wax(YgRd op))(fun _=>true)(fun _=>true)(Yhu op)(YMA op)=true/\ excludes_site(YgRU op)wcx(YeI op)=true.
Proof. intros[->| ->];repeat split;vm_compute;reflexivity. Qed.
Lemma YgRf {F} op(e:state 64 F)ev rec bs pl rows n bo arr tx log builder msg fence first: (op=241 \/op=242) ->mapped e ->YH ev ->Ygh e ev rec ev bs pl rows n bo arr tx log builder msg fence first ->forall site x args p ls rt,reached(YeI op)e site x ->YN site(strlit "warm_address")args ->wmark(Yhu op)site=true ->QJ.entry_call x(strlit "warm_address")args p ls rt ->Ya(set_locals ls(dec_clock x))(strlit "addr")(ev+n2w 240)%w.
Proof.
intros Op M Fr Pe site x args p ls rt At Here Mk Enter.
destruct(YgRe op Op)as(Cut&Only&Scan&Check&_).
assert(Closed:forallb(YaF(wmark(Yhu op))(wax(YgRd op)))(functions guestAst)=true).
{ destruct Op as[->| ->];[exact(warm_closed 250(or_intror eq_refl))|exact(warm_closed 244(or_introl eq_refl))]. }
destruct(Yg9y wcall wcx(Yhu op)wcall_closed ev rec ev bs pl rows n bo arr tx log builder msg fence first 8 Fr Fr(or_introl eq_refl)_ _ e x site false Cut Only M Pe(fun B=>False_ind _(Bool.diff_false_true B))At(Yg9v site _ args Here eq_refl))as(z&Rz&Rs&Mz&Pz&Kz).
pose proof(proj2(Yg9p(wmark(Yhu op))(wax(YgRd op))(fun _=>true)(fun _=>true)(Yhu op)(YMA op)z(fun _=>True)(ev+n2w 240)%w(fun _ _ _ _=>I)(fun _ _ _ _ _ _ _ _=>I)ltac:(unfold YdEz;intros;exact I)Closed(YMA op)Check z site x(proj1 Mz)(reached_root _ _)I(Kz Scan)Rs Mk))as Key.
pose proof(path_mapped _ _ _ _ M At)as Mx.
apply Yg9s in Mk;subst site;destruct Here as(_& <-).
exact(Y9l x _ _ _ _ _ Mx Key Enter).
Qed.
Theorem YgRg {F} op(e x:state 64 F)site args: (op=241 \/op=242) ->mapped e ->reached(YeI op)e site x ->YN site(strlit "warm_address")args ->wmark(Yhu op)site=false ->site=delegated_warm/\args=[Var Local(strlit "code_address")].
Proof.
intros Op M At Here No.
destruct(YgRe op Op)as(_&_&_&_&Scan).
assert(Closed:forallb(YaF(YgRU op)wcx)(functions guestAst)=true).
{ destruct Op as[->| ->];[exact(proj1(YgRV 250(or_intror eq_refl)))|exact(proj1(YgRV 244(or_introl eq_refl)))]. }
pose proof(YaU _ _ Closed _ _ _ _(proj1 M)Scan At)as E.
unfold YgRU in E;rewrite(Yg9v _ _ _ Here eq_refl),No in E.
destruct(wmark(strlit "code_address")site)eqn:Hit;[|discriminate E].
apply Yg9s in Hit;subst site;destruct Here as(_& <-);split;reflexivity.
Qed.
End QuQ.
Module QbYs.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QjI Qxx Qjc Qlz Q71 QbND QbNs QEg Qjo QDG QbVw QbVr QbYT QFj Qas QT QU QbW QbI1 Qan Qvx Qah QR0 QRg QaE Qgo QtD QQ QbM Qa9 Qac Qai QJ QbX Qeh QgT Qab QY QaK QN QG Qay Qak Qaj QbYV QbYX QdJ Qro.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Theorem YgRh input ctxt s0 k sys ex ef v lower ev rec bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qas.builder_region)msg fence first target:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->reached(Yh guestFn_process_unchecked_system_transaction)sys(Yh guestFn_ext_code_of)ex ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->lower<=clock ef ->w2n YG<=w2n bs ->w2n(YD bs)+64<=w2n log ->w2n log+YP<=w2n tx ->YaB ex ev rec ->Yam ex bs pl rows n bo arr tx log builder msg fence first ->Ygb ex tx(YD bs) ->Yb2 ex bs tx ->Yal bs tx ->Ya ex(strlit "addr")target ->Yem ex bs tx target ->evaluate(Yh guestFn_ext_code_of,ex)=(Some(panSem.Return v),ef) -> (Yb7 ex tx ->Ygm ex tx ->YgQa ex ef tx msg) /\ Yfm ex ef bs tx msg fence first/\ (forall floor kbuf address lo items,YbL ex bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items ->YbL ef bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items) /\ (forall ws row kb,Ya6 start ws ->YbS ex ws row kb bs pl rows n bo arr tx log builder msg fence first ->YbS ef ws row kb bs pl rows n bo arr tx log builder msg fence first).
Proof.
intros D start Sys Visit U P Time Sponge Gap After Prefix RM C Idx Order Addr Mode Run.
assert(Before:w2n bs+80<=w2n log)by(pose proof(proj1 Order);lia).
pose proof(QY.reached_trans _ _ _ _ _ _ Sys Visit)as At.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 At)as Mx.
pose proof At as AtF.
assert(Sh:exists q,Yh guestFn_ext_code_of=panLang.DecCall(strlit "a")One(strlit "get_account")[panLang.Var Local(strlit "addr")]q)by(eexists;reflexivity).
destruct Sh as(q&Sh).
rewrite Sh in At,Run.
pose proof Run as Run0.
lazymatch type of Run with evaluate(?Q0,_)=_=>pose proof(reached_root Q0 ex)as S0 end.
destruct(Yiz _ ex ex ef _ _ _ _ q _ S0 Run Logic.I)as(bd&ls&rt&r0&z&Entry&In&Body&Fl0&Cases).
destruct Cases as[(v1& -> &Next&last1&Tail&Ft1)|(tag&ex' &E0&E1&_)];[|rewrite E0 in E1;discriminate E1].
pose proof Entry as(vs&Av&L&_).
cbn[extra.OPT_MMAP eval]in Av;unfold Ya in Addr;rewrite Addr in Av;injection Av as<-.
assert(Fn:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mx),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- _|discriminate L].
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in*end.
assert(Idxen:Yb2 en bs tx)by exact(Yd1 ex en _ _ eq_refl Idx).
assert(Key:Yem en bs tx target).
{ destruct Mode as[H|(A&B)];[now left|right].
exact(conj(YLL true ex en tx target eq_refl A)(YEZ ex en bs target eq_refl B)). }
destruct(Ygr en bs tx _ Idxen Key)as(Kp&Kb).
assert(Kaddr:Ya en(strlit "addr")target)by exact eq_refl.
pose proof(Ya8 _ _ _ _ _ _ _ _ In Run0 Body)as Tz.
assert(RMen:Yam en bs pl rows n bo arr tx log builder msg fence first)by exact(Ycs ex en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM).
destruct(Y5D input ctxt s0 k en z v1 target lower bs pl rows n bo arr tx log builder msg fence first D(QY.reached_trans _ _ _ _ _ _ At In)U P ltac:(lia)Sponge RMen(YjJ ex en _ _ eq_refl C)Idxen Order Kaddr Key Body)as(RMz&Cz&_).
lazymatch type of Tail with evaluate(_,?st)=_=>set(u1:=st)in*end.
assert(RM1:Yam u1 bs pl rows n bo arr tx log builder msg fence first)by exact(Ycs z u1 _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RMz).
assert(C1:Ygb u1 tx(YD bs))by exact(YjJ z u1 _ _ eq_refl Cz).
pose proof(path_mapped _ _ _ _ Mx Next)as M1.
assert(Sh2:exists r2,q=panLang.DecCall(strlit "c")(Comb[One;One])(strlit "get_code")r2(panLang.Return(panLang.Var Local(strlit "c")))).
{ assert(Q:Yh guestFn_ext_code_of=Yh guestFn_ext_code_of)by reflexivity.
rewrite Sh in Q at 1;injection Q as Eq;rewrite Eq;eexists;reflexivity. }
destruct Sh2 as(r2& ->).
destruct(Yiz _ ex u1 last1 _ _ _ _ _ _ Next Tail Logic.I)as(bd2&ls2&rt2&r02&z2&Entry2&In2&Body2&Fl2&Cases2).
destruct Cases2 as[(v2& -> &Next2&last2&Tail2&Ft2)|(tag&ex' &E0&E1&_)];[|rewrite E0 in E1;discriminate E1].
pose proof Entry2 as(vs2&A2&L2&_).
assert(Fn2:exists ps,FLOOKUP Yi(strlit "get_code")=Some(ps,(Yh guestFn_get_code,Comb[One;One])))by(eexists;vm_compute;reflexivity).
destruct Fn2 as(ps&Fn2).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 M1)Fn2 L2)as ->.
lazymatch type of Body2 with evaluate(_,?st)=_=>set(en2:=st)in*end.
assert(Me2:mapped en2)by exact M1.
assert(RM2:Yam en2 bs pl rows n bo arr tx log builder msg fence first)by exact(Ycs u1 en2 _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM1).
assert(C2:Ygb en2 tx(YD bs))by exact(YjJ u1 en2 _ _ eq_refl C1).
assert(In2f:reached(Yh guestFn_ext_code_of)ex(Yh guestFn_get_code)en2)by(rewrite Sh;exact In2).
destruct(YPH input ctxt s0 k ex _ en2 D AtF In2f)as(bs' &Bs' &Sk).
pose proof RM2 as(hp&old&fresh&warm&_&_&_&_&_&_&_&_&Bs2&_).
rewrite Bs2 in Bs';injection Bs' as<-.
lazymatch type of Tail2 with evaluate(_,?st)=_=>set(u2:=st)in*end.
assert(Final:Yj last2=Yj u2).
{ rewrite evaluate_eqn in Tail2;cbn[evaluate_body eval]in Tail2.
destruct(FLOOKUP _ _)as[w|]in Tail2;[destruct(_<=?_)in Tail2|];injection Tail2 as _<-;reflexivity. }
assert(Finish:Yj ef=Yj z2)by(rewrite Ft1,Ft2,Final;reflexivity).
split.
{ intros Fields Links.
destruct(YgQk input ctxt s0 k en z v1 lower bs pl rows n bo arr tx log builder msg fence first D(QY.reached_trans _ _ _ _ _ _ At In)U P Body ltac:(lia)Sponge target Kp Kb Kaddr RMen)as(_&Paid).
destruct(YgQb ex ex en tx msg(conj eq_refl(conj Fields Links))eq_refl eq_refl eq_refl)as(_&Oe&Le).
destruct(YgQb en z en2 tx msg(Paid Oe Le)eq_refl eq_refl eq_refl)as(W&O2&L2').
destruct(YgQc en2 z2 bs pl rows n bo arr tx log builder msg fence first v2 RM2 C2(proj1 Order)Gap After Me2 Sk Body2 O2 L2')as(V&Rest).
exact(YgQb ex z2 ef tx msg(conj(eq_trans V W)Rest) (f_equal(@Yx HostMemory.HostMemory)Finish)(f_equal(@memaddrs 64 _)Finish)(f_equal(@be 64 _)Finish)). }
split.
- apply(Yvp ex z2 ef bs tx msg fence first Finish).
pose proof(proj1(Y9r input ctxt s0 k en z v1 lower ev rec bs pl rows n bo arr tx log builder msg fence first D(QY.reached_trans _ _ _ _ _ _ At In)U P Body ltac:(lia) (YeA ex en ev rec eq_refl Prefix)RMen Sponge target Kp Kb Kaddr))as CacheZ.
assert(R0:Yfm ex ex bs tx msg fence first)by(intros owns R;exists owns;auto).
pose proof(Yqz ex en z _ _ _ _ _(Yvp ex ex en _ _ _ _ _ eq_refl R0)CacheZ)as PostZ.
pose proof(YgPi en2 z2 bs pl rows n bo arr tx log builder msg fence first v2 RM2 C2(proj1 Order)Gap After Me2 Sk Body2)as Keep.
pose proof(Yqz ex en2 z2 _ _ _ _ _(Yvp ex z en2 _ _ _ _ _ eq_refl PostZ)Keep)as Cache2.
exact Cache2.
- split.
+intros floor kbuf address lo items Rows.
apply(YcX z2 ef bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items Before After Finish).
pose proof(YgKA input ctxt s0 k en z v1 lower bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items D(QY.reached_trans _ _ _ _ _ _ At In)U P Body ltac:(lia)Sponge Before After target Kp Kb Kaddr(YcX ex en bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items Before After eq_refl Rows))as CacheZ.
pose proof(get_code_rows en2 z2 bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items v2(YcX z en2 bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items Before After eq_refl CacheZ)C2(proj1 Order)Gap After Me2 Sk Body2)as Cache2.
exact Cache2.
+intros ws row kb Work Cache.
apply(YcT z2 ef ws row kb bs pl rows n bo arr tx log builder msg fence first Finish).
assert(Get:reached(Yh guestFn_process_unchecked_system_transaction)sys(Yh guestFn_get_account)en).
{ eapply QY.reached_trans;[exact Visit|rewrite Sh;exact In]. }
pose proof(YfvJ input ctxt s0 k sys en z v1 lower ws row kb bs pl rows n bo arr tx log builder msg fence first D Sys Get U P Body ltac:(lia)Work Sponge target Kp Kb Kaddr(YcT ex en ws row kb bs pl rows n bo arr tx log builder msg fence first eq_refl Cache))as CacheZ.
pose proof(Yfwq en2 z2 ws row kb bs pl rows n bo arr tx log builder msg fence first v2(YcT z en2 ws row kb bs pl rows n bo arr tx log builder msg fence first eq_refl CacheZ)C2(proj1 Order)(proj2 Order)Me2 Sk Body2)as Cache2.
exact Cache2.
Qed.
End QbYs.
Module QbYt.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qlz QCi Qfg QSu QbYs QbYp QDp Qas QT Qag QU Qe0 QajZ QMm Qan Qao Qah QaE Qgo QQ Qa9 QeY Qac Qai QJ QaV QY QN QbH0 QbH5 QG Qay QbYV Qro QdJ QnC.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Theorem YgRi input ctxt s0 k sys ex ef v lower o ev rec a kb bs pl rows n bo arr tx log buf address msg fence first lo target:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in let builder:=BuilderKeyBuffer buf in let C:=Yvq o bs pl rows n bo arr tx log buf address msg fence first lo ev rec a in let Ix:=fun x=>YeZ x bs pl rows n bo arr tx log builder msg fence first in reached QG.entry_call start main sys ->reached main sys(Yh guestFn_ext_code_of)ex ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->w2n(YD bs)+64<=w2n log ->w2n log+YP<=w2n tx ->YH ev ->w2n rec+104<=w2n ev ->YeR ev rec a ->storage_layout start o bs pl rows n bo arr tx log buf address msg fence first lo kb ->Yal bs tx ->Ya ex(strlit "addr")target ->Yem ex bs tx target ->C ex ->Ix ex ->evaluate(Yh guestFn_ext_code_of,ex)=(Some(panSem.Return v),ef) ->C ef/\Ix ef/\YpH ex ef ev/\ (Yb7 ex tx ->Ygm ex tx ->YgQa ex ef tx msg).
Proof.
intros D start main builder C Ix Sys Visit U P Time Sponge Gap After Fr Fit Clear Layout Order Addr Mode(((Reg&Cell) & (Rows&Cache) &Links) &Bf&Ga) (Idx&Handles)Run.
pose proof(YLl bs pl rows n bo arr tx log buf msg fence first ex ex ev rec eq_refl Ga(proj1 Cell)Links)as Setup.
destruct(Yfd5 input ctxt s0 k sys sys ex ef target v ev rec ev lower bs pl rows n bo arr tx log builder msg fence first D Sys(reached_root _ _)Visit U P Time Sponge Idx Order Addr Mode Fr Fr(N.le_refl _)Setup Handles Run)as((Gf&_&_&_&Lf) &Hf&B).
pose proof(YaP _ _ _ _ Visit)as End;rewrite Run in End;cbn[snd]in End.
pose proof Idx as(RM&Code&Read).
destruct(YgRh input ctxt s0 k sys ex ef v lower ev rec bs pl rows n bo arr tx log builder msg fence first target D Sys Visit U P ltac:(lia)Sponge Gap After(proj1 Cell)RM Code Read Order Addr Mode Run)as(Paid&R&F&K).
split.
2:{ split.
- exact(conj(Ydbv input ctxt s0 k sys ex ef lower target v bs pl rows n bo arr tx log builder msg fence first D Sys Visit U P Time Sponge Idx Order Addr Mode Run)Hf).
- split;[|exact Paid].
pose proof(proj1(proj2(proj1 Cell)))as(base&cap&top&_&_&Sp&Le&_).
pose proof(YcS ex ev rec(proj1 Cell))as Low.
intros q Bound;exact(Yfd0 input ctxt s0 k sys sys ex ef target v q top lower bs pl rows n bo arr tx log builder msg fence first D Sys(reached_root _ _)Visit U P Time Sponge Idx Order Addr Mode Sp ltac:(lia)ltac:(lia)Run). }
split;[|exact(conj(B Bf)Gf)].
split.
- split;[exact(Yqz o ex ef _ _ _ _ _ Reg R)|].
pose proof(proj1(proj2(proj1 Cell)))as(base&cap&top&_&_&Sp&Le&_).
pose proof(YcS ex ev rec(proj1 Cell))as Low.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0(reached_trans _ _ _ _ _ _ Sys Visit))as M.
refine(YgRR ex ef ev rec a _ Fr Fit(proj1(proj2(proj2 Clear)))Cell _ _).
+intros key In;destruct(classic(key=strlit "scratch_ptr"))as[->|Ne].
*rewrite Sp;exact(YdcH ex ef top v M Sp Run).
*assert(I:List.In key live_keys)by(cbn in In|-*;intuition congruence).
pose proof((proj1(forallb_forall _ _))ext_live_keys key I)as Checks.
apply andb_true_iff in Checks as[Closed Check];exact(Yap _ _ Closed(_,ex)(proj1 M)Check _ _ Run).
+intros q Bound;exact(Yfd0 input ctxt s0 k sys sys ex ef target v q top lower bs pl rows n bo arr tx log builder msg fence first D Sys(reached_root _ _)Visit U P Time Sponge Idx Order Addr Mode Sp ltac:(lia)ltac:(lia)Run).
- split;[|exact Lf];split.
+intros L I;exact(F _ _ _ _ _(Rows L I)).
+intros ws item key I.
destruct Layout as(w&row&L&Work&_&_&_&Original&_).
destruct(live_cache_unique o w row ws item(proj1 Original)(proj1 I))as(-> & ->).
exact(K _ _ _ Work(Cache _ _ _ I)).
Qed.
End QbYt.
Module QXm.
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
Import Qae2 Qbc QaD QU QDd Qbe QQ Qax Qac QJ Qab Qaj QN Qae Qbs QeA Qar Qad.
Open Scope N_scope.
Import alignment.
Import SourceSemantics Parameters.
Local Opaque evaluate Yi guestAst.
Definition fresh_step {F}(x y:state 64 F):=exists hp stop,table_heap_frame x y hp stop/\ (forall k,k<>strlit "heap_ptr" ->FLOOKUP(globals y)k=FLOOKUP(globals x)k) /\ (forall q,scratchStart<=w2n q ->memory y q=memory x q).
Lemma YgRj {F}(s t:state 64 F)name src rest ret:mapped s ->YZ s ->evaluate(alloc_copy_twenty name src rest,s)=(Some(panSem.Return ret),t) ->exists u last,fresh_step s u/\reached(alloc_copy_twenty name src rest)s rest u/\ evaluate(rest,u)=(Some(panSem.Return ret),last) /\Yj t=Yj last.
Proof.
intros M Live Run;pose proof Live as(hp&fp&top& (Ptr&_) &Ord).
pose proof Ord as(_&Ceiling&_&_&_&Al&_).
pose proof(reached_root(alloc_copy_twenty name src rest)s)as Site;unfold alloc_copy_twenty in Run.
destruct(Ybc _ _ _ _ _ _ _ _ Run)as(vs&b&ls&rt&val&z&last&Args&Look&Alloc&Body&Exit).
pose proof(YUI _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Site Run Args Look Alloc)as At.
injection Args as<-;unfold lookup_code in Look;rewrite(proj1 M),Yez in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Alloc with evaluate(_,?en)=_=>destruct(YdX en z(n2w 24)val(proj1 M)eq_refl Alloc)as(p&H&Room&Limit& -> &Mem&Gl)end.
change(Yn s p)in H;unfold Yn in H;rewrite Ptr in H;injection H as<-.
specialize(Room Ceiling);change(w2n hp+24<=w2n(Yab hp(n2w 24)))in Room.
lazymatch type of Body with evaluate(_,?st)=_=>set(before:=st)in*end.
destruct(YaE(copy_twenty name src)rest before last ret eq_refl Body)as(u&Copy&Tail).
assert(Mb:mapped before)by exact(YI _ _ _ _ Alloc M).
assert(K:Ya before name hp)by apply YaT.
destruct(copy_twenty_frame before u name src hp Mb K ltac:(pose proof(w2n_lt(Yab hp(n2w 24)));lia)Copy)as(Names&Globals&Kept).
set(stop:=Yab hp(n2w 24))in*.
assert(BG:globals u=globals s|+(strlit "heap_ptr",ValWord stop))by exact(eq_trans Globals Gl).
assert(S:Yn u stop)by(unfold Yn;rewrite BG,FLOOKUP_UPDATE;reflexivity).
assert(Keys:forall k,k<>strlit "heap_ptr" ->FLOOKUP(globals u)k=FLOOKUP(globals s)k).
{ intros k Ne;rewrite BG,FLOOKUP_UPDATE;destruct(decide _);congruence. }
pose proof(evaluate_invariants _ _ _ _ Alloc)as(D1&_&B1&_);pose proof(evaluate_invariants _ _ _ _ Copy)as(D2&_&B2&_).
exists u,last;split.
2:{ split;[eapply reached_child;[exact At|apply seq_right_run;exact Copy]|split;[exact Tail|now rewrite Exit]]. }
exists hp,stop;split.
- constructor.
+exact Ptr.
+exact S.
+unfold stop,Yab;apply aligned_align.
+lia.
+apply Keys;discriminate.
+apply Keys;discriminate.
+exact(eq_trans D2 D1).
+exact(eq_trans B2 B1).
+intros q B;rewrite(Kept q)by(left;exact B);exact(f_equal(fun m=>m q)Mem).
- split;[exact Keys|].
intros q B;rewrite(Kept q)by(right;change(w2n stop<=scratchStart)in Limit;lia);exact(f_equal(fun m=>m q)Mem).
Qed.
  Lemma Y4m {F}(s t:state 64 F)ret(P:state 64 F->Prop):mapped s ->evaluate(Yjt,s)=(Some(panSem.Return ret),t) -> (forall x y,Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y) -> (forall x,P x ->YZ x) ->(forall x y,fresh_step x y ->P x ->P y) -> (forall b ls rt val z,QJ.entry_call s(strlit "ext_code_of")[Var Local(strlit "addr")]b ls rt ->evaluate(b,set_locals ls(dec_clock s))=(Some(panSem.Return val),z) ->P z) ->P t.
Proof.
intros M Run Keep Arena Fresh Code.
assert(Same:forall x y:state 64 F,Yj y=Yj x ->P x ->P y).
{ intros x y E;exact(Keep x y(f_equal(@Yx _)E)(f_equal(@memaddrs _ _)E)(f_equal(@be _ _)E)). }
assert(Read:forall p x y r,mapped x ->P x ->arithmetic_read_only(arithmetic_reader 12)p=true ->evaluate(p,x)=(r,y) ->P y).
{ intros p x y r Mx Px Check E. pose proof(YdD _(Yb3 12)p Check x y r(proj1 Mx)E)as G.
destruct(evaluate_invariants _ _ _ _ E)as(D&_&B&_);exact(Keep x y G D B Px). }
change(evaluate(DecCall(strlit "code")(Comb[One;One])(strlit "ext_code_of")[Var Local(strlit "addr")]YdF7,s)=(Some(panSem.Return ret),t))in Run.
pose proof(Yaod _ _ _ _ _ _ _ _ Run)as Tick.
destruct(Ybc _ _ _ _ _ _ _ _ Run)as(vs&b&ls&rt&val&z&last&Args&Look&Call&Tail&Exit).
assert(Pz:P z)by(eapply(Code b ls rt val);[exists vs;auto|exact Call]).
apply(Same last t);[now rewrite Exit|].
lazymatch type of Tail with evaluate(_,?st)=_=>set(mid:=st)in*end.
assert(Mm:mapped mid)by exact(YI _ _ _ _ Call M).
change(evaluate(DecCall(strlit "v")One(strlit "is_valid_delegation")[RField 0(Var Local(strlit "code"));RField 1(Var Local(strlit "code"))]YdF8,mid)=(Some(panSem.Return ret),last))in Tail.
destruct(Ybc _ _ _ _ _ _ _ _ Tail)as(ws&pc&l&ty&v&y&fin&A&L&Validate&Decision&End).
rewrite(proj1 Mm)in L.
pose proof(Yb3 12 _(proj1 delegation_readers)ws pc l ty L(set_locals l(dec_clock mid))y _(proj1 Mm)Validate)as Ec.
destruct(evaluate_invariants _ _ _ _ Validate)as(D&_&B&_).
assert(Py:P y)by(exact(Keep mid y Ec D B(Same z mid eq_refl Pz))).
apply(Same fin last);[now rewrite End|].
lazymatch type of Decision with evaluate(_,?st)=_=>set(gate:=st)in*end.
assert(Mg:mapped gate)by exact(YI _ _ _ _ Validate Mm).
assert(Pg:P gate)by(exact(Same y gate eq_refl Py)).
change(evaluate(Seq YTV YdF9,gate)=(Some(panSem.Return ret),fin))in Decision.
rewrite evaluate_eqn in Decision;cbn[evaluate_body]in Decision;rewrite fix_clock_evaluate in Decision.
destruct(evaluate(YTV,gate))as[[r|]after]eqn:Guard in Decision.
- injection Decision as -> <-;exact(Read YTV gate after _ Mg Pg(proj1(proj2 delegation_readers))Guard).
- pose proof(Read YTV gate after _ Mg Pg(proj1(proj2 delegation_readers))Guard)as Pa.
assert(Ma:mapped after)by exact(YI _ _ _ _ Guard Mg).
rewrite cost_buffer_shape in Decision.
destruct(YgRj after fin(strlit "da")YdFB YdFA ret Ma(Arena _ Pa)Decision)as(u&out&Step&R&Q&Eq).
apply(Same out fin Eq);exact(Read YdFA u out _(path_mapped _ _ _ _ Ma R) (Fresh _ _ Step Pa) (proj2(proj2 delegation_readers))Q).
Qed.
End QXm.
Module QbYu.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qlz QcD QCi QXm QSu QbYp QFj Qas QT Q0w QDd QdZ Qe0 Qaa Qao Qae0 QaG Qfo QaE Qfs QeG QQ QxJ Qac Qaq QJ Qab Qaj Qly QN Qat QG QdS Qae Qak QaF.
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
Local Abbreviation C:=(Yvq s bs pl rows n bo arr tx log buf address msg fence first lo).
Lemma YgRk ev rec a(x y:S):YH ev ->w2n rec+104<=w2n ev ->YeR ev rec a ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->fresh_step x y ->C ev rec a x ->C ev rec a y.
Proof.
intros Fr Gap Clear Before After(hp&stop&Frame&Keys&Hi) (((Regions&Cell) & (Rows&Cache) &Links) &Bf&Ga).
pose proof(YLl bs pl rows n bo arr tx log buf msg fence first x x ev rec eq_refl Ga(proj1 Cell)Links)as Setup.
destruct(YdF3 x y ev rec ev bs pl rows n bo arr tx log builder msg fence first hp stop Fr Fr Frame Keys Hi Setup)as(Gy&_&_&_&Ly).
split.
2:{ split;[|exact Gy];apply(Yjs x y ev);[apply Keys;discriminate| |exact Bf].
intros i I;apply Hi;pose proof Fr as(Floor&Roof&_).
change(scratchStart<=w2n ev)in Floor;change(w2n ev+280<=2965299200)in Roof;unfold YnG in I.
rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia. }
split.
- split.
+refine(Yqz s x y _ _ _ _ _ Regions _).
intros owns O;exists owns;split;[exact(Yt7 x y _ _ _ _ _ _ _ _ O Frame)|auto].
+pose proof(YcS x ev rec(proj1 Cell))as Low.
refine(YgRR x y ev rec a _ Fr Gap(proj1(proj2(proj2 Clear)))Cell _ _).
*intros k I;apply Keys;cbn in I;intuition congruence.
*intros;apply Hi;lia.
- split;[|exact Ly];split.
+intros L I;refine(YxE x y hp stop _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(Rows L I)Frame _ Before After).
intros k[<-|[<-|[<-|[]]]];apply Keys;discriminate.
+intros ws item kb I;pose proof(Cache ws item kb I)as C0.
destruct Frame as[H Ptr Al Bounds _ _ D B Keep].
pose proof C0 as((h&H0&_&_&Low&Ready) &Apart&KeyBuf&top&old&fresh&warm&Layout&Sep).
pose proof Layout as(Ht&_&_&BT&TF&FM&MF&FH&_).
unfold Yn in H,H0,Ht;rewrite H in H0,Ht;injection H0 as<-;injection Ht as<-.
split.
*exists stop;refine(conj Ptr(conj Al(conj(proj2 Bounds)(conj Low _)))).
refine(YiZ x y hp stop ws item Ready(proj1 Bounds) (Keys(strlit "ws")ltac:(discriminate))D B _).
intros base len q R W;apply Keep.
pose proof(YlI x hp ws item Low Ready base len R);unfold YC in W;lia.
*split;[exact Apart|split;[exact KeyBuf|exists stop,old,fresh,warm;split;[|exact Sep]]].
refine(YrW x y bs pl rows n bo arr tx log builder msg fence first hp stop old fresh warm Layout Ptr Al Bounds(Keys(strlit "bs")ltac:(discriminate)) (Keys(strlit "ts")ltac:(discriminate))D B _).
intros q Read;apply Keep;exact(Yt4 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Layout q Read).
Qed.
Lemma YgRl ev rec a:YH ev ->w2n rec+104<=w2n ev ->YeR ev rec a ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->forall u v,Yx v=Yx u ->memaddrs v=memaddrs u ->be v=be u ->C ev rec a u ->C ev rec a v.
Proof.
intros Fr Gap Cls Before After.
intros u v E D B I;apply(YgRk ev rec a u v Fr Gap Cls Before After);[|exact I].
pose proof(proj2(proj2 I))as(hp&fp&sp& (H&_) &_&Max&_&_&_&Al&_).
pose proof(f_equal fst E:memory v=memory u)as Mem.
pose proof(f_equal snd E:globals v=globals u)as G.
exists hp,hp;split.
- constructor;[exact H|unfold Yn;now rewrite G|exact Al|exact(conj(N.le_refl _)Max)|now rewrite G|now rewrite G|exact D|exact B|intros;now rewrite Mem].
- split;intros;[now rewrite G|now rewrite Mem].
Qed.
Lemma YgRm ev rec a(x y:S)ret:YH ev ->w2n rec+104<=w2n ev ->YeR ev rec a ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->mapped x ->evaluate(Yjt,x)=(Some(panSem.Return ret),y) -> (forall b ls rt val z,QJ.entry_call x(strlit "ext_code_of")[Var Local(strlit "addr")]b ls rt ->evaluate(b,set_locals ls(dec_clock x))=(Some(panSem.Return val),z) ->C ev rec a z) ->C ev rec a y.
Proof.
intros Fr Gap Cls Before After M Body Code.
refine(Y4m x y ret(C ev rec a)M Body _(fun u I=>proj2(proj2 I)) (fun u v=>YgRk ev rec a u v Fr Gap Cls Before After)Code).
exact(YgRl ev rec a Fr Gap Cls Before After).
Qed.
Definition YgRn(start d:S)op:Prop:=exists f0 h ev rec a site f args x p ls rt val z, (f0=guestFn_op_staticcall \/f0=guestFn_op_delegatecall) /\ Yh(Yax op)=Yh f0/\ reached QG.entry_call start(Yh f0)h/\reached Yz d(Yh f0)h/\ Yj h=Yj s/\ YF s ev/\YH ev/\w2n rec+104<=w2n ev/\ YeR ev rec a/\Ye9 ev rec a/\cellP s ev rec a(memory s a) /\ (f=strlit "warm_address" \/f=strlit "ext_code_of") /\YN site f args/\ reached(Ydw(Yh f0))h site x/\C ev rec a x/\ QJ.entry_call x f args p ls rt/\evaluate(p,set_locals ls(dec_clock x))=(Some(panSem.Return val),z) /\ (f=strlit "warm_address" ->~YGt(set_locals ls(dec_clock x))ev) /\ (f=strlit "warm_address" ->site=delegated_warm/\args=[Var Local(strlit "code_address")]) /\~C ev rec a z.
Theorem YgRo start d op:mapped s ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->YgRX s bs pl rows n bo arr tx log buf address msg fence first lo start d op ->YgRn start d op.
Proof.
intros M Before After(f0&h&ev&rec&a&site&f&args&x&p&ls&rt&val&z&Kind&Fn&Hit&LocalHit&E&Ev&Fr&Gap&Clear&Hand&Cell&Names&Here&At&Live&Enter&Run&Cold&Site&Lost).
destruct(classic(f=strlit "calculate_delegation_cost"))as[->|Other].
2:{ assert(N:f=strlit "warm_address" \/f=strlit "ext_code_of")by tauto.
exists f0,h,ev,rec,a,site,f,args,x,p,ls,rt,val,z;repeat first[assumption|split]. }
assert(Mh:mapped h)by(change(mapped(Yj h));rewrite E;exact M).
pose proof(path_mapped _ _ _ _ Mh At)as Mx.
pose proof Enter as(vs&_&Found&_).
assert(Fd:FLOOKUP Yi(strlit "calculate_delegation_cost")=Some([(strlit "addr",One)],(Yjt,Comb[One;One;One])))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Mx)Fd Found)as ->.
set(en:=set_locals ls(dec_clock x))in*.
assert(Path:reached(Ydw(Yh f0))h Yjt en).
{ eapply reached_child;[exact At|];destruct site;cbn[YN]in Here;try contradiction;destruct Here as[-> ->];econstructor;exact Enter. }
apply NNPP;intro None0;apply Lost.
refine(YgRm ev rec a en z val Fr Gap Clear Before After Mx Run _).
intros b l ty v y Ent Body;apply NNPP;intro Bad;apply None0.
assert(AtEn:C ev rec a en)by exact(YgRl ev rec a Fr Gap Clear Before After x en eq_refl eq_refl eq_refl Live).
exists f0,h,ev,rec,a,Yjt,(strlit "ext_code_of"),[Var Local(strlit "addr")],en,b,l,ty,v,y.
assert(W:strlit "ext_code_of"=strlit "warm_address" \/strlit "ext_code_of"=strlit "ext_code_of")by(now right).
assert(Call:YN Yjt(strlit "ext_code_of")[Var Local(strlit "addr")])by(split;reflexivity).
assert(NK:strlit "ext_code_of"=strlit "warm_address" ->~YGt(set_locals l(dec_clock en))ev)by discriminate.
assert(NS:strlit "ext_code_of"=strlit "warm_address" ->Yjt=delegated_warm/\([Var Local(strlit "addr")]:list(exp 64))=[Var Local(strlit "code_address")])by discriminate.
repeat first[assumption|split].
Qed.
End Loss.
End QbYu.
Module QKN.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QN5 QbYY QBj QT Qao Qb9 QVd QsY Qff QN Qbc Q4l QuQ Qav QbS4 QJ.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Import ListNotations.
Definition sender_site(q:prog 64):bool:=match q with|DecCall k _ f _ _=>bool_decide(k=strlit "sender") &&bool_decide(f=strlit "get_account") |_=>false end.
Definition YgRp:=Eval vm_compute in grow_bad sender_site[]20.
Definition YgRq f:=negb(YdB YgRp f).
Example sender_closed:forallb(YaF sender_site YgRq)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Definition YgRr(q:prog 64):bool:=Yni q||match q with|DecCall _ _ _ _ tail=>if sender_site q then arithmetic_read_only(arithmetic_reader 12)tail else false|_=>false end.
Definition YgRs f:=YFj f&&negb(bool_decide(f=strlit "get_account")).
Lemma sender_check op:(op=241 \/op=242) ->checked_binding_spine sender_site YgRq(YeI op)=true/\ Yjp YgRr(effect_function YgRs 5)(YeI op)=true.
Proof. intros[->| ->];split;vm_compute;reflexivity. Qed.
End QKN.
Module QbYv.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QN5 QbYY QT Qao QsY QQ Qac Qaq QbD QN Qbc Q4l QJ Qaj.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Import ListNotations.
Import QKN.
Lemma sender_leaf {F} root(start:state 64 F) (P:state 64 F->Prop)q:mapped start ->YgRr q=true ->Yni q=false -> (forall x z,Yx z=Yx x ->memaddrs z=memaddrs x ->be z=be x ->P x ->P z) -> (forall args,sender_site q=true ->YN q(strlit "get_account")args ->YcR root start P q(strlit "get_account")args) ->Yej root start P q.
Proof.
intros M Special No Same Writer.
unfold YgRr in Special;rewrite No in Special;cbn[orb]in Special.
destruct q;try discriminate Special.
lazymatch goal with|-Yej _ _ _(DecCall ?k ?sh ?f ?args ?p)=>destruct(sender_site(DecCall k sh f args p))eqn:Site in Special;[|discriminate];pose proof Site as Check;cbn[sender_site]in Check;apply andb_true_iff in Check as[_ Eq];apply bool_decide_spec in Eq;subst f;pose proof(Writer args Site(conj eq_refl eq_refl))as Fn end.
intros st0 r t0 At Live E Flow;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A in E;[|injection E as<- <-;contradiction].
destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:L in E;[|injection E as<- <-;contradiction].
destruct(clock st0=?0)eqn:Tick in E;[injection E as<- <-;contradiction|apply N.eqb_neq in Tick];rewrite fix_clock_evaluate in E.
lazymatch type of A with extra.OPT_MMAP _ ?args=_=>assert(Enter:QJ.entry_call st0(strlit "get_account")args b ls rt)by(exists vs;auto)end.
destruct(evaluate(b,_))as[[res|]u]eqn:B in E;[destruct res as[| | | |v|tag exn|evt]|];try solve[injection E as<- <-;contradiction].
- destruct(_&&_)%bool eqn:Sh in E;[|injection E as<- <-;contradiction].
pose proof(Fn _ _ _ _ _ _ At Live Enter B I)as Before.
lazymatch type of E with context[evaluate(?p,?st)]=>set(en:=st)in E;destruct(evaluate(p,en))as[o z]eqn:Tail in E end.
injection E as<- <-.
pose proof(YI _ _ _ _ B(path_mapped _ _ _ _ M At))as Mu.
pose proof(YdD _(Yb3 12)_ Special en z o(proj1 Mu)Tail)as Data.
destruct(evaluate_invariants _ _ _ _ Tail)as(D&_&Byte&_).
apply(Same u);assumption.
- injection E as<- <-;exact(Same u(empty_locals u)eq_refl eq_refl eq_refl(Fn _ _ _ _ _ _ At Live Enter B Flow)).
Qed.
End QbYv.
Module QbYw.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QCi QN5 QbYY QyV QT QdZ Qao Qb9 Qbo QbE QVd QDc Qbn QQ Qjy Qaq QbD QN Qar QbYZ QKN QbYv.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Import ListNotations.
Section Prefix.
Context {F:Type}(o:state 64 F)(bs tx msg fence first ev rec a:word 64).
Local Abbreviation Watch:=(fun x=>Ylr o x bs tx msg fence first ev rec a).
Hypotheses(Fr:YH ev)(Gap:w2n rec+104<=w2n ev)(Clear:YeR ev rec a) (Hand:Ye9 ev rec a).
Context(P:state 64 F->Prop)(Move:forall x y,Ypj x y ev ->P x ->P y).
Local Abbreviation Q:=(fun x=>Watch x/\P x).
Local Abbreviation Live:=(fun x=>Q x/\Yae x ev/\YZ x).
Theorem YgRt(e y:state 64 F)f0 r: (f0=guestFn_op_call \/f0=guestFn_op_callcode) ->mapped e -> (forall site f args,(YdB Yia f=true \/f=strlit "get_account" \/f=strlit "is_account_alive") ->YN site f args -> (f=strlit "get_account" ->sender_site site=true) ->YcR(before_mark Yb5(Yh f0))e Live site f args) ->Live e ->evaluate(before_mark Yb5(Yh f0),e)=(r,y) ->YaZ r ->Live y.
Proof.
intros Kind M Writers.
set(extra:=fun f=>bool_decide(f=strlit "is_account_alive")||bool_decide(f=strlit "charge_state_gas")).
refine(YgQm o bs tx msg fence first ev rec a Fr Gap Clear Hand P Move e y _ YgRs extra YgRr r _ _ M _ _).
- destruct Kind as[->| ->];[exact(proj2(sender_check 241(or_introl eq_refl)))|exact(proj2(sender_check 242(or_intror eq_refl)))].
- intros f B;unfold YgRs in B;apply andb_true_iff in B as[B Ne].
unfold YFj,cc_bnd in B;unfold extra;rewrite !orb_true_iff in*.
destruct B as[[[[[H|H]|H]|H]|H]|H];try tauto.
1,2:apply bool_decide_spec in H;subst f;right;left;vm_compute;reflexivity.
+apply bool_decide_spec in H;subst f;discriminate Ne.
- intros site f args[Wr|Ext]Here.
+refine(Writers site f args(or_introl Wr)Here _);intros ->;discriminate Wr.
+unfold extra in Ext;apply orb_true_iff in Ext as[A|C].
*apply bool_decide_spec in A;subst f;refine(Writers site _ args(or_intror(or_intror eq_refl))Here _);discriminate.
*apply bool_decide_spec in C;subst f;exact(setup_state_charge o bs tx msg fence first ev rec a Fr Gap Hand P Move _ e site args M Here).
- intros q Sp No T;refine(sender_leaf _ e Live q M Sp No T _).
intros args Site Here;exact(Writers q _ args(or_intror(or_introl eq_refl))Here(fun _=>Site)).
Qed.
End Prefix.
End QbYw.
Module Q7H.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QCi QbYZ QbYa QPb QI2 QbYc QbYd QbYe QSu QN5 QDp Qas QyV QT QkX QdZ QdU Qaa Qao Qb9 Qbo QbE QaE Qfs Qbn Qqh QdH Qml QQ Qbz QfO QwD Qac Qaq QJ Qab Qaj QN QG Qar QZ QbWk QbYl QYM QuQ Qfo Q0w QbS4 QCI Qak QY Qai QU Qgo Qa9 QbYt QbYu Qan Qah Qyl Qay QKN QbYw.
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
Definition Yfy ev u a(x:S):= (Ylr s x bs tx msg fence first ev u a/\(Links ev x/\Tables x/\Ymq s x ev msg)) /\Yae x ev/\YZ x.
Definition YGb(en:S):Prop:=exists target,Ya en(strlit "addr")target/\Yem en bs tx target.
Definition YgRu(h:S)f0 ev:Prop:=forall u a site args x p ls rt val z,YH ev ->w2n u+104<=w2n ev ->YeR ev u a ->YN site(strlit "ext_code_of")args ->reached(before_mark Yb5(Yh f0))h site x ->Yfy ev u a x ->QJ.entry_call x(strlit "ext_code_of")args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(Some(panSem.Return val),z) ->YGb(set_locals ls(dec_clock x)) ->Yfy ev u a z.
Lemma YPQ input ctxt s0 k sys h f0 ev lower kb:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in reached QG.entry_call start main sys ->reached main sys(Yh f0)h ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->w2n(YD bs)+64<=w2n log ->w2n log+YP<=w2n tx ->Yal bs tx ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->YgRu h f0 ev.
Proof.
intros D start main Sys Handler U P Time Sponge KeyGap After Order Layout rec a site args x p ls rt val z Fr Gap Clear Here At((Wa&Lx& (Idx&O&L) &Saved) &Bf&Ga)Enter Run(target&Addr&Mode).
set(en:=set_locals ls(dec_clock x))in*.
destruct(YgX Yb5 _ _ _ _ _ _ _ _ Handler At Here)as(site' &Visit&There).
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0(reached_trans _ _ _ _ _ _ Sys Visit))as M.
pose proof Enter as(vs&_&Found&_).
assert(Fd:FLOOKUP Yi(strlit "ext_code_of")=Some([(strlit "addr",One)],(Yh guestFn_ext_code_of,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 M)Fd Found)as ->.
assert(Path:reached main sys(Yh guestFn_ext_code_of)en).
{ eapply reached_child;[exact Visit|];destruct site';cbn[YN]in There;try contradiction;destruct There as[-> ->];econstructor;exact Enter. }
assert(Before:w2n bs+80<=w2n log)by(pose proof(proj1 Order);lia).
destruct(YgRi input ctxt s0 k sys en z val lower s ev rec a kb bs pl rows n bo arr tx log buf address msg fence first lo target D Sys Path U P Time Sponge KeyGap After Fr Gap Clear Layout Order Addr Mode(YgRl s bs pl rows n bo arr tx log buf address msg fence first lo ev rec a Fr Gap Clear Before After x en eq_refl eq_refl eq_refl(conj(conj Wa Lx)(conj Bf Ga))) (lookup_handles_data x en _ _ _ _ _ _ _ _ _ _ _ _ Idx eq_refl eq_refl eq_refl)Run)as(((Wz&Lz) &Bg) &Iz&High&Paid).
destruct(Paid O(remaining_frame x en tx eq_refl L))as(Low&Rest).
exact(conj(conj Wz(conj Lz(conj(conj Iz Rest)(Yq4 s x z ev msg Saved(conj Low High)))))Bg).
Qed.
Definition YgRv(h:S)f0 ev:Prop:=exists u a site f args x p ls rt val z,YH ev/\w2n u+104<=w2n ev/\ YeR ev u a/\Ye9 ev u a/\cellP s ev u a(memory s a) /\ (f=strlit "warm_address" \/f=strlit "calculate_delegation_cost" \/f=strlit "ext_code_of" \/f=strlit "get_account" \/f=strlit "is_account_alive") /\YN site f args/\ reached(before_mark Yb5(Yh f0))h site x/\Yfy ev u a x/\ QJ.entry_call x f args p ls rt/\evaluate(p,set_locals ls(dec_clock x))=(Some(panSem.Return val),z) /\ (f=strlit "warm_address" ->~YGt(set_locals ls(dec_clock x))ev) /\ (f=strlit "warm_address" ->site=delegated_warm/\args=[Var Local(strlit "code_address")]) /\ (f=strlit "ext_code_of" ->~YGb(set_locals ls(dec_clock x))) /\(f=strlit "get_account" ->sender_site site=true) /\ ~Yfy ev u a z.
Lemma YgRw start h pre f0 r ev root stack rec tail l kb: (f0=guestFn_op_call \/f0=guestFn_op_callcode) ->reached QG.entry_call start(Yh f0)h ->Yj h=Yj s ->evaluate(before_mark Yb5(Yh f0),h)=(r,pre) ->YaZ r ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->mapped start ->Yae s ev ->YZ s ->mapped s ->nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l s ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->YkA s bs pl rows n bo arr tx log builder msg fence first ev ->YgRu h f0 ev ->Tables s ->~(Tables pre/\ Ymq s pre ev msg/\ YEa s pre ev bs pl rows n bo arr tx log buf address msg fence first lo) ->YgRv h f0 ev.
Proof.
intros Kind Hit H Run Flow Before After M0 Buffer Arena M N X(ws&item&L0&Work&PW&Placed&Loc&Prefix&Gap0&Live)Init Safe Seed Bad.
assert(Mh:mapped h)by(change(mapped(Yj h));rewrite H;exact M).
assert(Refund:forall x z,refund_path x z ->Data x ->Data z).
{ intros x z Path(R&C);split.
- intros L Input;exact(YIa x z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Path(R L Input)).
- intros w q k Input;exact(YH9 x z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Path(C w q k Input)). }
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
apply NNPP;intro None0;apply Bad.
assert(Every:forall u a,YH ev ->w2n u+104<=w2n ev ->YeR ev u a ->Ye9 ev u a ->cellP s ev u a(memory s a) ->Yfy ev u a pre).
{ intros u a Fr Gap Cls Hand Cell.
refine(YgRt s bs tx msg fence first ev u a Fr Gap Cls Hand(fun x=>Links ev x/\Tables x/\Ymq s x ev msg)Move h pre f0 r Kind Mh _ _ Run Flow).
- intros site f args Name Here Sender x p ls rt v z Visit I0 Enter Body Good.
destruct(classic(f=strlit "extend_memory"))as[->|Ne].
{ destruct(YgX Yb5 _ _ _ _ _ _ _ _ Hit Visit Here)as(site' &Root&Hc).
pose proof(path_mapped _ _ _ _ Mh Visit)as Mx.
destruct I0 as((Wa0&Lx&Tx&Saved) &Bf&Ga);pose proof(conj Wa0 Lx)as J;split.
- destruct(YY2 start x z s ev u bs pl rows n bo arr tx log buf address msg fence first lo a site' args p ls rt v(proj1 M0)Root Hc Mx Fr Gap Cls Bf Ga Enter Body Good Before After(proj2(proj2 J))(conj(proj1 J)(proj1(proj2 J))))as(Links&Wa&Da).
refine(conj Wa(conj(conj Da Links)_)).
destruct(Y6f _ _ _ _ _ _ _ _ _ _ _ _ start x z ev u site' args p ls rt v(proj1 M0)Root Hc Mx Fr Gap(proj1(proj2 Wa0))Bf Ga Enter Body Good Tx)as(Low&High&TableZ).
exact(conj TableZ(Yq4 s x z ev msg Saved(conj Low High))).
- exact(proj2(YGN start x z x site' ev u args p ls rt v(proj1 M0)Root Hc Mx Fr Gap(conj(conj(proj1(proj2(proj1 J)))(fun _ _=>eq_refl))(conj Bf Ga))Enter Body Good)). }
assert(Fns:f=strlit "warm_address" \/f=strlit "calculate_delegation_cost" \/f=strlit "ext_code_of" \/f=strlit "get_account" \/f=strlit "is_account_alive").
{ destruct Name as[Name|Name];[apply Ym0 in Name;cbn in Name|];intuition congruence. }
apply NNPP;intro Lost;apply None0.
destruct v as[[| | | |val|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Good;subst tag;exfalso.
pose proof(path_mapped _ _ _ _ Mh Visit)as Mx.
assert(Free:YeY f=true)by(destruct Fns as[->|[->|[->|[->| ->]]]];vm_compute;reflexivity).
exact(Yj1(p,set_locals ls(dec_clock x))(proj1 Mx)(Ysy x _ args p ls rt(proj1 Mx)Enter Free)_ _ Body ex eq_refl). }
assert(Cold:f=strlit "warm_address" ->~YGt(set_locals ls(dec_clock x))ev).
{ intros ->Key;apply Lost.
destruct I0 as((Wa& (Da&Lx) &Tx&Saved) &Bf&Ga).
pose proof(path_mapped _ _ _ _ Mh Visit)as Mx.
destruct(Y6K s bs pl rows n bo arr tx log buf address msg fence first lo x z ev u a args p ls rt _ Mx Fr Gap Cls Before After(conj(conj Wa(conj Da Lx))(conj Bf Ga))Enter Body Good Key)as((Wz&Dz&Lz) &Bg).
destruct Key as(addr&Arg&_).
refine(conj(conj Wz(conj(conj Dz Lz)_))Bg).
destruct(YgRc x z ev args p ls rt val bs pl rows n bo arr tx log buf msg fence first addr Mx Fr(proj1(proj1(proj1(proj2 Wa))))Lx Lz Tx Enter Body Arg)as(Low&High&TableZ).
refine(conj TableZ(Yq4 s x z ev msg Saved(conj Low _))).
intros q Bound;apply High;pose proof(proj1 Fr)as Floor;change(scratchStart<=w2n ev)in Floor;lia. }
assert(Site:f=strlit "warm_address" ->site=delegated_warm/\args=[Var Local(strlit "code_address")]).
{ intros ->.
assert(Handler:exists op,(op=241 \/op=242) /\Yax op=f0).
{ destruct Kind as[->| ->];[exists 241;split;[now left|reflexivity]|exists 242;split;[now right|reflexivity]]. }
destruct Handler as(op&Op&Fn);rewrite<-Fn in Visit.
refine(YgRg op h x site args Op Mh Visit Here _).
destruct(wmark(Yhu op)site)eqn:Mk;[|reflexivity].
exfalso;apply(Cold eq_refl);apply(Y80 x ev ls Fr(proj2(proj2 I0))).
exact(YgRf op h ev rec bs pl rows n bo arr tx log builder msg fence first Op Mh Fr(YLl bs pl rows n bo arr tx log buf msg fence first s h ev rec H Arena(proj1 X)Init)site x args p ls rt Visit Here Mk Enter). }
assert(Ext:f=strlit "ext_code_of" ->~YGb(set_locals ls(dec_clock x))).
{ intros ->Arg;apply Lost;exact(Safe u a site args x p ls rt val z Fr Gap Cls Here Visit I0 Enter Body Arg). }
exists u,a,site,f,args,x,p,ls,rt,val,z.
repeat first[assumption|split].
- split.
2:{ exact(proj2(rjbL_data s s h ev u(f_equal(@Yx _)H) (conj(conj(proj1 Cell)(fun _ _=>eq_refl))(conj Buffer Arena)))). }
split.
+refine(watch_frame s s h _ _ _ _ _ _ _ _ H(conj _ Cell));intros owns Rt;exists owns;auto.
+split.
2:{ split.
2:{ split;[unfold Yl|intros q Bound];now rewrite(f_equal memory H:memory h=memory s). }
refine(Yys _ _ _ _ _ _ _ _ _ _ _ _ s h Seed(fun k _=>_) (f_equal(@memaddrs 64 _)H)(f_equal(@be 64 _)H)_).
- now rewrite(f_equal globals H:globals h=globals s).
- intros;now rewrite(f_equal memory H:memory h=memory s). }
split;[apply(Refund s h(YC6 s h H));split;auto|].
exact(YPZ s h _ _ _ _ _ _ _ _ _ _ _ _ _ H Init). }
destruct(YaL _ _ _ N)as((Fr&Gap&_) &_).
destruct(proj1 Prefix)as(hp&Hp&_&Hi&_).
pose proof Fr as(Pf&Roof&_);change scratchEnd with 2965299200 in Roof.
assert(High:scratchStart<=w2n(ev+n2w 88)%w).
{ change(scratchStart<=w2n ev)in Pf;rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia. }
assert(Own:Yev s ev(ev+n2w 88)%w).
{ destruct(proj1(proj1(proj2 X)))as(tab&keys&nodes&ord&max&size&stride&Name&_).
left;exists tab;split;[exact Name|now left]. }
destruct(Y8N s root stack ev rec tail l hp _ N X Hp Hi Own High)as(Cls&_&Cell).
destruct(YFB s root stack ev rec tail l hp N X Hp Hi _ Own High)as(_&Hand&_).
destruct(Every rec _ Fr Gap Cls Hand Cell)as((_& (DataPre&_) &Tx&Saved) &_).
refine(conj Tx(conj Saved(conj _ DataPre))).
intros u a Fr0 Gap1 Cls0 Hand0 Cell0;exact(proj1(proj1(Every u a Fr0 Gap1 Cls0 Hand0 Cell0))).
Qed.
End Loss.
End Q7H.
Module QFG.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QjI QbFU Qlz QbND QCi QbVr Qfg QbYX QbWk Q7H QbYp QDp Qas QZ QT QU Qan Qaa Qao QQM Qah QaE Qgo QQ Qa9 Qac Qai QJ QaV QY QN Qkl QG QdS Qae QbG QaC QbC Qcy Qaj4 Qau Qa0 Qbl QaT QaL Qbh QcN.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Theorem YgRx input ctxt s0 k sys en z ret lower o ev rec a kb bs pl rows n bo arr tx log buf address msg fence first lo target:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in let builder:=BuilderKeyBuffer buf in let C:=Yfy o bs pl rows n bo arr tx log buf address msg fence first lo ev rec a in reached QG.entry_call start main sys ->reached main sys(Yh guestFn_get_account)en ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->YH ev ->w2n rec+104<=w2n ev ->YeR ev rec a ->storage_layout start o bs pl rows n bo arr tx log buf address msg fence first lo kb ->Yal bs tx ->Ya en(strlit "addr")target ->Yem en bs tx target ->C en ->evaluate(Yh guestFn_get_account,en)=(Some(panSem.Return ret),z) ->C z.
Proof.
intros D start main builder C Sys Visit U P Time Sponge Before After Fr Fit Clear Layout Order Addr Mode(((Reg&Cell) & ((Rows&Cache) &aa&ak&Linked) & (Ix&Ord&Links) &Saved) &Bf&Ga)Run.
pose proof(YaP _ _ _ _ Visit)as End;rewrite Run in End;cbn[snd]in End.
assert(T:lower<=clock z)by lia.
pose proof(reached_trans _ _ _ _ _ _ Sys Visit)as At.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 At)as M.
destruct(Yfq en ev rec(proj1 Cell))as(sp&Sp&Low&Cap).
pose proof(proj1 Ix)as(RM&Code&Read).
destruct(Ygr en bs tx target Read Mode)as(Kp&Kb).
destruct(YfZD input ctxt s0 k sys en z target ret ev sp lower bs pl rows n bo arr tx log builder msg fence first aa ak D Sys Visit U P Time Sponge Order Ix Addr Mode Fr Linked Sp ltac:(lia)Run)as(Iz&Lz).
destruct(Y9r input ctxt s0 k en z ret lower ev rec bs pl rows n bo arr tx log builder msg fence first D At U P Run T(proj1 Cell)RM Sponge target Kp Kb Addr)as(R&High).
destruct(proj2(YgQk input ctxt s0 k en z ret lower bs pl rows n bo arr tx log builder msg fence first D At U P Run T Sponge target Kp Kb Addr RM)Ord Links)as(W&Rest).
pose proof(Yt1 en z _(proj1 M)Run)as Keys.
pose proof(YMB en z sp ret M Sp Run)as Sz.
split.
- split.
+split;[exact(Yqz o en z _ _ _ _ _ Reg R)|].
refine(YgRR en z ev rec a _ Fr Fit(proj1(proj2(proj2 Clear)))Cell _ High).
intros key I;destruct I as[<-|[<-|[<-|[<-|[<-|[]]]]]];try solve[apply Keys;auto].
rewrite Sp;exact Sz.
+split.
2:{ refine(conj(conj Iz Rest)(Yq4 o en z ev msg Saved(conj W _))).
intros q Bound;apply High;lia. }
split;[|exists aa,ak;exact Lz];split.
*intros L I;exact(YgKA input ctxt s0 k en z ret lower bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo L D At U P Run T Sponge Before After target Kp Kb Addr(Rows L I)).
*intros ws item key I.
destruct Layout as(w&row&L&Work&_&_&_&Original&_).
destruct(live_cache_unique o w row ws item(proj1 Original)(proj1 I))as(-> & ->).
exact(YfvJ input ctxt s0 k sys en z ret lower _ _ key bs pl rows n bo arr tx log builder msg fence first D Sys Visit U P Run T Work Sponge target Kp Kb Addr(Cache _ _ _ I)).
- split.
+refine(Yjs en z ev(Keys _(or_intror(or_intror(or_intror eq_refl))))_ Bf).
intros i Off;unfold Yl;apply High;pose proof Fr as(_&Roof&_).
change(w2n ev+280<=2965299200)in Roof;unfold YnG in Off.
rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia.
+destruct Ga as(hp&fp&top& (H&Fp&St) &Base&Hi&L&Le&Up&_&Af&As).
rewrite Sp in St;injection St as<-.
destruct(proj1(proj1 Iz))as(stop&_&_&_&Hz&Al&Lim&_).
destruct(YfYN en z(w2n hp)ret(proj1 M)(ex_intro _ hp(conj H(conj(N.le_refl _)Hi)))Run)as(next&Ptr&Grow&_).
unfold Yn in Hz;rewrite Hz in Ptr;injection Ptr as<-.
exists stop,fp,sp;split.
*split;[exact Hz|split;[rewrite Keys by auto;exact Fp|exact Sz]].
*exact(conj(N.le_trans _ _ _ Base Grow)(conj Lim(conj L(conj Le(conj Up(conj Al(conj Af As))))))).
Qed.
Lemma YpS {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first key:Yd7 s bs pl rows n bo arr tx log builder msg fence first ->w2n key+27<=w2n bs+80 ->Yem s bs tx key.
Proof.
intros((hp&old&fresh&warm&H&Al&Lim&BT&Th&Fm&Msg&Top&BG&TG&Block&Tx&Warm&Group&ND&Bounds) &_& (ha&a&Ha&Sa&Ra&Wa) &hb&b&Hb&Sb&Rb&Wb)Low.
unfold Yn in Ha,Hb;rewrite H in Ha,Hb;injection Ha as<-;injection Hb as<-.
assert(O:YS bs pl rows n bo arr tx log builder fence first(n2w 88)(w2n bs+80-88))by(left;left;unfold YbC;right;right;right;right;right;auto).
destruct(Bounds _ _ O)as(_&Len&_).
assert(Carry:forall base specs items spec q,(forall r,List.In r items ->List.In r((old++fresh)++warm)) ->List.Forall2(YaV s base)specs items ->List.In spec specs ->Yao s base(record_offset spec)(Yq q) ->YaR s hp q ->Yau q=20 ->Y93 hp q key).
{ intros base specs items spec q Side Re In Slot R Width;destruct(Ybq s base specs items spec Re In)as(pr&actual&po&Eq&Sa0&_).
assert(I:List.In actual((old++fresh)++warm))by(apply Side;rewrite Eq;apply in_elt).
destruct(proj1 Group actual I)as(Ready&Away).
assert(Same:q=actual)by(apply(Ya9 s hp hp q actual(proj1 R)Ready);pose proof(proj2 Slot);pose proof(proj2 Sa0);congruence).
subst actual;left;rewrite Width;destruct(Away _ _ _ _ O(or_introl(conj eq_refl eq_refl)))as[Sep|Sep];change(w2n(n2w 88:word 64))with 88 in Sep;pose proof(proj1 Ready)as Base;unfold sourceBase in Base;lia. }
right;split.
- exists hp,a;split;[exact H|split;[exact Sa|split;[exact Ra|split;[exact Wa|]]]].
apply(Carry tx tx_rows fresh(Build_record_table 8 20 24 32)a);[intros;apply in_or_app;left;apply in_or_app;auto|exact Tx|left;reflexivity|exact Sa|exact Ra|exact Wa].
- exists hp,b;split;[exact H|split;[exact Sb|split;[exact Rb|split;[exact Wb|]]]].
apply(Carry bs(block_rows++[YaJ])old YaJ b);[intros;apply in_or_app;left;apply in_or_app;auto|exact Block|apply in_or_app;right;left;reflexivity|exact Sb|exact Rb|exact Wb].
Qed.
End QFG.
Module QbYx.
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
Import QjI Qjc QbYM QLN QbYN QAV QbYS QbYT QFG QbWk Qh1 Qcj QT QU Qb1J Qan Qaa Qm2 Qgo QQ QdL Qa9 Qbz Qac Qai Qkm Qaq QJ Qab QY QN SiteTracker QG Qad.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation opcode:=(Yh guestFn_op_selfdestruct).
Definition Y5z:=Eval cbv[QdL.site destruct_alive]in QdL.site[nested]destruct_alive.
Theorem YgRy input ctxt initial k(h x o:S)root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b site args f lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let boot:=set_clock k initial in reached QG.entry_call boot opcode h ->YB QG.entry_call boot lower ->YA QG.entry_call boot lower ->mapped h ->Yj h=Yj o ->Yck o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b h ->Yzm o ev msg bs ->w2n YG<=w2n bs ->Yal bs tx ->lreach opcode h site x ->YN site f args ->List.In f(List.tl(List.tl YOm)) ->lower<=clock x ->exists z key,mapped z/\Yd7 z bs pl rows n bo arr tx log builder msg fence first/\ Ya z(strlit "beneficiary")(ev+n2w 240)%w/\Ya z(strlit "originator")key/\ YcG bs key/\reached opcode h Y5z z/\lreach Y5z z site x.
Proof.
intros D boot Visit U P M Eq B Loc Floor Order At Here In Time.
destruct(YgQV h x o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b site args f M Eq B Loc Floor At Here(or_intror In))as(y&key&My&I&Addr&Orig&Key&Path&Next).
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
exists z,key;split;[exact(path_mapped _ _ _ _ M PathZ)|].
refine(conj(Yi1 u z _ _ _ _ _ _ _ _ _ _ _ _ Iu eq_refl eq_refl eq_refl) (conj _(conj _(conj Key(conj PathZ Later))))).
- exact(YfeH y u(strlit "alive") (strlit "beneficiary")v _ ltac:(discriminate)Addr).
- exact(YfeH y u(strlit "alive") (strlit "originator")v _ ltac:(discriminate)Orig).
Qed.
Lemma YgRz input ctxt initial k(x z:S)key lower bs pl rows n bo arr tx log builder msg fence first site body ls rt v:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let boot:=set_clock k initial in reached QG.entry_call boot site x ->YN site(strlit "get_account")[Var Local(strlit "originator")] ->YB QG.entry_call boot lower ->YA QG.entry_call boot lower ->mapped x ->Yd7 x bs pl rows n bo arr tx log builder msg fence first ->Ya x(strlit "originator")key ->YcG bs key ->w2n YG<=w2n bs ->Yal bs tx ->QJ.entry_call x(strlit "get_account")[Var Local(strlit "originator")]body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->Yd7 z bs pl rows n bo arr tx log builder msg fence first/\YgH z/\YfW x z tx msg.
Proof.
intros D boot Visit Here U P M I Orig Key Floor Order En Call Time.
pose proof(YeX _ _ _ _ _ _ _ _ _ Visit Here En)as Into.
destruct En as(vs&Read&L&_).
cbn[extra.OPT_MMAP eval]in Read;unfold Ya in Orig;rewrite Orig in Read;injection Read as<-.
assert(Fn:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- _|discriminate L].
lazymatch type of Call with evaluate(_,?st)=_=>set(c:=st)in*end.
pose proof(Yi1 x c bs pl rows n bo arr tx log builder msg fence first I eq_refl eq_refl eq_refl)as Ic.
assert(Mode:Yem c bs tx key).
{ destruct Key as[Low|Hi];[exact(YpS c bs pl rows n bo arr tx log builder msg fence first key Ic Low)|now left]. }
destruct Ic as(R&Cache&Ix).
split;[exact(Y5D input ctxt initial k c z v key lower bs pl rows n bo arr tx log builder msg fence first D Into U P Time Floor R Cache Ix Order eq_refl Mode Call)|].
destruct(Ygr c bs tx key Ix Mode)as(Tx&Bl).
destruct(YgQC input ctxt initial k c z v lower bs pl rows n bo arr tx log builder msg fence first D Into U P Call Time Floor key Tx Bl eq_refl R)as(Post&Records).
split;[|exact(Yho x c z tx msg(YgV x c tx msg eq_refl)Records)].
destruct Post as(hp&_&_&_&Hp&Al&Lim&BT&TF&FM&MF&FH&_).
exists hp;split;[exact Hp|split;[change(2701132496<=w2n bs)in Floor;unfold sourceBase;lia|auto]].
Qed.
End QbYx.
Module QbYy.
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
Import Qbc Qjc QLN QQv QAV QbYx QbYR QNq QbWk Qanm QbUt Qey Qcj QT Qag QU Qsw Qck QCF Qb1J Qan QaF Qao Qb9 Q7s QaG Qm2 Qgo QdP QzL QQ QdL Qa9 Qbz Qac Qai Qkm QSi Qaq QJ QajH Qab Qaj QjN QY Qbi QN SiteTracker QG Qae.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation opcode:=(Yh guestFn_op_selfdestruct).
Definition YgS0:=Eval cbv[QdL.site Y5z]in QdL.site[nested]Y5z.
Definition YgS1(p:prog 64):=match p with|Seq(Call _ f _)_=>bool_decide(f=strlit "get_account") |_=>false end.
Definition YgS2 f:=arithmetic_reader 8 f||YdB(List.map strlit["stack_pop";"charge_gas";"pc_add";"credit_state_gas_refund";"charge_state_gas"])f.
Definition YgS3:=Eval vm_compute in match first_mark_before_call YgS1(strlit "get_account")YgS0 with Some p=>p|None=>Skip end.
Local Example second_checked:contextual_prefix_check(fun _=>false)YgS1 YgS2 YgS0=true.
Proof. vm_compute;reflexivity. Qed.
Lemma YgS4 {F}(x z:state 64 F)bs pl rows n bo arr tx log builder msg fence first:YlS x z ->Yd7 x bs pl rows n bo arr tx log builder msg fence first ->Yd7 z bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros(G&D&B&W)(R&C&I).
pose proof R as(hp&_&_&_&H&A&Cap&BT&TF&FM&MF&FH&_).
assert(Hz:Yn z hp)by(unfold Yn;now rewrite G).
assert(Keep:forall p,w2n p+8<=w2n hp ->memory z p=memory x p)by(intros p E;apply W;exact(N.le_trans _ _ _ E Cap)).
split;[exact(YXt x z _ _ _ _ _ _ _ _ _ _ _ _ hp hp R H Hz A(conj(N.le_refl _)Cap)ltac:(now rewrite G)ltac:(now rewrite G)D B Keep)|].
split;[exact(Yda4 x z hp hp tx _ C H Hz(N.le_refl _)ltac:(lia)D B Keep)|].
exact(Ydbi x z bs pl rows n bo arr tx log builder msg fence first hp hp R I H Hz(N.le_refl _)D B(fun p _=>Keep p)).
Qed.
Lemma YgS5(y x:S)ev bs pl rows n bo arr tx log builder msg fence first key site args:mapped y ->YH ev ->YF y ev ->Yd7 y bs pl rows n bo arr tx log builder msg fence first ->Ya y(strlit "originator")key ->lreach YgS0 y site x ->YN site(strlit "get_account")args ->Yd7 x bs pl rows n bo arr tx log builder msg fence first/\ Ya x(strlit "originator")key/\args=[Var Local(strlit "originator")].
Proof.
intros M Fr Ev I Orig At Here.
set(P:=fun u:S=>Yd7 u bs pl rows n bo arr tx log builder msg fence first).
assert(Move:forall s t:S,Yj t=Yj s ->P s ->P t).
{ intros s t E Is;exact(Yi1 s t _ _ _ _ _ _ _ _ _ _ _ _ Is(f_equal(@Yx _)E)(f_equal(@memaddrs 64 _)E)(f_equal(@be 64 _)E)). }
assert(K:keeps_key(strlit "ev")Ynj YgS0=true)by(vm_compute;reflexivity).
assert(Calls:YlE YgS0 y P YgS2).
{ intros q u f argv p ls rt Hit H Name En z v Run Pre.
pose proof(path_mapped _ _ _ _ M(Yaa _ _ _ _ Hit))as Mu.
apply(Move z(Yj z)eq_refl).
refine(YgS4 u z _ _ _ _ _ _ _ _ _ _ _ _ _(Move(Yj u)u eq_refl Pre)).
apply orb_true_iff in Name as[Read|Gas].
- destruct En as(vs&_&Lk&_);rewrite(proj1 Mu)in Lk.
pose proof(Yb3 8 f Read vs p ls rt Lk(set_locals ls(dec_clock u))z _(proj1 Mu)Run)as Eq.
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
refine(conj(f_equal snd Eq)(conj D(conj B _)));intros;now rewrite(f_equal fst Eq:memory z=memory u).
- pose proof(eq_trans(proj2(YpD _ _(proj1 active_writer_table)_ _ _ _(proj1 M)K Hit))Ev)as Eu.
exact(Y0K u z ev f argv p ls rt _ Mu Fr Eu Gas En Run Logic.I). }
destruct(YtP YgS1(strlit "get_account")YgS0 YgS3 y x site args eq_refl At Here)as(mid&Prefix&Rest).
pose proof(Ydre _ y P(fun _=>false)YgS1 YgS2 _ _ _ _(proj1 M)ltac:(intros p Bad;discriminate)Calls Prefix second_checked(lr0 _ _) (Move y(Yj y)eq_refl I))as Ready.
assert(Keep:Ya x(strlit "originator")key).
{ unfold Ya;rewrite(Yjq(strlit "originator")YgS0 y site x ltac:(vm_compute;reflexivity)At);exact Orig. }
unfold YgS3 in Rest.
apply YeE in Rest;destruct Rest as[[->_]|[Branch|(z&_&Later)]].
- contradiction.
- destruct(QSi.call_leaf _ _ _ _ _ _ Branch Logic.I)as(-> & ->).
split;[exact(Move(Yj mid)mid eq_refl Ready)|exact(conj Keep(eq_sym(proj2 Here)))].
- exfalso;refine(YkU _ _ _ _ _ _ _ Later Here);vm_compute;reflexivity.
Qed.
Theorem YgS6 input ctxt initial k(h x o:S)root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b site args lower body ls rt v z:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let boot:=set_clock k initial in reached QG.entry_call boot opcode h ->YB QG.entry_call boot lower ->YA QG.entry_call boot lower ->mapped h ->Yj h=Yj o ->Yck o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b h ->Yzm o ev msg bs ->w2n YG<=w2n bs ->Yal bs tx ->lreach opcode h site x ->YN site(strlit "get_account")args ->QJ.entry_call x(strlit "get_account")args body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->exists key,YcG bs key/\ Yd7 x bs pl rows n bo arr tx log builder msg fence first/\ Ya x(strlit "originator")key/\args=[Var Local(strlit "originator")].
Proof.
intros D boot Visit U P M Eq B Loc Floor Order At Here En Call Time.
assert(Tx:lower<=clock x).
{ pose proof(evaluate_clock _ _ _ _ Call)as T;change(clock z<=clock x-1)in T;lia. }
destruct(YgRy input ctxt initial k h x o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b site args _ lower D Visit U P M Eq B Loc Floor Order At Here(or_introl eq_refl)Tx)as(y&key&My&I&Addr&Orig&Key&Path&Next).
assert(Ready:Yd7 x bs pl rows n bo arr tx log builder msg fence first/\ Ya x(strlit "originator")key/\args=[Var Local(strlit "originator")]).
{ unfold Y5z in Next,Path.
apply Ygc in Next;destruct Next as[[-> ->]|(p&l0&ret&val&u&E&Run&Sh&Shape&Later)].
- exact(conj I(conj Orig(eq_sym(proj2 Here)))).
- set(w:=set_var(strlit "oa")val(set_locals(locals y)u))in*.
assert(Rw:reached opcode h YgS0 w).
{ exact(reached_child _ _ _ _ _ _ Path(Ytz _ _ _ _(l_cont _ _ _ _ _ _ _ _ _ _ _ E Run Sh Shape))). }
assert(Tu:lower<=clock u)by(exact(N.le_trans _ _ _ Tx(Y6r _ _ _ _(Yaa _ _ _ _ Later)))).
pose proof(proj1(YgRz input ctxt initial k y u key lower bs pl rows n bo arr tx log builder msg fence first _ p l0 ret val D(reached_trans _ _ _ _ _ _ Visit Path) (conj eq_refl eq_refl)U P My I Orig Key Floor Order E Run Tu))as Iu.
destruct(YaL _ _ _(proj1 B))as((Fr&_) &_).
assert(Ev:YF w ev).
{ unfold YF;rewrite(proj2(Yai _ _(proj1 active_writer_table)_ _ _ _(proj1 M)Yv8 Rw)).
exact(proj1(proj1(proj1(proj2(proj2 B))))). }
exact(YgS5 w x ev bs pl rows n bo arr tx log builder msg fence first key site args(path_mapped _ _ _ _ M Rw)Fr Ev(Yi1 u w _ _ _ _ _ _ _ _ _ _ _ _ Iu eq_refl eq_refl eq_refl) (YfeH y u(strlit "oa")(strlit "originator")val _ ltac:(discriminate)Orig)Later Here). }
exists key;exact(conj Key Ready).
Qed.
Theorem YgS7 input ctxt initial k(h x o:S)root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b site args lower body ls rt v z:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let boot:=set_clock k initial in reached QG.entry_call boot opcode h ->YB QG.entry_call boot lower ->YA QG.entry_call boot lower ->mapped h ->Yj h=Yj o ->Yck o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b h ->Yzm o ev msg bs ->w2n YG<=w2n bs ->Yal bs tx ->lreach opcode h site x ->YN site(strlit "get_account")args ->QJ.entry_call x(strlit "get_account")args body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->Yd7 z bs pl rows n bo arr tx log builder msg fence first/\YgH z/\YfW x z tx msg.
Proof.
intros D boot Visit U P M Eq B Loc Floor Order At Here En Call Time.
assert(Where:reached QG.entry_call boot site x)by(exact(reached_trans _ _ _ _ _ _ Visit(Yaa _ _ _ _ At))).
destruct(YgS6 input ctxt initial k h x o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b site args lower body ls rt v z D Visit U P M Eq B Loc Floor Order At Here En Call Time)as(key&Key&Ix&Ax& ->).
exact(YgRz input ctxt initial k x z key lower bs pl rows n bo arr tx log builder msg fence first site body ls rt v D Where Here U P(path_mapped _ _ _ _ M(Yaa _ _ _ _ At))Ix Ax Key Floor Order En Call Time).
Qed.
Theorem YgS8 input ctxt initial k main start s t root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let boot:=set_clock k initial in reached QG.entry_call boot main start ->YB QG.entry_call boot lower ->YA QG.entry_call boot lower ->mapped start ->reached main start Yz s ->eval s Yaq=Some(ValWord(n2w 255)) ->Yck s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b s ->Yzm s ev msg bs ->Yal bs tx ->w2n YG<=w2n bs ->lower<=clock(snd(evaluate(main,start))) -> (forall h site f args x body ls rt v z,reached main start opcode h ->Yj h=Yj s ->List.In f(List.map strlit["move_ether";"emit_transfer_log";"htab_set"]) ->lreach opcode h site x ->YN site f args ->YgH x ->YfW s x tx msg ->QJ.entry_call x f args body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->YgH z/\YfW s z tx msg) ->evaluate(Yz,s)=(None,t) ->YfW s t tx msg.
Proof.
intros D boot Sys U P M Site Fetch B Loc Order Floor Time Writers Run.
refine(YgQU input ctxt initial k main start s t root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower D Sys U P M Site Fetch B Floor Time _ Run).
intros h site f args x body ls rt v z Hit Eq[<-|Other]At Here Hx Rx En Call Bound.
2:{ exact(Writers h site f args x body ls rt v z Hit Eq Other At Here Hx Rx En Call Bound). }
destruct(YgS7 input ctxt initial k h x s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b site args lower body ls rt v z D(reached_trans _ _ _ _ _ _ Sys Hit)U P(path_mapped _ _ _ _ M Hit)Eq(Ygq s s h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b Eq B)Loc Floor Order At Here En Call Bound)as(_&Range&Records).
exact(conj Range(Yho s x z tx msg Rx Records)).
Qed.
End QbYy.
Module QbYz.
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
Import Qbc QQv QAV QbYy QNq Qanm QbUt QT Qsw Qck QCF Qao Qb9 QaG Quh QdP QzL QQ Qac QSi Qaq QJ Qab Qaj QjN QN Qdf SiteTracker Qae.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation opcode:=(Yh guestFn_op_selfdestruct).
Definition move_mark(p:prog 64):=match p with|Seq(Call _ f _)_=>bool_decide(f=strlit "move_ether") |_=>false end.
Definition YgS9:=List.map strlit["warm_address";"is_account_alive";"get_account"].
Definition YgSA f:=YgS2 f||bool_decide(f=strlit "to_address_masked") ||YdB YgS9 f.
Definition YgSB:=Eval vm_compute in match first_mark_before_call move_mark(strlit "move_ether")opcode with Some p=>p|None=>Skip end.
Local Example YgSC:contextual_prefix_check(fun _=>false)move_mark YgSA opcode=true.
Proof. vm_compute;reflexivity. Qed.
Lemma YgSD(x z:S)bs pl rows n bo arr tx log builder msg fence first:YlS x z ->Ybu x bs pl rows n bo arr tx log builder msg fence first ->Ybu z bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros(G&D&B&W)(R&I&Floor&Links).
pose proof R as(hp&_&_&_&H&A&Cap&_).
refine(Ysm x z bs pl rows n bo arr tx log builder msg fence first hp hp R I Floor Links _).
constructor;try assumption;try now rewrite G.
- unfold Yn;now rewrite G.
- split;[apply N.le_refl|exact Cap].
- intros p E;apply W;exact(N.le_trans _ _ _ E Cap).
Qed.
Lemma YgSE(h x:S)ev bs pl rows n bo arr tx log builder msg fence first site args:mapped h ->YF h ev ->YH ev ->Ybu h bs pl rows n bo arr tx log builder msg fence first -> (forall q u f argv p ls rt z v,lreach opcode h q u ->YN q f argv ->List.In f YgS9 ->QJ.entry_call u f argv p ls rt ->evaluate(p,set_locals ls(dec_clock u))=(Some(panSem.Return v),z) ->Ybu u bs pl rows n bo arr tx log builder msg fence first ->Ybu z bs pl rows n bo arr tx log builder msg fence first) ->lreach opcode h site x ->YN site(strlit "move_ether")args ->Ybu x bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros M Ev Fr I Writers At Here.
set(P:=fun u:S=>Ybu u bs pl rows n bo arr tx log builder msg fence first).
assert(Move:forall s t:S,Yj t=Yj s ->P s ->P t).
{ intros s t E;exact(Yef s t _ _ _ _ _ _ _ _ _ _ _ _(f_equal(@Yx _)E)(f_equal(@memaddrs 64 _)E)(f_equal(@be 64 _)E)). }
assert(Calls:YlE opcode h P YgSA).
{ intros q u f argv p ls rt Hit H Name En z v Run Pre.
pose proof(path_mapped _ _ _ _ M(Yaa _ _ _ _ Hit))as Mu.
pose proof(eq_trans(proj2(YpD _ _(proj1 active_writer_table)_ _ _ _(proj1 M)Yv8 Hit))Ev)as Eu.
apply(Move z(Yj z)eq_refl).
pose proof(Move(Yj u)u eq_refl Pre)as Pu.
apply orb_true_iff in Name as[Other|W].
2:{ exact(Writers q u f argv p ls rt z v Hit H(Ym0 _ _ W)En Run Pu). }
refine(YgSD u z _ _ _ _ _ _ _ _ _ _ _ _ _ Pu).
apply orb_true_iff in Other as[Std|Mask].
2:{ apply bool_decide_spec in Mask;subst f.
exact(YVa u ev(strlit "to_address_masked")argv 0 p ls rt _ z eq_refl Mu Fr Eu En Run Logic.I). }
apply orb_true_iff in Std as[Read|Gas].
- destruct En as(vs&_&Lk&_);rewrite(proj1 Mu)in Lk.
pose proof(Yb3 8 f Read vs p ls rt Lk(set_locals ls(dec_clock u))z _(proj1 Mu)Run)as Eq.
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
refine(conj(f_equal snd Eq)(conj D(conj B _)));intros;now rewrite(f_equal fst Eq:memory z=memory u).
- exact(Y0K u z ev f argv p ls rt _ Mu Fr Eu Gas En Run Logic.I). }
destruct(YtP move_mark(strlit "move_ether")opcode YgSB h x site args eq_refl At Here)as(mid&Prefix&Rest).
pose proof(Ydre _ h P(fun _=>false)move_mark YgSA _ _ _ _(proj1 M)ltac:(intros p Bad;discriminate)Calls Prefix YgSC(lr0 _ _) (Move h(Yj h)eq_refl I))as Ready.
unfold YgSB in Rest.
apply YeE in Rest;destruct Rest as[[->_]|[Branch|(z&_&Later)]].
- contradiction.
- destruct(QSi.call_leaf _ _ _ _ _ _ Branch Logic.I)as(-> & ->).
exact(Move(Yj mid)mid eq_refl Ready).
- exfalso;refine(YkU _ _ _ _ _ _ _ Later Here);vm_compute;reflexivity.
Qed.
End QbYz.
Module QbZ0.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qbc QgS QbYy QT QDD Qaa Qao Qb9 QbA QaG QgY QVd QQ QmZ Q3F QJ QN Qe7 Qak.
Open Scope N_scope.
Import Parameters.
Import lemmas.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Lemma YgSF {F}(x z:state 64 F)ev f args p ls rt v a:mapped x ->YH ev ->YF x ev -> (YgS2 f||bool_decide(f=strlit "to_address_masked"))=true ->QJ.entry_call x f args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) -> (w2n a+8<=w2n ev \/a=(ev+n2w 88)%w \/a=(ev+n2w 136)%w) ->memory z a=memory x a.
Proof.
intros M Fr Ev Name En Run Place.
pose proof(proj1 M)as C.
pose proof Fr as(Pf&Rf&_);change scratchEnd with 2965299200 in Rf.
assert(Off:forall i,i<=280 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply Yo;change(dimword 64)with 18446744073709551616;lia).
assert(Far:forall i,i<=280 ->i<>88 ->i<>136 ->a<>(ev+n2w i)%w).
{ intros i Bound Diff D136 Eq;destruct Place as[Low|[->| ->]].
- rewrite Eq,Off in Low by lia;lia.
- apply(f_equal w2n)in Eq;rewrite !Off in Eq by lia;lia.
- apply(f_equal w2n)in Eq;rewrite !Off in Eq by lia;lia. }
apply orb_true_iff in Name as[Std|Mask].
2:{ apply bool_decide_spec in Mask;subst f.
pose proof En as(vs&A&L&_).
assert(Fn:FLOOKUP Yi(strlit "to_address_masked")=Some([(strlit "v",Comb[One;One;One;One])],(Yh guestFn_to_address_masked,One)))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _ C Fn L)as Eb;subst p.
assert(Roof:w2n ev+260<=dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
destruct(Yxl(set_locals ls(dec_clock x))z ev _ C Ev Roof Run)as(_&Mem).
apply Mem;left;destruct Place as[Low|[->| ->]];try rewrite Off by lia;lia. }
apply orb_true_iff in Std as[Read|Gas].
{ destruct En as(vs&_&Lk&_);rewrite C in Lk.
pose proof(Yb3 8 f Read vs p ls rt Lk(set_locals ls(dec_clock x))z _ C Run)as Eq.
now rewrite(f_equal fst Eq:memory z=memory x). }
assert(Slots:forall i,List.In i[64;72;192] ->a<>(ev+n2w i)%w).
{ intros i I;apply Far;cbn in I;intuition lia. }
assert(Regular:YdB Yd3Y f=true ->memory z a=memory x a).
{ intro CheckName;set(en:=set_locals ls(dec_clock x))in*.
destruct mark_slot_programs as(Calls&Globals).
pose proof En as(vs&A&L&_);rewrite C in L.
pose proof(Yxj _ _ Calls f vs p ls rt CheckName L)as Check.
assert(Away:forall i,List.In i Y8i ->a<>(ev+n2w i)%w).
{ intros i I;apply Far;cbn[Y8i List.In]in I;intuition lia. }
pose proof(YCX p en ev _ _ a C Ev(Yz5 _ _ Globals) (Yxj _ _ Calls)Check Away)as Safe.
exact(YhE p en a C Safe(p,en)(reached_root _ _) (QbA.checked_callee _ _ _ _ _ _ C En)_ z Run). }
apply Ym0 in Gas;cbn[List.map List.In]in Gas.
destruct Gas as[<-|[<-|[<-|[<-|[<-|[]]]]]].
- pose proof(QgY.lookup_body _ _ _ _ _ _ _ _ _ C En QDD.YeVe)as ->.
destruct(YDN x ev 16 M Fr Ev ltac:(lia)eq_refl)as(sp&Sp).
destruct(YFQ(set_locals ls(dec_clock x))z ev sp v Ev Sp Run)as(_&_&Words).
apply Words;apply Far;lia.
- exact(Regular eq_refl).
- exact(Regular eq_refl).
- pose proof(QgY.lookup_body _ _ _ _ _ _ _ _ _ C En YfXp)as ->.
destruct credit_writes_checked as(A&G&W).
exact(YHG(set_locals ls(dec_clock x))z ev _ _ _ C Ev A G W credit_cw Run a Slots).
- pose proof(QgY.lookup_body _ _ _ _ _ _ _ _ _ C En QVd.charge_lookup)as ->.
destruct state_charge_writes_checked as(A&G&W).
exact(YHG(set_locals ls(dec_clock x))z ev _ _ _ C Ev A G W charge_cw Run a Slots).
Qed.
End QbZ0.
Module QbZ1.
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
Import Qbc QQv QAV QbYy QbYz QNq Qanm QbUt QT Qsw Qck QCF Qao Qb9 QaG QdP QzL QQ Qac QSi Qaq QJ Qab QjN QN SiteTracker.
Import QbZ0 QaM.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation opcode:=(Yh guestFn_op_selfdestruct).
Definition emit_mark(p:prog 64):=match p with|Seq(If _(Call _ f _)_)_=>bool_decide(f=strlit "emit_transfer_log") |_=>false end.
Definition YgSG:=strlit "move_ether"::YgS9.
Definition emit_calls f:=YgS2 f||bool_decide(f=strlit "to_address_masked") ||YdB YgSG f.
Definition YgSH:=Eval vm_compute in match first_mark_before_call emit_mark(strlit "emit_transfer_log")opcode with Some p=>p|None=>Skip end.
Local Example emit_checked:contextual_prefix_check(fun _=>false)emit_mark emit_calls opcode=true.
Proof. vm_compute;reflexivity. Qed.
Theorem YgSI(h x:S)ev(P:S->Prop):mapped h ->YF h ev ->YH ev ->P h -> (forall s t:S,Yj t=Yj s ->P s ->P t) -> (forall s t:S,YlS s t ->(forall a,w2n a+8<=w2n ev \/a=(ev+n2w 88)%w \/a=(ev+n2w 136)%w ->memory t a=memory s a) ->P s ->P t) -> (forall q u f argv p ls rt z v,lreach opcode h q u ->YN q f argv ->List.In f YgSG ->QJ.entry_call u f argv p ls rt ->evaluate(p,set_locals ls(dec_clock u))=(Some(panSem.Return v),z) ->P u ->P z) ->caller_path emit_mark YgSH x opcode h ->P x.
Proof.
intros M Ev Fr I Move Operand Writers Prefix.
assert(Calls:YlE opcode h P emit_calls).
{ intros q u f argv p ls rt Hit H Name En z v Run Pre.
pose proof(path_mapped _ _ _ _ M(Yaa _ _ _ _ Hit))as Mu.
pose proof(eq_trans(proj2(YpD _ _(proj1 active_writer_table)_ _ _ _(proj1 M)Yv8 Hit))Ev)as Eu.
apply(Move z(Yj z)eq_refl).
pose proof(Move(Yj u)u eq_refl Pre)as Pu.
apply orb_true_iff in Name as[Other|W].
2:{ exact(Writers q u f argv p ls rt z v Hit H(Ym0 _ _ W)En Run Pu). }
refine(Operand u z _(fun a=>YgSF u z ev f argv p ls rt v a Mu Fr Eu Other En Run)Pu).
apply orb_true_iff in Other as[Std|Mask].
2:{ apply bool_decide_spec in Mask;subst f.
exact(YVa u ev(strlit "to_address_masked")argv 0 p ls rt _ z eq_refl Mu Fr Eu En Run Logic.I). }
apply orb_true_iff in Std as[Read|Gas].
- destruct En as(vs&_&Lk&_);rewrite(proj1 Mu)in Lk.
pose proof(Yb3 8 f Read vs p ls rt Lk(set_locals ls(dec_clock u))z _(proj1 Mu)Run)as Eq.
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
refine(conj(f_equal snd Eq)(conj D(conj B _)));intros;now rewrite(f_equal fst Eq:memory z=memory u).
- exact(Y0K u z ev f argv p ls rt _ Mu Fr Eu Gas En Run Logic.I). }
pose proof(Ydre _ h P(fun _=>false)emit_mark emit_calls _ _ _ _(proj1 M)ltac:(intros p Bad;discriminate)Calls Prefix emit_checked(lr0 _ _) (Move h(Yj h)eq_refl I))as Ready.
exact(Move(Yj x)x eq_refl Ready).
Qed.
Lemma YDS(h x:S)site args:lreach opcode h site x ->YN site(strlit "emit_transfer_log")args ->caller_path emit_mark YgSH x opcode h.
Proof.
intros At Here.
destruct(YtP emit_mark(strlit "emit_transfer_log")opcode YgSH h x site args eq_refl At Here)as(mid&Prefix&Rest).
unfold YgSH in Rest.
apply YeE in Rest;destruct Rest as[[->_]|[Branch|(z&_&Later)]];[contradiction| |].
2:{ exfalso;refine(YkU _ _ _ _ _ _ _ Later Here);vm_compute;reflexivity. }
apply YE3 in Branch;destruct Branch as[[->_]|(flag&_&Step)];[contradiction|].
destruct(negb _)in Step.
- destruct(QSi.call_leaf _ _ _ _ _ _ Step Logic.I)as(-> & ->).
exact Prefix.
- exfalso;refine(YkU _ _ _ _ _ _ _ Step Here);vm_compute;reflexivity.
Qed.
End QbZ1.
Module QbZ2.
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
Import Qbc QQv QbZ1 Qanm QT Qsw QCF QdP QaM QQ Qac QSi Qaq QJ Qab Qaj QjN QN SiteTracker.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation opcode:=(Yh guestFn_op_selfdestruct).
Definition YgSJ(p:prog 64):=match p with|Seq(If _(Call _ f _)_)_=>bool_decide(f=strlit "htab_set") |_=>false end.
Definition YgSK f:=arithmetic_reader 8 f||bool_decide(f=strlit "emit_transfer_log").
Definition YgSL:=Eval vm_compute in match first_mark_before_call YgSJ(strlit "htab_set")YgSH with Some p=>p|None=>Skip end.
Local Example deletion_checked:contextual_prefix_check(fun _=>false)YgSJ YgSK YgSH=true.
Proof. vm_compute;reflexivity. Qed.
Theorem YgSM(h x:S)site args(P:S->Prop):mapped h -> (forall s t:S,Yx t=Yx s ->memaddrs t=memaddrs s ->be t=be s ->P s ->P t) -> (forall mid,caller_path emit_mark YgSH mid opcode h ->P mid) -> (forall q u argv p ls rt z v,lreach opcode h q u ->YN q(strlit "emit_transfer_log")argv ->QJ.entry_call u(strlit "emit_transfer_log")argv p ls rt ->evaluate(p,set_locals ls(dec_clock u))=(Some(panSem.Return v),z) ->P u ->P z) ->lreach opcode h site x ->YN site(strlit "htab_set")args ->P x.
Proof.
intros M Move Prefix Emit At Here.
assert(Calls:YlE opcode h P YgSK).
{ intros q u f argv p ls rt Hit H Name En z v Run Pre.
apply(Move z(Yj z)eq_refl eq_refl eq_refl).
pose proof(Move(Yj u)u eq_refl eq_refl eq_refl Pre)as Pu.
apply orb_true_iff in Name as[Read|Log].
2:{ apply bool_decide_spec in Log;subst f;exact(Emit q u argv p ls rt z v Hit H En Run Pu). }
pose proof(path_mapped _ _ _ _ M(Yaa _ _ _ _ Hit))as Mu.
destruct En as(vs&_&Lk&_);rewrite(proj1 Mu)in Lk.
pose proof(Yb3 8 f Read vs p ls rt Lk(set_locals ls(dec_clock u))z _(proj1 Mu)Run)as Eq.
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
exact(Move u z Eq D B Pu). }
destruct(YtP emit_mark(strlit "htab_set")opcode YgSH h x site args eq_refl At Here)as(mid&Cut&Tail).
destruct(YtP YgSJ(strlit "htab_set")YgSH YgSL mid x site args eq_refl Tail Here)as(last&Path&Rest).
pose proof(Ydre _ h P(fun _=>false)YgSJ YgSK _ _ _ _(proj1 M)ltac:(intros p Bad;discriminate)Calls Path deletion_checked(YAH _ _ _ _ _ Cut) (Move mid(Yj mid)eq_refl eq_refl eq_refl(Prefix mid Cut)))as Ready.
unfold YgSL in Rest.
apply YeE in Rest;destruct Rest as[[->_]|[Branch|(z&_&Later)]];[contradiction| |].
2:{ exfalso;refine(YkU _ _ _ _ _ _ _ Later Here);vm_compute;reflexivity. }
apply YE3 in Branch;destruct Branch as[[->_]|(flag&_&Step)];[contradiction|].
destruct(negb _)in Step.
- destruct(QSi.call_leaf _ _ _ _ _ _ Step Logic.I)as(-> & ->).
exact(Move(Yj last)last eq_refl eq_refl eq_refl Ready).
- exfalso;refine(YkU _ _ _ _ _ _ _ Step Here);vm_compute;reflexivity.
Qed.
End QbZ2.
Module QbZ3.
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
Import QbY5 QbXF QZ Q4D QDE QD7 Qv8 QeC Qma QCE Qae Qad.
Open Scope N_scope.
  Lemma YgSN {F}(s:state 64 F)ev rec tail bs tx msg fence first hp tab ok on oo oc size stride a:Ycx s bs tx msg fence first((ev,rec)::tail) ->Yn s hp ->Yl s ev 136=Word tab ->Ysh tab ok on oo ev stride oc ->Ynq s tab ok on oo oc size stride ->w2n a+8<=scratchStart -> (record_word s tx msg a \/w2n hp<=w2n a) ->YNz s tab stride a.
Proof.
intros(owns&Rt&Res)Ptr Pub(Lo&ON&NK&KT&_)R Low Case keys nodes ord cap K N O C Small.
pose proof R as(keys' &nodes' &ord' &pos&next&root&tag&cap' & (O' &Head&Lay&Rs) &KN&Mapped&Shape&Nc&Ev&C2&Cb&Sb&Bsz&Width&An&Hi&Floor&Place).
pose proof Lay as(_&_&_&_&_&_&_&_&Ks&Ns&_&Os).
assert(V80:Yl s tab 80=panSem.Word(n2w cap'))by exact(proj2(Head 80 _(or_intror(or_intror(or_introl eq_refl))))).
rewrite V80 in C;injection C as Eq.
rewrite !N.mod_small in Eq by(change(dimword 64)with 18446744073709551616 in*;lia);subst cap.
rewrite(proj2 Ks)in K;injection K as<-.
rewrite(proj2 Ns)in N;injection N as<-.
rewrite(proj2 Os)in O;injection O as<-.
change(w2n Yy)with scratchStart in*.
destruct Place as[(Ek&En&Eo&Ec&Hn&_)|(Sk&KE&NO&top&Pt&End&Limit)].
- subst ok on oo oc;unfold YtG;repeat split;left;lia.
- change(w2n top<=scratchStart)in Limit.
pose proof(Ydf s hp top Ptr Pt)as Id;subst top.
assert(Seg:YeO s ev keys'(w2n ord'+(cap'+1)*8-w2n keys')).
{ exists tab,keys',nodes',ord',cap'.
refine(conj Pub(conj(proj2 Ks)(conj(proj2 Ns)(conj(proj2 Os)(conj V80(conj Cb(conj _(conj eq_refl _))))))));lia. }
destruct(Res ev rec(or_introl eq_refl)_ _ Seg)as(Own&Above).
assert(Outside:w2n a+8<=w2n keys' \/w2n ord'+(cap'+1)*8<=w2n a).
{ destruct Case as[Old|Fresh];[|right;lia].
destruct(YgPP s bs tx msg fence first owns keys' _ Rt Own Above a Old);[left|right];lia. }
unfold YtG;repeat split;lia.
Qed.
End QbZ3.
Module QbZ4.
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
Import QLN QbY9 QbZ3 QbXF QIr Qcj QZ QT QU QbAR Qad QDE QD7 Qv8 Qaa QQ QeC QN QCE Qjq Qae.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Theorem YgSO {F}(s x t:state 64 F)ev rec tail bs tx msg fence first hp tab ok on oo oc size stride key value ret:Ycx s bs tx msg fence first((ev,rec)::tail) ->Yn s hp ->w2n msg+176<=w2n hp ->w2n tx+72<=w2n hp ->Yl s ev 136=Word tab ->Ysh tab ok on oo ev stride oc ->Ynq s tab ok on oo oc size stride ->covered_step s x tx msg ->memaddrs x=memaddrs s -> (forall a,YSq s tab a ->memory x a=memory s a) ->mapped x ->YgH x ->Ya x(strlit "t")tab ->Ya x(strlit "key")key ->FLOOKUP(locals x)(strlit "value")=Some(Val value) ->evaluate(Yh guestFn_htab_set,x)=(Some(panSem.Return ret),t) ->YgH t/\YfW x t tx msg/\ (forall a,w2n ev<=w2n a ->memory t a=memory x a).
Proof.
intros Res H Msg Tx Pub Order R Step Dom Keep M(h&P&Lo&Max&A)T K V Run.
destruct(Step hp H)as(z&Z&Le&Cover).
pose proof(Ydf x h z P Z)as Id;subst z.
assert(Rx:Ynq x tab ok on oo oc size stride).
{ apply(YVb s x tab ok on oo oc size stride R Dom);[|exact Keep].
intros low(q&Q&Bound&_);pose proof(Ydf s hp q H Q)as Eq;subst q.
exists h;exact(conj P(conj(N.le_trans _ _ _ Bound Le)Max)). }
destruct(YHF(w2n h)x t _ M(ex_intro _ h(conj P(conj(N.le_refl _)Max)))Run Logic.I)as(top&Pt&More&Cap).
destruct(Y0J x t _ M(ex_intro _ h(conj P A))Run Logic.I)as(q&Q&Al);rewrite Pt in Q;injection Q as<-.
split;[exists top;exact(conj Pt(conj(N.le_trans _ _ _ Lo More)(conj Cap Al)))|].
split.
2:{ intros a High.
apply(Yf5s x t tab ok on oo key a oc size stride value ret Rx M T K V Run).
- change(w2n Yy)with scratchStart;destruct Order as(Floor&O&N&Kt&Tab);lia.
- destruct Order as(Floor&O&N&Kt&Tab);unfold YFc,YtG;lia. }
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&Byte&_).
apply(YgMx x t tx msg h top P Pt More D Byte).
intros a W.
assert(Bound:w2n a+8<=w2n h)by(apply(YgMw x tx msg h P);[lia|lia|exact W]).
apply(Yf7U x t tab ok on oo key a oc size stride value ret Rx M T K V Run).
- exists h;exact(conj P(conj Bound Max)).
- assert(Hd:forall off,off<88 ->Yl x tab off=Yl s tab off).
{ intros off Small;unfold Yl;apply Keep;left.
pose proof Order as(_&_&_&_&Room);pose proof(w2n_lt ev).
rewrite Yo by lia;lia. }
intros keys nodes ord cap A1 A2 A3 A4 Small.
rewrite Hd in A1,A2,A3,A4 by lia.
refine(YgSN s ev rec tail bs tx msg fence first hp tab ok on oo oc size stride a Res H Pub Order R(N.le_trans _ _ _ Bound Max)_ keys nodes ord cap A1 A2 A3 A4 Small).
destruct(Cover a W)as[Old|Fresh];[now left|right;lia].
Qed.
End QbZ4.
Module QbZ5.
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
Import QLN QbY9 QbZ4 QAV Qey Qcj QZ QT QG3 Qck Qao QfB QaG QzL QQ QjA Qac Qbm Qaq QJ QeC QN SiteTracker Qc2 QiF Qae Qak.
Open Scope N_scope.
Local Abbreviation opcode:=(Yh guestFn_op_selfdestruct).
Local Opaque evaluate Yi guestAst.
Example deletion_arguments:allcalls(strlit "htab_set")opcode= [[YgZ 136;Var Local(strlit "originator");panLang.Const(n2w 1)]].
Proof. vm_compute;reflexivity. Qed.
Theorem YgSP {F}(s h x t:state 64 F)ev rec tail bs tx msg fence first hp site args body ls rt ret:mapped h ->YF h ev ->YH ev ->Ycx s bs tx msg fence first((ev,rec)::tail) ->Yn s hp ->w2n msg+176<=w2n hp ->w2n tx+72<=w2n hp ->YcF s ev rec ->covered_step s x tx msg ->memaddrs x=memaddrs s -> (forall tab,Yl s ev 136=Word tab ->forall a,Yy1 s tab ev a ->memory x a=memory s a) ->YgH x ->lreach opcode h site x ->YN site(strlit "htab_set")args ->QJ.entry_call x(strlit "htab_set")args body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return ret),t) ->YgH t/\YfW x t tx msg/\ (forall a,w2n ev<=w2n a ->memory t a=memory x a).
Proof.
intros M Ev Fr Res H Msg Tx(tab&ok&on&oo&oc&size&stride&Pub&R&Order&_)Step Dom Keep Heap At Here(vs&Args&Look&Tick)Run.
pose proof(path_mapped _ _ _ _ M(Yaa _ _ _ _ At))as Mu.
pose proof(eq_trans(proj2(YpD _ _(proj1 active_writer_table)_ _ _ _(proj1 M)Yv8 At))Ev)as Eu.
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Mu)setter_decl Look)as Eq;subst body.
rewrite(proj1 Mu)in Look;destruct(Y2K _ _ _ Look)as(d&key&val& -> &T&K&V).
pose proof(Yf2 _ _ _ _ _ _ At Here)as In;rewrite deletion_arguments in In.
destruct In as[<-|[]].
destruct(Qey.mmap_nth _ _ _ 0%nat _ Args eq_refl)as(w& [= <-] &Arg).
assert(Slot:Yl x ev 136=Word tab).
{ unfold Yl;rewrite(Keep tab Pub _(or_intror(or_introl eq_refl)));exact Pub. }
change(eval x(YgZ 136)=Some(ValWord d))in Arg.
rewrite(Ye4 x ev 136 tab Eu(Ycn x ev 136 Mu Fr ltac:(lia)eq_refl)Slot)in Arg.
injection Arg as<-.
set(y:=set_locals ls(dec_clock x)).
pose proof(YHg s x y tx msg Step(YOi x y tx msg eq_refl eq_refl eq_refl))as Sy.
destruct(YgSO s y t ev rec tail bs tx msg fence first hp tab ok on oo oc size stride key(Word val)ret Res H Msg Tx Pub Order R Sy Dom(fun a D=>Keep tab Pub a(or_intror(or_intror D)))Mu Heap T K V Run)as(Post&KeepR&High).
exact(conj Post(conj(Yho x y t tx msg(YgV x y tx msg eq_refl)KeepR)High)).
Qed.
End QbZ5.
Module Q0e.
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
Import Qbc QT QU Qan Qah Qm2 QQ QbM Qac Qai QJ QY QN Qdf QG.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Theorem YgSQ input ctxt initial k en t ret lower bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let start:=set_clock k initial in reached QG.entry_call start(Yh guestFn_is_account_alive)en ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->evaluate(Yh guestFn_is_account_alive,en)=(Some(panSem.Return ret),t) ->lower<=clock t ->w2n YG<=w2n bs ->forall key,YcG bs key ->Ya en(strlit "addr")key ->Ybu en bs pl rows n bo arr tx log builder msg fence first ->Ybu t bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros D start Visit U P Run Time Sponge key Sep Addr RM.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst initial D)|exact(YQ guestAst _ initial D)]).
pose proof(path_mapped _ _ _ _ M Visit)as Me.
pose proof Run as Whole.
rewrite evaluate_eqn in Run;cbn[Yh body guestFn_is_account_alive evaluate_body]in Run.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A in Run;[|discriminate Run].
destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:L in Run;[|discriminate Run].
destruct(clock en=?0)eqn:Tick in Run;[discriminate Run|apply N.eqb_neq in Tick].
rewrite fix_clock_evaluate in Run.
assert(Enter:QJ.entry_call en(strlit "get_account_optional")[Var Local(strlit "addr")]b ls rt)by(exists vs;auto).
cbn[extra.OPT_MMAP eval]in A;rewrite Addr in A;injection A as<-.
assert(Fn:FLOOKUP Yi(strlit "get_account_optional")=Some([(strlit "addr",One)],(Yh guestFn_get_account_optional,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Me),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Enter with QJ.entry_call _ _ _ _ ?bindings _=>set(x:=set_locals bindings(dec_clock en))in Run end.
assert(At:reached(Yh guestFn_is_account_alive)en(Yh guestFn_get_account_optional)x)by(eapply reached_child;[apply reached_root|cbn[Yh body guestFn_is_account_alive];econstructor;exact Enter]).
lazymatch type of Run with context[evaluate(?b,x)]=>change b with(Yh guestFn_get_account_optional)in Run end.
destruct(evaluate(Yh guestFn_get_account_optional,x))as[[r|]y]eqn:B in Run;[destruct r|];try discriminate Run.
destruct(_&&_)%bool in Run;[|discriminate Run].
pose proof(Ya8 _ _ _ _ _ _ _ _ At Whole B)as Tl.
pose proof(Yef en x bs pl rows n bo arr tx log builder msg fence first eq_refl eq_refl eq_refl RM)as Tables.
pose proof(YftY input ctxt initial k x y _ lower bs pl rows n bo arr tx log builder msg fence first key D(QY.reached_trans _ _ _ _ _ _ Visit At)U P ltac:(lia)Tables Sponge eq_refl Sep B)as Mid.
lazymatch type of Run with context[evaluate(?q,?st)]=>set(u:=st)in Run;set(tail:=q)in Run end.
destruct(evaluate(tail,u))as[result last]eqn:Rest in Run;injection Run as -> <-.
pose proof(YI _ _ _ _ B Me)as My.
assert(Check:arithmetic_read_only(arithmetic_reader 12)tail=true)by(vm_compute;reflexivity).
pose proof(YdD _(Yb3 12)_ Check u last _(proj1 My)Rest)as Data.
destruct(evaluate_invariants _ _ _ _ Rest)as(Dom&_&Byte&_).
apply(Yef y);assumption.
Qed.
End Q0e.
Module QbZ6.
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
Import QaC QbYP QZ QT QU Qaa Qao QaG QeG QQ Qeh Qab Qaj Qcy QsM Qb8c Qbi QaK QN Qat Qdf Qau QaT Qae QdJ QbC Qa0 Qfk.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
  Lemma YgSR {F}(s t en fin:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp old fresh warm item key value ret:Yg0 s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ->Yam t bs pl rows n bo arr tx log builder msg fence first ->List.In item warm ->mapped s ->Yj en=Yj s ->Yj t=Yj fin ->Ya en(strlit "t")(Yq item) ->Ya en(strlit "key")key ->Ya en(strlit "value")value ->evaluate(Yh guestFn_htab_set,en)=(Some(panSem.Return ret),fin) ->Yb2 t bs tx ->Ybu s bs pl rows n bo arr tx log builder msg fence first ->Ybu t bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros(H&Al&Lim&BT&TF&FM&Top&Fit&BG&TG&Block&Tx&Warm&Group&ND&Bounds)Post Where M Entry Exit T K V Body Reads(_&_&Floor&Links).
assert(In:List.In item((old++fresh)++warm)).
{ apply in_or_app;auto. }
assert(Me:mapped en)by(change(mapped(Yj en));rewrite Entry;exact M).
assert(Ptr:Yn en hp)by(change(Yn(Yj en)hp);rewrite Entry;exact H).
assert(Re:Ybi en hp item).
{ pose proof(Ylx s en hp hp _ _ Group(N.le_refl _) (f_equal(@memaddrs 64 F)Entry) (f_equal(@be 64 F)Entry) (fun r b n a _ _ _=>f_equal(fun st:state 64 F=>memory st a)Entry))as Eg.
exact(proj1(proj1 Eg item In)). }
pose proof(Yla en fin hp item key value ret Re Ptr Lim Me T K V Body)as Keep.
set(O:=YS bs pl rows n bo arr tx log builder fence first).
assert(Owned:forall b len a,O b len ->YC b len a ->memory t a=memory s a).
{ intros b len a Ob Cell;destruct(Bounds b len Ob)as(Low&Size&End).
change(memory(Yj t)a=memory(Yj s)a);rewrite Exit,<-Entry.
exact(Keep b len a Low Size End(proj1(YfK _ _)(proj2(proj1 Group item In))b len Ob)Cell). }
destruct(evaluate_invariants _ _ _ _ Body)as(D&_&B&_).
assert(Dom:memaddrs t=memaddrs s)by(change(memaddrs(Yj t)=memaddrs(Yj s));rewrite Exit,<-Entry;exact D).
assert(Byte:be t=be s)by(change(be(Yj t)=be(Yj s));rewrite Exit,<-Entry;exact B).
assert(Slots:forall spec,List.In spec tx_rows ->Yl t tx(record_offset spec)=Yl s tx(record_offset spec)).
{ intros spec Kind;assert(Small:record_offset spec<=64)by(destruct Kind as[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]]];cbn;lia).
unfold Yl;apply(Owned tx 72);[left;right;split;reflexivity|].
unfold YC;rewrite Yo by(pose proof(w2n_lt hp);lia);lia. }
refine(conj Post(conj Reads(conj(Yih s t tx Floor Slots)_))).
intros spec Member;destruct(Links spec Member)as(h&r&Ph&Slot&Tr).
assert(PeerKeep:forall b len a,YV r b len ->YC b len a ->memory t a=memory s a).
{ intros b len a Seg Cell.
destruct(Ybq _ _ _ _ spec Tx Member)as(pre&q&rest&Eq&Binding).
assert(Iq:List.In q fresh)by(rewrite Eq;apply in_elt).
assert(I:List.In q((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;auto).
pose proof(proj2(proj1 Binding))as Read;rewrite Slot in Read;injection Read as Same.
pose proof(Ya9 s h hp r q(proj1 Tr) (proj1(proj1 Group q I))Same)as Id;subst r.
assert(Ne:Yq item<>Yq q).
{ intro E;apply(Yf0a(old++fresh)warm q item ND(in_or_app _ _ _(or_intror Iq))Where);symmetry;exact E. }
pose proof(proj2 Group item q In I Ne)as Peer.
destruct(proj1(proj1 Group q I))as(Base&_&Str&Rep).
destruct(YcI s hp _ _ _ _ Rep Base Str b len Seg)as(Low&Size&End).
change(memory(Yj t)a=memory(Yj s)a);rewrite Exit,<-Entry.
exact(Keep b len a Low Size End(proj1(YfK _ _)Peer b len Seg)Cell).
}
destruct Post as(top&old' &fresh' &warm' &Stop&_&_&_&_&_&_&_&_&_&_&Tx' &_&Group' &_).
pose proof(YeU s t h r Tr Dom Byte PeerKeep)as New.
destruct(Ybq _ _ _ _ spec Tx' Member)as(pre&q&rest&Eq&Binding).
assert(I:List.In q((old'++fresh')++warm'))by(apply in_or_app;left;apply in_or_app;right;rewrite Eq;apply in_elt).
pose proof(proj2(proj1 Binding))as Read.
rewrite(Slots spec Member),Slot in Read;injection Read as Same.
pose proof(proj1(proj1 Group' q I))as Ready.
pose proof(Ya9 t h top r q(proj1 New)Ready Same)as Id;subst q.
exists top,r;split;[exact Stop|rewrite Slots by assumption;exact(conj Slot(conj Ready(proj2 New)))].
Qed.
Lemma YgSS {F}(s t:state 64 F)ev r addr ret bs pl rows n bo arr tx log builder msg fence first:YH ev ->mapped s ->YF s ev ->Yl s ev 168=Word(Yq r) ->Yl s msg 152=Word(Yq r) ->Ya s(strlit "addr")addr ->evaluate(Yh guestFn_warm_address,s)=(Some(panSem.Return ret),t) ->Yam t bs pl rows n bo arr tx log builder msg fence first ->Yb2 t bs tx ->Ybu s bs pl rows n bo arr tx log builder msg fence first ->Ybu t bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros Fr M Act S168 S152 Addr E Post Reads Tables.
destruct(YgQK s t ev r addr ret Fr M Act S168 Addr E)as[Frame|(entry&fin&rv&Start&End&T&K&V&SetCall)].
- exact(Yef s t bs pl rows n bo arr tx log builder msg fence first(f_equal(@Yx _)Frame)(f_equal(@memaddrs _ _)Frame)(f_equal(@be _ _)Frame)Tables).
- destruct(proj1 Tables)as(hp&old&fresh&warm&Lay).
pose proof Lay as(_&_&_&_&_&_&_&_&_&_&_&_&Warm&_).
destruct(Ybq _ _ _ _(Build_record_table 152 20 24 4)Warm(or_introl eq_refl))as(pre&item&rest&Eq& ((_&Slot) &_)).
change(Yl s msg 152=Word(Yq item))in Slot.
rewrite S152 in Slot;injection Slot as Same.
rewrite Same in T.
refine(YgSR s t entry fin bs pl rows n bo arr tx log builder msg fence first hp old fresh warm item _ _ rv Lay Post _ M Start End T K V SetCall Reads Tables).
rewrite Eq;apply in_elt.
Qed.
End QbZ6.
Module QbZ7.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qjc QbYR QbZ6 QZ QT QU Qan Qcl QQ Qbz QJ QkQ QN Qdf Qau.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Lemma YgST {F} (x o:state 64 F)root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b body ls rt v z:mapped x ->Yck o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b x ->w2n YG<=w2n bs ->Ya x(strlit "beneficiary")(ev+n2w 240)%w ->QJ.entry_call x(strlit "warm_address")[Var Local(strlit "beneficiary")]body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->Ybu x bs pl rows n bo arr tx log builder msg fence first ->Ybu z bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros Mx Bx Floor Addr En Run Tables.
destruct(YgQR x o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b body ls rt v z Mx Bx Floor Addr En Run)as(_&_& (Post&_&Reads) &_).
destruct En as(vs&Read&L&_).
cbn[extra.OPT_MMAP eval]in Read;unfold Ya in Addr;rewrite Addr in Read;injection Read as<-.
assert(Fn:FLOOKUP Yi(strlit "warm_address")=Some([(strlit "addr",One)],(Yh guestFn_warm_address,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mx),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- _|discriminate L].
lazymatch type of Run with evaluate(_,?st)=_=>set(y:=st)in*end.
destruct Bx as(N&Ix&LF&LH).
destruct(YaL _ _ _ N)as((Fr&_&_) &_).
pose proof LF as((Act&_) &RM& (fl&Rows) &Links).
pose proof RM as(hp&old&fresh&warm&Lay).
pose proof Lay as(Hp&Al&Lim&_).
pose proof(YyQ x bs tx hp msg fence first _ ev fl a b RM Hp Rows(proj1 Links)(proj2 Links))as Rows'.
pose proof Rows' as(TA&_&Bytes&_&Row&_&_).
assert(S168:Yl x ev 168=Word(Yq a))by(rewrite TA;apply Ybt).
assert(S152:Yl x msg 152=Word(Yq a))by(rewrite TA,(proj1 Links);apply Ybt).
refine(YgSS y z ev a(ev+n2w 240)%w v bs pl rows n bo arr tx log builder msg fence first Fr Mx Act S168 S152 eq_refl Run Post Reads _).
exact(Yef x y bs pl rows n bo arr tx log builder msg fence first eq_refl eq_refl eq_refl Tables).
Qed.
End QbZ7.
Module QbZ8.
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
Import QjI Qh1 QT QU Qan Quh Qm2 QQ QbM Qai Qaq QJ Qaj QY QN Qdf QG.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Local Abbreviation S:= (state 64 HostMemory).
Lemma YgSU input ctxt initial k(x z:S)key lower bs pl rows n bo arr tx log builder msg fence first site body ls rt v:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let boot:=set_clock k initial in reached QG.entry_call boot site x ->YN site(strlit "get_account")[Var Local(strlit "originator")] ->YB QG.entry_call boot lower ->YA QG.entry_call boot lower ->mapped x ->Ybu x bs pl rows n bo arr tx log builder msg fence first ->Ya x(strlit "originator")key ->YcG bs key ->w2n YG<=w2n bs ->QJ.entry_call x(strlit "get_account")[Var Local(strlit "originator")]body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->Ybu z bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros D boot Visit Here U P M I Orig Key Floor En Call Time.
pose proof(YeX _ _ _ _ _ _ _ _ _ Visit Here En)as Into.
destruct En as(vs&Read&L&_).
cbn[extra.OPT_MMAP eval]in Read;unfold Ya in Orig;rewrite Orig in Read;injection Read as<-.
assert(Fn:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- _|discriminate L].
lazymatch type of Call with evaluate(_,?st)=_=>set(c:=st)in*end.
set(R:=fun u:S=>Ybu u bs pl rows n bo arr tx log builder msg fence first).
refine(YNW input ctxt initial k(Yh guestFn_get_account)c c z v R D Into(reached_root _ _)(Yef x c bs pl rows n bo arr tx log builder msg fence first eq_refl eq_refl eq_refl I)_ _ _ _ Call).
- intros u w Frame;exact(Yef u w bs pl rows n bo arr tx log builder msg fence first(f_equal(@Yx HostMemory)Frame)(f_equal(@memaddrs 64 HostMemory)Frame)(f_equal(@be 64 HostMemory)Frame)).
- intros u((hp&_&_&_&Ptr&Align&Hi&BsFit&TxFit&Fence&Msg&First&_) &_).
exists hp;split;[exact Ptr|split;[exact Align|lia]].
- intros u w hp next(Tables&Indexes&Ord&Links).
exact(Ysm u w bs pl rows n bo arr tx log builder msg fence first hp next Tables Indexes Ord Links).
- intros en last rv At Fr Ad A Opt.
pose proof(Ya8 _ _ _ _ _ _ _ _ At Call Opt)as Tl.
exact(YftY input ctxt initial k en last rv lower bs pl rows n bo arr tx log builder msg fence first key D(QY.reached_trans _ _ _ _ _ _ Into At)U P ltac:(lia)A Floor(Ad key eq_refl)Key Opt).
Qed.
End QbZ8.
Module QbZ9.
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
Import Qjc Q0e QbYx QbYR QbZ7 QbZ8 QbYz QbWk Qh1 Qey QT QU Qan Qaa Qm2 QQ QbM Qa9 Qbz Qac Qai Qaq QJ Qab QY QN Qdf SiteTracker QG Qad.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation opcode:=(Yh guestFn_op_selfdestruct).
Theorem YgSV input ctxt initial k main start(h x o:S)root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b site args lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let boot:=set_clock k initial in reached QG.entry_call boot main start ->reached main start opcode h ->YB QG.entry_call boot lower ->YA QG.entry_call boot lower ->mapped h ->Yj h=Yj o ->Yck o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b h ->Yzm o ev msg bs ->w2n YG<=w2n bs ->Yal bs tx ->lower<=clock(snd(evaluate(main,start))) ->Ybu h bs pl rows n bo arr tx log builder msg fence first ->lreach opcode h site x ->YN site(strlit "move_ether")args ->Ybu x bs pl rows n bo arr tx log builder msg fence first/\ exists key,Ya x(strlit "originator")key/\YcG bs key/\ Ya x(strlit "beneficiary")(ev+n2w 240)%w/\YcG bs(ev+n2w 240)%w/\ args=[Var Local(strlit "originator");Var Local(strlit "beneficiary");Var Local(strlit "bal")].
Proof.
intros D boot Sys Hit U P M Eq B Loc Floor Order Time Init At Here.
pose proof(reached_trans _ _ _ _ _ _ Sys Hit)as Visit.
destruct(YaL _ _ _(proj1 B))as((Fr&_) &_).
assert(Sep:YcG bs(ev+n2w 240)%w).
{ destruct Fr as(Pf&Rf&_).
change scratchEnd with 2965299200 in Rf.
assert(Off:w2n(ev+n2w 240)%w=w2n ev+240)by(apply Yo;change(dimword 64)with 18446744073709551616;lia).
assert(Hi:w2n Yy<=w2n(ev+n2w 240)%w)by(rewrite Off;change(w2n Yy)with scratchStart;lia).
assert(Fit:w2n(ev+n2w 240)%w+20<=dimword 64)by(rewrite Off;change(dimword 64)with 18446744073709551616;lia).
exact(or_intror(conj Hi Fit)). }
assert(Early:forall q u,lreach opcode h q u ->lower<=clock u).
{ intros q u Trail.
pose proof(reached_trans _ _ _ _ _ _ Hit(Yaa _ _ _ _ Trail))as T.
destruct(evaluate(main,start))as[r last]eqn:R;cbn in Time.
destruct(evaluate(q,u))as[v z]eqn:E.
exact(N.le_trans _ _ _ Time(N.le_trans _ _ _(Ya8 _ _ _ _ _ _ _ _ T R E)(evaluate_clock _ _ _ _ E))). }
split.
2:{ destruct(YgRy input ctxt initial k h x o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b site args _ lower D Visit U P M Eq B Loc Floor Order At Here(or_intror(or_introl eq_refl)) (Early _ _ At))as(y&key&_&_&Addr&Orig&Key&_&Next).
exists key;refine(conj _(conj Key(conj _(conj Sep _)))).
- unfold Ya;rewrite(Yjq(strlit "originator")Y5z y site x ltac:(vm_compute;reflexivity)Next);exact Orig.
- unfold Ya;rewrite(Yjq(strlit "beneficiary")Y5z y site x ltac:(vm_compute;reflexivity)Next);exact Addr.
- pose proof(Yf2 _ _ _ _ _ _ At Here)as Arg.
destruct Arg as[<-|[]];reflexivity. }
refine(YgSE h x ev bs pl rows n bo arr tx log builder msg fence first site args M(proj1(proj1(proj1(proj2(proj2 B)))))Fr Init _ At Here).
clear At Here x site args.
intros site x f args body ls rt z v At Here Name En Call Tables.
pose proof(Yaa _ _ _ _ At)as Atx.
pose proof(path_mapped _ _ _ _ M Atx)as Mx.
pose proof(YeX _ _ _ _ _ _ _ _ _ Atx Here En)as Into.
assert(Bound:lower<=clock z).
{ destruct(evaluate(main,start))as[r last]eqn:R.
exact(N.le_trans _ _ _ Time(Ya8 _ _ _ _ _ _ _ _(reached_trans _ _ _ _ _ _ Hit Into)R Call)). }
destruct Name as[<-|[<-|[<-|[]]]].
- destruct(destruct_warm_site h x o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b site args M B At Here)as(Bx&Addr& ->).
exact(YgST x o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b body ls rt v z Mx Bx Floor Addr En Call Tables).
- destruct(YVj h x o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b site args M B Floor At Here)as(_&Addr& ->).
destruct En as(vs&Read&L&_).
cbn[extra.OPT_MMAP eval]in Read;unfold Ya in Addr;rewrite Addr in Read;injection Read as<-.
assert(Fn:FLOOKUP Yi(strlit "is_account_alive")=Some([(strlit "addr",One)],(Yh guestFn_is_account_alive,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mx),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- _|discriminate L].
lazymatch type of Call with evaluate(_,?st)=_=>set(y:=st)in*end.
exact(YgSQ input ctxt initial k y z v lower bs pl rows n bo arr tx log builder msg fence first D(reached_trans _ _ _ _ _ _ Visit Into)U P Call Bound Floor _ Sep eq_refl(Yef x y bs pl rows n bo arr tx log builder msg fence first eq_refl eq_refl eq_refl Tables)).
- destruct(YgRy input ctxt initial k h x o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b site args _ lower D Visit U P M Eq B Loc Floor Order At Here(or_introl eq_refl) (Early _ _ At))as(y&key&_&_&Addr&Orig&Key&_&Next).
assert(Ax:Ya x(strlit "originator")key).
{ unfold Ya;rewrite(Yjq(strlit "originator")Y5z y site x ltac:(vm_compute;reflexivity)Next);exact Orig. }
assert(Args:args=[Var Local(strlit "originator")]).
{ pose proof(Yf2 _ _ _ _ _ _ At Here)as Arg;destruct Arg as[<-|[<-|[]]];reflexivity. }
subst args.
exact(YgSU input ctxt initial k x z key lower bs pl rows n bo arr tx log builder msg fence first site body ls rt v D(reached_trans _ _ _ _ _ _ Visit Atx)Here U P Mx Tables Ax Key Floor En Call Bound).
Qed.
End QbZ9.
Module QGb.
Import Ast.
Import QT Qbg QsE.
Example move_initialized:Yfu Yea ProofBatch0087.QsE.Y3O ProofBatch0087.QsE.Yfhz(Yh guestFn_move_ether)=false.
Proof. vm_compute;reflexivity. Qed.
End QGb.
Module QbZA.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QT QHR QEd QU QaE QQ Qa9 Qac QJ Qeh QbMU QaK Qat Qdf Qay Qby QdJ Qkh Qa0 QE7 QbMW.
Open Scope N_scope.
Local Abbreviation move_body:= (Yh guestFn_move_ether).
Local Abbreviation copy_body:= (Yh guestFn_acct_copy).
Local Abbreviation commit:= (Yh guestFn_modify_state_commit).
Import Parameters.
Theorem YgSW {F}(en t:state 64 F)bs pl rows n bo arr tx log builder msg fence first ret address:let R:=fun st=>Yam st bs pl rows n bo arr tx log builder msg fence first in mapped en ->R en ->Yb2 en bs tx ->Yb7 en tx -> (forall spec,List.In spec tx_rows ->Ygy en tx spec) ->Yal bs tx ->FLOOKUP(globals en)sk_key=Some(ValWord(YD bs)) ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w YbO)) ->Ya en(strlit "addr")address ->Yos tx address ->evaluate(Yh guestFn_modify_state_commit,en)=(Some(panSem.Return ret),t) ->R t/\Yb2 t bs tx/\Yb7 t tx/\ (forall spec,List.In spec tx_rows ->Ygy t tx spec) /\ (forall a,scratchStart<=w2n a ->memory t a=memory en a) /\ (forall a,YC msg 176 a ->memory t a=memory en a).
Proof.
intros R Map Layout Indexes Floor Links Order Buffer Before After Log Cap Addr Bounds Run.
refine(Yft7 en t bs pl rows n bo arr tx log builder msg fence first ret Map Layout Indexes Floor Links Order Buffer Before After Log Cap _ Run).
intros from z hp row k At Key _ _ _ _ _ Width Lower.
pose proof(YyM en from address(proj1 Map)Addr At)as Exact.
change(FLOOKUP(locals from)(strlit "key")=Some(ValWord address))in Exact.
assert(Eq:k=address)by(unfold Ya in Key;rewrite Exact in Key;now injection Key).
subst k;left;rewrite Width.
destruct Bounds as[Low|High].
- left;left;lia.
- right;exact High.
Qed.
Theorem YgSX {F}(en z t:state 64 F)bs pl rows n bo arr tx log builder msg fence first sender recipient ret:let R:=fun s=>Ybu s bs pl rows n bo arr tx log builder msg fence first in mapped en ->R z ->Ya en(strlit "sender")sender ->Ya en(strlit "recipient")recipient ->Yos tx sender ->Yos tx recipient ->Yal bs tx ->FLOOKUP(globals en)sk_key=Some(ValWord(YD bs)) ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w YbO)) ->reached move_body en commit z ->evaluate(commit,z)=(Some(panSem.Return ret),t) ->R t/\ forall a,YC msg 176 a ->memory t a=memory z a.
Proof.
intros R Map Live Sender Recipient SenderRange RecipientRange Order Buffer Before After Log Cap Entered Run.
pose proof(path_mapped _ _ _ _ Map Entered)as Ms.
destruct Live as(Layout&Indexes&Floor&Links).
pose proof(YnC en z move_body commit(or_intror(or_intror eq_refl))(proj1 Map)Entered)as Bind.
assert(B:FLOOKUP(globals z)sk_key=Some(ValWord(YD bs)))by(rewrite Bind;[exact Buffer|cbn[sk_key transfer_table_bindings List.map List.In];tauto]).
assert(J:FLOOKUP(globals z)(strlit "journal")=Some(ValWord log))by(rewrite Bind;[exact Log|cbn[transfer_table_bindings List.map List.In];tauto]).
assert(C:FLOOKUP(globals z)(strlit "journal_cap")=Some(ValWord(n2w YbO)))by(rewrite Bind;[exact Cap|cbn[transfer_table_bindings List.map List.In];tauto]).
assert(Key:exists address,Ya z(strlit "addr")address/\Yos tx address).
{ destruct(YLr en z sender recipient(proj1 Map)Sender Recipient Entered)as[From|To].
- exists sender;auto.
- exists recipient;auto. }
destruct Key as(address&Addr&Range).
destruct(YgSW z t bs pl rows n bo arr tx log builder msg fence first ret address Ms Layout Indexes Floor Links Order B Before After J C Addr Range Run)as(New&NewIndexes&NewFloor&NewLinks&_&Message).
exact(conj(conj New(conj NewIndexes(conj NewFloor NewLinks)))Message).
Qed.
End QbZA.
Module QbZB.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QaC Qbl QZ QT QEd QU Qan Qah Qm2 QaL QQ Qac Qai QbG QJ Qcy QaK Qat Qdf Qau QG QaT Qae QbC QcN.
Open Scope N_scope.
Local Abbreviation optional:= (Yh guestFn_get_account_optional).
Local Lemma block_read_table_after_record {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp row:Yam s bs pl rows n bo arr tx log builder msg fence first ->Yn s hp ->Yao s bs 72(Yq row) ->YaR s hp row ->w2n bs+80<=w2n(Yq row).
Proof.
intros(h&old&fresh&warm&Ptr&_&_&_&_&_&_&_&_&_&Block&_&_&Group&_&Bounds)Heap Slot Linked.
unfold Yn in Ptr,Heap;rewrite Heap in Ptr;injection Ptr as<-.
assert(Member:List.In YaJ(block_rows++[YaJ]))by(apply in_or_app;right;left;reflexivity).
destruct(Ybq s bs _ old YaJ Block Member)as(pre&chosen&post&Old& ((_&Cell) &_)).
assert(InRow:List.In chosen((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;left;rewrite Old;apply in_elt).
destruct(proj1 Group chosen InRow)as(Ready&Apart).
assert(Same:chosen=row).
{ apply(Ya9 s hp hp chosen row Ready(proj1 Linked));change(Yl s bs 72=Word(Yq chosen))in Cell;pose proof(proj2 Slot)as Field;congruence. }
subst chosen.
assert(Gap:YS bs pl rows n bo arr tx log builder fence first(n2w 88) (w2n bs+80-88)).
{ left;left;unfold YbC;right;right;right;right;right;auto. }
assert(Head:YV row(Yq row)88)by(left;split;reflexivity).
pose proof(Apart _ _ _ _ Gap Head)as BoundsHead.
pose proof(proj1(Bounds bs 80 ltac:(left;left;left;split;reflexivity)))as Low.
pose proof(proj1 Ready)as Source.
unfold YU in BoundsHead;change(w2n(n2w 88:word 64))with 88 in BoundsHead;unfold sourceBase in Source;lia.
Qed.
Theorem YgSY input ctxt initial k s t ret lower bs pl rows n bo arr tx log builder msg fence first addr:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let start:=set_clock k initial in reached QG.entry_call start optional s ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->lower<=clock t ->Ybu s bs pl rows n bo arr tx log builder msg fence first ->w2n YG<=w2n bs ->Ya s(strlit "addr")addr ->YcG bs addr ->evaluate(optional,s)=(Some(panSem.Return ret),t) ->Ybu t bs pl rows n bo arr tx log builder msg fence first/\ forall a,YC msg 176 a ->memory t a=memory s a.
Proof.
intros D start At Releases Saved Low Live Sponge Key KeyRange Run.
assert(Map:mapped start)by(split;[exact(evaluate_decls_functions _ _ _ D)|exact(YQ _ _ _ D)]).
pose proof(path_mapped _ _ _ _ Map At)as Ms.
pose proof(proj1 Live)as(hp&old&fresh&warm&Ptr&Align&Hi&BsTx&_).
assert(TxRange:Yos tx addr).
{ destruct KeyRange as[Older|High];[left;lia|right;exact High]. }
refine(YftZ input ctxt initial k s t ret lower bs pl rows n bo arr tx log builder msg fence first addr D At Releases Saved Low Live Sponge Key _ _ Run).
- intros u cap row Ready _ Slot _ Width;left;rewrite Width.
destruct TxRange as[Older|High];[left;left|right;exact High].
pose proof(proj1(proj2(proj2 Ready)) (Build_record_table 8 20 24 32) (Yq row)(or_introl eq_refl)(proj2 Slot));lia.
- intros u cap row _ Ready Heap Slot Linked Width.
left;rewrite Width.
destruct KeyRange as[Older|High];[left;left|right;exact High].
pose proof(block_read_table_after_record u bs pl rows n bo arr tx log builder msg fence first cap row(proj1 Ready)Heap Slot Linked);lia.
Qed.
End QbZB.
Module QbZC.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import QTg QbZA QbZB QT QEd QU QcF Qv8 Qan Qah Quh Qm2 QaE QQ QbM Qa9 QfO QbMg Qac Qai QdK Qaf QJ QY QN Qat Qdf QG Qay Qby Qbs Qak Q2Q.
Open Scope N_scope.
Local Abbreviation move:= (Yh guestFn_move_ether).
Local Abbreviation get:= (strlit "get_account").
Local Abbreviation account:= (Yh guestFn_get_account).
Local Example get_declaration:FLOOKUP Yi get=Some([(strlit "addr",One)],(account,One)) /\YeY get=true.
Proof. vm_compute;split;reflexivity. Qed.
Local Opaque evaluate Yi guestAst.
Import Parameters.
Theorem YgSZ input ctxt initial k en fin value lower a bs pl rows n bo arr tx log builder msg fence first sender recipient:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let start:=set_clock k initial in let R:=fun s=>Ybu s bs pl rows n bo arr tx log builder msg fence first in reached QG.entry_call start move en ->R en ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->evaluate(move,en)=(Some(panSem.Return value),fin) ->lower<=clock fin ->w2n YG<=w2n bs ->Ya en(strlit "sender")sender ->Ya en(strlit "recipient")recipient ->YcG bs sender ->YcG bs recipient ->Yal bs tx ->FLOOKUP(globals en)sk_key=Some(ValWord(YD bs)) ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w YbO)) ->YC msg 176 a ->R fin/\memory fin a=memory en a.
Proof.
intros D start R Root Live Releases Saved Whole Low Sponge Sender Recipient SenderRange RecipientRange Order Buffer Before After Log Cap Cell.
assert(Map:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst initial D)|exact(Qah.YQ guestAst(set_structs ctxt(sourceInitialState input))initial D)]).
pose proof(path_mapped _ _ _ _ Map Root)as M.
set(P:=fun x=>R x/\ memory x a=memory en a).
assert(Range:forall addr,YcG bs addr ->Yos tx addr).
{ pose proof(proj1 Live)as(h&old&fresh&warm&Ptr&Al&Max&BsTx&_).
intros addr[Older|Upper];[left;lia|right;exact Upper]. }
apply(Yftt en fin P value M(conj Live eq_refl));[| | | | |exact Whole].
- intros x y Same Domain Byte(Tables&Word);split.
+exact(Yef x y bs pl rows n bo arr tx log builder msg fence first Same Domain Byte Tables).
+now rewrite(f_equal fst Same:memory y=memory x).
- intros x((Tables&_) &_);destruct Tables as(hp&old&fresh&warm&Ptr&Al&Max&_);exists hp;auto.
- intros x y hp top Mx My((Tables&Idx&Floor&Links) &Word)Frame Upper _ _;split.
+exact(Ysm x y bs pl rows n bo arr tx log builder msg fence first hp top Tables Idx Floor Links Frame).
+destruct Tables as(h&_&_&_&Ptr&_&_&_&_&_&End&Limit&_).
pose proof(Ydf x hp h(table_heap_before _ _ _ _ Frame)Ptr)as Eq;subst h.
rewrite(table_older_words _ _ _ _ Frame a);[exact Word|unfold YC in Cell;lia].
- intros site args Here x body ls rt r y At(Tables&Word)Enter Run Flow.
pose proof(YJ _ _(proj1 M)_ _ At)as C.
destruct(YcN x y get args body ls rt r C(proj2 get_declaration)Enter Run Flow)as[v ->].
pose proof Enter as(vs&_&Lookup&_);pose proof(Yak x _ _ _ _ _ _ _ _ C(proj1 get_declaration)Lookup)as ->.
set(z:=set_locals ls(dec_clock x))in*.
assert(Out:R y/\forall p,YC msg 176 p ->memory y p=memory z p).
{ refine(Yf3w input ctxt initial k move en z y v bs pl rows n bo arr tx log builder msg fence first D Root(YbD _ _ _ _ _ _ _ _ _ At Here Enter) (Yef x z bs pl rows n bo arr tx log builder msg fence first eq_refl eq_refl eq_refl Tables)Sponge _ Run).
intros u t val Visit Ready Read.
pose proof(N.le_trans _ _ _ Low(Ya8 _ _ _ _ _ _ _ _ Visit Whole Read))as Time.
destruct(Yfto en u sender recipient(proj1 M)Visit Sender Recipient)as[From|To].
- exact(YgSY input ctxt initial k u t val lower bs pl rows n bo arr tx log builder msg fence first sender D(reached_trans _ _ _ _ _ _ Root Visit)Releases Saved Time Ready Sponge From SenderRange Read).
- exact(YgSY input ctxt initial k u t val lower bs pl rows n bo arr tx log builder msg fence first recipient D(reached_trans _ _ _ _ _ _ Root Visit)Releases Saved Time Ready Sponge To RecipientRange Read). }
exact(conj(proj1 Out)(eq_trans(proj2 Out a Cell)Word)).
- intros u last rv Seen(Ready&Word)Run.
destruct(YgSX en u last bs pl rows n bo arr tx log builder msg fence first sender recipient rv M Ready Sender Recipient(Range _ SenderRange)(Range _ RecipientRange)Order Buffer Before After Log Cap Seen Run)as(New&Upper).
exact(conj New(eq_trans(Upper a Cell)Word)).
Qed.
End QbZC.
Module QbZD.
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
Import QjI QeF QaD QbNM QbY8 QbYA QcX Qas QT QU Qan Qah Q1u Qg2 QSQ QQ QbM QtS Qn9 QQf Qb9j Qac Qai Qj9 QJ Qab QY Qbi QaK QQ8 QN QG QaT Qae.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Section Account.
Context {F:Type}.
Variables bs pl rows n bo arr tx log:word 64.
Variable builder:Qas.builder_region.
Variables msg fence first:word 64.
Local Abbreviation RM:=(fun x:state 64 F=>Yam x bs pl rows n bo arr tx log builder msg fence first).
Definition YgSa(s t:state 64 F):=RM t/\YgPX s t tx msg.
Lemma YgSb(s t:state 64 F):RM s ->Yj t=Yj s ->YgSa s t.
Proof. intros R E;exact(conj(proj1(Yfvr bs pl rows n bo arr tx log builder msg fence first s t R E))(YgPZ s t tx msg E)). Qed.
Lemma YgSc(s u t:state 64 F):YgSa s u ->YgSa u t ->YgSa s t.
Proof. intros(_&A)(B&C);exact(conj B(YgPY s u t tx msg A C)). Qed.
Lemma YgSd(s t:state 64 F)hp:RM s ->RM t ->Yn s hp ->memaddrs t=memaddrs s ->be t=be s -> (forall a,w2n bs<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a) ->YgSa s t.
Proof. intros A B H D E Keep;exact(conj B(YgPb s t bs pl rows n bo arr tx log builder msg fence first hp A B H D E Keep)). Qed.
Lemma YgSe phase(s t:state 64 F)key:RM s ->account_key_phase phase s tx key ->mapped s ->Ya s(strlit "addr")key ->evaluate(Yec 8 "addr",s)=(None,t) ->YgSa s t/\(phase=true ->account_key_phase false t tx key).
Proof.
intros R Phase M A Run.
destruct(Yfvu bs pl rows n bo arr tx log builder msg fence first phase s t key R Phase M A Run)as((T&_) &K).
split;[split;[exact T|]|exact K].
exact(YgPe s t bs pl rows n bo arr tx log builder msg fence first(Build_record_table 8 20 24 32) "addr" key R T(or_introl eq_refl) (or_introl eq_refl)M A Run).
Qed.
Local Abbreviation Q:=YgSa.
Local Abbreviation Move:=YgSb.
Local Abbreviation Join:=YgSc.
Variables(root:prog 64)(start:state 64 F).
Hypothesis Map:mapped start.
Hypothesis Witness:forall en t v,reached root start after_block_read en ->RM en ->evaluate(after_block_read,en)=(Some(panSem.Return v),t) ->Q en t.
Lemma YgSf(s t:state 64 F)key ret:reached root start block_lookup_tail s ->RM s ->Yfn s bs key ->Ya s(strlit "addr")key ->evaluate(block_lookup_tail,s)=(Some(panSem.Return ret),t) ->Q s t.
Proof.
intros Visit Tables Phase Addr Run.
pose proof(path_mapped _ _ _ _ Map Visit)as Ms.
destruct(Yqm _ _ s t key ret Visit(proj1 Ms)Addr Run)as[Frame|(mark&marked&before&done_&value&AtMark&Entry&Key&Write&Next&_&AtWitness&Read&Exit)].
- exact(Move s t Tables Frame).
- assert(Mm:mapped mark)by(change(mapped(Yj mark));rewrite Entry;exact Ms).
pose proof(Move s mark Tables Entry)as Start.
pose proof(proj1 Start)as Tm.
assert(Tz:RM marked).
{ destruct(YiX s mark bs key Entry Phase)as[(Linked&Lo&Hi)|Heap].
- exact(proj1(Yda1 mark marked bs pl rows n bo arr tx log builder msg fence first key value Tm Linked Lo Hi Mm Key Write)).
- exact(Ydaa mark marked bs pl rows n bo arr tx log builder msg fence first key value Tm Heap Mm Key Write). }
pose proof(conj Tz(YgPf mark marked bs pl rows n bo arr tx log builder msg fence first value Tm Tz Mm Write))as W.
pose proof(Move marked before Tz Next)as B.
pose proof(Witness before done_ ret AtWitness(proj1 B)Read)as End.
exact(Join s mark t Start(Join mark marked t W(Join marked before t B(Join before done_ t End(Move done_ t(proj1 End)Exit))))).
Qed.
Lemma YgSg(s t:state 64 F)key ret:reached root start(Yh guestFn_get_account_optional)s ->RM s ->account_key_phase true s tx key ->Yfn s bs key ->Ya s(strlit "addr")key ->evaluate(Yh guestFn_get_account_optional,s)=(Some(panSem.Return ret),t) ->Q s t.
Proof.
intros Visit Tables Phase Block Addr Run.
pose proof(path_mapped _ _ _ _ Map Visit)as Ms.
rewrite(proj1 installed_account_marks)in Run.
set(tail:=YnI(Yh guestFn_get_account_optional)).
destruct(YaE(Yec 8 "addr")tail s t ret eq_refl Run)as(u&Mark&Tail).
destruct(YgSe true s u key Tables Phase Ms Addr Mark)as(A&PhaseU).
apply(Join s u t A).
pose proof(proj1 A)as Ru.
pose proof(Y1Y s u bs pl rows n bo arr tx log builder msg fence first key Tables Block Ms Addr Mark)as BlockU.
assert(AtTail:reached root start tail u).
{ rewrite(proj1 installed_account_marks)in Visit;exact(reached_child _ _ _ _ _ _ Visit(seq_right_run _ _ _ _ Mark)). }
pose proof(path_mapped _ _ _ _ Map AtTail)as Mu.
pose proof(YEP s u key Addr Mark)as Au.
destruct(Yzc _ _ u t key ret AtTail(proj1 Mu)Au Tail)as[Same|(mark&marked&last&value&AddrM&Entry&MarkM&AtBlock&Read&Exit)].
- exact(Move u t Ru Same).
- assert(Mm:mapped mark)by(change(mapped(Yj mark));rewrite Entry;exact Mu).
pose proof(Move u mark Ru Entry)as B.
pose proof(proj1 B)as Rm.
destruct(YgSe false mark marked key Rm(account_key_phase_frame false u mark tx key Entry(PhaseU eq_refl))Mm AddrM MarkM)as(C&_).
pose proof(Y1Y mark marked bs pl rows n bo arr tx log builder msg fence first key Rm(YiX u mark bs key Entry BlockU)Mm AddrM MarkM)as BlockZ.
pose proof(YgSf marked last key value AtBlock(proj1 C)BlockZ(YEP mark marked key AddrM MarkM)Read)as D.
exact(Join u mark t B(Join mark marked t C(Join marked last t D(Move last t(proj1 D)Exit)))).
Qed.
End Account.
Theorem YgSh input ctxt initial k s t ret lower bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let start:=set_clock k initial in reached QG.entry_call start(Yh guestFn_get_account)s ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->evaluate(Yh guestFn_get_account,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->w2n YG<=w2n bs ->forall key,account_key_phase true s tx key ->Yfn s bs key ->Ya s(strlit "addr")key ->Yam s bs pl rows n bo arr tx log builder msg fence first ->YgSa bs pl rows n bo arr tx log builder msg fence first s t.
Proof.
intros D start Visit U P Run Time Sponge key Kp Kb Ka RM.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst initial D)|exact(YQ guestAst _ initial D)]).
pose proof(path_mapped _ _ _ _ M Visit)as Ms.
refine(YNW input ctxt initial k(Yh guestFn_get_account)s s t ret(YgSa bs pl rows n bo arr tx log builder msg fence first s)D Visit(reached_root _ _)(YgSb bs pl rows n bo arr tx log builder msg fence first s s RM eq_refl)_ _ _ _ Run).
- intros u v E A;exact(YgSc bs pl rows n bo arr tx log builder msg fence first s u v A(YgSb bs pl rows n bo arr tx log builder msg fence first u v(proj1 A)E)).
- intros u((hp&_&_&_&H&Al&Hi&B&T&Fm&Mf&End&_) &_).
exists hp;split;[exact H|split;[exact Al|lia]].
- intros u v hp next A Fr.
pose proof(YJu u v bs pl rows n bo arr tx log builder msg fence first hp next(proj1 A)Fr)as Rv.
destruct Fr as[H _ _ _ _ _ Dom Byte Keep].
refine(YgSc bs pl rows n bo arr tx log builder msg fence first s u v A(YgSd bs pl rows n bo arr tx log builder msg fence first u v hp(proj1 A)Rv H Dom Byte _)).
intros addr _;exact(Keep addr).
- intros en last v At Fr Ad A Opt.
refine(YgSc bs pl rows n bo arr tx log builder msg fence first s en last A _).
refine(YgSg bs pl rows n bo arr tx log builder msg fence first(Yh guestFn_get_account)s Ms _ en last key v At(proj1 A) (account_key_phase_frame true s en tx key Fr Kp) (YiX s en bs key Fr Kb)(Ad key Ka)Opt).
intros x y rv AtW Rm Read.
pose proof(QY.reached_trans _ _ _ _ _ _ Visit AtW)as Where.
destruct(indexed_witness_nibble_order input ctxt initial k x D Where)as(bs' &nib&B&Nib&Before).
pose proof Rm as(hp&old&fresh&warm&H&Al&Hi&BsTx&TxF&Fence&Msg&First&Bs&_).
rewrite Bs in B;injection B as<-.
pose proof(Ya8 _ _ _ _ _ _ _ _ AtW Run Read)as Tl.
destruct(Yyh input ctxt initial k x y lower bs hp nib rv D Where U P ltac:(lia)H Al ltac:(lia)Sponge Nib Before Read)as(next&Hn&Aln&Span&BG&TG&Dom&Be&Keep).
exact(YgSd bs pl rows n bo arr tx log builder msg fence first x y hp Rm(YXr input ctxt initial k x y lower bs pl rows n bo arr tx log builder msg fence first nib rv D Where U P ltac:(lia)Rm Sponge Nib Before Read)H Dom Be Keep).
Qed.
End QbZD.
Module QbZE.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QjI QaC QbYC QbY9 QbZD Qbl QT QU Qav Qan Qch QbI Qm2 Qgo QaL Qbh Qfe Qai Qfj QbG Qaf QJ Qeh Qcy Qcv Qaj4 QaK QN Qdf Qau QG QaT Qae QbC Qa0 QcN.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate Yi guestAst.
Lemma transfer_low_key {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first key:Yam s bs pl rows n bo arr tx log builder msg fence first ->Yb2 s bs tx ->w2n key+27<=w2n bs+80 ->Yem s bs tx key.
Proof.
intros(hp&old&fresh&warm&H&Al&Lim&BT&Th&Fm&Msg&Top&BG&TG&Block&Tx&Warm&Group&ND&Bounds)((ha&a&Ha&Sa&Ra&Wa) &hb&b&Hb&Sb&Rb&Wb)Low.
unfold Yn in Ha,Hb;rewrite H in Ha,Hb;injection Ha as<-;injection Hb as<-.
assert(O:YS bs pl rows n bo arr tx log builder fence first(n2w 88)(w2n bs+80-88))by(left;left;unfold YbC;right;right;right;right;right;auto).
destruct(Bounds _ _ O)as(_&Len&_).
assert(Carry:forall base specs items spec q,(forall r,List.In r items ->List.In r((old++fresh)++warm)) ->List.Forall2(YaV s base)specs items ->List.In spec specs ->Yao s base(record_offset spec)(Yq q) ->YaR s hp q ->Yau q=20 ->Y93 hp q key).
{ intros base specs items spec q Side Re In Slot R Width;destruct(Ybq s base specs items spec Re In)as(pr&actual&po&Eq&Sa0&_).
assert(I:List.In actual((old++fresh)++warm))by(apply Side;rewrite Eq;apply in_elt).
destruct(proj1 Group actual I)as(Ready&Away).
assert(Same:q=actual)by(apply(Ya9 s hp hp q actual(proj1 R)Ready);pose proof(proj2 Slot);pose proof(proj2 Sa0);congruence).
subst actual;left;rewrite Width;destruct(Away _ _ _ _ O(or_introl(conj eq_refl eq_refl)))as[Sep|Sep];change(w2n(n2w 88:word 64))with 88 in Sep;pose proof(proj1 Ready)as Base;unfold sourceBase in Base;lia. }
right;split.
- exists hp,a;split;[exact H|split;[exact Sa|split;[exact Ra|split;[exact Wa|]]]].
apply(Carry tx tx_rows fresh(Build_record_table 8 20 24 32)a);[intros;apply in_or_app;left;apply in_or_app;auto|exact Tx|left;reflexivity|exact Sa|exact Ra|exact Wa].
- exists hp,b;split;[exact H|split;[exact Sb|split;[exact Rb|split;[exact Wb|]]]].
apply(Carry bs(block_rows++[YaJ])old YaJ b);[intros;apply in_or_app;left;apply in_or_app;auto|exact Block|apply in_or_app;right;left;reflexivity|exact Sb|exact Rb|exact Wb].
Qed.
Local Abbreviation account:=(Yh guestFn_get_account).
Local Example account_heap_checked:check_marks[]account=true/\Yg5 account=true/\ excludes_site YmH YmR account=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem YgSi input ctxt initial k s t ret lower bs pl rows n bo arr tx log builder msg fence first key:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let start:=set_clock k initial in reached QG.entry_call start account s ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->evaluate(account,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->w2n YG<=w2n bs ->Ya s(strlit "addr")key ->YcG bs key ->Ybu s bs pl rows n bo arr tx log builder msg fence first ->covered_step s t tx msg.
Proof.
intros D start At U P Run Time Floor Addr Range(R&Ix&_&Links).
assert(Mode:Yem s bs tx key).
{ destruct Range as[Low|Hi];[exact(transfer_low_key s bs pl rows n bo arr tx log builder msg fence first key R Ix Low)|now left]. }
destruct(Ygr s bs tx key Ix Mode)as(Tx&Bl).
destruct(YgSh input ctxt initial k s t ret lower bs pl rows n bo arr tx log builder msg fence first D At U P Run Time Floor key Tx Bl Addr R)as(_&Frame).
destruct R as(hp&_&_&_&H&_&Hi&_).
destruct account_heap_checked as(Marks&Pure&No).
pose proof(YJ _ start(evaluate_decls_functions _ guestAst initial D)_ _ At)as C.
destruct(Yh2 account s t(w2n hp)ret C Marks Pure No(ex_intro _ hp(conj H(conj(N.le_refl _)Hi)))Run)as(top&Pt&Le&_).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
exact(Y7A s t tx msg hp top H Pt Le Dom Byte(marked_links s tx Links)Frame).
Qed.
End QbZE.
Module QbZF.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QbY9 QbY8 Qro QZ QT QU Qv8 Qaa Qsj QQ Qg7 Qbh Qcy QmE Qgm Qpt QaK QbMQ Qb3S QN Qat Qau QaT Qae Qa0 QcN.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import finite_map.
Theorem YgSj {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp spec r ret:let R:=fun st=>Yam st bs pl rows n bo arr tx log builder msg fence first in R s ->List.In spec tx_rows ->Yl s tx(record_offset spec)=Word(Yq r) ->YaR s hp r ->Yn s hp ->mapped s ->Ya s(strlit "t")(Yq r) ->evaluate(Yh guestFn_htab_del,s)=(Some(panSem.Return ret),t) ->record_offset spec<>24 ->record_offset spec<>56 ->Ygm s tx ->covered_step s t tx msg.
Proof.
intros R Layout Member Slot Linked Ptr Map T Run Diff24 Diff56 Links.
pose proof(proj1 Map)as Code.
destruct(Yfsz s t bs pl rows n bo arr tx log builder msg fence first hp spec r ret Layout Member Slot Linked Ptr Map T Run)as(Post&Cells&_).
assert(Stop:Yn t hp)by(unfold Yn;rewrite(delete_global_read s t(strlit "heap_ptr")ret ltac:(cbn;auto)Code Run);exact Ptr).
destruct(evaluate_invariants _ _ _ _ Run)as(Domain&_&Byte&_).
refine(Y7A s t tx msg hp hp Ptr Stop(N.le_refl _)Domain Byte Links _).
refine(YgPa s t bs pl rows n bo arr tx log builder msg fence first Post Domain Byte _ _ _).
- destruct(Yd4W s t hp r ret(proj1 Linked)(proj2 Linked)Code T Run)as(Deleted&_).
assert(Contents:ret=ValWord(n2w 1) ->forall frontier row,Yn s frontier ->YaV s tx spec row ->Ybi s frontier row ->YYX t frontier(Yq row)(Yau row)(table_stride row)(table_arrays_at row)).
{ intros _ frontier row Heap Bind Ready.
pose proof(Ydf s hp frontier Ptr Heap)as Id;subst frontier.
destruct Bind as((_&Cell) &_&_).
assert(Eq:row=r)by(apply(Ya9 s hp hp row r Ready(proj1 Linked));congruence).
now subst row. }
destruct(Yd3X s t bs pl rows n bo arr tx log builder msg fence first transaction_fields spec(Yq r)ret Layout Member Slot Map T Run Contents)as(_&Keep&_).
destruct Layout as(h&old&fresh&warm&_&_&_&_&_&Floor&Top&Fit&_).
unfold Yl;apply(Keep fence(w2n first-w2n fence));[right;auto|].
unfold YC;rewrite Yo by(pose proof(w2n_lt h);lia);lia.
- intros peer Kind;apply Cells;destruct Kind as[->| ->];cbn;lia.
- intros peer Kind cap other Heap Other Row b len a Seg Cell.
pose proof(Ydf s hp cap Ptr Heap)as Id;subst cap.
assert(InPeer:List.In peer tx_rows)by(destruct Kind as[->| ->];cbn[tx_rows List.In];tauto).
assert(Different:peer<>spec)by(intro Eq;subst spec;destruct Kind as[->| ->];[apply Diff24|apply Diff56];reflexivity).
assert(Apart:Yav(YV other)r).
{ exact(Yemf s bs pl rows n bo arr tx log builder msg fence first hp spec peer r other Layout Ptr Member InPeer(not_eq_sym Different)Slot(proj1 Linked)Other(proj1 Row)). }
apply(YwH s t r hp ret(proj1 Linked)Code T Run).
intros(addr&size&Target&CellIn).
pose proof(Apart b len addr size Seg Target)as Disjoint.
unfold YU in Disjoint;unfold YC in*;lia.
Qed.
End QbZF.
Module QbZG.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QaC QbYC QbZF QbY9 QbYB QZ QT QUl QaE Qit QQ QP5 Qac QbG QJ Qeh Qaj Qcy Qb0R QaK QVo Qau QaT Qae QdJ Qkh Qa0 QcN.
Open Scope N_scope.
Local Abbreviation clear_storage:= (Yh guestFn_destroy_storage).
Local Abbreviation journal_del:= (Yh guestFn_jdel).
Local Definition storage_outer_row:=Build_record_table 32 20 24 8.
Theorem YgSk {F}(en s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first ret:let R:=fun st=>Yam st bs pl rows n bo arr tx log builder msg fence first in mapped en ->R s ->Yb2 s bs tx ->Yb7 s tx -> (forall spec,List.In spec tx_rows ->Ygy s tx spec) ->FLOOKUP(globals en)(strlit "ts")=Some(ValWord tx) ->Yl s tx 32=Yl en tx 32 ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbO)) ->reached clear_storage en journal_del s ->evaluate(journal_del,s)=(Some(panSem.Return ret),t) ->covered_step s t tx msg.
Proof.
intros R Map Layout Indexes Floor Links Ts Outer Before After Log Cap Visit Run.
destruct(YZu en s tx(proj1 Map)Visit Ts)as(tab&key&_&Field&Table&Operand).
destruct(Yeau clear_storage en s t bs pl rows n bo arr tx log builder msg fence first tab key ret Map Layout Before After Log Cap Table Operand Visit Run)as[Early|(z&last&value&Seen&Eval&Exit&Tables&T&K&Fields&Keep&hp&stop&Ptr&Stop&Align&Span&Bs&Tx&Domain&Byte&Writes)].
- destruct(evaluate_invariants _ _ _ _ Run)as(Domain&_&Byte&_).
exact(YOi s t tx msg Early Domain Byte).
- assert(Frame:Yyo s z hp log).
{ intros a Low Away;exact(Writes a(or_introl Low)Away). }
assert(Own:YS bs pl rows n bo arr tx log builder fence first log YP).
{ left;left;unfold YbC;right;right;right;left;right;split;reflexivity. }
destruct(YVN s z bs pl rows n bo arr tx log builder msg fence first hp stop log YP Layout Ptr Stop(proj1 Span)Own After Domain Byte(fun a Low Outside=>Frame a Low ltac:(lia)))as(Old&RowFrame).
assert(Slot:Yl z tx 32=Word tab)by(rewrite Fields by lia;now rewrite Outer,Field).
assert(Member:List.In storage_outer_row tx_rows)by(right;right;right;left;reflexivity).
destruct(Yz3 z bs pl rows n bo arr tx log builder msg fence first storage_outer_row tab Tables Member Slot)as(h&row&Hp&Hi&Address&_&Ready&Apart).
unfold Yn in Stop,Hp;rewrite Stop in Hp;injection Hp as<-;subst tab.
assert(Selected:YaR z stop row).
{ destruct(RowFrame storage_outer_row Member(Links storage_outer_row Member))as(h&current&H&Current&Linked).
change(Yl z tx 32=Word(Yq current))in Current.
rewrite Slot in Current;injection Current as Address.
assert(Eq:current=row)by(exact(Ya9 z h stop current row(proj1 Linked)Ready(eq_sym Address))).
subst current;exact(conj Ready(proj2 Linked)). }
pose proof(path_mapped _ _ _ _ Map Seen)as M.
refine(YHg s z t tx msg _(YHg z last t tx msg _(YOi last t tx msg(f_equal(@Yx F)Exit)(f_equal(@memaddrs 64 F)Exit)(f_equal(@be 64 F)Exit)))).
+refine(Y7A s z tx msg hp stop Ptr Stop(proj1 Span)Domain Byte(marked_links s tx Links)_).
exact(YgPg s z bs pl rows n bo arr tx log builder msg fence first hp log YP Layout Tables Ptr Own After Domain Byte(fun a Low Outside=>Frame a Low ltac:(lia))).
+exact(YgSj z last bs pl rows n bo arr tx log builder msg fence first stop storage_outer_row row value Tables Member Slot Selected Stop M T Eval ltac:(discriminate)ltac:(discriminate) (marked_links z tx(fun spec I=>RowFrame spec I(Links spec I)))).
Qed.
End QbZG.
Module QEj.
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
Import Qv8 Qab Qaj Qbs QbY9 QFl.
Open Scope N_scope.
Definition YNd {F}(s t:state 64 F)bs tx msg fence first:=covered_step s t tx msg/\YsS s t bs tx msg fence first.
Lemma YtW {F}(s t:state 64 F)bs tx msg fence first:Yx t=Yx s ->memaddrs t=memaddrs s ->be t=be s ->YNd s t bs tx msg fence first.
Proof.
intros D A B;exact(conj(YOi s t tx msg D A B)(YgPj s t bs tx msg fence first D A B)).
Qed.
Lemma YEM {F}(s x t:state 64 F)bs tx msg fence first:YNd s x bs tx msg fence first ->YNd x t bs tx msg fence first ->YNd s t bs tx msg fence first.
Proof.
intros(C&R)(E&S);exact(conj(YHg s x t tx msg C E)(Yq2 s x t bs tx msg fence first R S)).
Qed.
End QEj.
Module Q0m.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QaC QFl Qb3 QZ QT QIq QU Qv8 QaE Qit QQ Qg7 QP5 QYK Qac QbG QJ Qeh Qcy Qkf Qb3M QkY Q1O QaK QOk QVo Qat Qau QaT Qae QdJ Qkh Qa0 QcN Qad.
Open Scope N_scope.
Lemma YgSl {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp stop:Yam s bs pl rows n bo arr tx log builder msg fence first ->Yn s hp ->Yn t stop ->aligned 3 stop ->w2n hp<=w2n stop<=w2n Yy ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") ->memaddrs t=memaddrs s ->be t=be s ->Yyo s t hp log ->YsS s t bs tx msg fence first.
Proof.
intros R H T Al Span Before After BG TG D B Write X RX.
set(base:=YS bs pl rows n bo arr tx log builder fence first).
set(O:=fun ptr len=>base ptr len \/X ptr len).
pose proof(YiT s bs tx msg fence first base X R RX)as Tables.
assert(J:O log YP).
{ left;unfold base;left;left;unfold YbC;right;right;right;left;right;split;reflexivity. }
split.
- apply(Yd3 t bs tx msg fence first O X(fun ptr len I=>or_intror I)).
exact(YXq s t bs tx msg fence first hp stop O log Tables H T Al Span Before After J BG TG D B Write).
- intros b len I L p W.
destruct RX as(h&_&_&_&Ptr&_&_&_&TF&FM&_&_&_&_&_&_&_&_&_&Bounds).
pose proof(Ydf s hp h H Ptr)as Eq;subst h.
destruct(Bounds b len I)as(_&_&End);unfold YC in W;apply Write;lia.
Qed.
Local Abbreviation commit:= (Yh guestFn_modify_state_commit).
Local Abbreviation jset:= (Yh guestFn_jset).
Local Definition account_row:=Build_record_table 16 20 24 32.
Import panProps.
Local Opaque evaluate.
Theorem YgSm {F}(en s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first ret:let R:=fun st=>Yam st bs pl rows n bo arr tx log builder msg fence first in mapped en ->R s ->Yb2 s bs tx ->Yb7 s tx -> (forall spec,List.In spec tx_rows ->Ygy s tx spec) ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbO)) ->reached commit en jset s -> (forall z hp row key,Ya s(strlit "key")key ->reached jset s(Yh guestFn_htab_set)z ->Yn z hp ->Yl z tx 16=Word(Yq row) ->Ybi z hp row ->Ya z(strlit "key")key ->Yau row=20 ->w2n tx+72<=w2n(Yq row) ->YOU z hp row key) ->evaluate(jset,s)=(Some(panSem.Return ret),t) ->YsS s t bs tx msg fence first.
Proof.
intros R Map Tables Reads Floor Links Before After Log Cap Visit Supported Run.
pose proof Tables as(hp&old&fresh&warm&Ptr&Al&Limit&BsTx&TxFence&Fence&Msg&First&Block&Ts&_).
destruct(Yzq en s tx(proj1 Map)Visit Ts)as(tab&key&value&_&Field&T&K&V).
destruct(YEG jset s s t hp log tab key value ret(path_mapped _ _ _ _ Map Visit)Ptr Limit ltac:(pose proof(w2n_lt hp);lia)Log Cap T K V(reached_root _ _)Run)as(z&last&rv&stop&count&At&Eval&End&_&Tab&Key&Value&Align&Span&_&Names&Domain&Byte&Write).
assert(Stop:Yn z stop)by(unfold Yn;rewrite Names,!FLOOKUP_UPDATE;reflexivity).
assert(Layout:R z/\Yb2 z bs tx).
{ apply(Yfsw s z bs pl rows n bo arr tx log builder msg fence first hp stop Tables Reads Ptr Stop Align Span Before After);try assumption.
- rewrite Names,!FLOOKUP_UPDATE;reflexivity.
- rewrite Names,!FLOOKUP_UPDATE;reflexivity.
- intros addr Low Away;exact(Write addr(or_introl Low)Away). }
assert(Own:YS bs pl rows n bo arr tx log builder fence first log YP).
{ left;left;unfold YbC;right;right;right;left;right;split;reflexivity. }
destruct(YVN s z bs pl rows n bo arr tx log builder msg fence first hp stop log YP Tables Ptr Stop(proj1 Span)Own After Domain Byte(fun addr Low Away=>Write addr(or_introl Low)ltac:(lia)))as(Cells&RowFrame).
assert(Slot:Yl z tx 16=Word tab)by(rewrite Cells by(lia);exact Field).
assert(Member:List.In account_row tx_rows)by(right;left;reflexivity).
destruct(Yz3 z bs pl rows n bo arr tx log builder msg fence first account_row tab(proj1 Layout)Member Slot)as(h&row&Hp&Hi&Address&RowBinding&Ready&Apart).
unfold Yn in Stop,Hp;rewrite Stop in Hp;injection Hp as<-;subst tab.
assert(Size:Yau row=20)by(exact(proj1(proj2 RowBinding))).
assert(Lower:w2n tx+72<=w2n(Yq row))by(exact(Floor account_row _ Member Field)).
pose proof(Supported z stop row key K At Stop Slot Ready Key Size Lower)as Query.
pose proof(path_mapped _ _ _ _(path_mapped _ _ _ _ Map Visit)At)as MapZ.
assert(Row:YaR z stop row).
{ destruct(RowFrame account_row Member(Links account_row Member))as(h&current&H&Current&Linked).
change(Yl z tx 16=Word(Yq current))in Current.
rewrite Slot in Current;injection Current as Address.
assert(Eq:current=row)by(exact(Ya9 z h stop current row(proj1 Linked)Ready(eq_sym Address))).
subst current;exact(conj Ready(proj2 Linked)). }
refine(Yq2 s z t bs tx msg fence first _(Yq2 z last t bs tx msg fence first _(YwG last t _ _ _ _ _ End))).
- refine(YgSl s z bs pl rows n bo arr tx log builder msg fence first hp stop Tables Ptr Stop Align Span Before After _ _ Domain Byte _).
+rewrite Names,!FLOOKUP_UPDATE;reflexivity.
+rewrite Names,!FLOOKUP_UPDATE;reflexivity.
+intros addr Low Away;exact(Write addr(or_introl Low)Away).
- intros X RX.
set(base:=YS bs pl rows n bo arr tx log builder fence first).
set(O:=fun ptr len=>base ptr len \/X ptr len).
pose proof(YiT z bs tx msg fence first base X(proj1 Layout)RX)as Group.
assert(BsR:O bs 80)by(left;left;left;left;split;reflexivity).
assert(TxR:O tx 72)by(left;left;right;split;reflexivity).
assert(MsgR:O fence(w2n first-w2n fence))by(left;right;split;reflexivity).
destruct Query as[Q|Q].
+destruct(Yf3k z last bs pl rows n bo arr tx log builder msg fence first O transaction_fields account_row row stop key value rv Group BsR TxR MsgR Member Slot Row Stop Align Hi Q MapZ Tab Key Value Eval)as(_&_&_&_&_&_&_&Post&Keep).
split;[exact(Yd3 last bs tx msg fence first O X(fun ptr len I=>or_intror I)Post)|].
intros ptr len I _ p W;exact(Keep ptr len p(or_intror I)W).
+destruct(Yf3j false z last bs pl rows n bo arr tx log builder msg fence first O transaction_fields account_row row stop key value rv Group BsR TxR MsgR Member Slot Row Stop Align Hi Q MapZ Tab Key Value Eval)as(_&_&_&_&_&_&_&_&Post&Keep).
split;[exact(Yd3 last bs tx msg fence first O X(fun ptr len I=>or_intror I)Post)|].
intros ptr len I _ p W;exact(Keep ptr len p(or_intror I)W).
Qed.
End Q0m.
Module QbZH.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QaC Q0m QFl Qb3 QZ QT QUl QaE Qit QQ Qg7 QP5 Qac QbG QJ Qeh Qcy Qkf Qb8X Qb0R QaK QVo Qau QaT Qae QdJ Qkh Qa0 QcN.
Open Scope N_scope.
Local Abbreviation clear_storage:= (Yh guestFn_destroy_storage).
Local Abbreviation journal_del:= (Yh guestFn_jdel).
Local Definition storage_outer_row:=Build_record_table 32 20 24 8.
Theorem YgSn {F}(en s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first ret:let R:=fun st=>Yam st bs pl rows n bo arr tx log builder msg fence first in mapped en ->R s ->Yb2 s bs tx ->Yb7 s tx -> (forall spec,List.In spec tx_rows ->Ygy s tx spec) ->FLOOKUP(globals en)(strlit "ts")=Some(ValWord tx) ->Yl s tx 32=Yl en tx 32 ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbO)) ->reached clear_storage en journal_del s ->evaluate(journal_del,s)=(Some(panSem.Return ret),t) ->YsS s t bs tx msg fence first.
Proof.
intros R Map Layout Indexes Floor Links Ts Outer Before After Log Cap Visit Run.
destruct(YZu en s tx(proj1 Map)Visit Ts)as(tab&key&_&Field&Table&Operand).
destruct(Yeau clear_storage en s t bs pl rows n bo arr tx log builder msg fence first tab key ret Map Layout Before After Log Cap Table Operand Visit Run)as[Early|(z&last&value&Seen&Eval&Exit&Tables&T&K&Fields&Keep&hp&stop&Ptr&Stop&Align&Span&Bs&Tx&Domain&Byte&Writes)].
- destruct(evaluate_invariants _ _ _ _ Run)as(Domain&_&Byte&_).
exact(YgPj s t bs tx msg fence first Early Domain Byte).
- assert(Frame:Yyo s z hp log).
{ intros a Low Away;exact(Writes a(or_introl Low)Away). }
assert(Own:YS bs pl rows n bo arr tx log builder fence first log YP).
{ left;left;unfold YbC;right;right;right;left;right;split;reflexivity. }
destruct(YVN s z bs pl rows n bo arr tx log builder msg fence first hp stop log YP Layout Ptr Stop(proj1 Span)Own After Domain Byte(fun a Low Outside=>Frame a Low ltac:(lia)))as(Old&RowFrame).
assert(Slot:Yl z tx 32=Word tab)by(rewrite Fields by lia;now rewrite Outer,Field).
assert(Member:List.In storage_outer_row tx_rows)by(right;right;right;left;reflexivity).
destruct(Yz3 z bs pl rows n bo arr tx log builder msg fence first storage_outer_row tab Tables Member Slot)as(h&row&Hp&Hi&Address&_&Ready&Apart).
unfold Yn in Stop,Hp;rewrite Stop in Hp;injection Hp as<-;subst tab.
assert(Selected:YaR z stop row).
{ destruct(RowFrame storage_outer_row Member(Links storage_outer_row Member))as(h&current&H&Current&Linked).
change(Yl z tx 32=Word(Yq current))in Current.
rewrite Slot in Current;injection Current as Address.
assert(Eq:current=row)by(exact(Ya9 z h stop current row(proj1 Linked)Ready(eq_sym Address))).
subst current;exact(conj Ready(proj2 Linked)). }
pose proof(path_mapped _ _ _ _ Map Seen)as M.
refine(Yq2 s z t bs tx msg fence first(YgSl s z bs pl rows n bo arr tx log builder msg fence first hp stop Layout Ptr Stop Align Span Before After Bs Tx Domain Byte Frame) (Yq2 z last t bs tx msg fence first _(YwG last t _ _ _ _ _ Exit))).
intros X RX.
set(base:=YS bs pl rows n bo arr tx log builder fence first).
set(O:=fun ptr len=>base ptr len \/X ptr len).
pose proof(YiT z bs tx msg fence first base X Tables RX)as Group.
destruct(Yf0K z last bs pl rows n bo arr tx log builder msg fence first transaction_fields storage_outer_row(Yq row)value O(fun b len I=>or_introl I)Group Member Slot M T Eval)as(Post&Saved&_).
+intros _ h r H Bind ReadyR.
destruct Bind as((_&Cell) &_&_).
change(Yl z tx 32=Word(Yq r))in Cell.
rewrite Slot in Cell;injection Cell as Id.
assert(Eq:r=row)by(exact(Ya9 z h stop r row ReadyR Ready(eq_sym Id))).
subst r;exact(proj2 Selected).
+split;[exact(Yd3 last bs tx msg fence first O X(fun ptr len I=>or_intror I)Post)|].
intros ptr len I _ p W;exact(Saved ptr len p(or_intror I)W).
Qed.
End QbZH.
Module QbZI.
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
Import QjI QaC QbZE QFl Qb3 QT QU Qan Qah Qm2 Qgo QSQ QQ QbM QtS Qn9 QZM Qac Qai QJ Qkf QY QRl QaK QaQ QQ8 QN Qat Qdf QG Qy7.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Theorem YgSo input ctxt initial k s t ret lower bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let start:=set_clock k initial in reached QG.entry_call start(Yh guestFn_get_account_optional)s ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->evaluate(Yh guestFn_get_account_optional,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->w2n YG<=w2n bs ->forall key,account_key_phase true s tx key ->Yfn s bs key ->Ya s(strlit "addr")key ->Yam s bs pl rows n bo arr tx log builder msg fence first ->YsS s t bs tx msg fence first.
Proof.
intros D start Visit U P Run Time Sponge key Kp Kb Ka RM X RX.
set(base:=YS bs pl rows n bo arr tx log builder fence first).
set(O:=fun ptr len=>base ptr len \/X ptr len).
pose proof(YiT s bs tx msg fence first base X RM RX)as Tables.
assert(BsR:O bs 80)by(left;left;left;left;split;reflexivity).
assert(TxR:O tx 72)by(left;left;right;split;reflexivity).
assert(MsgR:O fence(w2n first-w2n fence))by(left;right;split;reflexivity).
assert(P88:O(n2w 88)(w2n bs+80-88))by(left;left;left;right;right;right;right;right;split;reflexivity).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst initial D)|exact(Qah.YQ guestAst _ initial D)]).
pose proof(path_mapped _ _ _ _ M Visit)as Ms.
assert(W:YHE(Yh guestFn_get_account_optional)s(fun u=>Yam u bs pl rows n bo arr tx log builder msg fence first/\Y7 u bs tx msg fence first O/\frozen O bs s u)).
{ intros en last v AtW(Rm&Ro&Fz)Read.
pose proof(QY.reached_trans _ _ _ _ _ _ Visit AtW)as Where.
destruct(indexed_witness_nibble_order input ctxt initial k en D Where)as(bs' &nib&B&Nib&Before).
pose proof Rm as(hp&old&fresh&warm&H&Al&Hi&BsTx&TxF&Fence&Msg&First&Bs&_).
rewrite Bs in B;injection B as<-.
pose proof(Ya8 _ _ _ _ _ _ _ _ AtW Run Read)as Tl.
destruct(Yyh input ctxt initial k en last lower bs hp nib v D Where U P ltac:(lia)H Al ltac:(lia)Sponge Nib Before Read)as(next&Hn&Aln&Span&BG&TG&Dom&Be&Keep).
split;[exact(Y4I en last bs pl rows n bo arr tx log builder msg fence first hp next Rm H Hn Aln Span BG TG Dom Be Keep)|].
split;[exact(Yf44 en last bs tx msg fence first O hp next Ro P88 H Hn Aln Span BG TG Dom Be Keep)|].
intros a T;rewrite(Keep a(proj1 T)(tracked_below en bs tx msg fence first O hp a Ro H T));exact(Fz a T). }
destruct(tri_optional_account_tables(Yh guestFn_get_account_optional)s s t s key ret bs pl rows n bo arr tx log builder msg fence first O Ms(reached_root _ _)RM Tables(fun a _=>eq_refl)BsR TxR MsgR Kp Kb Ka W Run)as(Post&Own&Keep).
split;[exact(Yd3 t bs tx msg fence first O X(fun ptr len I=>or_intror I)Own)|].
intros b len I After a Word;apply Keep;split.
- pose proof RX as(_&_&_&_&_&_&_&BT&TF&FM&_);unfold YC in Word;lia.
- exists b,len;exact(conj(or_intror I)Word).
Qed.
Theorem YgSp input ctxt initial k s t ret lower bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let start:=set_clock k initial in reached QG.entry_call start(Yh guestFn_get_account)s ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->evaluate(Yh guestFn_get_account,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->w2n YG<=w2n bs ->forall key,account_key_phase true s tx key ->Yfn s bs key ->Ya s(strlit "addr")key ->Yam s bs pl rows n bo arr tx log builder msg fence first ->YsS s t bs tx msg fence first.
Proof.
intros D start Visit U P Run Time Sponge key Kp Kb Ka RM X RX.
set(base:=YS bs pl rows n bo arr tx log builder fence first).
set(O:=fun ptr len=>base ptr len \/X ptr len).
pose proof(YiT s bs tx msg fence first base X RM RX)as Tables.
assert(BsR:O bs 80)by(left;left;left;left;split;reflexivity).
assert(TxR:O tx 72)by(left;left;right;split;reflexivity).
assert(MsgR:O fence(w2n first-w2n fence))by(left;right;split;reflexivity).
assert(P88:O(n2w 88)(w2n bs+80-88))by(left;left;left;right;right;right;right;right;split;reflexivity).
destruct(tri_account_tables_k input ctxt initial k(Yh guestFn_get_account)s s t ret bs pl rows n bo arr tx log builder msg fence first O D Visit(reached_root _ _)RM Tables BsR TxR MsgR Sponge key Kp Kb Ka(witness_tri input ctxt initial k s t ret lower bs pl rows n bo arr tx log builder msg fence first O s D Visit U P Run Time Sponge P88)Run)as(Post&Own&Keep).
split;[exact(Yd3 t bs tx msg fence first O X(fun ptr len I=>or_intror I)Own)|].
intros b len I After a Word;apply Keep;split.
- pose proof RX as(_&_&_&_&_&_&_&BT&TF&FM&_);unfold YC in Word;lia.
- exists b,len;exact(conj(or_intror I)Word).
Qed.
Theorem Y7U input ctxt initial k s t ret lower bs pl rows n bo arr tx log builder msg fence first key:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let start:=set_clock k initial in reached QG.entry_call start(Yh guestFn_get_account)s ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->evaluate(Yh guestFn_get_account,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->w2n YG<=w2n bs ->Ya s(strlit "addr")key ->YcG bs key ->Ybu s bs pl rows n bo arr tx log builder msg fence first ->YsS s t bs tx msg fence first.
Proof.
intros D start At U P Run Time Floor Addr Range(R&Ix&_&Links).
assert(Mode:Yem s bs tx key).
{ destruct Range as[Low|Hi];[exact(transfer_low_key s bs pl rows n bo arr tx log builder msg fence first key R Ix Low)|now left]. }
destruct(Ygr s bs tx key Ix Mode)as(Tx&Bl).
exact(YgSp input ctxt initial k s t ret lower bs pl rows n bo arr tx log builder msg fence first D At U P Run Time Floor key Tx Bl Addr R).
Qed.
End QbZI.
Module QbZJ.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QbYC QbZG QZ QT QbMN QaE QQ Qa9 QEf Qeh Qab Qaj QaK Qay QbMS Qby QaT QdJ Qkh Qa0 QE7 QEj QbZH.
Open Scope N_scope.
Local Abbreviation clear_storage:= (Yh guestFn_destroy_storage).
Local Abbreviation journal_del:= (Yh guestFn_jdel).
Theorem YgSq {F}(en t:state 64 F)bs pl rows n bo arr tx log builder msg fence first ret:let R:=fun st=>Yam st bs pl rows n bo arr tx log builder msg fence first in mapped en ->R en ->Yb2 en bs tx ->Yb7 en tx -> (forall spec,List.In spec tx_rows ->Ygy en tx spec) ->Yal bs tx ->FLOOKUP(globals en)sk_key=Some(ValWord(YD bs)) ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w YbO)) ->evaluate(clear_storage,en)=(Some(panSem.Return ret),t) ->YNd en t bs tx msg fence first.
Proof.
intros R Map Ready Reads Floor Links Order Key Before After Log Cap Run.
set(P:=fun st=>R st/\Yb2 st bs tx/\Yb7 st tx/\ (forall spec,List.In spec tx_rows ->Ygy st tx spec)).
assert(Same:forall u v,Yx v=Yx u ->memaddrs v=memaddrs u ->be v=be u ->P u ->P v).
{ intros u v Data Dom Byte(Tables&Indexes&Ordered&Linked);split.
- exact(Yzj u v bs pl rows n bo arr tx log builder msg fence first Data Dom Byte Tables).
- split.
+exact(YFF u v bs tx Indexes(f_equal snd Data)Dom Byte(f_equal fst Data)).
+split.
*apply(Yih u v tx Ordered);intros spec _.
exact(f_equal(fun m=>m(tx+n2w(record_offset spec))%w)(f_equal fst Data)).
*intros spec Member;exact(YCw u v tx spec Data Dom Byte(Linked spec Member)). }
destruct(Yft5 en t ret(proj1 Map)Run)as[Early|(caller&z&last&value&At&Seen&Entry&Eval&Exit)].
- destruct(evaluate_invariants _ _ _ _ Run)as(Domain&_&Byte&_).
exact(YtW en t bs tx msg fence first Early Domain Byte).
- destruct(YVB en caller(YJA)(strlit "jdel")Y86 bs pl rows n bo arr tx log builder msg fence first Map Ready Reads Floor Order Key Links At ltac:(split;reflexivity)ltac:(vm_compute;reflexivity))as(Tables&Indexes&Ordered&Linked&Whole&Scratch&Message).
destruct(Same caller z(f_equal(@Yx F)Entry)(f_equal(@memaddrs 64 F)Entry) (f_equal(@be 64 F)Entry)(conj Tables(conj Indexes(conj Ordered Linked))))as(TablesZ&IndexesZ&OrderedZ&LinkedZ).
assert(Outer:Yl z tx 32=Yl en tx 32).
{ change(Yl(Yj z)tx 32=Yl en tx 32);rewrite Entry;exact(Whole 32 ltac:(lia)). }
pose proof Ready as(hp&old&fresh&warm&Ptr&Align&Hi&BsTx&TxFence&Fence&Msg&First&Bs&Ts&_).
pose proof(YnC en z clear_storage journal_del(or_intror(or_introl eq_refl))(proj1 Map)Seen)as Binding.
assert(J:FLOOKUP(globals z)(strlit "journal")=Some(ValWord log))by(rewrite Binding;[exact Log|cbn[transfer_table_bindings List.map List.In];tauto]).
assert(C:FLOOKUP(globals z)(strlit "journal_cap")=Some(ValWord(n2w YbO)))by(rewrite Binding;[exact Cap|cbn[transfer_table_bindings List.map List.In];tauto]).
refine(YEM en caller t bs tx msg fence first _(YEM caller z t bs tx msg fence first _(YEM z last t bs tx msg fence first _(YtW last t bs tx msg fence first(f_equal(@Yx F)Exit) (f_equal(@memaddrs 64 F)Exit)(f_equal(@be 64 F)Exit))))).
+exact(YgPk en caller YJA(strlit "jdel")Y86 bs pl rows n bo arr tx log builder msg fence first Map Ready Reads Floor Order Key Links At ltac:(split;reflexivity)ltac:(vm_compute;reflexivity)).
+exact(YtW caller z bs tx msg fence first(f_equal(@Yx F)Entry) (f_equal(@memaddrs 64 F)Entry)(f_equal(@be 64 F)Entry)).
+exact(conj(YgSk en z last bs pl rows n bo arr tx log builder msg fence first value Map TablesZ IndexesZ OrderedZ LinkedZ Ts Outer Before After J C Seen Eval) (YgSn en z last bs pl rows n bo arr tx log builder msg fence first value Map TablesZ IndexesZ OrderedZ LinkedZ Ts Outer Before After J C Seen Eval)).
Qed.
End QbZJ.
Module QbZK.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QaC QbYC QbY9 QbYB QZ QT QIq QU QaE QQ Qg7 QP5 Qac QbG QJ Qeh Qaj Qcy QkY Q1O QaK QOk QVo Qau QaT Qae QdJ Qkh Qa0 QcN.
Open Scope N_scope.
Local Abbreviation commit:= (Yh guestFn_modify_state_commit).
Local Abbreviation jset:= (Yh guestFn_jset).
Local Definition account_row:=Build_record_table 16 20 24 32.
Import panProps.
Local Opaque evaluate.
Theorem YgSr {F}(en s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first ret:let R:=fun st=>Yam st bs pl rows n bo arr tx log builder msg fence first in mapped en ->R s ->Yb2 s bs tx ->Yb7 s tx -> (forall spec,List.In spec tx_rows ->Ygy s tx spec) ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbO)) ->reached commit en jset s -> (forall z hp row key,Ya s(strlit "key")key ->reached jset s(Yh guestFn_htab_set)z ->Yn z hp ->Yl z tx 16=Word(Yq row) ->Ybi z hp row ->Ya z(strlit "key")key ->Yau row=20 ->w2n tx+72<=w2n(Yq row) ->YOU z hp row key) ->evaluate(jset,s)=(Some(panSem.Return ret),t) ->covered_step s t tx msg.
Proof.
intros R Map Tables Reads Floor Links Before After Log Cap Visit Supported Run.
pose proof Tables as(hp&old&fresh&warm&Ptr&Al&Limit&BsTx&TxFence&Fence&Msg&First&Block&Ts&_).
destruct(Yzq en s tx(proj1 Map)Visit Ts)as(tab&key&value&_&Field&T&K&V).
destruct(YEG jset s s t hp log tab key value ret(path_mapped _ _ _ _ Map Visit)Ptr Limit ltac:(pose proof(w2n_lt hp);lia)Log Cap T K V(reached_root _ _)Run)as(z&last&rv&stop&count&At&Eval&End&_&Tab&Key&Value&Align&Span&_&Names&Domain&Byte&Write).
assert(Stop:Yn z stop)by(unfold Yn;rewrite Names,!FLOOKUP_UPDATE;reflexivity).
assert(Layout:R z/\Yb2 z bs tx).
{ apply(Yfsw s z bs pl rows n bo arr tx log builder msg fence first hp stop Tables Reads Ptr Stop Align Span Before After);try assumption.
- rewrite Names,!FLOOKUP_UPDATE;reflexivity.
- rewrite Names,!FLOOKUP_UPDATE;reflexivity.
- intros addr Low Away;exact(Write addr(or_introl Low)Away). }
assert(Own:YS bs pl rows n bo arr tx log builder fence first log YP).
{ left;left;unfold YbC;right;right;right;left;right;split;reflexivity. }
destruct(YVN s z bs pl rows n bo arr tx log builder msg fence first hp stop log YP Tables Ptr Stop(proj1 Span)Own After Domain Byte(fun addr Low Away=>Write addr(or_introl Low)ltac:(lia)))as(Cells&RowFrame).
assert(Slot:Yl z tx 16=Word tab)by(rewrite Cells by(lia);exact Field).
assert(Member:List.In account_row tx_rows)by(right;left;reflexivity).
destruct(Yz3 z bs pl rows n bo arr tx log builder msg fence first account_row tab(proj1 Layout)Member Slot)as(h&row&Hp&Hi&Address&RowBinding&Ready&Apart).
unfold Yn in Stop,Hp;rewrite Stop in Hp;injection Hp as<-;subst tab.
assert(Size:Yau row=20)by(exact(proj1(proj2 RowBinding))).
assert(Lower:w2n tx+72<=w2n(Yq row))by(exact(Floor account_row _ Member Field)).
pose proof(Supported z stop row key K At Stop Slot Ready Key Size Lower)as Query.
pose proof(path_mapped _ _ _ _(path_mapped _ _ _ _ Map Visit)At)as MapZ.
assert(Row:YaR z stop row).
{ destruct(RowFrame account_row Member(Links account_row Member))as(h&current&H&Current&Linked).
change(Yl z tx 16=Word(Yq current))in Current.
rewrite Slot in Current;injection Current as Address.
assert(Eq:current=row)by(exact(Ya9 z h stop current row(proj1 Linked)Ready(eq_sym Address))).
subst current;exact(conj Ready(proj2 Linked)). }
destruct(YeWV z last bs pl rows n bo arr tx log builder msg fence first transaction_fields account_row row stop key value rv(proj1 Layout)Member Slot Row Stop Align Hi Query MapZ Tab Key Value Eval)as(top&target&Pt&Le&_&_&_&TablesLast&_).
refine(YHg s z t tx msg _(YHg z last t tx msg _(YOi last t tx msg(f_equal(@Yx F)End)(f_equal(@memaddrs 64 F)End)(f_equal(@be 64 F)End)))).
- refine(Y7A s z tx msg hp stop Ptr Stop(proj1 Span)Domain Byte(marked_links s tx Links)_).
exact(YgPg s z bs pl rows n bo arr tx log builder msg fence first hp log YP Tables(proj1 Layout)Ptr Own After Domain Byte(fun a Low Outside=>Write a(or_introl Low)ltac:(lia))).
- destruct(evaluate_invariants _ _ _ _ Eval)as(D&_&B&_).
refine(Y7A z last tx msg stop top Stop Pt(proj1 Le)D B(marked_links z tx(fun spec I=>RowFrame spec I(Links spec I)))_).
exact(YgPh z last bs pl rows n bo arr tx log builder msg fence first account_row _ key value rv(proj1 Layout)TablesLast Member ltac:(discriminate)ltac:(discriminate)Slot MapZ Tab Key Value Eval).
Qed.
End QbZK.
Module QbZL.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qbc QbZJ QbZK QZ QT QbMO QU QaE QQ Qa9 Qac QEf QJ Qeh Qab Qaj QeX QbMU QbMT QaK QOk QN Qau Qay Qby QaT Qae QdJ Qkh Qa0 QE7 QEj QbZH Q0m.
Open Scope N_scope.
Local Abbreviation commit:= (Yh guestFn_modify_state_commit).
Local Abbreviation clear_storage:= (Yh guestFn_destroy_storage).
Local Abbreviation jset:= (Yh guestFn_jset).
Local Definition commit_writer f:=bool_decide(f=strlit "jset")||bool_decide(f=strlit "destroy_storage").
Local Example commit_writer_decls:FLOOKUP Yi(strlit "jset")=Some( [(strlit "t",One);(strlit "key",One);(strlit "value",One)],(jset,One)) /\ FLOOKUP Yi(strlit "destroy_storage")=Some([(strlit "addr",One)],(clear_storage,One)).
Proof. vm_compute;split;reflexivity. Qed.
Local Opaque evaluate Yi arithmetic_reader.
Theorem YgSs {F}(en t:state 64 F)bs pl rows n bo arr tx log builder msg fence first ret:let R:=fun st=>Yam st bs pl rows n bo arr tx log builder msg fence first in mapped en ->R en ->Yb2 en bs tx ->Yb7 en tx -> (forall spec,List.In spec tx_rows ->Ygy en tx spec) ->Yal bs tx ->FLOOKUP(globals en)sk_key=Some(ValWord(YD bs)) ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w YbO)) -> (forall before z hp row key,reached commit en jset before ->Ya before(strlit "key")key ->reached jset before(Yh guestFn_htab_set)z ->Yn z hp ->Yl z tx 16=Word(Yq row) ->Ybi z hp row ->Ya z(strlit "key")key ->Yau row=20 ->w2n tx+72<=w2n(Yq row) ->YOU z hp row key) ->evaluate(commit,en)=(Some(panSem.Return ret),t) ->YNd en t bs tx msg fence first.
Proof.
intros R Map Ready Reads Floor Links Order Key Before After Log Cap Supported Run.
pose proof(proj1 Map)as Code.
set(P:=fun st=>R st/\Yb2 st bs tx/\Yb7 st tx/\ (forall spec,List.In spec tx_rows ->Ygy st tx spec) /\ YNd en st bs tx msg fence first).
assert(Same:forall u v,Yx v=Yx u ->memaddrs v=memaddrs u ->be v=be u ->P u ->P v).
{ intros u v Data Dom Byte(Tables&Indexes&Ordered&Linked&Cov).
refine(conj(Yzj u v bs pl rows n bo arr tx log builder msg fence first Data Dom Byte Tables) (conj(YFF u v bs tx Indexes(f_equal snd Data)Dom Byte(f_equal fst Data)) (conj _(conj _(YEM en u v bs tx msg fence first Cov(YtW u v bs tx msg fence first Data Dom Byte)))))).
- apply(Yih u v tx Ordered);intros spec _.
exact(f_equal(fun m=>m(tx+n2w(record_offset spec))%w)(f_equal fst Data)).
- intros spec Member;exact(YCw u v tx spec Data Dom Byte(Linked spec Member)). }
assert(Writers:Yyg commit en P commit_writer).
{ intros f vs body ls rt Check Lookup u v value Visit Eval Inv.
destruct(Same(Yj u)u eq_refl eq_refl eq_refl Inv)as(Tables&Indexes&Ordered&Linked&Cov).
pose proof(YnC en u commit body(or_introl eq_refl)Code Visit)as Bind.
assert(J:FLOOKUP(globals u)(strlit "journal")=Some(ValWord log))by(rewrite Bind;[exact Log|cbn[transfer_table_bindings List.map List.In];tauto]).
assert(C:FLOOKUP(globals u)(strlit "journal_cap")=Some(ValWord(n2w YbO)))by(rewrite Bind;[exact Cap|cbn[transfer_table_bindings List.map List.In];tauto]).
unfold commit_writer in Check;apply orb_true_iff in Check as[Write|Destroy].
- apply bool_decide_spec in Write;subst f;unfold lookup_code in Lookup;rewrite(proj1 commit_writer_decls)in Lookup.
destruct(_&&_)%bool in Lookup;[injection Lookup as<- _ _|discriminate Lookup].
destruct(Yfsx en u v bs pl rows n bo arr tx log builder msg fence first value Map Tables Indexes Ordered Linked Before After J C Visit(fun z hp row key=>Supported u z hp row key Visit)Eval)as(New&NewIndexes&NewOrder&NewLinks&KeepMessage).
apply(Same v(Yj v)eq_refl eq_refl eq_refl).
refine(conj New(conj NewIndexes(conj NewOrder(conj NewLinks(YEM en u v bs tx msg fence first Cov _))))).
exact(conj(YgSr en u v bs pl rows n bo arr tx log builder msg fence first value Map Tables Indexes Ordered Linked Before After J C Visit(fun z hp row key=>Supported u z hp row key Visit)Eval) (YgSm en u v bs pl rows n bo arr tx log builder msg fence first value Map Tables Indexes Ordered Linked Before After J C Visit(fun z hp row key=>Supported u z hp row key Visit)Eval)).
- apply bool_decide_spec in Destroy;subst f;unfold lookup_code in Lookup;rewrite(proj2 commit_writer_decls)in Lookup.
destruct(_&&_)%bool in Lookup;[injection Lookup as<- _ _|discriminate Lookup].
assert(K:FLOOKUP(globals u)sk_key=Some(ValWord(YD bs)))by(rewrite Bind;[exact Key|cbn[sk_key transfer_table_bindings List.map List.In];tauto]).
destruct(Y6A u v bs pl rows n bo arr tx log builder msg fence first value(path_mapped _ _ _ _ Map Visit)Tables Indexes Ordered Linked Order K Before After J C Eval)as(New&NewIndexes&NewOrder&NewLinks&Keep&KeepMessage).
apply(Same v(Yj v)eq_refl eq_refl eq_refl).
refine(conj New(conj NewIndexes(conj NewOrder(conj NewLinks(YEM en u v bs tx msg fence first Cov _))))).
exact(YgSq u v bs pl rows n bo arr tx log builder msg fence first value(path_mapped _ _ _ _ Map Visit)Tables Indexes Ordered Linked Order K Before After J C Eval). }
destruct(Y2v en t ret P Code Same Writers Run(conj Ready(conj Reads(conj Floor(conj Links(YtW en en bs tx msg fence first eq_refl eq_refl eq_refl))))))as(_&_&_&_&Cov);exact Cov.
Qed.
End QbZL.
Module QbZM.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QbZL QbZA QT QHR QEd QU QaE QQ Qa9 Qac QJ Qeh QaK Qdf Qay Qby QdJ Qkh Qa0 QE7 QbMW QEj Q0m.
Open Scope N_scope.
Local Abbreviation move_body:= (Yh guestFn_move_ether).
Local Abbreviation copy_body:= (Yh guestFn_acct_copy).
Local Abbreviation commit:= (Yh guestFn_modify_state_commit).
Import Parameters.
Theorem YgSt {F}(en t:state 64 F)bs pl rows n bo arr tx log builder msg fence first ret address:let R:=fun st=>Yam st bs pl rows n bo arr tx log builder msg fence first in mapped en ->R en ->Yb2 en bs tx ->Yb7 en tx -> (forall spec,List.In spec tx_rows ->Ygy en tx spec) ->Yal bs tx ->FLOOKUP(globals en)sk_key=Some(ValWord(YD bs)) ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w YbO)) ->Ya en(strlit "addr")address ->Yos tx address ->evaluate(Yh guestFn_modify_state_commit,en)=(Some(panSem.Return ret),t) ->YNd en t bs tx msg fence first.
Proof.
intros R Map Layout Indexes Floor Links Order Buffer Before After Log Cap Addr Bounds Run.
refine(YgSs en t bs pl rows n bo arr tx log builder msg fence first ret Map Layout Indexes Floor Links Order Buffer Before After Log Cap _ Run).
intros from z hp row k At Key _ _ _ _ _ Width Lower.
pose proof(YyM en from address(proj1 Map)Addr At)as Exact.
change(FLOOKUP(locals from)(strlit "key")=Some(ValWord address))in Exact.
assert(Eq:k=address)by(unfold Ya in Key;rewrite Exact in Key;now injection Key).
subst k;left;rewrite Width.
destruct Bounds as[Low|High].
- left;left;lia.
- right;exact High.
Qed.
Theorem YgSu {F}(en z t:state 64 F)bs pl rows n bo arr tx log builder msg fence first sender recipient ret:let R:=fun s=>Ybu s bs pl rows n bo arr tx log builder msg fence first in mapped en ->R z ->Ya en(strlit "sender")sender ->Ya en(strlit "recipient")recipient ->Yos tx sender ->Yos tx recipient ->Yal bs tx ->FLOOKUP(globals en)sk_key=Some(ValWord(YD bs)) ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w YbO)) ->reached move_body en commit z ->evaluate(commit,z)=(Some(panSem.Return ret),t) ->R t/\ YNd z t bs tx msg fence first.
Proof.
intros R Map Live Sender Recipient SenderRange RecipientRange Order Buffer Before After Log Cap Entered Run.
pose proof(path_mapped _ _ _ _ Map Entered)as Ms.
destruct Live as(Layout&Indexes&Floor&Links).
pose proof(YnC en z move_body commit(or_intror(or_intror eq_refl))(proj1 Map)Entered)as Bind.
assert(B:FLOOKUP(globals z)sk_key=Some(ValWord(YD bs)))by(rewrite Bind;[exact Buffer|cbn[sk_key transfer_table_bindings List.map List.In];tauto]).
assert(J:FLOOKUP(globals z)(strlit "journal")=Some(ValWord log))by(rewrite Bind;[exact Log|cbn[transfer_table_bindings List.map List.In];tauto]).
assert(C:FLOOKUP(globals z)(strlit "journal_cap")=Some(ValWord(n2w YbO)))by(rewrite Bind;[exact Cap|cbn[transfer_table_bindings List.map List.In];tauto]).
assert(Key:exists address,Ya z(strlit "addr")address/\Yos tx address).
{ destruct(YLr en z sender recipient(proj1 Map)Sender Recipient Entered)as[From|To].
- exists sender;auto.
- exists recipient;auto. }
destruct Key as(address&Addr&Range).
destruct(YgSW z t bs pl rows n bo arr tx log builder msg fence first ret address Ms Layout Indexes Floor Links Order B Before After J C Addr Range Run)as(New&NewIndexes&NewFloor&NewLinks&_&Message).
exact(conj(conj New(conj NewIndexes(conj NewFloor NewLinks))) (YgSt z t bs pl rows n bo arr tx log builder msg fence first ret address Ms Layout Indexes Floor Links Order B Before After J C Addr Range Run)).
Qed.
End QbZM.
Module QbZN.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import QbYC QbZE QbY9 QbZM QbY8 QT QEd QU QcF Qan Qah Quh Qm2 QaE QbMe QQ QbM Qa9 QfO QbMg Qac Qai QdK Qaf QJ QY QN Qdf QG Qay Qby Qak Q2Q QEj QFl QbZI.
Open Scope N_scope.
Local Abbreviation move:= (Yh guestFn_move_ether).
Local Abbreviation get:= (strlit "get_account").
Local Abbreviation account:= (Yh guestFn_get_account).
Local Example get_declaration:FLOOKUP Yi get=Some([(strlit "addr",One)],(account,One)) /\YeY get=true.
Proof. vm_compute;split;reflexivity. Qed.
Local Opaque evaluate Yi guestAst.
Import Parameters.
Theorem YgSv input ctxt initial k en fin value lower bs pl rows n bo arr tx log builder msg fence first sender recipient:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let start:=set_clock k initial in let R:=fun s=>Ybu s bs pl rows n bo arr tx log builder msg fence first in reached QG.entry_call start move en ->R en ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->evaluate(move,en)=(Some(panSem.Return value),fin) ->lower<=clock fin ->w2n YG<=w2n bs ->Ya en(strlit "sender")sender ->Ya en(strlit "recipient")recipient ->YcG bs sender ->YcG bs recipient ->Yal bs tx ->FLOOKUP(globals en)sk_key=Some(ValWord(YD bs)) ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w YbO)) ->R fin/\YNd en fin bs tx msg fence first.
Proof.
intros D start R Root Live Releases Saved Whole Low Sponge Sender Recipient SenderRange RecipientRange Order Buffer Before After Log Cap.
assert(Map:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst initial D)|exact(Qah.YQ guestAst(set_structs ctxt(sourceInitialState input))initial D)]).
pose proof(path_mapped _ _ _ _ Map Root)as M.
set(P:=fun x=>R x/\ YNd en x bs tx msg fence first).
assert(Range:forall addr,YcG bs addr ->Yos tx addr).
{ pose proof(proj1 Live)as(h&old&fresh&warm&Ptr&Al&Max&BsTx&_).
intros addr[Older|Upper];[left;lia|right;exact Upper]. }
apply(Yftt en fin P value M(conj Live(YtW en en bs tx msg fence first eq_refl eq_refl eq_refl)));[| | | | |exact Whole].
- intros x y Same Domain Byte(Tables&Word);split.
+exact(Yef x y bs pl rows n bo arr tx log builder msg fence first Same Domain Byte Tables).
+exact(YEM en x y bs tx msg fence first Word(YtW x y bs tx msg fence first Same Domain Byte)).
- intros x((Tables&_) &_);destruct Tables as(hp&old&fresh&warm&Ptr&Al&Max&_);exists hp;auto.
- intros x y hp top Mx My((Tables&Idx&Floor&Links) &Word)Frame Upper _ _;split.
+exact(Ysm x y bs pl rows n bo arr tx log builder msg fence first hp top Tables Idx Floor Links Frame).
+pose proof(Ysm x y bs pl rows n bo arr tx log builder msg fence first hp top Tables Idx Floor Links Frame)as Post.
refine(YEM en x y bs tx msg fence first Word(conj _(Yxh x y bs tx msg fence first hp top Frame))).
destruct Frame as[Ptr Pt Al Span _ _ Dom Byte Old].
refine(Y7A x y tx msg hp top Ptr Pt(proj1 Span)Dom Byte(marked_links x tx Links)_).
exact(YgPb x y bs pl rows n bo arr tx log builder msg fence first hp Tables(proj1 Post)Ptr Dom Byte(fun a _=>Old a)).
- intros site args Here x body ls rt r y At(Tables&Word)Enter Run Flow.
pose proof(YJ _ _(proj1 M)_ _ At)as C.
destruct(YcN x y get args body ls rt r C(proj2 get_declaration)Enter Run Flow)as[v ->].
pose proof Enter as(vs&_&Lookup&_);pose proof(Yak x _ _ _ _ _ _ _ _ C(proj1 get_declaration)Lookup)as ->.
set(z:=set_locals ls(dec_clock x))in*.
split.
+exact(Yftp input ctxt initial k en fin _ lower site args bs pl rows n bo arr tx log builder msg fence first sender recipient D Root Releases Saved Whole Low Sponge Sender Recipient SenderRange RecipientRange Here x _ ls rt _ y At Tables Enter Run Flow).
+assert(Seen:reached move en account z)by exact(YbD _ _ _ _ _ _ _ _ _ At Here Enter).
assert(Key:exists key,Ya z(strlit "addr")key/\YcG bs key).
{ destruct(YO5 en z sender recipient(proj1 M)Seen Sender Recipient)as[From|To].
- exists sender;auto.
- exists recipient;auto. }
destruct Key as(key&Addr&Range0).
refine(YEM en x y bs tx msg fence first Word(YEM x z y bs tx msg fence first(YtW x z bs tx msg fence first eq_refl eq_refl eq_refl)_)).
exact(conj(YgSi input ctxt initial k z y v lower bs pl rows n bo arr tx log builder msg fence first key D(reached_trans _ _ _ _ _ _ Root Seen)Releases Saved Run(N.le_trans _ _ _ Low(Ya8 _ _ _ _ _ _ _ _ Seen Whole Run))Sponge Addr Range0(Yef x z bs pl rows n bo arr tx log builder msg fence first eq_refl eq_refl eq_refl Tables)) (Y7U input ctxt initial k z y v lower bs pl rows n bo arr tx log builder msg fence first key D(reached_trans _ _ _ _ _ _ Root Seen)Releases Saved Run(N.le_trans _ _ _ Low(Ya8 _ _ _ _ _ _ _ _ Seen Whole Run))Sponge Addr Range0(Yef x z bs pl rows n bo arr tx log builder msg fence first eq_refl eq_refl eq_refl Tables))).
- intros u last rv Seen(Ready&Word)Run.
destruct(YgSu en u last bs pl rows n bo arr tx log builder msg fence first sender recipient rv M Ready Sender Recipient(Range _ SenderRange)(Range _ RecipientRange)Order Buffer Before After Log Cap Seen Run)as(New&Upper).
exact(conj New(YEM en u last bs tx msg fence first Word Upper)).
Qed.
End QbZN.
Module QbZO.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import QBJ QLN QGb QbZC Qf7 Qez Qcj QT Qag QU Qaw Qaa QaW Qah Qa7 Qm2 QaE QwL Qcg Qbg QQ Qa9 Qai Qdh Qaf QsE QJ QN Qat Qdf QG Qay Qby Qa0 QbZN Q96 Qn9 QEj.
Open Scope N_scope.
Local Abbreviation move:= (Yh guestFn_move_ether).
Import Parameters.
Local Opaque evaluate Yi guestAst.
Import extra.
Theorem YgSw input ctxt s0 k lower en v t bs pl rows n bo arr tx log builder msg fence first sender recipient:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start move en ->evaluate(move,en)=(Some(panSem.Return v),t) ->lower<=clock t ->Ybu en bs pl rows n bo arr tx log builder msg fence first ->FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->Ya en(strlit "sender")sender ->Ya en(strlit "recipient")recipient ->YcG bs sender ->YcG bs recipient ->YgH t/\Ybu t bs pl rows n bo arr tx log builder msg fence first/\YNd en t bs tx msg fence first/\YfW en t tx msg/\ (forall p,scratchStart<=w2n p ->YUJ move en p ->memory t p=memory en p).
Proof.
intros D start U P Pro Whole Cut Live Journal Sender Recipient SR RR.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
destruct ProofBatch0087.QsE.journal_entry_checks as(_&_&_&Closed&Good).
destruct(Yfz _ _ _ Closed _ _ _ _(proj1 M)Good move_initialized Pro)as(q&st&Q&Init&Path).
pose proof(Yc3 Yea _ _ _ _(proj1 M)Init Q)as In;rewrite unique_initialized_tail in In;destruct In as[<-|[]].
pose proof(YJ _ _(proj1 M)_ _ Init)as C.
pose proof(proj1 Live)as(h&old&fresh&warm&Ptr&_&Limit&Positive&Tx&Fence&Fits&Bound&B&T&_).
destruct(YA3 input ctxt s0 k st move en bs tx D Init Path B T Positive)as(j&AfterKey&BeforeTx&J).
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
assert(Cell:YC msg 176(msg+n2w 32)%w).
{ unfold YC;rewrite Yo by(pose proof(w2n_lt h);lia);lia. }
destruct(YgSZ input ctxt s0 k en t v lower _ block pl rows n bo arr tx j builder msg fence first sender recipient D Pro Live U P Whole Cut Sponge Sender Recipient SR RR Order Buf Before BeforeTx Log Cap0 Cell)as((Post&_&_&Fields) &Same).
split.
- destruct Post as(hp&_&_&_&H&A&L&BT&TF&FM&MF&FH&_).
exists hp;split;[exact H|split;[change(2701132496<=w2n block)in Sponge;unfold sourceBase;lia|auto]].
- destruct(YgSv input ctxt s0 k en t v lower block pl rows n bo arr tx j builder msg fence first sender recipient D Pro Live U P Whole Cut Sponge Sender Recipient SR RR Order Buf Before BeforeTx Log Cap0)as(Tables&Cov).
split;[exact Tables|split;[exact Cov|]].
split.
2:{ intros p High Witness.
exact(proj2(Yftu input ctxt s0 k en t v lower p block pl rows n bo arr tx j builder msg fence first sender recipient D Pro Live U P Whole Cut Sponge Sender Recipient SR RR Order Buf Before BeforeTx Log Cap0 High Witness)). }
split;[exact Same|intros _;split;apply Fields;cbn[Qa0.tx_rows List.In];tauto].
Qed.
End QbZO.
Module QbZP.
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
Import Qjc QLN QbYy Qb8R QbZ9 QbZO QbWk QDp Qro Qh1 Qez Qas Qcj QT Qag QU Qan QaF Qa7 QQ Qa9 Qac Qai Qaq QJ Qab Qaj QY QN Qdf SiteTracker QG.
Import Qn9 QEj.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation opcode:=(Yh guestFn_op_selfdestruct).
Theorem destruct_move_site input ctxt initial k main start s h site args x body ls rt v z root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let boot:=set_clock k initial in reached QG.entry_call boot main start ->YB QG.entry_call boot lower ->YA QG.entry_call boot lower ->mapped start ->reached main start Yz s ->eval s Yaq=Some(ValWord(n2w 255)) ->Yck s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b s ->Yzm s ev msg bs ->Yal bs tx ->w2n YG<=w2n bs ->lower<=clock(snd(evaluate(main,start))) ->Ybu s bs pl rows n bo arr tx log builder msg fence first ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->reached main start opcode h ->Yj h=Yj s ->lreach opcode h site x ->YN site(strlit "move_ether")args ->QJ.entry_call x(strlit "move_ether")args body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->YgH z/\Ybu z bs pl rows n bo arr tx log builder msg fence first/\YNd x z bs tx msg fence first/\YfW x z tx msg/\ (forall p,scratchStart<=w2n p ->YUJ body(set_locals ls(dec_clock x))p ->memory z p=memory x p).
Proof.
intros D boot Sys U P M Site Fetch B Loc Order Floor Time Init Journal Hit Eq At Here En Call Bound.
pose proof(path_mapped _ _ _ _ M Hit)as Mh.
pose proof(Yef s h bs pl rows n bo arr tx log builder msg fence first(f_equal(@Yx _)Eq)(f_equal(@memaddrs 64 _)Eq)(f_equal(@be 64 _)Eq)Init)as Ih.
destruct(YgSV input ctxt initial k main start h x s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b site args lower D Sys Hit U P Mh Eq(Ygq s s h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b Eq B)Loc Floor Order Time Ih At Here)as(Ix&key&Sender&SR&Recipient&RR& ->).
pose proof(Yaa _ _ _ _ At)as Path.
pose proof(path_mapped _ _ _ _ Mh Path)as Mx.
pose proof(YeX _ _ _ _ _ _ _ _ _ Path Here En)as Into.
assert(Jx:FLOOKUP(globals x)(strlit "journal")=Some(ValWord log)).
{ assert(Keep:keeps_key(strlit "journal")Ydx opcode=true)by(vm_compute;reflexivity).
rewrite(proj2(Yai _ _(proj2(proj1 journal_globals_fixed))_ _ _ _(proj1 Mh)Keep Path)).
exact(eq_trans(f_equal(fun st=>FLOOKUP(globals st)(strlit "journal"))Eq)Journal). }
destruct En as(vs&Read&L&_).
cbn[extra.OPT_MMAP eval]in Read;unfold Ya in Sender,Recipient;rewrite Sender,Recipient in Read.
destruct(FLOOKUP(locals x)(strlit "bal"))as[amount|]eqn:A in Read;[injection Read as<-|discriminate].
assert(Fn:FLOOKUP Yi(strlit "move_ether")=Some([(strlit "sender",One);(strlit "recipient",One);(strlit "amount",Comb[One;One;One;One])],(Yh guestFn_move_ether,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mx),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- _|discriminate L].
lazymatch type of Call with evaluate(_,?st)=_=>set(y:=st)in*end.
pose proof(reached_trans _ _ _ _ _ _ Sys(reached_trans _ _ _ _ _ _ Hit Into))as Visit.
destruct(YgSw input ctxt initial k lower y v z bs pl rows n bo arr tx log builder msg fence first key(ev+n2w 240)%w D U P Visit Call Bound(Yef x y bs pl rows n bo arr tx log builder msg fence first eq_refl eq_refl eq_refl Ix)Jx eq_refl eq_refl SR RR)as(Range&Tables&Cov&Records&High).
exact(conj Range(conj Tables(conj(YEM x y z bs tx msg fence first(YtW x y bs tx msg fence first eq_refl eq_refl eq_refl)Cov) (conj(Yho x y z tx msg(YgV x y tx msg eq_refl)Records)High)))).
Qed.
Theorem YgSx input ctxt initial k main start s t root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let boot:=set_clock k initial in reached QG.entry_call boot main start ->YB QG.entry_call boot lower ->YA QG.entry_call boot lower ->mapped start ->reached main start Yz s ->eval s Yaq=Some(ValWord(n2w 255)) ->Yck s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b s ->Yzm s ev msg bs ->Yal bs tx ->w2n YG<=w2n bs ->lower<=clock(snd(evaluate(main,start))) ->Ybu s bs pl rows n bo arr tx log builder msg fence first ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) -> (forall h site f args x body ls rt v z,reached main start opcode h ->Yj h=Yj s ->List.In f(List.map strlit["emit_transfer_log";"htab_set"]) ->lreach opcode h site x ->YN site f args ->YgH x ->YfW s x tx msg ->QJ.entry_call x f args body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->YgH z/\YfW s z tx msg) ->evaluate(Yz,s)=(None,t) ->YfW s t tx msg.
Proof.
intros D boot Sys U P M Site Fetch B Loc Order Floor Time Init Journal Writers Run.
refine(YgS8 input ctxt initial k main start s t root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower D Sys U P M Site Fetch B Loc Order Floor Time _ Run).
intros h site f args x body ls rt v z Hit Eq[<-|Other]At Here Hx Rx En Call Bound.
2:{ exact(Writers h site f args x body ls rt v z Hit Eq Other At Here Hx Rx En Call Bound). }
destruct(destruct_move_site input ctxt initial k main start s h site args x body ls rt v z root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower D Sys U P M Site Fetch B Loc Order Floor Time Init Journal Hit Eq At Here En Call Bound)as(Range&_&_&Records&_).
exact(conj Range(Yho s x z tx msg Rx Records)).
Qed.
Theorem YgSy input ctxt initial k main start s t base address lo kb root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first a b lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let boot:=set_clock k initial in reached QG.entry_call boot main start ->YB QG.entry_call boot lower ->YA QG.entry_call boot lower ->mapped start ->reached main start Yz s ->eval s Yaq=Some(ValWord(n2w 255)) ->Yck s root stack ev rec tail l bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first a b s ->Yzm s ev msg bs ->Yal bs tx ->w2n YG<=w2n bs ->lower<=clock(snd(evaluate(main,start))) ->storage_layout base s bs pl rows n bo arr tx log buf address msg fence first lo kb ->Ysd msg tx s ->Ygm s tx -> (forall h site f args x body ls rt v z,reached main start opcode h ->Yj h=Yj s ->List.In f(List.map strlit["emit_transfer_log";"htab_set"]) ->lreach opcode h site x ->YN site f args ->YgH x ->YfW s x tx msg ->QJ.entry_call x f args body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->YgH z/\YfW s z tx msg) ->evaluate(Yz,s)=(None,t) ->YfW s t tx msg.
Proof.
intros D boot Sys U P M Site Fetch B Loc Order Floor Time Layout Orders Links.
destruct(YfyT base s bs pl rows n bo arr tx log buf address msg fence first lo kb Layout(proj1(proj2(proj2(proj2 B))))Orders Links)as(Init&Journal).
exact(YgSx input ctxt initial k main start s t root stack ev rec tail l bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first a b lower D Sys U P M Site Fetch B Loc Order Floor Time Init Journal).
Qed.
End QbZP.
Module QbZQ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import extra.
Import QLN QAV QbXF Qh1 Qpa Qcj QT Qag Qav Qck Qv8 Qao QaG Qah Qch QbI Qc7 QQ Qfe QB6 Qac Qfj Qaq QJ QY QN SiteTracker QG Qae QcN Qad.
Open Scope N_scope.
Local Abbreviation emitter:=(Yh guestFn_emit_transfer_log).
Local Opaque evaluate Yi guestAst.
Local Abbreviation opcode:=(Yh guestFn_op_selfdestruct).
Local Definition emit_site(q:prog 64):=match q with|Call _ f _|DecCall _ _ f _ _=>bool_decide(f=strlit "emit_transfer_log")|_=>false end.
Local Example heap_checks:forallb(YaF emit_site Qc7.writer_family)(functions guestAst)=true/\ check_marks[]opcode=true/\Yg5 opcode=true/\excludes_site YmH YmR opcode=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma YgSz {F}(h x:state 64 F)hp q args:mapped h ->Yn h hp ->w2n hp<=w2n Yy ->lreach opcode h q x ->YN q(strlit "emit_transfer_log")args ->forall stop,Yn x stop ->w2n hp<=w2n stop.
Proof.
intros M H Hi Trail Here stop Stop.
destruct heap_checks as(Table&Marks&Pure&NoInit).
assert(NoReset:forall p y argv,reached opcode h p y ->YN p(strlit "mem_init")argv ->False).
{ intros p y argv Visit In;pose proof(YaU _ _(proj1 permanent_sponge_checks)_ _ _ _(proj1 M)NoInit Visit)as Off.
destruct p;cbn[YN]in In;try contradiction;destruct In as[->_];discriminate Off. }
assert(Mark:emit_site q=true)by(destruct q;cbn[YN]in Here;try contradiction;destruct Here as[->_];reflexivity).
destruct(YnQ opcode h(w2n hp)(proj1 M)NoReset emit_site Table Marks Pure(ex_intro _ hp(conj H(conj(N.le_refl _)Hi)))q x(Yaa _ _ _ _ Trail)Mark)as(u&Ptr&Bound).
rewrite(Ydf x u stop Ptr Stop);exact(proj1 Bound).
Qed.
Lemma YgT0 input ctxt s0 k h x z hp ev tx msg q args body ls rt v:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start opcode h ->YH ev ->YF h ev ->Yn h hp ->w2n hp<=w2n Yy ->w2n msg+176<=w2n hp ->w2n tx+72<=w2n hp ->lreach opcode h q x ->YN q(strlit "emit_transfer_log")args ->YgH x ->Yjl x ev(fun p=>record_word x tx msg p \/p=(ev+n2w 88)%w) ->QJ.entry_call x(strlit "emit_transfer_log")args body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->YgH z/\YfW x z tx msg.
Proof.
intros D start Root Fr Ev H Max Msg Tx Trail Here Range Layout En Call.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M Root)as Mh.
pose proof(Yaa _ _ _ _ Trail)as At.
pose proof(path_mapped _ _ _ _ Mh At)as Mx.
pose proof(YeX _ _ _ _ _ _ _ _ _ At Here En)as Into.
pose proof(eq_trans(proj2(Yai _ _(proj1 active_writer_table)_ _ _ _(proj1 Mh)Yv8 At))Ev)as Ex.
pose proof(YgSz h x hp q args Mh H Max Trail Here)as Floor.
destruct En as(vs&_&L&_).
assert(Fn:FLOOKUP Yi(strlit "emit_transfer_log")=Some([(strlit "sender",One);(strlit "recipient",One);(strlit "amount",Comb[One;One;One;One])],(emitter,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mx),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- _|discriminate L].
lazymatch type of Call with evaluate(_,?st)=_=>set(y:=st)in*end.
assert(Fit:forall top,Yn y top ->w2n msg+176<=w2n top/\w2n tx+72<=w2n top).
{ intros top Ptr;specialize(Floor top Ptr);lia. }
assert(Back:forall p,record_word y tx msg p ->record_word x tx msg p).
{ intros p[A|(spec&Kind& [Slot|(top&r&base&len&Hp&Slot&Tr&Seg&Cell)])].
- now left.
- right;exists spec;auto.
- right;exists spec;split;[exact Kind|right].
exists top,r,base,len;exact(conj Hp(conj Slot(conj(Yij y x top r eq_refl eq_refl eq_refl Tr)(conj Seg Cell)))). }
assert(Ly:Yjl y ev(fun p=>record_word y tx msg p \/p=(ev+n2w 88)%w)).
{ destruct Layout as(l&data&n&cap&Slot&Vec&Low&Gap&Pos&Size&End&Clear).
exists l,data,n,cap;refine(conj Slot(conj Vec(conj Low(conj Gap(conj Pos(conj Size(conj End _))))))).
intros p[W|R];apply Clear;auto. }
destruct(YgMy input ctxt s0 k y z ev tx msg v D M(reached_trans _ _ _ _ _ _ Root Into)Fr Ex Range Fit Ly Call)as(Post&Keep).
exact(conj Post(Yho x y z tx msg(YgV x y tx msg eq_refl)Keep)).
Qed.
End QbZQ.
Module QbZR.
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
Import QbYC QbY9 QbY8 QT Qav Qch QbI QQ Qfe Qfj Qab Qcv QN Qdf Qae.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation opcode:=(Yh guestFn_op_selfdestruct).
Local Abbreviation warm:=(Yh guestFn_warm_address).
Local Abbreviation alive:=(Yh guestFn_is_account_alive).
Local Example checks:forall p,p=warm \/p=alive ->check_marks[]p=true/\Yg5 p=true/\excludes_site YmH YmR p=true.
Proof. intros p[->| ->];vm_compute;repeat split;reflexivity. Qed.
Lemma YgT1(x y z:S)p v bs pl rows n bo arr tx log builder msg fence first:p=warm \/p=alive ->mapped x ->Yj y=Yj x ->Ybu x bs pl rows n bo arr tx log builder msg fence first ->evaluate(p,y)=(Some(panSem.Return v),z) ->YgPX y z tx msg ->covered_step x z tx msg.
Proof.
intros Name M E((hp&_&_&_&H&_&Hi&_) &_&_&Links)Run Fr.
destruct(checks p Name)as(Marks&Pure&No).
assert(C:code y=Yi)by(change(code(Yj y)=Yi);rewrite E;exact(proj1 M)).
assert(Ptr:Yn y hp)by(change(Yn(Yj y)hp);rewrite E;exact H).
destruct(Yh2 p y z(w2n hp)v C Marks Pure No(ex_intro _ hp(conj Ptr(conj(N.le_refl _)Hi)))Run)as(top&Pt&Le&_).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
exact(Y7A x z tx msg hp top H Pt Le(eq_trans Dom(f_equal(@memaddrs 64 _)E))(eq_trans Byte(f_equal(@be 64 _)E)) (marked_links x tx Links)(YgPY x y z tx msg(YgPZ x y tx msg E)Fr)).
Qed.
End QbZR.
Module QbZS.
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
Import QbYC QbY9 QbZ1 QbYz QbY8 QT Qao QaG QQ Qaq QJ Qaj QN Qdf SiteTracker QaM Qae.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation opcode:=(Yh guestFn_op_selfdestruct).
Lemma YgT2(h x:S)ev bs pl rows n bo arr tx log builder msg fence first addr:let R:=fun s=>Ybu s bs pl rows n bo arr tx log builder msg fence first in mapped h ->YF h ev ->YH ev ->R h ->(w2n addr+8<=w2n ev \/addr=(ev+n2w 88)%w \/addr=(ev+n2w 136)%w) -> (forall q u f argv p ls rt z v,lreach opcode h q u ->YN q f argv ->List.In f YgSG ->QJ.entry_call u f argv p ls rt ->evaluate(p,set_locals ls(dec_clock u))=(Some(panSem.Return v),z) ->R u ->R z/\covered_step u z tx msg/\memory z addr=memory u addr) ->caller_path emit_mark YgSH x opcode h ->R x/\covered_step h x tx msg/\memory x addr=memory h addr.
Proof.
intros R M Ev Fr I Place Writers At.
set(P:=fun u:S=>R u/\covered_step h u tx msg/\memory u addr=memory h addr).
refine(YgSI h x ev P M Ev Fr(conj I(conj(YOi h h tx msg eq_refl eq_refl eq_refl)eq_refl))_ _ _ At).
- intros s t E(T&A&Word).
pose proof(f_equal(@Yx _)E:Yx t=Yx s)as Data.
pose proof(f_equal(@memaddrs 64 _)E:memaddrs t=memaddrs s)as Dom.
pose proof(f_equal(@be 64 _)E:be t=be s)as Byte.
exact(conj(Yef s t _ _ _ _ _ _ _ _ _ _ _ _ Data Dom Byte T) (conj(YHg h s t tx msg A(YOi s t tx msg Data Dom Byte)) (eq_trans(f_equal(fun d=>fst d addr)Data)Word))).
- intros s t Op Keep(T&A&Word).
pose proof(YgSD s t bs pl rows n bo arr tx log builder msg fence first Op T)as Post.
split;[exact Post|split;[|exact(eq_trans(Keep addr Place)Word)]].
destruct Op as(G&D&B&W).
destruct T as(Tables&_&_&Links).
pose proof Tables as(hp&_&_&_&H&_&Hi&_).
assert(Stop:Yn t hp)by(unfold Yn;now rewrite G).
refine(YHg h s t tx msg A(Y7A s t tx msg hp hp H Stop(N.le_refl _)D B(marked_links s tx Links)_)).
exact(YgPb s t bs pl rows n bo arr tx log builder msg fence first hp Tables(proj1 Post)H D B(fun a _ E=>W a(N.le_trans _ _ _ E Hi))).
- intros q u f argv p ls rt z v Hit H Name En Run(T&A&Word).
destruct(Writers q u f argv p ls rt z v Hit H Name En Run T)as(Post&Cov&Keep).
exact(conj Post(conj(YHg h u z tx msg A Cov) (eq_trans Keep Word))).
Qed.
End QbZS.
Module QbZT.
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
Import Qbc QbZD QT QU Qan Qah QSQ QQ QbM QtS Qn9 Qb9j Qac Qai QJ QY Q3H QaK QQ8 QN QG.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Theorem YgT3 input ctxt initial k en t ret lower bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let start:=set_clock k initial in reached QG.entry_call start(Yh guestFn_is_account_alive)en ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->evaluate(Yh guestFn_is_account_alive,en)=(Some(panSem.Return ret),t) ->lower<=clock t ->w2n YG<=w2n bs ->forall key,account_key_phase true en tx key ->Yfn en bs key ->Ya en(strlit "addr")key ->Yam en bs pl rows n bo arr tx log builder msg fence first ->YgSa bs pl rows n bo arr tx log builder msg fence first en t.
Proof.
intros D start Visit U P Run Time Sponge key Kp Kb Addr RM.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst initial D)|exact(YQ guestAst _ initial D)]).
pose proof(path_mapped _ _ _ _ M Visit)as Me.
pose proof Run as Whole.
rewrite evaluate_eqn in Run;cbn[Yh body guestFn_is_account_alive evaluate_body]in Run.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A in Run;[|discriminate Run].
destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:L in Run;[|discriminate Run].
destruct(clock en=?0)eqn:Tick in Run;[discriminate Run|apply N.eqb_neq in Tick].
rewrite fix_clock_evaluate in Run.
assert(Enter:QJ.entry_call en(strlit "get_account_optional")[Var Local(strlit "addr")]b ls rt)by(exists vs;auto).
cbn[extra.OPT_MMAP eval]in A;rewrite Addr in A;injection A as<-.
assert(Fn:FLOOKUP Yi(strlit "get_account_optional")=Some([(strlit "addr",One)],(Yh guestFn_get_account_optional,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Me),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Enter with QJ.entry_call _ _ _ _ ?bindings _=>set(x:=set_locals bindings(dec_clock en))in Run end.
assert(At:reached(Yh guestFn_is_account_alive)en(Yh guestFn_get_account_optional)x)by(eapply reached_child;[apply reached_root|cbn[Yh body guestFn_is_account_alive];econstructor;exact Enter]).
lazymatch type of Run with context[evaluate(?b,x)]=>change b with(Yh guestFn_get_account_optional)in Run end.
destruct(evaluate(Yh guestFn_get_account_optional,x))as[[r|]y]eqn:B in Run;[destruct r|];try discriminate Run.
destruct(_&&_)%bool in Run;[|discriminate Run].
assert(Mid:YgSa bs pl rows n bo arr tx log builder msg fence first en y).
{ pose proof(YgSb bs pl rows n bo arr tx log builder msg fence first en x RM eq_refl)as Ex.
refine(YgSc bs pl rows n bo arr tx log builder msg fence first en x y Ex _).
refine(YgSg bs pl rows n bo arr tx log builder msg fence first(Yh guestFn_is_account_alive)en Me _ x y key _ At(proj1 Ex) (account_key_phase_frame true en x tx key eq_refl Kp) (YiX en x bs key eq_refl Kb)eq_refl B).
intros xx yy rv AtW Rm Read.
pose proof(QY.reached_trans _ _ _ _ _ _ Visit AtW)as Where.
destruct(indexed_witness_nibble_order input ctxt initial k xx D Where)as(bs' &nib&Found&Nib&Before).
pose proof Rm as(hp&old&fresh&warm&H&Al&Hi&BsTx&TxF&Fence&Msg&First&Bs&_).
rewrite Bs in Found;injection Found as<-.
pose proof(Ya8 _ _ _ _ _ _ _ _ AtW Whole Read)as Tl.
destruct(Yyh input ctxt initial k xx yy lower bs hp nib rv D Where U P ltac:(lia)H Al ltac:(lia)Sponge Nib Before Read)as(next&Hn&Aln&Span&BG&TG&Dom&Be&Keep).
exact(YgSd bs pl rows n bo arr tx log builder msg fence first xx yy hp Rm(YXr input ctxt initial k xx yy lower bs pl rows n bo arr tx log builder msg fence first nib rv D Where U P ltac:(lia)Rm Sponge Nib Before Read)H Dom Be Keep).
}
lazymatch type of Run with context[evaluate(?q,?st)]=>set(u:=st)in Run;set(tail:=q)in Run end.
destruct(evaluate(tail,u))as[result last]eqn:Rest in Run;injection Run as -> <-.
pose proof(YI _ _ _ _ B Me)as My.
assert(Check:arithmetic_read_only(arithmetic_reader 12)tail=true)by(vm_compute;reflexivity).
pose proof(YdD _(Yb3 12)_ Check u last _(proj1 My)Rest)as Data.
destruct(evaluate_invariants _ _ _ _ Rest)as(Dom&_&Byte&_).
refine(YgSc bs pl rows n bo arr tx log builder msg fence first en y _ Mid _).
pose proof(proj1 Mid)as(hp&_&_&_&Hp&_).
pose proof(YTo y last bs pl rows n bo arr tx log builder msg fence first(proj1 Mid)Data Dom Byte)as Tlast.
lazymatch goal with|- YgSa _ _ _ _ _ _ _ _ _ _ _ _ _ ?fin=>refine(YgSc bs pl rows n bo arr tx log builder msg fence first y last fin _(YgSb bs pl rows n bo arr tx log builder msg fence first last fin Tlast eq_refl))end.
refine(YgSd bs pl rows n bo arr tx log builder msg fence first y _ hp(proj1 Mid)Tlast Hp Dom Byte _).
intros loc _ _;exact(f_equal(fun d=>fst d loc)Data).
Qed.
End QbZT.
Module QbZU.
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
Import Qjc QbY8 QbYA QGz QbYP Qas QZ QT QU QVM Qcl Qaa Qgo QQ Qbz QkQ QN Qau QbHx Qay QaT QbC Qad.
Open Scope N_scope.
Import ListNotations.
Local Opaque Yi guestAst evaluate.
Import extra.
Import alignment.
Lemma YgT4 {F}(s t o:state 64 F)root stack ev rec tail l bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qas.builder_region)msg fence first a b rv:mapped s ->Yck o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b s ->Ya s(strlit "addr")(ev+n2w 240)%w ->evaluate(Yh guestFn_warm_address,s)=(Some(panSem.Return rv),t) ->Yd7 t bs pl rows n bo arr tx log builder msg fence first/\YgPX s t tx msg/\ (forall x,w2n Yy<=w2n x ->memory t x=memory s x).
Proof.
intros M(N&Ix&LF&LH)Addr E.
destruct(YaL _ _ _ N)as((Fr&_&_) &_).
pose proof Fr as(Pf&Rf&_);change scratchEnd with 2965299200 in Rf.
assert(Off:w2n(ev+n2w 240)%w=w2n ev+240)by(apply Yo;change(dimword 64)with 18446744073709551616;lia).
assert(Hi:w2n Yy<=w2n(ev+n2w 240)%w)by(rewrite Off;change(w2n Yy)with scratchStart;lia).
assert(Fit:w2n(ev+n2w 240)%w+20<=dimword 64)by(rewrite Off;change(dimword 64)with 18446744073709551616;lia).
pose proof LF as((Act&_) &RM& (fl&Rows) &Links).
pose proof RM as(hp&old&fresh&warm&Lay).
pose proof Lay as(Hp&Al&Lim&_).
pose proof(YyQ s bs tx hp msg fence first _ ev fl a b RM Hp Rows(proj1 Links)(proj2 Links))as Rows'.
pose proof Rows' as(TA&_&Bytes&_&Row&_&_).
assert(S168:Yl s ev 168=Word(Yq a))by(rewrite TA;apply Ybt).
assert(S152:Yl s msg 152=Word(Yq a))by(rewrite TA,(proj1 Links);apply Ybt).
pose proof(proj2(proj2(proj1 LH)))as Idx.
destruct(YfeE s t o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a hp(ev+n2w 240)%w rv N Fr Ix RM M Act S168 S152 Row Hp Al Lim Bytes Hi Fit Addr Idx E)as(_&Post&It).
pose proof(Yfep s t ev bs pl rows n bo arr tx log builder msg fence first(YD bs)a _ rv Fr RM(proj1(proj2(proj1 LH)))M Act S168 S152 Addr E)as Cache.
refine(conj(conj Post(conj Cache It))(conj _(warm_address_above s t ev a hp _ rv Fr M Act S168 Row Hp Lim Addr E))).
destruct(YgQK s t ev a _ rv Fr M Act S168 Addr E)as[Frame|(entry&fin&ret&Start&End&T&K&V&SetCall)].
- exact(YgPZ s t tx msg Frame).
- pose proof Lay as(_&_&_&_&_&_&_&_&_&_&_&_&Warm&_).
destruct(Ybq _ _ _ _(Build_record_table 152 20 24 4)Warm(or_introl eq_refl))as(pre&item&rest&Eq& ((_&Slot) &_)).
change(Yl s msg 152=Word(Yq item))in Slot.
rewrite S152 in Slot;injection Slot as Same.
rewrite Same in T.
refine(YgPd s t entry fin bs pl rows n bo arr tx log builder msg fence first hp old fresh warm item _ _ ret Lay Post _ M Start End T K V SetCall).
right;left;rewrite Eq;apply in_elt.
Qed.
End QbZU.
Module QbZV.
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
Import QjI Qbw Qbc QT QU Qah QQ QbM Qn9 Qdc Qac Qaf QRr QJ QgT QhJ QY QaK QN QtL QG.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Theorem YgT5 input ctxt s0 k s t ret addr bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_get_account)s ->Yam s bs pl rows n bo arr tx log builder msg fence first ->forall key,account_key_phase true s tx key ->Ya s(strlit "addr")key ->scratchStart<=w2n addr ->YUJ(Yh guestFn_get_account)s addr ->evaluate(Yh guestFn_get_account,s)=(Some(panSem.Return ret),t) ->memory t addr=memory s addr.
Proof.
intros D start Root R key Kp Ka Floor Witness Run.
assert(Map:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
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
pose proof(account_key_phase_frame true s en tx key eq_refl Kp)as Phase.
assert(Key:Ya en(strlit "addr")key)by(unfold Ya,en;cbn[set_locals locals];exact Lm).
assert(Ren:Yam en bs pl rows n bo arr tx log builder msg fence first)by exact(Ycs s en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl R).
pose proof(QY.reached_trans _ _ _ _ _ _ Root Visit)as Ven.
rewrite(HighK addr Floor).
exact(Yf3e(Yh guestFn_get_account)s en mid key v addr bs pl rows n bo arr tx log builder msg fence first(path_mapped _ _ _ _ Map Root)Visit Ren Phase Key Floor Witness Get).
Qed.
Lemma YgT6 {F}(en t:state 64 F)ret a key bs pl rows n bo arr tx log builder msg fence first:mapped en ->Yam en bs pl rows n bo arr tx log builder msg fence first ->account_key_phase true en tx key ->Ya en(strlit "addr")key ->scratchStart<=w2n a ->YUJ(Yh guestFn_is_account_alive)en a ->evaluate(Yh guestFn_is_account_alive,en)=(Some(panSem.Return ret),t) ->memory t a=memory en a.
Proof.
intros Me RM Kp Addr High Witness Run.
rewrite evaluate_eqn in Run;cbn[Yh body guestFn_is_account_alive evaluate_body]in Run.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A in Run;[|discriminate Run].
destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:L in Run;[|discriminate Run].
destruct(clock en=?0)eqn:Tick in Run;[discriminate Run|apply N.eqb_neq in Tick].
rewrite fix_clock_evaluate in Run.
assert(Enter:QJ.entry_call en(strlit "get_account_optional")[Var Local(strlit "addr")]b ls rt)by(exists vs;auto).
cbn[extra.OPT_MMAP eval]in A;rewrite Addr in A;injection A as<-.
assert(Fn:FLOOKUP Yi(strlit "get_account_optional")=Some([(strlit "addr",One)],(Yh guestFn_get_account_optional,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Me),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Enter with QJ.entry_call _ _ _ _ ?bindings _=>set(x:=set_locals bindings(dec_clock en))in Run end.
assert(At:reached(Yh guestFn_is_account_alive)en(Yh guestFn_get_account_optional)x)by(eapply reached_child;[apply reached_root|cbn[Yh body guestFn_is_account_alive];econstructor;exact Enter]).
lazymatch type of Run with context[evaluate(?b,x)]=>change b with(Yh guestFn_get_account_optional)in Run end.
destruct(evaluate(Yh guestFn_get_account_optional,x))as[[r|]y]eqn:B in Run;[destruct r|];try discriminate Run.
destruct(_&&_)%bool in Run;[|discriminate Run].
assert(Mid:memory y a=memory en a).
{ exact(Yf3e(Yh guestFn_is_account_alive)en x y key _ a bs pl rows n bo arr tx log builder msg fence first Me At(Ycs en x _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM) (account_key_phase_frame true en x tx key eq_refl Kp)eq_refl High Witness B). }
lazymatch type of Run with context[evaluate(?q,?st)]=>set(u:=st)in Run;set(tail:=q)in Run end.
destruct(evaluate(tail,u))as[result last]eqn:Rest in Run;injection Run as -> <-.
pose proof(YI _ _ _ _ B Me)as My.
assert(Check:arithmetic_read_only(arithmetic_reader 12)tail=true)by(vm_compute;reflexivity).
pose proof(YdD _(Yb3 12)_ Check u last _(proj1 My)Rest)as Data.
exact(eq_trans(f_equal(fun d=>fst d a)Data)Mid).
Qed.
End QbZV.
Module QbZW.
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
Import QjI Qjc Q0e QbZR QbZE QbZS QbY9 QbYx QbZP QbYR QbZ7 QbZ8 QbWk QbZT QbZU Qh1 Qey QT QU Qan QaF Qaa Qm2 Qgo QQ QbM Qa9 Qbz Qac Qai Qaq QJ Qab Qaj QY QN Qdf SiteTracker QG Qad.
Import QbYJ QbZV QbZ1 QaM.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation opcode:=(Yh guestFn_op_selfdestruct).
Theorem YgT7 input ctxt initial k main start(h x o:S)root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let boot:=set_clock k initial in reached QG.entry_call boot main start ->reached main start opcode h ->YB QG.entry_call boot lower ->YA QG.entry_call boot lower ->mapped start ->reached main start Yz o ->eval o Yaq=Some(ValWord(n2w 255)) ->Yj h=Yj o ->Yck o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b o ->Yzm o ev msg bs ->w2n YG<=w2n bs ->Yal bs tx ->lower<=clock(snd(evaluate(main,start))) ->Ybu o bs pl rows n bo arr tx log builder msg fence first ->FLOOKUP(globals o)(strlit "journal")=Some(ValWord log) ->caller_path emit_mark YgSH x opcode h ->forall addr,YgQ1 ev rec l addr ->Ybu x bs pl rows n bo arr tx log builder msg fence first/\covered_step o x tx msg/\memory x addr=memory o addr.
Proof.
intros D boot Sys Hit U P Map Site Fetch Eq Bo Loc Floor Order Time Io Journal At addr Watch.
destruct(YgQ2 input ctxt initial k main start h o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower D Sys Hit U P Site Eq Bo Time addr Watch)as(High&Place&Witness).
pose proof(path_mapped _ _ _ _ Map Hit)as M.
pose proof(Ygq o o h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b Eq Bo)as B.
pose proof(Yef o h bs pl rows n bo arr tx log builder msg fence first(f_equal(@Yx _)Eq)(f_equal(@memaddrs 64 _)Eq)(f_equal(@be 64 _)Eq)Io)as Init.
pose proof(reached_trans _ _ _ _ _ _ Sys Hit)as Visit.
destruct(YaL _ _ _(proj1 B))as((Fr&_) &_).
assert(Sep:YcG bs(ev+n2w 240)%w).
{ destruct Fr as(Pf&Rf&_).
change scratchEnd with 2965299200 in Rf.
assert(Off:w2n(ev+n2w 240)%w=w2n ev+240)by(apply Yo;change(dimword 64)with 18446744073709551616;lia).
assert(Hi:w2n Yy<=w2n(ev+n2w 240)%w)by(rewrite Off;change(w2n Yy)with scratchStart;lia).
assert(Fit:w2n(ev+n2w 240)%w+20<=dimword 64)by(rewrite Off;change(dimword 64)with 18446744073709551616;lia).
exact(or_intror(conj Hi Fit)). }
assert(Early:forall q u,lreach opcode h q u ->lower<=clock u).
{ intros q u Trail.
pose proof(reached_trans _ _ _ _ _ _ Hit(Yaa _ _ _ _ Trail))as T.
destruct(evaluate(main,start))as[r last]eqn:R;cbn in Time.
destruct(evaluate(q,u))as[v z]eqn:E.
exact(N.le_trans _ _ _ Time(N.le_trans _ _ _(Ya8 _ _ _ _ _ _ _ _ T R E)(evaluate_clock _ _ _ _ E))). }
enough(Both:Ybu x bs pl rows n bo arr tx log builder msg fence first/\covered_step h x tx msg/\memory x addr=memory h addr).
{ destruct Both as(Rx&Cov&Kept);split;[exact Rx|split].
- exact(YHg o h x tx msg(YOi o h tx msg(f_equal(@Yx _)Eq) (f_equal(@memaddrs 64 _)Eq)(f_equal(@be 64 _)Eq))Cov).
- exact(eq_trans Kept(f_equal(fun u:S=>memory u addr)Eq)). }
refine(YgT2 h x ev bs pl rows n bo arr tx log builder msg fence first addr M(proj1(proj1(proj1(proj2(proj2 B)))))Fr Init Place _ At).
clear At x.
intros site x f args body ls rt z v At Here Name En Call Tables.
pose proof(Yaa _ _ _ _ At)as Atx.
pose proof(path_mapped _ _ _ _ M Atx)as Mx.
pose proof(YeX _ _ _ _ _ _ _ _ _ Atx Here En)as Into.
assert(Bound:lower<=clock z).
{ destruct(evaluate(main,start))as[r last]eqn:R.
exact(N.le_trans _ _ _ Time(Ya8 _ _ _ _ _ _ _ _(reached_trans _ _ _ _ _ _ Hit Into)R Call)). }
pose proof(Witness _ _ _ _ Into Call Bound)as Safe.
destruct Name as[<-|Name].
{ destruct(destruct_move_site input ctxt initial k main start o h site args x body ls rt v z root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower D Sys U P Map Site Fetch Bo Loc Order Floor Time Io Journal Hit Eq At Here En Call Bound)as(_&T&Cov&_&Keep).
exact(conj T(conj(proj1 Cov) (Keep addr High Safe))). }
destruct Name as[<-|[<-|[<-|[]]]].
- destruct(destruct_warm_site h x o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b site args M B At Here)as(Bx&Addr& ->).
split;[exact(YgST x o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b body ls rt v z Mx Bx Floor Addr En Call Tables)|].
destruct En as(vs&Read&L&_).
cbn[extra.OPT_MMAP eval]in Read;unfold Ya in Addr;rewrite Addr in Read;injection Read as<-.
assert(Fn:FLOOKUP Yi(strlit "warm_address")=Some([(strlit "addr",One)],(Yh guestFn_warm_address,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mx),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- _|discriminate L].
lazymatch type of Call with evaluate(_,?st)=_=>set(y:=st)in*end.
destruct(YgT4 y z o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b v Mx(Ygq o x y root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b eq_refl Bx)eq_refl Call)as(_&Frame&Keep).
split;[|exact(Keep addr High)].
exact(YgT1 x y z _ v bs pl rows n bo arr tx log builder msg fence first(or_introl eq_refl)Mx eq_refl Tables Call Frame).
- destruct(YVj h x o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b site args M B Floor At Here)as(_&Addr& ->).
destruct En as(vs&Read&L&_).
cbn[extra.OPT_MMAP eval]in Read;unfold Ya in Addr;rewrite Addr in Read;injection Read as<-.
assert(Fn:FLOOKUP Yi(strlit "is_account_alive")=Some([(strlit "addr",One)],(Yh guestFn_is_account_alive,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mx),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- _|discriminate L].
lazymatch type of Call with evaluate(_,?st)=_=>set(y:=st)in*end.
split.
+exact(YgSQ input ctxt initial k y z v lower bs pl rows n bo arr tx log builder msg fence first D(reached_trans _ _ _ _ _ _ Visit Into)U P Call Bound Floor _ Sep eq_refl(Yef x y bs pl rows n bo arr tx log builder msg fence first eq_refl eq_refl eq_refl Tables)).
+pose proof(Yef x y bs pl rows n bo arr tx log builder msg fence first eq_refl eq_refl eq_refl Tables)as Ty.
assert(Mode:Yem y bs tx(ev+n2w 240)%w).
{ destruct Sep as[Low|Hi];[exact(transfer_low_key y bs pl rows n bo arr tx log builder msg fence first _(proj1 Ty) (proj1(proj2 Ty))Low)|now left]. }
destruct(Ygr y bs tx _(proj1(proj2 Ty))Mode)as(Tx&Bl).
destruct(YgT3 input ctxt initial k y z v lower bs pl rows n bo arr tx log builder msg fence first D(reached_trans _ _ _ _ _ _ Visit Into)U P Call Bound Floor _ Tx Bl eq_refl(proj1 Ty))as(_&Frame).
split;[|exact(YgT6 y z v addr _ bs pl rows n bo arr tx log builder msg fence first Mx(proj1 Ty)Tx eq_refl High Safe Call)].
exact(YgT1 x y z _ v bs pl rows n bo arr tx log builder msg fence first(or_intror eq_refl)Mx eq_refl Tables Call Frame).
- destruct(YgRy input ctxt initial k h x o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b site args _ lower D Visit U P M Eq B Loc Floor Order At Here(or_introl eq_refl) (Early _ _ At))as(y&key&_&_&Addr&Orig&Key&_&Next).
assert(Ax:Ya x(strlit "originator")key).
{ unfold Ya;rewrite(Yjq(strlit "originator")Y5z y site x ltac:(vm_compute;reflexivity)Next);exact Orig. }
assert(Args:args=[Var Local(strlit "originator")]).
{ pose proof(Yf2 _ _ _ _ _ _ At Here)as Arg;destruct Arg as[<-|[<-|[]]];reflexivity. }
subst args.
split.
+exact(YgSU input ctxt initial k x z key lower bs pl rows n bo arr tx log builder msg fence first site body ls rt v D(reached_trans _ _ _ _ _ _ Visit Atx)Here U P Mx Tables Ax Key Floor En Call Bound).
+destruct En as(vs&Read&L&_).
cbn[extra.OPT_MMAP eval]in Read;unfold Ya in Ax;rewrite Ax in Read;injection Read as<-.
assert(Fn:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mx),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- _|discriminate L].
lazymatch type of Call with evaluate(_,?st)=_=>set(c:=st)in*end.
split.
2:{ pose proof(Yef x c bs pl rows n bo arr tx log builder msg fence first eq_refl eq_refl eq_refl Tables)as Tc.
assert(Mode:Yem c bs tx key).
{ destruct Key as[Low|Hi];[exact(transfer_low_key c bs pl rows n bo arr tx log builder msg fence first _(proj1 Tc) (proj1(proj2 Tc))Low)|now left]. }
destruct(Ygr c bs tx _(proj1(proj2 Tc))Mode)as(Tx&Bl).
exact(YgT5 input ctxt initial k c z v addr bs pl rows n bo arr tx log builder msg fence first D(reached_trans _ _ _ _ _ _ Visit Into) (proj1 Tc)key Tx eq_refl High Safe Call). }
refine(YHg x c z tx msg(YOi x c tx msg eq_refl eq_refl eq_refl)_).
exact(YgSi input ctxt initial k c z v lower bs pl rows n bo arr tx log builder msg fence first key D(reached_trans _ _ _ _ _ _ Visit Into)U P Call Bound Floor eq_refl Key(Yef x c bs pl rows n bo arr tx log builder msg fence first eq_refl eq_refl eq_refl Tables)).
Qed.
Theorem YgT8 input ctxt initial k main start(h x o:S)root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b site args lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let boot:=set_clock k initial in reached QG.entry_call boot main start ->reached main start opcode h ->YB QG.entry_call boot lower ->YA QG.entry_call boot lower ->mapped start ->reached main start Yz o ->eval o Yaq=Some(ValWord(n2w 255)) ->Yj h=Yj o ->Yck o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b o ->Yzm o ev msg bs ->w2n YG<=w2n bs ->Yal bs tx ->lower<=clock(snd(evaluate(main,start))) ->Ybu o bs pl rows n bo arr tx log builder msg fence first ->FLOOKUP(globals o)(strlit "journal")=Some(ValWord log) ->lreach opcode h site x ->YN site(strlit "emit_transfer_log")args ->forall addr,YgQ0 ev l addr ->covered_step o x tx msg/\memory x addr=memory o addr.
Proof.
intros D boot Sys Hit U P Map Site Fetch Eq Bo Loc Floor Order Time Io Journal At Here addr Watch.
exact(proj2(YgT7 input ctxt initial k main start h x o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower D Sys Hit U P Map Site Fetch Eq Bo Loc Floor Order Time Io Journal(YDS h x site args At Here)addr(or_introl Watch))).
Qed.
End QbZW.
Module QbZX.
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
Import Qjc QLN QbZP QbZQ QbY6 QbY5 Qb8R QbWk QJD QDp Qro Qas Qcj QT Qan QaF QfB QaG QQ Qa9 Qbz Qai Qaq QJ Qab QY QN SiteTracker QG Qae.
Import QbZW QbYJ QZ.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation opcode:=(Yh guestFn_op_selfdestruct).
Theorem YgT9 input ctxt initial k main start s t base address lo kb root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first a b lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let boot:=set_clock k initial in reached QG.entry_call boot main start ->YB QG.entry_call boot lower ->YA QG.entry_call boot lower ->mapped start ->reached main start Yz s ->eval s Yaq=Some(ValWord(n2w 255)) ->Yck s root stack ev rec tail l bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first a b s ->Yzm s ev msg bs ->Yal bs tx ->w2n YG<=w2n bs ->lower<=clock(snd(evaluate(main,start))) ->storage_layout base s bs pl rows n bo arr tx log buf address msg fence first lo kb ->Ysd msg tx s ->Ygm s tx ->YcF s ev rec ->Yko s bs tx msg fence first ev -> (forall h site args x body ls rt v z,reached main start opcode h ->Yj h=Yj s ->lreach opcode h site x ->YN site(strlit "htab_set")args ->YgH x ->YfW s x tx msg ->QJ.entry_call x(strlit "htab_set")args body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->YgH z/\YfW s z tx msg) ->evaluate(Yz,s)=(None,t) ->YfW s t tx msg.
Proof.
intros D boot Sys U P M Site Fetch B Loc Order Floor Time Layout Orders Links Packet Res Setter.
refine(YgSy input ctxt initial k main start s t base address lo kb root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first a b lower D Sys U P M Site Fetch B Loc Order Floor Time Layout Orders Links _).
intros h site f args x body ls rt v z Hit Eq[<-|[<-|[]]]At Here Hx Rx En Call Bound.
2:{ exact(Setter h site args x body ls rt v z Hit Eq At Here Hx Rx En Call Bound). }
destruct(YaL _ _ _(proj1 B))as((Fr&_) &_).
pose proof(proj1(proj1(proj1(proj2(proj2 B)))))as Ev.
destruct(proj1(proj1(proj2(proj2(proj2 B)))))as(hp&old&fresh&warm&Ptr&_&Hi&BT&TF&FM&MF&FH&_).
assert(Msg:w2n msg+176<=w2n hp)by lia.
assert(Tx:w2n tx+72<=w2n hp)by lia.
pose proof(YgPQ s ev rec bs tx msg fence first hp Fr Packet Res Ptr Hi Msg Tx)as Seed.
destruct(YfyT base s bs pl rows n bo arr tx log buf address msg fence first lo kb Layout(proj1(proj2(proj2(proj2 B))))Orders Links)as(Init&Journal).
pose proof(YgT8 input ctxt initial k main start h x s root stack ev rec tail l bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first a b site args lower D Sys Hit U P M Site Fetch Eq B Loc Floor Order Time Init Journal At Here)as Prefix.
assert(Slot:Yl s ev 88=Word l)by exact(proj2(proj2(proj2(proj1(proj1(proj2 B)))))).
pose proof(YG8 s x ev l Slot(fun p Watch=>proj2(Prefix p Watch)))as Header.
destruct(proj1(Prefix _(or_introl eq_refl))hp Ptr)as(top&_&_&Words).
pose proof(YgPU s x ev tx msg hp rec Fr Packet Ptr Seed Header Words)as Live.
assert(G:globals h=globals s)by exact(f_equal(@globals 64 _)Eq).
assert(Eh:YF h ev)by(unfold YF;rewrite G;exact Ev).
assert(Ph:Yn h hp)by(unfold Yn;rewrite G;exact Ptr).
destruct(YgT0 input ctxt initial k h x z hp ev tx msg site args body ls rt v D(reached_trans _ _ _ _ _ _ Sys Hit)Fr Eh Ph Hi Msg Tx At Here Hx Live En Call)as(Post&Keep).
exact(conj Post(Yho s x z tx msg Rx Keep)).
Qed.
End QbZX.
Module QbZY.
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
Import Qjc QLN QbY9 QbZ5 QbZX Qb8R QbWk QDp Qro Qas Qcj QZ QT QG3 Qan QaF QfB QaG QQ Qa9 Qbz Qac Qai Qaq QJ Qab QN SiteTracker QG.
Import QJD.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation opcode:=(Yh guestFn_op_selfdestruct).
Theorem YgTA input ctxt initial k main start s t base address lo kb root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first a b lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let boot:=set_clock k initial in reached QG.entry_call boot main start ->YB QG.entry_call boot lower ->YA QG.entry_call boot lower ->mapped start ->reached main start Yz s ->eval s Yaq=Some(ValWord(n2w 255)) ->Yck s root stack ev rec tail l bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first a b s ->Yzm s ev msg bs ->Yal bs tx ->w2n YG<=w2n bs ->lower<=clock(snd(evaluate(main,start))) ->storage_layout base s bs pl rows n bo arr tx log buf address msg fence first lo kb ->Ysd msg tx s ->Ygm s tx ->Yko s bs tx msg fence first ev -> (forall h site args x,reached main start opcode h ->Yj h=Yj s ->lreach opcode h site x ->YN site(strlit "htab_set")args ->YgH x ->YfW s x tx msg ->covered_step s x tx msg/\ (forall tab,Yl s ev 136=Word tab ->forall p,Yy1 s tab ev p ->memory x p=memory s p)) ->evaluate(Yz,s)=(None,t) ->YfW s t tx msg.
Proof.
intros D boot Sys U P M Site Fetch B Loc Order Floor Time Layout Orders Links Log Prefix.
pose proof(proj1(proj1(proj1(proj2(proj2 B)))))as Ev.
assert(Packet:YcF s ev rec)by exact(proj1(proj1(proj2(proj1(proj1(proj2 B)))))).
refine(YgT9 input ctxt initial k main start s t base address lo kb root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first a b lower D Sys U P M Site Fetch B Loc Order Floor Time Layout Orders Links Packet Log _).
intros h site args x body ls rt v z Hit Eq At Here Hx Rx En Call Bound.
destruct(YaL _ _ _(proj1 B))as((Fr&_) &_).
destruct(proj1(proj1(proj2(proj2(proj2 B)))))as(hp&old&fresh&warm&Ptr&_&Hi&BT&TF&FM&MF&FH&_).
assert(Msg:w2n msg+176<=w2n hp)by lia.
assert(Tx:w2n tx+72<=w2n hp)by lia.
pose proof(path_mapped _ _ _ _ M Hit)as Mh.
pose proof(path_mapped _ _ _ _ Mh(Yaa _ _ _ _ At))as Mx.
pose proof(path_mapped _ _ _ _ M Site)as Ms.
assert(G:globals h=globals s)by exact(f_equal(@globals 64 _)Eq).
assert(Eh:YF h ev)by(unfold YF;rewrite G;exact Ev).
destruct(Prefix h site args x Hit Eq At Here Hx Rx)as(Cov&Cells).
destruct(YgSP s h x z ev rec tail bs tx msg fence first hp site args body ls rt v Mh Eh Fr(proj1(proj2(proj1(proj2 B))))Ptr Msg Tx Packet Cov(eq_trans(proj2 Mx)(eq_sym(proj2 Ms)))Cells Hx At Here En Call)as(Post&Keep&_).
exact(conj Post(Yho s x z tx msg Rx Keep)).
Qed.
End QbZY.
Module QbZZ.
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
Import Qbc QbZI QFl QT QU Qan Qah QQ QbM QtS Qn9 Qb9j Qac Qai QJ QY Q3H QaK QN QG.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Theorem YgTB input ctxt initial k en t ret lower bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let start:=set_clock k initial in reached QG.entry_call start(Yh guestFn_is_account_alive)en ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->evaluate(Yh guestFn_is_account_alive,en)=(Some(panSem.Return ret),t) ->lower<=clock t ->w2n YG<=w2n bs ->forall key,account_key_phase true en tx key ->Yfn en bs key ->Ya en(strlit "addr")key ->Yam en bs pl rows n bo arr tx log builder msg fence first ->YsS en t bs tx msg fence first.
Proof.
intros D start Visit U P Run Time Sponge key Kp Kb Addr RM.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst initial D)|exact(YQ guestAst _ initial D)]).
pose proof(path_mapped _ _ _ _ M Visit)as Me.
pose proof Run as Whole.
rewrite evaluate_eqn in Run;cbn[Yh body guestFn_is_account_alive evaluate_body]in Run.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A in Run;[|discriminate Run].
destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:L in Run;[|discriminate Run].
destruct(clock en=?0)eqn:Tick in Run;[discriminate Run|apply N.eqb_neq in Tick].
rewrite fix_clock_evaluate in Run.
assert(Enter:QJ.entry_call en(strlit "get_account_optional")[Var Local(strlit "addr")]b ls rt)by(exists vs;auto).
cbn[extra.OPT_MMAP eval]in A;rewrite Addr in A;injection A as<-.
assert(Fn:FLOOKUP Yi(strlit "get_account_optional")=Some([(strlit "addr",One)],(Yh guestFn_get_account_optional,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Me),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Enter with QJ.entry_call _ _ _ _ ?bindings _=>set(x:=set_locals bindings(dec_clock en))in Run end.
assert(At:reached(Yh guestFn_is_account_alive)en(Yh guestFn_get_account_optional)x)by(eapply reached_child;[apply reached_root|cbn[Yh body guestFn_is_account_alive];econstructor;exact Enter]).
lazymatch type of Run with context[evaluate(?b,x)]=>change b with(Yh guestFn_get_account_optional)in Run end.
destruct(evaluate(Yh guestFn_get_account_optional,x))as[[r|]y]eqn:B in Run;[destruct r|];try discriminate Run.
destruct(_&&_)%bool in Run;[|discriminate Run].
assert(Mid:YsS en y bs tx msg fence first).
{ refine(Yq2 en x y bs tx msg fence first(YwG en x _ _ _ _ _ eq_refl)_).
pose proof(Ya8 _ _ _ _ _ _ _ _ At Whole B)as Tl.
exact(YgSo input ctxt initial k x y _ lower bs pl rows n bo arr tx log builder msg fence first D(QY.reached_trans _ _ _ _ _ _ Visit At)U P B ltac:(lia)Sponge key(account_key_phase_frame true en x tx key eq_refl Kp) (YiX en x bs key eq_refl Kb)eq_refl(YTo en x bs pl rows n bo arr tx log builder msg fence first RM eq_refl eq_refl eq_refl)). }
lazymatch type of Run with context[evaluate(?q,?st)]=>set(u:=st)in Run;set(tail:=q)in Run end.
destruct(evaluate(tail,u))as[result last]eqn:Rest in Run;injection Run as -> <-.
pose proof(YI _ _ _ _ B Me)as My.
assert(Check:arithmetic_read_only(arithmetic_reader 12)tail=true)by(vm_compute;reflexivity).
pose proof(YdD _(Yb3 12)_ Check u last _(proj1 My)Rest)as Data.
destruct(evaluate_invariants _ _ _ _ Rest)as(Dom&_&Byte&_).
refine(Yq2 en y _ bs tx msg fence first Mid _).
lazymatch goal with|- YsS y ?fin _ _ _ _ _=>exact(YgPj y fin bs tx msg fence first Data Dom Byte)end.
Qed.
End QbZZ.
Module QbZa.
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
Import QaC Qjc QFl Qb3 QbYP QbNn Qas QZ QT QU Qcl Qaa QQ Qbz QYK Qab Qkf QkQ QN Qau Qae QcN Qad.
Open Scope N_scope.
Import ListNotations.
Local Opaque Yi guestAst evaluate.
Import extra.
Import alignment.
Lemma YgTC {F}(s t o:state 64 F)root stack ev rec tail l bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qas.builder_region)msg fence first a b rv:mapped s ->Yck o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b s ->Ya s(strlit "addr")(ev+n2w 240)%w ->evaluate(Yh guestFn_warm_address,s)=(Some(panSem.Return rv),t) ->YsS s t bs tx msg fence first.
Proof.
intros M(N&Ix&LF&LH)Addr E.
destruct(YaL _ _ _ N)as((Fr&_&_) &_).
pose proof Fr as(Pf&Rf&_);change scratchEnd with 2965299200 in Rf.
assert(Off:w2n(ev+n2w 240)%w=w2n ev+240)by(apply Yo;change(dimword 64)with 18446744073709551616;lia).
assert(Hi:w2n Yy<=w2n(ev+n2w 240)%w)by(rewrite Off;change(w2n Yy)with scratchStart;lia).
assert(Fit:w2n(ev+n2w 240)%w+20<=dimword 64)by(rewrite Off;change(dimword 64)with 18446744073709551616;lia).
pose proof LF as((Act&_) &RM& (fl&Rows) &Links).
pose proof RM as(hp&old&fresh&warm&Lay).
pose proof Lay as(Hp&Al&Lim&_).
pose proof(YyQ s bs tx hp msg fence first _ ev fl a b RM Hp Rows(proj1 Links)(proj2 Links))as Rows'.
pose proof Rows' as(TA&_&Bytes&_&Row&_&_).
assert(S168:Yl s ev 168=Word(Yq a))by(rewrite TA;apply Ybt).
assert(S152:Yl s msg 152=Word(Yq a))by(rewrite TA,(proj1 Links);apply Ybt).
destruct(YgQK s t ev a _ rv Fr M Act S168 Addr E)as[Frame|(entry&fin&ret&Start&End&T&K&V&SetCall)].
- exact(YwG s t bs tx msg fence first Frame).
- refine(Yq2 s entry t bs tx msg fence first(YwG s entry _ _ _ _ _ Start)_).
refine(Yq2 entry fin t bs tx msg fence first _(YwG fin t _ _ _ _ _ End)).
intros X RX.
set(base:=YS bs pl rows n bo arr tx log builder fence first).
set(O:=fun ptr len=>base ptr len \/X ptr len).
pose proof(YiT entry bs tx msg fence first base X(YhO s entry bs tx msg fence first base Start RM)RX)as Tables.
assert(BsR:O bs 80)by(left;left;left;left;split;reflexivity).
assert(TxR:O tx 72)by(left;left;right;split;reflexivity).
assert(MsgR:O fence(w2n first-w2n fence))by(left;right;split;reflexivity).
assert(Me:mapped entry)by(change(mapped(Yj entry));rewrite Start;exact M).
assert(Pe:Yn entry hp)by(change(Yn(Yj entry)hp);rewrite Start;exact Hp).
assert(Slot:Yl entry msg 152=Word(Yq a))by(change(Yl(Yj entry)msg 152=Word(Yq a));rewrite Start;exact S152).
pose proof(Yij s entry hp a(f_equal(@memory 64 _)Start)(f_equal(@memaddrs 64 _)Start)(f_equal(@be 64 _)Start)Row)as Re.
assert(Width:w2n(ev+n2w 240)%w+Yau a<=dimword 64)by(now rewrite Bytes).
destruct(Yfwg entry fin bs tx msg fence first a hp(ev+n2w 240)%w(n2w 1)ret O BsR TxR MsgR Me Tables(or_introl Slot)Re Pe(or_intror(conj Hi Width))T K V SetCall)as(Post&Keep&_).
split;[exact(Yd3 fin bs tx msg fence first O X(fun ptr len I=>or_intror I)Post)|].
intros ptr len I _ p W;exact(Keep ptr len p(or_intror I)W).
Qed.
End QbZa.
Module QbZb.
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
Import QjI Qjc Q0e QbZE QbYx QbZP QbYR QbZ7 QbZ1 QbZ8 QbYz QbWk QbZI QbZZ QFl QbZa Qh1 Qey QT QU Qan QaF Qaa Qm2 Qgo QaM QQ QbM Qa9 Qbz Qac Qai QJ Qab Qaj Qma QY QN Qat Qdf SiteTracker QG Qae Qad.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation opcode:=(Yh guestFn_op_selfdestruct).
Theorem YgTD input ctxt initial k main start(h x o:S)root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let boot:=set_clock k initial in reached QG.entry_call boot main start ->reached main start opcode h ->YB QG.entry_call boot lower ->YA QG.entry_call boot lower ->mapped start ->reached main start Yz o ->eval o Yaq=Some(ValWord(n2w 255)) ->Yj h=Yj o ->Yck o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b o ->Yzm o ev msg bs ->w2n YG<=w2n bs ->Yal bs tx ->lower<=clock(snd(evaluate(main,start))) ->Ybu o bs pl rows n bo arr tx log builder msg fence first ->FLOOKUP(globals o)(strlit "journal")=Some(ValWord log) ->caller_path emit_mark YgSH x opcode h ->forall base len,YeO o ev base len ->forall p,YC base len p ->memory x p=memory o p.
Proof.
intros D boot Sys Hit U P Map Site Fetch Eq Bo Loc Floor Order Time Io Journal At base len Seg p Cell.
pose proof(path_mapped _ _ _ _ Map Hit)as M.
pose proof(Ygq o o h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b Eq Bo)as B.
pose proof(Yef o h bs pl rows n bo arr tx log builder msg fence first(f_equal(@Yx _)Eq)(f_equal(@memaddrs 64 _)Eq)(f_equal(@be 64 _)Eq)Io)as Init.
pose proof(reached_trans _ _ _ _ _ _ Sys Hit)as Visit.
destruct(YaL _ _ _(proj1 B))as((Fr&_) &_).
assert(Sep:YcG bs(ev+n2w 240)%w).
{ destruct Fr as(Pf&Rf&_).
change scratchEnd with 2965299200 in Rf.
assert(Off:w2n(ev+n2w 240)%w=w2n ev+240)by(apply Yo;change(dimword 64)with 18446744073709551616;lia).
assert(Hi:w2n Yy<=w2n(ev+n2w 240)%w)by(rewrite Off;change(w2n Yy)with scratchStart;lia).
assert(Fit:w2n(ev+n2w 240)%w+20<=dimword 64)by(rewrite Off;change(dimword 64)with 18446744073709551616;lia).
exact(or_intror(conj Hi Fit)). }
assert(Early:forall q u,lreach opcode h q u ->lower<=clock u).
{ intros q u Trail.
pose proof(reached_trans _ _ _ _ _ _ Hit(Yaa _ _ _ _ Trail))as T.
destruct(evaluate(main,start))as[r last]eqn:R;cbn in Time.
destruct(evaluate(q,u))as[v z]eqn:E.
exact(N.le_trans _ _ _ Time(N.le_trans _ _ _(Ya8 _ _ _ _ _ _ _ _ T R E)(evaluate_clock _ _ _ _ E))). }
destruct(proj1(proj2(proj1(proj2 Bo))))as(owns&Rt&Res).
destruct(Res ev rec(or_introl eq_refl)base len Seg)as(I&Above).
enough(Step:YsS o x bs tx msg fence first)by exact(proj2(Step owns Rt)base len I Above p Cell).
clear I Above Cell Seg base len p Res owns Rt.
set(Pred:=fun u:S=>Ybu u bs pl rows n bo arr tx log builder msg fence first).
set(J:=fun u:S=>Pred u/\YsS o u bs tx msg fence first).
refine(proj2(YgSI h x ev J M(proj1(proj1(proj1(proj2(proj2 B)))))Fr(conj Init(YwG o h _ _ _ _ _ Eq))_ _ _ At)).
- intros u z E(T&A);split.
*exact(Yef u z _ _ _ _ _ _ _ _ _ _ _ _(f_equal(@Yx _)E) (f_equal(@memaddrs 64 _)E)(f_equal(@be 64 _)E)T).
*exact(Yq2 o u z _ _ _ _ _ A(YwG u z _ _ _ _ _ E)).
- intros u z Op _(T&A);split;[exact(YgSD u z _ _ _ _ _ _ _ _ _ _ _ _ Op T)|].
destruct Op as(G&Dm&Byte&W).
pose proof(proj1 T)as(hp&_&_&_&H&Al&Cap&_).
refine(Yq2 o u z _ _ _ _ _ A(Yxh u z _ _ _ _ _ hp hp _)).
constructor;try assumption;try now rewrite G.
*unfold Yn;now rewrite G.
*split;[apply N.le_refl|exact Cap].
*intros p E;apply W;exact(N.le_trans _ _ _ E Cap).
- clear At x.
intros site x f args body ls rt z v At Here Name En Call(Tables&Prev).
enough(Both:Pred z/\YsS x z bs tx msg fence first)by exact(conj(proj1 Both)(Yq2 o x z _ _ _ _ _ Prev(proj2 Both))).
pose proof(Yaa _ _ _ _ At)as Atx.
pose proof(path_mapped _ _ _ _ M Atx)as Mx.
pose proof(YeX _ _ _ _ _ _ _ _ _ Atx Here En)as Into.
assert(Bound:lower<=clock z).
{ destruct(evaluate(main,start))as[r last]eqn:R.
exact(N.le_trans _ _ _ Time(Ya8 _ _ _ _ _ _ _ _(reached_trans _ _ _ _ _ _ Hit Into)R Call)). }
destruct Name as[<-|Name].
{ destruct(destruct_move_site input ctxt initial k main start o h site args x body ls rt v z root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower D Sys U P Map Site Fetch Bo Loc Order Floor Time Io Journal Hit Eq At Here En Call Bound)as(_&T&Cov&_&Keep).
exact(conj T(proj2 Cov)). }
destruct Name as[<-|[<-|[<-|[]]]].
+destruct(destruct_warm_site h x o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b site args M B At Here)as(Bx&Addr& ->).
split;[exact(YgST x o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b body ls rt v z Mx Bx Floor Addr En Call Tables)|].
destruct En as(vs&Read&L&_).
cbn[extra.OPT_MMAP eval]in Read;unfold Ya in Addr;rewrite Addr in Read;injection Read as<-.
assert(Fn:FLOOKUP Yi(strlit "warm_address")=Some([(strlit "addr",One)],(Yh guestFn_warm_address,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mx),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- _|discriminate L].
lazymatch type of Call with evaluate(_,?st)=_=>set(y:=st)in*end.
refine(Yq2 x y z _ _ _ _ _(YwG x y _ _ _ _ _ eq_refl)_).
exact(YgTC y z o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b v Mx(Ygq o x y root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b eq_refl Bx)eq_refl Call).
+destruct(YVj h x o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b site args M B Floor At Here)as(_&Addr& ->).
destruct En as(vs&Read&L&_).
cbn[extra.OPT_MMAP eval]in Read;unfold Ya in Addr;rewrite Addr in Read;injection Read as<-.
assert(Fn:FLOOKUP Yi(strlit "is_account_alive")=Some([(strlit "addr",One)],(Yh guestFn_is_account_alive,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mx),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- _|discriminate L].
lazymatch type of Call with evaluate(_,?st)=_=>set(y:=st)in*end.
split.
*exact(YgSQ input ctxt initial k y z v lower bs pl rows n bo arr tx log builder msg fence first D(reached_trans _ _ _ _ _ _ Visit Into)U P Call Bound Floor _ Sep eq_refl(Yef x y bs pl rows n bo arr tx log builder msg fence first eq_refl eq_refl eq_refl Tables)).
*pose proof(Yef x y bs pl rows n bo arr tx log builder msg fence first eq_refl eq_refl eq_refl Tables)as Ty.
assert(Mode:Yem y bs tx(ev+n2w 240)%w).
{ destruct Sep as[Low|Hi];[exact(transfer_low_key y bs pl rows n bo arr tx log builder msg fence first _(proj1 Ty) (proj1(proj2 Ty))Low)|now left]. }
destruct(Ygr y bs tx _(proj1(proj2 Ty))Mode)as(Tx&Bl).
refine(Yq2 x y z _ _ _ _ _(YwG x y _ _ _ _ _ eq_refl)_).
exact(YgTB input ctxt initial k y z v lower bs pl rows n bo arr tx log builder msg fence first D(reached_trans _ _ _ _ _ _ Visit Into)U P Call Bound Floor _ Tx Bl eq_refl(proj1 Ty)).
+destruct(YgRy input ctxt initial k h x o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b site args _ lower D Visit U P M Eq B Loc Floor Order At Here(or_introl eq_refl) (Early _ _ At))as(y&key&_&_&Addr&Orig&Key&_&Next).
assert(Ax:Ya x(strlit "originator")key).
{ unfold Ya;rewrite(Yjq(strlit "originator")Y5z y site x ltac:(vm_compute;reflexivity)Next);exact Orig. }
assert(Args:args=[Var Local(strlit "originator")]).
{ pose proof(Yf2 _ _ _ _ _ _ At Here)as Arg;destruct Arg as[<-|[<-|[]]];reflexivity. }
subst args.
split.
*exact(YgSU input ctxt initial k x z key lower bs pl rows n bo arr tx log builder msg fence first site body ls rt v D(reached_trans _ _ _ _ _ _ Visit Atx)Here U P Mx Tables Ax Key Floor En Call Bound).
*destruct En as(vs&Read&L&_).
cbn[extra.OPT_MMAP eval]in Read;unfold Ya in Ax;rewrite Ax in Read;injection Read as<-.
assert(Fn:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mx),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- _|discriminate L].
lazymatch type of Call with evaluate(_,?st)=_=>set(c:=st)in*end.
refine(Yq2 x c z _ _ _ _ _(YwG x c _ _ _ _ _ eq_refl)_).
exact(Y7U input ctxt initial k c z v lower bs pl rows n bo arr tx log builder msg fence first key D(reached_trans _ _ _ _ _ _ Visit Into)U P Call Bound Floor eq_refl Key(Yef x c bs pl rows n bo arr tx log builder msg fence first eq_refl eq_refl eq_refl Tables)).
Qed.
End QbZb.
Module QbZc.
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
Import Qjc QLN QbYH QbYK QbZ2 QbZY QbZW QbY5 QbZ1 QbYJ Qb8R QbWk QDp Qro Qas QZ QT Qan QaF QfB QaG QaM QQ Qa9 Qbz Qac Qai QJ Qab Qma QY QN Qat QG QbZb.
Import Qcj Qch SiteTracker Qaq.
Import QJD.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation opcode:=(Yh guestFn_op_selfdestruct).
Theorem YgTE input ctxt initial k main start s base address lo kb root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first a b lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let boot:=set_clock k initial in reached QG.entry_call boot main start ->YB QG.entry_call boot lower ->YA QG.entry_call boot lower ->mapped start ->reached main start Yz s ->eval s Yaq=Some(ValWord(n2w 255)) ->Yck s root stack ev rec tail l bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first a b s ->Yzm s ev msg bs ->Yal bs tx ->w2n YG<=w2n bs ->lower<=clock(snd(evaluate(main,start))) ->storage_layout base s bs pl rows n bo arr tx log buf address msg fence first lo kb ->Ysd msg tx s ->Ygm s tx ->Yko s bs tx msg fence first ev -> (forall h mid,reached main start opcode h ->Yj h=Yj s ->caller_path emit_mark YgSH mid opcode h ->forall b len,YeO s ev b len ->forall p,YC b len p ->memory mid p=memory s p) ->forall h site args x,reached main start opcode h ->Yj h=Yj s ->lreach opcode h site x ->YN site(strlit "htab_set")args ->YgH x/\YgPu s x ev tx msg.
Proof.
intros D boot Sys U P M Site Fetch B Loc Order Floor Time Layout Orders Links Log HeapKeep.
pose proof(proj1(proj1(proj1(proj2(proj2 B)))))as Ev.
assert(Packet:YcF s ev rec)by exact(proj1(proj1(proj2(proj1(proj1(proj2 B)))))).
intros h site args x Hit Eq At Here.
destruct(YaL _ _ _(proj1 B))as((Fr&_) &_).
destruct(proj1(proj1(proj2(proj2(proj2 B)))))as(hp&old&fresh&warm&Ptr&_&Hi&BT&TF&FM&MF&FH&_).
assert(Msg:w2n msg+176<=w2n hp)by lia.
assert(Tx:w2n tx+72<=w2n hp)by lia.
pose proof(path_mapped _ _ _ _ M Hit)as Mh.
assert(Slot:Yl s ev 88=Word l)by exact(proj2(proj2(proj2(proj1(proj1(proj2 B)))))).
destruct(YfyT base s bs pl rows n bo arr tx log buf address msg fence first lo kb Layout(proj1(proj2(proj2(proj2 B))))Orders Links)as(Init&Journal).
refine(YgSM h x site args(fun u=>YgH u/\YgPu s u ev tx msg)Mh _ _ _ At Here).
- intros u v Data Dom Be(Range&Pre).
split;[apply(Yb2d u v);[now rewrite(f_equal snd Data:globals v=globals u)|exact Range]|].
exact(YgPv s u v ev tx msg Data Dom Be Pre).
- intros mid Path.
pose proof(YgT7 input ctxt initial k main start h mid s root stack ev rec tail l bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first a b lower D Sys Hit U P M Site Fetch Eq B Loc Floor Order Time Init Journal Path)as Prefix.
split.
{ destruct(proj1(proj1(Prefix _(or_introl(or_introl eq_refl)))))as(top&_&_&_&Hp&Al&Max&BT' &TF' &FM' &MF' &FH' &_).
exists top;split;[exact Hp|split;[change(2701132496<=w2n bs)in Floor;unfold sourceBase;lia|exact(conj Max Al)]]. }
split;[exact(proj1(proj2(Prefix _(or_introl(or_introl eq_refl)))))|].
intros tab Pub p Cell.
destruct(YgQ3 s ev rec l hp tab p Packet Fr Ptr Slot Pub Cell)as[Watch|(base' &len&Seg&Word)].
+exact(proj2(proj2(Prefix p Watch))).
+exact(HeapKeep h mid Hit Eq Path base' len Seg p Word).
- intros q u argv body ls rt z v Trail Name En Call(_&Pre).
pose proof(YgT7 input ctxt initial k main start h u s root stack ev rec tail l bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first a b lower D Sys Hit U P M Site Fetch Eq B Loc Floor Order Time Init Journal(YDS h u q argv Trail Name))as Prefix.
pose proof(YG8 s u ev l Slot(fun p Watch=>proj2(proj2(Prefix p(or_introl Watch)))))as Header.
pose proof(YgPQ s ev rec bs tx msg fence first hp Fr Packet Log Ptr Hi Msg Tx)as Seed.
assert(Eh:YF h ev)by(unfold YF;rewrite(f_equal(@globals 64 _)Eq:globals h=globals s);exact Ev).
exact(YgPw input ctxt initial k s h u z hp ev rec bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first q argv body ls rt v D(reached_trans _ _ _ _ _ _ Sys Hit)Fr Eh Ptr Msg Tx Packet Seed Header(N.le_trans sourceBase(w2n YG)_ ltac:(vm_compute;discriminate)Floor) (proj1(Prefix _(or_introl(or_introl eq_refl))))Trail Name En Call Pre).
Qed.
Theorem YgTF input ctxt initial k main start s t base address lo kb root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first a b lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let boot:=set_clock k initial in reached QG.entry_call boot main start ->YB QG.entry_call boot lower ->YA QG.entry_call boot lower ->mapped start ->reached main start Yz s ->eval s Yaq=Some(ValWord(n2w 255)) ->Yck s root stack ev rec tail l bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first a b s ->Yzm s ev msg bs ->Yal bs tx ->w2n YG<=w2n bs ->lower<=clock(snd(evaluate(main,start))) ->storage_layout base s bs pl rows n bo arr tx log buf address msg fence first lo kb ->Ysd msg tx s ->Ygm s tx ->Yko s bs tx msg fence first ev -> (forall h mid,reached main start opcode h ->Yj h=Yj s ->caller_path emit_mark YgSH mid opcode h ->forall b len,YeO s ev b len ->forall p,YC b len p ->memory mid p=memory s p) ->evaluate(Yz,s)=(None,t) ->YfW s t tx msg.
Proof.
intros D boot Sys U P M Site Fetch B Loc Order Floor Time Layout Orders Links Log HeapKeep.
pose proof(proj1(proj1(proj1(proj2(proj2 B)))))as Ev.
assert(Packet:YcF s ev rec)by exact(proj1(proj1(proj2(proj1(proj1(proj2 B)))))).
refine(YgTA input ctxt initial k main start s t base address lo kb root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first a b lower D Sys U P M Site Fetch B Loc Order Floor Time Layout Orders Links Log _).
intros h site args x Hit Eq At Here Hx Rx.
exact(proj2(YgTE input ctxt initial k main start s base address lo kb root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first a b lower D Sys U P M Site Fetch B Loc Order Floor Time Layout Orders Links Log HeapKeep h site args x Hit Eq At Here)).
Qed.
Theorem YgTG input ctxt initial k main start s t base address lo kb root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first a b lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let boot:=set_clock k initial in reached QG.entry_call boot main start ->YB QG.entry_call boot lower ->YA QG.entry_call boot lower ->mapped start ->reached main start Yz s ->eval s Yaq=Some(ValWord(n2w 255)) ->Yck s root stack ev rec tail l bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first a b s ->Yzm s ev msg bs ->Yal bs tx ->w2n YG<=w2n bs ->lower<=clock(snd(evaluate(main,start))) ->storage_layout base s bs pl rows n bo arr tx log buf address msg fence first lo kb ->Ysd msg tx s ->Ygm s tx ->Yko s bs tx msg fence first ev ->evaluate(Yz,s)=(None,t) ->YfW s t tx msg.
Proof.
intros D boot Sys U P M Site Fetch B Loc Order Floor Time Layout Orders Links Log.
refine(YgTF input ctxt initial k main start s t base address lo kb root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first a b lower D Sys U P M Site Fetch B Loc Order Floor Time Layout Orders Links Log _).
intros h mid Hit Eq Path.
destruct(YfyT base s bs pl rows n bo arr tx log buf address msg fence first lo kb Layout(proj1(proj2(proj2(proj2 B))))Orders Links)as(Init&Journal).
exact(YgTD input ctxt initial k main start h mid s root stack ev rec tail l bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first a b lower D Sys Hit U P M Site Fetch Eq B Loc Floor Order Time Init Journal Path).
Qed.
End QbZc.
Module QbZd.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QDD Qao Qb9 QbA QaG QgY QaU QVd QQ Qbd QmZ Q3F QlM QJ QN Qe7.
Open Scope N_scope.
Import Parameters.
Local Opaque Yi guestAst evaluate dispatcher.
Definition YMe(ev a:word 64):=forall i,List.In i[0;16;64;72;96;104;184;192] ->a<>(ev+n2w i)%w.
Lemma pop_word {F}(s t:state 64 F)ev r:mapped s ->YH ev ->YF s ev ->evaluate(Yh guestFn_stack_pop,s)=(r,t) ->Yah r ->forall a,YMe ev a ->memory t a=memory s a.
Proof.
intros M Fr Ev Run Flow;destruct r as[[| | | |rv|tag exn|evt]|];try contradiction Flow.
- destruct(YDN s ev 16 M Fr Ev ltac:(lia)eq_refl)as(sp&Sp).
destruct(YFQ s t ev sp rv Ev Sp Run)as(_&_&Words).
intros a Low;apply Words;apply Low;cbn;auto.
- pose proof(YQX s t tag exn(proj1 M)Run)as Eq;intros;now rewrite(f_equal fst Eq:memory t=memory s).
Qed.
Lemma slot_word {F}(s t:state 64 F)f args p ls rt ev r:YdB Yd3Y f=true ->mapped s ->YF s ev ->YH ev ->QJ.entry_call s f args p ls rt ->evaluate(p,set_locals ls(dec_clock s))=(r,t) ->forall a,YMe ev a ->memory t a=memory s a.
Proof.
intros Name M Ev Fr Enter Run;set(en:=set_locals ls(dec_clock s))in*.
destruct mark_slot_programs as(Calls&Globals).
pose proof Enter as(vs&A&L&_);rewrite(proj1 M)in L.
pose proof(Yxj _ _ Calls f vs p ls rt Name L)as Check.
intros a Low;assert(Away:forall i,List.In i Y8i ->a<>(ev+n2w i)%w).
{ intros i I;apply Low;cbn in I|-*;tauto. }
pose proof(YCX p en ev _ _ a(proj1 M)Ev(Yz5 _ _ Globals) (Yxj _ _ Calls)Check Away)as Safe.
exact(YhE p en a(proj1 M)Safe(p,en)(reached_root _ _) (QbA.checked_callee _ _ _ _ _ _(proj1 M)Enter)r t Run).
Qed.
Lemma YgTH {F}(x z:state 64 F)ev f args p ls rt r:mapped x ->YH ev ->YF x ev ->YdB(List.map strlit["stack_pop";"charge_gas";"pc_add";"credit_state_gas_refund";"charge_state_gas"])f=true ->QJ.entry_call x f args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(r,z) ->Yah r ->forall a,YMe ev a ->memory z a=memory x a.
Proof.
intros M Fr Ev Name En Run Good a Away.
pose proof(proj1 M)as C.
assert(Far:forall i,List.In i[64;72;192] ->a<>(ev+n2w i)%w).
{ intros i I;apply Away;cbn in I|-*;tauto. }
apply Ym0 in Name;cbn[List.map List.In]in Name.
destruct Name as[<-|[<-|[<-|[<-|[<-|[]]]]]].
- pose proof(QgY.lookup_body _ _ _ _ _ _ _ _ _ C En QDD.YeVe)as ->.
exact(pop_word(set_locals ls(dec_clock x))z ev r M Fr Ev Run Good a Away).
- exact(slot_word x z(strlit "charge_gas")args p ls rt ev r eq_refl M Ev Fr En Run a Away).
- exact(slot_word x z(strlit "pc_add")args p ls rt ev r eq_refl M Ev Fr En Run a Away).
- pose proof(QgY.lookup_body _ _ _ _ _ _ _ _ _ C En YfXp)as ->.
destruct credit_writes_checked as(A&K&W).
exact(YHG(set_locals ls(dec_clock x))z ev _ _ r C Ev A K W credit_cw Run a Far).
- pose proof(QgY.lookup_body _ _ _ _ _ _ _ _ _ C En QVd.charge_lookup)as ->.
destruct state_charge_writes_checked as(A&K&W).
exact(YHG(set_locals ls(dec_clock x))z ev _ _ r C Ev A K W charge_cw Run a Far).
Qed.
End QbZd.
Module QbZe.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qbc QgS QAV QbY2 QbZd Qh1 QZ QT Qck QaF Qaa Qao QaI Qb9 QaG QaU QzL QpM QQ QbM Qac QdK Qcn Qaq QJ QaV Qab Qaj QlW QfM QN SiteTracker Qak.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Local Abbreviation opcode:=(Yh guestFn_op_selfdestruct).
Lemma YgTI ev a:YH ev ->Y7H ev a ->YMe ev a/\(w2n a+8<=w2n ev+240 \/w2n ev+260<=w2n a).
Proof.
intros(_&Roof&_)Loc;change scratchEnd with 2965299200 in Roof.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply Yo;change(dimword 64)with 18446744073709551616;lia).
assert(Offset:w2n a=w2n ev+112 \/w2n ev+280<=w2n a)by(destruct Loc as[->|A];[left;apply Off;lia|now right]).
split;[|lia].
intros i I E;apply(f_equal w2n)in E;cbn in I;rewrite Off in E by lia;lia.
Qed.
Theorem YgTJ {F}(h t:state 64 F)ev r lower a:mapped h ->YF h ev ->YH ev ->Y7H ev a -> (forall site f args x body ls rt v z,List.In f YOm ->lreach opcode h site x ->YN site f args ->QJ.entry_call x f args body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->memory z a=memory x a) ->evaluate(opcode,h)=(r,t) ->Yah r ->lower<=clock t ->memory t a=memory h a.
Proof.
intros M Ev Fr Watch Write Run Good Time.
destruct(YgTI ev a Fr Watch)as(Slots&MaskRange).
assert(Active:forall q x,lreach opcode h q x ->FLOOKUP(globals x)(strlit "ev")=Some(ValWord ev)).
{ intros q x L;exact(eq_trans(proj2(YpD _ _(proj1 active_writer_table)_ _ _ _(proj1 M)Yv8 L))Ev). }
refine(YEy opcode h(fun u=>memory u a=memory h a)YMv YA9 M _ _ _ destruct_checked r t eq_refl Run _).
- intros x y _ Eq _ _;now rewrite(f_equal fst Eq:memory y=memory x).
- intros q Check x o z L Px Body Flow.
refine(eq_trans _ Px).
pose proof(proj1 M)as C.
specialize(Active q x L).
apply orb_true_iff in Check as[Check|Sq].
+assert(Read:Ymw(fun _=>false)q=true).
{ destruct q;cbn[Yqd]in Check;try discriminate Check;cbn[Qaj.Ymw Qab.Ymw];try reflexivity.
destruct v;[reflexivity|discriminate Check]. }
assert(NoCalls:@read_env F(fun _=>false))by(intros f Impossible;discriminate Impossible).
pose proof(Ygp _ NoCalls q Read x z o(Ydb _ _ _ _ C L)Body)as Eq.
rewrite(f_equal fst Eq:memory z=memory x);reflexivity.
+destruct q;try discriminate Sq.
lazymatch type of Sq with Ywn _ ?a ?e=true=>rename a into dstExp;rename e into valExp end.
pose proof Body as E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval x dstExp)as[[[dst]| |]|]eqn:A,(eval x valExp)as[v|]eqn:V;try(injection E as<- <-;cbn in Flow;contradiction).
destruct(mem_stores _ _ _ _)eqn:St in E;try(injection E as<- <-;cbn in Flow;contradiction).
injection E as<- _.
destruct(YBC _ _ _ x ev dst v Sq Active A V)as(i&wv&In& -> & ->).
apply(proj2(proj2(YbQ _ _ _ _ _ _ A V Body)));destruct In as[<-|[]];apply Slots;cbn;tauto.
- intros site f args Check Here x body ls rt o z L Px En Body Flow.
refine(eq_trans _ Px).
pose proof(Yaa _ _ _ _ L)as At.
pose proof(path_mapped _ _ _ _ M At)as Mx.
unfold YA9 in Check;repeat rewrite orb_true_iff in Check;destruct Check as[[[Read|Gas]|Mask]|W].
+destruct En as(vs&_&Lk&_);rewrite(proj1 Mx)in Lk.
pose proof(Yb3 8 f Read vs body ls rt Lk(set_locals ls(dec_clock x))z o(proj1 Mx)Body)as Eq.
rewrite(f_equal fst Eq:memory z=memory x);reflexivity.
+exact(YgTH x z ev f args body ls rt o Mx Fr(Active site x L)Gas En Body Flow a Slots).
+apply bool_decide_spec in Mask;subst f.
destruct En as(vs&_&Look&_);set(en:=set_locals ls(dec_clock x))in*.
destruct o as[[| | | |v|tag ex|evt]|];try contradiction Flow.
2:{ change(tag=strlit "EvmErr")in Flow;subst tag;exfalso;rewrite(proj1 Mx)in Look.
exact(Yn2 4(strlit "to_address_masked")ltac:(vm_compute;reflexivity)vs body ls rt Look en z ex(proj1 Mx)Body). }
assert(D:FLOOKUP Yi(strlit "to_address_masked")=Some([(strlit "v",Comb[One;One;One;One])],(Yh guestFn_to_address_masked,One)))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Mx)D Look)as ->.
assert(Roof:w2n ev+280<=dimword 64)by(destruct Fr as(_&Hi&_);change(w2n ev+280<=2965299200)in Hi;change(dimword 64)with 18446744073709551616;lia).
apply(proj2(Yxl en z ev v(proj1 Mx)(Active site x L)ltac:(lia)Body));lia.
+apply Ym0 in W.
pose proof((proj1(List.forallb_forall _ _))YgPp f W)as Quiet.
destruct(YcN _ _ _ _ _ _ _ _(proj1 Mx)Quiet En Body Flow)as(v& ->).
pose proof(YeX _ _ _ _ _ _ _ _ _ At Here En)as Enter.
pose proof(Ya8 _ _ _ _ _ _ _ _ Enter Run Body)as Bound.
exact(Write site f args x body ls rt v z W L Here En Body ltac:(lia)).
- destruct r;exact Good||contradiction.
Qed.
Theorem YgTK {F} main(start s t:state 64 F)ev rec lower:Ya7 s ev rec ->reached main start Yz s ->eval s Yaq=Some(ValWord(n2w 255)) ->mapped start ->YH ev ->w2n rec+104<=w2n ev ->lower<=clock(snd(evaluate(main,start))) -> (forall h site f args x body ls rt v z,reached main start opcode h ->Yj h=Yj s ->List.In f YOm ->lreach opcode h site x ->YN site f args ->QJ.entry_call x f args body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->forall a,Y7H ev a ->memory z a=memory x a) ->evaluate(Yz,s)=(None,t) ->YF t ev/\Yl t ev 112=Yl s ev 112/\ (forall x,w2n ev+280<=w2n x ->memory t x=memory s x).
Proof.
intros St Site Fetch M Fr Gap Time Write Call.
refine(YgPJ main start s t ev rec St Site Fetch(path_mapped _ _ _ _ M Site)Fr Gap _ Call).
intros h y r Hit Eq Eval Good a Watch.
pose proof(N.le_trans _ _ _ Time(YaP _ _ _ _ Hit))as End;rewrite Eval in End.
assert(Ev:YF h ev)by(unfold YF;rewrite(f_equal(@globals 64 _)Eq:globals h=globals s);exact(proj1 St)).
rewrite<-(f_equal(@memory 64 _)Eq:memory h=memory s).
refine(YgTJ h y ev r lower a(path_mapped _ _ _ _ M Hit)Ev Fr Watch _ Eval Good End).
intros site f args x body ls rt v z W L Here En Body Bound.
exact(Write h site f args x body ls rt v z Hit Eq W L Here En Body Bound a Watch).
Qed.
End QbZe.
Module QbZf.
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
Import QjI Qjc QbZP QbYR QbYy QbYI QbY2 QbZe QbZV QFG QbWk QbZU Qh1 QZ QT QU QqA Qaw Qan QaF Qaa QaG Qah Qm2 Qgo QQ QbM Qa9 Qbz Qn9 Qac Qai Qaq QJ Qab QY QN Qdf SiteTracker QG Qad.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation opcode:=(Yh guestFn_op_selfdestruct).
Lemma YgTL input ctxt initial k main start(h o:S)root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let boot:=set_clock k initial in reached QG.entry_call boot main start ->reached main start opcode h ->YB QG.entry_call boot lower ->YA QG.entry_call boot lower ->reached main start Yz o ->Yj h=Yj o ->Yck o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b o ->lower<=clock(snd(evaluate(main,start))) ->forall p,Y7H ev p ->scratchStart<=w2n p/\w2n ev<=w2n p/\ forall q x y r,reached opcode h q x ->evaluate(q,x)=(r,y) ->lower<=clock y ->YUJ q x p.
Proof.
intros D boot Sys Hit U P Site Eq(N& ((Exec&Packet&Bank&Slot) &_) &_)Time p Watch.
assert(M:mapped boot)by exact(conj(evaluate_decls_functions _ guestAst initial D) (Qah.YQ guestAst(set_structs ctxt(sourceInitialState input))initial D)).
assert(Cut:lower<=clock o).
{ destruct(evaluate(main,start))as[r last]eqn:R;cbn in Time.
destruct(evaluate(Yz,o))as[v z]eqn:E.
exact(N.le_trans _ _ _ Time(N.le_trans _ _ _(Ya8 _ _ _ _ _ _ _ _ Site R E)(evaluate_clock _ _ _ _ E))). }
destruct(YvP boot o lower M(Yac _ _ _ D)U P(reached_trans _ _ _ _ _ _ Sys Site)Cut)as(hp&fp&sp& (_&Fp&Sp) &_&_&_&Ord&_).
destruct Exec as(_& (base&cap&top&_&_&T&Le&_) &_).
rewrite Sp in T;injection T as<-.
destruct(YaL _ _ _ N)as(((Pf&Roof&_) &Gap&_) &_).
change scratchEnd with 2965299200 in Roof.
assert(Above:w2n ev<=w2n p).
{ destruct Watch as[->|Hi];[rewrite Yo by(change(dimword 64)with 18446744073709551616;lia)|];lia. }
assert(Hi:scratchStart<=w2n p)by lia.
assert(Below:w2n sp<=w2n p)by lia.
split;[exact Hi|split;[exact Above|]].
apply(YgPz input ctxt initial k h p lower D U P(reached_trans _ _ _ _ _ _ Sys Hit)Hi).
rewrite(f_equal(@globals 64 _)Eq:globals h=globals o);exists fp,sp;auto.
Qed.
Theorem YgTM input ctxt initial k main start(o t:S)root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let boot:=set_clock k initial in reached QG.entry_call boot main start ->YB QG.entry_call boot lower ->YA QG.entry_call boot lower ->mapped start ->reached main start Yz o ->eval o Yaq=Some(ValWord(n2w 255)) ->Yck o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b o ->Yzm o ev msg bs ->w2n YG<=w2n bs ->Yal bs tx ->lower<=clock(snd(evaluate(main,start))) ->Ybu o bs pl rows n bo arr tx log builder msg fence first ->FLOOKUP(globals o)(strlit "journal")=Some(ValWord log) -> (forall h site f args x body ls rt v z,reached main start opcode h ->Yj h=Yj o ->List.In f(List.map strlit["emit_transfer_log";"htab_set"]) ->lreach opcode h site x ->YN site f args ->QJ.entry_call x f args body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->forall p,Y7H ev p ->memory z p=memory x p) ->evaluate(Yz,o)=(None,t) ->YF t ev/\Yl t ev 112=Yl o ev 112/\ (forall x,w2n ev+280<=w2n x ->memory t x=memory o x).
Proof.
intros D boot Sys U P Map Site Fetch Bo Loc Floor Order Time Io Journal Last Run.
destruct(YaL _ _ _(proj1 Bo))as((Fr&Gap&_) &_).
refine(YgTK main start o t ev rec lower(proj1(proj1(proj1(proj1(proj2 Bo)))))Site Fetch Map Fr Gap Time _ Run).
intros h site f args x body ls rt v z Hit Eq Name At Here En Call Bound addr Watch.
destruct(YgTL input ctxt initial k main start h o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower D Sys Hit U P Site Eq Bo Time addr Watch)as(High&Place&Witness).
pose proof(path_mapped _ _ _ _ Map Hit)as M.
pose proof(Ygq o o h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b Eq Bo)as B.
pose proof(reached_trans _ _ _ _ _ _ Sys Hit)as Visit.
pose proof(Yaa _ _ _ _ At)as Atx.
pose proof(path_mapped _ _ _ _ M Atx)as Mx.
pose proof(YeX _ _ _ _ _ _ _ _ _ Atx Here En)as Into.
pose proof(Witness _ _ _ _ Into Call Bound)as Safe.
destruct Name as[<-|[<-|[<-|[<-|Other]]]].
- destruct(destruct_warm_site h x o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b site args M B At Here)as(Bx&Addr& ->).
destruct En as(vs&Read&L&_).
cbn[extra.OPT_MMAP eval]in Read;unfold Ya in Addr;rewrite Addr in Read;injection Read as<-.
assert(Fn:FLOOKUP Yi(strlit "warm_address")=Some([(strlit "addr",One)],(Yh guestFn_warm_address,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mx),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- _|discriminate L].
lazymatch type of Call with evaluate(_,?st)=_=>set(y:=st)in*end.
destruct(YgT4 y z o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b v Mx(Ygq o x y root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b eq_refl Bx)eq_refl Call)as(_&Frame&Keep).
exact(Keep addr High).
- destruct(YVj h x o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b site args M B Floor At Here)as(Ix&Addr& ->).
destruct En as(vs&Read&L&_).
cbn[extra.OPT_MMAP eval]in Read;unfold Ya in Addr;rewrite Addr in Read;injection Read as<-.
assert(Fn:FLOOKUP Yi(strlit "is_account_alive")=Some([(strlit "addr",One)],(Yh guestFn_is_account_alive,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mx),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- _|discriminate L].
lazymatch type of Call with evaluate(_,?st)=_=>set(y:=st)in*end.
pose proof(Yi1 x y bs pl rows n bo arr tx log builder msg fence first Ix eq_refl eq_refl eq_refl)as Ty.
assert(Sep:YcG bs(ev+n2w 240)%w).
{ destruct Fr as(Pf&Rf&_).
change scratchEnd with 2965299200 in Rf.
assert(Off:w2n(ev+n2w 240)%w=w2n ev+240)by(apply Yo;change(dimword 64)with 18446744073709551616;lia).
assert(Hi:w2n Yy<=w2n(ev+n2w 240)%w)by(rewrite Off;change(w2n Yy)with scratchStart;lia).
assert(Fit:w2n(ev+n2w 240)%w+20<=dimword 64)by(rewrite Off;change(dimword 64)with 18446744073709551616;lia).
exact(or_intror(conj Hi Fit)). }
assert(Mode:Yem y bs tx(ev+n2w 240)%w).
{ destruct Sep as[Low|Hi];[exact(YpS y bs pl rows n bo arr tx log builder msg fence first _ Ty Low)|now left]. }
destruct(Ygr y bs tx _(proj2(proj2 Ty))Mode)as(Tx&Bl).
exact(YgT6 y z v addr _ bs pl rows n bo arr tx log builder msg fence first Mx(proj1 Ty)Tx eq_refl High Safe Call).
- destruct(YgS6 input ctxt initial k h x o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b site args lower body ls rt v z D Visit U P M Eq B Loc Floor Order At Here En Call Bound)as(key&Key&Ix&Ax& ->).
destruct En as(vs&Read&L&_).
cbn[extra.OPT_MMAP eval]in Read;unfold Ya in Ax;rewrite Ax in Read;injection Read as<-.
assert(Fn:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mx),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- _|discriminate L].
lazymatch type of Call with evaluate(_,?st)=_=>set(c:=st)in*end.
pose proof(Yi1 x c bs pl rows n bo arr tx log builder msg fence first Ix eq_refl eq_refl eq_refl)as Tc.
assert(Mode:Yem c bs tx key).
{ destruct Key as[Low|Hi];[exact(YpS c bs pl rows n bo arr tx log builder msg fence first _ Tc Low)|now left]. }
destruct(Ygr c bs tx _(proj2(proj2 Tc))Mode)as(Tx&Bl).
exact(YgT5 input ctxt initial k c z v addr bs pl rows n bo arr tx log builder msg fence first D(reached_trans _ _ _ _ _ _ Visit Into) (proj1 Tc)key Tx eq_refl High Safe Call).
- destruct(destruct_move_site input ctxt initial k main start o h site args x body ls rt v z root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower D Sys U P Map Site Fetch Bo Loc Order Floor Time Io Journal Hit Eq At Here En Call Bound)as(_&T&Cov&_&Keep).
exact(Keep addr High Safe).
- exact(Last h site f args x body ls rt v z Hit Eq Other At Here En Call Bound addr Watch).
Qed.
End QbZf.
Module QbZg.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import extra.
Import QAV QbY6 QbYF Qh1 QT Qag Qck Qaa Qao QfB QaG Qah QQ QB6 Qac Qgi Qaq QJ QY QN Qdf SiteTracker QG.
Open Scope N_scope.
Local Abbreviation emitter:=(Yh guestFn_emit_transfer_log).
Local Opaque evaluate Yi guestAst.
Local Abbreviation opcode:=(Yh guestFn_op_selfdestruct).
Lemma YgTN {F}(s x:state 64 F)ev rec a:YcF s ev rec ->YH ev ->YgPS s x ev ->w2n ev<=w2n a ->Yjl x ev(fun p=>p=a \/p=(ev+n2w 88)%w).
Proof.
intros(tab&keys&nodes&ord&max&size&stride&_&_&_& (l&data&n&cap&Slot& (Ptr&Len&Cap) &Floor&Gap&Pos&Fit&Top&_) &_) (_&Roof&_) (Pub&Head)Above.
change scratchEnd with 2965299200 in Roof.
specialize(Head l Slot).
exists l,data,n,cap;split;[exact(eq_trans Pub Slot)|].
split;[unfold Yfa;repeat split;rewrite Head by(cbn;auto);assumption|].
refine(conj Floor(conj Gap(conj Pos(conj Fit(conj Top _))))).
intros p Choice Cell.
assert(High:w2n ev<=w2n p).
{ destruct Choice as[->| ->];[exact Above|rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia]. }
destruct Cell as[(i&I& ->)|Range];[|lia].
assert(Bd:i<=16)by(cbn in I;lia).
rewrite Yo in High by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
Lemma YgTO input ctxt s0 k s h x z ev rec bs pl rows n bo arr tx log builder msg fence first q args body ls rt v:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start opcode h ->YH ev ->YF h ev ->YcF s ev rec ->YgPS s x ev ->Ybu x bs pl rows n bo arr tx log builder msg fence first ->lreach opcode h q x ->YN q(strlit "emit_transfer_log")args ->QJ.entry_call x(strlit "emit_transfer_log")args body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->forall a,w2n ev<=w2n a ->memory z a=memory x a.
Proof.
intros D start Root Fr Ev Packet Header Tables Trail Here En Call a Above.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M Root)as Mh.
pose proof(Yaa _ _ _ _ Trail)as At.
pose proof(path_mapped _ _ _ _ Mh At)as Mx.
pose proof(YeX _ _ _ _ _ _ _ _ _ At Here En)as Into.
pose proof(eq_trans(proj2(Yai _ _(proj1 active_writer_table)_ _ _ _(proj1 Mh)Yv8 At))Ev)as Ex.
destruct En as(vs&_&L&_).
assert(Fn:FLOOKUP Yi(strlit "emit_transfer_log")=Some([(strlit "sender",One);(strlit "recipient",One);(strlit "amount",Comb[One;One;One;One])],(emitter,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mx),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- _|discriminate L].
lazymatch type of Call with evaluate(_,?st)=_=>set(y:=st)in*end.
destruct Tables as((top&old&fresh&warm&Ptr&A&Hi&BT&TF&FM&MF&FH&_) &_&_&Links).
pose proof Fr as(Pf&_).
assert(High:scratchStart<=w2n a)by lia.
exact(YgPs input ctxt s0 k y z ev top v a D M(reached_trans _ _ _ _ _ _ Root Into)Fr Ex Ptr Hi(or_intror High) (YgTN s x ev rec a Packet Fr Header Above)Call).
Qed.
End QbZg.
Module QbZh.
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
Import Qjc QLN QbYH QbZ2 QbZY QbZW QbZ1 QbYJ Qb8R QbWk QDp Qro Qas QZ QT Qan QaF QfB QaG QaM QQ Qa9 Qbz Qac Qai QJ Qab QY QN QG QbZb.
Import SiteTracker.
Import QbZc QbZf QbZg QbZ5 Qaa QJD.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation opcode:=(Yh guestFn_op_selfdestruct).
Theorem YgTP input ctxt initial k main start s t base address lo kb root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first a b lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let boot:=set_clock k initial in reached QG.entry_call boot main start ->YB QG.entry_call boot lower ->YA QG.entry_call boot lower ->mapped start ->reached main start Yz s ->eval s Yaq=Some(ValWord(n2w 255)) ->Yck s root stack ev rec tail l bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first a b s ->Yzm s ev msg bs ->Yal bs tx ->w2n YG<=w2n bs ->lower<=clock(snd(evaluate(main,start))) ->storage_layout base s bs pl rows n bo arr tx log buf address msg fence first lo kb ->Ysd msg tx s ->Ygm s tx ->Yko s bs tx msg fence first ev ->evaluate(Yz,s)=(None,t) ->YfW s t tx msg/\ YF t ev/\Yl t ev 112=Yl s ev 112/\ (forall x,w2n ev+280<=w2n x ->memory t x=memory s x).
Proof.
intros D boot Sys U P M Site Fetch B Loc Order Floor Time Layout Orders Links Log Run.
split;[exact(YgTG input ctxt initial k main start s t base address lo kb root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first a b lower D Sys U P M Site Fetch B Loc Order Floor Time Layout Orders Links Log Run)|].
destruct(YfyT base s bs pl rows n bo arr tx log buf address msg fence first lo kb Layout(proj1(proj2(proj2(proj2 B))))Orders Links)as(Init&Journal).
refine(YgTM input ctxt initial k main start s t root stack ev rec tail l bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first a b lower D Sys U P M Site Fetch B Loc Floor Order Time Init Journal _ Run).
intros h site f args x body ls rt v z Hit Eq Name At Here En Call Bound p Watch.
pose proof(proj1(proj1(proj1(proj2(proj2 B)))))as Ev.
assert(Packet:YcF s ev rec)by exact(proj1(proj1(proj2(proj1(proj1(proj2 B)))))).
destruct(YaL _ _ _(proj1 B))as((Fr&_) &_).
assert(Eh:YF h ev)by(unfold YF;rewrite(f_equal(@globals 64 _)Eq:globals h=globals s);exact Ev).
assert(Above:w2n ev<=w2n p).
{ destruct Watch as[->|Hi];[|lia].
destruct Fr as(_&Roof&_);change scratchEnd with 2965299200 in Roof.
rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia. }
destruct Name as[<-|[<-|[]]].
- pose proof(YgT7 input ctxt initial k main start h x s root stack ev rec tail l bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first a b lower D Sys Hit U P M Site Fetch Eq B Loc Floor Order Time Init Journal(YDS h x site args At Here))as Prefix.
assert(Slot:Yl s ev 88=Word l)by exact(proj2(proj2(proj2(proj1(proj1(proj2 B)))))).
pose proof(YG8 s x ev l Slot(fun q W=>proj2(proj2(Prefix q(or_introl W)))))as Header.
exact(YgTO input ctxt initial k s h x z ev rec bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first site args body ls rt v D(reached_trans _ _ _ _ _ _ Sys Hit)Fr Eh Packet Header(proj1(Prefix _(or_introl(or_introl eq_refl))))At Here En Call p Above).
- destruct(YgTE input ctxt initial k main start s base address lo kb root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first a b lower D Sys U P M Site Fetch B Loc Order Floor Time Layout Orders Links Log(fun h' mid H E Path=>YgTD input ctxt initial k main start h' mid s root stack ev rec tail l bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first a b lower D Sys H U P M Site Fetch E B Loc Floor Order Time Init Journal Path)h site args x Hit Eq At Here)as(Hx&Cov&Cells).
destruct(proj1(proj1(proj2(proj2(proj2 B)))))as(hp&old&fresh&warm&Ptr&_&Hi&BT&TF&FM&MF&FH&_).
pose proof(path_mapped _ _ _ _ M Hit)as Mh.
pose proof(path_mapped _ _ _ _ Mh(Yaa _ _ _ _ At))as Mx.
pose proof(path_mapped _ _ _ _ M Site)as Ms.
destruct(YgSP s h x z ev rec tail bs tx msg fence first hp site args body ls rt v Mh Eh Fr(proj1(proj2(proj1(proj2 B))))Ptr ltac:(lia)ltac:(lia)Packet Cov(eq_trans(proj2 Mx)(eq_sym(proj2 Ms)))Cells Hx At Here En Call)as(_&_&Keep).
exact(Keep p Above).
Qed.
End QbZh.
Module QbZi.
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
Import QEg Qjo QbTD QbNz QbTx Qb9g QT Qa2 QU FirstDirectRows QQ QtS Qb9j Qac Qai QhN Q6U QJ QaV QbX Qab QEv QY QaK QN QG Qad.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation original:=(Yh guestFn_get_storage_original).
Theorem YgTQ input ctxt s0 k lower sys mark marked before done_ bs pl rows n bo arr tx log builder msg fence first addr value v ws item kb sp watch:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start main sys ->reached main sys Ycu before ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->Ya6 start ws ->FLOOKUP(globals sys)(strlit "bs")=Some(ValWord bs) ->w2n bs<=w2n Yy ->YmF sp(globals mark) ->scratchStart<=w2n watch ->w2n sp<=w2n watch ->mapped mark ->Yam mark bs pl rows n bo arr tx log builder msg fence first ->YbS mark ws item kb bs pl rows n bo arr tx log builder msg fence first ->Yfn mark bs addr ->Ya mark(strlit "addr")addr ->evaluate(Yh guestFn_record_pre_state_read,mark)=(Some(panSem.Return value),marked) ->Yj before=Yj marked ->evaluate(Ycu,before)=(Some(panSem.Return v),done_) ->lower<=clock done_ ->memory done_ watch=memory mark watch.
Proof.
intros D start main Map Base Sys Visit U P Work Bs Limit Ptr High Bound Mk Tk Cache Key K Write Next Read End.
assert(PtrB:YmF sp(globals before)).
{ rewrite(f_equal(@globals 64 _)Next:globals before=globals marked).
unfold YmF,scratch_key.
rewrite(YbN(strlit "scratch_ptr")_(@YnJ HostMemory(strlit "scratch_ptr")) (Yh guestFn_record_pre_state_read)ltac:(vm_compute;reflexivity)mark marked _(proj1 Mk)Write).
exact Ptr. }
pose proof(Yfx4 mark marked bs pl rows n bo arr tx log builder msg fence first ws item kb addr value Cache Key Mk K Write)as Ck.
pose proof(YcT marked before ws item kb bs pl rows n bo arr tx log builder msg fence first Next Ck)as Cb.
pose proof(proj1 Cb)as(hp&Heap&_&Lim&_&WC).
rewrite(YgHH input ctxt s0 k sys before hp lower ws item done_ v sp(w2n watch)bs D Map Base Sys Visit U P Work Heap Lim WC Bs Limit PtrB High Bound Read End watch(N.le_refl _)).
rewrite(f_equal(@memory 64 _)Next:memory before=memory marked).
exact(Yf3c mark marked bs pl rows n bo arr tx log builder msg fence first value Tk Mk Write watch High).
Qed.
Theorem YgTR input ctxt s0 k lower sys c t bs pl rows n bo arr tx log builder msg fence first addr v ws item kb sp watch:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start main sys ->reached main sys original c ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->Ya6 start ws ->FLOOKUP(globals sys)(strlit "bs")=Some(ValWord bs) ->w2n bs<=w2n Yy ->YmF sp(globals c) ->scratchStart<=w2n watch ->w2n sp<=w2n watch ->Yam c bs pl rows n bo arr tx log builder msg fence first ->YbS c ws item kb bs pl rows n bo arr tx log builder msg fence first ->Yfn c bs addr ->Ya c(strlit "addr")addr ->evaluate(original,c)=(Some(panSem.Return v),t) ->lower<=clock t ->memory t watch=memory c watch.
Proof.
intros D start main Map Base Sys At U P Work Bs Limit Ptr High Below R Cache Key Addr Run Time.
pose proof(path_mapped _ _ _ _ Map(reached_trans _ _ _ _ _ _ Sys At))as M.
destruct(Y19 original c c t addr v(reached_root _ _) (proj1 M)Addr Run)as[Frame|(mark&marked&before&done_&value&AtMark&Entry&K&Write&Next&Ab&AtWitness&Read&Exit)].
- now rewrite(f_equal(@memory 64 _)Frame:memory t=memory c).
- rewrite(f_equal(@memory 64 _)Exit:memory t=memory done_),<-(f_equal(@memory 64 _)Entry:memory mark=memory c).
pose proof(YaP _ _ _ _ AtWitness)as Bound;rewrite Run,Read in Bound;cbn[snd]in Bound.
refine(YgTQ input ctxt s0 k lower sys mark marked before done_ bs pl rows n bo arr tx log builder msg fence first addr value v ws item kb sp watch D Map Base Sys(reached_trans _ _ _ _ _ _ At AtWitness)U P Work Bs Limit ltac:(rewrite(f_equal(@globals 64 _)Entry:globals mark=globals c);exact Ptr)High Below(path_mapped _ _ _ _ M AtMark)_(YcT c mark ws item kb bs pl rows n bo arr tx log builder msg fence first Entry Cache) (YiX c mark bs addr Entry Key)K Write Next Read ltac:(lia)).
exact(Yha c mark _ _ _ _ _ _ _ _ _ _ _ _ R(f_equal(@memory 64 _)Entry)(f_equal(@globals 64 _)Entry) (f_equal(@memaddrs 64 _)Entry)(f_equal(@be 64 _)Entry)).
Qed.
End QbZi.
Module QbZj.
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
Import QbNs QEg Qjo QbNO QbNN QzT Qui QFj QbNr QbNz QbNg QbFL QbNy QbFM QbFK Qas QT QEr QU Qbe Qec FirstDirectRows Qw5 Qvx QgY QaE QsF QQ Qa9 QtS Qb9j Qac QJ Qab QEv QN SiteTracker Qay Qby QH0 QaA QanD Qad.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Theorem YgTS {F}(head c t:state 64 F)bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items addr v ws cache kb:let builder:=BuilderKeyBuffer buf in let G:=Ybz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in let R:=fun x=>YbL x bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items in mapped c ->Ya c(strlit "addr")addr ->FLOOKUP(globals c)sk_key=Some(ValWord(YD bs)) ->Yal bs tx ->w2n pl+64<=w2n bs ->w2n(YD bs)+64<=w2n log ->w2n log+YP<=w2n tx ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->YbS c ws cache kb bs pl rows n bo arr tx log builder msg fence first ->Yfn c bs addr ->G c ->R c ->evaluate(YfV,c)=(Some(panSem.Return v),t) ->exists mid last,lreach YfV c YCE mid/\ evaluate(YCE,mid)=(Some(panSem.Return v),last) /\Yj t=Yj last/\ ((forall sp,YmF sp(globals c) ->YmF sp(globals mid)) /\ (forall a,scratchStart<=w2n a ->memory mid a=memory c a)) /\ Ya mid(strlit "addr")addr/\Yfn mid bs addr/\YbS mid ws cache kb bs pl rows n bo arr tx log builder msg fence first/\G mid/\R mid.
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
- pose proof(YkI bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop head c Gc)as Rc0.
pose proof Rc0 as(hp&_&_&_&_&_&Lim&_&TF&FM&MF&FH&_).
assert(Bound:w2n(YD bs)+52<=scratchStart)by(change(w2n Yy)with scratchStart in Lim;destruct Order;lia).
pose proof(lrs _ _ _ _ _ _ L(l_seql _ _ _))as Site.
pose proof(path_mapped _ _ _ _ M(Yaa _ _ _ _ Site))as Mx.
destruct(YbM _ _ x1 mid None Mark Logic.I)as(vs&b2&ls2&rt2&rv&y&A&D&E&_& ->).
lazymatch type of Mark with evaluate(panLang.Call _ _ ?xs,_)=_=>assert(Enter:QJ.entry_call x1(strlit "htab_set")xs b2 ls2 rt2)end.
{ exists vs;exact(conj A(conj D(Y5g _ _ _ _ _ Mark))). }
pose proof(YeVr c x1 _ _ _ b2 ls2 rt2 bs pl rows n bo arr tx log builder msg fence first _ _ M Rc0 Sk Order(N.le_refl _) (N.le_refl _)Site(conj eq_refl eq_refl)(or_introl eq_refl)Enter)as Ready.
split.
+intros sp Ptr;unfold YmF,scratch_key.
pose proof(QgY.lookup_body _ _ _ _ _ _ _ _ _(proj1 Mx)Enter Qw5.YeWu)as ->.
change(FLOOKUP(globals y)(strlit "scratch_ptr")=Some(ValWord sp)).
rewrite(eq_trans(YYo(set_locals ls2(dec_clock x1))y _(proj1 Mx)E(strlit "scratch_ptr")ltac:(cbn;tauto)) (f_equal(fun gs=>FLOOKUP gs(strlit "scratch_ptr"))G1));exact Ptr.
+intros a High;exact(eq_trans(YfYg x1 y _ b2 ls2 rt2 rv _ _ Mx Enter Ready E a High) (U1 a(or_intror(N.le_trans _ _ _ Bound High)))).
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
End QbZj.
Module QbZk.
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
Import QEg Qjo QbNN QbZi QzT QbZj Qui QbFM QbO4 Qas QT QU Qvx QaE QQ Qa9 QtS Qb9j Qac Qai QJ QaV QbX QEv QY QN SiteTracker QG Qay Qby Qad.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Theorem YgTT input ctxt s0 k lower sys head c t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items addr v ws cache kb sp watch:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start main sys ->reached main sys YfV c ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->Ya6 start ws ->FLOOKUP(globals sys)(strlit "bs")=Some(ValWord bs) ->w2n bs<=w2n Yy ->YmF sp(globals c) ->scratchStart<=w2n watch ->w2n sp<=w2n watch ->let builder:=BuilderKeyBuffer buf in let G:=Ybz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in let R:=fun x=>YbL x bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items in Ya c(strlit "addr")addr ->FLOOKUP(globals c)sk_key=Some(ValWord(YD bs)) ->Yal bs tx ->w2n pl+64<=w2n bs ->w2n(YD bs)+64<=w2n log ->w2n log+YP<=w2n tx ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->YbS c ws cache kb bs pl rows n bo arr tx log builder msg fence first ->Yfn c bs addr ->G c ->R c ->evaluate(YfV,c)=(Some(panSem.Return v),t) ->lower<=clock t ->memory t watch=memory c watch.
Proof.
intros D start main Map Base Sys At U P Work Bs Limit Ptr High Below builder G R Addr Sk Order PL Gap After O BA Low Cache Key Gc Rc Run Time.
pose proof(path_mapped _ _ _ _ Map(reached_trans _ _ _ _ _ _ Sys At))as M.
destruct(YgTS head c t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items addr v ws cache kb M Addr Sk Order PL Gap After O BA Low Cache Key Gc Rc Run)as(mid&last&L&End&Close& (Sp&Mem) &A&Km&Cm&Gm&Rm).
rewrite(f_equal(@memory 64 _)Close:memory t=memory last),<-(Mem watch High).
pose proof(Yaa _ _ _ _ L)as Visit.
destruct(Yfxz YfV c mid last addr v Visit(proj1(path_mapped _ _ _ _ M Visit))A End)as[Frame|(mark&marked&before&done_&value&AtMark&Entry&K&Write&Next&Ab&AtWitness&Read&Exit)].
- now rewrite(f_equal(@memory 64 _)Frame:memory last=memory mid).
- rewrite(f_equal(@memory 64 _)Exit:memory last=memory done_),<-(f_equal(@memory 64 _)Entry:memory mark=memory mid).
pose proof(YaP _ _ _ _ AtWitness)as Bound;rewrite Run,Read in Bound;cbn[snd]in Bound.
exact(YgTQ input ctxt s0 k lower sys mark marked before done_ bs pl rows n bo arr tx log builder msg fence first addr value v ws cache kb sp watch D Map Base Sys(reached_trans _ _ _ _ _ _ At AtWitness)U P Work Bs Limit ltac:(rewrite(f_equal(@globals 64 _)Entry:globals mark=globals mid);exact(Sp sp Ptr))High Below(path_mapped _ _ _ _ M AtMark) (YkI bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop head mark(Ycv head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop mid mark Entry Gm)) (YcT mid mark ws cache kb bs pl rows n bo arr tx log builder msg fence first Entry Cm) (YiX mid mark bs addr Entry Km)K Write Next Read ltac:(lia)).
Qed.
End QbZk.
Module QbZl.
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
Import Qbc QVg QFG QbWk QbNj QbUW Qey QZ QT QU QCF QDD Qaa Qao Qow Qgo QQ Qkm Qaj QjN QN SiteTracker QaA.
Import QCO.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
  Definition Yr9(ev cm kb:word 64):Prop:= (w2n(cm+n2w 32)%w+8<=scratchStart \/w2n ev+280<=w2n(cm+n2w 32)%w) /\ w2n kb+32<=w2n(cm+n2w 32)%w.
Lemma YgTU(s:state 64 HostMemory.HostMemory)ev bs pl rows n bo arr tx log builder msg fence first kb:YH ev ->w2n kb+32<=w2n bs ->Yd7 s bs pl rows n bo arr tx log builder msg fence first ->Yzm s ev msg bs ->exists cm target,Yl s ev 112=Word cm/\Yl s cm 32=Word target/\ Yr9 ev cm kb/\Yem s bs tx target.
Proof.
intros(Lo&_&_)Low Ix(cm&target&Ptr&Cell&Key&Place).
exists cm,target;split;[exact Ptr|split;[exact Cell|split]].
- change(scratchStart<=w2n ev)in Lo.
pose proof(proj1 Ix)as(hp&_&_&_&_&_&Max&BT&TF&FM&MF&FH&_).
change(w2n hp<=scratchStart)in Max.
destruct Place as[->|High];unfold Yr9;[rewrite Yo by(pose proof(w2n_lt hp);lia)|];lia.
- destruct Key as[Before|High];[exact(YpS s bs pl rows n bo arr tx log builder msg fence first target Ix Before)|now left].
Qed.
Lemma YgTV {F}(h x:state 64 F)ev cm target kb:mapped h ->YH ev ->FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->w2n kb+32<=scratchStart ->Yr9 ev cm kb ->Yl h ev 112=Word cm ->Yl h cm 32=Word target ->lreach(Yh guestFn_op_sload)h YfwX x ->Ya x(strlit "target")target.
Proof.
intros M Fr Ev Kb Fit(Top&Away)Ptr Cell L.
pose proof(proj1 M)as C.
pose proof(YtQ ev Fr)as(End&Lo).
change scratchEnd with 2965299200 in End.
assert(Small:scratchStart<dimword 64)by(vm_compute;reflexivity).
cbn[Yh guestFn_op_sload body]in L.
apply Ygc in L;destruct L as[[E0 _]|(b1&ls1&rt1&v1&z1&En1&Run1&_&_&L)];[discriminate E0|].
destruct(YeVf h b1 ls1 rt1 v1 z1 ev C Ev En1 Run1)as(G1&D1&B1&C1&M1).
set(x1:=set_var(strlit "kv")v1(set_locals(locals h)z1))in L.
apply YmG in L;destruct L as[[E0 _]|(v2&Ev2&_&L)];[discriminate E0|].
cbn[eval]in Ev2;change(FLOOKUP(globals z1)(strlit "evm_key_buf")=Some v2)in Ev2;rewrite G1,Kb in Ev2;injection Ev2 as<-.
set(x2:=set_var(strlit "key")(ValWord kb)x1)in L.
apply YeE in L;destruct L as[[E0 _]|[L|(x3&E3&L)]];[discriminate E0|destruct(call_leaf _ _ _ _ _ L)as(E0&_);discriminate E0|].
destruct(YeVh x2 x3 _ _ kb(eq_trans C1 C)ltac:(unfold x2;lk;reflexivity)ltac:(lia)E3)as(G3&D3&B3&C3&L3&M3).
assert(Mx:mapped x3).
{ split;[exact(eq_trans C3(eq_trans C1 C))|rewrite D3;change(memaddrs z1=ordinaryDomain);rewrite D1;exact(proj2 M)]. }
assert(Ex:FLOOKUP(globals x3)(strlit "ev")=Some(ValWord ev))by(rewrite G3;change(FLOOKUP(globals z1)(strlit "ev")=Some(ValWord ev));now rewrite G1).
assert(Off:forall i,i<=112 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros;apply Yo;change(dimword 64)with 18446744073709551616;lia).
assert(Px:Yl x3 ev 112=Word cm).
{ unfold Yl;rewrite M3 by(right;rewrite Off by lia;lia);change(memory z1(ev+n2w 112)%w=Word cm).
rewrite M1;[exact Ptr|intros E;apply(f_equal w2n)in E;rewrite !Off in E by lia;lia]. }
assert(Cx:Yl x3 cm 32=Word target).
{ unfold Yl;rewrite M3 by(now right);change(memory z1(cm+n2w 32)%w=Word target).
rewrite M1;[exact Cell|intros E;apply(f_equal w2n)in E;rewrite Off in E by lia;lia]. }
apply YmG in L;destruct L as[[E0 _]|(v4&Val&_&L)];[discriminate E0|].
assert(V:[v4]=[ValWord target]).
{ apply(YfZG x3 ev cm target _ Mx Fr Ex Px Cx).
change(eval x3 YGx=Some v4)in Val;cbn[OPT_MMAP];now rewrite Val. }
injection V as ->.
unfold Ya;lazymatch type of L with lreach ?root _ _ _=>rewrite(Yjq(strlit "target")root _ _ _ ltac:(vm_compute;reflexivity)L)end.
lk;reflexivity.
Qed.
Lemma YXA {F}(h x:state 64 F)ev cm target kb:mapped h ->YH ev ->FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->w2n kb+32<=scratchStart ->Yr9 ev cm kb ->Yl h ev 112=Word cm ->Yl h cm 32=Word target ->lreach(Yh guestFn_op_sstore)h YpQ x ->Ya x(strlit "target")target.
Proof.
intros M Fr Ev Kb Fit(Top&Away)Ptr Cell L.
pose proof(proj1 M)as C.
pose proof(YtQ ev Fr)as(End&Lo).
change scratchEnd with 2965299200 in End.
assert(Small:scratchStart<dimword 64)by(vm_compute;reflexivity).
cbn[Yh guestFn_op_sstore body]in L.
apply YeE in L;destruct L as[[E0 _]|[L|(u&Require&L)]];[discriminate E0|destruct(call_leaf _ _ _ _ _ L)as(E0&_);discriminate E0|].
assert(Data:Yx u=Yx h).
{ destruct(YbM _ _ _ _ _ Require Logic.I)as(vs&pc&ls&rt&val&mid&Args&Look&Call&_& ->).
rewrite C in Look.
exact(Yb3 8(strlit "require_not_static")ltac:(vm_compute;reflexivity)vs pc ls rt Look(set_locals ls(dec_clock h))mid _ C Call). }
pose proof(f_equal fst Data:memory u=memory h)as Mu.
pose proof(f_equal snd Data:globals u=globals h)as Gu.
pose proof(evaluate_code_invariant _ _ _ _ Require)as Cu.
pose proof(proj1(evaluate_invariants _ _ _ _ Require))as Du.
apply Ygc in L;destruct L as[[E0 _]|(b0&ls0&rt0&v0&z0&En0&Run0&_&_&L)];[discriminate E0|].
destruct(YeVf u b0 ls0 rt0 v0 z0 ev(eq_trans Cu C)ltac:(now rewrite Gu)En0 Run0)as(G0&D0&B0&C0&M0).
set(x0:=set_var(strlit "kv")v0(set_locals(locals u)z0))in L.
apply Ygc in L;destruct L as[[E0 _]|(b1&ls1&rt1&v1&z1&En1&Run1&_&_&L)];[discriminate E0|].
destruct(YeVf x0 b1 ls1 rt1 v1 z1 ev(eq_trans C0(eq_trans Cu C))ltac:(change(FLOOKUP(globals z0)(strlit "ev")=Some(ValWord ev));now rewrite G0,Gu)En1 Run1)as(G1&D1&B1&C1&M1).
change(globals z1=globals z0)in G1;rewrite G0,Gu in G1.
change(memaddrs z1=memaddrs z0)in D1;rewrite D0,Du in D1.
change(code z1=code z0)in C1;rewrite C0,Cu in C1.
assert(Keep:forall a,a<>(ev+n2w 16)%w ->memory z1 a=memory h a).
{ intros a A;rewrite M1 by exact A;change(memory z0 a=memory h a);now rewrite M0,Mu. }
set(x1:=set_var(strlit "new_value")v1(set_locals(locals x0)z1))in L.
apply YmG in L;destruct L as[[E0 _]|(v2&Ev2&_&L)];[discriminate E0|].
cbn[eval]in Ev2;change(FLOOKUP(globals z1)(strlit "evm_key_buf")=Some v2)in Ev2;rewrite G1,Kb in Ev2;injection Ev2 as<-.
set(x2:=set_var(strlit "key")(ValWord kb)x1)in L.
apply YeE in L;destruct L as[[E0 _]|[L|(x3&E3&L)]];[discriminate E0|destruct(call_leaf _ _ _ _ _ L)as(E0&_);discriminate E0|].
destruct(YeVh x2 x3 _ _ kb(eq_trans C1 C)ltac:(unfold x2;lk;reflexivity)ltac:(lia)E3)as(G3&D3&B3&C3&L3&M3).
assert(Mx:mapped x3).
{ split;[exact(eq_trans C3(eq_trans C1 C))|rewrite D3;change(memaddrs z1=ordinaryDomain);rewrite D1;exact(proj2 M)]. }
assert(Ex:FLOOKUP(globals x3)(strlit "ev")=Some(ValWord ev))by(rewrite G3;change(FLOOKUP(globals z1)(strlit "ev")=Some(ValWord ev));now rewrite G1).
assert(Off:forall i,i<=112 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros;apply Yo;change(dimword 64)with 18446744073709551616;lia).
assert(Px:Yl x3 ev 112=Word cm).
{ unfold Yl;rewrite M3 by(right;rewrite Off by lia;lia);change(memory z1(ev+n2w 112)%w=Word cm).
rewrite Keep;[exact Ptr|intros E;apply(f_equal w2n)in E;rewrite !Off in E by lia;lia]. }
assert(Cx:Yl x3 cm 32=Word target).
{ unfold Yl;rewrite M3 by(now right);change(memory z1(cm+n2w 32)%w=Word target).
rewrite Keep;[exact Cell|intros E;apply(f_equal w2n)in E;rewrite Off in E by lia;lia]. }
apply YmG in L;destruct L as[[E0 _]|(v4&Val&_&L)];[discriminate E0|].
assert(V:[v4]=[ValWord target]).
{ apply(YfZG x3 ev cm target _ Mx Fr Ex Px Cx).
change(eval x3 YGx=Some v4)in Val;cbn[OPT_MMAP];now rewrite Val. }
injection V as ->.
unfold Ya;lazymatch type of L with lreach ?root _ _ _=>rewrite(Yjq(strlit "target")root _ _ _ ltac:(vm_compute;reflexivity)L)end.
lk;reflexivity.
Qed.
End QbZl.
Module QbZm.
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
Import QaC QhV QLN QZ Qaa Qbb Qcy QaK Qaiq QN Qat Qay QaT QbC Qa0.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Lemma YgTW {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first:let buf:=YD bs in w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->globals t=globals s ->memaddrs t=memaddrs s ->be t=be s ->YdV s t(w2n buf)52 ->Yam s bs pl rows n bo arr tx log builder msg fence first ->YfW s t tx msg.
Proof.
intros buf Low High G D B W RM.
pose proof RM as(hp&old&fresh&warm&Lay).
pose proof Lay as(H&A&Max&_&TF&FM&Top&Fit&_&_&_&Tx&_&Group&_).
pose proof(YdZw s t bs pl rows n bo arr tx log builder msg fence first RM Low High G D B W)as Rt.
refine(YgMs s t bs pl rows n bo arr tx log builder msg fence first Rt D B _ _ _).
- unfold Yl;apply W;rewrite Yo by(pose proof(w2n_lt hp);lia);lia.
- intros spec Kind;assert(Small:record_offset spec<=56)by(destruct Kind as[->| ->];cbn;lia).
unfold Yl;apply W;rewrite Yo by(pose proof(w2n_lt hp);lia);lia.
- intros spec Kind h r Ph Slot Tr b len a Seg Cell.
assert(Member:List.In spec tx_rows)by(destruct Kind as[->| ->];cbn[tx_rows List.In];tauto).
destruct(Ybq _ _ _ _ spec Tx Member)as(pre&q&rest&Eq&Binding).
assert(I:List.In q((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;right;rewrite Eq;apply in_elt).
pose proof(proj2(proj1 Binding))as Read;rewrite Slot in Read;injection Read as Same.
pose proof(Ya9 s h hp r q(proj1 Tr) (proj1(proj1 Group q I))Same)as Id;subst q.
assert(Buf:YS bs pl rows n bo arr tx log builder fence first buf 64).
{ left;apply active_key_region. }
pose proof(proj2(proj1 Group r I)buf 64 b len Buf Seg)as Away.
unfold YU in Away;unfold YC in Cell;apply W;lia.
Qed.
End QbZm.
Module QbZn.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import panLang.
Import QeF QEg Qjo QbNG QbNH Qb91 QbNz Qro QZ QU QQ Qa9 Qab Qcy QaK QN Qau Qay QaT Qae QdJ QbC Qa0 QcN.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Lemma YgTX {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first ws cache kb:Yam s bs pl rows n bo arr tx log builder msg fence first ->Yb7 s tx ->Ygm s tx ->YbS s ws cache kb bs pl rows n bo arr tx log builder msg fence first ->Yal bs tx ->mapped s ->Ya s(strlit "k")(YD bs) ->evaluate(Yec 24 "k",s)=(None,t) ->YbS t ws cache kb bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros Tables Fields((h&q&P&Q&R) &_)Prefix Order M K Run.
set(spec:=Build_record_table 24 52 56 32).
assert(Member:List.In spec tx_rows)by(unfold spec,tx_rows;cbn[List.In];tauto).
pose proof Tables as(hp&os&fs&warm&H&A&Lim&_&_&_&_&_&_&Tsg&_&Tx&_&Group&_).
destruct(Ybq s tx _ _ spec Tx Member)as(pre&item&post&Parts&Slot&Width&_).
set(tab:=Yq item).
set(key:=YD bs).
destruct(Yl4 s t 24 "k" tx tab key(proj1 M)Tsg Slot K Run)as(en&fin&ret&T&Key&V&Entry&Body&Exit).
assert(Me:mapped en)by(change(mapped(Yj en));rewrite Entry;exact M).
assert(SlotE:Yl en tx 24=Word tab)by(change(Yl(Yj en)tx 24=Word tab);rewrite Entry;exact(proj2 Slot)).
assert(Mark:Yfve en bs tx tab)by(right;exists spec;split;[exact Member|split;[cbn;tauto|exact SlotE]]).
apply(YcT fin t ws cache kb bs pl rows n bo arr tx log builder msg fence first Exit).
refine(Yfx2 en fin ws cache kb bs pl rows n bo arr tx log builder msg fence first tab key(n2w 1)ret(YcT s en ws cache kb bs pl rows n bo arr tx log builder msg fence first Entry Prefix)Mark _ Me T Key V Body).
apply Yfva.
assert(In:List.In item((os++fs)++warm))by(apply in_or_app;left;apply in_or_app;right;rewrite Parts;apply in_elt).
pose proof(proj2 Slot)as Read;change(Yl s tx 24=Word(Yq item))in Read.
change(Yl s tx 24=Word(Yq q))in Q;rewrite Q in Read;injection Read as Eq.
pose proof(Ya9 s h hp q item(proj1 R)(proj1(proj1 Group item In))Eq)as Id.
subst q;unfold Yn in H,P;rewrite H in P;injection P as<-.
exists hp,item;split;[change(Yn(Yj en)hp);rewrite Entry;exact H|].
split;[reflexivity|split;[exact(YiL s en hp item Entry R)|]].
apply(Yf1q true s hp item key R A).
pose proof(Fields spec _ Member Q)as Floor.
left;rewrite Width;change(record_key_size spec)with 52;unfold key;destruct Order;lia.
Qed.
End QbZn.
Module QbZo.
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
Import QeF Qro QZ QU QKh Qaa QaL Q8z QQ Qab Qcy QsM Qajc Qbi QaK QN Qat Qau Qb9O QaT Qae QdJ QbC Qa0 Qfk QcN.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
  Lemma YgTY {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first key:Yam s bs pl rows n bo arr tx log builder msg fence first ->Yb7 s tx ->Ygm s tx ->w2n key+64<=w2n tx ->mapped s ->Ya s(strlit "k")key ->evaluate(Yec 24 "k",s)=(None,t) ->Yam t bs pl rows n bo arr tx log builder msg fence first/\ Yl t msg 32=Yl s msg 32/\Ygm t tx.
Proof.
intros R Fields((hp&item&H&I&Tr) & (h&q&Hq&Q&Tq))Early M K Run.
set(sp:=Build_record_table 24 52 56 32)in*.
set(spec:=Build_record_table 56 20 24 8)in*.
pose proof R as(top&old&fresh&warm&Ptr&_&Max&_&TF&FM&MF&FH&_&Ts&_&Tx&_&Group&ND&_).
unfold Yn in H,Hq,Ptr;rewrite H in Ptr,Hq;injection Ptr as<-;injection Hq as<-.
assert(Sp:List.In sp tx_rows)by(unfold sp,tx_rows;cbn[List.In];tauto).
assert(Member:List.In spec tx_rows)by(unfold spec,tx_rows;cbn[List.In];tauto).
assert(Bind:forall row r,List.In row tx_rows ->Yl s tx(record_offset row)=Word(Yq r) ->YaR s hp r ->List.In r fresh/\Yao s tx(record_offset row)(Yq r) /\ Yau r=record_key_size row).
{ intros row r Mem Slot Ready.
destruct(Ybq _ _ _ _ row Tx Mem)as(pre&actual&rest&E&Sl&Width&_).
assert(In:List.In actual fresh)by(rewrite E;apply in_elt).
assert(InG:List.In actual((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;auto).
pose proof(proj2 Sl)as Read;rewrite Slot in Read;injection Read as Eq.
pose proof(Ya9 s hp hp r actual(proj1 Ready)(proj1(proj1 Group actual InG))Eq)as Id.
subst actual;auto. }
destruct(Bind sp item Sp I Tr)as(It&Sl&Width).
destruct(Bind spec q Member Q Tq)as(Iq&Sq&_).
pose proof(Fields sp _ Sp I)as Floor.
destruct(YdZv s t bs pl rows n bo arr tx log builder msg fence first sp "k" key item hp R Sp Sl H Tr ltac:(left;left;rewrite Width;cbn;lia)M K Run)as(Post& (stop&target&Hp&Grow&Addr&_&Tt) &Kept).
split;[exact Post|].
assert(Same:forall i,i<=56 ->Yl t tx i=Yl s tx i).
{ intros i Small;unfold Yl;apply(Kept tx 72);[left;right;split;reflexivity|].
unfold YC;rewrite Yo by(pose proof(w2n_lt hp);lia);lia. }
split.
- unfold Yl;apply(Kept fence(w2n first-w2n fence));[right;split;reflexivity|].
unfold YC;rewrite Yo by(pose proof(w2n_lt hp);lia);lia.
- split.
+exists stop,target;split;[exact Hp|split;[rewrite Same,Addr by(cbn;lia);exact I|exact Tt]].
+exists stop,q;split;[exact Hp|split;[rewrite Same by(cbn;lia);exact Q|]].
apply(YY8 t hp stop q);[|exact(proj1 Grow)].
destruct(Yl4 s t _ "k" tx(Yq item)key(proj1 M)Ts Sl K Run)as(en&fin&ret&T&Key&V&Entry&Body&Exit).
destruct(evaluate_invariants _ _ _ _ Body)as(D&_&B&_).
refine(YeU s t hp q Tq _ _ _).
*change(memaddrs(Yj t)=memaddrs(Yj s));rewrite Exit,<-Entry;exact D.
*change(be(Yj t)=be(Yj s));rewrite Exit,<-Entry;exact B.
*intros b len a Seg Cell.
assert(In:List.In item((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;auto).
assert(Qin:List.In q((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;auto).
rewrite map_app in ND;pose proof(proj1(YOF _ _ ND))as Dist;rewrite map_app in Dist.
pose proof(Yf3E s tx _ _ Tx(proj2(YOF _ _ Dist))sp spec _ _ Sp Member ltac:(discriminate)Sl Sq)as Ne.
pose proof(proj2 Group item q In Qin Ne)as Peer.
destruct(proj1 Tq)as(Base&_&Str&Rep).
destruct(YcI s hp _ _ _ _ Rep Base Str b len Seg)as(Low&Size&End).
change(memory(Yj t)a=memory(Yj s)a);rewrite Exit,<-Entry.
exact(Yla en fin hp item key(n2w 1)ret(proj1(YiL s en hp item Entry Tr))ltac:(change(Yn(Yj en)hp);rewrite Entry;exact H)Max ltac:(change(mapped(Yj en));rewrite Entry;exact M)T Key V Body b len a Low Size End(proj1(YfK _ _)Peer b len Seg)Cell).
Qed.
End QbZo.
Module QbZp.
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
Import QbNs QEg Qjo QbZm QbZn QbNr QbFM QbZo Qro QbFK QZ QT QEr QU Qbe Qec FirstDirectRows Qw5 Qaa QgY QQ Qa9 QtS Qb9j Qab QaK QN SiteTracker Qay Qby QH0 QaT QdJ Qa0 QaA.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Theorem YgTZ {F}(c t:state 64 F)bs pl rows n bo arr tx log builder msg fence first addr v ws cache kb:mapped c ->Ya c(strlit "addr")addr ->FLOOKUP(globals c)sk_key=Some(ValWord(YD bs)) ->Yal bs tx ->Yam c bs pl rows n bo arr tx log builder msg fence first ->Yb7 c tx ->Ygm c tx ->YbS c ws cache kb bs pl rows n bo arr tx log builder msg fence first ->Yfn c bs addr ->evaluate(YfV,c)=(Some(panSem.Return v),t) ->exists mid last,lreach YfV c YCE mid/\ evaluate(YCE,mid)=(Some(panSem.Return v),last) /\Yj t=Yj last/\ Ya mid(strlit "addr")addr/\Yfn mid bs addr/\ YbS mid ws cache kb bs pl rows n bo arr tx log builder msg fence first/\ Yam mid bs pl rows n bo arr tx log builder msg fence first/\ Yl mid msg 32=Yl c msg 32/\Ygm mid tx.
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
pose proof(Yfwm c1 z1 bs pl rows n bo arr tx log builder msg fence first addr Rc1 Order G1 D1 B1 U1(YiX c c1 bs addr eq_refl Key))as Kz.
assert(Mx:mapped x1)by exact(YI _ _ _ _ Run1 M).
split;[exact(Yfwn x1 mid bs pl rows n bo arr tx log builder msg fence first addr(YD bs)Rx(YiX z1 x1 bs addr eq_refl Kz)Mx(YaT _ _ _)Mark)|].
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
End QbZp.
Module QbZq.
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
Import Qjo QLN QZ QT Qb9F Qan Qaa Qah Qno QQ Qac Qai Q6U QJ QbX Qcy Qcv QY Qajc Qbi QN Qat Qau QG QbO9 Qb9d QasH QaT Qae QbC Qkh Qa0 Qfk Qd3.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Theorem YgTa input ctxt s0 k sys s t bs pl rows n bo arr tx log builder msg fence first ws item kb lower ret:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->reached(Yh guestFn_process_unchecked_system_transaction)sys Ycu s ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->w2n YG<=w2n pl ->w2n pl+64<=w2n bs ->Ybd start pl ->Ya6 start ws ->YbS s ws item kb bs pl rows n bo arr tx log builder msg fence first ->Yav(fun b n=>(b=tx/\n=72) \/(b=msg/\n=176))item ->evaluate(Ycu,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->YfW s t tx msg.
Proof.
intros D start Sys At U Pair Sponge PL Order Work((h&Ptr&_&_&_&Ready) &_&_&hp&old&fresh&warm&Lay&Sep)Gap Run Time.
pose proof Lay as(H&Al&Limit&BT&TF&FM&MF&FH&_&_&_&Tx&_&Group&_).
unfold Yn in Ptr,H;rewrite H in Ptr;injection Ptr as<-.
set(X:=fun b len=>(b=tx/\len=72) \/(b=msg/\len=176) \/exists r,List.In r fresh/\YV r b len).
assert(Sites:YFT s X).
{ refine(YDQ input ctxt s0 k sys s hp ws item lower X D Sys At U Pair H Limit Work Ready _ _).
- intros b len c count[A|[A|(r&In&Seg)]]Other;try solve[apply(Gap b len c count);auto].
assert(I:List.In r((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;auto).
apply(YCN item r);[intros a sz d l E F;apply(Sep r I a sz d l);[now right|exact F]|exact Seg|exact Other].
- rewrite Run;exact Time. }
destruct Work as(_&_&_&nib&Nib&_).
pose proof(Yka input ctxt s0 k sys Ycu s D Sys At)as Eq.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys At))as Ms.
destruct(Yh2 Ycu s t(w2n hp)ret(proj1 Ms)eq_refl eq_refl eq_refl(ex_intro _ hp(conj H(conj(N.le_refl _)Limit)))Run)as(top&P&Span).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
assert(W:forall b len a,X b len ->YC b len a ->w2n bs<=w2n b ->24<=len ->w2n b+len<=w2n hp ->memory t a=memory s a).
{ intros b len a I C Lo Size End.
assert(Low:88<=w2n pl)by(change(2701132496<=w2n pl)in Sponge;lia).
pose proof(Order nib Nib)as N;pose proof C as Bounds;unfold YC in Bounds.
apply(Yf3Y input ctxt s0 k sys s t ret nib hp a lower X D Sys At U Pair H Limit(eq_trans Eq Nib)ltac:(lia)ltac:(lia)).
- exists b,len;repeat first[assumption|split|lia].
- exact Sites.
- exact Run.
- exact Time. }
pose proof(w2n_lt hp)as Max.
split.
- unfold Yl;apply(W msg 176);[right;left;auto|unfold YC;rewrite Yo by lia;lia|lia|lia|lia].
- assert(Pass:forall spec,call_mark spec ->Ygy s tx spec ->Ygy t tx spec).
{ intros spec Kind(q&r&Hq&Slot&Tr).
unfold Yn in Hq;rewrite H in Hq;injection Hq as<-.
assert(Member:List.In spec tx_rows)by(destruct Kind as[->| ->];cbn[tx_rows List.In];tauto).
destruct(Ybq _ _ _ _ spec Tx Member)as(pre&actual&rest&E&Sl&_).
assert(In:List.In actual fresh)by(rewrite E;apply in_elt).
assert(I:List.In actual((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;auto).
pose proof(proj2 Sl)as Read;rewrite Slot in Read;injection Read as Id.
pose proof(Ya9 s hp hp r actual(proj1 Tr)(proj1(proj1 Group actual I))Id)as Same;subst actual.
exists top,r;split;[exact P|split].
- assert(Small:record_offset spec<=56)by(destruct Kind as[->| ->];cbn;lia).
rewrite<-Slot;unfold Yl;apply(W tx 72);[left;auto|unfold YC;rewrite Yo by lia;lia|lia|lia|lia].
- apply(YY8 t hp top r);[|exact(proj1 Span)].
refine(YeU s t hp r Tr Dom Byte _).
intros b len a Seg Cell.
destruct(proj1 Tr)as(Base&_&Str&Rep).
destruct(YcI s hp _ _ _ _ Rep Base Str b len Seg)as(_&Size&End).
pose proof(Yf2W s bs pl rows n bo arr tx log builder fence first hp _ r b len Group I Seg)as Lo.
apply(W b len a);[right;right;exists r;auto|exact Cell|lia|exact Size|exact End]. }
intros(A&B);split;[exact(Pass _(or_introl eq_refl)A)|exact(Pass _(or_intror eq_refl)B)].
Qed.
End QbZq.
Module QbZr.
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
Import QEg Qjo QLN QbYL QbZp QbZq QbNz QbFM QbO4 Qro QT QU Qan Qah QQ Qa9 QtS Qb9j Qac Qai Q6U Qgv QJ QbX QgT QY QaK QN Qau SiteTracker QG Qay Qby QdJ Qd3.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Theorem YgTb input ctxt s0 k sys c t bs pl rows n bo arr tx log builder msg fence first addr ws item kb lower v:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->reached(Yh guestFn_process_unchecked_system_transaction)sys YfV c ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->w2n YG<=w2n pl ->w2n pl+64<=w2n bs ->Ybd start pl ->Ya6 start ws ->YbS c ws item kb bs pl rows n bo arr tx log builder msg fence first ->Yav(fun b n=>(b=tx/\n=72) \/(b=msg/\n=176))item ->Ya c(strlit "addr")addr ->Yfn c bs addr ->FLOOKUP(globals c)sk_key=Some(ValWord(YD bs)) ->Yal bs tx ->Yb7 c tx ->Ygm c tx ->evaluate(YfV,c)=(Some(panSem.Return v),t) ->lower<=clock t ->YfW c t tx msg.
Proof.
intros D start Sys At U Pair Sponge PL Order Work Cache Gap Addr Key Sk Ord Fields Links Run Time.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys At))as Mc.
assert(R:Yam c bs pl rows n bo arr tx log builder msg fence first).
{ destruct Cache as(_&_&_&hp&o&f&w&Lay&_);exists hp,o,f,w;exact Lay. }
destruct(YgTZ c t bs pl rows n bo arr tx log builder msg fence first addr v ws item kb Mc Addr Sk Ord R Fields Links Cache Key Run)as(mid&last&L&End&Close&A&Km&Cm&Rm&Same&Lm).
refine(Yho c mid t tx msg(conj Same(fun _=>Lm))_).
refine(Yho mid last t tx msg _(YgV last t tx msg Close)).
pose proof(Yaa _ _ _ _ L)as Visit.
destruct(Yfxz YfV c mid last addr v Visit(proj1(path_mapped _ _ _ _ Mc Visit))A End)as[Frame|(mark&marked&before&done_&value&AtMark&Entry&K&Write&Next&Ab&AtWitness&Read&Exit)].
- exact(YgV mid last tx msg Frame).
- pose proof(path_mapped _ _ _ _ Mc AtMark)as Mm.
pose proof(Yfx4 mark marked bs pl rows n bo arr tx log builder msg fence first ws item kb addr value(YcT mid mark ws item kb bs pl rows n bo arr tx log builder msg fence first Entry Cm) (YiX mid mark bs addr Entry Km)Mm K Write)as Ck.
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
End QbZr.
Module QbZs.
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
Import QEg Qjo QLN QbYL QbZq QbTD QbNz QT QU Qan Qah QQ QtS Qb9j Qac Qai Q6U Qgv QJ QbX QgT QY QaK QN Qau QG Qd3.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation original:=(Yh guestFn_get_storage_original).
Theorem YgTc input ctxt s0 k sys c t bs pl rows n bo arr tx log builder msg fence first addr ws item kb lower v:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->reached(Yh guestFn_process_unchecked_system_transaction)sys original c ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->w2n YG<=w2n pl ->w2n pl+64<=w2n bs ->Ybd start pl ->Ya6 start ws ->YbS c ws item kb bs pl rows n bo arr tx log builder msg fence first ->Yav(fun b n=>(b=tx/\n=72) \/(b=msg/\n=176))item ->Ya c(strlit "addr")addr ->Yfn c bs addr ->evaluate(original,c)=(Some(panSem.Return v),t) ->lower<=clock t ->YfW c t tx msg.
Proof.
intros D start Sys At U Pair Sponge PL Order Work Cache Gap Addr Key Run Time.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys At))as Mc.
assert(R:Yam c bs pl rows n bo arr tx log builder msg fence first).
{ destruct Cache as(_&_&_&hp&o&f&w&Lay&_);exists hp,o,f,w;exact Lay. }
destruct(Y19 original c c t addr v(reached_root _ _) (proj1 Mc)Addr Run)as[Frame|(mark&marked&before&done_&value&AtMark&Entry&K&Write&Next&Ab&AtWitness&Read&Exit)].
- exact(YgV c t tx msg Frame).
- pose proof(path_mapped _ _ _ _ Mc AtMark)as Mm.
pose proof(Yfx4 mark marked bs pl rows n bo arr tx log builder msg fence first ws item kb addr value(YcT c mark ws item kb bs pl rows n bo arr tx log builder msg fence first Entry Cache) (YiX c mark bs addr Entry Key)Mm K Write)as Ck.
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
End QbZs.
Module QbZt.
Import Base.
Import words.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qab QJ QT QN QeX SiteTracker.
  Lemma YgTd {F}(x:state 64 F):Yj(dec_clock x)=Yj x.
Proof. destruct x;reflexivity. Qed.
Lemma frame_set_var {F}(x:state 64 F)k v:Yj(set_var k v x)=Yj x.
Proof. destruct x;reflexivity. Qed.
Lemma YgTe {F}(x:state 64 F)l:Yj(set_locals l x)=Yj x.
Proof. destruct x;reflexivity. Qed.
Section Sites.
Context {F:Type}(root:prog 64)(start:state 64 F)(P:state 64 F->Prop).
Hypothesis Code:code start=Yi.
Variables(special:prog 64->bool)(allow:mlstring->bool).
Hypothesis Env:Yyg root start P allow.
Hypothesis Special:forall p,special p=true ->YGP root start P p.
End Sites.
Import QdP.
  Section LexicalSites.
Context {F:Type}(root:prog 64)(start:state 64 F)(P:state 64 F->Prop).
Hypothesis Code:code start=Yi.
Variables(special:prog 64->bool)(allow:mlstring->bool).
Hypothesis Env:YlE root start P allow.
Hypothesis Special:forall p,special p=true ->YdrZ root start P p.
Theorem YgTf:checked_frame_control special allow root=true ->P(Yj start) ->forall q x,lreach root start q x -> (P(Yj x) /\checked_frame_control special allow q=true/\special q=false) \/ (exists p' y,special p'=true/\lreach root start p' y/\P(Yj y) /\lreach p' y q x).
Proof.
intros Check Pin q x L;induction L as[|q x q' x' L IH Step].
- destruct(special root)eqn:Sp;[right;exists root,start;split;[exact Sp|split;[constructor|split;[exact Pin|constructor]]]|left;auto].
- destruct IH as[(Px&Cq&Sq)|(p' &y&Sp&Lp&Py&Lq)];[|right;exists p',y;split;[exact Sp|split;[exact Lp|split;[exact Py|econstructor;eassumption]]]].
pose proof(Ydb _ _ _ _ Code L)as C.
assert(Next:P(Yj x') /\checked_frame_control special allow q'=true).
{ destruct Step;cbn[checked_frame_control]in Cq;rewrite Sq in Cq;try rewrite Bool.andb_true_iff in Cq.
- rewrite frame_set_var;auto.
- tauto.
- destruct Cq as(A&B);split;[|exact B].
exact(Y1a root start P Code special allow Env Special _ A _ _ _(lrs _ _ _ _ _ _ L(l_seql _ _ _))H I Px).
- destruct Cq as(A&B);split;[exact Px|destruct(negb _);assumption].
- rewrite YgTd;auto.
- split;[|cbn[checked_frame_control];rewrite Sq;exact Cq].
pose proof(Y1a root start P Code special allow Env Special _ Cq _ _ _(lrs _ _ _ _ _ _ L(l_wbody _ _ _ _ H H0 H1))H2)as D.
destruct H3 as[-> | ->];refine(D I _);rewrite YgTd;exact Px.
- destruct dst as[[[] ?]|];discriminate Cq.
- destruct Cq as(A&B);split;[|exact B].
rewrite frame_set_var,YgTe.
exact(Env _ _ _ _ _ _ _ L(conj eq_refl eq_refl)A H _ val H0 Px). }
destruct Next as(Pn&Cn);destruct(special q')eqn:Sq'.
+right;exists q',x';split;[exact Sq'|split;[econstructor;eassumption|split;[exact Pn|constructor]]].
+left;auto.
Qed.
End LexicalSites.
  End QbZt.
Module QbZu.
Import Base.
Import words.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QQv QbZt QdP Qab QeX QN SiteTracker.
Open Scope N_scope.
  Section Cut.
Context {F:Type}(root:prog 64)(start:state 64 F)(P:state 64 F->Prop).
Hypothesis Code:code start=Yi.
Variables(mark:prog 64->bool)(allow:mlstring->bool).
Hypothesis Env:YlE root start P allow.
Local Abbreviation clean:= (checked_frame_control(fun _=>false)allow).
Local Abbreviation pre:= (contextual_prefix_check(fun _=>false)mark allow).
Theorem YgTg:pre root=true ->P(Yj start) ->forall q x,lreach root start q x ->P(Yj x) \/exists p y,mark p=true/\lreach p y q x.
Proof.
intros Check Pin q x L.
assert(A:(P(Yj x) /\ (clean q=true \/pre q=true)) \/exists p y,mark p=true/\lreach p y q x).
2:{ tauto. }
induction L as[|q x q' x' L IH Step];[left;auto|].
destruct IH as[(Px&Test)|(p&y&Hit&R)].
2:{ right;exists p,y;split;[exact Hit|econstructor;eassumption]. }
destruct(mark q)eqn:Cut.
{ right;exists q,x;split;[exact Cut|econstructor;[constructor|exact Step]]. }
left.
assert(Full:forall a,clean a=true ->YdrZ root start P a).
{ exact(Y1a root start P Code(fun _=>false)allow Env ltac:(intros p Bad;discriminate)). }
destruct Step;cbn[checked_frame_control contextual_prefix_check]in Test;rewrite Cut in Test;repeat rewrite Bool.andb_true_iff in Test;try rewrite frame_set_var;try rewrite YgTe;try rewrite YgTd.
- tauto.
- tauto.
- split;[apply(Full p ltac:(tauto)s u None(lrs _ _ _ _ _ _ L(l_seql _ _ _))H I Px)|tauto].
- destruct(negb _);intuition discriminate.
- intuition discriminate.
- assert(C:clean p=true)by intuition discriminate.
pose proof(Full p C _ _ _(lrs _ _ _ _ _ _ L(l_wbody _ _ _ _ H H0 H1))H2)as Keep.
split;[|left;exact C].
destruct H3 as[->| ->];refine(Keep I _);rewrite YgTd;exact Px.
- destruct dst as[[[] ?]|];intuition discriminate.
- split;[exact(Env _ _ _ _ _ _ _ L(conj eq_refl eq_refl)ltac:(tauto)H _ val H0 Px)|tauto].
Qed.
End Cut.
End QbZu.
Module QbZv.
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
Import Qjo QLN QbZm QbNl QZ Qaa Qa9 QnO Qbb QtS QaK Qay QaT QdJ Qa0 Qad.
Open Scope N_scope.
Lemma YgTh {F}(x y:state 64 F)bs pl rows n bo arr tx log builder msg fence first ws cache kb:88<=w2n kb ->w2n kb+128<=w2n bs ->Yal bs tx ->YbS x ws cache kb bs pl rows n bo arr tx log builder msg fence first ->YbG x msg ->Yb7 x tx ->globals y=globals x ->memaddrs y=memaddrs x ->be y=be x -> ((forall a,w2n a+8<=w2n Yy ->memory y a=memory x a) \/YdV x y(w2n kb)32 \/YdV x y(w2n(YD bs))52) ->YfW x y tx msg/\YbG y msg/\Yb7 y tx/\ (forall addr,Yfn x bs addr ->Yfn y bs addr) /\ YbS y ws cache kb bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros Low High Ord Cache Warm Fields G D B Foot.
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
+apply(Yr1 x y msg ltac:(lia));[intros a[Start End];apply W;lia|exact Warm].
+apply(Yih x y tx Fields);intros spec In.
assert(Off:record_offset spec<=64)by(unfold tx_rows in In;cbn[List.In]in In;repeat destruct In as[<-|In];cbn;lia).
unfold Yl;apply W;rewrite Yo by lia;lia.
+intros addr;exact(Yfwa x y bs pl rows n bo arr tx log builder msg fence first addr kb Rx Low High Ord G D B W).
+exact Post.
Qed.
End QbZv.
Module QbZw.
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
Import QaC QbNs QmC QEg Qjo QLN QbYL QbZm QbNr QbNq QDX Qjm Qb0 QZ QT QEr QxH Qec FirstDirectRows Qw5 QE9 Qaa Qao QIR QQ Qa9 Qg7 QnO Qax QtS Qb9j QaB Qab Qbu QsM QaK QN Qat Qau Qay Qby QH0 QaT Qx7 Qa8 QdJ Qa0 QaA.
Import QCO.
Open Scope N_scope.
Import ListNotations.
Local Opaque Yi guestAst evaluate.
Lemma YgTi {F}(c t:state 64 F)bs pl rows n bo arr tx log builder msg fence first ev fl a b v ws cache kb:mapped c ->YH ev ->FLOOKUP(globals c)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals c)sk_key=Some(ValWord(YD bs)) ->Yfs c fl ev a b ->Ybh c ev msg ->Yal bs tx ->YbS c ws cache kb bs pl rows n bo arr tx log builder msg fence first ->YbG c msg ->Yb7 c tx ->evaluate(Yh guestFn_warm_storage_key,c)=(Some(panSem.Return v),t) ->YfW c t tx msg/\YbG t msg/\Yb7 t tx/\ (forall addr,Yfn c bs addr ->Yfn t bs addr) /\ YbS t ws cache kb bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros M Fr Ev Sk Car Links Order Prefix Warm0 Fields Run.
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
assert(WarmOrder:YbG e msg).
{ apply(Yr1 c e msg ltac:(lia));[intros ptr Cptr;apply U1;right;unfold YC in Cptr;lia|exact Warm0]. }
assert(Q:YLp(Yq b)(array_order(table_arrays_at b))(Yc5(table_arrays_at b)) (YD bs)hp(Yau b)).
{ destruct WarmOrder as(A&B).
unfold Y8 in B;unfold Yl in Field;rewrite Field in B.
change(w2n(Y8(memory e)msg 152)+88<=w2n(Yq b))in B.
left;left;rewrite Wb0;lia. }
rewrite<-Tb in T.
assert(Final:Yj(YcU c u1(strlit "k"))=Yj u2).
{ change(Yj u1=Yj u2).
rewrite evaluate_eqn in Er;cbn[evaluate_body eval]in Er;destruct(_<=?_)in Er;injection Er as _<-;reflexivity. }
assert(Post:YbS u2 ws cache kb bs pl rows n bo arr tx log builder msg fence first).
{ pose proof(Y5f c1 z1 ws cache kb bs pl rows n bo arr tx log builder msg fence first(YcT c c1 ws cache kb bs pl rows n bo arr tx log builder msg fence first eq_refl Prefix)Order G1 D1 B1 U1)as Cz.
exact(YfvI e u2 ws cache kb bs pl rows n bo arr tx log builder msg fence first warm_fields(Build_record_table 160 52 56 4)b hp _ _ v2(YcT z1 e ws cache kb bs pl rows n bo arr tx log builder msg fence first eq_refl Cz) (or_intror(or_introl eq_refl))Field Tb2 Hp Al Lim Q Me T K V Run2).
}
assert(Ru:Yam u2 bs pl rows n bo arr tx log builder msg fence first).
{ destruct Post as(_&_&_&h&o&f&w&Lay&_);exists h,o,f,w;exact Lay. }
split.
- refine(Yho c e _ tx msg(YgTW c e bs pl rows n bo arr tx log builder msg fence first(proj1 Order)Gap G1 D1 B1 U1 Rx)_).
refine(Yho e u2 _ tx msg _(YgV u2 _ tx msg Final)).
assert(Bwarm:List.In b warm)by(rewrite Warm;right;now left).
exact(YgQ4 e u2 e u2 bs pl rows n bo arr tx log builder msg fence first hp old fresh warm b _ _ v2 Layout Ru(or_intror(or_introl Bwarm))Me eq_refl eq_refl T K V Run2).
- split.
{ apply(Yr1 e _ msg ltac:(lia));[|exact WarmOrder].
intros ptr Cell.
change(memory(Yj(YcU c u1(strlit "k")))ptr=memory e ptr);rewrite Final.
assert(Own:YS bs pl rows n bo arr tx log builder fence first fence(w2n first-w2n fence))by(right;auto).
destruct(Bounds _ _ Own)as(Lb&Sz&Top).
assert(I:List.In b((old++fresh)++warm))by(apply in_or_app;right;rewrite Warm;right;now left).
destruct(proj1 Gr b I)as(Rd&Sep).
exact(Yla e u2 hp b _ _ v2 Rd Hp Lim Me T K V Run2 _ _ ptr Lb Sz Top(proj1(YfK _ _)Sep _ _ Own)ltac:(unfold YC in*;lia)). }
split;[|split].
+apply(Yih c _ tx Fields).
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
pose proof(Yfwm c1 z1 bs pl rows n bo arr tx log builder msg fence first addr Rc1 Order G1 D1 B1 U1(YiX c c1 bs addr eq_refl Key))as Kz.
apply(YiX u2 _ bs addr Final).
exact(Yfwl e u2 bs pl rows n bo arr tx log builder msg fence first addr hp old fresh warm b _ _ v2 Layout ltac:(rewrite Warm;right;now left) (YiX z1 e bs addr eq_refl Kz)Me T K V Run2).
+exact(YcT u2 _ ws cache kb bs pl rows n bo arr tx log builder msg fence first Final Post).
Qed.
End QbZw.
Module QbZx.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import panLang.
Import QEg Qjo QLN QQv QbZu QbUW QbUZ QbUa QbZv QbZw QT Qa2 QxH Qcf QCF Qw5 Qao QgY QdP QdH QQ Qa9 QnO QtS Qb9j Qac Qaq QJ Qab Qaj QaK QN SiteTracker Qay Qby QdJ Qad.
Open Scope N_scope.
Import extra.
Local Opaque evaluate Yi guestAst.
Import ListNotations.
Local Example warm_ev:call_global_check(strlit "ev")(preserves_key(strlit "ev")8)(Yh guestFn_warm_storage_key)=true.
Proof. vm_compute;reflexivity. Qed.
Local Abbreviation opcode:=(Yh guestFn_op_sstore).
Theorem YgTj {F}(h:state 64 F)bs pl rows n bo arr tx log builder msg fence first ev kb a b ws cache:mapped h ->Ydh h bs pl rows n bo arr tx log builder msg fence first ev a b ->FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->YH ev ->FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n pl ->Yal bs tx ->w2n pl+64<=w2n bs -> (forall q u,lreach opcode h q u ->FLOOKUP(globals u)sk_key=Some(ValWord(YD bs))) ->YbS h ws cache kb bs pl rows n bo arr tx log builder msg fence first ->YbG h msg ->Yb7 h tx -> (forall x site args,lreach opcode h site x ->YN site(strlit "get_storage_original")args ->YfW h x tx msg/\YbG x msg/\Yb7 x tx/\ YbS x ws cache kb bs pl rows n bo arr tx log builder msg fence first/\ (forall addr,Yfn h bs addr ->Yfn x bs addr) /\site=YpQ) /\ (forall x site args body ls rt v z,lreach opcode h site x ->YN site(strlit "warm_storage_key")args ->QJ.entry_call x(strlit "warm_storage_key")args body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->YfW h z tx msg) /\ (forall x site f args body ls rt v z,lreach opcode h site x ->YN site f args -> (f=strlit "u256_to_be32" \/f=strlit "is_warm_storage_key") ->QJ.entry_call x f args body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->YfW h z tx msg/\globals z=globals x).
Proof.
intros M Links Ev Fr Kb K88 Kpl Order PL All Ch Wh Fh.
set(P:=fun u:state 64 F=>FLOOKUP(globals u)(strlit "ev")=Some(ValWord ev) /\YfW h u tx msg/\ YbG u msg/\Yb7 u tx/\YbS u ws cache kb bs pl rows n bo arr tx log builder msg fence first/\ forall addr,Yfn h bs addr ->Yfn u bs addr).
assert(Move:forall u z,Yj z=Yj u ->P u ->P z).
{ intros u z Eq(E&R&W&Fld&Cu&K).
split;[rewrite(f_equal(@globals 64 _)Eq:globals z=globals u);exact E|].
split;[exact(Yho h u z tx msg R(YgV u z tx msg Eq))|].
split;[change(YbG(Yj z)msg);rewrite Eq;exact W|].
split;[change(Yb7(Yj z)tx);rewrite Eq;exact Fld|].
split;[exact(YcT u z ws cache kb bs pl rows n bo arr tx log builder msg fence first Eq Cu)|].
intros addr A;exact(YiX u z bs addr Eq(K addr A)). }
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
destruct(YgTh u z bs pl rows n bo arr tx log builder msg fence first ws cache kb K88 KB Order Cu W Fld Gl D B)as(Rz&Wz&Fz&Kz&Cz).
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
destruct(YgTi en z bs pl rows n bo arr tx log builder msg fence first ev fl c d v ws cache kb Mu Fr E(All q u Visit) (Yi2 u en fl ev c d eq_refl Car)L Order(YcT u en ws cache kb bs pl rows n bo arr tx log builder msg fence first eq_refl Cu)W Fld Run)as(Rz&Wz&Fz&Kz&Cz).
apply(Move z(Yj z)eq_refl).
split;[exact(eq_trans(YbN(strlit "ev")_(YbK _ 8)_ warm_ev en z _(proj1 Mu)Run)E)|].
refine(conj(Yho h u z tx msg R(Yho u en z tx msg(YgV u en tx msg eq_refl)Rz)) (conj Wz(conj Fz(conj Cz _)))).
intros addr A;exact(Kz addr(YiX u en bs addr eq_refl(K addr A))). }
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
End QbZx.
Module QbZy.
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
Import QEg Qjo QLN QbZs QbZl QbZx QbUe Qh1 QZ QT Qan Qao QdH QQ Qa9 QnO QtS Qb9j Qac Qai Qaq QJ QbX QY QN Qau SiteTracker QG Qay Qby QdJ Qd3 Qad.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Theorem YgTk input ctxt s0 k lower sys h x t bs pl rows n bo arr tx log builder msg fence first ev kb a b ws cache cm target site args p ls rt v:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in mapped start ->reached QG.entry_call start main sys ->reached main sys(Yh guestFn_op_sstore)h ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->w2n YG<=w2n pl ->Ybd start pl ->Ya6 start ws ->Ydh h bs pl rows n bo arr tx log builder msg fence first ev a b ->FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->YH ev ->FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n pl ->Yal bs tx ->w2n pl+64<=w2n bs -> (forall q u,lreach(Yh guestFn_op_sstore)h q u ->FLOOKUP(globals u)sk_key=Some(ValWord(YD bs))) ->Yr9 ev cm kb ->Yl h ev 112=Word cm ->Yl h cm 32=Word target ->Yfn h bs target ->YbS h ws cache kb bs pl rows n bo arr tx log builder msg fence first ->Yav(fun base len=>(base=tx/\len=72) \/(base=msg/\len=176))cache ->YbG h msg ->Yb7 h tx ->lreach(Yh guestFn_op_sstore)h site x ->YN site(strlit "get_storage_original")args ->QJ.entry_call x(strlit "get_storage_original")args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(Some(panSem.Return v),t) ->lower<=clock t ->YfW h t tx msg.
Proof.
intros D start main Map Sys Hit U P Sponge Nib Work Links Ev Fr Kb K88 Kpl Order PL All Safe Ptr Cell Key Cache Sep Warm Fields At Here En Run Time.
pose proof(path_mapped _ _ _ _ Map(reached_trans _ _ _ _ _ _ Sys Hit))as M.
destruct(proj1(YgTj h bs pl rows n bo arr tx log builder msg fence first ev kb a b ws cache M Links Ev Fr Kb K88 Kpl Order PL All Cache Warm Fields)x site args At Here)as(Rx&_&_&Cx&Keys&Shape).
subst site.
pose proof(proj1 Links)as(hp&_&_&_&_&_&Lim&BT&TF&FM&MF&FH&_).
assert(Fit:w2n kb+32<=scratchStart)by(change(w2n Yy)with scratchStart in Lim;lia).
pose proof(YXA h x ev cm target kb M Fr Ev Kb Fit Safe Ptr Cell At)as T.
destruct(YN1 x target args p ls rt(Ydb _ _ _ _(proj1 M)At)T Here En)as(-> &Addr).
set(c:=set_locals ls(dec_clock x))in*.
pose proof(YeX _ _ _ _ _ _ _ _ _(Yaa _ _ _ _ At)Here En)as Body.
refine(Yho h x t tx msg Rx _).
refine(Yho x c t tx msg(YgV x c tx msg eq_refl)_).
exact(YgTc input ctxt s0 k sys c t bs pl rows n bo arr tx log builder msg fence first target ws cache kb lower v D Sys(reached_trans _ _ _ _ _ _ Hit Body)U P Sponge PL Nib Work(YcT x c ws cache kb bs pl rows n bo arr tx log builder msg fence first eq_refl Cx)Sep Addr(YiX x c bs target eq_refl(Keys target Key))Run Time).
Qed.
End QbZy.
Module QbZz.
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
Import QaC QEg Qjo QLN QbUj Qhc QbZr QbZl Qyu QbUY QzT Qui QbOH QbUW QbUX QbZy QbUd QbUe QFj QbNw QbOA Qro Qh1 Qbl Qas QZ QT QU Qan Qvx Qao Qg2 QaE QaL QdH QQ Qa9 QtS Qbh Qb9j Qac Qai QbG Qaq QJ QbX Qeh Qab Qcy QY Qaj4 QaK QN Qau SiteTracker QG Qay Qby QaT Qae QdJ QbC QcN Qd3 Qad.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Lemma YgTl {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first key:Yam s bs pl rows n bo arr tx log builder msg fence first ->YcO s bs -> (w2n key+27<=w2n bs+80 \/ (w2n Yy<=w2n key/\ w2n key+20<=dimword 64)) ->Yfn s bs key.
Proof.
intros RM Index[Low|High];[right|left;exact(conj Index High)].
destruct RM as(hp&old&fresh&warm&H&Al&Lim&BT&Th&Fm&Msg&Top&BG&TG&Block&Tx&Warm&Group&ND&Bounds).
destruct Index as(hb&b&Hb&Sb&Rb&Wb).
unfold Yn in Hb;rewrite H in Hb;injection Hb as<-.
assert(O:YS bs pl rows n bo arr tx log builder fence first(n2w 88)(w2n bs+80-88))by(left;left;unfold YbC;right;right;right;right;right;auto).
destruct(Bounds _ _ O)as(_&Len&_).
assert(Carry:forall base specs items spec q,(forall r,List.In r items ->List.In r((old++fresh)++warm)) ->List.Forall2(YaV s base)specs items ->List.In spec specs ->Yao s base(record_offset spec)(Yq q) ->YaR s hp q ->Yau q=20 ->Y93 hp q key).
{ intros base specs items spec q Side Re In Slot R Width;destruct(Ybq s base specs items spec Re In)as(pr&actual&po&Eq&Sa0&_).
assert(I:List.In actual((old++fresh)++warm))by(apply Side;rewrite Eq;apply in_elt).
destruct(proj1 Group actual I)as(Ready&Away).
assert(Same:q=actual)by(apply(Ya9 s hp hp q actual(proj1 R)Ready);pose proof(proj2 Slot);pose proof(proj2 Sa0);congruence).
subst actual;left;rewrite Width;destruct(Away _ _ _ _ O(or_introl(conj eq_refl eq_refl)))as[Sep|Sep];change(w2n(n2w 88:word 64))with 88 in Sep;pose proof(proj1 Ready)as Base;unfold sourceBase in Base;lia. }
exists hp,b;split;[exact H|split;[exact Sb|split;[exact Rb|split;[exact Wb|]]]].
apply(Carry bs(block_rows++[YaJ])old YaJ b);[intros;apply in_or_app;left;apply in_or_app;auto|exact Block|apply in_or_app;right;left;reflexivity|exact Sb|exact Rb|exact Wb].
Qed.
Local Abbreviation opcode:=(Yh guestFn_op_sstore).
Local Abbreviation original:=(Yh guestFn_get_storage_original).
Theorem YgTm input ctxt s0 k lower sys head h x t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items ev kb a b ws cache cm target site args p ls rt v:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in let builder:=BuilderKeyBuffer buf in let G:=Ybz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in let R:=fun s=>YbL s bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items in mapped start ->reached QG.entry_call start main sys ->reached main sys(Yh guestFn_op_sstore)h ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->w2n YG<=w2n pl ->Ybd start pl ->FLOOKUP(globals head)YaG=FLOOKUP(globals(YcJ start))YaG ->Ya6 start ws ->Ydh h bs pl rows n bo arr tx log builder msg fence first ev a b ->FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->YH ev ->FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->FLOOKUP(globals head)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n pl ->Yal bs tx ->w2n pl+64<=w2n bs ->w2n(YD bs)+64<=w2n log ->w2n log+YP<=w2n tx ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor -> (forall q u,lreach(Yh guestFn_op_sstore)h q u ->FLOOKUP(globals u)sk_key=Some(ValWord(YD bs))) ->Yr9 ev cm kb ->Yl h ev 112=Word cm ->Yl h cm 32=Word target ->Yfn h bs target ->YbS h ws cache kb bs pl rows n bo arr tx log builder msg fence first ->Yhi bs pl bo tx log msg fence items cache ->w2n pl+64<=w2n ws ->Ych h ws bs ->Ylc pl bs msg cache -> (w2n target+27<=w2n bs+80 \/ (w2n Yy<=w2n target/\ w2n target+20<=dimword 64)) ->G h ->R h ->lreach(Yh guestFn_op_sstore)h site x ->YN site(strlit "get_storage")args ->QJ.entry_call x(strlit "get_storage")args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(Some(panSem.Return v),t) ->lower<=clock t ->Yb2 x bs tx ->Ygm h tx ->(G t/\R t) /\Yb2 t bs tx/\YfW h t tx msg.
Proof.
intros D start main builder G R Map Sys Hit U P Sponge Nib OriginHead Work Links Ev Fr Kb KeyHead K88 Kpl Order PL Gap After O BA Low All Safe Ptr Cell Key Cache Sep PW Placed Loc Position Gh Rh At Here En Run Time Ix Marks.
pose proof(path_mapped _ _ _ _ Map(reached_trans _ _ _ _ _ _ Sys Hit))as M.
destruct(YNa h x site args At Here)as(-> &u&op&ol&ort&value&z&Visit&Called&Enter&Read&Resume).
assert(Close:Yj x=Yj z)by(rewrite Resume;reflexivity).
assert(Tz:lower<=clock z).
{ pose proof(evaluate_clock _ _ _ _ Run)as Le;change(clock t<=clock(dec_clock x))in Le.
assert(Sm:clock(dec_clock x)<=clock x)by(change(clock x-1<=clock x);lia).
assert(Eq:clock x=clock z)by(rewrite Resume;reflexivity);lia. }
destruct(YgIQ head h u bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items ev kb a b YpQ read_args ws cache M Links Ev Fr Kb KeyHead K88 Kpl(All _ _(lr0 _ _))Order PL Gap After O BA Low All Gh Rh Cache Visit Called)as(Slab&Gu&Ru&Cu&Keys&_).
pose proof(proj1 Links)as(hp&_&_&_&_&_&Lim&BT&TF&FM&MF&FH&_).
assert(Fit:w2n kb+32<=scratchStart)by(change(w2n Yy)with scratchStart in Lim;lia).
pose proof(YXA h u ev cm target kb M Fr Ev Kb Fit Safe Ptr Cell Visit)as Tu.
destruct(YN1 u target read_args op ol ort(Ydb _ _ _ _(proj1 M)Visit)Tu Called Enter)as(-> &Addr).
set(e:=set_locals ol(dec_clock u))in*.
pose proof(YeX _ _ _ _ _ _ _ _ _(Yaa _ _ _ _ Visit)Called Enter)as Original.
assert(Before:w2n bs+80<=w2n log)by(destruct Order;lia).
pose proof(proj1 Links)as(hp0&_&_&_&_&_&Lim0&BT0&TF0&FM0&MF0&FH0&_).
pose proof(YBW pl bs msg cache ltac:(lia)ltac:(lia)Loc)as InputGap.
destruct(YgII input ctxt s0 k lower sys head e z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items target value ws cache kb D Map Sys(reached_trans _ _ _ _ _ _ Hit Original)U P Sponge Nib Work Addr(All _ _ Visit)Order PL Gap After O BA Low(YiX u e bs target eq_refl(Keys target Key)) (YcT u e ws cache kb bs pl rows n bo arr tx log builder msg fence first eq_refl Cu)Sep OriginHead InputGap(Ycv head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop u e eq_refl Gu) (YcX u e bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After eq_refl Ru)Read Tz)as(Gz&Rz).
pose proof(Yhn h e ws bs cache kb pl rows n bo arr tx log builder msg fence first Cache Placed(fun a L H=>Slab a ltac:(lia)H))as Pe.
destruct(YgGq input ctxt s0 k lower sys head e z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items target value ws cache kb D Map Sys(reached_trans _ _ _ _ _ _ Hit Original)U P Sponge Nib Work Addr Order PL Gap After O BA Low(YiX u e bs target eq_refl(Keys target Key)) (YcT u e ws cache kb bs pl rows n bo arr tx log builder msg fence first eq_refl Cu)Sep K88 ltac:(lia)PW Pe Loc(Ycv head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop u e eq_refl Gu) (YcX u e bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After eq_refl Ru)Read Tz)as(Pz&next&Cz&GapZ&LocZ&First).
pose proof Rz as(_& (_&_&_&_&_&RMz&_) &_).
pose proof(YgTl z bs pl rows n bo arr tx log builder msg fence first target RMz(proj2(Yd1 x z bs tx(eq_sym Close)Ix))Position)as Kz.
assert(Tx:Ya x(strlit "target")target)by(rewrite Resume;unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Tu).
destruct(YgIG x target args p ls rt(Ydb _ _ _ _(proj1 M)At)Tx Here En)as(-> &Ax).
set(c:=set_locals ls(dec_clock x))in*.
pose proof(YeX _ _ _ _ _ _ _ _ _(Yaa _ _ _ _ At)Here En)as Body.
split.
{ exact(Yfy3 input ctxt s0 k lower sys head c t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items target v ws next kb D Map Sys(reached_trans _ _ _ _ _ _ Hit Body)U P Sponge Nib Work Ax(All _ _ At)Order PL Gap After O BA Low(YiX z c bs target Close Kz) (YcT z c ws next kb bs pl rows n bo arr tx log builder msg fence first Close Cz)GapZ OriginHead(YBW pl bs msg next ltac:(lia)ltac:(lia)LocZ) (Ycv head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop z c Close Gz) (YcX z c bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After Close Rz)Run Time). }
split.
{
exact(YgIW input ctxt s0 k lower sys head c t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items target v ws next kb D Map Sys(reached_trans _ _ _ _ _ _ Hit Body)U P Sponge Nib Work Ax(All _ _ At)Order PL Gap After O BA Low(YiX z c bs target Close Kz) (YcT z c ws next kb bs pl rows n bo arr tx log builder msg fence first Close Cz)GapZ(Ycv head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop z c Close Gz) (YcX z c bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After Close Rz) (Yd1 x c bs tx eq_refl Ix)Run Time). }
pose proof(YiX z c bs target Close Kz)as Kc.
pose proof(proj2(proj1(proj2 Gh)))as Fh.
pose proof(YgTk input ctxt s0 k lower sys h u z bs pl rows n bo arr tx log builder msg fence first ev kb a b ws cache cm target YpQ read_args _ ol ort value D Map Sys Hit U P Sponge Nib Work Links Ev Fr Kb K88 Kpl Order PL All Safe Ptr Cell Key Cache ltac:(intros base len r l I;apply(Sep base len r l);tauto) (proj1(proj1(proj2 Gh)))Fh Visit Called Enter Read Tz)as Orig.
assert(Prev:YfW h c tx msg)by exact(Yho h z c tx msg Orig(YgV z c tx msg Close)).
refine(Yho h c t tx msg Prev _).
refine(YgTb input ctxt s0 k sys c t bs pl rows n bo arr tx log builder msg fence first target ws next kb lower v D Sys(reached_trans _ _ _ _ _ _ Hit Body)U P Sponge PL Nib Work(YcT z c ws next kb bs pl rows n bo arr tx log builder msg fence first Close Cz)_ Ax Kc(All _ _ At)Order _(proj2 Prev Marks)Run Time).
- intros base len r l I;apply(GapZ base len r l);tauto.
- change(Yb7(Yj x)tx);rewrite Close;exact(proj2(proj1(proj2 Gz))).
Qed.
End QbZz.
