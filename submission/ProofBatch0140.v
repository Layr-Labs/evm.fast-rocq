From Candidate Require Import ProofBatch0070 ProofBatch0059 ProofBatch0057 ProofBatch0047 ProofBatch0068 ProofBatch0063 ProofBatch0089 ProofBatch0085 ProofBatch0090 ProofBatch0094 ProofBatch0093 ProofBatch0098 ProofBatch0046 ProofBatch0006 ProofBatch0000 ProofBatch0023 ProofBatch0120 ProofBatch0034 ProofBatch0014 ProofBatch0001 ProofBatch0045 ProofBatch0080 ProofBatch0024 ProofBatch0039 ProofBatch0069 ProofBatch0012 ProofBatch0007 ProofBatch0065 ProofBatch0092 ProofBatch0013 ProofBatch0062 ProofBatch0054 ProofBatch0040 ProofBatch0011 ProofBatch0044 ProofBatch0126 ProofBatch0060 ProofBatch0128 ProofBatch0053 ProofBatch0035 ProofBatch0025 ProofBatch0052 ProofBatch0056 ProofBatch0049 ProofBatch0003 ProofBatch0137 ProofBatch0051 ProofBatch0095 ProofBatch0102 ProofBatch0055 ProofBatch0096 ProofBatch0077 ProofBatch0131 ProofBatch0002 ProofBatch0139 ProofBatch0134 ProofBatch0129 ProofBatch0130 ProofBatch0103 ProofBatch0032 ProofBatch0058 ProofBatch0036 ProofBatch0071 ProofBatch0021 ProofBatch0064 ProofBatch0088 ProofBatch0067 ProofBatch0132 ProofBatch0061 ProofBatch0073 ProofBatch0099 ProofBatch0074 ProofBatch0076 ProofBatch0086 ProofBatch0084 ProofBatch0038 ProofBatch0026 ProofBatch0004 ProofBatch0008 ProofBatch0028 ProofBatch0018 ProofBatch0029 ProofBatch0005 ProofBatch0009 ProofBatch0030 ProofBatch0031 ProofBatch0033 ProofBatch0041 ProofBatch0119 ProofBatch0082 ProofBatch0075 ProofBatch0020 ProofBatch0050 ProofBatch0010 ProofBatch0081 ProofBatch0121 ProofBatch0043 ProofBatch0072 ProofBatch0042 ProofBatch0037 ProofBatch0022 ProofBatch0106 ProofBatch0097 ProofBatch0125 ProofBatch0105 ProofBatch0019 ProofBatch0112 ProofBatch0104 ProofBatch0087 ProofBatch0138 ProofBatch0136 ProofBatch0123 ProofBatch0111 ProofBatch0078 ProofBatch0101 ProofBatch0115 ProofBatch0114 ProofBatch0135 ProofBatch0079 ProofBatch0133 ProofBatch0113 ProofBatch0118.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.pancake.semantics Require panSem panProps pan_commonProps.
From InitE.Guest Require Ast HostMemory Basic.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.cakeml.pancake Require panLang.
From InitE.InitE Require Parameters SourceSemantics.
From Galette.cakeml.compiler.encoders.asm Require asm.
From Galette.HOL.src.list.src.list Require extra.
From Galette.HOL.src.list.src Require list.
From Galette.HOL.src.coretypes Require option.
From Galette.cakeml.compiler.backend.proofs Require stack_removeProof.
From Galette.cakeml.semantics Require ast.
From Stdlib.Sorting Require Permutation.
From Stdlib Require List.
Module Qcqc.
Import Qcy Qau.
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
Import QcX QZ QT QU QbM QJ QnN QN Qae.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import Q5D QaM QcmF QcmD QaT QlS Qay Qas QDG Qau Qa0 Qg7 QnN QccK Qab Q0s QbC Qbl.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Q8t QcqU QM8 Q9r QMK Qbs ReceiptHistoryRelocationStep ReceiptHistoryCoveredTransfer ReceiptHistoryCoveredDestroy Q1B QbnF QcqZ QU.
Local Abbreviation commit:=(Yh guestFn_modify_state_commit).
Local Abbreviation clear_storage:=(Yh guestFn_destroy_storage).
Local Abbreviation query:=(Yh guestFn_get_account_optional).
Import Qcqa Qcqb QaL QcmF QcmL QcmG QcN Qcy.
Local Fixpoint nodes(p:prog 64):nat:=match p with Seq a b|If _ a b=>Datatypes.S(nodes a+nodes b)%nat|Dec _ _ _ b|DecCall _ _ _ _ b|While _ b=>Datatypes.S(nodes b)|_=>O end.
Section Sites.
Variables(O:word 64->N->Prop)(ws:word 64)(item:table_instance).
Variables bs pl rows n bo arr tx log buf msg fence first:word 64.
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Local Abbreviation Pk:=(Yoj O ws item bs pl rows n bo arr tx log buf msg fence first).
Local Abbreviation Key:=(Yuz bs tx msg fence first).
Hypothesis Layout:YqI O ws item bs pl rows n bo arr tx log buf fence first.
  Definition set_operands(s:S):=exists hp o row r key value,Yn s hp/\List.In row(owner_rows o) /\ Yl s(owner_record o bs tx msg)(record_offset row)=Word(Yq r) /\ YaS s hp r/\Yivq r hp key/\ Ya s(strlit "t")(Yq r) /\Ya s(strlit "key")key/\Ya s(strlit "value")value.
Definition YjBN(s:S):=exists tab,Yl s tx 32=Word tab/\Ya s(strlit "t")tab.
  Lemma YjBO(s:S)key:Pk s ->Key s key -> (exists hp r,Yn s hp/\Yao s tx 8(Yq r) /\YaS s hp r/\Yau r=20/\Yivq r hp key) /\ (exists hp r,Yn s hp/\Yao s bs 72(Yq r) /\YaS s hp r/\Yau r=20/\Yivq r hp key).
Proof.
intros P K;destruct(YjBC bs tx msg fence first s key K)as[H|H].
- destruct(YjBE O ws item bs pl rows n bo arr tx log buf msg fence first s key P H)as((h1&r1&H1&S1&R1&B1&Q1) & (h2&r2&H2&S2&R2&B2&Q2)).
split;[exists h1,r1|exists h2,r2];(split;[assumption|split;[assumption|split;[assumption|split;[assumption|right;assumption]]]]).
- destruct(proj1(proj2(proj1 P)))as((h1&r1&H1&S1&R1&B1) & (h2&r2&H2&S2&R2&B2)).
split;[exists h1,r1|exists h2,r2];(split;[assumption|split;[assumption|split;[assumption|split;[assumption|]]]]);left;right;[rewrite B1|rewrite B2];exact H.
Qed.
Lemma YjBP(s:S)key value tab:Pk s ->Key s key ->(Yl s tx 8=Word tab \/Yl s bs 72=Word tab) ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->set_operands s.
Proof.
intros P K Field T Ky V.
destruct(YjBO s key P K)as((h1&r1&H1& (_&S1) &R1&_&Q1) & (h2&r2&H2& (_&S2) &R2&_&Q2)).
destruct Field as[F|F].
- change(Yl s tx 8=Word(Yq r1))in S1;rewrite S1 in F;injection F as<-.
exists h1,transaction_fields,(Build_record_table 8 20 24 32),r1,key,value.
split;[exact H1|split;[left;reflexivity|split;[exact S1|split;[exact R1|split;[exact Q1|exact(conj T(conj Ky V))]]]]].
- change(Yl s bs 72=Word(Yq r2))in S2;rewrite S2 in F;injection F as<-.
exists h2,block_fields,YaJ,r2,key,value.
split;[exact H2|split;[apply in_or_app;right;left;reflexivity|split;[exact S2|split;[exact R2|split;[exact Q2|exact(conj T(conj Ky V))]]]]].
Qed.
Lemma YjBQ(s:S)key:Pk s ->Key s key ->exists hp r,Yn s hp/\Yl s tx 16=Word(Yq r) /\YaS s hp r/\Yau r=20/\Yivq r hp key.
Proof.
intros P K;pose proof(proj1 P)as(RM&_&Floor&Links).
assert(In2:List.In(Build_record_table 16 20 24 32)tx_rows)by(right;left;reflexivity).
destruct(Links _ In2)as(hp&r&Hp&Slot&Row).
change(Yl s tx 16=Word(Yq r))in Slot.
pose proof RM as(h&old&fresh&warm&H&_&_&_&_&_&_&_&_&Ts&_&Fresh&_&Group&_).
assert(Width:Yau r=20).
{ destruct(Ybq s tx tx_rows fresh _ Fresh In2)as(pre&actual&post&Ord& (Slot2&Bytes&_)).
assert(I:List.In actual((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;right;rewrite Ord;apply in_elt).
pose proof(proj1(proj1 Group actual I))as Ready.
assert(Eq:r=actual).
{ apply(Ya9 s hp h r actual(proj1 Row)Ready).
pose proof(proj2 Slot2)as B;change(Yl s tx 16=Word(Yq actual))in B;rewrite Slot in B;now injection B. }
rewrite Eq;exact Bytes. }
exists hp,r;split;[exact Hp|split;[exact Slot|split;[exact Row|split;[exact Width|]]]].
destruct(YjBC bs tx msg fence first s key K)as[L|L];[|left;right;rewrite Width;exact L].
right;set(z:=set_locals(locals s|+(strlit "addr",ValWord key))s).
assert(Pz:Pk z)by exact(YjAh O ws item bs pl rows n bo arr tx log buf msg fence first s z eq_refl eq_refl eq_refl P).
assert(Kz:heap_key bs tx msg fence first z key)by(destruct L as[L|(Al&owns&RO&Own)];[now left|right;split;[exact Al|exists owns;exact(conj(YTe s z bs tx msg fence first owns RO eq_refl eq_refl eq_refl)Own)]]).
assert(Az:Ya z(strlit "addr")key)by(unfold Ya,z;change(FLOOKUP(locals s|+(strlit "addr",ValWord key))(strlit "addr")=Some(ValWord key));rewrite FLOOKUP_UPDATE;reflexivity).
destruct(YjBF O ws item bs pl rows n bo arr tx log buf msg fence first z key Pz Kz Az)as(_&_&_&hq&q&Hq&SlotQ&RowQ&Query).
change(Yn s hq)in Hq;change(Yl s tx 16=Word(Yq q))in SlotQ.
unfold Yn in Hq,Hp;rewrite Hp in Hq;injection Hq as<-.
assert(Eq:r=q).
{ apply(Ya9 s hp hp r q(proj1 Row)(proj1(Yij z s hp q eq_refl eq_refl eq_refl RowQ))).
rewrite Slot in SlotQ;now injection SlotQ. }
rewrite Eq;exact Query.
Qed.
Lemma YjBR(s:S)key value tab:Pk s ->Key s key ->Yl s tx 16=Word tab ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->set_operands s.
Proof.
intros P K Field T Ky V;destruct(YjBQ s key P K)as(hp&r&Hp&Slot&Row&_&Query).
rewrite Slot in Field;injection Field as<-.
exists hp,transaction_fields,(Build_record_table 16 20 24 32),r,key,value.
split;[exact Hp|]. split;[right;left;reflexivity|]. split;[exact Slot|].
split;[exact Row|split;[exact Query|exact(conj T(conj Ky V))]].
Qed.
Lemma YjBS(s:S)value tab:Pk s ->Yl s tx 24=Word tab ->Ya s(strlit "t")tab ->Ya s(strlit "key")(YD bs) ->Ya s(strlit "value")value ->set_operands s.
Proof.
intros P Field T Ky V;pose proof(proj1 P)as(RM&_&Floor&Links).
assert(In3:List.In(Build_record_table 24 52 56 32)tx_rows)by(right;right;left;reflexivity).
destruct(Links _ In3)as(hp&r&Hp&Slot&Row).
pose proof(Floor _ _ In3 Slot)as Above.
change(Yl s tx 24=Word(Yq r))in Slot.
rewrite Slot in Field;injection Field as<-.
pose proof RM as(h&old&fresh&warm&H&_&_&_&_&_&_&_&_&Ts&_&Fresh&_&Group&_).
assert(Width:Yau r=52).
{ destruct(Ybq s tx tx_rows fresh _ Fresh In3)as(pre&actual&post&Ord& (Slot2&Bytes&_)).
assert(I:List.In actual((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;right;rewrite Ord;apply in_elt).
pose proof(proj1(proj1 Group actual I))as Ready.
assert(Eq:r=actual).
{ apply(Ya9 s hp h r actual(proj1 Row)Ready).
pose proof(proj2 Slot2)as B;change(Yl s tx 24=Word(Yq actual))in B;rewrite Slot in B;now injection B. }
rewrite Eq;exact Bytes. }
exists hp,transaction_fields,(Build_record_table 24 52 56 32),r,(YD bs),value.
split;[exact Hp|]. split;[exact In3|]. split;[exact Slot|]. split;[exact Row|].
split;[|exact(conj T(conj Ky V))].
left;left;left;rewrite Width;destruct Layout as((_&Hi) &_);lia.
Qed.
End Sites.
End Qcqc.
Module Qcqd.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QJ Qav QdO QbD Qdu Qaj Qaq QQ QacV.
Open Scope N_scope.
Local Opaque evaluate.
  Section Check.
Variables(mark:prog 64->bool)(allow:funname->bool)(leaf:prog 64->bool)(callee nested:funname->bool).
Fixpoint nested_check(p:prog 64):bool:=if excludes_site mark allow p then true else negb(mark p) &&match p with|Dec _ _ _ b=>nested_check b|Seq a b=>nested_check a&&nested_check b&&(excludes_site mark allow b||Ye8 leaf callee a) |If _ a b=>nested_check a&&nested_check b|While _ b=>nested_check b&&ordinary_with_bytes b&&Ye8 leaf callee b|DecCall _ _ f _ b=>(allow f||nested f) &&(excludes_site mark allow b||callee f) &&nested_check b|Call(Some(_,None))f _=>allow f||nested f|_=>false end.
Context {F:Type}(root:prog 64)(start:state 64 F)(P:state 64 F->Prop)(Site:prog 64->state 64 F->Prop).
Hypothesis closed:forallb(YaF mark allow)(functions guestAst)=true.
Section Raw.
Variable L:state 64 F->Prop.
Hypothesis same:forall s t,Yx t=Yx s ->L s ->L t.
Hypothesis leaves:forall p,leaf p=true ->Yej root start L p.
Hypothesis calls:forall p f args,callee f=true ->YN p f args ->YcR root start L p f args.
Hypothesis inner:forall p u f args body ls rt,nested f=true ->YN p f args ->reached root start p u ->QJ.entry_call u f args body ls rt ->L u ->forall q t,reached body(set_locals ls(dec_clock u))q t ->mark q=true ->Site q t.
End Raw.
Hypothesis transfer:forall s t,Yx t=Yx s ->memaddrs t=memaddrs s ->be t=be s ->P s ->P t.
Hypothesis mapped_start:mapped start.
Hypothesis leaves:forall q,leaf q=true ->Yej root start P q.
Hypothesis calls:forall q f args,callee f=true ->YN q f args ->YcR root start P q f args.
Hypothesis inner:forall p u f args body ls rt,nested f=true ->YN p f args ->reached root start p u ->QJ.entry_call u f args body ls rt ->P u ->forall q t,reached body(set_locals ls(dec_clock u))q t ->mark q=true ->Site q t.
End Check.
  Definition broken(r:option(result 64)):Prop:=r=Some Error \/r=Some TimeOut.
Local Ltac resume_entry H:=destruct H as(vs&Args&Lookup&Nonzero);rewrite Args,Lookup, (proj2(N.eqb_neq _ _)Nonzero),fix_clock_evaluate.
Lemma YjBT {F} p(s:state 64 F)q u:child_run p s q u ->broken(fst(evaluate(q,u))) ->broken(fst(evaluate(p,s))).
Proof.
intros Edge Bad;destruct Edge;rewrite(evaluate_eqn _)at 1;cbn[evaluate_body];try rewrite fix_clock_evaluate.
- rewrite H, (proj2(bool_decide_spec _)H0).
change(set_var x val s)with(set_locals(locals s|+ (x,val))s)in Bad.
destruct(evaluate(p,set_locals(locals s|+ (x,val))s));exact Bad.
- destruct(evaluate(p,s))as[[res|]next];[exact Bad|destruct Bad;discriminate].
- rewrite H;exact Bad.
- rewrite H. cbn[ValWord]. destruct(negb _);exact Bad.
- resume_entry H.
destruct(evaluate(body,set_locals ls(dec_clock s)))as[[res|]next]; [|destruct Bad;discriminate].
destruct Bad as[E|E];cbn[fst]in E;injection E as ->;[now left|now right].
- resume_entry H.
destruct(evaluate(body,set_locals ls(dec_clock s)))as[[res|]next]; [|destruct Bad;discriminate].
destruct Bad as[E|E];cbn[fst]in E;injection E as ->;[now left|now right].
- rewrite H. cbn[ValWord]. assert(Nonzero:bool_decide(w=n2w 0) =false).
{ destruct(bool_decide _)eqn:Zero; [apply bool_decide_spec in Zero;contradiction|reflexivity]. }
rewrite Nonzero, (proj2(N.eqb_neq _ _)H1);cbn[negb].
destruct(evaluate(p,dec_clock s))as[[res|]next];[|destruct Bad;discriminate].
destruct Bad as[E|E];cbn[fst]in E;injection E as ->;[now left|now right].
- rewrite H. cbn[ValWord]. assert(Nonzero:bool_decide(w=n2w 0) =false).
{ destruct(bool_decide _)eqn:Zero; [apply bool_decide_spec in Zero;contradiction|reflexivity]. }
rewrite Nonzero, (proj2(N.eqb_neq _ _)H1);cbn[negb].
rewrite H2. destruct H3 as[->| ->];exact Bad.
- resume_entry H. rewrite H0.
rewrite(proj2(bool_decide_spec _)eq_refl),H1.
rewrite(proj2(bool_decide_spec _)H2),H3. exact Bad.
- resume_entry H. rewrite H0.
rewrite(proj2(bool_decide_spec _)H1), (proj2(bool_decide_spec _)H2).
destruct(evaluate(q,_))as[rr finish];exact Bad.
Qed.
Lemma YjBU {F} root(start:state 64 F)p s:reached root start p s ->broken(fst(evaluate(p,s))) ->broken(fst(evaluate(root,start))).
Proof. induction 1;[auto|intro B;exact(IHreached(YjBT _ _ _ _ H0 B))]. Qed.
  Theorem YjBV {F} root(start:state 64 F)p u f args body ls rt: ~broken(fst(evaluate(root,start))) ->reached root start p u ->YN p f args ->QJ.entry_call u f args body ls rt ->exists r t,evaluate(body,set_locals ls(dec_clock u))=(Some r,t) /\ ((exists v,r=panSem.Return v) \/(exists tag v,r=Exception tag v) \/exists e,r=FinalFFI e).
Proof.
intros Good At Here Enter.
assert(Fine:~broken(fst(evaluate(p,u))))by(intro B;exact(Good(YjBU _ _ _ _ At B))).
destruct(evaluate(body,set_locals ls(dec_clock u)))as[r t]eqn:Run.
destruct r as[r|].
2:{ exfalso;apply Fine;left.
destruct p;cbn[YN]in Here;try contradiction;destruct Here as[-> ->];rewrite evaluate_eqn;cbn[evaluate_body];rewrite ?fix_clock_evaluate;resume_entry Enter;rewrite Run;reflexivity. }
exists r,t;split;[reflexivity|].
destruct r;eauto;exfalso;apply Fine.
all:destruct p;cbn[YN]in Here;try contradiction;destruct Here as[-> ->];rewrite evaluate_eqn;cbn[evaluate_body];rewrite ?fix_clock_evaluate;resume_entry Enter;rewrite Run;first[left;reflexivity|right;reflexivity].
Qed.
End Qcqd.
Module Qcqe.
Import Qau.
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
Import QcX QZ QT QU QQ QbM QoN Qaf QJ QN QG Qae.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import Q5D QaA QaM QcmF QcmD QaT QlS Qay QaE Qas Qau QaC Qa0 QdJ Qg7 Qad QccK Qab Q0s Qdm Qaxd QaD Qbc QbL Qaan Qfn QbG Qcf.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Q8t QcqU QM8 Q9r QMK Qbs ReceiptHistoryRelocationStep ReceiptHistoryCoveredTransfer ReceiptHistoryCoveredDestroy Q1B QbnF QcqZ QU.
Local Abbreviation commit:=(Yh guestFn_modify_state_commit).
Local Abbreviation clear_storage:=(Yh guestFn_destroy_storage).
Local Abbreviation query:=(Yh guestFn_get_account_optional).
Import Qcqa Qcqb Qcqc Qcqd.
Import Qit Q1O QP5 Q3f QkY QbLk Qaxg QjA Qcep QIS Qav Qbp Qd2 Qfy SiteTracker.
Local Abbreviation jset:=(Yh guestFn_jset).
Local Abbreviation jdel:=(Yh guestFn_jdel).
Local Abbreviation setter:=(Yh guestFn_htab_set).
Local Abbreviation deleter:=(Yh guestFn_htab_del).
Definition YjBW(p:prog 64) :=match p with Dec a One _(Dec b One _(DecCall k One f _(Seq _(Dec _ One _ _)))) =>bool_decide(a=strlit "klen" /\ b=strlit "stride" /\ k=strlit "leaf" /\ f=strlit "htab_find_leaf") |_=>false end.
Definition YjBX:=Eval vm_compute in call_closure 5000[] (Qcf.callees jset).
Definition YjBY:=Eval vm_compute in call_closure 5000[] (Qcf.callees jdel).
Definition without(names:list funname)(f g:funname):=existsb(fun k=>bool_decide(k=g))names&&negb(bool_decide(g=f)).
Local Abbreviation outside_set:=(without YjBX(strlit "htab_set")).
Local Abbreviation outside_del:=(without YjBY(strlit "htab_del")).
Example journal_unique_checks: (forallb(YaF YGt outside_set)(functions guestAst)=true/\ forallb(fun f=>membc f YjBX)(Qcf.callees jset)=true/\ forallb(fun g=>forallb(fun f=>membc f YjBX)(Qcf.callees(bodyof g)))YjBX=true/\ forallb(separated YGt outside_set)(subs jset)=true/\ forallb(fun g=>forallb(separated YGt outside_set)(subs(bodyof g)))YjBX=true/\ YGt setter=true) /\ (forallb(YaF YjBW outside_del)(functions guestAst)=true/\ forallb(fun f=>membc f YjBY)(Qcf.callees jdel)=true/\ forallb(fun g=>forallb(fun f=>membc f YjBY)(Qcf.callees(bodyof g)))YjBY=true/\ forallb(separated YjBW outside_del)(subs jdel)=true/\ forallb(fun g=>forallb(separated YjBW outside_del)(subs(bodyof g)))YjBY=true/\ YjBW deleter=true) /\ excludes_site YjBW outside_del Y5t=true/\ outside_del(strlit "htab_get")=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem YjBZ {F}(en u v:state 64 F):code en=Yi ->reached jset en setter u ->reached jset en setter v ->u=v.
Proof.
destruct journal_unique_checks as((Closed&Cr&Cc&Sr&Sc&Mark) &_).
intros C A B;exact(Yilt YGt outside_set Closed jset en YjBX _ u v C Cr Cc Sr Sc Mark A B).
Qed.
Theorem YjBa {F}(en u v:state 64 F):code en=Yi ->reached jdel en deleter u ->reached jdel en deleter v ->u=v.
Proof.
destruct journal_unique_checks as(_& (Closed&Cr&Cc&Sr&Sc&Mark) &_).
intros C A B;exact(Yilt YjBW outside_del Closed jdel en YjBY _ u v C Cr Cc Sr Sc Mark A B).
Qed.
Section Journal.
Variables(O:word 64->N->Prop)(ws:word 64)(item:table_instance).
Variables bs pl rows n bo arr tx log buf msg fence first:word 64.
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Local Abbreviation Pk:=(Yoj O ws item bs pl rows n bo arr tx log buf msg fence first).
Local Abbreviation Key:=(Yuz bs tx msg fence first).
Hypothesis Layout:YqI O ws item bs pl rows n bo arr tx log buf fence first.
  Theorem packet_journal(s z:S)hp next count:Pk s ->Yn s hp ->aligned 3 next ->w2n hp<=w2n next<=w2n Yy ->globals z=(globals s|+(strlit "heap_ptr",ValWord next))|+(strlit "journal_n",ValWord count) ->memaddrs z=memaddrs s ->be z=be s ->Yyp s z hp log ->Pk z/\history_relocation_step log s z bs tx msg fence first/\ (forall off,off+8<=72 ->Yl z tx off=Yl s tx off).
Proof.
intros P Ptr Align Span Names Domain Byte Write.
pose proof P as((Tables&Reads&Floor&Links) &Own&_& (h&Hp&_) &_).
pose proof Layout as(_&_&Before&After&_).
assert(Eh:h=hp)by(unfold Yn in Hp,Ptr;rewrite Hp in Ptr;now injection Ptr).
subst h.
assert(Stop:Yn z next)by(unfold Yn;rewrite Names,!FLOOKUP_UPDATE;reflexivity).
assert(BG:FLOOKUP(globals z)(strlit "bs")=FLOOKUP(globals s)(strlit "bs"))by(rewrite Names,!FLOOKUP_UPDATE;reflexivity).
assert(TG:FLOOKUP(globals z)(strlit "ts")=FLOOKUP(globals s)(strlit "ts"))by(rewrite Names,!FLOOKUP_UPDATE;reflexivity).
destruct(Yfsx s z bs pl rows n bo arr tx log builder msg fence first hp next Tables Reads Ptr Stop Align Span Before After BG TG Domain Byte Write)as(TablesZ&ReadsZ).
assert(Region:YS bs pl rows n bo arr tx log builder fence first log YP).
{ left;left;unfold YbC;right;right;right;left;right;split;reflexivity. }
destruct(YVN s z bs pl rows n bo arr tx log builder msg fence first hp next log YP Tables Ptr Stop(proj1 Span)Region After Domain Byte(fun addr Low Away=>Write addr Low ltac:(lia)))as(Cells&RowFrame).
pose proof(history_relocation_journal s z bs pl rows n bo arr tx log builder msg fence first hp next Tables Ptr Stop Align Span Before After BG TG Domain Byte Write)as Step.
split;[|split;[exact Step|exact Cells]].
refine(YjBG O ws item bs pl rows n bo arr tx log buf msg fence first Layout s z P(conj TablesZ(conj ReadsZ(conj _(fun spec I=>RowFrame spec I(Links spec I))))) (proj1(Step O Own))_ Domain Byte _ _(YjBJ O ws item bs pl rows n bo arr tx log buf msg fence first Layout s z P Step)).
- apply(Yih s z tx Floor);intros spec I.
apply Cells;cbn[tx_rows List.In]in I;repeat destruct I as[<-|I];try contradiction;vm_compute;discriminate.
- intros k I;rewrite Names,!FLOOKUP_UPDATE;cbn[YVL List.In]in I;repeat destruct I as[<-|I];try contradiction;reflexivity.
- intros q Hq;unfold Yn in Hq,Hp;rewrite Hp in Hq;injection Hq as<-;exists next;exact(conj Stop(proj1 Span)).
- intros a L U;apply Write;[|lia].
pose proof Tables as(h2&_&_&_&Hp2&_&_&B1&B2&B3&B4&B5&_).
unfold Yn in Hp,Hp2;rewrite Hp in Hp2;injection Hp2 as<-;lia.
Qed.
Theorem YjBb(s t z:S)tab key value ret:mapped s ->Pk s ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(jset,s)=(Some(panSem.Return ret),t) ->reached jset s setter z ->Pk z/\history_relocation_step log s z bs tx msg fence first/\ (forall off,off+8<=72 ->Yl z tx off=Yl s tx off) /\ Ya z(strlit "t")tab/\Ya z(strlit "key")key/\Ya z(strlit "value")value.
Proof.
intros M P T K V Run At.
pose proof P as(_&_& (J&Cap&_) & (hp&Hp&_&Lim&_) &_).
pose proof Layout as(_&_&Before&After&_).
destruct(YEH jset s s t hp log tab key value ret M Hp Lim ltac:(pose proof(w2n_lt tx);lia)J Cap T K V(reached_root _ _)Run)as(en&fin&rv&next&count&Seen&_&_&_&Tz&Kz&Vz&Al&Span&_&Names&Dom&Byte&Write).
pose proof(YjBZ s z en(proj1 M)At Seen)as ->.
destruct(packet_journal s en hp next _ P Hp Al Span Names Dom Byte(fun a Low Away=>Write a(or_introl Low)Away))as(A&B&C).
exact(conj A(conj B(conj C(conj Tz(conj Kz Vz))))).
Qed.
Theorem YjBc(s t z:S)tab key ret:mapped s ->Pk s ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->evaluate(jdel,s)=(Some(panSem.Return ret),t) ->reached jdel s deleter z ->Pk z/\history_relocation_step log s z bs tx msg fence first/\ (forall off,off+8<=72 ->Yl z tx off=Yl s tx off) /\Ya z(strlit "t")tab.
Proof.
intros M P T K Run At.
pose proof P as(_&_& (J&Cap&_) & (hp&Hp&_&Lim&_) &_).
pose proof Layout as(_&_&Before&After&_).
assert(Bound:w2n log+YP<=dimword 64)by(pose proof(w2n_lt tx);lia).
destruct journal_unique_checks as(_& (Closed&_&_&_&_&Mark) &Early&Getter).
pose proof(reached_root jdel s)as Root.
rewrite journal_delete_shape in Run,Root.
destruct(Yff _ _ _ _ _ _ _ _ _ _ Root Run)as(vs&pc&ls&sh&v&mid&last&Args&L&Enter&Get&Next&Body&End&Cl).
rewrite<-journal_delete_shape in Next.
pose proof(YUI _ _ _ _ _ _ _ _ _ _ _ _ _ _ Run Args L Get)as Shape.
destruct(YIh v Shape)as(x&y& ->).
pose proof L as L0.
rewrite(proj1 M)in L;lazymatch type of Get with evaluate(_,?en)=_=>pose proof(Yb3 8(strlit "htab_get")ltac:(vm_compute;reflexivity)vs pc ls sh L en mid _(proj1 M)Get)as Data end.
injection Data as Mem Gl;lazymatch type of Body with evaluate(_,?st)=_=>set(b:=st)in*end.
assert(Mb:mapped b)by exact(YI _ _ _ _ Get M).
assert(G:globals b=globals s)by exact Gl.
  assert(Work:evaluate(Y5t,b)=(None,b) /\evaluate(YeK3,b)=(Some(panSem.Return ret),last)).
{ assert(Inside:reached(Seq Y5t YeK3)b deleter z).
{ pose proof At as At';rewrite journal_delete_shape in At'.
destruct(Ya5 _ _ _ _ At')as[(Bad&_)|(q&u&Edge&Tail)].
{ exfalso;apply(f_equal YjBW)in Bad;rewrite Mark in Bad;vm_compute in Bad;discriminate Bad. }
inversion Edge;subst.
- match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>pose proof(YeP YjBW outside_del Closed _ _ _ _ _ _(proj1 M)E Getter)as Off end.
pose proof(YaU YjBW outside_del Closed _ _ _ _(proj1 M:code(set_locals _(dec_clock s))=Yi)Off Tail);congruence.
- match goal with E:QJ.entry_call _ _ _ _ _ _,Ev:evaluate(?p2,set_locals ?l2(dec_clock s))=(Some(panSem.Return ?w),?m) |- _=>lazymatch type of Tail with context[m]=>idtac end;destruct E as(vs' &Args' &L' &_);rewrite Args in Args';injection Args' as<-;rewrite L0 in L';injection L' as Eb El _;rewrite<-Eb,<-El,Get in Ev;injection Ev as Ew Em;rewrite<-Ew,<-Em in Tail end.
exact Tail. }
destruct(Ya5 _ _ _ _ Inside)as[(Bad&_)|(q&u&Edge&Tail)].
{ exfalso;apply(f_equal YjBW)in Bad;rewrite Mark in Bad;vm_compute in Bad;discriminate Bad. }
inversion Edge;subst.
{ pose proof(YaU YjBW outside_del Closed _ _ _ _(proj1 Mb)Early Tail);congruence. }
match goal with E:evaluate(Y5t,b)=(None,?w) |- _=>rename E into Pass;assert(Eq:w=b)end.
{ clear -Pass;rewrite evaluate_eqn in Pass;cbn[Y5t evaluate_body]in Pass;destruct(eval b YeK2)as[[[test]| |]|]in Pass;try discriminate Pass;destruct(negb _)in Pass;rewrite evaluate_eqn in Pass;cbn[evaluate_body eval]in Pass;try congruence;destruct(_<=?_)in Pass;congruence. }
subst u;split;[exact Pass|].
rewrite evaluate_eqn in Body;cbn[evaluate_body]in Body;rewrite fix_clock_evaluate,Pass in Body;exact Body. }
destruct Work as(Pass&Work).
assert(Visit:reached jdel s YeK3 b)by(eapply reached_child;[exact Next|apply seq_right_run;exact Pass]).
destruct(YaE YeK0 Y1k b last ret eq_refl Work)as(u&Guard&Tail).
destruct(YeK1 b u(n2w YbO)(proj1 Mb)ltac:(rewrite G;exact Cap)Guard)as(-> &m&Nm&Room).
assert(Path:reached jdel s Y1k b)by(eapply reached_child;[exact Visit|apply seq_right_run;exact Guard]).
assert(Lb:forall k,List.In k[strlit "t";strlit "key"] ->FLOOKUP(locals b)k=FLOOKUP(locals s)k).
{ intros k[<-|[<-|[]]];unfold b;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity. }
assert(Tb:Ya b(strlit "t")tab)by(unfold Ya;rewrite Lb by(left;reflexivity);exact T).
assert(Old:FLOOKUP(locals b)(strlit "old")=Some(panSem.RStruct[ValWord x;ValWord y]))by(unfold b;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(YeJw jdel s b last hp log m tab(Word x)(Word y)ret Mb ltac:(unfold Yn;rewrite G;exact Hp)Lim ltac:(rewrite G;exact J)Nm Room Bound Tb Old Path Tail)as(c&fin&next&Seen&Pub&Last&_&Al&Range&Names&Domain&Byte&Protect&Locals).
destruct(YaE journal_increment(Seq Yfqr(panLang.Return(panLang.Const(n2w 0))))c fin ret eq_refl Pub)as(w&Inc&Rest).
assert(Nz:FLOOKUP(globals c)(strlit "journal_n")=Some(ValWord m))by(rewrite Names,FLOOKUP_UPDATE;exact Nm).
assert(E:w=set_global(strlit "journal_n")(ValWord(m+n2w 1)%w)c).
{ unfold journal_increment in Inc;rewrite evaluate_eqn in Inc;cbn[evaluate_body]in Inc.
assert(Add:eval c(Op asm.Add[Var Global(strlit "journal_n");panLang.Const(n2w 1)])=Some(ValWord(m+n2w 1)%w))by(cbn[eval extra.OPT_MMAP];rewrite Nz;reflexivity).
rewrite Add in Inc;destruct(is_valid_value _ _ _ _)in Inc;[now injection Inc|discriminate Inc]. }
subst w;set(w:=set_global(strlit "journal_n")(ValWord(m+n2w 1)%w)c)in*.
assert(AtCall:reached jdel s Yfqr w)by(eapply reached_child;[eapply reached_child;[exact Seen|apply seq_right_run;exact Inc]|apply seq_left_run]).
destruct(YaE Yfqr _ w fin ret eq_refl Rest)as(after&Call&Fin).
destruct(YbM _ _ _ _ _ Call Logic.I)as(vs2&pc2&ls2&rt2&rv2&fin2&Args2&Look2&Ev2&_&_).
assert(ArgsEq:vs2=[ValWord tab;ValWord key]).
{ change(extra.OPT_MMAP(eval w)[Var Local(strlit "t");Var Local(strlit "key")]=Some vs2)in Args2.
cbn[extra.OPT_MMAP eval]in Args2;change(locals w)with(locals c)in Args2.
rewrite(Locals _(or_introl eq_refl)),(Locals _(or_intror(or_introl eq_refl))),!Lb in Args2 by(cbn;tauto).
unfold Ya in T,K;rewrite T,K in Args2;now injection Args2. }
subst vs2.
assert(Cw:code w=Yi)by exact(YJ _ _(proj1 M)_ _ AtCall).
assert(Fn:FLOOKUP Yi(strlit "htab_del")=Some([(strlit "t",One);(strlit "key",One)],(deleter,One)))by(vm_compute;reflexivity).
pose proof Look2 as LL;unfold lookup_code in LL;rewrite Cw,Fn in LL;destruct(_&&_)%bool in LL;[injection LL as<- <- <-|discriminate LL].
lazymatch type of Ev2 with evaluate(_,?st)=_=>set(en:=st)in*end.
assert(SiteEn:reached jdel s deleter en).
{ eapply reached_child;[exact AtCall|apply called_run with(rt:=One);exists[ValWord tab;ValWord key];split;[exact Args2|split;[exact Look2|exact(YkA _ _ _ _ Call)]]]. }
pose proof(YjBa s z en(proj1 M)At SiteEn)as ->.
destruct(evaluate_invariants _ _ _ _ Get)as(D&_&Bb&_).
destruct(packet_journal s en hp next(m+n2w 1)%w P Hp Al Range)as(A&B&C).
- change(globals c|+(strlit "journal_n",ValWord(m+n2w 1)%w)=(globals s|+(strlit "heap_ptr",ValWord next))|+(strlit "journal_n",ValWord(m+n2w 1)%w));now rewrite Names,G.
- change(memaddrs c=memaddrs s);rewrite Domain;exact D.
- change(be c=be s);rewrite Byte;exact Bb.
- intros a Low Away;change(memory c a=memory s a);rewrite(Protect a(or_introl Low)Away);exact(f_equal(fun m=>m a)Mem).
- exact(conj A(conj B(conj C eq_refl))).
Qed.
End Journal.
End Qcqe.
Module Qcqf.
Import Base.
Import words alignment.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import QaC QZ QT QU QQ Qg7 QaL QbMJ QbMI QOk QbMM Qdf Qat Qau QaT Qae QdJ Qa0 QcN Qad.
Open Scope N_scope.
Local Lemma field_fits spec:List.In spec tx_rows ->record_offset spec+8<=72.
Proof.
cbn[tx_rows List.In];intros[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]]];vm_compute;discriminate.
Qed.
Theorem YjBd {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp spec row key value ret:let R:=fun st=>Ybu st bs pl rows n bo arr tx log builder msg fence first in R s ->List.In spec tx_rows ->record_offset spec<>8 ->Yl s tx(record_offset spec)=Word(Yq row) ->YaS s hp row ->Yn s hp ->aligned 3 hp ->w2n hp<=w2n Yy ->YOW s hp row key ->mapped s ->Ya s(strlit "t")(Yq row) ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->R t/\forall b len a,YS bs pl rows n bo arr tx log builder fence first b len ->YC b len a ->memory t a=memory s a.
Proof.
intros R(Tables&Indexes&Floor&Links)Member Other Slot Row Ptr Align Limit Safe Map T K V Run.
assert(Keep:forall base off q,(base=bs/\off=72 \/base=tx/\off=8) ->Yao s base off(Yq q) ->YaS s hp q ->Yav(YS bs pl rows n bo arr tx log builder fence first)q ->Yav(YV q)row).
{ intros base off q Which ReadSlot ReadRow _.
exact(Yfsi s bs pl rows n bo arr tx log builder msg fence first hp spec row Tables Ptr Member Other Slot(proj1 Row)base off q Which ReadSlot ReadRow). }
destruct(Yfsg s t bs pl rows n bo arr tx log builder msg fence first transaction_fields spec row hp key value ret Tables Member Slot Row Ptr Align Limit Safe Indexes Keep Map T K V Run)as(Ready&Reads).
destruct(Yfst s t bs pl rows n bo arr tx log builder msg fence first hp spec row key value ret Tables Member Slot Row Ptr Align Limit Safe Map T K V Run)as(_&Fields&Linked&Frame).
split;[|exact Frame].
split;[exact Ready|split;[exact Reads|split]].
- apply(Yih s t tx Floor);intros peer In;exact(Fields _(field_fits peer In)).
- intros peer In;exact(Linked peer In(or_intror(Links peer In))).
Qed.
End Qcqf.
Module Qcqg.
Import Qau.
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
Import QcX QZ QT Qag QU QQ QbM Qac QoN QJ QnN QaK QaQ QN Qat Qae.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import Q5D Qa7 QaM QcmF QcmD Qeh Qdf QaT QlS Qay Qas Qb3 Qau QaC Qa0 Qkh QdJ Qg7 QnN Qkf QccK Qaj Qab Q0s.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Q8t QcqU QM8 Q9r QMK Qbs ReceiptHistoryRelocationStep ReceiptHistoryCoveredTransfer ReceiptHistoryCoveredDestroy Q1B QbnF QcqZ QU.
Local Abbreviation commit:=(Yh guestFn_modify_state_commit).
Local Abbreviation clear_storage:=(Yh guestFn_destroy_storage).
Local Abbreviation query:=(Yh guestFn_get_account_optional).
Import Qcqa Qcqb Qcqc Qcqd Qcqe QcmG Qcqf QbMY QbMZ QkY QJw QYK QeF QqS QcqY QbfE QcN Qbl QjA.
Local Abbreviation jset:=(Yh guestFn_jset).
Local Abbreviation setter:=(Yh guestFn_htab_set).
Local Abbreviation record_read:=(Yh guestFn_record_pre_state_read).
Example name_keys_marks:forallb(fun k=>keeps_key k Ydx setter&&keeps_key k Ydx jset&&keeps_key k Ydx record_read)YVL=true.
Proof. vm_compute;reflexivity. Qed.
Lemma YjBe p k:p=setter \/p=jset \/p=record_read ->List.In k YVL ->keeps_key k Ydx p=true.
Proof.
intros P I;pose proof name_keys_marks as All;rewrite List.forallb_forall in All.
pose proof(All k I)as A;repeat rewrite Bool.andb_true_iff in A;destruct A as((A&B) &C).
destruct P as[->|[->| ->]];assumption.
Qed.
  Theorem YjBf {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first o row r hp key value ret X:let base:=YS bs pl rows n bo arr tx log builder fence first in Yam s bs pl rows n bo arr tx log builder msg fence first ->Y7 s bs tx msg fence first X ->List.In row(owner_rows o) ->Yl s(owner_record o bs tx msg)(record_offset row)=Word(Yq r) ->YaS s hp r ->Yn s hp ->Yivq r hp key ->mapped s ->Ya s(strlit "t")(Yq r) ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(setter,s)=(Some(panSem.Return ret),t) ->Y7 t bs tx msg fence first X/\ (exists stop,Yn t stop/\w2n hp<=w2n stop) /\ (forall b len a,base b len \/X b len ->YC b len a ->memory t a=memory s a).
Proof.
intros base RM RX Member Field Row H Q M T K V Run.
pose proof RM as(h&_&_&_&Ptr&Al&Cap&_).
unfold Yn in Ptr;rewrite H in Ptr;injection Ptr as<-.
pose proof(YiT s bs tx msg fence first base X RM RX)as Both.
set(U:=fun b len=>base b len \/X b len)in*.
assert(BsR:U bs 80)by(left;left;left;left;split;reflexivity).
assert(TxR:U tx 72)by(left;left;right;split;reflexivity).
assert(MsgR:U fence(w2n first-w2n fence))by(left;right;split;reflexivity).
destruct Q as[Q|Q].
{ destruct(Yf3l s t bs pl rows n bo arr tx log builder msg fence first U o row r hp key value ret Both BsR TxR MsgR Member Field Row H Al Cap Q M T K V Run)as(stop&target&Next& (Grow&_) &_&_&_&Post&Keep).
split;[exact(Yd3 t bs tx msg fence first U X(fun b len I=>or_intror I)Post)|].
split;[exists stop;exact(conj Next Grow)|exact Keep]. }
destruct(Yf3j s t bs pl rows n bo arr tx log builder msg fence first U o row r hp key value ret(fun _ _=>True)Both BsR TxR MsgR Member Field Row H Al Cap(fun _ _=>Logic.I)ltac:(destruct(YeIc s t hp r key value ret Row H Al Cap Q M T K V Run)as[Same|(ns&ord&ht&Ht&Aligned&Moved)]; [now left|right;exists ns,ord,ht;exact(conj Ht(conj Aligned(conj Moved Logic.I)))])M T K V Run)as(stop&target&Next& (Grow&_) &_&_&_&_&Post&Keep).
split;[exact(Yd3 t bs tx msg fence first U X(fun b len I=>or_intror I)Post)|].
split;[exists stop;exact(conj Next Grow)|exact Keep].
Qed.
Section Marks.
Variables(O:word 64->N->Prop)(ws:word 64)(item:table_instance).
Variables bs pl rows n bo arr tx log buf msg fence first:word 64.
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Local Abbreviation Pk:=(Yoj O ws item bs pl rows n bo arr tx log buf msg fence first).
Local Abbreviation Key:=(Yuz bs tx msg fence first).
Hypothesis Layout:YqI O ws item bs pl rows n bo arr tx log buf fence first.
Lemma YjBg(s t:S)o row r hp key value ret:Pk s ->List.In row(owner_rows o) ->Yl s(owner_record o bs tx msg)(record_offset row)=Word(Yq r) ->YaS s hp r ->Yn s hp ->Yivq r hp key ->mapped s ->Ya s(strlit "t")(Yq r) ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(setter,s)=(Some(panSem.Return ret),t) ->Ybu t bs pl rows n bo arr tx log builder msg fence first ->Pk t/\history_relocation_step log s t bs tx msg fence first.
Proof.
intros P Member Field Row H Q M T K V Run Next.
pose proof P as((RM&_) &Own&_).
pose proof(YjBf s t bs pl rows n bo arr tx log builder msg fence first o row r hp key value ret)as Any.
cbv zeta in Any.
assert(Pass:history_relocation_step log s t bs tx msg fence first)by(intros X RX;destruct(Any X RM RX Member Field Row H Q M T K V Run)as(A1&_&A2);exact(conj A1(fun b len I _ a Cell=>A2 b len a(or_intror I)Cell))).
split;[|exact Pass].
destruct(Any O RM Own Member Field Row H Q M T K V Run)as(OwnT& (stop&Stop&Grow) &Keep).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
refine(YjBG O ws item bs pl rows n bo arr tx log buf msg fence first Layout s t P Next OwnT _ Dom Byte _ _ _).
- intros k I;exact(YjB7 setter s t _ k I(YjBe _ k(or_introl eq_refl)I)(proj1 M)Run).
- intros q Hq;unfold Yn in Hq,H;rewrite H in Hq;injection Hq as<-;exists stop;exact(conj Stop Grow).
- intros a L U.
assert(P88:YS bs pl rows n bo arr tx log builder fence first(n2w 88)(w2n bs+80-88))by(left;left;right;right;right;right;right;split;reflexivity).
apply(Keep _ _ a(or_introl P88));unfold YC;change(w2n(n2w 88:word 64))with 88;lia.
- intros b len a I _ Cell.
destruct Layout as(_&_&_&_&_&_&_&Sub).
exact(Keep b len a(or_intror(Sub b len(or_intror(or_intror I))))Cell).
Qed.
Theorem packet_jset(s t:S)key value ret:mapped s ->Pk s ->Key s key ->(exists tab,Yl s tx 16=Word tab/\Ya s(strlit "t")tab) ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(jset,s)=(Some(panSem.Return ret),t) ->Pk t/\history_relocation_step log s t bs tx msg fence first.
Proof.
intros M P K(tab&Field&T)Ky V Run.
pose proof P as(_&_& (J&Cap&_) & (hp&Hp&_&Lim&_) &_).
pose proof Layout as(_&_&Before&After&_).
destruct(YEH jset s s t hp log tab key value ret M Hp Lim ltac:(pose proof(w2n_lt tx);lia)J Cap T Ky V(reached_root _ _)Run)as(en&fin&rv&next&count&Seen&Body&End&_&_&_&_&_&_&_&_).
destruct(YjBb O ws item bs pl rows n bo arr tx log buf msg fence first Layout s t en tab key value ret M P T Ky V Run Seen)as(Pe&Pass&Cells&Te&Ke&Ve).
pose proof(path_mapped _ _ _ _ M Seen)as Me.
assert(Fe:Yl en tx 16=Word tab)by(rewrite Cells by lia;exact Field).
pose proof(YQV bs tx log msg fence first s en key Pass K)as Kk.
destruct(YjBQ O ws item bs pl rows n bo arr tx log buf msg fence first en key Pe Kk)as(h&r&Hr&Slot&RowE&Width&Query).
rewrite Slot in Fe;injection Fe as<-.
pose proof(proj1 Pe)as Tables.
pose proof(proj1 Tables)as(h2&_&_&_&Hp2&Al2&Cap2&_).
unfold Yn in Hr,Hp2;rewrite Hr in Hp2;injection Hp2 as<-.
assert(In16:List.In(Build_record_table 16 20 24 32)tx_rows)by(right;left;reflexivity).
assert(Next:Ybu fin bs pl rows n bo arr tx log builder msg fence first).
{ destruct Query as[Query|Query].
- exact(proj1(YjBd en fin bs pl rows n bo arr tx log builder msg fence first h _ r key value rv Tables In16 ltac:(cbn;lia)Slot RowE Hr Al2 Cap2(or_introl Query)Me Te Ke Ve Body)).
- exact(proj1(YggO en fin bs pl rows n bo arr tx log builder msg fence first h _ r key value rv Tables In16 ltac:(cbn;lia)Slot RowE Hr Al2 Cap2 Query Me Te Ke Ve Body)). }
destruct(YjBg en fin transaction_fields _ r h key value rv Pe In16 Slot RowE Hr Query Me Te Ke Ve Body Next)as(Pf&Pass2).
split;[exact(packet_frame O ws item bs pl rows n bo arr tx log buf msg fence first fin t End Pf)|].
exact(history_relocation_trans log s en t bs tx msg fence first Pass(history_relocation_trans log en fin t bs tx msg fence first Pass2(history_relocation_frame log fin t bs tx msg fence first End))).
Qed.
Theorem YjBh(s t:S)key:mapped s ->Pk s ->Key s key ->Ya s(strlit "addr")key ->evaluate(Yec 8 "addr",s)=(None,t) ->Pk t/\history_relocation_step log s t bs tx msg fence first.
Proof.
intros M P K A Run;pose proof P as(Tables&_);pose proof Tables as(RM&_).
assert(Tail:Yb2 t bs tx/\Yb8 t tx/\ (forall spec,List.In spec tx_rows ->Ygy t tx spec)).
{ destruct(YjBC bs tx msg fence first s key K)as[L|L].
- destruct(YjBE O ws item bs pl rows n bo arr tx log buf msg fence first s key P L)as(Q&_).
pose proof(YjBF O ws item bs pl rows n bo arr tx log buf msg fence first s key P L A)as Ix.
destruct(YjB3 s t bs pl rows n bo arr tx log builder msg fence first key key RM M Q A Run Ix)as(Ix' &Fl' &Lk' &_).
exact(conj Ix'(conj Fl' Lk')).
- refine(proj2(proj1(YftR s t bs pl rows n bo arr tx log builder msg fence first key M Tables A _ Run))).
intros h row _ _ _ Size;left;right;rewrite Size;exact L. }
destruct Tail as(Ix' &Fl' &Lk').
destruct(YjBO O ws item bs pl rows n bo arr tx log buf msg fence first s key P K)as((h&r&H&Slot&Row&_&Query) &_).
destruct(YjB9 O ws item bs pl rows n bo arr tx log buf msg fence first s P)as(_&Ts).
destruct(Yl4 s t 8 "addr" tx(Yq r)key(proj1 M)Ts Slot A Run)as(en&fin&ret&T&Ky&V&Entry&Body&Exit).
assert(Me:mapped en)by exact(conj(eq_trans(f_equal code Entry)(proj1 M))(eq_trans(f_equal(@memaddrs 64 _)Entry)(proj2 M))).
pose proof(packet_frame O ws item bs pl rows n bo arr tx log buf msg fence first s en Entry P)as Pe.
assert(In8:List.In(Build_record_table 8 20 24 32)tx_rows)by(left;reflexivity).
pose proof(f_equal(@Yx _)Entry)as De.
assert(Se:Yl en tx 8=Word(Yq r)).
{ pose proof(proj2 Slot)as X;change(Yl s tx 8=Word(Yq r))in X;rewrite<-X;exact(f_equal(fun d=>fst d(tx+n2w 8)%w)De). }
assert(He:Yn en h)by(unfold Yn in*;rewrite(f_equal snd De:globals en=globals s);exact H).
pose proof(YiL s en h r Entry Row)as Re.
assert(RMt:Yam fin bs pl rows n bo arr tx log builder msg fence first).
{ pose proof(proj1 Tables)as RMs.
exact(proj1(YjBf en fin bs pl rows n bo arr tx log builder msg fence first transaction_fields _ r h key(n2w 1)ret _(proj1(proj1 Pe)) (proj1(proj1 Pe))In8 Se Re He Query Me T Ky V Body)). }
assert(Next:Ybu fin bs pl rows n bo arr tx log builder msg fence first).
{ pose proof(f_equal(@Yx _)Exit)as D.
refine(Yef t fin _ _ _ _ _ _ _ _ _ _ _ _(eq_sym D)(eq_sym(f_equal(@memaddrs 64 _)Exit))(eq_sym(f_equal(@be 64 _)Exit))_).
split;[exact(YhO fin t bs tx msg fence first _ Exit RMt)|exact(conj Ix'(conj Fl' Lk'))]. }
destruct(YjBg en fin transaction_fields _ r h key(n2w 1)ret Pe In8 Se Re He Query Me T Ky V Body Next)as(Pf&Pass).
split;[exact(packet_frame O ws item bs pl rows n bo arr tx log buf msg fence first fin t Exit Pf)|].
exact(history_relocation_trans log s en t bs tx msg fence first(history_relocation_frame log s en bs tx msg fence first Entry)(history_relocation_trans log en fin t bs tx msg fence first Pass(history_relocation_frame log fin t bs tx msg fence first Exit))).
Qed.
Theorem YjBi(s t:S)key ret:mapped s ->Pk s ->Key s key ->Ya s(strlit "addr")key ->evaluate(record_read,s)=(Some(panSem.Return ret),t) ->Pk t/\history_relocation_step log s t bs tx msg fence first.
Proof.
intros M P K A Run;pose proof P as(Tables&_);pose proof Tables as(RM&_).
assert(Tail:Yb2 t bs tx/\Yb8 t tx/\ (forall spec,List.In spec tx_rows ->Ygy t tx spec)).
{ destruct(YjBC bs tx msg fence first s key K)as[L|L].
- destruct(YjBE O ws item bs pl rows n bo arr tx log buf msg fence first s key P L)as(_&Q).
pose proof(YjBF O ws item bs pl rows n bo arr tx log buf msg fence first s key P L A)as Ix.
destruct(YjB4 s t bs pl rows n bo arr tx log builder msg fence first key key ret RM M Q A Run Ix)as(Ix' &Fl' &Lk' &_).
exact(conj Ix'(conj Fl' Lk')).
- refine(proj2(proj1(YftS s t bs pl rows n bo arr tx log builder msg fence first key ret M Tables A _ Run))).
intros h row _ _ _ Size;left;right;rewrite Size;exact L. }
destruct Tail as(Ix' &Fl' &Lk').
destruct(YjBO O ws item bs pl rows n bo arr tx log buf msg fence first s key P K)as(_& (h&r&H&Slot&Row&_&Query)).
destruct(YjB9 O ws item bs pl rows n bo arr tx log buf msg fence first s P)as(Bs&_).
destruct(YpW s t bs(Yq r)ret(proj1 M)Bs Slot Run)as(en&fin&rv&k&Entry&Exit&Input&T&Ky&V&Body).
assert(Ek:k=key)by(unfold Ya in A,Input;rewrite A in Input;now injection Input).
subst k.
assert(Me:mapped en)by exact(conj(eq_trans(f_equal code Entry)(proj1 M))(eq_trans(f_equal(@memaddrs 64 _)Entry)(proj2 M))).
pose proof(packet_frame O ws item bs pl rows n bo arr tx log buf msg fence first s en Entry P)as Pe.
assert(In72:List.In YaJ(owner_rows block_fields))by(apply in_or_app;right;left;reflexivity).
pose proof(f_equal(@Yx _)Entry)as De.
assert(Se:Yl en bs 72=Word(Yq r)).
{ pose proof(proj2 Slot)as X;change(Yl s bs 72=Word(Yq r))in X;rewrite<-X;exact(f_equal(fun d=>fst d(bs+n2w 72)%w)De). }
assert(He:Yn en h)by(unfold Yn in*;rewrite(f_equal snd De:globals en=globals s);exact H).
pose proof(YiL s en h r Entry Row)as Re.
assert(RMt:Yam fin bs pl rows n bo arr tx log builder msg fence first).
{ exact(proj1(YjBf en fin bs pl rows n bo arr tx log builder msg fence first block_fields YaJ r h key(n2w 1)rv _(proj1(proj1 Pe)) (proj1(proj1 Pe))In72 Se Re He Query Me T Ky V Body)). }
assert(Next:Ybu fin bs pl rows n bo arr tx log builder msg fence first).
{ pose proof(f_equal(@Yx _)Exit)as D.
refine(Yef t fin _ _ _ _ _ _ _ _ _ _ _ _(eq_sym D)(eq_sym(f_equal(@memaddrs 64 _)Exit))(eq_sym(f_equal(@be 64 _)Exit))_).
split;[exact(YhO fin t bs tx msg fence first _ Exit RMt)|exact(conj Ix'(conj Fl' Lk'))]. }
destruct(YjBg en fin block_fields YaJ r h key(n2w 1)rv Pe In72 Se Re He Query Me T Ky V Body Next)as(Pf&Pass).
split;[exact(packet_frame O ws item bs pl rows n bo arr tx log buf msg fence first fin t Exit Pf)|].
exact(history_relocation_trans log s en t bs tx msg fence first(history_relocation_frame log s en bs tx msg fence first Entry)(history_relocation_trans log en fin t bs tx msg fence first Pass(history_relocation_frame log fin t bs tx msg fence first Exit))).
Qed.
End Marks.
End Qcqg.
Module Qcqh.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QJ Qav Qdu QacV.
Open Scope N_scope.
Local Opaque evaluate.
Import Qcqd Qd2 QkD Qcf.
  Definition tail_names:=Eval vm_compute in call_closure 5000[](Qcf.callees Yb4).
Fixpoint quiet_names(mark:prog 64->bool)(fuel:nat)(names:list funname):list funname:=match fuel with O=>names|S k=>let keep:=List.filter(fun f=>excludes_site mark(fun g=>existsb(fun k=>bool_decide(k=g))names)(bodyof f))names in if Nat.eqb(List.length keep)(List.length names)then names else quiet_names mark k keep end.
Definition YjBj(p:prog 64):bool:=match p with Call(Some(_,Some _))_ _=>true|_=>false end.
Definition YjBk:=Eval vm_compute in quiet_names YjBj 200 tail_names.
Definition calm f:=existsb(fun k=>bool_decide(k=f))YjBk.
Definition stopped(r:option(result 64)):Prop:=match r with|None|Some(panSem.Return _)|Some Break|Some Continue=>False|_=>True end.
Local Ltac resume_entry H:=destruct H as(vs&Args&Lookup&Nonzero);rewrite Args,Lookup, (proj2(N.eqb_neq _ _)Nonzero),fix_clock_evaluate.
Lemma YjBl {F} p(s:state 64 F)q u:YjBj p=false ->child_run p s q u ->stopped(fst(evaluate(q,u))) ->stopped(fst(evaluate(p,s))).
Proof.
intros Plain Edge Bad;destruct Edge;rewrite(evaluate_eqn _)at 1;cbn[evaluate_body];try rewrite fix_clock_evaluate.
- rewrite H, (proj2(bool_decide_spec _)H0).
change(set_var x val s)with(set_locals(locals s|+ (x,val))s)in Bad.
destruct(evaluate(p,set_locals(locals s|+ (x,val))s));exact Bad.
- destruct(evaluate(p,s))as[[res|]next];[exact Bad|destruct Bad].
- rewrite H;exact Bad.
- rewrite H. cbn[ValWord]. destruct(negb _);exact Bad.
- resume_entry H.
destruct(evaluate(body,set_locals ls(dec_clock s)))as[[res|]next];[|destruct Bad].
destruct kind as[[dst[h|]]|];[discriminate Plain| |];destruct res;try destruct Bad;exact Logic.I.
- resume_entry H.
destruct(evaluate(body,set_locals ls(dec_clock s)))as[[res|]next];[|destruct Bad].
destruct res;try destruct Bad;exact Logic.I.
- rewrite H. cbn[ValWord]. assert(Nonzero:bool_decide(w=n2w 0) =false).
{ destruct(bool_decide _)eqn:Zero; [apply bool_decide_spec in Zero;contradiction|reflexivity]. }
rewrite Nonzero, (proj2(N.eqb_neq _ _)H1);cbn[negb].
destruct(evaluate(p,dec_clock s))as[[res|]next];[|destruct Bad].
destruct res;try destruct Bad;exact Logic.I.
- rewrite H. cbn[ValWord]. assert(Nonzero:bool_decide(w=n2w 0) =false).
{ destruct(bool_decide _)eqn:Zero; [apply bool_decide_spec in Zero;contradiction|reflexivity]. }
rewrite Nonzero, (proj2(N.eqb_neq _ _)H1);cbn[negb].
rewrite H2. destruct H3 as[->| ->];exact Bad.
- discriminate Plain.
- resume_entry H. rewrite H0.
rewrite(proj2(bool_decide_spec _)H1), (proj2(bool_decide_spec _)H2).
destruct(evaluate(q,_))as[rr finish];exact Bad.
Qed.
    Lemma YjBm {F} p(s t:state 64 F)v:evaluate(p,s)=(Some(panSem.Return v),t) ->~stopped(fst(evaluate(p,s))).
Proof. intros ->;exact(fun B=>B). Qed.
Lemma YjBn {F} p(s t:state 64 F):evaluate(p,s)=(None,t) ->~stopped(fst(evaluate(p,s))).
Proof. intros ->;exact(fun B=>B). Qed.
End Qcqh.
Module Qcqi.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QJ Qaf Qav Qbp QdO Qdu Qaj Qaq QacV.
Open Scope N_scope.
Local Opaque evaluate.
Import Qcqd Qcqh.
  Section Walk.
Variables(K:list mlstring)(mark:prog 64->bool)(allow:funname->bool)(leaf cut:prog 64->bool) (effect nested:funname->list(exp 64)->bool).
Definition free_name x:=negb(existsb(fun k=>bool_decide(k=x))K).
Fixpoint keeps(p:prog 64):bool:=if leaf p then true else match p with|Skip|panLang.Return _|Raise _ _=>true|Assign Local x _=>free_name x|Seq a b|If _ a b=>keeps a&&keeps b|While _ b=>ordinary_with_bytes b&&keeps b|Dec x _ _ b=>free_name x&&keeps b|DecCall x _ f args b=>effect f args&&free_name x&&keeps b|Call(Some(None,None))f args=>effect f args|Call(Some(Some(Local,x),None))f args=>effect f args&&free_name x|_=>false end.
Fixpoint exits(p:prog 64):bool:=if cut p then true else match p with|Skip|panLang.Return _|Raise _ _|Assign _ _ _|Store _ _|Call(Some(_,None))_ _=>true|Seq a b=>exits a&&keeps a&&exits b|If _ a b=>exits a&&exits b|While _ b=>exits b&&ordinary_with_bytes b&&keeps b|Dec x _ _ b=>free_name x&&exits b|DecCall x _ f args b=>effect f args&&free_name x&&exits b|_=>false end.
Fixpoint walk(p:prog 64):bool:=if excludes_site mark allow p then true else if cut p then true else negb(mark p) &&match p with|Dec x _ _ b=>free_name x&&walk b|Seq a b=>walk a&&walk b&&(excludes_site mark allow b||keeps a) |If _ a b=>walk a&&walk b|While _ b=>walk b&&ordinary_with_bytes b&&keeps b|DecCall x _ f args b=>(allow f||nested f args) &&free_name x&&walk b&&(excludes_site mark allow b||effect f args) |Call(Some(_,None))f args=>allow f||nested f args|_=>false end.
Context {F:Type}(root:prog 64)(start:state 64 F)(L M:state 64 F->Prop)(Site:prog 64->state 64 F->Prop).
Hypothesis coded:code start=Yi.
Hypothesis closed:forallb(YaF mark allow)(functions guestAst)=true.
Hypothesis same:forall s t,Yx t=Yx s ->memaddrs t=memaddrs s ->be t=be s -> (forall k,List.In k K ->FLOOKUP(locals t)k=FLOOKUP(locals s)k) ->L s ->L t.
Hypothesis exit:forall s t,Yx t=Yx s ->memaddrs t=memaddrs s ->be t=be s ->M s ->M t.
Hypothesis seed:forall s,L s ->M s.
Hypothesis leaves:forall p s t,leaf p=true ->reached root start p s ->L s ->evaluate(p,s)=(None,t) ->L t.
Hypothesis effects:forall p u f args body ls rt v t,effect f args=true ->YN p f args ->reached root start p u ->L u ->QJ.entry_call u f args body ls rt ->evaluate(body,set_locals ls(dec_clock u))=(Some(panSem.Return v),t) ->L(set_locals(locals u)t).
Hypothesis inner:forall p u f args body ls rt v z,nested f args=true ->YN p f args ->reached root start p u ->L u ->QJ.entry_call u f args body ls rt ->evaluate(body,set_locals ls(dec_clock u))=(Some(panSem.Return v),z) ->forall q t,reached body(set_locals ls(dec_clock u))q t ->mark q=true ->Site q t.
Hypothesis cut_exits:forall p s v t,cut p=true ->reached root start p s ->L s ->evaluate(p,s)=(Some(panSem.Return v),t) ->M t.
Hypothesis cut_sites:forall p s,cut p=true ->reached root start p s ->~stopped(fst(evaluate(p,s))) ->L s ->forall q t,reached p s q t ->mark q=true ->Site q t.
Lemma YjBo p u f args body ls rt v t:reached root start p u ->effect f args=true ->YN p f args ->L u ->QJ.entry_call u f args body ls rt ->evaluate(body,set_locals ls(dec_clock u))=(Some(panSem.Return v),t) ->L(set_locals(locals u)t).
Proof. intros A B C D E G;exact(effects p u f args body ls rt v t B C A D E G). Qed.
Lemma YjBp x k:free_name x=true ->List.In k K ->k<>x.
Proof.
intros Free I ->;unfold free_name in Free;apply Bool.negb_true_iff in Free.
rewrite(proj2(List.existsb_exists _ _)(ex_intro _ x(conj I(proj2(bool_decide_spec _)eq_refl))))in Free;discriminate Free.
Qed.
Lemma YjBq x v s:free_name x=true ->L s ->L(set_var x v s).
Proof.
intros Free;refine(same s(set_var x v s)eq_refl eq_refl eq_refl _);intros k I;cbn[set_var set_locals locals].
rewrite FLOOKUP_UPDATE;destruct(decide _)as[E|_];[contradiction(YjBp x k Free I(eq_sym E))|reflexivity].
Qed.
Lemma YjBr x(s u:state 64 F)saved:free_name x=true ->L u ->L(set_locals(res_var(locals u)(x,saved))u).
Proof.
intros Free;refine(same u(set_locals(res_var(locals u)(x,saved))u)eq_refl eq_refl eq_refl _);intros k I;cbn[set_locals locals].
rewrite FLOOKUP_pan_res_var_thm;destruct(decide _)as[E|_];[|reflexivity].
first[contradiction(YjBp x k Free I E)|contradiction(YjBp x k Free I(eq_sym E))].
Qed.
Lemma YjBs p:keeps p=true ->forall s t,reached root start p s ->L s ->evaluate(p,s)=(None,t) ->L t.
Proof.
induction p;intros Check st fin At Init Run;cbn[keeps]in Check;match type of Check with context[if leaf ?q then _ else _]=>destruct(leaf q)eqn:Leaf end;try exact(leaves _ st fin Leaf At Init Run);try discriminate Check.
all:try solve[rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;injection Run as<-;exact Init].
- rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite ?fix_clock_evaluate in Run.
apply andb_true_iff in Check as(Free&Body).
destruct(eval st e)as[val|]eqn:Read;[|discriminate Run];destruct(bool_decide _)eqn:Shape;[|discriminate Run].
change(set_locals _ st)with(set_var m val st)in Run.
destruct(evaluate(p,_))as[res u]eqn:B;injection Run as -> <-.
apply(YjBr m st);[exact Free|].
refine(IHp Body _ u(reached_child _ _ _ _ _ _ At(dec_run _ _ _ _ _ _ Read(proj1(bool_decide_spec _)Shape))) (YjBq m val st Free Init)B).
- destruct v;[|discriminate Check].
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
destruct(eval st e);[|discriminate Run];destruct(is_valid_value _ _ _ _);[|discriminate Run].
injection Run as<-;exact(YjBq m _ st Check Init).
- rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite ?fix_clock_evaluate in Run.
apply andb_true_iff in Check as(A&B).
destruct(evaluate(p1,st))as[[res|]u]eqn:U;[discriminate Run|].
exact(IHp2 B u fin(reached_child _ _ _ _ _ _ At(seq_right_run _ _ _ _ U)) (IHp1 A st u(reached_child _ _ _ _ _ _ At(seq_left_run _ _ _))Init U)Run).
- rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite ?fix_clock_evaluate in Run.
apply andb_true_iff in Check as(A&B).
destruct(eval st e)as[[[w]| |]|]eqn:G;try discriminate Run.
pose proof(reached_child _ _ _ _ _ _ At(branch_run _ p1 p2 _ _ G))as Next;cbv beta in Next.
destruct(negb _);[exact(IHp1 A st fin Next Init Run)|exact(IHp2 B st fin Next Init Run)].
- apply andb_true_iff in Check as(Ord&Body).
remember(clock st)as fuel eqn:Fuel;revert st Fuel At Init Run.
induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0);intros st ->At Init Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite ?fix_clock_evaluate in Run.
destruct(eval st e)as[[[w]| |]|]eqn:G;try discriminate Run.
destruct(negb _)eqn:On;[|injection Run as<-;exact Init].
destruct(clock st=?0)eqn:Tick;[discriminate Run|apply N.eqb_neq in Tick].
assert(Nz:w<>n2w 0)by(intro Eq;subst w;discriminate On).
destruct(evaluate(p,dec_clock st))as[res u]eqn:B.
pose proof(YfF p Ord _ _ _ B)as Flow.
destruct res as[res|];[destruct res;try discriminate Run;contradiction Flow|].
assert(Lu:L u)by exact(IHp Body _ u(reached_child _ _ _ _ _ _ At(while_body_run _ _ _ _ G Nz Tick)) (same st(dec_clock st)eq_refl eq_refl eq_refl(fun _ _=>eq_refl)Init)B).
pose proof(evaluate_clock _ _ _ _ B)as Cl;change(clock(dec_clock st))with(clock st-1)in Cl.
exact(IH(clock u)ltac:(lia)u eq_refl(reached_child _ _ _ _ _ _ At(while_next_run _ _ _ _ _ _ G Nz Tick B(or_introl eq_refl)))Lu Run).
- destruct o as[[[[[|]x]|][handler|]]|];try discriminate Check.
all:rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite ?fix_clock_evaluate in Run.
all:destruct(extra.OPT_MMAP _ _)as[vs|]eqn:Args;[|discriminate Run];destruct(lookup_code _ _ _)as[[body[ls rt]]|]eqn:Look;[|discriminate Run];destruct(clock st=?0)eqn:Tick;[discriminate Run|apply N.eqb_neq in Tick];rewrite fix_clock_evaluate in Run;destruct(evaluate(body,_))as[res u]eqn:B;destruct res as[res|];[|discriminate Run];destruct res;try discriminate Run;destruct(negb _);try discriminate Run.
+apply andb_true_iff in Check as(Eff&Free).
destruct(is_valid_value _ _ _ _);[|discriminate Run];injection Run as<-.
cbn[set_kvar];apply(YjBq x _ _ Free).
exact(YjBo _ st m l body ls rt v u At Eff(conj eq_refl eq_refl)Init(ex_intro _ vs(conj Args(conj Look Tick)))B).
+injection Run as<-.
exact(YjBo _ st m l body ls rt v u At Check(conj eq_refl eq_refl)Init(ex_intro _ vs(conj Args(conj Look Tick)))B).
- rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite ?fix_clock_evaluate in Run.
repeat rewrite andb_true_iff in Check;destruct Check as((Eff&Free) &Body).
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:Args;[|discriminate Run];destruct(lookup_code _ _ _)as[[body[ls rt]]|]eqn:Look;[|discriminate Run];destruct(clock st=?0)eqn:Tick;[discriminate Run|apply N.eqb_neq in Tick];rewrite fix_clock_evaluate in Run;destruct(evaluate(body,_))as[res u]eqn:B;destruct res as[res|];[|discriminate Run].
destruct res;try discriminate Run;destruct(_&&_)%bool eqn:Shapes;[|discriminate Run].
pose proof(ex_intro _ vs(conj Args(conj Look Tick)):QJ.entry_call st m0 l body ls rt)as Enter.
apply andb_true_iff in Shapes as(S1&S2);apply bool_decide_spec in S1,S2.
destruct(evaluate(p,_))as[res w]eqn:C;injection Run as -> <-.
apply(YjBr m st);[exact Free|].
refine(IHp Body _ w(reached_child _ _ _ _ _ _ At(continuation_run _ _ _ _ _ _ _ _ _ _ _ Enter B S1 S2)) (YjBq m v _ Free(YjBo _ st m0 l body ls rt v u At Eff(conj eq_refl eq_refl)Init Enter B))C).
- rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
repeat match type of Run with context[match ?x with _=>_ end]=>destruct x end;discriminate Run.
- rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
repeat match type of Run with context[match ?x with _=>_ end]=>destruct x end;discriminate Run.
Qed.
Lemma YjBt u l:M u ->M(set_locals l u).
Proof. exact(exit u(set_locals l u)eq_refl eq_refl eq_refl). Qed.
Lemma exits_sound p:exits p=true ->forall s t v,reached root start p s ->L s ->evaluate(p,s)=(Some(panSem.Return v),t) ->M t.
Proof.
induction p;intros Check st fin val At Init Run;cbn[exits]in Check;match type of Check with context[if cut ?q then _ else _]=>destruct(cut q)eqn:Stop end;try exact(cut_exits _ st val fin Stop At Init Run);try discriminate Check.
- rewrite evaluate_eqn in Run;discriminate Run.
- rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite ?fix_clock_evaluate in Run.
apply andb_true_iff in Check as(Free&Body).
destruct(eval st e)as[w|]eqn:Read;[|discriminate Run];destruct(bool_decide _)eqn:Shape;[|discriminate Run].
change(set_locals _ st)with(set_var m w st)in Run.
destruct(evaluate(p,_))as[res u]eqn:B;injection Run as -> <-.
apply YjBt;refine((IHp Body _ u val(reached_child _ _ _ _ _ _ At(dec_run _ _ _ _ _ _ Read(proj1(bool_decide_spec _)Shape))) (YjBq m w st Free Init)B)).
- rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
destruct(eval st e);[|discriminate Run];destruct(is_valid_value _ _ _ _);discriminate Run.
- rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
destruct(eval st e)as[[[w]| |]|],(eval st e0);try discriminate Run;destruct(mem_stores _ _ _ _);discriminate Run.
- rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite ?fix_clock_evaluate in Run.
repeat rewrite andb_true_iff in Check;destruct Check as((A&Ka) &B).
destruct(evaluate(p1,st))as[[res|]u]eqn:U.
+injection Run as -> ->;exact(IHp1 A st fin val(reached_child _ _ _ _ _ _ At(seq_left_run _ _ _))Init U).
+exact(IHp2 B u fin val(reached_child _ _ _ _ _ _ At(seq_right_run _ _ _ _ U)) (YjBs p1 Ka st u(reached_child _ _ _ _ _ _ At(seq_left_run _ _ _))Init U)Run).
- rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite ?fix_clock_evaluate in Run.
apply andb_true_iff in Check as(A&B).
destruct(eval st e)as[[[w]| |]|]eqn:G;try discriminate Run.
pose proof(reached_child _ _ _ _ _ _ At(branch_run _ p1 p2 _ _ G))as Next;cbv beta in Next.
destruct(negb _);[exact(IHp1 A st fin val Next Init Run)|exact(IHp2 B st fin val Next Init Run)].
- repeat rewrite andb_true_iff in Check;destruct Check as((Ex&Ord) &Body).
remember(clock st)as fuel eqn:Fuel;revert st Fuel At Init Run.
induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0);intros st ->At Init Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite ?fix_clock_evaluate in Run.
destruct(eval st e)as[[[w]| |]|]eqn:G;try discriminate Run.
destruct(negb _)eqn:On;[|discriminate Run].
destruct(clock st=?0)eqn:Tick;[discriminate Run|apply N.eqb_neq in Tick].
assert(Nz:w<>n2w 0)by(intro Eq;subst w;discriminate On).
destruct(evaluate(p,dec_clock st))as[res u]eqn:B.
pose proof(YfF p Ord _ _ _ B)as Flow.
pose proof(reached_child _ _ _ _ _ _ At(while_body_run _ _ _ _ G Nz Tick))as Inside.
pose proof(same st(dec_clock st)eq_refl eq_refl eq_refl(fun _ _=>eq_refl)Init)as Here.
destruct res as[res|].
{ destruct res;try discriminate Run;contradiction Flow. }
pose proof(evaluate_clock _ _ _ _ B)as Cl;change(clock(dec_clock st))with(clock st-1)in Cl.
exact(IH(clock u)ltac:(lia)u eq_refl(reached_child _ _ _ _ _ _ At(while_next_run _ _ _ _ _ _ G Nz Tick B(or_introl eq_refl)))(YjBs p Body _ u Inside Here B)Run).
- destruct o as[[dst[handler|]]|];try discriminate Check.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite ?fix_clock_evaluate in Run.
destruct(extra.OPT_MMAP _ _)as[vs|];[|discriminate Run];destruct(lookup_code _ _ _)as[[body[ls rt]]|];[|discriminate Run];destruct(clock st=?0);[discriminate Run|];rewrite fix_clock_evaluate in Run;destruct(evaluate(body,_))as[res u];destruct res as[res|];[|discriminate Run];destruct res;try discriminate Run;destruct(negb _);try discriminate Run.
destruct dst as[[kind x]|];[destruct(is_valid_value _ _ _ _)|];discriminate Run.
- rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite ?fix_clock_evaluate in Run.
repeat rewrite andb_true_iff in Check;destruct Check as((Eff&Free) &Body).
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:Args;[|discriminate Run];destruct(lookup_code _ _ _)as[[body[ls rt]]|]eqn:Look;[|discriminate Run];destruct(clock st=?0)eqn:Tick;[discriminate Run|apply N.eqb_neq in Tick];rewrite fix_clock_evaluate in Run;destruct(evaluate(body,_))as[res u]eqn:B;destruct res as[res|];[|discriminate Run].
destruct res;try discriminate Run;destruct(_&&_)%bool eqn:Shapes;[|discriminate Run].
pose proof(ex_intro _ vs(conj Args(conj Look Tick)):QJ.entry_call st m0 l body ls rt)as Enter.
apply andb_true_iff in Shapes as(S1&S2);apply bool_decide_spec in S1,S2.
destruct(evaluate(p,_))as[res w]eqn:C;injection Run as -> <-.
apply YjBt;refine((IHp Body _ w val(reached_child _ _ _ _ _ _ At(continuation_run _ _ _ _ _ _ _ _ _ _ _ Enter B S1 S2)) (YjBq m v _ Free(YjBo _ st m0 l body ls rt v u At Eff(conj eq_refl eq_refl)Init Enter B))C)).
- rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
destruct(FLOOKUP _ _),(eval st e);try discriminate Run;destruct(_&&_)%bool;discriminate Run.
- rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
destruct(eval st e);[|discriminate Run];destruct(_<=?_);[|discriminate Run];injection Run as _<-.
exact(exit st(empty_locals st)eq_refl eq_refl eq_refl(seed st Init)).
Qed.
Lemma YjBu p(u:state 64 F)f args body ls rt:YjBj p=false ->~stopped(fst(evaluate(p,u))) ->YN p f args ->QJ.entry_call u f args body ls rt ->exists v z,evaluate(body,set_locals ls(dec_clock u))=(Some(panSem.Return v),z).
Proof.
intros Plain Good Here Enter.
assert(Edge:child_run p u body(set_locals ls(dec_clock u))).
{ destruct p;cbn[YN]in Here;try contradiction;destruct Here as[-> ->]; [exact(called_run _ _ _ _ _ _ _ Enter)|exact(bound_run _ _ _ _ _ _ _ _ _ Enter)]. }
assert(Calm:~stopped(fst(evaluate(body,set_locals ls(dec_clock u)))))by(intro B;exact(Good(YjBl _ _ _ _ Plain Edge B))).
assert(Alive:~broken(fst(evaluate(p,u)))).
{ intro B;apply Good;destruct B as[->| ->];exact Logic.I. }
destruct(YjBV p u p u f args body ls rt Alive(reached_root _ _)Here Enter)as(r&t&Run&Kind).
rewrite Run in Calm|-*;destruct Kind as[(v& ->)|[(tag&v& ->)|(e& ->)]]; [exists v,t;reflexivity|exfalso;exact(Calm Logic.I)|exfalso;exact(Calm Logic.I)].
Qed.
Theorem YjBv p:walk p=true ->forall s q t,reached root start p s ->~stopped(fst(evaluate(p,s))) ->L s ->reached p s q t ->mark q=true ->Site q t.
Proof.
assert(Next:forall p(s:state 64 F)x u,~stopped(fst(evaluate(p,s))) ->YjBj p=false ->child_run p s x u ->~stopped(fst(evaluate(x,u)))).
{ intros p0 s0 x u Good Plain Edge B;exact(Good(YjBl _ _ _ _ Plain Edge B)). }
induction p;intros Check st site fin Root Good Init At Mark;cbn[walk]in Check;match type of Check with context[if ?test then _ else _]=>destruct test eqn:Safe end;try solve[pose proof(YaU mark allow closed _ _ _ _(YJ _ _ coded _ _ Root)Safe At);congruence];match type of Check with context[if cut ?q then _ else _]=>destruct(cut q)eqn:Stop end;try exact(cut_sites _ st Stop Root Good Init site fin At Mark);apply andb_true_iff in Check as(Off&Check);apply Bool.negb_true_iff in Off;try discriminate Check;destruct(Ya5 _ _ _ _ At)as[(<- &_)|(x&u&Edge&Tail)];try congruence;pose proof(reached_child _ _ _ _ _ _ Root Edge)as Path;pose proof(YJ _ _ coded _ _ Root)as Cs;repeat rewrite andb_true_iff in Check.
- pose proof(Next _ _ _ _ Good eq_refl Edge)as Live.
inversion Edge;subst;destruct Check as(Free&Body).
exact(IHp Body _ _ _ Path Live(YjBq m val st Free Init)Tail Mark).
- pose proof(Next _ _ _ _ Good eq_refl Edge)as Live.
destruct Check as((A&B) &Prefix);inversion Edge;subst.
+exact(IHp1 A _ _ _ Path Live Init Tail Mark).
+apply orb_true_iff in Prefix as[Bad|Keep].
{ pose proof(YaU mark allow closed _ _ _ _(YJ _ _ coded _ _ Path)Bad Tail);congruence. }
exact(IHp2 B _ _ _ Path Live(YjBs p1 Keep _ _(reached_child _ _ _ _ _ _ Root(seq_left_run _ _ _))Init ltac:(eassumption))Tail Mark).
- pose proof(Next _ _ _ _ Good eq_refl Edge)as Live.
destruct Check as(A&B);inversion Edge;subst.
match type of Tail with reached(if ?g then _ else _)_ _ _=>destruct g end; [exact(IHp1 A _ _ _ Path Live Init Tail Mark)|exact(IHp2 B _ _ _ Path Live Init Tail Mark)].
- destruct Check as((Body&Ord) &Keep).
clear x u Edge Tail Path Cs.
remember(clock st)as fuel eqn:Fuel;revert st Fuel Root Good Init At.
induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0);intros st ->Root Good Init At.
destruct(Ya5 _ _ _ _ At)as[(<- &_)|(x&u&Edge&Tail)];try congruence.
pose proof(reached_child _ _ _ _ _ _ Root Edge)as Path.
pose proof(Next _ _ _ _ Good eq_refl Edge)as Live.
pose proof(same st(dec_clock st)eq_refl eq_refl eq_refl(fun _ _=>eq_refl)Init)as Here.
inversion Edge;subst.
+exact(IHp Body _ _ _ Path Live Here Tail Mark).
+match goal with B:evaluate(p,dec_clock st)=(?r,u),R:_ \/_|- _=>pose proof(YfF p Ord _ _ _ B)as Flow;pose proof(evaluate_clock _ _ _ _ B)as Cl;change(clock(dec_clock st))with(clock st-1)in Cl;destruct R as[->| ->];[|contradiction Flow];refine(IH(clock u)ltac:(lia)u eq_refl Path Live(YjBs p Keep _ u _ Here B)Tail);eapply reached_child;[exact Root|eapply while_body_run;eassumption]end.
- destruct o as[[dst[handler|]]|];try discriminate Check;inversion Edge;subst.
match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>apply orb_true_iff in Check as[Out|In]; [pose proof(YeP mark allow closed _ _ _ _ _ _ Cs E Out)as Bad;pose proof(YaU mark allow closed _ _ _ _(YJ _ _ coded _ _ Path)Bad Tail);congruence|destruct(YjBu _ st _ _ _ _ _(eq_refl:YjBj(Call(Some(dst,None))m l)=false)Good(conj eq_refl eq_refl)E)as(v&z&Run);exact(inner(Call(Some(dst,None))m l)st _ _ _ _ _ v z In(conj eq_refl eq_refl)Root Init E Run site fin Tail Mark)]end.
- destruct Check as(((Allowed&Free) &Rest) &Effect);inversion Edge;subst.
+match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>apply orb_true_iff in Allowed as[Out|In]; [pose proof(YeP mark allow closed _ _ _ _ _ _ Cs E Out)as Bad;pose proof(YaU mark allow closed _ _ _ _(YJ _ _ coded _ _ Path)Bad Tail);congruence|destruct(YjBu(DecCall m s m0 l p)st _ _ _ _ _ eq_refl Good(conj eq_refl eq_refl)E)as(v&z&Run);exact(inner(DecCall m s m0 l p)st _ _ _ _ _ v z In(conj eq_refl eq_refl)Root Init E Run site fin Tail Mark)]end.
+pose proof(Next _ _ _ _ Good eq_refl Edge)as Live.
apply orb_true_iff in Effect as[Bad|Eff].
{ pose proof(YaU mark allow closed _ _ _ _(YJ _ _ coded _ _ Path)Bad Tail);congruence. }
match goal with E:QJ.entry_call _ _ _ _ _ _,B:evaluate(_,_)=(Some(panSem.Return ?w),?z) |- _=>refine(IHp Rest _ _ _ Path Live(YjBq m w _ Free(YjBo _ st m0 l _ _ _ w z Root Eff _ Init E B))Tail Mark);split;reflexivity end.
Qed.
End Walk.
End Qcqi.
Module Qcqj.
Import Qau.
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
Import QcX QZ QT QU QQ QbM QoN Qaf QJ QnN QN QG.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import Q5D QaM QcmF QcmD QaT QlS Qay Qas Qau Qa0 Qg7 QnN Qkf QccK Qaj Qab Q0s Qaq.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Q8t QcqU QM8 Q9r QMK Qbs ReceiptHistoryRelocationStep ReceiptHistoryCoveredTransfer ReceiptHistoryCoveredDestroy Q1B QbnF QcqZ QU.
Local Abbreviation commit:=(Yh guestFn_modify_state_commit).
Local Abbreviation clear_storage:=(Yh guestFn_destroy_storage).
Local Abbreviation query:=(Yh guestFn_get_account_optional).
Import Qcqa Qcqb Qcqc Qcqd Qcqe Qcqg Qcqh Qcqi QjA Qav Qbp Qbc QeF QbMO.
Local Abbreviation jset:=(Yh guestFn_jset).
Local Abbreviation jdel:=(Yh guestFn_jdel).
Local Abbreviation setter:=(Yh guestFn_htab_set).
Local Abbreviation deleter:=(Yh guestFn_htab_del).
  Definition YjBw(p:prog 64):bool:=match p with|Seq(panLang.Call _ f _)(DecCall _ _ g[panLang.Load One(Op asm.Add[Var Global h;_]);_]_)=>bool_decide(f=strlit "htab_set") &&bool_decide(g=strlit "htab_get") &&bool_decide(h=strlit "ts") |_=>false end.
Definition site_mark p:=YGt p||YjBW p||YjBw p.
Definition YjBx:=Eval vm_compute in quiet_names site_mark 200 tail_names.
Definition plain f:=existsb(fun k=>bool_decide(k=f))YjBx.
Definition YjBy(p:prog 64):prog 64:=match p with Dec _ _ _ b=>b|_=>panLang.Skip end.
Example site_mark_checks:forallb(YaF site_mark plain)(functions guestAst)=true/\ site_mark setter=true/\site_mark deleter=true/\site_mark query=true/\ excludes_site site_mark plain(YjBy setter)=true/\excludes_site site_mark plain(YjBy deleter)=true/\ YjBw setter=false/\YjBw deleter=false/\YjBW setter=false/\YGt deleter=false.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma Y5B {F}(u:state 64 F)f args body ls rt ps b0 rt0:code u=Yi ->QJ.entry_call u f args body ls rt ->FLOOKUP Yi f=Some(ps,(b0,rt0)) ->body=b0/\exists vs,extra.OPT_MMAP(eval u)args=Some vs/\ls=FUPDATE_LIST FEMPTY(Galette.HOL.src.list.src.list.ZIP(List.map fst ps,vs)).
Proof.
intros C(vs&Args&Look&_)Fn;unfold lookup_code in Look;rewrite C,Fn in Look.
destruct(_&&_)%bool in Look;[|discriminate Look];injection Look as<- <- _.
split;[reflexivity|exists vs;exact(conj Args eq_refl)].
Qed.
  Lemma YjBz {F}(en:state 64 F)p q t:code en=Yi ->p=setter \/p=deleter ->reached p en q t ->site_mark q=true ->q=p/\t=en.
Proof.
intros C Kind At Mark;destruct site_mark_checks as(Closed&_&_&_&Below1&Below2&_).
destruct(Ya5 _ _ _ _ At)as[(-> & ->)|(x&u&Edge&Tail)];[auto|exfalso].
assert(Off:excludes_site site_mark plain x=true)by(destruct Kind as[->| ->];inversion Edge;subst;assumption).
pose proof(YaU site_mark plain Closed _ _ _ _(YJ _ _ C _ _(reached_child _ _ _ _ _ _(reached_root _ _)Edge))Off Tail).
congruence.
Qed.
Section Bodies.
Variables(O:word 64->N->Prop)(ws:word 64)(item:table_instance).
Variables bs pl rows n bo arr tx log buf msg fence first:word 64.
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Local Abbreviation Pk:=(Yoj O ws item bs pl rows n bo arr tx log buf msg fence first).
Local Abbreviation Key:=(Yuz bs tx msg fence first).
Local Abbreviation keep:=(fun s t:S=>history_relocation_step log s t bs tx msg fence first).
Hypothesis Layout:YqI O ws item bs pl rows n bo arr tx log buf fence first.
Definition good(q:prog 64)(t:S):Prop:= (q=query ->Pk t/\exists key,Key t key/\Ya t(strlit "addr")key) /\ (q=setter ->Pk t/\set_operands bs tx msg t) /\(q=deleter ->Pk t/\YjBN tx t).
Definition rule(body:prog 64)(en:S):Prop:=forall v z,evaluate(body,en)=(Some(panSem.Return v),z) -> (forall q t,reached body en q t ->site_mark q=true ->good q t) /\Pk z/\keep en z.
Lemma YjC0(t:S):Pk t ->set_operands bs tx msg t ->good setter t.
Proof.
intros P Q;destruct site_mark_checks as(_&Ms&Md&Mq&_&_&N1&N2&N3&N4).
split;[intro E;apply(f_equal YjBw)in E;rewrite N1 in E;vm_compute in E;discriminate E|].
split;[intros _;exact(conj P Q)|intro E;apply(f_equal YjBW)in E;rewrite N3 in E;vm_compute in E;discriminate E].
Qed.
Lemma YjC1(t:S):Pk t ->YjBN tx t ->good deleter t.
Proof.
intros P Q;destruct site_mark_checks as(_&Ms&Md&Mq&_&_&N1&N2&N3&N4).
split;[intro E;apply(f_equal YjBw)in E;rewrite N2 in E;vm_compute in E;discriminate E|].
split;[intro E;apply(f_equal YGt)in E;rewrite N4 in E;vm_compute in E;discriminate E|intros _;exact(conj P Q)].
Qed.
Lemma YjC2(t:S)key:Pk t ->Key t key ->Ya t(strlit "addr")key ->good query t.
Proof.
intros P K A.
split;[intros _;exact(conj P(ex_intro _ key(conj K A)))|].
split;intro E;[apply(f_equal YGt)in E|apply(f_equal YjBW)in E];vm_compute in E;discriminate E.
Qed.
Lemma YjC3(s t:S):Yx t=Yx s ->memaddrs t=memaddrs s ->be t=be s ->keep s t.
Proof. exact(history_relocation_data log s t bs tx msg fence first). Qed.
Lemma YjC4(s u t:S):keep s u ->keep u t ->keep s t.
Proof. exact(history_relocation_trans log s u t bs tx msg fence first). Qed.
Theorem setter_sites(en:S):code en=Yi ->Pk en ->set_operands bs tx msg en ->forall q t,reached setter en q t ->site_mark q=true ->good q t.
Proof. intros C P Q q t At Mark;destruct(YjBz en setter q t C(or_introl eq_refl)At Mark)as(-> & ->);exact(YjC0 en P Q). Qed.
  Definition YjC5 name(f:funname)(args:list(exp 64)):=bool_decide(f=name).
Example journal_walks:walk[]site_mark plain(fun _=>true)(fun _=>false)(fun _ _=>true)(YjC5(strlit "htab_set"))jset=true/\ walk[]site_mark plain(fun _=>true)(fun _=>false)(fun _ _=>true)(YjC5(strlit "htab_del"))jdel=true.
Proof. vm_compute;split;reflexivity. Qed.
Lemma YjC6(en:S)body name target ps rt0:mapped en ->walk[]site_mark plain(fun _=>true)(fun _=>false)(fun _ _=>true)(YjC5 name)body=true ->FLOOKUP Yi name=Some(ps,(target,rt0)) ->target=setter \/target=deleter -> (exists v z,evaluate(body,en)=(Some(panSem.Return v),z)) ->forall q t,reached body en q t ->site_mark q=true ->q=target/\reached body en target t.
Proof.
intros M Walk Fn Kind(v&z&Run)q t At Mark.
refine(YjBv[]site_mark plain(fun _=>true)(fun _=>false)(fun _ _=>true)(YjC5 name)body en(fun _=>True) (fun q t=>q=target/\reached body en target t)(proj1 M)(proj1 site_mark_checks)(fun _ _ _ _ _ _ _=>Logic.I) (fun _ _ _ _ _ _ _=>Logic.I)ltac:(intros;exact Logic.I)_ _ body Walk en q t(reached_root _ _)(YjBm _ _ _ _ Run)Logic.I At Mark).
- intros p u f args b ls rt w y Name Here Visit _ Enter _ q0 t0 Inside Mark0.
apply bool_decide_spec in Name;subst f.
destruct(Y5B u name args b ls rt ps target rt0(YJ _ _(proj1 M)_ _ Visit)Enter Fn)as(-> &_).
assert(Edge:reached body en target(set_locals ls(dec_clock u))).
{ eapply reached_child;[exact Visit|].
destruct p;cbn[YN]in Here;try contradiction;destruct Here as[-> ->]; [exact(called_run _ _ _ _ _ _ _ Enter)|exact(bound_run _ _ _ _ _ _ _ _ _ Enter)]. }
destruct(YjBz _ target q0 t0(YJ _ _(proj1 M)_ _ Edge)Kind Inside Mark0)as(-> & ->).
exact(conj eq_refl Edge).
- intros;discriminate.
Qed.
Theorem YjC7(en:S)key value:mapped en ->Pk en ->Key en key -> (exists tab,Yl en tx 16=Word tab/\Ya en(strlit "t")tab) ->Ya en(strlit "key")key ->Ya en(strlit "value")value ->rule jset en.
Proof.
intros M P K(tab&Field&T)Ky V v z Run.
split;[|exact(packet_jset O ws item bs pl rows n bo arr tx log buf msg fence first Layout en z key value v M P K(ex_intro _ tab(conj Field T))Ky V Run)].
intros q t At Mark.
destruct(YjC6 en jset(strlit "htab_set")setter _ _ M(proj1 journal_walks) (ltac:(vm_compute;reflexivity):FLOOKUP Yi(strlit "htab_set")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(setter,One))) (or_introl eq_refl)(ex_intro _ v(ex_intro _ z Run))q t At Mark)as(-> &Seen).
destruct(YjBb O ws item bs pl rows n bo arr tx log buf msg fence first Layout en z t tab key value v M P T Ky V Run Seen)as(Pt&Pass&Cells&Tt&Kt&Vt).
apply(YjC0 t Pt).
refine(YjBR O ws item bs pl rows n bo arr tx log buf msg fence first t key value tab Pt(YQV bs tx log msg fence first en t key Pass K)_ Tt Kt Vt).
rewrite Cells by lia;exact Field.
Qed.
Theorem YjC8(en z:S)key tab v:mapped en ->Pk en ->Yl en tx 32=Word tab ->Ya en(strlit "t")tab ->Ya en(strlit "key")key ->evaluate(jdel,en)=(Some(panSem.Return v),z) ->forall q t,reached jdel en q t ->site_mark q=true ->good q t.
Proof.
intros M P Field T Ky Run q t At Mark.
destruct(YjC6 en jdel(strlit "htab_del")deleter _ _ M(proj2 journal_walks) (ltac:(vm_compute;reflexivity):FLOOKUP Yi(strlit "htab_del")=Some([(strlit "t",One);(strlit "key",One)],(deleter,One))) (or_intror eq_refl)(ex_intro _ v(ex_intro _ z Run))q t At Mark)as(-> &Seen).
destruct(YjBc O ws item bs pl rows n bo arr tx log buf msg fence first Layout en z t tab key v M P T Ky Run Seen)as(Pt&_&Cells&Tt).
apply(YjC1 t Pt);exists tab;split;[rewrite Cells by lia;exact Field|exact Tt].
Qed.
  Local Abbreviation addr_name:=[strlit "addr"].
Section Rule.
Variables(en:S)(key:word 64)(body:prog 64)(leaf cut:prog 64->bool)(nested:funname->list(exp 64)->bool)(fresh:funname->bool).
Definition inv(s:S):=Pk s/\keep en s/\Ya s(strlit "addr")key.
Definition YZs f args:=nested f args||arithmetic_reader 10 f||fresh f.
Theorem YjC9:mapped en ->Pk en ->Ya en(strlit "addr")key ->walk addr_name site_mark plain leaf cut YZs nested body=true ->exits addr_name leaf cut YZs body=true -> (forall p s t,leaf p=true ->reached body en p s ->inv s ->evaluate(p,s)=(None,t) ->inv t) -> (forall p u f args b ls rt v t,fresh f=true ->YN p f args ->reached body en p u ->inv u ->QJ.entry_call u f args b ls rt ->evaluate(b,set_locals ls(dec_clock u))=(Some(panSem.Return v),t) ->Pk t/\keep u t) -> (forall p u f args b ls rt,nested f args=true ->YN p f args ->reached body en p u ->inv u ->QJ.entry_call u f args b ls rt ->rule b(set_locals ls(dec_clock u))) -> (forall p s v t,cut p=true ->reached body en p s ->inv s ->evaluate(p,s)=(Some(panSem.Return v),t) ->Pk t/\keep s t) -> (forall p s,cut p=true ->reached body en p s ->~stopped(fst(evaluate(p,s))) ->inv s ->forall q t,reached p s q t ->site_mark q=true ->good q t) ->rule body en.
Proof.
intros M P A Walk Exits Leaves Fresh Nested CutExit CutSite v z Run.
assert(Same:forall s t:S,Yx t=Yx s ->memaddrs t=memaddrs s ->be t=be s -> (forall k,List.In k addr_name ->FLOOKUP(locals t)k=FLOOKUP(locals s)k) ->inv s ->inv t).
{ intros s t D Dm B Loc(Ps&Ks&As).
split;[exact(YjAh O ws item bs pl rows n bo arr tx log buf msg fence first s t D Dm B Ps)|].
split;[exact(YjC4 en s t Ks(YjC3 s t D Dm B))|unfold Ya;rewrite Loc by(left;reflexivity);exact As]. }
assert(Exit:forall s t:S,Yx t=Yx s ->memaddrs t=memaddrs s ->be t=be s ->Pk s/\keep en s ->Pk t/\keep en t).
{ intros s t D Dm B(Ps&Ks).
split;[exact(YjAh O ws item bs pl rows n bo arr tx log buf msg fence first s t D Dm B Ps)|exact(YjC4 en s t Ks(YjC3 s t D Dm B))]. }
assert(Back:forall(u t:S),inv u ->Pk t ->keep u t ->inv(set_locals(locals u)t)).
{ intros u t(Pu&Ku&Au)Pt Kt.
split;[exact(YjAh O ws item bs pl rows n bo arr tx log buf msg fence first t(set_locals(locals u)t)eq_refl eq_refl eq_refl Pt)|].
split;[exact(YjC4 en t(set_locals(locals u)t)(YjC4 en u t Ku Kt)(YjC3 t(set_locals(locals u)t)eq_refl eq_refl eq_refl))|exact Au]. }
assert(Effects:forall p u f args b ls rt w t,YZs f args=true ->YN p f args ->reached body en p u ->inv u ->QJ.entry_call u f args b ls rt ->evaluate(b,set_locals ls(dec_clock u))=(Some(panSem.Return w),t) ->inv(set_locals(locals u)t)).
{ intros p u f args b ls rt w t Eff Here At Iu Enter Ev.
unfold YZs in Eff;repeat rewrite orb_true_iff in Eff;destruct Eff as[[N|R]|F0].
- destruct(Nested p u f args b ls rt N Here At Iu Enter w t Ev)as(_&Pt&Kt).
exact(Back u t Iu Pt(YjC4 u(set_locals ls(dec_clock u))t(YjC3 u(set_locals ls(dec_clock u))eq_refl eq_refl eq_refl)Kt)).
- pose proof Enter as(vs&_&Look&_);pose proof(YJ _ _(proj1 M)_ _ At)as Cu.
pose proof(Yb3 10 f R vs b ls rt ltac:(rewrite<-Cu;exact Look)_ _ _(Cu:code(set_locals ls(dec_clock u))=Yi)Ev)as D.
destruct(evaluate_invariants _ _ _ _ Ev)as(Dm&_&B&_).
refine(Same u(set_locals(locals u)t)D Dm B(fun _ _=>eq_refl)Iu).
- destruct(Fresh p u f args b ls rt w t F0 Here At Iu Enter Ev)as(Pt&Kt);exact(Back u t Iu Pt Kt). }
assert(Init:inv en)by exact(conj P(conj(YjC3 en en eq_refl eq_refl eq_refl)A)).
split.
- intros q0 t0;refine(YjBv addr_name site_mark plain leaf cut YZs nested body en inv good(proj1 M)(proj1 site_mark_checks)Same Leaves Effects _ CutSite body Walk en q0 t0(reached_root _ _)(YjBm _ _ _ _ Run)Init).
intros p u f args b ls rt w y N Here At Iu Enter Ev.
exact(proj1(Nested p u f args b ls rt N Here At Iu Enter w y Ev)).
- refine(exits_sound addr_name leaf cut YZs body en inv(fun s=>Pk s/\keep en s)Same Exit(fun s I=>conj(proj1 I)(proj1(proj2 I)))Leaves Effects _ body Exits en z v(reached_root _ _)Init Run).
intros p s w t C At Is Ev;destruct(CutExit p s w t C At Is Ev)as(Pt&Kt).
exact(conj Pt(YjC4 en s t(proj1(proj2 Is))Kt)).
Qed.
End Rule.
End Bodies.
End Qcqj.
Module Qcqk.
Import Qau.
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
Import QT QU QQ QbM Qac QJ QN QG.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import Q5D QaM QcmF QcmD QaT QlS Qas Qau Qg7 QccK Qab Q0s Qdp.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Q8t QcqU QM8 Q9r QMK Qbs ReceiptHistoryRelocationStep ReceiptHistoryCoveredTransfer ReceiptHistoryCoveredDestroy Q1B QbnF QcqZ QU.
Local Abbreviation commit:=(Yh guestFn_modify_state_commit).
Local Abbreviation clear_storage:=(Yh guestFn_destroy_storage).
Local Abbreviation query:=(Yh guestFn_get_account_optional).
Import Qcqa Qcqb Qcqc Qcqd Qcqe Qcqg Qcqh Qcqi Qcqj QbMO Qxv.
Local Abbreviation jset:=(Yh guestFn_jset).
Local Abbreviation set_account:=(Yh guestFn_set_account).
Local Abbreviation destroy_account:=(Yh guestFn_destroy_account).
Ltac entry_values C Enter Fn:=let vs:=fresh "vs" in let Args:=fresh "Args" in let Look:=fresh "Look" in let T:=fresh "Shapes" in destruct Enter as(vs&Args&Look&_);unfold lookup_code in Look;rewrite C,Fn in Look;destruct(_&&_)%bool eqn:T in Look;[|discriminate Look];injection Look as<- <- _;apply andb_true_iff in T as(_&T);apply bool_decide_spec in T;split;[reflexivity|];cbn[extra.OPT_MMAP]in Args;repeat match type of Args with context[eval ?u ?e]=>destruct(eval u e)eqn:?;[|discriminate Args]end;cbn in Args;injection Args as<-;repeat match goal with H:Galette.HOL.src.list.src.list.LIST_REL _(_::_) (_::_) |- _=>inversion H;subst;clear H end;repeat match goal with H:?P|- _=>let Q:=eval cbn in P in lazymatch Q with One=shape_of ?v=>let N:=fresh in pose proof(eq_sym(H:One=shape_of v))as N;clear H;destruct(YeTA v N)as([?w] & ->);clear N end end.
Lemma YjCA {F}(u:state 64 F)f e b ls rt x b0 rt0:code u=Yi ->FLOOKUP Yi f=Some([(x,One)],(b0,rt0)) ->QJ.entry_call u f[e]b ls rt ->b=b0/\exists w,eval u e=Some(ValWord w) /\ls=FEMPTY|+(x,ValWord w).
Proof. intros C Fn Enter;entry_values C Enter Fn;eexists;repeat split;reflexivity. Qed.
Lemma YjCB {F}(u:state 64 F)f e1 e2 b ls rt x y b0 rt0:code u=Yi ->FLOOKUP Yi f=Some([(x,One);(y,One)],(b0,rt0)) ->QJ.entry_call u f[e1;e2]b ls rt ->b=b0/\exists w1 w2,eval u e1=Some(ValWord w1) /\eval u e2=Some(ValWord w2) /\ls=FEMPTY|+(x,ValWord w1)|+(y,ValWord w2).
Proof. intros C Fn Enter;entry_values C Enter Fn;do 2 eexists;repeat split;reflexivity. Qed.
Lemma YjCC {F}(u:state 64 F)f e1 e2 e3 b ls rt x y z b0 rt0:code u=Yi ->FLOOKUP Yi f=Some([(x,One);(y,One);(z,One)],(b0,rt0)) ->QJ.entry_call u f[e1;e2;e3]b ls rt ->b=b0/\exists w1 w2 w3,eval u e1=Some(ValWord w1) /\eval u e2=Some(ValWord w2) /\eval u e3=Some(ValWord w3) /\ ls=FEMPTY|+(x,ValWord w1)|+(y,ValWord w2)|+(z,ValWord w3).
Proof. intros C Fn Enter;entry_values C Enter Fn;do 3 eexists;repeat split;reflexivity. Qed.
Example account_decls:FLOOKUP Yi(strlit "jset")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(jset,One)) /\ FLOOKUP Yi(strlit "set_account")=Some([(strlit "addr",One);(strlit "a",One)],(set_account,One)) /\ FLOOKUP Yi(strlit "destroy_storage")=Some([(strlit "addr",One)],(clear_storage,One)) /\ FLOOKUP Yi(strlit "destroy_account")=Some([(strlit "addr",One)],(destroy_account,One)) /\ FLOOKUP Yi(strlit "modify_state_commit")=Some([(strlit "addr",One);(strlit "a",One)],(commit,One)).
Proof. vm_compute;repeat split;reflexivity. Qed.
Definition YjCD(args:list(exp 64)):=match args with Var Local k::_=>bool_decide(k=strlit "addr")|_=>false end.
Definition YDB(p:prog 64):=false.
Definition Y39(f:funname):=false.
Definition set_call(f:funname)(args:list(exp 64)):=bool_decide(f=strlit "jset") &&match args with[panLang.Load One(Op asm.Add[Var Global g;panLang.Const off]);Var Local k;Var Local v]=>bool_decide(g=strlit "ts")&&bool_decide(off=n2w 16)&&bool_decide(k=strlit "addr")&&bool_decide(v=strlit "a") |_=>false end.
Definition YjCE(f:funname)(args:list(exp 64)):=bool_decide(f=strlit "destroy_storage")&&YjCD args&&Nat.eqb(List.length args)1||bool_decide(f=strlit "set_account")&&YjCD args&&Nat.eqb(List.length args)2.
Definition YjCF(f:funname)(args:list(exp 64)):=bool_decide(f=strlit "destroy_account")&&YjCD args&&Nat.eqb(List.length args)1||bool_decide(f=strlit "set_account")&&YjCD args&&Nat.eqb(List.length args)2.
Example account_walks:let ok:=fun nested p=>walk[strlit "addr"]site_mark plain YDB YDB(YZs nested Y39)nested p&&exits[strlit "addr"]YDB YDB(YZs nested Y39)p in ok set_call set_account=true/\ok YjCE destroy_account=true/\ok YjCF commit=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma YjCG {F}(u:state 64 F)f args b ls rt b0 key(ps:list(mlstring*shape)):code u=Yi ->FLOOKUP Yi f=Some(ps,(b0,One)) -> (ps=[(strlit "addr",One)] /\List.length args=1%nat \/exists y,ps=[(strlit "addr",One);(y,One)] /\y<>strlit "addr" /\List.length args=2%nat) ->YjCD args=true ->Ya u(strlit "addr")key ->QJ.entry_call u f args b ls rt ->b=b0/\Ya(set_locals ls(dec_clock u))(strlit "addr")key/\ forall y e,ps=[(strlit "addr",One);(y,One)] ->y<>strlit "addr" ->args=[Var Local(strlit "addr");e] ->exists w,eval u e=Some(ValWord w) /\Ya(set_locals ls(dec_clock u))y w.
Proof.
intros C Fn Shape First A Enter.
destruct args as[|e args];[discriminate First|].
destruct e;try discriminate First;destruct v;try discriminate First.
cbn[YjCD]in First;apply bool_decide_spec in First;subst m.
destruct Shape as[(-> &Len)|(y& -> &Ny&Len)].
- destruct args as[|e2 args];[|discriminate Len].
destruct(YjCA u f _ b ls rt _ _ _ C Fn Enter)as(-> &w&Ev& ->).
change(FLOOKUP(locals u)(strlit "addr")=Some(ValWord w))in Ev;unfold Ya in A;rewrite A in Ev;injection Ev as<-.
split;[reflexivity|split;[|intros;discriminate]].
unfold Ya;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence.
- destruct args as[|e2[|e3 args]];try discriminate Len.
destruct(YjCB u f _ e2 b ls rt _ _ _ _ C Fn Enter)as(-> &w&w2&Ev&Ev2& ->).
change(FLOOKUP(locals u)(strlit "addr")=Some(ValWord w))in Ev;unfold Ya in A;rewrite A in Ev;injection Ev as<-.
split;[reflexivity|split].
+unfold Ya;cbn[set_locals locals];rewrite !FLOOKUP_UPDATE;repeat destruct(decide _);congruence.
+intros y0 e E _ E2;injection E as<-;injection E2 as<-;exists w2;split;[exact Ev2|].
unfold Ya;cbn[set_locals locals];rewrite !FLOOKUP_UPDATE;repeat destruct(decide _);congruence.
Qed.
Section Accounts.
Variables(O:word 64->N->Prop)(ws:word 64)(item:table_instance).
Variables bs pl rows n bo arr tx log buf msg fence first:word 64.
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Local Abbreviation Pk:=(Yoj O ws item bs pl rows n bo arr tx log buf msg fence first).
Local Abbreviation Key:=(Yuz bs tx msg fence first).
Local Abbreviation Rule:=(rule O ws item bs pl rows n bo arr tx log buf msg fence first).
Hypothesis Layout:YqI O ws item bs pl rows n bo arr tx log buf fence first.
Lemma YjCH en key(s:S):Key en key ->inv O ws item bs pl rows n bo arr tx log buf msg fence first en key s ->Key s key.
Proof. intros K(_&Pass&_);exact(YQV bs tx log msg fence first en s key Pass K). Qed.
Lemma YjCI(u:S)ls:Pk u ->Pk(set_locals ls(dec_clock u)).
Proof. exact(YjAh O ws item bs pl rows n bo arr tx log buf msg fence first u(set_locals ls(dec_clock u))eq_refl eq_refl eq_refl). Qed.
Lemma YjCJ(u:S)ls key:Key u key ->Key(set_locals ls(dec_clock u))key.
Proof. exact(YQV bs tx log msg fence first u(set_locals ls(dec_clock u))key(YjC3 bs tx log msg fence first u(set_locals ls(dec_clock u))eq_refl eq_refl eq_refl)). Qed.
Lemma YjCK(u:S)ls:mapped u ->mapped(set_locals ls(dec_clock u)).
Proof. exact(fun M=>M). Qed.
Theorem YjCL(en:S)key:mapped en ->Pk en ->Key en key ->Ya en(strlit "addr")key ->Rule set_account en.
Proof.
intros M P K A.
refine(YjC9 O ws item bs pl rows n bo arr tx log buf msg fence first en key set_account YDB YDB set_call Y39 M P A(proj1(andb_prop _ _(proj1 account_walks)))(proj2(andb_prop _ _(proj1 account_walks)))ltac:(intros;discriminate)ltac:(intros;discriminate)_ ltac:(intros;discriminate)ltac:(intros;discriminate)).
intros p u f args b ls rt Name Here At Iu Enter.
pose proof(path_mapped _ _ _ _ M At)as Mu.
unfold set_call in Name;apply andb_true_iff in Name as(F0&Args);apply bool_decide_spec in F0;subst f.
repeat match type of Args with context[match ?x with _=>_ end]=>is_var x;destruct x;try discriminate Args end.
repeat rewrite andb_true_iff in Args;destruct Args as(((G&Off) &Ka) &Va);apply bool_decide_spec in G,Off,Ka,Va;subst.
destruct(YjCC u _ _ _ _ b ls rt _ _ _ _ _(proj1 Mu)(proj1 account_decls)Enter)as(-> &t&k&a&Et&Ek&Ea& ->).
pose proof(proj1 Iu)as Pu.
destruct(YjB9 O ws item bs pl rows n bo arr tx log buf msg fence first u Pu)as(_&Ts).
destruct(YcO6 u(strlit "ts")16 _ Et)as(h&tab&Gh&_&Cell&Eq).
rewrite Ts in Gh;injection Gh as<-;injection Eq as ->.
pose proof(proj2(proj2 Iu))as Au;change(FLOOKUP(locals u)(strlit "addr")=Some(ValWord k))in Ek.
unfold Ya in Au;rewrite Au in Ek;injection Ek as<-.
refine(YjC7 O ws item bs pl rows n bo arr tx log buf msg fence first Layout _ key a(YjCK u _ Mu)(YjCI u _ Pu) (YjCJ u _ key(YjCH en key u K Iu))(ex_intro _ tab(conj Cell _))_ _).
all:unfold Ya;cbn[set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity.
Qed.
End Accounts.
End Qcqk.
Module Qcql.
Import Qau.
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
Import QcX QZ QT Qag QU QQ QbM Qac QoN QJ QnN QN QG Qae.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import Q5D Qa7 QaM QcmF QcmD QaT QlS Qay Qas Qau Qa0 Qg7 QnN QccK Qaj Qab Q0s Quz Qaq.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Q8t QcqU QM8 Q9r QMK Qbs ReceiptHistoryRelocationStep ReceiptHistoryCoveredTransfer ReceiptHistoryCoveredDestroy Q1B QbnF Qcv QaS QcqZ QU.
Local Abbreviation commit:=(Yh guestFn_modify_state_commit).
Local Abbreviation clear_storage:=(Yh guestFn_destroy_storage).
Local Abbreviation query:=(Yh guestFn_get_account_optional).
Import Qcqa Qcqb Qcqc Qcqd Qcqe Qcqg Qcqh Qcqi Qcqj Qcqk QjA Qbc QeF QbMO Q4m Qb0a QUl QcZR QbML.
Local Abbreviation jset:=(Yh guestFn_jset).
Local Abbreviation jdel:=(Yh guestFn_jdel).
Local Abbreviation setter:=(Yh guestFn_htab_set).
Local Abbreviation sk_make:=(Yh guestFn_sk_make).
Local Abbreviation set_account:=(Yh guestFn_set_account).
Local Abbreviation destroy_account:=(Yh guestFn_destroy_account).
Definition storage_call(f:funname)(args:list(exp 64)):=bool_decide(f=strlit "htab_set")||bool_decide(f=strlit "jdel").
Definition YjCM(f:funname)(args:list(exp 64)):=if bool_decide(f=strlit "htab_set")then true else if bool_decide(f=strlit "sk_make")then true else arithmetic_reader 10 f.
Example storage_walk:walk[]site_mark plain YDB YDB YjCM storage_call clear_storage=true/\ forallb(fun k=>keeps_key k Ydx setter&&keeps_key k Ydx sk_make)YVL=true.
Proof. vm_compute;split;reflexivity. Qed.
Example storage_decls:FLOOKUP Yi(strlit "htab_set")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(setter,One)) /\ FLOOKUP Yi(strlit "sk_make")=Some([(strlit "addr",One);(strlit "key",One)],(sk_make,One)) /\ FLOOKUP Yi(strlit "jdel")=Some([(strlit "t",One);(strlit "key",One)],(jdel,One)).
Proof. vm_compute;repeat split;reflexivity. Qed.
Section Destroy.
Variables(O:word 64->N->Prop)(ws:word 64)(item:table_instance).
Variables bs pl rows n bo arr tx log buf msg fence first:word 64.
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Local Abbreviation Pk:=(Yoj O ws item bs pl rows n bo arr tx log buf msg fence first).
Local Abbreviation Key:=(Yuz bs tx msg fence first).
Local Abbreviation Rule:=(rule O ws item bs pl rows n bo arr tx log buf msg fence first).
Hypothesis Layout:YqI O ws item bs pl rows n bo arr tx log buf fence first.
Local Definition YjCN(en:S)low(s:S):= (forall k,List.In k YVL ->FLOOKUP(globals s)k=FLOOKUP(globals en)k) /\YaK low(globals s).
Lemma YjCO(en u:S)site f args hp:mapped en ->Pk en ->Yn en hp ->YjCN en(w2n hp)u ->reached clear_storage en site u ->YN site f args ->storage_clear_summarized_call f=true ->Pk u/\(forall off,off+8<=72 ->Yl u tx off=Yl en tx off).
Proof.
intros M P Hp(Names& (top&Top&Grow&_))At Here Kind.
pose proof P as((RM&Ix&Fl&Lk) &Own& (J&Cap&Sk) &_).
pose proof Layout as(Order&_&Before&After&_).
destruct(Ygxm en u site f args bs pl rows n bo arr tx log builder msg fence first M RM Ix Fl Order Sk Lk At Here Kind)as(RM' &Ix' &Fl' &Lk' &Cells&_&Early).
destruct(history_clear_prefix_effects en u site f args bs pl rows n bo arr tx log builder msg fence first M RM Ix Fl Order Sk Lk At Here Kind)as(_&Step).
split;[|exact Cells].
refine(YjBG O ws item bs pl rows n bo arr tx log buf msg fence first Layout en u P(conj RM'(conj Ix'(conj Fl' Lk'))) (proj1(Step O Own))Names _(reached_byte_order _ _ _ _ At)_ _(YjBJ O ws item bs pl rows n bo arr tx log buf msg fence first Layout en u P Step)).
- rewrite(proj2(path_mapped _ _ _ _ M At)),(proj2 M);reflexivity.
- intros q Hq;unfold Yn in Hq,Hp;rewrite Hp in Hq;injection Hq as<-;exists top;exact(conj Top Grow).
- intros a L U;exact(Early a(conj L U)).
Qed.
Theorem YjCP(en:S):mapped en ->Pk en ->Rule clear_storage en.
Proof.
intros M P v z Run.
split;[|exact(YjBL O ws item bs pl rows n bo arr tx log buf msg fence first Layout en z v M P Run)].
pose proof P as(_&_& (_&_&Sk) & (hp&Hp&_&Lim&_) &_).
pose proof Layout as((Lo&Hi) &_).
destruct(YjB9 O ws item bs pl rows n bo arr tx log buf msg fence first en P)as(_&Ts).
intros q t;refine(YjBv[]site_mark plain YDB YDB YjCM storage_call clear_storage en(YjCN en(w2n hp)) (good O ws item bs pl rows n bo arr tx log buf msg fence first)(proj1 M)(proj1 site_mark_checks)_ _ _ _ _ clear_storage(proj1 storage_walk)en q t(reached_root _ _)(YjBm _ _ _ _ Run)_).
- intros s u D _ _ _(Names&Heap);pose proof(f_equal snd D:globals u=globals s)as G.
split;rewrite G;[exact Names|exact Heap].
- intros;discriminate.
- intros p u f args b ls rt w y Eff Here At(Names&Heap)Enter Ev.
pose proof(path_mapped _ _ _ _ M At)as Mu.
assert(Body:Yx y=Yx u \/((b=setter \/b=sk_make) /\evaluate(b,set_locals ls(dec_clock u))=(Some(panSem.Return w),y))).
{ unfold YjCM in Eff.
assert(Cases:arithmetic_reader 10 f=true \/f=strlit "htab_set" \/f=strlit "sk_make").
{ destruct(bool_decide(f=strlit "htab_set"))eqn:F1;[apply bool_decide_spec in F1;auto|];destruct(bool_decide(f=strlit "sk_make"))eqn:F2;[apply bool_decide_spec in F2;auto|left;exact Eff]. }
destruct Cases as[R|[->| ->]].
- left;pose proof Enter as(vs&_&Look&_).
exact(Yb3 10 f R vs b ls rt ltac:(rewrite<-(proj1 Mu);exact Look)_ _ _(proj1 Mu:code(set_locals ls(dec_clock u))=Yi)Ev).
- right;split;[left;exact(proj1(Y5B u _ args b ls rt _ _ _(proj1 Mu)Enter(proj1 storage_decls)))|exact Ev].
- right;split;[right;exact(proj1(Y5B u _ args b ls rt _ _ _(proj1 Mu)Enter(proj1(proj2 storage_decls))))|exact Ev]. }
change(YjCN en(w2n hp)y).
destruct Body as[D|(Kind&Ev')].
+pose proof(f_equal snd D:globals y=globals u)as G;split;rewrite G;[exact Names|exact Heap].
+pose proof(proj2 storage_walk)as All;rewrite List.forallb_forall in All.
split.
*intros k I;rewrite<-(Names k I);pose proof(All k I)as A;apply andb_true_iff in A as(A1&A2).
refine(YjB7 b(set_locals ls(dec_clock u))y _ k I _(proj1 Mu)Ev').
destruct Kind as[->| ->];assumption.
*destruct Kind as[->| ->];[exact(Yh2 setter(set_locals ls(dec_clock u))y(w2n hp)w(proj1 Mu)eq_refl eq_refl eq_refl Heap Ev')|exact(Yh2 sk_make(set_locals ls(dec_clock u))y(w2n hp)w(proj1 Mu)eq_refl eq_refl eq_refl Heap Ev')].
- intros p u f args b ls rt w y Name Here At Iu Enter Ev.
pose proof(path_mapped _ _ _ _ M At)as Mu.
assert(Edge:reached clear_storage en b(set_locals ls(dec_clock u))).
{ eapply reached_child;[exact At|].
destruct p;cbn[YN]in Here;try contradiction;destruct Here as[-> ->]; [exact(called_run _ _ _ _ _ _ _ Enter)|exact(bound_run _ _ _ _ _ _ _ _ _ Enter)]. }
assert(Kind:storage_clear_summarized_call f=true).
{ unfold storage_call in Name;apply orb_true_iff in Name as[N|N];apply bool_decide_spec in N;subst f;vm_compute;reflexivity. }
destruct(YjCO en u p f args hp M P Hp Iu At Here Kind)as(Pu&Cells).
pose proof(YjCI O ws item bs pl rows n bo arr tx log buf msg fence first u ls Pu)as Pe.
destruct(YjB9 O ws item bs pl rows n bo arr tx log buf msg fence first _ Pe)as(_&Te).
unfold storage_call in Name;apply orb_true_iff in Name as[N|N];apply bool_decide_spec in N;subst f.
+pose proof(proj1(Y5B u _ args b ls rt _ _ _(proj1 Mu)Enter(proj1 storage_decls)))as ->.
destruct(Y3k en _ tx(proj1 M)Edge Te)as(tab&key&_&Field&T&Ky&V).
pose proof(reached_mark_key en _(YD bs)(proj1 M)Sk ltac:(pose proof(w2n_lt tx);lia)Edge)as Ky2.
exact(setter_sites O ws item bs pl rows n bo arr tx log buf msg fence first(set_locals ls(dec_clock u))(proj1 Mu)Pe(YjBS O ws item bs pl rows n bo arr tx log buf msg fence first Layout _ _ tab Pe Field T Ky2 V)).
+pose proof(proj1(Y5B u _ args b ls rt _ _ _(proj1 Mu)Enter(proj2(proj2 storage_decls))))as ->.
destruct(YZv en _ tx(proj1 M)Edge Ts)as(tab&key&_&Field&T&Ky).
refine(YjC8 O ws item bs pl rows n bo arr tx log buf msg fence first Layout(set_locals ls(dec_clock u))y key tab w(YjCK u ls Mu)Pe _ T Ky Ev).
rewrite<-Field;exact(Cells 32 ltac:(lia)).
- intros;discriminate.
- split;[intros;reflexivity|exists hp;exact(conj Hp(conj(N.le_refl _)Lim))].
Qed.
Lemma account_operand(en u:S)key f args b ls rt b0(N:nat):YjCD args=true ->Nat.eqb(List.length args)N=true ->FLOOKUP Yi f=Some(match N with 1%nat=>[(strlit "addr",One)]|_=>[(strlit "addr",One);(strlit "a",One)]end,(b0,One)) ->N=1%nat \/N=2%nat ->mapped u ->Key en key ->inv O ws item bs pl rows n bo arr tx log buf msg fence first en key u ->QJ.entry_call u f args b ls rt ->b=b0/\mapped(set_locals ls(dec_clock u)) /\Pk(set_locals ls(dec_clock u)) /\Key(set_locals ls(dec_clock u))key/\ Ya(set_locals ls(dec_clock u))(strlit "addr")key.
Proof.
intros First Len Fn Two Mu K Iu Enter;apply Nat.eqb_eq in Len.
destruct(YjCG u f args b ls rt b0 key _(proj1 Mu)Fn ltac:(destruct Two as[->| ->];[left;split;[reflexivity|exact Len]|right;exists(strlit "a");split;[reflexivity|split;[intro E;discriminate E|exact Len]]])First(proj2(proj2 Iu))Enter)as(-> &A&_).
split;[reflexivity|split;[exact(YjCK u ls Mu)|split;[exact(YjCI O ws item bs pl rows n bo arr tx log buf msg fence first u ls(proj1 Iu))|split;[|exact A]]]].
exact(YjCJ bs tx log msg fence first u ls key(YjCH O ws item bs pl rows n bo arr tx log buf msg fence first en key u K Iu)).
Qed.
Theorem YjCQ(en:S)key:mapped en ->Pk en ->Key en key ->Ya en(strlit "addr")key ->Rule destroy_account en.
Proof.
intros M P K A.
refine(YjC9 O ws item bs pl rows n bo arr tx log buf msg fence first en key destroy_account YDB YDB YjCE Y39 M P A(proj1(andb_prop _ _(proj1(proj2 account_walks))))(proj2(andb_prop _ _(proj1(proj2 account_walks))))ltac:(intros;discriminate)ltac:(intros;discriminate)_ ltac:(intros;discriminate)ltac:(intros;discriminate)).
intros p u f args b ls rt Name Here At Iu Enter.
pose proof(path_mapped _ _ _ _ M At)as Mu.
unfold YjCE in Name;rewrite orb_true_iff,!andb_true_iff in Name;destruct Name as[((F0&First) &Len)|((F0&First) &Len)];apply bool_decide_spec in F0;subst f.
- destruct(account_operand en u key _ args b ls rt clear_storage 1 First Len(proj1(proj2(proj2 account_decls)))(or_introl eq_refl)Mu K Iu Enter)as(-> &Me&Pe&_).
exact(YjCP _ Me Pe).
- destruct(account_operand en u key _ args b ls rt set_account 2 First Len(proj1(proj2 account_decls))(or_intror eq_refl)Mu K Iu Enter)as(-> &Me&Pe&Ke&Ae).
exact(YjCL O ws item bs pl rows n bo arr tx log buf msg fence first Layout _ key Me Pe Ke Ae).
Qed.
Theorem commit_rule(en:S)key:mapped en ->Pk en ->Key en key ->Ya en(strlit "addr")key ->Rule commit en.
Proof.
intros M P K A.
refine(YjC9 O ws item bs pl rows n bo arr tx log buf msg fence first en key commit YDB YDB YjCF Y39 M P A(proj1(andb_prop _ _(proj2(proj2 account_walks))))(proj2(andb_prop _ _(proj2(proj2 account_walks))))ltac:(intros;discriminate)ltac:(intros;discriminate)_ ltac:(intros;discriminate)ltac:(intros;discriminate)).
intros p u f args b ls rt Name Here At Iu Enter.
pose proof(path_mapped _ _ _ _ M At)as Mu.
unfold YjCF in Name;rewrite orb_true_iff,!andb_true_iff in Name;destruct Name as[((F0&First) &Len)|((F0&First) &Len)];apply bool_decide_spec in F0;subst f.
- destruct(account_operand en u key _ args b ls rt destroy_account 1 First Len(proj1(proj2(proj2(proj2 account_decls))))(or_introl eq_refl)Mu K Iu Enter)as(-> &Me&Pe&Ke&Ae).
exact(YjCQ _ key Me Pe Ke Ae).
- destruct(account_operand en u key _ args b ls rt set_account 2 First Len(proj1(proj2 account_decls))(or_intror eq_refl)Mu K Iu Enter)as(-> &Me&Pe&Ke&Ae).
exact(YjCL O ws item bs pl rows n bo arr tx log buf msg fence first Layout _ key Me Pe Ke Ae).
Qed.
End Destroy.
End Qcql.
Module Qcqm.
Import Qau.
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
Import QT QbM QJ QN Qat.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import Q5D QaM QcmF QcmD QaT Qas Qau Qg7 QccK Qab Q0s.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Q8t QcqU QM8 Q9r QMK Qbs QFl ReceiptHistoryRelocationStep ReceiptHistoryCoveredTransfer ReceiptHistoryCoveredDestroy Q1B QbnF QcqZ.
Local Abbreviation commit:=(Yh guestFn_modify_state_commit).
Local Abbreviation clear_storage:=(Yh guestFn_destroy_storage).
Local Abbreviation query:=(Yh guestFn_get_account_optional).
Import Qcqa Qcqb Qcqc Qcqd Qcqe Qcqg Qcqh Qcqi Qcqj Qcqk Qcql.
Section Phase.
Variables(O:word 64->N->Prop)(ws:word 64)(item:table_instance).
Variables bs pl rows n bo arr tx log buf msg fence first:word 64.
Local Abbreviation Pk:=(Yoj O ws item bs pl rows n bo arr tx log buf msg fence first).
Local Abbreviation good:=(good O ws item bs pl rows n bo arr tx log buf msg fence first).
Local Abbreviation Rule:=(rule O ws item bs pl rows n bo arr tx log buf msg fence first).
Local Abbreviation keep:=(fun s t:S=>history_relocation_step log s t bs tx msg fence first).
Hypothesis Layout:YqI O ws item bs pl rows n bo arr tx log buf fence first.
Lemma YjCR(w:S)l:Pk w ->Pk(set_locals l w).
Proof. exact(YjAh O ws item bs pl rows n bo arr tx log buf msg fence first w(set_locals l w)eq_refl eq_refl eq_refl). Qed.
Lemma YjCS(s w:S)l:keep s w ->keep s(set_locals l w).
Proof. intro K;exact(YjC4 bs tx log msg fence first s w(set_locals l w)K(YjC3 bs tx log msg fence first w(set_locals l w)eq_refl eq_refl eq_refl)). Qed.
  Definition phase(p:prog 64)(s:S):Prop:= (~stopped(fst(evaluate(p,s))) ->forall q t,reached p s q t ->site_mark q=true ->good q t) /\ (forall v z,evaluate(p,s)=(Some(panSem.Return v),z) ->Pk z/\keep s z).
Section Tail.
Variables(K:list mlstring)(leaf cut:prog 64->bool)(effectb nested:funname->list(exp 64)->bool)(p:prog 64)(s:S)(L:S->Prop).
End Tail.
  Lemma YjCT(s t:S)hp top:Pk s ->table_heap_frame s t hp top -> (forall k,List.In k YVL ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->Pk t/\keep s t.
Proof.
intros P H Names;split;[exact(YjBH O ws item bs pl rows n bo arr tx log buf msg fence first Layout s t hp top P H Names)|].
intros X RX;split;[exact(proj1(Yxh s t bs tx msg fence first hp top H X RX))|].
intros b len I _ p W;apply(table_older_words _ _ _ _ H).
destruct RX as(hq&_&_&_&Hq&_&_&_&_&_&_&_&_&_&_&_&_&_&_&Fit).
pose proof(eq_trans(eq_sym(table_heap_before _ _ _ _ H))Hq)as E;injection E as<-.
destruct(Fit b len I)as(_&_&End);unfold YC in W;lia.
Qed.
End Phase.
End Qcqm.
Module Qcqn.
Import Qau.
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
Import QcX QT QU QQ QbM Qac QoN QJ QN QG.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import Q5D QaA QaM QcmF QcmD QaT QlS Qay Qas Qau Qa0 Qg7 Qkf QccK Qaj Qab Q0s.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Q8t QcqU QM8 Q9r QMK Qbs ReceiptHistoryRelocationStep ReceiptHistoryCoveredTransfer ReceiptHistoryCoveredDestroy Q1B QbnF QcqZ QU.
Local Abbreviation commit:=(Yh guestFn_modify_state_commit).
Local Abbreviation clear_storage:=(Yh guestFn_destroy_storage).
Local Abbreviation query:=(Yh guestFn_get_account_optional).
Import Qcqa Qcqb Qcqc Qcqd Qcqe Qcqg Qcqh Qcqi Qcqj Qcqk Qcql Qcqm QjA Qbp Qbc QeF Qhx Qdp Qbl Qgv.
Local Abbreviation setter:=(Yh guestFn_htab_set).
Local Abbreviation record_read:=(Yh guestFn_record_pre_state_read).
Local Abbreviation prestate:=(Yh guestFn_get_pre_state_account_optional).
Local Abbreviation get_account:=(Yh guestFn_get_account).
Definition YjCU(p:prog 64):bool:=match p with panLang.Call(Some(None,None))f args=>bool_decide(f=strlit "htab_set")&&YcO0 Ytp args|_=>false end.
Definition YjCV(f:funname)(args:list(exp 64)):=YjCD args&&Nat.eqb(List.length args)1.
Definition YjCW(names:list funname)(f:funname)(args:list(exp 64)):bool:=if bool_decide(f=strlit "htab_set")then YcO0 Ytp args||YcO0 block_reads args else existsb(fun g=>bool_decide(f=g))names&&YjCV f args.
Definition YjCX(f:funname)(args:list(exp 64)):bool:=if bool_decide(f=strlit "record_pre_state_read")then YjCV f args else if bool_decide(f=strlit "htab_get")then true else false.
Example lookup_walks: (let ok:=fun names=>walk[strlit "addr"]site_mark plain YjCU YDB YjCX(YjCW names)in ok[]record_read=true/\ok[strlit "record_pre_state_read"]prestate=true/\ok[strlit "get_pre_state_account_optional"](YnI query)=true) /\ arithmetic_reader 10(strlit "htab_get")=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Example lookup_decls:FLOOKUP Yi(strlit "record_pre_state_read")=Some([(strlit "addr",One)],(record_read,One)) /\ FLOOKUP Yi(strlit "get_pre_state_account_optional")=Some([(strlit "addr",One)],(prestate,One)) /\ FLOOKUP Yi(strlit "get_account_optional")=Some([(strlit "addr",One)],(query,One)) /\ FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(get_account,One)).
Proof. vm_compute;repeat split;reflexivity. Qed.
Section Lookup.
Variables(O:word 64->N->Prop)(ws:word 64)(item:table_instance).
Variables bs pl rows n bo arr tx log buf msg fence first:word 64.
Local Abbreviation Pk:=(Yoj O ws item bs pl rows n bo arr tx log buf msg fence first).
Local Abbreviation Key:=(Yuz bs tx msg fence first).
Local Abbreviation good:=(good O ws item bs pl rows n bo arr tx log buf msg fence first).
Local Abbreviation Inv:=(inv O ws item bs pl rows n bo arr tx log buf msg fence first).
Hypothesis Layout:YqI O ws item bs pl rows n bo arr tx log buf fence first.
Lemma YjCY(u z:S)ls:history_relocation_step log(set_locals ls(dec_clock u))z bs tx msg fence first ->history_relocation_step log u z bs tx msg fence first.
Proof. exact(YjC4 bs tx log msg fence first u(set_locals ls(dec_clock u))z(YjC3 bs tx log msg fence first u(set_locals ls(dec_clock u))eq_refl eq_refl eq_refl)). Qed.
Lemma YjCZ(u:S)key args b ls rt:mapped u ->Pk u ->Key u key ->Ya u(strlit "addr")key ->YcO0 Ytp args||YcO0 block_reads args=true ->QJ.entry_call u(strlit "htab_set")args b ls rt ->forall q t,reached b(set_locals ls(dec_clock u))q t ->site_mark q=true ->good q t.
Proof.
intros M P K A Match Enter.
assert(Fields:exists field,(field=Ytp \/field=block_reads) /\args=table_arguments field).
{ apply orb_true_iff in Match as[H|H];apply YcO2 in H;eauto. }
destruct Fields as(field&Kind& ->).
destruct(YBs u field b ls rt(proj1 M)Enter)as(-> &holder&tab&k&Entry&Arg).
set(e:=set_locals ls(dec_clock u))in*.
pose proof(YjCI O ws item bs pl rows n bo arr tx log buf msg fence first u ls P)as Pe.
pose proof(YjCJ bs tx log msg fence first u ls key K)as Ke.
destruct(YjB9 O ws item bs pl rows n bo arr tx log buf msg fence first e Pe)as(Bs&Ts).
refine(setter_sites O ws item bs pl rows n bo arr tx log buf msg fence first e(proj1 M)Pe _).
destruct Kind as[->| ->];cbn[YEX YWn]in Entry,Arg;destruct Entry as(G&_&Cell&T&Ky&V);unfold Ya in A,Arg;rewrite A in Arg;injection Arg as<-.
- rewrite Ts in G;injection G as<-.
exact(YjBP O ws item bs pl rows n bo arr tx log buf msg fence first e key _ tab Pe Ke(or_introl Cell)T Ky V).
- rewrite Bs in G;injection G as<-.
exact(YjBP O ws item bs pl rows n bo arr tx log buf msg fence first e key _ tab Pe Ke(or_intror Cell)T Ky V).
Qed.
Lemma YjCa names(en:S)key body:mapped en ->Pk en ->Key en key ->Ya en(strlit "addr")key ->walk[strlit "addr"]site_mark plain YjCU YDB YjCX(YjCW names)body=true -> (forall f args,List.In f names ->YjCV f args=true ->forall u b ls rt,mapped u ->Inv en key u ->QJ.entry_call u f args b ls rt ->forall v z,evaluate(b,set_locals ls(dec_clock u))=(Some(panSem.Return v),z) ->forall q t,reached b(set_locals ls(dec_clock u))q t ->site_mark q=true ->good q t) -> ~stopped(fst(evaluate(body,en))) ->forall q t,reached body en q t ->site_mark q=true ->good q t.
Proof.
intros M P K A Walk Helper Calm q t.
assert(Same:forall s t:S,Yx t=Yx s ->memaddrs t=memaddrs s ->be t=be s -> (forall k,List.In k[strlit "addr"] ->FLOOKUP(locals t)k=FLOOKUP(locals s)k) ->Inv en key s ->Inv en key t).
{ intros s u D Dm B Loc(Ps&Ks&As).
split;[exact(YjAh O ws item bs pl rows n bo arr tx log buf msg fence first s u D Dm B Ps)|].
split;[exact(YjC4 bs tx log msg fence first en s u Ks(YjC3 bs tx log msg fence first s u D Dm B))|unfold Ya;rewrite Loc by(left;reflexivity);exact As]. }
refine(YjBv[strlit "addr"]site_mark plain YjCU YDB YjCX(YjCW names)body en(Inv en key)good(proj1 M)(proj1 site_mark_checks)Same _ _ _ _ body Walk en q t(reached_root _ _)Calm _).
- intros p s u Leaf At Is Run.
destruct p;try discriminate Leaf;destruct o as[[[dst|][h|]]|];try discriminate Leaf.
cbn[YjCU]in Leaf;apply andb_true_iff in Leaf as(F0&Args);apply bool_decide_spec in F0;subst m.
apply YcO2 in Args;subst l.
destruct Is as(Ps&Ks&As).
pose proof(path_mapped _ _ _ _ M At)as Ms.
destruct(YjBh O ws item bs pl rows n bo arr tx log buf msg fence first Layout s u key Ms Ps(YQV bs tx log msg fence first en s key Ks K)As Run)as(Pu&Ku).
split;[exact Pu|split;[exact(YjC4 bs tx log msg fence first en s u Ks Ku)|]].
destruct(YbM _ _ _ _ _ Run Logic.I)as(_&_&_&_&_&w&_&_&_&_& ->);exact As.
- intros p u f args b ls rt v z Eff Here At Iu Enter Ev.
pose proof(path_mapped _ _ _ _ M At)as Mu.
unfold YjCX in Eff.
destruct(bool_decide(f=strlit "record_pre_state_read"))eqn:F1.
+apply bool_decide_spec in F1;subst f;unfold YjCV in Eff;apply andb_true_iff in Eff as(First&Len).
destruct(account_operand O ws item bs pl rows n bo arr tx log buf msg fence first en u key _ args b ls rt record_read 1 First Len(proj1 lookup_decls)(or_introl eq_refl)Mu K Iu Enter)as(-> &Me&Pe&Ke&Ae).
destruct(YjBi O ws item bs pl rows n bo arr tx log buf msg fence first Layout _ z key v Me Pe Ke Ae Ev)as(Pz&Kz).
split;[exact(YjCR O ws item bs pl rows n bo arr tx log buf msg fence first z(locals u)Pz)|].
split;[|exact(proj2(proj2 Iu))].
refine(YjCS bs tx log msg fence first en z(locals u)(YjC4 bs tx log msg fence first en u z(proj1(proj2 Iu))(YjCY u z ls Kz))).
+destruct(bool_decide(f=strlit "htab_get"))eqn:F2;[|discriminate Eff].
apply bool_decide_spec in F2;subst f.
pose proof Enter as(vs&_&Look&_).
pose proof(Yb3 10 _(proj2 lookup_walks)vs b ls rt ltac:(rewrite<-(proj1 Mu);exact Look)_ _ _(proj1 Mu:code(set_locals ls(dec_clock u))=Yi)Ev)as D.
destruct(evaluate_invariants _ _ _ _ Ev)as(Dm&_&B&_).
exact(Same u(set_locals(locals u)z)D Dm B(fun _ _=>eq_refl)Iu).
- intros p u f args b ls rt v z N Here At Iu Enter Ev.
pose proof(path_mapped _ _ _ _ M At)as Mu.
unfold YjCW in N;destruct(bool_decide(f=strlit "htab_set"))eqn:F0.
+apply bool_decide_spec in F0;subst f.
exact(YjCZ u key args b ls rt Mu(proj1 Iu)(YjCH O ws item bs pl rows n bo arr tx log buf msg fence first en key u K Iu)(proj2(proj2 Iu))N Enter).
+apply andb_true_iff in N as(I&Good);apply existsb_exists in I as(g&I&E);apply bool_decide_spec in E;subst g.
exact(Helper f args I Good u b ls rt Mu Iu Enter v z Ev).
- intros;discriminate.
- exact(conj P(conj(YjC3 bs tx log msg fence first en en eq_refl eq_refl eq_refl)A)).
Qed.
Lemma YjCb(en:S)key:mapped en ->Pk en ->Key en key ->Ya en(strlit "addr")key -> ~stopped(fst(evaluate(record_read,en))) ->forall q t,reached record_read en q t ->site_mark q=true ->good q t.
Proof.
intros M P K A;refine(YjCa[]en key record_read M P K A(proj1(proj1 lookup_walks))_).
intros f args[].
Qed.
Lemma YjCc(en:S)key:mapped en ->Pk en ->Key en key ->Ya en(strlit "addr")key -> ~stopped(fst(evaluate(prestate,en))) ->forall q t,reached prestate en q t ->site_mark q=true ->good q t.
Proof.
intros M P K A;refine(YjCa[strlit "record_pre_state_read"]en key prestate M P K A(proj1(proj2(proj1 lookup_walks)))_).
intros f args[<-|[]]Good u b ls rt Mu Iu Enter v z Ev;apply andb_true_iff in Good as(First&Len).
destruct(account_operand O ws item bs pl rows n bo arr tx log buf msg fence first en u key _ args b ls rt record_read 1 First Len(proj1 lookup_decls)(or_introl eq_refl)Mu K Iu Enter)as(-> &Me&Pe&Ke&Ae).
exact(YjCb _ key Me Pe Ke Ae(YjBm _ _ _ _ Ev)).
Qed.
Lemma YjCd(en:S)key:mapped en ->Pk en ->Key en key ->Ya en(strlit "addr")key -> ~stopped(fst(evaluate(YnI query,en))) ->forall q t,reached(YnI query)en q t ->site_mark q=true ->good q t.
Proof.
intros M P K A;refine(YjCa[strlit "get_pre_state_account_optional"]en key(YnI query)M P K A(proj2(proj2(proj1 lookup_walks)))_).
intros f args[<-|[]]Good u b ls rt Mu Iu Enter v z Ev;apply andb_true_iff in Good as(First&Len).
destruct(account_operand O ws item bs pl rows n bo arr tx log buf msg fence first en u key _ args b ls rt prestate 1 First Len(proj1(proj2 lookup_decls))(or_introl eq_refl)Mu K Iu Enter)as(-> &Me&Pe&Ke&Ae).
exact(YjCc _ key Me Pe Ke Ae(YjBm _ _ _ _ Ev)).
Qed.
  Theorem YjCe(en:S)key:mapped en ->Pk en ->Key en key ->Ya en(strlit "addr")key -> ~stopped(fst(evaluate(query,en))) ->forall q t,reached query en q t ->site_mark q=true ->good q t.
Proof.
intros M P K A Calm q t At Mark.
rewrite(proj1 installed_account_marks)in At,Calm.
destruct(Ya5 _ _ _ _ At)as[(<- & <-)|(x&u&Edge&Tail)].
- rewrite<-(proj1 installed_account_marks);exact(YjC2 O ws item bs pl rows n bo arr tx log buf msg fence first en key P K A).
- inversion Edge;subst.
+destruct(Ya5 _ _ _ _ Tail)as[(<- &_)|(y&w&Inner&Rest)];[vm_compute in Mark;discriminate Mark|].
unfold Yec in Inner;inversion Inner;subst.
match goal with E:QJ.entry_call ?w0 _ ?args ?b ?ls ?rt|- _=>refine(YjCZ w0 key args b ls rt M P K A _ E q t Rest Mark);vm_compute;reflexivity end.
+match goal with E:evaluate(_,en)=(None,u) |- _=>rename E into Run end.
destruct(YjBh O ws item bs pl rows n bo arr tx log buf msg fence first Layout en u key M P K A Run)as(Pu&Ku).
assert(Au:Ya u(strlit "addr")key)by(destruct(YbM _ _ _ _ _ Run Logic.I)as(_&_&_&_&_&w&_&_&_&_& ->);exact A).
refine(YjCd u key(path_mapped _ _ _ _ M(reached_child _ _ _ _ _ _(reached_root _ _)Edge))Pu(YQV bs tx log msg fence first en u key Ku K)Au _ q t Tail Mark).
intro B;apply Calm;refine(YjBl _ _ _ _ _ Edge B);reflexivity.
Qed.
End Lookup.
End Qcqn.
Module Qcqo.
Import Qau.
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
Import QT QU QQ QbM Qac QJ QnN QY QN QG Qae.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import Q5D QkD QaM QcmF QcmD QaT QlS Qas Qau Qg7 Qad QnN QccK Qaj Qab Q0s Qi7 Qaq.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Q8t QcqU QM8 Q9r QMK Qbs ReceiptHistoryRelocationStep ReceiptHistoryCoveredTransfer ReceiptHistoryCoveredDestroy Q1B QbnF QcqZ QU.
Local Abbreviation commit:=(Yh guestFn_modify_state_commit).
Local Abbreviation clear_storage:=(Yh guestFn_destroy_storage).
Local Abbreviation query:=(Yh guestFn_get_account_optional).
Import Qcqa Qcqb Qcqc Qcqd Qcqe Qcqg Qcqh Qcqi Qcqj Qcqk Qcql Qcqm Qcqn Qav Qbp Qbc QwH Q2h Qagb Qbs Qad QCO QbIW QlD QbM QkD.
Local Abbreviation get_account:=(Yh guestFn_get_account).
Local Abbreviation create:=(Yh guestFn_create_ether).
Local Abbreviation clear_account:=(Yh guestFn_clear_account_preserving_balance).
Local Abbreviation copy_body:=(Yh guestFn_acct_copy).
Lemma YjCf f dst args(s:S)r t:evaluate(panLang.Call(Some(Some(Local,dst),None))f args,s)=(r,t) -> (forall v,r<>Some(panSem.Return v)) /\ (r=None ->exists b ls rt v u,QJ.entry_call s f args b ls rt/\ evaluate(b,set_locals ls(dec_clock s))=(Some(panSem.Return v),u) /\t=set_var dst v(set_locals(locals s)u)).
Proof.
intro Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:Args;[|injection Run as<- <-;split;intros;discriminate].
destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:Look;[|injection Run as<- <-;split;intros;discriminate].
destruct(clock s=?0)eqn:Tick;[injection Run as<- <-;split;intros;discriminate|apply N.eqb_neq in Tick];rewrite fix_clock_evaluate in Run.
destruct(evaluate(b,_))as[[res|]u]eqn:B;[destruct res|];repeat match type of Run with context[if ?c then _ else _]=>destruct c end;injection Run as<- <-;split;intros;try discriminate.
exists b,ls,rt,v,u;split;[exact(ex_intro _ vs(conj Args(conj Look Tick)))|split;[exact B|reflexivity]].
Qed.
Lemma YjCg f args(s:S)r t:evaluate(panLang.Call(Some(None,None))f args,s)=(r,t) ->~stopped r ->r=None/\exists b ls rt v u,QJ.entry_call s f args b ls rt/\ evaluate(b,set_locals ls(dec_clock s))=(Some(panSem.Return v),u) /\t=set_locals(locals s)u.
Proof.
intros Run Calm;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:Args;[|injection Run as<- <-;contradiction(Calm Logic.I)].
destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:Look;[|injection Run as<- <-;contradiction(Calm Logic.I)].
destruct(clock s=?0)eqn:Tick;[injection Run as<- <-;contradiction(Calm Logic.I)|apply N.eqb_neq in Tick];rewrite fix_clock_evaluate in Run.
destruct(evaluate(b,_))as[[res|]u]eqn:B;[destruct res|];repeat match type of Run with context[if ?c then _ else _]=>destruct c end;injection Run as<- <-;try contradiction(Calm Logic.I).
split;[reflexivity|exists b,ls,rt,v,u;split;[exact(ex_intro _ vs(conj Args(conj Look Tick)))|split;[exact B|reflexivity]]].
Qed.
Definition YjCh(p:prog 64):bool:=match p with panLang.Call(Some(Some(Local,dst),None))f[]=>bool_decide(f=strlit "acct_empty")&&bool_decide(dst=strlit "a")|_=>false end.
Definition YjCi(f:funname)(args:list(exp 64)):=bool_decide(f=strlit "get_account_optional")&&YjCV f args.
Definition YjCj(f:funname)(args:list(exp 64)):=if bool_decide(f=strlit "get_account")then YjCV f args else bool_decide(f=strlit "destroy_storage").
Definition commits(p:prog 64):bool:=match p with Seq(panLang.Call(Some(None,None))f[Var Local x;Var Local y])(panLang.Return(panLang.Const _))=>bool_decide(f=strlit "modify_state_commit")&&bool_decide(x=strlit "addr")&&bool_decide(y=strlit "a")|_=>false end.
Definition YjCk(p:prog 64):bool:=match p with panLang.Store(Op asm.Add[Var Local a;panLang.Const off])_=>bool_decide(a=strlit "a")&&(w2n off<=?56)|_=>false end.
Definition copied(p:prog 64):bool:=match p with Seq((panLang.Call(Some(Some(Local,dst),None))f[Var Local _])as c)q=>bool_decide(f=strlit "acct_copy")&&bool_decide(dst=strlit "a")&&negb(site_mark p)&&excludes_site site_mark plain c&&walk[strlit "addr";strlit "a"]site_mark plain YjCk commits(YZs(fun _ _=>false)Y39)(fun _ _=>false)q&&exits[strlit "addr";strlit "a"]YjCk commits(YZs(fun _ _=>false)Y39)q|_=>false end.
Example credit_walks: (walk[strlit "addr"]site_mark plain YjCh YDB(YZs YjCi Y39)YjCi get_account=true/\ exits[strlit "addr"]YjCh YDB(YZs YjCi Y39)get_account=true) /\ forallb(fun p=>walk[strlit "addr"]site_mark plain YDB copied(YZs YjCj Y39)YjCj p&&exits[strlit "addr"]YDB copied(YZs YjCj Y39)p)[create;clear_account]=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Example credit_decls:FLOOKUP Yi(strlit "acct_copy")=Some([(strlit "a",One)],(copy_body,One)) /\ FLOOKUP Yi(strlit "create_ether")=Some([(strlit "addr",One);(strlit "amount",Comb[One;One;One;One])],(create,One)) /\ FLOOKUP Yi(strlit "clear_account_preserving_balance")=Some([(strlit "addr",One)],(clear_account,One)).
Proof. vm_compute;repeat split;reflexivity. Qed.
Section Credit.
Variables(O:word 64->N->Prop)(ws:word 64)(item:table_instance).
Variables bs pl rows n bo arr tx log buf msg fence first:word 64.
Local Abbreviation Pk:=(Yoj O ws item bs pl rows n bo arr tx log buf msg fence first).
Local Abbreviation Key:=(Yuz bs tx msg fence first).
Local Abbreviation good:=(good O ws item bs pl rows n bo arr tx log buf msg fence first).
Local Abbreviation Inv:=(inv O ws item bs pl rows n bo arr tx log buf msg fence first).
Local Abbreviation Rule:=(rule O ws item bs pl rows n bo arr tx log buf msg fence first).
Local Abbreviation Phase:=(phase O ws item bs pl rows n bo arr tx log buf msg fence first).
Local Abbreviation keep:=(fun s t:S=>history_relocation_step log s t bs tx msg fence first).
Hypothesis Layout:YqI O ws item bs pl rows n bo arr tx log buf fence first.
Variables start caller:S.
Hypothesis M0:mapped start.
Hypothesis Base:base_addr start=n2w sourceBase.
  Hypothesis Query:forall s key ret t,reached Yb4 caller query s ->Pk s ->Ya s(strlit "addr")key ->Key s key ->evaluate(query,s)=(Some(panSem.Return ret),t) ->Pk t/\keep s t.
Definition YyB p s:=reached Yb4 caller p s/\reached QG.entry_call start p s.
Lemma YjCl p s q t:YyB p s ->reached p s q t ->YyB q t.
Proof. intros(A&B)Tail;exact(conj(reached_trans _ _ _ _ _ _ A Tail)(reached_trans _ _ _ _ _ _ B Tail)). Qed.
Lemma YjCm p s:YyB p s ->mapped s.
Proof. exact(fun At=>path_mapped _ _ _ _ M0(proj2 At)). Qed.
Theorem YjCn(en:S)key:YyB query en ->Pk en ->Key en key ->Ya en(strlit "addr")key ->Rule query en.
Proof.
intros At P K A v z Run.
split;[|exact(Query en key v z(proj1 At)P A K Run)].
exact(YjCe O ws item bs pl rows n bo arr tx log buf msg fence first Layout en key(YjCm _ _ At)P K A(YjBm _ _ _ _ Run)).
Qed.
Theorem YjCo(en:S)key:YyB get_account en ->Pk en ->Key en key ->Ya en(strlit "addr")key ->Rule get_account en.
Proof.
intros Here0 P K A.
pose proof(YjCm _ _ Here0)as M.
refine(YjC9 O ws item bs pl rows n bo arr tx log buf msg fence first en key get_account YjCh YDB YjCi Y39 M P A(proj1(proj1 credit_walks))(proj2(proj1 credit_walks))_ ltac:(intros;discriminate)_ ltac:(intros;discriminate)ltac:(intros;discriminate)).
- intros p s t Leaf At(Ps&Ks&As)Run.
destruct p;try discriminate Leaf;destruct o as[[[[[]dst]|][h|]]|];try discriminate Leaf;destruct l;try discriminate Leaf.
cbn[YjCh]in Leaf;apply andb_true_iff in Leaf as(F0&D0);apply bool_decide_spec in F0,D0;subst.
pose proof(path_mapped _ _ _ _ M At)as Ms.
pose proof Ps as((RM&_) &_);pose proof Layout as(_&_&_&_&_&Sponge&_).
destruct RM as(hp&old&fresh&warm&Ptr&Al&Lim&Bt&Tf&Fm&Mf&Fh&_).
pose proof(proj2(YjCl _ _ _ _ Here0 At))as Src.
destruct(returning_empty_account_heap_frame start s t hp M0 Base Src Ptr Al Lim ltac:(lia)Run)as(top&Hf&_).
destruct(YjCT O ws item bs pl rows n bo arr tx log buf msg fence first Layout s t hp top Ps Hf)as(Pt&Kt).
{ intros k I;refine(YgZG s t Ms Run k _);cbn in I;intros ->;repeat destruct I as[I|I];try discriminate I;exact I. }
split;[exact Pt|split;[exact(YjC4 bs tx log msg fence first en s t Ks Kt)|]].
destruct(proj2(YjCf _ _ _ _ _ _ Run)eq_refl)as(b&ls&rt&w&u&_&_& ->).
unfold Ya in*;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[E|_];[discriminate E|exact As].
- intros p u f args b ls rt Name Here At Iu Enter.
pose proof(path_mapped _ _ _ _ M At)as Mu.
unfold YjCi in Name;apply andb_true_iff in Name as(F0&Good);apply bool_decide_spec in F0;subst f.
apply andb_true_iff in Good as(First&Len).
destruct(account_operand O ws item bs pl rows n bo arr tx log buf msg fence first en u key _ args b ls rt query 1 First Len(proj1(proj2(proj2 lookup_decls)))(or_introl eq_refl)Mu K Iu Enter)as(-> &Me&Pe&Ke&Ae).
refine(YjCn _ key _ Pe Ke Ae).
refine(YjCl _ _ _ _ Here0 _);eapply reached_child;[exact At|].
destruct p;cbn[YN]in Here;try contradiction;destruct Here as[-> ->]; [exact(called_run _ _ _ _ _ _ _ Enter)|exact(bound_run _ _ _ _ _ _ _ _ _ Enter)].
Qed.
  Local Definition YjCp(z:S)hp top key(s:S):=table_heap_frame z s hp top/\(forall k,List.In k YVL ->FLOOKUP(globals s)k=FLOOKUP(globals z)k) /\ Ya s(strlit "addr")key/\Ya s(strlit "a")hp.
Lemma YjCq(s:S)key p:mapped s ->Pk s ->Key s key ->Ya s(strlit "addr")key ->commits p=true ->Phase p s.
Proof.
intros M P K A Shape.
destruct p;try discriminate Shape;destruct p1;try discriminate Shape;destruct o as[[[dst|][h|]]|];try discriminate Shape;destruct l as[|e1[|e2[|]]];try discriminate Shape;destruct e1;try discriminate Shape;destruct v;try discriminate Shape;try(destruct e2;try discriminate Shape;destruct v;try discriminate Shape);destruct p2;try discriminate Shape;destruct e;try discriminate Shape.
rename w into ret0;cbn[commits]in Shape;rewrite !andb_true_iff in Shape;destruct Shape as((F0&X) &Y);apply bool_decide_spec in F0,X,Y;subst.
assert(Enters:forall b ls rt,QJ.entry_call s(strlit "modify_state_commit")[Var Local(strlit "addr");Var Local(strlit "a")]b ls rt ->b=commit/\Rule commit(set_locals ls(dec_clock s))).
{ intros b ls rt Enter.
destruct(YjCG s _[Var Local(strlit "addr");Var Local(strlit "a")]b ls rt commit key _(proj1 M)(proj2(proj2(proj2(proj2 account_decls))))ltac:(right;exists(strlit "a");split;[reflexivity|split;[intro E;discriminate E|reflexivity]])eq_refl A Enter)as(-> &Ae&_).
split;[reflexivity|].
exact(commit_rule O ws item bs pl rows n bo arr tx log buf msg fence first Layout _ key(YjCK s ls M) (YjCI O ws item bs pl rows n bo arr tx log buf msg fence first s ls P)(YjCJ bs tx log msg fence first s ls key K)Ae). }
set(c:=panLang.Call(Some(None,None))(strlit "modify_state_commit")[Var Local(strlit "addr");Var Local(strlit "a")])in*.
assert(Body:forall r u,evaluate(c,s)=(r,u) ->~stopped r ->r=None/\Pk u/\keep s u).
{ intros r u Run Calm;destruct(YjCg _ _ _ _ _ Run Calm)as(-> &b&ls&rt&v&y&Enter&Ev& ->).
split;[reflexivity|];destruct(Enters b ls rt Enter)as(-> &R);destruct(R v y Ev)as(_&Pw&Kw).
split;[exact(YjCR O ws item bs pl rows n bo arr tx log buf msg fence first y _ Pw)|].
exact(YjCS bs tx log msg fence first s y _(YjCY bs tx log msg fence first s y ls Kw)). }
split.
- intros Calm q t At Mark.
destruct(Ya5 _ _ _ _ At)as[(<- &_)|(x&u&Edge&Tail)];[vm_compute in Mark;discriminate Mark|].
inversion Edge;subst.
+destruct(Ya5 _ _ _ _ Tail)as[(<- &_)|(y&w&Inner&Rest)];[vm_compute in Mark;discriminate Mark|].
assert(CalmC:~stopped(fst(evaluate(c,u)))).
{ intro B;apply Calm;refine(YjBl _ _ _ _ _ Edge B);reflexivity. }
unfold c in Inner;inversion Inner;subst.
match goal with E:QJ.entry_call u _ _ y ?ls ?rt|- _=>destruct(Enters y ls rt E)as(-> &R);destruct(evaluate(c,u))as[rc uc]eqn:Ec;destruct(YjCg _ _ _ _ _ Ec CalmC)as(_&b' &ls' &rt' &v' &w' &E' &Ev' &_);destruct E as(vs1&A1&L1&_);destruct E' as(vs2&A2&L2&_);rewrite A1 in A2;injection A2 as<-;rewrite L1 in L2;injection L2 as<- <- <-;exact(proj1(R v' w' Ev')q t Rest Mark)end.
+destruct(Ya5 _ _ _ _ Tail)as[(<- &_)|(y&w&Inner&_)];[vm_compute in Mark;discriminate Mark|inversion Inner].
- intros v z Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(c,s))as[r u]eqn:E.
assert(Calm:~stopped r).
{ intro B;destruct r as[r|];[|exact B];injection Run as -> <-;exact B. }
destruct(Body r u eq_refl Calm)as(-> &Pu&Ku).
rewrite evaluate_eqn in Run;cbn[evaluate_body eval]in Run;destruct(_<=?_);[|discriminate Run];injection Run as _<-.
split;[exact(YjAh O ws item bs pl rows n bo arr tx log buf msg fence first u(empty_locals u)eq_refl eq_refl eq_refl Pu)|].
exact(YjC4 bs tx log msg fence first s u(empty_locals u)Ku(YjC3 bs tx log msg fence first u(empty_locals u)eq_refl eq_refl eq_refl)).
Qed.
  Definition anchored(a:S)(p:prog 64)(s:S):Prop:= (~stopped(fst(evaluate(p,s))) ->forall q t,reached p s q t ->site_mark q=true ->good q t) /\ (forall v z,evaluate(p,s)=(Some(panSem.Return v),z) ->Pk z/\keep a z).
Section Tail.
Variables(K:list mlstring)(leaf cut:prog 64->bool)(effectb nested:funname->list(exp 64)->bool)(p:prog 64)(a s:S)(L:S->Prop).
Theorem YjCr:mapped s ->L s -> (forall t,L t ->Pk t/\keep a t) ->walk K site_mark plain leaf cut effectb nested p=true ->exits K leaf cut effectb p=true -> (forall u t,Yx t=Yx u ->memaddrs t=memaddrs u ->be t=be u -> (forall k,List.In k K ->FLOOKUP(locals t)k=FLOOKUP(locals u)k) ->L u ->L t) -> (forall q u t,leaf q=true ->reached p s q u ->L u ->evaluate(q,u)=(None,t) ->L t) -> (forall q u f args b ls rt v t,effectb f args=true ->YN q f args ->reached p s q u ->L u ->QJ.entry_call u f args b ls rt ->evaluate(b,set_locals ls(dec_clock u))=(Some(panSem.Return v),t) ->L(set_locals(locals u)t)) -> (forall q u f args b ls rt,nested f args=true ->YN q f args ->reached p s q u ->L u ->QJ.entry_call u f args b ls rt ->forall v z,evaluate(b,set_locals ls(dec_clock u))=(Some(panSem.Return v),z) ->forall q0 t0,reached b(set_locals ls(dec_clock u))q0 t0 ->site_mark q0=true ->good q0 t0) -> (forall q u,cut q=true ->reached p s q u ->L u ->Phase q u) ->anchored a p s.
Proof.
intros M Init Out Walk Exits Same Leaves Effects Nested Cut.
split.
- intros Calm q t.
refine(YjBv K site_mark plain leaf cut effectb nested p s L good(proj1 M)(proj1 site_mark_checks)Same Leaves Effects _ _ p Walk s q t(reached_root _ _)Calm Init).
+intros q0 u f args b ls rt v z N Here At Lu Enter Ev;exact(Nested q0 u f args b ls rt N Here At Lu Enter v z Ev).
+intros q0 u C At Good Lu;exact(proj1(Cut q0 u C At Lu)Good).
- intros v z Run.
refine(exits_sound K leaf cut effectb p s L(fun t=>Pk t/\keep a t)Same _ Out Leaves Effects _ p Exits s z v(reached_root _ _)Init Run).
+intros u t D Dm B(Pu&Ku).
split;[exact(YjAh O ws item bs pl rows n bo arr tx log buf msg fence first u t D Dm B Pu)|].
exact(YjC4 bs tx log msg fence first a u t Ku(YjC3 bs tx log msg fence first u t D Dm B)).
+intros q u w t C At Lu Ev;destruct(proj2(Cut q u C At Lu)w t Ev)as(Pt&Kt).
exact(conj Pt(YjC4 bs tx log msg fence first a u t(proj2(Out u Lu))Kt)).
Qed.
End Tail.
Lemma YjCs c q s:code s=Yi ->excludes_site site_mark plain c=true -> (forall v t,evaluate(c,s)<>(Some(panSem.Return v),t)) ->site_mark(Seq c q)=false -> (forall u,evaluate(c,s)=(None,u) ->anchored s q u) ->Phase(Seq c q)s.
Proof.
intros C Off Plain Unmarked Next;split.
- intros Calm q0 t At Mark.
destruct(Ya5 _ _ _ _ At)as[(<- &_)|(x&u&Edge&Tail)];[congruence|].
inversion Edge;subst.
+pose proof(YaU site_mark plain(proj1 site_mark_checks)_ _ _ _ C Off Tail);congruence.
+match goal with E:evaluate(c,s)=(None,u) |- _=>refine(proj1(Next u E)_ q0 t Tail Mark)end.
intro B;apply Calm;refine(YjBl _ _ _ _ _ Edge B);reflexivity.
- intros v z Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(c,s))as[[res|]u]eqn:E.
+injection Run as -> ->;contradiction(Plain v z eq_refl).
+exact(proj2(Next u eq_refl)v z Run).
Qed.
  Lemma YjCt(s u:S)hp top key q:mapped u ->Pk s ->Key s key ->YjCp s hp top key u ->w2n hp+56<=w2n Yy ->walk[strlit "addr";strlit "a"]site_mark plain YjCk commits(YZs(fun _ _=>false)Y39)(fun _ _=>false)q=true ->exits[strlit "addr";strlit "a"]YjCk commits(YZs(fun _ _=>false)Y39)q=true ->anchored s q u.
Proof.
intros M P K Init Room Walk Exits.
assert(Out:forall t,YjCp s hp top key t ->Pk t/\keep s t).
{ intros t(H&Names&_);exact(YjCT O ws item bs pl rows n bo arr tx log buf msg fence first Layout s t hp top P H Names). }
assert(Same:forall x t:S,Yx t=Yx x ->memaddrs t=memaddrs x ->be t=be x -> (forall k,List.In k[strlit "addr";strlit "a"] ->FLOOKUP(locals t)k=FLOOKUP(locals x)k) ->YjCp s hp top key x ->YjCp s hp top key t).
{ intros x t D Dm B Loc(H&Names&A1&A2).
pose proof(f_equal fst D:memory t=memory x)as Mem;pose proof(f_equal snd D:globals t=globals x)as G.
split;[|split;[rewrite G;exact Names|split;unfold Ya;rewrite Loc by(cbn;auto);assumption]].
destruct H as[H1 H2 H3 H4 H5 H6 H7 H8 H9];constructor;unfold Yn in*;rewrite ?G,?Mem,?Dm,?B;assumption. }
refine(YjCr[strlit "addr";strlit "a"]YjCk commits(YZs(fun _ _=>false)Y39)(fun _ _=>false)q s u(YjCp s hp top key)M Init Out Walk Exits Same _ _ ltac:(intros;discriminate)_).
- intros p x t Leaf At(H&Names&A1&A2)Run.
pose proof(path_mapped _ _ _ _ M At)as Mx.
destruct p;try discriminate Leaf;destruct e;try discriminate Leaf;destruct b;try discriminate Leaf;destruct l as[|e1[|e2[|]]];try discriminate Leaf;destruct e1;try discriminate Leaf;destruct v;try discriminate Leaf;destruct e2;try discriminate Leaf.
cbn[YjCk]in Leaf;apply andb_true_iff in Leaf as(N0&Off);apply bool_decide_spec in N0;apply N.leb_le in Off;subst.
destruct(Yfgx x t _ _ Run(proj2 Mx))as(Lo&G&Dm&B&Mem).
split;[|split;[rewrite G;exact Names|unfold Ya;rewrite Lo;exact(conj A1 A2)]].
destruct H as[H1 H2 H3 H4 H5 H6 H7 H8 H9];constructor;unfold Yn in*;rewrite ?G,?Dm,?B;try assumption.
intros y Low;rewrite<-(H9 y Low);apply Mem;intros dst Ev.
cbn[eval extra.OPT_MMAP]in Ev;unfold Ya in A2;rewrite A2 in Ev.
change(Some(ValWord(hp+(w+n2w 0))%w)=Some(ValWord dst))in Ev;rewrite(proj1 WORD_ADD_0)in Ev.
assert(E:dst=(hp+w)%w)by(injection Ev;intro E;exact(eq_sym E));clear Ev;subst dst.
pose proof(w2n_lt Yy)as Small;rewrite wadd by lia;lia.
- intros p x f args b ls rt v t Eff Here At Ix Enter Ev.
pose proof(path_mapped _ _ _ _ M At)as Mx.
unfold YZs in Eff;cbn[Y39]in Eff;rewrite orb_false_r in Eff;cbn in Eff.
pose proof Enter as(vs&_&Look&_).
pose proof(Yb3 10 f Eff vs b ls rt ltac:(rewrite<-(proj1 Mx);exact Look)_ _ _(proj1 Mx:code(set_locals ls(dec_clock x))=Yi)Ev)as D.
destruct(evaluate_invariants _ _ _ _ Ev)as(Dm&_&B&_).
exact(Same x(set_locals(locals x)t)D Dm B(fun _ _=>eq_refl)Ix).
- intros p x C At Ix;pose proof(path_mapped _ _ _ _ M At)as Mx.
destruct(Out x Ix)as(Px&Kx).
exact(YjCq x key p Mx Px(YQV bs tx log msg fence first s x key Kx K)(proj1(proj2(proj2 Ix)))C).
Qed.
Lemma YjCu(s:S)key p:mapped s ->Pk s ->Key s key ->Ya s(strlit "addr")key ->copied p=true ->Phase p s.
Proof.
intros M P K A Shape.
destruct p;try discriminate Shape;destruct p1;try discriminate Shape;destruct o as[[[[[]dst]|][h|]]|];try discriminate Shape;destruct l as[|e1[|]];try discriminate Shape;destruct e1;try discriminate Shape;destruct v;try discriminate Shape.
cbn[copied]in Shape;rewrite !andb_true_iff in Shape;destruct Shape as(((((F0&X) &Un) &Off) &Walk) &Exits);apply bool_decide_spec in F0,X;apply negb_true_iff in Un;subst.
refine(YjCs _ _ s(proj1 M)Off _ Un _).
- intros v t E;exact(proj1(YjCf _ _ _ _ _ _ E)v eq_refl).
- intros u Run;destruct(proj2(YjCf _ _ _ _ _ _ Run)eq_refl)as(b&ls&rt&v&w&Enter&Ev&Eu).
destruct(Y5B s _ _ b ls rt _ _ _(proj1 M)Enter(proj1 credit_decls))as(-> &_).
pose proof P as((RM&_) &_);destruct RM as(hp&old&fresh&warm&Ptr&Al&Lim&_).
destruct(YdTx(set_locals ls(dec_clock s))w hp v M Ptr Lim Ev)as(-> &Span&G&Mem).
destruct(evaluate_invariants _ _ _ _ Ev)as(Dm&_&B&_).
refine(YjCt s u hp(Yab hp(n2w 56))key _ _ P K _ _ Walk Exits);[subst u;exact(conj(eq_trans(evaluate_code_invariant _ _ _ _ Ev)(proj1 M))(eq_trans Dm(proj2 M)))| |lia].
assert(Gu:globals u=globals s|+(strlit "heap_ptr",ValWord(Yab hp(n2w 56))))by(subst u;exact G).
assert(Other:forall k,k<>strlit "heap_ptr" ->FLOOKUP(globals u)k=FLOOKUP(globals s)k).
{ intros k Ne;rewrite Gu,FLOOKUP_UPDATE;destruct(decide _)as[E|_];[contradiction(Ne(eq_sym E))|reflexivity]. }
split;[|split;[|split]].
+constructor.
*exact Ptr.
*unfold Yn;rewrite Gu,FLOOKUP_UPDATE;destruct(decide _)as[_|N0];[reflexivity|contradiction(N0 eq_refl)].
*exact(Ymf hp(n2w 56)).
*lia.
*apply Other;discriminate.
*apply Other;discriminate.
*subst u;exact Dm.
*subst u;exact B.
*intros y Low;subst u;exact(Mem y(or_introl Low)).
+intros k I;apply Other;cbn in I;intros ->;repeat destruct I as[I|I];try discriminate I;exact I.
+subst u;unfold Ya in*;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[E|_];[discriminate E|exact A].
+subst u;unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|N0];[reflexivity|contradiction(N0 eq_refl)].
Qed.
Lemma YjCv(en:S)key p:List.In p[create;clear_account] ->YyB p en ->Pk en ->Key en key ->Ya en(strlit "addr")key ->Rule p en.
Proof.
intros I0 Here0 P K A.
pose proof(YjCm _ _ Here0)as M.
pose proof(proj2 credit_walks)as W;rewrite List.forallb_forall in W;specialize(W p I0);apply andb_true_iff in W as(Walk&Exits).
assert(CutPhase:forall q s,copied q=true ->reached p en q s ->Inv en key s ->Phase q s).
{ intros q s C At Is;exact(YjCu s key q(path_mapped _ _ _ _ M At)(proj1 Is)(YjCH O ws item bs pl rows n bo arr tx log buf msg fence first en key s K Is)(proj2(proj2 Is))C). }
refine(YjC9 O ws item bs pl rows n bo arr tx log buf msg fence first en key p YDB copied YjCj Y39 M P A Walk Exits ltac:(intros;discriminate)ltac:(intros;discriminate)_ _ _).
- intros q u f args b ls rt Name Here At Iu Enter.
pose proof(path_mapped _ _ _ _ M At)as Mu.
assert(Edge:YyB b(set_locals ls(dec_clock u))).
{ refine(YjCl _ _ _ _ Here0 _);eapply reached_child;[exact At|].
destruct q;cbn[YN]in Here;try contradiction;destruct Here as[-> ->]; [exact(called_run _ _ _ _ _ _ _ Enter)|exact(bound_run _ _ _ _ _ _ _ _ _ Enter)]. }
unfold YjCj in Name;destruct(bool_decide(f=strlit "get_account"))eqn:F0.
+apply bool_decide_spec in F0;subst f;apply andb_true_iff in Name as(First&Len).
destruct(account_operand O ws item bs pl rows n bo arr tx log buf msg fence first en u key _ args b ls rt get_account 1 First Len(proj2(proj2(proj2 lookup_decls)))(or_introl eq_refl)Mu K Iu Enter)as(-> &Me&Pe&Ke&Ae).
exact(YjCo _ key Edge Pe Ke Ae).
+apply bool_decide_spec in Name;subst f.
destruct(Y5B u _ _ b ls rt _ _ _(proj1 Mu)Enter(proj1(proj2(proj2 account_decls))))as(-> &_).
exact(YjCP O ws item bs pl rows n bo arr tx log buf msg fence first Layout _(YjCK u ls Mu) (YjCI O ws item bs pl rows n bo arr tx log buf msg fence first u ls(proj1 Iu))).
- intros q s v t C At Is Run;exact(proj2(CutPhase q s C At Is)v t Run).
- intros q s C At Calm Is;exact(proj1(CutPhase q s C At Is)Calm).
Qed.
Theorem YjCw(en:S)key:YyB create en ->Pk en ->Key en key ->Ya en(strlit "addr")key ->Rule create en.
Proof. exact(YjCv en key create(or_introl eq_refl)). Qed.
Theorem clear_rule(en:S)key:YyB clear_account en ->Pk en ->Key en key ->Ya en(strlit "addr")key ->Rule clear_account en.
Proof. exact(YjCv en key clear_account(or_intror(or_introl eq_refl))). Qed.
End Credit.
End Qcqo.
Module Qcqp.
Import Qau.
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
Import QT QU QQ QbM Qac QJ QnN QY QN QG.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import Q5D Qa5 Qh1 QkD QaM QcmF QcmD QaT QlS Qas Qau Qg7 QnN QccK Qab Q0s QcmL.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Q8t QcqU QM8 Q9r QMK Qbs ReceiptHistoryRelocationStep ReceiptHistoryCoveredTransfer ReceiptHistoryCoveredDestroy Q1B QbnF QcqZ QU.
Local Abbreviation commit:=(Yh guestFn_modify_state_commit).
Local Abbreviation clear_storage:=(Yh guestFn_destroy_storage).
Local Abbreviation query:=(Yh guestFn_get_account_optional).
Import Qcqa Qcqb Qcqc Qcqd Qcqe Qcqg Qcqh Qcqi Qcqj Qcqk Qcql Qcqm Qcqn Qcqo QkD Qh1 Qaq.
Local Abbreviation create:=(Yh guestFn_create_ether).
Local Abbreviation clear_account:=(Yh guestFn_clear_account_preserving_balance).
Definition account_writer(f:funname)(args:list(exp 64)):=bool_decide(f=strlit "create_ether")||bool_decide(f=strlit "clear_account_preserving_balance").
Definition store_leaf(p:prog 64):bool:=match p with panLang.Store _ _=>true|_=>false end.
Section Prefix.
Variables(O:word 64->N->Prop)(ws:word 64)(item:table_instance).
Variables bs pl rows n bo arr tx log buf msg fence first:word 64.
Local Abbreviation Pk:=(Yoj O ws item bs pl rows n bo arr tx log buf msg fence first).
Local Abbreviation Key:=(Yuz bs tx msg fence first).
Local Abbreviation good:=(good O ws item bs pl rows n bo arr tx log buf msg fence first).
Hypothesis Layout:YqI O ws item bs pl rows n bo arr tx log buf fence first.
Variables start caller:S.
Hypothesis M0:mapped start.
Hypothesis Base:base_addr start=n2w sourceBase.
Hypothesis Root:reached QG.entry_call start Yd4 caller.
Hypothesis Query:forall s key ret t,reached Yb4 caller query s ->Pk s ->Ya s(strlit "addr")key ->Key s key ->evaluate(query,s)=(Some(panSem.Return ret),t) ->Pk t/\history_relocation_step log s t bs tx msg fence first.
  Definition YjCx:=forall p u f args b ls rt,account_writer f args=true ->YN p f args ->reached Yb4 caller p u ->QJ.entry_call u f args b ls rt ->Pk u/\exists key,Key u key/\Ya(set_locals ls(dec_clock u))(strlit "addr")key.
Lemma YjCy p u f args b ls rt:account_writer f args=true ->YN p f args ->reached Yb4 caller p u ->QJ.entry_call u f args b ls rt ->Pk u ->forall key,Key u key ->Ya(set_locals ls(dec_clock u))(strlit "addr")key ->rule O ws item bs pl rows n bo arr tx log buf msg fence first b(set_locals ls(dec_clock u)).
Proof.
intros Name Here At Enter P key K A.
assert(Here0:YyB start caller b(set_locals ls(dec_clock u))).
{ split.
- eapply reached_child;[exact At|].
destruct p;cbn[Qaq.YN]in Here;try contradiction;destruct Here as[-> ->]; [exact(called_run _ _ _ _ _ _ _ Enter)|exact(bound_run _ _ _ _ _ _ _ _ _ Enter)].
- exact(reached_trans _ _ _ _ _ _ Root(Y7m _ _ _ _ _ _ _ _ _ _ At Here Enter)). }
pose proof(path_mapped _ _ _ _ M0(proj2 Here0))as Me.
pose proof(YjCI O ws item bs pl rows n bo arr tx log buf msg fence first u ls P)as Pe.
pose proof(YjCJ bs tx log msg fence first u ls key K)as Ke.
unfold account_writer in Name;apply orb_true_iff in Name as[N0|N0];apply bool_decide_spec in N0;subst f.
- destruct(Y5B u _ _ b ls rt _ _ _(proj1 Me:code u=Yi)Enter(proj1(proj2 credit_decls)))as(-> &_).
exact(YjCw O ws item bs pl rows n bo arr tx log buf msg fence first Layout start caller M0 Base Query _ key Here0 Pe Ke A).
- destruct(Y5B u _ _ b ls rt _ _ _(proj1 Me:code u=Yi)Enter(proj2(proj2 credit_decls)))as(-> &_).
exact(clear_rule O ws item bs pl rows n bo arr tx log buf msg fence first Layout start caller M0 Base Query _ key Here0 Pe Ke A).
Qed.
End Prefix.
End Qcqp.
Module Qcqq.
Import Qcy Qau QeG.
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
Import QcD Qyu QcX QZ QT Qan QbM QoN QJ QnN QaK QaQ QN Qat Qae.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import Q5D QaM QcmF QcmD Qeh Qdf QaT Qby Qas Qau QaC Qa0 QdJ Qg7 Qad QnN Qkf QccK Qab Q0s Qfk Qlc Qv8 Qbh Qbl Qdi QbC Qbi.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Q8t QcqU QM8 Q9r QMK Qbs Qaa ReceiptHistoryRelocationStep ReceiptHistoryCoveredTransfer ReceiptHistoryCoveredDestroy Q1B QbnF QcqZ.
Local Abbreviation commit:=(Yh guestFn_modify_state_commit).
Local Abbreviation clear_storage:=(Yh guestFn_destroy_storage).
Local Abbreviation query:=(Yh guestFn_get_account_optional).
Import Qcqa Qcqb Qcqc Qcqd Qcqe Qcqg Qcqh Qcqi Qcqj Qcqk Qcql Qcqm Qcqn Qcqo Qcqp Qeh QdJ QeG.
Section Region.
Variables(O:word 64->N->Prop)(ws:word 64)(item:table_instance).
Variables bs pl rows n bo arr tx log buf msg fence first:word 64.
Local Abbreviation Pk:=(Yoj O ws item bs pl rows n bo arr tx log buf msg fence first).
Hypothesis Layout:YqI O ws item bs pl rows n bo arr tx log buf fence first.
  Theorem YjCz(s t:S):Pk s ->Ybu t bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ->Y7 t bs tx msg fence first O -> (forall k,List.In k YVL ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->memaddrs t=memaddrs s ->be t=be s -> (forall hp,Yn s hp ->exists top,Yn t top/\w2n hp<=w2n top) -> (forall a,w2n ws<=w2n a ->w2n a+8<=w2n bs ->memory t a=memory s a) -> (forall b len a,YV item b len ->w2n arr+128<=w2n b ->YC b len a ->memory t a=memory s a) ->Pk t.
Proof.
intros P Ix Own Names Dom Byte Heap Early High.
pose proof(YjAi _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ s P)as(WsLow&WsTop).
pose proof(YjAk _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ s Layout P)as Pre.
destruct P as(_&_& (J&Cap&Sk) & (hp&H&Al&Lim&Low&C) &Place).
destruct Layout as(_&_&_&_&_&_&Seg&_).
destruct(Heap hp H)as(top&Top&Grow).
split;[exact Ix|split;[exact Own|split;[|split]]].
- unfold YjAf.
split;[rewrite Names by(cbn;tauto);exact J|split;[rewrite Names by(cbn;tauto);exact Cap|]].
unfold sk_key in*;rewrite Names by(cbn;tauto);exact Sk.
- destruct Own as(h&_&_&_&Ptr&A&Max&_).
unfold Yn in Ptr,Top;rewrite Top in Ptr;injection Ptr as<-.
exists top;refine(conj Top(conj A(conj Max(conj Low _)))).
refine(YiZ s t hp top ws item C Grow(Names(strlit "ws")ltac:(cbn;tauto))Dom Byte _).
intros b len a Reg Cell;destruct Reg as[(-> & ->)|I].
+apply Early;unfold YC in Cell;lia.
+destruct(Seg b len I)as[Lo|Hi];[|exact(High b len a I Hi Cell)].
apply Early;[|unfold YC in Cell;lia].
pose proof C as(_&_&_&Room&Ready).
pose proof(Yt3 s hp item Ready b len I);unfold YC in Cell;lia.
- refine(Yhn s t ws bs item _ pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first Pre Place _).
intros a L U;apply Early;lia.
Qed.
Variable W:word 64->N->Prop.
  Definition YKT:=forall b len,W b len -> (exists B L,O B L/\w2n B<=w2n b/\w2n b+len<=w2n B+L) /\w2n bs+80<=w2n b/\(w2n b+len<=w2n tx \/w2n msg+176<=w2n b) /\ forall c k,YV item c k ->w2n arr+128<=w2n c ->YU b len c k.
Definition outside(a:word 64):=forall b len,W b len ->w2n a+8<=w2n b \/w2n b+len<=w2n a.
Hypothesis Free:YKT.
Section Step.
Variables(s t:S)(hp stop:word 64).
Hypotheses(P:Pk s)(Ptr:Yn s hp)(Stop:Yn t stop)(Al:aligned 3 stop)(Span:w2n hp<=w2n stop<=w2n Yy).
Hypothesis Names:forall k,List.In k(strlit "bs"::strlit "ts"::YVL) ->FLOOKUP(globals t)k=FLOOKUP(globals s)k.
Hypotheses(Dom:memaddrs t=memaddrs s)(Byte:be t=be s).
Hypothesis Early:w2n YG<=w2n ws.
Hypothesis Write:forall a,w2n YG<=w2n a ->w2n a+8<=w2n hp ->outside a ->memory t a=memory s a.
Lemma YjD0:w2n YG<=w2n bs.
Proof. exact(proj1(proj2(proj2(proj2(proj2(proj2 Layout)))))). Qed.
Lemma YjD1 a:w2n a+8<=w2n bs+80 ->outside a.
Proof. intros L b len I;destruct(Free b len I)as(_&Lo&_);lia. Qed.
Lemma YjD2 a:w2n tx<=w2n a ->w2n a+8<=w2n msg+176 ->outside a.
Proof. intros L U b len I;destruct(Free b len I)as(_&_& [Hi|Hi] &_);lia. Qed.
Lemma YjD3 r:Ybi s hp r ->Yav O r ->forall b len a,YV r b len ->YC b len a ->memory t a=memory s a.
Proof.
intros Ready Away b len a Seg Cell;pose proof YjD0 as Front.
assert(Low:O(n2w 88)(w2n bs+80-88)).
{ apply(proj2(proj2(proj2(proj2(proj2(proj2(proj2 Layout)))))));left;left;left;right;right;right;right;right;split;reflexivity. }
pose proof(Away _ _ b len Low Seg)as Gap;unfold YU in Gap;change(w2n(n2w 88:word 64))with 88 in Gap.
destruct Ready as(B&Width&Wide&Live).
destruct(YcI s hp _ _ _ _ Live B Wide b len Seg)as(Lo88&L24&End).
apply Write;[unfold YC in Cell;lia|unfold YC in Cell;lia|].
intros c k I;destruct(Free c k I)as((Q&L&Own&Lo&Hi) &_).
specialize(Away Q L b len Own Seg);unfold YU in Away;unfold YC in Cell;lia.
Qed.
  Lemma slot_row base rs items r:List.Forall2(YaV s base)rs items ->List.In r items ->exists spec,List.In spec rs/\Yl s base(record_offset spec)=Word(Yq r).
Proof.
induction 1 as[|spec item0 rs0 items0 Row _ IH];intros[];[subst item0|].
- destruct Row as((_&F0) &_);exists spec;split;[left;reflexivity|exact F0].
- destruct(IH ltac:(assumption))as(q&I&E);exists q;split;[right;exact I|exact E].
Qed.
Lemma YjD4 base rs items spec v:List.Forall2(YaV s base)rs items ->List.In spec rs ->Yl s base(record_offset spec)=Word v ->exists r,List.In r items/\Yq r=v.
Proof.
intros Bind Member Field;destruct(Ybq s base rs items spec Bind Member)as(pre&r&post&E& ((_&F0) &_)).
exists r;split;[rewrite E;apply in_elt|unfold Yl in Field;pose proof(eq_trans(eq_sym F0)Field)as X;injection X as X;exact X].
Qed.
Lemma slot_apart base rs q spec: (base,rs)=(bs,block_rows++[YaJ]) \/(base,rs)=(tx,tx_rows) \/(base,rs)=(msg,message_access_rows) ->List.In spec rs ->Yl s base(record_offset spec)=Word(Yq q) ->Ybi s hp q ->Yav O q.
Proof.
intros Which In0 Slot Row.
pose proof P as(_& (h&old&fresh&warm&H&_&_&_&_&_&_&_&_&_&Block&Tx&Warm&Gr&_&Bounds) &_).
unfold Yn in Ptr,H;rewrite Ptr in H;injection H as<-.
assert(Hit:exists r,List.In r((old++fresh)++warm) /\Yq r=Yq q).
{ destruct Which as[E|[E|E]];injection E as -> ->.
- destruct(YjD4 bs _ _ spec _ Block In0 Slot)as(r&I&E);exists r;split;[|exact E];apply in_or_app;left;apply in_or_app;auto.
- destruct(YjD4 tx _ _ spec _ Tx In0 Slot)as(r&I&E);exists r;split;[|exact E];apply in_or_app;left;apply in_or_app;auto.
- destruct(YjD4 msg _ _ spec _ Warm In0 Slot)as(r&I&E);exists r;split;[|exact E];apply in_or_app;auto. }
destruct Hit as(r&I&E);destruct(proj1 Gr r I)as(Ready&Away).
rewrite(Ya9 s hp hp q r Row Ready(eq_sym E));exact Away.
Qed.
Lemma YjD5 X:Y7 s bs tx msg fence first X ->Y7 t bs tx msg fence first X.
Proof.
intros Own.
destruct Own as(h&old&fresh&warm&H&Ah&Hi&BsFit&TxFit&Floor&Top&First&Bs&Ts&Block&Tx&Warm&Gr&Unique&Bounds).
unfold Yn in Ptr,H;rewrite Ptr in H;injection H as<-.
pose proof(w2n_lt hp)as Small;pose proof YjD0 as Front.
assert(Keep:forall a,YiJ bs tx msg((old++fresh)++warm)a ->memory t a=memory s a).
{ intros a[B|[T|[Msg|(r&b&k&I&Seg&Cell)]]].
- apply Write;[| |apply YjD1];unfold YC in*;lia.
- apply Write;[| |apply YjD2];unfold YC in*;lia.
- apply Write;[| |apply YjD2];unfold YC in*;lia.
- destruct(proj1 Gr r I)as(Ready&_).
enough(Good:Yav O r)by exact(YjD3 r Ready Good b k a Seg Cell).
apply in_app_or in I as[I|I];[apply in_app_or in I as[I|I]|].
+destruct(slot_row bs _ _ r Block I)as(spec&Is&Slot);exact(slot_apart bs _ r spec(or_introl eq_refl)Is Slot Ready).
+destruct(slot_row tx _ _ r Tx I)as(spec&Is&Slot);exact(slot_apart tx _ r spec(or_intror(or_introl eq_refl))Is Slot Ready).
+destruct(slot_row msg _ _ r Warm I)as(spec&Is&Slot);exact(slot_apart msg _ r spec(or_intror(or_intror eq_refl))Is Slot Ready). }
exists stop,old,fresh,warm.
split;[exact Stop|split;[exact Al|split;[lia|split;[exact BsFit|split;[exact TxFit|split;[exact Floor|split;[exact Top|split;[lia|]]]]]]]].
split;[rewrite Names by(cbn;tauto);exact Bs|split;[rewrite Names by(cbn;tauto);exact Ts|]].
split.
- apply(transfer_table_bindings s t bs _ _ 80 ltac:(lia));[|split;[exact Dom|intros x V;apply Keep;left;exact V]|exact Block].
intros row I;apply in_app_or in I as[I|[<-|[]]];[exact(Yjg _ _ block_rows_checked _ I)|reflexivity].
- split.
+apply(transfer_table_bindings s t tx _ _ 72 ltac:(lia));[|split;[exact Dom|intros x V;apply Keep;right;left;exact V]|exact Tx].
intros row I;unfold tx_rows in I;cbn[List.In]in I;repeat destruct I as[<-|I];try contradiction;reflexivity|| (vm_compute;discriminate).
+split.
*apply(transfer_table_bindings s t msg _ _ 176 ltac:(lia));[|split;[exact Dom|intros x V;apply Keep;right;right;left;exact V]|exact Warm].
intros row[<-|[<-|[]]];vm_compute;discriminate.
*split;[|split;[exact Unique|intros b len Q;specialize(Bounds b len Q);lia]].
apply(Yly s t hp stop _ _ Gr(proj1 Span)Dom Byte);intros r b len a I Seg Word.
apply Keep;right;right;right;exists r,b,len;auto.
Qed.
Theorem YjD6:Pk t.
Proof.
pose proof(YjD5 O(proj1(proj2 P)))as OwnT;pose proof YjD0 as Front.
pose proof P as((RM&Ix&Fl&Lk) &Own&Nm&Live&Place).
pose proof Layout as(_&_&_&_&_&Sponge&Gaps&Sub).
pose proof Own as(h&old&fresh&warm&H&_&_&BsTx&TxFence&FenceMsg&MsgFirst&FirstHp&_).
pose proof(Ydf s hp h Ptr H)as E;subst h;clear H.
pose proof(w2n_lt hp)as Small.
assert(Base:forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->O b len)by(intros b len I;exact(Sub b len(or_introl I))).
assert(Cells:forall off,off+8<=72 ->Yl t tx off=Yl s tx off).
{ intros off Fit;unfold Yl;apply Write;[| |apply YjD2];rewrite Yo by lia;lia. }
refine(YjCz s t P _ OwnT(fun k I=>Names k(or_intror(or_intror I)))Dom Byte _ _ _).
- split;[exact(Yd3 t bs tx msg fence first O _ Base OwnT)|split;[|split]].
+refine(Yda3 s t bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first hp stop RM Ix Ptr Stop(proj1 Span)Dom Byte(Cells 8 ltac:(lia))_ _).
*unfold Yl;apply Write;[| |apply YjD1];rewrite Yo by lia;lia.
*intros base off q Which Slot Row _ b len a Seg Cell.
enough(Good:Yav O q)by exact(YjD3 q(proj1 Row)Good b len a Seg Cell).
destruct Which as[(-> & ->)|(-> & ->)].
-- exact(slot_apart bs _ q YaJ(or_introl eq_refl)ltac:(apply in_or_app;right;left;reflexivity)(proj2 Slot)(proj1 Row)).
-- exact(slot_apart tx _ q(Build_record_table 8 20 24 32)(or_intror(or_introl eq_refl))ltac:(left;reflexivity)(proj2 Slot)(proj1 Row)).
+apply(Yih s t tx Fl);intros spec I.
apply Cells;cbn[tx_rows List.In]in I;repeat destruct I as[<-|I];try contradiction;vm_compute;discriminate.
+intros spec I;destruct(Lk spec I)as(h&row&H&Slot&Row).
pose proof(Ydf s hp h Ptr H)as E;subst h.
exists stop,row;split;[exact Stop|split;[rewrite Cells by(clear -I;cbn[tx_rows List.In]in I;repeat destruct I as[<-|I];try contradiction;vm_compute;discriminate);exact Slot|]].
apply(Yrw t hp stop row(proj1 Span)).
apply(YeU s t hp row Row Dom Byte).
pose proof(slot_apart tx _ row spec(or_intror(or_introl eq_refl))I Slot(proj1 Row))as Good.
exact(YjD3 row(proj1 Row)Good).
- intros q Hq;pose proof(Ydf s hp q Ptr Hq)as E;subst q;exists stop;exact(conj Stop(proj1 Span)).
- intros a L U;apply Write;[lia|lia|apply YjD1;lia].
- intros c k a Seg Hi Cell;pose proof(proj1(proj2(proj2 Layout)));apply Write.
+destruct Layout as(_&_&A1&_&A2&_);unfold YC in Cell;lia.
+destruct Own as(h' &_&_&_&H' &_&_&_&_&_&_&_&_&_&_&_&_&_&_&Fit).
pose proof(Ydf s hp h' Ptr H')as E;subst h'.
destruct(Fit c k(Sub c k(or_intror(or_intror Seg))))as(_&_&End);unfold YC in Cell;lia.
+intros b len I;destruct(Free b len I)as(_&_&_&Away);specialize(Away c k Seg Hi).
unfold YU in Away;unfold YC in Cell;lia.
Qed.
Lemma region_key k:Yuz bs tx msg fence first s k ->Yuz bs tx msg fence first t k.
Proof. intros[Low|(Al3&X&Own&I)];[now left|right;exact(conj Al3(ex_intro _ X(conj(YjD5 X Own)I)))]. Qed.
End Step.
End Region.
End Qcqq.
Module Qcqr.
Import Qau.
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
Import QT QU QbM Qaf QJ QnN QN QG.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import Q5D QaM QcmF QcmD QaT Qas Qau Qg7 Qad QnN Qkf QccK Qab Q0s.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Q8t QcqU QM8 Q9r QMK Qbs ReceiptHistoryRelocationStep ReceiptHistoryCoveredTransfer ReceiptHistoryCoveredDestroy Q1B QbnF QcqZ QU.
Local Abbreviation commit:=(Yh guestFn_modify_state_commit).
Local Abbreviation clear_storage:=(Yh guestFn_destroy_storage).
Local Abbreviation query:=(Yh guestFn_get_account_optional).
Import Qv2.
Import Qeb.
Import QU Qbw QT Qao Qbb Qa6 Qgb QaM QvB QG.
Import QN QJ Qaf ProtectedGlobal.
Import Qcj Qch QaJ Qq4 Qaq QbI Qm1 Qm6 Qav Qad Qfe Qfj Qc7 Qea QkC.
Local Opaque evaluate Yi.
  Definition YPm low(value:option(panSem.v 64)):=exists hp,value=Some(ValWord hp) /\low<=w2n hp<=w2n Yy/\aligned 3 hp.
Lemma YjD7 {F} low(s t:state 64 F)w v:Ya s(strlit "m")w ->low<=w2n w<=w2n Yy/\aligned 3 w ->evaluate(Yh guestFn_heap_release,s)=(Some(panSem.Return v),t) ->Ykg(YPm low)t.
Proof.
intros W B R;unfold Yh in R;cbn[guestFn_heap_release body]in R.
rewrite evaluate_eqn in R;cbn[evaluate_body]in R;rewrite fix_clock_evaluate in R.
rewrite(evaluate_eqn(Assign _ _ _))in R;cbn[evaluate_body eval lookup_kvar]in R;unfold Ya in W;rewrite W in R.
destruct(is_valid_value _ _ _ _)in R;[|discriminate R];rewrite evaluate_eqn in R;cbn[evaluate_body eval]in R.
destruct(_<=?_)in R;[injection R as _<-|discriminate R].
exists w;split;[cbn[globals empty_locals set_locals set_kvar set_global set_globals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence|exact B].
Qed.
Lemma YjD8 {F} low(s t:state 64 F)f ps p rt tag v:List.In f Yb2W ->FLOOKUP Yi f=Some(ps,(p,rt)) ->code s=Yi ->Ykg(YPm low)s ->evaluate(p,s)=(Some(Exception tag v),t) ->Ykg(YPm low)t.
Proof.
intros In Decl C(hp&Ptr&Range)E;pose proof writer_exceptions_checked as T.
assert(Member:List.In f Yaze)by(cbv[Yb2W Yaze List.map List.In]in*;tauto).
apply forallb_forall with(x:=f)in T;[|exact Member];unfold Yazf in T;rewrite Decl in T.
apply forallb_forall with(x:=strlit "heap_ptr")in T;[|left;reflexivity].
exists hp;split;[rewrite(Yazd _ _ _ T s t tag v C E);exact Ptr|exact Range].
Qed.
Lemma YjD9 {F} low lower f args b ls sh(s:state 64 F):List.In f Yb2W ->f<>strlit "mem_init" ->lookup_code Yi f args=Some(b,(ls,sh)) ->code s=Yi -> (lower<=clock s ->f=strlit "heap_release" ->forall w,FLOOKUP ls(strlit "m")=Some(ValWord w) ->low<=w2n w<=w2n Yy/\aligned 3 w) ->Ybdf(YPm low)lower b(set_locals ls s).
Proof.
intros In Init Lookup C Marks r t E Ok Threshold Range;pose proof Lookup as L;unfold lookup_code in L.
destruct(FLOOKUP Yi f)as[[ps[body rt]]|]eqn:D;[|discriminate].
destruct(_&&_)%bool in L;[injection L as<- _ _|discriminate].
pose proof(Yb2q body false(Yb2r f ps body rt In D)_ _ _ E)as Exits.
destruct r as[[| | | |v|tag val|ev]|];try contradiction;try discriminate Exits.
- cbn[Yb2W List.map List.In]in In;destruct In as[<-|[<-|[<-|[]]]];[contradiction| |].
+assert(A:FLOOKUP Yi(strlit "alloc")=Some([(strlit "n",One)],(Yh guestFn_alloc,One)))by(vm_compute;reflexivity).
destruct(Yeb _ _ _ _ _ _ _ _ A Lookup)as(n&_&Arg& ->).
destruct(YdX(set_locals ls s)t n v C Arg E)as(hp&P&Room&Fit&_&_&G).
destruct Range as(w&Ptr& (Below&Upper) &_);rewrite P in Ptr;injection Ptr as ->.
exists(Yab w n);split;[rewrite G,FLOOKUP_UPDATE;reflexivity|specialize(Room Upper);split;[lia|apply aligned_align]].
+destruct(Yeb _ _ _ _ _ _ _ _ Yafu Lookup)as(w&_&W& ->).
refine(YjD7 low(set_locals ls s)t w v W(Marks _ eq_refl w W)E).
pose proof(evaluate_clock _ _ _ _ E)as Bound;change(clock t<=clock s)in Bound;lia.
- exact(YjD8 low(set_locals ls s)t f ps body rt tag val In D C Range E).
Qed.
Section Floor.
Context {F:Type} (root:prog 64) (start:state 64 F) (low:N).
Definition YjDA lower:=forall p s args b ls sh w,reached root start p s ->Yb2l p args ->lower<=clock s ->QJ.entry_call s(strlit "heap_release")args b ls sh ->Ya(set_locals ls(dec_clock s))(strlit "m")w ->low<=w2n w<=w2n Yy/\aligned 3 w.
Definition YjDB lower:=forall k sh tail s,reached root start(DecCall k sh(strlit "heap_mark")[]tail)s ->lower<=clock s ->Ykg(YPm low)s.
Lemma YjDC lower:code start=Yi ->check_marks[]root=true ->YjDB(lower+1) ->YjDA lower.
Proof.
intros C Check Capt p s args b ls sh w Path Release Le Entry Word.
assert(Old:Yb2H root start(clock s)(ValWord w)).
{ destruct p;cbn[Yb2l]in Release;try contradiction;destruct Release as[-> ->].
- eapply Yb2T;eassumption.
- eapply Yb2U;eassumption. }
destruct Old as(st&k&mark_shape&tail&Earlier&Before&Ptr).
destruct(Capt _ _ _ _ Earlier ltac:(lia))as(hp&P&Bounds).
rewrite P in Ptr;injection Ptr as ->;exact Bounds.
Qed.
Theorem YjDD:code start=Yi ->check_marks[]root=true -> (forall lower,YjDA lower ->YjDB lower) ->YjDA 0.
Proof.
intros C Check Propagate.
assert(R:forall fuel lower,clock start<lower+fuel ->YjDA lower).
{ induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0).
intros lower Bound;destruct(N.eq_dec fuel 0)as[->|Pos].
- intros p s args b ls sh w Site Rel Le;pose proof(Yay _ _ _ _ Site);lia.
- apply(YjDC lower C Check);apply Propagate.
apply(IH(fuel-1)ltac:(lia) (lower+1));lia. }
apply(R(clock start+1)0);lia.
Qed.
Hypothesis Code:code start=Yi.
Hypothesis NoInit:forall p s args,reached root start p s ->YN p(strlit "mem_init")args ->False.
Lemma YjDE lower(Saved:YjDA lower)p s q u:reached root start p s ->Yb2v p s q u ->Ybdf(YPm low)lower q u.
Proof.
intros Site(f&args&ls&sh&In&Here& (vs&Args&L&Clock) & ->).
pose proof(YJ _ _ Code _ _ Site)as C;pose proof L as Lookup;rewrite C in Lookup.
refine(YjD9 low lower f vs q ls sh(dec_clock s)In _ Lookup C _).
- intros ->;exact(NoInit p s args Site Here).
- intros Low ->w M;refine(Saved p s args q ls sh w Site _ _ _ M).
+destruct p;exact Here.
+change(lower<=clock s-1)in Low;lia.
+exists vs;auto.
Qed.
Theorem YjDF observer:forallb(YaF observer writer_family)(functions guestAst)=true ->check_marks[]root=true ->Yg5 root=true ->Ykg(YPm low)start ->forall p s,reached root start p s ->observer p=true ->Ykg(YPm low)s.
Proof.
intros Table Marks Pure Init.
assert(Saved:YjDA 0).
{ apply(YjDD Code Marks);intros lower Old k sh tail s Site Bound.
exact(Ybdq root start lower(YPm low)Code(YjDE lower Old)heap_observer observer_table Init Pure _ _ Site ltac:(reflexivity)Bound). }
intros p s Site Mark;exact(Ybdq root start 0(YPm low)Code(YjDE 0 Saved)observer Table Init Pure p s Site Mark(N.le_0_l _)).
Qed.
End Floor.
Theorem YjDG {F} p(s t:state 64 F)low ret:code s=Yi ->check_marks[]p=true ->Yg5 p=true ->excludes_site YmI YmR p=true ->Ykg(YPm low)s ->evaluate(p,s)=(Some(panSem.Return ret),t) ->Ykg(YPm low)t.
Proof.
intros C Marks Pure No Init E.
assert(NoInit:forall q y args,reached p s q y ->YN q(strlit "mem_init")args ->False).
{ intros q y args Visit Here;destruct permanent_sponge_checks as(Closed&_).
pose proof(YaU _ _ Closed _ _ _ _ C No Visit)as Off.
destruct q;cbn[YN]in Here;try contradiction;destruct Here as[->_];discriminate Off. }
assert(Saved:YjDA p s low 0).
{ apply(YjDD p s low C Marks);intros lower Old key sh tail st Site Bound.
exact(Ybdq p s lower(YPm low)C(YjDE p s low C NoInit lower Old)heap_observer observer_table Init Pure _ _ Site eq_refl Bound). }
exact(Ybdn p s 0(YPm low)C(YjDE p s low C NoInit 0 Saved) (p,s)(reached_root _ _)Pure _ t E Logic.I(N.le_0_l _)Init).
Qed.
Theorem YjDH {F} p(s t:state 64 F)low r:code s=Yi ->check_marks[]p=true ->Yg5 p=true ->excludes_site YmI YmR p=true ->Ykg(YPm low)s ->evaluate(p,s)=(r,t) ->Yb2b r ->Ykg(YPm low)t.
Proof.
intros C Marks Pure No Init E Resume.
assert(NoInit:forall q y args,reached p s q y ->YN q(strlit "mem_init")args ->False).
{ intros q y args Visit Here;destruct permanent_sponge_checks as(Closed&_).
pose proof(YaU _ _ Closed _ _ _ _ C No Visit)as Off.
destruct q;cbn[YN]in Here;try contradiction;destruct Here as[->_];discriminate Off. }
assert(Saved:YjDA p s low 0).
{ apply(YjDD p s low C Marks);intros lower Old key sh tail st Site Bound.
exact(Ybdq p s lower(YPm low)C(YjDE p s low C NoInit lower Old)heap_observer observer_table Init Pure _ _ Site eq_refl Bound). }
exact(Ybdn p s 0(YPm low)C(YjDE p s low C NoInit 0 Saved) (p,s)(reached_root _ _)Pure _ t E Resume(N.le_0_l _)Init).
Qed.
End Qcqr.
Module Qcqs.
Import Qau.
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
Import QT Qan QbM QJ QN Qat Qae.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import Q5D QaM QcmF QcmD QaT QlS Qay QaE Qas Qau Qg7 Qad QccK Qaj Qab Q0s QaN Qv8.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Q8t QcqU QM8 Q9r QMK Qbs ReceiptHistoryRelocationStep ReceiptHistoryCoveredTransfer ReceiptHistoryCoveredDestroy Q1B QbnF QcqZ.
Local Abbreviation commit:=(Yh guestFn_modify_state_commit).
Local Abbreviation clear_storage:=(Yh guestFn_destroy_storage).
Local Abbreviation query:=(Yh guestFn_get_account_optional).
Import Qcqa Qcqb Qcqc Qcqd Qcqe Qcqg Qcqh Qcqi Qcqj Qcqk Qcql Qcqm Qcqn Qcqo Qcqp Qcqq Qcqr Qea QaI Qab.
Section Carry.
Variables(O:word 64->N->Prop)(ws:word 64)(item:table_instance).
Variables bs pl rows n bo arr tx log buf msg fence first:word 64.
Local Abbreviation Pk:=(Yoj O ws item bs pl rows n bo arr tx log buf msg fence first).
Local Abbreviation Key:=(Yuz bs tx msg fence first).
Local Abbreviation keep:=(fun s t:S=>history_relocation_step log s t bs tx msg fence first).
Hypothesis Layout:YqI O ws item bs pl rows n bo arr tx log buf fence first.
Hypothesis Early:w2n YG<=w2n ws.
Variable W:word 64->N->Prop.
Hypothesis Free:YKT O item bs arr tx msg W.
  Definition steady(a:word 64):=(exists b len,O b len/\w2n log+YP<=w2n b/\w2n(YD bs)+64<=w2n b/\YC b len a) /\ outside W a.
Definition carry(c u:S):=Pk u/\(forall k,Key c k ->Key u k) /\forall a,steady a ->memory u a=memory c a.
Lemma YjDI c:Pk c ->carry c c.
Proof. intro P;split;[exact P|split;[auto|reflexivity]]. Qed.
Lemma YjDJ c u t:Yx t=Yx u ->memaddrs t=memaddrs u ->be t=be u ->carry c u ->carry c t.
Proof.
intros D Dm B(P&K&Sy);split;[exact(YjAh O ws item bs pl rows n bo arr tx log buf msg fence first u t D Dm B P)|split].
- intros k Ck;exact(YQV bs tx log msg fence first u t k(YjC3 bs tx log msg fence first u t D Dm B)(K k Ck)).
- intros a A;rewrite<-(Sy a A);exact(f_equal(fun d=>fst d a)D).
Qed.
Lemma YjDK c u t:carry c u ->Pk t ->keep u t ->carry c t.
Proof.
intros(P&K&Sy)Pt Kt;split;[exact Pt|split;[intros k Ck;exact(YQV bs tx log msg fence first u t k Kt(K k Ck))|]].
intros a A;pose proof(Sy a A)as E;destruct A as((b&len&I&J&Bk&Cell) &_).
rewrite(proj2(Kt O(proj1(proj2 P)))b len I(conj J Bk)a Cell);exact E.
Qed.
Lemma YjDL c u hp a:carry c u ->Yn u hp ->steady a ->w2n bs+80<=w2n a/\w2n a+8<=w2n hp.
Proof.
intros((_&Own&_) &_)H((b&len&I&J&_&Cell) &_).
destruct Own as(hq&_&_&_&Hq&_&_&_&_&_&_&_&_&_&_&_&_&_&_&Fit).
pose proof(Ydf u hp hq H Hq)as E;subst hq;destruct(Fit b len I)as(_&_&End).
pose proof(proj1(proj2(proj2 Layout)))as Lg;unfold YC in Cell;lia.
Qed.
Theorem YjDM c u t hp:carry c u ->Yn u hp ->Ykg(YPm(w2n hp))t -> (forall k,List.In k(strlit "bs"::strlit "ts"::YVL) ->FLOOKUP(globals t)k=FLOOKUP(globals u)k) ->memaddrs t=memaddrs u ->be t=be u -> (forall a,w2n YG<=w2n a ->w2n a+8<=w2n hp ->outside W a ->memory t a=memory u a) ->carry c t.
Proof.
intros C H(stop&Stop&Span&Al)Names Dom Byte Write.
pose proof C as(P&K&Sy);split;[|split].
- exact(YjD6 O ws item bs pl rows n bo arr tx log buf msg fence first Layout W Free u t hp stop P H Stop Al Span Names Dom Byte Early Write).
- intros k Ck;exact(region_key O ws item bs pl rows n bo arr tx log buf msg fence first Layout W Free u t hp stop P H Stop Al Span Names Dom Byte Early Write k(K k Ck)).
- intros a A;rewrite<-(Sy a A);destruct(YjDL c u hp a C H A)as(Lo&Hi).
apply Write;[|exact Hi|exact(proj2 A)].
pose proof(proj1(proj2(proj2(proj2(proj2(proj2 Layout))))));lia.
Qed.
Lemma YjDN c u:carry c u ->exists hp,Yn u hp/\aligned 3 hp/\w2n hp<=w2n Yy.
Proof. intros((_& (hp&_&_&_&H&Al&Lim&_) &_) &_);exists hp;exact(conj H(conj Al Lim)). Qed.
  Lemma YeNP c u t a e dst:carry c u ->eval u a=Some(ValWord dst) ->(exists w,eval u e=Some(ValWord w)) ->evaluate(panLang.Store a e,u)=(None,t) ->(forall b,outside W b ->b<>dst) ->carry c t.
Proof.
intros C At(w&Val)Run Off;destruct(YjDN c u C)as(hp&H&Al&Lim).
pose proof(proj2(Ybm _ _ _ _ Run))as G.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
refine(YjDM c u t hp C H _ _ Dom Byte _).
- exists hp;split;[rewrite G;exact H|split;[lia|exact Al]].
- intros k _;now rewrite G.
- intros b _ _ Out;exact(proj2(proj2(YbQ u t a e dst w At Val Run))b(Off b Out)).
Qed.
End Carry.
End Qcqs.
Module Qcqt.
Import Qau.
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
Import QT QbM QJ QN QG.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import Q5D QaM QcmF QcmD QaT Qas Qau Qg7 Qkf QccK Qaj Qab Q0s Qaq.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Q8t QcqU QM8 Q9r QMK Qbs ReceiptHistoryRelocationStep ReceiptHistoryCoveredTransfer ReceiptHistoryCoveredDestroy Q1B QbnF QcqZ.
Local Abbreviation commit:=(Yh guestFn_modify_state_commit).
Local Abbreviation clear_storage:=(Yh guestFn_destroy_storage).
Local Abbreviation query:=(Yh guestFn_get_account_optional).
Import Qcqd Qcqh Qcqi QaM QaZ.
  Section Spine.
Variables(K:list mlstring)(leaf cut:prog 64->bool)(effect:funname->list(exp 64)->bool).
Fixpoint spine_target(p:prog 64):option(prog 64):=if cut p then Some p else match p with|Dec x _ _ b=>if free_name K x then spine_target b else None|Seq a b=>if keeps K leaf effect a then spine_target b else None|DecCall x _ f args b=>if effect f args then if free_name K x then spine_target b else None else None|_=>None end.
Context {F:Type}(root:prog 64)(start:state 64 F)(L:state 64 F->Prop).
Hypothesis coded:code start=Yi.
Hypothesis same:forall s t,Yx t=Yx s ->memaddrs t=memaddrs s ->be t=be s -> (forall k,List.In k K ->FLOOKUP(locals t)k=FLOOKUP(locals s)k) ->L s ->L t.
Hypothesis leaves:forall p s t,leaf p=true ->reached root start p s ->L s ->evaluate(p,s)=(None,t) ->L t.
Hypothesis effects:forall p u f args body ls rt v t,effect f args=true ->YN p f args ->reached root start p u ->L u ->QJ.entry_call u f args body ls rt ->evaluate(body,set_locals ls(dec_clock u))=(Some(panSem.Return v),t) ->L(set_locals(locals u)t).
Theorem YjDO p q:spine_target p=Some q ->forall s t,reached root start p s ->L s ->evaluate(p,s)=(None,t) ->exists u z,caller_path cut q u p s/\L u/\evaluate(q,u)=(None,z) /\ Yx t=Yx z/\memaddrs t=memaddrs z/\be t=be z.
Proof.
induction p;intros Check st fin At Init Run;cbn[spine_target]in Check;match type of Check with context[if cut ?x then _ else _]=>destruct(cut x)eqn:Stop end;try solve[injection Check as<-;exists st,fin;split;[now apply at_mark|repeat split;auto]];try discriminate Check.
- destruct(free_name K m)eqn:Free;[|discriminate Check].
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite ?fix_clock_evaluate in Run.
destruct(eval st e)as[val|]eqn:Read;[|discriminate Run];destruct(bool_decide _)eqn:Shape;[|discriminate Run].
apply bool_decide_spec in Shape.
change(set_locals _ st)with(set_var m val st)in Run.
destruct(evaluate(p,_))as[res w]eqn:B;injection Run as -> <-.
destruct(IHp Check(set_var m val st)w)as(u&z&Path&Lu&Ev&D); [eapply reached_child;[exact At|eapply dec_run;eassumption]|exact(YjBq K L same m val st Free Init)|exact B|].
exists u,z;split;[eapply after_dec;eauto|split;[exact Lu|split;[exact Ev|exact D]]].
- destruct(keeps K leaf effect p1)eqn:Keep;[|discriminate Check].
destruct(Ya2 _ _ _ _ Run)as(mid&A&B).
assert(Lm:L mid).
{ refine(YjBs K leaf effect root start L _ _ _ p1 Keep st mid _ Init A);first[eassumption|eapply reached_child;[exact At|apply seq_left_run]]. }
destruct(IHp2 Check mid fin)as(u&z&Path&Lu&Ev&D);[eapply reached_child;[exact At|exact(seq_right_run _ _ _ _ A)]|exact Lm|exact B|].
exists u,z;split;[eapply after_seq;eauto|auto].
- destruct(effect m0 l)eqn:Eff;[|discriminate Check];destruct(free_name K m)eqn:Free;[|discriminate Check].
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite ?fix_clock_evaluate in Run.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:Args;[|discriminate Run];destruct(lookup_code _ _ _)as[[body[ls rt]]|]eqn:Look;[|discriminate Run];destruct(clock st=?0)eqn:Tick;[discriminate Run|apply N.eqb_neq in Tick];rewrite fix_clock_evaluate in Run;destruct(evaluate(body,_))as[res u]eqn:B;destruct res as[res|];[|discriminate Run].
destruct res;try discriminate Run;destruct(_&&_)%bool eqn:Shapes;[|discriminate Run].
pose proof(ex_intro _ vs(conj Args(conj Look Tick)):QJ.entry_call st m0 l body ls rt)as Enter.
apply andb_true_iff in Shapes as(S1&S2);apply bool_decide_spec in S1,S2.
destruct(evaluate(p,_))as[res w]eqn:C;injection Run as -> <-.
destruct(IHp Check _ w(reached_child _ _ _ _ _ _ At(continuation_run _ _ _ _ _ _ _ _ _ _ _ Enter B S1 S2)) (YjBq K L same m v _ Free(effects(DecCall m s m0 l p)st m0 l body ls rt v u Eff(conj eq_refl eq_refl)At Init Enter B))C)as(x&z&Path&Lu&Ev&D).
exists x,z;split;[eapply after_bind;eauto|split;[exact Lu|split;[exact Ev|exact D]]].
Qed.
End Spine.
End Qcqt.
Module Qcqu.
Import Qau.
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
Import QZ QT Qag QU Qan QQ QbM Qac Qaf QJ QnN QN QG Qae.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import Q5D Qa5 Qa7 Qbg QkD QaM QcmF QcmD QaT QlS Qas Qau Qg7 QnN QccK Qaj Qab Q0s Qak QbA Qaq QT0 Qfe Qfj Qch QbI QgF QbH Qbp.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Q8t QcqU QM8 Q9r QMK Qbs ReceiptHistoryRelocationStep ReceiptHistoryCoveredTransfer ReceiptHistoryCoveredDestroy Q1B QbnF QcqZ QU.
Local Abbreviation commit:=(Yh guestFn_modify_state_commit).
Local Abbreviation clear_storage:=(Yh guestFn_destroy_storage).
Local Abbreviation query:=(Yh guestFn_get_account_optional).
Import Qcqa Qcqb Qcqc Qcqd Qcqe Qcqg Qcqh Qcqi Qcqj Qcqk Qcql Qcqm Qcqn Qcqo Qcqp Qcqq Qcqr Qcqs Qcqt Qea Qab QaN Qav QAP QY3 QOS QQz QTb QcHa QWQ QY1 QeL Qcr Qam Q06 QDW QVJ Qyy QaM Qkp.
  Definition YRl(p:prog 64):=match p with DecCall _ _ f args _|panLang.Call _ f args=>account_writer f args|_=>false end.
Definition late f:=outside_transaction f&&negb(bool_decide(f=strlit "process_withdrawals")).
Definition receipt_rows:prog 64:=Seq YtC YBu.
Definition fixed_names:=strlit "bo"::strlit "be"::strlit "bs"::strlit "ts"::YVL.
Definition sender_args(args:list(exp 64)):=match args with|[Var Local k;_]=>bool_decide(k=strlit "sender") |[panLang.Load One(Op asm.Add[Var Global k;panLang.Const w]);_]=>bool_decide(k=strlit "be") &&bool_decide(w=n2w 32) |_=>false end.
Definition YjDP f:=bool_decide(f=strlit "lst_new") ||bool_decide(f=strlit "encode_receipt").
Definition YZl(f:funname)(args:list(exp 64)):=if bool_decide(f=strlit "create_ether")then sender_args args else Y0q f|| (YUD f||YjDP f).
Definition YjDQ(w:word 64):=existsb(fun c=>bool_decide(w=(n2w c:word 64)))[0;8;16;48].
Definition YjDR(p:prog 64):=match p with|panLang.Store(Op asm.Add[Var Global k;panLang.Const w])(Op _ _)=>bool_decide(k=strlit "bo") &&YjDQ w|_=>false end.
Definition before_leaf p:=YjDR p||YdV8 p.
Definition YjDS(p:prog 64):=match p with|panLang.Call(Some(None,None))f args=>bool_decide(f=strlit "create_ether") &&sender_args args|_=>false end.
Definition Yfu p:=YtS p||YjDS p.
Definition YWD:=[strlit "sender";strlit "index";strlit "out"].
Example before_checks:forallb(YaF YRl late)(functions guestAst)=true/\ walk YWD YRl late before_leaf Yfu YZl(fun _ _=>false)Yb4=true/\ spine_target YWD before_leaf YtS YZl Yb4=Some receipt_rows/\ (forallb(YaF YtS late)(functions guestAst)=true/\ enclosing_on_spine YtS YtS late Yb4=Some receipt_rows/\ excludes_site YtS late YtC=true/\excludes_site YtS late YBu=true) /\ excludes_site YRl late YtC=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma YjDT(s u:S)q:code s=Yi ->reached Yb4 s q u ->YtS q=true ->q=receipt_rows.
Proof.
intros C At Mark;destruct before_checks as(_&_&_& (Closed&Where&A&B) &_).
destruct(Y5z YtS YtS late Closed _ _ Where s u q C At Mark)as(v&Path&Inside).
pose proof(YJ _ _ C _ _(cut_path_reaches _ _ _ _ _ Path))as Cv.
destruct(Ya5 _ _ _ _ Inside)as[(E&_)|(p&w&Edge&Next)];[exact(eq_sym E)|exfalso].
pose proof(YfB _ _ _ _ Cv Edge)as Cw;inversion Edge;subst.
- pose proof(YaU _ _ Closed _ _ _ _ Cw A Next);congruence.
- pose proof(YaU _ _ Closed _ _ _ _ Cw B Next);congruence.
Qed.
Definition YjDU f:=(Ydx f&&Yn6 f) &&negb(existsb(fun g=>bool_decide(f=g))(List.map strlit["state_fresh_tx";"process_transaction";"process_unchecked_system_transaction";"process_checked_system_transaction";"process_general_purpose_requests";"process_withdrawals"])).
Example before_names:forallb(fun k=>forallb(Qag.entry_ok k YjDU)(functions guestAst) &&keeps_key k YjDU Yb4&&keeps_key k YjDU(Yh guestFn_lst_new) &&keeps_key k YjDU(Yh guestFn_encode_receipt))fixed_names=true.
Proof. vm_compute;reflexivity. Qed.
Example before_allocators:forallb(fun p=>check_marks[]p&&Yg5 p&&excludes_site YmI YmR p) [Yh guestFn_lst_new;Yh guestFn_encode_receipt]=true.
Proof. vm_compute;reflexivity. Qed.
Example division_names:forallb(fun k=>forallb(Qag.entry_ok k YZF)(functions guestAst))(strlit "heap_ptr"::fixed_names)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma YjDV(p q:prog 64)(s t:S)r k:List.In k fixed_names ->code s=Yi ->List.In p[Yb4;Yh guestFn_lst_new;Yh guestFn_encode_receipt] -> (reached p s q t \/evaluate(p,s)=(r,t)) ->FLOOKUP(globals t)k=FLOOKUP(globals s)k.
Proof.
intros I C Which Run;pose proof before_names as All;rewrite List.forallb_forall in All.
pose proof(All k I)as A;repeat rewrite andb_true_iff in A;destruct A as(((Closed&A) &B) &E).
assert(Safe:keeps_key k YjDU p=true)by(destruct Which as[<-|[<-|[<-|[]]]];assumption).
destruct Run as[At|Run];[exact(proj2(Yai _ _ Closed p s q t C Safe At))|].
exact(Yap _ _ Closed(p,s)C Safe r t Run).
Qed.
Lemma loaded_word(u:S)e v p w:eval u(panLang.Load One e)=Some v ->eval u e=Some(ValWord p) ->memory u p=Word w ->v=ValWord w.
Proof.
intros V E M;cbn[eval]in V;rewrite E in V;cbn[ValWord mem_load mem_load_f is_wf_shape]in V.
destruct(classical_dec _)in V;[rewrite M in V;injection V as<-;reflexivity|discriminate V].
Qed.
Lemma op_word(u:S)o es v:eval u(Op o es)=Some v ->exists w,v=ValWord w.
Proof.
intro V;cbn[eval]in V;destruct(extra.OPT_MMAP _ _)as[vs|]in V;[|discriminate V].
destruct(list.EVERY _ _)in V;[|discriminate V];destruct(wordLang.word_op _ _)as[w|]in V;[|discriminate V].
injection V as<-;exists w;reflexivity.
Qed.
Section Before.
Variables(O:word 64->N->Prop)(ws:word 64)(item:table_instance).
Variables bs pl rows n bo arr tx log buf msg fence first:word 64.
Local Abbreviation Pk:=(Yoj O ws item bs pl rows n bo arr tx log buf msg fence first).
Local Abbreviation Key:=(Yuz bs tx msg fence first).
Hypothesis Layout:YqI O ws item bs pl rows n bo arr tx log buf fence first.
Hypothesis Early:w2n YG<=w2n ws.
Variables start caller:S.
Hypothesis M0:mapped start.
Hypothesis Base:base_addr start=n2w sourceBase.
Hypothesis Root:reached QG.entry_call start Yd4 caller.
Hypothesis Scratch:Yb6 caller Yc1 Yc0 YG.
Hypothesis Query:forall s key ret t,reached Yb4 caller query s ->Pk s ->Ya s(strlit "addr")key ->Key s key ->evaluate(query,s)=(Some(panSem.Return ret),t) ->Pk t/\history_relocation_step log s t bs tx msg fence first.
Variables(be0 rcs skey fee:word 64)(j:N).
  Definition Yy0(b:word 64)(len:N):=len=8/\ ((exists c,List.In c[0;8;16;48] /\b=(bo+n2w c)%w) \/exists h:bool,b=(rcs+n2w(16*j+(if h then 8 else 0)))%w).
Local Abbreviation Steady:=(steady O bs log Yy0).
Local Abbreviation Carry:=(carry O ws item bs pl rows n bo arr tx log buf msg fence first Yy0 caller).
Definition YjDW:=FLOOKUP(globals caller)(strlit "bo")=Some(ValWord bo) /\FLOOKUP(globals caller)(strlit "be")=Some(ValWord be0) /\ (Ya caller(strlit "sender")skey/\Key caller skey) /\Ya caller(strlit "index")(n2w j) /\ (Yl caller bo 32=Word rcs/\Steady(bo+n2w 32)%w) /\ (Yl caller be0 32=Word fee/\Steady(be0+n2w 32)%w/\Key caller fee).
Hypothesis Free:YKT O item bs arr tx msg Yy0.
Hypothesis Facts:YjDW.
Definition YGz(u:S):=Carry u/\forall k,List.In k YWD ->FLOOKUP(locals u)k=FLOOKUP(locals caller)k.
Lemma YjDX:mapped caller.
Proof. exact(path_mapped _ _ _ _ M0 Root). Qed.
Lemma YjDY p u:reached Yb4 caller p u ->mapped u/\ forall k,List.In k fixed_names ->FLOOKUP(globals u)k=FLOOKUP(globals caller)k.
Proof.
intro At;split;[exact(path_mapped _ _ _ _ YjDX At)|intros k I].
exact(YjDV Yb4 p caller u None k I(proj1 YjDX)(or_introl eq_refl)(or_introl At)).
Qed.
  Lemma sender_operand p u f args b ls rt:bool_decide(f=strlit "create_ether")=true ->sender_args args=true ->reached Yb4 caller p u ->YGz u ->QJ.entry_call u f args b ls rt ->Pk u/\exists key,Key u key/\Ya(set_locals ls(dec_clock u))(strlit "addr")key.
Proof.
intros Name Good At((P&K&Sy) &Loc)Enter;split;[exact P|].
apply bool_decide_spec in Name;subst f.
destruct(YjDY p u At)as(M&Names).
destruct Facts as(Bo&Be& (Sn&Ks) &_&_& (Fc&Fs&Kf)).
pose proof Enter as(vs&Args&_&_).
assert(Addr:exists key v2,Key u key/\vs=[ValWord key;v2]).
{ destruct args as[|e[|e2[|]]];try(exfalso;cbn in Good;repeat match type of Good with context[match ?x with _=>_ end]=>destruct x end;discriminate Good).
cbn[extra.OPT_MMAP]in Args;destruct(eval u e)as[v1|]eqn:E1;[|discriminate Args];destruct(eval u e2)as[v2|];[|discriminate Args].
injection Args as<-.
assert(V:v1=ValWord skey \/v1=ValWord fee).
{ unfold sender_args in Good;repeat match type of Good with context[match ?x with _=>_ end]=>destruct x;try discriminate Good end.
- apply bool_decide_spec in Good;subst;left.
cbn[eval lookup_kvar]in E1;unfold Ya in Sn;rewrite Loc,Sn in E1 by(cbn;tauto);injection E1 as<-;reflexivity.
- right;apply andb_true_iff in Good as(G1&G2);apply bool_decide_spec in G1,G2;subst.
refine(loaded_word u _ v1(be0+n2w 32)%w fee E1(YdJ u(strlit "be")be0 32 _)_).
+rewrite Names by(cbn;tauto);exact Be.
+rewrite(Sy _ Fs);exact Fc. }
destruct V as[->| ->];eexists _,v2;(split;[|reflexivity]);apply K;assumption. }
destruct Addr as(key&v2&Kk& ->);exists key;split;[exact Kk|].
destruct(Yoy u _ _ b ls rt _ _ _ _(proj1 M)(proj1(proj2 credit_decls))Enter Args)as(_& ->).
unfold Ya;change(FLOOKUP(FEMPTY|+(strlit "addr",ValWord key)|+(strlit "amount",v2))(strlit "addr")=Some(ValWord key)).
rewrite !FLOOKUP_UPDATE;reflexivity.
Qed.
Lemma YjDZ(s t:S):Yx t=Yx s ->memaddrs t=memaddrs s ->be t=be s -> (forall k,List.In k YWD ->FLOOKUP(locals t)k=FLOOKUP(locals s)k) ->YGz s ->YGz t.
Proof.
intros D Dm B Lo(C&L);split;[|intros k I;rewrite Lo by exact I;exact(L k I)].
exact(YjDJ O ws item bs pl rows n bo arr tx log buf msg fence first Yy0 caller s t D Dm B C).
Qed.
Lemma YjDa a e s t:before_leaf(panLang.Store a e)=true ->reached Yb4 caller(panLang.Store a e)s ->YGz s ->evaluate(panLang.Store a e,s)=(None,t) ->exists dst w,eval s a=Some(ValWord dst) /\eval s e=Some(ValWord w) /\Yy0 dst 8.
Proof.
intros Leaf At(C&L)Run;destruct(YjDY _ s At)as(M&Names).
destruct Facts as(Bo&_&_&Ix& (Rc&Rs) &_).
pose proof(eq_trans(Names _ ltac:(left;reflexivity))Bo)as Bu.
destruct(eval s a)as[va|]eqn:Ea.
2:{ exfalso;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite Ea in Run;discriminate Run. }
assert(Wa:exists dst,va=ValWord dst).
{ rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite Ea in Run.
repeat match type of Run with context[match ?x with _=>_ end]=>destruct x;try discriminate Run end;eexists;reflexivity. }
destruct Wa as(dst& ->);destruct(Yuq _ _ _ _ Run)as(v&Ev).
apply orb_true_iff in Leaf as[Leaf|Leaf].
- unfold YjDR in Leaf;repeat match type of Leaf with context[match ?x with _=>_ end]=>destruct x;try discriminate Leaf end.
apply andb_true_iff in Leaf as(G1&G2);apply bool_decide_spec in G1;subst.
unfold YjDQ in G2;apply existsb_exists in G2 as(c&Ic&G2);apply bool_decide_spec in G2;subst.
destruct(op_word s _ _ v Ev)as(w& ->);exists dst,w;split;[reflexivity|split;[exact Ev|split;[reflexivity|left;exists c;split;[exact Ic|]]]].
pose proof(eq_trans(eq_sym Ea)(YdJ s(strlit "bo")bo c Bu))as X;injection X as X;exact X.
- destruct(Yhpo caller s a e(proj1 YjDX)At Leaf)as(h& -> & ->).
assert(Member:List.In(YR6 h,YXi h)YdTc)by(destruct h;unfold YXi;cbn[YdTc List.In];auto).
destruct(YdTe caller s _ _ v(proj1 YjDX)At Member Ev)as(w& ->).
exists dst,w;split;[reflexivity|split;[exact Ev|split;[reflexivity|right;exists h]]].
assert(Is:Ya s(strlit "index")(n2w j))by(unfold Ya;rewrite L by(cbn;tauto);exact Ix).
destruct(Yhpn h s j dst Is Ea)as(bo' &rcs' &Bo' &Cell& ->).
rewrite Bu in Bo';injection Bo' as<-.
unfold Yl in Cell,Rc;rewrite(proj2(proj2 C)_ Rs),Rc in Cell;injection Cell as<-;reflexivity.
Qed.
Lemma YjDb p s t:before_leaf p=true ->reached Yb4 caller p s ->YGz s ->evaluate(p,s)=(None,t) ->YGz t.
Proof.
intros Leaf At(C&L)Run.
assert(Shape:exists a e,p=panLang.Store a e)by(destruct p;try discriminate Leaf;do 2 eexists;reflexivity);destruct Shape as(a&e& ->).
destruct(YjDa a e s t Leaf At(conj C L)Run)as(dst&w&Ea&Ev&Reg);split.
- refine(YeNP O ws item bs pl rows n bo arr tx log buf msg fence first Layout Early Yy0 Free caller s t a e dst C Ea(ex_intro _ w Ev)Run _).
intros b Out ->;specialize(Out dst 8 Reg);lia.
- intros k I;rewrite(proj1(Ybm _ _ _ _ Run));exact(L k I).
Qed.
  Lemma YjDc(u en t:S)hp:YGz u ->Yx en=Yx u ->memaddrs en=memaddrs u ->be en=be u ->Yn u hp ->Ykg(YPm(w2n hp))t -> (forall k,List.In k(strlit "bs"::strlit "ts"::YVL) ->FLOOKUP(globals t)k=FLOOKUP(globals en)k) ->memaddrs t=memaddrs en ->be t=be en ->(forall a,w2n YG<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory en a) ->YGz(set_locals(locals u)t).
Proof.
intros(C&L)D Dm B H Top Names Dt Bt Mem;split;[|exact L].
injection D as Dmem Dglob.
refine(YjDM O ws item bs pl rows n bo arr tx log buf msg fence first Layout Early Yy0 Free caller u(set_locals(locals u)t)hp C H Top _(eq_trans Dt Dm)(eq_trans Bt B)_).
- intros k I;change(FLOOKUP(globals t)k=FLOOKUP(globals u)k);rewrite Names by exact I;now rewrite Dglob.
- intros a Lo Hi _;change(memory t a=memory u a);rewrite Mem by assumption;now rewrite Dmem.
Qed.
Lemma YjDd p u f args b ls rt v t:YZl f args=true ->YN p f args ->reached Yb4 caller p u ->YGz u ->QJ.entry_call u f args b ls rt ->evaluate(b,set_locals ls(dec_clock u))=(Some(panSem.Return v),t) ->YGz(set_locals(locals u)t).
Proof.
intros Good Here At Inv Enter Run;destruct(YjDY p u At)as(M&Names);unfold YZl in Good.
destruct(evaluate_invariants _ _ _ _ Run)as(Dt&_&Bt&_).
destruct(YjDN O ws item bs pl rows n bo arr tx log buf msg fence first Yy0 caller u(proj1 Inv))as(hp&H&Al&Lim).
destruct(bool_decide(f=strlit "create_ether"))eqn:Create.
- destruct(sender_operand p u f args b ls rt Create Good At Inv Enter)as(P&key&K&A).
assert(Writer:account_writer f args=true)by(unfold account_writer;rewrite Create;reflexivity).
destruct(YjCy O ws item bs pl rows n bo arr tx log buf msg fence first Layout start caller M0 Base Root Query p u f args b ls rt Writer Here At Enter P key K A v t Run)as(_&Pt&Kt).
pose proof(YjCY bs tx log msg fence first u t ls Kt)as Ku.
split;[|exact(proj2 Inv)].
exact(YjDJ O ws item bs pl rows n bo arr tx log buf msg fence first Yy0 caller t(set_locals(locals u)t)eq_refl eq_refl eq_refl(YjDK O ws item bs pl rows n bo arr tx log buf msg fence first Yy0 caller u t(proj1 Inv)Pt Ku)).
- destruct(Y0q f)eqn:Reader.
{ destruct Enter as(vs&A&Look&Tick);rewrite(proj1 M)in Look.
pose proof(YdJR f Reader vs b ls rt Look(set_locals ls(dec_clock u))t _(proj1 M)Run)as Data.
exact(YjDZ u(set_locals(locals u)t)Data Dt Bt(fun _ _=>eq_refl)Inv). }
destruct(YUD f)eqn:Div.
{ unfold YUD in Div;apply bool_decide_spec in Div;subst f.
pose proof(YeP YdJS YZF division_has_no_guest_stores u _ _ _ _ _(proj1 M)Enter eq_refl)as Ex.
set(en:=set_locals ls(dec_clock u))in*.
assert(Mem:forall a,memory t a=memory u a).
{ intros a;refine(YhE b en a(proj1 M)_(b,en)(reached_root _ _)(checked_callee u _ _ _ _ _(proj1 M)Enter)_ t Run).
split;intros;exfalso;match goal with R:reached b en ?q ?st|- _=>pose proof(YaU _ _ division_has_no_guest_stores b en q st(proj1 M)Ex R)as Bad;discriminate Bad end. }
assert(Keys:forall k,List.In k(strlit "heap_ptr"::fixed_names) ->FLOOKUP(globals t)k=FLOOKUP(globals u)k).
{ intros k InK;pose proof division_names as G;rewrite List.forallb_forall in G;pose proof(G k InK)as Closed.
exact(Yap k YZF Closed(b,en)(proj1 M)(YBv k YZF Closed u _ _ _ _ _(proj1 M)Enter eq_refl)_ t Run). }
refine(YjDc u en t hp Inv eq_refl eq_refl eq_refl H _ _ Dt Bt _).
- exists hp;split;[rewrite Keys by(left;reflexivity);exact H|split;[lia|exact Al]].
- intros k I;apply Keys;right;right;right;exact I.
- intros a _ _;exact(Mem a). }
assert(Which:b=Yh guestFn_lst_new/\f=strlit "lst_new" \/b=Yh guestFn_encode_receipt/\f=strlit "encode_receipt").
{ change(YjDP f=true)in Good;unfold YjDP in Good;apply orb_true_iff in Good as[G|G];apply bool_decide_spec in G;subst f;[left|right];(split;[|reflexivity]).
- assert(Fn:FLOOKUP Yi(strlit "lst_new")=Some([(strlit "esz",One);(strlit "cap",One)],(Yh guestFn_lst_new,One)))by(vm_compute;reflexivity).
destruct Enter as(vs&_&Look&_);exact(Yak u _ _ _ _ _ _ _ _(proj1 M)Fn Look).
- assert(Fn:FLOOKUP Yi(strlit "encode_receipt")=Some([(strlit "tx_type",One);(strlit "succeeded",One);(strlit "cumulative_gas",One);(strlit "logs",One)],(Yh guestFn_encode_receipt,Comb[One;One])))by(vm_compute;reflexivity).
destruct Enter as(vs&_&Look&_);exact(Yak u _ _ _ _ _ _ _ _(proj1 M)Fn Look). }
set(en:=set_locals ls(dec_clock u))in*.
assert(Top:Ykg(YPm(w2n hp))t).
{ assert(Safe:(check_marks[]b&&Yg5 b&&excludes_site YmI YmR b)%bool=true).
{ pose proof before_allocators as X;rewrite List.forallb_forall in X;apply X;destruct Which as[(-> &_)|(-> &_)];cbn;auto. }
repeat rewrite andb_true_iff in Safe;destruct Safe as((A1&A2) &A3).
refine(YjDG b en t(w2n hp)_(proj1 M)A1 A2 A3 _ Run).
exists hp;split;[exact H|split;[lia|exact Al]]. }
refine(YjDc u en t hp Inv eq_refl eq_refl eq_refl H Top _ Dt Bt _).
+intros k I;refine(YjDV b b en t _ k(or_intror(or_intror I))(proj1 M)_(or_intror Run));destruct Which as[(-> &_)|(-> &_)];cbn;auto.
+intros a Lo Hi;destruct Which as[(-> & ->)|(-> & ->)].
*exact(YdJY en t hp _ a M H Lim Hi Run).
*refine(YdV1 en t hp _ _ _ _ M H Lim _ Run a Lo Hi).
refine(YdVK caller YjDX en _ Scratch).
eapply reached_child;[exact At|];destruct p;cbn[Qaq.YN]in Here;try contradiction;destruct Here as[-> ->];first[eapply called_run;exact Enter|eapply bound_run;exact Enter].
Qed.
  Definition YjDe(q:prog 64)(u:S):=Pk u/\forall f args b ls rt,account_writer f args=true ->YN q f args ->QJ.entry_call u f args b ls rt ->exists key,Key u key/\Ya(set_locals ls(dec_clock u))(strlit "addr")key.
Lemma YjDf:Pk caller ->YGz caller.
Proof. intro P;split;[exact(YjDI O ws item bs pl rows n bo arr tx log buf msg fence first Yy0 caller P)|reflexivity]. Qed.
Theorem YjDg cut:Pk caller ->evaluate(Yb4,caller)=(None,cut) ->exists z t,caller_path YtS receipt_rows z Yb4 caller/\YGz z/\evaluate(receipt_rows,z)=(None,t) /\ Yx cut=Yx t/\memaddrs cut=memaddrs t/\be cut=be t.
Proof.
intros P Run.
exact(YjDO YWD before_leaf YtS YZl Yb4 caller YGz YjDZ YjDb YjDd Yb4 receipt_rows(proj1(proj2(proj2 before_checks)))caller cut(reached_root _ _)(YjDf P)Run).
Qed.
Theorem YjDh cut:Pk caller ->evaluate(Yb4,caller)=(None,cut) -> (forall z,reached Yb4 caller receipt_rows z ->YGz z ->~stopped(fst(evaluate(receipt_rows,z))) ->forall q u,reached receipt_rows z q u ->YRl q=true ->YjDe q u) ->forall q u,reached Yb4 caller q u ->YRl q=true ->YjDe q u.
Proof.
intros P Run Rows q u.
destruct before_checks as(Closed&Walk&_).
refine(YjBv YWD YRl late before_leaf Yfu YZl(fun _ _=>false)Yb4 caller YGz YjDe(proj1 YjDX)Closed YjDZ YjDb YjDd _ _ Yb4 Walk caller q u(reached_root _ _)(YjBn _ _ _ Run)(YjDf P)).
- intros p u0 f args b ls rt v z Bad;discriminate Bad.
- intros p s Cut At Calm Inv q0 t0 In0 Mark;unfold Yfu in Cut;apply orb_true_iff in Cut as[Cut|Cut].
+pose proof(YjDT caller s p(proj1 YjDX)At Cut)as ->;exact(Rows s At Inv Calm q0 t0 In0 Mark).
+destruct(YjDY p s At)as(M&_).
assert(Shape:exists k f0 args0,p=panLang.Call k f0 args0)by(destruct p;try discriminate Cut;do 3 eexists;reflexivity).
destruct Shape as(k&f0&args0& ->).
destruct k as[[[?|][?|]]|];try discriminate Cut;cbn[YjDS]in Cut;apply andb_true_iff in Cut as(Name0&Good).
assert(Here:q0=panLang.Call(Some(None,None))f0 args0/\t0=s).
{ destruct(Ya5 _ _ _ _ In0)as[(E&F)|(x&w&Edge&Next)];[auto|exfalso].
inversion Edge;subst.
match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>pose proof(YeP YRl late Closed _ _ _ _ _ _(proj1 M)E ltac:(apply bool_decide_spec in Name0;subst f0;vm_compute;reflexivity))as Quiet end.
pose proof(YaU _ _ Closed _ _ _ _(proj1 M:code(set_locals _(dec_clock s))=Yi)Quiet Next);congruence. }
destruct Here as(-> & ->);split;[exact(proj1(proj1 Inv))|].
intros f args b ls rt Name[-> ->]Enter.
exact(proj2(sender_operand _ s f args b ls rt Name0 Good At Inv Enter)).
Qed.
End Before.
End Qcqu.
Module Qcqv.
Import Base Classical.
Import extra.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import asm.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QU QaB Qad QaP QaDY QS6 Qa6 QaN QZ Qae.
Import SourceSemantics Parameters.
Import QeL QJ SiteTracker QU QG QQ QN QT Qad Qae.
Import QaN QaI Qam QZ QgF Qag Qaa QaP QbY Qc7 QUo Qgn QaM Qab QXc Qbe QSH QQV QvY QaL QcR QaB Qtj QzO QaZ QbB.
Import QQz QdO Qdb.
Import QMl Q0z QY1.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
  Definition Yqq(a:word 64):=w2n Yy<=w2n a.
Lemma YjDi(a dst:word 64):Yqq a ->w2n dst<w2n Yy ->a<>dst.
Proof. unfold Yqq;intros H L Eq;subst a;lia. Qed.
Theorem YjDj {F}(s t:state 64 F)hp rv a:code s=Yi ->Yn s hp ->w2n hp<=w2n Yy ->evaluate(Yh guestFn_lst_new,s)=(Some(panSem.Return rv),t) ->Yqq a ->memory t a=memory s a.
Proof.
intros C Heap Limit Run High.
rewrite fresh_list_syntax in Run.
destruct(Ybj7 _ _ _ _ _ _ _ C Run)as(header&bytes&mid&last&Base&Room&Top1&Mem&Code&G&Arg&Tail& ->).
unfold Yn in Heap;rewrite Heap in Base;injection Base as<-.
change(Some[ValWord(n2w 24:word 64)]=Some[ValWord bytes])in Arg;injection Arg as<-.
specialize(Room Limit);change(w2n(n2w 24:word 64))with 24 in Room.
set(one:=set_var(strlit "l")(ValWord hp)(set_locals(locals s)mid))in*.
destruct(Ybj7 _ _ _ _ one last rv Code Tail)as(data&size&filled&done_&Pointer&Space&Top&Mem2&_&G2&Sizes&Stores& ->).
change(FLOOKUP(globals mid)(strlit "heap_ptr")=Some(ValWord data))in Pointer.
rewrite G,FLOOKUP_UPDATE in Pointer;injection Pointer as<-.
set(data:=Yab hp(n2w 24))in*.
set(two:=set_var(strlit "p")(ValWord data)(set_locals(locals one)filled))in*.
assert(Cap:exists cap,Ya s(strlit "cap")cap).
{ cbn[Ybj9 extra.OPT_MMAP eval]in Sizes.
unfold one in Sizes;cbn[set_var set_locals locals]in Sizes;rewrite !FLOOKUP_UPDATE in Sizes.
destruct(FLOOKUP(locals s)(strlit "esz"))as[[[w]| |]|]eqn:E;destruct(FLOOKUP(locals s)(strlit "cap"))as[[[v]| |]|]eqn:K;try discriminate Sizes;exists v;exact K. }
destruct Cap as(cap&Cap).
assert(V:Ya two(strlit "l")hp/\Ya two(strlit "p")data/\Ya two(strlit "cap")cap).
{ unfold two,one,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto. }
destruct V as(L&P&K).
change(evaluate(YcNS,two)=(Some(panSem.Return rv),done_))in Stores.
destruct(YaAT two two done_ _ _ _ _ rv eq_refl(YcNT two hp data cap L P K)Stores)as(_&_&W).
change(memory done_ a=memory s a);rewrite W.
assert(Off:forall off,off<24 ->a<>(hp+n2w off)%w).
{ intros off Lt;apply YjDi;[exact High|rewrite Yo by(pose proof(w2n_lt data);lia);lia]. }
cbn[written_value].
destruct(decide _)as[Eq|_];[exfalso;exact(Off 16 ltac:(lia)Eq)|].
destruct(decide _)as[Eq|_];[exfalso;exact(Off 8 ltac:(lia)Eq)|].
destruct(decide _)as[Eq|_];[exfalso;exact(Off 0 ltac:(lia)Eq)|].
change(memory filled a=memory s a);rewrite Mem2;change(memory mid a=memory s a);rewrite Mem;reflexivity.
Qed.
  Theorem YjDk {F}(s z t:state 64 F)l P key e rv value a:mapped s ->YDf s l P ->evaluate(Yh guestFn_lst_push,YML s l)=(Some(panSem.Return rv),z) ->let writer:=set_var key rv(set_locals(locals s)z)in eval writer e=Some(ValWord value) ->evaluate(Store(Var Local key)e,writer)=(None,t) ->Yqq a ->memory t a=memory s a.
Proof.
intros M(hp&data&n&cap&Heap& (B&Len&K) &Pos&Size&Header& (End&Limit) &_)Run writer Val Write High.
assert(Fit:16*cap<dimword 64)by(change(w2n Yy)with 2952790016 in Limit;change(dimword 64)with 18446744073709551616;lia).
assert(Protected:YcNG s l Yqq).
{ apply(YdUR s l data hp n cap Yqq M Heap Limit Fit Size B Len K).
- intros Spare b A[Eq|Eq];revert Eq;(apply YjDi;[exact A|]).
+rewrite Yo by(pose proof(w2n_lt hp);lia);lia.
+rewrite word_mul_n2w,Yo by(pose proof(w2n_lt hp);lia);lia.
- intros Full Span b A[(off&In&Eq)|(_&Over)].
+revert Eq;apply YjDi;[exact A|].
destruct In as[<-|[<-|[<-|[]]]];rewrite Yo by(pose proof(w2n_lt hp);lia);lia.
+unfold Yqq in A;lia. }
destruct(Protected z rv Run)as(slot& -> &Other).
destruct(Other a High)as(Away&Before).
destruct(YbQ writer t(Var Local key)e _ value(YaT _ _ _)Val Write)as(_&_&Keep).
rewrite(Keep a Away);exact Before.
Qed.
Theorem YjDl {F}(s t:state 64 F)bo l P a:mapped s ->FLOOKUP(globals s)(strlit "bo")=Some(ValWord bo) ->Yao s bo 40 l ->YDf s l P ->evaluate(YwE,s)=(None,t) ->Yqq a ->memory t a=memory s a.
Proof.
intros M Bo(Dom&Ptr)Live Run High.
destruct(Yhp _ _ _ _ _ _ _ Run)as(vs&pc&ls&rt&rv&z&u&Args&Look&Call&Tail& ->).
assert(Enter:QJ.entry_call s(strlit "lst_push")(Y2r false)pc ls rt).
{ exists vs;split;[exact Args|split;[exact Look|exact(YH1 _ _ _ _ _ _ _ Run)]]. }
destruct(Ya2 _ _ _ _ Tail)as(mid&Store&Step).
destruct(Yuq _ _ _ _ Store)as(v&Val).
destruct(Yg4 _ _ _ Val)as[w ->].
destruct(YdTq false s pc ls rt(proj1 M)Enter)as(actual&Operand& -> &Eq).
pose proof(YMY s _ _ _(YdJ s _ _ _ Bo)Dom Ptr)as Read.
change(eval s(Ybb(strlit "bo")(YS3 false))=Some(ValWord l))in Read;rewrite Operand in Read;injection Read as ->.
rewrite Eq in Call.
pose proof(YjDk s z mid l P(YJl false)(Y8L false)rv w a M Live Call Val Store High)as After.
destruct(YcZ _ _ _ _ Step)as(value&_& ->);exact After.
Qed.
Theorem YjDm {F}(s t:state 64 F)bo l(P:footprint):mapped s ->FLOOKUP(globals s)(strlit "bo")=Some(ValWord bo) ->P(bo+n2w 40)%w ->Yao s bo 40 l ->YDf s l P ->evaluate(YtC,s)=(None,t) ->forall a,Yqq a ->memory t a=memory s a.
Proof.
intros M Bo Cell Slot Live Run.
set(I:=fun u:state 64 F=>mapped u/\FLOOKUP(globals u)(strlit "bo")=Some(ValWord bo) /\ Yao u bo 40 l/\YDf u l P/\forall a,Yqq a ->memory u a=memory s a).
assert(Init:I s)by(exact(conj M(conj Bo(conj Slot(conj Live(fun _ _=>eq_refl)))))).
enough(Final:I t)by exact(proj2(proj2(proj2(proj2 Final)))).
refine(YbnV I _ YwE eq_refl _ _ s t Init Run).
- intros u Inv;exact Inv.
- intros u z(Mu&Bu&Su&V&Old)E;destruct(YfDO u z bo l P Mu Bu Su V E)as(New&Kept).
split;[exact(YI _ _ _ _ E Mu)|split].
+rewrite(Yap _ _(proj1 block_output_name_checked) (_,u) (proj1 Mu) (eq_refl:keeps_key(strlit "bo")Yn6 YwE=true)_ _ E);exact Bu.
+split;[split|split].
*rewrite(proj1(evaluate_invariants _ _ _ _ E));exact(proj1 Su).
*unfold Yl;rewrite Kept by exact Cell;exact(proj2 Su).
*exact New.
*intros a A;rewrite(YjDl u z bo l P a Mu Bu Su V E A);exact(Old a A).
Qed.
  Lemma YjDn {F}(P:state 64 F->Prop)g body:ordinary_with_bytes body=true ->(forall s,P s ->P(dec_clock s)) -> (forall s t,P s ->eval s g<>Some(ValWord(n2w 0)) ->evaluate(body,dec_clock s)=(None,t) ->P t) ->forall s t,P s ->evaluate(While g body,s)=(None,t) ->P t.
Proof.
intros Safe Tick Step s;remember(clock s)as fuel;revert s Heqfuel;induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0).
intros s ->t Inv Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
destruct(eval s g)as[[[w]| | ]|]eqn:G;try discriminate Run.
destruct(negb _)eqn:On in Run;[|injection Run as<-;exact Inv].
assert(Ne:eval s g<>Some(ValWord(n2w 0))).
{ rewrite G;intro Eq;injection Eq as ->;cbn in On;discriminate On. }
destruct(clock s=?0)eqn:Time in Run;[discriminate|apply N.eqb_neq in Time].
rewrite fix_clock_evaluate in Run;destruct(evaluate(body,dec_clock s))as[[r|]u]eqn:B in Run.
- pose proof(YfF body Safe _ _ _ B)as Ord;destruct r;try discriminate;contradiction.
- pose proof(evaluate_clock _ _ _ _ B)as C;change(clock u<=clock s-1)in C.
exact(IH(clock u)ltac:(lia)u eq_refl t(Step _ _ Inv Ne B)Run).
Qed.
  Theorem YjDo {F}(s t:state 64 F)data n:mapped s ->Ya s(strlit "stable_lp")data ->Ya s(strlit "i")(n2w 0) ->Ya s(strlit "nl")n ->w2n data+8*w2n n<=w2n Yy ->evaluate(YdJs,s)=(None,t) ->forall a,Yqq a ->memory t a=memory s a.
Proof.
intros M Ptr Zero Count Fit Run.
set(I:=fun u:state 64 F=>mapped u/\(exists i,Ya u(strlit "stable_lp")data/\Ya u(strlit "i")(n2w i) /\i<=w2n n) /\ Ya u(strlit "nl")n/\forall a,Yqq a ->memory u a=memory s a).
assert(Init:I s)by(split;[exact M|split;[exists 0;split;[exact Ptr|split;[exact Zero|lia]]|split;[exact Count|reflexivity]]]).
enough(Final:I t)by exact(proj2(proj2(proj2 Final))).
assert(Small:w2n Yy<dimword 64)by apply w2n_lt.
refine(YjDn I _ YdJr eq_refl(fun u H=>H)_ s t Init Run).
intros u z(Mu& (i&Pu&Iu&Le) &Nu&Old)Guard E.
assert(Lt:i<w2n n).
{ destruct(N.eq_dec i(w2n n))as[Eq|Ne];[exfalso|lia].
apply Guard;cbn[eval];rewrite Iu,Nu;cbn[ValWord word_cmp].
rewrite Eq,n2w_w2n;destruct(n<n)%w eqn:Q;[exfalso;exact(WORD_LESS_REFL n Q)|reflexivity]. }
change(I(dec_clock u))with(I u)in*;destruct(Ya2 _ _ _ _ E)as(mid&Put&Step);destruct(YcZ _ _ _ _ Step)as(v&Next& ->).
destruct(Yuq _ _ _ _ Put)as(w&Val);destruct(Yg4 _ _ _ Val)as[w0 ->].
pose proof(proj1(Ybm _ _ _ _ Put))as Loc.
assert(Im:Ya mid(strlit "i")(n2w i))by(unfold Ya;rewrite Loc;exact Iu).
assert(v=ValWord(n2w(i+1)))as ->.
{ pose proof(Ybg mid(strlit "i")(n2w i)(n2w 1)Im)as Ev.
change(eval mid(increment(strlit "i")(n2w 1))=Some v)in Next;rewrite Ev in Next;injection Next as<-.
now rewrite word_add_n2w. }
split;[exact(YI _ _ _ _ E Mu)|split;[|split]].
- exists(i+1);split;[apply Yat;[discriminate|unfold Ya;rewrite Loc;exact Pu]|split;[apply YaT|lia]].
- apply Yat;[discriminate|unfold Ya;rewrite Loc;exact Nu].
- intros a A;change(memory mid a=memory s a);rewrite<-(Old a A).
refine(proj2(proj2(YbQ(dec_clock u)mid _ _(data+n2w(i*8))%w w0(YdJu(dec_clock u)_ data i Pu Iu)Val Put))a _).
apply YjDi;[exact A|rewrite Yo by lia;lia].
Qed.
End Qcqv.
Module Qcqw.
Import Qau.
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
Import QT Qag QU QQ QbM Qac Qai QJ QnN QN QG Qae.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import Q5D QkD QaM QcmF QcmD QaT QlS Qas Qau Qg7 Qad QnN QccK Qaj Qab Q0s Qi7.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Q8t QcqU QM8 Q9r QMK Qbs Qaa ReceiptHistoryRelocationStep ReceiptHistoryCoveredTransfer ReceiptHistoryCoveredDestroy Q1B QbnF QEd QcqZ QU.
Local Abbreviation commit:=(Yh guestFn_modify_state_commit).
Local Abbreviation clear_storage:=(Yh guestFn_destroy_storage).
Local Abbreviation query:=(Yh guestFn_get_account_optional).
Import Qcqa Qcqb Qcqc Qcqd Qcqe Qcqg Qcqh Qcqi Qcqj Qcqk Qcql Qcqm Qcqn Qbc Q2h Qagb Qbs Qad QCO QlD QbM QkD.
Local Abbreviation get_account:=(Yh guestFn_get_account).
Local Abbreviation create:=(Yh guestFn_create_ether).
Local Abbreviation clear_account:=(Yh guestFn_clear_account_preserving_balance).
Local Abbreviation copy_body:=(Yh guestFn_acct_copy).
Import Qcqo.
  Definition YjDp(c:S)(a:word 64):=w2n Yy<=w2n a/\exists sp,FLOOKUP(globals c)(strlit "scratch_ptr")=Some(ValWord sp) /\w2n sp<=w2n a.
Definition held(c u:S):=FLOOKUP(globals u)(strlit "scratch_ptr")=FLOOKUP(globals c)(strlit "scratch_ptr") /\ forall a,YjDp c a ->memory u a=memory c a.
Lemma YjDq c:held c c.
Proof. split;reflexivity. Qed.
Lemma YjDr c u a:held c u ->YjDp c a ->YjDp u a.
Proof. intros(E&_)(Hi&sp&P&L);split;[exact Hi|exists sp;split;[rewrite E;exact P|exact L]]. Qed.
Lemma YjDs c u t:held c u ->held u t ->held c t.
Proof.
intros A B;split;[exact(eq_trans(proj1 B)(proj1 A))|intros a L].
exact(eq_trans(proj2 B a(YjDr c u a A L))(proj2 A a L)).
Qed.
Lemma held_data c u t:Yx t=Yx u ->held c u ->held c t.
Proof.
intros D(E&K);split;[exact(eq_trans(f_equal(fun d=>FLOOKUP(snd d)(strlit "scratch_ptr"))D)E)|].
intros a L;exact(eq_trans(f_equal(fun d=>fst d a)D)(K a L)).
Qed.
Lemma YjDt u ls t:held(set_locals ls(dec_clock u))t ->held u t.
Proof. exact(fun H=>H). Qed.
  Definition YjDu f:=existsb(fun g=>bool_decide(f=g))(List.map strlit["acct_copy";"acct_is_empty";"alloc";"destroy_account";"destroy_storage";"htab_del";"htab_find_leaf";"htab_first_diff";"htab_get";
"htab_grow";"htab_item";"htab_new_internal";"htab_new_leaf";"htab_new_node";"htab_set";"jdel";"jset";"memcpy";"memeq";
"modify_state_commit";"set_account";"sk_make";"trap_with";"u256_is_zero"]).
Example quiet_scratch_checks:forallb(Qag.entry_ok(strlit "scratch_ptr")YjDu)(functions guestAst)=true/\ keeps_key(strlit "scratch_ptr")YjDu commit=true/\keeps_key(strlit "scratch_ptr")YjDu clear_storage=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma YjDv(p:prog 64)(s t:S)r:keeps_key(strlit "scratch_ptr")YjDu p=true ->code s=Yi ->evaluate(p,s)=(r,t) ->FLOOKUP(globals t)(strlit "scratch_ptr")=FLOOKUP(globals s)(strlit "scratch_ptr").
Proof. intros K C Run;exact(Yap(strlit "scratch_ptr")YjDu(proj1 quiet_scratch_checks)(p,s)C K r t Run). Qed.
Import QSp QQM QaD Qax QaN QdM QbJ Qaan.
Section Held.
Variables(O:word 64->N->Prop)(ws:word 64)(item:table_instance).
Variables bs pl rows n bo arr tx log buf msg fence first:word 64.
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Local Abbreviation Pk:=(Yoj O ws item bs pl rows n bo arr tx log buf msg fence first).
Local Abbreviation Key:=(Yuz bs tx msg fence first).
Local Abbreviation Inv:=(inv O ws item bs pl rows n bo arr tx log buf msg fence first).
Local Abbreviation Rule:=(rule O ws item bs pl rows n bo arr tx log buf msg fence first).
Local Abbreviation keep:=(fun s t:S=>history_relocation_step log s t bs tx msg fence first).
Hypothesis Layout:YqI O ws item bs pl rows n bo arr tx log buf fence first.
Variables start caller:S.
Hypothesis M0:mapped start.
Hypothesis Base:base_addr start=n2w sourceBase.
Hypothesis Query:forall s key ret t,reached Yb4 caller query s ->Pk s ->Ya s(strlit "addr")key ->Key s key ->evaluate(query,s)=(Some(panSem.Return ret),t) ->Pk t/\keep s t.
Local Abbreviation YyB:=(YyB start caller).
Hypothesis Digest:Yiq start(strlit "empty_code_hash").
  Hypothesis Getter:forall s key ret t,YyB get_account s ->Pk s ->Ya s(strlit "addr")key ->Key s key ->evaluate(get_account,s)=(Some(panSem.Return ret),t) ->held s t.
Lemma YjDw(s t:S)key ret:mapped s ->Pk s ->Key s key ->Ya s(strlit "addr")key ->evaluate(commit,s)=(Some(panSem.Return ret),t) ->held s t.
Proof.
intros M P K A Run;pose proof P as((RM&Ix&Fl&Lk) &_& (J&Cap&Sk) &_);pose proof Layout as(Order&_&L1&L2&_).
split;[exact(YjDv commit s t _(proj1(proj2 quiet_scratch_checks))(proj1 M)Run)|intros a(Hi&_)].
assert(Kind:Yos tx key \/YhQ s bs tx msg fence first key).
{ pose proof RM as(_&_&_&_&_&_&_&BT&_).
destruct K as[[L|H]|R];[left;left;lia|left;right;exact H|now right]. }
destruct(Ygxp s t bs pl rows n bo arr tx log builder msg fence first ret key M RM Ix Fl Lk Order Sk L1 L2 J Cap A Kind Run)as(_&_&_&_&_&High&_);exact(High a Hi).
Qed.
Lemma YjDx(s t:S)ret:mapped s ->Pk s ->evaluate(clear_storage,s)=(Some(panSem.Return ret),t) ->held s t.
Proof.
intros M P Run;pose proof P as((RM&Ix&Fl&Lk) &_& (J&Cap&Sk) &_);pose proof Layout as(Order&_&L1&L2&_).
split;[exact(YjDv clear_storage s t _(proj2(proj2 quiet_scratch_checks))(proj1 M)Run)|intros a(Hi&_)].
destruct(Ygxn s t bs pl rows n bo arr tx log builder msg fence first ret M RM Ix Fl Lk Order Sk L1 L2 J Cap Run)as(_&_&_&_&High&_);exact(High a Hi).
Qed.
Local Abbreviation Copied:=Qcqo.YjCp.
Lemma YjDy(s x t:S)hp top key:Yx t=Yx x ->memaddrs t=memaddrs x ->be t=be x -> (forall k,List.In k[strlit "addr";strlit "a"] ->FLOOKUP(locals t)k=FLOOKUP(locals x)k) ->Copied s hp top key x/\held s x ->Copied s hp top key t/\held s t.
Proof.
intros D Dm B Loc((H&Names&A1&A2) &Hx);split;[|exact(held_data s x t D Hx)].
pose proof(f_equal fst D:memory t=memory x)as Mem;pose proof(f_equal snd D:globals t=globals x)as G.
split;[|split;[rewrite G;exact Names|split;unfold Ya;rewrite Loc by(cbn;auto);assumption]].
destruct H as[H1 H2 H3 H4 H5 H6 H7 H8 H9];constructor;unfold Yn in*;rewrite ?G,?Mem,?Dm,?B;assumption.
Qed.
  Lemma copy_store(s x t:S)hp top key off e size:Copied s hp top key x/\held s x ->w2n hp+56<=w2n Yy ->off+size<=56 -> (forall v,eval x e=Some v ->8*N.of_nat(List.length(flatten v))<=size) ->evaluate(panLang.Store(Op asm.Add[Var Local(strlit "a");panLang.Const(n2w off)])e,x)=(None,t) ->Copied s hp top key t/\held s t.
Proof.
intros((H&Names&A1&A2) &Hx)Room Span Width Run.
pose proof(w2n_lt Yy)as Small.
assert(Dst:w2n(hp+n2w off)%w=w2n hp+off)by(rewrite Yo;[reflexivity|lia]).
destruct(YNp _ e x t None(hp+n2w off)%w size(Ybg x _ hp(n2w off)A2)ltac:(rewrite Dst;lia)Width Run)as(G&Mem).
pose proof(proj1(Ybm _ _ _ _ Run))as Lo.
destruct(evaluate_invariants _ _ _ _ Run)as(Dm&_&B&_).
split;[|refine(YjDs s x t Hx _);split;[now rewrite G|intros a(Hi&_);apply Mem;unfold YmA;rewrite Dst;lia]].
split;[|split;[rewrite G;exact Names|unfold Ya;rewrite Lo;exact(conj A1 A2)]].
destruct H as[H1 H2 H3 H4 H5 H6 H7 H8 H9];constructor;unfold Yn in*;rewrite ?G,?Dm,?B;try assumption.
intros y Low;rewrite<-(H9 y Low);apply Mem;unfold YmA;rewrite Dst;lia.
Qed.
Lemma YjDz(s u:S)key:mapped s ->Pk s ->Ya s(strlit "addr")key ->evaluate(Y02,s)=(None,u) ->exists hp top,w2n hp+56<=w2n Yy/\Copied s hp top key u/\held s u.
Proof.
intros M P A Run;pose proof P as((RM&_) &_);destruct RM as(hp&old&fresh&warm&Ptr&Al&Lim&_).
destruct(proj2(YjCf _ _ _ _ _ _ Run)eq_refl)as(b&ls&rt&v&w&Enter&Ev&Eu).
destruct(Y5B s _ _ b ls rt _ _ _(proj1 M)Enter(proj1 credit_decls))as(-> &_).
destruct(YdTx(set_locals ls(dec_clock s))w hp v M Ptr Lim Ev)as(-> &Span&G&Mem).
destruct(evaluate_invariants _ _ _ _ Ev)as(Dm&_&B&_).
assert(Gu:globals u=globals s|+(strlit "heap_ptr",ValWord(Yab hp(n2w 56))))by(subst u;exact G).
assert(Other:forall k,k<>strlit "heap_ptr" ->FLOOKUP(globals u)k=FLOOKUP(globals s)k).
{ intros k Ne;rewrite Gu,FLOOKUP_UPDATE;destruct(decide _)as[E|_];[contradiction(Ne(eq_sym E))|reflexivity]. }
exists hp,(Yab hp(n2w 56));split;[lia|split;[split;[|split;[|split]]|split]].
- constructor.
+exact Ptr.
+unfold Yn;rewrite Gu,FLOOKUP_UPDATE;destruct(decide _)as[_|N0];[reflexivity|contradiction(N0 eq_refl)].
+exact(Ymf hp(n2w 56)).
+lia.
+apply Other;discriminate.
+apply Other;discriminate.
+subst u;exact Dm.
+subst u;exact B.
+intros y Low;subst u;exact(Mem y(or_introl Low)).
- intros k I;apply Other;cbn in I;intros ->;repeat destruct I as[I|I];try discriminate I;exact I.
- subst u;unfold Ya in*;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[E|_];[discriminate E|exact A].
- subst u;unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|N0];[reflexivity|contradiction(N0 eq_refl)].
- apply Other;discriminate.
- intros a(Hi&_);subst u;apply(Mem a);right;lia.
Qed.
Lemma YjE0(s x z:S)hp top key v:mapped x ->Pk s ->Key s key ->Copied s hp top key x/\held s x ->evaluate(YxN,x)=(Some(panSem.Return v),z) ->held s z.
Proof.
intros Mx P K((H&Names&A1&A2) &Hx)Run.
destruct(YjCT O ws item bs pl rows n bo arr tx log buf msg fence first Layout s x hp top P H Names)as(Px&Kx).
pose proof(YQV bs tx log msg fence first s x key Kx K)as Kk.
destruct(YaE(panLang.Call(Some(None,None))(strlit "modify_state_commit")[Var Local(strlit "addr");Var Local(strlit "a")]) (panLang.Return(panLang.Const(n2w 0)))x z v eq_refl Run)as(y&E&Last).
destruct(YjCg _ _ _ _ _ E(fun B=>B))as(_&b&ls&rt&w1&y1&Enter&Evb& ->).
destruct(YjCG x _[Var Local(strlit "addr");Var Local(strlit "a")]b ls rt commit key _(proj1 Mx)(proj2(proj2(proj2(proj2 account_decls))))ltac:(right;exists(strlit "a");split;[reflexivity|split;[intro E1;discriminate E1|reflexivity]])eq_refl A1 Enter)as(-> &Ae&_).
pose proof(YjDw _ y1 key w1(YjCK x ls Mx)(YjCI O ws item bs pl rows n bo arr tx log buf msg fence first x ls Px) (YjCJ bs tx log msg fence first x ls key Kk)Ae Evb)as H1.
rewrite evaluate_eqn in Last;cbn[evaluate_body eval]in Last;destruct(_<=?_);[|discriminate Last];injection Last as _<-.
exact(YjDs s x _ Hx(held_data x y1 _ eq_refl H1)).
Qed.
Example create_shape:create=DecCall(strlit "a")One(strlit "get_account")[Var Local(strlit "addr")]Yd36/\ Yd36=Seq Y02 YXS.
Proof. vm_compute;split;reflexivity. Qed.
Definition YjE1:=Seq(panLang.Store(Op asm.Add[Var Local(strlit "a");panLang.Const(n2w 0)])(panLang.Const(n2w 0))) (Seq(panLang.Store(Op asm.Add[Var Local(strlit "a");panLang.Const(n2w 48)])(Var Global(strlit "empty_code_hash")))YxN).
Definition YjE2:=DecCall(strlit "a")One(strlit "get_account")[Var Local(strlit "addr")](Seq Y02 YjE1).
Example clear_shape:clear_account=Seq(panLang.Call(Some(None,None))(strlit "destroy_storage")[Var Local(strlit "addr")])YjE2.
Proof. vm_compute;reflexivity. Qed.
Definition create_tail:=YXS.
Example create_tail_shape:exists args,YXS=DecCall(strlit "nb")(Comb[One;One;One;One])(strlit "u256_add")args(Seq(panLang.Store(Op asm.Add[Var Local(strlit "a");panLang.Const(n2w 8)])(Var Local(strlit "nb")))YxN).
Proof. eexists;vm_compute;reflexivity. Qed.
Lemma YjE3(s x z:S)hp top key v:mapped x ->Pk s ->Key s key ->w2n hp+56<=w2n Yy ->Copied s hp top key x/\held s x ->evaluate(YXS,x)=(Some(panSem.Return v),z) ->held s z.
Proof.
intros Mx P K Room C Run;destruct create_tail_shape as(args&Shape);rewrite Shape in Run.
destruct(Ybc _ _ _ _ _ _ _ _ Run)as(vs&b&ls&rt&nb&y&w&Args&Look&Add&Rest& ->).
pose proof(YUI _ _ _ _ _ x _ _ _ _ _ _ _ _ Run Args Look Add)as Wide.
rewrite(proj1 Mx)in Look.
pose proof(Yb3 8(strlit "u256_add")ltac:(vm_compute;reflexivity)vs b ls rt Look _ _ _(proj1 Mx:code(set_locals ls(dec_clock x))=Yi)Add)as D.
destruct(evaluate_invariants _ _ _ _ Add)as(Dm&_&B&_).
set(e:=set_var(strlit "nb")nb(set_locals(locals x)y))in*.
assert(Ce:Copied s hp top key e/\held s e).
{ refine(YjDy s x e hp top key D Dm B _ C).
intros k I;unfold e;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[E|_];[|reflexivity].
exfalso;subst k;cbn in I;repeat destruct I as[I|I];try discriminate I;exact I. }
assert(Me:mapped e)by(split;[exact(eq_trans(evaluate_code_invariant _ _ _ _ Add)(proj1 Mx))|exact(eq_trans Dm(proj2 Mx))]).
destruct((fun G0=>YaE _ _ e w v G0 Rest)eq_refl)as(m&Store&Last).
assert(Cm:Copied s hp top key m/\held s m).
{ refine(copy_store s e m hp top key 8 _ 32 Ce Room ltac:(lia)_ Store).
intros w0 Ev;unfold e in Ev;cbn[eval lookup_kvar set_var set_locals locals]in Ev;rewrite FLOOKUP_UPDATE in Ev.
destruct(decide _)as[_|N0]in Ev;[|contradiction(N0 eq_refl)];injection Ev as<-.
pose proof(length_flatten_eq_size_of_shape nb ltac:(rewrite Wide;reflexivity))as Size.
rewrite list.LENGTH_length in Size;rewrite Size,Wide;vm_compute;discriminate. }
pose proof(YjE0 s m w hp top key v(YI _ _ _ _ Store Me)P K Cm Last)as Hw.
exact(held_data s w _ eq_refl Hw).
Qed.
Lemma YjE4(s x z:S)hp top key v:mapped x ->Yiq x(strlit "empty_code_hash") ->Pk s ->Key s key ->w2n hp+56<=w2n Yy ->Copied s hp top key x/\held s x ->evaluate(YjE1,x)=(Some(panSem.Return v),z) ->held s z.
Proof.
intros Mx(h&Hash)P K Room C Run;unfold YjE1 in Run.
destruct((fun G0=>YaE _ _ x z v G0 Run)eq_refl)as(y&One0&Run1).
destruct((fun G0=>YaE _ _ y z v G0 Run1)eq_refl)as(m&Two&Last).
assert(Cy:Copied s hp top key y/\held s y).
{ refine(copy_store s x y hp top key 0 _ 8 C Room ltac:(lia)_ One0);intros w0 Ev;injection Ev as<-;vm_compute;discriminate. }
assert(Cm:Copied s hp top key m/\held s m).
{ refine(copy_store s y m hp top key 48 _ 8 Cy Room ltac:(lia)_ Two);intros w0 Ev.
change(FLOOKUP(globals y)(strlit "empty_code_hash")=Some w0)in Ev.
rewrite(proj2(Ybm _ _ _ _ One0)),Hash in Ev;injection Ev as<-;vm_compute;discriminate. }
exact(YjE0 s m z hp top key v(YI _ _ _ _ Two(YI _ _ _ _ One0 Mx))P K Cm Last).
Qed.
  Lemma YjE5(tail:prog 64)(en z:S)key v:YyB(DecCall(strlit "a")One(strlit "get_account")[Var Local(strlit "addr")](Seq Y02 tail))en ->Pk en ->Key en key ->Ya en(strlit "addr")key -> (forall s x w hp top rv,mapped x ->Yiq x(strlit "empty_code_hash") ->Pk s ->Key s key ->w2n hp+56<=w2n Yy ->Copied s hp top key x/\held s x ->evaluate(tail,x)=(Some(panSem.Return rv),w) ->held s w) ->evaluate(DecCall(strlit "a")One(strlit "get_account")[Var Local(strlit "addr")](Seq Y02 tail),en)=(Some(panSem.Return v),z) ->held en z.
Proof.
intros At P K A Tail Run;pose proof(Qcqo.YjCm start caller M0 _ _ At)as M.
pose proof Run as Run0;destruct(Ybc _ _ _ _ _ _ _ _ Run)as(vs&b&ls&rt&a&y&w&Args&Look&Get&Rest& ->).
pose proof(YUI _ _ _ _ _ en _ _ _ _ _ _ _ _ Run0 Args Look Get)as Wide.
assert(Tick:clock en<>0).
{ intro Z;rewrite evaluate_eqn in Run0;cbn[evaluate_body]in Run0;rewrite Args,Look,Z in Run0;discriminate Run0. }
pose proof(ex_intro _ vs(conj Args(conj Look Tick)):QJ.entry_call en(strlit "get_account")[Var Local(strlit "addr")]b ls rt)as Enter.
destruct(YjCG en _[Var Local(strlit "addr")]b ls rt get_account key _(proj1 M)(proj2(proj2(proj2 lookup_decls)))ltac:(left;split;reflexivity)eq_refl A Enter)as(-> &Ae&_).
pose proof(YjCI O ws item bs pl rows n bo arr tx log buf msg fence first en ls P)as Pe.
pose proof(YjCJ bs tx log msg fence first en ls key K)as Ke.
assert(AtG:YyB get_account(set_locals ls(dec_clock en))).
{ refine(Qcqo.YjCl start caller _ _ _ _ At _);eapply reached_child;[apply reached_root|exact(bound_run _ _ _ _ _ _ _ _ _ Enter)]. }
pose proof(Getter _ key a y AtG Pe Ae Ke Get)as Hg.
destruct(YjCo O ws item bs pl rows n bo arr tx log buf msg fence first Layout start caller M0 Base Query _ key AtG Pe Ke Ae a y Get)as(_&Py&Ky).
set(s:=set_var(strlit "a")a(set_locals(locals en)y))in*.
assert(Ms:mapped s)by exact(YI _ _ _ _ Get M).
assert(Ps:Pk s)by exact(YjAh O ws item bs pl rows n bo arr tx log buf msg fence first y s eq_refl eq_refl eq_refl Py).
assert(Ks:Key s key).
{ refine(YQV bs tx log msg fence first en s key _ K).
exact(YjCS bs tx log msg fence first en y _(YjCY bs tx log msg fence first en y ls Ky)). }
assert(As:Ya s(strlit "addr")key).
{ unfold s,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[E|_];[discriminate E|exact A]. }
destruct((fun G0=>YaE _ _ s w v G0 Rest)eq_refl)as(x&Copy&Last).
destruct(YjDz s x key Ms Ps As Copy)as(hp&top&Room&C).
assert(Dx:Yiq x(strlit "empty_code_hash")).
{ pose proof(YrS _ _ _ _ _(proj2 At)Digest)as G0.
refine(YtR _ s x _ _ _ Copy);refine(YtR _ _ _ _ _ _ Get);exact G0. }
pose proof(Tail s x w hp top v(YI _ _ _ _ Copy Ms)Dx Ps Ks Room C Last)as Hw.
refine(YjDs en y _ Hg _);exact(held_data s w _ eq_refl Hw).
Qed.
Theorem YjE6(en z:S)key v:YyB create en ->Pk en ->Key en key ->Ya en(strlit "addr")key ->evaluate(create,en)=(Some(panSem.Return v),z) ->held en z.
Proof.
rewrite(proj1 create_shape),(proj2 create_shape);intros At P K A Run.
exact(YjE5 YXS en z key v At P K A(fun s x w hp top rv Mx _ Ps Ks Room C R=>YjE3 s x w hp top key rv Mx Ps Ks Room C R)Run).
Qed.
Theorem YjE7(en z:S)key v:YyB clear_account en ->Pk en ->Key en key ->Ya en(strlit "addr")key ->evaluate(clear_account,en)=(Some(panSem.Return v),z) ->held en z.
Proof.
rewrite clear_shape;intros At P K A Run;pose proof(Qcqo.YjCm start caller M0 _ _ At)as M.
destruct((fun G0=>YaE _ _ en z v G0 Run)eq_refl)as(u&Destroy&Rest).
destruct(YjCg _ _ _ _ _ Destroy(fun B=>B))as(_&b&ls&rt&w1&y1&Enter&Ev&Eu).
destruct(Y5B en _ _ b ls rt _ _ _(proj1 M)Enter(proj1(proj2(proj2 account_decls))))as(-> &_).
pose proof(YjCI O ws item bs pl rows n bo arr tx log buf msg fence first en ls P)as Pe.
pose proof(YjDx _ y1 w1(YjCK en ls M)Pe Ev)as Hd.
destruct(YjCP O ws item bs pl rows n bo arr tx log buf msg fence first Layout _(YjCK en ls M)Pe w1 y1 Ev)as(_&Py&Ky).
assert(Au:YyB YjE2 u)by(refine(Qcqo.YjCl start caller _ _ _ _ At _);eapply reached_child;[apply reached_root|exact(seq_right_run _ _ _ _ Destroy)]).
assert(Pu:Pk u)by(subst u;exact(YjCR O ws item bs pl rows n bo arr tx log buf msg fence first y1 _ Py)).
assert(Ku:Key u key).
{ refine(YQV bs tx log msg fence first en u key _ K);subst u.
exact(YjCS bs tx log msg fence first en y1 _(YjCY bs tx log msg fence first en y1 ls Ky)). }
assert(Hu:held en u)by(subst u;exact(held_data en y1 _ eq_refl Hd)).
refine(YjDs en u z Hu _).
exact(YjE5 YjE1 u z key v Au Pu Ku ltac:(subst u;exact A)(fun s x w hp top rv Mx G Ps Ks Room C R=>YjE4 s x w hp top key rv Mx G Ps Ks Room C R)Rest).
Qed.
End Held.
  Section Lookup.
Variables(O:word 64->N->Prop)(ws:word 64)(item:table_instance).
Variables bs pl rows n bo arr tx log buf msg fence first:word 64.
Local Abbreviation Pk:=(Yoj O ws item bs pl rows n bo arr tx log buf msg fence first).
Local Abbreviation Key:=(Yuz bs tx msg fence first).
Theorem YjE8 input ctxt initial k caller(s t:S)key ret lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let start:=set_clock k initial in mapped start ->Yiq start(strlit "scratch_ptr") ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->YyB start caller get_account s ->Pk s ->Ya s(strlit "addr")key ->Key s key ->evaluate(get_account,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->held s t.
Proof.
intros D start M0 Ptr U Saved At P A K Run Time;pose proof(proj2 At)as Source.
destruct(YrS _ _ _ _ _ Source Ptr)as(sp&Sp).
pose proof P as((RM&Ix&Fl&Lk) &_).
split.
- rewrite Sp;exact(YMC s t sp ret(path_mapped _ _ _ _ M0 Source)Sp Run).
- intros a(Hi&sp0&Sp0&Low);rewrite Sp in Sp0;injection Sp0 as<-.
refine(YKd input ctxt initial k s t ret a sp lower bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first D Source RM key _ A Sp Low Hi U Saved Run Time).
destruct(YjBC bs tx msg fence first s key K)as[H|(High&Fit)].
+right;exact(proj1(YjBE O ws item bs pl rows n bo arr tx log buf msg fence first s key P H)).
+left;left;exact(conj(proj1 Ix)(conj High Fit)).
Qed.
End Lookup.
  Example held_word_declarations:forallb(fun key=>declared_word key false guestAst)[strlit "scratch_ptr";strlit "empty_code_hash"]=true.
Proof. vm_compute;reflexivity. Qed.
Theorem YjE9 input ctxt s0 k key:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->List.In key[strlit "scratch_ptr";strlit "empty_code_hash"] ->Yiq(set_clock k s0)key.
Proof.
intros D I;change(Yiq s0 key);refine(Y3O key guestAst _ s0 false _ D _);[discriminate|].
pose proof held_word_declarations as X;rewrite List.forallb_forall in X;exact(X key I).
Qed.
End Qcqw.
Module Qcqx.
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
Import QeL QJ SiteTracker QU QG QQ QN QT Qad Qae Qaa.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import QaN QaI QZ Qbp Qaa QaP QbY Qc7 QUo QTl Qgn QaM Qab QXc Qbe.
Import QTb QWz.
Import QB1 QbB Qav.
Import Q00 Qaj QbH Qnc QY1 Qcqv.
Local Opaque YfDb.
  Local Example tail_shape:YfDU=YfDg.
Proof. reflexivity. Qed.
Local Example exclude_stable_push:forallb(YaF Yrs outside_transaction)(functions guestAst)=true/\ excludes_site Yrs outside_transaction YfDb=true.
Proof. vm_compute;split;reflexivity. Qed.
Local Lemma inside_stable_site {F}(s t:state 64 F)q:code s=Yi ->reached stable_site s q t ->Yrs q=true ->t=s.
Proof.
intros C At Mark;destruct(Ya5 _ _ _ _ At)as[(_&Eq)|(child&v&E&Next)];[congruence|].
exfalso;enough(Off:excludes_site Yrs outside_transaction child=true).
{ pose proof(YaU _ _(proj1 exclude_stable_push)child v q t(YfB _ _ _ _ C E)Off Next);congruence. }
unfold stable_site in E;inversion E;subst;[eapply YeP;[exact(proj1 exclude_stable_push)|exact C|eassumption|reflexivity]|exact(proj2 exclude_stable_push)].
Qed.
Theorem YjEA {F}(s z len zero t:state 64 F)hp ls rv read n cap:mapped s ->Yn s hp ->w2n hp<=w2n Yy ->ls=FEMPTY|+(strlit "esz",ValWord(n2w 8))|+(strlit "cap",ValWord cap) ->Ya s(strlit "nl")n ->w2n n<=w2n cap ->8*w2n cap<dimword 64 ->evaluate(Yh guestFn_lst_new,set_locals ls(dec_clock s))=(Some(panSem.Return rv),z) ->let writer:=set_var(strlit "stable_logs")rv(set_locals(locals s)z)in evaluate(YdJb,writer)=(None,len) ->eval len YdJm=Some read ->evaluate(YdTR,set_var(strlit "stable_lp")read len)=(None,zero) ->evaluate(YdJs,zero)=(None,t) ->forall a,Yqq a ->memory t a=memory s a.
Proof.
intros M H Limit Els Nl Le Fit Run.
destruct(YdJZ(set_locals ls(dec_clock s))z hp rv(proj1 M)H Limit Run)as(esz&c&Width&Count&Stop&Span& -> &Header&Base&Eight&Sixteen).
assert(esz=n2w 8/\c=cap)as(-> & ->).
{ subst ls;unfold Ya in Width,Count;cbn[set_locals locals]in Width,Count;rewrite !FLOOKUP_UPDATE in Width,Count.
repeat match type of Width with context[decide ?P]=>destruct(decide P)as[E|E];[try discriminate E|try contradiction(E eq_refl)]end;repeat match type of Count with context[decide ?P]=>destruct(decide P)as[E'|E'];[try discriminate E'|try contradiction(E' eq_refl)]end;injection Width as<-;injection Count as<-;split;reflexivity. }
assert(Size:w2n(n2w 8*cap)%w=8*w2n cap)by(rewrite<-(n2w_w2n cap)at 1;rewrite word_mul_n2w,w2n_n2w,N.mod_small by exact Fit;reflexivity).
rewrite Size in Span.
set(data:=Yab hp(n2w 24))in*;intros writer Put Read Zero Loop a Hi.
assert(Mz:mapped z)by(exact(YI _ _ _ _ Run M)).
assert(Ml:mapped len)by(exact(YI _ _ _ _ Put Mz)).
pose proof(w2n_lt Yy)as Small.
assert(Addr:eval writer(increment(strlit "stable_logs")(n2w 8))=Some(ValWord(hp+n2w 8)%w))by(apply Ybg;apply YaT).
assert(Off:w2n(hp+n2w 8)%w=w2n hp+8)by(rewrite Yo by lia;reflexivity).
assert(Nw:Ya writer(strlit "nl")n)by(apply Yat;[discriminate|exact Nl]).
pose proof(YbQ writer len _(Var Local(strlit "nl"))_ n Addr Nw Put)as(_&_&Away).
assert(L:Ya len(strlit "stable_logs")hp)by(unfold Ya;rewrite(proj1(Ybm _ _ _ _ Put));apply YaT).
assert(B:Yl len hp 0=panSem.Word data).
{ unfold Yl in*;rewrite Away;[exact Base|intro E;pose proof(f_equal w2n E)as E1;rewrite Off,Yo in E1 by lia;lia]. }
pose proof(YtB len _ hp 0 data read L B Read)as ->.
destruct(YcZ _ _ _ _ Zero)as(v& [= <-] & ->).
set(en:=set_var(strlit "i")(ValWord(n2w 0))(set_var(strlit "stable_lp")(ValWord data)len))in*.
assert(Ne:Ya en(strlit "nl")n).
{ apply Yat;[discriminate|apply Yat;[discriminate|unfold Ya;rewrite(proj1(Ybm _ _ _ _ Put));exact Nw]]. }
assert(Pe:Ya en(strlit "stable_lp")data)by(apply Yat;[discriminate|apply YaT]).
assert(Ie:Ya en(strlit "i")(n2w 0))by apply YaT.
rewrite(YjDo en t data n Ml Pe Ie Ne ltac:(lia)Loop a Hi).
change(memory len a=memory s a);rewrite Away.
- exact(YjDj(set_locals ls(dec_clock s))z hp _ a(proj1 M)H Limit Run Hi).
- apply YjDi;[exact Hi|rewrite Off;lia].
Qed.
Local Ltac YdOt Path Edge Tail Mark:=let Eq:=fresh "Eq" in let p:=fresh "child" in let v:=fresh "state" in destruct(Ya5 _ _ _ _ Path)as[(Eq&_)|(p&v&Edge&Tail)];[rewrite<-Eq in Mark;discriminate Mark|];inversion Edge;subst.
Local Ltac dead_stable Path C Mark:=lazymatch type of Path with reached ?p ?s ?q ?t=>exfalso;let Off:=fresh in assert(Off:excludes_site Yrs outside_transaction p=true)by reflexivity;pose proof(YaU _ _(proj1 exclude_stable_push)p s q t C Off Path);congruence end.
Lemma YjEB {F}(x y:state 64 F)n:Ya x(strlit "stable_log_cap")n ->Ya x(strlit "nl")n ->8*w2n n<dimword 64 ->evaluate(YfDc,x)=(None,y) ->exists cap,Ya y(strlit "stable_log_cap")cap/\Ya y(strlit "nl")n/\w2n n<=w2n cap/\8*w2n cap<dimword 64.
Proof.
intros Cap Nl Fit Run.
assert(G:eval x(Cmp asm.Equal(Var Local(strlit "stable_log_cap"))(Const(n2w 0)))=Some(ValWord(if decide(n=n2w 0)then n2w 1 else n2w 0))).
{ cbn[eval];rewrite Cap;change(Some(ValWord(if bool_decide(n=n2w 0)then n2w 1 else n2w 0:word 64))=Some(ValWord(if decide(n=n2w 0)then n2w 1 else n2w 0))).
unfold bool_decide;destruct(decide _);reflexivity. }
rewrite evaluate_eqn in Run;unfold YfDc in Run;cbn[evaluate_body]in Run;rewrite G in Run;cbn[ValWord]in Run.
destruct(decide(n=n2w 0))as[Z|Z].
- subst n;rewrite ?fix_clock_evaluate in Run.
change(evaluate(Assign Local(strlit "stable_log_cap")(Const(n2w 1)),x)=(None,y))in Run.
destruct(YcZ _ _ _ _ Run)as(v& [= <-] & ->).
exists(n2w 1);split;[apply YaT|split;[apply Yat;[discriminate|exact Nl]|split;vm_compute;[discriminate|reflexivity]]].
- change(evaluate(panLang.Skip,x)=(None,y))in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;injection Run as<-.
exists n;split;[exact Cap|split;[exact Nl|split;[lia|exact Fit]]].
Qed.
Lemma YjEC {F}(y:state 64 F)body ls rt cap:code y=Yi ->Ya y(strlit "stable_log_cap")cap ->QJ.entry_call y(strlit "lst_new")YfDe body ls rt ->body=Yh guestFn_lst_new/\ls=FEMPTY|+(strlit "esz",ValWord(n2w 8))|+(strlit "cap",ValWord cap).
Proof.
intros C Cap(vs&Args&L&_).
assert(Two:extra.OPT_MMAP(eval y)YfDe=Some[ValWord(n2w 8);ValWord cap]).
{ unfold YfDe;cbn[extra.OPT_MMAP].
change(eval y(Var Local(strlit "stable_log_cap")))with(FLOOKUP(locals y)(strlit "stable_log_cap"));rewrite Cap;reflexivity. }
rewrite Two in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "lst_new")=Some([(strlit "esz",One);(strlit "cap",One)],(Yh guestFn_lst_new,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite C,Fn in L.
destruct(_&&_)%bool in L;[|discriminate L];injection L as<- <- _;split;reflexivity.
Qed.
Theorem YjED {F}(s u:state 64 F)q hp n:mapped s ->Yn s hp ->w2n hp<=w2n Yy ->Ya s(strlit "nl")n ->8*w2n n<dimword 64 ->reached YfDU s q u ->Yrs q=true ->forall a,Yqq a ->memory u a=memory s a.
Proof.
intros M H Limit Nl Fit At Mark a Hi;rewrite tail_shape in At;unfold YfDg in At.
YdOt At E1 P1 Mark.
YdOt P1 E2 P2 Mark;[dead_stable P2(proj1 M)Mark|].
match goal with V:eval s(Var Local(strlit "nl"))=Some ?v|- _=>change(FLOOKUP(locals s)(strlit "nl")=Some v)in V;unfold Ya in Nl;rewrite Nl in V;injection V as<- end.
match goal with Run:evaluate(YfDc,?x)=(None,?y) |- _=>assert(Cx:Ya x(strlit "stable_log_cap")n)by apply YaT;assert(Nx:Ya x(strlit "nl")n)by(apply Yat;[discriminate|exact Nl]);destruct(YjEB x y n Cx Nx Fit Run)as(cap&Cy&Ny&Le&Fc);pose proof(Ygp(fun _=>false)ltac:(intros f Bad;discriminate Bad)YfDc eq_refl x y None(proj1 M)Run)as Keep;change((memory y,globals y)=(memory s,globals s))in Keep;injection Keep as Mem G;assert(My:mapped y)by(exact(YI _ _ _ _ Run M));assert(Hy:Yn y hp)by(unfold Yn;rewrite G;exact H)end.
unfold YfDf in P2;YdOt P2 E3 P3 Mark.
- exfalso;lazymatch type of P3 with reached ?body ?x q u=>assert(Off:excludes_site Yrs outside_transaction body=true)by(eapply YeP;[exact(proj1 exclude_stable_push)|exact(proj1 My)|eassumption|reflexivity]);pose proof(YaU _ _(proj1 exclude_stable_push)body x q u(YfB _ _ _ _(proj1 My)E3)Off P3);congruence end.
- lazymatch goal with Ent:QJ.entry_call ?y(strlit "lst_new")_ ?body ?ls _|- _=>destruct(YjEC y body ls _ cap(proj1 My)Cy Ent)as(-> &Els)end.
assert(C3:=YfB _ _ _ _(proj1 My)E3).
unfold YfDd in P3;YdOt P3 E4 P4 Mark;[dead_stable P4 C3 Mark|].
assert(C4:=YfB _ _ _ _ C3 E4).
YdOt P4 E5 P5 Mark.
assert(C5:=YfB _ _ _ _ C4 E5).
YdOt P5 E6 P6 Mark;[dead_stable P6 C4 Mark|].
assert(C6:=YfB _ _ _ _ C5 E6).
YdOt P6 E7 P7 Mark;[dead_stable P7 C6 Mark|].
rewrite(inside_stable_site _ _ _(YfB _ _ _ _ C6 E7)P7 Mark).
match goal with R:evaluate(Yh guestFn_lst_new,set_locals ?ls(dec_clock ?y))=(Some(panSem.Return ?rv),?z),S:evaluate(YdJb,_)=(None,?st),V:eval ?st YdJm=Some ?read,Z:evaluate(YdTR,_)=(None,?zero),Loop:evaluate(YdJs,?zero)=(None,?last) |- _=>rewrite(YjEA y z st zero last hp ls rv read n cap My Hy Limit ltac:(first[exact Els|reflexivity])Ny Le Fc R S V Z Loop a Hi),Mem;reflexivity end.
Qed.
End Qcqx.
Module Qcqy.
Import Qau.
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
Import QZ QT Qag QU Qan QQ QbM Qac Qaf QJ QY QN Qat QG Qae.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import Q5D QkD QaM QcmF QcmD QaT QlS Qas Qau Qg7 QccK Qaj Qab Q0s Qaq Qv8 QaP Qbp QcR Qtj QaL Qfe Qfj Qch QbI.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Q8t QcqU QM8 Q9r QMK Qbs Qaa ReceiptHistoryRelocationStep ReceiptHistoryCoveredTransfer ReceiptHistoryCoveredDestroy Q1B QbnF QcqZ QU.
Local Abbreviation commit:=(Yh guestFn_modify_state_commit).
Local Abbreviation clear_storage:=(Yh guestFn_destroy_storage).
Local Abbreviation query:=(Yh guestFn_get_account_optional).
Import Qcqa Qcqb Qcqc Qcqd Qcqe Qcqg Qcqh Qcqi Qcqj Qcqk Qcql Qcqm Qcqn Qcqo Qcqp Qcqq Qcqr Qcqs Qcqt Qcqu Qea Qab QaN Qav QY3 QQz QZv QWQ QY1 QeL Qam QDW QaM Qkp Q0z QMl QSH Qgi QaB QaZ QcmQ Qc7 Q1r.
  Definition Yzw:=Yhq5 true.
Example rows_push:stable_push=Yhq4 true Yzw.
Proof. vm_compute;reflexivity. Qed.
Import Qcqv Qcqw Qcqx.
  Definition YjEE f:=existsb(fun g=>bool_decide(f=g))(List.map strlit["alloc";"lst_new";"lst_push";"memcpy";"trap_with"]).
Example rows_scan:spine_target[strlit "out"]store_leaf Yrs(fun f _=>YjEE f)receipt_rows=Some stable_push.
Proof. vm_compute;reflexivity. Qed.
Example list_pointer:forallb(Qag.entry_ok(strlit "scratch_ptr")YjEE)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma YjEF {F}(u t:state 64 F)f args b ls rt v:code u=Yi ->YjEE f=true ->QJ.entry_call u f args b ls rt ->evaluate(b,set_locals ls(dec_clock u))=(Some(panSem.Return v),t) ->FLOOKUP(globals t)(strlit "scratch_ptr")=FLOOKUP(globals u)(strlit "scratch_ptr").
Proof.
intros C L Enter Run.
exact(Yap(strlit "scratch_ptr")YjEE list_pointer(b,set_locals ls(dec_clock u))C(YBv(strlit "scratch_ptr")YjEE list_pointer u _ _ _ _ _ C Enter L)_ t Run).
Qed.
Example YjEG:QcV.keeps_local(strlit "nl")YtC=true.
Proof. vm_compute;reflexivity. Qed.
Example rows_sites:enclosing_on_spine Yrs YRl late receipt_rows=Some stable_push.
Proof. vm_compute;reflexivity. Qed.
Example rows_loop_marks:(check_marks[]YtC&&Yg5 YtC&&excludes_site YmI YmR YtC)%bool=true.
Proof. vm_compute;reflexivity. Qed.
Example rows_tail_marks:(check_marks[]YBu&&Yg5 YBu&&excludes_site YmI YmR YBu)%bool=true.
Proof. vm_compute;reflexivity. Qed.
Example rows_push_marks:(check_marks[](Yh guestFn_lst_push) &&Yg5(Yh guestFn_lst_push) &&excludes_site YmI YmR(Yh guestFn_lst_push))%bool=true.
Proof. vm_compute;reflexivity. Qed.
Example rows_observed:forallb(YaF Yrs writer_family)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Example rows_mark:Yrs stable_push=true.
Proof. vm_compute;reflexivity. Qed.
Lemma entry_same {F}(s:state 64 F)f args b ls rt b' ls' rt':QJ.entry_call s f args b ls rt ->QJ.entry_call s f args b' ls' rt' ->b'=b/\ls'=ls/\rt'=rt.
Proof. intros(vs&A1&L1&_)(vs' &A2&L2&_);rewrite A1 in A2;injection A2 as<-;rewrite L1 in L2;injection L2 as<- <- <-;auto. Qed.
Lemma YjEH {F} mark p p'(s u u':state 64 F)x:caller_path mark p u x s ->caller_path mark p' u' x s ->p=p' /\u=u'.
Proof.
intro A;revert p' u';induction A as[H|k sh e b s v Off E Sh _ IH|a b s mid Off E _ IH|k sh f args q s pc ls rt v mid Off Enter E S1 S2 _ IH];intros p1 u1 B.
- inversion B;subst;try congruence;auto.
- inversion B;subst;[congruence|].
match goal with X:eval s e=Some ?w|- _=>assert(w=v)by congruence;subst w end;apply IH;assumption.
- inversion B;subst;[congruence|].
match goal with X:evaluate(a,s)=(None,?w) |- _=>assert(w=mid)by congruence;subst w end;apply IH;assumption.
- inversion B;subst;[congruence|].
match goal with X:QJ.entry_call _ _ _ _ _ _,Y:QJ.entry_call _ _ _ _ _ _|- _=>destruct(entry_same _ _ _ _ _ _ _ _ _ X Y)as(? & ? & ?);subst end.
match goal with X:evaluate(?b,?e)=(Some(panSem.Return ?w),?z),Y:evaluate(?b,?e)=(Some(panSem.Return ?w'),?z') |- _=>assert(w=w')by congruence;assert(z=z')by congruence;subst end.
apply IH;assumption.
Qed.
  Lemma YjEI(c x t:S)bo l P:mapped c ->reached Yb4 c stable_push x ->mapped x ->FLOOKUP(globals x)(strlit "bo")=Some(ValWord bo) ->Yao x bo 72 l ->YDf x l P ->evaluate(stable_push,x)=(None,t) ->exists w u,evaluate(Yzw,w)=(None,u) /\(forall k,k<>strlit "rl" ->FLOOKUP(locals w)k=FLOOKUP(locals x)k) /\ (forall a,P a ->memory w a=memory x a) /\mapped w/\memaddrs w=memaddrs x/\be w=be x/\ (forall lo,Ykg(YPm lo)x ->Ykg(YPm lo)w) /\ Yx t=Yx u/\memaddrs t=memaddrs u/\be t=be u/\ (FLOOKUP(globals w)(strlit "scratch_ptr")=FLOOKUP(globals x)(strlit "scratch_ptr") /\forall a,Yqq a ->memory w a=memory x a) /\ reached stable_push x Yzw w/\ forall q z,reached stable_push x q z ->YRl q=true ->reached Yzw w q z.
Proof.
intros Mc From M Bo(Dom&Ptr)Live Run.
pose proof rows_push as Shape;rewrite Shape in Run;unfold Yhq4 in Run.
destruct(Yhp _ _ _ _ _ _ _ Run)as(vs&pc&ls&rt&rv&z&u&Args&Look&Call&Tail& ->).
pose proof(ex_intro _ vs(conj Args(conj Look(YH1 _ _ _ _ _ _ _ Run))):QJ.entry_call x(strlit "lst_push")(Y2r true)pc ls rt)as Enter.
assert(Types:shape_of rv=One/\shape_of rv=rt).
{ rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite Args,Look in Run.
destruct(clock x=?0);[discriminate Run|];rewrite fix_clock_evaluate,Call in Run.
destruct(_&&_)%bool eqn:Shapes in Run;[|discriminate Run].
apply andb_true_iff in Shapes as(S1&S2);apply bool_decide_spec in S1,S2;auto. }
destruct Types as(S1&S2).
destruct(Ya2 _ _ _ _ Tail)as(w&Store&Rest).
destruct(YdTq true x pc ls rt(proj1 M)Enter)as(actual&Operand& -> &Eq).
pose proof(YMY x _ _ _(YdJ x _ _ _ Bo)Dom Ptr)as Read.
change(eval x(Ybb(strlit "bo")(YS3 true))=Some(ValWord l))in Read;rewrite Operand in Read;injection Read as ->.
assert(Val:exists v,eval(set_var(YJl true)rv(set_locals(locals x)z))(Y8L true)=Some(ValWord v)).
{ destruct(Yuq _ _ _ _ Store)as(v&Ev).
refine((fun H=>_)(YdTe c _(Var Local(strlit "rl"))(Var Local(strlit "stable_logs"))v(proj1 Mc)_ ltac:(cbn[YdTc List.In];auto)Ev)); [destruct H as(w0& ->);exists w0;exact Ev|].
change(panLang.Store(Var Local(strlit "rl"))(Var Local(strlit "stable_logs")))with(YdTi true).
refine(reached_child _ _ _ _ _ _(reached_child _ _ _ _ _ _ From _)(seq_left_run _ _ _));rewrite Shape;unfold Yhq4.
exact(continuation_run _ _ _ _ _ _ _ _ _ _ _ Enter Call S1 S2). }
destruct Val as(v&Val).
pose proof Call as Call0;rewrite Eq in Call.
destruct(Yf8N x z w l P(YJl true)(Y8L true)rv v M Live Call Val Store)as(_&Keep).
destruct(Ybm _ _ _ _ Store)as(Loc&Glob).
destruct(evaluate_invariants _ _ _ _ Call0)as(D1&_&B1&_);destruct(evaluate_invariants _ _ _ _ Store)as(D2&_&B2&_).
exists w,u;split;[exact Rest|split;[|split;[exact Keep|split;[|split;[exact(eq_trans D2 D1)|split;[exact(eq_trans B2 B1)|split]]]]]].
- intros k Ne;rewrite Loc;exact(Yat _ _ _ _ Ne)||(cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[E|_];[contradiction(Ne(eq_sym E))|reflexivity]).
- exact(YI _ _ _ _ Store(YI _ _ _ _ Call0 M)).
- intros lo Top;unfold Ykg;rewrite Glob.
pose proof rows_push_marks as Safe;repeat rewrite andb_true_iff in Safe;destruct Safe as((A1&A2) &A3).
exact(YjDG _(set_locals ls(dec_clock x))z lo _(proj1 M)A1 A2 A3 Top Call0).
- split;[reflexivity|split;[reflexivity|split;[reflexivity|split]]].
{ split;[rewrite Glob;exact(YjEF x z(strlit "lst_push")_ _ _ _ _(proj1 M)eq_refl Enter Call0)|intros a Hi].
exact(YjDk x z w l P(YJl true)(Y8L true)rv v a M Live Call Val Store Hi). }
assert(Edge:reached stable_push x Yzw w).
{ rewrite Shape;unfold Yhq4;eapply reached_child;[eapply reached_child;[apply reached_root|exact(continuation_run _ _ _ _ _ _ _ _ _ _ _ Enter Call0 S1 S2)]|exact(seq_right_run _ _ _ _ Store)]. }
split;[exact Edge|intros q y At Mark].
pose proof(proj1 before_checks)as Closed;rewrite Shape in At;unfold Yhq4 in At.
destruct(Ya5 _ _ _ _ At)as[(<- &_)|(p&v0&E1&N1)];[discriminate Mark|].
inversion E1;subst.
+match goal with E:QJ.entry_call x _ _ _ _ _,N:reached _ _ q y|- _=>pose proof(YeP YRl late Closed _ _ _ _ _ _(proj1 M)E eq_refl)as Quiet;pose proof(YaU _ _ Closed _ _ _ _(proj1 M:code(set_locals _(dec_clock x))=Yi)Quiet N);congruence end.
+match goal with E:QJ.entry_call x _ _ ?b0 _ _|- _=>destruct(entry_same _ _ _ _ _ _ _ _ _ Enter E)as(? & ? & ?);subst end.
match goal with X:evaluate(?b0,?e0)=(Some(panSem.Return ?w0),?z0) |- _=>rewrite Call0 in X;injection X as<- <- end.
destruct(Ya5 _ _ _ _ N1)as[(<- &_)|(p1&v1&E2&N2)];[discriminate Mark|].
inversion E2;subst.
*destruct(Ya5 _ _ _ _ N2)as[(<- &_)|(p2&v2&E3&_)];[discriminate Mark|inversion E3].
*match goal with X:evaluate(_,_)=(None,?v),N:reached _ ?v q y|- _=>pose proof(eq_trans(eq_sym Store)X)as Z;injection Z as Z;rewrite Z;exact N end.
Qed.
Import Qbj Q15.
Section Rows.
Variables(O:word 64->N->Prop)(ws:word 64)(item:table_instance).
Variables bs pl rows n bo arr tx log buf msg fence first:word 64.
Local Abbreviation Pk:=(Yoj O ws item bs pl rows n bo arr tx log buf msg fence first).
Local Abbreviation Key:=(Yuz bs tx msg fence first).
Hypothesis Layout:YqI O ws item bs pl rows n bo arr tx log buf fence first.
Hypothesis Early:w2n YG<=w2n ws.
Variable caller:S.
Hypothesis Mc:mapped caller.
Hypothesis Bo:FLOOKUP(globals caller)(strlit "bo")=Some(ValWord bo).
Variables(rcs:word 64)(j:N).
Variables(raw rd stb sd:word 64)(rn rc sn sc:N).
Local Abbreviation Writes0:=(Yy0 bo rcs j).
Local Abbreviation Inv0:=(YGz O ws item bs pl rows n bo arr tx log buf msg fence first caller rcs j).
Local Abbreviation Steady0:=(steady O bs log Writes0).
Definition Yhz(b:word 64)(len:N):=Writes0 b len \/ ((b=raw/\len=24) \/(b=rd/\len=8*rc)) \/(b=stb/\len=24) \/(b=sd/\len=8*sc).
Local Abbreviation Steady:=(steady O bs log Yhz).
Local Abbreviation Carry:=(carry O ws item bs pl rows n bo arr tx log buf msg fence first Yhz caller).
Hypothesis Free:YKT O item bs arr tx msg Yhz.
  Definition YjEJ(off:N)(l d:word 64)(count cap:N):=Yao caller bo off l/\Steady(bo+n2w off)%w/\ Yfa caller l d count cap/\0<cap/\count<=cap/\w2n l+24<=w2n d/\ forall o,List.In o[0;8;16] ->Steady0(l+n2w o)%w.
Definition YjEK:=YjEJ 40 raw rd rn rc/\YjEJ 72 stb sd sn sc/\ YU raw 24 stb 24/\YU rd(8*rc)stb 24.
Hypothesis Facts:YjEK.
Lemma YO5 a:Steady a ->Steady0 a.
Proof. intros(In0&Out);split;[exact In0|intros b len W;exact(Out b len(or_introl W))]. Qed.
Lemma YZ0 z hp off l d count cap(P:footprint):Inv0 z ->Yn z hp ->mapped z ->YjEJ off l d count cap ->Yhz d(8*cap) ->(forall a,P a ->w2n a+8<=w2n hp/\(w2n a+8<=w2n l \/w2n l+24<=w2n a) /\(w2n a+8<=w2n d \/w2n d+8*cap<=w2n a)) ->Yao z bo off l/\YDf z l P.
Proof.
intros((Pz&_&Sy) &_)H Mz((Dom&Cell) &Sc& (V1&V2&V3) &Pos&Size&Hd&Hw)Reg Apart.
unfold Yl in*.
split.
- split.
+rewrite(proj2 Mz);rewrite<-(proj2 Mc);exact Dom.
+unfold Yl;rewrite(Sy _(YO5 _ Sc));exact Cell.
- exists hp,d,count,cap;split;[exact H|split;[|split;[exact Pos|split;[exact Size|split;[exact Hd|split;[|exact Apart]]]]]].
+unfold Yfa,Yl;rewrite !Sy by(apply Hw;cbn;auto);auto.
+pose proof Pz as(_& (hq&_&_&_&Hq&_&Lim&_&_&_&_&_&_&_&_&_&_&_&_&Fit) &_).
pose proof(Ydf z hp hq H Hq)as E;subst hq.
destruct(Free _ _ Reg)as((B&L&I&B1&B2) &_);destruct(Fit B L I)as(_&_&End);lia.
Qed.
Theorem YjEL z t:Inv0 z ->reached Yb4 caller receipt_rows z ->evaluate(receipt_rows,z)=(None,t) ->exists w u,reached Yb4 caller Yzw w/\Carry w/\ FLOOKUP(locals w)(strlit "out")=FLOOKUP(locals caller)(strlit "out") /\evaluate(Yzw,w)=(None,u) /\ Yx t=Yx u/\memaddrs t=memaddrs u/\be t=be u/\ (forall q y,reached receipt_rows z q y ->YRl q=true ->reached Yzw w q y) /\ forall c,Ya z(strlit "nl")c ->8*w2n c<dimword 64 ->held z w.
Proof.
intros Inv At Run;pose proof(path_mapped _ _ _ _ Mc At)as Mz.
pose proof Inv as((Pz&Kz&Sz) &Lz);destruct Facts as(Raw&Stb&Hdr&Data).
destruct(YjDN O ws item bs pl rows n bo arr tx log buf msg fence first Writes0 caller z(proj1 Inv))as(hp&H&Al&Lim).
assert(Names:forall p s k,List.In k fixed_names ->reached Yb4 caller p s ->FLOOKUP(globals s)k=FLOOKUP(globals caller)k).
{ intros p s k I V;exact(YjDV Yb4 p caller s None k I(proj1 Mc)(or_introl eq_refl)(or_introl V)). }
  destruct(YjDO[strlit "out"]store_leaf Yrs(fun f _=>YjEE f)receipt_rows z(fun s=>FLOOKUP(locals s)(strlit "out")=FLOOKUP(locals z)(strlit "out") /\FLOOKUP(globals s)(strlit "scratch_ptr")=FLOOKUP(globals z)(strlit "scratch_ptr"))ltac:(intros s0 t0 D _ _ L(E&G);split;[rewrite L by(left;reflexivity);exact E|exact(eq_trans(f_equal(fun d=>FLOOKUP(snd d)(strlit "scratch_ptr"))D)G)])ltac:(intros p s0 t0 Lf _(E&G)Ev;destruct p;try discriminate Lf;split;[rewrite(proj1(Ybm _ _ _ _ Ev));exact E|rewrite(proj2(Ybm _ _ _ _ Ev));exact G])ltac:(intros p u0 f args b ls rt v t0 Lr _ Au(E&G)Enter Ev;split;[exact E|exact(eq_trans(YjEF u0 t0 f args b ls rt v(YJ _ _(proj1 Mz)_ _ Au)Lr Enter Ev)G)])receipt_rows stable_push rows_scan z t(reached_root _ _)(conj eq_refl eq_refl)Run)as(x&t1&Path& (Out&Ptr) &Push&D1&D2&D3).
pose proof(reached_trans _ _ _ _ _ _ At(cut_path_reaches _ _ _ _ _ Path))as Atx.
pose proof(path_mapped _ _ _ _ Mc Atx)as Mx.
inversion Path;subst.
match goal with A:evaluate(YtC,z)=(None,?m),B:caller_path _ _ _ YBu ?m|- _=>rename m into u1,A into Loop,B into Path1 end.
pose proof(YI _ _ _ _ Loop Mz)as M1.
  set(P1:=fun a=>w2n a+8<=w2n hp/\(outside Yhz a \/exists o,List.In o[0;8;16] /\a=(stb+n2w o)%w)).
set(P2:=fun a=>w2n a+8<=w2n hp/\outside Yhz a).
assert(Head:forall o,List.In o[0;8;16] ->w2n(stb+n2w o)%w=w2n stb+o).
{ intros o Io;destruct Stb as(_&_&_&_&_&Hd&_);rewrite Yo;[reflexivity|].
pose proof(w2n_lt sd);cbn in Io;intuition lia. }
assert(Below:forall b len,Yhz b len ->w2n b+len<=w2n hp).
{ intros b len I;destruct Pz as(_& (hq&_&_&_&Hq&_&_&_&_&_&_&_&_&_&_&_&_&_&_&Fit) &_).
pose proof(Ydf z hp hq H Hq)as E;subst hq.
destruct(Free b len I)as((B&L&Own&B1&B2) &_);destruct(Fit B L Own)as(_&_&End);lia. }
assert(Rraw:Yhz raw 24)by(right;left;left;split;reflexivity).
assert(Rrd:Yhz rd(8*rc))by(right;left;right;split;reflexivity).
assert(Rstb:Yhz stb 24)by(right;right;left;split;reflexivity).
assert(Rsd:Yhz sd(8*sc))by(right;right;right;split;reflexivity).
destruct(YZ0 z hp 40 raw rd rn rc P1 Inv H Mz Raw Rrd)as(Slot1&Live1).
{ intros a(Hi& [Free1|(o&Io& ->)]);(split;[exact Hi|]).
- pose proof(Free1 _ _ Rraw);pose proof(Free1 _ _ Rrd);lia.
- pose proof(Head o Io)as E;unfold YU in Hdr,Data;cbn in Io;intuition lia. }
pose proof(eq_trans(Names _ z(strlit "bo")ltac:(left;reflexivity)At)Bo)as Bz.
assert(Slot40:P1(bo+n2w 40)%w).
{ destruct Raw as(_&Sc&_);split;[|left;exact(proj2 Sc)].
exact(proj2(YjDL O ws item bs pl rows n bo arr tx log buf msg fence first Layout Early Writes0 caller z hp _(proj1 Inv)H(YO5 _ Sc))). }
destruct(YfDP z u1 bo raw P1 Mz Bz Slot40 Slot1 Live1 Loop)as(_&Keep1).
pose proof rows_loop_marks as Safe;repeat rewrite andb_true_iff in Safe;destruct Safe as((A1&A2) &A3).
pose proof(YjDH YtC z u1(w2n hp)None(proj1 Mz)A1 A2 A3(ex_intro _ hp(conj H(conj(conj(N.le_refl _)Lim)Al)))Loop Logic.I)as Top1.
clear A1 A2 A3;pose proof rows_tail_marks as Safe;repeat rewrite andb_true_iff in Safe;destruct Safe as((A1&A2) &A3).
destruct stable_loop_routes as(_&_&_&Replace&_).
destruct Top1 as(hp1&H1& (Grow1&Lim1) &Al1).
pose proof(cut_path_reaches _ _ _ _ _ Path1)as At1.
destruct(YfDh u1 x stable_site hp1 M1 H1 Lim1(cut_path_reaches _ _ _ _ _(YhqB Yrs stable_site _ _ _ _ Path1 eq_refl _ Replace))eq_refl)as(_&Keep2).
assert(NoInit:forall p s args,reached YBu u1 p s ->YN p(strlit "mem_init")args ->False).
{ intros q y args Visit Here;destruct permanent_sponge_checks as(Closed&_).
pose proof(YaU _ _ Closed _ _ _ _(proj1 M1)A3 Visit)as Off.
destruct q;cbn[Qaq.YN]in Here;try contradiction;destruct Here as[->_];discriminate Off. }
pose proof(YjDF YBu u1(w2n hp)(proj1 M1)NoInit Yrs rows_observed A1 A2(ex_intro _ hp1(conj H1(conj(conj Grow1 Lim1)Al1)))stable_push x At1 rows_mark)as Top2.
  pose proof(eq_trans(Names _ x(strlit "bo")ltac:(left;reflexivity)Atx)Bo)as Bx.
assert(Kept:forall a,P1 a ->memory x a=memory z a).
{ intros a I;rewrite Keep2 by(destruct I as(Hi&_);lia);exact(Keep1 a I). }
pose proof Top2 as(hx&Hx& (Growx&Limx) &_).
destruct(YZ0 z hp 72 stb sd sn sc P2 Inv H Mz Stb Rsd)as((Dom72&Slot72) & (hz&dz&nz&cz&Hz&Vz&Pos&Size&Hd& (End&_) &Sep)).
{ intros a(Hi&Free1);split;[exact Hi|];pose proof(Free1 _ _ Rstb);pose proof(Free1 _ _ Rsd);lia. }
pose proof(Ydf z hp hz H Hz)as E;subst hz.
assert(Slot72x:Yao x bo 72 stb).
{ split;[rewrite(proj2 Mx);rewrite<-(proj2 Mz);exact Dom72|unfold Yl in*;rewrite Kept;[exact Slot72|]].
destruct Stb as(_&Sc&_);split;[|left;exact(proj2 Sc)].
exact(proj2(YjDL O ws item bs pl rows n bo arr tx log buf msg fence first Layout Early Writes0 caller z hp _(proj1 Inv)H(YO5 _ Sc))). }
assert(Live2:YDf x stb P2).
{ exists hx,dz,nz,cz;split;[exact Hx|split;[|split;[exact Pos|split;[exact Size|split;[exact Hd|split;[lia|]]]]]].
- assert(Hw:forall o,List.In o[0;8;16] ->memory x(stb+n2w o)%w=memory z(stb+n2w o)%w).
{ intros o Io;apply Kept;split;[rewrite(Head o Io);pose proof(Below _ _ Rstb);cbn in Io;intuition lia|right;exists o;auto]. }
unfold Yfa,Yl in*;rewrite !Hw by(cbn;auto);exact Vz.
- intros a I;destruct(Sep a I);split;[lia|assumption]. }
destruct(YjEI caller x t1 bo stb P2 Mc Atx Mx Bx Slot72x Live2 Push)as(w&u&Rest&Lw&Kw&Mw&Dw&Bw&Topw&E1&E2&E3& (Pw&Sw) &Edge&Sites).
pose proof(reached_trans _ _ _ _ _ _ Atx Edge)as Atw.
exists w,u;split;[exact Atw|split;[|split;[|split;[exact Rest|split;[exact(eq_trans D1 E1)|split;[exact(eq_trans D2 E2)|split;[exact(eq_trans D3 E3)|split]]]]]]].
- assert(Cz:Carry z).
{ split;[exact Pz|split;[exact Kz|intros a A;exact(Sz a(YO5 a A))]]. }
refine(YjDM O ws item bs pl rows n bo arr tx log buf msg fence first Layout Early Yhz Free caller z w hp Cz H(Topw _ Top2)_ _ _ _).
+intros k I;rewrite(Names _ w k ltac:(right;right;exact I)Atw);symmetry;exact(Names _ z k ltac:(right;right;exact I)At).
+rewrite(proj2 Mw);exact(eq_sym(proj2 Mz)).
+rewrite Bw;exact(reached_byte_order _ _ _ _(cut_path_reaches _ _ _ _ _ Path)).
+intros a _ Hi Free1;rewrite Kw by(exact(conj Hi Free1));apply Kept;exact(conj Hi(or_introl Free1)).
- rewrite Lw by discriminate;rewrite Out;apply Lz;cbn;auto.
- intros q y Aty Mark.
destruct(Y5z Yrs YRl late(proj1 before_checks)_ _ rows_sites z y q(proj1 Mz)Aty Mark)as(v&Pv&Inside).
destruct(YjEH _ _ _ _ _ _ _ Path Pv)as(_& <-).
exact(Sites q y Inside Mark).
-   intros c Nl Fit;split;[exact(eq_trans Pw Ptr)|intros a(Hi&_)].
assert(Nu:Ya u1(strlit "nl")c)by(unfold Ya;rewrite(QcV.YeN(strlit "nl")(YtC,z)YjEG _ _ Loop(or_introl eq_refl));exact Nl).
rewrite(Sw a Hi).
rewrite(YjED u1 x stable_site hp1 c M1 H1 Lim1 Nu Fit(cut_path_reaches _ _ _ _ _(YhqB Yrs stable_site _ _ _ _ Path1 eq_refl _ Replace))eq_refl a Hi).
exact(YjDm z u1 bo raw P1 Mz Bz Slot40 Slot1 Live1 Loop a Hi).
Qed.
End Rows.
End Qcqy.
Module Q7h.
Import Qau.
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
Import QZ QT QU QQ QbM Qac QJ QnN QN QG.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import Q5D Qa5 QkD QaM QcmF QcmD QaT QlS Qas Qau Qg7 QnN QccK Qaj Qab Q0s Qbp QeM.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Q8t QcqU QM8 Q9r QMK Qbs ReceiptHistoryRelocationStep ReceiptHistoryCoveredTransfer ReceiptHistoryCoveredDestroy Q1B QbnF QcqZ QU.
Local Abbreviation commit:=(Yh guestFn_modify_state_commit).
Local Abbreviation clear_storage:=(Yh guestFn_destroy_storage).
Local Abbreviation query:=(Yh guestFn_get_account_optional).
Import Qcqa Qcqb Qcqc Qcqd Qcqe Qcqg Qcqh Qcqi Qcqj Qcqk Qcql Qcqm Qcqn Qcqo Qcqp Qcqq Qcqr Qcqs Qcqt Qcqu Qcqy Qab Qav Qaq QaDv QaL QaB QaZ QeL QkD.
  Definition YjEM:exp 64:=panLang.Load One(Op asm.Add[Var Local(strlit "out");panLang.Const(n2w 24)]).
Definition YjEN:list(exp 64):=[Var Local(strlit "del");Var Local(strlit "i")].
Definition clear_args(args:list(exp 64)):=match args with[RField k(Var Local x)]=>bool_decide(k=1)&&bool_decide(x=strlit "s")|_=>false end.
Definition clear_effect(f:funname)(args:list(exp 64)):=bool_decide(f=strlit "clear_account_preserving_balance")&&clear_args args.
Definition YjEO(p:prog 64):=match p with panLang.Call(Some(None,None))f args=>clear_effect f args|_=>false end.
Definition Y0F(p:prog 64):=match p with|DecCall s sh f[Var Local a;Var Local b]q=>bool_decide(s=strlit "s")&&bool_decide(f=strlit "htab_item")&&bool_decide(a=strlit "del")&&bool_decide(b=strlit "i")&& (keeps[strlit "del";strlit "s"]YDB clear_effect q&&walk[strlit "del";strlit "s"]YRl late YDB YjEO clear_effect(fun _ _=>false)q) |_=>false end.
Definition YjEP(f:funname)(args:list(exp 64)):=false.
Definition YjEQ p:=match p with|Dec k One e(Seq(If g a panLang.Skip)panLang.Skip)=>bool_decide(k=strlit "del")&&(keeps[strlit "del"]Y0F YjEP a&&walk[strlit "del"]YRl late Y0F Y0F YjEP YjEP a) |_=>false end.
Definition scan_body:=match Yzw with Dec _ _ _(Seq(If _ a _)_)=>a|_=>panLang.Skip end.
Definition scan_guard:exp 64:=Cmp asm.NotEqual(Var Local(strlit "del"))(panLang.Const(n2w 0)).
Example scan_shape:Yzw=Dec(strlit "del")One YjEM(Seq(If scan_guard scan_body panLang.Skip)panLang.Skip).
Proof. vm_compute;reflexivity. Qed.
Example scan_checked:YjEQ Yzw=true.
Proof. vm_compute;reflexivity. Qed.
Lemma YjER(u:S)x(a b c:panSem.v 64)v:FLOOKUP(locals u)x=Some(panSem.RStruct[a;b;c]) ->eval u(RField 1(Var Local x))=Some v ->v=b.
Proof. intros L E;cbn[eval lookup_kvar]in E;rewrite L in E;vm_compute in E;congruence. Qed.
Import Qcqw.
Section Scan.
Variables(O:word 64->N->Prop)(ws:word 64)(item:table_instance).
Variables bs pl rows n bo arr tx log buf msg fence first:word 64.
Local Abbreviation Pk:=(Yoj O ws item bs pl rows n bo arr tx log buf msg fence first).
Local Abbreviation Key:=(Yuz bs tx msg fence first).
Hypothesis Layout:YqI O ws item bs pl rows n bo arr tx log buf fence first.
Variables start caller:S.
Hypothesis M0:mapped start.
Hypothesis Base:base_addr start=n2w sourceBase.
Hypothesis Root:reached QG.entry_call start Yd4 caller.
Hypothesis Query:forall s key ret t,reached Yb4 caller query s ->Pk s ->Ya s(strlit "addr")key ->Key s key ->evaluate(query,s)=(Some(panSem.Return ret),t) ->Pk t/\history_relocation_step log s t bs tx msg fence first.
Variable W:word 64->N->Prop.
Local Abbreviation Carry:=(carry O ws item bs pl rows n bo arr tx log buf msg fence first W caller).
Local Abbreviation Ok:=(YjDe O ws item bs pl rows n bo arr tx log buf msg fence first).
Variables(out del:word 64).
  Definition YjES(a:word 64):=steady O bs log W a \/YjDp caller a.
Local Abbreviation Steady:=YjES.
  Hypothesis Writers:forall p u f args b ls rt key v t,account_writer f args=true ->YN p f args ->reached Yb4 caller p u ->QJ.entry_call u f args b ls rt ->Pk u ->Key u key ->Ya(set_locals ls(dec_clock u))(strlit "addr")key ->evaluate(b,set_locals ls(dec_clock u))=(Some(panSem.Return v),t) ->held u t.
  Definition YjET:=exists count stride keys ord, (Yl caller del 24=Word count/\Steady(del+n2w 24)%w) /\(Yl caller del 8=Word stride/\Steady(del+n2w 8)%w) /\ (Yl caller del 32=Word keys/\Steady(del+n2w 32)%w) /\(Yl caller del 48=Word ord/\Steady(del+n2w 48)%w) /\ (forall off,List.In off[8;24;32;48] ->memaddrs caller(del+n2w off)%w) /\ forall index,w2n index<w2n count ->exists leaf,memory caller(YfR ord index)=Word leaf/\Steady(YfR ord index) /\ Key caller(keys+leaf*stride)%w.
Definition YjEU:=Ya caller(strlit "out")out/\Yl caller out 24=Word del/\steady O bs log W(out+n2w 24)%w/\(del<>n2w 0 ->YjET).
Hypothesis Facts:YjEU.
Lemma YjEV:mapped caller.
Proof. exact(path_mapped _ _ _ _ M0 Root). Qed.
Lemma YjEW p u:reached Yb4 caller p u ->mapped u.
Proof. exact(path_mapped _ _ _ _ YjEV). Qed.
Lemma YjEX u:Pk u ->Key u(n2w 0).
Proof.
intro P;left;left;pose proof(YjAi O ws item bs pl rows n bo arr tx log buf msg fence first u P).
change(w2n(n2w 0:word 64))with 0;lia.
Qed.
  Definition YjEY(u:S):=Carry u/\(del<>n2w 0 ->held caller u).
Lemma YjEZ u a:del<>n2w 0 ->YjEY u ->YjES a ->memory u a=memory caller a.
Proof. intros Nz(C&Hk) [A|A];[exact(proj2(proj2 C)a A)|exact(proj2(Hk Nz)a A)]. Qed.
Definition scan_inv(u:S):=YjEY u/\Ya u(strlit "del")del.
Definition row_inv(u:S):=scan_inv u/\exists flag key v,FLOOKUP(locals u)(strlit "s")=Some(panSem.RStruct[flag;ValWord key;v]) /\Key u key.
Lemma row_same K(s t:S):Yx t=Yx s ->memaddrs t=memaddrs s ->be t=be s -> (forall k,List.In k K ->FLOOKUP(locals t)k=FLOOKUP(locals s)k) ->List.In(strlit "del")K -> (scan_inv s ->scan_inv t) /\(List.In(strlit "s")K ->row_inv s ->row_inv t).
Proof.
intros D Dm B L Id.
assert(A:scan_inv s ->scan_inv t).
{ intros((C&Hk) &X);split;[exact(conj(YjDJ O ws item bs pl rows n bo arr tx log buf msg fence first W caller s t D Dm B C)(fun Nz0=>held_data caller s t D(Hk Nz0)))|unfold Ya in*;now rewrite L]. }
split;[exact A|intros Is(X&flag&key&v&E&Kk);split;[exact(A X)|exists flag,key,v;split;[now rewrite L|]]].
exact(YQV bs tx log msg fence first s t key(YjC3 bs tx log msg fence first s t D Dm B)Kk).
Qed.
  Lemma YjEa p u f args b ls rt:clear_effect f args=true ->reached Yb4 caller p u ->row_inv u ->QJ.entry_call u f args b ls rt ->Pk u/\exists key,Key u key/\Ya(set_locals ls(dec_clock u))(strlit "addr")key.
Proof.
intros Good At(((C&_) &_) &flag&key&v&L&K)Enter;split;[exact(proj1 C)|exists key;split;[exact K|]].
unfold clear_effect in Good;apply andb_true_iff in Good as(Name&Good);apply bool_decide_spec in Name;subst f.
assert(Shape:exists k x,args=[RField k(Var Local x)] /\k=1/\x=strlit "s").
{ unfold clear_args in Good;repeat match type of Good with context[match ?x with _=>_ end]=>destruct x;try discriminate Good end.
apply andb_true_iff in Good as(G1&G2);apply bool_decide_spec in G1,G2;do 2 eexists;repeat split;assumption. }
destruct Shape as(k&x& -> & -> & ->).
destruct(YjCA u _ _ b ls rt _ _ _(proj1(YjEW _ u At))(proj2(proj2 credit_decls))Enter)as(_&w&E& ->).
pose proof(YjER u _ _ _ _ _ L E)as X;injection X as ->.
unfold Ya;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
Qed.
Lemma clear_keeps p u f args b ls rt v t:clear_effect f args=true ->YN p f args ->reached Yb4 caller p u ->row_inv u ->QJ.entry_call u f args b ls rt ->evaluate(b,set_locals ls(dec_clock u))=(Some(panSem.Return v),t) ->row_inv(set_locals(locals u)t).
Proof.
intros Good Here At Inv Enter Run.
destruct(YjEa p u f args b ls rt Good At Inv Enter)as(P&key0&K0&A0).
assert(Writer:account_writer f args=true).
{ unfold clear_effect in Good;apply andb_true_iff in Good as(Name&_);unfold account_writer;rewrite Name;now rewrite orb_true_r. }
destruct(YjCy O ws item bs pl rows n bo arr tx log buf msg fence first Layout start caller M0 Base Root Query p u f args b ls rt Writer Here At Enter P key0 K0 A0 v t Run)as(_&Pt&Kt).
pose proof(YjCY bs tx log msg fence first u t ls Kt)as Ku.
pose proof(Writers p u f args b ls rt key0 v t Writer Here At Enter P K0 A0 Run)as Hw.
destruct Inv as(((C&Hk) &X) &flag&key&w&L&K).
split;[split;[|exact X]|exists flag,key,w;split;[exact L|]].
- split;[exact(YjDJ O ws item bs pl rows n bo arr tx log buf msg fence first W caller t(set_locals(locals u)t)eq_refl eq_refl eq_refl(YjDK O ws item bs pl rows n bo arr tx log buf msg fence first W caller u t C Pt Ku))|].
exact(fun Nz0=>held_data caller t(set_locals(locals u)t)eq_refl(YjDs caller u t(Hk Nz0)Hw)).
- exact(YQV bs tx log msg fence first u(set_locals(locals u)t)key(YjCS bs tx log msg fence first u t(locals u)Ku)K).
Qed.
  Lemma item_row p u i b ls rt v z:del<>n2w 0 ->reached Yb4 caller p u ->scan_inv u ->QJ.entry_call u(strlit "htab_item")[Var Local(strlit "del");i]b ls rt ->evaluate(b,set_locals ls(dec_clock u))=(Some(panSem.Return v),z) ->row_inv(set_var(strlit "s")v(set_locals(locals u)z)).
Proof.
intros Nz At(C&X)Enter Run;pose proof(YjEW p u At)as M.
assert(Fn:FLOOKUP Yi(strlit "htab_item")=Some([(strlit "t",One);(strlit "ordinal",One)],(Yh guestFn_htab_item,Comb[One;One;One])))by(vm_compute;reflexivity).
pose proof(@YdJR HostMemory.HostMemory(strlit "htab_item")eq_refl)as Read.
assert(Data:Yx z=Yx u).
{ destruct Enter as(vs&A&Look&Tick);rewrite(proj1 M)in Look;exact(Read vs b ls rt Look(set_locals ls(dec_clock u))z _(proj1 M)Run). }
destruct(YjCB u _ _ _ b ls rt _ _ _ _(proj1 M)Fn Enter)as(-> &w1&index&E1&_&Ls).
unfold Ya in X;cbn[eval lookup_kvar]in E1;rewrite X in E1;injection E1 as<-.
set(en:=set_locals ls(dec_clock u))in*.
assert(T:Ya en(strlit "t")del/\Ya en(strlit "ordinal")index).
{ unfold Ya,en;rewrite Ls;cbn[set_locals locals];rewrite !FLOOKUP_UPDATE;split;reflexivity. }
destruct T as(T&Or).
destruct Facts as(_&_&_&Rows);destruct(Rows Nz)as(count&stride&keys&ord& (C1&S1) & (C2&S2) & (C3&S3) & (C4&S4) &Dom&Row).
pose proof(proj1 C)as(P&Kc&_);pose proof(fun a=>YjEZ u a Nz C)as Sy.
assert(Slot:forall off w,List.In off[8;24;32;48] ->Yl caller del off=Word w ->Steady(del+n2w off)%w ->Yao en del off w).
{ intros off w Io G Sc;split;[change(memaddrs u(del+n2w off)%w);rewrite(proj2 M),<-(proj2 YjEV);exact(Dom off Io)|].
unfold Yl in*;change(memory u(del+n2w off)%w=Word w);rewrite(Sy _ Sc);exact G. }
assert(Same:scan_inv(set_var(strlit "s")v(set_locals(locals u)z))).
{ refine(proj1(row_same[strlit "del"]u(set_var(strlit "s")v(set_locals(locals u)z))Data(eq_trans(proj1(evaluate_invariants _ _ _ _ Run))eq_refl)_ _(or_introl eq_refl))(conj C X)).
- exact(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Run)))).
- intros k[<-|[]];cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity. }
assert(Keep:forall k,Key u k ->Key(set_var(strlit "s")v(set_locals(locals u)z))k).
{ intros k;refine(YQV bs tx log msg fence first u(set_var(strlit "s")v(set_locals(locals u)z))k(YjC3 bs tx log msg fence first u(set_var(strlit "s")v(set_locals(locals u)z))Data _ _)).
- exact(proj1(evaluate_invariants _ _ _ _ Run)).
- exact(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Run)))). }
split;[exact Same|].
assert(Here:forall w,FLOOKUP(locals(set_var(strlit "s")w(set_locals(locals u)z)))(strlit "s")=Some w)by(intro w;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(YblE en z del index count v T Or(Slot 24 count ltac:(cbn;auto)C1 S1)Run)as[E|(In0&Tail)].
- rewrite Here,E;exists(ValWord(n2w 0)),(n2w 0),(ValWord(n2w 0));split;[reflexivity|rewrite<-E;exact(Keep _(YjEX u P))].
- destruct(Row index In0)as(leaf&Leaf&Sl&Kl).
destruct(YblB en z del keys stride ord index leaf v T Or(Slot 32 keys ltac:(cbn;auto)C3 S3)(Slot 8 stride ltac:(cbn;auto)C2 S2) (Slot 48 ord ltac:(cbn;auto)C4 S4)(eq_trans(Sy _ Sl)Leaf)Tail)as(w&E).
rewrite Here,E;exists(ValWord(n2w 1)),(keys+leaf*stride)%w,w;split;[reflexivity|rewrite<-E;exact(Keep _(Kc _ Kl))].
Qed.
Lemma step_shape p:Y0F p=true ->exists sh q,p=DecCall(strlit "s")sh(strlit "htab_item")YjEN q/\ keeps[strlit "del";strlit "s"]YDB clear_effect q=true/\ walk[strlit "del";strlit "s"]YRl late YDB YjEO clear_effect(fun _ _=>false)q=true.
Proof.
unfold Y0F;intro H;repeat match type of H with context[match ?x with _=>_ end]=>destruct x;try discriminate H end.
repeat rewrite andb_true_iff in H;destruct H as((((A&B) &C) &D) &K&L);apply bool_decide_spec in A,B,C,D;subst.
do 2 eexists;split;[reflexivity|split;assumption].
Qed.
Lemma row_invariant(s t:S):Yx t=Yx s ->memaddrs t=memaddrs s ->be t=be s -> (forall k,List.In k[strlit "del";strlit "s"] ->FLOOKUP(locals t)k=FLOOKUP(locals s)k) ->row_inv s ->row_inv t.
Proof. intros D Dm B L;exact(proj2(row_same _ s t D Dm B L(or_introl eq_refl))(or_intror(or_introl eq_refl))). Qed.
Lemma scan_invariant(s t:S):Yx t=Yx s ->memaddrs t=memaddrs s ->be t=be s -> (forall k,List.In k[strlit "del"] ->FLOOKUP(locals t)k=FLOOKUP(locals s)k) ->scan_inv s ->scan_inv t.
Proof. intros D Dm B L;exact(proj1(row_same _ s t D Dm B L(or_introl eq_refl))). Qed.
Lemma no_leaf p(s t:S):YDB p=true ->reached Yb4 caller p s ->row_inv s ->evaluate(p,s)=(None,t) ->row_inv t.
Proof. intro Bad;discriminate Bad. Qed.
Lemma step_keeps p s t:del<>n2w 0 ->Y0F p=true ->reached Yb4 caller p s ->scan_inv s ->evaluate(p,s)=(None,t) ->scan_inv t.
Proof.
intros Nz Step At Inv Run;destruct(step_shape p Step)as(sh&q& -> &Keep&_).
destruct(Yhp _ _ _ _ _ _ _ Run)as(vs&b&ls&rt&v&z&u&Args&Look&Call&Tail& ->).
pose proof(ex_intro _ vs(conj Args(conj Look(Qtj.YH1 _ _ _ _ _ _ _ Run))):QJ.entry_call s(strlit "htab_item")YjEN b ls rt)as Enter.
assert(Types:shape_of v=sh/\shape_of v=rt).
{ rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite Args,Look in Run.
destruct(clock s=?0);[discriminate Run|];rewrite fix_clock_evaluate,Call in Run.
destruct(_&&_)%bool eqn:Shapes in Run;[|discriminate Run].
apply andb_true_iff in Shapes as(S1&S2);apply bool_decide_spec in S1,S2;auto. }
destruct Types as(S1&S2).
pose proof(item_row _ s _ b ls rt v z Nz At Inv Enter Call)as Row.
pose proof(reached_child _ _ _ _ _ _ At(continuation_run _ _ _ _ _ _ _ _ _ _ _ Enter Call S1 S2))as Next.
pose proof(YjBs[strlit "del";strlit "s"]YDB clear_effect Yb4 caller row_inv row_invariant no_leaf(fun p u f args b ls rt v t E H A I=>clear_keeps p u f args b ls rt v t E H A I)q Keep _ u Next Row Tail)as Final.
refine(scan_invariant u(YcU s u(strlit "s"))eq_refl eq_refl eq_refl _(proj1 Final)).
intros k[<-|[]];unfold YcU;cbn[set_locals locals];rewrite FLOOKUP_pan_res_var_thm;destruct(decide _)as[E|_];[discriminate E|reflexivity].
Qed.
Lemma YjEb p s:del<>n2w 0 ->Y0F p=true ->reached Yb4 caller p s ->~stopped(fst(evaluate(p,s))) ->scan_inv s ->forall q u,reached p s q u ->YRl q=true ->Ok q u.
Proof.
intros Nz Step At Calm Inv q u In0 Mark;destruct(step_shape p Step)as(sh&r& -> &_&Walk).
pose proof(YjEW _ s At)as M;pose proof(proj1 before_checks)as Closed.
destruct(Ya5 _ _ _ _ In0)as[(<- &_)|(x&w&Edge&Next)];[discriminate Mark|].
pose proof(reached_child _ _ _ _ _ _ At Edge)as Atw.
assert(Calmw:~stopped(fst(evaluate(x,w))))by(intro B;exact(Calm(YjBl(DecCall(strlit "s")sh(strlit "htab_item")YjEN r)_ _ _ eq_refl Edge B))).
inversion Edge;subst.
- match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>pose proof(YeP YRl late Closed _ _ _ _ _ _(proj1 M)E eq_refl)as Quiet end.
pose proof(YaU _ _ Closed _ _ _ _(proj1 M:code(set_locals _(dec_clock s))=Yi)Quiet Next);congruence.
- match goal with E:QJ.entry_call _ _ _ _ _ _,B:evaluate(_,_)=(Some(panSem.Return _),_) |- _=>pose proof(item_row _ s _ _ _ _ _ _ Nz At Inv E B)as Row end.
refine(YjBv[strlit "del";strlit "s"]YRl late YDB YjEO clear_effect(fun _ _=>false)Yb4 caller row_inv Ok(proj1 YjEV)Closed row_invariant no_leaf(fun p u f args b ls rt v t E H A I=>clear_keeps p u f args b ls rt v t E H A I)_ _ x Walk _ q u Atw Calmw Row Next Mark).
+intros;discriminate.
+intros p s0 Cut At0 _ Inv0 q0 t0 In1 Mark1.
assert(Shape:exists f args,p=panLang.Call(Some(None,None))f args/\clear_effect f args=true).
{ unfold YjEO in Cut;destruct p;try discriminate Cut;destruct o as[[[?|][?|]]|];try discriminate Cut;do 2 eexists;split;[reflexivity|exact Cut]. }
destruct Shape as(f&args& -> &Eff).
pose proof(YjEW _ s0 At0)as M1.
assert(Here:q0=panLang.Call(Some(None,None))f args/\t0=s0).
{ destruct(Ya5 _ _ _ _ In1)as[(E&F)|(y&w0&Edge1&Next1)];[auto|exfalso].
inversion Edge1;subst.
match goal with E:QJ.entry_call s0 _ _ _ _ _|- _=>pose proof(YeP YRl late Closed _ _ _ _ _ _(proj1 M1)E ltac:(unfold clear_effect in Eff;apply andb_true_iff in Eff as(Name&_);apply bool_decide_spec in Name;subst f;vm_compute;reflexivity))as Quiet end.
pose proof(YaU _ _ Closed _ _ _ _(proj1 M1:code(set_locals _(dec_clock s0))=Yi)Quiet Next1);congruence. }
destruct Here as(-> & ->);split;[exact(proj1(proj1(proj1(proj1 Inv0))))|].
intros f0 args0 b0 ls1 rt1 _[-> ->]Enter.
exact(proj2(YjEa _ s0 f0 args0 b0 ls1 rt1 Eff At0 Inv0 Enter)).
Qed.
Theorem YjEc w u:reached Yb4 caller Yzw w ->YjEY w ->FLOOKUP(locals w)(strlit "out")=FLOOKUP(locals caller)(strlit "out") ->evaluate(Yzw,w)=(None,u) -> (exists c,scan_inv c/\Yx u=Yx c/\memaddrs u=memaddrs c/\be u=be c) /\ forall q t,reached Yzw w q t ->YRl q=true ->Ok q t.
Proof.
intros At C Out Run;pose proof(YjEW _ w At)as M.
pose proof scan_checked as Safe;rewrite scan_shape in*;cbn[YjEQ]in Safe;repeat rewrite andb_true_iff in Safe;destruct Safe as(_&Keep&Walk).
pose proof(proj2(proj2(proj1 C)))as Sy;destruct Facts as(Oc&Od&Sd&_).
pose proof(proj1 before_checks)as Closed.
pose proof Run as Run0;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite ?fix_clock_evaluate in Run.
destruct(eval w YjEM)as[val|]eqn:Read;[|discriminate Run];destruct(bool_decide _)eqn:Shape;[|discriminate Run].
assert(V:val=ValWord del).
{ refine(loaded_word w _ val(out+n2w 24)%w del Read _ _).
- unfold Ya in Oc;cbn[eval lookup_kvar extra.OPT_MMAP];rewrite Out,Oc.
change(Some(ValWord(out+(n2w 24+n2w 0))%w)=Some(ValWord(out+n2w 24)%w));now rewrite(proj1 WORD_ADD_0).
- rewrite(Sy _ Sd);exact Od. }
subst val;change(set_locals _ w)with(set_var(strlit "del")(ValWord del)w)in Run;set(c:=set_var(strlit "del")(ValWord del)w)in*.
destruct(evaluate(_,c))as[res e]eqn:Body;injection Run as -> <-.
assert(Invc:scan_inv c).
{ split;[exact(conj(YjDJ O ws item bs pl rows n bo arr tx log buf msg fence first W caller w c eq_refl eq_refl eq_refl(proj1 C))(fun Nz0=>held_data caller w c eq_refl(proj2 C Nz0)))|].
unfold Ya,c;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity. }
pose proof(reached_child _ _ _ _ _ _ At(dec_run(strlit "del")One YjEM(Seq(If scan_guard scan_body panLang.Skip)panLang.Skip)w(ValWord del)Read eq_refl))as Atc.
destruct(Ya2 _ _ _ _ Body)as(mid&If0&Skip0).
rewrite evaluate_eqn in Skip0;cbn[evaluate_body]in Skip0;injection Skip0 as<-.
pose proof(reached_child _ _ _ _ _ _ Atc(seq_left_run _ _ _))as Ati.
assert(G:exists g,eval c scan_guard=Some(ValWord g) /\(g=n2w 0 \/del<>n2w 0)).
{ pose proof If0 as I1;rewrite evaluate_eqn in I1;cbn[evaluate_body]in I1.
destruct(eval c scan_guard)as[[[g]| |]|]eqn:Eg;try discriminate I1;exists g;split;[reflexivity|].
destruct(decide(del=n2w 0))as[E|E];[left|right;exact E].
unfold scan_guard in Eg;cbn[eval lookup_kvar]in Eg;rewrite(proj2 Invc),E in Eg.
change(Some(ValWord(n2w 0:word 64))=Some(ValWord g))in Eg;injection Eg as<-;reflexivity. }
destruct G as(g&Eg&Case).
pose proof(branch_run scan_guard scan_body panLang.Skip c g Eg)as Edge.
assert(Calmc:~stopped(fst(evaluate(If scan_guard scan_body panLang.Skip,c))))by exact(YjBn _ _ _ If0).
split.
- exists mid;split;[|split;[reflexivity|split;reflexivity]].
rewrite evaluate_eqn in If0;cbn[evaluate_body]in If0;rewrite Eg in If0;cbn[ValWord]in If0.
destruct(negb(bool_decide(g=n2w 0)))eqn:On.
+assert(Nz:del<>n2w 0)by(destruct Case as[->|Nz];[discriminate On|exact Nz]).
refine(YjBs[strlit "del"]Y0F YjEP Yb4 caller scan_inv scan_invariant(fun p s t L A I R=>step_keeps p s t Nz L A I R)_ scan_body Keep c mid(reached_child _ _ _ _ _ _ Ati Edge)Invc If0).
intros p u0 f args b ls rt v t Bad;discriminate Bad.
+rewrite evaluate_eqn in If0;cbn[evaluate_body]in If0;injection If0 as<-;exact Invc.
- intros q t In0 Mark.
destruct(Ya5 _ _ _ _ In0)as[(<- &_)|(x1&w1&E1&N1)];[discriminate Mark|].
inversion E1;subst;match goal with R:eval w YjEM=Some ?v0|- _=>assert(v0=ValWord del)by congruence;subst v0 end.
change(set_var(strlit "del")(ValWord del)w)with c in N1.
destruct(Ya5 _ _ _ _ N1)as[(<- &_)|(x2&w2&E2&N2)];[discriminate Mark|].
inversion E2;subst.
2:{ destruct(Ya5 _ _ _ _ N2)as[(<- &_)|(x3&w3&E3&_)];[discriminate Mark|inversion E3]. }
destruct(Ya5 _ _ _ _ N2)as[(<- &_)|(x3&w3&E3&N3)];[discriminate Mark|].
pose proof(YjBl(If scan_guard scan_body panLang.Skip)_ _ _ eq_refl E3)as Prop0.
inversion E3;subst.
match type of N3 with reached(if negb(bool_decide(?g0=_))then _ else _)_ _ _=>match goal with R:eval _ _=Some(ValWord g0) |- _=>pose proof(eq_trans(eq_sym R)Eg)as Eqg;injection Eqg as Eqg;rewrite Eqg in N3,Prop0 end end.
destruct(negb(bool_decide(g=n2w 0)))eqn:On.
+rewrite ?On in Prop0;assert(Nz:del<>n2w 0)by(destruct Case as[->|Nz];[discriminate On|exact Nz]).
refine(YjBv[strlit "del"]YRl late Y0F Y0F YjEP YjEP Yb4 caller scan_inv Ok(proj1 YjEV)Closed scan_invariant(fun p s t L A I R=>step_keeps p s t Nz L A I R)_ _ _ scan_body Walk _ q t(reached_child _ _ _ _ _ _ Ati Edge)_ Invc N3 Mark).
*intros;discriminate.
*intros;discriminate.
*intros p s Cut0 A0 Good0 I0 q0 t0 R0 Mk;exact(YjEb p s Nz Cut0 A0 Good0 I0 q0 t0 R0 Mk).
*intro B;exact(Calmc(Prop0 B)).
+destruct(Ya5 _ _ _ _ N3)as[(<- &_)|(x4&w4&E4&_)];[discriminate Mark|inversion E4].
Qed.
End Scan.
End Q7h.
Module Qcqz.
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
Import QN QT.
Open Scope N_scope.
Import QU QaM Qdc QJ.
Local Opaque evaluate Yi.
Import QaD QQ.
Import Parameters SourceSemantics.
Import Qax ProtectedGlobal.
Import Q7Z QWD Qa6 Qgn QfR QtJ QbL QbY Qbb QfL Qrl QQj Q22.
Lemma YjEd {F} (s t:state 64 F)dst len ret:mapped s ->Ya s(strlit "dst")dst ->Ya s(strlit "n")len ->w2n dst+128<dimword 64 ->evaluate(YbEj,s)=(Some(panSem.Return ret),t) ->exists k,1<=k<=9+w2n len/\w2n dst+k<=YbHi dst/\ret=ValWord(n2w k) /\globals t=globals s/\YdV s t(w2n dst)k.
Proof.
intros M D Len Fit E;pose proof(proj1 M)as C;destruct(Ybc _ _ _ _ _ _ _ _ E)as(vs&pc&ls&sh&h&mid&last&Args&Look&Header&Tail& ->).
cbn[OPT_MMAP eval]in Args;rewrite D,Len in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "rlp_write_header")=Some([(strlit "dst",One);(strlit "base",One);(strlit "n",One)],(Yh guestFn_rlp_write_header,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite C,Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Header with evaluate(_,?st)=_=>set(entry:=st)in*end.
assert(Base:Ya entry(strlit "dst")dst)by(unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Nn:Ya entry(strlit "n")len)by(unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(YbEJ entry mid dst len h C Base Nn ltac:(lia)Header)as(width&Small& -> &G&Prefix).
lazymatch type of Tail with evaluate(_,?st)=_=>set(bound:=st)in*end.
destruct(YaE YbEk _ bound last ret eq_refl Tail)as(u&Copy&Ret).
assert(Db:Ya bound(strlit "dst")dst)by(unfold bound,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact D).
assert(Nb:Ya bound(strlit "n")len)by(unfold bound,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Len).
assert(Hb:Ya bound(strlit "h")(n2w width))by(unfold bound,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Mb:mapped bound)by exact(YI _ entry _ _ Header M).
destruct(YbHj bound u dst len width Mb Db Hb Nb(proj2 Small)Fit Copy)as(End&L&G' &Bytes).
assert(V:eval u(Op asm.Add[loc "h";loc "n"])=Some(ValWord(n2w(width+w2n len)))).
{ cbn[eval loc OPT_MMAP];rewrite L,Hb,Nb;change(Some(ValWord(n2w width+(len+n2w 0))%w)=Some(ValWord(n2w(width+w2n len))));rewrite(proj1 WORD_ADD_0),<-word_add_n2w,n2w_w2n;reflexivity. }
destruct(Yml u last _ _ _ V Ret)as(-> & ->).
exists(width+w2n len);split;[lia|split;[lia|split;[reflexivity|split;[exact(eq_trans G' G)|]]]];intros a Outside;change(memory u a=memory s a);rewrite Bytes by(destruct Outside;[left|right];lia).
apply Prefix;destruct Outside;[left|right];lia.
Qed.
Theorem YjEe {F} (s t:state 64 F)dst len ret:mapped s ->Ya s(strlit "dst")dst ->Ya s(strlit "n")len ->w2n dst+128<dimword 64 ->evaluate(YND,s)=(Some(panSem.Return ret),t) ->exists k,1<=k<=9+w2n len/\w2n dst+k<=YbHi dst/\ret=ValWord(n2w k) /\globals t=globals s/\YdV s t(w2n dst)k.
Proof.
intros M D Len Fit E;eapply(YbEn s t dst len ret);[exact D|exact Len| | |exact E].
- intros(R&G&Mem);exists 1;split;[lia|split;[unfold YbHi;lia|auto]].
- intros u Cu Dom Du Nu G Mem Run;assert(Mu:mapped u)by(split;[rewrite Cu;apply M|rewrite Dom;apply M]).
destruct(YjEd u t dst len ret Mu Du Nu Fit Run)as(k&Lo&Hi&R&Gu&Outside).
exists k;split;[exact Lo|split;[exact Hi|split;[exact R|split;[congruence|intros a H;rewrite<-Mem;exact(Outside a H)]]]].
Qed.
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
Import QN QT QU QaD QQ Qbb QZr QfL Qax Qdc.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QfL QQj Q22.
Import Parameters.
Lemma YjEf {F} (s u:state 64 F)dest src size p:mapped s ->eval s dest=Some(ValWord p) ->w2n p+128<dimword 64 ->evaluate(YPh(strlit "rlp_encode_bytes")[dest;src;size],s)=(None,u) ->exists bytes,Ya u(strlit "w")(n2w bytes) /\1<=bytes/\w2n p+bytes<=YbHi p/\ globals u=globals s/\YdV s u(w2n p)bytes/\ (exists n,eval s size=Some(ValWord n) /\bytes<=9+w2n n) /\ forall k,k<>strlit "w" ->FLOOKUP(locals u)k=FLOOKUP(locals s)k.
Proof.
intros M D Fit Call;destruct(YbF8 _ _ _ _ Call)as(vs&pc&ls&sh&val&z&Args&Look&Run& ->).
cbn[OPT_MMAP]in Args;rewrite D in Args;destruct(eval s src)as[source|]in Args;[|discriminate Args];destruct(eval s size)as[w|]eqn:SizeRead in Args;[|discriminate Args];injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "rlp_encode_bytes")=Some([(strlit "dst",One);(strlit "src",One);(strlit "n",One)],(YND,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_&&_)%bool eqn:Valid in Look;[injection Look as<- <- <-|discriminate Look].
apply Bool.andb_true_iff in Valid as[_ Shape];apply bool_decide_spec in Shape.
assert(Sh:shape_of w=One)by(repeat match goal with H:list.LIST_REL _(_::_)_|- _=>inversion H;clear H;subst end;cbn in*;auto).
destruct w as[[n]| |];try discriminate Sh.
lazymatch type of Run with evaluate(_,?st)=_=>set(entry:=st)in*end.
assert(Base:Ya entry(strlit "dst")p)by(unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Nn:Ya entry(strlit "n")n)by(unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(YjEe entry z p n val M Base Nn Fit Run)as(k&Lo&Bound& -> &G&Mem).
exists k;split;[unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity|].
split;[exact(proj1 Lo)|split;[exact Bound|split;[exact G|split;[exact Mem|split;[exists n;exact(conj SizeRead(proj2 Lo))|]]]]].
intros key K;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence.
Qed.
Import QagE Q7T Qa7w.
Lemma YjEg {F}(s u:state 64 F)a b dst endp:mapped s ->eval s a=Some(ValWord dst) ->eval s b=Some(ValWord endp) ->w2n dst+9<=w2n endp ->w2n endp+32<dimword 64 ->evaluate(YPh(strlit "rlp_finish_list")[a;b],s)=(None,u) ->exists size,Ya u(strlit "w")(n2w size) /\1<=size/\w2n dst+size<=w2n endp/\ globals u=globals s/\YdV s u(w2n dst)(w2n endp-w2n dst) /\ forall k,k<>strlit "w" ->FLOOKUP(locals u)k=FLOOKUP(locals s)k.
Proof.
intros M A B Lo Fit Call;destruct(YbF8 _ _ _ _ Call)as(vs&pc&ls&sh&val&z&Args&Look&Run& ->).
cbn[OPT_MMAP]in Args;rewrite A,B in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "rlp_finish_list")=Some([(strlit "dst",One);(strlit "payload_end",One)],(Yh guestFn_rlp_finish_list,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
set(n:=w2n endp-(w2n dst+9)).
assert(Off:9+n+w2n dst=w2n endp)by(unfold n;lia).
assert(V:(dst+n2w(9+n))%w=endp)by(rewrite<-(n2w_w2n dst)at 1;rewrite word_add_n2w,N.add_comm,Off,n2w_w2n;reflexivity).
lazymatch type of Run with evaluate(_,?st)=_=>set(entry:=st)in*end.
assert(D:Ya entry(strlit "dst")dst)by(unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(E:Ya entry(strlit "payload_end")(dst+n2w(9+n))%w)by(rewrite V;unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(YdSL entry z dst n val M D E ltac:(lia)Run)as(-> &G&Mem).
pose proof(YbHa(n2w n))as Size.
exists(YkD(n2w n)+n);split;[unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity|].
split;[lia|split;[lia|split;[exact G|split;[intros addr Low;apply Mem;destruct Low;[left|right];lia|]]]].
intros k K;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence.
Qed.
End Qcqz.
Module Qcr0.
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
Import QN QT QU Qbb.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Parameters.
Import QdL.
Local Ltac at_words:=unfold Ya;cbn[set_var set_locals dec_clock locals];rewrite !FLOOKUP_UPDATE;reflexivity||assumption.
Import QagK Qbu QlD.
  Definition Yqc {F}(s:state 64 F)data i:=Y8(memory s)data(i*8).
Definition YjEh {F}(s:state 64 F)data i:=let row:=Yqc s data i in 64+w2n(Y8(memory s)row 16)*33+w2n(Y8(memory s)row 32).
Definition YjEi {F}(s:state 64 F)data n:=n<=4294967296/\forall i,i<n ->let row:=Yqc s data i in w2n(Y8(memory s)row 16)<=1048576/\w2n(Y8(memory s)row 32)<=1073741824.
Fixpoint row_prefix {F}(s:state 64 F)data(n:nat):N:=match n with|O=>16|S i=>row_prefix s data i+YjEh s data(N.of_nat i)end.
Definition YQL {F}(s:state 64 F)data(n:N):=row_prefix s data(N.to_nat n).
Lemma YjEj {F}(s:state 64 F)data i:YQL s data(i+1)=YQL s data i+YjEh s data i.
Proof.
unfold YQL;rewrite N.add_1_r,N2Nat.inj_succ;cbn[row_prefix];now rewrite N2Nat.id.
Qed.
Lemma YjEk {F}(s:state 64 F)data n:YjEi s data n ->forall i,i<=n ->YQL s data i<=16+i*1108344896/\YQL s data i+400<dimword 64.
Proof.
intros(L&Rows).
assert(B:forall i,i<=n ->YQL s data i<=16+i*1108344896).
{ intro i;induction i as[|i Step]using N.peano_ind.
- intros;change(16<=16);lia.
- intro I;rewrite<-N.add_1_r,YjEj.
specialize(Step ltac:(lia));specialize(Rows i ltac:(lia)).
unfold YjEh;cbv zeta in*;lia. }
intros i I;specialize(B i I);split;[exact B|change(dimword 64)with 18446744073709551616;lia].
Qed.
End Qcr0.
Module Qcr1.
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
Import QN QT QU Qbb Qdc.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Parameters.
Import QaZ QdL QaB QagJ.
Local Ltac at_words:=unfold Ya;cbn[set_var set_locals dec_clock locals];rewrite !FLOOKUP_UPDATE;reflexivity||assumption.
Import QagK Qbu QlD.
Import Qcr0 QaFf Qb9H Qa2A QU.
Definition YjEl:=match first_loop(Yh guestFn_logs_encoded_bound)with Some(_,p)=>p|None=>Skip end.
Definition YjEm:exp 64:=Op asm.Add[loc "p";Panop Mul[loc "i";panLang.Const(n2w 8)]].
Lemma YjEn {F}(s:state 64 F)data i v:Ya s(strlit "p")data ->Ya s(strlit "i")(n2w i) ->eval s(panLang.Load One YjEm)=Some v ->v=ValWord(Yqc s data i).
Proof.
intros P I V;unfold Yqc,Y8.
refine(Qb9H.loaded_word _ _ _ _ _ _(Qbu.loaded_word _ _)V).
change(eval s(loc "p")=Some(ValWord data))in P.
change(eval s(loc "i")=Some(ValWord(n2w i)))in I.
unfold YjEm;cbn[eval extra.OPT_MMAP];rewrite P,I.
change(Some(ValWord(data+(n2w i*n2w 8+n2w 0))%w)=Some(ValWord(data+n2w(i*8))%w)).
rewrite(proj1 WORD_ADD_0),word_mul_n2w;reflexivity.
Qed.
Lemma YjEo {F}(s:state 64 F)row off v:Ya s(strlit "log")row ->eval s(Y31 off)=Some v ->v=ValWord(Y8(memory s)row off).
Proof.
intros H E;unfold Y8.
exact(Qb9H.loaded_word _ _ _ _ _(Ybg s _ _(n2w off)H)(Qbu.loaded_word _ _)E).
Qed.
Definition YjEp:=Op asm.Add[loc "total";panLang.Const(n2w 64);Panop Mul[Y31 16;panLang.Const(n2w 33)];Y31 32].
Lemma YjEq {F}(s:state 64 F)row x v:Ya s(strlit "log")row ->Ya s(strlit "total")(n2w x) ->eval s YjEp=Some v ->v=ValWord(n2w(x+64+w2n(Y8(memory s)row 16)*33+w2n(Y8(memory s)row 32))).
Proof.
intros L H E.
change(eval s(loc "total")=Some(ValWord(n2w x)))in H.
assert(A:exists a b,eval s(Y31 16)=Some a/\eval s(Y31 32)=Some b).
{ unfold YjEp in E;cbn[eval extra.OPT_MMAP]in E;rewrite H in E.
destruct(eval s(Y31 16))as[[[a]| | ]|]eqn:X;try discriminate E;destruct(eval s(Y31 32))eqn:Y;try discriminate E;eauto. }
destruct A as(a&b&X&Y).
rewrite(YjEo _ _ _ _ L X)in X;rewrite(YjEo _ _ _ _ L Y)in Y.
assert(T:eval s YjEp=Some(ValWord(n2w(x+64+w2n(Y8(memory s)row 16)*33+w2n(Y8(memory s)row 32))))).
{ apply YaQd;[exact H|reflexivity| |rewrite n2w_w2n;exact Y].
rewrite<-word_mul_n2w,n2w_w2n;cbn[eval extra.OPT_MMAP];rewrite X;reflexivity. }
rewrite T in E;now injection E.
Qed.
Lemma YjEr {F}(s t:state 64 F)data n i x:Ya s(strlit "p")data ->Ya s(strlit "n")n ->Ya s(strlit "i")(n2w i) ->Ya s(strlit "total")(n2w x) ->evaluate(YjEl,s)=(None,t) ->memory t=memory s/\Ya t(strlit "p")data/\Ya t(strlit "n")n/\ Ya t(strlit "i")(n2w(i+1)) /\Ya t(strlit "total")(n2w(x+YjEh s data i)).
Proof.
intros P Nn I T E.
destruct(YdW _ _ _ _ _ _ E)as(v&u&Read&Run& ->).
rewrite(YjEn s data i _ P I Read)in Run.
destruct(Ya2 _ _ _ _ Run)as(z&A&B).
destruct(QaFf.assigned_value _ _ _ _ A)as(y&Y& ->).
set(r:=Yqc s data i)in*;set(a:=set_var(strlit "log")(ValWord r)s)in*.
assert(L:Ya a(strlit "log")r)by(unfold a;at_words).
assert(H:Ya a(strlit "total")(n2w x))by(unfold a;at_words).
pose proof(YjEq a _ x y L H Y)as Ey.
subst y.
destruct(QaFf.assigned_value _ _ _ _ B)as(q&Q& ->).
lazymatch type of Q with eval ?b _=_=>set(d:=b)in*end.
assert(J:Ya d(strlit "i")(n2w i))by(unfold d,a;at_words).
change(eval d(increment(strlit "i")(n2w 1))=Some q)in Q.
rewrite(Ybg _ _ _ _ J),word_add_n2w in Q;injection Q as<-.
unfold YjEh;fold r;cbv zeta.
rewrite !N.add_assoc.
split;[reflexivity|].
repeat split;unfold Ya;rewrite YejG by discriminate;unfold d,a;cbn[set_var locals memory];try rewrite !FLOOKUP_UPDATE;try reflexivity;try assumption.
Qed.
End Qcr1.
Module Qcr2.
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
Import QN QT QU Qbb Qdc.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaA.
Import Parameters.
Import QdL.
Local Ltac at_words:=unfold Ya;cbn[set_var set_locals dec_clock locals];rewrite !FLOOKUP_UPDATE;reflexivity||assumption.
Import QagK QdO QaA Qa1 Qbu QlD.
Import Qcr0 Qb9H Qa2A QU.
Import Qcr1 Quj QfR.
Definition budget_loop:=While(Cmp asm.Less(loc "i")(loc "n"))YjEl.
Lemma YjEs {F}(orig s t:state 64 F)data n i:YjEi orig data n ->i<=n ->memory s=memory orig ->Ya s(strlit "p")data ->Ya s(strlit "n")(n2w n) ->Ya s(strlit "i")(n2w i) ->Ya s(strlit "total")(n2w(YQL orig data i)) ->evaluate(budget_loop,s)=(None,t) ->Ya t(strlit "total")(n2w(YQL orig data n)).
Proof.
intros Bounds;pose proof(proj1 Bounds)as Lim.
remember(clock s)as fuel;revert s i Heqfuel;induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0).
intros s i ->Le Mem P Nn I Tot Run.
pose proof(Yeio s(loc "i")(loc "n")(n2w i)(n2w n)I Nn)as G.
rewrite Yeim in G by lia.
unfold budget_loop in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite G in Run.
destruct(N.ltb_spec i n)as[L|Ge].
- change(negb(bool_decide((n2w 1:word 64)=n2w 0)))with true in Run.
destruct(clock s=?0)eqn:Time in Run;[discriminate|apply N.eqb_neq in Time].
rewrite fix_clock_evaluate in Run.
destruct(evaluate(YjEl,dec_clock s))as[[r|]u]eqn:B in Run.
+pose proof(YfF YjEl eq_refl _ _ _ B)as Ord;destruct r;try discriminate;contradiction.
+pose proof(evaluate_clock _ _ _ _ B)as C;change(clock u<=clock s-1)in C.
destruct(YjEr(dec_clock s)u data(n2w n)i(YQL orig data i)P Nn I Tot B)as(M&Pu&Nu&J&T).
refine(IH(clock u)ltac:(lia)u(i+1)eq_refl ltac:(lia)(eq_trans M Mem)Pu Nu J _ Run).
rewrite YjEj;unfold YjEh,Yqc in T|-*;change(memory(dec_clock s))with(memory s)in T;rewrite Mem in T;exact T.
- assert(i=n)by lia;subst i;injection Run as<-;exact Tot.
Qed.
Definition Ylg {F}(s:state 64 F)logs:=w2n(Y8(memory s)logs 8).
Definition Yl8 {F}(s:state 64 F)logs:=Y8(memory s)logs 0.
Definition receipt_budget {F}(s:state 64 F)logs:=YQL s(Yl8 s logs)(Ylg s logs).
Theorem YjEt {F}(s t:state 64 F)logs val:Ya s(strlit "logs")logs ->YjEi s(Yl8 s logs)(Ylg s logs) ->evaluate(Yh guestFn_logs_encoded_bound,s)=(Some(panSem.Return val),t) ->val=ValWord(n2w(receipt_budget s logs)) /\receipt_budget s logs+400<dimword 64.
Proof.
intros L Limits Run.
split;[|exact(proj2(YjEk _ _ _ Limits _(N.le_refl _)))].
destruct(returned_decl _ _ _ _ _ _ _ Run)as(n&z&Nread&Run1& ->).
pose proof(Qb9H.loaded_word _ _ _ _ _(Ybg s _ _(n2w 8)L)(Qbu.loaded_word _ _)Nread)as NE.
change(n=ValWord(Y8(memory s)logs 8))in NE;subst n.
destruct(returned_decl _ _ _ _ _ _ _ Run1)as(p&z1&Pread&Run2& ->).
lazymatch type of Pread with eval ?st _=_=>set(u:=st)in*end.
assert(Lu:Ya u(strlit "logs")logs)by(unfold u;at_words).
pose proof(Qb9H.loaded_word _ _ _ _ _(Ybg u _ _(n2w 0)Lu)(Qbu.loaded_word _ _)Pread)as PE.
change(p=ValWord(Yl8 s logs))in PE;subst p.
destruct(returned_decl _ _ _ _ _ _ _ Run2)as(total&z2&T&Run3& ->).
destruct(returned_decl _ _ _ _ _ _ _ Run3)as(i&z3&I&Run4& ->).
injection T as<-;injection I as<-.
lazymatch type of Run4 with evaluate(_,?st)=_=>set(head:=st)in*end.
change(evaluate(Seq budget_loop(panLang.Return(loc "total")),head)=(Some(panSem.Return val),z3))in Run4.
destruct(YdA budget_loop _ head z3 val(fun a b w E=>YfF budget_loop eq_refl a b _ E)Run4)as(v&Loop&Tail).
assert(Nn:Ya head(strlit "n")(n2w(Ylg s logs)))by(unfold Ylg;rewrite n2w_w2n;unfold head,u;at_words).
pose proof(YjEs s head v _ _ 0 Limits(N.le_0_l _)eq_refl ltac:(unfold head;at_words)Nn ltac:(unfold head;at_words)ltac:(unfold head;at_words)Loop)as Q.
pose proof(YeLg _ _ _ _ Tail)as R.
change(eval v(loc "total")=Some(ValWord(n2w(receipt_budget s logs))))in Q.
rewrite R in Q;now injection Q.
Qed.
End Qcr2.
Module Qcr3.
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
Import QN QT QU QQ Qbb Qaa Qdc QbB.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Q22.
Import Parameters.
Import QaZ Q22 QdL QagJ.
Local Ltac at_words:=unfold Ya;cbn[set_var set_locals dec_clock locals];rewrite !FLOOKUP_UPDATE;reflexivity||assumption.
Import QagK Qbu QlD.
Import Qcr0 Qa2A QU.
Import Qcqz Qcr1 Qbb.
Theorem YjEu {F}(s t:state 64 F)row topics endp item len i:mapped s ->Ya s(strlit "q")row ->Ya s(strlit "tstart")topics ->Ya s(strlit "t")endp ->Ya s(strlit "log")item ->Ya s(strlit "i")(n2w i) ->Y8(memory s)item 32=len -> (w2n(item+n2w 32)%w+8<=w2n row \/w2n endp<=w2n(item+n2w 32)%w) ->w2n row+9<=w2n topics ->w2n topics+9<=w2n endp ->w2n endp+128<dimword 64 ->evaluate(YdSa,s)=(None,t) ->exists q,Ya t(strlit "q")q/\w2n row<=w2n q<=w2n endp+9+w2n len/\ globals t=globals s/\YdV s t(w2n row)(w2n endp+9+w2n len-w2n row) /\ Ya t(strlit "i")(n2w(i+1)).
Proof.
intros M Q T E L I Field Apart R0 R1 Max Run;assert(Phys:heapEnd+256<dimword 64)by(vm_compute;reflexivity).
destruct(Ya2 _ _ _ _ Run)as(a&Finish&Tail);destruct(Ya2 _ _ _ _ Tail)as(b&Inc&Tail2).
destruct(YjEg s a(loc "tstart")(loc "t")topics endp M T E R1 ltac:(lia)Finish)as(n&Wa&N&End&Ga&A&La).
assert(Ta:Ya a(strlit "tstart")topics)by(unfold Ya;rewrite La by discriminate;exact T).
pose proof(YdSX "r" "tstart" _ _ _ _ Ta Wa Inc)as ->;set(pa:=(topics+n2w n)%w);set(b:=set_var(strlit "r")(ValWord pa)a)in*.
assert(B:Ya b(strlit "r")pa)by(unfold b,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Pa:w2n pa=w2n topics+n)by(unfold pa;apply Yo;lia).
assert(Qb:Ya b(strlit "q")row)by(unfold b,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE,La by discriminate;exact Q).
destruct(Ya2 _ _ _ _ Tail2)as(c&Data&Tail3);destruct(Ya2 _ _ _ _ Tail3)as(d&Inc2&Tail4).
assert(Ma:mapped a)by exact(YI _ _ _ _ Finish M).
destruct(YjEf b c(loc "r")(Y31 24)(Y31 32)pa Ma B ltac:(lia)Data)as(k&Wc&K&Bound&Gc&C& (count&Read&Limit) &Lc).
assert(Lb:Ya b(strlit "log")item)by(unfold b,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE,La by discriminate;exact L).
pose proof(YjEo b item 32 _ Lb Read)as Len.
unfold Y8 in Len,Field;change(memory b)with(memory a)in Len.
rewrite A in Len by(destruct Apart;[left|right];lia).
rewrite Field in Len;injection Len as ->.
unfold YbHi in Bound.
unfold YbHi in Bound.
assert(Rc:Ya c(strlit "r")pa)by(unfold Ya;rewrite Lc by discriminate;exact B).
pose proof(YdSX "r" "r" _ _ _ _ Rc Wc Inc2)as ->;set(pc:=(pa+n2w k)%w);set(d:=set_var(strlit "r")(ValWord pc)c)in*.
assert(Pc:w2n pc=w2n pa+k)by(unfold pc;apply Yo;lia).
assert(Rd:Ya d(strlit "r")pc)by(unfold d,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Qd:Ya d(strlit "q")row)by(unfold d,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE,Lc by discriminate;exact Qb).
destruct(Ya2 _ _ _ _ Tail4)as(e&Compact&Tail5);destruct(Ya2 _ _ _ _ Tail5)as(f&Inc3&Inc4).
destruct(YjEg d e(loc "q")(loc "r")row pc(YI _ _ _ _ Data Ma)Qd Rd ltac:(lia)ltac:(lia)Compact)as(h&We&H&Ce&Ge&Keep&Le).
assert(Qe:Ya e(strlit "q")row)by(unfold Ya;rewrite Le by discriminate;exact Qd).
pose proof(YdSX "q" "q" _ _ _ _ Qe We Inc3)as ->;destruct(YcZ _ _ _ _ Inc4)as(z&ReadI& ->).
assert(Ie:Ya e(strlit "i")(n2w i)).
{ unfold Ya;rewrite Le by discriminate;unfold d;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE,Lc by discriminate.
unfold b;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE,La by discriminate;exact I. }
lazymatch type of ReadI with eval ?y _=_=>assert(Iy:Ya y(strlit "i")(n2w i))by at_words end.
rewrite(Ybg _ _ _ _ Iy),word_add_n2w in ReadI;injection ReadI as<-.
exists(row+n2w h)%w;split;[unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity|].
split;[rewrite Yo by lia;lia|split;[exact(eq_trans Ge(eq_trans Gc Ga))|]].
split;[|at_words].
intros addr Low;change(memory e addr=memory s addr).
rewrite Keep by(destruct Low;[left|right];lia);change(memory c addr=memory s addr).
rewrite C by(destruct Low;[left|right];lia);apply A;destruct Low;[left|right];lia.
Qed.
End Qcr3.
Module Qcr4.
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
Import QN QT QU QQ Qbb Qaa Qdc QbB.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Parameters.
Import QaZ QdL QagI.
Local Ltac at_words:=unfold Ya;cbn[set_var set_locals dec_clock locals];rewrite !FLOOKUP_UPDATE;reflexivity||assumption.
Import QagK QdO QlD.
Import Qcr0 Qa2A QU.
Import Qcr1 QfR.
Import QagH Qbb.
Theorem YjEv {F} g body n(I:N->state 64 F->Prop):ordinary_with_bytes body=true -> (forall j s,j<=n ->I j s ->eval s g=Some(ValWord(if j<?n then n2w 1 else n2w 0))) -> (forall j s,j<=n ->I j s ->I j(dec_clock s)) -> (forall j s t,j<n ->I j s ->evaluate(body,s)=(None,t) ->I(j+1)t) ->forall s t,I 0 s ->evaluate(While g body,s)=(None,t) ->I n t.
Proof.
intros Safe Guard Tick Step s t.
generalize(N.le_0_l n);generalize 0 as i.
remember(clock s)as fuel;revert s Heqfuel;induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0).
intros s ->i Le Is Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite(Guard i s Le Is)in Run.
destruct(N.ltb_spec i n)as[L|Ge].
- change(negb(bool_decide((n2w 1:word 64)=n2w 0)))with true in Run.
destruct(clock s=?0)eqn:Time in Run;[discriminate|apply N.eqb_neq in Time].
rewrite fix_clock_evaluate in Run.
destruct(evaluate(body,dec_clock s))as[[r|]u]eqn:B in Run.
+pose proof(YfF body Safe _ _ _ B)as Ord;destruct r;try discriminate;contradiction.
+pose proof(evaluate_clock _ _ _ _ B)as C;change(clock u<=clock s-1)in C.
exact(IH(clock u)ltac:(lia)u eq_refl(i+1)ltac:(lia)(Step i _ _ L(Tick i s Le Is)B)Run).
- assert(i=n)by lia;subst i;injection Run as<-;exact Is.
Qed.
Definition YjEw {F}(start s:state 64 F)base j:=mapped s/\Ya s(strlit "j")(n2w j) /\ (exists p,Ya s(strlit "t")p/\w2n p=base+j*33) /\ globals s=globals start/\YdV start s base(j*33) /\ forall k,k<>strlit "t" ->k<>strlit "j" ->k<>strlit "w" ->FLOOKUP(locals s)k=FLOOKUP(locals start)k.
Lemma YjEx {F}(start s u:state 64 F)base j:base+(j+1)*33+128<dimword 64 ->YjEw start s base j ->evaluate(topic_step,s)=(None,u) ->YjEw start u base(j+1).
Proof.
intros Fit(M&J& (p&P&Bound) &G&Mem&Local)Run.
destruct(Ya2 _ _ _ _ Run)as(x&Call&Tail);destruct(Ya2 _ _ _ _ Tail)as(y&Advance&Inc).
destruct(YdSO s x(loc "t")YdSQ 32 p M P ltac:(lia)ltac:(lia)Call)as(W&End&Gx&Writes&Kept).
assert(Px:Ya x(strlit "t")p)by(unfold Ya;rewrite Kept by discriminate;exact P).
destruct(YcZ _ _ _ _ Advance)as(v&Read& ->);cbn[eval OPT_MMAP loc]in Read;rewrite Px,W in Read.
change(Some(ValWord(p+(n2w 33+n2w 0))%w)=Some v)in Read;rewrite(proj1 WORD_ADD_0)in Read;injection Read as<-.
destruct(YcZ _ _ _ _ Inc)as(z&Z& ->).
assert(Jx:Ya x(strlit "j")(n2w j))by(unfold Ya;rewrite Kept by discriminate;exact J).
lazymatch type of Z with eval ?y _=_=>assert(Jy:Ya y(strlit "j")(n2w j))by at_words end.
rewrite(Ybg _ _ _ _ Jy),word_add_n2w in Z;injection Z as<-.
split;[exact(YI _ _ _ _ Run M)|split;[at_words|split]].
- exists(p+n2w 33)%w;split;[at_words|rewrite Yo by lia;lia].
- split;[exact(eq_trans Gx G)|split].
+intros a A;change(memory x a=memory start a);rewrite Writes by(destruct A;[left|right];lia).
apply Mem;destruct A;[left|right];lia.
+intros k Kt Kj Kw;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat match goal with|- context[if ?test then _ else _]=>destruct test;try congruence end;rewrite Kept by assumption;apply Local;assumption.
Qed.
Theorem YjEy {F}(s t:state 64 F)p n:mapped s ->Ya s(strlit "t")p ->Ya s(strlit "nt")(n2w n) ->Ya s(strlit "j")(n2w 0) ->n<=1048576 ->w2n p+n*33+128<dimword 64 ->evaluate(While YdSS topic_step,s)=(None,t) ->YjEw s t(w2n p)n.
Proof.
intros M P Nt J Lim Fit.
refine(YjEv YdSS topic_step n(fun i u=>YjEw s u(w2n p)i)eq_refl _ _ _ s t _).
- intros i u Le(_&I&_&_&_&Local).
assert(Nu:Ya u(strlit "nt")(n2w n))by(unfold Ya;rewrite Local by discriminate;exact Nt).
unfold YdSS;rewrite(Yeio u(loc "j")(loc "nt")(n2w i)(n2w n)I Nu),Yeim by lia;reflexivity.
- intros;assumption.
- intros i u v L;apply YjEx;lia.
- split;[exact M|split;[exact J|split;[exists p;split;[exact P|lia]|]]].
split;[reflexivity|split;[intros a _;reflexivity|intros;reflexivity]].
Qed.
End Qcr4.
Module Qcr5.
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
Import QN QT QU QQ Qbb Qaa Qdc.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QQj.
Import Parameters.
Import QaZ QQj QdL QaB QagJ QagI QaCu.
Local Ltac at_words:=unfold Ya;cbn[set_var set_locals dec_clock locals];rewrite !FLOOKUP_UPDATE;reflexivity||assumption.
Import QagK Qbu QlD.
Import Qcr0 Qa2A QU.
Import Qcr1 Qbb.
Import Qcr3 Qcr4.
Definition Y30(lo hi:N)(a:word 64):=w2n a+8<=lo \/hi<=w2n a.
Theorem YjEz {F}(s t:state 64 F)q data i:mapped s ->Ya s(strlit "q")q ->Ya s(strlit "p")data ->Ya s(strlit "i")(n2w i) ->let item:=Yqc s data i in let size:=YjEh s data i in w2n q+size<=heapEnd ->w2n(Y8(memory s)item 16)<=1048576 ->Y30(w2n q)(w2n q+size)(item+n2w 16)%w ->Y30(w2n q)(w2n q+size)(item+n2w 32)%w ->evaluate(YdSP,s)=(None,t) ->exists next,Ya t(strlit "q")next/\w2n q<=w2n next<=w2n q+size/\ globals t=globals s/\YdV s t(w2n q)size/\Ya t(strlit "i")(n2w(i+1)).
Proof.
intros M Q P I item size Max Nt A16 A32 Run.
unfold Y30 in A16,A32.
set(top:=Y8(memory s)item 16)in*;set(len:=Y8(memory s)item 32)in*.
assert(Size:size=64+w2n top*33+w2n len)by reflexivity.
assert(Phys:heapEnd+256<dimword 64)by(vm_compute;reflexivity).
destruct(YdW _ _ _ _ _ _ Run)as(logval&z&ReadLog&Run1& ->).
assert(Logval:logval=ValWord item)by exact(YjEn s data i _ P I ReadLog).
destruct(YdW _ _ _ _ _ _ Run1)as(r&z1&Read&Run2& ->).
set(u:=set_var(strlit "log")logval s)in*.
assert(Qu:Ya u(strlit "q")q)by(unfold u;at_words).
change(eval u(increment(strlit "q")(n2w 9))=Some r)in Read;rewrite(Ybg _ _ _ _ Qu)in Read;injection Read as<-.
set(r:=(q+n2w 9)%w);set(b:=set_var(strlit "r")(ValWord r)u)in*.
assert(R:w2n r=w2n q+9)by(unfold r;apply Yo;lia).
destruct(Yhp _ _ _ _ _ _ _ Run2)as(vs&pc&ls&sh&val&mid&last&Args&Look&Call&Tail& ->).
change(OPT_MMAP(eval b)[loc "r";Y31 0;Const(n2w 20)]=Some vs)in Args.
assert(Rb:Ya b(strlit "r")r)by(unfold b;at_words).
cbn[OPT_MMAP]in Args;change(eval b(loc "r")=Some(ValWord r))in Rb;rewrite Rb in Args;destruct(eval b(Y31 0))as[src|]in Args;[|discriminate Args];injection Args as<-.
assert(Mb:mapped b)by exact M.
assert(Fn:FLOOKUP Yi(strlit "rlp_encode_bytes")=Some([(strlit "dst",One);(strlit "src",One);(strlit "n",One)],(YND,One)))by(vm_compute;reflexivity).
lazymatch type of Look with lookup_code ?cd _ _=_=>change cd with(code b)in Look end;unfold lookup_code in Look;rewrite(proj1 Mb),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in*end.
assert(D:Ya entry(strlit "dst")r)by(unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Nn:Ya entry(strlit "n")(n2w 20))by(unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(YbgH entry mid r(n2w 20)val M D Nn ltac:(change(9<=20<=55);lia)ltac:(lia)Call)as(Val&Fit&G&W).
change(val=ValWord(n2w 21))in Val;subst val;change(w2n r+21<=heapEnd+31)in Fit.
set(c:=set_var(strlit "w")(ValWord(n2w 21))(set_locals(locals b)mid))in*.
destruct(Ya2 _ _ _ _ Tail)as(d&Advance&Decl).
assert(Rc:Ya c(strlit "r")r)by(unfold c,b;at_words).
assert(Wc:Ya c(strlit "w")(n2w 21))by(unfold c;at_words).
pose proof(YdSX "r" "r" c d r 21 Rc Wc Advance)as ->.
set(ts:=(r+n2w 21)%w);set(d:=set_var(strlit "r")(ValWord ts)c)in*.
assert(Ts:w2n ts=w2n r+21)by(unfold ts;apply Yo;lia).
destruct(YdW _ _ _ _ _ _ Decl)as(v&z2&V&Decl2& ->);assert(Vr:Ya d(strlit "r")ts)by(unfold d;at_words).
change(FLOOKUP(locals d)(strlit "r")=Some v)in V;rewrite Vr in V;injection V as<-.
set(e:=set_var(strlit "tstart")(ValWord ts)d)in*.
destruct(YdW _ _ _ _ _ _ Decl2)as(v&z3&V&Decl3& ->).
assert(Re:Ya e(strlit "r")ts)by(unfold e;at_words).
change(eval e(increment(strlit "r")(n2w 9))=Some v)in V;rewrite(Ybg _ _ _ _ Re)in V;injection V as<-.
set(ptr:=(ts+n2w 9)%w);set(f:=set_var(strlit "t")(ValWord ptr)e)in*.
destruct(YdW _ _ _ _ _ _ Decl3)as(nt&z4&ReadNt&Decl4& ->).
destruct(YdW _ _ _ _ _ _ Decl4)as(j&z5&ReadJ&Both& ->).
lazymatch type of Both with evaluate(_,?st)=_=>set(head:=st)in*end.
change(evaluate(Seq(While YdSS topic_step)YdSa,head)=(None,z5))in Both.
destruct(Ya2 _ _ _ _ Both)as(v&Loop&Finish).
assert(Ptr:w2n ptr=w2n ts+9)by(unfold ptr;apply Yo;lia).
assert(Hp:Ya head(strlit "t")ptr)by(unfold head,f;at_words).
assert(Ht:Ya head(strlit "tstart")ts)by(unfold head,f,e;at_words).
assert(Hq:Ya head(strlit "q")q)by(unfold head,f,e,d,c,b,u;at_words).
assert(Mh:mapped head)by exact(YI _ _ _ _ Call M).
assert(Lf:Ya f(strlit "log")item)by(unfold f,e,d,c,b,u;rewrite Logval;at_words).
pose proof(YjEo f item 16 nt Lf ReadNt)as TN.
unfold Y8 in TN;change(memory f)with(memory mid)in TN.
change(YdV s mid(w2n r)21)in W.
rewrite W in TN by(destruct A16;[left|right];lia).
change(nt=ValWord top)in TN.
assert(Nh:Ya head(strlit "nt")(n2w(w2n top)))by(unfold head;rewrite n2w_w2n,TN;at_words).
assert(Jh:Ya head(strlit "j")(n2w 0))by(unfold head;injection ReadJ as<-;at_words).
destruct(YjEy head v ptr(w2n top)Mh Hp Nh Jh Nt ltac:(lia)Loop)as(Mv&_& (endp&End&Interval) &Gv&Mem&Local).
assert(Qv:Ya v(strlit "q")q)by(unfold Ya;rewrite Local by discriminate;exact Hq).
assert(Tv:Ya v(strlit "tstart")ts)by(unfold Ya;rewrite Local by discriminate;exact Ht).
assert(Lv:Ya v(strlit "log")item)by(unfold Ya;rewrite Local by discriminate;unfold head;at_words).
assert(Iv:Ya v(strlit "i")(n2w i))by(unfold Ya;rewrite Local by discriminate;unfold head,f,e,d,c,b,u;at_words).
assert(Field:Y8(memory v)item 32=len).
{ unfold Y8;rewrite Mem by(destruct A32;[left|right];lia).
change(memory head)with(memory mid);rewrite W by(destruct A32;[left|right];lia);reflexivity. }
destruct(YjEu v z5 q ts endp item len i Mv Qv Tv End Lv Iv Field ltac:(destruct A32;[left|right];lia)ltac:(lia)ltac:(lia)ltac:(lia)Finish)as(next&Result&Bound&Gz&Old&Iz).
exists next;split;[repeat(apply Ycy;[discriminate|]);exact Result|split;[lia|split;[exact(eq_trans Gz(eq_trans Gv G))|]]].
split;[|repeat(apply Ycy;[discriminate|]);exact Iz].
intros a Low;change(memory z5 a=memory s a);rewrite Old,Mem by(destruct Low;[left|right];lia).
change(memory mid a=memory s a);apply W;destruct Low;[left|right];lia.
Qed.
End Qcr5.
Module Qcr6.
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
Import QN QT QU QQ Qbb Qdc.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Parameters.
Import QaZ QdL QagI.
Local Ltac at_words:=unfold Ya;cbn[set_var set_locals dec_clock locals];rewrite !FLOOKUP_UPDATE;reflexivity||assumption.
Import QagK QaO Qbu QlD.
Import Qcr0 Qa2A QU.
Import Qcr1 Qbb.
Import Qcr3 Qcr4.
Import Qcr5 Qcr2 Qagn.
Lemma YjF0 {F}(s:state 64 F)data i n:i<=n ->YQL s data i<=YQL s data n.
Proof.
revert i;induction n as[|n IH]using N.peano_ind.
- intros i Le;assert(i=0)by lia;subst;lia.
- intros i Le;destruct(N.eq_dec i(N.succ n))as[->|H];[lia|].
specialize(IH i ltac:(lia));rewrite<-N.add_1_r,YjEj;lia.
Qed.
Definition YjF1 {F}(s:state 64 F)data n lo hi:=forall i,i<n ->let row:=Yqc s data i in Y30 lo hi(data+n2w(i*8))%w/\ Y30 lo hi(row+n2w 16)%w/\Y30 lo hi(row+n2w 32)%w.
Definition row_progress {F}(orig:state 64 F)data n base i(s:state 64 F):=mapped s/\Ya s(strlit "p")data/\Ya s(strlit "n")(n2w n) /\ Ya s(strlit "i")(n2w i) /\globals s=globals orig/\ YdV orig s base(YQL orig data i) /\ exists p,Ya s(strlit "q")p/\base+9<=w2n p<=base+YQL orig data i.
Lemma YjF2 {F}(orig s t:state 64 F)data n base i:YjEi orig data n ->base+YQL orig data n<=heapEnd ->YjF1 orig data n base(base+YQL orig data n) ->i<n ->row_progress orig data n base i s ->evaluate(YdSP,s)=(None,t) ->row_progress orig data n base(i+1)t.
Proof.
intros Limits Room Sources L(M&P&Nn&I&G&Old&q&Q&Bound)Run.
destruct(Sources i L)as(Arr&A&B);unfold Y30 in Arr,A,B.
pose proof(YjF0 orig data(i+1)n ltac:(lia))as Max;rewrite YjEj in Max.
assert(R:Yqc s data i=Yqc orig data i).
{ unfold Yqc,Y8;rewrite Old by lia;reflexivity. }
assert(Keep:forall off,off=16 \/off=32 ->Y8(memory s)(Yqc s data i)off=Y8(memory orig)(Yqc orig data i)off).
{ intros off[->| ->];rewrite R;unfold Y8 at 1 2;rewrite Old by lia;reflexivity. }
assert(Size:YjEh s data i=YjEh orig data i).
{ unfold YjEh;rewrite(Keep 16(or_introl eq_refl)),(Keep 32(or_intror eq_refl));reflexivity. }
destruct(YjEz s t q data i M Q P I ltac:(lia)ltac:(rewrite(Keep 16(or_introl eq_refl));exact(proj1(proj2 Limits i L)))ltac:(unfold Y30;rewrite R;lia)ltac:(unfold Y30;rewrite R;lia)Run)as(next&Next&Span&Gt&W&J).
split;[exact(YI _ _ _ _ Run M)|].
split;[unfold Ya;rewrite(Ybf(strlit "p")YdSP eq_refl _ _ _ Run Logic.I);exact P|].
split;[unfold Ya;rewrite(Ybf(strlit "n")YdSP eq_refl _ _ _ Run Logic.I);exact Nn|].
split;[exact J|split;[exact(eq_trans Gt G)|]].
rewrite YjEj;split;[|exists next;split;[exact Next|lia]].
intros addr H;rewrite W by lia;apply Old;lia.
Qed.
Theorem YjF3 {F}(orig s t:state 64 F)data n base:YjEi orig data n ->base+YQL orig data n<=heapEnd ->YjF1 orig data n base(base+YQL orig data n) ->row_progress orig data n base 0 s ->evaluate(YdUc,s)=(None,t) ->row_progress orig data n base n t.
Proof.
intros Limits Room Sources.
refine(YjEv(Cmp asm.Less(loc "i")(loc "n"))YdSP n(row_progress orig data n base)eq_refl _ _ _ s t).
- intros i u Le(_&_&Nn&I&_);pose proof(proj1 Limits).
rewrite(Yeio u(loc "i")(loc "n")(n2w i)(n2w n)I Nn),Yeim by lia;reflexivity.
- intros;assumption.
- intros i u v L;apply(YjF2 orig u v data n base i Limits Room Sources L).
Qed.
End Qcr6.
Module Qcr7.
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
Import QN QT QU QQ Qbb QfL Qax Qaa Qdc.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaA QfL.
Import Parameters.
Import Qa7w QagE Q7T QdL.
Local Ltac at_words:=unfold Ya;cbn[set_var set_locals dec_clock locals];rewrite !FLOOKUP_UPDATE;reflexivity||assumption.
Import QagK QdO QaO QaA Qa1 Qbu QlD.
Import Qcr0 Qb9H Qa2A QU.
Import Qcr1 Qbb.
Import Qcr3 Qcr4.
Import Qcr5 Qcr2 Qagn.
Import Qcr6.
Theorem YjF4 {F}(s t:state 64 F)dst logs ret:mapped s ->Ya s(strlit "dst")dst ->Ya s(strlit "logs")logs ->YjEi s(Yl8 s logs)(Ylg s logs) ->w2n dst+receipt_budget s logs<=heapEnd ->YjF1 s(Yl8 s logs)(Ylg s logs)(w2n dst)(w2n dst+receipt_budget s logs) ->evaluate(Yh guestFn_encode_logs,s)=(Some(panSem.Return ret),t) ->exists size,1<=size<=receipt_budget s logs/\ret=ValWord(n2w size) /\globals t=globals s/\ YdV s t(w2n dst)(receipt_budget s logs).
Proof.
intros M D L Limits Room Sources Run;assert(Phys:heapEnd+256<dimword 64)by(vm_compute;reflexivity).
destruct(returned_decl _ _ _ _ _ _ _ Run)as(n&z&Nread&Run1& ->).
destruct(returned_decl _ _ _ _ _ _ _ Run1)as(p&z1&Pread&Run2& ->).
destruct(returned_decl _ _ _ _ _ _ _ Run2)as(q&z2&Read&Run3& ->).
lazymatch type of Read with eval ?st _=_=>set(u:=st)in*end.
assert(Du:Ya u(strlit "dst")dst)by(unfold u;at_words).
change(eval u(increment(strlit "dst")(n2w 9))=Some q)in Read;rewrite(Ybg _ _ _ _ Du)in Read;injection Read as<-.
destruct(returned_decl _ _ _ _ _ _ _ Run3)as(i&z3&Iread&Run4& ->).
lazymatch type of Run4 with evaluate(_,?st)=_=>set(head:=st)in*end.
change(evaluate(Seq YdUc YdUf,head)=(Some(panSem.Return ret),z3))in Run4.
destruct(YdA YdUc YdUf head z3 ret(fun a b w E=>YfF YdUc eq_refl a b _ E)Run4)as(v&Loop&Tail).
assert(Dh:Ya head(strlit "dst")dst)by(unfold head;at_words).
set(base:=(dst+n2w 9)%w);assert(Q:Ya head(strlit "q")base)by(unfold head,base;at_words).
assert(Pos:w2n base=w2n dst+9)by(unfold base;apply Yo;lia).
pose proof(Qb9H.loaded_word _ _ _ _ _(Ybg s _ _(n2w 8)L)(Qbu.loaded_word _ _)Nread)as NE.
change(n=ValWord(Y8(memory s)logs 8))in NE.
lazymatch type of Pread with eval ?st _=_=>set(u0:=st)in*end.
assert(Lu:Ya u0(strlit "logs")logs)by(unfold u0;at_words).
pose proof(Qb9H.loaded_word _ _ _ _ _(Ybg u0 _ _(n2w 0)Lu)(Qbu.loaded_word _ _)Pread)as PE.
change(p=ValWord(Yl8 s logs))in PE.
assert(Init:row_progress s(Yl8 s logs)(Ylg s logs)(w2n dst)0 head).
{ split;[exact M|split;[unfold head,u;rewrite PE;at_words|]].
split;[unfold Ylg;rewrite n2w_w2n;unfold head,u,u0;rewrite NE;at_words|].
split;[unfold head;injection Iread as<-;at_words|].
split;[reflexivity|split;[intros a _;reflexivity|exists base;split;[exact Q|]]].
change(w2n dst+9<=w2n base<=w2n dst+16);lia. }
destruct(YjF3 s head v _ _ _ Limits Room Sources Init Loop)as(Mv&_&_&_&Gv&Mem&endp&E&Bound).
change(w2n dst+9<=w2n endp<=w2n dst+receipt_budget s logs)in Bound.
assert(Dv:Ya v(strlit "dst")dst)by(unfold Ya;rewrite(Ybf(strlit "dst")YdUc eq_refl _ _ _ Loop Logic.I);exact Dh).
destruct(Ybc _ _ _ _ _ _ _ _ Tail)as(vs&pc&ls&sh&val&mid&last&Args&Look&Call&R& ->).
change(OPT_MMAP(eval v)[loc "dst";loc "q"]=Some vs)in Args;cbn[OPT_MMAP eval loc]in Args;rewrite Dv,E in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "rlp_finish_list")=Some([(strlit "dst",One);(strlit "payload_end",One)],(Yh guestFn_rlp_finish_list,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 Mv),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
set(payload:=w2n endp-(w2n dst+9));assert(Off:9+payload+w2n dst=w2n endp)by(unfold payload;lia).
assert(V:(dst+n2w(9+payload))%w=endp)by(rewrite<-(n2w_w2n dst)at 1;rewrite word_add_n2w,N.add_comm,Off,n2w_w2n;reflexivity).
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in*end.
assert(De:Ya entry(strlit "dst")dst)by(unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Ee:Ya entry(strlit "payload_end")(dst+n2w(9+payload))%w)by(rewrite V;unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(YdSL entry mid dst payload val Mv De Ee ltac:(lia)Call)as(-> &G&W).
set(size:=YkD(n2w payload)+payload)in*.
lazymatch type of R with evaluate(_,?st)=_=>set(bound:=st)in*end.
assert(Result:eval bound(loc "total")=Some(ValWord(n2w size)))by(unfold bound;cbn[eval loc set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(Yml _ _ _ _ _ Result R)as(-> & ->).
pose proof(YbHa(n2w payload));exists size;split;[unfold size;lia|split;[reflexivity|split;[exact(eq_trans G Gv)|]]].
intros addr Low;change(memory mid addr=memory s addr);rewrite W by(destruct Low;[left|right];lia);exact(Mem addr Low).
Qed.
End Qcr7.
Module Qcr8.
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
Import QN QT QU QQ Qbb QZr Qdc.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Parameters.
Import QdL.
Local Ltac at_words:=unfold Ya;cbn[set_var set_locals dec_clock locals];rewrite !FLOOKUP_UPDATE;reflexivity||assumption.
Import QagK Qbu QlD.
Import Qcr0 Qa2A QU.
Import Qcr1 Qbb.
Import Qcr3 Qcr4.
Import Qcr5 Qcr2 Qagn.
Import Qcr6.
Definition YEx {F}(s:state 64 F)logs(safe:word 64 ->Prop):=safe(logs+n2w 0)%w/\safe(logs+n2w 8)%w/\ YjEi s(Yl8 s logs)(Ylg s logs) /\ forall i,i<Ylg s logs ->let data:=Yl8 s logs in let row:=Yqc s data i in safe(data+n2w(i*8))%w/\safe(row+n2w 16)%w/\safe(row+n2w 32)%w.
Lemma YjF5 {F}(s:state 64 F)logs safe lo hi:YEx s logs safe ->(forall a,safe a ->Y30 lo hi a) ->YjF1 s(Yl8 s logs)(Ylg s logs)lo hi.
Proof.
intros(_&_&_&Rows)Free i L;specialize(Rows i L);cbn zeta in*;intuition.
Qed.
Lemma Y32 {F}(s t:state 64 F)logs safe:YEx s logs safe ->(forall a,safe a ->memory t a=memory s a) ->YEx t logs safe/\receipt_budget t logs=receipt_budget s logs.
Proof.
intros(D&C&(Nmax&Limits)&Rows)Keep.
assert(Data:Yl8 t logs=Yl8 s logs).
{ unfold Yl8,Y8;rewrite Keep by exact D;reflexivity. }
assert(Count:Ylg t logs=Ylg s logs).
{ unfold Ylg,Y8;rewrite Keep by exact C;reflexivity. }
set(p:=Yl8 s logs)in*.
set(n:=Ylg s logs)in*.
assert(Row:forall i,i<n ->Yqc t p i=Yqc s p i).
{ intros i L;unfold Yqc,Y8;rewrite Keep by exact(proj1(Rows i L));reflexivity. }
assert(Fields:forall i,i<n ->forall k,k=16 \/k=32 ->Y8(memory t)(Yqc s p i)k=Y8(memory s)(Yqc s p i)k).
{ intros i L k K;destruct(Rows i L)as(_&X&Y);unfold Y8;destruct K as[-> | ->];rewrite Keep by assumption;reflexivity. }
unfold YEx,receipt_budget;rewrite Data,Count;split.
- split;[exact D|];split;[exact C|];split.
+split;[exact Nmax|];intros i L;cbn zeta;rewrite Row by exact L.
rewrite(Fields i L 16),(Fields i L 32)by auto;apply Limits;exact L.
+intros i L;cbn zeta;rewrite Row by exact L;exact(Rows i L).
- assert(B:forall i,i<=n ->YQL t p i=YQL s p i).
{ intro i;induction i as[|i IH]using N.peano_ind;intro L;[reflexivity|].
rewrite<-N.add_1_r,!YjEj,IH by lia.
assert(L0:i<n)by lia;unfold YjEh;rewrite Row by lia.
rewrite(Fields i L0 16),(Fields i L0 32)by auto;reflexivity. }
apply B;lia.
Qed.
Import Qcr7 Qago.
Lemma YjF6 {F}(s t:state 64 F)p logs:mapped s ->Ya s(strlit "p")p ->Ya s(strlit "logs")logs ->YjEi s(Yl8 s logs)(Ylg s logs) ->w2n p+receipt_budget s logs<=heapEnd ->YjF1 s(Yl8 s logs)(Ylg s logs)(w2n p)(w2n p+receipt_budget s logs) ->evaluate(YdUk,s)=(None,t) ->exists size,Ya t(strlit "w")(n2w size) /\1<=size<=receipt_budget s logs/\globals t=globals s/\YdV s t(w2n p)(receipt_budget s logs) /\ forall k,k<>strlit "w" ->FLOOKUP(locals t)k=FLOOKUP(locals s)k.
Proof.
intros M P Logs Lim Fit Free Call;destruct(YbF8 _ _ _ _ Call)as(vs&pc&ls&sh&val&z&Args&Look&Run& ->).
change(OPT_MMAP(eval s)[loc "p";loc "logs"]=Some vs)in Args;cbn[OPT_MMAP]in Args;change(eval s(loc "p")=Some(ValWord p))in P;rewrite P in Args;change(eval s(loc "logs")=Some(ValWord logs))in Logs;rewrite Logs in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "encode_logs")=Some([(strlit "dst",One);(strlit "logs",One)],(Yh guestFn_encode_logs,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Run with evaluate(_,?st)=_=>set(entry:=st)in*end.
assert(D:Ya entry(strlit "dst")p)by(unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(L:Ya entry(strlit "logs")logs)by(unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(B:receipt_budget entry logs=receipt_budget s logs).
{ unfold receipt_budget,YQL;change(row_prefix entry(Yl8 s logs) (N.to_nat(Ylg s logs))=row_prefix s(Yl8 s logs) (N.to_nat(Ylg s logs))).
generalize(N.to_nat(Ylg s logs));intro i;induction i;[reflexivity|cbn[row_prefix];rewrite IHi;reflexivity]. }
pose proof(YjF4 entry z p logs val M D L Lim)as E;rewrite B in E.
destruct(E Fit Free Run)as(k&Lo& -> &G&W).
exists k;split;[at_words|split;[exact Lo|split;[exact G|split;[exact W|]]]].
intros key K;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence.
Qed.
End Qcr8.
Module Qcr9.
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
Import QN QT QU QaD QQ Qbb Qaa Qdc.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Q22.
Import Parameters.
Import QaZ Q22 QdL QagJ.
Local Ltac at_words:=unfold Ya;cbn[set_var set_locals dec_clock locals];rewrite !FLOOKUP_UPDATE;reflexivity||assumption.
Import QagK Qagn Qef Quu Qago Qagp Qcqz Qcr2 Qcr8 Qcr5 Qcr6.
Lemma YjF7 {F} g val yes no(s t:state 64 F)buf ret:Ya s(strlit "start")(buf+n2w 1)%w ->evaluate(Seq(If g(Seq(StoreByte YdUh val)(panLang.Return yes))Skip)(panLang.Return no),s)=(Some(panSem.Return ret),t) ->globals t=globals s/\YdV s t(w2n buf)1.
Proof.
intros S Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
rewrite(evaluate_eqn(If _ _ _))in Run;cbn[evaluate_body]in Run;destruct(eval s g)as[[[test]| |]|]eqn:G;try discriminate Run;destruct(negb _)in Run.
2:{ rewrite(evaluate_eqn Skip)in Run;pose proof(return_state _ _ _ _ Run)as ->;split;[reflexivity|intros a _;reflexivity]. }
lazymatch type of Run with context[evaluate(?p,s)]=>destruct(evaluate(p,s))as[[res|]z]eqn:Body end.
- injection Run as -> ->;destruct(Yb9U _ _ _ _ _ _ Body)as(u&Put&R);pose proof(return_state _ _ _ _ R)as ->.
assert(D:eval s YdUh=Some(ValWord buf))by(unfold YdUh;cbn[eval OPT_MMAP loc];rewrite S;change(Some(ValWord((buf+n2w 1)-n2w 1)%w)=Some(ValWord buf));rewrite WORD_ADD_SUB;reflexivity).
destruct(YF5 _ _ _ _ buf(w2n buf)1 D ltac:(lia)Put)as(_&Gl&W);split;[exact Gl|exact W].
- destruct(Ya2 _ _ _ _ Body)as(u&_&Bad);rewrite evaluate_eqn in Bad;cbn[evaluate_body]in Bad;destruct(eval u yes);[destruct(_<=?_)|];discriminate Bad.
Qed.
Theorem YjF8 {F}(s t:state 64 F)buf p g yes no ret logs cap(safe:word 64 ->Prop):mapped s ->Ya s(strlit "start")(buf+n2w 1)%w ->Ya s(strlit "p")p ->w2n buf+10<=w2n p ->w2n p<=w2n buf+24 ->Ya s(strlit "logs")logs ->YEx s logs safe ->(forall a,safe a ->Y30(w2n buf)cap a) ->w2n buf+receipt_budget s logs+400<=cap ->cap<=heapEnd ->evaluate(YdUm g yes no,s)=(Some(panSem.Return ret),t) ->YdV s t(w2n buf)(cap-w2n buf).
Proof.
intros M S P Low Fit L Layout Protect Room Cap Run;assert(Phys:heapEnd+256<dimword 64)by(vm_compute;reflexivity).
destruct(YaE YdUj _ _ _ _ eq_refl Run)as(a&Bloom&Rest).
destruct(YaE(YdSW "p" "p")_ _ _ _ eq_refl Rest)as(b&Inc&Tail).
destruct(YjEf s a(loc "p")(loc "bloom")(Const(n2w 256))p M P ltac:(lia)Bloom)as(n&Wa&N&End&Ga&A& (len&Read&Size) &La).
change(Some(ValWord(n2w 256:word 64))=Some(ValWord len))in Read;injection Read as<-.
change(n<=265)in Size.
unfold YbHi in End.
assert(Pa:Ya a(strlit "p")p)by(unfold Ya;rewrite La by discriminate;exact P).
pose proof(YdSX "p" "p" a b p n Pa Wa Inc)as ->;set(pb:=(p+n2w n)%w);set(b:=set_var(strlit "p")(ValWord pb)a)in*.
assert(B:Ya b(strlit "p")pb)by(unfold b;at_words).
assert(Pb:w2n pb=w2n p+n)by(unfold pb;apply Yo;lia).
assert(Sb:Ya b(strlit "start")(buf+n2w 1)%w)by(unfold b,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE,La by discriminate;exact S).
destruct(YaE YdUk _ _ _ _ eq_refl Tail)as(c&Logs&Rest2).
destruct(YaE(YdSW "p" "p")_ _ _ _ eq_refl Rest2)as(d&Inc2&Tail2).
assert(Ma:mapped a)by exact(YI _ _ _ _ Bloom M).
assert(Lb:Ya b(strlit "logs")logs)by(unfold b,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE,La by discriminate;exact L).
destruct(Y32 s b logs _ Layout ltac:(intros addr Free;apply Protect in Free;unfold Y30 in Free;apply A;lia))as(LayoutB&EqB).
pose proof(YjF5 b logs _(w2n pb)(w2n pb+receipt_budget b logs)LayoutB ltac:(intros addr Free;apply Protect in Free;unfold Y30 in*;lia))as Sources.
destruct(YjF6 b c pb logs Ma B Lb(proj1(proj2(proj2 LayoutB)))ltac:(lia)Sources Logs)as(k&Wc&K&Gc&C&Lc).
assert(Pc:Ya c(strlit "p")pb)by(unfold Ya;rewrite Lc by discriminate;exact B).
pose proof(YdSX "p" "p" c d pb k Pc Wc Inc2)as ->;set(pd:=(pb+n2w k)%w);set(d:=set_var(strlit "p")(ValWord pd)c)in*.
assert(Pd:w2n pd=w2n pb+k)by(unfold pd;apply Yo;lia).
assert(D:Ya d(strlit "p")pd)by(unfold d;at_words).
assert(Sd:Ya d(strlit "start")(buf+n2w 1)%w)by(unfold d,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE,Lc by discriminate;exact Sb).
assert(Start:w2n(buf+n2w 1)%w=w2n buf+1)by(apply Yo;lia).
destruct(YaE(YdSY "start" "p")_ _ _ _ eq_refl Tail2)as(e&Compact&Tag).
destruct(YjEg d e(loc "start")(loc "p")(buf+n2w 1)%w pd(YI _ _ _ _ Logs Ma)Sd D ltac:(lia)ltac:(lia)Compact)as(h&We&H&Ce&Ge&Keep&Le).
assert(Se:Ya e(strlit "start")(buf+n2w 1)%w)by(unfold Ya;rewrite Le by discriminate;exact Sd).
destruct(YjF7 _ _ _ _ e t buf ret Se Tag)as(_&W).
intros addr Away;rewrite W,Keep by lia;change(memory c addr=memory s addr).
rewrite C by lia;apply A;lia.
Qed.
End Qcr9.
Module QcrA.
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
Import QN QT QU Qbb Qaa Qdc QbB.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Parameters.
Import QaZ QdL QaB QzO.
Local Ltac at_words:=unfold Ya;cbn[set_var set_locals dec_clock locals];rewrite !FLOOKUP_UPDATE;reflexivity||assumption.
Import QagK.
Import ast.
Import QagL QamO Qbb.
Lemma YjF9 {F}(s:state 64 F)e bit:eval s(Op asm.And[e;Const(n2w 2047)])=Some bit ->exists w,bit=ValWord w/\w2n w<=2047.
Proof.
cbn[eval OPT_MMAP];destruct(eval s e)as[[[v]| | ]|];try discriminate.
intro E;change(Some(ValWord(n2w(N.land(w2n v)(N.ones 11))))=Some bit)in E.
rewrite N.land_ones in E;injection E as<-;eexists;split;[reflexivity|].
rewrite w2n_n2w,N.mod_small by(change(dimword 64)with 18446744073709551616;pose proof(N.mod_lt(w2n v)(2^11)ltac:(discriminate));change(2^11)with 2048 in*;lia).
pose proof(N.mod_lt(w2n v)2048 ltac:(discriminate));change(2^11)with 2048;lia.
Qed.
Lemma YjFA {F}(s t:state 64 F)bloom:Ya s(strlit "bloom")bloom ->w2n bloom<=heapEnd ->evaluate(YdSd,s)=(None,t) ->Ya t(strlit "bloom")bloom/\YdV s t(w2n bloom)256.
Proof.
intros B Fit Run.
destruct(YdW _ _ _ _ _ _ Run)as(bit&z&Bit&Run1& ->).
destruct(YdW _ _ _ _ _ _ Run1)as(index&z1&Idx&Run2& ->).
destruct(YdW _ _ _ _ _ _ Run2)as(byte&z2&Shift&Run3& ->).
lazymatch type of Shift with eval ?st _=_=>set(u:=st)in*end.
change(eval u(panLang.Shift ast.Lsr(loc "bit_index")(Const(n2w 3)))=Some byte)in Shift.
cbn[eval loc]in Shift;unfold u in Shift;cbn[set_var set_locals locals]in Shift;rewrite FLOOKUP_UPDATE in Shift.
destruct(YjF9 _ _ _ Bit)as(x& -> &Small).
cbn[eval loc OPT_MMAP set_var set_locals locals]in Idx;rewrite FLOOKUP_UPDATE in Idx.
change(Some(ValWord(n2w 2047-x)%w)=Some index)in Idx;injection Idx as<-.
injection Shift as<-.
set(w:=(n2w 2047-x)%w).
set(offset:=word_lsr w 3).
assert(Range:w2n offset<=255).
{ unfold offset;rewrite w2n_lsr;change(w2n w/8<=255).
unfold w;rewrite YdlX by exact Small.
change(w2n(n2w 2047:word 64))with 2047;rewrite w2n_n2w,N.mod_small by(change(dimword 64)with 18446744073709551616;lia);lia. }
destruct(YdW _ _ _ _ _ _ Run3)as(bv&z3&_&Stage& ->).
lazymatch type of Stage with evaluate(_,?st)=_=>set(head:=st)in*end.
destruct(Ya2 _ _ _ _ Stage)as(a&Store&Advance);destruct(YcZ _ _ _ _ Advance)as(v&_& ->).
assert(Bh:Ya head(strlit "bloom")bloom)by(unfold head,u;at_words).
assert(Off:Ya head(strlit "byte_index")offset)by(unfold head,u,offset;at_words).
assert(Addr:eval head(Op asm.Add[loc "bloom";loc "byte_index"])=Some(ValWord(bloom+offset)%w))by(cbn[eval loc OPT_MMAP];rewrite Bh,Off;change(Some(ValWord(bloom+(offset+n2w 0))%w)=Some(ValWord(bloom+offset)%w));rewrite(proj1 WORD_ADD_0);reflexivity).
assert(Room:w2n bloom+w2n offset<dimword 64)by(assert(Phys:heapEnd+2305843009213693951<dimword 64)by(vm_compute;reflexivity);lia).
assert(Pos:w2n(bloom+offset)%w=w2n bloom+w2n offset)by(rewrite<-(n2w_w2n offset)at 1;apply Yo;lia).
destruct(YF5 _ _ _ _ _(w2n bloom+w2n offset)1 Addr ltac:(lia)Store)as(L&_&W).
split;[repeat(apply Ycy;[discriminate|]);unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE,L;exact Bh|].
intros a' Low;change(memory a a'=memory s a');apply W;destruct Low;[left|right];lia.
Qed.
Theorem YjFB {F}(s t:state 64 F)bloom:Ya s(strlit "bloom")bloom ->w2n bloom<=heapEnd ->evaluate(While YdSe YdSd,s)=(None,t) ->YdV s t(w2n bloom)256.
Proof.
intros B Fit Run;assert(Inv:Ya t(strlit "bloom")bloom/\YdV s t(w2n bloom)256).
{ refine(YbnV(fun u=>Ya u(strlit "bloom")bloom/\YdV s u(w2n bloom)256)YdSe YdSd eq_refl(fun _ H=>H)_ s t _ Run).
- intros u v(U&Old)E;destruct(YjFA u v bloom U Fit E)as(V&W);split;[exact V|intros a Low;rewrite W by exact Low;apply Old,Low].
- split;[exact B|intros a _;reflexivity]. }
exact(proj2 Inv).
Qed.
End QcrA.
Module QcrB.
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
Import QN QT QU QaD QQ Qbb Qdc QbB.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QeZ QaY QaA.
Import Parameters.
Import QaZ QdL QaB QzO.
Local Ltac at_words:=unfold Ya;cbn[set_var set_locals dec_clock locals];rewrite !FLOOKUP_UPDATE;reflexivity||assumption.
Import QagK QdO QaO QaA Qa1.
Import ast.
Import Qae QagL QaI3 QaS7 Qad QaI1 QCX Qgc Qcr QaP QaY Quu QcrA QagM QagN QpZ.
Lemma YjFC {F}(s t:state 64 F)st pad front dst n:mapped s ->Yb6 s st pad front ->Ya s(strlit "n")(n2w n) ->Ya s(strlit "h")dst ->n<dimword 64 ->w2n dst+32<=dimword 64 ->evaluate(YdSh,s)=(None,t) ->forall a,w2n front<=w2n a ->w2n dst+32<=w2n a ->memory t a=memory s a.
Proof.
intros M(St&Pad&Al&Ap&Sp&Pf)Nn Out Fit Room Call.
destruct(YbM _ _ _ _ _ Call Logic.I)as(vs&pc&ls&sh&val&z&Args&Look&Run&_& ->).
change(OPT_MMAP(eval s)[loc "entry";loc "n";loc "h"]=Some vs)in Args;cbn[OPT_MMAP eval loc]in Args;rewrite Nn,Out in Args.
destruct(FLOOKUP(locals s)(strlit "entry"))as[v|]in Args;[injection Args as<-|discriminate Args].
assert(Fn:FLOOKUP Yi(strlit "keccak256")=Some([(strlit "p",One);(strlit "n",One);(strlit "out",One)],(hash_body,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
intros a High Low;lazymatch type of Run with evaluate(_,?entry)=_=>apply(YbnG entry z st pad dst n val(proj1 M)St Pad eq_refl eq_refl Fit Al Ap ltac:(pose proof(w2n_lt front);lia)ltac:(pose proof(w2n_lt front);lia)Room Run(Yja a(memory entry a)))end.
- unfold Yy8,YiA,YnO;cbn[Yja cells];repeat split;intros x Eq Over;subst x;lia.
- reflexivity.
Qed.
Theorem YjFD {F}(s t:state 64 F)hp bloom st pad front n ret:mapped s ->Yn s hp ->w2n hp<=w2n Yy ->Yb6 s st pad front ->Ya s(strlit "n")(n2w n) ->n<dimword 64 ->Ya s(strlit "bloom")bloom ->w2n bloom<=heapEnd ->evaluate(Yh guestFn_add_to_bloom,s)=(Some(panSem.Return ret),t) ->forall a,w2n front<=w2n a ->w2n Yy<=w2n a ->w2n bloom+256<=w2n a ->memory t a=memory s a.
Proof.
intros M Heap Fit Layout Nn Small B Cap Run.
destruct(Yc5Y _ _ _ hp ret M Heap Run)as(b&fin&Mb&Lb&Data&Alloc&End).
assert(Gb:globals b=globals s)by exact(f_equal snd Data).
assert(Hb:Yn b hp)by(unfold Yn;rewrite Gb;exact Heap).
destruct(Ycd1 b fin(strlit "h")(Const(n2w 32))_ 32 hp ret Mb Hb Fit ltac:(vm_compute;reflexivity)eq_refl Alloc)as(c&last&Mc&Lc&Mem&Hc&Room&Top&Body&Last&_&Gc).
destruct(YaE YdSh _ _ _ _ eq_refl Body)as(u&Hash&Tail).
assert(Nc:Ya c(strlit "n")(n2w n))by(unfold Ya;rewrite Lc,FLOOKUP_UPDATE,Lb,FLOOKUP_UPDATE;exact Nn).
assert(Bc:Ya c(strlit "bloom")bloom)by(unfold Ya;rewrite Lc,FLOOKUP_UPDATE,Lb,FLOOKUP_UPDATE;exact B).
assert(Dst:Ya c(strlit "h")hp)by(unfold Ya;rewrite Lc,FLOOKUP_UPDATE;reflexivity).
assert(LayoutC:Yb6 c st pad front)by(unfold Yb6 in*;rewrite Gc,Gb,!FLOOKUP_UPDATE;exact Layout).
pose proof(YjFC c u st pad front hp n Mc LayoutC Nc Dst Small ltac:(change(w2n(n2w 32:word 64))with 32 in*;pose proof(w2n_lt Yy);lia)Hash)as W.
assert(Bu:Ya u(strlit "bloom")bloom)by(unfold Ya;rewrite(Ybf(strlit "bloom")YdSh eq_refl _ _ _ Hash Logic.I);exact Bc).
destruct(returned_decl _ _ _ _ _ _ _ Tail)as(idx&z&_&Both& ->).
set(head:=set_var(strlit "idx")idx u)in*;assert(Bh:Ya head(strlit "bloom")bloom)by(unfold head;at_words).
destruct(YdA(While YdSe YdSd)_ head z ret(fun a b w E=>YfF(While YdSe YdSd)eq_refl a b _ E)Both)as(v&Loop&Tail2).
destruct(YaE Yc5P _ _ _ _ eq_refl Tail2)as(e&Release&R).
pose proof(YI _ _ _ _ Hash Mc)as Mu;pose proof(YI _ head _ _ Loop Mu)as Mv.
pose proof(Yc5R v e(proj1 Mv)Release)as Rel;pose proof(return_state _ _ _ _ R)as ->.
intros a High Low Older;rewrite End,Last;change(memory e a=memory s a);rewrite Rel,(YjFB head v bloom Bh Cap Loop a(or_intror Older));change(memory u a=memory s a);rewrite W,Mem by lia;exact(f_equal(fun x=>fst x a)Data).
Qed.
Section Bloom.
Context {F:Type}(origin:state 64 F)(hp out st pad front addr:word 64).
Hypothesis Hi:w2n hp<=w2n Yy.
Hypothesis Cap:w2n out<=heapEnd.
Hypothesis High:w2n front<=w2n addr.
Hypothesis Hlow:w2n Yy<=w2n addr.
Hypothesis Olow:w2n out+256<=w2n addr.
Definition bloom_inv(s:state 64 F):=mapped s/\Ya s(strlit "out")out/\Yn s hp/\ Yb6 s st pad front/\memory s addr=memory origin addr.
Definition bloom_safe p:=forall(s t:state 64 F),bloom_inv s ->evaluate(p,s)=(None,t) ->bloom_inv t.
Lemma bloom_set s k v:k<>strlit "out" ->bloom_inv s ->bloom_inv(set_var k v s).
Proof.
intros Diff(M&O&H&S&W);split;[exact M|split;[unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence|auto]].
Qed.
Lemma bloom_leave s t k:k<>strlit "out" ->bloom_inv t ->bloom_inv(YcU s t k).
Proof.
intros Diff(M&O&H&S&W);split;[exact M|split;[apply Ycy;assumption|auto]].
Qed.
Lemma bloom_dec k sh e q:k<>strlit "out" ->bloom_safe q ->bloom_safe(Dec k sh e q).
Proof. intros K Step s t Inv Run;destruct(YdW _ _ _ _ _ _ Run)as(v&u&_&Tail& ->);apply bloom_leave;[exact K|apply(Step _ _(bloom_set _ _ _ K Inv)Tail)]. Qed.
Lemma bloom_seq p q:bloom_safe p ->bloom_safe q ->bloom_safe(Seq p q).
Proof. intros P Q s t Inv Run;destruct(Ya2 _ _ _ _ Run)as(u&A&B);exact(Q _ _(P _ _ Inv A)B). Qed.
Lemma bloom_while g p:ordinary_with_bytes p=true ->bloom_safe p ->bloom_safe(While g p).
Proof. intros Safe Step;exact(YbnV bloom_inv g p Safe(fun _ H=>H)Step). Qed.
Lemma bloom_assign k e:k<>strlit "out" ->bloom_safe(Assign Local k e).
Proof. intros K s t Inv Run;destruct(YcZ _ _ _ _ Run)as(v&_& ->);apply bloom_set;assumption. Qed.
Lemma bloom_add src width:width<dimword 64 ->bloom_safe(discard "add_to_bloom"[loc "out";src;Const(n2w width)]).
Proof.
intros Small s t(M&O&H&S&W)Call;pose proof(YI _ _ _ _ Call M)as Mt.
destruct(YbM _ _ _ _ _ Call Logic.I)as(vs&pc&ls&sh&val&z&Args&Look&Run&_& ->).
change(OPT_MMAP(eval s)[loc "out";src;Const(n2w width)]=Some vs)in Args;cbn[OPT_MMAP]in Args;change(eval s(loc "out")=Some(ValWord out))in O;rewrite O in Args;destruct(eval s src)as[v|]in Args;[|discriminate Args];injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "add_to_bloom")=Some([(strlit "bloom",One);(strlit "entry",One);(strlit "n",One)],(Yh guestFn_add_to_bloom,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Run with evaluate(_,?en)=_=>set(entry:=en)in*end.
assert(B:Ya entry(strlit "bloom")out)by(unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Nn:Ya entry(strlit "n")(n2w width))by(unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
split;[exact Mt|split;[exact O|split;[exact(YdSl entry z hp val M H Hi Run)|split;[exact(YdSm entry z st pad front val(proj1 M)S Run)|]]]].
exact(eq_trans(YjFD entry z hp out st pad front width val M H Hi S Nn Small B Cap Run addr High Hlow Olow)W).
Qed.
Definition bloom_log_row:=match first_loop(Yh guestFn_logs_bloom)with Some(_,p)=>p|None=>Skip end.
Definition bloom_rows:=While(Cmp asm.Less(loc "i")(loc "n"))bloom_log_row.
Lemma checked_bloom_rows:bloom_safe bloom_rows.
Proof.
unfold bloom_rows,bloom_log_row;cbn[first_loop Yh guestFn_logs_bloom body].
repeat first[apply bloom_while;[reflexivity|]|apply bloom_dec;[discriminate|]|apply bloom_seq|apply bloom_assign;discriminate|apply bloom_add;vm_compute;reflexivity].
Qed.
End Bloom.
Theorem YjFE {F}(s t:state 64 F)hp out st pad front ret:mapped s ->Yn s hp ->w2n hp<=w2n Yy ->Yb6 s st pad front ->Ya s(strlit "out")out ->w2n out<=heapEnd ->evaluate(Yh guestFn_logs_bloom,s)=(Some(panSem.Return ret),t) ->forall addr,w2n front<=w2n addr ->w2n Yy<=w2n addr ->w2n out+256<=w2n addr ->memory t addr=memory s addr.
Proof.
intros M H Hi S O Cap Run addr High Low Old.
destruct(YaE(YGF(loc "out")(Const(n2w 256)))_ _ _ _ eq_refl Run)as(u&Clear&Tail).
assert(Phys:heapEnd+256<dimword 64)by(vm_compute;reflexivity).
destruct(YQv s u(loc "out")(Const(n2w 256))out 256(proj1 M)O eq_refl ltac:(vm_compute;reflexivity)ltac:(lia)Clear)as(L&G&W).
destruct(returned_decl _ _ _ _ _ _ _ Tail)as(n&z&_&Run1& ->).
destruct(returned_decl _ _ _ _ _ _ _ Run1)as(p&z1&_&Run2& ->).
destruct(returned_decl _ _ _ _ _ _ _ Run2)as(i&z2&_&Both& ->).
lazymatch type of Both with evaluate(_,?st)=_=>set(head:=st)in*end.
destruct(YdA bloom_rows _ head z2 ret(fun a b w E=>YfF bloom_rows eq_refl a b _ E)Both)as(v&Loop&Done).
pose proof(return_state _ _ _ _ Done)as ->.
assert(Mu:mapped u)by exact(YI _ _ _ _ Clear M).
assert(Bh:Ya head(strlit "out")out)by(unfold head,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE,L;exact O).
assert(Hh:Yn head hp)by(change(Yn u hp);unfold Yn;rewrite G;exact H).
assert(Sh:Yb6 head st pad front)by(change(Yb6 u st pad front);unfold Yb6;rewrite G;exact S).
assert(Init:bloom_inv s hp out st pad front addr head)by(split;[exact Mu|split;[exact Bh|split;[exact Hh|split;[exact Sh|apply W;right;exact Old]]]]).
exact(proj2(proj2(proj2(proj2(checked_bloom_rows s hp out st pad front addr Hi Cap High Low Old head v Init Loop))))).
Qed.
End QcrB.
Module QcrC.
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
Import QN QT QU QaD QQ Qbb Qdc.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaA.
Import Parameters.
Import QdL.
Local Ltac at_words:=unfold Ya;cbn[set_var set_locals dec_clock locals];rewrite !FLOOKUP_UPDATE;reflexivity||assumption.
Import QagK QaA.
Import ast.
Import Qae QagL QaS7 Qad Qcr QaP QagM QagN QagO Qagp.
Import Qagq Qcr9 QcrB Qcr2 Qcr8 Qcr5.
Definition YrT(front buf a:word 64):=w2n front<=w2n a/\ Y30(w2n buf)(w2n Yy)a.
Lemma YjFF {F}(s t:state 64 F)hp buf p st pad front g y no ret logs:mapped s ->Yn s hp ->w2n hp<=w2n Yy ->Yb6 s st pad front ->Ya s(strlit "start")(buf+n2w 1)%w ->Ya s(strlit "p")p ->w2n buf<=w2n hp ->w2n buf+10<=w2n p ->w2n p<=w2n buf+24 ->Ya s(strlit "logs")logs ->YEx s logs(YrT front buf) ->w2n buf+receipt_budget s logs+400<=w2n hp ->evaluate(YdUp g y no,s)=(Some(panSem.Return ret),t) ->forall addr,YrT front buf addr ->memory t addr=memory s addr.
Proof.
intros M H Fit S Start P Older Lo Bound Logs Data Budget Run.
destruct(Ycd1 s t(strlit "bloom")(Const(n2w 256))_ 256 hp ret M H Fit ltac:(vm_compute;reflexivity)eq_refl Run)as(b&fin&Mb&L&Mem&Hb&Room&Top&Body&Last&_&G).
destruct(YaE YdUo _ _ _ _ eq_refl Body)as(u&Call&Tail).
assert(Ob:Ya b(strlit "bloom")hp)by(unfold Ya;rewrite L,FLOOKUP_UPDATE;reflexivity).
assert(Pb:Ya b(strlit "p")p)by(unfold Ya;rewrite L,FLOOKUP_UPDATE;exact P).
assert(Sb:Ya b(strlit "start")(buf+n2w 1)%w)by(unfold Ya;rewrite L,FLOOKUP_UPDATE;exact Start).
assert(Layout:Yb6 b st pad front)by(unfold Yb6 in*;rewrite G,!FLOOKUP_UPDATE;exact S).
assert(Mu:mapped u)by exact(YI _ _ _ _ Call Mb).
destruct(YbM _ _ _ _ _ Call Logic.I)as(vs&pc&ls&sh&val&z&Args&Look&Bloom&_&Exit).
change(OPT_MMAP(eval b)[loc "logs";loc "bloom"]=Some vs)in Args;cbn[OPT_MMAP eval loc]in Args;rewrite Ob in Args;assert(Lb:Ya b(strlit "logs")logs)by(unfold Ya;rewrite L,FLOOKUP_UPDATE;exact Logs).
rewrite Lb in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "logs_bloom")=Some([(strlit "logs",One);(strlit "out",One)],(Yh guestFn_logs_bloom,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 Mb),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Bloom with evaluate(_,?en)=_=>set(entry:=en)in*end.
assert(O:Ya entry(strlit "out")hp)by(unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Cap:w2n Yy<=heapEnd)by(vm_compute;discriminate||reflexivity).
assert(Keep:forall a,YrT front buf a ->memory u a=memory s a).
{ intros a(High&Free);rewrite Exit;change(memory z a=memory s a).
transitivity(memory entry a);[|exact(f_equal(fun m=>m a)Mem)].
destruct Free as[Low|Hi].
- exact(YdSn entry z _ hp st pad front val Mb Hb Top Layout O ltac:(lia)Bloom a High ltac:(lia)ltac:(lia)).
- exact(YjFE entry z _ hp st pad front val Mb Hb Top Layout O ltac:(lia)Bloom a High Hi ltac:(lia)). }
destruct(Y32 s u logs _ Data Keep)as(DataU&Eq).
pose proof(YjF8 u fin buf p g y no ret logs(w2n Yy)_ Mu ltac:(rewrite Exit;exact Sb)ltac:(rewrite Exit;exact Pb)Lo Bound ltac:(rewrite Exit;exact Lb)DataU(fun a K=>proj2 K)ltac:(lia)Cap Tail)as Frame.
intros a Safe;rewrite Last,Frame;[apply Keep;exact Safe|destruct Safe as(_&Free);unfold Y30 in Free;lia].
Qed.
End QcrC.
Module QcrD.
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
Import QN QT QU QaD QQ Qbb QZq QZr Qaa Qdc QbB.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaA.
Import Parameters.
Import QaZ QdL QagJ.
Local Ltac at_words:=unfold Ya;cbn[set_var set_locals dec_clock locals];rewrite !FLOOKUP_UPDATE;reflexivity||assumption.
Import QagK QdO QaO QaA.
Import ast.
Import Qae QagL Qad Qcr QaP QagM QagN QagO Qagp Qagq QagJ Qago.
Import QcrC Qagr Qcr8 Qcr2 Qcr5.
Lemma YjFG {F}(s t:state 64 F)g p:Ya s(strlit "p")p ->evaluate(YdUs g,s)=(None,t) ->locals t=locals s|+(strlit "w",ValWord(n2w 1)) /\globals t=globals s/\YdV s t(w2n p)1.
Proof.
intros P Run;assert(Arm:forall n,evaluate(YdUr n,s)=(None,t) ->locals t=locals s|+(strlit "w",ValWord(n2w 1)) /\globals t=globals s/\YdV s t(w2n p)1).
{ intros n E;destruct(Ya2 _ _ _ _ E)as(u&Put&SetW);destruct(YcZ _ _ _ _ SetW)as(v& [= <-] & ->).
destruct(YF5(loc "p")_ _ _ p(w2n p)1 P ltac:(lia)Put)as(L&G&W).
split;[cbn[set_var set_locals locals];now rewrite L|split;[exact G|exact W]]. }
rewrite evaluate_eqn in Run;cbn[YdUs evaluate_body]in Run;destruct(eval s g)as[[[test]| |]|]in Run;try discriminate Run;destruct(negb _)in Run;[apply(Arm 1)|apply(Arm 128)];exact Run.
Qed.
Theorem YjFH {F}(s t:state 64 F)buf hp st pad front guard g yes no ret logs:mapped s ->Yn s hp ->w2n buf<=w2n hp<=w2n Yy ->Yb6 s st pad front ->Ya s(strlit "start")(buf+n2w 1)%w ->Ya s(strlit "p")(buf+n2w 10)%w ->Ya s(strlit "logs")logs ->YEx s logs(YrT front buf) ->w2n buf+receipt_budget s logs+400<=w2n hp ->evaluate(receipt_fields guard g yes no,s)=(Some(panSem.Return ret),t) ->forall a,YrT front buf a ->memory t a=memory s a.
Proof.
intros M H Room S St P Logs Data Budget Run;assert(Phys:w2n Yy+256<=heapEnd/\heapEnd+256<dimword 64)by(vm_compute;split;discriminate||reflexivity).
set(p:=(buf+n2w 10)%w)in*;assert(Pos:w2n p=w2n buf+10)by(unfold p;apply Yo;lia).
destruct(YdA(YdUs guard)_ _ _ _(fun a b w E=>YfF(YdUs guard)eq_refl a b _ E)Run)as(u&Status&Tail).
destruct(YaE(YdSW "p" "p")_ _ _ _ eq_refl Tail)as(v&Advance&Tail2).
destruct(YjFG s u guard p P Status)as(L&G&W).
assert(Pu:Ya u(strlit "p")p)by(unfold Ya;rewrite L,FLOOKUP_UPDATE;exact P).
assert(Wu:Ya u(strlit "w")(n2w 1))by(unfold Ya;rewrite L,FLOOKUP_UPDATE;reflexivity).
pose proof(YdSX "p" "p" u v p 1 Pu Wu Advance)as ->;set(p1:=(p+n2w 1)%w);set(v:=set_var(strlit "p")(ValWord p1)u)in*.
assert(V:Ya v(strlit "p")p1)by(unfold v;at_words).
assert(Pos1:w2n p1=w2n p+1)by(unfold p1;apply Yo;lia).
assert(Sv:Ya v(strlit "start")(buf+n2w 1)%w)by(unfold v,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE,L,FLOOKUP_UPDATE;exact St).
destruct(YaE(YPh(strlit "rlp_encode_word")[loc "p";loc "cumulative_gas"])_ _ _ _ eq_refl Tail2)as(x&Word&Tail3).
destruct(YaE(YdSW "p" "p")_ _ _ _ eq_refl Tail3)as(y&Inc&Scope).
assert(Both:evaluate(Y1p(loc "cumulative_gas"),v)=(None,y))by(exact(YdUu _ _ _ _ _ Word Inc)).
assert(Mv:mapped v)by exact(YI _ _ _ _ Status M).
destruct(YbEp v y p1(loc "cumulative_gas")(proj1 Mv)V ltac:(lia)Both)as(n&Size&Py&Gy&Area).
assert(Pos2:w2n(p1+n2w n)%w=w2n p1+n)by(apply Yo;lia).
assert(Sy:Ya y(strlit "start")(buf+n2w 1)%w)by(unfold Ya;rewrite(Ybf(strlit "start")(Y1p(loc "cumulative_gas"))eq_refl _ _ _ Both Logic.I);exact Sv).
assert(Gy':globals y=globals s)by exact(eq_trans Gy G).
assert(Hy:Yn y hp)by(unfold Yn;rewrite Gy';exact H).
assert(Layout:Yb6 y st pad front)by(unfold Yb6;rewrite Gy';exact S).
assert(Lv:Ya v(strlit "logs")logs)by(unfold v,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE,L,FLOOKUP_UPDATE;exact Logs).
assert(Ly:Ya y(strlit "logs")logs)by(unfold Ya;rewrite(Ybf(strlit "logs")(Y1p(loc "cumulative_gas"))eq_refl _ _ _ Both Logic.I);exact Lv).
assert(Keep:forall a,YrT front buf a ->memory y a=memory s a).
{ intros a(_&Free);unfold Y30 in Free;rewrite Area by lia;apply W;lia. }
destruct(Y32 s y logs _ Data Keep)as(DataY&Eq).
pose proof(YjFF y t hp buf _ st pad front g yes no ret logs(YI _ _ _ _ Both Mv)Hy(proj2 Room)Layout Sy Py(proj1 Room)ltac:(lia)ltac:(lia)Ly DataY ltac:(lia)Scope)as Frame.
intros a Safe;rewrite(Frame a Safe);apply Keep;exact Safe.
Qed.
End QcrD.
Module QcrE.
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
Import QN QT QU QQ Qbb Qax Qdc.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Parameters.
Import QdL.
Local Ltac at_words:=unfold Ya;cbn[set_var set_locals dec_clock locals];rewrite !FLOOKUP_UPDATE;reflexivity||assumption.
Import QagK Qa1.
Import ast.
Import Qae QagL QaS7 Qad Qcr QaP QagM QagN QagO Qagp Qagq Qago Qagr Qbc.
Import QVJ QcrD Qcr8 Qcr2 QcrC Qcr5.
Theorem YjFI {F}(s t:state 64 F)hp st pad front ret logs:mapped s ->Yn s hp ->w2n hp<=w2n Yy ->Yb6 s st pad front ->Ya s(strlit "logs")logs ->YEx s logs(YrT front hp) ->evaluate(Yh guestFn_encode_receipt,s)=(Some(panSem.Return ret),t) ->forall addr,YrT front hp addr ->memory t addr=memory s addr.
Proof.
intros M H Fit S Logs Rows Run.
destruct(Ybc _ _ _ _ _ _ _ _ Run)as(vs&pc&ls&sh&val&mid&last&Args&Look&Bound&Alloc& ->).
rewrite(proj1 M)in Look;lazymatch type of Bound with evaluate(_,?en)=_=>pose proof(Yb3 8(strlit "logs_encoded_bound")ltac:(vm_compute;reflexivity)vs pc ls sh Look en mid _(proj1 M)Bound)as Data end.
injection Data as Mem G;lazymatch type of Alloc with evaluate(_,?en)=_=>set(b:=en)in*end.
assert(Mb:mapped b)by exact(YI _ _ _ _ Bound M).
assert(Hb:Yn b hp)by(unfold Yn;change(globals b)with(globals mid);rewrite G;exact H).
change(OPT_MMAP(eval s)[loc "logs"]=Some vs)in Args;cbn[OPT_MMAP eval loc]in Args;rewrite Logs in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "logs_encoded_bound")=Some([(strlit "logs",One)],(Yh guestFn_logs_encoded_bound,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Bound with evaluate(_,?en)=_=>set(entry:=en)in*end.
assert(Le:Ya entry(strlit "logs")logs)by(unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(Y32 s entry logs _ Rows ltac:(intros;reflexivity))as(Re&Eq).
destruct(YjEt entry mid logs val Le(proj1(proj2(proj2 Re)))Bound)as(V&Small).
rewrite Eq in V,Small.
assert(B:Ya b(strlit "bound")(n2w(receipt_budget s logs)))by(unfold b,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE,V;reflexivity).
assert(Sz:eval b YdUw=Some(ValWord(n2w(receipt_budget s logs+400)))).
{ unfold YdUw;cbn[eval OPT_MMAP loc];rewrite B;rewrite<-word_add_n2w;reflexivity. }
destruct(Ycd1 b last(strlit "buf")YdUw _(receipt_budget s logs+400)hp ret Mb Hb Fit Small Sz Alloc)as(c&fin&Mc&Lc&Mcb&Hc&Room&Top&Body&Last&_&Gc).
assert(Buf:Ya c(strlit "buf")hp)by(unfold Ya;rewrite Lc,FLOOKUP_UPDATE;reflexivity).
assert(Layout:Yb6 c st pad front)by(unfold Yb6 in*;rewrite Gc,!FLOOKUP_UPDATE;change(globals b)with(globals mid);rewrite G;exact S).
destruct(returned_decl _ _ _ _ _ _ _ Body)as(start&z&Read&Run1& ->).
change(eval c(increment(strlit "buf")(n2w 1))=Some start)in Read;rewrite(Ybg _ _ _ _ Buf)in Read;injection Read as<-.
set(d:=set_var(strlit "start")(ValWord(hp+n2w 1)%w)c)in*.
assert(St:Ya d(strlit "start")(hp+n2w 1)%w)by(unfold d;at_words).
destruct(returned_decl _ _ _ _ _ _ _ Run1)as(p&z1&Read&Run2& ->).
change(eval d(increment(strlit "start")(n2w 9))=Some p)in Read;rewrite(Ybg _ _ _ _ St),<-WORD_ADD_ASSOC,word_add_n2w in Read;injection Read as<-.
destruct(returned_decl _ _ _ _ _ _ _ Run2)as(w&z2&_&Fields& ->).
lazymatch type of Fields with evaluate(_,?en)=_=>set(head:=en)in*end.
assert(A:Ya head(strlit "start")(hp+n2w 1)%w)by(unfold head,d;at_words).
assert(P:Ya head(strlit "p")(hp+n2w 10)%w)by(unfold head;at_words).
change(evaluate(receipt_fields(YdUx "succeeded")(YdUx "tx_type")YdUy YdUz,head)=(Some(panSem.Return ret),z2))in Fields.
assert(Lh:Ya head(strlit "logs")logs).
{ unfold head,d,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE,Lc,FLOOKUP_UPDATE.
unfold b;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Logs. }
assert(Keep:forall a,YrT front hp a ->memory head a=memory s a).
{ intros a _;change(memory c a=memory s a);rewrite Mcb;exact(f_equal(fun m=>m a)Mem). }
destruct(Y32 s head logs _ Rows Keep)as(Rh&Eqh).
pose proof(YjFH head z2 hp _ st pad front _ _ _ _ ret logs Mc Hc ltac:(lia)Layout A P Lh Rh ltac:(lia)Fields)as Frame.
intros addr Safe;change(memory last addr=memory s addr);rewrite Last;change(memory z2 addr=memory s addr).
rewrite(Frame addr Safe);exact(Keep addr Safe).
Qed.
End QcrE.
Module QcrF.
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
Import QN QT QU QQ Qbb.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Parameters.
Import QdL.
Local Ltac at_words:=unfold Ya;cbn[set_var set_locals dec_clock locals];rewrite !FLOOKUP_UPDATE;reflexivity||assumption.
Import QagK.
Import ast.
Import Qae QagL Qad Qcr QaP QagM QagN QagO Qagp Qagq Qago Qagr.
Import QVJ QcrD Qcr8 Qcr2 QcrC Qcr5.
Import QcrE Qag.
Definition receipt_callee f:=List.existsb(fun g=>bool_decide(f=g))(List.map strlit["add_to_bloom";"alloc";"encode_logs";"encode_receipt";"heap_mark";"heap_release";"keccak256";"keccak_absorb_block";"keccak_f1600";"logs_bloom";"logs_encoded_bound";"memcpy";"memzero";"rlp_be_len";"rlp_encode_bytes";"rlp_encode_list_header";"rlp_encode_word";"rlp_finish_list";"rlp_header_len";"rlp_list_header_len";"rlp_put_be";"rlp_write_header";"trap_with"]).
Lemma YjFJ:List.forallb(Qag.entry_ok(strlit "scratch_ptr")receipt_callee)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Theorem YjFK {F}(s t:state 64 F)hp st pad front ret logs:mapped s ->Yn s hp ->w2n hp<=w2n Yy ->Yb6 s st pad front ->w2n front<=w2n Yy ->Ya s(strlit "logs")logs ->YEx s logs(YrT front hp) ->evaluate(Yh guestFn_encode_receipt,s)=(Some(panSem.Return ret),t) ->FLOOKUP(globals t)(strlit "scratch_ptr")=FLOOKUP(globals s)(strlit "scratch_ptr") /\ forall a,w2n Yy<=w2n a ->memory t a=memory s a.
Proof.
intros M H Fit S Low L Rows Run;split.
- exact(Yap _ _ YjFJ(Yh guestFn_encode_receipt,s)(proj1 M)ltac:(vm_compute;reflexivity)_ _ Run).
- intros a Hi;apply(YjFI s t hp st pad front ret logs M H Fit S L Rows Run a).
split;[lia|right;exact Hi].
Qed.
End QcrF.
Module QcrG.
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
Import QN QT QQ QaP Qh5 Qeg.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QJ QmM Qhl Qgv QaeY Qoz.
Import alignment.
Import Qhf QaM Qdu QkD Qbb.
Import Qc7 ProtectedGlobal.
Import QVJ QaP.
Import QAP Qags QcrF QcrC Qcr8.
Import QWQ QTb Qav.
Definition YjFL f:=outside_transaction f&&negb(bool_decide(f=strlit "encode_receipt")).
Definition YjFM(p:prog 64):=match p with|Dec k _ _ _=>bool_decide(k=strlit "logs") |_=>false end.
Definition Y8j:prog 64:=Eval vm_compute in match enclosing_on_spine YjFM YdV2 YjFL Yb4 with|Some q=>q|None=>Skip end.
Lemma YjFN:enclosing_on_spine YjFM YdV2 YjFL Yb4=Some Y8j.
Proof. vm_compute;reflexivity. Qed.
Lemma YjFO:List.forallb(YaF YdV2 YjFL)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Local Opaque guestAst Yb4 Y8j.
Theorem YjFP {F}(s en:state 64 F):mapped s ->reached Yb4 s(Yh guestFn_encode_receipt)en ->exists u,caller_path YjFM Y8j u Yb4 s/\ reached Y8j u(Yh guestFn_encode_receipt)en.
Proof.
intros M R;exact(Y5z _ _ _ YjFO _ _ YjFN s en _(proj1 M)R encoder_entry_marked).
Qed.
End QcrG.
Module QcrH.
Import alist.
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
Import QN QT QU QQ QaP Qh5 Qeg.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QJ Qaf QmM QG Qhl Qgv QaeY Qoz.
Import alignment.
Import Qhf QaM Qdu QkD Qak Qbb Qaf.
Import Qc7 ProtectedGlobal.
Import QVJ QaP.
Import QAP Qags QcrF QcrC Qcr8.
Import QWQ QbH Qbp Qav.
Import QcrG Qkp.
Definition YjFQ(p:prog 64):=match p with|DecCall _ _ f _ _=>bool_decide(f=strlit "encode_receipt") |_=>false end.
Definition YjFR:prog 64:=Eval vm_compute in match enclosing_on_spine YjFQ YdV2 YjFL Y8j with|Some q=>q|None=>Skip end.
Lemma YjFS:enclosing_on_spine YjFQ YdV2 YjFL Y8j=Some YjFR.
Proof. vm_compute;reflexivity. Qed.
Definition YjFT:list(exp 64):=match YjFR with DecCall _ _ _ a _=>a|_=>[]end.
Definition YjFU:prog 64:=match YjFR with DecCall _ _ _ _ q=>q|_=>Skip end.
Lemma YjFV:YjFR=DecCall(strlit "rc")(Comb[One;One])(strlit "encode_receipt")YjFT YjFU.
Proof. reflexivity. Qed.
Lemma YjFW:excludes_site YdV2 YjFL YjFU=true.
Proof. vm_compute;reflexivity. Qed.
Lemma YjFX {F}(s en:state 64 F):code s=Yi ->reached(Yh guestFn_encode_receipt)s(Yh guestFn_encode_receipt)en ->s=en.
Proof.
intros C At;destruct(Ya5 _ _ _ _ At)as[(_&Eq)|(q&u&Edge&Rest)];[exact Eq|].
exfalso;pose proof(YfB _ _ _ _ C Edge)as Cu.
assert(Ex:excludes_site YdV2 YjFL q=true).
{ change(child_run(DecCall(strlit "bound")One(strlit "logs_encoded_bound")[Var Local(strlit "logs")] (match Yh guestFn_encode_receipt with DecCall _ _ _ _ b=>b|_=>Skip end))s q u)in Edge.
inversion Edge;subst.
- eapply(YeP _ _ YjFO);[exact C|eassumption|reflexivity].
- vm_compute;reflexivity. }
pose proof(YaU _ _ YjFO _ _ _ _ Cu Ex Rest)as Bad.
rewrite encoder_entry_marked in Bad;discriminate.
Qed.
Lemma YjFY {F}(s en:state 64 F):code s=Yi ->reached YjFR s(Yh guestFn_encode_receipt)en ->exists ls rt,QJ.entry_call s(strlit "encode_receipt")YjFT(Yh guestFn_encode_receipt)ls rt/\ en=set_locals ls(dec_clock s).
Proof.
intros C At;rewrite YjFV in At.
destruct(Ya5 _ _ _ _ At)as[(Eq&_)|(q&u&Edge&Rest)];[discriminate Eq|].
pose proof(YfB _ _ _ _ C Edge)as Cu.
inversion Edge;subst.
- match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>pose proof E as(vs&A&L&_)end.
assert(Fn:FLOOKUP Yi(strlit "encode_receipt")=Some([(strlit "tx_type",One);(strlit "succeeded",One);(strlit "cumulative_gas",One);(strlit "logs",One)],(Yh guestFn_encode_receipt,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _ C Fn L)as ->.
eexists _,_;split;[eassumption|symmetry;apply YjFX;assumption].
- pose proof(YaU _ _ YjFO _ _ _ _ Cu YjFW Rest)as Bad.
rewrite encoder_entry_marked in Bad;discriminate.
Qed.
Theorem YjFZ {F}(s en:state 64 F):mapped s ->reached Yb4 s(Yh guestFn_encode_receipt)en ->exists u v ls rt,caller_path YjFM Y8j u Yb4 s/\ caller_path YjFQ YjFR v Y8j u/\ QJ.entry_call v(strlit "encode_receipt")YjFT(Yh guestFn_encode_receipt)ls rt/\ en=set_locals ls(dec_clock v).
Proof.
intros M R;destruct(YjFP s en M R)as(u&U&Rest).
pose proof(YJ _ _(proj1 M)_ _(cut_path_reaches _ _ _ _ _ U))as Cu.
destruct(Y5z _ _ _ YjFO _ _ YjFS u en _ Cu Rest encoder_entry_marked)as(v&V&Tail).
pose proof(YJ _ _ Cu _ _(cut_path_reaches _ _ _ _ _ V))as Cv.
destruct(YjFY v en Cv Tail)as(ls&rt&E&Eq).
exists u,v,ls,rt;auto.
Qed.
Lemma YjFa {F}(s:state 64 F)logs ls rt:code s=Yi ->Ya s(strlit "logs")logs ->QJ.entry_call s(strlit "encode_receipt")YjFT(Yh guestFn_encode_receipt)ls rt ->Ya(set_locals ls(dec_clock s))(strlit "logs")logs.
Proof.
intros C Logs(vs&Args&Look&_).
change(OPT_MMAP(eval s)[panLang.Load One(Op asm.Add[Var Local(strlit "tx");Const(n2w 0)]);Var Local(strlit "succeeded");panLang.Load One(Op asm.Add[Var Global(strlit "bo");Const(n2w 16)]);Var Local(strlit "logs")]=Some vs)in Args.
cbn[OPT_MMAP]in Args;change(eval s(Var Local(strlit "logs"))=Some(ValWord logs))in Logs;rewrite Logs in Args.
repeat match type of Args with context[eval s ?e]=>destruct(eval s e)in Args;[|discriminate Args]end.
injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "encode_receipt")=Some([(strlit "tx_type",One);(strlit "succeeded",One);(strlit "cumulative_gas",One);(strlit "logs",One)],(Yh guestFn_encode_receipt,Comb[One;One])))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite C,Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <-|discriminate Look].
unfold Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity.
Qed.
End QcrH.
Module QcrI.
Import alist.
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
Import QN QT QU QaP Qh5 Qeg.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QJ QmM Qhl Qgv QZ QaeY Qoz.
Import alignment.
Import Qhf QaM Qdu Qbb.
Import Qc7 ProtectedGlobal.
Import QVJ QaP.
Import QcrF QcrC Qcr8.
Import QcrG.
Import QbB QcrH Qb3b Qb9H Qje.
Definition YjFb:exp 64:=Cmp asm.Equal(Var Local(strlit "logs"))(Const(n2w 0)).
Definition YjFc:prog 64:=panLang.Call(Some(Some(Local,strlit "logs"),None))(strlit "lst_new")[Const(n2w 8);Const(n2w 1)].
Definition YjFd:exp 64:=Cmp asm.NotEqual(panLang.Load One(Op asm.Add[Var Local(strlit "out");Const(n2w 32)]))(Const(n2w 0)).
Lemma YjFe:Y8j=Dec(strlit "logs")One(panLang.Load One(Op asm.Add[Var Local(strlit "out");Const(n2w 16)])) (Seq(If YjFb YjFc Skip) (Dec(strlit "succeeded")One(Const(n2w 1)) (Seq(If YjFd(Assign Local(strlit "succeeded")(Const(n2w 0)))Skip)YjFR))).
Proof. reflexivity. Qed.
Lemma YjFf {F}(s t:state 64 F)logs:Ya s(strlit "logs")logs ->logs<>n2w 0 ->evaluate(If YjFb YjFc Skip,s)=(None,t) ->s=t.
Proof.
intros L Nonzero Run.
assert(Ne:bool_decide(logs=n2w 0)=false)by(destruct(bool_decide(logs=n2w 0))eqn:E;[apply bool_decide_spec in E;contradiction|reflexivity]).
assert(G:eval s YjFb=Some(ValWord(n2w 0)))by(unfold YjFb;cbn[eval];rewrite L;cbn[ValWord asm.word_cmp];rewrite Ne;reflexivity).
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite G in Run.
change(evaluate(Skip,s)=(None,t))in Run;rewrite evaluate_eqn in Run;now injection Run.
Qed.
Lemma YjFg {F}(s v:state 64 F)out logs:Ya s(strlit "out")out ->Yl s out 16=panSem.Word logs ->logs<>n2w 0 ->caller_path YjFQ YjFR v Y8j s ->Ya v(strlit "logs")logs/\ memory v=memory s/\globals v=globals s.
Proof.
intros Out Slot Nz Path;rewrite YjFe in Path.
destruct(path_dec _ _ _ _ _ _ _ _ Path eq_refl)as(x&Read&Next).
pose proof(Qb9H.loaded_word s _ _ _ _(Ybg s _ out(n2w 16)Out)Slot Read)as ->.
destruct(path_seq _ _ _ _ _ _ Next eq_refl)as(a&Test&R).
pose proof(YjFf(set_var(strlit "logs")(ValWord logs)s)a logs ltac:(unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity)Nz Test)as<-.
destruct(path_dec _ _ _ _ _ _ _ _ R eq_refl)as(y&Val&Later).
destruct(path_seq _ _ _ _ _ _ Later eq_refl)as(b&Status&Last).
pose proof(YUx _ _ _ _ Last eq_refl)as ->.
destruct(Yb55 _ _ _ _ _ Status)as[Yes|No].
- destruct(YcZ _ _ _ _ Yes)as(z&_&->).
split;[unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity|auto].
- rewrite evaluate_eqn in No;injection No as<-.
split;[unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity|auto].
Qed.
End QcrI.
Module QcrJ.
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
Import QN QT QU Qbb.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Parameters.
Import QdL.
Local Ltac at_words:=unfold Ya;cbn[set_var set_locals dec_clock locals];rewrite !FLOOKUP_UPDATE;reflexivity||assumption.
Import QagK.
Import ast.
Import QagL QaP QagM QagN QagO Qagp Qagq Qago Qagr.
Import QVJ QcrD Qcr8 Qcr2 QcrC Qcr5.
Import Qcr0 Qao.
  Definition YjFh {F}(s:state 64 F)logs(a:word 64):=a=(logs+n2w 0)%w \/a=(logs+n2w 8)%w \/exists i,i<Ylg s logs/\ let data:=Yl8 s logs in let row:=Yqc s data i in a=(data+n2w(i*8))%w \/a=(row+n2w 16)%w \/a=(row+n2w 32)%w.
Lemma YjFi {F}(s:state 64 F)logs safe(next:word 64->Prop):YEx s logs safe ->(forall a,YjFh s logs a ->safe a ->next a) ->YEx s logs next.
Proof.
intros(D&C&Limits&Rows)Step.
split;[apply Step;[left;reflexivity|exact D]|].
split;[apply Step;[right;left;reflexivity|exact C]|].
split;[exact Limits|].
intros i L;specialize(Rows i L);cbn zeta in*.
split;[|split];apply Step;[right;right;exists i;auto|tauto|right;right;exists i;auto|tauto|right;right;exists i;auto|tauto].
Qed.
Theorem YjFj {F}(s t:state 64 F)logs front hp top:YEx s logs(YrT front hp) ->w2n hp<=w2n top -> (forall a,YjFh s logs a ->memory t a=memory s a) ->YEx t logs(YrT front top) /\receipt_budget t logs=receipt_budget s logs.
Proof.
intros Layout Grow Keep.
assert(Both:YEx s logs(fun a=>YjFh s logs a/\YrT front top a)).
{ apply(YjFi s logs _ _ Layout);intros a D(Low&Free);split;[exact D|].
unfold YrT,Y30 in*;lia. }
destruct(Y32 s t logs _ Both(fun a K=>Keep a(proj1 K)))as(Next&Eq).
split;[apply(YjFi t logs _ _ Next);intros a _ K;exact(proj2 K)|exact Eq].
Qed.
End QcrJ.
Module QcrK.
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
Import QN QT QU QaP Qad Qh5 Qeg Qae.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QJ QmM Qhl Qgv QaeY Qoz.
Import alignment.
Import Qhf QaM Qdu Qbb.
Import Qc7 ProtectedGlobal.
Import QVJ Qan QaP.
Import QcrF QcrC Qcr8.
Definition YjFk {F}(en:state 64 F):=forall hp,Yn en hp ->w2n hp<=w2n Yy ->exists logs,Ya en(strlit "logs")logs/\YEx en logs(YrT YG hp).
End QcrK.
Module QcrL.
Import alist.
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
Import QN QT QU QQ QaP Qad Qh5 Qeg Qae.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QJ Qaf QmM Qhl Qgv QZ QaeY Qoz.
Import alignment.
Import Qhf QaM Qdu QkD Qac Qbb Qaf.
Import Qc7 ProtectedGlobal.
Import QVJ Qcr Qan QaP.
Import QAP QcrF QcrC Qcr8.
Import QcrG Qkp.
Import QcrH.
Import QcrI QcrJ Qcr2.
Definition YjFl {F}(s:state 64 F)out logs(base:word 64):=forall u,caller_path YjFM Y8j u Yb4 s ->Ya u(strlit "out")out/\Yl u out 16=panSem.Word logs/\ (exists hp,Yn u hp/\w2n base<=w2n hp<=w2n Yy) /\ forall a,YjFh s logs a ->memory u a=memory s a.
Theorem YjFm {F}(s:state 64 F)out logs base:mapped s ->Yb6 s Yc1 Yc0 YG ->logs<>n2w 0 ->YEx s logs(YrT YG base) ->YjFl s out logs base ->forall en rv t,reached Yb4 s(Yh guestFn_encode_receipt)en ->evaluate(Yh guestFn_encode_receipt,en)=(Some(panSem.Return rv),t) ->FLOOKUP(globals t)(strlit "scratch_ptr")=FLOOKUP(globals en)(strlit "scratch_ptr") /\ forall a,w2n Yy<=w2n a ->memory t a=memory en a.
Proof.
intros M Layout Nz Data Carry en rv t At Run.
pose proof(YdVK s M en At Layout)as Actual.
pose proof(path_mapped _ _ _ _ M At)as Me.
destruct(YjFZ s en M At)as(u&v&ls&rt&U&V&Enter&Eq).
destruct(Carry u U)as(Out&Slot&(hp&Hp&Low&Hi)&Keep).
destruct(YjFg u v out logs Out Slot Nz V)as(L&Mem&G).
pose proof(YJ _ _(proj1 M)_ _(cut_path_reaches _ _ _ _ _ U))as Cu.
pose proof(YJ _ _ Cu _ _(cut_path_reaches _ _ _ _ _ V))as Cv.
assert(Le:Ya en(strlit "logs")logs)by(rewrite Eq;exact(YjFa v logs ls rt Cv L Enter)).
assert(He:Yn en hp)by(unfold Yn;rewrite Eq;change(Yn v hp);unfold Yn;rewrite G;exact Hp).
assert(Ke:forall a,YjFh s logs a ->memory en a=memory s a).
{ intros a In;rewrite Eq;change(memory v a=memory s a);rewrite Mem;exact(Keep a In). }
destruct(YjFj s en logs _ _ hp Data Low Ke)as(Rows&_).
assert(Small:w2n YG<=w2n Yy)by(vm_compute;discriminate).
exact(YjFK en t hp _ _ _ rv logs Me He Hi Actual Small Le Rows Run).
Qed.
End QcrL.
Module QcrM.
Import alist.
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
Import QN QT QaO QaP Qh5 Qeg.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QJ QmM Qhl Qgv QaeY QaO Qoz.
Import alignment.
Import Qhf QaM Qdu QkD Qbb.
Import Qc7 ProtectedGlobal.
Import QVJ QaP.
Import QcrF QcrC Qcr8.
Import Qav.
Import QcrG.
Import QcrJ Qcr2.
Import QaO.
Fixpoint preserves_to(mark:prog 64->bool)k p:bool:=if mark p then true else match p with|Dec name _ _ q|DecCall name _ _ _ q=>negb(bool_decide(k=name)) &&preserves_to mark k q|Seq a b=>framed k a&&preserves_to mark k b|_=>false end.
Lemma path_local {F} mark target(t:state 64 F)p s k:caller_path mark target t p s ->preserves_to mark k p=true ->FLOOKUP(locals t)k=FLOOKUP(locals s)k.
Proof.
intros Path;induction Path as[Hit|name sh e q st v Off V Sh Path IH|a q st mid Off Step Path IH|name sh f args q st pc ls rt v mid Off Enter Call Sv St Path IH];[reflexivity|..];cbn[preserves_to];rewrite Off;intros Test;apply Bool.andb_true_iff in Test as(First&Rest);rewrite(IH Rest).
- exact(unshadowed[k]name st st v ltac:(cbn[List.existsb];apply Bool.negb_true_iff in First;rewrite First;reflexivity)k(or_introl eq_refl)).
- exact(Ybf k a First st mid None Step Logic.I).
- exact(unshadowed[k]name st mid v ltac:(cbn[List.existsb];apply Bool.negb_true_iff in First;rewrite First;reflexivity)k(or_introl eq_refl)).
Qed.
Lemma YjFn:preserves_to YjFM(strlit "out")Yb4=true/\ List.forallb(YaF YjFM Qc7.writer_family)(functions guestAst)=true.
Proof. vm_compute;split;reflexivity. Qed.
Definition YjFo {F}(s:state 64 F)out logs(a:word 64):=a=(out+n2w 16)%w \/YjFh s logs a.
End QcrM.
Module QcrN.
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
Import QN QT QQ Qaj QaP QaI Qh5 Qeg.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QJ Qaf QmM Qhl Qgv QaeY Qoz.
Import alignment.
Import Qhf QaM Qaj Qaq QbA QkD QgF Qbb Qaf.
Import Qav Qc7 ProtectedGlobal.
Import QVJ Qag QaP QagY Qbc Qagu QbD Qdu QaI Qam Qgn.
Import Qab QAP QcrG QEm Qb11.
Definition YjFp p:=counter_store p||arithmetic_read_only Y0q p.
Definition YjFq f:=Y0q f||YUD f||bool_decide(f=strlit "create_ether").
Lemma YjFr:List.forallb(YedM YjFp YjFq)(spine_pieces YjFM Yb4)=true.
Proof. vm_compute;reflexivity. Qed.
Section Before.
Context {F:Type}(s:state 64 F)(bo a:word 64).
Hypothesis M:mapped s.
Hypothesis Bo:FLOOKUP(globals s)(strlit "bo")=Some(ValWord bo).
Hypothesis Apart:forall n,List.In n[0;8;16;48] ->a<>(bo+n2w n)%w.
Definition YjFs(u:state 64 F):=memory u a=memory s a.
Lemma YjFt(x y:state 64 F):Yx y=Yx x ->YjFs x ->YjFs y.
Proof. intros Eq;unfold YjFs;rewrite(f_equal fst Eq:memory y=memory x);auto. Qed.
Lemma YjFu p:counter_store p=true ->Yej Yb4 s YjFs p.
Proof.
intros K u r v At Live W _.
destruct(YdVC p K)as(n&o0&l0& -> &In).
pose proof(proj2(Yai _ _(proj1 block_output_name_checked)_ _ _ _(proj1 M) (proj2(proj2(proj2(proj2 field_prefix_checked))))At))as Name.
rewrite Bo in Name.
unfold YjFs in*;rewrite<-Live.
pose proof(YdJ u(strlit "bo")bo n Name)as A;unfold YfH in A.
set(e:=Op o0 l0:exp 64)in*.
destruct(eval u e)as[val|]eqn:V.
2:{ rewrite evaluate_eqn in W;cbn[evaluate_body]in W;rewrite A,V in W;injection W as _<-;reflexivity. }
destruct(Yxx u _ _ _ V)as[w ->].
destruct r as[res|].
- rewrite evaluate_eqn in W;cbn[evaluate_body]in W;rewrite A,V in W;cbn[ValWord]in W.
destruct(mem_stores _ _ _ _)in W;[discriminate W|injection W as _<-;reflexivity].
- destruct(YbQ _ _ _ _ _ _ A V W)as(_&_&Keep);apply Keep.
exact(Apart n In).
Qed.
Lemma YjFv p f args:YUD f=true ->YcR Yb4 s YjFs p f args.
Proof.
intros Div;unfold YUD in Div;apply bool_decide_spec in Div;subst f.
intros u b ls rt r v At Live Enter E Good;pose proof(YJ _ _(proj1 M)_ _ At)as Cu.
pose proof(YeP YdJS YZF division_has_no_guest_stores u _ _ _ _ _ Cu Enter eq_refl)as Ex.
set(entry:=set_locals ls(dec_clock u))in*.
unfold YjFs in*;rewrite<-Live.
refine(YhE b entry _ Cu _(b,entry)(reached_root _ _)(checked_callee u _ _ _ _ _ Cu Enter)r v E).
split;intros;exfalso;match goal with H:reached b entry ?q ?st|- _=>pose proof(YaU _ _ division_has_no_guest_stores b entry q st Cu Ex H)as Bad;discriminate Bad end.
Qed.
Theorem YjFw: (forall p args,List.In p(YedO YjFp YjFM Yb4) ->YN p(strlit "create_ether")args ->YcR Yb4 s YjFs p(strlit "create_ether")args) ->forall u,caller_path YjFM Y8j u Yb4 s ->memory u a=memory s a.
Proof.
intros Create u Path.
assert(Frame:forall x y,Yj y=Yj x ->YjFs x ->YjFs y).
{ intros x y Eq;unfold YjFs;rewrite(f_equal(@memory _ _)Eq:memory y=memory x);auto. }
refine(QEm.YeYR Yb4 s YjFs Frame YjFM Y8j u _ _ Path(reached_root _ _)_ eq_refl).
refine(YedP _ _ _ YjFt _ _ _ _ YjFr _ _).
- intros p In Leaf;unfold YjFp in Leaf;destruct(counter_store p)eqn:K;[exact(YjFu p K)|].
cbn[orb]in Leaf.
intros w r v Aw Live Ev _.
pose proof(YdD _ YdJR p Leaf w v r(YJ _ _(proj1 M)_ _ Aw)Ev)as Data.
exact(YjFt w v Data Live).
- intros p f args In Allow Here;unfold YjFq in Allow.
destruct(Y0q f)eqn:R.
{ intros w b ls rt r v Aw Live(vs&A&L&Tick)Ev Good.
pose proof(YJ _ _(proj1 M)_ _ Aw)as Cw;rewrite Cw in L.
pose proof(YdJR f R vs b ls rt L(set_locals ls(dec_clock w))v r Cw Ev)as Data.
exact(YjFt _ v Data Live). }
destruct(YUD f)eqn:Dv;[exact(YjFv p f args Dv)|].
cbn[orb]in Allow;apply bool_decide_spec in Allow;subst f;exact(Create p args In Here).
Qed.
End Before.
End QcrN.
Module QcrO.
Import alist.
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
Import QN QT QQ QaP Qh5 Qeg.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QJ Qaf QmM Qhl Qgv QaeY Qoz.
Import alignment.
Import Qhf QaM Qdu QkD Qbb Qaf.
Import Qc7 ProtectedGlobal.
Import QVJ QaP.
Import QcrF QcrC Qcr8.
Import QWQ Qav.
Import QcrG Qkp.
Import QcrH.
Import QDW QTb QOS QY3 QQz QT0.
Definition YjFx:=Seq YtC YBu.
Lemma YjFy:List.forallb(YaF YtS outside_transaction)(functions guestAst)=true/\ enclosing_on_spine YjFM YtS outside_transaction Yb4=Some Y8j/\ enclosing_on_spine YjFQ YtS outside_transaction Y8j=Some YjFR/\ checked_spine YtS outside_transaction YjFR=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem YjFz {F}(s z:state 64 F):mapped s ->reached Yb4 s YjFx z ->exists u v,caller_path YjFM Y8j u Yb4 s/\ caller_path YjFQ YjFR v Y8j u/\ caller_path YtS YjFx z YjFR v.
Proof.
intros M R;destruct YjFy as(Closed&Outer&Inner&Spine).
destruct(Y5z _ _ _ Closed _ _ Outer s z _(proj1 M)R eq_refl)as(u&U&Rest).
pose proof(YJ _ _(proj1 M)_ _(cut_path_reaches _ _ _ _ _ U))as Cu.
destruct(Y5z _ _ _ Closed _ _ Inner u z _ Cu Rest eq_refl)as(v&V&Tail).
pose proof(YJ _ _ Cu _ _(cut_path_reaches _ _ _ _ _ V))as Cv.
exists u,v;split;[exact U|split;[exact V|exact(YWj _ _ Closed _ Spine v z _ Cv Tail eq_refl)]].
Qed.
Definition YjG0(tail:prog 64):=Seq(Store(YR6 false)(YXi false)) (Seq(Store(YR6 true)(YXi true))tail).
Definition YjG1:prog 64:=Dec(strlit "nl")One(panLang.Load One(Op asm.Add[Var Local(strlit "logs");Const(n2w 8)])) (Dec(strlit "lp")One(panLang.Load One(Op asm.Add[Var Local(strlit "logs");Const(n2w 0)]))(Seq YdTR YjFx)).
Lemma YjG2:YjFU=YjG0 YjG1.
Proof. reflexivity. Qed.
End QcrO.
Module QcrP.
Import alist.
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
Import QN QT QU QaP Qad Qh5 Qeg.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QJ QmM Qhl Qgv QaeY Qoz.
Import alignment.
Import Qhf QaM Qdu QkD Qbb.
Import Qc7 ProtectedGlobal.
Import QVJ QaP.
Import QAP QcrF QcrC Qcr8.
Import QbB Qb3b Qb9H.
Import QDW QOS QT0.
Import QcrO Qcr2 Qbu Qxv.
Lemma YjG3 {F}(s z:state 64 F)logs c:Ya s(strlit "logs")logs ->caller_path YtS YjFx z YjG1 s ->Ya z(strlit "nl")c ->w2n c=Ylg s logs.
Proof.
intros L Path Nl;unfold YjG1 in Path.
destruct(path_dec _ _ _ _ _ _ _ _ Path eq_refl)as(n&Read&R).
pose proof(Qb9H.loaded_word _ _ _ _ _(Ybg s _ _(n2w 8)L)(Qbu.loaded_word _ _)Read)as ->.
destruct(path_dec _ _ _ _ _ _ _ _ R eq_refl)as(lp&_&Q).
destruct(path_seq _ _ _ _ _ _ Q eq_refl)as(b&Zero&Last).
pose proof(YUx _ _ _ _ Last eq_refl)as ->.
destruct(YcZ _ _ _ _ Zero)as(w&_&->).
unfold Ya in Nl;cbn[set_var set_locals locals]in Nl;rewrite !FLOOKUP_UPDATE in Nl.
injection Nl as<-;reflexivity.
Qed.
Definition YjG4 {F}(s:state 64 F):=forall high u dst,reached Yb4 s(Store(YR6 high)(YXi high))u ->eval u(YR6 high)=Some(ValWord dst) ->w2n dst<w2n Yy.
Lemma YjG5 {F}(s u v:state 64 F)high logs:code s=Yi ->YjG4 s ->w2n Yy<=w2n(logs+n2w 8)%w ->reached Yb4 s(Store(YR6 high)(YXi high))u ->evaluate(Store(YR6 high)(YXi high),u)=(None,v) ->locals v=locals u/\Ylg v logs=Ylg u logs.
Proof.
intros C Slots High At E.
destruct(YeTF _ _ _ _ E)as(L&_&_&K);split;[exact L|].
unfold Ylg,Y8;rewrite K;[reflexivity|].
intros dst val Ad V.
destruct(YdVE s u _ _ _ C At ltac:(destruct high;reflexivity)V)as(w&->).
split;[intro Eq;pose proof(Slots high u dst At Ad)as Below;subst dst;exact(N.lt_irrefl _(N.le_lt_trans _ _ _ High Below))|exact I].
Qed.
End QcrP.
Module QcrQ.
Import alist.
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
Import QN QT QU QaP Qad Qh5 Qeg.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QJ QmM QG Qhl Qgv QaeY Qoz.
Import alignment.
Import Qhf QaM Qdu QkD Qak Qbb.
Import Qc7 ProtectedGlobal.
Import QVJ QaP.
Import QcrF QcrC Qcr8.
Import QcrH Qb3b.
Import QOS.
Import QcrO Qcr2.
Import QcrP QcrJ Qcr0.
Lemma YjG6 {F}(v z:state 64 F):code v=Yi ->caller_path YtS YjFx z YjFR v ->exists ls rt rv t,QJ.entry_call v(strlit "encode_receipt")YjFT(Yh guestFn_encode_receipt)ls rt/\ evaluate(Yh guestFn_encode_receipt,set_locals ls(dec_clock v))=(Some(panSem.Return rv),t) /\ shape_of rv=Comb[One;One] /\shape_of rv=rt/\ caller_path YtS YjFx z(YjG0 YjG1) (set_var(strlit "rc")rv(set_locals(locals v)t)).
Proof.
intros C Path;rewrite YjFV,YjG2 in Path.
inversion Path;subst.
match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>pose proof E as(vs&A&Look&_)end.
assert(Fn:FLOOKUP Yi(strlit "encode_receipt")=Some([(strlit "tx_type",One);(strlit "succeeded",One);(strlit "cumulative_gas",One);(strlit "logs",One)],(Yh guestFn_encode_receipt,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _ C Fn Look)as ->.
eexists _,_,_,_;split;[eassumption|split;[eassumption|split;[assumption|split;[reflexivity|assumption]]]].
Qed.
Lemma YjG7 {F}(s x z:state 64 F)logs c:code s=Yi ->YjG4 s ->w2n Yy<=w2n(logs+n2w 8)%w ->reached Yb4 s(YjG0 YjG1)x ->caller_path YtS YjFx z(YjG0 YjG1)x ->Ya x(strlit "logs")logs ->Ya z(strlit "nl")c ->w2n c=Ylg x logs.
Proof.
intros C Slots High At Path L Nl;unfold YjG0 in Path,At.
destruct(path_seq _ _ _ _ _ _ Path eq_refl)as(a&A&Later).
destruct(path_seq _ _ _ _ _ _ Later eq_refl)as(b&B&Rest).
destruct(YjG5 s x a false logs C Slots High(reached_child _ _ _ _ _ _ At(seq_left_run _ _ _))A)as(La&Ca).
pose proof(reached_child _ _ _ _ _ _ At(seq_right_run _ _ _ _ A))as Next.
destruct(YjG5 s a b true logs C Slots High(reached_child _ _ _ _ _ _ Next(seq_left_run _ _ _))B)as(Lb&Cb).
rewrite<-Ca,<-Cb;apply(YjG3 b z logs c);[unfold Ya;rewrite Lb,La;exact L|exact Rest|exact Nl].
Qed.
End QcrQ.
Module QcrR.
Import alist.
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
Import QN QT QU QQ QaP Qad Qh5 Qeg.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QJ Qaf QmM Qhl Qgv QaeY Qoz.
Import alignment.
Import Qhf QaM Qdu QkD Qbb Qaf.
Import Qc7 ProtectedGlobal.
Import QVJ Qcr Qan QaP.
Import QcrF QcrC Qcr8.
Import Qkp.
Import QcrH.
Import QcrI.
Import QcrO Qcr2 Qbu.
Import QcrP QcrL QcrJ Qcr0.
Import QY QcrQ.
Theorem YjG8 {F}(s:state 64 F)out logs base:mapped s ->Yb6 s Yc1 Yc0 YG ->logs<>n2w 0 ->YEx s logs(YrT YG base) ->YjFl s out logs base ->YjG4 s ->w2n Yy<=w2n(logs+n2w 8)%w ->forall z c,reached Yb4 s YjFx z ->Ya z(strlit "nl")c ->8*w2n c<dimword 64.
Proof.
intros M Layout Nz Data Carry Slots High z c At Nl.
destruct(YjFz s z M At)as(u&v&U&V&Path).
destruct(Carry u U)as(Out&Slot&Hp&Keep).
destruct(YjFg u v out logs Out Slot Nz V)as(L&Mem&G).
pose proof(reached_trans _ _ _ _ _ _(cut_path_reaches _ _ _ _ _ U)(cut_path_reaches _ _ _ _ _ V))as Rc.
pose proof(YJ _ _(proj1 M)_ _ Rc)as Cv.
destruct(YjG6 v z Cv Path)as(ls&rt&rv&t&Enter&Run&Shape&Result&Post).
rewrite YjFV,YjG2 in Rc.
set(en:=set_locals ls(dec_clock v))in*.
assert(Re:reached Yb4 s(Yh guestFn_encode_receipt)en).
{ eapply reached_child;[exact Rc|eapply bound_run;exact Enter]. }
set(x:=set_var(strlit "rc")rv(set_locals(locals v)t))in*.
assert(Rx:reached Yb4 s(YjG0 YjG1)x).
{ eapply reached_child;[exact Rc|eapply continuation_run;[exact Enter|exact Run|exact Shape|exact Result]]. }
assert(Lx:Ya x(strlit "logs")logs)by(unfold x,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact L).
rewrite(YjG7 s x z logs c(proj1 M)Slots High Rx Post Lx Nl).
assert(Ct:Ylg x logs=Ylg s logs).
{ pose proof(proj2(YjFm s out logs base M Layout Nz Data Carry en rv t Re Run)_ High)as W.
change(memory t(logs+n2w 8)%w=memory v(logs+n2w 8)%w)in W.
rewrite Mem,Keep in W by(right;left;reflexivity).
change(Ylg t logs=Ylg s logs);unfold Ylg,Y8;rewrite W;reflexivity. }
rewrite Ct;destruct Data as(_&_&(Bound&_)&_).
assert(Lim:8*4294967296<dimword 64)by(vm_compute;reflexivity);lia.
Qed.
End QcrR.
Module QcrS.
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
Import QN QT QU QQ QaP Qh5 Qeg.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QJ Qdo QmM Qhl Qgv QZ QaeY Qoz.
Import alignment.
Import Qhf QaM Qaq QkD Qbb.
Import Qdo Qc7 Qdr ProtectedGlobal Qea QaeZ.
Import QVJ QaP QagY Qagu QbD Qdu Qgn.
Import Qab QcrG QcrM QEm Qb11.
Import QcrN QcrL QcrJ Qcr8 QcrC Qkp.
Definition YjG9 {F}(s:state 64 F)out logs:=forall p args,List.In p(YedO YjFp YjFM Yb4) ->YN p(strlit "create_ether")args ->forall a,YjFo s out logs a ->YcR Yb4 s(YjFs s a)p(strlit "create_ether")args.
Theorem YjGA {F}(s:state 64 F)bo out logs base:mapped s ->Ya s(strlit "out")out ->Yl s out 16=panSem.Word logs ->Ykg(Ylf(w2n base))s ->FLOOKUP(globals s)(strlit "bo")=Some(ValWord bo) -> (forall a,YjFo s out logs a ->forall n,List.In n[0;8;16;48] ->a<>(bo+n2w n)%w) ->YjG9 s out logs ->YjFl s out logs base.
Proof.
intros M Out Slot Floor Bo Apart Credits u Path.
assert(Keep:forall a,YjFo s out logs a ->memory u a=memory s a).
{ intros a In;refine(YjFw s bo a M Bo(Apart a In)_ u Path).
intros p args Site Here;exact(Credits p args Site Here a In). }
split;[unfold Ya;rewrite(path_local _ _ _ _ _ _ Path(proj1 YjFn));exact Out|].
split;[unfold Yl;rewrite Keep by(now left);exact Slot|].
split;[|intros a D;apply Keep;right;exact D].
exact(YpQ YjFM Yb4 s u Y8j _(proj2 YjFn) (proj1 M)receipt_heap_track Floor(cut_path_reaches _ _ _ _ _ Path)eq_refl).
Qed.
End QcrS.
Module QcrT.
Import Base Classical.
Import finite_map alist.
Import list.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QN QT QJ.
Import words.
Import Qc7 Qbv QgF Qad QQ Qea Qdr Qa5 Qaq QiP QU.
Import lemmas.
Import panProps.
Import Parameters.
Open Scope N_scope.
Import QZ Qag Q06 QkD.
Local Opaque guestAst Yi Ybe Yd4.
Import QcHZ Q7Q QE2 QDU QAP QgF Qaa QbD Qdr.
Local Opaque guestAst Yi Ybe Yd4.
Import Qan Qad Qaa QE2 QcHa QcrP.
Theorem YjGB {F}(s:state 64 F)bo arr out j:mapped s ->FLOOKUP(globals s)(strlit "bo")=Some(ValWord bo) ->Ya s(strlit "index")(n2w j) ->Yl s bo 32=panSem.Word arr ->w2n YG<=w2n bo ->w2n bo+88<=w2n arr ->w2n arr+16*(j+1)+16<=w2n out ->Ykg(Ylf(w2n out+96))s ->YdUI s out -> (forall p args,YN p(strlit "create_ether")args ->YcR Yb4 s(field_word bo arr)p(strlit "create_ether")args) ->YjG4 s.
Proof.
intros M Bo Id Init Front Above Room Floor Sponge Create high u dst At D.
pose proof(proj1 M)as C.
assert(Iw:Ya u(strlit "index")(n2w j))by(unfold Ya;rewrite(YehM high s u C At);exact Id).
pose proof(Yhpp s bo arr out j(j+1)C Bo Id ltac:(lia)Above Room)as Dest.
assert(Fit:w2n out+96<=w2n Yy)by(destruct Floor as(hp&_&Lo&Hi);lia).
pose proof(w2n_lt Yy)as Top.
pose proof(YdVS s bo arr out M Bo ltac:(lia)ltac:(lia)Floor Sponge Front Create Dest high u At Init)as Keep.
destruct(Yhpn high u j dst Iw D)as(b&p&Bu&Read& ->).
rewrite(proj2(Yai _ _(proj1 block_output_name_checked)_ _ _ _ C receipt_keeps_block_name At)),Bo in Bu.
injection Bu as<-;unfold Yl in Read;unfold field_word in Keep;rewrite Keep in Read;injection Read as<-.
destruct high;rewrite Yo by lia;lia.
Qed.
End QcrT.
Module QcrU.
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
Import QN QT QU QQ QaP Qad Qh5 Qeg Qae.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QJ QmM Qhl Qgv QZ QaeY Qoz.
Import alignment.
Import Qhf QaM Qaq QkD Qbb.
Import Qc7 Qdr ProtectedGlobal Qea.
Import QE2 QVJ Qan QaP QagY Qagu QbD Qdu Qgn.
Import Qab QAP QcrM QEm Qb11.
Import QcrL QcrR QcrO QcrJ Qcr8 QcrC.
Import QcrS QcrT.
Theorem YjGC {F}(s:state 64 F)bo arr out logs hp j:mapped s ->Ya s(strlit "out")out ->Yl s out 16=panSem.Word logs ->logs<>n2w 0 ->w2n Yy<=w2n(logs+n2w 8)%w ->Yn s hp ->w2n out+96<=w2n hp<=w2n Yy ->YdUI s out ->YEx s logs(YrT YG hp) ->FLOOKUP(globals s)(strlit "bo")=Some(ValWord bo) ->Ya s(strlit "index")(n2w j) ->Yl s bo 32=panSem.Word arr ->w2n YG<=w2n bo ->w2n bo+88<=w2n arr ->w2n arr+16*(j+1)+16<=w2n out -> (forall a,YjFo s out logs a ->forall n,List.In n[0;8;16;48] ->a<>(bo+n2w n)%w) ->YjG9 s out logs -> (forall p args,YN p(strlit "create_ether")args ->YcR Yb4 s(field_word bo arr)p(strlit "create_ether")args) -> (forall en rv t,reached Yb4 s(Yh guestFn_encode_receipt)en ->evaluate(Yh guestFn_encode_receipt,en)=(Some(panSem.Return rv),t) ->FLOOKUP(globals t)(strlit "scratch_ptr")=FLOOKUP(globals en)(strlit "scratch_ptr") /\ forall a,w2n Yy<=w2n a ->memory t a=memory en a) /\ (forall z c,reached Yb4 s YjFx z ->Ya z(strlit "nl")c ->8*w2n c<dimword 64).
Proof.
intros M Out Slot Nz High H Fit Sponge Data Bo Id Cell Front Above Room Apart Credits Create.
assert(Floor:Ykg(Ylf(w2n out+96))s)by(exists hp;auto).
assert(Top:Ykg(Ylf(w2n hp))s)by(exists hp;split;[exact H|lia]).
pose proof(YjGA s bo out logs hp M Out Slot Top Bo Apart Credits)as Carry.
pose proof(YjGB s bo arr out j M Bo Id Cell Front Above Room Floor Sponge Create)as Slots.
split;[exact(YjFm s out logs hp M(proj2 Sponge)Nz Data Carry)|exact(YjG8 s out logs hp M(proj2 Sponge)Nz Data Carry Slots High)].
Qed.
End QcrU.
Module QcrV.
Import Qau.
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
Import QZ QT Qag QU Qan QQ QbM Qac QJ QnN QN QG Qae.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import Q5D Qa5 QkD QaM QcmF QcmD QaT QlS Qas Qau Qg7 Qad QnN QccK Qaj Qab Q0s QbA Qaq Qbp.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Q8t QcqU QM8 Q9r QMK Qbs Qaa ReceiptHistoryRelocationStep ReceiptHistoryCoveredTransfer ReceiptHistoryCoveredDestroy Q1B QbnF QcqZ QU.
Local Abbreviation commit:=(Yh guestFn_modify_state_commit).
Local Abbreviation clear_storage:=(Yh guestFn_destroy_storage).
Local Abbreviation query:=(Yh guestFn_get_account_optional).
Import Qcqa Qcqb Qcqc Qcqd Qcqe Qcqg Qcqh Qcqi Qcqj Qcqk Qcql Qcqm Qcqn Qcqo Qcqp Qcqq Qcqr Qcqs Qcqt Qab Qav QAP QY1 QeL Qcr QVJ QaM Qcqu Qcqw.
Import QcrU QE2 QcrC Qcr8 QaU QRH Qaga QcrM QcrS QcrN QbD Qaq.
Definition YjGD(p:prog 64):=match p with|DecCall _ _ f _ _|panLang.Call _ f _=>bool_decide(f=strlit "create_ether")|_=>false end.
Definition YjGE f args:=YZl f args&&negb(YjDP f).
Example create_walk:forallb(YaF YjGD late)(functions guestAst)=true/\ walk YWD YjGD late(fun _=>false)YjDS YjGE(fun _ _=>false)Yb4=true.
Proof. vm_compute;split;reflexivity. Qed.
Example division_scratch:forallb(Qag.entry_ok(strlit "scratch_ptr")YZF)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Section Before.
Variables(O:word 64->N->Prop)(ws:word 64)(item:table_instance).
Variables bs pl rows n bo arr tx log buf msg fence first:word 64.
Local Abbreviation Pk:=(Yoj O ws item bs pl rows n bo arr tx log buf msg fence first).
Local Abbreviation Key:=(Yuz bs tx msg fence first).
Hypothesis Layout:YqI O ws item bs pl rows n bo arr tx log buf fence first.
Hypothesis Early:w2n YG<=w2n ws.
Variables start caller:S.
Hypothesis M0:mapped start.
Hypothesis Base:base_addr start=n2w sourceBase.
Hypothesis Root:reached QG.entry_call start Yd4 caller.
Hypothesis Scratch:Yb6 caller Yc1 Yc0 YG.
Hypothesis Query:forall s key ret t,reached Yb4 caller query s ->Pk s ->Ya s(strlit "addr")key ->Key s key ->evaluate(query,s)=(Some(panSem.Return ret),t) ->Pk t/\history_relocation_step log s t bs tx msg fence first.
Variables(be0 rcs skey fee:word 64)(j:N).
Local Abbreviation Before:=(YGz O ws item bs pl rows n bo arr tx log buf msg fence first caller rcs j).
Hypothesis Free:YKT O item bs arr tx msg(Yy0 bo rcs j).
Hypothesis Facts:YjDW O bs bo tx log msg fence first caller be0 rcs skey fee j.
Hypothesis Writers:forall p u f args b ls rt key v t,account_writer f args=true ->YN p f args ->reached Yb4 caller p u ->QJ.entry_call u f args b ls rt ->Pk u ->Key u key ->Ya(set_locals ls(dec_clock u))(strlit "addr")key ->evaluate(b,set_locals ls(dec_clock u))=(Some(panSem.Return v),t) ->held u t.
Definition credit_live(u:S):=Before u/\held caller u.
Lemma YjGF(s t:S):Yx t=Yx s ->memaddrs t=memaddrs s ->be t=be s -> (forall k,List.In k YWD ->FLOOKUP(locals t)k=FLOOKUP(locals s)k) ->credit_live s ->credit_live t.
Proof.
intros G D B K(Inv&Held);split.
- exact(YjDZ O ws item bs pl rows n bo arr tx log buf msg fence first caller rcs j s t G D B K Inv).
- exact(held_data caller s t G Held).
Qed.
Lemma YjGG p u f args b ls rt v t:YjGE f args=true ->YN p f args ->reached Yb4 caller p u ->credit_live u ->QJ.entry_call u f args b ls rt ->evaluate(b,set_locals ls(dec_clock u))=(Some(panSem.Return v),t) ->credit_live(set_locals(locals u)t).
Proof.
intros Good Here At(Inv&Hk)Enter Run;unfold YjGE in Good;apply andb_true_iff in Good as(Good&No);split.
{ exact(YjDd O ws item bs pl rows n bo arr tx log buf msg fence first Layout Early start caller M0 Base Root Scratch Query be0 rcs skey fee j Free Facts p u f args b ls rt v t Good Here At Inv Enter Run). }
refine(held_data caller t(set_locals(locals u)t)eq_refl(YjDs caller u t Hk _)).
pose proof(path_mapped _ _ _ _(path_mapped _ _ _ _ M0 Root)At)as M;unfold YZl in Good.
destruct(YjDN O ws item bs pl rows n bo arr tx log buf msg fence first _ caller u(proj1 Inv))as(hp&H&Al&Lim).
destruct(bool_decide(f=strlit "create_ether"))eqn:Create.
- destruct(sender_operand O ws item bs pl rows n bo arr tx log buf msg fence first start caller M0 Root be0 rcs skey fee j Facts p u f args b ls rt Create Good At Inv Enter)as(P&key&K&A).
assert(Writer:account_writer f args=true)by(unfold account_writer;rewrite Create;reflexivity).
exact(Writers p u f args b ls rt key v t Writer Here At Enter P K A Run).
- destruct(Y0q f)eqn:Reader.
{ destruct Enter as(vs&A&Look&Tick);rewrite(proj1 M)in Look.
exact(held_data u u t(YdJR f Reader vs b ls rt Look(set_locals ls(dec_clock u))t _(proj1 M)Run)(YjDq u)). }
destruct(YUD f)eqn:Div.
{ unfold YUD in Div;apply bool_decide_spec in Div;subst f.
pose proof(YeP YdJS YZF division_has_no_guest_stores u _ _ _ _ _(proj1 M)Enter eq_refl)as Ex.
set(en:=set_locals ls(dec_clock u))in*;split.
- exact(Yap(strlit "scratch_ptr")YZF division_scratch(b,en)(proj1 M)(YBv(strlit "scratch_ptr")YZF division_scratch u _ _ _ _ _(proj1 M)Enter eq_refl)_ t Run).
- intros a _;refine(YhE b en a(proj1 M)_(b,en)(reached_root _ _)(checked_callee u _ _ _ _ _(proj1 M)Enter)_ t Run).
split;intros;exfalso;match goal with R:reached b en ?q ?st|- _=>pose proof(YaU _ _ division_has_no_guest_stores b en q st(proj1 M)Ex R)as Bad;discriminate Bad end. }
change(YjDP f=true)in Good;rewrite Good in No;discriminate.
Qed.
Theorem credit_sites cut:Pk caller ->evaluate(Yb4,caller)=(None,cut) ->forall q u,reached Yb4 caller q u ->YjGD q=true ->credit_live u/\YjDS q=true.
Proof.
intros P Run q u At0 Mark0.
destruct create_walk as(Closed&Walk).
refine(YjBv YWD YjGD late(fun _=>false)YjDS YjGE(fun _ _=>false)Yb4 caller credit_live(fun q u=>credit_live u/\YjDS q=true) (proj1(path_mapped _ _ _ _ M0 Root))Closed YjGF _ YjGG _ _ Yb4 Walk caller q u(reached_root _ _)(YjBn _ _ _ Run) (conj(YjDf O ws item bs pl rows n bo arr tx log buf msg fence first caller rcs j P)(YjDq caller))At0 Mark0).
- intros p s t Bad;discriminate Bad.
- intros p u0 f args b ls rt v z Bad;discriminate Bad.
- intros p s Cut At Calm Inv q0 t0 In0 Mark;pose proof Cut as Cut0.
pose proof(path_mapped _ _ _ _(path_mapped _ _ _ _ M0 Root)At)as M.
assert(Shape:exists k f0 args0,p=panLang.Call k f0 args0)by(destruct p;try discriminate Cut;do 3 eexists;reflexivity).
destruct Shape as(k&f0&args0& ->).
destruct k as[[[?|][?|]]|];try discriminate Cut;cbn[YjDS]in Cut;apply andb_true_iff in Cut as(Name0&Good).
assert(Here:q0=panLang.Call(Some(None,None))f0 args0/\t0=s).
{ destruct(Ya5 _ _ _ _ In0)as[(E&F)|(x&w&Edge&Next)];[auto|exfalso].
inversion Edge;subst.
match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>pose proof(YeP YjGD late Closed _ _ _ _ _ _(proj1 M)E ltac:(apply bool_decide_spec in Name0;subst f0;vm_compute;reflexivity))as Quiet end.
pose proof(YaU _ _ Closed _ _ _ _(proj1 M:code(set_locals _(dec_clock s))=Yi)Quiet Next);congruence. }
destruct Here as(-> & ->);exact(conj Inv Cut0).
Qed.
Definition credit_address a:=steady O bs log(Yy0 bo rcs j)a \/YjDp caller a.
Lemma YjGH u a:credit_live u ->credit_address a ->memory u a=memory caller a.
Proof.
intros((C&_) &Hk)[Steady|Hi].
- exact(proj2(proj2 C)a Steady).
- exact(proj2 Hk a Hi).
Qed.
Lemma credit_memory cut:Pk caller ->evaluate(Yb4,caller)=(None,cut) ->forall p args,YN p(strlit "create_ether")args ->forall a,credit_address a ->forall u b ls rt r t,reached Yb4 caller p u ->QJ.entry_call u(strlit "create_ether")args b ls rt ->evaluate(b,set_locals ls(dec_clock u))=(r,t) ->Yah r ->memory t a=memory u a.
Proof.
intros P Run p args Here a Addr u b ls rt r t At Enter E Finish.
assert(Mark:YjGD p=true)by(destruct p;cbn[YN]in Here;try contradiction;destruct Here as[-> ->];reflexivity).
destruct(credit_sites cut P Run p u At Mark)as(Inv&Cut).
assert(Effect:YjGE(strlit "create_ether")args=true).
{ destruct p;try discriminate Cut;destruct Here as[-> ->].
match type of Cut with YjDS(panLang.Call ?k _ _)=_=>destruct k as[[[?|][?|]]|];try discriminate Cut end.
change(true&&sender_args args=true)in Cut;cbn in Cut.
change(sender_args args&&true=true);rewrite Cut;reflexivity. }
destruct r as[[| | | |rv|tag err|ev]|];try contradiction.
- pose proof(YjGG p u(strlit "create_ether")args b ls rt rv t Effect Here At Inv Enter E)as After.
exact(eq_trans(YjGH _ a After Addr)(eq_sym(YjGH _ a Inv Addr))).
- change(tag=strlit "EvmErr")in Finish;subst tag.
destruct checked_receipt_family as(Closed&Roots).
pose proof(proj1(path_mapped _ _ _ _(path_mapped _ _ _ _ M0 Root)At))as Cu.
pose proof(YeP _ _ Closed u(strlit "create_ether")args b ls rt Cu Enter eq_refl)as Good.
exfalso;exact(YdTw _ _ Closed(b,set_locals ls(dec_clock u))Cu Good err t E).
Qed.
Theorem credit_frames cut out logs:Pk caller ->evaluate(Yb4,caller)=(None,cut) -> (forall a,YjFo caller out logs a ->credit_address a) ->YjG9 caller out logs/\ forall p args,YN p(strlit "create_ether")args ->YcR Yb4 caller(field_word bo rcs)p(strlit "create_ether")args.
Proof.
intros P Run Cells;split.
- intros p args _ Here a In u b ls rt r t At Same Enter E Finish.
unfold YjFs in*;rewrite(credit_memory cut P Run p args Here a(Cells a In)u b ls rt r t At Enter E Finish);exact Same.
- intros p args Here u b ls rt r t At Same Enter E Finish.
destruct Facts as(_&_&_&_& (_&Steady) &_).
unfold field_word in*;rewrite(credit_memory cut P Run p args Here _(or_introl Steady)u b ls rt r t At Enter E Finish);exact Same.
Qed.
  Theorem credit_scan cut out logs hp:Pk caller ->evaluate(Yb4,caller)=(None,cut) ->Ya caller(strlit "out")out ->Yl caller out 16=panSem.Word logs ->logs<>n2w 0 ->w2n Yy<=w2n(logs+n2w 8)%w ->Yn caller hp ->w2n out+96<=w2n hp<=w2n Yy ->YdUI caller out ->YEx caller logs(YrT YG hp) ->w2n YG<=w2n bo ->w2n bo+88<=w2n rcs ->w2n rcs+16*(j+1)+16<=w2n out -> (forall a,YjFo caller out logs a ->credit_address a) -> (forall en rv t,reached Yb4 caller(Yh guestFn_encode_receipt)en ->evaluate(Yh guestFn_encode_receipt,en)=(Some(panSem.Return rv),t) ->held en t) /\ (forall z c,reached Yb4 caller receipt_rows z ->Ya z(strlit "nl")c ->8*w2n c<dimword 64).
Proof.
intros P Run Out Slot Nz High H Fit Sponge Data Front Above Room Cells.
destruct(credit_frames cut out logs P Run Cells)as(Logs&Field).
destruct Facts as(Bo&_&_&Id& (Cell&_) &_).
assert(Apart:forall a,YjFo caller out logs a ->forall i,List.In i[0;8;16;48] ->a<>(bo+n2w i)%w).
{ intros a In i I Eq;subst a;destruct(Cells _ In)as[(_&Off)|(Hi&_)].
- assert(W:Yy0 bo rcs j(bo+n2w i)%w 8)by(split;[reflexivity|left;exists i;auto]).
specialize(Off _ _ W);lia.
- assert(i<=48)by(destruct I as[<-|[<-|[<-|[<-|[]]]]];lia).
rewrite Yo in Hi by(pose proof(w2n_lt hp);lia);lia. }
destruct(YjGC caller bo rcs out logs hp j(path_mapped _ _ _ _ M0 Root)Out Slot Nz High H Fit Sponge Data Bo Id Cell Front Above Room Apart Logs Field)as(Encoder&Count).
split;[|exact Count];intros en rv t At E;destruct(Encoder en rv t At E)as(K&Keep).
split;[exact K|intros a(Hi&_);exact(Keep a Hi)].
Qed.
End Before.
Definition YjGI O bs log bo rcs j(caller:S)out(del:word 64):=del<>n2w 0 ->exists logs hp,Yl caller out 16=panSem.Word logs/\ logs<>n2w 0/\w2n Yy<=w2n(logs+n2w 8)%w/\ Yn caller hp/\w2n out+96<=w2n hp<=w2n Yy/\ YEx caller logs(YrT YG hp) /\ w2n YG<=w2n bo/\w2n bo+88<=w2n rcs/\w2n rcs+16*(j+1)+16<=w2n out/\ forall a,YjFo caller out logs a ->credit_address O bs bo log caller rcs j a.
End QcrV.
Module QcrW.
Import Qau.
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
Import QT Qag QU Qan QQ QbM Qac QJ QnN QN QG.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import Q5D Qa5 QkD QaM QcmF QcmD QaT QlS Qas Qau Qg7 Qad QnN QccK Qaj Qab Q0s Qak QbA Qaq.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Q8t QcqU QM8 Q9r QMK Qbs ReceiptHistoryRelocationStep ReceiptHistoryCoveredTransfer ReceiptHistoryCoveredDestroy Q1B QbnF QcqZ QU.
Local Abbreviation commit:=(Yh guestFn_modify_state_commit).
Local Abbreviation clear_storage:=(Yh guestFn_destroy_storage).
Local Abbreviation query:=(Yh guestFn_get_account_optional).
Import Qcqa Qcqb Qcqc Qcqd Qcqe Qcqg Qcqh Qcqi Qcqj Qcqk Qcql Qcqm Qcqn Qcqo Qcqp Qcqq Qcqr Qcqs Qcqt QaI Qab QaN Qav QOS QY1 QeL Qcr QVJ QaM Qcqu Qcqy Qcqw Qcqv.
  Definition YjGJ(caller:S)(del:word 64):=del<>n2w 0 ->forall en rv t,reached Yb4 caller(Yh guestFn_encode_receipt)en ->evaluate(Yh guestFn_encode_receipt,en)=(Some(panSem.Return rv),t) ->held en t.
Definition YjGK(caller:S)(del:word 64):=del<>n2w 0 ->forall z c,reached Yb4 caller receipt_rows z ->Ya z(strlit "nl")c ->8*w2n c<dimword 64.
Example division_scratch:forallb(Qag.entry_ok(strlit "scratch_ptr")YZF)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Section Before.
Variables(O:word 64->N->Prop)(ws:word 64)(item:table_instance).
Variables bs pl rows n bo arr tx log buf msg fence first:word 64.
Local Abbreviation Pk:=(Yoj O ws item bs pl rows n bo arr tx log buf msg fence first).
Local Abbreviation Key:=(Yuz bs tx msg fence first).
Hypothesis Layout:YqI O ws item bs pl rows n bo arr tx log buf fence first.
Hypothesis Early:w2n YG<=w2n ws.
Variables start caller:S.
Hypothesis M0:mapped start.
Hypothesis Base:base_addr start=n2w sourceBase.
Hypothesis Root:reached QG.entry_call start Yd4 caller.
Hypothesis Scratch:Yb6 caller Yc1 Yc0 YG.
Hypothesis Query:forall s key ret t,reached Yb4 caller query s ->Pk s ->Ya s(strlit "addr")key ->Key s key ->evaluate(query,s)=(Some(panSem.Return ret),t) ->Pk t/\history_relocation_step log s t bs tx msg fence first.
Variables(be0 rcs skey fee:word 64)(j:N).
Local Abbreviation Before:=(YGz O ws item bs pl rows n bo arr tx log buf msg fence first caller rcs j).
Hypothesis Free:YKT O item bs arr tx msg(Yy0 bo rcs j).
Hypothesis Facts:YjDW O bs bo tx log msg fence first caller be0 rcs skey fee j.
Hypothesis Writers:forall p u f args b ls rt key v t,account_writer f args=true ->YN p f args ->reached Yb4 caller p u ->QJ.entry_call u f args b ls rt ->Pk u ->Key u key ->Ya(set_locals ls(dec_clock u))(strlit "addr")key ->evaluate(b,set_locals ls(dec_clock u))=(Some(panSem.Return v),t) ->held u t.
Hypothesis Encoder:forall en rv t,reached Yb4 caller(Yh guestFn_encode_receipt)en ->evaluate(Yh guestFn_encode_receipt,en)=(Some(panSem.Return rv),t) ->held en t.
Definition both(u:S):=Before u/\held caller u.
Lemma owned_below(u:S)b len:Pk u ->O b len ->w2n b+len<=w2n Yy.
Proof.
intros(_& (hp&r1&r2&r3&Ptr&Al&Lim&Rest) &_)I.
decompose[and]Rest;match goal with X:forall b0 len0,O b0 len0 ->_|- _=>pose proof(X b len I)end;lia.
Qed.
Lemma YjGL p s t:before_leaf p=true ->reached Yb4 caller p s ->both s ->evaluate(p,s)=(None,t) ->both t.
Proof.
intros Leaf At(Inv&Hk)Run;split.
- exact(YjDb O ws item bs pl rows n bo arr tx log buf msg fence first Layout Early start caller M0 Root be0 rcs skey fee j Free Facts p s t Leaf At Inv Run).
- assert(Shape:exists a e,p=panLang.Store a e)by(destruct p;try discriminate Leaf;do 2 eexists;reflexivity);destruct Shape as(a&e& ->).
destruct(YjDa O ws item bs pl rows n bo arr tx log buf msg fence first start caller M0 Root be0 rcs skey fee j Facts a e s t Leaf At Inv Run)as(dst&w&Ea&Ev&Reg).
destruct(Free dst 8 Reg)as((B&L&Ob&Lo&Hi) &_).
pose proof(owned_below s B L(proj1(proj1 Inv))Ob)as Cap.
refine(YjDs caller s t Hk(conj(f_equal(fun g=>FLOOKUP g(strlit "scratch_ptr"))(proj2(Ybm _ _ _ _ Run)))_)).
intros x(High&_);refine(proj2(proj2(YbQ s t a e dst w Ea Ev Run))x _);intro E;subst x;lia.
Qed.
Lemma YjGM p u f args b ls rt v t:YZl f args=true ->YN p f args ->reached Yb4 caller p u ->both u ->QJ.entry_call u f args b ls rt ->evaluate(b,set_locals ls(dec_clock u))=(Some(panSem.Return v),t) ->both(set_locals(locals u)t).
Proof.
intros Good Here At(Inv&Hk)Enter Run;split.
{ exact(YjDd O ws item bs pl rows n bo arr tx log buf msg fence first Layout Early start caller M0 Base Root Scratch Query be0 rcs skey fee j Free Facts p u f args b ls rt v t Good Here At Inv Enter Run). }
refine(held_data caller t(set_locals(locals u)t)eq_refl(YjDs caller u t Hk _)).
pose proof(path_mapped _ _ _ _(path_mapped _ _ _ _ M0 Root)At)as M;unfold YZl in Good.
destruct(YjDN O ws item bs pl rows n bo arr tx log buf msg fence first _ caller u(proj1 Inv))as(hp&H&Al&Lim).
destruct(bool_decide(f=strlit "create_ether"))eqn:Create.
- destruct(sender_operand O ws item bs pl rows n bo arr tx log buf msg fence first start caller M0 Root be0 rcs skey fee j Facts p u f args b ls rt Create Good At Inv Enter)as(P&key&K&A).
assert(Writer:account_writer f args=true)by(unfold account_writer;rewrite Create;reflexivity).
exact(Writers p u f args b ls rt key v t Writer Here At Enter P K A Run).
- destruct(Y0q f)eqn:Reader.
{ destruct Enter as(vs&A&Look&Tick);rewrite(proj1 M)in Look.
exact(held_data u u t(YdJR f Reader vs b ls rt Look(set_locals ls(dec_clock u))t _(proj1 M)Run)(YjDq u)). }
destruct(YUD f)eqn:Div.
{ unfold YUD in Div;apply bool_decide_spec in Div;subst f.
pose proof(YeP YdJS YZF division_has_no_guest_stores u _ _ _ _ _(proj1 M)Enter eq_refl)as Ex.
set(en:=set_locals ls(dec_clock u))in*;split.
- exact(Yap(strlit "scratch_ptr")YZF division_scratch(b,en)(proj1 M)(YBv(strlit "scratch_ptr")YZF division_scratch u _ _ _ _ _(proj1 M)Enter eq_refl)_ t Run).
- intros a _;refine(YhE b en a(proj1 M)_(b,en)(reached_root _ _)(checked_callee u _ _ _ _ _(proj1 M)Enter)_ t Run).
split;intros;exfalso;match goal with R:reached b en ?q ?st|- _=>pose proof(YaU _ _ division_has_no_guest_stores b en q st(proj1 M)Ex R)as Bad;discriminate Bad end. }
change(YjDP f=true)in Good;unfold YjDP in Good;apply orb_true_iff in Good as[G|G];apply bool_decide_spec in G;subst f.
+split;[exact(YjEF u t(strlit "lst_new")args b ls rt v(proj1 M)eq_refl Enter Run)|intros a(High&_)].
assert(Fn:FLOOKUP Yi(strlit "lst_new")=Some([(strlit "esz",One);(strlit "cap",One)],(Yh guestFn_lst_new,One)))by(vm_compute;reflexivity).
destruct Enter as(vs&_&Look&_);pose proof(Yak u _ _ _ _ _ _ _ _(proj1 M)Fn Look)as ->.
exact(YjDj(set_locals ls(dec_clock u))t hp v a(proj1 M)H Lim Run High).
+assert(Fn:FLOOKUP Yi(strlit "encode_receipt")=Some([(strlit "tx_type",One);(strlit "succeeded",One);(strlit "cumulative_gas",One);(strlit "logs",One)],(Yh guestFn_encode_receipt,Comb[One;One])))by(vm_compute;reflexivity).
assert(Eb:b=Yh guestFn_encode_receipt)by(destruct Enter as(vs&_&Look&_);exact(Yak u _ _ _ _ _ _ _ _(proj1 M)Fn Look));subst b.
refine(YjDt u ls t(Encoder _ v t _ Run)).
eapply reached_child;[exact At|];destruct p;cbn[Qaq.YN]in Here;try contradiction;destruct Here as[-> ->];first[eapply called_run;exact Enter|eapply bound_run;exact Enter].
Qed.
Theorem YjGN cut:Pk caller ->evaluate(Yb4,caller)=(None,cut) ->exists z t,caller_path YtS receipt_rows z Yb4 caller/\both z/\evaluate(receipt_rows,z)=(None,t) /\ Yx cut=Yx t/\memaddrs cut=memaddrs t/\be cut=be t.
Proof.
intros P Run.
refine(YjDO YWD before_leaf YtS YZl Yb4 caller both _ YjGL YjGM Yb4 receipt_rows(proj1(proj2(proj2 before_checks)))caller cut(reached_root _ _)(conj _(YjDq caller))Run).
- intros s t D Dm B Lo(Inv&Hk);split;[|exact(held_data caller s t D Hk)].
exact(YjDZ O ws item bs pl rows n bo arr tx log buf msg fence first caller rcs j s t D Dm B Lo Inv).
- exact(YjDf O ws item bs pl rows n bo arr tx log buf msg fence first caller rcs j P).
Qed.
End Before.
End QcrW.
Module QcrX.
Import QcrV Qau.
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
Import QT QU Qan QQ QbM Qac Qai Qaf QJ QbX QnN QY QN QG.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import Q5D Qa5 Qh1 QkD QaM QcmF QcmD QaT QlS Qas Qau Qg7 QnN QccK Qaj Qab Q0s Qav QbH Qbp QOS.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Q8t QcqU QM8 Q9r QMK Qbs ReceiptHistoryRelocationStep ReceiptHistoryCoveredTransfer ReceiptHistoryCoveredDestroy Q1B QbnF QcqZ QU.
Local Abbreviation commit:=(Yh guestFn_modify_state_commit).
Local Abbreviation clear_storage:=(Yh guestFn_destroy_storage).
Local Abbreviation query:=(Yh guestFn_get_account_optional).
Import Qcqa Qcqb Qcqc Qcqd Qcqe Qcqg Qcqh Qcqi Qcqj Qcqk Qcql Qcqm Qcqn Qcqo Qcqp Qcqq Qcqr Qcqs Qcqt Qcqu Qcqy Qcqw QcrW Q7h QaZ QQz Qcr QaV QcmL QaM Qkp.
  Lemma YjGO(z t:S):evaluate(receipt_rows,z)=(None,t) ->exists c,Ya z(strlit "nl")c.
Proof.
intro Run;destruct(Ya2 _ _ _ _ Run)as(u&Loop&_);unfold YtC in Loop.
rewrite evaluate_eqn in Loop;cbn[evaluate_body]in Loop.
destruct(eval z(Cmp asm.Less(Var Local(strlit "i"))(Var Local(strlit "nl"))))as[g|]eqn:G;[|discriminate Loop].
clear Loop;cbn[eval lookup_kvar]in G.
destruct(FLOOKUP(locals z)(strlit "i"))as[[[a]| |]|];try discriminate G;destruct(FLOOKUP(locals z)(strlit "nl"))as[[[c]| |]|]eqn:N;try discriminate G.
exists c;exact N.
Qed.
Section Exit.
Variables(O:word 64->N->Prop)(ws:word 64)(item:table_instance).
Variables bs pl rows n bo arr tx log buf msg fence first:word 64.
Local Abbreviation Pk:=(Yoj O ws item bs pl rows n bo arr tx log buf msg fence first).
Local Abbreviation Key:=(Yuz bs tx msg fence first).
Variables(be0 rcs skey fee:word 64)(j:N)(raw rd stb sd:word 64)(rn rc sn sc:N)(out del:word 64).
  Definition YPW(caller:S):=Yb6 caller Yc1 Yc0 YG/\ YKT O item bs arr tx msg(Yhz bo rcs j raw rd stb sd rc sc) /\ YjDW O bs bo tx log msg fence first caller be0 rcs skey fee j/\ YjEK O bs bo log caller rcs j raw rd stb sd rn rc sn sc/\ YjEU O bs tx log msg fence first caller(Yhz bo rcs j raw rd stb sd rc sc)out del/\   YjGI O bs log bo rcs j caller out del.
Section Run.
Hypothesis Layout:YqI O ws item bs pl rows n bo arr tx log buf fence first.
Hypothesis Early:w2n YG<=w2n ws.
Variables start caller cut:S.
Hypothesis M0:mapped start.
Hypothesis Base:base_addr start=n2w sourceBase.
Hypothesis Root:reached QG.entry_call start Yd4 caller.
Hypothesis Query:forall s key ret t,reached Yb4 caller query s ->Pk s ->Ya s(strlit "addr")key ->Key s key ->evaluate(query,s)=(Some(panSem.Return ret),t) ->Pk t/\history_relocation_step log s t bs tx msg fence first.
  Definition YjGP:=forall p u f args b ls rt key v t,account_writer f args=true ->Qaq.YN p f args ->reached Yb4 caller p u ->QJ.entry_call u f args b ls rt ->Pk u ->Key u key ->Ya(set_locals ls(dec_clock u))(strlit "addr")key ->evaluate(b,set_locals ls(dec_clock u))=(Some(panSem.Return v),t) ->held u t.
Hypothesis Writers:YjGP.
Hypothesis Storage:YPW caller.
Hypothesis P:Pk caller.
Hypothesis Run:evaluate(Yb4,caller)=(None,cut).
Local Abbreviation W:=(Yhz bo rcs j raw rd stb sd rc sc).
Local Abbreviation Ok:=(YjDe O ws item bs pl rows n bo arr tx log buf msg fence first).
Lemma YjGQ:YKT O item bs arr tx msg(Yy0 bo rcs j).
Proof. intros b len I;exact(proj1(proj2 Storage)b len(or_introl I)). Qed.
Lemma YjGR:YjGJ caller del/\YjGK caller del.
Proof.
destruct Storage as(Scr&_&Early0&_& (Out&_) &Pub).
assert(Both:del<>n2w 0 -> (forall en rv t,reached Yb4 caller(Yh guestFn_encode_receipt)en ->evaluate(Yh guestFn_encode_receipt,en)=(Some(panSem.Return rv),t) ->held en t) /\ (forall z c,reached Yb4 caller receipt_rows z ->Ya z(strlit "nl")c ->8*w2n c<dimword 64)).
{ intro Nz;destruct(Pub Nz)as(logs&hp&Slot&Nonzero&High&H&Fit&Data&Front&Above&Room&Cells).
assert(LowOut:w2n YG<=w2n out)by lia.
exact(credit_scan O ws item bs pl rows n bo arr tx log buf msg fence first Layout Early start caller M0 Base Root Scr Query be0 rcs skey fee j YjGQ Early0 Writers cut out logs hp P Run Out Slot Nonzero High H Fit(conj LowOut Scr)Data Front Above Room Cells). }
split;intro Nz;[exact(proj1(Both Nz))|exact(proj2(Both Nz))].
Qed.
Lemma early_exit:exists z t,caller_path YtS receipt_rows z Yb4 caller/\ YGz O ws item bs pl rows n bo arr tx log buf msg fence first caller rcs j z/\(del<>n2w 0 ->held caller z) /\ evaluate(receipt_rows,z)=(None,t) /\Yx cut=Yx t/\memaddrs cut=memaddrs t/\be cut=be t.
Proof.
destruct(decide(del=n2w 0))as[Zero|Nz].
- destruct(YjDg O ws item bs pl rows n bo arr tx log buf msg fence first Layout Early start caller M0 Base Root(proj1 Storage)Query be0 rcs skey fee j YjGQ(proj1(proj2(proj2 Storage)))cut P Run)as(z&t&Path&Inv&Rest).
exists z,t;exact(conj Path(conj Inv(conj(fun Nz=>False_ind _(Nz Zero))Rest))).
- pose proof(proj1 YjGR)as Enc;destruct Storage as(Scr&_&Early0&_).
destruct(YjGN O ws item bs pl rows n bo arr tx log buf msg fence first Layout Early start caller M0 Base Root Scr Query be0 rcs skey fee j YjGQ Early0 Writers(Enc Nz)cut P Run)as(z&t&Path& (Inv&Hz) &Rest).
exists z,t;exact(conj Path(conj Inv(conj(fun _=>Hz)Rest))).
Qed.
Lemma rows_state z t:YGz O ws item bs pl rows n bo arr tx log buf msg fence first caller rcs j z ->(del<>n2w 0 ->held caller z) ->reached Yb4 caller receipt_rows z ->evaluate(receipt_rows,z)=(None,t) -> (exists c,scan_inv O ws item bs pl rows n bo arr tx log buf msg fence first caller W del c/\ Yx t=Yx c/\memaddrs t=memaddrs c/\be t=be c) /\ forall q u,reached receipt_rows z q u ->YRl q=true ->Ok q u.
Proof.
intros Inv Hz At Tail;pose proof(proj2 YjGR)as Small;destruct Storage as(_&Free&Early0&Rows&Scan&_).
pose proof(path_mapped _ _ _ _ M0 Root)as Mc.
destruct(YjEL O ws item bs pl rows n bo arr tx log buf msg fence first Layout Early caller Mc(proj1 Early0)rcs j raw rd stb sd rn rc sn sc Free Rows z t Inv At Tail)as(w&u&Atw&C&Out&Last&D1&D2&D3&Sites&Keep).
assert(Cw:YjEY O ws item bs pl rows n bo arr tx log buf msg fence first caller W del w).
{ split;[exact C|intro Nz;refine(YjDs caller z w(Hz Nz)_)].
destruct(YjGO z t Tail)as(cnt&Cnt);exact(Keep cnt Cnt(Small Nz z cnt At Cnt)). }
destruct(YjEc O ws item bs pl rows n bo arr tx log buf msg fence first Layout start caller M0 Base Root Query W out del Writers Scan w u Atw Cw Out Last)as((c&Inv1&E1&E2&E3) &Good).
split;[exists c;split;[exact Inv1|split;[exact(eq_trans D1 E1)|split;[exact(eq_trans D2 E2)|exact(eq_trans D3 E3)]]]|].
intros q y Aty Mark;exact(Good q y(Sites q y Aty Mark)Mark).
Qed.
  Theorem YjGS:carry O ws item bs pl rows n bo arr tx log buf msg fence first W caller cut.
Proof.
destruct early_exit as(z&t&Path&Inv&Hz&Tail&D1&D2&D3).
destruct(rows_state z t Inv Hz(cut_path_reaches _ _ _ _ _ Path)Tail)as((c& ((C&_) &_) &E1&E2&E3) &_).
exact(YjDJ O ws item bs pl rows n bo arr tx log buf msg fence first W caller c cut(eq_trans D1 E1)(eq_trans D2 E2)(eq_trans D3 E3)C).
Qed.
Theorem prefix_writers:forall q u,reached Yb4 caller q u ->YRl q=true ->Ok q u.
Proof.
refine(YjDh O ws item bs pl rows n bo arr tx log buf msg fence first Layout Early start caller M0 Base Root(proj1 Storage)Query be0 rcs skey fee j YjGQ(proj1(proj2(proj2 Storage)))cut P Run _).
intros z At Inv _.
destruct early_exit as(z1&t&Path&Inv1&Hz1&Tail&_).
enough(Eq:z=z1)by(rewrite Eq;exact(proj2(rows_state z1 t Inv1 Hz1(cut_path_reaches _ _ _ _ _ Path)Tail))).
destruct before_checks as(_&_&_& (Closed&Where&A&B) &_).
pose proof(proj1(path_mapped _ _ _ _ M0 Root))as Cc.
destruct(QWQ.Y5z YtS YtS late Closed _ _ Where caller z receipt_rows Cc At eq_refl)as(v&Pv&Inside).
destruct(YjEH _ _ _ _ _ _ _ Path Pv)as(_& <-).
pose proof(YJ _ _ Cc _ _(cut_path_reaches _ _ _ _ _ Path))as Cv.
destruct(Ya5 _ _ _ _ Inside)as[(_&E)|(p&w&Edge&Next)];[exact(eq_sym E)||exact E|exfalso].
pose proof(YfB _ _ _ _ Cv Edge)as Cw;inversion Edge;subst.
- pose proof(YaU _ _ Closed _ _ _ _ Cw A Next)as X;discriminate X.
- pose proof(YaU _ _ Closed _ _ _ _ Cw B Next)as X;discriminate X.
Qed.
Theorem YjGT:YjCx O ws item bs pl rows n bo arr tx log buf msg fence first caller.
Proof.
intros p u f args b ls rt Name Here At Enter.
assert(Mark:YRl p=true)by(destruct p;cbn[Qaq.YN]in Here;try contradiction;destruct Here as[-> ->];exact Name).
destruct(prefix_writers p u At Mark)as(Pu&Good);exact(conj Pu(Good f args b ls rt Name Here Enter)).
Qed.
End Run.
  Section Closed.
Variables(input:Basic.InputBlob)(ctxt:list(stcname*struct_info))(s0:S)(k lower:N)(caller cut:S).
Let start:=set_clock k s0.
Hypothesis D:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0.
Hypothesis M0:mapped start.
Hypothesis Base:base_addr start=n2w sourceBase.
Hypothesis Root:reached QG.entry_call start Yd4 caller.
Hypothesis U:YB QG.entry_call start lower.
Hypothesis Pairs:YA QG.entry_call start lower.
Hypothesis World:Ya6 start ws.
Hypothesis Layout:YqI O ws item bs pl rows n bo arr tx log buf fence first.
Hypothesis Storage:YPW caller.
Hypothesis P:Pk caller.
Hypothesis Run:evaluate(Yb4,caller)=(None,cut).
Hypothesis Time:lower<=clock cut.
Lemma prefix_query s key ret t:reached Yb4 caller query s ->Pk s ->Ya s(strlit "addr")key ->Key s key ->evaluate(query,s)=(Some(panSem.Return ret),t) ->Pk t/\history_relocation_step log s t bs tx msg fence first.
Proof.
intros At Ps A K Ev.
pose proof(YaP _ _ _ _ At)as Le;rewrite Run,Ev in Le;cbn[snd]in Le.
exact(YjBM O ws item bs pl rows n bo arr tx log buf msg fence first Layout input ctxt s0 k caller s t key ret lower D Root At U Pairs Ev(N.le_trans _ _ _ Time Le)World Ps A K).
Qed.
Lemma prefix_held:YjGP caller.
Proof.
intros p u f args b ls rt key v t Name Here At Enter Pu K A Ev.
set(en:=set_locals ls(dec_clock u))in*.
assert(In0:reached Yb4 caller b en).
{ eapply reached_child;[exact At|].
destruct p;cbn[Qaq.YN]in Here;try contradiction;destruct Here as[-> ->]; [exact(called_run _ _ _ _ _ _ _ Enter)|exact(bound_run _ _ _ _ _ _ _ _ _ Enter)]. }
assert(Here0:YyB start caller b en)by(split;[exact In0|exact(reached_trans _ _ _ _ _ _ Root(Y7m _ _ _ _ _ _ _ _ _ _ At Here Enter))]).
pose proof(path_mapped _ _ _ _ M0(proj2 Here0))as Me.
pose proof(YjCI O ws item bs pl rows n bo arr tx log buf msg fence first u ls Pu)as Pe.
pose proof(YjCJ bs tx log msg fence first u ls key K)as Ke.
pose proof(YjE9 input ctxt s0 k _ D(or_intror(or_introl eq_refl)))as Digest.
assert(Getter:forall s key0 ret w,YyB start caller(Yh guestFn_get_account)s ->Pk s ->Ya s(strlit "addr")key0 ->Key s key0 ->evaluate(Yh guestFn_get_account,s)=(Some(panSem.Return ret),w) ->held s w).
{ intros s key0 ret w Ats Ps As Ks Es.
pose proof(YaP _ _ _ _(proj1 Ats))as Le;rewrite Run,Es in Le;cbn[snd]in Le.
exact(YjE8 O ws item bs pl rows n bo arr tx log buf msg fence first input ctxt s0 k caller s w key0 ret lower D M0(YjE9 input ctxt s0 k _ D(or_introl eq_refl))U Pairs Ats Ps As Ks Es(N.le_trans _ _ _ Time Le)). }
refine(YjDt u ls t _).
unfold account_writer in Name;apply orb_true_iff in Name as[N0|N0];apply bool_decide_spec in N0;subst f.
- destruct(Y5B u _ _ b ls rt _ _ _(proj1 Me:code u=Yi)Enter(proj1(proj2 credit_decls)))as(-> &_).
exact(YjE6 O ws item bs pl rows n bo arr tx log buf msg fence first Layout start caller M0 Base prefix_query Digest Getter en t key v Here0 Pe Ke A Ev).
- destruct(Y5B u _ _ b ls rt _ _ _(proj1 Me:code u=Yi)Enter(proj2(proj2 credit_decls)))as(-> &_).
exact(YjE7 O ws item bs pl rows n bo arr tx log buf msg fence first Layout start caller M0 Base prefix_query Digest Getter en t key v Here0 Pe Ke A Ev).
Qed.
Theorem YjGU:carry O ws item bs pl rows n bo arr tx log buf msg fence first(Yhz bo rcs j raw rd stb sd rc sc)caller cut.
Proof. exact(YjGS Layout(proj1 World)start caller cut M0 Base Root prefix_query prefix_held Storage P Run). Qed.
End Closed.
End Exit.
End QcrX.
Module QYu.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import alignment.
Import Parameters.
Import QaC QcD Qui QbbN Qas QN Qat Qau Qae QvH QtF QJ Qab QaK.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QlP Qvu QaQ Qxc ReceiptHistoryRelocationStep Qc5a QoL QaE Qay.
Local Lemma count_row_grow {F}(s:state 64 F)hp hq r:Ybi s hp r ->w2n hp<=w2n hq ->Ybi s hq r.
Proof.
intros(Base&Width&Wide&Rep)Le.
split;[exact Base|split;[exact Width|split;[exact Wide|]]].
exact(Yma s s hp hq _ _ _(table_lanes r)_ Rep Le Width eq_refl eq_refl eq_refl(fun _ _ _ _ _=>eq_refl)).
Qed.
  Definition YjGV {F} low(s t:state 64 F)bs tx msg fence first:=forall X,Y7 s bs tx msg fence first X ->Y7 t bs tx msg fence first X/\ forall b len,X b len ->low<=w2n b ->forall a,YC b len a ->memory t a=memory s a.
Definition YVE {F}(s t:state 64 F)tx:=forall h top outer src,Yn s h ->Yn t top ->Yh5 s tx h outer src ->Yh5 t tx top outer src.
  Definition YjGW {F} low(s t:state 64 F)bs pl rows n bo arr tx log buf msg fence first:=let base:=YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first in forall h outer src,Yn s h ->Yh5 s tx h outer src ->YhG s h src(Yde src) -> (forall r,List.In r src ->Yau r=32 ->low<=w2n(Yq r)) ->Y7 s bs tx msg fence first(fun b len=>base b len \/Yde src b len) ->Y7 t bs tx msg fence first(fun b len=>base b len \/Yde src b len) /\ Ycd(Yde src)s t.
Theorem YjGX {F}(s t:state 64 F)low bs pl rows n bo arr tx log buf msg fence first:YpO low s s bs pl rows n bo arr tx log buf msg fence first ->YVE s t tx ->memaddrs t=memaddrs s ->be t=be s -> (forall h h',Yn s h ->Yn t h' ->w2n h<=w2n h') -> (forall w q,Yaz t w q ->Yaz s w q) ->YjGW low s t bs pl rows n bo arr tx log buf msg fence first ->YpO low t t bs pl rows n bo arr tx log buf msg fence first.
Proof.
intros(h0&outer&src&hp&old&fresh&warm&Ptr&Dir&Rows&Cache&Floor&Pair&Layout&Sep)Dirs D B Grow Live Move.
set(base:=YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first).
assert(R:Y7 s bs tx msg fence first base)by(exists hp,old,fresh,warm;exact Layout).
pose proof(YhUO s s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first hp old fresh warm src h0 _ base R Layout eq_refl eq_refl eq_refl(fun r I W=>proj2(Sep r I W))Rows Ptr)as Ext.
destruct(Move h0 outer src Ptr Dir Rows(fun r I W=>proj1(Sep r I W))Ext)as((top&os&fs&ws&H&A&Limit&BsEnd&TxEnd&Fence&Msg&Top&Bs&Ts&Bl&Tr&W&Gr&ND&Bounds) &Keep).
pose proof(Grow h0 top Ptr H)as Le.
assert(Next:YhG t h0 src(Yde src)).
{ refine(YgHb s t h0 src _ Rows D B _).
intros b len a(r&I&Width&Part)Word.
exact(Keep b len a(ex_intro _ r(conj I(conj Width Part)))Word). }
exists top,outer,src,top,os,fs,ws.
split;[exact H|split].
- exact(Dirs h0 top outer src Ptr H Dir).
- split.
+intros r I Width;destruct(Next r I Width)as(Rd&Reg);exact(conj(count_row_grow t h0 top r Rd Le)Reg).
+split;[intros w q Q;exact(Cache w q(Live w q Q))|split;[exact Floor|split;[exact Pair|split]]].
*do 13(split;[assumption|]).
split;[split;[|exact(proj2 Gr)]|exact(conj ND(fun b len S=>Bounds b len(or_introl S)))].
intros r I;destruct(proj1 Gr r I)as(Rd&Away);split;[exact Rd|].
intros b len c k S Reg;exact(Away b len c k(or_introl S)Reg).
*intros r I Width;destruct(Sep r I Width)as(Lo&Apart);split;[exact Lo|].
intros b len c k[Owner|(m&J&Piece)]Part.
-- exact(Apart b len c k(or_introl Owner)Part).
-- pose proof(proj2(proj1 Gr m J)c k b len(or_intror(ex_intro _ r(conj I(conj Width Part))))Piece)as E.
unfold YU in*;lia.
Qed.
Lemma YjGY {F}(s t:state 64 F)tx:Ykb s t tx ->FLOOKUP(globals t)(strlit "ts")=Some(ValWord tx) -> (forall h h',Yn s h ->Yn t h' ->w2n h<=w2n h') ->YVE s t tx.
Proof.
intros Snap Ts Grow h top outer src H T D.
destruct(YMg s t tx h outer src D Snap Ts)as(Nm&Slot& (Ready&Shape) &Terms).
exact(conj Nm(conj Slot(conj(conj(count_row_grow t h top outer Ready(Grow h top H T))Shape)Terms))).
Qed.
Lemma YjGZ {F}(s t:state 64 F)low bs tx msg fence first log:w2n log+YP<=low ->w2n(YD bs)+64<=low ->history_relocation_step log s t bs tx msg fence first ->YjGV low s t bs tx msg fence first.
Proof.
intros Log Key Move X R;destruct(Move X R)as(Post&Keep);split;[exact Post|].
intros b len Owner Lo;exact(Keep b len Owner ltac:(split;lia)).
Qed.
End QYu.
Module QcrY.
Import Qau.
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
Import QcD QT QQ QbM Qai QJ QbX QnN QaQ QN Qat QG.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import Q5D Qa5 QkD QaM QcmF QcmD Qfg QaT QlS Qas Qau Qg7 QnN Qkf QccK Qaj Qab Q0s.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Q8t QcqU QM8 Q9r QMK Qbs ReceiptHistoryRelocationStep ReceiptHistoryCoveredTransfer ReceiptHistoryCoveredDestroy Q1B QbnF QcqZ.
Local Abbreviation commit:=(Yh guestFn_modify_state_commit).
Local Abbreviation clear_storage:=(Yh guestFn_destroy_storage).
Local Abbreviation query:=(Yh guestFn_get_account_optional).
Import Qcqa Qcqb Qcqc Qcqd Qcqe Qcqg Qcqh Qcqi Qcqj Qcqk Qcql Qcqm Qcqn Qcqo Qcqp Qcqq Qcqr Qcqs Qcqt Qcqu Qcqy Q7h QcmL QaM.
Import Q7h QcrX QeP Qkf QYu QaQ Qfg.
Section Reserve.
Variables(O:word 64->N->Prop)(ws:word 64)(item:table_instance).
Variables bs pl rows n bo arr tx log buf msg fence first:word 64.
Local Abbreviation Pk:=(Yoj O ws item bs pl rows n bo arr tx log buf msg fence first).
Local Abbreviation Key:=(Yuz bs tx msg fence first).
Variables(be0 rcs skey fee:word 64)(j:N)(raw rd stb sd:word 64)(rn rc sn sc:N)(out del:word 64).
Variable Y:word 64->N->Prop.
Hypothesis Incl:forall b len,O b len ->Y b len.
Lemma YjGa W a:steady O bs log W a ->steady Y bs log W a.
Proof.
intros((b&len&R&Rest) &Out);split;[exists b,len;exact(conj(Incl b len R)Rest)|exact Out].
Qed.
Lemma YjGb W c a:YjES O bs log c W a ->YjES Y bs log c W a.
Proof. intros[A|A];[left;exact(YjGa W a A)|right;exact A]. Qed.
Lemma YjGc c off l data count cap:YjEJ O bs bo log c rcs j raw rd stb sd rc sc off l data count cap ->YjEJ Y bs bo log c rcs j raw rd stb sd rc sc off l data count cap.
Proof.
intros(H&A&V&L&B&E&F).
exact(conj H(conj(YjGa _ _ A)(conj V(conj L(conj B(conj E(fun o I=>YjGa _ _(F o I)))))))).
Qed.
Lemma YjGd c:YPW O item bs bo arr tx log msg fence first be0 rcs skey fee j raw rd stb sd rn rc sn sc out del c ->YPW Y item bs bo arr tx log msg fence first be0 rcs skey fee j raw rd stb sd rn rc sn sc out del c.
Proof.
intros(Scr&Free& (Bo&Be&Sender&Index& (R&Sr) &F&Sf&K) & (R1&R2&Sep) & (Out&Read&So&Nonzero) &Last).
split;[exact Scr|split].
- intros b len A;destruct(Free b len A)as((B&L&I&Fit) &Apart).
split;[exists B,L;exact(conj(Incl B L I)Fit)|exact Apart].
- split.
+exact(conj Bo(conj Be(conj Sender(conj Index(conj(conj R(YjGa _ _ Sr))(conj F(conj(YjGa _ _ Sf)K))))))).
+split.
*exact(conj(YjGc _ _ _ _ _ _ R1)(conj(YjGc _ _ _ _ _ _ R2)Sep)).
*split;[|intro Nz;destruct(Last Nz)as(ls&hp&S0&A0&B0&H0&Fit&Data&Low&Gap&Room&Cells);exists ls,hp;exact(conj S0(conj A0(conj B0(conj H0(conj Fit(conj Data(conj Low(conj Gap(conj Room(fun a I=>YjGb(Yy0 bo rcs j)c a(Cells a I)))))))))))].
split;[exact Out|split;[exact Read|split;[exact(YjGa _ _ So)|]]].
intro NZ;destruct(Nonzero NZ)as(count&stride&keys&ord& (C&A) & (D&B) & (E&G) & (H&I) &M&Each).
exists count,stride,keys,ord.
split;[exact(conj C(YjGb _ _ _ A))|split;[exact(conj D(YjGb _ _ _ B))|]].
split;[exact(conj E(YjGb _ _ _ G))|split;[exact(conj H(YjGb _ _ _ I))|split;[exact M|]]].
intros i Lt;destruct(Each i Lt)as(leaf&N&L&Key).
exists leaf;exact(conj N(conj(YjGb _ _ _ L)Key)).
Qed.
End Reserve.
Import QQw Qab.
Section Prefix.
Variables(O:word 64->N->Prop)(ws:word 64)(item:table_instance).
Variables bs pl rows n bo arr tx log buf msg fence first:word 64.
Local Abbreviation Pk:=(Yoj O ws item bs pl rows n bo arr tx log buf msg fence first).
Local Abbreviation Key:=(Yuz bs tx msg fence first).
Variables(be0 rcs skey fee:word 64)(j:N)(raw rd stb sd:word 64)(rn rc sn sc:N)(out del:word 64).
Local Abbreviation W:=(Yhz bo rcs j raw rd stb sd rc sc).
Variables(input:Basic.InputBlob)(ctxt:list(stcname*struct_info))(s0:S)(k lower:N)(caller cut:S).
Let start:=set_clock k s0.
Hypothesis D:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0.
Hypothesis M0:mapped start.
Hypothesis Base:base_addr start=n2w sourceBase.
Hypothesis Root:reached QG.entry_call start Yd4 caller.
Hypothesis U:YB QG.entry_call start lower.
Hypothesis Pairs:YA QG.entry_call start lower.
Hypothesis World:Ya6 start ws.
Hypothesis Layout:YqI O ws item bs pl rows n bo arr tx log buf fence first.
Hypothesis Storage:YPW O item bs bo arr tx log msg fence first be0 rcs skey fee j raw rd stb sd rn rc sn sc out del caller.
Hypothesis P:Pk caller.
Hypothesis Run:evaluate(Yb4,caller)=(None,cut).
Hypothesis Time:lower<=clock cut.
Variable u:S.
Hypothesis Frame:Yj cut=Yj u.
  Lemma count_extra(X:word 64->N->Prop):Y7 caller bs tx msg fence first X ->Yoj X ws item bs pl rows n bo arr tx log buf msg fence first u/\ forall a,steady X bs log W a ->memory u a=memory caller a.
Proof.
intros R.
set(Y:=fun b len=>O b len \/X b len).
assert(I:forall b len,O b len ->Y b len)by(intros;now left).
assert(J:Y7 caller bs tx msg fence first Y).
{ refine(Yd3 caller bs tx msg fence first _ Y _(YId caller bs tx msg fence first O O X _ R)).
- intros b len[A|A];[now left|right;now right].
- exact(Yd3 caller bs tx msg fence first O _(fun b len A=>or_ind(fun H=>H)(fun H=>H)A)(proj1(proj2 P))). }
assert(L:YqI Y ws item bs pl rows n bo arr tx log buf fence first).
{ destruct Layout as(A&B&C&E&F&G&H&K).
exact(conj A(conj B(conj C(conj E(conj F(conj G(conj H(fun b len Z=>I b len(K b len Z))))))))). }
pose proof(YjGd O item bs bo arr tx log msg fence first be0 rcs skey fee j raw rd stb sd rn rc sn sc out del Y I caller Storage)as St.
pose proof(YjGU Y ws item bs pl rows n bo arr tx log buf msg fence first be0 rcs skey fee j raw rd stb sd rn rc sn sc out del input ctxt s0 k lower caller cut D M0 Base Root U Pairs World L St(conj(proj1 P)(conj J(proj2(proj2 P))))Run Time)as C.
destruct(YjDJ Y ws item bs pl rows n bo arr tx log buf msg fence first W caller cut u(f_equal(@Yx HostMemory.HostMemory) (eq_sym Frame)) (f_equal(@memaddrs 64 HostMemory.HostMemory) (eq_sym Frame)) (f_equal(@be 64 HostMemory.HostMemory) (eq_sym Frame))C)as((Ix&Ry&Rest) &_&Keep).
split.
- exact(conj Ix(conj(Yd3 u bs tx msg fence first Y X(fun b len H=>or_intror H)Ry)Rest)).
- intros a A;exact(Keep a(YjGa X bs log Y(fun b len H=>or_intror H)W a A)).
Qed.
Lemma YjGe w q:Yaz u w q ->Yaz caller w q.
Proof.
destruct(count_extra O(proj1(proj2 P)))as((_&_&_&C&_) &_).
intro Live;destruct(Qfg.live_cache_unique u ws item w q C Live)as(-> & ->).
exact(proj1(proj2(proj2(proj2 P)))).
Qed.
  Hypothesis Older:forall b len,W b len ->w2n b+len<=w2n tx.
Lemma YjGf(X:word 64->N->Prop):Y7 caller bs tx msg fence first X ->Y7 u bs tx msg fence first X/\ forall b len,X b len ->w2n tx<=w2n b ->forall a,YC b len a ->memory u a=memory caller a.
Proof.
intros R;destruct(count_extra X R)as((_&Next&_) &Keep).
split;[exact Next|].
intros b len Owner Lo a Word.
destruct Layout as((_&KeyEnd) &_&_&LogEnd&_).
apply Keep;split.
- exists b,len;exact(conj Owner(conj(N.le_trans _ _ _ LogEnd Lo)(conj(N.le_trans _ _ _ KeyEnd Lo)Word))).
- intros c width S;right;exact(N.le_trans _ _ _(Older c width S)(N.le_trans _ _ _ Lo(proj1 Word))).
Qed.
Theorem YjGg(packet:word 64):w2n msg+176<=w2n packet ->YjGW(w2n packet+96)caller u bs pl rows n bo arr tx log buf msg fence first.
Proof.
intros Fit h outer src Ptr Dir Rows Lo R.
destruct(YjGf _ R)as(Next&Keep).
split;[exact Next|].
intros b len a Part Word.
refine(Keep b len(or_intror Part)_ a Word).
destruct Part as(r&InR&Width&Piece).
pose proof(Yuo caller h r b len(proj1(Rows r InR Width))Piece).
pose proof(Lo r InR Width).
destruct R as(hp&old&fresh&warm&_&_&_&_&Tx&Fence&_).
lia.
Qed.
End Prefix.
End QcrY.
Module QcrZ.
Import Qau.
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
Import QT QU QQ QbM Qac Qai Qaf QJ QbX QnN QY QN QG Qae.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import Q5D Qa5 Qh1 QkD QaM QcmF QcmD QaT QlS Qas Qau Qg7 Qad QnN Qkf QccK Qaj Qab Q0s.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Q8t QcqU QM8 Q9r QMK Qbs ReceiptHistoryRelocationStep ReceiptHistoryCoveredTransfer ReceiptHistoryCoveredDestroy Q1B QbnF QcqZ QU.
Local Abbreviation commit:=(Yh guestFn_modify_state_commit).
Local Abbreviation clear_storage:=(Yh guestFn_destroy_storage).
Local Abbreviation query:=(Yh guestFn_get_account_optional).
Import Q5D Qa5 Qh1 QaM QcmF QcmD QaT QlS Qas Qau Qg7 QnN Qkf QccK Qaj Qab Q0s QbH Qi7 Qaq.
Import Q8t QcqU QM8 Q9r QMK ReceiptHistoryRelocationStep ReceiptHistoryCoveredTransfer ReceiptHistoryCoveredDestroy Q1B QbnF QcqZ QU.
Import Qcqa Qcqb Qcqc Qcqd Qcqe Qcqg Qcqh Qcqi Qcqj Qcqk Qcql Qcqm Qcqn Qav Qbp Qbc Q2h Qagb Qbs Qad QCO QbIW QlD QbM QkD Qcqo Qcqp QcrX.
  Local Abbreviation destroy_account:=(Yh guestFn_destroy_account).
Local Abbreviation set_account:=(Yh guestFn_set_account).
Local Abbreviation get_account:=(Yh guestFn_get_account).
Local Abbreviation create:=(Yh guestFn_create_ether).
Local Abbreviation clear_account:=(Yh guestFn_clear_account_preserving_balance).
Local Abbreviation copy_body:=(Yh guestFn_acct_copy).
Definition account_mark(p:prog 64):bool:=match p with|DecCall x _ f _ _=>bool_decide(x=strlit "a")&&bool_decide(f=strlit "get_account_optional") |Seq(panLang.Call(Some(None,None))f _)(DecCall _ _ g _ _)=>bool_decide(f=strlit "set_account")&&bool_decide(g=strlit "acct_is_empty") |_=>false end.
Definition storage_mark(p:prog 64):bool:=match p with Dec x _ _ _=>bool_decide(x=strlit "outer")|_=>false end.
Definition account_names:=Eval vm_compute in quiet_names account_mark 200 tail_names.
Definition YjGh:=Eval vm_compute in quiet_names storage_mark 200 tail_names.
Definition YjGi f:=existsb(fun k=>bool_decide(k=f))account_names.
Definition storage_quiet f:=existsb(fun k=>bool_decide(k=f))YjGh.
Definition below(p:prog 64):bool*bool:=match p with|DecCall _ _ f _ b=>(YjGi f&&excludes_site account_mark YjGi b,false) |Seq a b=>(excludes_site account_mark YjGi a&&excludes_site account_mark YjGi b,false) |Dec _ _ _ b=>(false,excludes_site storage_mark storage_quiet b)|_=>(false,false)end.
Definition YjGj mark allow(p:prog 64):bool:=match p with Seq((panLang.Call(Some(Some(Local,dst),None))f[Var Local _])as c)q=>bool_decide(f=strlit "acct_copy")&&bool_decide(dst=strlit "a")&&negb(mark p)&&excludes_site mark allow c&&walk[strlit "addr";strlit "a"]mark allow YjCk commits(YZs(fun _ _=>false)Y39)(fun _ _=>false)q|_=>false end.
Definition YjGk(f:funname)(args:list(exp 64)):=bool_decide(f=strlit "get_account")&&YjCV f args.
Definition clear_call(f:funname)(args:list(exp 64)):=bool_decide(f=strlit "destroy_storage")&&YjCD args&&Nat.eqb(List.length args)1.
Definition YjGl(f:funname)(args:list(exp 64)):=bool_decide(f=strlit "destroy_account")&&YjCD args&&Nat.eqb(List.length args)1.
Definition storage_only(f:funname)(args:list(exp 64)):=bool_decide(f=strlit "destroy_storage").
Example YPk:forallb(YaF account_mark YjGi)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Example storage_closed:forallb(YaF storage_mark storage_quiet)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Example mark_bodies:(account_mark get_account,account_mark commit,storage_mark clear_storage)=(true,true,true).
Proof. vm_compute;reflexivity. Qed.
Example account_entry_walks:forallb(walk[strlit "addr"]account_mark YjGi YDB(YjGj account_mark YjGi)(YZs YjCj Y39)YjGk)[create;clear_account]=true.
Proof. vm_compute;reflexivity. Qed.
Example storage_entry_walks:forallb(walk[strlit "addr"]storage_mark storage_quiet YDB(YjGj storage_mark storage_quiet)(YZs YjCj Y39)storage_only)[create;clear_account]=true.
Proof. vm_compute;reflexivity. Qed.
Example destroy_walk:walk[strlit "addr"]storage_mark storage_quiet YDB YDB(YZs YjCE Y39)clear_call destroy_account=true.
Proof. vm_compute;reflexivity. Qed.
Example commit_walk:walk[strlit "addr"]storage_mark storage_quiet YDB YDB(YZs YjCF Y39)YjGl commit=true.
Proof. vm_compute;reflexivity. Qed.
Example prefix_entry_walks:walk[]account_mark YjGi store_leaf YDB(fun _ _=>true)account_writer Yb4=true/\ walk[]storage_mark storage_quiet store_leaf YDB(fun _ _=>true)account_writer Yb4=true.
Proof. vm_compute;split;reflexivity. Qed.
Section Entries.
Variables(O:word 64->N->Prop)(ws:word 64)(item:table_instance).
Variables bs pl rows n bo arr tx log buf msg fence first:word 64.
Local Abbreviation Pk:=(Yoj O ws item bs pl rows n bo arr tx log buf msg fence first).
Local Abbreviation Key:=(Yuz bs tx msg fence first).
Local Abbreviation Inv:=(inv O ws item bs pl rows n bo arr tx log buf msg fence first).
Local Abbreviation Rule:=(rule O ws item bs pl rows n bo arr tx log buf msg fence first).
Local Abbreviation keep:=(fun s t:S=>history_relocation_step log s t bs tx msg fence first).
Hypothesis Layout:YqI O ws item bs pl rows n bo arr tx log buf fence first.
  Section Marked.
Variables(mark:prog 64->bool)(allow:funname->bool)(Site:prog 64->S->Prop).
Hypothesis Closed:forallb(YaF mark allow)(functions guestAst)=true.
Definition marked(p:prog 64)(s:S):Prop:=~stopped(fst(evaluate(p,s))) ->forall q t,reached p s q t ->mark q=true ->Site q t.
Theorem marked_walk(en:S)key body cut calls nested:mapped en ->Pk en ->Ya en(strlit "addr")key ->walk[strlit "addr"]mark allow YDB cut(YZs calls Y39)nested body=true -> (forall p u f args b ls rt,calls f args=true ->YN p f args ->reached body en p u ->Inv en key u ->QJ.entry_call u f args b ls rt ->Rule b(set_locals ls(dec_clock u))) -> (forall p u f args b ls rt,nested f args=true ->YN p f args ->reached body en p u ->Inv en key u ->QJ.entry_call u f args b ls rt ->marked b(set_locals ls(dec_clock u))) -> (forall p s,cut p=true ->reached body en p s ->Inv en key s ->marked p s) ->marked body en.
Proof.
intros M P A Walk Rules Nested CutSite Calm.
assert(Same:forall s t:S,Yx t=Yx s ->memaddrs t=memaddrs s ->be t=be s -> (forall k,List.In k[strlit "addr"] ->FLOOKUP(locals t)k=FLOOKUP(locals s)k) ->Inv en key s ->Inv en key t).
{ intros s t D Dm B Loc(Ps&Ks&As).
split;[exact(YjAh O ws item bs pl rows n bo arr tx log buf msg fence first s t D Dm B Ps)|].
split;[exact(YjC4 bs tx log msg fence first en s t Ks(YjC3 bs tx log msg fence first s t D Dm B))|unfold Ya;rewrite Loc by(left;reflexivity);exact As]. }
assert(Init:Inv en key en)by exact(conj P(conj(YjC3 bs tx log msg fence first en en eq_refl eq_refl eq_refl)A)).
intros q0 t0;refine(YjBv[strlit "addr"]mark allow YDB cut(YZs calls Y39)nested body en(Inv en key)Site(proj1 M)Closed Same ltac:(intros;discriminate)_ _(fun p s C At Good I=>CutSite p s C At I Good)body Walk en q0 t0(reached_root _ _)Calm Init).
- intros p u f args b ls rt w t Eff Here At Iu Enter Ev.
unfold YZs in Eff;repeat rewrite orb_true_iff in Eff;destruct Eff as[[N0|R]|F0];[| |discriminate F0].
+destruct(Rules p u f args b ls rt N0 Here At Iu Enter w t Ev)as(_&Pt&Kt);destruct Iu as(Pu&Ku&Au).
pose proof(YjCY bs tx log msg fence first u t ls Kt)as Kt0.
split;[exact(YjCR O ws item bs pl rows n bo arr tx log buf msg fence first t _ Pt)|split;[|exact Au]].
exact(YjC4 bs tx log msg fence first en u _ Ku(YjCS bs tx log msg fence first u t _ Kt0)).
+pose proof Enter as(vs&_&Look&_);pose proof(YJ _ _(proj1 M)_ _ At)as Cu.
pose proof(Yb3 10 f R vs b ls rt ltac:(rewrite<-Cu;exact Look)_ _ _(Cu:code(set_locals ls(dec_clock u))=Yi)Ev)as D.
destruct(evaluate_invariants _ _ _ _ Ev)as(Dm&_&B&_).
exact(Same u(set_locals(locals u)t)D Dm B(fun _ _=>eq_refl)Iu).
- intros p u f args b ls rt w y N0 Here At Iu Enter Ev.
exact(Nested p u f args b ls rt N0 Here At Iu Enter(YjBm _ _ _ _ Ev)).
Qed.
Hypothesis Commit:forall(en:S)key,mapped en ->Pk en ->Key en key ->Ya en(strlit "addr")key ->marked commit en.
Hypothesis Plain:forall p,commits p=true ->mark p=false.
Hypothesis PlainCall:forall o f args,mark(panLang.Call o f args)=false.
Hypothesis PlainReturn:forall e,mark(panLang.Return e)=false.
Lemma YjGm(s:S)key p:mapped s ->Pk s ->Key s key ->Ya s(strlit "addr")key ->commits p=true ->marked p s.
Proof.
intros M P K A Shape;pose proof(Plain p Shape)as Un.
destruct p;try discriminate Shape;destruct p1;try discriminate Shape;destruct o as[[[dst|][h|]]|];try discriminate Shape;destruct l as[|e1[|e2[|]]];try discriminate Shape;destruct e1;try discriminate Shape;destruct v;try discriminate Shape;try(destruct e2;try discriminate Shape;destruct v;try discriminate Shape);destruct p2;try discriminate Shape;destruct e;try discriminate Shape.
rename w into ret0;cbn[commits]in Shape;rewrite !andb_true_iff in Shape;destruct Shape as((F0&X) &Y);apply bool_decide_spec in F0,X,Y;subst.
assert(Enters:forall b ls rt,QJ.entry_call s(strlit "modify_state_commit")[Var Local(strlit "addr");Var Local(strlit "a")]b ls rt ->marked b(set_locals ls(dec_clock s))).
{ intros b ls rt Enter.
destruct(YjCG s _[Var Local(strlit "addr");Var Local(strlit "a")]b ls rt commit key _(proj1 M)(proj2(proj2(proj2(proj2 account_decls))))ltac:(right;exists(strlit "a");split;[reflexivity|split;[intro E;discriminate E|reflexivity]])eq_refl A Enter)as(-> &Ae&_).
exact(Commit _ key(YjCK s ls M)(YjCI O ws item bs pl rows n bo arr tx log buf msg fence first s ls P)(YjCJ bs tx log msg fence first s ls key K)Ae). }
intros Calm q t At Mark.
destruct(Ya5 _ _ _ _ At)as[(<- &_)|(x&u&Edge&Tail)];[congruence|].
pose proof(YjBl(Seq _ _)_ _ _ eq_refl Edge)as Prop1.
inversion Edge;subst.
- destruct(Ya5 _ _ _ _ Tail)as[(<- &_)|(y&w&Inner&Rest)];[rewrite PlainCall in Mark;discriminate Mark|].
pose proof(YjBl(panLang.Call(Some(None,None))_ _)_ _ _ eq_refl Inner)as Prop2.
inversion Inner;subst.
match goal with E:QJ.entry_call u _ _ y ?ls ?rt|- _=>exact(Enters y ls rt E(fun B=>Calm(Prop1(Prop2 B)))q t Rest Mark)end.
- destruct(Ya5 _ _ _ _ Tail)as[(<- &_)|(y&w&Inner&_)];[rewrite PlainReturn in Mark;discriminate Mark|inversion Inner].
Qed.
Lemma marked_tail(s u:S)hp top key q:mapped u ->Pk s ->Key s key ->Qcqo.YjCp s hp top key u ->w2n hp+56<=w2n Yy ->walk[strlit "addr";strlit "a"]mark allow YjCk commits(YZs(fun _ _=>false)Y39)(fun _ _=>false)q=true ->marked q u.
Proof.
intros M P K Init Room Walk Calm.
assert(Out:forall t,Qcqo.YjCp s hp top key t ->Pk t/\keep s t).
{ intros t(H&Names&_);exact(YjCT O ws item bs pl rows n bo arr tx log buf msg fence first Layout s t hp top P H Names). }
assert(Same:forall x t:S,Yx t=Yx x ->memaddrs t=memaddrs x ->be t=be x -> (forall k,List.In k[strlit "addr";strlit "a"] ->FLOOKUP(locals t)k=FLOOKUP(locals x)k) ->Qcqo.YjCp s hp top key x ->Qcqo.YjCp s hp top key t).
{ intros x t D Dm B Loc(H&Names&A1&A2).
pose proof(f_equal fst D:memory t=memory x)as Mem;pose proof(f_equal snd D:globals t=globals x)as G.
split;[|split;[rewrite G;exact Names|split;unfold Ya;rewrite Loc by(cbn;auto);assumption]].
destruct H as[H1 H2 H3 H4 H5 H6 H7 H8 H9];constructor;unfold Yn in*;rewrite ?G,?Mem,?Dm,?B;assumption. }
intros q0 t0;refine(YjBv[strlit "addr";strlit "a"]mark allow YjCk commits(YZs(fun _ _=>false)Y39)(fun _ _=>false)q u(Qcqo.YjCp s hp top key)Site(proj1 M)Closed Same _ _ ltac:(intros;discriminate)_ q Walk u q0 t0(reached_root _ _)Calm Init).
- intros p x t Leaf At(H&Names&A1&A2)Run.
pose proof(path_mapped _ _ _ _ M At)as Mx.
destruct p;try discriminate Leaf;destruct e;try discriminate Leaf;destruct b;try discriminate Leaf;destruct l as[|e1[|e2[|]]];try discriminate Leaf;destruct e1;try discriminate Leaf;destruct v;try discriminate Leaf;destruct e2;try discriminate Leaf.
cbn[YjCk]in Leaf;apply andb_true_iff in Leaf as(N0&Off);apply bool_decide_spec in N0;apply N.leb_le in Off;subst.
destruct(Yfgx x t _ _ Run(proj2 Mx))as(Lo&G&Dm&B&Mem).
split;[|split;[rewrite G;exact Names|unfold Ya;rewrite Lo;exact(conj A1 A2)]].
destruct H as[H1 H2 H3 H4 H5 H6 H7 H8 H9];constructor;unfold Yn in*;rewrite ?G,?Dm,?B;try assumption.
intros y Low;rewrite<-(H9 y Low);apply Mem;intros dst Ev.
cbn[eval extra.OPT_MMAP]in Ev;unfold Ya in A2;rewrite A2 in Ev.
change(Some(ValWord(hp+(w+n2w 0))%w)=Some(ValWord dst))in Ev;rewrite(proj1 WORD_ADD_0)in Ev.
assert(E:dst=(hp+w)%w)by(injection Ev;intro E;exact(eq_sym E));clear Ev;subst dst.
pose proof(w2n_lt Yy)as Small;rewrite wadd by lia;lia.
- intros p x f args b ls rt v t Eff Here At Ix Enter Ev.
pose proof(path_mapped _ _ _ _ M At)as Mx.
unfold YZs in Eff;cbn[Y39]in Eff;rewrite orb_false_r in Eff;cbn in Eff.
pose proof Enter as(vs&_&Look&_).
pose proof(Yb3 10 f Eff vs b ls rt ltac:(rewrite<-(proj1 Mx);exact Look)_ _ _(proj1 Mx:code(set_locals ls(dec_clock x))=Yi)Ev)as D.
destruct(evaluate_invariants _ _ _ _ Ev)as(Dm&_&B&_).
exact(Same x(set_locals(locals x)t)D Dm B(fun _ _=>eq_refl)Ix).
- intros p x C At Good Ix;pose proof(path_mapped _ _ _ _ M At)as Mx.
destruct(Out x Ix)as(Px&Kx).
refine(YjGm x key p Mx Px(YQV bs tx log msg fence first s x key Kx K)(proj1(proj2(proj2 Ix)))C Good).
Qed.
Lemma marked_copy(s:S)key p:mapped s ->Pk s ->Key s key ->Ya s(strlit "addr")key ->YjGj mark allow p=true ->marked p s.
Proof.
intros M P K A Shape.
destruct p;try discriminate Shape;destruct p1;try discriminate Shape;destruct o as[[[[[]dst]|][h|]]|];try discriminate Shape;destruct l as[|e1[|]];try discriminate Shape;destruct e1;try discriminate Shape;destruct v;try discriminate Shape.
cbn[YjGj]in Shape;rewrite !andb_true_iff in Shape;destruct Shape as((((F0&X) &Un) &Off) &Walk);apply bool_decide_spec in F0,X;apply negb_true_iff in Un;subst.
intros Calm q0 t0 At0 Mark0.
destruct(Ya5 _ _ _ _ At0)as[(<- &_)|(x&u0&Edge&Tail)];[congruence|].
pose proof(YjBl(Seq _ _)_ _ _ eq_refl Edge)as Prop1.
enough(Next:forall u,evaluate(panLang.Call(Some(Some(Local,strlit "a"),None))(strlit "acct_copy")[Var Local m0],s)=(None,u) ->marked p2 u).
{ inversion Edge;subst.
- pose proof(YaU mark allow Closed _ _ _ _(proj1 M)Off Tail);congruence.
- match goal with E:evaluate(_,s)=(None,u0) |- _=>exact(Next u0 E(fun B=>Calm(Prop1 B))q0 t0 Tail Mark0)end. }
- intros u Run;destruct(proj2(YjCf _ _ _ _ _ _ Run)eq_refl)as(b&ls&rt&v&w&Enter&Ev&Eu).
destruct(Y5B s _ _ b ls rt _ _ _(proj1 M)Enter(proj1 credit_decls))as(-> &_).
pose proof P as((RM&_) &_);destruct RM as(hp&old&fresh&warm&Ptr&Al&Lim&_).
destruct(YdTx(set_locals ls(dec_clock s))w hp v M Ptr Lim Ev)as(-> &Span&G&Mem).
destruct(evaluate_invariants _ _ _ _ Ev)as(Dm&_&B&_).
refine(marked_tail s u hp(Yab hp(n2w 56))key _ _ P K _ _ Walk);[subst u;exact(conj(eq_trans(evaluate_code_invariant _ _ _ _ Ev)(proj1 M))(eq_trans Dm(proj2 M)))| |lia].
assert(Gu:globals u=globals s|+(strlit "heap_ptr",ValWord(Yab hp(n2w 56))))by(subst u;exact G).
assert(Other:forall k,k<>strlit "heap_ptr" ->FLOOKUP(globals u)k=FLOOKUP(globals s)k).
{ intros k Ne;rewrite Gu,FLOOKUP_UPDATE;destruct(decide _)as[E|_];[contradiction(Ne(eq_sym E))|reflexivity]. }
split;[|split;[|split]].
+constructor.
*exact Ptr.
*unfold Yn;rewrite Gu,FLOOKUP_UPDATE;destruct(decide _)as[_|N0];[reflexivity|contradiction(N0 eq_refl)].
*exact(Ymf hp(n2w 56)).
*lia.
*apply Other;discriminate.
*apply Other;discriminate.
*subst u;exact Dm.
*subst u;exact B.
*intros y Low;subst u;exact(Mem y(or_introl Low)).
+intros k I;apply Other;cbn in I;intros ->;repeat destruct I as[I|I];try discriminate I;exact I.
+subst u;unfold Ya in*;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[E|_];[discriminate E|exact A].
+subst u;unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|N0];[reflexivity|contradiction(N0 eq_refl)].
Qed.
End Marked.
  Lemma YjGn mark allow Site p(en:S):forallb(YaF mark allow)(functions guestAst)=true ->mapped en -> (forall x u,child_run p en x u ->excludes_site mark allow x=true) ->(mark p=true ->Site p en) ->marked mark Site p en.
Proof.
intros Closed M Off Self _ q t At Mark.
destruct(Ya5 _ _ _ _ At)as[(<- & <-)|(x&u&Edge&Tail)];[exact(Self Mark)|].
pose proof(YaU mark allow Closed _ _ _ _(YfB _ _ _ _(proj1 M)Edge)(Off x u Edge)Tail);congruence.
Qed.
Definition account_site(q:prog 64)(t:S):Prop:=q=get_account \/q=commit ->Pk t/\exists key,Ya t(strlit "addr")key/\Key t key.
Definition YjGo(q:prog 64)(t:S):Prop:=q=clear_storage ->Pk t.
Lemma get_below(en:S)x u:mapped en ->child_run get_account en x u ->excludes_site account_mark YjGi x=true.
Proof.
intros M Edge;inversion Edge;subst.
- match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>exact(YeP account_mark YjGi YPk _ _ _ _ _ _(proj1 M)E eq_refl)end.
- exact(eq_refl:excludes_site account_mark YjGi(match get_account with DecCall _ _ _ _ b=>b|_=>panLang.Skip end)=true).
Qed.
Lemma YjGp(en:S)x u:child_run commit en x u ->excludes_site account_mark YjGi x=true.
Proof. intro Edge;inversion Edge;subst;vm_compute;reflexivity. Qed.
Lemma YjGq(en:S)x u:child_run clear_storage en x u ->excludes_site storage_mark storage_quiet x=true.
Proof. intro Edge;inversion Edge;subst;vm_compute;reflexivity. Qed.
Lemma get_entry(en:S)key:mapped en ->Pk en ->Key en key ->Ya en(strlit "addr")key ->marked account_mark account_site get_account en.
Proof.
intros M P K A;refine(YjGn account_mark YjGi account_site get_account en YPk M(fun x u E=>get_below en x u M E)_).
intros _ _;exact(conj P(ex_intro _ key(conj A K))).
Qed.
Lemma YjGr(en:S)key:mapped en ->Pk en ->Key en key ->Ya en(strlit "addr")key ->marked account_mark account_site commit en.
Proof.
intros M P K A;refine(YjGn account_mark YjGi account_site commit en YPk M(YjGp en)_).
intros _ _;exact(conj P(ex_intro _ key(conj A K))).
Qed.
Lemma storage_entry(en:S):mapped en ->Pk en ->marked storage_mark YjGo clear_storage en.
Proof. intros M P;exact(YjGn storage_mark storage_quiet YjGo clear_storage en storage_closed M(YjGq en)(fun _ _=>P)). Qed.
Lemma YjGs(en:S)key:mapped en ->Pk en ->Key en key ->Ya en(strlit "addr")key ->marked storage_mark YjGo destroy_account en.
Proof.
intros M P K A;refine(marked_walk storage_mark storage_quiet YjGo storage_closed en key destroy_account YDB YjCE clear_call M P A destroy_walk _ _ ltac:(intros;discriminate)).
- intros p u f args b ls rt Name Here At Iu Enter;pose proof(path_mapped _ _ _ _ M At)as Mu.
unfold YjCE in Name;rewrite orb_true_iff,!andb_true_iff in Name;destruct Name as[((F0&First) &Len)|((F0&First) &Len)];apply bool_decide_spec in F0;subst f.
+destruct(account_operand O ws item bs pl rows n bo arr tx log buf msg fence first en u key _ args b ls rt clear_storage 1 First Len(proj1(proj2(proj2 account_decls)))(or_introl eq_refl)Mu K Iu Enter)as(-> &Me&Pe&_).
exact(YjCP O ws item bs pl rows n bo arr tx log buf msg fence first Layout _ Me Pe).
+destruct(account_operand O ws item bs pl rows n bo arr tx log buf msg fence first en u key _ args b ls rt set_account 2 First Len(proj1(proj2 account_decls))(or_intror eq_refl)Mu K Iu Enter)as(-> &Me&Pe&Ke&Ae).
exact(YjCL O ws item bs pl rows n bo arr tx log buf msg fence first Layout _ key Me Pe Ke Ae).
- intros p u f args b ls rt Name Here At Iu Enter;pose proof(path_mapped _ _ _ _ M At)as Mu.
unfold clear_call in Name;rewrite !andb_true_iff in Name;destruct Name as((F0&First) &Len);apply bool_decide_spec in F0;subst f.
destruct(account_operand O ws item bs pl rows n bo arr tx log buf msg fence first en u key _ args b ls rt clear_storage 1 First Len(proj1(proj2(proj2 account_decls)))(or_introl eq_refl)Mu K Iu Enter)as(-> &Me&Pe&_).
exact(storage_entry _ Me Pe).
Qed.
Lemma YjGt(en:S)key:mapped en ->Pk en ->Key en key ->Ya en(strlit "addr")key ->marked storage_mark YjGo commit en.
Proof.
intros M P K A;refine(marked_walk storage_mark storage_quiet YjGo storage_closed en key commit YDB YjCF YjGl M P A commit_walk _ _ ltac:(intros;discriminate)).
- intros p u f args b ls rt Name Here At Iu Enter;pose proof(path_mapped _ _ _ _ M At)as Mu.
unfold YjCF in Name;rewrite orb_true_iff,!andb_true_iff in Name;destruct Name as[((F0&First) &Len)|((F0&First) &Len)];apply bool_decide_spec in F0;subst f.
+destruct(account_operand O ws item bs pl rows n bo arr tx log buf msg fence first en u key _ args b ls rt destroy_account 1 First Len(proj1(proj2(proj2(proj2 account_decls))))(or_introl eq_refl)Mu K Iu Enter)as(-> &Me&Pe&Ke&Ae).
exact(YjCQ O ws item bs pl rows n bo arr tx log buf msg fence first Layout _ key Me Pe Ke Ae).
+destruct(account_operand O ws item bs pl rows n bo arr tx log buf msg fence first en u key _ args b ls rt set_account 2 First Len(proj1(proj2 account_decls))(or_intror eq_refl)Mu K Iu Enter)as(-> &Me&Pe&Ke&Ae).
exact(YjCL O ws item bs pl rows n bo arr tx log buf msg fence first Layout _ key Me Pe Ke Ae).
- intros p u f args b ls rt Name Here At Iu Enter;pose proof(path_mapped _ _ _ _ M At)as Mu.
unfold YjGl in Name;rewrite !andb_true_iff in Name;destruct Name as((F0&First) &Len);apply bool_decide_spec in F0;subst f.
destruct(account_operand O ws item bs pl rows n bo arr tx log buf msg fence first en u key _ args b ls rt destroy_account 1 First Len(proj1(proj2(proj2(proj2 account_decls))))(or_introl eq_refl)Mu K Iu Enter)as(-> &Me&Pe&Ke&Ae).
exact(YjGs _ key Me Pe Ke Ae).
Qed.
Lemma YjGu p:commits p=true ->account_mark p=false/\storage_mark p=false.
Proof. intro H;destruct p;try discriminate H;destruct p1;try discriminate H;destruct o as[[[?|][?|]]|];try discriminate H;destruct p2;try(cbn in H;repeat match type of H with context[match ?x with _=>_ end]=>destruct x;try discriminate H end);split;reflexivity. Qed.
Section Writers.
Variables start caller:S.
Hypothesis M0:mapped start.
Hypothesis Base:base_addr start=n2w sourceBase.
Hypothesis Root:reached QG.entry_call start Yd4 caller.
Hypothesis Query:forall s key ret t,reached Yb4 caller query s ->Pk s ->Ya s(strlit "addr")key ->Key s key ->evaluate(query,s)=(Some(panSem.Return ret),t) ->Pk t/\keep s t.
Section Body.
Variables(en:S)(key:word 64)(p:prog 64).
Hypothesis In0:List.In p[create;clear_account].
Hypothesis Here0:YyB start caller p en.
Hypothesis P:Pk en.
Hypothesis K:Key en key.
Hypothesis A:Ya en(strlit "addr")key.
Lemma YjGv:mapped en.
Proof. exact(YjCm start caller M0 _ _ Here0). Qed.
Lemma YjGw q u f args b ls rt:YjGk f args=true ->YN q f args ->reached p en q u ->Inv en key u ->QJ.entry_call u f args b ls rt ->YyB start caller b(set_locals ls(dec_clock u)) /\b=get_account/\mapped(set_locals ls(dec_clock u)) /\Pk(set_locals ls(dec_clock u)) /\ Key(set_locals ls(dec_clock u))key/\Ya(set_locals ls(dec_clock u))(strlit "addr")key.
Proof.
intros Name Here At Iu Enter;split.
- refine(YjCl start caller _ _ _ _ Here0 _);eapply reached_child;[exact At|].
destruct q;cbn[Qaq.YN]in Here;try contradiction;destruct Here as[-> ->]; [exact(called_run _ _ _ _ _ _ _ Enter)|exact(bound_run _ _ _ _ _ _ _ _ _ Enter)].
- unfold YjGk in Name;apply andb_true_iff in Name as(F0&Name);apply bool_decide_spec in F0;subst f;apply andb_true_iff in Name as(First&Len).
exact(account_operand O ws item bs pl rows n bo arr tx log buf msg fence first en u key _ args b ls rt get_account 1 First Len(proj2(proj2(proj2 lookup_decls)))(or_introl eq_refl)(path_mapped _ _ _ _ YjGv At)K Iu Enter).
Qed.
Lemma YjGx q u f args b ls rt:storage_only f args=true ->reached p en q u ->Inv en key u ->QJ.entry_call u f args b ls rt ->b=clear_storage/\mapped(set_locals ls(dec_clock u)) /\Pk(set_locals ls(dec_clock u)).
Proof.
intros Name At Iu Enter;pose proof(path_mapped _ _ _ _ YjGv At)as Mu;apply bool_decide_spec in Name;subst f.
destruct(Y5B u _ _ b ls rt _ _ _(proj1 Mu)Enter(proj1(proj2(proj2 account_decls))))as(-> &_).
exact(conj eq_refl(conj(YjCK u ls Mu)(YjCI O ws item bs pl rows n bo arr tx log buf msg fence first u ls(proj1 Iu)))).
Qed.
Lemma YjGy q u f args b ls rt:YjCj f args=true ->YN q f args ->reached p en q u ->Inv en key u ->QJ.entry_call u f args b ls rt ->Rule b(set_locals ls(dec_clock u)).
Proof.
intros Name Here At Iu Enter;unfold YjCj in Name;destruct(bool_decide(f=strlit "get_account"))eqn:F0.
- assert(N1:YjGk f args=true)by(unfold YjGk;rewrite F0;exact Name).
destruct(YjGw q u f args b ls rt N1 Here At Iu Enter)as(Edge& -> &Me&Pe&Ke&Ae).
exact(YjCo O ws item bs pl rows n bo arr tx log buf msg fence first Layout start caller M0 Base Query _ key Edge Pe Ke Ae).
- destruct(YjGx q u f args b ls rt Name At Iu Enter)as(-> &Me&Pe);exact(YjCP O ws item bs pl rows n bo arr tx log buf msg fence first Layout _ Me Pe).
Qed.
Theorem YjGz:marked account_mark account_site p en.
Proof.
pose proof account_entry_walks as W;rewrite List.forallb_forall in W;specialize(W p In0).
refine(marked_walk account_mark YjGi account_site YPk en key p _ YjCj YjGk YjGv P A W YjGy _ _).
- intros q u f args b ls rt Name Here At Iu Enter.
destruct(YjGw q u f args b ls rt Name Here At Iu Enter)as(_& -> &Me&Pe&Ke&Ae);exact(get_entry _ key Me Pe Ke Ae).
- intros q s C At Is.
exact(marked_copy account_mark YjGi account_site YPk YjGr(fun q H=>proj1(YjGu q H))(fun _ _ _=>eq_refl)(fun _=>eq_refl)s key q(path_mapped _ _ _ _ YjGv At)(proj1 Is)(YjCH O ws item bs pl rows n bo arr tx log buf msg fence first en key s K Is)(proj2(proj2 Is))C).
Qed.
Theorem YjH0:marked storage_mark YjGo p en.
Proof.
pose proof storage_entry_walks as W;rewrite List.forallb_forall in W;specialize(W p In0).
refine(marked_walk storage_mark storage_quiet YjGo storage_closed en key p _ YjCj storage_only YjGv P A W YjGy _ _).
- intros q u f args b ls rt Name Here At Iu Enter.
destruct(YjGx q u f args b ls rt Name At Iu Enter)as(-> &Me&Pe);exact(storage_entry _ Me Pe).
- intros q s C At Is.
exact(marked_copy storage_mark storage_quiet YjGo storage_closed YjGt(fun q H=>proj2(YjGu q H))(fun _ _ _=>eq_refl)(fun _=>eq_refl)s key q(path_mapped _ _ _ _ YjGv At)(proj1 Is)(YjCH O ws item bs pl rows n bo arr tx log buf msg fence first en key s K Is)(proj2(proj2 Is))C).
Qed.
End Body.
Variable cut:S.
Hypothesis Entries:YjCx O ws item bs pl rows n bo arr tx log buf msg fence first caller.
Hypothesis Run:evaluate(Yb4,caller)=(None,cut).
Lemma YjH1 q u f args b ls rt:account_writer f args=true ->YN q f args ->reached Yb4 caller q u ->QJ.entry_call u f args b ls rt ->exists key,List.In b[create;clear_account] /\YyB start caller b(set_locals ls(dec_clock u)) /\ Pk(set_locals ls(dec_clock u)) /\Key(set_locals ls(dec_clock u))key/\Ya(set_locals ls(dec_clock u))(strlit "addr")key.
Proof.
intros Name Here At Enter;destruct(Entries q u f args b ls rt Name Here At Enter)as(Pu&key&Ku&Au);exists key.
pose proof(path_mapped _ _ _ _(path_mapped _ _ _ _ M0 Root)At)as Mu.
split;[|split;[split|split;[exact(YjCI O ws item bs pl rows n bo arr tx log buf msg fence first u ls Pu)|split;[exact(YjCJ bs tx log msg fence first u ls key Ku)|exact Au]]]].
- unfold account_writer in Name;apply orb_true_iff in Name as[N0|N0];apply bool_decide_spec in N0;subst f.
+destruct(Y5B u _ _ b ls rt _ _ _(proj1 Mu)Enter(proj1(proj2 credit_decls)))as(-> &_);left;reflexivity.
+destruct(Y5B u _ _ b ls rt _ _ _(proj1 Mu)Enter(proj2(proj2 credit_decls)))as(-> &_);right;left;reflexivity.
- eapply reached_child;[exact At|].
destruct q;cbn[Qaq.YN]in Here;try contradiction;destruct Here as[-> ->]; [exact(called_run _ _ _ _ _ _ _ Enter)|exact(bound_run _ _ _ _ _ _ _ _ _ Enter)].
- exact(reached_trans _ _ _ _ _ _ Root(Y7m _ _ _ _ _ _ _ _ _ _ At Here Enter)).
Qed.
Theorem prefix_accounts q t:reached Yb4 caller q t ->account_mark q=true ->account_site q t.
Proof.
refine(YjBv[]account_mark YjGi store_leaf YDB(fun _ _=>true)account_writer Yb4 caller(fun _=>True)account_site(proj1(path_mapped _ _ _ _ M0 Root))YPk _ _ _ _ _ Yb4(proj1 prefix_entry_walks)caller q t(reached_root _ _)(YjBn _ _ _ Run)Logic.I).
all:try(intros;exact Logic.I);try(intros;discriminate).
intros q0 u f args b ls rt v z Name Here At _ Enter Ev.
destruct(YjH1 q0 u f args b ls rt Name Here At Enter)as(key&I&Edge&Pe&Ke&Ae).
exact(YjGz _ key b I Edge Pe Ke Ae(YjBm _ _ _ _ Ev)).
Qed.
Theorem YjH2 q t:reached Yb4 caller q t ->storage_mark q=true ->YjGo q t.
Proof.
refine(YjBv[]storage_mark storage_quiet store_leaf YDB(fun _ _=>true)account_writer Yb4 caller(fun _=>True)YjGo(proj1(path_mapped _ _ _ _ M0 Root))storage_closed _ _ _ _ _ Yb4(proj2 prefix_entry_walks)caller q t(reached_root _ _)(YjBn _ _ _ Run)Logic.I).
all:try(intros;exact Logic.I);try(intros;discriminate).
intros q0 u f args b ls rt v z Name Here At _ Enter Ev.
destruct(YjH1 q0 u f args b ls rt Name Here At Enter)as(key&I&Edge&Pe&Ke&Ae).
exact(YjH0 _ key b I Edge Pe Ke Ae(YjBm _ _ _ _ Ev)).
Qed.
  Theorem YjH3: (forall x,reached Yb4 caller get_account x ->Pk x/\exists key,Ya x(strlit "addr")key/\Key x key) /\ (forall x,reached Yb4 caller commit x ->Pk x/\exists key,Ya x(strlit "addr")key/\Key x key) /\ (forall x,reached Yb4 caller clear_storage x ->Pk x).
Proof.
pose proof(f_equal(fun p=>fst(fst p))mark_bodies:account_mark get_account=true)as M1.
pose proof(f_equal(fun p=>snd(fst p))mark_bodies:account_mark commit=true)as M2.
pose proof(f_equal snd mark_bodies:storage_mark clear_storage=true)as M3.
split;[|split];intros x At.
- exact(prefix_accounts _ x At M1(or_introl eq_refl)).
- exact(prefix_accounts _ x At M2(or_intror eq_refl)).
- exact(YjH2 _ x At M3 eq_refl).
Qed.
End Writers.
Section Closed.
Variables(be0 rcs skey fee:word 64)(j:N)(raw rd stb sd:word 64)(rn rc sn sc:N)(out del:word 64).
Variables(input:Basic.InputBlob)(ctxt:list(stcname*struct_info))(s0:S)(k lower:N)(caller cut:S).
Let start:=set_clock k s0.
Hypothesis D:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0.
Hypothesis M0:mapped start.
Hypothesis Base:base_addr start=n2w sourceBase.
Hypothesis Root:reached QG.entry_call start Yd4 caller.
Hypothesis U:YB QG.entry_call start lower.
Hypothesis Pairs:YA QG.entry_call start lower.
Hypothesis World:Ya6 start ws.
Hypothesis Storage:YPW O item bs bo arr tx log msg fence first be0 rcs skey fee j raw rd stb sd rn rc sn sc out del caller.
Hypothesis P:Pk caller.
Hypothesis Run:evaluate(Yb4,caller)=(None,cut).
Hypothesis Time:lower<=clock cut.
Definition YjH4(x:S):=exists key,Ya x(strlit "addr")key/\ (Qm2.YcG bs key \/YhQ x bs tx msg fence first key).
Theorem YjH5: (forall x,reached Yb4 caller get_account x ->Pk x/\YjH4 x) /\ (forall x,reached Yb4 caller commit x ->Pk x/\YjH4 x) /\ (forall x,reached Yb4 caller clear_storage x ->Pk x).
Proof.
pose proof(prefix_query O ws item bs pl rows n bo arr tx log buf msg fence first input ctxt s0 k lower caller cut D Root U Pairs World Layout Run Time)as Query.
pose proof(prefix_held O ws item bs pl rows n bo arr tx log buf msg fence first input ctxt s0 k lower caller cut D M0 Base Root U Pairs World Layout Run Time)as Held.
pose proof(YjGT O ws item bs pl rows n bo arr tx log buf msg fence first be0 rcs skey fee j raw rd stb sd rn rc sn sc out del Layout(proj1 World)start caller cut M0 Base Root Query Held Storage P Run)as Entries.
destruct(YjH3 start caller M0 Base Root Query cut Entries Run)as(A&B&C).
assert(Form:forall x,(exists key,Ya x(strlit "addr")key/\Key x key) ->YjH4 x).
{ intros x(key&E& [K|K]);exists key;split;[exact E|left;exact K|exact E|right;exact K]. }
split;[|split;[|exact C]];intros x At;[destruct(A x At)as(Px&Ex)|destruct(B x At)as(Px&Ex)];exact(conj Px(Form x Ex)).
Qed.
End Closed.
End Entries.
End QcrZ.
Module Qcra.
Import Base Classical.
Import finite_map alist.
Import list.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QN QT QJ QG.
Import words.
Import Qc7 Qbv QgF QQ Qea Qdr Qa5 Qaq QiP QU.
Import lemmas.
Import panProps.
Import Parameters.
Open Scope N_scope.
Import QZ Qag QGA Q06 QkD.
Local Opaque guestAst Yi Ybe Yd4.
Import QcHZ Q7Q QGA QE2 QDU QAP QgF Qaa QbD Qdr.
Local Opaque guestAst Yi Ybe Yd4.
  Import QaP QcHa QcHb Qp9 Q3N Qan Qea.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem YjH6(start first site ret:S)out bo arr rcs frame:let caller:=set_var(strlit "out")(ValWord out)(set_locals(locals site)ret)in mapped start ->mapped caller ->reached QG.entry_call start YcQ site ->FLOOKUP(globals caller)(strlit "bo")=Some(ValWord bo) ->Yob start first bo arr ->Yl first bo 32=Word rcs ->field_word bo rcs caller ->w2n arr<=w2n out ->w2n out+96<=dimword 64 ->Ykg(Ylf(w2n out+96))caller ->YdUI caller out ->w2n YG<=w2n bo -> (forall p args,YN p(strlit "create_ether")args ->YcR Yb4 caller(field_word bo rcs)p(strlit "create_ether")args) -> (forall a,cells frame a ->w2n a+8<=w2n bo+88) ->Yhpq caller frame.
Proof.
intros caller M Mc Site Bo(pub&count&txs&ptr&Pub&Count& (_&_&_&Fields) &Gap&Above&Room)Cell Init Order Fit Floor Sponge Front Create Cells high u dst At D a Own.
destruct(Fields 32 ptr ltac:(cbn;tauto))as(_&_&E);unfold Yl in E,Cell;rewrite Cell in E;injection E as<-.
pose proof(proj1 Mc)as Cc.
destruct(Yh82 high start site ret u out M Cc Site At)as(pub2&n2&j&Pub2&N2&Id&_&Lt).
pose proof(YehN start pub2 pub(proj1 M)Pub2 Pub)as ->.
unfold Ya in N2,Count;rewrite Count in N2;injection N2 as<-.
assert(IdC:Ya caller(strlit "index")(n2w j))by(unfold Ya;rewrite<-(YehM high caller u Cc At);exact Id).
pose proof(Yhpp caller bo rcs out j(w2n count)Cc Bo IdC Lt ltac:(lia)ltac:(lia))as Dest.
pose proof(YdVS caller bo rcs out Mc Bo ltac:(lia)Fit Floor Sponge Front Create Dest high u At Init)as Keep.
destruct(Yhpn high u j dst Id D)as(b&p&Bu&Read&Addr).
rewrite(proj2(Yai _ _(proj1 block_output_name_checked)_ _ _ _ Cc receipt_keeps_block_name At)),Bo in Bu.
injection Bu as<-;unfold Yl in Read;unfold field_word in Keep;rewrite Keep in Read;injection Read as<-.
subst dst;pose proof(Cells a Own);intro Eq;apply(f_equal w2n)in Eq;destruct high;rewrite Yo in Eq by lia;lia.
Qed.
End Qcra.
Module Qcrb.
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
Import QeL QJ SiteTracker QQ QN QT Qad Qae.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import Qam QZ Qbp QbY Qac Qc7 Qgn QaM Qab QXc.
Import QSH QTb.
Import QcR QQz Qav QbH Q00 QGi QMl QaP QZy QWQ Q2R Qkp.
Import QOS QY1 Q1r QD3 QkD ProtectedGlobal.
Import QY3 Q2S QDo Q3h.
Import HostMemory.
Open Scope N_scope.
  Lemma YjH7 {F}(s:state 64 F)hp bs pl rows n bo arr c read:Yn s hp ->w2n hp<=w2n Yy ->Yhpv s hp bs pl rows n bo arr c read ->read(bo+n2w 56)%w.
Proof.
intros Ptr Fit(_&_&Restore).
apply NNPP;intro Miss.
set(t:=set_memory(combin.UPDATE(bo+n2w 56)%w(panSem.Word(n2w 0)) (memory s))s).
assert(Keep:forall a,read a ->memory t a=memory s a).
{ intros a A;unfold t;cbn[memory set_memory];rewrite combin.APPLY_UPDATE_THM.
destruct(decide _);congruence. }
destruct(Restore t hp Ptr ltac:(lia)eq_refl eq_refl Keep ltac:(intros;reflexivity))as(_& (idx&h&key&log&bs0&tab&_&_&_&_&_&_&_&Gap& (_&_&_&Fields) &_) &_).
destruct(Fields 56 arr ltac:(cbn;auto))as(_&_&Value).
unfold Yl,t in Value;cbn[memory set_memory]in Value;rewrite combin.APPLY_UPDATE_THM in Value.
destruct(decide _)in Value;[|congruence].
injection Value as<-;change(w2n(n2w 0:word 64))with 0 in Gap;lia.
Qed.
Theorem YjH8 {F}(caller:state 64 F)bo arr pl rows n bs frame:mapped caller -> (forall s,caller_path YtS(Seq YtC Yhq9)s(YeiG false)caller ->exists c raw stable read,Yhq1 s bo arr pl rows n bs c raw stable read/\forall a,cells frame a ->read a) ->YdTp caller frame.
Proof.
intros M Seed flag tail u ptr Path Operand.
set(q:=DecCall(YJl flag)One(strlit "lst_push")(Y2r flag)tail)in*.
destruct stable_loop_routes as(Owner&Replace&Marked&_&Safe&_).
assert(Origin:forall mark,forallb(YaF mark outside_transaction)(functions guestAst)=true ->enclosing_on_spine YtS mark outside_transaction Yb4=Some(Seq YtC YBu) ->mark q=true ->exists s c raw stable read,mapped s/\Yhq1 s bo arr pl rows n bs c raw stable read/\ (forall a,cells frame a ->read a) /\reached(Seq YtC YBu)s q u).
{ intros mark Closed Which Hit;destruct(Y5z YtS mark outside_transaction Closed _ _ Which caller u _(proj1 M)Path Hit)as(s&Prefix&Within).
destruct(Seed s(YhqB YtS(Seq YtC Yhq9)_ _ _ _ Prefix eq_refl _ Replace))as(c&raw&stable&read&Pair&Covers).
exists s,c,raw,stable,read;exact(conj(path_mapped _ _ _ _ M(cut_path_reaches _ _ _ _ _ Prefix))(conj Pair(conj Covers Within))). }
assert(Mu:mapped u)by exact(path_mapped _ _ _ _ M Path).
enough(Live:exists read,YDf u ptr read/\forall a,cells frame a ->read a).
{ destruct Live as(read&Vec&Covers);intros z rv Run;destruct(YhqI u ptr read Mu Vec z rv Run)as(slot&V&K).
exists slot;split;[exact V|intros a W;exact(K a(Covers a W))]. }
destruct flag.
- pose proof(proj1 ProofBatch0082.QY1.exclude_stable_push)as Closed.
destruct(Origin Yrs Closed Owner eq_refl)as(s&c&raw&stable&read&Ms&Pair&Covers&Within).
destruct(Ya5 _ _ _ _ Within)as[(E&_)|(p&v&Edge&Next)];[discriminate E|].
inversion Edge;subst.
+exfalso;pose proof(YaU _ _ Closed _ _ _ _(YfB _ _ _ _(proj1 Ms)Edge)Safe Next)as Off;discriminate Off.
+match goal with Run:evaluate(YtC,_)=(None,_)|-_=>pose proof(Yhq3 _ _ _ _ _ _ _ _ _ _ _ _ Ms Pair Run)as After;pose proof(YI _ _ _ _ Run Ms)as Mv end.
destruct(Y5z Yrs Yrs outside_transaction Closed _ _ Marked _ _ _(proj1 Mv)Next eq_refl)as(entry&Keep&Nested).
pose proof(path_mapped _ _ _ _ Mv(cut_path_reaches _ _ _ _ _ Keep))as Ment.
pose proof(YhqD _ _ _(proj1 Ment)Nested eq_refl)as Eq;subst u.
exists read;split;[exact(YhqH _ _ _ _ _ _ _ _ _ _ _ _ _ Mv After Keep Operand)|exact Covers].
- destruct raw_loop_receipt_path as(RawOwner&No);pose proof(proj1 raw_push_closed)as Closed.
destruct(Origin YR4 Closed RawOwner eq_refl)as(s&c&raw&stable&read&Ms&Pair&Covers&Within).
destruct(Ya5 _ _ _ _ Within)as[(E&_)|(p&v&Edge&Next)];[discriminate E|].
inversion Edge;subst.
+destruct(Yhq7 _ u _ bo arr pl rows n bs c raw read Ms(proj1 Pair)Next eq_refl)as(Bo& (Dom&Ptr) &_&Vec&_).
pose proof(YMY u _ _ _(YdJ u _ _ _ Bo)Dom Ptr)as E.
change(eval u(Ybb(strlit "bo")(YS3 false))=Some(ValWord raw))in E;rewrite E in Operand;injection Operand as<-.
exists read;auto.
+exfalso;pose proof(YaU _ _ Closed _ _ _ _(YfB _ _ _ _(proj1 Ms)Edge)No Next)as Off;discriminate Off.
Qed.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Definition YjH9(bs bo a:word 64):=w2n a+8<=w2n bs \/a=(bo+n2w 56)%w \/a=(bo+n2w 64)%w.
Theorem YjHA(start caller:S)bo arr pl rows n bs frame:mapped caller ->Yiw6 start caller bo arr pl rows n bs -> (forall a,cells frame a ->YjH9 bs bo a) ->YdTp caller frame.
Proof.
intros M Layout Cells.
apply(YjH8 caller bo arr pl rows n bs frame M).
intros s Path;destruct(Layout s Path)as(c&raw&stable&read&hp&Pair&H&Live&Cover).
exists c,raw,stable,read;split;[exact Pair|].
pose proof Pair as((_&_&_& (h&data&count&cap&A&_&_&_&_& (_&Limit) &_) &base&P&Cat) &_).
unfold Yn in A,P;rewrite H in A,P;injection A as<-;injection P as<-.
intros a Own;destruct(Cells a Own)as[Low|[->| ->]].
- apply Cover;right;now left.
- exact(YjH7 s hp bs pl rows n bo arr c read H Limit Cat).
- exact(proj1(proj2 Cat)).
Qed.
End Qcrb.
Module Qcrc.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import QQ QaP QJ QOs QcHY Qb2C Qaa Qag QgF QkD QDK Qea Qam Qac Qdr Qab QcHc QE2 Qagv Qan.
Open Scope N_scope.
Local Opaque evaluate.
Import HostMemory.
Import Qcrb QDo QcHi QcHd.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem YjHB(start s t:S)bo out arr pl rows n bs frame:mapped s ->FLOOKUP(globals s)(strlit "bo")=Some(ValWord bo) ->w2n bs+80<=w2n bo ->w2n bo+88<=w2n out ->Ykg(Ylf(w2n out+96))s ->YdUI s out ->Yiw6 start s bo arr pl rows n bs -> (forall a,cells frame a ->w2n YG<=w2n a/\YjH9 bs bo a) ->Yhpu s frame ->evaluate(Yb4,s)=(None,t) ->holds frame(memory s) ->holds frame(memory t).
Proof.
intros M Bo Order Space Floor Sponge Loop Cells(Field&Calls0)Run.
pose proof(w2n_lt out)as Fit.
assert(Window:YdVT frame(w2n YG)(w2n out)).
{ intros a A;destruct(Cells a A)as(L& [E|[E|E]]);split;try assumption;try lia;rewrite E,Yo by lia;lia. }
pose proof(Yhpt s out frame M Floor Sponge Window Field(YjHA start s bo arr pl rows n bs frame M Loop(fun a A=>proj2(Cells a A)))Calls0)as Sites.
destruct(Yhpm s out frame M Floor(fun a Own=>proj2(Window a Own))Sites)as(Rest&Calls).
apply(YdJV s t frame(proj1 M));[|exact Calls|exact Run].
intros p In Store;destruct(YdK0 p)eqn:Counter;[|exact(Rest p In Store Counter)].
assert(Member:List.In p(filter YdK0(invariant_sites YL5 Yb4)))by(apply filter_In;auto).
rewrite receipt_counter_sites_checked in Member;apply in_map_iff in Member as([n0 name] & <- &Site).
assert(Small:n0<=48).
{ cbn[YdJz List.In]in Site;destruct Site as[E|[E|[E|[E|[]]]]];injection E as<- <-;lia. }
intros u r v At Live Write Flow;apply(holds_local frame(memory u));[|exact Live].
intros a Own;pose proof(proj2(Yai _ _(proj1 block_output_name_checked)_ _ _ _(proj1 M) (eq_refl:keeps_key(strlit "bo")Yn6 Yb4=true)At))as Name.
destruct(proj2(Cells a Own))as[Low|[->| ->]].
- assert(Before:w2n a<w2n(bo+n2w n0)%w)by(rewrite Yo by lia;lia).
exact(proj2(proj2(Yeje u v _ _(bo+n2w n0)%w a r(path_mapped _ _ _ _ M At)(YdJ u _ bo n0(eq_trans Name Bo))Before Write))).
- exact(YhqG u v bo 56 n0 name r(eq_trans Name Bo)ltac:(lia)ltac:(lia)ltac:(lia)Write).
- exact(YhqG u v bo 64 n0 name r(eq_trans Name Bo)ltac:(lia)ltac:(lia)ltac:(lia)Write).
Qed.
End Qcrc.
Module QVP.
Import Base Classical.
Import finite_map alist.
Import list.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QN QT QJ QG.
Import words.
Import Qc7 Qbv Qai QQ Qa5 Qaq Qac QiP QU.
Import lemmas.
Import panProps.
Import Parameters.
Open Scope N_scope.
Import QZ QkD.
Local Opaque guestAst Yi Ybe Yd4.
Import QE2 QDU QAP Qaa.
Local Opaque guestAst Yi Ybe Yd4.
  Import QaP Qp9.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qcra Qcrc Qcrb QDo QcHW QbS QOD Qab QkD QQ QG Qbv QaU QrY QcqC.
  Definition YjHC(start caller:S) (bs bo:word 64):=forall p f args,(f=strlit "create_ether" \/f=strlit "clear_account_preserving_balance") ->YN p f args ->forall u b ls rt r v,reached Yb4 caller p u ->QJ.entry_call u f args b ls rt ->evaluate(b,set_locals ls(dec_clock u))=(r,v) ->Yah r ->forall a,Ydk start a -> (YjH9 bs bo a \/a=(bo+n2w 32)%w) ->memory v a=memory u a.
Theorem YjHD(start first site ret cut merge:S)ls out lower bo arr pl rows n bs rcs:let caller:=set_var(strlit "out")(ValWord out)(set_locals(locals site)ret)in mapped start ->base_addr start=n2w sourceBase ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start YcQ site ->QJ.entry_call site(strlit "process_message_call")[Var Local(strlit "m")]Ybe ls One ->evaluate(Ybe,set_locals ls(dec_clock site))=(Some(panSem.Return(ValWord out)),ret) ->lower<=clock ret ->reached QG.entry_call start Yd4 caller ->evaluate(Yb4,caller)=(None,cut) ->Yj cut=Yj merge ->FLOOKUP(globals caller)(strlit "bo")=Some(ValWord bo) ->Ydk start bo ->w2n bs+80<=w2n bo ->w2n arr<=w2n out ->Yob start first bo arr ->Yl first bo 32=Word rcs ->field_word bo rcs caller ->Yiw6 start caller bo arr pl rows n bs ->YjHC start caller bs bo ->forall a,Ydk start a ->YjH9 bs bo a ->memory merge a=memory caller a.
Proof.
intros caller M Base U P Visit Call Run Time Cont Exec Frame Bo Spot Order FitArr Seed Cell Init Loop Accounts a LowSpot Watch.
pose proof(proj1 LowSpot)as Low;pose proof(proj1 Spot)as Front.
pose proof(path_mapped _ _ _ _ M Cont)as Mc.
assert(Entry:reached QG.entry_call start Ybe(set_locals ls(dec_clock site)))by(eapply reached_child;[exact Visit|eapply bound_run;exact Call]).
pose proof(YdUJ start _ ret out M Base Entry Run)as Sp.
destruct(Ycm _ _ _ U P)as(U1&P1).
destruct(Yhpj start caller lower bo M Base U1 P1 Cont Time Bo)as(ptr&Out&Space&Fit&Floor).
assert(Nm:Ya caller(strlit "out")out)by apply hw_new.
assert(ptr=out)by(unfold Ya in Out,Nm;rewrite Nm in Out;now injection Out).
subst ptr.
assert(Top:w2n a+8<=w2n bo+88).
{ destruct Watch as[L|[->| ->]];[lia|rewrite Yo by lia;lia|rewrite Yo by lia;lia]. }
change(memory(Yj merge)a=memory caller a);rewrite<-Frame.
refine(YjHB start caller cut bo out arr pl rows n bs(Yja a(memory caller a))Mc Bo Order Space Floor Sp Loop ltac:(intros x ->;auto)_ Exec eq_refl).
split.
- refine(YjH6 start first site ret out bo arr rcs _ M Mc Visit Bo Seed Cell Init FitArr Fit Floor Sp Front _ _).
+intros p args Here u b ls0 rt r v At Live Enter E Done.
unfold field_word in*.
rewrite(Accounts p _ args(or_introl eq_refl)Here u b ls0 rt r v At Enter E Done(bo+n2w 32)%w(low_spot_up start bo(bo+n2w 32)%w Spot ltac:(rewrite Yo by lia;lia))(or_intror eq_refl));exact Live.
+intros x ->;exact Top.
- intros p f args _ Kind Here u b ls0 rt r v At Live Enter E Done.
exact(eq_trans(Accounts p f args Kind Here u b ls0 rt r v At Enter E Done a LowSpot(or_introl Watch))Live).
Qed.
End QVP.
Module Qcrd.
Import Qaq.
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
Import QT QaP QQ Qaf QJ Qab QN Qae Qak Qad.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation credit_body:=(Yh guestFn_create_ether).
Local Abbreviation lookup_body:=(Yh guestFn_get_account).
Local Abbreviation commit_body:=(Yh guestFn_modify_state_commit).
Import HostMemory.
Import Qage QN.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qcaj Qcm7 Qb26 QkD.
Import Qagf QVP Qcrb QaV QrY Qan QaQ QaC QaK Qas Qay QaE Qat Qaa.
Import Parameters.
  Definition YjHE(start x y:S)bs pl rows n bo arr:=exists tx log buf msg fence first,Yam x bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first/\ w2n log+YP<=w2n bo/\w2n(YD bs)+64<=w2n bo/\ forall X,Y7 x bs tx msg fence first X ->Y7 y bs tx msg fence first X/\ forall b len p,X b len ->YC b len p -> ((w2n log+YP<=w2n b/\w2n(YD bs)+64<=w2n b) \/ (w2n p+8<=w2n bs/\Ydk start p)) ->memory y p=memory x p.
Lemma YjHF(start x y:S)bs pl rows n bo arr a:YjHE start x y bs pl rows n bo arr ->Ydk start a ->(YjH9 bs bo a \/a=(bo+n2w 32)%w) ->memory y a=memory x a/\exists hp,Yn y hp/\w2n a+8<=w2n hp<=w2n Yy.
Proof.
intros(tx&log&buf&msg&fence&first&Tables&Log&Key&Step)Low Kind.
set(X:=YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first).
destruct(Step X Tables)as((top&os&fs&warm&H&_&Max&_&_&_&_&_&_&_&_&_&_&_&_&Span) &Keep).
assert(Bo:X bo 72)by(left;left;right;right;right;left;left;right;left;auto).
pose proof(Span bo 72 Bo)as(_&_&End).
pose proof(w2n_lt top).
destruct Kind as[[Small|Off]|Off].
- assert(R:X(n2w 88)(w2n bs+80-88))by(left;left;right;right;right;right;right;auto).
pose proof(Span _ _ R)as(_&_&Limit).
change(w2n(n2w 88:word 64))with 88 in Limit.
pose proof(proj1 Low)as Front;change(w2n YG)with 2701132496 in Front.
split;[apply(Keep _ _ a R);[unfold YC;change(w2n(n2w 88:word 64))with 88;lia|right;auto]|exists top;split;[exact H|lia]].
- assert(A:YC bo 72 a)by(unfold YC;destruct Off as[->| ->];rewrite Yo by lia;lia).
split;[apply(Keep _ _ a Bo A);left;auto|exists top;split;[exact H|unfold YC in A;lia]].
- subst a;assert(A:YC bo 72(bo+n2w 32)%w)by(unfold YC;rewrite Yo by lia;lia).
split;[apply(Keep _ _ _ Bo A);left;auto|exists top;split;[exact H|unfold YC in A;lia]].
Qed.
Definition YjHG(start s:S)lower bs pl rows n bo arr:=forall body,List.In body[Yh guestFn_destroy_storage;lookup_body;commit_body] ->forall x y rv,reached Yb4 s body x ->evaluate(body,x)=(Some(panSem.Return rv),y) ->lower<=clock y ->YjHE start x y bs pl rows n bo arr.
Theorem YjHH(start s cut:S)lower bs pl rows n bo arr:mapped s ->evaluate(Yb4,s)=(None,cut) ->lower<=clock cut ->YjHG start s lower bs pl rows n bo arr ->YjHC start s bs bo.
Proof.
intros M Exec Time Steps p f args Name Here u body ls rt r t At Enter Run Flow a Low Kind.
pose proof(YJ _ _(proj1 M)_ _ At)as Cu.
destruct(YeiI u t f args body ls rt r Cu ltac:(unfold YeiH;tauto)Enter Run Flow)as[rv ->].
assert(Child:reached Yb4 s body(set_locals ls(dec_clock u))).
{ eapply reached_child;[exact At|];destruct p;cbn[YN]in Here;try contradiction;destruct Here as[-> ->];first[eapply called_run;exact Enter|eapply bound_run;exact Enter]. }
set(frame:=Yja a(memory u a)).
set(L:=fun z:S=>holds frame(memory z)).
assert(Leaf:forall cmd,List.In cmd[Yh guestFn_destroy_storage;lookup_body;commit_body] ->YdU2 Yb4 s cmd L(YdU3 frame)).
{ intros cmd In x y val Reach E Live.
pose proof(YaP _ _ _ _ Reach)as T;rewrite Exec,E in T;cbn[snd]in T.
destruct(YjHF start x y bs pl rows n bo arr a(Steps cmd In x y val Reach E ltac:(lia))Low Kind)as(Eq&hp&H&Bound).
split;[exact(eq_trans Eq Live)|exists hp;split;[exact H|split;[intros b ->;exact(proj1 Bound)|exact(proj2 Bound)]]]. }
assert(Destroy:YdU2 Yb4 s(Yh guestFn_destroy_storage)L L).
{ intros x y v A B C;exact(proj1(Leaf _(or_introl eq_refl)x y v A B C)). }
pose proof(Leaf lookup_body(or_intror(or_introl eq_refl)))as Lookup.
assert(Commit:YdU2 Yb4 s commit_body(YdU3 frame)L).
{ intros x y v A B(C&_);exact(proj1(Leaf _(or_intror(or_intror(or_introl eq_refl)))x y v A B C)). }
destruct Enter as(vs&_&Look&_).
destruct Name as[->| ->].
- assert(Fn:FLOOKUP Yi(strlit "create_ether")=Some([(strlit "addr",One);(strlit "amount",Comb[One;One;One;One])],(Yh guestFn_create_ether,One)))by(vm_compute;reflexivity).
pose proof(Yak u _ _ _ _ _ _ _ _ Cu Fn Look)as ->.
exact(YdU5 Yb4 s frame M Lookup Commit _ _ _ Child Run eq_refl).
- assert(Fn:FLOOKUP Yi(strlit "clear_account_preserving_balance")=Some([(strlit "addr",One)],(Yh guestFn_clear_account_preserving_balance,One)))by(vm_compute;reflexivity).
pose proof(Yak u _ _ _ _ _ _ _ _ Cu Fn Look)as ->.
exact(YdUB Yb4 s frame M Destroy Lookup Commit _ _ _ Child Run eq_refl).
Qed.
End Qcrd.
Module Qcre.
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
Import QDG Qv8 Qab Qaj QaQ Qat Qbs QbY9.
Open Scope N_scope.
  Definition history_relocation_step {F}(log:word 64)(x y:state 64 F)bs tx msg fence first:=forall owns,Y7 x bs tx msg fence first owns ->Y7 y bs tx msg fence first owns/\ forall b len,owns b len ->True ->forall p,(YC b len p/\w2n p+8<=w2n bs) ->memory y p=memory x p.
Lemma history_relocation_data {F}(log:word 64)(x y:state 64 F)bs tx msg fence first:Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->history_relocation_step log x y bs tx msg fence first.
Proof.
intros D A B owns R;split;[exact(YTe x y bs tx msg fence first owns R D A B)|].
now rewrite(f_equal fst D:memory y=memory x).
Qed.
Lemma history_relocation_frame {F}(log:word 64)(x y:state 64 F)bs tx msg fence first:Yj y=Yj x ->history_relocation_step log x y bs tx msg fence first.
Proof.
intro E;exact(history_relocation_data log x y bs tx msg fence first(f_equal(@Yx _)E) (f_equal(@memaddrs 64 _)E)(f_equal(@be 64 _)E)).
Qed.
Lemma history_relocation_trans {F}(log:word 64)(s x y:state 64 F)bs tx msg fence first:history_relocation_step log s x bs tx msg fence first ->history_relocation_step log x y bs tx msg fence first ->history_relocation_step log s y bs tx msg fence first.
Proof.
intros A B owns R;destruct(A owns R)as(Rx&X);destruct(B owns Rx)as(Ry&Y).
split;[exact Ry|intros b len I L p W;exact(eq_trans(Y b len I L p W)(X b len I L p W))].
Qed.
Definition history_transfer_step {F}(log:word 64)(s t:state 64 F)bs tx msg fence first:=covered_step s t tx msg/\history_relocation_step log s t bs tx msg fence first.
Lemma history_transfer_data {F}(log:word 64)(s t:state 64 F)bs tx msg fence first:Yx t=Yx s ->memaddrs t=memaddrs s ->be t=be s ->history_transfer_step log s t bs tx msg fence first.
Proof.
intros D A B;exact(conj(YOk s t tx msg D A B)(history_relocation_data log s t bs tx msg fence first D A B)).
Qed.
Lemma history_transfer_trans {F}(log:word 64)(s x t:state 64 F)bs tx msg fence first:history_transfer_step log s x bs tx msg fence first ->history_transfer_step log x t bs tx msg fence first ->history_transfer_step log s t bs tx msg fence first.
Proof.
intros(C&R)(E&S);exact(conj(YHg s x t tx msg C E)(history_relocation_trans log s x t bs tx msg fence first R S)).
Qed.
End Qcre.
Module Qcrf.
  Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QaC Qb3 QZ QT QIq QU Qv8 QaE Qit QQ Qg7 QP5 QYK Qac QbG QJ Qeh Qcy Qkf Qb3M QkY Q1O QaK QOk QVo Qat Qau QaT Qae QdJ Qkh Qa0 QcN Qad.
Import ReceiptHistoryRelocationStep.
Open Scope N_scope.
Import Qcre.
Lemma history_relocation_journal {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp stop:Yam s bs pl rows n bo arr tx log builder msg fence first ->Yn s hp ->Yn t stop ->aligned 3 stop ->w2n hp<=w2n stop<=w2n Yy ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") ->memaddrs t=memaddrs s ->be t=be s ->Yyp s t hp log ->history_relocation_step log s t bs tx msg fence first.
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
- intros b len I _ p[W Below].
destruct RX as(h&_&_&_&Ptr&_&_&_&TF&FM&_&_&_&_&_&_&_&_&_&Bounds).
pose proof(Ydf s hp h H Ptr)as Eq;subst h.
destruct(Bounds b len I)as(_&_&End);unfold YC in W;apply Write;lia.
Qed.
Local Abbreviation commit:= (Yh guestFn_modify_state_commit).
Local Abbreviation jset:= (Yh guestFn_jset).
Local Definition account_row:=Build_record_table 16 20 24 32.
Import panProps.
Import Qcre.
Local Opaque evaluate.
Theorem history_relocation_commit_jset {F}(en s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first ret:let R:=fun st=>Yam st bs pl rows n bo arr tx log builder msg fence first in mapped en ->R s ->Yb2 s bs tx ->Yb8 s tx -> (forall spec,List.In spec tx_rows ->Ygy s tx spec) ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbO)) ->reached commit en jset s -> (forall z hp row key,Ya s(strlit "key")key ->reached jset s(Yh guestFn_htab_set)z ->Yn z hp ->Yl z tx 16=Word(Yq row) ->Ybi z hp row ->Ya z(strlit "key")key ->Yau row=20 ->w2n tx+72<=w2n(Yq row) ->YOW z hp row key) ->evaluate(jset,s)=(Some(panSem.Return ret),t) ->history_relocation_step log s t bs tx msg fence first.
Proof.
intros R Map Tables Reads Floor Links Before After Log Cap Visit Supported Run.
pose proof Tables as(hp&old&fresh&warm&Ptr&Al&Limit&BsTx&TxFence&Fence&Msg&First&Block&Ts&_).
destruct(Yzs en s tx(proj1 Map)Visit Ts)as(tab&key&value&_&Field&T&K&V).
destruct(YEH jset s s t hp log tab key value ret(path_mapped _ _ _ _ Map Visit)Ptr Limit ltac:(pose proof(w2n_lt hp);lia)Log Cap T K V(reached_root _ _)Run)as(z&last&rv&stop&count&At&Eval&End&_&Tab&Key&Value&Align&Span&_&Names&Domain&Byte&Write).
assert(Stop:Yn z stop)by(unfold Yn;rewrite Names,!FLOOKUP_UPDATE;reflexivity).
assert(Layout:R z/\Yb2 z bs tx).
{ apply(Yfsx s z bs pl rows n bo arr tx log builder msg fence first hp stop Tables Reads Ptr Stop Align Span Before After);try assumption.
- rewrite Names,!FLOOKUP_UPDATE;reflexivity.
- rewrite Names,!FLOOKUP_UPDATE;reflexivity.
- intros addr Low Away;exact(Write addr(or_introl Low)Away). }
assert(Own:YS bs pl rows n bo arr tx log builder fence first log YP).
{ left;left;unfold YbC;right;right;right;left;right;split;reflexivity. }
destruct(YVN s z bs pl rows n bo arr tx log builder msg fence first hp stop log YP Tables Ptr Stop(proj1 Span)Own After Domain Byte(fun addr Low Away=>Write addr(or_introl Low)ltac:(lia)))as(Cells&RowFrame).
assert(Slot:Yl z tx 16=Word tab)by(rewrite Cells by(lia);exact Field).
assert(Member:List.In account_row tx_rows)by(right;left;reflexivity).
destruct(Yz4 z bs pl rows n bo arr tx log builder msg fence first account_row tab(proj1 Layout)Member Slot)as(h&row&Hp&Hi&Address&RowBinding&Ready&Apart).
unfold Yn in Stop,Hp;rewrite Stop in Hp;injection Hp as<-;subst tab.
assert(Size:Yau row=20)by(exact(proj1(proj2 RowBinding))).
assert(Lower:w2n tx+72<=w2n(Yq row))by(exact(Floor account_row _ Member Field)).
pose proof(Supported z stop row key K At Stop Slot Ready Key Size Lower)as Query.
pose proof(path_mapped _ _ _ _(path_mapped _ _ _ _ Map Visit)At)as MapZ.
assert(Row:YaS z stop row).
{ destruct(RowFrame account_row Member(Links account_row Member))as(h&current&H&Current&Linked).
change(Yl z tx 16=Word(Yq current))in Current.
rewrite Slot in Current;injection Current as Address.
assert(Eq:current=row)by(exact(Ya9 z h stop current row(proj1 Linked)Ready(eq_sym Address))).
subst current;exact(conj Ready(proj2 Linked)). }
refine(history_relocation_trans log s z t bs tx msg fence first _(history_relocation_trans log z last t bs tx msg fence first _(history_relocation_frame log last t _ _ _ _ _ End))).
- refine(history_relocation_journal s z bs pl rows n bo arr tx log builder msg fence first hp stop Tables Ptr Stop Align Span Before After _ _ Domain Byte _).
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
+destruct(Yf3l z last bs pl rows n bo arr tx log builder msg fence first O transaction_fields account_row row stop key value rv Group BsR TxR MsgR Member Slot Row Stop Align Hi Q MapZ Tab Key Value Eval)as(_&_&_&_&_&_&_&Post&Keep).
split;[exact(Yd3 last bs tx msg fence first O X(fun ptr len I=>or_intror I)Post)|].
intros ptr len I _ p W;exact(Keep ptr len p(or_intror I) (proj1 W)).
+destruct(Yf3k false z last bs pl rows n bo arr tx log builder msg fence first O transaction_fields account_row row stop key value rv Group BsR TxR MsgR Member Slot Row Stop Align Hi Q MapZ Tab Key Value Eval)as(_&_&_&_&_&_&_&_&Post&Keep).
split;[exact(Yd3 last bs tx msg fence first O X(fun ptr len I=>or_intror I)Post)|].
intros ptr len I _ p W;exact(Keep ptr len p(or_intror I) (proj1 W)).
Qed.
End Qcrf.
Module Qcrg.
  Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QaC Qb3 QZ QT QUl QaE Qit QQ Qg7 QP5 Qac QbG QJ Qeh Qcy Qkf Qb8X Qb0R QaK QVo Qau QaT Qae QdJ Qkh Qa0 QcN.
Import ReceiptHistoryRelocationStep Q3f.
Import Qcre Qcrf.
Open Scope N_scope.
Local Abbreviation clear_storage:= (Yh guestFn_destroy_storage).
Local Abbreviation journal_del:= (Yh guestFn_jdel).
Local Definition storage_outer_row:=Build_record_table 32 20 24 8.
Theorem history_relocation_jdel {F}(en s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first ret:let R:=fun st=>Yam st bs pl rows n bo arr tx log builder msg fence first in mapped en ->R s ->Yb2 s bs tx ->Yb8 s tx -> (forall spec,List.In spec tx_rows ->Ygy s tx spec) ->FLOOKUP(globals en)(strlit "ts")=Some(ValWord tx) ->Yl s tx 32=Yl en tx 32 ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbO)) ->reached clear_storage en journal_del s ->evaluate(journal_del,s)=(Some(panSem.Return ret),t) ->history_relocation_step log s t bs tx msg fence first.
Proof.
intros R Map Layout Indexes Floor Links Ts Outer Before After Log Cap Visit Run.
destruct(YZv en s tx(proj1 Map)Visit Ts)as(tab&key&_&Field&Table&Operand).
destruct(Yeau clear_storage en s t bs pl rows n bo arr tx log builder msg fence first tab key ret Map Layout Before After Log Cap Table Operand Visit Run)as[Early|(z&last&value&Seen&Eval&Exit&Tables&T&K&Fields&Keep&hp&stop&Ptr&Stop&Align&Span&Bs&Tx&Domain&Byte&Writes)].
- destruct(evaluate_invariants _ _ _ _ Run)as(Domain&_&Byte&_).
exact(history_relocation_data log s t bs tx msg fence first Early Domain Byte).
- assert(Frame:Yyp s z hp log).
{ intros a Low Away;exact(Writes a(or_introl Low)Away). }
assert(Own:YS bs pl rows n bo arr tx log builder fence first log YP).
{ left;left;unfold YbC;right;right;right;left;right;split;reflexivity. }
destruct(YVN s z bs pl rows n bo arr tx log builder msg fence first hp stop log YP Layout Ptr Stop(proj1 Span)Own After Domain Byte(fun a Low Outside=>Frame a Low ltac:(lia)))as(Old&RowFrame).
assert(Slot:Yl z tx 32=Word tab)by(rewrite Fields by lia;now rewrite Outer,Field).
assert(Member:List.In storage_outer_row tx_rows)by(right;right;right;left;reflexivity).
destruct(Yz4 z bs pl rows n bo arr tx log builder msg fence first storage_outer_row tab Tables Member Slot)as(h&row&Hp&Hi&Address&_&Ready&Apart).
unfold Yn in Stop,Hp;rewrite Stop in Hp;injection Hp as<-;subst tab.
assert(Selected:YaS z stop row).
{ destruct(RowFrame storage_outer_row Member(Links storage_outer_row Member))as(h&current&H&Current&Linked).
change(Yl z tx 32=Word(Yq current))in Current.
rewrite Slot in Current;injection Current as Address.
assert(Eq:current=row)by(exact(Ya9 z h stop current row(proj1 Linked)Ready(eq_sym Address))).
subst current;exact(conj Ready(proj2 Linked)). }
pose proof(path_mapped _ _ _ _ Map Seen)as M.
refine(history_relocation_trans log s z t bs tx msg fence first(history_relocation_journal s z bs pl rows n bo arr tx log builder msg fence first hp stop Layout Ptr Stop Align Span Before After Bs Tx Domain Byte Frame) (history_relocation_trans log z last t bs tx msg fence first _(history_relocation_frame log last t _ _ _ _ _ Exit))).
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
intros ptr len I _ p W;exact(Saved ptr len p(or_intror I) (proj1 W)).
Qed.
End Qcrg.
Module Qcrh.
  Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QaC QhV Qbc QbY9 QbYB Qro QZ QT QbMK QbMN Qb0a QU Qav Qec Qaj8 QQ Qa9 Qd2 QfP Qac QdK QEf Qaf Qaq QacV QJ QbML Qeh Qaj Qcy QaK QVo QN Qat Qau Qay Qby QaT Qx7 Qae Qa8 QdJ Qak Qkh Qa0 QE7 QcN Qb3 Qkf QbHz QYK Qg7.
Import ReceiptHistoryRelocationStep.
Import Qcre.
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
Local Example clear_prefix_decls:FLOOKUP Yi(strlit "htab_set")=Some( [(strlit "t",One);(strlit "key",One);(strlit "value",One)],(table_set,One)) /\ FLOOKUP Yi(strlit "sk_make")=Some([(strlit "addr",One);(strlit "key",One)],(Yve,One)) /\ YeZ(strlit "htab_set")=true/\YeZ(strlit "sk_make")=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Opaque evaluate Yi arithmetic_reader arithmetic_read_only.
Local Definition storage_mark_row:=Build_record_table 24 52 56 32.
Lemma marked_links {F}(s:state 64 F)tx: (forall spec,List.In spec tx_rows ->Ygy s tx spec) ->Ygm s tx.
Proof. intro L;split;apply L;cbn[tx_rows List.In];tauto. Qed.
Theorem history_clear_prefix_effects {F}(en caller:state 64 F)site f args bs pl rows n bo arr tx log builder msg fence first:let R:=fun st=>Yam st bs pl rows n bo arr tx log builder msg fence first in mapped en ->R en ->Yb2 en bs tx ->Yb8 en tx ->Yal bs tx ->FLOOKUP(globals en)sk_key=Some(ValWord(YD bs)) -> (forall spec,List.In spec tx_rows ->Ygy en tx spec) ->reached clear_storage en site caller ->YN site f args ->storage_clear_summarized_call f=true ->covered_step en caller tx msg/\history_relocation_step log en caller bs tx msg fence first.
Proof.
intros R Map Ready Reads Floor Order Key Linked At Call Marker.
set(P:=fun s=>covered_step en s tx msg/\history_relocation_step log en s bs tx msg fence first).
assert(Same:forall s t,Yx t=Yx s ->memaddrs t=memaddrs s ->be t=be s ->P s ->P t).
{ intros s t Data Dom Byte(Cov&Rel);split.
- exact(YHg en s t tx msg Cov(YOk s t tx msg Data Dom Byte)).
- exact(history_relocation_trans log en s t bs tx msg fence first Rel(history_relocation_data log s t _ _ _ _ _ Data Dom Byte)). }
assert(Seed:P en)by exact(conj(YOk en en tx msg eq_refl eq_refl eq_refl)(history_relocation_frame log en en _ _ _ _ _ eq_refl)).
assert(MemberMark:List.In storage_mark_row tx_rows)by(right;right;left;reflexivity).
assert(Fit:w2n(YD bs)+52<=dimword 64).
{ pose proof(proj2 Order);pose proof(w2n_lt tx);lia. }
set(Q:=fun s=>R s/\Yb2 s bs tx/\Yb8 s tx/\ (forall spec,List.In spec tx_rows ->Ygy s tx spec) /\ (forall off,off+8<=72 ->Yl s tx off=Yl en tx off) /\ (forall a,scratchStart<=w2n a ->memory s a=memory en a) /\ (forall a,YC msg 176 a ->memory s a=memory en a)).
assert(Transfer:forall s t,Yx t=Yx s ->memaddrs t=memaddrs s ->be t=be s ->Q s ->Q t).
{ intros s t Data Dom Byte(Tables&Indexes&Ordered&Links&Cells&Scratch&Message);split.
- exact(Yzl s t bs pl rows n bo arr tx log builder msg fence first Data Dom Byte Tables).
- split.
+exact(YFG s t bs tx Indexes(f_equal snd Data)Dom Byte(f_equal fst Data)).
+assert(Keep:forall off,Yl t tx off=Yl s tx off)by(intro off;exact(f_equal(fun m=>m(tx+n2w off)%w)(f_equal fst Data))).
split;[apply(Yih s t tx Ordered);intros spec _;apply Keep|].
split.
*intros spec Member;exact(YCx s t tx spec Data Dom Byte(Links spec Member)).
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
{ exact(Yfss en s p xs(YD bs)ls rt(proj1 Map)Key Fit Visit Here Enter). }
assert(Rows:forall hp row,Yl z tx 24=Word(Yq row) ->Ybi z hp row ->YaS z hp row).
{ intros hp row Slot ReadyRow.
destruct(Links storage_mark_row MemberMark)as(h&current&H&Current&L).
change(Yl z tx 24=Word(Yq current))in Current.
rewrite Slot in Current;injection Current as Address.
assert(Eq:current=row)by(exact(Ya9 z h hp current row(proj1 L)ReadyRow(eq_sym Address))).
subst current;exact(conj ReadyRow(proj2 L)). }
assert(Supported:forall hp row key,Yn z hp ->Yl z tx 24=Word(Yq row) ->Ybi z hp row ->Ya z(strlit "key")key ->YaS z hp row/\ YLp(Yq row)(array_order(table_arrays_at row)) (Yc5(table_arrays_at row))key hp(Yau row)).
{ intros hp row key Heap Slot Row KeyRead;split;[exact(Rows hp row Slot Row)|].
assert(Eq:key=YD bs)by(unfold Ya in Operand,KeyRead;rewrite Operand in KeyRead;now injection KeyRead);subst key.
destruct(Yz4 z bs pl rows n bo arr tx log builder msg fence first storage_mark_row(Yq row)Tables MemberMark Slot)as(h&actual&Hp&_&Address&Binding&Actual&_).
unfold Yn in Heap,Hp;rewrite Heap in Hp;injection Hp as<-.
assert(SameRow:actual=row)by(exact(Ya9 z hp hp actual row Actual Row Address)).
subst actual;left;left.
apply(Ydag z bs tx storage_mark_row row Ordered MemberMark(proj2 Order)Slot).
rewrite(proj1(proj2 Binding));reflexivity. }
pose proof Tables as(hp&old&fresh&warm&Ptr&Align&Hi&_&_&_&_&_&_&Ts&_).
destruct(Y3k en z tx(proj1 Map)Entered Ts)as(tab&key&_&Field&T&K&V).
destruct(Yz4 z bs pl rows n bo arr tx log builder msg fence first storage_mark_row tab Tables MemberMark Field)as(h&row&Hp&_&Address&_&ReadyRow&_).
unfold Yn in Ptr,Hp;rewrite Ptr in Hp;injection Hp as<-;subst tab.
destruct(Supported hp row key Ptr Field ReadyRow K)as(Selected&Query).
destruct(Same s z eq_refl eq_refl eq_refl Live)as(Cov&Rel).
split;[refine(YHg en z t tx msg Cov _)|refine(history_relocation_trans log en z t bs tx msg fence first Rel _)].
2:{ intros X RX.
set(base:=YS bs pl rows n bo arr tx log builder fence first).
set(O:=fun ptr len=>base ptr len \/X ptr len).
pose proof(YiT z bs tx msg fence first base X Tables RX)as Group.
assert(BsR:O bs 80)by(left;left;left;left;split;reflexivity).
assert(TxR:O tx 72)by(left;left;right;split;reflexivity).
assert(MsgR:O fence(w2n first-w2n fence))by(left;right;split;reflexivity).
destruct(Yf3l z t bs pl rows n bo arr tx log builder msg fence first O transaction_fields storage_mark_row row hp key(n2w 1)ret Group BsR TxR MsgR MemberMark Field Selected Ptr Align Hi Query(path_mapped _ _ _ _ Map Entered)T K V Run)as(_&_&_&_&_&_&_&Post&Keep).
split;[exact(Yd3 t bs tx msg fence first O X(fun ptr len I=>or_intror I)Post)|].
intros ptr len I _ p0 W;exact(Keep ptr len p0(or_intror I) (proj1 W)). }
exact(YgPd z t bs pl rows n bo arr tx log builder msg fence first hp storage_mark_row row key(n2w 1)ret Tables MemberMark Field Selected Ptr Align Hi Query(path_mapped _ _ _ _ Map Entered)T K V Run(marked_links z tx Links)).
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
destruct(Yfsk z t bs pl rows n bo arr tx log builder msg fence first ret Code Installed Order Tables Indexes Run)as(Next&ReadNext).
destruct(YjT z t(YD bs)ret Code Installed Fit Run)as(Names&Words).
pose proof Tables as(hp&old&fresh&warm&Ptr&_&Hi&_&TxFence&Fence&Msg&First&_).
assert(Stop:Yn t hp)by(unfold Yn;now rewrite Names).
assert(Buffer:YS bs pl rows n bo arr tx log builder fence first(YD bs)64)by(left;apply active_key_region).
destruct(evaluate_invariants _ _ _ _ Run)as(Domain&_&Byte&_).
assert(Writes:forall a,w2n a+8<=w2n hp -> (w2n a+8<=w2n(YD bs) \/w2n(YD bs)+64<=w2n a) ->memory t a=memory z a)by(intros a _ Bounds;apply Words;lia).
destruct(Same s z eq_refl eq_refl eq_refl Live)as(Cov&Rel).
split;[refine(YHg en z t tx msg Cov _)|refine(history_relocation_trans log en z t bs tx msg fence first Rel _)].
2:{ intros X RX.
set(base:=YS bs pl rows n bo arr tx log builder fence first).
set(O:=fun ptr len=>base ptr len \/X ptr len).
pose proof(YiT z bs tx msg fence first base X Tables RX)as Group.
pose proof(Yfef z t bs tx msg fence first O Group(or_introl Buffer) (proj1 Order)(proj2 Order)Names Domain Byte Words)as Post.
split;[exact(Yd3 t bs tx msg fence first O X(fun ptr len I=>or_intror I)Post)|].
intros ptr len I _ p0(W&Below);apply Words;left;pose proof(proj1 Order);lia. }
apply(Y7D z t tx msg hp hp Ptr Stop(N.le_refl _)Domain Byte(marked_links z tx Links)).
exact(YgPh z t bs pl rows n bo arr tx log builder msg fence first hp(YD bs)64 Tables Next Ptr Buffer(proj2 Order)Domain Byte Writes).
Qed.
End Qcrh.
Module Qcri.
  Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QbYC QbZG QZ QT QbMN QaE QQ Qa9 QEf Qeh Qab Qaj QaK Qay QbMS Qby QaT QdJ Qkh Qa0 QE7 QbZH.
Import ReceiptHistoryRelocationStep QcZR QcZS.
Import Qcre Qcrg Qcrh.
Open Scope N_scope.
Local Abbreviation clear_storage:= (Yh guestFn_destroy_storage).
Local Abbreviation journal_del:= (Yh guestFn_jdel).
Theorem history_covered_destroy_storage {F}(en t:state 64 F)bs pl rows n bo arr tx log builder msg fence first ret:let R:=fun st=>Yam st bs pl rows n bo arr tx log builder msg fence first in mapped en ->R en ->Yb2 en bs tx ->Yb8 en tx -> (forall spec,List.In spec tx_rows ->Ygy en tx spec) ->Yal bs tx ->FLOOKUP(globals en)sk_key=Some(ValWord(YD bs)) ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w YbO)) ->evaluate(clear_storage,en)=(Some(panSem.Return ret),t) ->history_transfer_step log en t bs tx msg fence first.
Proof.
intros R Map Ready Reads Floor Links Order Key Before After Log Cap Run.
set(P:=fun st=>R st/\Yb2 st bs tx/\Yb8 st tx/\ (forall spec,List.In spec tx_rows ->Ygy st tx spec)).
assert(Same:forall u v,Yx v=Yx u ->memaddrs v=memaddrs u ->be v=be u ->P u ->P v).
{ intros u v Data Dom Byte(Tables&Indexes&Ordered&Linked);split.
- exact(Yzl u v bs pl rows n bo arr tx log builder msg fence first Data Dom Byte Tables).
- split.
+exact(YFG u v bs tx Indexes(f_equal snd Data)Dom Byte(f_equal fst Data)).
+split.
*apply(Yih u v tx Ordered);intros spec _.
exact(f_equal(fun m=>m(tx+n2w(record_offset spec))%w)(f_equal fst Data)).
*intros spec Member;exact(YCx u v tx spec Data Dom Byte(Linked spec Member)). }
destruct(Yft6 en t ret(proj1 Map)Run)as[Early|(caller&z&last&value&At&Seen&Entry&Eval&Exit)].
- destruct(evaluate_invariants _ _ _ _ Run)as(Domain&_&Byte&_).
exact(history_transfer_data log en t bs tx msg fence first Early Domain Byte).
- destruct(YVB en caller(YJA)(strlit "jdel")Y89 bs pl rows n bo arr tx log builder msg fence first Map Ready Reads Floor Order Key Links At ltac:(split;reflexivity)ltac:(vm_compute;reflexivity))as(Tables&Indexes&Ordered&Linked&Whole&Scratch&Message).
destruct(Same caller z(f_equal(@Yx F)Entry)(f_equal(@memaddrs 64 F)Entry) (f_equal(@be 64 F)Entry)(conj Tables(conj Indexes(conj Ordered Linked))))as(TablesZ&IndexesZ&OrderedZ&LinkedZ).
assert(Outer:Yl z tx 32=Yl en tx 32).
{ change(Yl(Yj z)tx 32=Yl en tx 32);rewrite Entry;exact(Whole 32 ltac:(lia)). }
pose proof Ready as(hp&old&fresh&warm&Ptr&Align&Hi&BsTx&TxFence&Fence&Msg&First&Bs&Ts&_).
pose proof(YnC en z clear_storage journal_del(or_intror(or_introl eq_refl))(proj1 Map)Seen)as Binding.
assert(J:FLOOKUP(globals z)(strlit "journal")=Some(ValWord log))by(rewrite Binding;[exact Log|cbn[transfer_table_bindings List.map List.In];tauto]).
assert(C:FLOOKUP(globals z)(strlit "journal_cap")=Some(ValWord(n2w YbO)))by(rewrite Binding;[exact Cap|cbn[transfer_table_bindings List.map List.In];tauto]).
refine(history_transfer_trans log en caller t bs tx msg fence first _(history_transfer_trans log caller z t bs tx msg fence first _(history_transfer_trans log z last t bs tx msg fence first _(history_transfer_data log last t bs tx msg fence first(f_equal(@Yx F)Exit) (f_equal(@memaddrs 64 F)Exit)(f_equal(@be 64 F)Exit))))).
+exact(history_clear_prefix_effects en caller YJA(strlit "jdel")Y89 bs pl rows n bo arr tx log builder msg fence first Map Ready Reads Floor Order Key Links At ltac:(split;reflexivity)ltac:(vm_compute;reflexivity)).
+exact(history_transfer_data log caller z bs tx msg fence first(f_equal(@Yx F)Entry) (f_equal(@memaddrs 64 F)Entry)(f_equal(@be 64 F)Entry)).
+exact(conj(YgSl en z last bs pl rows n bo arr tx log builder msg fence first value Map TablesZ IndexesZ OrderedZ LinkedZ Ts Outer Before After J C Seen Eval) (history_relocation_jdel en z last bs pl rows n bo arr tx log builder msg fence first value Map TablesZ IndexesZ OrderedZ LinkedZ Ts Outer Before After J C Seen Eval)).
Qed.
End Qcri.
Module Qcrj.
  Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qbc QbZJ QbZK QZ QT QbMO QU QaE QQ Qa9 Qac QEf QJ Qeh Qab Qaj QeX QbMU QbMT QaK QOk QN Qau Qay Qby QaT Qae QdJ Qkh Qa0 QE7 QbZH Q0m.
Import ReceiptHistoryRelocationStep ReceiptHistoryCoveredDestroy Q3f.
Import Qcre Qcrf Qcri.
Open Scope N_scope.
Local Abbreviation commit:= (Yh guestFn_modify_state_commit).
Local Abbreviation clear_storage:= (Yh guestFn_destroy_storage).
Local Abbreviation jset:= (Yh guestFn_jset).
Local Definition commit_writer f:=bool_decide(f=strlit "jset")||bool_decide(f=strlit "destroy_storage").
Local Example commit_writer_decls:FLOOKUP Yi(strlit "jset")=Some( [(strlit "t",One);(strlit "key",One);(strlit "value",One)],(jset,One)) /\ FLOOKUP Yi(strlit "destroy_storage")=Some([(strlit "addr",One)],(clear_storage,One)).
Proof. vm_compute;split;reflexivity. Qed.
Local Opaque evaluate Yi arithmetic_reader.
Theorem history_covered_modify_commit {F}(en t:state 64 F)bs pl rows n bo arr tx log builder msg fence first ret:let R:=fun st=>Yam st bs pl rows n bo arr tx log builder msg fence first in mapped en ->R en ->Yb2 en bs tx ->Yb8 en tx -> (forall spec,List.In spec tx_rows ->Ygy en tx spec) ->Yal bs tx ->FLOOKUP(globals en)sk_key=Some(ValWord(YD bs)) ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w YbO)) -> (forall before z hp row key,reached commit en jset before ->Ya before(strlit "key")key ->reached jset before(Yh guestFn_htab_set)z ->Yn z hp ->Yl z tx 16=Word(Yq row) ->Ybi z hp row ->Ya z(strlit "key")key ->Yau row=20 ->w2n tx+72<=w2n(Yq row) ->YOW z hp row key) ->evaluate(commit,en)=(Some(panSem.Return ret),t) ->history_transfer_step log en t bs tx msg fence first.
Proof.
intros R Map Ready Reads Floor Links Order Key Before After Log Cap Supported Run.
pose proof(proj1 Map)as Code.
set(P:=fun st=>R st/\Yb2 st bs tx/\Yb8 st tx/\ (forall spec,List.In spec tx_rows ->Ygy st tx spec) /\ history_transfer_step log en st bs tx msg fence first).
assert(Same:forall u v,Yx v=Yx u ->memaddrs v=memaddrs u ->be v=be u ->P u ->P v).
{ intros u v Data Dom Byte(Tables&Indexes&Ordered&Linked&Cov).
refine(conj(Yzl u v bs pl rows n bo arr tx log builder msg fence first Data Dom Byte Tables) (conj(YFG u v bs tx Indexes(f_equal snd Data)Dom Byte(f_equal fst Data)) (conj _(conj _(history_transfer_trans log en u v bs tx msg fence first Cov(history_transfer_data log u v bs tx msg fence first Data Dom Byte)))))).
- apply(Yih u v tx Ordered);intros spec _.
exact(f_equal(fun m=>m(tx+n2w(record_offset spec))%w)(f_equal fst Data)).
- intros spec Member;exact(YCx u v tx spec Data Dom Byte(Linked spec Member)). }
assert(Writers:Yyg commit en P commit_writer).
{ intros f vs body ls rt Check Lookup u v value Visit Eval Inv.
destruct(Same(Yj u)u eq_refl eq_refl eq_refl Inv)as(Tables&Indexes&Ordered&Linked&Cov).
pose proof(YnC en u commit body(or_introl eq_refl)Code Visit)as Bind.
assert(J:FLOOKUP(globals u)(strlit "journal")=Some(ValWord log))by(rewrite Bind;[exact Log|cbn[transfer_table_bindings List.map List.In];tauto]).
assert(C:FLOOKUP(globals u)(strlit "journal_cap")=Some(ValWord(n2w YbO)))by(rewrite Bind;[exact Cap|cbn[transfer_table_bindings List.map List.In];tauto]).
unfold commit_writer in Check;apply orb_true_iff in Check as[Write|Destroy].
- apply bool_decide_spec in Write;subst f;unfold lookup_code in Lookup;rewrite(proj1 commit_writer_decls)in Lookup.
destruct(_&&_)%bool in Lookup;[injection Lookup as<- _ _|discriminate Lookup].
destruct(Yfsy en u v bs pl rows n bo arr tx log builder msg fence first value Map Tables Indexes Ordered Linked Before After J C Visit(fun z hp row key=>Supported u z hp row key Visit)Eval)as(New&NewIndexes&NewOrder&NewLinks&KeepMessage).
apply(Same v(Yj v)eq_refl eq_refl eq_refl).
refine(conj New(conj NewIndexes(conj NewOrder(conj NewLinks(history_transfer_trans log en u v bs tx msg fence first Cov _))))).
exact(conj(YgSs en u v bs pl rows n bo arr tx log builder msg fence first value Map Tables Indexes Ordered Linked Before After J C Visit(fun z hp row key=>Supported u z hp row key Visit)Eval) (history_relocation_commit_jset en u v bs pl rows n bo arr tx log builder msg fence first value Map Tables Indexes Ordered Linked Before After J C Visit(fun z hp row key=>Supported u z hp row key Visit)Eval)).
- apply bool_decide_spec in Destroy;subst f;unfold lookup_code in Lookup;rewrite(proj2 commit_writer_decls)in Lookup.
destruct(_&&_)%bool in Lookup;[injection Lookup as<- _ _|discriminate Lookup].
assert(K:FLOOKUP(globals u)sk_key=Some(ValWord(YD bs)))by(rewrite Bind;[exact Key|cbn[sk_key transfer_table_bindings List.map List.In];tauto]).
destruct(Y6D u v bs pl rows n bo arr tx log builder msg fence first value(path_mapped _ _ _ _ Map Visit)Tables Indexes Ordered Linked Order K Before After J C Eval)as(New&NewIndexes&NewOrder&NewLinks&Keep&KeepMessage).
apply(Same v(Yj v)eq_refl eq_refl eq_refl).
refine(conj New(conj NewIndexes(conj NewOrder(conj NewLinks(history_transfer_trans log en u v bs tx msg fence first Cov _))))).
exact(history_covered_destroy_storage u v bs pl rows n bo arr tx log builder msg fence first value(path_mapped _ _ _ _ Map Visit)Tables Indexes Ordered Linked Order K Before After J C Eval). }
destruct(Y2x en t ret P Code Same Writers Run(conj Ready(conj Reads(conj Floor(conj Links(history_transfer_data log en en bs tx msg fence first eq_refl eq_refl eq_refl))))))as(_&_&_&_&Cov);exact Cov.
Qed.
End Qcrj.
Module Qcrk.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QaC QaQ QgL Q0m Qb3 QbfE QYl QZ QT QIq QHR QU QaE QQ Qg7 QP5 Qac QbG QJ Qeh Qab Qcy Qkf QkY Q1O QaK QVo Qat Qau QaT Qae QdJ Qkh Qa0 QcN.
Open Scope N_scope.
Local Abbreviation commit:= (Yh guestFn_modify_state_commit).
Local Abbreviation jset:= (Yh guestFn_jset).
Local Definition account_row:=Build_record_table 16 20 24 32.
Local Lemma transaction_field_fits spec:List.In spec tx_rows ->record_offset spec+8<=72.
Proof.
cbn[tx_rows List.In];intros[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]]];vm_compute;discriminate.
Qed.
Import QlS Qbks.
Theorem YjHI {F}(en s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first ret ca:let R:=fun st=>Yam st bs pl rows n bo arr tx log builder msg fence first in mapped en ->R s ->Yb2 s bs tx ->Yb8 s tx -> (forall spec,List.In spec tx_rows ->Ygy s tx spec) ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbO)) ->reached commit en jset s ->Ya en(strlit "addr")ca ->YhQ s bs tx msg fence first ca ->evaluate(jset,s)=(Some(panSem.Return ret),t) ->ReceiptHistoryRelocationStep.history_relocation_step log s t bs tx msg fence first/\ Qcre.history_relocation_step log s t bs tx msg fence first.
Proof.
intros R Map Tables Reads Floor Links Before After Log Cap Visit Addr NewKey Run.
pose proof Tables as(hp&old&fresh&warm&Ptr&Al&Limit&BsTx&TxFence&Fence&Msg&First&Block&Ts&_).
destruct(Yzs en s tx(proj1 Map)Visit Ts)as(tab&key&value&_&Field&T&K&V).
destruct(YEH jset s s t hp log tab key value ret(path_mapped _ _ _ _ Map Visit)Ptr Limit ltac:(pose proof(w2n_lt hp);lia)Log Cap T K V(reached_root _ _)Run)as(z&last&rv&stop&count&At&Eval&End&_&Tab&Key&Value&Align&Span&_&Names&Domain&Byte&Write).
assert(Stop:Yn z stop)by(unfold Yn;rewrite Names,!FLOOKUP_UPDATE;reflexivity).
assert(Layout:R z/\Yb2 z bs tx).
{ apply(Yfsx s z bs pl rows n bo arr tx log builder msg fence first hp stop Tables Reads Ptr Stop Align Span Before After);try assumption.
- rewrite Names,!FLOOKUP_UPDATE;reflexivity.
- rewrite Names,!FLOOKUP_UPDATE;reflexivity.
- intros addr Low Away;exact(Write addr(or_introl Low)Away). }
assert(Own:YS bs pl rows n bo arr tx log builder fence first log YP).
{ left;left;unfold YbC;right;right;right;left;right;split;reflexivity. }
destruct(YVN s z bs pl rows n bo arr tx log builder msg fence first hp stop log YP Tables Ptr Stop(proj1 Span)Own After Domain Byte(fun addr Low Away=>Write addr(or_introl Low)ltac:(lia)))as(Cells&RowFrame).
assert(Slot:Yl z tx 16=Word tab)by(rewrite Cells by(lia);exact Field).
assert(Member:List.In account_row tx_rows)by(right;left;reflexivity).
destruct(Yz4 z bs pl rows n bo arr tx log builder msg fence first account_row tab(proj1 Layout)Member Slot)as(h&row&Hp&Hi&Address&RowBinding&Ready&Apart).
unfold Yn in Stop,Hp;rewrite Stop in Hp;injection Hp as<-;subst tab.
pose proof(YyN en s ca(proj1 Map)Addr Visit)as Exact.
change(FLOOKUP(locals s)(strlit "key")=Some(ValWord ca))in Exact.
assert(EqKey:key=ca)by(unfold Ya in K;rewrite Exact in K;now injection K).
subst key.
assert(Pass:Ycb s z bs tx msg fence first).
{ intros X RX;refine(proj1(YgSm s z bs pl rows n bo arr tx log builder msg fence first hp stop Tables Ptr Stop Align Span Before After _ _ Domain Byte _ X RX)).
- rewrite Names,!FLOOKUP_UPDATE;reflexivity.
- rewrite Names,!FLOOKUP_UPDATE;reflexivity.
- intros addr Low Away;exact(Write addr(or_introl Low)Away). }
pose proof(Ygse z bs tx msg fence first ca account_row stop row(Yoh s z _ _ _ _ _ _ Pass NewKey)Member eq_refl Slot Stop Ready)as Query.
pose proof(path_mapped _ _ _ _(path_mapped _ _ _ _ Map Visit)At)as MapZ.
assert(Row:YaS z stop row).
{ destruct(RowFrame account_row Member(Links account_row Member))as(h&current&H&Current&Linked).
change(Yl z tx 16=Word(Yq current))in Current.
rewrite Slot in Current;injection Current as Address.
assert(Eq:current=row)by(exact(Ya9 z h stop current row(proj1 Linked)Ready(eq_sym Address))).
subst current;exact(conj Ready(proj2 Linked)). }
assert(SetFrame:forall X,Y7 z bs tx msg fence first X ->Y7 last bs tx msg fence first X/\ forall b len a,X b len ->YC b len a ->memory last a=memory z a).
{ intros X RX.
set(base:=YS bs pl rows n bo arr tx log builder fence first).
set(O:=fun ptr len=>base ptr len \/X ptr len).
pose proof(YiT z bs tx msg fence first base X(proj1 Layout)RX)as Group.
assert(BsR:O bs 80)by(left;left;left;left;split;reflexivity).
assert(TxR:O tx 72)by(left;left;right;split;reflexivity).
assert(MsgR:O fence(w2n first-w2n fence))by(left;right;split;reflexivity).
assert(Q:Yf0t z(Yq row)ca)by(exists stop,row;exact(conj Stop(conj eq_refl(conj Row Query)))).
destruct(Yf0w z last bs tx msg fence first account_row(Yq row)ca value rv O BsR TxR MsgR MapZ Group Member Q Slot Tab Key Value Eval)as(Post&Keep&_).
split;[exact(Yd3 last bs tx msg fence first O X(fun ptr len I=>or_intror I)Post)|].
intros b len a I W;exact(Keep b len a(or_intror I)W). }
split.
- refine(ReceiptHistoryRelocationStep.history_relocation_trans log s z t bs tx msg fence first _(ReceiptHistoryRelocationStep.history_relocation_trans log z last t bs tx msg fence first _(ReceiptHistoryRelocationStep.history_relocation_frame log last t _ _ _ _ _ End))).
+refine(Q3f.history_relocation_journal s z bs pl rows n bo arr tx log builder msg fence first hp stop Tables Ptr Stop Align Span Before After _ _ Domain Byte _).
*rewrite Names,!FLOOKUP_UPDATE;reflexivity.
*rewrite Names,!FLOOKUP_UPDATE;reflexivity.
*intros addr Low Away;exact(Write addr(or_introl Low)Away).
+intros X RX;destruct(SetFrame X RX)as(Post&Keep);split;[exact Post|].
intros b len I _ a W;exact(Keep b len a I W).
- refine(Qcre.history_relocation_trans log s z t bs tx msg fence first _(Qcre.history_relocation_trans log z last t bs tx msg fence first _(Qcre.history_relocation_frame log last t _ _ _ _ _ End))).
+refine(Qcrf.history_relocation_journal s z bs pl rows n bo arr tx log builder msg fence first hp stop Tables Ptr Stop Align Span Before After _ _ Domain Byte _).
*rewrite Names,!FLOOKUP_UPDATE;reflexivity.
*rewrite Names,!FLOOKUP_UPDATE;reflexivity.
*intros addr Low Away;exact(Write addr(or_introl Low)Away).
+intros X RX;destruct(SetFrame X RX)as(Post&Keep);split;[exact Post|].
intros b len I _ a W;exact(Keep b len a I(proj1 W)).
Qed.
End Qcrk.
Module Qcrl.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qbc QbZJ QbZK QT QbMO QU QaE QQ Qa9 Qac QEf QJ Qeh Qab Qaj QeX QbMU QbMT QaK QN Qau Qay Qby QaT QdJ Qkh Qa0 QE7 QbZH Q0m.
Import ReceiptHistoryRelocationStep ReceiptHistoryCoveredDestroy Q3f.
Open Scope N_scope.
Local Abbreviation commit:= (Yh guestFn_modify_state_commit).
Local Abbreviation clear_storage:= (Yh guestFn_destroy_storage).
Local Abbreviation jset:= (Yh guestFn_jset).
Local Definition commit_writer f:=bool_decide(f=strlit "jset")||bool_decide(f=strlit "destroy_storage").
Local Example commit_writer_decls:FLOOKUP Yi(strlit "jset")=Some( [(strlit "t",One);(strlit "key",One);(strlit "value",One)],(jset,One)) /\ FLOOKUP Yi(strlit "destroy_storage")=Some([(strlit "addr",One)],(clear_storage,One)).
Proof. vm_compute;split;reflexivity. Qed.
Local Opaque evaluate Yi arithmetic_reader.
Import QlS Qbkt Qcrk.
Definition YjHJ {F} log(s t:state 64 F)bs tx msg fence first:=history_relocation_step log s t bs tx msg fence first/\ Qcre.history_relocation_step log s t bs tx msg fence first.
Lemma YjHK {F} log(s u t:state 64 F)bs tx msg fence first:YjHJ log s u bs tx msg fence first ->YjHJ log u t bs tx msg fence first ->YjHJ log s t bs tx msg fence first.
Proof.
intros(H&L)(H' &L');split.
- exact(history_relocation_trans log s u t bs tx msg fence first H H').
- exact(Qcre.history_relocation_trans log s u t bs tx msg fence first L L').
Qed.
Lemma YjHL {F} log(s t:state 64 F)bs tx msg fence first:Yx t=Yx s ->memaddrs t=memaddrs s ->be t=be s ->YjHJ log s t bs tx msg fence first.
Proof.
intros D M B;split.
- exact(history_relocation_data log s t bs tx msg fence first D M B).
- exact(Qcre.history_relocation_data log s t bs tx msg fence first D M B).
Qed.
Theorem YjHM {F}(en t:state 64 F)bs pl rows n bo arr tx log builder msg fence first ret:let R:=fun st=>Yam st bs pl rows n bo arr tx log builder msg fence first in mapped en ->R en ->Yb2 en bs tx ->Yb8 en tx -> (forall spec,List.In spec tx_rows ->Ygy en tx spec) ->Yal bs tx ->FLOOKUP(globals en)sk_key=Some(ValWord(YD bs)) ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w YbO)) ->forall ca,Ya en(strlit "addr")ca ->YhQ en bs tx msg fence first ca ->evaluate(commit,en)=(Some(panSem.Return ret),t) ->YjHJ log en t bs tx msg fence first.
Proof.
intros R Map Ready Reads Floor Links Order Key Before After Log Cap ca Addr Res Run.
pose proof(proj1 Map)as Code.
set(P:=fun st=>R st/\Yb2 st bs tx/\Yb8 st tx/\ (forall spec,List.In spec tx_rows ->Ygy st tx spec) /\ YjHJ log en st bs tx msg fence first).
assert(Same:forall u v,Yx v=Yx u ->memaddrs v=memaddrs u ->be v=be u ->P u ->P v).
{ intros u v Data Dom Byte(Tables&Indexes&Ordered&Linked&Cov).
refine(conj(Yzl u v bs pl rows n bo arr tx log builder msg fence first Data Dom Byte Tables) (conj(YFG u v bs tx Indexes(f_equal snd Data)Dom Byte(f_equal fst Data)) (conj _(conj _(YjHK log en u v bs tx msg fence first Cov(YjHL log u v bs tx msg fence first Data Dom Byte)))))).
- apply(Yih u v tx Ordered);intros spec _.
exact(f_equal(fun m=>m(tx+n2w(record_offset spec))%w)(f_equal fst Data)).
- intros spec Member;exact(YCx u v tx spec Data Dom Byte(Linked spec Member)). }
assert(Writers:Yyg commit en P commit_writer).
{ intros f vs body ls rt Check Lookup u v value Visit Eval Inv.
destruct(Same(Yj u)u eq_refl eq_refl eq_refl Inv)as(Tables&Indexes&Ordered&Linked&Cov).
pose proof(YnC en u commit body(or_introl eq_refl)Code Visit)as Bind.
assert(J:FLOOKUP(globals u)(strlit "journal")=Some(ValWord log))by(rewrite Bind;[exact Log|cbn[transfer_table_bindings List.map List.In];tauto]).
assert(C:FLOOKUP(globals u)(strlit "journal_cap")=Some(ValWord(n2w YbO)))by(rewrite Bind;[exact Cap|cbn[transfer_table_bindings List.map List.In];tauto]).
unfold commit_writer in Check;apply orb_true_iff in Check as[Write|Destroy].
- apply bool_decide_spec in Write;subst f;unfold lookup_code in Lookup;rewrite(proj1 commit_writer_decls)in Lookup.
destruct(_&&_)%bool in Lookup;[injection Lookup as<- _ _|discriminate Lookup].
assert(AtKey:YhQ u bs tx msg fence first ca).
{ refine(Yoh en u _ _ _ _ _ _ _ Res).
intros X RX;exact(proj1(proj1 Cov X RX)). }
destruct(Ygsr en u v bs pl rows n bo arr tx log builder msg fence first value ca Map Tables Indexes Ordered Linked Before After J C Visit Addr AtKey Eval)as(New&NewIndexes&NewOrder&NewLinks&_).
apply(Same v(Yj v)eq_refl eq_refl eq_refl).
refine(conj New(conj NewIndexes(conj NewOrder(conj NewLinks(YjHK log en u v bs tx msg fence first Cov _))))).
exact(YjHI en u v bs pl rows n bo arr tx log builder msg fence first value ca Map Tables Indexes Ordered Linked Before After J C Visit Addr AtKey Eval).
- apply bool_decide_spec in Destroy;subst f;unfold lookup_code in Lookup;rewrite(proj2 commit_writer_decls)in Lookup.
destruct(_&&_)%bool in Lookup;[injection Lookup as<- _ _|discriminate Lookup].
assert(K:FLOOKUP(globals u)sk_key=Some(ValWord(YD bs)))by(rewrite Bind;[exact Key|cbn[sk_key transfer_table_bindings List.map List.In];tauto]).
destruct(Y6D u v bs pl rows n bo arr tx log builder msg fence first value(path_mapped _ _ _ _ Map Visit)Tables Indexes Ordered Linked Order K Before After J C Eval)as(New&NewIndexes&NewOrder&NewLinks&Keep&KeepMessage).
apply(Same v(Yj v)eq_refl eq_refl eq_refl).
refine(conj New(conj NewIndexes(conj NewOrder(conj NewLinks(YjHK log en u v bs tx msg fence first Cov _))))).
split.
exact(proj2(history_covered_destroy_storage u v bs pl rows n bo arr tx log builder msg fence first value(path_mapped _ _ _ _ Map Visit)Tables Indexes Ordered Linked Order K Before After J C Eval)).
exact(proj2(Qcri.history_covered_destroy_storage u v bs pl rows n bo arr tx log builder msg fence first value(path_mapped _ _ _ _ Map Visit)Tables Indexes Ordered Linked Order K Before After J C Eval)). }
destruct(Y2x en t ret P Code Same Writers Run(conj Ready(conj Reads(conj Floor(conj Links(YjHL log en en bs tx msg fence first eq_refl eq_refl eq_refl))))))as(_&_&_&_&Cov);exact Cov.
Qed.
End Qcrl.
Module Qcrm.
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
Import QjI QaC Qeh QbZE Qb3 Q0n QT QU Qan Qgo QbM QxJ Qai QJ QgT QcOZ QnN QY Qbi QaK QaQ QN QG Qbs Qy7 QrY.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Theorem transfer_getter_tracked input ctxt initial k s t ret lower bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let start:=set_clock k initial in reached QG.entry_call start(Yh guestFn_get_account)s ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->evaluate(Yh guestFn_get_account,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->w2n YG<=w2n bs ->forall key,YiE5 s bs tx key ->Ya s(strlit "addr")key -> (Yam s bs pl rows n bo arr tx log builder msg fence first/\Yb2 s bs tx) ->forall X,Y7 s bs tx msg fence first X ->frozen X(Ydk start)s t.
Proof.
intros D start Visit U P Run Time Sponge key Query Ka Ix X RX.
pose proof(proj1 Ix)as RM.
set(base:=YS bs pl rows n bo arr tx log builder fence first).
set(O:=fun ptr len=>base ptr len \/X ptr len).
pose proof(YiT s bs tx msg fence first base X RM RX)as Tables.
assert(BsR:O bs 80)by(left;left;left;left;split;reflexivity).
assert(TxR:O tx 72)by(left;left;right;split;reflexivity).
assert(MsgR:O fence(w2n first-w2n fence))by(left;right;split;reflexivity).
assert(P88:O(n2w 88)(w2n bs+80-88))by(left;left;left;right;right;right;right;right;split;reflexivity).
assert(Watch:frozen O(Ydk start)s t).
{ destruct Query as[Separated|(TxKey&BlockKey)].
- assert(L:Yem s bs tx key).
{ destruct Separated as[Lo|Hi];[exact(QbZE.transfer_low_key s bs pl rows n bo arr tx log builder msg fence first key RM(proj2 Ix)Lo)|now left]. }
destruct(Ygr s bs tx key(proj2 Ix)L)as(Tx&Bl).
exact(proj2(proj2(tri_account_tables_k(Ydk start)input ctxt initial k(Yh guestFn_get_account)s s t ret bs pl rows n bo arr tx log builder msg fence first O D Visit(reached_root _ _)RM Tables BsR TxR MsgR Sponge key Tx Bl Ka(witness_tri input ctxt initial k s t ret lower bs pl rows n bo arr tx log builder msg fence first O s D Visit U P Run Time Sponge P88)Run))).
- assert(Pair:Yam t bs pl rows n bo arr tx log builder msg fence first/\ Y7 t bs tx msg fence first O/\frozen O(Ydk start)s t).
{ refine(YNY input ctxt initial k(Yh guestFn_get_account)s s t ret(fun u=>Yam u bs pl rows n bo arr tx log builder msg fence first/\ Y7 u bs tx msg fence first O/\frozen O(Ydk start)s u)D Visit(reached_root _ _)(conj RM(conj Tables(fun a _=>eq_refl)))_ _ _ _ Run).
- intros u v E(R&A&Fz);split;[exact(Ycs u v _ _ _ _ _ _ _ _ _ _ _ _ E R)|].
exact(conj(Ya4 u v bs tx msg fence first E O A)(frozen_frame O(Ydk start)s u v E Fz)).
- intros u((hp&_&_&_&H&Al&Hi&B&T&Fm&Mf&End&_) &_).
exists hp;split;[exact H|split;[exact Al|lia]].
- intros u v hp next(R&A&Fz)Fr;split.
+exact(YJu u v bs pl rows n bo arr tx log builder msg fence first hp next R Fr).
+split;[exact(Yt7 u v _ _ _ _ _ _ hp next A Fr)|].
intros a T;rewrite(table_older_words _ _ _ _ Fr a(tracked_below u(Ydk start)bs tx msg fence first O hp a A(table_heap_before _ _ _ _ Fr)T));exact(Fz a T).
- intros en last v At Fr Ad(R&A&Fz)Opt.
pose proof(Ya8 _ _ _ _ _ _ _ _ At Run Opt)as Ck.
pose proof(reached_trans _ _ _ _ _ _ Visit At)as Site.
destruct(resident_layout input ctxt initial k en last v lower bs pl rows n bo arr tx log builder msg fence first D Site U P Opt ltac:(lia)Sponge key(YoN s en tx 8 20 key Fr TxKey) (YoN s en bs 72 20 key Fr BlockKey) (Ad key Ka)R O A BsR TxR MsgR P88)as(Post&Own&Keep).
exact(conj Post(conj Own(fun a H=>eq_trans(Keep a H)(Fz a H)))). }
exact(proj2(proj2 Pair)). }
intros a(Lo&b&len&R&C);apply Watch;split;[exact Lo|exists b,len;exact(conj(or_intror R)C)].
Qed.
End Qcrm.
Module Qcrn.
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
Import Qas QT QU Qan QQ QbM Qa9 Qai QJ Qab QaK QN QG Qay.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import QbZJ QbZK QZ QT QbMO QU QaE QQ Qa9 QJ Qab QbMU QbMT QaK QOk QN Qau Qay Qby QaT Qae QE7 QbZH Q0m QbZI.
Import ReceiptHistoryRelocationStep ReceiptHistoryCoveredDestroy Q3f.
Open Scope N_scope.
Local Abbreviation commit:= (Yh guestFn_modify_state_commit).
Local Abbreviation clear_storage:= (Yh guestFn_destroy_storage).
Local Abbreviation jset:= (Yh guestFn_jset).
Import Qcrd QcZT Qdf Qkf Qat.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation lookup:=(Yh guestFn_get_account).
Import Qcrl QHR QlS QcIf QcOZ Qm2.
Definition count_address(s:S)bs tx msg fence first addr:=YcG bs addr \/YhQ s bs tx msg fence first addr.
Definition YjHN(en:S)tx:= (forall before z hp row key,reached commit en jset before ->Ya before(strlit "key")key ->reached jset before(Yh guestFn_htab_set)z ->Yn z hp ->Yl z tx 16=Word(Yq row) ->Ybi z hp row ->Ya z(strlit "key")key ->Yau row=20 ->w2n tx+72<=w2n(Yq row) ->YOW z hp row key) .
Definition YjHO(en:S)body bs pl rows n bo arr:=exists tx log buf msg fence first,Ybu en bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first/\ Yal bs tx/\FLOOKUP(globals en)sk_key=Some(ValWord(YD bs)) /\ w2n YG<=w2n bs/\w2n bs+80<=w2n log/\w2n log+YP<=w2n tx/\ w2n log+YP<=w2n bo/\w2n(YD bs)+64<=w2n bo/\ FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) /\ FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w YbO)) /\ (body=commit ->exists key,Ya en(strlit "addr")key/\count_address en bs tx msg fence first key) /\ (body=lookup ->exists key,Ya en(strlit "addr")key/\count_address en bs tx msg fence first key).
Lemma YjHP(start s t:S)bs pl rows n bo arr tx log buf msg fence first:Yam s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ->w2n log+YP<=w2n bo ->w2n(YD bs)+64<=w2n bo ->ReceiptHistoryRelocationStep.history_relocation_step log s t bs tx msg fence first ->Qcre.history_relocation_step log s t bs tx msg fence first ->YjHE start s t bs pl rows n bo arr.
Proof.
intros R Log Key Hi Lo.
exists tx,log,buf,msg,fence,first;split;[exact R|split;[exact Log|split;[exact Key|]]].
intros X RX;split;[exact(proj1(Hi X RX))|].
intros b len p Own A[Above|(Below&_)].
- exact(proj2(Hi X RX)b len Own Above p A).
- exact(proj2(Lo X RX)b len Own Logic.I p(conj A Below)).
Qed.
Theorem YjHQ input ctxt s0 k lower(s t:S)body ret bs pl rows n bo arr:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->mapped s ->(body=lookup ->reached QG.entry_call start lookup s) ->List.In body[clear_storage;lookup;commit] ->evaluate(body,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->YjHO s body bs pl rows n bo arr ->YjHE start s t bs pl rows n bo arr.
Proof.
intros D start U P Ms Origin Kind Run Time(tx&log&buf&msg&fence&first& (RM&Reads&Fields&Links) &Order&Key&Front&Before&After&LogBo&KeyBo&Log&Cap&Supported&Query).
destruct Kind as[<-|[<-|[<-|[]]]].
- refine(YjHP start s t bs pl rows n bo arr tx log buf msg fence first RM LogBo KeyBo _ _).
+exact(proj2(ReceiptHistoryCoveredDestroy.history_covered_destroy_storage s t bs pl rows n bo arr tx log _ msg fence first ret Ms RM Reads Fields Links Order Key Before After Log Cap Run)).
+exact(proj2(Qcri.history_covered_destroy_storage s t bs pl rows n bo arr tx log _ msg fence first ret Ms RM Reads Fields Links Order Key Before After Log Cap Run)).
- pose proof(Origin eq_refl)as Site.
destruct(Query eq_refl)as(addr&Addr&Lookup).
set(builder:=BuilderKeyBuffer buf).
assert(Ix:Ybu s bs pl rows n bo arr tx log builder msg fence first)by exact(conj RM(conj Reads(conj Fields Links))).
assert(Q:YiE5 s bs tx addr).
{ destruct Lookup as[L|R];[now left|right;exact(Ygsd s bs tx msg fence first addr R Reads)]. }
exists tx,log,buf,msg,fence,first;split;[exact RM|split;[exact LogBo|split;[exact KeyBo|]]].
intros X RX;split.
{ destruct Lookup as[L|R].
- exact(proj1(Y7X input ctxt s0 k s t ret lower bs pl rows n bo arr tx log builder msg fence first addr D Site U P Run Time Front Addr L Ix X RX)).
- destruct(Yhrp input ctxt s0 k s t addr lower bs pl rows n bo arr tx log builder msg fence first ret D Site U P Ix Addr R Front Run Time)as(_&Rel&_).
exact(proj1(Rel X RX)). }
intros b len a I W[(High&_)|(_&Low)].
+refine(QcZW.transfer_getter_tracked input ctxt s0 k s t ret lower bs pl rows n bo arr tx log builder msg fence first D Site U P Run Time Front addr Q Addr(conj RM Reads)X RX a _).
split;[unfold YC in W;lia|exists b,len;exact(conj I W)].
+refine(Qcrm.transfer_getter_tracked input ctxt s0 k s t ret lower bs pl rows n bo arr tx log builder msg fence first D Site U P Run Time Front addr Q Addr(conj RM Reads)X RX a _).
split;[exact Low|exists b,len;exact(conj I W)].
- destruct(Supported eq_refl)as(ca&Addr& [Sep|ResKey]).
+assert(Keys:YjHN s tx).
{ intros u z hp row key Visit Arg _ _ _ _ _ Width Lower.
pose proof(YyN s u ca(proj1 Ms)Addr Visit)as Exact.
change(FLOOKUP(locals u)(strlit "key")=Some(ValWord ca))in Exact.
assert(key=ca)by(unfold Ya in Arg;rewrite Exact in Arg;now injection Arg).
destruct Order as(Lo&Hi);subst key;left;rewrite Width;destruct Sep as[Small|High];[left;left;lia|right;exact High]. }
refine(YjHP start s t bs pl rows n bo arr tx log buf msg fence first RM LogBo KeyBo _ _).
*exact(proj2(QcZT.history_covered_modify_commit s t bs pl rows n bo arr tx log _ msg fence first ret Ms RM Reads Fields Links Order Key Before After Log Cap Keys Run)).
*exact(proj2(Qcrj.history_covered_modify_commit s t bs pl rows n bo arr tx log _ msg fence first ret Ms RM Reads Fields Links Order Key Before After Log Cap Keys Run)).
+destruct(YjHM s t bs pl rows n bo arr tx log _ msg fence first ret Ms RM Reads Fields Links Order Key Before After Log Cap ca Addr ResKey Run)as(Hi&Lo).
exact(YjHP start s t bs pl rows n bo arr tx log buf msg fence first RM LogBo KeyBo Hi Lo).
Qed.
End Qcrn.
Module Qcro.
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
Import QeD QT Qag Qfw Qaf QJ Qab QN.
Open Scope N_scope.
Import Qak QaX QaM QbY Qa5 QdB.
Import Qt8 Qas QfQ Qby Qa7 Qaf QJ QU Qay QaE Qdf Qa9.
Local Abbreviation commit:= (Yh guestFn_modify_state_commit).
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation lookup:=(Yh guestFn_get_account).
Import Qcrn QkD Qtu Qic.
Local Definition inside_tx f:=YhP f&&Ydx f.
Local Definition YjHR:=[sk_key;strlit "journal";strlit "journal_cap"].
Local Example helper_keys_ok:forallb(fun k=>forallb(Qag.entry_ok k inside_tx)(functions guestAst) &&keeps_key k inside_tx Yaf&&keeps_key k inside_tx Yb4)YjHR=true.
Proof. vm_compute;reflexivity. Qed.
Definition YjHS(x:S)body bs pl rows n bo arr:=exists tx log buf msg fence first,Ybu x bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first/\ FLOOKUP(globals x)(strlit "journal")=Some(ValWord log) /\ w2n log+YP<=w2n tx/\ (body=commit ->exists key,Ya x(strlit "addr")key/\count_address x bs tx msg fence first key) /\ (body=lookup ->exists key,Ya x(strlit "addr")key/\count_address x bs tx msg fence first key).
Theorem YjHT(start en caller x:S)body bo arr pl rows n bs cell:code en=Yi ->Yk0 start bo pl bs cell ->count_state start en bo arr pl rows n bs cell ->FLOOKUP(globals en)sk_key=Some(ValWord(YD bs)) ->reached Yaf en Yd4 caller ->reached Yb4 caller body x ->YjHS x body bs pl rows n bo arr ->YjHO x body bs pl rows n bo arr.
Proof.
intros C(b&_&_&_&_&Sw&Wb&_&Klo&_)State Sk Visit R(tx&log&buf&msg&fence&first&Tables&Log&End&Keys).
assert(Names:forall k,List.In k YjHR ->FLOOKUP(globals x)k=FLOOKUP(globals en)k).
{ intros k I;pose proof helper_keys_ok as OK;apply forallb_forall with(x:=k)in OK;[|exact I].
apply andb_true_iff in OK as(Pair&Pre);apply andb_true_iff in Pair as(Closed&Body).
rewrite(proj2(Yai _ _ Closed _ _ _ _(YJ _ _ C _ _ Visit)Pre R)).
exact(proj2(Yai _ _ Closed _ _ _ _ C Body Visit)). }
pose proof State as((((_& (idx&hp&key&j&hdr&tab&_&Key&J&Cap&_&Gap&Fit&_) &_) &_) &_) &_).
rewrite Sk in Key;injection Key as<-.
rewrite(Names(strlit "journal")ltac:(right;left;reflexivity)),J in Log;injection Log as<-.
exists tx,j,buf,msg,fence,first.
split;[exact Tables|split;[unfold Yal;split;lia|]].
rewrite(Names sk_key ltac:(left;reflexivity)), (Names(strlit "journal")ltac:(right;left;reflexivity)), (Names(strlit "journal_cap")ltac:(right;right;left;reflexivity)).
split;[exact Sk|];do 5(split;[lia|]);exact(conj J(conj Cap Keys)).
Qed.
End Qcro.
Module Qcrp.
Import Qau.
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
Import QT Qag Qan QQ QbM Qaf QJ QnN QN QG.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import Q5D Qa5 Qcg Qa7 Qbg QaW QnX QaM QcmF QcmD QaT QlS Qay QaE Qby Qas Qau Qg7 QnN QccK Qab Q0s Qbp Qav.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Q8t QcqU QM8 Q9r QMK Qbs ReceiptHistoryRelocationStep ReceiptHistoryCoveredTransfer ReceiptHistoryCoveredDestroy Q1B QbnF QcqZ.
Local Abbreviation commit:=(Yh guestFn_modify_state_commit).
Local Abbreviation clear_storage:=(Yh guestFn_destroy_storage).
Local Abbreviation query:=(Yh guestFn_get_account_optional).
Import Qa7 Qcg Qbg Qdh Qaf QBJ Qez QsE Qag QlJ QtW QG Qan QlY Qcr Qa5.
Local Abbreviation S0:=(state 64 HostMemory.HostMemory).
Example tail_marks:forallb(YaF Yea YKO)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Example continuation_after_start:Yfu Yea ProofBatch0087.QsE.Y3S ProofBatch0087.QsE.Yfi0 Yd4=false.
Proof. vm_compute;reflexivity. Qed.
Example scratch_names:forallb(fun k=>forallb(entry_ok k YU7)(functions guestAst)&&keeps_key k YU7 YeH) [strlit "keccak_st";strlit "keccak_pad"]=true.
Proof. vm_compute;reflexivity. Qed.
Lemma YjHU {F} a b(s dest:state 64 F)p:code s=Yi ->excludes_site Yea YKO a=true ->Yea(Seq a b)=false ->Yea p=true ->reached(Seq a b)s p dest ->exists u,evaluate(a,s)=(None,u) /\reached b u p dest.
Proof.
intros C Early Off Mark Visit;destruct(Ya5 _ _ _ _ Visit)as[(<- & <-)|(q&t&Edge&Tail)];[congruence|].
inversion Edge;subst.
- pose proof(YaU _ _ tail_marks _ _ _ _ C Early Tail);congruence.
- eauto.
Qed.
Theorem YjHV {F}(s u:state 64 F):mapped s ->base_addr s=n2w sourceBase ->reached QG.entry_call s YeH u ->Yb6 u Yc1 Yc0 YG.
Proof.
intros M Base Path;assert(Mark:Yea YeH=true)by(vm_compute;reflexivity).
destruct(Ya5 _ _ _ _ Path)as[(E&_)|(q&t&Edge&Tail)];[rewrite<-E in Mark;discriminate Mark|].
inversion Edge;subst.
match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>destruct E as(vs&Args&L&_);unfold lookup_code in L;rewrite(proj1 M),entry_declaration in L;destruct(_&&_)%bool in L;[injection L as<- _ _|discriminate]end.
lazymatch type of Tail with reached _ ?x _ _=>change(reached(Yh guestFn_main)x YeH u)in Tail end.
rewrite main_scratch_prefix in Tail.
lazymatch type of Tail with reached _ ?x _ _=>set(entry:=x)in Tail end.
assert(C:code entry=Yi)by exact(proj1 M).
destruct(YjHU YgB _ entry u _ C eq_refl eq_refl Mark Tail)as(a&Mem&T1).
pose proof(evaluate_code_invariant _ _ _ _ Mem)as Ca;rewrite C in Ca.
destruct(YjHU Ynl _ a u _ Ca eq_refl eq_refl Mark T1)as(b&Sha&T2).
pose proof(evaluate_code_invariant _ _ _ _ Sha)as Cb;rewrite Ca in Cb.
destruct(YjHU YnR _ b u _ Cb eq_refl eq_refl Mark T2)as(c&Sponge&T3).
exact(Y97 entry a b c M Base Mem Sha Sponge _ u T3).
Qed.
  Theorem YjHW input ctxt s0 k(caller:S0)bs tx:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Yd4 caller ->FLOOKUP(globals caller)(strlit "bs")=Some(ValWord bs) ->FLOOKUP(globals caller)(strlit "ts")=Some(ValWord tx) ->w2n bs+80<=w2n tx ->Yb6 caller Yc1 Yc0 YG/\ FLOOKUP(globals caller)sk_key=Some(ValWord(YD bs)) /\ exists log,FLOOKUP(globals caller)(strlit "journal")=Some(ValWord log) /\FLOOKUP(globals caller)(strlit "journal_cap")=Some(ValWord(n2w YbO)) /\ w2n(YD bs)+64<=w2n log/\w2n log+YP<=w2n tx.
Proof.
intros D start M Base Root Bs Ts Pos;pose proof(proj1 M)as C.
destruct ProofBatch0087.QsE.journal_entry_checks as(_&_&_&Closed&Good).
destruct(Yfz _ _ _ Closed _ _ _ _ C Good continuation_after_start Root)as(q&st&Q&At&Path).
pose proof(Yc3 Yea _ _ _ _ C At Q)as In0;rewrite unique_initialized_tail in In0;destruct In0 as[<-|[]].
pose proof(YjHV start st M Base At)as Scr.
destruct(YA3 input ctxt s0 k st _ caller bs tx D At Path Bs Ts Pos)as(j&Lo&Hi&J).
destruct(initialized_block_key_address input ctxt s0 k st D At)as(base&BG&Key).
pose proof(YJ _ _ C _ _ At)as Cs.
pose proof scratch_names as N0;cbn[forallb]in N0;rewrite !andb_true_iff in N0;destruct N0 as((N1&N2) & (N3&N4) &_).
split;[|split].
- unfold Yb6 in*;rewrite(proj2(Yai _ _ N1 _ _ _ _ Cs N2 Path)),(proj2(Yai _ _ N3 _ _ _ _ Cs N4 Path));exact Scr.
- destruct initialized_tail_checked as(_&_&_&_&Stable&Keeps&_).
rewrite(proj2(Yai _ _(proj1 block_pointer_after_init)_ _ _ _ Cs(proj2 block_pointer_after_init)Path)),BG in Bs;injection Bs as<-.
rewrite(proj2(Yai _ _ Keeps _ _ _ _ Cs Stable Path));exact Key.
- destruct journal_globals_fixed as((JStable&JK) &CStable&CK).
destruct(YzB start st M Base At)as(key&log&stop& (_&_&Cap&_) &_).
exists j;split;[rewrite(proj2(Yai _ _ JK _ _ _ _ Cs JStable Path));exact J|split;[|exact(conj Lo Hi)]].
rewrite(proj2(Yai _ _ CK _ _ _ _ Cs CStable Path));exact Cap.
Qed.
End Qcrp.
Module Qcrq.
Import QcrV Qau.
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
Import QmC Qhc QT Qan QQ QbM Qai QJ QbX QaQ QN QG Qae.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import Q5D QeJ Qa5 QkD QaM QcmF QcmD Qct Qdf QaT Qas Qau Qg7 QccK Qab Q0s Qak.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Q8t QcqU QM8 Q9r QMK Qbs ReceiptHistoryRelocationStep ReceiptHistoryCoveredTransfer ReceiptHistoryCoveredDestroy Q1B QbnF QcqZ.
Local Abbreviation commit:=(Yh guestFn_modify_state_commit).
Local Abbreviation clear_storage:=(Yh guestFn_destroy_storage).
Local Abbreviation query:=(Yh guestFn_get_account_optional).
Import Qcqb Qcqo Qcqp Qcqq Qcqr Qcqs Qcqu Qcqy Q7h QcrX QcrZ Qcrp QeJ Qpk Qiz QcmL Qct QbX Qdf QaQ.
Import QcrW.
Section Caller.
Variables bs pl rows n bo arr:word 64.
  Definition YjHX(ws:word 64)(item:table_instance)(caller:S):=exists O tx log buf msg fence first be0 rcs skey fee j raw rd stb sd rn rc sn sc out del,Ybu caller bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first/\ Y7 caller bs tx msg fence first O/\ FLOOKUP(globals caller)(strlit "journal")=Some(ValWord log) /\ (forall b len,Ynn ws item bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->O b len) /\ YKT O item bs arr tx msg(Yhz bo rcs j raw rd stb sd rc sc) /\ YjDW O bs bo tx log msg fence first caller be0 rcs skey fee j/\ YjEK O bs bo log caller rcs j raw rd stb sd rn rc sn sc/\ YjEU O bs tx log msg fence first caller(Yhz bo rcs j raw rd stb sd rc sc)out del/\ YjGI O bs log bo rcs j caller out del.
Variables(input:Basic.InputBlob)(ctxt:list(mlstring*struct_info))(s0:S)(k lower:N)(en caller cut b:S)(cells:word 64).
Let start:=set_clock k s0.
Hypothesis D:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0.
Hypothesis M0:mapped start.
Hypothesis Base:base_addr start=n2w sourceBase.
Hypothesis U:YB QG.entry_call start lower.
Hypothesis Pairs:YA QG.entry_call start lower.
Hypothesis Front:w2n YG<=w2n bs.
Hypothesis En:reached QG.entry_call start Yaf en.
Hypothesis Guard:Ygx b bo arr pl rows n bs cells en.
Hypothesis Path:reached Yaf en Yd4 caller.
  Hypothesis Cache:YdS start caller bs arr.
Hypothesis Return:forall ws item,Ya6 start ws -> (exists hp,Yn caller hp/\Yb0 caller hp ws item) ->Ych caller ws bs ->YjHX ws item caller.
Hypothesis Run:evaluate(Yb4,caller)=(None,cut).
Hypothesis Time:lower<=clock cut.
    End Caller.
End Qcrq.
Module Qcrr.
Import QA4 Qcy Qau.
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
Import Qhc QZ QT Qag QU Qan QQ QbM Qac Qai Qaf QJ QbX QnN QY QN Qat QG Qae.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import Q5D QeJ Qa5 Qbg QaW QcC QkD QaM QcmF QcmD Qct QaT QlS Qas Qau Qa0 Qg7 Qad QnN QccK Qab Q0s.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Q8t QcqU QM8 Q9r QMK Qbs Qaa ReceiptHistoryRelocationStep ReceiptHistoryCoveredTransfer ReceiptHistoryCoveredDestroy Q1B QbnF QcqZ QU.
Local Abbreviation commit:=(Yh guestFn_modify_state_commit).
Local Abbreviation clear_storage:=(Yh guestFn_destroy_storage).
Local Abbreviation query:=(Yh guestFn_get_account_optional).
Import QA4 Qcy Q5D QeJ Qa5 Qbg QaW QcC QkD QaM QcmF QcmD Qct QaT QlS Qas Qau Qa0 Qg7 Qad QnN QccK Qab Q0s.
Import Qpk Qak QbB Qbe Qdb QbL QbF Qbh Qj1 QcrX Qc9 Qdo QaeZ QT0 QgF QbH Qaq Qv8 QaP Qbp QcR QaL Qfj.
Import Q8t QcqU QM8 Q9r QMK Qbs Qaa ReceiptHistoryRelocationStep ReceiptHistoryCoveredTransfer ReceiptHistoryCoveredDestroy Q1B QbnF QcqZ QU.
Import Qcqa Qcqb Qcqc Qcqd Qcqe Qcqg Qcqh Qcqi Qcqj Qcqk Qcql Qcqm Qcqn Qcqo Qcqp Qcqq Qcqr Qcqs Qcqt Qcqu Qea Qab Qav QY3 QOS QQz QTb QcHa QWQ QY1 QeL Qam Q06 QaM Qkp Qdr Q0z QMl QSH Qgi QaZ QcmQ Qc7 Q1r Q15 QdO Qcqy QTl QUo QWz QDW QagY QagX Qhf QcC Q00 Q0Y Qcs QvH QDK Q2S.
Import alist.
  Definition directory_word(tx:word 64)outer(a:word 64):=a=(tx+n2w 32)%w \/exists b len,YV outer b len/\YC b len a.
Definition directory_store_clear(caller:S)tx outer:=forall a e s,List.In(panLang.Store a e)(invariant_sites YL5 Yb4) ->reached Yb4 caller(panLang.Store a e)s ->forall dst v,eval s a=Some(ValWord dst) ->eval s e=Some v ->forall c,directory_word tx outer c ->misses_words c dst(flatten v).
Definition directory_push_header(caller:S)(tx:word 64):=forall s,reached Yb4 caller(Yh guestFn_lst_push)s ->exists l data n cap,FLOOKUP(locals s)(strlit "l")=Some(ValWord l) /\ FLOOKUP(locals s)(strlit "esz")=Some(ValWord(n2w 8)) /\ Yl s l 0=panSem.Word data/\Yl s l 8=panSem.Word n/\Yl s l 16=panSem.Word cap/\ w2n l+24<=w2n tx/\w2n n<=w2n cap/\w2n cap<=w2n Yy.
Section Vectors.
Variables(O:word 64->N->Prop)(ws:word 64)(item:table_instance).
Variables bs pl rows n bo arr tx log buf msg fence first:word 64.
Local Abbreviation Pk:=(Yoj O ws item bs pl rows n bo arr tx log buf msg fence first).
Local Abbreviation Key:=(Yuz bs tx msg fence first).
Hypothesis Layout:YqI O ws item bs pl rows n bo arr tx log buf fence first.
Hypothesis Early:w2n YG<=w2n ws.
Variable caller:S.
Hypothesis Mc:mapped caller.
Hypothesis Bo:FLOOKUP(globals caller)(strlit "bo")=Some(ValWord bo).
Variables(rcs:word 64)(j:N).
Variables(raw rd stb sd:word 64)(rn rc sn sc:N).
Local Abbreviation Writes0:=(Yy0 bo rcs j).
Local Abbreviation Inv0:=(YGz O ws item bs pl rows n bo arr tx log buf msg fence first caller rcs j).
Local Abbreviation Steady0:=(steady O bs log Writes0).
Local Abbreviation Yhz:=(Yhz bo rcs j raw rd stb sd rc sc).
Hypothesis Free:YKT O item bs arr tx msg Yhz.
Hypothesis Facts:YjEK O bs bo log caller rcs j raw rd stb sd rn rc sn sc.
Definition loop_words(hp:word 64):footprint:=fun a:word 64=>w2n a+8<=w2n hp/\(outside Yhz a \/exists o,List.In o[0;8;16] /\a=(stb+n2w o)%w).
Definition push_words(hp:word 64):footprint:=fun a:word 64=>w2n a+8<=w2n hp/\outside Yhz a.
Lemma raw_push_vector(s u:S)q l P:mapped s ->FLOOKUP(globals s)(strlit "bo")=Some(ValWord bo) ->P(bo+n2w 40)%w ->Yao s bo 40 l ->YDf s l P ->reached YtC s q u ->YR4 q=true ->FLOOKUP(globals u)(strlit "bo")=Some(ValWord bo) /\Yao u bo 40 l/\YDf u l P.
Proof.
intros M Bo0 Cell Slot Live At Mark;remember(clock s)as fuel;revert s M Bo0 Slot Live At Heqfuel.
induction fuel as[n0 IH]using(well_founded_induction N.lt_wf_0);intros s M Bo0 Slot Live At ->.
destruct(Ya5 _ _ _ _ At)as[(Eq&_)|(child&v&E&Next)];[subst q;discriminate Mark|].
unfold YtC in E;inversion E;subst.
- assert(u=dec_clock s)as ->.
{ destruct(Ya5 _ _ _ _ Next)as[(_& <-)|(q1&v1&E1&N1)];[reflexivity|exfalso].
pose proof(proj1 raw_push_closed)as Closed.
assert(Off:excludes_site YR4 outside_transaction q1=true).
{ unfold YwE in E1;inversion E1;subst;[eapply YeP;[exact Closed|exact(proj1 M:code(dec_clock s)=Yi)|eassumption|reflexivity]|reflexivity]. }
pose proof(YaU _ _ Closed _ _ _ _(YfB _ _ _ _(proj1 M:code(dec_clock s)=Yi)E1)Off N1);congruence. }
exact(conj Bo0(conj Slot Live)).
- match goal with H:?r=None \/?r=Some panSem.Continue|- _=>destruct H as[->| ->]end.
+lazymatch goal with Run:evaluate(YwE,dec_clock s)=(None,?z) |- _=>pose proof(evaluate_clock _ _ _ _ Run)as Drop;change(clock z<=clock s-1)in Drop;destruct(YfDO(dec_clock s)z bo l P M Bo0 Slot Live Run)as(New&Kept);refine(IH(clock z)ltac:(lia)z(YI _ _ _ _ Run M)_ _ New Next eq_refl); [rewrite(Yap _ _(proj1 block_output_name_checked) (_,dec_clock s) (proj1 M) (eq_refl:keeps_key(strlit "bo")Yn6 YwE=true)_ _ Run);exact Bo0|split;[rewrite(proj1(evaluate_invariants _ _ _ _ Run));exact(proj1 Slot)|unfold Yl in*;rewrite Kept by exact Cell;exact(proj2 Slot)]]end.
+exfalso;lazymatch goal with H:evaluate(YwE,_)=(Some panSem.Continue,_) |- _=>exact(YfF YwE eq_refl _ _ _ H)end.
Qed.
Lemma YjHY z hp:Inv0 z ->reached Yb4 caller receipt_rows z ->Yn z hp -> (forall q u,reached YtC z q u ->YR4 q=true ->FLOOKUP(globals u)(strlit "bo")=Some(ValWord bo) /\Yao u bo 40 raw/\YDf u raw(loop_words hp)) /\ forall u1 x,evaluate(YtC,z)=(None,u1) ->caller_path Yrs stable_push x YBu u1 ->FLOOKUP(globals x)(strlit "bo")=Some(ValWord bo) /\Yao x bo 72 stb/\YDf x stb(push_words hp).
Proof.
intros Inv At H;pose proof(path_mapped _ _ _ _ Mc At)as Mz.
pose proof Inv as((Pz&Kz&Sz) &Lz);destruct Facts as(Raw&Stb&Hdr&Data).
pose proof Pz as((RM&_) &_);destruct RM as(hq&old&fresh&warm&Hq&Al&Lim&_).
pose proof(Ydf z hp hq H Hq)as E;subst hq;clear Hq.
assert(Names:forall p s k,List.In k fixed_names ->reached Yb4 caller p s ->FLOOKUP(globals s)k=FLOOKUP(globals caller)k).
{ intros p s k I V;exact(YjDV Yb4 p caller s None k I(proj1 Mc)(or_introl eq_refl)(or_introl V)). }
  pose(P1:=loop_words hp);pose(P2:=push_words hp).
assert(Head:forall o,List.In o[0;8;16] ->w2n(stb+n2w o)%w=w2n stb+o).
{ intros o Io;destruct Stb as(_&_&_&_&_&Hd&_);rewrite Yo;[reflexivity|].
pose proof(w2n_lt sd);cbn in Io;intuition lia. }
assert(Below:forall b len,Yhz b len ->w2n b+len<=w2n hp).
{ intros b len I;destruct Pz as(_& (hq&_&_&_&Hq&_&_&_&_&_&_&_&_&_&_&_&_&_&_&Fit) &_).
pose proof(Ydf z hp hq H Hq)as E;subst hq.
destruct(Free b len I)as((B&L&Own&B1&B2) &_);destruct(Fit B L Own)as(_&_&End);lia. }
assert(Rraw:Yhz raw 24)by(right;left;left;split;reflexivity).
assert(Rrd:Yhz rd(8*rc))by(right;left;right;split;reflexivity).
assert(Rstb:Yhz stb 24)by(right;right;left;split;reflexivity).
assert(Rsd:Yhz sd(8*sc))by(right;right;right;split;reflexivity).
destruct(YZ0 O ws item bs pl rows n bo arr tx log buf msg fence first Early caller Mc rcs j raw rd stb sd rc sc Free z hp 40 raw rd rn rc P1 Inv H Mz Raw Rrd)as(Slot1&Live1).
{ intros a(Hi& [Free1|(o&Io& ->)]);(split;[exact Hi|]).
- pose proof(Free1 _ _ Rraw);pose proof(Free1 _ _ Rrd);lia.
- pose proof(Head o Io)as E;unfold YU in Hdr,Data;cbn in Io;intuition lia. }
pose proof(eq_trans(Names _ z(strlit "bo")ltac:(left;reflexivity)At)Bo)as Bz.
assert(Slot40:P1(bo+n2w 40)%w).
{ destruct Raw as(_&Sc&_);split;[|left;exact(proj2 Sc)].
exact(proj2(YjDL O ws item bs pl rows n bo arr tx log buf msg fence first Layout Early Writes0 caller z hp _(proj1 Inv)H(YO5 O bs bo log rcs j raw rd stb sd rc sc _ Sc))). }
split.
{ intros q u Vis Mark;exact(raw_push_vector z u q raw(loop_words hp)Mz Bz Slot40 Slot1 Live1 Vis Mark). }
intros u1 x Loop Path1.
pose proof(YI _ _ _ _ Loop Mz)as M1.
assert(Atx:reached Yb4 caller stable_push x).
{ refine(reached_trans _ _ _ _ _ _ At _);refine(reached_trans _ _ _ _ _ _(reached_child _ _ _ _ _ _(reached_root _ _)(seq_right_run _ _ _ _ Loop))_).
exact(cut_path_reaches _ _ _ _ _ Path1). }
pose proof(path_mapped _ _ _ _ Mc Atx)as Mx.
destruct(YfDP z u1 bo raw P1 Mz Bz Slot40 Slot1 Live1 Loop)as(_&Keep1).
pose proof rows_loop_marks as Safe;repeat rewrite andb_true_iff in Safe;destruct Safe as((A1&A2) &A3).
pose proof(YjDH YtC z u1(w2n hp)None(proj1 Mz)A1 A2 A3(ex_intro _ hp(conj H(conj(conj(N.le_refl _)Lim)Al)))Loop Logic.I)as Top1.
clear A1 A2 A3;pose proof rows_tail_marks as Safe;repeat rewrite andb_true_iff in Safe;destruct Safe as((A1&A2) &A3).
destruct stable_loop_routes as(_&_&_&Replace&_).
destruct Top1 as(hp1&H1& (Grow1&Lim1) &Al1).
pose proof(cut_path_reaches _ _ _ _ _ Path1)as At1.
destruct(YfDh u1 x stable_site hp1 M1 H1 Lim1(cut_path_reaches _ _ _ _ _(YhqB Yrs stable_site _ _ _ _ Path1 eq_refl _ Replace))eq_refl)as(_&Keep2).
assert(NoInit:forall p s args,reached YBu u1 p s ->YN p(strlit "mem_init")args ->False).
{ intros q y args Visit Here;destruct permanent_sponge_checks as(Closed&_).
pose proof(YaU _ _ Closed _ _ _ _(proj1 M1)A3 Visit)as Off.
destruct q;cbn[Qaq.YN]in Here;try contradiction;destruct Here as[->_];discriminate Off. }
pose proof(YjDF YBu u1(w2n hp)(proj1 M1)NoInit Yrs rows_observed A1 A2(ex_intro _ hp1(conj H1(conj(conj Grow1 Lim1)Al1)))stable_push x At1 rows_mark)as Top2.
  pose proof(eq_trans(Names _ x(strlit "bo")ltac:(left;reflexivity)Atx)Bo)as Bx.
assert(Kept:forall a,P1 a ->memory x a=memory z a).
{ intros a I;rewrite Keep2 by(destruct I as(Hi&_);lia);exact(Keep1 a I). }
pose proof Top2 as(hx&Hx& (Growx&Limx) &_).
destruct(YZ0 O ws item bs pl rows n bo arr tx log buf msg fence first Early caller Mc rcs j raw rd stb sd rc sc Free z hp 72 stb sd sn sc P2 Inv H Mz Stb Rsd)as((Dom72&Slot72) & (hz&dz&nz&cz&Hz&Vz&Pos&Size&Hd& (End&_) &Sep)).
{ intros a(Hi&Free1);split;[exact Hi|];pose proof(Free1 _ _ Rstb);pose proof(Free1 _ _ Rsd);lia. }
pose proof(Ydf z hp hz H Hz)as E;subst hz.
assert(Slot72x:Yao x bo 72 stb).
{ split;[rewrite(proj2 Mx);rewrite<-(proj2 Mz);exact Dom72|unfold Yl in*;rewrite Kept;[exact Slot72|]].
destruct Stb as(_&Sc&_);split;[|left;exact(proj2 Sc)].
exact(proj2(YjDL O ws item bs pl rows n bo arr tx log buf msg fence first Layout Early Writes0 caller z hp _(proj1 Inv)H(YO5 O bs bo log rcs j raw rd stb sd rc sc _ Sc))). }
assert(Live2:YDf x stb P2).
{ exists hx,dz,nz,cz;split;[exact Hx|split;[|split;[exact Pos|split;[exact Size|split;[exact Hd|split;[lia|]]]]]].
- assert(Hw:forall o,List.In o[0;8;16] ->memory x(stb+n2w o)%w=memory z(stb+n2w o)%w).
{ intros o Io;apply Kept;split;[rewrite(Head o Io);pose proof(Below _ _ Rstb);cbn in Io;intuition lia|right;exists o;auto]. }
unfold Yfa,Yl in*;rewrite !Hw by(cbn;auto);exact Vz.
- intros a I;destruct(Sep a I);split;[lia|assumption]. }
exact(conj Bx(conj Slot72x Live2)).
Qed.
End Vectors.
Definition YjHZ(p:prog 64):=match p with panLang.Store _ _=>true|_=>false end.
Definition YjHa p:=YtS p||before_leaf p.
Definition one_word s:=match s with One=>true|_=>false end.
Definition YjHb(p:prog 64):=match p with|Dec k One(panLang.Load One(Op asm.Add[Var Local l;panLang.Const w]))(Dec c One _ _)=>bool_decide(k=strlit "n") &&bool_decide(c=strlit "cap") &&bool_decide(l=strlit "l") &&bool_decide(w=n2w 8) |_=>false end.
Definition YjHc b:=if b:bool then Yrs else YR4.
Definition YjHd p:=YdTo p&&negb(YR4 p||Yrs p).
Definition YjHe f:=bool_decide(f=strlit "lst_push").
Example early_store_checks:forallb(YaF before_leaf late)(functions guestAst)=true/\ walk YWD before_leaf late before_leaf YjHa YZl(fun _ _=>false)Yb4=true/\ excludes_site before_leaf late receipt_rows=true/\ forallb(YaF YtS Qc7.writer_family)(functions guestAst)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
  Example direct_store_sites:filter(fun p=>YjHZ p&&negb(before_leaf p))(invariant_sites YL5 Yb4)= [YdTi false;YdJb;YdJp;YdTi true].
Proof. vm_compute;reflexivity. Qed.
Example copied_length_checks:forallb(YaF YdJd YyP)(functions guestAst)=true/\ checked_spine YdJd YyP Yb4=true/\ shape_spine YdJd(strlit "nl")one_word false Yb4=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
  Example push_entry_checks: (forallb(Yrn YjHb YjHe)(functions guestAst)=true/\ forallb(YaF(Yip YjHb Ymt)(fun _=>true))(functions guestAst)=true) /\ excludes_site(Yip YjHb Ymt)(fun _=>true)Yb4=true/\ YjHb Yb4=false/\YjHb(Yh guestFn_lst_push)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
  Definition YjHf:=Eval vm_compute in Qd2.call_closure 5000[](Qd2.callees Yb4).
Definition YjHg f:=existsb(fun g=>bool_decide(g=f))YjHf.
Example push_call_checks:forallb(YaF YjHd YjHg)(functions guestAst)=true/\excludes_site YjHd YjHg Yb4=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Example push_call_sites:forall b,forallb(fun p=>match YdTm p with Some _=>true|_=>false end)(YeM(YjHc b)Yb4)=true/\ List.Forall(fun p=>YdTm p=YdTn b)(YeM(YjHc b)Yb4).
Proof. destruct b;vm_compute;repeat constructor. Qed.
Lemma YjHh sh:one_word sh=true ->sh=One.
Proof. destruct sh;try discriminate;reflexivity. Qed.
Lemma YjHi(s:S)l(P Q:footprint):(forall a,Q a ->P a) ->YDf s l P ->YDf s l Q.
Proof. intros Sub(hp&d&c&k&H&V&A&B&C&E&Sep);exists hp,d,c,k;repeat(split;[assumption|]);intros a I;exact(Sep a(Sub a I)). Qed.
Lemma YjHj c dst w:c<>dst ->misses_words c dst(flatten(ValWord w:panSem.v 64)).
Proof. intro N;split;[exact N|exact I]. Qed.
Section Directory.
Variables(O:word 64->N->Prop)(ws:word 64)(item:table_instance).
Variables bs pl rows n bo arr tx log buf msg fence first:word 64.
Local Abbreviation Pk:=(Yoj O ws item bs pl rows n bo arr tx log buf msg fence first).
Local Abbreviation Key:=(Yuz bs tx msg fence first).
Variables(be0 rcs skey fee:word 64)(j:N)(raw rd stb sd:word 64)(rn rc sn sc:N)(out del:word 64).
Hypothesis Layout:YqI O ws item bs pl rows n bo arr tx log buf fence first.
Hypothesis Early:w2n YG<=w2n ws.
Variables start caller cut:S.
Hypothesis M0:mapped start.
Hypothesis Base:base_addr start=n2w sourceBase.
Hypothesis Root:reached QG.entry_call start Yd4 caller.
Hypothesis Query:forall s key ret t,reached Yb4 caller query s ->Pk s ->Ya s(strlit "addr")key ->Key s key ->evaluate(query,s)=(Some(panSem.Return ret),t) ->Pk t/\history_relocation_step log s t bs tx msg fence first.
Hypothesis Storage:YPW O item bs bo arr tx log msg fence first be0 rcs skey fee j raw rd stb sd rn rc sn sc out del caller.
Hypothesis P:Pk caller.
Hypothesis Run:evaluate(Yb4,caller)=(None,cut).
Local Abbreviation W:=(Yhz bo rcs j raw rd stb sd rc sc).
Local Abbreviation Inv0:=(YGz O ws item bs pl rows n bo arr tx log buf msg fence first caller rcs j).
Local Abbreviation Words:=(push_words bo rcs j raw rd stb sd rc sc).
Lemma YjHk:mapped caller.
Proof. exact(path_mapped _ _ _ _ M0 Root). Qed.
Lemma YjHl:YKT O item bs arr tx msg(Yy0 bo rcs j).
Proof. intros b len I;exact(proj1(proj2 Storage)b len(or_introl I)). Qed.
Lemma YjHm:exists z,caller_path YtS receipt_rows z Yb4 caller/\Inv0 z.
Proof.
destruct(YjDg O ws item bs pl rows n bo arr tx log buf msg fence first Layout Early start caller M0 Base Root(proj1 Storage)Query be0 rcs skey fee j YjHl(proj1(proj2(proj2 Storage)))cut P Run)as(z&t&Path&Inv&_);exists z;exact(conj Path Inv).
Qed.
Lemma dir_heap hp:Yn caller hp ->w2n hp<=w2n Yy/\w2n first+88<=w2n hp/\w2n tx+72<=w2n fence/\w2n fence<=w2n msg/\w2n msg+176<=w2n first.
Proof.
intro H;destruct P as(_& (hq&old&fresh&warm&Hq&_&Lim&_&A&B&C&D&_) &_).
pose proof(Ydf caller hp hq H Hq)as E;subst hq;auto.
Qed.
  Lemma YjHn hp outer src:Yn caller hp ->Yh5 caller tx hp outer src ->forall c,directory_word tx outer c ->Words hp c.
Proof.
intros H(_& (_&Slot) &Row&_)c I;destruct(dir_heap hp H)as(Lim&Hi&A&B&C).
destruct Storage as(_&Free&_).
destruct I as[->|(b&len&Seg&Con)].
- assert(E:w2n(tx+n2w 32)%w=w2n tx+32)by(apply Yo;pose proof(w2n_lt fence);lia).
split;[lia|intros b len I;destruct(Free b len I)as(_&_&Off&_);lia].
- pose proof(Yjm caller hp outer b len Row Seg)as Below;destruct Con as(C1&C2);split;[lia|].
intros b0 len0 I;destruct(Free b0 len0 I)as((B0&L0&Own&D1&D2) &_).
destruct P as(_& (hq&old&fresh&warm&Hq&_&_&_&_&_&_&_&_&_&_&Fresh&_& (Group&_) &_) &_).
pose proof(Ydf caller hp hq H Hq)as E;subst hq.
assert(Fourth:exists f,List.In f fresh/\YaV caller tx(Build_record_table 32 20 24 8)f).
{ unfold tx_rows in Fresh;inversion Fresh as[|? f1 ? r1 _ T1];subst;inversion T1 as[|? f2 ? r2 _ T2];subst;inversion T2 as[|? f3 ? r3 _ T3];subst;inversion T3 as[|? f4 ? r4 E4 _];subst;exists f4;split;[cbn;tauto|exact E4]. }
destruct Fourth as(f&Nf& (_&Cell) &_&_).
change(Yl caller tx 32=panSem.Word(Yq f))in Cell.
rewrite Slot in Cell;injection Cell as Same.
destruct(Group f)as(Ready&Apart);[apply List.in_or_app;left;apply List.in_or_app;right;exact Nf|].
pose proof(Ya9 caller hp hp outer f(proj1 Row)Ready Same)as Eq;subst f.
pose proof(Apart B0 L0 b len Own Seg)as Gap;unfold YU in Gap;lia.
Qed.
  Theorem YjHo hp:Yn caller hp ->forall flag tail u l,reached Yb4 caller(DecCall(YJl flag)One(strlit "lst_push")(Y2r flag)tail)u ->eval u(Ybb(strlit "bo")(YS3 flag))=Some(ValWord l) ->l=(if flag then stb else raw) /\YDf u l(Words hp).
Proof.
intros H flag tail u l At Operand;pose proof YjHk as Mc;destruct YjHm as(z&Path&Inv).
pose proof(cut_path_reaches _ _ _ _ _ Path)as Atz;pose proof(path_mapped _ _ _ _ Mc Atz)as Mz.
destruct(dir_heap hp H)as(Lim&_).
destruct(YpQ YtS Yb4 caller z receipt_rows(w2n hp)(proj2(proj2(proj2 early_store_checks)))(proj1 Mc)receipt_heap_track(ex_intro _ hp(conj H(conj(N.le_refl _)Lim)))Atz eq_refl)as(hz&Hz&Grow&_).
destruct Storage as(_&Free&Facts&Rows&_).
destruct(YjHY O ws item bs pl rows n bo arr tx log buf msg fence first Layout Early caller Mc(proj1 Facts)rcs j raw rd stb sd rn rc sn sc Free Rows z hz Inv Atz Hz)as(Vraw&Vstb).
set(q:=DecCall(YJl flag)One(strlit "lst_push")(Y2r flag)tail)in*.
destruct stable_loop_routes as(Owner&_&Marked&_&Safe&_).
assert(Origin:forall mark,forallb(YaF mark outside_transaction)(functions guestAst)=true ->enclosing_on_spine YtS mark outside_transaction Yb4=Some(Seq YtC YBu) ->mark q=true ->reached(Seq YtC YBu)z q u).
{ intros mark Closed Which Hit;destruct(Y5z YtS mark outside_transaction Closed _ _ Which caller u _(proj1 Mc)At Hit)as(s&Prefix&Within).
destruct(YjEH _ _ _ _ _ _ _ Path Prefix)as(_& <-);exact Within. }
assert(Got:forall x,FLOOKUP(globals u)(strlit "bo")=Some(ValWord bo) ->Yao u bo(YS3 flag)x ->l=x).
{ intros x Bu(Dom&Cell).
pose proof(YMY u _ _ _(YdJ u _ _ _ Bu)Dom Cell)as E.
change(eval u(Ybb(strlit "bo")(YS3 flag))=Some(ValWord x))in E;rewrite E in Operand;injection Operand as<-;reflexivity. }
destruct flag.
- pose proof(proj1 ProofBatch0082.QY1.exclude_stable_push)as Closed.
pose proof(Origin Yrs Closed Owner eq_refl)as Within.
destruct(Ya5 _ _ _ _ Within)as[(E&_)|(p&v&Edge&Next)];[discriminate E|].
inversion Edge;subst.
+exfalso;pose proof(YaU _ _ Closed _ _ _ _(YfB _ _ _ _(proj1 Mz)Edge)Safe Next)as Off;discriminate Off.
+match goal with X:evaluate(YtC,_)=(None,_)|-_=>rename X into Loop end.
pose proof(YI _ _ _ _ Loop Mz)as Mv.
destruct(Y5z Yrs Yrs outside_transaction Closed _ _ Marked _ _ _(proj1 Mv)Next eq_refl)as(entry&Keep&Nested).
pose proof(path_mapped _ _ _ _ Mv(cut_path_reaches _ _ _ _ _ Keep))as Ment.
pose proof(YhqD _ _ _(proj1 Ment)Nested eq_refl)as Eq;subst u.
destruct(Vstb _ _ Loop Keep)as(Bu&Slot&Vec);pose proof(Got stb Bu Slot);subst l.
split;[reflexivity|refine(YjHi _ _ _ _ _ Vec)];intros a(Hi&Off);split;[lia|exact Off].
- destruct raw_loop_receipt_path as(RawOwner&No);pose proof(proj1 raw_push_closed)as Closed.
pose proof(Origin YR4 Closed RawOwner eq_refl)as Within.
destruct(Ya5 _ _ _ _ Within)as[(E&_)|(p&v&Edge&Next)];[discriminate E|].
inversion Edge;subst.
+destruct(Vraw _ _ Next eq_refl)as(Bu&Slot&Vec);pose proof(Got raw Bu Slot);subst l.
split;[reflexivity|refine(YjHi _ _ _ _ _ Vec)];intros a(Hi&Off);split;[lia|left;exact Off].
+exfalso;pose proof(YaU _ _ Closed _ _ _ _(YfB _ _ _ _(proj1 Mz)Edge)No Next)as Off;discriminate Off.
Qed.
Definition YjHp(Q:footprint):heap_assertion:=Build_heap_assertion Q(fun _=>True)(fun _ _ _ _=>I).
Lemma push_slots hp:Yn caller hp ->YdTp caller(YjHp(Words hp)).
Proof.
intros H flag tail u l At Operand;destruct(YjHo hp H flag tail u l At Operand)as(_&Vec).
exact(YhqI u l _(path_mapped _ _ _ _ YjHk At)Vec).
Qed.
  Lemma YjHq a e s dst v:reached Yb4 caller(panLang.Store a e)s ->before_leaf(panLang.Store a e)=true ->eval s a=Some(ValWord dst) ->eval s e=Some v ->(exists w,v=ValWord w) /\Yy0 bo rcs j dst 8.
Proof.
intros At Leaf Ea Ev;pose proof YjHk as Mc.
pose proof(proj1(proj2(proj2 Storage)))as Facts;pose proof Facts as(Bo&_&_&Ix& (Rc&Rs) &_).
set(Site:=fun(q:prog 64)(u:S)=>forall a e dst v,q=panLang.Store a e ->eval u a=Some(ValWord dst) ->eval u e=Some v -> (exists w,v=ValWord w) /\Yy0 bo rcs j dst 8).
enough(Good:Site(panLang.Store a e)s)by exact(Good a e dst v eq_refl Ea Ev).
destruct early_store_checks as(Closed&Walk&Rows&_).
refine(YjBv YWD before_leaf late before_leaf YjHa YZl(fun _ _=>false)Yb4 caller Inv0 Site(proj1 Mc)Closed(YjDZ O ws item bs pl rows n bo arr tx log buf msg fence first caller rcs j) (YjDb O ws item bs pl rows n bo arr tx log buf msg fence first Layout Early start caller M0 Root be0 rcs skey fee j YjHl Facts) (YjDd O ws item bs pl rows n bo arr tx log buf msg fence first Layout Early start caller M0 Base Root(proj1 Storage)Query be0 rcs skey fee j YjHl Facts)_ _ Yb4 Walk caller(panLang.Store a e)s(reached_root _ _)(YjBn _ _ _ Run) (YjDf O ws item bs pl rows n bo arr tx log buf msg fence first caller rcs j P)At Leaf).
{ intros p u0 f args b ls rt v0 z Bad;discriminate Bad. }
clear a e s dst v At Leaf Ea Ev;intros p s Cut At _ Inv q u In0 Mark;unfold YjHa in Cut;apply orb_true_iff in Cut as[Cut|Leaf].
{ pose proof(YjDT caller s p(proj1 Mc)At Cut)as ->;exfalso.
pose proof(YaU _ _ Closed _ _ _ _(YJ _ _(proj1 Mc)_ _ At)Rows In0);congruence. }
assert(Shape:exists a e,p=panLang.Store a e)by(destruct p;try discriminate Leaf;do 2 eexists;reflexivity);destruct Shape as(a&e& ->).
assert(Here:q=panLang.Store a e/\u=s).
{ destruct(Ya5 _ _ _ _ In0)as[(E&F)|(x&w&Edge&_)];[auto|inversion Edge]. }
destruct Here as(-> & ->);intros a0 e0 dst v[= <- <-]Ea Ev;clear Mark In0.
destruct Inv as(C&L).
pose proof(eq_trans(proj2(YjDY start caller M0 Root _ s At)_ ltac:(left;reflexivity))Bo)as Bu.
apply orb_true_iff in Leaf as[Leaf|Leaf].
- unfold YjDR in Leaf;repeat match type of Leaf with context[match ?x with _=>_ end]=>destruct x;try discriminate Leaf end.
apply andb_true_iff in Leaf as(G1&G2);apply bool_decide_spec in G1;subst.
unfold YjDQ in G2;apply existsb_exists in G2 as(c&Ic&G2);apply bool_decide_spec in G2;subst.
split;[exact(op_word s _ _ v Ev)|split;[reflexivity|left;exists c;split;[exact Ic|]]].
pose proof(eq_trans(eq_sym Ea)(YdJ s(strlit "bo")bo c Bu))as X;injection X as X;exact X.
- destruct(Yhpo caller s a e(proj1 Mc)At Leaf)as(h& -> & ->).
assert(Member:List.In(YR6 h,YXi h)YdTc)by(destruct h;unfold YXi;cbn[YdTc List.In];auto).
split;[exact(YdTe caller s _ _ v(proj1 Mc)At Member Ev)|split;[reflexivity|right;exists h]].
assert(Is:Ya s(strlit "index")(n2w j))by(unfold Ya;rewrite L by(cbn;tauto);exact Ix).
destruct(Yhpn h s j dst Is Ea)as(bo' &rcs' &Bo' &Cell& ->).
rewrite Bu in Bo';injection Bo' as<-.
unfold Yl in Cell,Rc;rewrite(proj2(proj2 C)_ Rs),Rc in Cell;injection Cell as<-;reflexivity.
Qed.
  Lemma YjHr s v:reached Yb4 caller YdJb s ->eval s(Var Local(strlit "nl"))=Some v ->exists w,v=ValWord w.
Proof.
intros At Ev;pose proof(proj1 YjHk)as C.
destruct(YdJg _ _ _ _ _(proj1 stable_store_origins)C At eq_refl)as(p&x&Parent&Edge&Seen).
destruct copied_length_checks as(Closed&Check&Shape).
pose proof(YWj _ _ Closed _ Check _ _ _ C Parent Seen)as Way.
destruct(YdTP _ _ _ _ _ _ _ _ YjHh Way false Shape ltac:(discriminate))as(r&Var&Sh).
destruct p;try discriminate Seen;cbn[YdJd]in Seen;apply andb_true_iff in Seen as(L&R).
apply negb_true_iff in R;destruct(seq_child_cases _ _ _ _ _ Edge)as[[E ->]|[E _]];subst;[|discriminate R].
destruct(YfD r Sh)as(w& ->);cbn[eval]in Ev;rewrite Var in Ev;injection Ev as<-;eauto.
Qed.
  Lemma YjHs hp s dst:Yn caller hp ->reached Yb4 caller YdJb s ->eval s(increment(strlit "stable_logs")(n2w 8))=Some(ValWord dst) ->w2n hp<=w2n dst.
Proof.
intros H At Ea;destruct(dir_heap hp H)as(Lim&Hi&A&B&C).
assert(E:w2n(n2w(w2n hp-96):word 64)=w2n hp-96)by(rewrite w2n_n2w;apply N.mod_small;pose proof(w2n_lt hp);lia).
assert(Room:w2n(n2w(w2n hp-96):word 64)+96<=w2n hp)by(rewrite E;lia).
destruct(YdJi caller s(n2w(w2n hp-96))YjHk(ex_intro _ hp(conj H(conj Room Lim)))At)as(top&Top&Lo&Cap).
rewrite(Ybg _ _ _(n2w 8)Top)in Ea;injection Ea as<-.
rewrite Yo;[lia|change(w2n Yy)with 2952790016 in Cap;change(dimword 64)with 18446744073709551616;lia].
Qed.
Lemma YjHt hp s dst:Yn caller hp ->reached Yb4 caller YdJp s ->eval s(YdJo(strlit "stable_lp"))=Some(ValWord dst) ->w2n hp<=w2n dst.
Proof.
intros H At Ea;destruct(dir_heap hp H)as(Lim&Hi&A&B&C);pose proof YjHk as M.
assert(E:w2n(n2w(w2n hp-96):word 64)=w2n hp-96)by(rewrite w2n_n2w;apply N.mod_small;pose proof(w2n_lt hp);lia).
assert(Room:w2n(n2w(w2n hp-96):word 64)+96<=w2n hp)by(rewrite E;lia).
pose proof(ex_intro _ hp(conj H(conj Room Lim)):Ykg(Ylf(w2n(n2w(w2n hp-96):word 64)+96))caller)as Floor.
enough(Cur:exists data,YdJt s data/\w2n hp<=w2n data).
{ destruct Cur as(data& (i&Ptr&Ix&Bound) &Le);rewrite(YdJu s _ data i Ptr Ix)in Ea;injection Ea as<-.
rewrite Yo by exact Bound;lia. }
destruct stable_element_paths as(Closed&Rt&Bad&Shapes&Ex).
destruct(Yfz _ _ _ Closed _ _ _ _(proj1 M)Rt Bad At)as(p&x&Read&Seen&Path).
pose proof(Yc3 _ _ _ _ _(proj1 M)Seen Read)as Member.
pose proof(in_map YdTS _ _ Member)as Shape;rewrite Shapes in Shape.
assert(Eq:YdTS p=YdTT)by(destruct Shape as[<-|[<-|[]]];reflexivity).
destruct(YdTU _ Eq)as(rest& -> &Off).
destruct(Ya5 _ _ _ _ Path)as[(E0&_)|(q&y&E0&Next)];[discriminate E0|];inversion E0;subst.
match goal with V:eval x YdJm=Some ?val|- _=>destruct(YdJn caller x _ _ val M Floor Seen V)as(data& -> &Older&Top)end.
destruct(Ya5 _ _ _ _ Next)as[(E1&_)|(q&z&E1&R0)];[discriminate E1|];inversion E1;subst.
{ pose proof(YaU _ _ Ex YdTR(set_var(strlit "stable_lp")(ValWord data)x)_ _ ltac:(exact(YJ _ _(proj1 M)_ _ Seen))eq_refl R0)as X;discriminate X. }
lazymatch goal with Zero:evaluate(YdTR,_)=(None,?z) |- _=>destruct(YcZ _ _ _ _ Zero)as(v& [= <-] & ->)end.
destruct(Ya5 _ _ _ _ R0)as[(E2&_)|(q&w&E2&R1)];[discriminate E2|];inversion E2;subst.
- exists data;split;[|lia].
lazymatch type of R1 with reached YdJs ?st _ _=>apply(YdJy st s data YdJp)end;[exact(path_mapped _ _ _ _ M Seen)| |exact R1].
exists 0;split;[apply Yat;[discriminate|apply YaT]|split;[apply YaT|pose proof(w2n_lt data);lia]].
- exfalso;lazymatch type of R1 with reached ?tail ?st _ _=>pose proof(YaU _ _ Ex tail st YdJp s ltac:(eapply YfB;[|exact E2];exact(YJ _ _(proj1 M)_ _ Seen))Off R1)as X;discriminate X end.
Qed.
  Theorem YjHu hp outer src:Yn caller hp ->Yh5 caller tx hp outer src ->directory_store_clear caller tx outer.
Proof.
intros H Dir a e s Site At dst v Ea Ev c Word;pose proof YjHk as Mc.
destruct(YjHn hp outer src H Dir c Word)as(Hi&Off).
enough(Good:(exists w,v=ValWord w) /\c<>dst)by(destruct Good as((w& ->) &Ne);exact(YjHj c dst w Ne)).
assert(Above:w2n hp<=w2n dst ->c<>dst)by(intros Le ->;lia).
destruct(before_leaf(panLang.Store a e))eqn:Leaf.
{ destruct(YjHq a e s dst v At Leaf Ea Ev)as(Val&Reg);split;[exact Val|intros ->].
pose proof(Off dst 8(or_introl Reg));lia. }
assert(In0:List.In(panLang.Store a e)(filter(fun p=>YjHZ p&&negb(before_leaf p))(invariant_sites YL5 Yb4)))by(apply filter_In;split;[exact Site|rewrite Leaf;reflexivity]).
rewrite direct_store_sites in In0.
assert(Push:forall b,YdTi b=panLang.Store a e ->(exists w,v=ValWord w) /\c<>dst).
{ intros b Eq;pose proof At as At0;rewrite<-Eq in At0;unfold YdTi in Eq;injection Eq as<- <-;split.
- refine(YdTe caller s _ _ v(proj1 Mc)At _ Ev);destruct b;cbn;tauto.
- exact(YdTt b caller s _ dst(proj1 Mc)(push_slots hp H)At0 Ea c(conj Hi Off)). }
destruct In0 as[E|[E|[E|[E|[]]]]];[exact(Push false E)| | |exact(Push true E)].
- unfold YdJb in E;injection E as<- <-;split;[exact(YjHr s v At Ev)|apply Above;exact(YjHs hp s dst H At Ea)].
- unfold YdJp in E;injection E as<- <-;split;[exact(Yg4 _ _ _ Ev)|apply Above;exact(YjHt hp s dst H At Ea)].
Qed.
  Hypothesis RawLow:w2n raw+24<=w2n tx.
Hypothesis StableLow:w2n stb+24<=w2n tx.
Theorem YjHv hp:Yn caller hp ->directory_push_header caller tx.
Proof.
intros H s At;pose proof(proj1 YjHk)as C.
destruct push_entry_checks as((Dc&Oc) &Rt&Rm&Bm).
destruct(Ygi YjHb Ymt YjHe Dc Oc Yb4 caller s _ C Rt Rm At Bm)as(p&u&Seen&Edge& [Bad|(f&args&ls&rt&Name&Here&Enter& ->)]);[discriminate Bad|].
unfold YjHe in Name;apply bool_decide_spec in Name;subst f.
pose proof(YJ _ _ C _ _ Seen)as Cu.
assert(Push:YdTo p=true)by(destruct p;cbn[Qaq.YN]in Here;try contradiction;destruct Here as[->_];reflexivity).
destruct push_call_checks as(Closed&Safe).
pose proof(YaU _ _ Closed _ _ _ _ C Safe Seen)as Only;unfold YjHd in Only;rewrite Push in Only.
assert(Which:exists b,YjHc b p=true).
{ destruct(YR4 p)eqn:R;[exists false;exact R|destruct(Yrs p)eqn:T;[exists true;exact T|discriminate Only]]. }
destruct Which as(b&Mark);destruct(push_call_sites b)as(_&Sites);rewrite List.Forall_forall in Sites.
destruct(YdTr b p(Sites p(Yc3 _ _ _ _ _ C Seen Mark)))as(tail& ->).
cbn[Qaq.YN]in Here;destruct Here as(_& <-).
destruct(YdTq b u _ _ _ Cu Enter)as(l&Operand&_& ->).
destruct(YjHo hp H b tail u l Seen Operand)as(Which& (top&data&cnt&cap&Top& (V1&V2&V3) &Pos&Size&Hd& (End&Lim) &_)).
assert(Small:cap<dimword 64)by(pose proof(w2n_lt top);lia).
exists l,data,(n2w cnt),(n2w cap);split;[reflexivity|split;[reflexivity|]].
split;[exact V1|split;[exact V2|split;[exact V3|split;[destruct b;subst l;assumption|]]]].
rewrite !w2n_n2w,!N.mod_small by lia;lia.
Qed.
End Directory.
  Import Qcrq.
Section Caller.
Variables bs pl rows n bo arr:word 64.
Variables(input:Basic.InputBlob)(ctxt:list(mlstring*struct_info))(s0:S)(k lower:N)(en caller cut b:S)(cells:word 64).
Let start:=set_clock k s0.
Hypothesis D:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0.
Hypothesis M0:mapped start.
Hypothesis Base:base_addr start=n2w sourceBase.
Hypothesis U:YB QG.entry_call start lower.
Hypothesis Pairs:YA QG.entry_call start lower.
Hypothesis Front:w2n YG<=w2n bs.
Hypothesis En:reached QG.entry_call start Yaf en.
Hypothesis Guard:Ygx b bo arr pl rows n bs cells en.
Hypothesis Path:reached Yaf en Yd4 caller.
Hypothesis Cache:YdS start caller bs arr.
Hypothesis Return:forall ws item,Ya6 start ws -> (exists hp,Yn caller hp/\Yb0 caller hp ws item) ->Ych caller ws bs ->YjHX bs pl rows n bo arr ws item caller.
Hypothesis Run:evaluate(Yb4,caller)=(None,cut).
Hypothesis Time:lower<=clock cut.
End Caller.
End Qcrr.
Module Q6D.
Import Qcrr Qau.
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
Import QcD QT QQ QbM Qai QJ QbX QnN QN QG Qae.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import Q5D Qa5 QkD QaM QcmF QcmD Qdf QaT Qas Qau QdJ Qg7 QnN Qkf QccK Qab Q0s.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Q8t QcqU QM8 Q9r QMK Qbs ReceiptHistoryRelocationStep ReceiptHistoryCoveredTransfer ReceiptHistoryCoveredDestroy Q1B QbnF QcqZ.
Local Abbreviation commit:=(Yh guestFn_modify_state_commit).
Local Abbreviation clear_storage:=(Yh guestFn_destroy_storage).
Local Abbreviation query:=(Yh guestFn_get_account_optional).
Import Qcqa Qcqb Qcqc Qcqd Qcqe Qcqg Qcqh Qcqi Qcqj Qcqk Qcql Qcqm Qcqn Qcqo Qcqp Qcqq Qcqr Qcqs Qcqt Qcqu Qcqy Q7h QcmL QaM.
Import QcrX Qkf QYu QvH.
Import QcrY Qer Qdf QdJ.
Definition payment_packet(start caller:S)bs pl rows n bo arr tx log buf msg fence first:=exists O ws item be0 rcs skey fee j raw rd stb sd rn rc sn sc out del,Ya6 start ws/\ YqI O ws item bs pl rows n bo arr tx log buf fence first/\ YPW O item bs bo arr tx log msg fence first be0 rcs skey fee j raw rd stb sd rn rc sn sc out del caller/\ Yoj O ws item bs pl rows n bo arr tx log buf msg fence first caller/\ Yud bs tx msg item/\ forall b len,Yhz bo rcs j raw rd stb sd rc sc b len ->w2n b+len<=w2n tx.
Section Receipt.
Variables(input:Basic.InputBlob)(ctxt:list(stcname*struct_info))(s0:S)(k lower:N)(caller cut:S).
Let start:=set_clock k s0.
Hypothesis D:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0.
Hypothesis M0:mapped start.
Hypothesis Base:base_addr start=n2w sourceBase.
Hypothesis Root:reached QG.entry_call start Yd4 caller.
Hypothesis U:YB QG.entry_call start lower.
Hypothesis Pairs:YA QG.entry_call start lower.
Hypothesis Run:evaluate(Yb4,caller)=(None,cut).
Hypothesis Time:lower<=clock cut.
Variable u:S.
Hypothesis Frame:Yj cut=Yj u.
Theorem YjHw bs pl rows n bo arr tx log buf msg fence first(packet:word 64):payment_packet start caller bs pl rows n bo arr tx log buf msg fence first ->w2n msg+176<=w2n packet ->Qcrr.directory_push_header caller tx/\ (forall hp outer src,Yn caller hp ->Yh5 caller tx hp outer src ->Qcrr.directory_store_clear caller tx outer) /\ Yb8 caller tx/\ Yko u bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first/\ Ybu u bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first/\ (forall w q,Yaz u w q ->Yaz caller w q) /\ YjGW(w2n packet+96)caller u bs pl rows n bo arr tx log buf msg fence first.
Proof.
intros(O&ws&item&be0&rcs&skey&fee&j&raw&rd&stb&sd&rn&rc&sn&sc&out&del&World&Layout&Storage&P&Gaps&Older)Fit.
destruct(count_extra O ws item bs pl rows n bo arr tx log buf msg fence first be0 rcs skey fee j raw rd stb sd rn rc sn sc out del input ctxt s0 k lower caller cut D M0 Base Root U Pairs World Layout Storage P Run Time u Frame O(proj1(proj2 P)))as((Ix&Ry&_&Live&Placed) &_).
pose proof(prefix_query O ws item bs pl rows n bo arr tx log buf msg fence first input ctxt s0 k lower caller cut D Root U Pairs World Layout Run Time)as Query.
pose proof P as(_& (hp&_&_&_&H&_) &_).
split.
{ exact(YjHv O ws item bs pl rows n bo arr tx log buf msg fence first be0 rcs skey fee j raw rd stb sd rn rc sn sc out del Layout(proj1 World)start caller cut M0 Base Root Query Storage P Run(Older raw 24 ltac:(right;left;left;split;reflexivity)) (Older stb 24 ltac:(right;right;left;split;reflexivity))hp H). }
split.
{ exact(YjHu O ws item bs pl rows n bo arr tx log buf msg fence first be0 rcs skey fee j raw rd stb sd rn rc sn sc out del Layout(proj1 World)start caller cut M0 Base Root Query Storage P Run). }
split;[exact(proj1(proj2(proj2(proj1 P))))|split].
- exists ws,item;split;[exact Gaps|split;[exact Placed|split;[exact Live|]]].
destruct Layout as(_&_&_&_&_&_&_&Incl).
exact(Yd3 u bs tx msg fence first O _ Incl Ry).
- split;[exact Ix|split].
+exact(YjGe O ws item bs pl rows n bo arr tx log buf msg fence first be0 rcs skey fee j raw rd stb sd rn rc sn sc out del input ctxt s0 k lower caller cut D M0 Base Root U Pairs World Layout Storage P Run Time u Frame).
+exact(YjGg O ws item bs pl rows n bo arr tx log buf msg fence first be0 rcs skey fee j raw rd stb sd rn rc sn sc out del input ctxt s0 k lower caller cut D M0 Base Root U Pairs World Layout Storage P Run Time u Frame Older packet Fit).
Qed.
End Receipt.
End Q6D.
Module Qcrs.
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
Import QjI QbYM QT QU Qan Qah Qgo QQ QbM Qac Qai QJ QnN QY Qbi QN QG.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import QjI QbZD QT QU Qav Qan Qch QbI Qgo Qfe Qai Qfj Qaf QJ Qeh Qcy Qcv QaK QN Qau QG QaT Qae QbZE QcOZ QYu QbVr QbNM QbcN.
Local Abbreviation account:=(Yh guestFn_get_account).
Local Example account_heap_checked:check_marks[]account=true/\Yg5 account=true/\ excludes_site YmI YmR account=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem YjHx input ctxt initial k s t ret lower bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let start:=set_clock k initial in reached QG.entry_call start(Yh guestFn_get_account)s ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->evaluate(Yh guestFn_get_account,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->w2n YG<=w2n bs ->forall key,YiE5 s bs tx key ->Ya s(strlit "addr")key -> (Yam s bs pl rows n bo arr tx log builder msg fence first/\ Yb2 s bs tx) ->Yfvq bs pl rows n bo arr tx log builder msg fence first s t.
Proof.
intros D start Visit U P Run Time Sponge key Query Ka Ix.
destruct Query as[Separated|(TxKey&BlockKey)].
{ assert(L:Yem s bs tx key).
{ destruct Separated as[Lo|Hi];[exact(QbZE.transfer_low_key s bs pl rows n bo arr tx log builder msg fence first key(proj1 Ix) (proj2 Ix)Lo)|now left]. }
destruct(Ygr s bs tx key(proj2 Ix)L)as(Tx&Bl).
exact(YgKA input ctxt initial k s t ret lower bs pl rows n bo arr tx log builder msg fence first D Visit U P Run Time Sponge key Tx Bl Ka(proj1 Ix)). }
pose proof(proj1 Ix)as RM.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst initial D)|exact(YQ guestAst _ initial D)]).
pose proof(path_mapped _ _ _ _ M Visit)as Ms.
refine(YNY input ctxt initial k(Yh guestFn_get_account)s s t ret(Yfvq bs pl rows n bo arr tx log builder msg fence first s)D Visit(reached_root _ _)(Yfvs bs pl rows n bo arr tx log builder msg fence first s s RM eq_refl)_ _ _ _ Run).
- intros u v E A;exact(Yfvr bs pl rows n bo arr tx log builder msg fence first s u v A(Yfvs bs pl rows n bo arr tx log builder msg fence first u v(proj1 A)E)).
- intros u((hp&_&_&_&H&Al&Hi&B&T&Fm&Mf&End&_) &_).
exists hp;split;[exact H|split;[exact Al|lia]].
- intros u v hp next A Fr.
pose proof(YJu u v bs pl rows n bo arr tx log builder msg fence first hp next(proj1 A)Fr)as Rv.
destruct Fr as[H _ _ _ _ _ Dom Byte Keep].
refine(Yfvr bs pl rows n bo arr tx log builder msg fence first s u v A(Yfvu bs pl rows n bo arr tx log builder msg fence first u v hp(proj1 A)Rv H Dom Byte _)).
intros addr _;exact(Keep addr).
- intros en last v At Fr Ad A Opt.
pose proof(Ya8 _ _ _ _ _ _ _ _ At Run Opt)as Ck.
exact(Yfvr bs pl rows n bo arr tx log builder msg fence first s en last A(YgYr input ctxt initial k en last v lower bs pl rows n bo arr tx log builder msg fence first D(reached_trans _ _ _ _ _ _ Visit At)U P Opt ltac:(lia)Sponge key(YoN s en tx 8 20 key Fr TxKey) (YoN s en bs 72 20 key Fr BlockKey) (Ad key Ka) (proj1 A))).
Qed.
Theorem YjHy input ctxt initial k s t ret lower bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let start:=set_clock k initial in reached QG.entry_call start(Yh guestFn_get_account)s ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->evaluate(Yh guestFn_get_account,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->w2n YG<=w2n bs ->forall key,YiE5 s bs tx key ->Ya s(strlit "addr")key -> (Yam s bs pl rows n bo arr tx log builder msg fence first/\ Yb2 s bs tx) ->YVE s t tx.
Proof.
intros D start Visit U P Run Time Sponge key Query Ka Ix.
destruct(YjHx input ctxt initial k s t ret lower bs pl rows n bo arr tx log builder msg fence first D Visit U P Run Time Sponge key Query Ka Ix)as(Rt&Dom&Byte&Fields&Keep).
destruct Rt as(_&_&_&_&_&_&_&_&_&_&_&_&_&Ts&_).
destruct account_heap_checked as(Marks&Pure&No).
pose proof(YJ _ start(evaluate_decls_functions _ guestAst initial D)_ _ Visit)as C.
intros hp top outer src H T Dir.
pose proof Dir as(_& (_&Field) &Row&_).
destruct(proj1 Ix)as(h&_&_&_&P0&_&Hi&_).
unfold Yn in H,P0;rewrite H in P0;injection P0 as<-.
destruct(Yh2 account s t(w2n hp)ret C Marks Pure No(ex_intro _ hp(conj H(conj(N.le_refl _)Hi)))Run)as(last&Pt&Le&_).
refine(YjGY s t tx(conj Dom(conj Byte _))Ts _ hp top outer src H T Dir).
- split;[apply Fields;right;left;reflexivity|].
intros h1 r Ready F0 b len a Part W.
rewrite Field in F0;injection F0 as E.
pose proof(Ya9 s hp h1 outer r(proj1 Row)Ready E)as Id;subst r.
exact(Keep hp H 32 outer ltac:(right;left;reflexivity)Field Row b len a Part W).
- intros p q A B;unfold Yn in A,B,Pt;rewrite H in A;rewrite Pt in B;injection A as<-;injection B as<-;exact Le.
Qed.
End Qcrs.
Module Qcrt.
Import Qxc QboK Qau Qaa Qbi QaxG Qb3S QsM QbMM Qba Qbj Qa8.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qbc QZ QT QbMK QbMN Qb0a QU Qav Qec Qaj8 QQ Qa9 Qd2 QfP Qac QdK QEf Qaf Qaq QacV QJ QbML Qeh Qaj Qcy QaK QVo QN Qat Qau Qay Qby QaT Qx7 Qae Qa8 QdJ Qak Qkh Qa0 QE7 QcN Qkf Qg7.
Import ReceiptHistoryRelocationStep.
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
Local Example clear_prefix_decls:FLOOKUP Yi(strlit "htab_set")=Some( [(strlit "t",One);(strlit "key",One);(strlit "value",One)],(table_set,One)) /\ FLOOKUP Yi(strlit "sk_make")=Some([(strlit "addr",One);(strlit "key",One)],(Yve,One)) /\ YeZ(strlit "htab_set")=true/\YeZ(strlit "sk_make")=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Opaque evaluate Yi arithmetic_reader arithmetic_read_only.
Local Definition storage_mark_row:=Build_record_table 24 52 56 32.
Theorem YjHz {F}(en caller:state 64 F)site f args bs pl rows n bo arr tx log builder msg fence first:let R:=fun st=>Yam st bs pl rows n bo arr tx log builder msg fence first in mapped en ->R en ->Yb2 en bs tx ->Yb8 en tx ->Yal bs tx ->FLOOKUP(globals en)sk_key=Some(ValWord(YD bs)) -> (forall spec,List.In spec tx_rows ->Ygy en tx spec) ->reached clear_storage en site caller ->YN site f args ->storage_clear_summarized_call f=true ->YRg en caller tx.
Proof.
intros R Map Ready Reads Floor Order Key Linked At Call Marker.
set(P:=fun s=>YRg en s tx).
assert(Same:forall s t,Yx t=Yx s ->memaddrs t=memaddrs s ->be t=be s ->P s ->P t).
{ intros s t Data Dom Byte(Cell&Keep).
assert(E:memory t=memory s)by exact(f_equal fst Data).
split;[unfold Yl in*;now rewrite E|].
intros h src R0 F0 b len a Part W;rewrite E;exact(Keep h src R0 F0 b len a Part W). }
assert(Seed:P en)by exact(proj2(proj2(YTA en tx))).
set(peer:=Build_record_table 32 20 24 8).
assert(OuterMember:List.In peer tx_rows)by(right;right;right;left;reflexivity).
assert(MemberMark:List.In storage_mark_row tx_rows)by(right;right;left;reflexivity).
assert(Fit:w2n(YD bs)+52<=dimword 64).
{ pose proof(proj2 Order);pose proof(w2n_lt tx);lia. }
set(Q:=fun s=>R s/\Yb2 s bs tx/\Yb8 s tx/\ (forall spec,List.In spec tx_rows ->Ygy s tx spec) /\ (forall off,off+8<=72 ->Yl s tx off=Yl en tx off) /\ (forall a,scratchStart<=w2n a ->memory s a=memory en a) /\ (forall a,YC msg 176 a ->memory s a=memory en a)).
assert(Transfer:forall s t,Yx t=Yx s ->memaddrs t=memaddrs s ->be t=be s ->Q s ->Q t).
{ intros s t Data Dom Byte(Tables&Indexes&Ordered&Links&Cells&Scratch&Message);split.
- exact(Yzl s t bs pl rows n bo arr tx log builder msg fence first Data Dom Byte Tables).
- split.
+exact(YFG s t bs tx Indexes(f_equal snd Data)Dom Byte(f_equal fst Data)).
+assert(Keep:forall off,Yl t tx off=Yl s tx off)by(intro off;exact(f_equal(fun m=>m(tx+n2w off)%w)(f_equal fst Data))).
split;[apply(Yih s t tx Ordered);intros spec _;apply Keep|].
split.
*intros spec Member;exact(YCx s t tx spec Data Dom Byte(Links spec Member)).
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
{ exact(Yfss en s p xs(YD bs)ls rt(proj1 Map)Key Fit Visit Here Enter). }
assert(Rows:forall hp row,Yl z tx 24=Word(Yq row) ->Ybi z hp row ->YaS z hp row).
{ intros hp row Slot ReadyRow.
destruct(Links storage_mark_row MemberMark)as(h&current&H&Current&L).
change(Yl z tx 24=Word(Yq current))in Current.
rewrite Slot in Current;injection Current as Address.
assert(Eq:current=row)by(exact(Ya9 z h hp current row(proj1 L)ReadyRow(eq_sym Address))).
subst current;exact(conj ReadyRow(proj2 L)). }
assert(Supported:forall hp row key,Yn z hp ->Yl z tx 24=Word(Yq row) ->Ybi z hp row ->Ya z(strlit "key")key ->YaS z hp row/\ YLp(Yq row)(array_order(table_arrays_at row)) (Yc5(table_arrays_at row))key hp(Yau row)).
{ intros hp row key Heap Slot Row KeyRead;split;[exact(Rows hp row Slot Row)|].
assert(Eq:key=YD bs)by(unfold Ya in Operand,KeyRead;rewrite Operand in KeyRead;now injection KeyRead);subst key.
destruct(Yz4 z bs pl rows n bo arr tx log builder msg fence first storage_mark_row(Yq row)Tables MemberMark Slot)as(h&actual&Hp&_&Address&Binding&Actual&_).
unfold Yn in Heap,Hp;rewrite Heap in Hp;injection Hp as<-.
assert(SameRow:actual=row)by(exact(Ya9 z hp hp actual row Actual Row Address)).
subst actual;left;left.
apply(Ydag z bs tx storage_mark_row row Ordered MemberMark(proj2 Order)Slot).
rewrite(proj1(proj2 Binding));reflexivity. }
pose proof Tables as(hp&old&fresh&warm&Ptr&Align&Hi&_&_&_&_&_&_&Ts&_).
destruct(Y3k en z tx(proj1 Map)Entered Ts)as(tab&key&_&Field&T&K&V).
destruct(Yz4 z bs pl rows n bo arr tx log builder msg fence first storage_mark_row tab Tables MemberMark Field)as(h&row&Hp&_&Address&_&ReadyRow&_).
unfold Yn in Ptr,Hp;rewrite Ptr in Hp;injection Hp as<-;subst tab.
destruct(Supported hp row key Ptr Field ReadyRow K)as(Selected&Query).
refine(Ygzh en z t tx(Same s z eq_refl eq_refl eq_refl Live) (Qba.YbJ _ _ _ _ Entered) (Qbj.reached_byte_order _ _ _ _ Entered)_).
destruct(Links peer OuterMember)as(h0&other&Heap&Other&Row).
unfold Yn in Ptr,Heap;rewrite Ptr in Heap;injection Heap as<-.
change(Yl z tx 32=Word(Yq other))in Other.
destruct(Yfsv z t bs pl rows n bo arr tx log builder msg fence first hp storage_mark_row row key(n2w 1)ret Tables MemberMark Field Selected Ptr Align Hi Query(path_mapped _ _ _ _ Map Entered)T K V Run)as(_&Cells&_).
split;[apply Cells;lia|].
intros h1 src R0 F0 c len a Seg W.
rewrite Other in F0;injection F0 as Eq.
pose proof(Ya9 z hp h1 other src(proj1 Row)R0 Eq)as Id;subst src.
pose proof(Yemf z bs pl rows n bo arr tx log builder msg fence first hp storage_mark_row peer row other Tables Ptr MemberMark OuterMember ltac:(discriminate)Field(proj1 Selected)Other(proj1 Row))as Apart.
destruct(proj1 Row)as(Base&Width&Wide&Contents).
destruct(YcI z hp _ _ _ _ Contents Base Wide c len Seg)as(Low&Len&Top).
exact(Yla z t hp row key(n2w 1)ret(proj1 Selected)Ptr Hi(path_mapped _ _ _ _ Map Entered)T K V Run c len a Low Len Top((proj1(YfK _ _))Apart c len Seg)W).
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
destruct(Yfsk z t bs pl rows n bo arr tx log builder msg fence first ret Code Installed Order Tables Indexes Run)as(Next&ReadNext).
destruct(YjT z t(YD bs)ret Code Installed Fit Run)as(Names&Words).
pose proof Tables as(hp&old&fresh&warm&Ptr&_&Hi&_&TxFence&Fence&Msg&First&_).
refine(Ygzh en z t tx(Same s z eq_refl eq_refl eq_refl Live) (Qba.YbJ _ _ _ _ Entered) (Qbj.reached_byte_order _ _ _ _ Entered)_).
destruct(Links peer OuterMember)as(h0&other&Heap&Other&Row).
unfold Yn in Ptr,Heap;rewrite Ptr in Heap;injection Heap as<-.
change(Yl z tx 32=Word(Yq other))in Other.
pose proof(Ordered peer _ OuterMember Other)as Low.
pose proof(proj2 Order)as End.
split.
{ unfold Yl;apply Words;right;rewrite Yo by(pose proof(w2n_lt first);lia);lia. }
intros h1 src R0 F0 c len a Seg W.
rewrite Other in F0;injection F0 as Eq.
pose proof(Ya9 z hp h1 other src(proj1 Row)R0 Eq)as Id;subst src.
pose proof(YeIh z hp other(YD bs)64 Row ltac:(lia) (YD bs)64 c len(conj eq_refl eq_refl)Seg)as Apart.
apply Words;unfold YC in W;unfold YU in Apart;lia.
Qed.
End Qcrt.
Module Qcru.
Import QYu Qb0S.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import extra.
Import mlstring.
Import panSem panProps.
Import panLang.
Import Ast.
Import Parameters.
Import Qa8 Qau QaK QaL QT QU QQ QN Qhl Qab QaT QJ Qat Qaa Qae.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qeg.
Import SiteTracker.
Import Permutation.
Import lemmas.
Import Qit QaE QZ QaP.
Import QcN Qj1 Qfk QN0 Qac Qb0R Qaj Qb0S QDe QmE QaxG Qyo Qag.
Theorem YjI0 {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first addr ret:Yam s bs pl rows n bo arr tx log builder msg fence first ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbO)) -> (forall tab,Yao s tx 32 tab ->w2n tx+72<=w2n tab/\Ya s(strlit "t")tab) ->mapped s ->Ya s(strlit "key")addr ->evaluate(Yh guestFn_jdel,s)=(Some(panSem.Return ret),t) ->YVE s t tx.
Proof.
intros Tables Lo Hi J Cap Field M K Run hp top outer prior H Pt(Ts& (Valid&Slot) &R&Owned).
destruct(Field _(conj Valid Slot))as(Order&T).
assert(JL:w2n log+YP<=w2n(Yq outer))by lia.
destruct(Yeaw s t bs pl rows n bo arr tx log builder msg fence first outer prior addr ret Tables Lo Hi J Cap(YJ3 s hp log outer R JL)M T K ltac:(intros h P;unfold Yn in H,P;rewrite H in P;injection P as<-;exact R)Owned Run)as(next0&P0&Al&Fit&Row&Own&Index).
unfold Yn in Pt,P0;rewrite Pt in P0;injection P0 as<-.
pose proof(Yjm s hp outer(Yq outer)88 R(or_introl(conj eq_refl eq_refl)))as Upper.
pose proof(w2n_lt hp)as End.
set(x:=(tx+n2w 32)%w).
assert(Pos:w2n x=w2n tx+32)by(unfold x;rewrite Yo by lia;reflexivity).
assert(Word:memory t x=memory s x).
{ destruct(Yeat _ s s t bs pl rows n bo arr tx log builder msg fence first _ addr ret M Tables Lo Hi J Cap T K(reached_root _ s)Run)as[Early|(en&fin&rv&At&Del&Exit&_&Te&Ke&_&_&h&next&Ptr&Pn&A&Grow&_&_&_&_&Dom&Byte&Mem)].
- unfold Yx in Early;injection Early as Same Names;rewrite Same;reflexivity.
- unfold Yn in Ptr,H;rewrite H in Ptr;injection Ptr as<-.
assert(Ri:YaS en next outer).
{ apply(YrR en hp next outer);[|lia];apply(YeU s en hp outer R Dom Byte).
intros b len a Seg Cell;pose proof(Yjm s hp outer b len R Seg).
pose proof(YJ3 s hp log outer R JL log YP b len(conj eq_refl eq_refl)Seg).
apply Mem;unfold YC in Cell;unfold YU in*;[left;lia|lia]. }
pose proof(YwH en fin outer next rv(proj1 Ri)(proj1(path_mapped _ _ _ _ M At))Te Del)as Writes.
change(memory(Yj t)x=memory s x);rewrite Exit;transitivity(memory en x).
+apply Writes;intros(b&len&Seg&Start&Finish).
pose proof(YeIh s hp outer tx 72 R Order tx 72 b len(conj eq_refl eq_refl)Seg)as Apart.
unfold YU in Apart;destruct Apart;lia.
+apply Mem;[left;lia|lia]. }
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_).
assert(SlotT:Yao t tx 32(Yq outer)).
{ split;[rewrite Dom;exact Valid|unfold Yl in*;change(memory t x=panSem.Word(Yq outer));rewrite Word;exact Slot]. }
refine(conj _(conj SlotT(conj Row Own))).
rewrite(Yap _ _(proj1 message_transaction_pointer)(Yh guestFn_jdel,s)(proj1 M)eq_refl _ _ Run);exact Ts.
Qed.
End Qcru.
Module Qcrv.
Import Qcrt QYu Qcru Qxc QvH QUl Qba Qbj Qac QJ Qaj Qae Qa8 QZ.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QbYC QbZG QZ QT QbMN QaE QQ Qa9 QEf Qeh Qab Qaj QaK Qay QbMS Qby QaT QdJ Qkh Qa0 QE7 QbZH.
Import ReceiptHistoryRelocationStep QcZR QcZS.
Open Scope N_scope.
Local Abbreviation clear_storage:= (Yh guestFn_destroy_storage).
Local Abbreviation journal_del:= (Yh guestFn_jdel).
Lemma YjI1 {F}(s t:state 64 F)tx:Yx t=Yx s ->memaddrs t=memaddrs s ->be t=be s ->YVE s t tx.
Proof.
intros Data D B h top outer src H T Dir.
assert(E:globals t=globals s)by exact(f_equal snd Data).
unfold Yn in T,H;rewrite E,H in T;injection T as<-.
refine(YMg s t tx h outer src Dir _ _).
- split;[exact D|split;[exact B|]].
assert(Same:memory t=memory s)by exact(f_equal fst Data).
split;[unfold Yl;now rewrite Same|intros p x Ready Field b len a Part W;now rewrite Same].
- rewrite E;exact(proj1 Dir).
Qed.
Theorem YjI2 {F}(en t:state 64 F)bs pl rows n bo arr tx log builder msg fence first ret:let R:=fun st=>Yam st bs pl rows n bo arr tx log builder msg fence first in mapped en ->R en ->Yb2 en bs tx ->Yb8 en tx -> (forall spec,List.In spec tx_rows ->Ygy en tx spec) ->Yal bs tx ->FLOOKUP(globals en)sk_key=Some(ValWord(YD bs)) ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w YbO)) ->evaluate(clear_storage,en)=(Some(panSem.Return ret),t) ->YVE en t tx.
Proof.
intros R Map Ready Reads Floor Links Order Key Before After Log Cap Run.
set(P:=fun st=>R st/\Yb2 st bs tx/\Yb8 st tx/\ (forall spec,List.In spec tx_rows ->Ygy st tx spec)).
assert(Same:forall u v,Yx v=Yx u ->memaddrs v=memaddrs u ->be v=be u ->P u ->P v).
{ intros u v Data Dom Byte(Tables&Indexes&Ordered&Linked);split.
- exact(Yzl u v bs pl rows n bo arr tx log builder msg fence first Data Dom Byte Tables).
- split.
+exact(YFG u v bs tx Indexes(f_equal snd Data)Dom Byte(f_equal fst Data)).
+split.
*apply(Yih u v tx Ordered);intros spec _.
exact(f_equal(fun m=>m(tx+n2w(record_offset spec))%w)(f_equal fst Data)).
*intros spec Member;exact(YCx u v tx spec Data Dom Byte(Linked spec Member)). }
destruct(Yft6 en t ret(proj1 Map)Run)as[Early|(caller&z&last&value&At&Seen&Entry&Eval&Exit)].
- destruct(evaluate_invariants _ _ _ _ Run)as(Domain&_&Byte&_).
exact(YjI1 en t tx Early Domain Byte).
- destruct(YVB en caller(YJA)(strlit "jdel")Y89 bs pl rows n bo arr tx log builder msg fence first Map Ready Reads Floor Order Key Links At ltac:(split;reflexivity)ltac:(vm_compute;reflexivity))as(Tables&Indexes&Ordered&Linked&Whole&Scratch&Message).
destruct(Same caller z(f_equal(@Yx F)Entry)(f_equal(@memaddrs 64 F)Entry) (f_equal(@be 64 F)Entry)(conj Tables(conj Indexes(conj Ordered Linked))))as(TablesZ&IndexesZ&OrderedZ&LinkedZ).
assert(Outer:Yl z tx 32=Yl en tx 32).
{ change(Yl(Yj z)tx 32=Yl en tx 32);rewrite Entry;exact(Whole 32 ltac:(lia)). }
pose proof Ready as(hp&old&fresh&warm&Ptr&Align&Hi&BsTx&TxFence&Fence&Msg&First&Bs&Ts&_).
pose proof(YnC en z clear_storage journal_del(or_intror(or_introl eq_refl))(proj1 Map)Seen)as Binding.
assert(J:FLOOKUP(globals z)(strlit "journal")=Some(ValWord log))by(rewrite Binding;[exact Log|cbn[transfer_table_bindings List.map List.In];tauto]).
assert(C:FLOOKUP(globals z)(strlit "journal_cap")=Some(ValWord(n2w YbO)))by(rewrite Binding;[exact Cap|cbn[transfer_table_bindings List.map List.In];tauto]).
destruct(YZv en z tx(proj1 Map)Seen Ts)as(tab&addr&_&Field&Target&K).
assert(Del:YVE z last tx).
{ refine(YjI0 z last bs pl rows n bo arr tx log builder msg fence first addr value TablesZ Before After J C _(path_mapped _ _ _ _ Map Seen)K Eval).
intros x(_&Val);split.
- exact(OrderedZ(Build_record_table 32 20 24 8)x ltac:(right;right;right;left;reflexivity)Val).
- rewrite Outer,Field in Val;injection Val as<-;exact Target. }
destruct(proj1(history_clear_prefix_effects en caller YJA(strlit "jdel")Y89 bs pl rows n bo arr tx log builder msg fence first Map Ready Reads Floor Order Key Links At ltac:(split;reflexivity)ltac:(vm_compute;reflexivity))hp Ptr)as(h&H&Grow&_).
assert(Hz:Yn z h)by(change(Yn(Yj z)h);rewrite Entry;exact H).
intros h0 top outer src Hp Top Dir.
assert(Hl:Yn last top).
{ change(Yn(Yj t)top)in Top;rewrite Exit in Top;exact Top. }
refine(YjI1 last t tx(f_equal(@Yx F)Exit) (f_equal(@memaddrs 64 F)Exit)(f_equal(@be 64 F)Exit)top top outer src Hl Top(Del h top outer src Hz Hl _)).
unfold Yn in Hp,Ptr;rewrite Ptr in Hp;injection Hp as<-.
destruct TablesZ as(_&_&_&_&_&_&_&_&_&_&_&_&_&Tz&_).
refine(YjGY en z tx _ Tz _ hp h outer src Ptr Hz Dir).
+exact(YEJ en caller z tx Entry(conj(Qba.YbJ _ _ _ _ At) (conj(Qbj.reached_byte_order _ _ _ _ At)(YjHz en caller YJA(strlit "jdel")Y89 bs pl rows n bo arr tx log builder msg fence first Map Ready Reads Floor Order Key Links At ltac:(split;reflexivity)ltac:(vm_compute;reflexivity))))).
+intros p q P0 Q0;unfold Yn in P0,Q0,Hz;rewrite Ptr in P0;rewrite Hz in Q0;injection P0 as<-;injection Q0 as<-;exact Grow.
Qed.
End Qcrv.
Module Qcrw.
Import QYu Qcrv Qb3S QsM QrE Qaa Qbi Qj1 QDe Qat.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QaC QZ QT QIq QU QaE QQ Qg7 QP5 Qac QbG QJ Qeh Qaj Qcy QkY Q1O QaK QVo Qau QaT Qae QdJ Qkh Qa0.
Open Scope N_scope.
Local Abbreviation commit:= (Yh guestFn_modify_state_commit).
Local Abbreviation jset:= (Yh guestFn_jset).
Local Definition account_row:=Build_record_table 16 20 24 32.
Import panProps.
Local Opaque evaluate.
Local Definition outer_row:=Build_record_table 32 20 24 8.
Lemma YjI3 {F}(s u t:state 64 F)tx hp:Yn u hp ->YVE s u tx ->YVE u t tx ->YVE s t tx.
Proof. intros H A B h top outer src P Q D;exact(B hp top outer src H Q(A h hp outer src P H D)). Qed.
Lemma YjI4 {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first spec tab key value ret:Yam s bs pl rows n bo arr tx log builder msg fence first ->List.In spec tx_rows ->spec<>outer_row ->Yl s tx(record_offset spec)=Word tab ->mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->YVE s t tx.
Proof.
intros R Member Diff Slot M T K V Run.
destruct(Yz4 s bs pl rows n bo arr tx log builder msg fence first spec tab R Member Slot)as(hp&row&Hp&Hi&Address&_&Ready&Apart);subst tab.
pose proof R as(h&old&fresh&warm&Ptr&Al&_&_&Tx&Fence&Msg&First&_&Ts&_&_&_&_&_&Bounds).
unfold Yn in Ptr,Hp;rewrite Hp in Ptr;injection Ptr as<-.
destruct(YpY s t hp ret M Hp Al Hi Run)as(Keys&stop&Stop&_&Grow&_).
assert(TxR:YS bs pl rows n bo arr tx log builder fence first tx 72)by(left;right;split;reflexivity).
destruct(Bounds tx 72 TxR)as(Low&Len&Top).
pose proof(Yla s t hp row key value ret Ready Hp Hi M T K V Run)as W.
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
refine(YjGY s t tx(conj D(conj B _))_ _).
- split.
+unfold Yl;apply(W tx 72 _ Low Len Top((proj1(YfK _ _))Apart tx 72 TxR)).
unfold YC;rewrite Yo by(pose proof(w2n_lt hp);lia);lia.
+intros h1 src R0 F0 b len a Part WordAt.
assert(O:List.In outer_row tx_rows)by(right;right;right;left;reflexivity).
destruct(Yz4 s bs pl rows n bo arr tx log builder msg fence first outer_row(Yq src)R O F0)as(h2&other&H&_&E&_&A&_).
unfold Yn in H;rewrite Hp in H;injection H as<-.
pose proof(Ya9 s hp h1 other src A R0 E)as Id;subst other.
pose proof(Yemf s bs pl rows n bo arr tx log builder msg fence first hp spec outer_row row src R Hp Member O Diff Slot Ready F0 A)as Sep.
destruct A as(Base&Width&Wide&Contents).
destruct(YcI s hp _ _ _ _ Contents Base Wide b len Part)as(L&Size&Bound).
exact(W b len a L Size Bound((proj1(YfK _ _))Sep b len Part)WordAt).
- rewrite Keys;[exact Ts|right;left;reflexivity].
- intros p q P Q;unfold Yn in P,Q,Stop;rewrite Hp in P;rewrite Stop in Q;injection P as<-;injection Q as<-;exact Grow.
Qed.
Theorem YjI5 {F}(en s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first ret:let R:=fun st=>Yam st bs pl rows n bo arr tx log builder msg fence first in mapped en ->R s ->Yb2 s bs tx ->Yb8 s tx -> (forall spec,List.In spec tx_rows ->Ygy s tx spec) ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbO)) ->reached commit en jset s ->evaluate(jset,s)=(Some(panSem.Return ret),t) ->YVE s t tx.
Proof.
intros R Map Tables Reads Floor Links Before After Log Cap Visit Run.
pose proof Tables as(hp&old&fresh&warm&Ptr&Al&Limit&BsTx&TxFence&Fence&Msg&First&Block&Ts&_).
destruct(Yzs en s tx(proj1 Map)Visit Ts)as(tab&key&value&_&Field&T&K&V).
destruct(YEH jset s s t hp log tab key value ret(path_mapped _ _ _ _ Map Visit)Ptr Limit ltac:(pose proof(w2n_lt hp);lia)Log Cap T K V(reached_root _ _)Run)as(z&last&rv&stop&count&At&Eval&End&_&Tab&Key&Value&Align&Span&_&Names&Domain&Byte&Write).
assert(Stop:Yn z stop)by(unfold Yn;rewrite Names,!FLOOKUP_UPDATE;reflexivity).
assert(Layout:R z/\Yb2 z bs tx).
{ apply(Yfsx s z bs pl rows n bo arr tx log builder msg fence first hp stop Tables Reads Ptr Stop Align Span Before After);try assumption.
- rewrite Names,!FLOOKUP_UPDATE;reflexivity.
- rewrite Names,!FLOOKUP_UPDATE;reflexivity.
- intros addr Low Away;exact(Write addr(or_introl Low)Away). }
assert(Own:YS bs pl rows n bo arr tx log builder fence first log YP).
{ left;left;unfold YbC;right;right;right;left;right;split;reflexivity. }
destruct(YVN s z bs pl rows n bo arr tx log builder msg fence first hp stop log YP Tables Ptr Stop(proj1 Span)Own After Domain Byte(fun addr Low Away=>Write addr(or_introl Low)ltac:(lia)))as(Cells&RowFrame).
assert(Slot:Yl z tx 16=Word tab)by(rewrite Cells by(lia);exact Field).
pose proof(path_mapped _ _ _ _(path_mapped _ _ _ _ Map Visit)At)as MapZ.
assert(Prefix:YVE s z tx).
{ intros h top outer src H Q Dir.
unfold Yn in H,Q;rewrite Ptr in H;rewrite Stop in Q;injection H as<-;injection Q as<-.
pose proof Dir as(_& (_&Field0) &Row&_).
assert(O:List.In outer_row tx_rows)by(right;right;right;left;reflexivity).
assert(L:w2n log+YP<=w2n(Yq outer))by(pose proof(Floor outer_row _ O Field0);lia).
refine(YjGY s z tx(conj Domain(conj Byte _))_ _ hp stop outer src Ptr Stop Dir).
- split;[apply Cells;lia|].
intros h1 r Ready F0 b len a Part W.
rewrite Field0 in F0;injection F0 as E.
pose proof(Ya9 s hp h1 outer r(proj1 Row)Ready E)as Id;subst r.
pose proof(Yjm s hp outer b len Row Part).
pose proof(YJ3 s hp log outer Row L log YP b len(conj eq_refl eq_refl)Part).
apply Write;unfold YC in W;unfold YU in*;[left;lia|lia].
- rewrite Names,!FLOOKUP_UPDATE;exact Ts.
- intros p q P0 Q0;unfold Yn in P0,Q0;rewrite Ptr in P0;rewrite Stop in Q0;injection P0 as<-;injection Q0 as<-;exact(proj1 Span). }
refine(YjI3 s z t tx stop Stop Prefix _).
destruct(YpY z last stop rv MapZ Stop Align(proj2 Span)Eval)as(_&hi&H&_).
refine(YjI3 z last t tx hi H _(YjI1 last t tx(f_equal(@Yx F)End) (f_equal(@memaddrs 64 F)End)(f_equal(@be 64 F)End))).
exact(YjI4 z last bs pl rows n bo arr tx log builder msg fence first account_row tab key value rv(proj1 Layout)ltac:(right;left;reflexivity)ltac:(discriminate)Slot MapZ Tab Key Value Eval).
Qed.
End Qcrw.
Module Qcrx.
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
Import QYu Qcrw Qcrv Qcrn QlS Qbkt QHR Qcrk Qbc QbZJ QbZK QT QbMO QU QaE QQ Qa9 Qac QEf QJ Qeh Qab Qaj QeX QbMU QbMT QaK QN Qau Qay Qby QaT QdJ Qkh Qa0 QE7 QbZH Q0m.
Import ReceiptHistoryRelocationStep ReceiptHistoryCoveredDestroy Q3f.
Open Scope N_scope.
Local Abbreviation commit:= (Yh guestFn_modify_state_commit).
Local Abbreviation clear_storage:= (Yh guestFn_destroy_storage).
Local Abbreviation jset:= (Yh guestFn_jset).
Local Definition commit_writer f:=bool_decide(f=strlit "jset")||bool_decide(f=strlit "destroy_storage").
Local Example commit_writer_decls:FLOOKUP Yi(strlit "jset")=Some( [(strlit "t",One);(strlit "key",One);(strlit "value",One)],(jset,One)) /\ FLOOKUP Yi(strlit "destroy_storage")=Some([(strlit "addr",One)],(clear_storage,One)).
Proof. vm_compute;split;reflexivity. Qed.
Local Opaque evaluate Yi arithmetic_reader.
Import QlS Qbkt Qcrk.
Theorem YjI6(en t:state 64 HostMemory.HostMemory)bs pl rows n bo arr tx log builder msg fence first ret:let R:=fun st=>Yam st bs pl rows n bo arr tx log builder msg fence first in mapped en ->R en ->Yb2 en bs tx ->Yb8 en tx -> (forall spec,List.In spec tx_rows ->Ygy en tx spec) ->Yal bs tx ->FLOOKUP(globals en)sk_key=Some(ValWord(YD bs)) ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w YbO)) ->forall ca,Ya en(strlit "addr")ca ->count_address en bs tx msg fence first ca ->evaluate(commit,en)=(Some(panSem.Return ret),t) ->YVE en t tx.
Proof.
intros R Map Ready Reads Floor Links Order Key Before After Log Cap ca Addr Res Run.
pose proof(proj1 Map)as Code.
set(P:=fun st=>R st/\Yb2 st bs tx/\Yb8 st tx/\ (forall spec,List.In spec tx_rows ->Ygy st tx spec) /\ count_address st bs tx msg fence first ca/\YVE en st tx).
assert(Same:forall u v,Yx v=Yx u ->memaddrs v=memaddrs u ->be v=be u ->P u ->P v).
{ intros u v Data Dom Byte(Tables&Indexes&Ordered&Linked&Live&Cov).
refine(conj(Yzl u v bs pl rows n bo arr tx log builder msg fence first Data Dom Byte Tables) (conj(YFG u v bs tx Indexes(f_equal snd Data)Dom Byte(f_equal fst Data)) (conj _(conj _(conj _ _))))).
- apply(Yih u v tx Ordered);intros spec _.
exact(f_equal(fun m=>m(tx+n2w(record_offset spec))%w)(f_equal fst Data)).
- intros spec Member;exact(YCx u v tx spec Data Dom Byte(Linked spec Member)).
- destruct Live as[L|Q];[now left|right].
refine(Yoh u v _ _ _ _ _ _ _ Q).
intros X RX;exact(proj1(history_relocation_data log u v bs tx msg fence first Data Dom Byte X RX)).
- destruct Tables as(hp&_&_&_&H&_).
exact(YjI3 en u v tx hp H Cov(YjI1 u v tx Data Dom Byte)). }
assert(Writers:Yyg commit en P commit_writer).
{ intros f vs body ls rt Check Lookup u v value Visit Eval Inv.
destruct(Same(Yj u)u eq_refl eq_refl eq_refl Inv)as(Tables&Indexes&Ordered&Linked&Live&Cov).
pose proof(YnC en u commit body(or_introl eq_refl)Code Visit)as Bind.
assert(J:FLOOKUP(globals u)(strlit "journal")=Some(ValWord log))by(rewrite Bind;[exact Log|cbn[transfer_table_bindings List.map List.In];tauto]).
assert(C:FLOOKUP(globals u)(strlit "journal_cap")=Some(ValWord(n2w YbO)))by(rewrite Bind;[exact Cap|cbn[transfer_table_bindings List.map List.In];tauto]).
pose proof Tables as(hp&_&_&_&Ptr&_).
unfold commit_writer in Check;apply orb_true_iff in Check as[Write|Destroy].
- apply bool_decide_spec in Write;subst f;unfold lookup_code in Lookup;rewrite(proj1 commit_writer_decls)in Lookup.
destruct(_&&_)%bool in Lookup;[injection Lookup as<- _ _|discriminate Lookup].
apply(Same v(Yj v)eq_refl eq_refl eq_refl).
assert(Dir:YVE en v tx).
{ exact(YjI3 en u v tx hp Ptr Cov(YjI5 en u v bs pl rows n bo arr tx log builder msg fence first value Map Tables Indexes Ordered Linked Before After J C Visit Eval)). }
destruct Live as[Sep|AtKey].
+assert(Keys:YjHN en tx).
{ intros u0 z hp0 row key Visit0 Arg _ _ _ _ _ Width Lower.
pose proof(YyN en u0 ca(proj1 Map)Addr Visit0)as Exact.
change(FLOOKUP(locals u0)(strlit "key")=Some(ValWord ca))in Exact.
assert(key=ca)by(unfold Ya in Arg;rewrite Exact in Arg;now injection Arg).
destruct Order as(Lo&Hi);subst key;left;rewrite Width;destruct Sep as[Small|High];[left;left;lia|right;exact High]. }
destruct(Yfsy en u v bs pl rows n bo arr tx log builder msg fence first value Map Tables Indexes Ordered Linked Before After J C Visit(fun z h row key=>Keys u z h row key Visit)Eval)as(A&B&L&N&_).
exact(conj A(conj B(conj L(conj N(conj(or_introl Sep)Dir))))).
+destruct(Ygsr en u v bs pl rows n bo arr tx log builder msg fence first value ca Map Tables Indexes Ordered Linked Before After J C Visit Addr AtKey Eval)as(A&B&L&N&Keep&_).
exact(conj A(conj B(conj L(conj N(conj(or_intror(Yoh u v _ _ _ _ _ _ Keep AtKey))Dir))))).
- apply bool_decide_spec in Destroy;subst f;unfold lookup_code in Lookup;rewrite(proj2 commit_writer_decls)in Lookup.
destruct(_&&_)%bool in Lookup;[injection Lookup as<- _ _|discriminate Lookup].
assert(K:FLOOKUP(globals u)sk_key=Some(ValWord(YD bs)))by(rewrite Bind;[exact Key|cbn[sk_key transfer_table_bindings List.map List.In];tauto]).
destruct(Y6D u v bs pl rows n bo arr tx log builder msg fence first value(path_mapped _ _ _ _ Map Visit)Tables Indexes Ordered Linked Order K Before After J C Eval)as(New&NewIndexes&NewOrder&NewLinks&Keep&KeepMessage).
apply(Same v(Yj v)eq_refl eq_refl eq_refl).
refine(conj New(conj NewIndexes(conj NewOrder(conj NewLinks(conj _ _))))).
+destruct Live as[L|Q];[now left|right].
refine(Yoh u v _ _ _ _ _ _ _ Q).
intros X RX;exact(proj1(proj2(history_covered_destroy_storage u v bs pl rows n bo arr tx log builder msg fence first value(path_mapped _ _ _ _ Map Visit)Tables Indexes Ordered Linked Order K Before After J C Eval)X RX)).
+exact(YjI3 en u v tx hp Ptr Cov(YjI2 u v bs pl rows n bo arr tx log builder msg fence first value(path_mapped _ _ _ _ Map Visit)Tables Indexes Ordered Linked Order K Before After J C Eval)). }
destruct(Y2x en t ret P Code Same Writers Run(conj Ready(conj Reads(conj Floor(conj Links(conj Res(YjI1 en en tx eq_refl eq_refl eq_refl)))))))as(_&_&_&_&_&Cov);exact Cov.
Qed.
End Qcrx.
Module Qcry.
Import Qad Qae Qcrn Qcrs Qcrx QYu Qcrv QvH Qcrw.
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
Import QaC Qas QT QQ QbM Qai QJ Qab QN QG.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import QbZJ QbZK QT QbMO QQ QJ Qab Qaj QbMU QbMT QN Qau QaT Qae QE7 QbZH Q0m.
Import ReceiptHistoryRelocationStep ReceiptHistoryCoveredDestroy Q3f.
Open Scope N_scope.
Local Abbreviation commit:= (Yh guestFn_modify_state_commit).
Local Abbreviation clear_storage:= (Yh guestFn_destroy_storage).
Local Abbreviation jset:= (Yh guestFn_jset).
Import Qcrd QcZT Qkf.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation lookup:=(Yh guestFn_get_account).
Import Qcrl QHR QlS QcIf.
Definition YZz {F} tx outer src(s:state 64 F):=exists hp,Yn s hp/\w2n hp<=w2n Yy/\w2n tx+72<=w2n hp/\ Yh5 s tx hp outer src.
Lemma YjI7 {F}(s t:state 64 F)tx outer src:Yx t=Yx s ->memaddrs t=memaddrs s ->be t=be s ->YZz tx outer src s ->YZz tx outer src t.
Proof.
intros D M B(hp&H&Hi&Fit&Dir).
assert(T:Yn t hp)by(unfold Yn;rewrite(f_equal snd D:globals t=globals s);exact H).
exists hp;exact(conj T(conj Hi(conj Fit(YjI1 s t tx D M B hp hp outer src H T Dir)))).
Qed.
Lemma Y7B {F}(s t:state 64 F)tx outer src:Yj t=Yj s ->YZz tx outer src s ->YZz tx outer src t.
Proof.
intro E;exact(YjI7 s t tx outer src(f_equal(@Yx F)E) (f_equal(@memaddrs 64 F)E)(f_equal(@be 64 F)E)).
Qed.
Theorem YjI8 input ctxt s0 k lower(s t:S)body ret bs pl rows n bo arr:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->mapped s ->(body=lookup ->reached QG.entry_call start lookup s) ->List.In body[clear_storage;lookup;commit] ->evaluate(body,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->YjHO s body bs pl rows n bo arr ->forall tx outer src,YZz tx outer src s ->YZz tx outer src t.
Proof.
intros D start U P Ms Origin Kind Run Time Work tx0 outer src(hp&H&Hi&Fit&Dir).
destruct(YjHQ input ctxt s0 k lower s t body ret bs pl rows n bo arr D U P Ms Origin Kind Run Time Work)as(tx1&j&b&m&f&a&Tables&_&_&Step).
destruct(Step(YS bs pl rows n bo arr tx1 j(BuilderKeyBuffer b)f a)Tables)as((top&os&fs&ws&T&_&Max&_&Bound&Fence&Msg&First&_) &_).
pose proof Tables as(_&_&_&_&_&_&_&_&_&_&_&_&_&Name&_).
pose proof(proj1 Dir)as Ts;rewrite Ts in Name;injection Name as<-.
exists top;split;[exact T|split;[exact Max|split;[lia|]]].
destruct Work as(tx&log&buf&msg&fence&first& (RM&Reads&Fields&Links) &Order&Key&Front&Before&After&LogBo&KeyBo&Log&Cap&Supported&Query).
pose proof RM as(_&_&_&_&_&_&_&_&_&_&_&_&_&Nm&_).
rewrite Ts in Nm;injection Nm as<-.
set(builder:=BuilderKeyBuffer buf).
enough(Advance:YVE s t tx0)by exact(Advance hp top outer src H T Dir).
destruct Kind as[<-|[<-|[<-|[]]]].
- exact(YjI2 s t bs pl rows n bo arr tx0 log builder msg fence first ret Ms RM Reads Fields Links Order Key Before After Log Cap Run).
- destruct(Query eq_refl)as(addr&Addr&Lookup).
refine(YjHy input ctxt s0 k s t ret lower bs pl rows n bo arr tx0 log builder msg fence first D(Origin eq_refl)U P Run Time Front addr _ Addr(conj RM Reads)).
destruct Lookup as[L|R];[now left|right;exact(Ygsd s bs tx0 msg fence first addr R Reads)].
- destruct(Supported eq_refl)as(addr&Addr&OK).
exact(YjI6 s t bs pl rows n bo arr tx0 log builder msg fence first ret Ms RM Reads Fields Links Order Key Before After Log Cap addr Addr OK Run).
Qed.
End Qcry.
Module Qcrz.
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
Import QaD QT Qaan Qagd Qage Qaa QaP QQ Qac Qaf QJ Qab Qfn Qbk QN Qae Qak Qad.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation clear_body:=(Yh guestFn_clear_account_preserving_balance).
Import Qau Qagf Qcry QYu Qj1 Qcy QZ Qat.
Local Abbreviation credit_body:=(Yh guestFn_create_ether).
Local Abbreviation lookup_body:=(Yh guestFn_get_account).
Local Abbreviation commit_body:=(Yh guestFn_modify_state_commit).
Lemma YjI9 {F}(s t:state 64 F)tx outer src hp top:YZz tx outer src s ->Yn s hp ->Yn t top ->w2n hp<=w2n top<=w2n Yy ->FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") ->memaddrs t=memaddrs s ->be t=be s -> (forall a,w2n a+8<=w2n hp ->memory t a=memory s a) ->YZz tx outer src t.
Proof.
intros(h&P&Hi&Fit&Dir)H T(Le&Cap)G D B W.
unfold Yn in H,P;rewrite H in P;injection P as<-.
pose proof Dir as(Ts& (_&Field) &Row&_).
exists top;split;[exact T|split;[exact Cap|split;[lia|]]].
refine(YjGY s t tx(conj D(conj B _)) (eq_trans G Ts)_ hp top outer src H T Dir).
- split.
+unfold Yl;apply W;rewrite Yo by(pose proof(w2n_lt hp);lia);lia.
+intros h1 r Ready F0 b len a Part C;rewrite Field in F0;injection F0 as E.
pose proof(Ya9 s hp h1 outer r(proj1 Row)Ready E)as Id;subst r.
pose proof(Yjm s hp outer b len Row Part).
apply W;unfold YC in C;lia.
- intros p q A Z;unfold Yn in A,Z,T;rewrite H in A;rewrite T in Z;injection A as<-;injection Z as<-;exact Le.
Qed.
Section Live.
Context {F}(root:prog 64)(start:state 64 F)(tx:word 64)(outer:table_instance)(src:list table_instance).
Local Abbreviation L:=(YZz tx outer src).
Hypothesis M:mapped start.
Hypothesis Lookup:YdU2 root start lookup_body L L.
Hypothesis Commit:YdU2 root start commit_body L L.
Lemma YjIA mid post rv:reached root start YxN mid ->L mid ->evaluate(YxN,mid)=(Some(panSem.Return rv),post) ->L post.
Proof.
intros At Ready After.
set(args:=[Var Local(strlit "addr");Var Local(strlit "a")]:list(exp 64)).
destruct(YaE(Call(Some(None,None))(strlit "modify_state_commit")args)(panLang.Return(Const(n2w 0)))mid post rv eq_refl After)as(u&Invoke&Ret).
destruct(Ydi mid u None(strlit "modify_state_commit")args Invoke)as(body&ps&sh&v&last&Entry&CallRun&Frame&_).
assert(AtCall:reached root start(Call(Some(None,None))(strlit "modify_state_commit")args)mid)by(eapply reached_child;[exact At|apply seq_left_run]).
assert(Child:reached root start body(set_locals ps(dec_clock mid)))by(eapply reached_child;[exact AtCall|eapply called_run;exact Entry]).
destruct Entry as(xs&_&D&_).
assert(Fn2:FLOOKUP Yi(strlit "modify_state_commit")=Some([(strlit "addr",One);(strlit "a",One)],(commit_body,One)))by(vm_compute;reflexivity).
pose proof(Yak mid _ _ _ _ _ _ _ _(YJ _ _(proj1 M)_ _ At)Fn2 D)as ->.
pose proof(Commit _ _ _ Child CallRun(Y7B mid(set_locals ps(dec_clock mid))_ _ _ eq_refl Ready))as Kept.
rewrite evaluate_eqn in Ret;cbn[evaluate_body eval]in Ret;injection Ret as _<-.
exact(Y7B last(empty_locals u)_ _ _ Frame Kept).
Qed.
Theorem YjIB:YdU2 root start credit_body L L.
Proof.
intros s t rv Site Run Input;pose proof(path_mapped _ _ _ _ M Site)as Ms.
destruct(Yff _ _ _ _ _ _ _ _ _ _ Site Run)as(vs&pc&ls&rt&ret&z&fin&A&Lk&Enter&Look&Next&Rest&End&Cfin).
assert(Fn:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(lookup_body,One)))by(vm_compute;reflexivity).
pose proof(Yak s _ _ _ _ _ _ _ _(proj1 Ms)Fn Lk)as ->.
pose proof(Lookup _ _ _ Enter Look(Y7B s(set_locals ls(dec_clock s))_ _ _ eq_refl Input))as Live.
pose proof Live as(hp&H&Hi&_).
lazymatch type of Rest with evaluate(_,?st)=_=>set(b:=st)in*end.
destruct(YdU1 _ start b fin hp rv M Next H Hi Rest)as(mid&post&At&After&Finish&_& (G&W) &Range&Dom&Byte).
assert(Ready:L mid).
{ refine(YjI9 b mid tx outer src hp(Yab hp(n2w 56)) (Y7B z b _ _ _ eq_refl Live)H _ ltac:(lia)_ Dom Byte W).
- unfold Yn;rewrite G,FLOOKUP_UPDATE;reflexivity.
- rewrite G,FLOOKUP_UPDATE;reflexivity. }
exact(Y7B fin t _ _ _ End(Y7B post fin _ _ _ Finish(YjIA mid post rv At Ready After))).
Qed.
End Live.
End Qcrz.
Module Qcs0.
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
Import QaD QT Qaan QU Qagd Qage Qaa QaN QaP QQ Qac Qaf QJ Qab Qfn Qbk QN Qdz Qae Qak Qad.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation clear_body:=(Yh guestFn_clear_account_preserving_balance).
Import Qau Qagf Qcry.
Local Abbreviation credit_body:=(Yh guestFn_create_ether).
Local Abbreviation lookup_body:=(Yh guestFn_get_account).
Local Abbreviation commit_body:=(Yh guestFn_modify_state_commit).
Import Qcrz.
Lemma YjIC {F}(s t:state 64 F)hp off value:mapped s ->Ya s(strlit "a")hp ->w2n hp+off<dimword 64 ->evaluate(Store(increment(strlit "a")(n2w off))value,s)=(None,t) ->globals t=globals s/\Ya t(strlit "a")hp/\ forall a,w2n a+8<=w2n hp ->memory t a=memory s a.
Proof.
intros M A Room E;destruct(Ybm _ _ _ _ E)as(L&G).
split;[exact G|split;[unfold Ya;rewrite L;exact A|]].
intros x Cell;refine(Ys6 s t _ _ _(w2n hp)M(Ybg _ _ _ _ A)_ E x ltac:(lia)).
rewrite Yo by exact Room;lia.
Qed.
Section Live.
Context {F}(root:prog 64)(start:state 64 F)(tx:word 64)(outer:table_instance)(src:list table_instance).
Local Abbreviation L:=(YZz tx outer src).
Hypothesis M:mapped start.
Hypothesis Lookup:YdU2 root start lookup_body L L.
Hypothesis Commit:YdU2 root start commit_body L L.
Hypothesis Destroy:YdU2 root start(Yh guestFn_destroy_storage)L L.
Theorem YjID:YdU2 root start clear_body L L.
Proof.
intros s t rv Site Run Live;pose proof(path_mapped _ _ _ _ M Site)as Ms.
set(args:=[Var Local(strlit "addr")]:list(exp 64)).
destruct(YaE(Call(Some(None,None))(strlit "destroy_storage")args)YdU6 s t rv eq_refl Run)as(u&Invoke&Tail).
destruct(Ydi s u None(strlit "destroy_storage")args Invoke)as(body&ps&sh&v&last&Entry&CallRun&Frame&_).
assert(AtCall:reached root start(Call(Some(None,None))(strlit "destroy_storage")args)s)by(eapply reached_child;[exact Site|apply seq_left_run]).
assert(Child:reached root start body(set_locals ps(dec_clock s)))by(eapply reached_child;[exact AtCall|eapply called_run;exact Entry]).
destruct Entry as(xs&_&D&_).
assert(Fn:FLOOKUP Yi(strlit "destroy_storage")=Some([(strlit "addr",One)],(Yh guestFn_destroy_storage,One)))by(vm_compute;reflexivity).
pose proof(Yak s _ _ _ _ _ _ _ _(proj1 Ms)Fn D)as ->.
pose proof(Destroy _ _ _ Child CallRun(Y7B s(set_locals ps(dec_clock s))_ _ _ eq_refl Live))as La.
pose proof(Y7B last u _ _ _ Frame La)as Lu.
assert(AtU:reached root start YdU6 u)by(eapply reached_child;[exact Site|apply seq_right_run;exact Invoke]).
destruct(Yff _ _ _ _ _ _ _ _ _ _ AtU Tail)as(vs&pc&ls&rt&ret&z&fin&A&Lk&Enter&Look&Next&Rest&End&_).
assert(Fn2:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
pose proof(Yak u _ _ _ _ _ _ _ _(YJ _ _(proj1 M)_ _ AtU)Fn2 Lk)as ->.
pose proof(Lookup _ _ _ Enter Look(Y7B u(set_locals ls(dec_clock u))_ _ _ eq_refl Lu))as Lz.
pose proof Lz as(hp&H&Hi&_).
lazymatch type of Rest with evaluate(_,?st)=_=>set(b:=st)in*end.
destruct(YaE Y02 YdU8 b fin rv eq_refl Rest)as(c&Copy&Writes).
pose proof(path_mapped _ _ _ _ M Next)as Mb.
destruct(YdU0 b c hp Mb H Hi Copy)as(Ac&Range& (G&W)).
assert(AtC:reached root start YdU8 c)by(eapply reached_child;[exact Next|apply seq_right_run;exact Copy]).
destruct(YaE(Store(increment(strlit "a")(n2w 0))(Const(n2w 0)))YdU9 c fin rv eq_refl Writes)as(d&Zero&More).
pose proof(w2n_lt(Yab hp(n2w 56)))as Limit.
destruct(YjIC c d hp 0 _(path_mapped _ _ _ _ M AtC)Ac ltac:(lia)Zero)as(Gd&Ad&Wd).
assert(AtD:reached root start YdU9 d)by(eapply reached_child;[exact AtC|apply seq_right_run;exact Zero]).
destruct(YaE(Store(increment(strlit "a")(n2w 48))(Var Global(strlit "empty_code_hash")))YxN d fin rv eq_refl More)as(mid&Hash&After).
destruct(YjIC d mid hp 48 _(path_mapped _ _ _ _ M AtD)Ad ltac:(lia)Hash)as(Gm&_&Wm).
assert(At:reached root start YxN mid)by(eapply reached_child;[exact AtD|apply seq_right_run;exact Hash]).
destruct(evaluate_invariants _ _ _ _ Copy)as(Dc&_&Bc&_).
destruct(evaluate_invariants _ _ _ _ Zero)as(Dd&_&Bd&_).
destruct(evaluate_invariants _ _ _ _ Hash)as(Dm&_&Bm&_).
assert(Ready:L mid).
{ refine(YjI9 b mid tx outer src hp(Yab hp(n2w 56)) (Y7B z b _ _ _ eq_refl Lz)H _ ltac:(lia)_(eq_trans Dm(eq_trans Dd Dc)) (eq_trans Bm(eq_trans Bd Bc))_).
- unfold Yn;rewrite Gm,Gd,G,FLOOKUP_UPDATE;reflexivity.
- rewrite Gm,Gd,G,FLOOKUP_UPDATE;reflexivity.
- intros x B;exact(eq_trans(Wm x B)(eq_trans(Wd x B)(W x B))). }
exact(Y7B fin t _ _ _ End(YjIA root start tx outer src M Commit mid fin rv At Ready After)).
Qed.
End Live.
End Qcs0.
Module Qcs1.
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
Import QT QaP QQ Qaf QJ Qab QN.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation credit_body:=(Yh guestFn_create_ether).
Local Abbreviation lookup_body:=(Yh guestFn_get_account).
Local Abbreviation commit_body:=(Yh guestFn_modify_state_commit).
Import HostMemory.
Import Qage QN.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qcaj Qcm7 QkD QDK.
Import Qagf QVP Qcrb Qas.
Import Parameters.
Import Qcry Qcs0 Qcrz Q3s QeX Qax Qbc Qaj.
Local Abbreviation clear_body:=(Yh guestFn_clear_account_preserving_balance).
Definition YjIE(leaf:prog 64->bool)root(p:prog 64):=leaf p&&bool_decide(List.In p(invariant_sites leaf root)).
Lemma YjIF leaf root allow p:checked_frame_control leaf allow p=true -> (forall q,List.In q(invariant_sites leaf p) ->List.In q(invariant_sites leaf root)) ->checked_frame_control(YjIE leaf root)allow p=true.
Proof.
induction p;cbn[checked_frame_control invariant_sites];intros Check Sub;lazymatch type of Check with context[if leaf ?q then _ else _] =>unfold YjIE at 1;destruct(leaf q)eqn:L; [assert(H:bool_decide(List.In q(invariant_sites leaf root))=true)by(apply bool_decide_spec;apply Sub;left;reflexivity);rewrite H;reflexivity|]end;cbn[andb];try exact Check;try discriminate Check.
all:try solve[apply IHp;assumption].
all:apply Bool.andb_true_iff in Check as[A B];apply Bool.andb_true_iff;split.
all:try assumption.
all:try solve[apply IHp;[assumption|intros;apply Sub;right;assumption]].
all:first[apply IHp1;[exact A|intros;apply Sub;apply in_or_app;left;assumption] |apply IHp2;[exact B|intros;apply Sub;apply in_or_app;right;assumption]].
Qed.
Definition YjIG:=YjIE YL5 Yb4.
Local Example receipt_normal_checked:checked_frame_control YjIG receipt_callee Yb4=true.
Proof. apply YjIF;[vm_compute;reflexivity|auto]. Qed.
Lemma YjIH(s t:S)ret:code s=Yi ->evaluate(Yh guestFn_udiv_small5,s)=(Some(panSem.Return ret),t) ->Yx t=Yx s.
Proof.
intros C E;pose proof E as Run.
destruct(Ybc _ _ _ _ _ _ _ _ E)as(vs&pc&ls&rt&v&z&last&Args&L&_).
cbn[extra.OPT_MMAP eval]in Args.
destruct(FLOOKUP(locals s)(strlit "x"))as[x|]eqn:X;[|discriminate].
injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "udiv")=Some([(strlit "a",One);(strlit "b",One)],(Yh guestFn_udiv,One)))by(vm_compute;reflexivity).
rewrite C in L.
unfold lookup_code in L.
rewrite Fn in L.
destruct(_&&_)%bool eqn:A in L;[clear L|discriminate L].
apply Bool.andb_true_iff in A as[_ Shape];apply bool_decide_spec in Shape.
inversion Shape as[|a b xs ys Eq Tail];subst a b xs ys.
destruct x as[[w]|fs|name fs];[exact(Yipc s t w ret C X Run)|discriminate Eq|discriminate Eq].
Qed.
Definition YjII(caller:S)tx outer src:=forall body,List.In body[Yh guestFn_destroy_storage;lookup_body;commit_body] ->YdU2 Yb4 caller body(YZz tx outer src)(YZz tx outer src).
Definition YjIJ(caller:S)tx outer src:=let L:=YZz tx outer src in(forall p,List.In p(invariant_sites YL5 Yb4) ->YdJT p=true ->YGQ Yb4 caller L p) /\ Yyg Yb4 caller L(fun f=>existsb(fun k=>bool_decide(f=k))(map strlit["lst_new";"encode_receipt";"lst_push"])).
Theorem YjIK(caller cut:S)tx outer src:mapped caller ->evaluate(Yb4,caller)=(None,cut) ->YjII caller tx outer src ->YjIJ caller tx outer src ->YZz tx outer src caller ->YZz tx outer src cut.
Proof.
intros M Run Steps(Stores&Others)Init.
set(P:=YZz tx outer src(F:=HostMemory.HostMemory)).
assert(Calls:Yyg Yb4 caller P receipt_callee).
{ intros f vs body ls rt Check Lookup u v value Visit Eval Inv.
pose proof(YJ _ _(proj1 M)_ _ Visit)as Cu.
pose proof(Y7B(Yj u)u _ _ _ eq_refl Inv)as I.
apply(Y7B v(Yj v)_ _ _ eq_refl).
unfold receipt_callee in Check;repeat rewrite Bool.orb_true_iff in Check;destruct Check as[R|[D|W]].
- destruct(evaluate_invariants _ _ _ _ Eval)as(Dom&_&Byte&_).
exact(YjI7 u v _ _ _(YdJR f R vs body ls rt Lookup u v _ Cu Eval)Dom Byte I).
- unfold YUD in D;apply bool_decide_spec in D;subst f.
assert(Fn:FLOOKUP Yi(strlit "udiv_small5")=Some([(strlit "x",One)],(Yh guestFn_udiv_small5,One)))by(vm_compute;reflexivity).
unfold lookup_code in Lookup;rewrite Fn in Lookup;destruct(_&&_)%bool in Lookup;[injection Lookup as<- _ _|discriminate Lookup].
destruct(evaluate_invariants _ _ _ _ Eval)as(Dom&_&Byte&_).
exact(YjI7 u v _ _ _(YjIH u v value Cu Eval)Dom Byte I).
- destruct(decide(f=strlit "create_ether"))as[->|N].
+assert(Fn:FLOOKUP Yi(strlit "create_ether")=Some([(strlit "addr",One);(strlit "amount",Comb[One;One;One;One])],(credit_body,One)))by(vm_compute;reflexivity).
unfold lookup_code in Lookup;rewrite Fn in Lookup;destruct(_&&_)%bool in Lookup;[injection Lookup as<- _ _|discriminate Lookup].
exact(YjIB _ _ tx outer src M(Steps _(or_intror(or_introl eq_refl))) (Steps _(or_intror(or_intror(or_introl eq_refl))))u v value Visit Eval I).
+destruct(decide(f=strlit "clear_account_preserving_balance"))as[->|K].
*assert(Fn:FLOOKUP Yi(strlit "clear_account_preserving_balance")=Some([(strlit "addr",One)],(clear_body,One)))by(vm_compute;reflexivity).
unfold lookup_code in Lookup;rewrite Fn in Lookup;destruct(_&&_)%bool in Lookup;[injection Lookup as<- _ _|discriminate Lookup].
exact(YjID _ _ tx outer src M(Steps _(or_intror(or_introl eq_refl))) (Steps _(or_intror(or_intror(or_introl eq_refl))))(Steps _(or_introl eq_refl))u v value Visit Eval I).
*apply(Y7B(Yj v)v _ _ _ eq_refl).
refine(Others f vs body ls rt _ Lookup u v value Visit Eval Inv).
unfold YdJU,receipt_writers in W.
apply existsb_exists in W as(k&Mem&Eq);apply bool_decide_spec in Eq;subst k.
apply existsb_exists;exists f;split;[cbn[List.map List.In]in*;intuition congruence|apply bool_decide_spec;reflexivity]. }
assert(Leaf:forall p,YjIG p=true ->YGQ Yb4 caller P p).
{ intros p Q;unfold YjIG,YjIE in Q;apply Bool.andb_true_iff in Q as(Q&Found).
apply bool_decide_spec in Found;unfold YL5 in Q;destruct(YdJT p)eqn:St in Q;[exact(Stores p Found St)|].
intros x y r Visit E _ I;change(arithmetic_read_only Y0q p=true)in Q.
destruct(evaluate_invariants _ _ _ _ E)as(D&_&B&_).
exact(YjI7(Yj x)(Yj y)_ _ _(YdD _ YdJR p Q x y r(YJ _ _(proj1 M)_ _ Visit)E)D B I). }
apply(Y7B(Yj cut)cut _ _ _ eq_refl).
exact(YNv Yb4 caller P(proj1 M)YjIG receipt_callee Calls Leaf Yb4 receipt_normal_checked caller cut None(reached_root _ _)Run Logic.I(Y7B caller(Yj caller)_ _ _ eq_refl Init)).
Qed.
End Qcs1.
Module Qcs2.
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
Import QT QaP QQ Qac QJ Qab QN Qae Qad.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation credit_body:=(Yh guestFn_create_ether).
Local Abbreviation lookup_body:=(Yh guestFn_get_account).
Local Abbreviation commit_body:=(Yh guestFn_modify_state_commit).
Import HostMemory.
Import Qage QN.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qcaj Qcm7 QkD QDK.
Import Qagf QVP Qcrb Qan Qas Qat Qaa.
Import Parameters.
Import Qcry Qcs0 Qcrz QYu QeX.
Local Abbreviation clear_body:=(Yh guestFn_clear_account_preserving_balance).
Import Qfj QIO Qcs1 Qcs QvZ Qau Qcy Qj1 QZ QaxG Qag Qyo Qan Qcv Qch Qfe Qav QbI QAP QVJ Qcr Qyy.
Definition directory_word(tx:word 64)outer(a:word 64):=a=(tx+n2w 32)%w \/exists b len,YV outer b len/\YC b len a.
Lemma YjIL(s:S)tx outer src hp:Yn s hp ->YZz tx outer src s ->w2n YG<=w2n tx ->w2n tx+72<=w2n(Yq outer) ->forall a,directory_word tx outer a ->w2n tx<=w2n a/\w2n a+8<=w2n hp.
Proof.
intros H(h&P&_&Fit&_&_&Row&_)Low First a[->|(b&len&Seg&C)].
- unfold Yn in H,P;rewrite H in P;injection P as<-;rewrite Yo by(pose proof(w2n_lt hp);lia);lia.
- unfold Yn in H,P;rewrite H in P;injection P as<-.
pose proof(Yjm s hp outer b len Row Seg).
pose proof(YeIh s hp outer(n2w 0) (w2n tx)Row ltac:(change(w2n(n2w 0:word 64))with 0;lia) (n2w 0) (w2n tx)b len(conj eq_refl eq_refl)Seg)as Apart.
unfold YC in C;unfold YU in Apart;change(w2n(n2w 0:word 64))with 0 in Apart;lia.
Qed.
Lemma YjIM(s t:S)tx outer src hp top:YZz tx outer src s ->Yn s hp ->Yn t top ->w2n hp<=w2n top<=w2n Yy ->FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") ->memaddrs t=memaddrs s ->be t=be s -> (forall a,directory_word tx outer a ->memory t a=memory s a) ->YZz tx outer src t.
Proof.
intros(h&P&_&Fit&Dir)H T(Le&Cap)G D B W.
unfold Yn in H,P;rewrite H in P;injection P as<-.
pose proof Dir as(Ts& (_&Field) &Row&_).
exists top;split;[exact T|split;[exact Cap|split;[lia|]]].
refine(YjGY s t tx(conj D(conj B _)) (eq_trans G Ts)_ hp top outer src H T Dir).
- split;[apply W;left;reflexivity|].
intros h1 r Ready F0 b len a Part C;rewrite Field in F0;injection F0 as E.
pose proof(Ya9 s hp h1 outer r(proj1 Row)Ready E)as Id;subst r.
apply W;right;exists b,len;auto.
- intros p q A Z;unfold Yn in A,Z,T;rewrite H in A;rewrite T in Z;injection A as<-;injection Z as<-;exact Le.
Qed.
Definition directory_store_clear(caller:S)tx outer:=forall a e s,List.In(panLang.Store a e)(invariant_sites YL5 Yb4) ->reached Yb4 caller(panLang.Store a e)s ->forall dst v,eval s a=Some(ValWord dst) ->eval s e=Some v ->forall c,directory_word tx outer c ->misses_words c dst(flatten v).
Lemma YjIN(caller:S)tx outer src:directory_store_clear caller tx outer ->forall p,List.In p(invariant_sites YL5 Yb4) ->YdJT p=true ->YGQ Yb4 caller(YZz tx outer src)p.
Proof.
intros Clear p Site Store s t r At E N I.
destruct p;try discriminate Store.
pose proof(Y7B(Yj s)s _ _ _ eq_refl I)as Live.
pose proof Live as(h&H&Hi&_).
assert(Word:forall c,directory_word tx outer c ->memory t c=memory s c/\globals t=globals s).
{ intros c C;refine(QvZ.store_keeps s t _ _ _ c E _);intros dst v A V;exact(Clear _ _ s Site At dst v A V c C). }
pose proof(proj2(Word _(or_introl eq_refl)))as G.
destruct(evaluate_invariants _ _ _ _ E)as(D&_&B&_).
apply(Y7B t(Yj t)_ _ _ eq_refl).
refine(YjIM s t tx outer src h h Live H _ ltac:(lia)_ D B(fun c C=>proj1(Word c C))).
- unfold Yn;now rewrite G.
- now rewrite G.
Qed.
Local Example directory_allocators:forallb(fun p=>check_marks[]p&&Yg5 p&&excludes_site YmI YmR p&&keeps_key(strlit "ts")YBj p) [Yh guestFn_lst_new;Yh guestFn_encode_receipt;Yh guestFn_lst_push]=true.
Proof. vm_compute;reflexivity. Qed.
Definition directory_push_header(caller:S)(tx:word 64):=forall s,reached Yb4 caller(Yh guestFn_lst_push)s ->exists l data n cap,FLOOKUP(locals s)(strlit "l")=Some(ValWord l) /\ FLOOKUP(locals s)(strlit "esz")=Some(ValWord(n2w 8)) /\ Yl s l 0=panSem.Word data/\Yl s l 8=panSem.Word n/\Yl s l 16=panSem.Word cap/\ w2n l+24<=w2n tx/\w2n n<=w2n cap/\w2n cap<=w2n Yy.
Theorem YjIO(caller:S)tx outer src:mapped caller ->Yb6 caller Yc1 Yc0 YG ->w2n YG<=w2n tx ->w2n tx+72<=w2n(Yq outer) ->directory_store_clear caller tx outer ->directory_push_header caller tx ->YjIJ caller tx outer src.
Proof.
intros M Scratch Low First Stores Header;split;[exact(YjIN caller tx outer src Stores)|].
intros f vs body ls rt Check Lookup u v value Visit Eval Inv.
pose proof(path_mapped _ _ _ _ M Visit)as Mu.
pose proof(Y7B(Yj u)u _ _ _ eq_refl Inv)as I.
pose proof I as(hp&H&Hi&_).
assert(Kind:List.In body[Yh guestFn_lst_new;Yh guestFn_encode_receipt;Yh guestFn_lst_push]).
{ apply existsb_exists in Check as(k&Mem&Eq);apply bool_decide_spec in Eq;subst k.
cbn[List.map List.In]in Mem;destruct Mem as[<-|[<-|[<-|[]]]].
- assert(Fn:FLOOKUP Yi(strlit "lst_new")=Some([(strlit "esz",One);(strlit "cap",One)],(Yh guestFn_lst_new,One)))by(vm_compute;reflexivity).
unfold lookup_code in Lookup;rewrite Fn in Lookup;destruct(_&&_)%bool in Lookup;[injection Lookup as<- _ _|discriminate Lookup];left;reflexivity.
- assert(Fn:FLOOKUP Yi(strlit "encode_receipt")=Some([(strlit "tx_type",One);(strlit "succeeded",One);(strlit "cumulative_gas",One);(strlit "logs",One)],(Yh guestFn_encode_receipt,Comb[One;One])))by(vm_compute;reflexivity).
unfold lookup_code in Lookup;rewrite Fn in Lookup;destruct(_&&_)%bool in Lookup;[injection Lookup as<- _ _|discriminate Lookup];right;left;reflexivity.
- assert(Fn:FLOOKUP Yi(strlit "lst_push")=Some([(strlit "l",One);(strlit "esz",One)],(Yh guestFn_lst_push,One)))by(vm_compute;reflexivity).
unfold lookup_code in Lookup;rewrite Fn in Lookup;destruct(_&&_)%bool in Lookup;[injection Lookup as<- _ _|discriminate Lookup];right;right;left;reflexivity. }
pose proof directory_allocators as Safe;apply forallb_forall with(x:=body)in Safe;[|exact Kind].
repeat rewrite Bool.andb_true_iff in Safe;destruct Safe as(((Marks&Pure) &No) &Pres).
destruct(Yh2 body u v(w2n hp)value(proj1 Mu)Marks Pure No(ex_intro _ hp(conj H(conj(N.le_refl _)Hi)))Eval)as(top&Pt&Le&Limit).
destruct(evaluate_invariants _ _ _ _ Eval)as(D&_&B&_).
apply(Y7B v(Yj v)_ _ _ eq_refl).
refine(YjIM u v tx outer src hp top I H Pt(conj Le Limit) (Yap _ _(proj1 message_transaction_pointer) (body,u)(proj1 Mu)Pres _ _ Eval)D B _).
intros a W;destruct(YjIL u tx outer src hp H I Low First a W)as(Lo&End).
destruct Kind as[<-|[<-|[<-|[]]]].
- exact(YdJY u v hp _ a Mu H Hi End Eval).
- exact(YdV1 u v hp _ _ _ _ Mu H Hi(YdVK caller M u Visit Scratch)Eval a ltac:(lia)End).
- destruct(Header u Visit)as(l&data&n&cap&L&Size&A&N&C&Bound&Count&Fit).
refine(YfBX u v l(n2w 8)data n cap hp a value(proj1 Mu)L Size A N C _ Count _ H Hi End ltac:(right;lia)Eval).
+pose proof(w2n_lt tx);lia.
+change(w2n Yy)with 2952790016 in Fit;change(w2n(n2w 8:word 64))with 8.
change(dimword 64)with 18446744073709551616;lia.
Qed.
End Qcs2.
Module Q3i.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QdB Qb2 QkK Qel Qeu QoN Qq7 QJ Qae Qaa Qab QQ QT Qad.
Open Scope N_scope.
Import Qat QZ Qcc.
Import Qiz.
Import Q2t QbO Qa8 Qau Qpv QaT Qbh Qbl QeN Qb2 Qay Q2B QBs.
Definition YjIP {F}(s:state 64 F)(hp bs arr:word 64)cell directory parts records zones keybuf floor:=YcW s hp directory parts records zones/\ Y5h s hp bs parts records zones/\ Yw3 directory records zones floor/\w2n arr+128<=floor<=w2n hp/\ FLOOKUP(globals s)(strlit "bal_key_buf")=Some(ValWord keybuf) /\ w2n(YD bs)+64<=w2n arr+128/\ YcL parts records zones bs 80/\ YcL parts records zones cell 8/\ YcL parts records zones keybuf 64/\ YcL parts records zones(YD bs)52.
Theorem YjIQ {F}(s t:state 64 F)bo arr pl rows n bs cell hp top directory parts records zones keybuf floor:mapped s ->Yn s hp ->Yn t top ->w2n hp<=w2n top<=w2n Yy ->memaddrs t=memaddrs s ->be t=be s -> (forall off,off=48 \/off=56 ->memory t(pl+n2w off)%w=memory s(pl+n2w off)%w) -> (forall off,off=56 \/off=64 ->memory t(bo+n2w off)%w=memory s(bo+n2w off)%w) -> (forall a,YC bs 80 a ->memory t a=memory s a) -> (forall log buf items,Yd6 s hp(YEp bs pl rows n log bo arr buf)items ->List.Forall2(YaV s bs)(block_rows++[YaJ])items ->forall q,List.In q items ->YaD s hp q ->forall b len,YV q b len ->forall a,YC b len a ->memory t a=memory s a) -> (forall q,FLOOKUP(globals s)(Yag false)=Some(ValWord(Yq q)) ->YaD s hp q ->forall b len,YV q b len ->forall a,YC b len a ->memory t a=memory s a) -> (forall tab,Yl s bs 72=Word tab ->forall a,YaD s hp(Ynm tab a) ->forall b len,YV(Ynm tab a)b len ->forall x,YC b len x ->memory t x=memory s x) ->YjIP s hp bs arr cell directory parts records zones keybuf floor -> (forall b len,YeK s hp directory parts records zones b len ->forall a,YC b len a ->memory t a=memory s a) -> (forall k,List.In k Yhh ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->YbT s bo arr pl rows n bs cell ->YbT t bo arr pl rows n bs cell.
Proof.
intros M H Top Span D B PayloadWord OutputWord Header Peer Builder ReadTab(Dir&Views&Address&Floor&Buf&KeyEnd&Block&Cell&Buffer&KeyReg)DirWords Keys(Payload& (idx&Journal) &Index&_).
destruct Journal as(h&key&log&hdr&tab&Old&Sk&J&Capacity&Low&Before&End&Gap&Out&Read).
unfold Yn in Old;rewrite H in Old;injection Old as<-.
destruct Payload as(Bs&PlLow&PlEnd&RLo&REnd&Rows&N).
pose proof Read as(Name&_&_&Head&TabEnd&_);rewrite Bs in Name;injection Name as<-.
assert(Names:forall k,List.In k Yhh ->FLOOKUP(globals t)k=FLOOKUP(globals s)k)by exact Keys.
Ltac key_eq K:=apply K;unfold Yhh;cbn[List.In];tauto.
destruct(Yedp s t bs pl rows n bo arr hp top H Top(proj1 Span)ltac:(lia)D B Header Peer Builder ltac:(key_eq Names)ltac:(key_eq Names)ltac:(key_eq Names)Index)as(NewIndex&Transport).
split.
- split;[rewrite Keys by(unfold Yhh;cbn[List.In];tauto);exact Bs|].
split;[exact PlLow|split;[exact PlEnd|split;[exact RLo|split;[exact REnd|]]]].
split;unfold Yl;rewrite PayloadWord by auto;assumption.
- split;[|split;[exact NewIndex|]].
+exists idx,top,key,log,bs,tab;split;[exact Top|].
repeat first[split;[rewrite Keys by(unfold Yhh;cbn[List.In];tauto);assumption|]|split;[assumption|]].
split.
*destruct Out as(Bo&Width& (q&Ptr&Fit&Lim) &Fields);rewrite H in Ptr;injection Ptr as<-.
split;[rewrite Keys by(unfold Yhh;cbn[List.In];tauto);exact Bo|split;[exact Width|split;[exists top;split;[exact Top|lia]|]]].
intros off v In;destruct(Fields off v In)as(Sz&Dom&Value).
assert(Small:off+8<=72)by(destruct In as[[= <- _]|[[= <- _]|[]]];lia).
split;[exact Sz|split;[now rewrite D|]];unfold Yl;rewrite OutputWord;[exact Value|destruct In as[[=E _]|[[=E _]|[]]];lia].
*apply(Yedr s t hp top bs tab _ Read(proj1 Span)ltac:(key_eq Names)D B).
-- apply Header;unfold YC;rewrite Yo by(pose proof(w2n_lt hp);lia);lia.
-- apply ReadTab;exact(proj2(proj1(proj2 Read))).
+exists top,directory,parts,records,zones,keybuf,floor;split.
*refine(Yp8 s t hp top directory parts parts records zones Dir M D B Top(proj1 Span)(or_introl eq_refl)_ _).
-- key_eq Names.
-- exact DirWords.
*split;[exact(Transport parts records zones Views)|split;[exact Address|split;[lia|]]].
split;[rewrite Keys by(unfold Yhh;cbn[List.In];tauto);exact Buf|auto].
Qed.
End Q3i.
Module QzH.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QdB Qb2 Qel Qq7 QJ Qae Qaa Qab QQ QN QT.
Open Scope N_scope.
Import Qat QZ Qcc.
Import Qiz.
Import QbO Qa8 Qau Qpv QaT Qbh Qbl QeN Qb2 Q2B QbC QcA Qcy QBs QGi Q3i.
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
Import QeL QJ SiteTracker QQ QN QT Qae.
Import QZ Qaa QbY Qc7 Qgn QaM Qab QXc.
Import QaZ QGi QaP.
Import QY1 ProtectedGlobal Qcc.
Import HostMemory.
Import Q15 Q3u Qat Qau QBs QDo Q3h QqE QpM.
Local Opaque evaluate guestAst Yi.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
  Definition outside_regions(V:word 64->N->Prop)(hp a:word 64):=w2n a+8<=w2n hp/\forall b len,V b len ->w2n a+8<=w2n b \/w2n b+len<=w2n a.
Definition YEb {F}(s:state 64 F)hp bs(bo arr cell:word 64)(V:word 64->N->Prop):= (forall b len,V b len ->w2n bo+88<=w2n b) /\ YuN s bs(fun items=>forall r,List.In r items ->Yav V r) /\ (forall r,FLOOKUP(globals s)(Yag false)=Some(ValWord(Yq r)) ->YaD s hp r ->Yav V r) /\ exists dir parts records zones buf floor,YjIP s hp bs arr cell dir parts records zones buf floor/\ forall b len,V b len ->YcL parts records zones b len.
Lemma YjIR(parts:word 64->N->Prop)p k c l:YxO parts p k ->(forall b n,parts b n ->YU b n c l) ->YU c l p k.
Proof. intros(b&n&Pb&Lo&Hi)Sep;specialize(Sep b n Pb);unfold YU in*;lia. Qed.
Lemma YjIS {F}(s:state 64 F)hp dir parts records zones b len q n:YcW s hp dir parts records zones ->YeK s hp dir parts records zones b len ->YcL parts records zones q n ->YU b len q n.
Proof.
intros Cat J(Cover&Rec&Zone).
destruct J as[J|[(Rr& ->)|(ad&kind&Rr&Slot& ->)]].
- destruct J as(ks&ns&ord&pos&cap&_&_&_&_&Sep&Seg).
refine(YjIR parts q n b len Cover _).
intros c l I;destruct(Sep c l I)as(A&B&C&D).
destruct Seg as[(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]];assumption.
- exact(Rec b Rr).
- destruct(catalog_lists _ _ _ _ _(proj2(proj2(proj2(proj2(proj2 Cat)))))ad Rr kind)as(l&d&j&c&A&_&_&_&_&_&_&_& (u&sz&I&Lu&Hu) &_).
rewrite A in Slot;injection Slot as ->.
pose proof(Zone ad kind u sz Rr I);unfold YU in*;lia.
Qed.
Lemma contained_outside(V:word 64->N->Prop)hp b len a: (forall p k,V p k ->YU p k b len) ->YC b len a ->w2n a+8<=w2n hp ->outside_regions V hp a.
Proof.
intros Sep I Low;split;[exact Low|intros p k P;specialize(Sep p k P)].
unfold YU in Sep;unfold YC in I;lia.
Qed.
Theorem YjIT {F}(s:state 64 F)hp bs pl rows n bo arr cell V:mapped s ->Yn s hp ->YbT s bo arr pl rows n bs cell ->w2n bs+80<=w2n bo ->YEb s hp bs bo arr cell V ->Yhpv s hp bs pl rows n bo arr cell(outside_regions V hp).
Proof.
intros M H C Order(Low&Rows&Index&dir&parts&records&zones&buf&floor&W&Protect).
pose proof W as(Dir&Views&Addr&Range&_).
pose proof(Yedu s hp bs pl rows n bo arr cell H C)as Below.
pose proof C as((_&_&P&_) & (idx&h&key&log&hdr&tab&Old&_&_&_&_&_&_&End&_) &Idx&_).
assert(BoFit:w2n bo+88<dimword 64)by(pose proof(w2n_lt arr);lia).
assert(PlFit:w2n pl+64<dimword 64)by lia.
assert(Early:forall a,w2n a+8<=w2n bo+88 ->w2n a+8<=w2n hp ->outside_regions V hp a).
{ intros a U B;split;[exact B|intros b len R;left;pose proof(Low b len R);lia]. }
assert(Out:forall off,off=56 \/off=64 ->outside_regions V hp(bo+n2w off)%w).
{ intros off O;apply Early;[destruct O as[->| ->];rewrite Yo by lia;lia|apply Below;now apply read_output]. }
assert(Member:forall log buf0 items,Yd6 s hp(YEp bs pl rows n log bo arr buf0)items ->List.Forall2(YaV s bs)(block_rows++[YaJ])items ->forall q,List.In q items ->YaD s hp q ->forall b len,YV q b len ->forall a,YC b len a ->outside_regions V hp a).
{ intros log0 buf0 items Group R q In Ready b len Sg a I.
apply(contained_outside V hp b len a);[|exact I|].
- intros p k In0;exact(Rows hp items R(fun item It=>proj1(proj1 Group item It))q In p k b len In0 Sg).
- apply Below;eapply read_table;[exact Ready|exact Sg|exact I|left;eauto 7]. }
split;[intros a(Bound&_);exact Bound|split;[apply Out;auto|]].
intros t top T Grow D Byte Keep Keys.
apply(YjIQ s t bo arr pl rows n bs cell hp top dir parts records zones buf floor M H T Grow D Byte).
- intros off O;apply Keep;apply Early;[destruct O as[->| ->];rewrite Yo by lia;lia|apply Below;now apply read_payload].
- intros;apply Keep;auto.
- intros a I;apply Keep;apply Early;[unfold YC in I;lia|apply Below;now apply read_block].
- intros;apply Keep;eapply Member;eassumption.
- intros q Name Ready b len Sg a I;apply Keep;apply(contained_outside V hp b len a);[|exact I|].
+intros p k In0;exact(Index q Name Ready p k b len In0 Sg).
+apply Below;eapply read_table;[exact Ready|exact Sg|exact I|right;now left].
- intros tab0 Slot arrays Ready b len Sg a I.
destruct Idx as(h1&log1&buf0&items&r&Old1&_&_&_&_&_&R&Group&_).
unfold Yn in Old1;rewrite H in Old1;injection Old1 as<-.
destruct(Ybq s bs _ items YaJ R ltac:(apply in_or_app;right;now left))as(pre&peer&post&Formula& (Cell&Width&Stride)).
assert(In:List.In peer items)by(rewrite Formula;apply in_or_app;right;now left).
assert(PE:YaD s hp peer)by exact(proj1(proj1 Group peer In)).
assert(A:Yq peer=tab0).
{ destruct Cell as(_&X);change(Yl s bs 72=Word(Yq peer))in X;congruence. }
assert(E:Ynm tab0 arrays=peer)by(apply(Ya9 s hp hp _ _(YaQ s hp _ Ready)(YaQ s hp peer PE));exact(eq_sym A)).
rewrite E in Sg;apply Keep;exact(Member log1 buf0 items Group R peer In PE b len Sg a I).
- exact W.
- intros b len Piece a I;apply Keep;apply(contained_outside V hp b len a);[|exact I|].
+intros p k In0;pose proof(YjIS s hp dir parts records zones b len p k Dir Piece(Protect p k In0));unfold YU in*;lia.
+pose proof(Yn1 s hp dir parts records zones Dir b len Piece);unfold YC in I;lia.
- exact Keys.
- exact C.
Qed.
End QzH.
Module Qwr.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QdB Qq7 QJ Qae Qaa Qab QQ QN QT Qac Qad.
Open Scope N_scope.
Import Qat Qcc.
Import Qiz.
Import QbO Qa8 Qau QaT Q2B QBs Q3i Qgi.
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
Import QeL QJ SiteTracker QQ QN QT Qad Qae.
Import Qaa QbY Qac Qc7 Qgn QaM Qab QXc.
Import Qgi.
Import QaL QaZ QQz QaP QZy Qkp.
Import QOS QY1 QD3 ProtectedGlobal Qcc.
Import HostMemory.
Import Q15 Q3u Qat Qau QeJ Qct QBs QDo Q3h QD3.
Local Opaque evaluate guestAst Yi.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QzH.
  Definition Yh6(raw rdata:word 64)(rcap:N)(stable sdata:word 64)(scap:N)(b:word 64)(len:N):= (b=raw/\len=24) \/(b=rdata/\len=8*rcap) \/(b=stable/\len=24) \/(b=sdata/\len=8*scap).
Definition YHK(s:S)(l data:word 64)(count cap:N)(hp:word 64):=Yfa s l data count cap/\0<cap/\count<=cap/\w2n l+24<=w2n data/\ w2n data+8*cap<=w2n hp<=w2n Yy.
  Definition YRs(s:S)(hp arr:word 64)(V:word 64->N->Prop):=forall world item,Yb0 s hp world item ->forall b len,YV item b len ->w2n arr+128<=w2n b ->forall p k,V p k ->YU p k b len.
Definition YjIU(s:S)bo arr pl rows n bs:=exists c raw rdata rn rcap stable sdata sn scap hp,let V:=Yh6 raw rdata rcap stable sdata scap in Yn s hp/\YbT s bo arr pl rows n bs c/\ Yao s bo 40 raw/\Yao s bo 72 stable/\ YHK s raw rdata rn rcap hp/\YHK s stable sdata sn scap hp/\ YU raw 24 stable 24/\YU rdata(8*rcap)stable 24/\ YEb s hp bs bo arr c V/\YRs s hp arr V.
Lemma YjIV(V:word 64->N->Prop)hp a(l data:word 64)cap:outside_regions V hp a ->V l 24 ->V data(8*cap) ->w2n a+8<=w2n hp/\(w2n a+8<=w2n l \/w2n l+24<=w2n a) /\(w2n a+8<=w2n data \/w2n data+8*cap<=w2n a).
Proof. intros(B&Out)L D;split;[exact B|split;apply Out;assumption]. Qed.
Theorem YjIW(s:S)bo arr pl rows n bs:mapped s ->w2n bs+80<=w2n bo ->YjIU s bo arr pl rows n bs ->exists c raw stable read hp,Yhq1 s bo arr pl rows n bs c raw stable read/\ Yn s hp/\forall a,Yiw5 s hp bs pl rows n bo arr a ->read a.
Proof.
intros M Order(c&raw&rdata&rn&rcap&stable&sdata&sn&scap&hp&H&C&SlotR&SlotS&FitR&FitS&Heads&Tail&Reg&Cache).
set(V:=Yh6 raw rdata rcap stable sdata scap)in*.
pose proof C as(_& (idx&h&key&log&hdr&tab&Old&_&_&_&_&_&_&End&Out&_) &_).
unfold Yn in Old;rewrite H in Old;injection Old as<-.
assert(BoFit:w2n bo+88<dimword 64)by(pose proof(w2n_lt arr);lia).
destruct Out as(Bo&_& (q&Ptr&BoHp&_) &_).
unfold Yn in Ptr;rewrite H in Ptr;injection Ptr as<-.
pose proof Reg as(Low&Rows&_).
assert(Early:forall a,w2n a+8<=w2n bo+88 ->outside_regions V hp a).
{ intros a U;split;[lia|intros b len R;left;pose proof(Low b len R);lia]. }
assert(Rh:V raw 24)by(left;auto).
assert(Rd:V rdata(8*rcap))by(right;left;auto).
assert(Sh:V stable 24)by(right;right;left;auto).
assert(Sd:V sdata(8*scap))by(right;right;right;auto).
destruct FitR as(Wr&Pr&Nr&Lr&Er&Limit).
destruct FitS as(Ws&Ps&Ns&Ls&Es&_).
exists c,raw,stable,(outside_regions V hp),hp;split;[|split;[exact H|]].
- split;[|split;[exact SlotS|split]].
+split;[exact Bo|split;[exact SlotR|split;[apply Early;rewrite Yo by lia;lia|split]]].
*exists hp,rdata,rn,rcap;repeat(split;[first[assumption|split;assumption]|]).
intros a R;exact(YjIV V hp a raw rdata rcap R Rh Rd).
*exists hp;split;[exact H|exact(YjIT s hp bs pl rows n bo arr c V M H C Order Reg)].
+exists hp,rdata,rn,rcap;repeat(split;[first[assumption|split;assumption]|]).
pose proof(Low _ _ Rh);pose proof(Low _ _ Rd).
intros a[->|[->|(off&In& ->)]];try(rewrite Yo by lia;repeat split;lia).
unfold YU in Heads,Tail.
destruct In as[<-|[<-|[<-|[]]]];rewrite Yo by(pose proof(w2n_lt sdata);lia);repeat split;lia.
+exists hp,sdata,sn,scap;repeat(split;[first[assumption|split;assumption]|]).
intros a R;exact(YjIV V hp a stable sdata scap R Sh Sd).
- intros a[R|[R|(world&item&b&len&Live&Seg&High&Word)]].
+destruct R as[a Word|log0 buf items tab0 b len a Group Bind I Seg Word].
*apply Early;unfold YC in Word;lia.
*pose proof(Ydo s hp tab0 b len(proj1(proj1 Group tab0 I))Seg)as Span.
apply(contained_outside V hp b len a);[|exact Word|unfold YC in Word;lia].
intros p k In0;exact(Rows hp items Bind(fun item It=>proj1(proj1 Group item It))tab0 I p k b len In0 Seg).
+apply Early;lia.
+pose proof(Ydo s hp item b len(proj2(proj2(proj2(proj2 Live))))Seg)as Span.
apply(contained_outside V hp b len a);[|exact Word|unfold YC in Word;lia].
intros p k In0;exact(Cache world item Live b len Seg High p k In0).
Qed.
Theorem YjIX(start caller:S)bo arr pl rows n bs:mapped caller ->w2n bs+80<=w2n bo -> (forall s,caller_path YtS(Seq YtC Yhq9)s(YeiG false)caller ->YdS start s bs arr ->YjIU s bo arr pl rows n bs) ->Yiw9 start caller bo arr pl rows n bs.
Proof.
intros M Order Each s Path Live.
exact(YjIW s bo arr pl rows n bs(path_mapped _ _ _ _ M(cut_path_reaches _ _ _ _ _ Path))Order(Each s Path Live)).
Qed.
End Qwr.
Module QEX.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import Parameters.
Import QcD QT Qan Qum Qmf Qq7 QQ Qc4 QJ QN Qau QG Qae.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation sysbody:=(Yh guestFn_process_unchecked_system_transaction).
Import HostMemory.
Import Qs9.
Import QaL Qau Qa8 Qat QaP QaM QJ Qab QQ Qak Qxb Qiz.
Import QzM.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import SourceSemantics.
Import QaM QQ QbM QJ QN QG Qak Q1f.
Open Scope N_scope.
Import Qtu Qb2.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QU8 QC9 QO2 QnI QqU QlL Qms Qsg QcD QrT QzX QsN QeD Qoy.
  Import Qwr QzH QaL QUU.
  Definition YRr(s:state 64 HostMemory.HostMemory)(bo raw rdata:word 64)(rn rcap:N)(stable sdata:word 64)(sn scap:N):=exists hp,Yn s hp/\Yao s bo 40 raw/\Yao s bo 72 stable/\ YHK s raw rdata rn rcap hp/\YHK s stable sdata sn scap hp.
Definition YpZ(s:state 64 HostMemory.HostMemory)(bo b:word 64)(len:N):=exists raw rdata rn rcap stable sdata sn scap,YRr s bo raw rdata rn rcap stable sdata sn scap/\Yh6 raw rdata rcap stable sdata scap b len.
  Definition YjIY(V P:word 64->N->Prop)(Inner:table_instance->Prop):=forall b len,P b len \/YIe Inner b len ->forall c k,V c k ->YU b len c k.
Import QLa Qciw QlL Qms QC9 Qcpd Qcy QcA Qcj8 Qcpf Q3P.
  Definition YjIZ(sys:state 64 HostMemory.HostMemory)(buf:word 64)registry regions(P:word 64->N->Prop):=YBx P buf 64/\ (forall top which ix,Yn sys top ->FLOOKUP(globals sys)(Yag which)=Some(ValWord(Yq ix)) ->YaD sys top ix ->forall c k,YV ix c k ->YBx P c k) /\ forall tx,Yn sys tx ->YiB sys(Yc2(Yc2(Yiso registry regions)tx)) /\ forall ix,FLOOKUP(globals sys)(Yag true)=Some(ValWord(Yq ix)) ->YaD sys tx ix ->Yau ix=60/\YiB sys(Yc2(Yc2(Yit9 ix)tx)).
Lemma YjIa(sys last prior:state 64 HostMemory.HostMemory)bs arr buf prev hp dir packet registry regions records zones X:YFT sys bs ->YixM sys bs arr prev last hp dir prior packet registry regions records zones X ->YixP last sys hp dir bs arr buf records zones X ->YjIZ sys buf registry regions(Yor last hp dir registry regions X).
Proof.
intros Header Saved Facts.
pose proof Saved as(ws&pl&msg&Group&Accounts&_).
pose proof Facts as(parts&Buf&Cover&_&_&_&_&Back&_&_&Storage).
assert(Avoid:forall c k,X c k ->YBx(Yor last hp dir registry regions X)c k).
{ intros c k I p n J.
destruct(Y8Y X prior last hp registry regions packet dir Group Accounts p n J)as(_&_&_&Away).
exact(Away c k I). }
split;[exact(Avoid buf 64 Buf)|split].
- intros top which ix H Name Ready c k Seg.
destruct which.
+destruct(Storage top H Header)as(st&K&_&Good&_&_&In).
assert(ix=st).
{ refine(Ya9 sys top top ix st(YaQ sys top ix Ready) (YaQ sys top st Good)_);rewrite Name in K;now injection K. }
subst st;exact(Avoid c k(In c k Seg)).
+destruct(Back top ix H Ready Name)as(h0&H0&A&G).
exact(Avoid c k(Cover h0 ix H0 A(or_intror G)c k Seg)).
- intros tx H;split.
{ exact(Yj7l last sys prior bs arr prev hp dir packet registry regions records zones X buf tx Saved Facts H). }
intros ix Name Ready.
destruct Facts as(ps&_&_&Pair&Free&D&Carry&Origin&Back2&Cat&_).
split.
+destruct(Storage tx H Header)as(st&K&Size&Good&_).
assert(ix=st).
{ refine(Ya9 sys tx tx ix st(YaQ sys tx ix Ready) (YaQ sys tx st Good)_);rewrite Name in K;now injection K. }
subst st;exact Size.
+exact(proj2(Yj7n last sys prior bs arr prev hp dir packet registry regions records zones X ps tx ix buf Saved D Pair Free Cat Carry Origin Back2 H Name Ready)).
Qed.
  Definition YjIb(sys:state 64 HostMemory.HostMemory)bo bs arr buf v prev Inner hp registry regions private:=YixW sys bs arr buf v prev Inner hp registry regions private/\ YjIY(YpZ sys bo)private Inner/\YjIZ sys buf registry regions private.
Definition YN1(sys:state 64 HostMemory.HostMemory)bo bs arr:=forall buf,FLOOKUP(globals sys)Ybw=Some(ValWord buf) ->exists v prev Inner hp registry regions private,YjIb sys bo bs arr buf v prev Inner hp registry regions private.
  Theorem YjIc(start sys:S)bo arr pl rows n bs cell:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Yaf sys ->YN1 sys bo bs arr ->count_state start sys bo arr pl rows n bs cell ->exists buf v prev inner hp registry regions private,YjIb sys bo bs arr buf v prev inner hp registry regions private/\ Yiv bs buf prev/\ YiB sys(Yc2(Yic sys)) /\ (forall tx,(forall h,Yn sys h ->w2n h<=w2n tx) ->forall packet,Yl7 bs arr tx packet prev).
Proof.
intros M B Root Sel(((Cat&Entry&Linked&Reads&Order) &Arch&Addr) &Count).
assert(Fresh:reached QG.entry_call start Qc4.fresh_tx_call sys).
{ change Yaf with(Seq Qc4.fresh_tx_call(Ydn false))in Root.
eapply reached_child;[exact Root|apply seq_left_run]. }
destruct(fresh_tx_site_heap start sys Qc4.fresh_tx_call M B eq_refl Fresh)as(top&Pt&_&Hi&Al).
destruct Cat as((_&Low&Before&_) &_& (h&log&buf&items&index&_&_&K&_) &_).
destruct(Sel buf K)as(v&prev&inner&hp&registry&regions&private& (Saved&Clear)).
pose proof Saved as(_&_&_&Live&_).
exists buf,v,prev,inner,hp,registry,regions,private.
refine(conj(conj Saved Clear)(conj(Order buf K v prev Live)(conj Reads _))).
intros tx Limit packet c k Seg.
destruct Entry as(h0&world&item&H& (Base&_) &Witness&_&Layout).
destruct Live as(h1&H1&_&_&_&Witness1).
pose proof(Yib2 sys h0 h1 world v item prev Witness Witness1)as E;subst item.
destruct(Layout c k Seg)as[Old|[New _]];[now left|right;left].
split;[exact New|].
refine(N.le_trans _ _ _ _(Limit h0 H)).
exact(proj2(proj2(YlJ sys h0 world prev(N.le_trans sourceBase(w2n YG)_ ltac:(vm_compute;discriminate)Base)Witness c k(or_intror Seg)))).
Qed.
End QEX.
Module QIw.
Import QUi Qcmm Qcin QLa Qcml Qcmn QnI Qms Qak Qac QC9 QT2 Qcmo Qfg QQ QNr QM7 Qu8 QcnN QcnO QL1 QsN Qc0 QtQ QXH QMg QlP.
Import HostMemory.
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
Import lemmas.
Import Parameters.
Import QaC Qcb Qb2 Qas Qfy QT QU QbU QDA QnO QJ Qab QqU Qer Qsg QQX QBv QRR Qvu QBB Qlt QN Qau QG Qxk QAN QbV Qae QdJ QFU QP0 QIS QJk QaW Qav QAF QaX Qb68.
Import extra.
Local Example output_unique_check:forallb(YaF Yim YZ9)(functions guestAst)=true/\ YeM(fun p=>negb(separated Yim YZ9 p))QG.entry_call=[].
Proof. vm_compute;split;reflexivity. Qed.
Import QYa Qnq Qln QWW QVZ QXX Qa8 QMJ Qag Qaf QdB QlT QwM QaQ QFr QWd QUZ QYs QaT QaK QYQ Qbi.
Open Scope N_scope.
  Local Opaque Yi guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QUU QO2 Qtu Qic Qfg Qsg QuC Qaya Qoy Qag Qbp QbF Qaf QaQ.
Local Definition merge_mark(p:prog 64):=match p with|panLang.Call _ f _=>bool_decide(f=strlit "incorporate_tx_into_block") |_=>false end.
Local Example fresh_no_merge:forallb(YaF merge_mark QuC.fresh_member)(functions guestAst)=true/\ excludes_site merge_mark QuC.fresh_member Qaya.fresh_tx_call=true.
Proof. vm_compute;split;reflexivity. Qed.
Lemma Y7C(start sys en:S)tx:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Yaf sys ->reached Yaf sys Yba en ->FLOOKUP(globals en)(strlit "ts")=Some(ValWord tx) ->Yn sys tx.
Proof.
intros M Base Root Route Ts.
pose proof(YJ _ _(proj1 M)_ _ Root)as C.
assert(After:exists mid,evaluate(Qaya.fresh_tx_call,sys)=(None,mid) /\ reached(Ydn false)mid Yba en).
{ destruct(Ya5 _ _ _ _ Route)as[(Bad&_)|(q&mid&Step&More)].
- discriminate Bad.
- destruct(QbF.seq_child_cases Qaya.fresh_tx_call(Ydn false)sys mid q Step)as[(-> & ->)|(-> &Run)].
+destruct fresh_no_merge as[Closed Safe].
pose proof(YaU _ _ Closed _ _ _ _ C Safe More)as Bad.
change(true=false)in Bad;discriminate Bad.
+exists mid;exact(conj Run More). }
destruct After as(mid&Run&More).
assert(Left:reached QG.entry_call start Qaya.fresh_tx_call sys).
{ change Yaf with(Seq Qaya.fresh_tx_call(Ydn false))in Root.
eapply reached_child;[exact Root|apply seq_left_run]. }
destruct(YeNR start sys mid M Base Left Run)as(base&stop&Heap&Name&_).
destruct edit_room_checks as(Closed&Safe&_).
pose proof(eq_trans(evaluate_code_invariant _ _ _ _ Run)C)as Cm.
pose proof(eq_trans(proj2(Yai _ _ Closed _ _ _ _ Cm Safe More))Name)as Same.
rewrite Ts in Same;injection Same as ->;exact Heap.
Qed.
Import Qcoh Qab QEX.
Definition YjId(sys en b:S)bs pl rows n bo arr:=forall buf v prev(Inner:table_instance->Prop)hp0 registry oldRegions private,YjIb sys bo bs arr buf v prev Inner hp0 registry oldRegions private ->exists tx log cell dir floor packet stop msg fence first tailfin initialX,let Q:=YIe Inner in let owns:=Yaj(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in w2n arr+128<=floor/\ YbG b msg/\ Yko en bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first/\ Ycd(Yixb sys dir)sys en/\ YlK tailfin en bs pl rows n bo arr tx log buf msg fence first packet stop/\ 96<=w2n stop-w2n packet/\ YpO(w2n packet+96)tailfin en bs pl rows n bo arr tx log buf msg fence first/\ Ycd private sys b/\ Y9L sys en packet/\ (forall p,FLOOKUP(globals sys)(Yag true)=Some(ValWord p) ->YRj sys b p) /\ Yb8 b tx/\named_storage_index_covered b initialX/\ Ydg b bs tx buf arr msg owns initialX/\ YdZ b bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns(fun hp parts records zones=>YYV(YBx private)initialX hp0 hp packet/\ Ylx registry oldRegions records zones/\ exists ix,FLOOKUP(globals b)(Yag true)=Some(ValWord(Yq ix)) /\ Yau ix=60/\Yrz b hp parts records zones ix) /\ w2n msg+176<=w2n packet/\ (forall c l,Q c l ->Y7 b bs tx msg fence first(fun p k=>owns p k \/(p=c/\k=l))) /\ account_snapshot sys b bs tx/\ Ycd Q sys b/\ FLOOKUP(globals sys)(strlit "ws")=Some(ValWord cell) /\ FLOOKUP(globals sys)(strlit "journal")=Some(ValWord log).
Import QaQ Qae Qbi QlT QaK Qau Qb2 QwM Qlt.
Lemma YjIe {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns(extra final:word 64 ->(word 64->N->Prop)->(word 64->Prop)->YzW->Prop): (forall hp parts records zones,extra hp parts records zones ->final hp parts records zones) ->Yj t=Yj s ->YdZ s bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns extra ->YdZ t bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns final.
Proof.
intros Transfer Frame[Tables(hp&parts&records&zones&old&fresh&index&H&Dir&B&T&Group&Strong&Sep&Name&Width&Start&Ready&Apart&Scratch&Safe&Floor&Bound&Regions& ((Packet&Heat) &More) &IX)].
assert(Move:forall h reg rs,Ydd s h reg rs ->Ydd t h reg rs).
{ intros h reg rs G;eapply Yly;[exact G|reflexivity|exact(f_equal(@memaddrs 64 F)Frame)|exact(f_equal(@be 64 F)Frame)|].
intros;exact(f_equal(fun z=>memory z _)Frame). }
split.
- destruct Tables as(h&os&fs&ws&Ptr&A&Max&Bs&TxBound&Fence&Msg&Top&BG&TG&O&R&W&Group0&Unique&Bounds).
exists h,os,fs,ws;do 15(split;[shelve|]). Unshelve. all:try assumption.
all:try exact(Move _ _ _ Group0).
all:match goal with|- ?Z=>let app:=eval pattern t in Z in lazymatch app with ?P _=>change(P(Yj t));rewrite Frame;assumption end end.
- exists hp,parts,records,zones,old,fresh,index;do 18(split;[shelve|]). Unshelve. all:try assumption.
all:try exact(Move _ _ _ Group).
all:try match goal with|- (_/\ YBY _ _ _ _ _ _) /\ _=>split;[|exact(Transfer _ _ _ _ More)]end.
all:try match goal with|- _/\ YBY _ _ _ _ _ _=>split;[exact Packet|eapply YeZ5;[exact Dir|split;[auto|split;intros;now left]|reflexivity|exact(f_equal(@memaddrs 64 F)Frame)|exact(f_equal(@be 64 F)Frame)|exact Heat|intros;exact(f_equal(fun z=>memory z _)Frame)]]end.
all:try exact(YuU s t hp dir parts records zones Frame Dir).
all:match goal with|- ?Z=>let app:=eval pattern t in Z in lazymatch app with ?P _=>change(P(Yj t));rewrite Frame;assumption end end.
Qed.
Import QKR.
Lemma YjIf(sys en b:S)bs pl rows n bo arr:Yj b=Yj en ->YjId sys en en bs pl rows n bo arr ->YjId sys en b bs pl rows n bo arr.
Proof.
intros Frame Work buf v prev Inner hp0 registry oldRegions private Archive.
destruct(Work buf v prev Inner hp0 registry oldRegions private Archive)as(tx&log&name&dir&floor&packet&stop&msg&fence&first&tailfin&initialX&ArrFloor&Warm&Owner&DirKeep&SourcePub&Size&Iterator&PrivateKeep&Motion&Header&Name&Index&Workspace&Input&FitPacket&Watch&Snap&Keep&WSName&LogName).
exists tx,log,name,dir,floor,packet,stop,msg,fence,first,tailfin,initialX.
cbn zeta.
do 19(split;[shelve|]). Unshelve.
all:try assumption.
all:try exact(Yd5 sys en b bs tx Frame Snap).
all:try exact(Yx6 en b bs tx buf arr msg _ initialX Frame Workspace).
all:try solve[intros c l Seg;exact(YvG en b bs tx msg fence first _ Frame(Watch c l Seg))].
all:try solve[match goal with|- ?Z=>let app:=eval pattern b in Z in lazymatch app with ?P _=>change(P(Yj b));rewrite Frame;assumption end end].
eapply YjIe;[|exact Frame|exact Input].
intros hp parts records zones(A&B&ix&K&W&Cat).
split;[exact A|split;[exact B|exists ix;split;[|split;[exact W|]]]].
all:match goal with|- ?Z=>let app:=eval pattern b in Z in lazymatch app with ?P _=>change(P(Yj b));rewrite Frame;assumption end end.
Qed.
Theorem YjIg(start sys out en b:S)bo arr pl rows n bs cell:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Yaf sys ->count_state start sys bo arr pl rows n bs cell ->Yk0 start bo pl bs cell ->reached QG.entry_call start Yas out ->reached Yaf sys Yba en ->YN1 sys bo bs arr ->YjId sys en b bs pl rows n bo arr ->Yj0P sys out en b bs pl rows n bo arr.
Proof.
intros M Base Root State(root&Rb&Pl&_&_&_&_&_&_&Bound)Init MergePath Sel Work.
assert(PLName:Ya out(strlit "pl")pl).
{ destruct beacon_payload_route as(Route&Slot).
destruct(YeW _ _ _ _ start root Route(proj1 M)Rb)as(o&Visit&Path).
pose proof(YL1 _ _ _ _ _ _ _ Route Slot(proj1(path_mapped _ _ _ _ M Visit))Path)as KeepPl.
destruct output_unique_check as[Closed Static].
pose proof(YdZK _ _ Closed QG.entry_call start Yas out o(proj1 M)Static eq_refl Init Visit)as Same.
rewrite Same. unfold Ya in*;rewrite<-KeepPl;exact Pl. }
destruct(YjIc start sys bo arr pl rows n bs cell M Base Root Sel State)as(buf&v&prev&Inner&hp0&registry&oldRegions&private&Chosen&Order&Reads&Old).
pose proof(proj1 Chosen)as Archive.
destruct(Work buf v prev Inner hp0 registry oldRegions private Chosen)as(tx&log&name&dir&floor&packet&stop&msg&fence&first&tailfin&initialX&ArrFloor&Warm&Owner&DirKeep&SourcePub&Size&Iterator&PrivateKeep& (boundary&Top&Steps) &Header&Name&Index&Workspace&Input&FitPacket&Watch&Snap&Keep).
pose proof(Steps v prev(proj1(proj2(proj2(proj2 Archive)))))as Move.
assert(Limit:forall h,Yn sys h ->w2n h<=w2n tx).
{ destruct Owner as(_&_&_&_&_&hp&old&fresh&warm&_&_&_&_&_&_&_&_&_&Ts&_).
pose proof(Y7C start sys en tx M Base Root MergePath Ts)as Ptr.
intros h H;unfold Yn in Ptr,H;rewrite Ptr in H;injection H as<-;lia. }
pose proof Input as((h1&os&fs&ws1&Pt&_&_&BsEnd&TxEnd&StartMsg&_) &_).
pose proof State as(((((_&Low&PL&_) & (idx&hh&key&j&bs0&tab&_&_&_&_&_&_&_&BA&_) & (hcat&jcat&kcat&members&acct&Hcat&_&Kcat&Align&ArrBuf&EndBuf&_) &_) &_) &_) &_).
pose proof(Limit hcat Hcat).
exists tx,log,buf,name,dir,floor,packet,stop,msg,fence,first,tailfin,prev,v,initialX,hp0,registry,oldRegions,private,Inner.
split;[exact ArrFloor|split;[exact Warm|split;[exact Owner|split]]].
{ intros w q Live.
exact(Yib3 bs arr tx packet boundary prev q ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)Top(Move w q Live) (Old tx Limit packet)). }
do 8(split;[assumption|]). split.
{ intros w0 i w q L Live.
destruct(Qfg.live_cache_unique sys v prev w0 i(proj1(proj2(proj2(proj2 Archive))))L)as(_& ->).
intros p k Lo Wide Upper;exact(Move w q Live p k Lo Wide ltac:(lia)). }
do 10(split;[assumption|]);exact Keep.
Qed.
End QIw.
Module QPM.
Import QcqT Q6D Qcs2 QdJ QaT QvH Qcr Qan Qcry Qcs1 QkD Qba Qa5 QYu QUi Qcmm Qcin QLa Qcml Qcmn QnI Qms Qbj Qak QC9 QT2 Qcmo QQ QNr QM7 Qu8 QcnN QcnO QL1 QsN Qc0 QtQ QXH QMg QlP.
Import HostMemory.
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
Import lemmas.
Import Parameters.
Import QaC QcD Qb2 Qas Qfy QT QbU Qan Qg2 QDA QnO QJ Qab QqU Qer Qsg QQX QBv QRR Qvu QBB Qlt QN Qau QG Qay Qxk QAN QvH QbV Qae QdJ QFU QIS QJk QaX.
Import extra.
Import QYa Qnq Qln QWW QVZ QXX Qa8 QMJ QdB QaQ QFr QWd QUZ QYs QaT QYQ.
Open Scope N_scope.
  Local Opaque Yi guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QUU QO2 Qtu Qsg QaQ.
Import QIw QTt Q5f Qcik Qkf QlP QC9 QtQ QsN Q2F.
  Theorem YjIh(sys caller u:S)bs arr buf v prev Inner hp0 registry oldRegions private tx msg fence first owns:YixW sys bs arr buf v prev Inner hp0 registry oldRegions private ->Yn sys tx ->w2n bs+80<=w2n arr+128 ->w2n(YD bs)<=w2n arr+128 ->YwT sys sys caller bs tx arr ->Ycd private caller u ->Ycd(YIe Inner)caller u ->Y7 u bs tx msg fence first(Yzg sys bs tx arr owns) ->Ycd private sys u/\Ycd(YIe Inner)sys u/\ forall c l,YIe Inner c l ->Y7 u bs tx msg fence first(fun p k=>owns p k \/(p=c/\k=l)).
Proof.
intros(_&_& (last&dir&origin&packet&records&zones&X&Saved& -> &Clear) &_&_&Installed&_)Ptr Floor Key Kept PV QV Group.
assert(Limit:forall h,Yn sys h ->w2n h<=w2n tx).
{ intros h H;unfold Yn in Ptr,H;rewrite Ptr in H;injection H as<-;lia. }
split.
- pose proof(Yish sys sys caller bs tx arr _ Floor Key(Clear tx Ptr)Kept)as Old.
intros b len a Part W;exact(eq_trans(PV b len a Part W)(Old b len a(or_introl Part)W)).
- split.
+intros c l a(q&I&Seg)W.
destruct(Installed q I)as((Bounds&_) &T).
exact(eq_trans(QV c l a(ex_intro _ q(conj I Seg))W)(Kept q(T tx Limit)c l Seg(proj1(Bounds c l Seg))a W)).
+intros c l(q&I&Seg).
refine(Yd3 u bs tx msg fence first _ _ _ Group).
intros b len[B|(-> & ->)];[now left|right].
exists q;exact(conj(proj2(Installed q I)tx Limit)Seg).
Qed.
Import Qdf Qg2 Qcoh Qab QEX.
Definition YjIi(start sys caller b:S)bs pl rows n bo arr:=forall buf v prev(Inner:table_instance->Prop)hp0 registry oldRegions private,YjIb sys bo bs arr buf v prev Inner hp0 registry oldRegions private ->exists tx log cell dir floor packet stop msg fence first initialX,let owns:=Yaj(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in w2n arr+128<=floor/\ YbG b msg/\ payment_packet start caller bs pl rows n bo arr tx log buf msg fence first/\ Ycd(Yixb sys dir)sys b/\ 96<=w2n stop-w2n packet/\ YpO(w2n packet+96)caller caller bs pl rows n bo arr tx log buf msg fence first/\ YwT sys sys caller bs tx arr/\ Ycd private caller b/\Ycd(YIe Inner)caller b/\ Y9L sys caller packet/\ (forall p,FLOOKUP(globals sys)(Yag true)=Some(ValWord p) ->YRj sys b p) /\ named_storage_index_covered b initialX/\ Ydg b bs tx buf arr msg owns initialX/\ YdZ b bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns(fun hp parts records zones=>YYV(YBx private)initialX hp0 hp packet/\ Ylx registry oldRegions records zones/\ exists ix,FLOOKUP(globals b)(Yag true)=Some(ValWord(Yq ix)) /\ Yau ix=60/\Yrz b hp parts records zones ix) /\ w2n msg+176<=w2n packet/\ Y7 b bs tx msg fence first(Yzg sys bs tx arr owns) /\ account_snapshot sys b bs tx/\ FLOOKUP(globals sys)(strlit "ws")=Some(ValWord cell) /\ FLOOKUP(globals sys)(strlit "journal")=Some(ValWord log).
Theorem YjIj(start sys caller u:S)bo arr pl rows n bs cell:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Yaf sys ->count_state start sys bo arr pl rows n bs cell ->reached Yaf sys Yba u ->w2n bs+80<=w2n bo ->w2n(YD bs)+52<=w2n bo ->reached Yd4 caller Yba u ->w2n YG<=w2n bs ->Yb6 caller Yc1 Yc0 YG ->mapped caller ->forall cut,evaluate(Yb4,caller)=(None,cut) ->Yj cut=Yj u -> (forall tx outer src,YjII caller tx outer src) -> (forall tx log buf msg fence first(packet:word 64),payment_packet start caller bs pl rows n bo arr tx log buf msg fence first ->w2n msg+176<=w2n packet ->directory_push_header caller tx/\ (forall hp outer src,Yn caller hp ->Yh5 caller tx hp outer src ->directory_store_clear caller tx outer) /\ Yb8 caller tx/\ Yko u bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first/\ Ybu u bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first/\ (forall w q,Yaz u w q ->Yaz caller w q) /\ YjGW(w2n packet+96)caller u bs pl rows n bo arr tx log buf msg fence first) ->YN1 sys bo bs arr ->YjIi start sys caller u bs pl rows n bo arr ->YjId sys u u bs pl rows n bo arr/\YcO u bs.
Proof.
intros M Base Root State Route Low Key Reach Front Scratch MC cut Run Frame Leaves Packets Sel Work.
pose proof(Qba.YbJ _ _ _ _ Reach)as Dom.
pose proof(Qbj.reached_byte_order _ _ _ _ Reach)as Byte.
split.
- intros buf v prev Inner hp0 registry oldRegions private Archive.
destruct(Work buf v prev Inner hp0 registry oldRegions private Archive)as(tx&log&name&dir&floor&packet&stop&msg&fence&first&initialX&ArrFloor&Warm&Data&DirKeep&Size&Iter&Kept&PV&QV&OldMotion&Header&Index&Workspace&Input&FitPacket&Protected&Snap&WSName&LogName).
destruct(Packets tx log buf msg fence first packet Data FitPacket)as(Push&Clear&Ordered&Owner& (RM&Reads&Name&Fields) &Live&Move).
pose proof RM as(_&_&_&_&_&_&_&_&_&_&_&_&_&Ts&_).
pose proof(Y7C start sys u tx M Base Root Route Ts)as Ptr.
pose proof State as((((_& (idx&hh&key&j&b&tab&_&_&_&_&_&_&_&Gap&_) &_) &_) &_) &_).
destruct(YjIh sys caller u bs arr buf v prev Inner hp0 registry oldRegions private tx msg fence first _(proj1 Archive)Ptr ltac:(lia)ltac:(lia)Kept PV QV Protected)as(Private&Keep&Watch).
assert(SourcePub:YlK u u bs pl rows n bo arr tx log buf msg fence first packet stop).
{ split;[exact(proj1 Input)|split;[reflexivity|split;[reflexivity|split;intros;reflexivity]]]. }
assert(Dirs:YVE caller u tx).
{ intros hp top outer src H T Dir.
pose proof Iter as(_&_&_&h&_&_&_&_&_&_&_&_&_& (P&_&Max&BsLow&Tx&Fence&Msg&First&_) &_).
unfold Yn in H,P;rewrite H in P;injection P as<-.
assert(Initial:YZz tx outer src caller)by(exists hp;exact(conj H(conj Max(conj(ltac:(lia):w2n tx+72<=w2n hp)Dir)))).
assert(Outer:w2n tx+72<=w2n(Yq outer)).
{ exact(Ordered(Build_record_table 32 20 24 8)_ ltac:(right;right;right;left;reflexivity) (proj2(proj1(proj2 Dir)))). }
pose proof(YjIO caller tx outer src MC Scratch ltac:(lia)Outer(Clear hp outer src H Dir)Push)as Writes.
destruct(Y7B cut u tx outer src(eq_sym Frame) (YjIK caller cut tx outer src MC Run(Leaves tx outer src)Writes Initial))as(last&End&_&_&Final).
unfold Yn in End,T;rewrite T in End;injection End as<-;exact Final. }
assert(Grow:forall h top,Yn caller h ->Yn u top ->w2n h<=w2n top).
{ intros h top H T.
destruct Iter as(_&_&_&oldhp&_&_&_&_&_&_&_&_&_& (P&_&Limit&_) &_).
unfold Yn in H,P;rewrite H in P;injection P as<-.
exact(YjAZ caller cut u(proj1 MC)Run Frame h top H Limit T). }
pose proof(YjGX caller u(w2n packet+96)bs pl rows n bo arr tx log buf msg fence first Iter Dirs Dom Byte Grow Live Move)as Iterator.
assert(Motion:Y9L sys u packet).
{ destruct OldMotion as(bound&Size0&Steps);exists bound;split;[exact Size0|].
intros w q A w' q' B;exact(Steps w q A w' q' (Live w' q' B)). }
exists tx,log,name,dir,floor,packet,stop,msg,fence,first,u,initialX.
cbn zeta;do 19(split;[assumption|]);exact LogName.
- destruct(YjIc start sys bo arr pl rows n bs cell M Base Root Sel State)as(buf&v&prev&Inner&hp0&registry&oldRegions&private&Archive&_).
destruct(Work buf v prev Inner hp0 registry oldRegions private Archive)as(tx&log&name&dir&floor&packet&stop&msg&fence&first&initialX&_&_&Data&_&_&_&_&_&_&_&_&_&_&_&FitPacket&_).
destruct(Packets tx log buf msg fence first packet Data FitPacket)as(_&_&_&_& (_& (_&Link) &_) &_).
exact Link.
Qed.
End QPM.
Module Qcs3.
Import Qau.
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
Import QT QQ QbM Qai QJ QnN QN QG.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import Q5D Qa5 QkD QaM QcmF QcmD QaT Qas Qau Qg7 QnN Qkf QccK Qab Q0s.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Q8t QcqU QM8 Q9r QMK Qbs ReceiptHistoryRelocationStep ReceiptHistoryCoveredTransfer ReceiptHistoryCoveredDestroy Q1B QbnF QcqZ.
Local Abbreviation commit:=(Yh guestFn_modify_state_commit).
Local Abbreviation clear_storage:=(Yh guestFn_destroy_storage).
Local Abbreviation query:=(Yh guestFn_get_account_optional).
Import Qcqa Qcqb Qcqc Qcqd Qcqe Qcqg Qcqh Qcqi Qcqj Qcqk Qcql Qcqm Qcqn Qcqo Qcqp Qcqq Qcqr Qcqs Qcqt Qcqu Qcqy Q7h QcmL QaM.
Import QcrX Qkf.
Import QcrY.
Import Qak Qtu QcrZ Qcro Q6D QPM QUU QO2 QEX.
Section Receipt.
Variables(input:Basic.InputBlob)(ctxt:list(stcname*struct_info))(s0:S)(k lower:N)(caller cut:S).
Let start:=set_clock k s0.
Hypothesis D:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0.
Hypothesis M0:mapped start.
Hypothesis Base:base_addr start=n2w sourceBase.
Hypothesis Root:reached QG.entry_call start Yd4 caller.
Hypothesis U:YB QG.entry_call start lower.
Hypothesis Pairs:YA QG.entry_call start lower.
Hypothesis Run:evaluate(Yb4,caller)=(None,cut).
Hypothesis Time:lower<=clock cut.
Theorem YjIk sys bs pl rows n bo arr cell u:reached QG.entry_call start Yaf sys ->count_state start sys bo arr pl rows n bs cell ->YN1 sys bo bs arr ->YjIi start sys caller u bs pl rows n bo arr ->forall body,List.In body[Yh guestFn_destroy_storage;Yh guestFn_get_account;Yh guestFn_modify_state_commit] ->forall x,reached Yb4 caller body x ->YjHS x body bs pl rows n bo arr.
Proof.
intros Visit State Sel Scan body K x R.
destruct(YjIc start sys bo arr pl rows n bs cell M0 Base Visit Sel State)as(buf&v&prev&Inner&hp0&registry&oldRegions&private&Archive&_).
destruct(Scan buf v prev Inner hp0 registry oldRegions private Archive)as(tx&log&name&dir&floor&packet&stop&msg&fence&first&initialX&_&_& (O&ws&item&be0&rcs&skey&fee&j&raw&rd&stb&sd&rn&rc&sn&sc&out&del&World&Layout&Storage&P&_) &_).
destruct(YjH5 O ws item bs pl rows n bo arr tx log buf msg fence first Layout be0 rcs skey fee j raw rd stb sd rn rc sn sc out del input ctxt s0 k lower caller cut D M0 Base Root U Pairs World Storage P Run Time)as(Get&Commit&Clear).
assert(Px:Yoj O ws item bs pl rows n bo arr tx log buf msg fence first x).
{ destruct K as[<-|[<-|[<-|[]]]];[exact(Clear x R)|exact(proj1(Get x R))|exact(proj1(Commit x R))]. }
destruct Px as(Ix&_& (J&_) &_).
destruct Layout as(_&_&_&End&_).
exists tx,log,buf,msg,fence,first;split;[exact Ix|split;[exact J|split;[exact End|split]]].
- intros ->;exact(proj2(Commit x R)).
- intros ->;exact(proj2(Get x R)).
Qed.
End Receipt.
End Qcs3.
Module Qcs4.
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
Import QeD QT Qag Qfw Qaf QJ Qab QN.
Open Scope N_scope.
Import Qak QaX QaM QbY Qae QdB.
Import Qt8 QawZ QaC QbU Qas QfQ QaQ Qby Qa7 Q8o Qba Qaf QJ Qo0 QZ QbV Qcc Qay.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Definition YjIl:=[sk_key;strlit "journal";strlit "journal_cap";strlit "bal_key_buf";strlit "bo"].
Local Definition inside_tx f:=YhP f&&Ydx f.
Local Example count_keys_ok:forallb(fun k=>forallb(Qag.entry_ok k inside_tx)(functions guestAst) &&keeps_key k inside_tx Yaf&&keeps_key k inside_tx Yba)YjIl=true.
Proof. vm_compute;reflexivity. Qed.
Theorem YjIm(sys en mark:S)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop:let owns:=Yaj(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in code sys=Yi ->reached Yaf sys Yba en ->evaluate(Yba,en)=(None,mark) ->YbT sys bo arr pl rows n bs cell ->FLOOKUP(globals sys)sk_key=Some(ValWord(YD bs)) ->FLOOKUP(globals sys)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals sys)Ybw=Some(ValWord buf) ->w2n bs+80<=w2n(YD bs) ->w2n arr+128<=floor ->w2n arr+128<=w2n buf ->w2n buf+64<=w2n tx -> (forall a,YgA pl bo a ->memory en a=memory sys a) -> (forall a,YgA pl bo a ->memory mark a=memory en a) ->YOw bs pl rows n bo arr tx log buf cell dir msg fence first floor owns packet(w2n stop-w2n packet)mark ->YbT mark bo arr pl rows n bs cell.
Proof.
intros owns C At Run(Payload& (idx&Journal) & (front&j&k&items&r&_&_&K&Al&_) &top&d&ps&rs&zs&kb&low&_&_&_&_&_&Limit&_)Key Log Buf Order Floor Base End Earlier After(Tables&Cat).
change(FLOOKUP(globals sys)Ybw=Some(ValWord k))in K;rewrite Buf in K;injection K as<-.
pose proof(YJ _ _ C _ _ At)as Ce.
assert(Globals:forall key,List.In key YjIl ->FLOOKUP(globals mark)key=FLOOKUP(globals sys)key).
{ intros key I;pose proof count_keys_ok as OK;apply forallb_forall with(x:=key)in OK;[|exact I].
apply andb_true_iff in OK as(Pair&Call);apply andb_true_iff in Pair as(Closed&Body).
rewrite(Yap _ _ Closed(Yba,en)Ce Call _ _ Run).
exact(proj2(Yai _ _ Closed _ _ _ _ C Body At)). }
pose proof Tables as(hp&os&fs&ws&H&A&Cap&_&_&_&_&_&B&_).
destruct Cat as(h&parts&records&zones&old&fresh&ix&Ptr&Dir&D1&D2&G&R&Apart&Ix&Width&High&Ready&Gap&BufGap&Sep&AF&Bound&Regions&_).
unfold Yn in Ptr,H;rewrite H in Ptr;injection Ptr as<-.
pose proof(proj1 Payload)as Bs.
assert(Keep:forall a,YgA pl bo a ->memory mark a=memory sys a)by(intros a I;exact(eq_trans(After a I)(Earlier a I))).
refine(YeFq sys mark bs pl rows n bo arr tx log buf cell dir floor idx idx(w2n hp)msg fence first _ Journal Key Bs Log _ _ _(Yqg mark bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first packet stop Tables)_).
- constructor;try assumption;split;lia.
- intros key I;apply Globals;unfold YjIl;cbn[List.In]in*;tauto.
- destruct Journal as(h0&key&j0&owner&tab&_&_&_&_&_&_&_&_& (Bo&Fit&_&Fields) &_).
split;[rewrite Globals by(unfold YjIl;cbn[List.In];tauto);exact Bo|split;[exact Fit|split;[exists hp;split;[exact H|lia]|]]].
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_).
intros off v I;destruct(Fields off v I)as(Sz&Dom0&Read).
split;[exact Sz|split;[rewrite Dom,(YbJ _ _ _ _ At);exact Dom0|]].
unfold Yl;rewrite Keep;[exact Read|].
unfold YgA;destruct I as[[= <- <-]|[[= <- <-]|[]]];cbn[List.In];tauto.
- destruct Payload as(_&P&PE&L&RE&Row&Count).
split;[exact B|];repeat split;try assumption;unfold Yl;rewrite Keep by(unfold YgA;cbn[List.In];tauto);assumption.
- exists hp,parts,records,zones,old,fresh,ix;do 17(split;[assumption|]).
exact(YeDR mark hp dir parts records zones(w2n hp)Dir(N.le_refl _)).
Qed.
End Qcs4.
Module QW2.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import Parameters.
Import QZ QT Qum Qmf Qq7 QQ Qai Qaf QJ QeJ QN Qau QG.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation sysbody:=(Yh guestFn_process_unchecked_system_transaction).
Import HostMemory.
Import Qs9.
Import Qlu Qau Qa8 QZ QaP QaM QY QJ Qab QbV QQ Qak Qxb Qiz.
Import QzM Qaf.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import SourceSemantics.
Import QZ QaM QQ QbM QJ QN QG Qak Q1f.
Open Scope N_scope.
Import Qic Qtu Qay.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QU8 QC9 QO2 QLO QnI QqU Qms Qsg QrT QzX QsN Qd3.
Import Qg2 QfQ Qaw Qah Qu8 Qnq QY.
Import QM7 Qcs4 Qby.
  Theorem YjIn input ctxt s0 k lower bo arr pl rows n bs cell(sys en mark:S):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->Yk0 start bo pl bs cell ->reached QG.entry_call start Yaf sys ->reached Yaf sys Yba en ->evaluate(Yba,en)=(None,mark) ->lower<=clock mark ->count_state start sys bo arr pl rows n bs cell ->Ybd start pl ->w2n(YD bs)+52<=w2n bo ->YdS start en bs arr ->Yj0Q start sys en bs pl rows n bo arr ->YcO en bs ->(forall a,YgA pl bo a ->memory en a=memory sys a) ->FLOOKUP(globals sys)(strlit "ws")=Some(ValWord cell) ->FLOOKUP(globals sys)sk_key=Some(ValWord(YD bs)) ->Y04 start sys en pl bs ->count_state start mark bo arr pl rows n bs cell.
Proof.
intros D start U P(b&_&_&_&_&_&_&Sponge&Key&Bound)R Visit Inc Time(((Cat&_&_&_&_) &_&Addr) &Count)Nib BO Before Sites Linked Earlier CellName Sk Passed.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof Cat as((_&Low&PL&_) & (idx&h&key&log&bs0&tab&_&_&_&_&_&_&_&BA&_) &_&top&directory&parts&records&zones&buf&floor&_&_&_&Span&_).
pose proof(w2n_lt top).
destruct(Yj0R input ctxt s0 k sys en mark bs pl rows n bo arr lower D M(Yac _ _ _ D)U P R Visit Inc Time Nib Sponge PL Key BO Bound BA(ex_intro _ cell Cat)Sites)as(Steps&Finish).
pose proof(YJ _ _(proj1 M)_ _(reached_trans _ _ _ _ _ _ R Visit))as Code.
pose proof(Yivx start en mark bs arr Code Inc ltac:(lia)ltac:(lia)ltac:(lia)Steps Before)as Cache.
specialize(Finish Before).
destruct Finish as((NewArchive& (dir&Reads&Zones) &Order) &_& (Out&_) &Keep&Late&LowKeep&tx&j&buf1&cell1&dir1&floor1&packet&stop&msg&fence&first&Floor&Base&End&_&_&Cell1&Log&Buf&Catalog).
rewrite CellName in Cell1;injection Cell1 as<-.
pose proof(YjIm sys en mark bs pl rows n bo arr tx j buf1 cell dir1 floor1 msg fence first packet stop(YJ _ _(proj1 M)_ _ R)Visit Inc Cat Sk Log Buf Key Floor Base End Earlier Late Catalog)as Post.
assert(Archive:Yj9B mark bs arr)by(intros hp0 H0 Al;exact NewArchive).
pose proof(Keep Linked)as Link.
assert(Same:Yl mark bo 64=Yl sys bo 64)by(unfold Yl;rewrite Out by lia;apply Earlier;unfold YgA;cbn[List.In];tauto).
refine(conj(conj(conj Post(conj Cache(conj Link(conj(Yhbj mark dir Reads Zones)Order)))) (conj Archive _))(eq_trans Same Count)).
intros b1 name p Root In Bind Spot PlRoom Room.
rewrite(LowKeep p Spot ltac:(lia)).
exact(eq_trans(Passed b1 name p Root In Bind Spot PlRoom Room)(Addr b1 name p Root In Bind Spot PlRoom Room)).
Qed.
End QW2.
Module QH7.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import Parameters.
Import QT Qag QU Qcc Qum Qmf Qq7 QQ Qai Qaf Qc4 QJ QeJ QN Qau QG.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation sysbody:=(Yh guestFn_process_unchecked_system_transaction).
Import HostMemory.
Import Qs9.
Import Qlu Qau Qa8 QaP QaM QY QJ Qab Qa5 QbV QkD QQ Qak Qxb Qiz.
Import QzM Qaf.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import SourceSemantics.
Import QaM QQ QbM Qbv QJ Qa5 QN QG Qak Q1f.
Open Scope N_scope.
Import Qic Qtu Qay.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QU8 QC9 QO2 QnI QqU Qms Qsg QrT QzX QsN Qoy.
Import Qg2 Qaw Qah Qu8 Qnq QY.
Import QIw QW2 QNr QL1 QoW QwO Qre Qk7 QAo Qbx QaJ QYF Qbg QaW Qcg Qa7 QnX Qby Qag Qb8 QhU QfQ.
Local Example count_beacon:Ylt=YaO.
Proof. vm_compute;reflexivity. Qed.
Import QAF QBe QrY.
Theorem Yyk input ctxt s0 k lower(en:S)bo arr pl rows n bs cell:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->Yk0 start bo pl bs cell ->reached QG.entry_call start Yaf en ->lower<=clock en ->count_state start en bo arr pl rows n bs cell -> (Ydk start pl/\FLOOKUP(globals en)(strlit "ws")=Some(ValWord cell)) /\ w2n(YD bs)+52<=w2n bo/\FLOOKUP(globals en)sk_key=Some(ValWord(YD bs)).
Proof.
intros D start U P(b&Rb&Pl&Ws&_)At Time State.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
split.
- destruct(YIM start en M At)as(init&_&_&_&_&_&Init&Through&_).
destruct(YLq start init M Init)as(first&First&Path).
pose proof(Yay _ _ _ _ Through).
pose proof(Yay _ _ _ _(YdH _ _ _ _ _ Path)).
pose proof(reached_trans _ _ _ _ _ _(YdH _ _ _ _ _ Path)Through)as ToEn.
pose proof(proj2(Yai _ _(proj1 QhU.ws_pointer_after_init)_ _ _ _(YJ _ _(proj1 M)_ _ First) (eq_refl:keeps_key(strlit "ws")Ydx Ylt=true)ToEn))as Same.
rewrite count_beacon in First.
pose proof(Yfo start first b(proj1 M)First Rb)as ->.
destruct(Yn4 input ctxt s0 k b lower D U P ltac:(lia)Rb)as(p&hdr&out&count&_&Nib&_&LocalPl&_).
destruct(Yf09 input ctxt s0 k b lower pl D U P Rb ltac:(lia)Pl)as(Sp&Key).
pose proof(YAa input ctxt s0 k b lower pl D U P Rb ltac:(lia)Pl)as Digit.
unfold Ya in Pl,LocalPl;rewrite Pl in LocalPl;injection LocalPl as<-;exact(conj(conj Sp(conj Nib(conj Key Digit)))(eq_trans Same Ws)).
- assert(Fresh:reached QG.entry_call start Qc4.fresh_tx_call en).
{ change Yaf with(Seq Qc4.fresh_tx_call(Ydn false))in At.
eapply reached_child;[exact At|apply seq_left_run]. }
destruct YeWE as(Closed&Safe&Bad).
destruct(Yfz _ _ _ Closed _ _ _ _(proj1 M)Safe Bad Fresh)as(q&st&Cut&Init&Next).
pose proof(Yc3 Yea _ _ _ _(proj1 M)Init Cut)as Mem.
rewrite unique_initialized_tail in Mem;destruct Mem as[<-|[]].
destruct(Qcg.initialized_block_key_address input ctxt s0 k st D Init)as(b0&B&K).
pose proof(YJ _ _(proj1 M)_ _ Init)as C.
destruct initialized_tail_checked as(_&_&_&_&Stable&Keeps&_).
pose proof(proj2(Yai _ _ Keeps _ _ _ _ C Stable Next))as SK.
destruct QnX.block_pointer_after_init as(F&G).
pose proof(proj2(Yai _ _ F _ _ _ _ C G Next))as BS.
pose proof State as(((((Bind&_) & (idx&h&key&j&owner&tab&_&Key&_&_&_&After&End&_) &_) &_) &_) &_).
rewrite BS,B in Bind;injection Bind as<-.
rewrite SK,K in Key;injection Key as<-;split;[lia|now rewrite SK].
Qed.
Import Qqv QcA QhU Qsg Qre.
  Lemma YjIo(start sys out en b:S)bs pl rows n bo arr:mapped start ->reached QG.entry_call start Yaf sys ->reached Yaf sys Yba en -> (exists cell,YbT sys bo arr pl rows n bs cell) ->YdS start sys bs arr ->Yj0P sys out en b bs pl rows n bo arr ->YdS start en bs arr.
Proof.
intros M Root Visit(cell0&_&_& (hcat&jcat&kcat&members&acct&Hcat&_&Kcat&Align&ArrBuf&EndBuf&_) &_) (hp0&world&old&_&Work& (Name&_) &_) (tx&log&buf&cell&dir&floor&packet&stop&msg&fence&first&tailfin&prev&v&initialX&heap0&savedRows&savedRegions&Private&Inner&ArrFloor&Warm& (ws&item&_&Place&Live&Tables) &Positions&Buffer&PrevReads&DirKeep&SourcePub&Size&Iterator&Archive&PrivateKeep&Move&Header&Limit&Fields&Index&Workspace&Input&PLName&FitPacket&_).
pose proof(YJ _ _(proj1 M)_ _ Root)as C.
pose proof(proj2(Yai _ _(proj1 ws_pointer_after_init)_ _ _ _ C(eq_refl:keeps_key(strlit "ws")Ydx Yaf=true)Visit))as W.
pose proof Live as(hp&H&_&_&_&Witness).
pose proof(proj1 Witness)as K;rewrite W,Name in K;injection K as<-.
exists hp,world,item;refine(conj H(conj Work(conj Witness(conj Place _)))).
destruct Tables as(h&os&fs&warm&_&_&_&_&EndTx&StartMsg&_&_&_&_&O&_&_& (Rows&_) &_).
pose proof(Limit hcat Hcat).
intros c k Seg.
destruct(Positions world item Live c k Seg)as[L|[B|B]];[now left|right|right].
all:split;[lia|];intros top xs X Ready.
all:assert(R:forall r,List.In r os ->List.In r((os++fs)++warm))by(intros r I;apply List.in_or_app;left;apply List.in_or_app;now left).
all:pose proof(YhY en h top bs _ os xs O X(fun r I=>proj1(Rows r(R r I))) (fun r I=>YaQ en top r(Ready r I)))as<-.
all:intros r I p len G;exact(proj2(Rows r(R r I))c k p len(or_intror(or_intror Seg))G).
Qed.
Import QM7 QEX.
Definition YjIp(start:S)lower:=forall bo arr pl rows n bs cell en fin rv,YHJ start bo arr pl rows n bs cell ->reached QG.entry_call start Yaf en ->evaluate(Yaf,en)=(Some(panSem.Return rv),fin) ->lower<=clock fin ->count_state start en bo arr pl rows n bs cell ->forall site ls mid val caller z,caller_path YnP YcQ site Yaf en ->reached Yaf en YcQ site ->QJ.entry_call site(strlit "process_message_call")[Var Local(strlit "m")]Ybe ls One ->evaluate(Ybe,set_locals ls(dec_clock site))=(Some(panSem.Return val),mid) ->lower<=clock mid ->caller=set_var(strlit "out")val(set_locals(locals site)mid) ->reached Yaf en Yd4 caller ->evaluate(Yd4,caller)=(Some(panSem.Return rv),z) ->lower<=clock z ->forall u mark,reached Yd4 caller Yba u ->evaluate(Yba,u)=(None,mark) ->lower<=clock mark -> (exists cut,evaluate(Yb4,caller)=(None,cut) /\Yj cut=Yj u/\clock cut=clock u) ->YN1 en bo bs arr/\YjId en u u bs pl rows n bo arr/\ YcO u bs/\(forall a,YgA pl bo a ->memory u a=memory en a) /\ Y04 start en u pl bs.
Theorem YjIq input ctxt s0 k lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->YjIp start lower ->Yfx start lower.
Proof.
intros D start U P Work.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
refine(YjAd start lower M _).
intros bo arr pl rows n bs cell en fin rv Origins Root Tx Cut State site ls mid val caller z Path Seen Entry Body Time Name Visit End Tz u mark Reach Inc Tmark Prefix.
destruct(Work bo arr pl rows n bs cell en fin rv Origins Root Tx Cut State site ls mid val caller z Path Seen Entry Body Time Name Visit End Tz u mark Reach Inc Tmark Prefix)as(Sel&Sites&Link&Count&After).
pose proof(proj1 Origins)as Places.
pose proof(evaluate_clock _ _ _ _ Tx)as Bound.
destruct(Yyk input ctxt s0 k lower en bo arr pl rows n bs cell D U P Places Root ltac:(lia)State)as(((_&Nib&_) &CellName) &BO&Sk).
pose proof(reached_trans _ _ _ _ _ _ Visit Reach)as Route.
assert(Before:YdS start u bs arr).
{ pose proof State as(((Cat&Cache&_) &_) &_).
destruct(YJX start u(proj1 M) (reached_trans _ _ _ _ _ _ Root Route))as(out&Init&To).
exact(YjIo start en out u u bs pl rows n bo arr M Root Route(ex_intro _ cell Cat)Cache(YjIg start en out u u bo arr pl rows n bs cell M(Yac _ _ _ D)Root State Places Init Route Sel Sites)). }
refine(YjIn input ctxt s0 k lower bo arr pl rows n bs cell en u mark D U P Places Root(reached_trans _ _ _ _ _ _ Visit Reach)Inc Tmark State Nib BO Before _ Link Count CellName Sk After).
intros out Init To world Key Workspaces b final Build Frame Run hp item Ptr WC Seed.
exact(YjIg start en out u b bo arr pl rows n bs cell M(Yac _ _ _ D)Root State Places Init Route Sel(YjIf en u b bs pl rows n bo arr Frame Sites)).
Qed.
End QH7.
Module Qcs5.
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
Import QN QT QaP Qh5 Qeg.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QJ Qaf QmM QG Qhl Qgv QaeY Qoz.
Import alignment.
Import QA4 Qa5 Qhf QaM Qdu Qbb Qaf QY QcC Qh1 QkD QaP Qav.
Local Abbreviation query:=(Yh guestFn_get_account).
Definition YjIr(p:prog 64):=match p with|DecCall a _ f[Var Local addr] (Seq(If _(Call _ g[])panLang.Skip) (panLang.Return(Var Local b))) =>bool_decide(a=strlit "a") &&bool_decide(f=strlit "get_account_optional") &&bool_decide(addr=strlit "addr") &&bool_decide(g=strlit "acct_empty") &&bool_decide(b=strlit "a") |_=>false end.
Definition YjIs f:=bool_decide(f=strlit "get_account").
Example count_query_origin:forallb(Yrn YjIr YjIs)(functions guestAst)=true/\ forallb(YaF(Yip YjIr(fun _=>false))(fun _=>true))(functions guestAst)=true/\ YjIr query=true/\excludes_site(Yip YjIr(fun _=>false))(fun _=>true)Yb4=true/\ YjIr Yb4=false.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem YjIt {F}(start caller en:state 64 F):code start=Yi ->reached QG.entry_call start Yd4 caller ->reached Yb4 caller query en ->reached QG.entry_call start query en.
Proof.
intros C Root At;destruct count_query_origin as(Decl&Parents&Mark&Good&Off).
pose proof(YJ _ _ C _ _ Root)as Cc.
destruct(Ygi YjIr(fun _=>false)YjIs Decl Parents Yb4 caller en query Cc Good Off At Mark)as(p&u&Visit&_& [Bad|(f&args&ls&rt&_&Here&Enter& ->)]);[discriminate Bad|].
exact(reached_trans _ _ _ _ _ _ Root(Y7m YJD Yd4 caller p u f args query ls rt Visit Here Enter)).
Qed.
End Qcs5.
Module Qcs6.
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
Import QaY QQ QY Qgy QbH QaX QG.
Import SourceSemantics.
Import Qac Qah QaT Qbp QG.
Local Opaque guestAst Yi.
Import lemmas.
Import Qaw QU Qbp Qac.
Local Abbreviation sysbody:=(Yh guestFn_process_unchecked_system_transaction).
Import QeV QaX QaY3 Qiq QiI Qmf Qac Qid QaT Qjg QnM QGu Qb1z QagW Qjd QeB Qai QaJ Qb20 Qb8 Qjj QdW Qb22 Qb1y Qgi Qgd.
Theorem YjIu input ctxt s0 k sys lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start sysbody sys ->lower<=clock sys ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->exists pub b bo rcs req count logs logdata stable data,reached QG.entry_call start Yul pub/\Ya pub(strlit "ntx")count/\ reached QG.entry_call start YaO b/\reached YaO b sysbody sys/\ w2n bo+88<=w2n rcs/\w2n rcs+w2n count*16+16<=w2n logs/\ w2n logs+24<=w2n logdata/\w2n logdata+128<=w2n req/\ w2n req+128<=w2n stable/\w2n stable+24<=w2n data/\ Ypi b bo(w2n data+128)[(80,count);(72,stable);(56,req);(40,logs);(32,rcs);(64,n2w 0)] /\ YUj b(w2n data+128) /\Yfa b logs logdata 0 16/\ Yfa b stable data 0 16.
Proof.
intros D start Sys Cut U P.
destruct(Ycti input ctxt s0 k sys lower D Sys Cut U P)as(s&hdr&bo&hp&fp&sp&At&Path&Bo&Low&Room&Ptr&Ord&Tab&Zero).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
assert(F0:Ypi s bo(w2n bo+88)[(64,n2w 0)]).
{ split;[exact Bo|split;[lia|split;[exists hp;exact(conj(proj1 Ptr)(conj Room(proj1(proj2 Ord))))|]]].
intros j x[E|[]];inversion E;subst;split;[lia|exact Zero]. }
destruct(Yei8 s sys bo(path_mapped _ _ _ _ M At)F0 Path)as(pub&b&rcs&req&count&logs&logdata&stable&data&Pub&Later&Count&T&Next&Rcs&Amount&Logs&Logdata&Req&Stable&Fb&Lw&Sw&CountSlot).
pose proof(reached_trans _ _ _ _ _ _ At Pub)as Root.
pose proof(YdTM input ctxt s0 k lower D U P pub count Root ltac:(pose proof(Yay _ _ _ _ Later);lia)Count)as Size.
assert(Bytes:w2n(YHN count)=w2n count*16+16).
{ unfold YHN,word_mul,word_add;rewrite !w2n_n2w.
change(dimword 64)with 18446744073709551616 in*;rewrite !N.mod_small by lia;lia. }
rewrite Bytes,N.add_assoc in Amount.
pose proof(reached_trans _ _ _ _ _ _ At T)as Full;pose proof(path_mapped _ _ _ _ M Full)as Mb.
pose proof(Yctf start b lower M(Yac _ _ _ D)U P Full ltac:(pose proof(Yay _ _ _ _ Next);lia))as Arena.
assert(AllFields:Ypi b bo(w2n data+128)[(80,count);(72,stable);(56,req);(40,logs);(32,rcs);(64,n2w 0)]).
{ destruct Fb as(G&LowB&H&Cells);split;[exact G|split;[exact LowB|split;[exact H|]]].
intros j x[E|I];[injection E as<- <-;split;[lia|exact CountSlot]|exact(Cells _ _ I)]. }
rewrite bal_site_shape in Next.
destruct(Ya5 _ _ _ _ Next)as[(Bad&_)|(p&cal&E&R)];[discriminate Bad|];inversion E;subst.
{ pose proof(YaU _ _(proj1 header_excludes_system)YPn _ _ _(proj1 Mb)eq_refl R)as Bad;discriminate Bad. }
match goal with H:evaluate(YPn,_)=(None,_) |- _=>pose proof(Ycw3 _ _ bo _ _ Mb Arena AllFields H)as AfterFields;destruct(YcxE _ _(w2n data+128)Mb Arena(proj1(proj2(proj2 Fb)))H)as(Installed&edge&Floor&_&_&Keep)end.
destruct(Ya5 _ _ _ _ R)as[(Bad&_)|(q&next&Sk&End)];[discriminate Bad|];inversion Sk;subst.
{ pose proof(YaU _ _(proj1 header_excludes_system)panLang.Skip _ _ _(YfB _ _ _ _(proj1 Mb)E)eq_refl End)as Bad;discriminate Bad. }
match goal with H:evaluate(panLang.Skip,_)=(None,_) |- _=>rewrite evaluate_eqn in H;injection H as<- end.
lazymatch type of Keep with forall a,_ ->memory ?fin a=_=>assert(Frame:Yehx b fin(strlit "ntx")bo(w2n data+128))by(split;[intros j w Ne H;unfold Ya;rewrite(Yig _ _ _ _ ltac:(eassumption));exact H|intros a _ EndA;apply Keep;lia])end.
destruct(proj1(proj2(proj2 Fb)))as(h&_&Bound&_);pose proof(w2n_lt h).
eexists pub,_,bo,rcs,req,count,logs,logdata,stable,data;split;[exact Root|split;[exact Count|]];split;[eapply reached_child;[eapply reached_child;[exact Full|exact E]|exact Sk]|].
refine(conj End(conj Rcs(conj Amount(conj Logs(conj Logdata(conj Req(conj Stable(conj AfterFields(conj Installed(conj _ _)))))))))).
- eapply Yei7;[exact Frame|lia|lia|lia|exact Lw].
- eapply Yei7;[exact Frame|lia|lia|lia|exact Sw].
Qed.
End Qcs6.
Module QOY.
Import Qah QaJ.
Import SourceSemantics.
Import Qaw Qac Qab.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import Parameters.
Import QT Qcc QQ Qai QJ QN QG Qak QY.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QdW QSO Qb8 Qp9 QoW QcHy Qk7.
Local Abbreviation body:=(Yh guestFn_process_unchecked_system_transaction).
Import Qt9 Qcs6 QnM Q3N QU QZ.
Definition YjIv {F}(start b:state 64 F)bo:=forall pub count,reached QG.entry_call start Yul pub ->Ya pub(strlit "ntx")count ->Yl b bo 80=panSem.Word count.
Theorem YMu input ctxt s0 k b bo arr pl rows n bs ws high en:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start high ->YA QG.entry_call start high ->reached QG.entry_call start YaO b ->YbT b bo arr pl rows n bs ws ->reached QG.entry_call start Yaf en ->high<=clock en ->Yob start b bo arr/\YhnZ b bs pl rows n bo arr ws/\YjIv start b bo.
Proof.
intros D start U P Rb Cat At T.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(Yac _ _ _ D)as B.
destruct(YIM start en M At)as(init0&_&_&_&_&_&Init0&Through&_).
pose proof(Yay _ _ _ _ Through)as InitT.
destruct(YhnX input ctxt s0 k init0 high bo 24 D M B U P Init0 ltac:(lia)ltac:(lia))as(first&z0&h0&t0&First&_&RunB&_&_&Th0&RunH&Tt0&_).
pose proof(Yfo start first b(proj1 M)First Rb)as ->.
rewrite(proj2 beacon_call_shape)in RunB.
destruct(Y16 b z0 Yk7(proj1(path_mapped _ _ _ _ M Rb))RunB)as(ls0&rv0&fin0&Done0& -> &Reach0&_).
set(sys:=set_locals ls0(dec_clock b))in*.
assert(Rsys:reached YaO b body sys).
{ rewrite(proj1 beacon_call_shape),(proj2 beacon_call_shape);eapply reached_trans;[|exact Reach0].
eapply reached_child;[apply reached_root|apply seq_left_run]. }
assert(Tsys:high<=clock sys)by(change(clock h0<=clock fin0)in Th0;pose proof(evaluate_clock _ _ _ _ Done0);pose proof(evaluate_clock _ _ _ _ RunH);lia).
pose proof(reached_trans _ _ _ _ _ _ Rb Rsys)as Root.
split.
- exact(YeiQ input ctxt s0 k sys high b b bs pl rows n bo arr ws D Root Tsys U P Rb eq_refl Cat).
- split;[exact(Yhna input ctxt s0 k sys high b b bs pl rows n bo arr ws D Root Tsys U P Rb eq_refl Cat)|].
destruct(YjIu input ctxt s0 k sys high D Root Tsys U P)as(pub&b' &out&rcs&req&cnt&logs&data&stable&data' &Pub&Count&At' &_&_&_&_&_&_&_& (Output&_&_&Fields) &_).
pose proof(Yfo start b' b(proj1 M)At' Rb)as ->.
pose proof Cat as(_& (idx&h&key&log&hdr&tab&_&_&_&_&_&_&_&_& (Bo&_) &_) &_).
rewrite Output in Bo;injection Bo as<-.
intros q n0 Rq Nq.
pose proof(YehN start q pub(proj1 M)Rq Pub)as ->.
unfold Ya in Nq,Count;rewrite Count in Nq;injection Nq as<-.
exact(proj2(proj2(Fields 80 cnt(or_introl eq_refl)))).
Qed.
  Theorem YjIw {F}(start b:state 64 F)bs pl rows n bo arr ws rcs:YhnZ b bs pl rows n bo arr ws ->YjIv start b bo ->Yl b bo 32=panSem.Word rcs ->exists raw stable,Yl b bo 40=panSem.Word raw/\Yl b bo 72=panSem.Word stable/\ (forall pub count,reached QG.entry_call start Yul pub ->Ya pub(strlit "ntx")count ->w2n rcs+w2n count*16+16<=w2n raw) /\w2n arr<=w2n stable.
Proof.
intros(rc&cnt&raw&data&stable&data' & (_&_&_&Fields) &_&_&Size&_&_&Order&_)Counts Cell.
destruct(Fields 32 rc ltac:(cbn;tauto))as(_&_&Rc).
rewrite Rc in Cell;injection Cell as<-.
exists raw,stable;split;[exact(proj2(proj2(Fields 40 raw ltac:(cbn;tauto))))|].
split;[exact(proj2(proj2(Fields 72 stable ltac:(cbn;tauto))))|split;[|lia]].
intros pub count Pub Ntx.
pose proof(Counts pub count Pub Ntx)as E.
rewrite(proj2(proj2(Fields 80 cnt(or_introl eq_refl))))in E;injection E as<-;exact Size.
Qed.
End QOY.
Module QAK.
Import QcqT QUU QC9 Qae Qcs3 Q6D QE2 Qan Qcr Qcry Qcs1.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import Parameters.
Import QZ QT Qag Qcc Qan Qum Qmf Qq7 QQ Qai Qaf QJ QN Qau QG Qae.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation sysbody:=(Yh guestFn_process_unchecked_system_transaction).
Import HostMemory.
Import Qs9.
Import Qlu Qau Qa8 QZ QaP QaM QaV QY QJ Qab Qa5 QbV QkD QQ Qac Qak Qxb Qiz.
Import QzM Qaf.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import SourceSemantics.
Import QZ QaM QQ QbM Qbv Qac QJ Qa5 QN QG Qak Q1f.
Open Scope N_scope.
Import Qic Qtu.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QU8 QC9 QO2 QnI QqU Qms Qsg QrT QzX QsN QF0.
Import Qaw Qah Qu8 Qnq QY.
Import QIw QW2 QL1 Qag Qb8 QfQ Qcrd QH7 QVP Qcrb QDo QAF QcqC QgF Qd8 Qaa Qp9 QAP QM7.
Import QPM Qcro Qcs5 Qcrn QOY Qt9 QdW QSO.
  Import QEX.
Definition YjIx(start:S)lower:=forall bo arr pl rows n bs cell en fin rv,Yk0 start bo pl bs cell ->forall first rcs,reached QG.entry_call start YaO first ->YbT first bo arr pl rows n bs cell ->Yob start first bo arr ->Yl first bo 32=Word rcs ->YhnZ first bs pl rows n bo arr cell ->YjIv start first bo ->reached QG.entry_call start Yaf en ->evaluate(Yaf,en)=(Some(panSem.Return rv),fin) ->lower<=clock fin ->count_state start en bo arr pl rows n bs cell ->forall site ls mid val caller z,caller_path YnP YcQ site Yaf en ->reached Yaf en YcQ site ->QJ.entry_call site(strlit "process_message_call")[Var Local(strlit "m")]Ybe ls One ->evaluate(Ybe,set_locals ls(dec_clock site))=(Some(panSem.Return val),mid) ->lower<=clock mid ->caller=set_var(strlit "out")val(set_locals(locals site)mid) ->reached Yaf en Yd4 caller ->evaluate(Yd4,caller)=(Some(panSem.Return rv),z) ->lower<=clock z ->forall u mark,reached Yd4 caller Yba u ->evaluate(Yba,u)=(None,mark) ->lower<=clock mark -> (exists cut,evaluate(Yb4,caller)=(None,cut) /\Yj cut=Yj u/\clock cut=clock u) ->YN1 en bo bs arr/\YjIi start en caller u bs pl rows n bo arr/\ (forall a,YgA pl bo a ->memory caller a=memory en a) /\ Y04 start en caller pl bs/\ field_word bo rcs caller/\ Yiw6 start caller bo arr pl rows n bs.
Theorem YjIy input ctxt s0 k lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->YjIx start lower ->Yfx start lower.
Proof.
intros D start U P Work.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
refine(YjIq input ctxt s0 k lower D U P _).
intros bo arr pl rows n bs cell en fin rv(Places&first&Rb&Cat)Root Tx Cut State site ls mid val caller z Path Seen Entry Body Time Name Visit End Tz u mark Reach Inc Tmark Prefix.
pose proof(evaluate_clock _ _ _ _ Tx)as Bound.
destruct(YMu input ctxt s0 k first bo arr pl rows n bs cell lower en D U P Rb Cat Root ltac:(lia))as(Seed&Vectors&Ntx).
pose proof Seed as(pub&count&txs&rcs&_&_& (_&_&_&Fields) &_).
destruct(Fields 32 rcs ltac:(cbn;tauto))as(_&_&Cell).
destruct(Work bo arr pl rows n bs cell en fin rv Places first rcs Rb Cat Seed Cell Vectors Ntx Root Tx Cut State site ls mid val caller z Path Seen Entry Body Time Name Visit End Tz u mark Reach Inc Tmark Prefix)as(Sel&Scan&Count&After&Init&Layout).
destruct(Yyk input ctxt s0 k lower en bo arr pl rows n bs cell D U P Places Root ltac:(lia)State)as((PlSpot&_) &KeyBound&Sk).
pose proof Places as(_&_&_&_&_&_&_&_&_&Order).
pose proof State as(((((_&_&PlBs&_) & (idx&hh&key&j&bs0&tab&_&_&_&_&_&_&_&Gap& (Bo&_) &_) &_) &_) &_) &_).
pose proof(low_spot_up start pl bo PlSpot ltac:(lia))as BoSpot.
pose proof(YJ _ _(proj1 M)_ _ Root)as C.
assert(Above:forall hp,Yn site hp ->w2n arr<=w2n hp).
{ destruct(YjAe start en bo arr pl rows n bs cell M(Yac _ _ _ D)Root State)as(buf&v&prev&Inner&hp0&registry&oldRegions&private& (_&_&_& (top&Pt&_&Max&_) &_) &_).
destruct State as((((_&_& (h&l&buf' &items&index&H&_&_&_&Low&High&_) &_) &_) &_) &_).
unfold Yn in H,Pt;rewrite Pt in H;injection H as<-.
exact(YjAa en site arr top C Seen Pt ltac:(lia)Max). }
pose proof(eq_trans(proj2(Yai _ _(proj1 block_output_name_checked)_ _ _ _ C(eq_refl:keeps_key(strlit "bo")Yn6 Yaf=true)Visit))Bo)as Bc.
pose proof(reached_trans _ _ _ _ _ _ Root Seen)as RSite.
assert(Msg:reached QG.entry_call start Ybe(set_locals ls(dec_clock site)))by(eapply reached_child;[exact RSite|eapply bound_run;exact Entry]).
destruct(Yzc _ _ _(YJ _ _(proj1 M)_ _ Msg)Body)as(out& -> &Ptr&_).
destruct Prefix as(cut&Run&Frame&Clock).
pose proof(evaluate_clock _ _ _ _ Inc)as Tinc.
pose proof(reached_trans _ _ _ _ _ _ Root Visit)as Cont.
pose proof(YjIk input ctxt s0 k lower caller cut D M(Yac _ _ _ D)Cont U P Run ltac:(lia)en bs pl rows n bo arr cell u Root State Sel Scan)as Steps.
assert(Exits:YjHG start caller lower bs pl rows n bo arr).
{ intros body K x y ret R E T. pose proof(evaluate_clock _ _ _ _ E)as L.
refine(YjHQ input ctxt s0 k lower x y body ret bs pl rows n bo arr D U P(path_mapped _ _ _ _(path_mapped _ _ _ _ M Cont)R)_ K E T(YjHT start en caller x body bo arr pl rows n bs cell C Places State Sk Visit R(Steps body K x R))).
intros ->;exact(YjIt start caller x(proj1 M)Cont R). }
assert(Leaves:forall tx outer src,YjII caller tx outer src).
{ intros tx0 outer src body K x y ret R E.
pose proof(YaP _ _ _ _ R)as Cost;rewrite Run,E in Cost;cbn[snd]in Cost.
pose proof(evaluate_clock _ _ _ _ E)as L.
refine(YjI8 input ctxt s0 k lower x y body ret bs pl rows n bo arr D U P(path_mapped _ _ _ _(path_mapped _ _ _ _ M Cont)R)_ K E ltac:(lia) (YjHT start en caller x body bo arr pl rows n bs cell C Places State Sk Visit R(Steps body K x R))tx0 outer src).
intros ->;exact(YjIt start caller x(proj1 M)Cont R). }
assert(Scratch:Yb6 caller Yc1 Yc0 YG).
{ rewrite Name;exact(proj2(YdUJ start _ mid out M(Yac _ _ _ D)Msg Body)). }
pose proof(proj1 PlSpot)as Front.
destruct(YjIj start en caller u bo arr pl rows n bs cell M(Yac _ _ _ D)Root State(reached_trans _ _ _ _ _ _ Visit Reach)Order KeyBound Reach ltac:(lia)Scratch(path_mapped _ _ _ _ M Cont)cut Run Frame Leaves(YjHw input ctxt s0 k lower caller cut D M(Yac _ _ _ D)Cont U P Run ltac:(lia)u Frame bs pl rows n bo arr)Sel Scan)as(Sites&Link).
split;[exact Sel|split;[exact Sites|split;[exact Link|]]].
pose proof(YjHH start caller cut lower bs pl rows n bo arr(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Root Visit))Run ltac:(lia)Exits)as Accounts.
subst caller.
pose proof(YjHD start first site mid cut u ls out lower bo arr pl rows n bs rcs M(Yac _ _ _ D)U P RSite Entry Body Time(reached_trans _ _ _ _ _ _ Root Visit)Run Frame Bc BoSpot Order(Above out Ptr)Seed Cell Init Layout Accounts)as Keep.
split.
- intros a A;refine(eq_trans(Keep a _ _) (Count a A)).
+apply(low_spot_up start pl a PlSpot).
destruct A as[<-|[<-|[<-|[<-|[]]]]];rewrite Yo by(pose proof(w2n_lt arr);lia);lia.
+destruct A as[<-|[<-|[<-|[<-|[]]]]];unfold YjH9;first[solve[right;auto]|left;rewrite Yo by(pose proof(w2n_lt arr);lia);lia].
- intros b key0 a R K Lookup Spot Lo Hi.
assert(CA:YjH9 bs bo a)by(left;lia).
exact(eq_trans(Keep a Spot CA)(After b key0 a R K Lookup Spot Lo Hi)).
Qed.
End QAK.
Module QzI.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QdB Qb2 QkK Qel Qq7 QJ Qae Qab QQ QN QT Qad.
Open Scope N_scope.
Import Qat QZ Qcc.
Import Qiz.
Import Q2t QbO Qa8 Qau Qpv QaT Qbh Qbl Qb2 Q2B QbC QcA Qcy QBs Q3i Qgi.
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
Import QeL QJ SiteTracker QQ QN QT Qad Qae.
Import QZ QbY Qc7 Qgn QaM Qab QXc.
Import Qgi.
Import QaL QaZ QaP.
Import QY1 ProtectedGlobal Qcc.
Import HostMemory.
Import Q15 Q3u Qat Qau Qct QBs QDo Q3h.
Local Opaque evaluate guestAst Yi.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QzH Qwr Q3i Q2B.
  Definition YjIz(s:S)hp bo arr pl rows n bs c raw rdata rn rcap stable sdata sn scap:=let V:=Yh6 raw rdata rcap stable sdata scap in Yn s hp/\YbT s bo arr pl rows n bs c/\ Yao s bo 40 raw/\Yao s bo 72 stable/\ YHK s raw rdata rn rcap hp/\YHK s stable sdata sn scap hp/\ YU raw 24 stable 24/\YU rdata(8*rcap)stable 24/\ YEb s hp bs bo arr c V/\YRs s hp arr V.
Lemma YjJ0(s:S)hp bo arr pl rows n bs c raw rdata rn rcap stable sdata sn scap:YjIz s hp bo arr pl rows n bs c raw rdata rn rcap stable sdata sn scap ->YjIU s bo arr pl rows n bs.
Proof. intros V;exists c,raw,rdata,rn,rcap,stable,sdata,sn,scap,hp;exact V. Qed.
Definition header_word(l a:word 64):=exists off,(off=0 \/off=8 \/off=16) /\a=(l+n2w off)%w.
  Definition YjJ1(s:S)hp bs pl rows n bo arr c raw stable a:=catalog_read_word s hp bs pl rows n bo arr c a \/a=(bo+n2w 40)%w \/a=(bo+n2w 72)%w \/header_word raw a \/header_word stable a.
Lemma YjJ2(s:S)hp bs pl rows n bo arr c a:cache_row_read s hp bs pl rows n bo arr a ->catalog_read_word s hp bs pl rows n bo arr c a.
Proof.
intros[w W|log buf items tab b len w G B I Sg W];[now apply read_block|].
eapply read_table;[exact(proj1(proj1 G tab I))|exact Sg|exact W|left;eauto 7].
Qed.
  Definition YjJ3(s t:S)(hp top arr:word 64):=forall world item,Yb0 t top world item ->forall b len,YV item b len ->w2n arr+128<=w2n b ->w2n hp<=w2n b \/exists w old,Yb0 s hp w old/\YV old b len.
Lemma YjJ4(s t:S)l data count cap hp top: (forall a,header_word l a ->memory t a=memory s a) ->w2n hp<=w2n top<=w2n Yy ->YHK s l data count cap hp ->YHK t l data count cap top.
Proof.
intros Keep Span((A&B&C) &Pos&Sz&Hd&End);split;[|repeat split;first[assumption|lia]].
unfold Yfa,Yl in*;split;[|split];rewrite Keep;try assumption;match goal with|-header_word l(l+n2w ?o)%w=>exists o;auto end.
Qed.
Lemma YjJ5(s:S)hp bo arr pl rows n bs c raw rdata rn rcap stable sdata sn scap b len:YjIz s hp bo arr pl rows n bs c raw rdata rn rcap stable sdata sn scap ->Yh6 raw rdata rcap stable sdata scap b len ->w2n b+len<=w2n hp.
Proof.
intros(_&_&_&_& (_&_&_&R1&R2) & (_&_&_&S1&S2) &_) [(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]];lia.
Qed.
Theorem YjJ6(s t:S)hp top bo arr pl rows n bs c raw rdata rn rcap stable sdata sn scap:mapped s ->w2n bs+80<=w2n bo ->YjIz s hp bo arr pl rows n bs c raw rdata rn rcap stable sdata sn scap ->Yn t top ->w2n hp<=w2n top<=w2n Yy ->memaddrs t=memaddrs s ->be t=be s -> (forall k,List.In k Yhh ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) -> (forall a,YjJ1 s hp bs pl rows n bo arr c raw stable a ->memory t a=memory s a) ->YjJ3 s t hp top arr ->YjIz t top bo arr pl rows n bs c raw rdata rn rcap stable sdata sn scap.
Proof.
intros M Order At Top Span D B Keys Keep Origin.
pose proof(fun b len=>YjJ5 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ b len At)as Fit.
destruct At as(H&Cat&SlotR&SlotS&FitR&FitS&Heads&Tail& (Low&Rows&Index&W) &Cache).
destruct W as(dir&parts&records&zones&buf&floor&W&Protect).
set(V:=Yh6 raw rdata rcap stable sdata scap)in*.
assert(BsHp:w2n bs+80<=w2n hp).
{ assert(R:V raw 24)by(left;auto);pose proof(Low raw 24 R);pose proof(Fit raw 24 R);lia. }
pose proof Cat as(_&_&Idx&_).
pose proof W as(Dir&Views&Addr&Range&Buf&KeyEnd&Block&Cell&Buffer&KeyReg).
assert(PeerKeep:forall log buf0 items,Yd6 s hp(YEp bs pl rows n log bo arr buf0)items ->List.Forall2(YaV s bs)(block_rows++[YaJ])items ->forall q,List.In q items ->YaD s hp q ->forall b len,YV q b len ->forall a,YC b len a ->memory t a=memory s a).
{ intros;apply Keep;left;apply YjJ2;eapply cache_segment;eassumption. }
assert(HeadKeep:forall a,YC bs 80 a ->memory t a=memory s a)by(intros;apply Keep;left;apply read_block;assumption).
assert(IndexKeep:forall q,FLOOKUP(globals s)(Yag false)=Some(ValWord(Yq q)) ->YaD s hp q ->forall b len,YV q b len ->forall a,YC b len a ->memory t a=memory s a)by(intros;apply Keep;left;eapply read_table;[eassumption|eassumption|eassumption|right;left;assumption]).
assert(DirKeep:forall b len,YeK s hp dir parts records zones b len ->forall a,YC b len a ->memory t a=memory s a)by(intros;apply Keep;left;eapply read_directory;eassumption).
assert(Name:forall k,List.In k Yhh ->FLOOKUP(globals t)k=FLOOKUP(globals s)k)by exact Keys.
assert(Kin:forall k,List.In k[strlit "journal";strlit "bal_key_buf";strlit "bal_accounts";Yag false] ->FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros k I;apply Name;unfold Yhh;cbn[List.In]in I|-*;tauto. }
assert(Next:YbT t bo arr pl rows n bs c).
{ refine(YjIQ s t bo arr pl rows n bs c hp top dir parts records zones buf floor M H Top Span D B _ _ HeadKeep PeerKeep IndexKeep _ W DirKeep Keys Cat).
- intros off O;apply Keep;left;apply read_payload,O.
- intros off O;apply Keep;left;apply read_output,O.
- intros tab0 Slot arrays Ready b len Sg a I.
destruct Idx as(h1&log1&buf0&items&r&Old1&_&_&_&_&_&R&Group&_).
unfold Yn in Old1;rewrite H in Old1;injection Old1 as<-.
destruct(Ybq s bs _ items YaJ R ltac:(apply in_or_app;right;now left))as(pre&peer&post&Formula& (Cl&Width&Stride)).
assert(In:List.In peer items)by(rewrite Formula;apply in_or_app;right;now left).
assert(PE:YaD s hp peer)by exact(proj1(proj1 Group peer In)).
assert(A:Yq peer=tab0).
{ destruct Cl as(_&X);change(Yl s bs 72=Word(Yq peer))in X;congruence. }
assert(E:Ynm tab0 arrays=peer)by(apply(Ya9 s hp hp _ _(YaQ s hp _ Ready)(YaQ s hp peer PE));exact(eq_sym A)).
rewrite E in Sg;exact(PeerKeep log1 buf0 items Group R peer In PE b len Sg a I). }
assert(NewDir:YcW t top dir parts records zones).
{ refine(Yp8 s t hp top dir parts parts records zones Dir M D B Top(proj1 Span)(or_introl eq_refl)_ DirKeep).
apply Kin;cbn;tauto. }
split;[exact Top|split;[exact Next|]].
split;[split;[rewrite D;exact(proj1 SlotR)|unfold Yl;rewrite Keep by(right;now left);exact(proj2 SlotR)]|].
split;[split;[rewrite D;exact(proj1 SlotS)|unfold Yl;rewrite Keep by(right;right;now left);exact(proj2 SlotS)]|].
split;[apply(YjJ4 s t _ _ _ _ hp top);[intros;apply Keep;right;right;right;now left|exact Span|exact FitR]|].
split;[apply(YjJ4 s t _ _ _ _ hp top);[intros;apply Keep;do 4 right;assumption|exact Span|exact FitS]|].
split;[exact Heads|split;[exact Tail|split]].
- split;[exact Low|split;[|split]].
+exact(Yiw4 s t bs pl rows n bo arr c hp _ Cat H D B(fun a R=>Keep a(or_introl(YjJ2 _ _ _ _ _ _ _ _ c a R)))Rows).
+intros r Nm Ready.
destruct Idx as(h1&log1&buf0&items&r0&Old1&_&_&_&_&_&_&_&_&_&Nm0&_&_&Ready0&_).
unfold Yn in Old1;rewrite H in Old1;injection Old1 as<-.
assert(ReadyT:YaD t top r0).
{ destruct Ready0 as(Base&Wd&Wide&Content);split;[exact Base|split;[exact Wd|split;[exact Wide|]]].
refine(Yf8 s t hp top _ _ _(table_lanes r0)_ Content(proj1 Span)Wd eq_refl D B _).
intros b len a Seg Word;exact(IndexKeep r0 Nm0(conj Base(conj Wd(conj Wide Content)))b len Seg a Word). }
assert(E:r=r0).
{ apply(Ya9 t top top r r0(YaQ t top r Ready)(YaQ t top r0 ReadyT)).
rewrite(Kin(Yag false))in Nm by(cbn;tauto);rewrite Nm0 in Nm;injection Nm as E;now symmetry. }
subst r;exact(Index r0 Nm0 Ready0).
+exists dir,parts,records,zones,buf,floor;split;[|exact Protect].
split;[exact NewDir|split;[|split;[exact Addr|split;[lia|]]]].
*refine(proj2(Yedp s t bs pl rows n bo arr hp top H Top(proj1 Span)_ D B HeadKeep PeerKeep IndexKeep(Kin _ _)(Kin _ _)(Kin _ _)Idx)parts records zones Views);first[exact BsHp|cbn;tauto].
*split;[rewrite Kin by(cbn;tauto);exact Buf|auto].
- intros world item Live b len Seg High p k In.
destruct(Origin world item Live b len Seg High)as[New|(w&old&Was&Segment)].
+pose proof(Fit p k In);unfold YU;lia.
+exact(Cache w old Was b len Segment High p k In).
Qed.
End QzI.
Module Q44.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QdB Qeu QoN Qq7 QJ Qae Qaa Qab Qan QQ QN QT Qad.
Open Scope N_scope.
Import Qat QZ Qcc.
Import Qiz.
Import QbO Qa8 Qau Qpv QbG QaT Qbl Q2B QbC QcA Qcy Qeu QBs Q3i.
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
Import QeL QJ SiteTracker QQ QN QT Qad Qae.
Import QZ Qan Qaa QbY Qc7 Qgn QaM Qab QXc.
Import QaZ QaP.
Import QY1 ProtectedGlobal Qcc.
Import HostMemory.
Import Q15 Q3u Qat Qau QeJ Qct QBs QDo Q3h QpM.
Local Opaque evaluate guestAst Yi.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QzH Qwr QzI QcD Qpv QbG.
  Lemma YjJ7(s:S)hp bs pl rows n bo arr c lo:Yn s hp ->YbT s bo arr pl rows n bs c ->lo<=w2n pl ->lo<=w2n bo ->w2n bs+80<=w2n bo ->forall a,catalog_read_word s hp bs pl rows n bo arr c a ->lo<=w2n a.
Proof.
intros H Cat Pl Bo Order a R.
pose proof Cat as((_&PlLow&PlEnd&_) & (idx&h0&key&log0&hdr&tab0&_&_&_&_&_&_&_&BoEnd&_) & (h&log&buf&items&r&Ptr&_&_&_&BufLo&BufHi&Bind&Group&_&Bounds&Name&_&RLow&RReady&_) &_).
unfold Yn in Ptr;rewrite H in Ptr;injection Ptr as<-.
assert(Small:w2n bo+88<dimword 64)by(pose proof(w2n_lt arr);lia).
assert(Row:forall q,List.In q items ->w2n bs+80<=w2n(Yq q)).
{ intros q In;pose proof(proj1 Group q In)as(Ready&Sep).
assert(Seg:YV q(Yq q)88)by(left;split;reflexivity).
assert(Own:YEp bs pl rows n log bo arr buf(n2w 88)(w2n bs+80-88))by(unfold YEp,YbC;right;right;right;right;right;auto).
pose proof(Sep _ _ _ _ Own Seg)as Apart.
unfold YU in Apart;change(w2n(n2w 88:word 64))with 88 in Apart.
pose proof(proj1 Ready)as Min;unfold sourceBase in Min;lia. }
destruct R as[off O|off O|a I|tab b len a Ready Seg I Which|dir parts records zones floor b len a Dir Views Address Floor Cell Piece I].
- destruct O as[->| ->];rewrite Yo by lia;lia.
- destruct O as[->| ->];rewrite Yo by lia;lia.
- unfold YC in I;lia.
- pose proof(Yt3 s hp tab Ready b len Seg)as Head.
enough(w2n bs+80<=w2n(Yq tab))by(unfold YC in I;lia).
destruct Which as[(log1&buf1&xs&G1&B1&In)|[Nm|(d&arrays&Slot& ->)]].
+assert(xs=items)by(exact(Yvv s hp hp bs _ xs items B1 Bind(fun q Q=>proj1(proj1 G1 q Q))(fun q Q=>proj1(proj1 Group q Q)))).
subst xs;exact(Row tab In).
+rewrite Name in Nm;injection Nm as E;rewrite<-E;lia.
+destruct(Ybq s bs _ items YaJ Bind ltac:(apply in_or_app;right;now left))as(pre&peer&post&Formula& ((_&X) &_)).
change(Yl s bs 72=Word(Yq peer))in X;rewrite X in Slot;injection Slot as E.
change(Yq(Ynm d arrays))with d;rewrite<-E.
apply Row;rewrite Formula;apply in_or_app;right;now left.
- pose proof(Yvw s hp dir parts records zones floor(proj2(proj2(proj2(proj2(proj2 Dir)))))Address b len Piece).
unfold YC in I;lia.
Qed.
  Lemma YjJ8(start s t:S)hp top bs arr:YdS start s bs arr ->Yn s hp ->w2n hp<=w2n top ->memaddrs t=memaddrs s ->be t=be s ->FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals s)(strlit "ws") -> (forall a,w2n YG<=w2n a ->w2n a+8<=w2n hp ->w2n a+8<=w2n bs \/w2n arr+128<=w2n a ->memory t a=memory s a) ->YjJ3 s t hp top arr.
Proof.
intros(h&world&item&Ptr&Work&Cache&Place&Gap)H Grow D B Name Keep w q Live b len Seg High.
unfold Yn in Ptr;rewrite H in Ptr;injection Ptr as<-.
pose proof Work as(Low&_).
pose proof(YlJ s hp world item(N.le_trans sourceBase(w2n YG)_ ltac:(vm_compute;discriminate)Low)Cache)as Fit.
pose proof Cache as(_& (_&Slot) &_&Room&Ready).
destruct Place as(lo&hi&Min&Forest).
pose proof Forest as(tab&_&_&_&_&Eq&End&_).
unfold Yl in Slot;rewrite Eq in Slot;injection Slot as ->.
assert(Next:Yb0 t top world item).
{ refine(YiZ s t hp top world item Cache Grow Name D B _).
intros p k a Reg[L R];specialize(Fit p k Reg);apply Keep;[|lia|].
- destruct Reg as[(-> & ->)|Sg];[lia|].
pose proof(Yt3 s hp item Ready p k Sg);lia.
- destruct Reg as[(-> & ->)|Sg];[left;lia|destruct(Gap p k Sg)as[E|(E&_)];lia]. }
destruct Next as(W1& (_&S1) &_&_&R1).
destruct Live as(W2& (_&S2) &_&_&R2).
rewrite W1 in W2;injection W2 as<-;rewrite S1 in S2;injection S2 as E.
assert(q=item)by exact(Ya9 t top top q item(YaQ t top q R2) (YaQ t top item R1)(eq_sym E)).
subst q;right;exists world,item;exact(conj Cache Seg).
Qed.
Theorem YjJ9(start s t:S)hp top bo arr pl rows n bs c raw rdata rn rcap stable sdata sn scap(hit:word 64->Prop):mapped s ->w2n bs+80<=w2n bo ->w2n YG<=w2n pl ->YdS start s bs arr ->YjIz s hp bo arr pl rows n bs c raw rdata rn rcap stable sdata sn scap ->Yn t top ->w2n hp<=w2n top<=w2n Yy ->memaddrs t=memaddrs s ->be t=be s -> (forall k,List.In k Yhh ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals s)(strlit "ws") -> (forall a,w2n YG<=w2n a ->w2n a+8<=w2n hp ->~hit a ->memory t a=memory s a) -> (forall a,hit a ->w2n bo<=w2n a/\w2n a+8<=w2n arr) -> (forall a,hit a ->~YjJ1 s hp bs pl rows n bo arr c raw stable a) ->YjIz t top bo arr pl rows n bs c raw rdata rn rcap stable sdata sn scap/\ forall P,YuN s bs P ->YuN t bs P.
Proof.
intros M Order Front Live At Top Span D B Keys Ws Keep Where Miss.
pose proof(fun b len=>YjJ5 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ b len At)as Fit.
pose proof At as(H&Cat&_&_&_&_&_&_& (Low&_) &_).
assert(PlBs:w2n pl+64<=w2n bs)by(pose proof Cat as((_&_&E&_) &_);exact E).
assert(Raw:Yh6 raw rdata rcap stable sdata scap raw 24)by(left;auto).
assert(Stb:Yh6 raw rdata rcap stable sdata scap stable 24)by(right;right;left;auto).
pose proof(Low _ _ Raw);pose proof(Low _ _ Stb);pose proof(Fit _ _ Raw);pose proof(Fit _ _ Stb).
assert(Hd:forall l a,w2n bo+88<=w2n l ->w2n l+24<=w2n hp ->header_word l a ->w2n YG<=w2n a/\w2n a+8<=w2n hp).
{ intros l a Lo Hi(off&O& ->);destruct O as[->|[->| ->]];rewrite Yo by(pose proof(w2n_lt hp);lia);lia. }
assert(Reads:forall a,YjJ1 s hp bs pl rows n bo arr c raw stable a ->memory t a=memory s a).
{ intros a R;enough(w2n YG<=w2n a/\w2n a+8<=w2n hp)by(apply Keep;[tauto|tauto|exact(fun X=>Miss a X R)]).
destruct R as[R|[->|[->|[R|R]]]].
+split;[exact(YjJ7 s hp bs pl rows n bo arr c _ H Cat Front ltac:(lia)Order a R)|exact(Yedu s hp bs pl rows n bo arr c H Cat a R)].
+rewrite Yo by(pose proof(w2n_lt hp);lia);lia.
+rewrite Yo by(pose proof(w2n_lt hp);lia);lia.
+exact(Hd raw a ltac:(lia)ltac:(lia)R).
+exact(Hd stable a ltac:(lia)ltac:(lia)R). }
split.
2:{ intros P;exact(Yiw4 s t bs pl rows n bo arr c hp P Cat H D B(fun a R=>Reads a(or_introl(YjJ2 _ _ _ _ _ _ _ _ c a R)))). }
refine(YjJ6 s t hp top bo arr pl rows n bs c raw rdata rn rcap stable sdata sn scap M Order At Top Span D B Keys Reads _).
- refine(YjJ8 start s t hp top bs arr Live H(proj1 Span)D B Ws _).
intros a Lo Hi Off;apply Keep;[exact Lo|exact Hi|intro X;pose proof(Where a X);lia].
Qed.
  Corollary YjJA(start s t:S)hp top bo arr pl rows n bs c raw rdata rn rcap stable sdata sn scap:mapped s ->w2n bs+80<=w2n bo ->w2n YG<=w2n pl ->YdS start s bs arr ->YjIz s hp bo arr pl rows n bs c raw rdata rn rcap stable sdata sn scap ->Yn t top ->w2n hp<=w2n top<=w2n Yy ->memaddrs t=memaddrs s ->be t=be s -> (forall k,List.In k Yhh ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals s)(strlit "ws") -> (forall a,w2n YG<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a) ->YjIz t top bo arr pl rows n bs c raw rdata rn rcap stable sdata sn scap/\ forall P,YuN s bs P ->YuN t bs P.
Proof.
intros M O P L A T Sp D B K W Keep.
refine(YjJ9 start s t hp top bo arr pl rows n bs c raw rdata rn rcap stable sdata sn scap(fun _=>False)M O P L A T Sp D B K W(fun a X Y _=>Keep a X Y)_ _);intros a[].
Qed.
End Q44.
Module Q5b.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QdB Qeu QoN Qq7 QcJ QJ Qae Qaa Qab Qan QQ QN QT Qad.
Open Scope N_scope.
Import Qat QZ.
Import Q1J QOs Qiz QkD QDK.
Import QbO Qa8 Qau Qpv QbG QaT Qbl Q2B QbC QcA Qcy Qeu QBs Q3i Qhj Qlu.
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
Import QeL QJ SiteTracker QQ QN QT Qad Qae.
Import QZ Qan Qaa QbY Qc7 Qgn QaM Qab QXc.
Import QaZ QaP.
Import QY1 QkD ProtectedGlobal.
Import HostMemory.
Import Q15 Q3u Qat Qau QeJ QBs QDo Q3h QpM.
Local Opaque evaluate guestAst Yi.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QzH Qwr QzI Q44 Qhj Qpv QbG QcJ Qhi Qlu QOs Q1J QkD.
Lemma store_misses(s:S)hp bo arr pl rows n bs c raw rdata rn rcap stable sdata sn scap(dst:word 64):YjIz s hp bo arr pl rows n bs c raw rdata rn rcap stable sdata sn scap ->w2n bs+80<=w2n bo ->w2n bo<=w2n dst ->w2n dst+8<=w2n arr -> (forall off,List.In off[40;56;64;72] ->dst<>(bo+n2w off)%w) -> ~header_word raw dst ->~header_word stable dst ->YuN s bs(fun items=>forall r,List.In r items ->forall b len,YV r b len ->~YC b len dst) -> ~YjJ1 s hp bs pl rows n bo arr c raw stable dst.
Proof.
intros(H&Cat&_)Order Lo Hi Slots Raw Stb Rows R.
pose proof Cat as((_&PlLow&PlEnd&_) &_& (h&log&buf&items&r&Ptr&_&_&_&BufLo&BufHi&Bind&Group&_&Bounds&Name&_&RLow&RReady&_) &_).
unfold Yn in Ptr;rewrite H in Ptr;injection Ptr as<-.
assert(Peer:forall q,List.In q items ->forall b len,YV q b len ->~YC b len dst)by(exact(Rows hp items Bind(fun q Q=>proj1(proj1 Group q Q)))).
destruct R as[R|[E|[E|[E|E]]]];[|exact(Slots 40 ltac:(cbn;tauto)E)|exact(Slots 72 ltac:(cbn;tauto)E)|exact(Raw E)|exact(Stb E)].
remember dst as a eqn:Ea.
destruct R as[off O|off O|a I|tab b len a Ready Seg I Which|dir parts records zones floor b len a Dir Views Address Floor Cell Piece I].
- assert(w2n(pl+n2w off)%w=w2n pl+off)by(apply Yo;pose proof(w2n_lt bs);lia);lia.
- refine(Slots off _ eq_refl);destruct O as[->| ->];cbn;tauto.
- unfold YC in I;lia.
- destruct Which as[(log1&buf1&xs&G1&B1&In)|[Nm|(d&arrays&Slot& ->)]].
+assert(xs=items)by(exact(Yvv s hp hp bs _ xs items B1 Bind(fun q Q=>proj1(proj1 G1 q Q))(fun q Q=>proj1(proj1 Group q Q)))).
subst xs;exact(Peer tab In b len Seg I).
+rewrite Name in Nm;injection Nm as E.
pose proof(Yt3 s hp tab Ready b len Seg)as Head.
rewrite<-E in Head;unfold YC in I;lia.
+destruct(Ybq s bs _ items YaJ Bind ltac:(apply in_or_app;right;now left))as(pre&peer&post&Formula& ((_&X) &_)).
change(Yl s bs 72=Word(Yq peer))in X;rewrite X in Slot;injection Slot as E.
assert(In:List.In peer items)by(rewrite Formula;apply in_or_app;right;now left).
assert(Q:Ynm d arrays=peer)by(apply(Ya9 s hp hp _ _(YaQ s hp _ Ready)(YaQ s hp peer(proj1(proj1 Group peer In))));exact(eq_sym E)).
rewrite Q in Seg;exact(Peer peer In b len Seg I).
- pose proof(Yvw s hp dir parts records zones floor(proj2(proj2(proj2(proj2(proj2 Dir)))))Address b len Piece).
unfold YC in I;lia.
Qed.
Lemma YjJB(l a:word 64):w2n l+24<=dimword 64 ->header_word l a ->w2n l<=w2n a/\w2n a+8<=w2n l+24.
Proof. intros B(off&O& ->);destruct O as[->|[->| ->]];rewrite Yo by lia;lia. Qed.
  Theorem YjJC(start s t:S)hp bo arr pl rows n bs c raw rdata rn rcap stable sdata sn scap p r:mapped s ->w2n bs+80<=w2n bo ->w2n YG<=w2n pl ->w2n Yy>=w2n hp ->List.In p(invariant_sites YL5 Yb4) ->YdK0 p=true ->YdS start s bs arr ->YjIz s hp bo arr pl rows n bs c raw rdata rn rcap stable sdata sn scap ->evaluate(p,s)=(r,t) ->Yl t bo 32=Yl s bo 32/\YjIz t hp bo arr pl rows n bs c raw rdata rn rcap stable sdata sn scap/\ forall P,YuN s bs P ->YuN t bs P.
Proof.
intros M Order Front Limit In Site Live At Run.
assert(Member:List.In p(filter YdK0(invariant_sites YL5 Yb4)))by(apply filter_In;auto).
rewrite receipt_counter_sites_checked in Member;apply in_map_iff in Member as([off name] & <- &Choice).
assert(Small:List.In off[0;8;16;48])by(cbn[YdJz List.In]in Choice;destruct Choice as[E|[E|[E|[E|[]]]]];injection E as<- <-;cbn;tauto).
pose proof(fun b len=>YjJ5 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ b len At)as Fit.
pose proof At as(H&Cat&_&_&_&_&_&_& (Low&_) &_).
pose proof Cat as(_& (idx&h&key&log0&hdr&tab0&_&_&_&_&_&_&_&BoArr& (Bo&_) &_) &Ix&_).
destruct(Yedl s t bo off name r Bo Run)as(G&Word).
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
assert(Fits:w2n bo+88<dimword 64)by(pose proof(w2n_lt arr);lia).
assert(Dst:w2n(bo+n2w off)%w=w2n bo+off)by(cbn in Small;apply Yo;lia).
assert(Raw:Yh6 raw rdata rcap stable sdata scap raw 24)by(left;auto).
assert(Stb:Yh6 raw rdata rcap stable sdata scap stable 24)by(right;right;left;auto).
pose proof(Low _ _ Raw);pose proof(Low _ _ Stb);pose proof(Fit _ _ Raw);pose proof(Fit _ _ Stb).
pose proof(w2n_lt hp)as HpB.
assert(Bound:off<=48)by(cbn in Small;lia).
split.
{ unfold Yl;apply Word;intro E;apply(f_equal w2n)in E;rewrite Dst,Yo in E by lia;cbn in Small;lia. }
refine(YjJ9 start s t hp hp bo arr pl rows n bs c raw rdata rn rcap stable sdata sn scap(fun a=>a=(bo+n2w off)%w)M Order Front Live At ltac:(unfold Yn;rewrite G;exact H)ltac:(lia)D B(fun k _=>f_equal(fun g=>FLOOKUP g k)G) (f_equal(fun g=>FLOOKUP g(strlit "ws"))G) (fun a _ _ Ne=>Word a Ne)_ _).
- intros a ->;rewrite Dst;lia.
- intros a ->;refine(store_misses s hp bo arr pl rows n bs c raw rdata rn rcap stable sdata sn scap _ At Order _ _ _ _ _ _);[rewrite Dst;lia|rewrite Dst;lia| | | |].
+intros o O E;apply(f_equal w2n)in E;rewrite Dst,Yo in E by(cbn in O;lia).
cbn in Small,O;lia.
+intro X;pose proof(YjJB raw _ ltac:(lia)X);lia.
+intro X;pose proof(YjJB stable _ ltac:(lia)X);lia.
+destruct Ix as(h1&log&buf&items&q&Ptr&_&_&_&_&_&Bind&Group&_).
intros h2 xs Bx Rx x Ix b len Seg I.
assert(xs=items)by(exact(Yvv s h2 h1 bs _ xs items Bx Bind Rx(fun q Q=>proj1(proj1 Group q Q)))).
subst xs.
assert(Own:YEp bs pl rows n log bo arr buf bo 72)by(unfold YEp,YbC,journal_output_regions,YL8;auto 12).
pose proof(proj2(proj1 Group x Ix)_ _ _ _ Own Seg)as Apart.
unfold YU in Apart;unfold YC in I;lia.
Qed.
  Theorem YjJD(start s t:S)hp bo arr pl rows n bs c raw rdata rn rcap stable sdata sn scap(dst:word 64):mapped s ->w2n bs+80<=w2n bo ->w2n YG<=w2n pl ->w2n Yy>=w2n hp ->YdS start s bs arr ->YpL s bs bo arr ->YjIz s hp bo arr pl rows n bs c raw rdata rn rcap stable sdata sn scap ->w2n bo+88<=w2n dst ->w2n dst+8<=w2n arr ->YU raw 24 dst 8 ->YU stable 24 dst 8 ->globals t=globals s ->memaddrs t=memaddrs s ->be t=be s ->(forall a,a<>dst ->memory t a=memory s a) ->YjIz t hp bo arr pl rows n bs c raw rdata rn rcap stable sdata sn scap/\ forall P,YuN s bs P ->YuN t bs P.
Proof.
intros M Order Front Limit Live Sep At Lo Hi Ra Sa G D B Word.
pose proof(fun b len=>YjJ5 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ b len At)as Fit.
pose proof At as(H&_).
assert(Raw:Yh6 raw rdata rcap stable sdata scap raw 24)by(left;auto).
assert(Stb:Yh6 raw rdata rcap stable sdata scap stable 24)by(right;right;left;auto).
pose proof(Fit _ _ Raw);pose proof(Fit _ _ Stb);pose proof(w2n_lt hp);pose proof(w2n_lt arr).
refine(YjJ9 start s t hp hp bo arr pl rows n bs c raw rdata rn rcap stable sdata sn scap(fun a=>a=dst)M Order Front Live At ltac:(unfold Yn;rewrite G;exact H)ltac:(lia)D B(fun k _=>f_equal(fun g=>FLOOKUP g k)G) (f_equal(fun g=>FLOOKUP g(strlit "ws"))G) (fun a _ _ Ne=>Word a Ne)_ _).
- intros a ->;lia.
- intros a ->;refine(store_misses s hp bo arr pl rows n bs c raw rdata rn rcap stable sdata sn scap _ At Order _ _ _ _ _ _);[lia|lia| | | |].
+intros o O E;apply(f_equal w2n)in E;rewrite Yo in E by(cbn in O;lia);cbn in O;lia.
+intro X;pose proof(YjJB raw _ ltac:(lia)X);unfold YU in Ra;lia.
+intro X;pose proof(YjJB stable _ ltac:(lia)X);unfold YU in Sa;lia.
+intros h xs Bx Rx x Ix b len Seg I;pose proof(Sep h xs Bx Rx x Ix b len Seg)as Apart.
unfold YU,Ydl in Apart;unfold YC in I;lia.
Qed.
End Q5b.
Module QuD.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QdB Qq7 QJ Qae Qaa Qab Qan QQ QG QN QT Qac Qad Qag.
Open Scope N_scope.
Import Qat QZ Qcc.
Import QOs Qiz QkD QDK.
Import Qa8 Qau QaT Q2B QBs Q3i Qlu.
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
Import QeL QJ Qaq SiteTracker QU QG QQ QN QT Qad Qae.
Import QZ Qan Qag Qaa QbY Qak Qac Qcr Qyy Qc7 Qgn QaM Qab QXc.
Import Qav QaP.
Import QOS QY1 QkD ProtectedGlobal Qcc.
Import HostMemory.
Import Qag.
Import Q15 Q3u Qat Qau QeJ QBs QDo Q3h QpM.
Local Opaque evaluate guestAst Yi.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QzH Qwr QzI Q44 Q5b Qlu QOs Q41 Q4P QkD QEm QOS QDW QT0 Q06 Q42 Q1N Q4C QVJ QAP Qyy Q4Q Q2H Qdu QbD Qaj Qch Qan Qni QbA Qag Qav ProtectedGlobal.
  Fixpoint YjJE(p:prog 64):list(prog 64):=if YtS p then[]else match p with|Seq a b=>invariant_sites before_leaf a++YjJE b|Dec _ _ _ b=>YjJE b|DecCall _ _ _ _ b=>p::YjJE b|_=>[]end.
Definition YjJF high:prog 64:=panLang.Store(YR6 high)(YXi high).
Definition YjJG name(p:prog 64):=match p with Call _ f _|DecCall _ _ f _ _=>negb(bool_decide(f=name))|_=>true end.
Example loop_sites_checked:filter YdJT(YjJE Yb4)=filter YdK0(invariant_sites YL5 Yb4)++[YjJF false;YjJF true] /\ forallb(YjJG(strlit "clear_account_preserving_balance"))(YjJE Yb4)=true.
Proof. vm_compute;split;reflexivity. Qed.
Lemma YjJH(root:prog 64)(s:S)(P:S->Prop)p:mapped s ->(forall x y,mapped x ->Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y) ->before_loop_check p=true -> (forall q,List.In q(YjJE p) ->YL5 q=true ->Yej root s P q) -> (forall q f args,List.In q(YjJE p) ->Yiw7 f=true ->YN q f args ->YcR root s P q f args) ->spine_ok root s P YtS p.
Proof.
intros M Transfer;induction p;cbn[before_loop_check spine_ok YjJE];lazymatch goal with|-context[if YtS ?q then _ else _]=>destruct(YtS q)eqn:Mark;[intros;exact Logic.I|]end;rewrite Bool.andb_true_iff;intros(Off&Check)Leaf Call;try discriminate Check.
- exact(IHp Check Leaf Call).
- apply Bool.andb_true_iff in Check as(A&B);apply Bool.andb_true_iff in A as(Run&Plain);split.
+refine(YeiC root s P Transfer before_leaf p1 _ Yiw7 _ M Run).
*intros q In L;apply Leaf;[apply in_or_app;now left|].
rewrite forallb_forall in Plain;specialize(Plain q In);unfold Yiw8 in Plain;now rewrite L in Plain.
*intros;eapply Call;try eassumption;apply in_or_app;now left.
+apply IHp2;[exact B|intros;apply Leaf;auto;apply in_or_app;now right|intros;eapply Call;try eassumption;apply in_or_app;now right].
- apply Bool.andb_true_iff in Check as(A&B);split.
+eapply Call;[now left|exact A|split;reflexivity].
+apply IHp;[exact B|intros;apply Leaf;auto;now right|intros;eapply Call;try eassumption;now right].
Qed.
Lemma YjJI(root:prog 64)(s:S)(P:S->Prop):mapped s ->forall mark p,spine_ok root s P mark p ->spine_ok root s(fun v=>mapped v/\P v)mark p.
Proof.
intros M mark.
assert(Ev:forall p(x:S)r y,mapped x ->evaluate(p,x)=(r,y) ->mapped y).
{ intros p x r y(C&D)E;destruct(evaluate_invariants _ _ _ _ E)as(Da&_&_&_&_&_&Co&_).
split;[rewrite Co;exact C|rewrite Da;exact D]. }
induction p;cbn[spine_ok];lazymatch goal with|-context[if mark ?q then _ else _]=>destruct(mark q);[tauto|]|_=>idtac end;try tauto;try(intros(A&B);split;[|auto]);try auto.
- intros x r y At(Mx&I)E Flow;split;[exact(Ev _ _ _ _ Mx E)|exact(A x r y At I E Flow)].
- intros x b ls rt r y At(Mx&I)Enter E Flow;split;[exact(Ev b(set_locals ls(dec_clock x))r y Mx E)|exact(A x b ls rt r y At I Enter E Flow)].
Qed.
Section Prefix.
Context(start caller:S)(bo arr pl rows n bs c raw rdata:word 64)(rn rcap:N)(stable sdata:word 64)(sn scap:N)(rcs:word 64).
Definition YJ5(u:S):=YdS start u bs arr/\exists hp,w2n hp<=w2n Yy/\ YjIz u hp bo arr pl rows n bs c raw rdata rn rcap stable sdata sn scap/\ YpL u bs bo arr/\Yl u bo 32=Word rcs.
Hypothesis Mapped:mapped caller.
Hypothesis Order:w2n bs+80<=w2n bo.
Hypothesis Front:w2n YG<=w2n pl.
Lemma ready_heap(s t:S)hp top:mapped s ->YJ5 s ->Yn s hp ->Yn t top ->w2n hp<=w2n top<=w2n Yy ->memaddrs t=memaddrs s ->be t=be s -> (forall k,List.In k Yhh ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals s)(strlit "ws") -> (forall a,w2n YG<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a) ->YJ5 t.
Proof.
intros M(Live&h&Lim&At&Rows&Slot)H T Span D B K W Keep.
pose proof At as(Ptr&Cat&_).
unfold Yn in Ptr;rewrite H in Ptr;injection Ptr as<-.
pose proof Cat as((_&_&PlBs&_) &_).
destruct(YjJA start s t hp top bo arr pl rows n bs c raw rdata rn rcap stable sdata sn scap M Order Front Live At T Span D B K W Keep)as(Next&Row).
split;[exact(Yivz start s t bs pl rows n bo arr c hp top Cat ltac:(lia)H T(proj1 Span)D B W Keep Live)|].
exists top;split;[exact(proj2 Span)|split;[exact Next|split;[exact(Row _ Rows)|]]].
pose proof(YjJ5 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ raw 24 At(or_introl(conj eq_refl eq_refl))).
pose proof At as(_&_&_&_&_&_&_&_& (Low&_) &_).
pose proof(Low raw 24(or_introl(conj eq_refl eq_refl))).
unfold Yl in*;rewrite Keep;[exact Slot| |];rewrite Yo by(pose proof(w2n_lt hp);lia);lia.
Qed.
Lemma YjJJ(s t:S):mapped s ->Yx t=Yx s ->memaddrs t=memaddrs s ->be t=be s ->YJ5 s ->YJ5 t.
Proof.
intros M E D B R;pose proof R as(_&hp&Lim& (H&_) &_).
pose proof(f_equal snd E:globals t=globals s)as G;pose proof(f_equal fst E:memory t=memory s)as W.
refine(ready_heap s t hp hp M R H _(conj(N.le_refl _)Lim)D B _ _ _);unfold Yn;intros;rewrite ?G,?W;auto.
Qed.
Lemma YjJK p args:YN p(strlit "lst_new")args ->YcR Yb4 caller YJ5 p(strlit "lst_new")args.
Proof.
intros _ u b ls rt r v At Live Enter E Done.
assert(Fn:FLOOKUP Yi(strlit "lst_new")=Some([(strlit "esz",One);(strlit "cap",One)],(Yh guestFn_lst_new,One)))by(vm_compute;reflexivity).
pose proof(path_mapped _ _ _ _ Mapped At)as Mu;pose proof Enter as(vs&A&L&_).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Mu)Fn L)as ->.
set(en:=set_locals ls(dec_clock u))in*.
pose proof(YjJJ u en Mu eq_refl eq_refl eq_refl Live)as Re.
pose proof Re as(_&hp&Lim& (H&_) &_).
destruct list_catalog_checks as(Marks&Heap&No&Keys).
destruct(evaluate_invariants _ _ _ _ E)as(D&_&Byte&_).
assert(Resume:Yb2b r)by(destruct r as[[| | | | | |]|];cbn in Done|-*;tauto).
destruct(YNX _ en v(w2n hp)r(proj1 Mu)Marks Heap No(ex_intro _ hp(conj H(conj(N.le_refl _)Lim)))E Resume)as(top&Next&Span).
refine(ready_heap en v hp top Mu Re H Next Span D Byte _ _(fun a _ End=>YdJY en v hp r a Mu H Lim End E)).
- intros k InK;rewrite List.forallb_forall in Keys;specialize(Keys k InK);apply Bool.andb_true_iff in Keys as(C&B).
exact(Yap _ _ C(_,en)(proj1 Mu)B r v E).
- assert(K:forallb(Qag.entry_ok(strlit "ws")YeiE)(functions guestAst) &&keeps_key(strlit "ws")YeiE(Yh guestFn_lst_new)=true)by(vm_compute;reflexivity).
apply Bool.andb_true_iff in K as(C&B);exact(Yap _ _ C(_,en)(proj1 Mu)B r v E).
Qed.
Lemma YjJL(s t:S)args b ls sh r:mapped s ->QJ.entry_call s(strlit "udiv_small5")args b ls sh ->evaluate(b,set_locals ls(dec_clock s))=(r,t) ->YJ5 s ->YJ5 t.
Proof.
intros M Enter Run Ready;pose proof Ready as(_&hp&Lim& (H&_) &_).
pose proof(YeP YdJS YZF division_has_no_guest_stores s _ _ _ _ _(proj1 M)Enter eq_refl)as Ex.
set(en:=set_locals ls(dec_clock s))in*.
assert(Mem:forall a,memory t a=memory s a).
{ intros a;refine(YhE b en a(proj1 M)_(b,en)(reached_root _ _)(checked_callee s _ _ _ _ _(proj1 M)Enter)r t Run).
split;intros;exfalso;match goal with X:reached b en ?q ?st|- _=>pose proof(YaU _ _ division_has_no_guest_stores b en q st(proj1 M)Ex X)as Bad;discriminate Bad end. }
assert(Closed:forallb(fun k=>forallb(Qag.entry_ok k YZF)(functions guestAst)) (strlit "heap_ptr"::strlit "ws"::Yhh)=true)by(vm_compute;reflexivity).
rewrite List.forallb_forall in Closed.
assert(Keys:forall k,List.In k(strlit "heap_ptr"::strlit "ws"::Yhh) ->FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros k In;pose proof(Closed k In)as Q.
exact(Yap k YZF Q(b,en)(proj1 M)(YBv k YZF Q s _ _ _ _ _(proj1 M)Enter eq_refl)r t Run). }
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
refine(ready_heap s t hp hp M Ready H _(conj(N.le_refl _)Lim)Dom Byte(fun k In=>Keys k(or_intror(or_intror In))) (Keys _(or_intror(or_introl eq_refl))) (fun a _ _=>Mem a)).
unfold Yn;rewrite Keys by(now left);exact H.
Qed.
Hypothesis Scratch:Yb6 caller Yc1 Yc0 YG.
Lemma YjJM p args:YN p(strlit "encode_receipt")args ->YcR Yb4 caller YJ5 p(strlit "encode_receipt")args.
Proof.
intros Here u b ls rt r v At Live Enter E Done.
assert(Fn:FLOOKUP Yi(strlit "encode_receipt")=Some([(strlit "tx_type",One);(strlit "succeeded",One);(strlit "cumulative_gas",One);(strlit "logs",One)],(Yh guestFn_encode_receipt,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(path_mapped _ _ _ _ Mapped At)as Mu;pose proof Enter as(vs&A&L&_).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Mu)Fn L)as ->.
set(en:=set_locals ls(dec_clock u))in*.
assert(Re:reached Yb4 caller(Yh guestFn_encode_receipt)en).
{ eapply reached_child;[exact At|];destruct p;cbn[YN]in Here;try contradiction;destruct Here as[-> ->];first[eapply called_run;exact Enter|eapply bound_run;exact Enter]. }
destruct r as[[| | | |rv|tag err|ev]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Done;subst tag;exfalso;exact(YdVD u args ls rt err v(proj1 Mu)Enter E). }
pose proof(YjJJ u en Mu eq_refl eq_refl eq_refl Live)as Ready.
pose proof Ready as(_&hp&Lim& (H&_) &_).
destruct encoder_catalog_checks as(Marks&Heap&No&Keys).
destruct(evaluate_invariants _ _ _ _ E)as(D&_&Byte&_).
destruct(YNX _ en v(w2n hp)_(proj1 Mu)Marks Heap No(ex_intro _ hp(conj H(conj(N.le_refl _)Lim)))E Logic.I)as(top&Next&Span).
refine(ready_heap en v hp top Mu Ready H Next Span D Byte _ _(YdV1 en v hp _ _ _ rv Mu H Lim(YdVK caller Mapped en Re Scratch)E)).
- intros k InK;rewrite List.forallb_forall in Keys;specialize(Keys k InK);apply Bool.andb_true_iff in Keys as(C&B).
exact(Yap _ _ C(_,en)(proj1 Mu)B _ v E).
- pose proof encoder_cache_key as K;apply Bool.andb_true_iff in K as(C&B).
exact(Yap _ _ C(_,en)(proj1 Mu)B _ v E).
Qed.
  Definition YjJN:=forall high u,reached Yb4 caller(YjJF high)u ->exists j,Ya u(strlit "index")(n2w j) /\w2n rcs+16*j+16<=w2n arr/\ w2n rcs+16*j+16<=w2n raw/\w2n rcs+16*j+16<=w2n stable.
Hypothesis Array:w2n bo+88<=w2n rcs.
Hypothesis Sites:YjJN.
Lemma YjJO high:Yej Yb4 caller YJ5(YjJF high).
Proof.
intros u r t At Live Run Flow.
destruct(Sites high u At)as(j&Id&Ja&Jr&Js).
pose proof(path_mapped _ _ _ _ Mapped At)as Mu.
assert(Member:List.In(YR6 high,YXi high)YdTc)by(destruct high;unfold YXi;cbn[YdTc List.In];auto).
unfold YjJF in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
destruct(eval u(YR6 high))as[[[dst]| |]|]eqn:A;try solve[injection Run as _<-;exact Live].
destruct(eval u(YXi high))as[v|]eqn:E;[|injection Run as _<-;exact Live].
destruct(YdTe caller u _ _ v(proj1 Mapped)At Member E)as[q ->].
cbn[ValWord flatten mem_stores]in Run;unfold mem_store in Run.
destruct(classical_dec(pred_set.IN dst(memaddrs u)));injection Run as _<-;[|exact Live].
destruct Live as(Cache&hp&Lim&V&Rows&Slot).
pose proof V as(H&Cat&_).
pose proof Cat as(_& (idx&h&key&log&hdr&tab&_&_&_&_&_&_&_&BoArr& (Bo&_) &_) &_).
destruct(Yhpn high u j dst Id A)as(owner&ptr&Bu&Field&Addr).
rewrite Bo in Bu;injection Bu as<-;rewrite Slot in Field;injection Field as<-.
pose proof(w2n_lt arr).
assert(Dst:w2n dst=w2n rcs+(16*j+(if high then 8 else 0)))by(rewrite Addr;apply Yo;destruct high;lia).
match goal with|-YJ5 ?fin=>set(t:=fin)in*end.
assert(Word:forall a,a<>dst ->memory t a=memory u a).
{ intros a Ne;unfold t;cbn[set_memory memory];rewrite combin.APPLY_UPDATE_THM.
destruct(decide _)as[Eq|_];[congruence|reflexivity]. }
assert(Range:w2n bo+88<=w2n dst/\w2n dst+8<=w2n arr)by(destruct high;lia).
destruct(YjJD start u t hp bo arr pl rows n bs c raw rdata rn rcap stable sdata sn scap dst Mu Order Front ltac:(lia)Cache Rows V ltac:(lia)ltac:(lia)ltac:(unfold YU;destruct high;lia)ltac:(unfold YU;destruct high;lia)eq_refl eq_refl eq_refl Word)as(Next&Row).
split.
- refine(Yivs start u t bs pl rows n bo arr c hp hp Cat H H(N.le_refl _)Rows Order ltac:(lia)eq_refl eq_refl eq_refl _ Cache).
intros a _ Out;apply Word;intros ->;lia.
- exists hp;split;[exact Lim|split;[exact Next|split;[exact(Row _ Rows)|]]].
unfold Yl in*;rewrite Word;[exact Slot|].
intro X;apply(f_equal w2n)in X;rewrite Yo in X by lia;lia.
Qed.
Lemma YjJP p:List.In p(invariant_sites YL5 Yb4) ->YdK0 p=true ->Yej Yb4 caller YJ5 p.
Proof.
intros In Store u r t At Live Run Flow;pose proof(path_mapped _ _ _ _ Mapped At)as Mu.
destruct Live as(Cache&hp&Lim&V&Rows&Slot).
pose proof V as(H&Cat&_).
pose proof Cat as(_& (idx&h&key&log&hdr&tab&_&_&_&_&_&_&_&BoArr&_) &_).
destruct(YjJC start u t hp bo arr pl rows n bs c raw rdata rn rcap stable sdata sn scap p r Mu Order Front ltac:(lia)In Store Cache V Run)as(Cell&Next&Row).
split;[exact(Yiw2 start u t bo arr pl rows n bs c p r In Store Cat Order BoArr Run Cache)|].
exists hp;split;[exact Lim|split;[exact Next|split;[exact(Row _ Rows)|now rewrite Cell]]].
Qed.
  End Prefix.
  End QuD.
Module Q4j.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Qas QZ QT QIq QQ QJ Q3t Q36 QXD QN Qau QlS QaT Qae Qab QcN QMK Q9r QM8 QNX QHR QE7 QbMT.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation commit:= (Yh guestFn_modify_state_commit).
Local Abbreviation js:= (Yh guestFn_jset).
Local Definition account_row:=Build_record_table 16 20 24 32.
Local Abbreviation clear_storage:=(Yh guestFn_destroy_storage).
Definition YjJQ {F}(t:state 64 F)tx key:=exists hp r,Yn t hp/\Yl t tx 16=Word(Yq r) /\ YaS t hp r/\YKg hp r key.
Theorem YjJR {F}(s t:state 64 F)bo saved ret key bs tx:mapped s ->Yipk s bo ->FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) ->FLOOKUP(globals s)(strlit "ts")=Some(ValWord tx) ->YjAr s bs tx key ->evaluate(clear_storage,s)=(Some(panSem.Return ret),t) ->Y8d bo saved s ->YjJQ t tx key ->Y8d bo saved t/\YjAt t bs tx key.
Proof.
intros M Pack Bg Tg(Ix&Floor&Links&_)Run Live Query.
pose proof Pack as(base&pl&rows&n&arr&other&log&buf&msg&fence&first&Tables&Before&After&Gap&J&Cap&Order&Key&Buffer).
pose proof Tables as(_&_&_&_&_&_&_&_&_&_&_&_&Bs&Ts&_).
rewrite Bg in Bs;injection Bs as<-;rewrite Tg in Ts;injection Ts as<-.
split.
- refine(Yipq s t bo saved ret M Pack _ Run Live).
intros b x B X;rewrite Bg in B;injection B as<-;rewrite Tg in X;injection X as<-.
exact(conj Ix(conj Floor Links)).
- destruct(Yft7 s t bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ret M Tables Ix Floor Links Order Key Before After J Cap Run)as(Final&Reads&New&Linked&_).
destruct Final as(_&_&_&_&_&_&_&_&_&_&_&_&NewB&NewT&_).
exact(conj NewB(conj NewT(conj Reads(conj New(conj Linked Query))))).
Qed.
Definition YjJS {F}(entry:state 64 F)bo saved:=exists bs tx key,YjAy entry bs tx key/\ forall u v value,reached commit entry clear_storage u ->evaluate(clear_storage,u)=(Some(panSem.Return value),v) ->Y8d bo saved u ->Yipk u bo ->FLOOKUP(globals u)(strlit "bs")=Some(ValWord bs) ->FLOOKUP(globals u)(strlit "ts")=Some(ValWord tx) ->YjAr u bs tx key ->YjJQ v tx key.
End Q4j.
Module Qcs7.
Import Base Classical.
Import words alignment.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import finite_map.
Import QaC QZ Qlc Qaa Qaj Qcy Q4j QXD Qbi QaK QVo Qb3S QN Qat Qau QaT Qae Qa0 Qfk QcN.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Definition account_row:=Build_record_table 16 20 24 32.
Lemma YjJT {F}(s t:state 64 F)tx key:Yx t=Yx s ->memaddrs t=memaddrs s ->be t=be s ->YjJQ s tx key ->YjJQ t tx key.
Proof.
intros D M B(hp&r&H&Slot&Row&Q).
pose proof(f_equal fst D:memory t=memory s)as Mem.
exists hp,r;split;[unfold Yn;rewrite(f_equal snd D:globals t=globals s);exact H|].
split;[unfold Yl;now rewrite Mem|exact(conj(Yij s t hp r Mem M B Row)Q)].
Qed.
  Lemma YjJU {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp stop key(region:word 64->N->Prop):let owns:=YS bs pl rows n bo arr tx log builder fence first in Yam s bs pl rows n bo arr tx log builder msg fence first ->Yn s hp ->Yn t stop ->w2n hp<=w2n stop ->memaddrs t=memaddrs s ->be t=be s -> (forall r,Yl s tx 16=Word(Yq r) ->Ybi s hp r ->Yav owns r ->(forall b n c k,YV r b n ->region c k ->YU b n c k)) ->Yl t tx 16=Yl s tx 16 -> (forall b len a,88<=w2n b ->24<=len ->w2n b+len<=w2n hp -> (forall c k,region c k ->YU b len c k) ->YC b len a ->memory t a=memory s a) ->YjJQ s tx key ->YjJQ t tx key.
Proof.
intros owns Tables Ptr Stop Grow Domain Byte Apart Field Write(h&r&H&Slot&Row&Q).
unfold Yn in Ptr,H;rewrite Ptr in H;injection H as<-.
exists stop,r;split;[exact Stop|split;[now rewrite Field|split;[|exact(Yf0p hp stop r key Q Grow)]]].
apply(Yrw t hp stop r Grow).
refine(YeU s t hp r Row Domain Byte _).
destruct(Yz4 s bs pl rows n bo arr tx log builder msg fence first account_row _ Tables ltac:(right;left;reflexivity)Slot)as(top&actual&Top&_&Id&_&Ready&Sep).
assert(Eq:actual=r)by exact(Ya9 s top hp actual r Ready(proj1 Row)Id).
subst actual.
intros b len a Seg Cell.
pose proof Row as((Base&Width&Wide&Contents) &_).
destruct(YcI s hp _ _ _ _ Contents Base Wide b len Seg)as(Low&Len&End).
refine(Write b len a Low Len End _ Cell).
intros d l D;exact(Apart r Slot(proj1 Row)Sep _ _ _ _ Seg D).
Qed.
Lemma YjJV {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp stop key base size:Yam s bs pl rows n bo arr tx log builder msg fence first ->Yn s hp ->Yn t stop ->w2n hp<=w2n stop ->memaddrs t=memaddrs s ->be t=be s ->YS bs pl rows n bo arr tx log builder fence first base size ->w2n base+size<=w2n tx -> (forall a,w2n a+8<=w2n hp ->(w2n a+8<=w2n base \/w2n base+size<=w2n a) ->memory t a=memory s a) ->YjJQ s tx key ->YjJQ t tx key.
Proof.
intros R H N Grow D B Own Low W.
refine(YjJU s t bs pl rows n bo arr tx log builder msg fence first hp stop key(fun c l=>c=base/\l=size)R H N Grow D B _ _ _).
- intros r _ _ Apart b len c k Seg[-> ->].
pose proof(Apart _ _ _ _ Own Seg)as Sep;unfold YU in*;tauto.
- pose proof R as(top&_&_&_&P&_&_&_&Tx&Fence&Msg&First&_).
unfold Yn in H,P;rewrite H in P;injection P as<-.
unfold Yl;apply W;rewrite Yo by(pose proof(w2n_lt hp);lia);lia.
- intros b len a _ _ Top Sep Cell.
specialize(Sep base size(conj eq_refl eq_refl)).
unfold YC in Cell;unfold YU in Sep;apply W;lia.
Qed.
Lemma YjJW {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp stop key spec row:Yam s bs pl rows n bo arr tx log builder msg fence first ->Yn s hp ->Yn t stop ->w2n hp<=w2n stop ->memaddrs t=memaddrs s ->be t=be s ->List.In spec tx_rows ->spec<>account_row ->Yl s tx(record_offset spec)=Word(Yq row) ->Ybi s hp row -> (forall b len a,88<=w2n b ->24<=len ->w2n b+len<=w2n hp ->Yav(fun c k=>c=b/\k=len)row ->YC b len a ->memory t a=memory s a) ->YjJQ s tx key ->YjJQ t tx key.
Proof.
intros R H N Grow D B I Ne Slot Ready W.
refine(YjJU s t bs pl rows n bo arr tx log builder msg fence first hp stop key(YV row)R H N Grow D B _ _ _).
- intros r Field Live _;exact(Yemf s bs pl rows n bo arr tx log builder msg fence first hp spec account_row row r R H I ltac:(right;left;reflexivity)Ne Slot Ready Field Live).
- destruct(Yz4 s bs pl rows n bo arr tx log builder msg fence first spec _ R I Slot)as(top&actual&_&_&Id&_&A&Apart).
assert(Eq:actual=row)by exact(Ya9 s top hp actual row A Ready Id);subst actual.
pose proof R as(h&_&_&_&Ptr&_&_&_&_&_&_&_&_&_&_&_&_&_&_&Bounds).
unfold Yn in Ptr,H;rewrite H in Ptr;injection Ptr as<-.
assert(Own:YS bs pl rows n bo arr tx log builder fence first tx 72)by(left;right;auto).
destruct(Bounds _ _ Own)as(Lo&_&Hi).
unfold Yl;refine(W tx 72 _ Lo ltac:(lia)Hi _ _).
+intros b l c k[-> ->]Seg;exact(Apart _ _ _ _ Own Seg).
+unfold YC;rewrite Yo by(pose proof(w2n_lt hp);lia);lia.
- intros b l a Lo Len Top Sep Cell;refine(W b l a Lo Len Top _ Cell).
intros x n0 c k[-> ->]Seg;exact(Sep c k Seg).
Qed.
End Qcs7.
Module Qcs8.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QZ QT QUl QaE QQ Qac QJ Qaj Qcs7 Q4j QmE Qb0R Qpt QaK QHl QVo QN QaT Qae Qa0.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation clear_storage:=(Yh guestFn_destroy_storage).
Local Abbreviation table_set:=(Yh guestFn_htab_set).
Local Abbreviation journal_del:=(Yh guestFn_jdel).
Local Definition storage_mark_row:=Build_record_table 24 52 56 32.
Local Definition storage_outer_row:=Build_record_table 32 20 24 8.
Theorem YjJX {F}(en s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first ret addr:mapped en ->Yam s bs pl rows n bo arr tx log builder msg fence first ->FLOOKUP(globals en)(strlit "ts")=Some(ValWord tx) ->Yl s tx 32=Yl en tx 32 ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbO)) ->reached clear_storage en journal_del s ->evaluate(journal_del,s)=(Some(panSem.Return ret),t) ->YjJQ s tx addr ->YjJQ t tx addr.
Proof.
intros Map Layout Ts Outer Before After Log Cap Visit Run Seed.
pose proof Layout as(h&past&fresh&warm&Ptr&Al&Fit&Bs&Tx&Fence&Msg&First&_&_&_&_&_&_&_&Bounds).
destruct(YZv en s tx(proj1 Map)Visit Ts)as(tab&key&_&Slot&T&K).
destruct(Yeat clear_storage en s t bs pl rows n bo arr tx log builder msg fence first tab key ret Map Layout Before After Log Cap T K Visit Run)as[Early|(inside&last&v&Seen&Eval&End&Live&Table&Key&Fields&Keep&hp&stop&Heap&Stop&Align&Span&BsG&TxG&_&_&Domain&Byte&Writes)].
- destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_);exact(YjJT s t tx addr Early D B Seed).
- unfold Yn in Ptr,Heap;rewrite Ptr in Heap;injection Heap as<-.
assert(AtField:Yl inside tx 32=Word tab)by(rewrite Fields by lia;now rewrite Outer,Slot).
destruct(Yz4 inside bs pl rows n bo arr tx log builder msg fence first storage_outer_row tab Live ltac:(unfold storage_outer_row;cbn[tx_rows List.In];tauto)AtField)as(next&row&Next&Hi&Address&_&Ready&Apart).
subst tab.
assert(Inside:YjJQ inside tx addr).
{ refine(YjJV s inside bs pl rows n bo arr tx log builder msg fence first h stop addr log YP Layout Ptr Stop(proj1 Span)Domain Byte _ After _ Seed).
- left;left;right;right;right;left;right;split;reflexivity.
- intros a Low Away;exact(Writes a(or_introl Low)ltac:(lia)). }
apply(YjJT last t tx addr(f_equal(@Yx F)End) (f_equal(@memaddrs 64 F)End)(f_equal(@be 64 F)End)).
pose proof(proj1(path_mapped _ _ _ _ Map Seen))as C.
assert(Hlast:Yn last next).
{ unfold Yn;rewrite(delete_global_read inside last(strlit "heap_ptr")v ltac:(right;right;left;reflexivity)C Eval);exact Next. }
destruct(evaluate_invariants _ _ _ _ Eval)as(D&_&B&_).
refine(YjJW inside last bs pl rows n bo arr tx log builder msg fence first next next addr storage_outer_row row Live Next Hlast(N.le_refl _)D B ltac:(right;right;right;left;reflexivity)ltac:(discriminate)AtField Ready _ Inside).
intros b len a Low Len Top ApartCell WordCell.
exact(YwH inside last row next v Ready C Table Eval a(Yd3U row b len a ApartCell WordCell)).
Qed.
End Qcs8.
Module Qcs9.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QT Qb0a QQ Qac QJ Qcs7 Q4j Qcv QsM QaK QVo QN Qau QaT Qae Qa0.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation clear_storage:=(Yh guestFn_destroy_storage).
Local Abbreviation table_set:=(Yh guestFn_htab_set).
Local Abbreviation journal_del:=(Yh guestFn_jdel).
Local Definition storage_mark_row:=Build_record_table 24 52 56 32.
Local Definition storage_outer_row:=Build_record_table 32 20 24 8.
Theorem YjJY {F}(en s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first ret addr:mapped en ->Yam s bs pl rows n bo arr tx log builder msg fence first ->reached clear_storage en table_set s ->evaluate(table_set,s)=(Some(panSem.Return ret),t) ->YjJQ s tx addr ->YjJQ t tx addr.
Proof.
intros Map Layout Visit Run Seed.
pose proof Layout as(h&past&fresh&warm&Ptr&Al&Fit&Bs&Tx&Fence&Msg&First&Block&Ts&BlockRows&TxRows&WarmRows&Group&Distinct&Bounds).
destruct(Y3k en s tx(proj1 Map)Visit Ts)as(tab&key&_&Field&T&K&V).
destruct(Yz4 s bs pl rows n bo arr tx log builder msg fence first storage_mark_row tab Layout ltac:(unfold storage_mark_row;cbn[tx_rows List.In];tauto)Field)as(hp&row&Hp&Hi&Address&_&Ready&Apart).
unfold Yn in Ptr,Hp;rewrite Ptr in Hp;injection Hp as<-;subst tab.
destruct(Yh2 table_set s t(w2n h)ret(proj1(path_mapped _ _ _ _ Map Visit))ltac:(vm_compute;reflexivity)ltac:(vm_compute;reflexivity)ltac:(vm_compute;reflexivity) (ex_intro _ h(conj Ptr(conj(N.le_refl _)Hi)))Run)as(stop&Next&Grow&_).
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
refine(YjJW s t bs pl rows n bo arr tx log builder msg fence first h stop addr storage_mark_row row Layout Ptr Next Grow D B ltac:(right;right;left;reflexivity)ltac:(discriminate)Field Ready _ Seed).
intros b len a Low Len Top Sep Cell.
exact(Yla s t h row key(n2w 1)ret Ready Ptr Hi(path_mapped _ _ _ _ Map Visit)T K V Run b len a Low Len Top((proj1(YfK _ _))Sep _ _(conj eq_refl eq_refl))Cell).
Qed.
End Qcs9.
Module Q4H.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QhV Qbc Qas QZ QT Qag QUl QbMN QchA Qav Qec Qaj8 QaE QQ Qa9 Qd2 QfP Qac QdK QEf Qaf Qaq QacV QJ Qeh Qab Qaj Qcs7 Qcs8 Q4j QM8 Qcs9 QaK QN Qay QbMS Qby Qae QdJ Qak Qkh Qa0 QE7.
Open Scope N_scope.
Local Abbreviation clear_storage:= (Yh guestFn_destroy_storage).
Local Abbreviation table_set:= (Yh guestFn_htab_set).
Local Abbreviation journal_del:= (Yh guestFn_jdel).
Local Abbreviation sk_make:= (Yh guestFn_sk_make).
Local Definition clear_callees:=Eval vm_compute in call_closure 5000[](Qd2.callees clear_storage).
Local Definition in_clear f:=existsb(fun k=>bool_decide(k=f))clear_callees.
Local Definition mark_call f:=bool_decide(f=strlit "htab_set").
Local Definition key_call f:=bool_decide(f=strlit "sk_make").
Local Definition clear_prefix_call f:=arithmetic_reader 10 f||mark_call f||key_call f.
Local Definition clear_prefix_leaf p:=arithmetic_read_only(arithmetic_reader 10)p.
Local Example clear_prefix_checked:forallb(YaF Yeb3 in_clear)(functions guestAst)=true/\ reached_prefix_check Yeb3 in_clear clear_prefix_leaf clear_prefix_call clear_storage=true.
Proof. vm_compute;split;reflexivity. Qed.
Local Example clear_prefix_decls:FLOOKUP Yi(strlit "htab_set")=Some( [(strlit "t",One);(strlit "key",One);(strlit "value",One)],(table_set,One)) /\ FLOOKUP Yi(strlit "sk_make")=Some([(strlit "addr",One);(strlit "key",One)],(sk_make,One)) /\ YeZ(strlit "htab_set")=true/\YeZ(strlit "sk_make")=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Opaque evaluate Yi arithmetic_reader arithmetic_read_only.
Theorem YjJZ {F}(en t:state 64 F)bs pl rows n bo arr tx log builder msg fence first ret addr:let R:=fun st=>Yam st bs pl rows n bo arr tx log builder msg fence first in mapped en ->R en ->Yb2 en bs tx ->Yb8 en tx -> (forall spec,List.In spec tx_rows ->Ygy en tx spec) ->Yal bs tx ->FLOOKUP(globals en)sk_key=Some(ValWord(YD bs)) ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w YbO)) ->w2n(YD bs)+64<=w2n bo ->w2n log+YP<=w2n bo ->evaluate(clear_storage,en)=(Some(panSem.Return ret),t) ->YjJQ en tx addr ->YjJQ t tx addr.
Proof.
intros R Map Ready Reads Floor Links Order Sk Before After Log Cap Buffer Below Run0 Seed.
set(buf:=YD bs)in*.
destruct(Yft6 en t ret(proj1 Map)Run0)as[Early|(caller&z0&last&value&At&Seen0&Entry&Eval&Exit)].
- destruct(evaluate_invariants _ _ _ _ Run0)as(D&_&B&_);exact(YjJT en t tx addr Early D B Seed).
- assert(Key:forall z,reached clear_storage en sk_make z ->FLOOKUP(globals z)sk_key=Some(ValWord buf)).
{ intros z Rz;destruct clear_record_checks as(_&_&ClosedSk&RootSk).
exact(eq_trans(proj2(Yai _ _ ClosedSk _ _ _ _(proj1 Map)RootSk Rz))Sk). }
set(P:=fun z:state 64 F=>YjJQ z tx addr).
assert(Same:forall u v,Yx v=Yx u ->memaddrs v=memaddrs u ->be v=be u ->P u ->P v)by(intros u v;exact(YjJT u v tx addr)).
destruct clear_prefix_checked as(Closed&Check).
assert(Prefix:P caller).
{ refine(Ydas clear_storage en P Same Map Yeb3 in_clear clear_prefix_leaf clear_prefix_call clear_storage en YJA caller _ _ Closed Check(reached_root _ _)Seed At eq_refl).
- intros p Good u out v Seen Live Run _;destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_);refine(Same u v _ D B Live).
exact(YdD _(@Yb3 F 10)p Good u v out(YJ _ _(proj1 Map)_ _ Seen)Run).
- intros p f args Allowed Here u body ls rt out v Seen Live Call Run Flow.
unfold clear_prefix_call in Allowed;repeat rewrite orb_true_iff in Allowed.
pose proof(YJ _ _(proj1 Map)_ _ Seen)as Code.
set(z:=set_locals ls(dec_clock u))in*.
assert(AtBody:reached clear_storage en body z).
{ refine(reached_child _ _ _ _ _ _ Seen _).
destruct p;cbn[YN]in Here;try contradiction;destruct Here as[-> ->].
- exact(called_run _ _ _ _ _ _ _ Call).
- exact(bound_run _ _ _ _ _ _ _ _ _ Call). }
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
pose proof Call as(vs&Args&Lookup&Tick).
destruct clear_prefix_decls as(SetDecl&KeyDecl&SetQuiet&KeyQuiet).
destruct Allowed as[[Pure|Write]|Make].
+rewrite Code in Lookup;refine(Same u v _ D B Live).
exact(@Yb3 F 10 f Pure vs body ls rt Lookup z v out Code Run).
+unfold mark_call in Write;apply bool_decide_spec in Write;subst f.
destruct(YcN u v(strlit "htab_set")args body ls rt out Code SetQuiet Call Run Flow)as(rv& ->).
pose proof(Yak u _ _ _ _ _ _ _ _ Code SetDecl Lookup)as ->.
pose proof(proj1(Yfsw en u p(strlit "htab_set")args bs pl rows n bo arr tx log builder msg fence first Map Ready Reads Floor Order Sk Links Seen Here eq_refl))as Tables.
assert(Rz:R z)by exact(Yzl u z bs pl rows n bo arr tx log builder msg fence first eq_refl eq_refl eq_refl Tables).
exact(YjJY en z v bs pl rows n bo arr tx log builder msg fence first rv addr Map Rz AtBody Run(Same u z eq_refl eq_refl eq_refl Live)).
+unfold key_call in Make;apply bool_decide_spec in Make;subst f.
destruct(YcN u v(strlit "sk_make")args body ls rt out Code KeyQuiet Call Run Flow)as(rv& ->).
pose proof(Yak u _ _ _ _ _ _ _ _ Code KeyDecl Lookup)as ->.
destruct(YjT z v buf rv Code(Key z AtBody)ltac:(pose proof(w2n_lt bo);lia)Run)as(Names&Words).
pose proof(proj1(Yfsw en u p(strlit "sk_make")args bs pl rows n bo arr tx log builder msg fence first Map Ready Reads Floor Order Sk Links Seen Here eq_refl))as Tables.
pose proof Tables as(hp&old&fresh&warm&Ptr&_).
assert(Next:Yn v hp)by(unfold Yn;rewrite Names;exact Ptr).
refine(YjJV u v bs pl rows n bo arr tx log builder msg fence first hp hp addr buf 64 Tables Ptr Next(N.le_refl _)D B _(proj2 Order)_ Live).
*left;apply active_key_region.
*intros a _ Bounds;apply Words;lia. }
destruct(Yfsw en caller YJA(strlit "jdel")Y89 bs pl rows n bo arr tx log builder msg fence first Map Ready Reads Floor Order Sk Links At ltac:(split;reflexivity)eq_refl)as(Tables&_&_&_&Whole&_).
assert(TablesZ:R z0)by exact(Yzl caller z0 bs pl rows n bo arr tx log builder msg fence first(f_equal(@Yx F)Entry)(f_equal(@memaddrs 64 F)Entry)(f_equal(@be 64 F)Entry)Tables).
assert(Outer:Yl z0 tx 32=Yl en tx 32).
{ change(Yl(Yj z0)tx 32=Yl en tx 32);rewrite Entry;exact(Whole 32 ltac:(lia)). }
pose proof Ready as(hp&old&fresh&warm&Ptr&Align&Hi&BsTx&TxFence&Fence&Msg&First&Bs&Ts&_).
pose proof(YnC en z0 clear_storage journal_del(or_intror(or_introl eq_refl))(proj1 Map)Seen0)as Binding.
assert(J:FLOOKUP(globals z0)(strlit "journal")=Some(ValWord log))by(rewrite Binding;[exact Log|cbn[transfer_table_bindings List.map List.In];tauto]).
assert(C:FLOOKUP(globals z0)(strlit "journal_cap")=Some(ValWord(n2w YbO)))by(rewrite Binding;[exact Cap|cbn[transfer_table_bindings List.map List.In];tauto]).
apply(Same last t(f_equal(@Yx F)Exit)(f_equal(@memaddrs 64 F)Exit)(f_equal(@be 64 F)Exit)).
exact(YjJX en z0 last bs pl rows n bo arr tx log builder msg fence first value addr Map TablesZ Ts Outer Before After J C Seen0 Eval(Same caller z0(f_equal(@Yx F)Entry)(f_equal(@memaddrs 64 F)Entry)(f_equal(@be 64 F)Entry)Prefix)).
Qed.
Lemma YjJa {F}(entry:state 64 F)bo saved:mapped entry ->(exists bs tx key,YjAy entry bs tx key) ->YjJS entry bo saved.
Proof.
intros M(bs&tx&key&Inputs).
exists bs,tx,key;split;[exact Inputs|].
intros u v value Visit Eval Live(base&pl&rows&n&arr&other&log&buf&msg&fence&first&Tables&Before&After&Gap&J&Cap&Order&Key&Buffer)Bg Tg(Ix&Floor&Links&Resident).
pose proof Tables as(_&_&_&_&_&_&_&_&_&_&_&_&Bs&Ts&_).
rewrite Bg in Bs;injection Bs as<-;rewrite Tg in Ts;injection Ts as<-.
exact(YjJZ u v bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first value key(path_mapped _ _ _ _ M Visit)Tables Ix Floor Links Order Key Before After J Cap Buffer Gap Eval Resident).
Qed.
End Q4H.
Module Q4R.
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
Import alignment.
Import Qagc Qagd Qbc QaD Qaan QU Qsy QQ Qac QJ Qab Qfn QN Qae Qad.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Lemma YjJb {F} root(start b fin:state 64 F)hp rv key:Ya b(strlit "addr")key ->mapped start ->reached root start Yd36 b ->Yn b hp ->w2n hp<=w2n Yy ->evaluate(Yd36,b)=(Some(panSem.Return rv),fin) ->exists mid post,reached root start YxN mid/\ evaluate(YxN,mid)=(Some(panSem.Return rv),post) /\Yj fin=Yj post/\clock fin=clock post/\ YdTy b mid hp(Yab hp(n2w 56)) /\w2n hp+56<=w2n(Yab hp(n2w 56))<=w2n Yy/\ memaddrs mid=memaddrs b/\be mid=be b/\Ya mid(strlit "addr")key.
Proof.
intros Addr M Next H Hi Rest.
destruct(YaE Y02 YXS b fin rv eq_refl Rest)as(u&Copy&Add).
pose proof(path_mapped _ _ _ _ M Next)as Mb.
destruct(YdU0 b u hp Mb H Hi Copy)as(Ac&Range&Fr).
assert(AtU:reached root start YXS u)by(eapply reached_child;[exact Next|apply seq_right_run;exact Copy]).
destruct(Yff _ _ _ _ _ _ _ _ _ _ AtU Add)as(args&add&l&sh&nb&sum&post&Args&Lk&SumAt&Plus&St&Rem&Finish&Cpost).
pose proof(YUI _ _ _ _ _ u fin rv args add l sh nb sum Add Args Lk Plus)as Shape.
pose proof(path_mapped _ _ _ _ M AtU)as Mu;rewrite(proj1 Mu)in Lk.
lazymatch type of Plus with evaluate(_,?en)=_=>pose proof(Yb3 8(strlit "u256_add")ltac:(vm_compute;reflexivity)args add l sh Lk en sum _(proj1 Mu)Plus)as Data end.
lazymatch type of Rem with evaluate(_,?en)=_=>set(st:=en)in*end.
assert(Word:Ya st(strlit "a")hp)by(unfold st,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Ac).
assert(Nb:FLOOKUP(locals st)(strlit "nb")=Some nb)by(unfold st;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(YaE(Store(Op asm.Add[Var Local(strlit "a");Const(n2w 8)])(Var Local(strlit "nb")))YxN st post rv eq_refl Rem)as(mid&StoreRun&After).
assert(AtMid:reached root start YxN mid)by(eapply reached_child;[exact St|apply seq_right_run;exact StoreRun]).
destruct(Yd38 st mid hp nb Word Nb Shape ltac:(pose proof(w2n_lt(Yab hp(n2w 56)));lia)StoreRun)as(Gm&Keep).
assert(Fm:YdTy b mid hp(Yab hp(n2w 56))).
{ destruct Fr as(G&W);injection Data as Md Gd;split;[rewrite Gm;change(globals sum=globals b|+(strlit "heap_ptr",ValWord(Yab hp(n2w 56))));rewrite Gd;exact G|intros a Old;rewrite Keep by exact Old;change(memory sum a=memory b a);rewrite Md;exact(W a Old)]. }
destruct(evaluate_invariants _ _ _ _ Copy)as(Du&_&Bu&_);destruct(evaluate_invariants _ _ _ _ Plus)as(Ds&_&Bs&_);destruct(evaluate_invariants _ _ _ _ StoreRun)as(Dm&_&Bm&_).
exists mid,post;split;[exact AtMid|split;[exact After|split;[exact Finish|split;[exact Cpost|split;[exact Fm|split;[exact Range|]]]]]].
split;[rewrite Dm;change(memaddrs sum=memaddrs b);rewrite Ds;exact Du|].
split;[rewrite Bm;change(be sum=be b);rewrite Bs;exact Bu|].
assert(AddrU:Ya u(strlit "addr")key).
{ unfold Ya;rewrite(Ymy(strlit "addr")Y02 eq_refl _ _ _ Copy I);exact Addr. }
unfold Ya;rewrite(Ymy(strlit "addr")(Store(Op asm.Add[Var Local(strlit "a");Const(n2w 8)])(Var Local(strlit "nb")))eq_refl _ _ _ StoreRun I).
unfold st;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact AddrU.
Qed.
End Q4R.
Module Q4S.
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
Import Qbw Q2h QTy Qb3 Q0n QT QU Qaw Qan Qah Qlb QeG QQ QbM Qdc Qac Qai QRr QJ QgT Qfn QnN QY QaK QaQ QN QtL QG QKR Qy7.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation optional_body:= (Yh guestFn_get_account_optional).
Local Abbreviation final_account:= (panLang.Return(Var Local(strlit "a"))).
Local Abbreviation empty_test:= (If Yro YgN panLang.Skip).
Local Example optional_decl:FLOOKUP Yi(strlit "get_account_optional")=Some([(strlit "addr",One)],(optional_body,One)).
Proof. vm_compute;reflexivity. Qed.
Theorem YjJc input ctxt s0 k(en z:S)ret lower bs pl rows n bo arr tx log builder msg fence first target(owns:word 64->N->Prop):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_get_account)en ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->lower<=clock z ->w2n YG<=w2n bs ->Y7 en bs tx msg fence first owns ->owns bs 80 ->owns tx 72 ->owns fence(w2n first-w2n fence) ->owns(n2w 88)(w2n bs+80-88) ->Yam en bs pl rows n bo arr tx log builder msg fence first ->Yfr en tx 8 20 target ->Yfr en bs 72 20 target ->Ya en(strlit "addr")target ->evaluate(Yh guestFn_get_account,en)=(Some(panSem.Return ret),z) ->Y7 z bs tx msg fence first owns/\ frozen owns bs en z.
Proof.
intros D start Root U P Time Sponge Seed BsR TxR MsgR P88 RM Tk Bk Addr Run.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 Root)as M.
pose proof(reached_root(Yh guestFn_get_account)en)as Visit.
destruct(Yd7y input ctxt s0 k en z ret D Root Run)as(args&ls0&result&y&A0&L0&Get0&HighK).
rewrite YwS in Visit,Run,Root.
destruct(Yff _ _ _ _ _ _ _ _ _ _ Visit Run)as(vs&body&ls&rt&value&mid&last&Args&Lookup&ReadSite&Get&Post&Tail&Frame&_).
rewrite A0 in Args;injection Args as<-.
rewrite(proj1 M),L0 in Lookup;injection Lookup as Eb Els Er;subst body ls rt.
pose proof(eq_trans(eq_sym Get)Get0)as Same;injection Same as Ev Ez;subst value mid.
destruct(Yeb _ _ _ _ _ _ _ _ optional_decl L0)as(m0& -> &Lm&_).
assert(Em:m0=target).
{ cbn[extra.OPT_MMAP eval]in A0;unfold Ya in Addr;change(FLOOKUP(locals en)(strlit "addr"))with(eval en(Qdc.loc "addr"))in Addr;rewrite Addr in A0;injection A0 as E;exact(eq_sym E). }
subst m0.
set(e:=set_locals ls0(dec_clock en))in*.
assert(K:Ya e(strlit "addr")target)by(unfold Ya,e;cbn[set_locals locals];exact Lm).
pose proof(Ya8 _ _ _ _ _ _ _ _ ReadSite Run Get0)as T.
destruct(resident_layout input ctxt s0 k e y result lower bs pl rows n bo arr tx log builder msg fence first D(reached_trans _ _ _ _ _ _ Root ReadSite)U P Get0 ltac:(lia)Sponge target(YoN en e _ _ _ _ eq_refl Tk) (YoN en e _ _ _ _ eq_refl Bk)K(Ycs en e _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM)owns(YvG en e bs tx msg fence first owns eq_refl Seed)BsR TxR MsgR P88)as(Ry&Slot&Frozen).
pose proof Ry as(hp&old&fresh&warm&L).
pose proof L as(Ptr&Align&Lim&Bt&Tf&Fm&Mf&Fh&_).
destruct(YgZH start en y(set_var(strlit "a")result(set_locals(locals en)y))last z _ hp ret M0(Qaw.Yac _ _ _ D)Root Post Ptr Align Lim ltac:(lia)eq_refl Tail Frame HighK)as(stop&Out).
split.
2:{ intros a Tr;rewrite(fresh_low _ _ _ _ Out a(N.le_trans _ _ _ Sponge(proj1 Tr)) (tracked_below y bs tx msg fence first owns hp a Slot Ptr Tr)).
exact(Frozen a Tr). }
pose proof(fresh_globals _ _ _ _ Out)as G.
refine(Y1P y z bs pl rows n bo arr tx log builder msg fence first hp stop old fresh warm L(fresh_new _ _ _ _ Out)(fresh_aligned _ _ _ _ Out)(fresh_span _ _ _ _ Out) (G(strlit "bs")ltac:(discriminate))(G(strlit "ts")ltac:(discriminate))(fresh_domain _ _ _ _ Out)(fresh_byte _ _ _ _ Out)_ owns Slot).
intros a Cell.
exact(fresh_low _ _ _ _ Out a(N.le_trans _ _ _ Sponge(YJm y _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ L a Cell)) (Yt4 y _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ L a Cell)).
Qed.
End Q4S.
Module QcsA.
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
Import QaC Qbw Q2h QTy QbcE QZ QT QU Qaw Qan Qaa Qah QSQ Qlb QeG QQ QbM Qdc Qac Qai QRr QJ QgT Qfn QnN QY QaK QQ8 QN Qat QtL QG QaT Qae Qy7.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation optional_body:= (Yh guestFn_get_account_optional).
Local Abbreviation final_account:= (panLang.Return(Var Local(strlit "a"))).
Local Abbreviation empty_test:= (If Yro YgN panLang.Skip).
Local Example optional_decl:FLOOKUP Yi(strlit "get_account_optional")=Some([(strlit "addr",One)],(optional_body,One)).
Proof. vm_compute;reflexivity. Qed.
Lemma YjJd(s:S)bs pl rows n bo arr tx log builder msg fence first hp:Yam s bs pl rows n bo arr tx log builder msg fence first ->Yn s hp ->w2n bs<=w2n bo ->YC bo 72(bo+n2w 32)%w/\ w2n bs<=w2n(bo+n2w 32)%w/\ w2n(bo+n2w 32)%w+8<=w2n hp.
Proof.
intros R H Gap.
assert(Own:YS bs pl rows n bo arr tx log builder fence first bo 72)by(left;left;right;right;right;left;left;right;left;auto).
destruct R as(h&old&fresh&warm&Ptr&_&_&_&_&_&_&_&_&_&_&_&_&_&_&Bounds).
unfold Yn in Ptr,H;rewrite Ptr in H;injection H as<-.
pose proof(proj2(proj2(Bounds bo 72 Own)))as Fit.
assert(Pos:w2n(bo+n2w 32)%w=w2n bo+32)by(rewrite Yo by(pose proof(w2n_lt h);lia);reflexivity).
unfold YC;lia.
Qed.
Theorem YjJe input ctxt initial k s t ret lower bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let start:=set_clock k initial in reached QG.entry_call start(Yh guestFn_get_account_optional)s ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->evaluate(Yh guestFn_get_account_optional,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->w2n YG<=w2n bs ->forall key,Yfr s tx 8 20 key ->Yfr s bs 72 20 key ->Ya s(strlit "addr")key ->Yam s bs pl rows n bo arr tx log builder msg fence first ->w2n bs<=w2n bo ->Yam t bs pl rows n bo arr tx log builder msg fence first/\ Yl t bo 32=Yl s bo 32.
Proof.
intros D start Visit U P Run Time Sponge key Kp Kb Ka RM Gap.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst initial D)|exact(YQ guestAst _ initial D)]).
pose proof(path_mapped _ _ _ _ M Visit)as Ms.
set(owns:=YS bs pl rows n bo arr tx log builder fence first).
assert(Own:owns bo 72)by(left;left;right;right;right;left;left;right;left;auto).
pose proof RM as(h&_&_&_&Ptr&_).
pose proof(proj1(YjJd s _ _ _ _ _ _ _ _ _ _ _ _ h RM Ptr Gap))as Cell.
refine(YgYh bs pl rows n bo arr tx log builder msg fence first(Yh guestFn_get_account_optional)s Ms(fun st=>Yl st bo 32=Yl s bo 32)_ _ _ _ s t key ret(reached_root _ _)RM Kp Kb Ka Run eq_refl).
- intros x y R E I;exact(eq_trans(f_equal(fun st:S=>Yl st bo 32)E)I).
- intros x y addr R T Mx _ A Mark I.
exact(eq_trans(YfYK x y bs tx msg fence first owns(Build_record_table 8 20 24 32) "addr" addr R(or_introl eq_refl)Mx A Mark bo 72 _ Own Cell)I).
- intros x y addr v R T Mx _ _ Mark I.
exact(eq_trans(YfYL x y bs tx msg fence first owns v R Mx Mark bo 72 _ Own Cell)I).
- intros x y rv AtW Rm Read I.
pose proof(QY.reached_trans _ _ _ _ _ _ Visit AtW)as Where.
destruct(indexed_witness_nibble_order input ctxt initial k x D Where)as(bs' &nib&B&Nib&Before).
pose proof Rm as(hp&old&fresh&warm&H&Al&Hi&BsTx&TxF&Fence&Msg&First&Bs&_).
rewrite Bs in B;injection B as<-.
pose proof(Ya8 _ _ _ _ _ _ _ _ AtW Run Read)as Tl.
destruct(Yyh input ctxt initial k x y lower bs hp nib rv D Where U P ltac:(lia)H Al ltac:(lia)Sponge Nib Before Read)as(next&Hn&Aln&Span&BG&TG&Dom&Be&Keep).
split;[exact(YXr input ctxt initial k x y lower bs pl rows n bo arr tx log builder msg fence first nib rv D Where U P ltac:(lia)Rm Sponge Nib Before Read)|].
pose proof(YjJd x _ _ _ _ _ _ _ _ _ _ _ _ hp Rm H Gap)as(_&Lo&HiWord).
exact(eq_trans(Keep(bo+n2w 32)%w ltac:(lia)ltac:(lia))I).
Qed.
Theorem YjJf input ctxt s0 k(en z:S)ret lower bs pl rows n bo arr tx log builder msg fence first target:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_get_account)en ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->lower<=clock z ->w2n YG<=w2n bs ->w2n bs<=w2n bo ->Yam en bs pl rows n bo arr tx log builder msg fence first ->Yfr en tx 8 20 target ->Yfr en bs 72 20 target ->Ya en(strlit "addr")target ->evaluate(Yh guestFn_get_account,en)=(Some(panSem.Return ret),z) ->Yam z bs pl rows n bo arr tx log builder msg fence first/\ Yl z bo 32=Yl en bo 32.
Proof.
intros D start Root U P Time Sponge Gap RM Tk Bk Addr Run.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 Root)as M.
pose proof(reached_root(Yh guestFn_get_account)en)as Visit.
destruct(Yd7y input ctxt s0 k en z ret D Root Run)as(args&ls0&result&y&A0&L0&Get0&HighK).
rewrite YwS in Visit,Run,Root.
destruct(Yff _ _ _ _ _ _ _ _ _ _ Visit Run)as(vs&body&ls&rt&value&mid&last&Args&Lookup&ReadSite&Get&Post&Tail&Frame&_).
rewrite A0 in Args;injection Args as<-.
rewrite(proj1 M),L0 in Lookup;injection Lookup as Eb Els Er;subst body ls rt.
pose proof(eq_trans(eq_sym Get)Get0)as Same;injection Same as Ev Ez;subst value mid.
destruct(Yeb _ _ _ _ _ _ _ _ optional_decl L0)as(m0& -> &Lm&_).
assert(Em:m0=target).
{ cbn[extra.OPT_MMAP eval]in A0;unfold Ya in Addr;change(FLOOKUP(locals en)(strlit "addr"))with(eval en(Qdc.loc "addr"))in Addr;rewrite Addr in A0;injection A0 as E;exact(eq_sym E). }
subst m0.
set(e:=set_locals ls0(dec_clock en))in*.
assert(K:Ya e(strlit "addr")target)by(unfold Ya,e;cbn[set_locals locals];exact Lm).
pose proof(Ya8 _ _ _ _ _ _ _ _ ReadSite Run Get0)as T.
destruct(YjJe input ctxt s0 k e y result lower bs pl rows n bo arr tx log builder msg fence first D(reached_trans _ _ _ _ _ _ Root ReadSite)U P Get0 ltac:(lia)Sponge target(YoN en e _ _ _ _ eq_refl Tk) (YoN en e _ _ _ _ eq_refl Bk)K(Ycs en e _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM)Gap)as(Ry&Slot).
pose proof Ry as(hp&old&fresh&warm&L).
pose proof L as(Ptr&Align&Lim&Bt&Tf&Fm&Mf&Fh&_).
destruct(YgZH start en y(set_var(strlit "a")result(set_locals(locals en)y))last z _ hp ret M0(Qaw.Yac _ _ _ D)Root Post Ptr Align Lim ltac:(lia)eq_refl Tail Frame HighK)as(stop&Out).
split.
2:{ pose proof(YjJd y _ _ _ _ _ _ _ _ _ _ _ _ hp Ry Ptr Gap)as(_&Lo&HiWord).
exact(eq_trans(fresh_low _ _ _ _ Out(bo+n2w 32)%w ltac:(lia)ltac:(lia))Slot). }
exists stop,old,fresh,warm.
pose proof(fresh_globals _ _ _ _ Out)as G.
refine(YrX y z bs pl rows n bo arr tx log builder msg fence first hp stop old fresh warm L(fresh_new _ _ _ _ Out)(fresh_aligned _ _ _ _ Out)(fresh_span _ _ _ _ Out) (G(strlit "bs")ltac:(discriminate))(G(strlit "ts")ltac:(discriminate))(fresh_domain _ _ _ _ Out)(fresh_byte _ _ _ _ Out)_).
intros a Cell.
exact(fresh_low _ _ _ _ Out a(N.le_trans _ _ _ Sponge(YJm y _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ L a Cell)) (Yt4 y _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ L a Cell)).
Qed.
End QcsA.
Module Q4z.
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
Import alignment.
Import Qas QZ QT QU Qan QYK Qai Qaf QJ Qeh Qab Qaj Q9r QNO QNP QM8 Q3t QcqZ Qwn QcsA QN QG QdJ Qkh.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import SourceSemantics Parameters.
Local Abbreviation lookup_body:=(Yh guestFn_get_account).
Definition YjJg {F}(s:state 64 F)key:=YjAo s key/\Yipp s.
Lemma YjJh {F}(u s:state 64 F)key:Yj s=Yj u ->YjJg u key ->YjJg s key.
Proof.
intros Frame((bs&tx&B&T&Ix&Mode) &Fields).
assert(G:globals s=globals u)by exact(f_equal(@globals 64 F)Frame).
split.
- exists bs,tx;rewrite G;refine(conj B(conj T(conj(Yd1 u s bs tx Frame Ix)_))).
destruct Mode as[Low|(m&f&a&Al&owns&R&Own)];[now left|right].
exists m,f,a;split;[exact Al|exists owns;exact(conj(YhO u s bs tx m f a owns Frame R)Own)].
- intros b x Bg Tg;rewrite G in Bg,Tg.
destruct(Fields b x Bg Tg)as(I&L&Rows).
split;[exact(Yd1 u s b x Frame I)|split].
+apply(Yih u s x L);intros;unfold Yl;rewrite(f_equal(@memory 64 F)Frame:memory s=memory u);reflexivity.
+intros spec InRow;exact(YCx u s x spec(f_equal(@Yx F)Frame) (f_equal(@memaddrs 64 F)Frame)(f_equal(@be 64 F)Frame)(Rows spec InRow)).
Qed.
Theorem YjJi input ctxt s0 k lower bo word s t rv addr:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start lookup_body s ->evaluate(lookup_body,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->Y8d bo word s ->Ya s(strlit "addr")addr ->YjJg s addr -> (forall bs,FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) ->w2n YG<=w2n bs/\w2n bs<=w2n bo) ->Y8d bo word t/\YjB0 t addr.
Proof.
intros D start U P Root Run Time(Group&Slot)Addr(Read&Fields)Bounds.
pose proof Group as(bs&pl&rows&n&arr&tx&log&buf&msg&fence&first&Journal&Tables).
pose proof(YipW s t lookup_body _ log(YJ QG.entry_call start(evaluate_decls_functions _ guestAst s0 D)_ _ Root)eq_refl Run Journal)as Kept.
pose proof Tables as(hp&old&fresh&warm&Ptr&A&Cap&Pos&X&Y&Z&Top&Bs&Ts&_).
destruct(Bounds bs Bs)as(Front&Gap).
destruct(YjAp s bo addr bs tx Group Read Bs Ts)as(Tk&Bk).
assert(Seed:YjAw s bs tx addr).
{ refine(conj Bs(conj Ts(conj Addr(conj Fields _)))).
destruct Read as(b&x&B&T&_&Mode).
rewrite Bs in B;injection B as<-;rewrite Ts in T;injection T as<-.
destruct Mode as[Low|Reg];[left;lia|now right]. }
destruct(YjB6 input ctxt s0 k s t rv lower bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first addr D Root U P Time Front(YjAx s bo bs tx addr Group Seed)Tables Tk Bk Addr Run)as(End&After).
split.
- split;[exists bs,pl,rows,n,arr,tx,log,buf,msg,fence,first;exact(conj Kept End)|].
exact(eq_trans(proj2(YjJf input ctxt s0 k s t rv lower bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first addr D Root U P Time Front Gap Tables Tk Bk Addr Run))Slot).
- destruct End as(_&_&_&_&_&_&_&_&_&_&_&_&B&T&_).
exists bs,tx;exact(conj B(conj T After)).
Qed.
End Q4z.
Module Q3C.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QaW QeL QJ QRO Q3s Qa5 QN SiteTracker.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import List.
Import ListNotations.
Definition sender_credit:=YipZ[sender_operand;Yipv "gra"].
Definition YjJj:=YipZ[Yipu;Yipv "tf"].
Fixpoint pair_after_bindings(p:prog 64):option(prog 64*prog 64):=match p with|Dec _ _ _ q=>pair_after_bindings q|DecCall _ _ f _ q=>if Yipd f then pair_after_bindings q else None|Seq a(Seq b rest)=>match collect_sites Yipa rest with nil=>Some(a,b)|_=>None end|_=>None end.
Local Example receipt_pair:pair_after_bindings Yd4=Some(sender_credit,YjJj).
Proof. vm_compute;reflexivity. Qed.
End Q3C.
Module Q4T.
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
Import alignment.
Import QT QaP QbM QJ Qab QRO Q9r Q4z Qwn QS3 QN SiteTracker.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation credit_body:=(Yh guestFn_create_ether).
Local Abbreviation lookup_body:=(Yh guestFn_get_account).
Local Abbreviation commit_body:=(Yh guestFn_modify_state_commit).
Import SourceSemantics Parameters.
Import HostMemory.
Lemma YjJk {F}(s:state 64 F)bo key:YipX s bo ->Yipp s ->credit_address s key ->YjJg s key.
Proof.
intros(bs&pl&rows&n&arr&tx&log&buf&msg&fence&first&_&_&_&_&_&_&_&_&_&_&_&_&_&B&T&_)Fields Addr.
split;[|exact Fields].
exists bs,tx;exact(conj B(conj T(conj(proj1(Fields bs tx B T))(Addr bs tx B T)))).
Qed.
End Q4T.
Module QcsB.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Qas QT QHR QJ Q4H Q4j QM8 QMK QNX QN QaT.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation commit:= (Yh guestFn_modify_state_commit).
Local Abbreviation js:= (Yh guestFn_jset).
Local Definition account_row:=Build_record_table 16 20 24 32.
Local Abbreviation clear_storage:=(Yh guestFn_destroy_storage).
End QcsB.
Module QcsC.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Q0m Qas QT QIq QHR QJ Qab QMK QN Qau QaT.
Open Scope N_scope.
Local Abbreviation commit:= (Yh guestFn_modify_state_commit).
Local Abbreviation jset:= (Yh guestFn_jset).
Local Definition account_row:=Build_record_table 16 20 24 32.
Local Opaque evaluate Yi guestAst.
End QcsC.
Module Q4I.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import lemmas.
Import QT QJ QM8 QMK Q3t QcsB QcsC QN QaT.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation commit:= (Yh guestFn_modify_state_commit).
Local Abbreviation js:= (Yh guestFn_jset).
Local Definition account_row:=Build_record_table 16 20 24 32.
Local Abbreviation clear_storage:=(Yh guestFn_destroy_storage).
Local Abbreviation credit_body:=(Yh guestFn_create_ether).
End Q4I.
Module QcsD.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QT QUl Qb0a Qit Qg7 QJ Qab Qau QaT.
Open Scope N_scope.
Local Abbreviation clear_storage:=(Yh guestFn_destroy_storage).
Local Abbreviation table_set:=(Yh guestFn_htab_set).
Local Abbreviation journal_del:=(Yh guestFn_jdel).
Local Definition storage_mark_row:=Build_record_table 24 52 56 32.
Local Definition storage_outer_row:=Build_record_table 32 20 24 8.
End QcsD.
Module QcsE.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qbc QbYC QT QUl QbMN QchA Qav Qd2 QfP QacV QJ Qab QcsD QN QbMS QE7.
Open Scope N_scope.
Local Abbreviation clear_storage:= (Yh guestFn_destroy_storage).
Local Abbreviation table_set:= (Yh guestFn_htab_set).
Local Abbreviation journal_del:= (Yh guestFn_jdel).
Local Abbreviation sk_make:= (Yh guestFn_sk_make).
Local Definition clear_callees:=Eval vm_compute in call_closure 5000[](Qd2.callees clear_storage).
Local Definition in_clear f:=existsb(fun k=>bool_decide(k=f))clear_callees.
Local Definition mark_call f:=bool_decide(f=strlit "htab_set").
Local Definition key_call f:=bool_decide(f=strlit "sk_make").
Local Definition clear_prefix_call f:=arithmetic_reader 10 f||mark_call f||key_call f.
Local Definition clear_prefix_leaf p:=arithmetic_read_only(arithmetic_reader 10)p.
Local Example clear_prefix_checked:forallb(YaF Yeb3 in_clear)(functions guestAst)=true/\ reached_prefix_check Yeb3 in_clear clear_prefix_leaf clear_prefix_call clear_storage=true.
Proof. vm_compute;split;reflexivity. Qed.
Local Example clear_prefix_decls:FLOOKUP Yi(strlit "htab_set")=Some( [(strlit "t",One);(strlit "key",One);(strlit "value",One)],(table_set,One)) /\ FLOOKUP Yi(strlit "sk_make")=Some([(strlit "addr",One);(strlit "key",One)],(sk_make,One)) /\ YeZ(strlit "htab_set")=true/\YeZ(strlit "sk_make")=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Opaque evaluate Yi arithmetic_reader arithmetic_read_only.
End QcsE.
Module Q4U.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qas QT Q4I QcsE QN QaT.
Open Scope N_scope.
Local Abbreviation commit:= (Yh guestFn_modify_state_commit).
Local Abbreviation jset:= (Yh guestFn_jset).
Local Definition account_row:=Build_record_table 16 20 24 32.
Local Opaque evaluate Yi guestAst.
Local Abbreviation clear_storage:=(Yh guestFn_destroy_storage).
End Q4U.
