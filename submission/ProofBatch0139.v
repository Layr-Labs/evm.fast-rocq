From Candidate Require Import ProofBatch0066 ProofBatch0058 ProofBatch0056 ProofBatch0051 ProofBatch0060 ProofBatch0065 ProofBatch0089 ProofBatch0088 ProofBatch0083 ProofBatch0093 ProofBatch0092 ProofBatch0096 ProofBatch0044 ProofBatch0006 ProofBatch0000 ProofBatch0011 ProofBatch0034 ProofBatch0013 ProofBatch0001 ProofBatch0075 ProofBatch0021 ProofBatch0038 ProofBatch0007 ProofBatch0004 ProofBatch0062 ProofBatch0091 ProofBatch0064 ProofBatch0057 ProofBatch0039 ProofBatch0010 ProofBatch0045 ProofBatch0124 ProofBatch0059 ProofBatch0127 ProofBatch0052 ProofBatch0040 ProofBatch0043 ProofBatch0025 ProofBatch0024 ProofBatch0055 ProofBatch0048 ProofBatch0135 ProofBatch0094 ProofBatch0097 ProofBatch0053 ProofBatch0054 ProofBatch0095 ProofBatch0002 ProofBatch0071 ProofBatch0129 ProofBatch0138 ProofBatch0133 ProofBatch0128 ProofBatch0104 ProofBatch0029 ProofBatch0003 ProofBatch0012 ProofBatch0020 ProofBatch0014 ProofBatch0027 ProofBatch0028 ProofBatch0008 ProofBatch0031 ProofBatch0070 ProofBatch0032 ProofBatch0078 ProofBatch0041 ProofBatch0068 ProofBatch0042 ProofBatch0036 ProofBatch0023 ProofBatch0035 ProofBatch0022 ProofBatch0119 ProofBatch0081 ProofBatch0077 ProofBatch0063 ProofBatch0107 ProofBatch0072 ProofBatch0123 ProofBatch0105 ProofBatch0069 ProofBatch0087 ProofBatch0113 ProofBatch0099 ProofBatch0085 ProofBatch0076 ProofBatch0073 ProofBatch0067 ProofBatch0050 ProofBatch0049 ProofBatch0061 ProofBatch0086 ProofBatch0136 ProofBatch0103 ProofBatch0121 ProofBatch0084 ProofBatch0111 ProofBatch0125 ProofBatch0100 ProofBatch0074 ProofBatch0037 ProofBatch0115 ProofBatch0134 ProofBatch0126 ProofBatch0131 ProofBatch0114 ProofBatch0106 ProofBatch0137 ProofBatch0118 ProofBatch0098 ProofBatch0082 ProofBatch0122 ProofBatch0117 ProofBatch0130 ProofBatch0030 ProofBatch0101.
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
From Galette.HOL.src.coretypes Require option.
From Galette.cakeml.compiler.backend.proofs Require stack_removeProof.
From Galette.cakeml.semantics Require ast.
From Galette.HOL.src.list.src Require list.
From Stdlib.Sorting Require Permutation.
From Stdlib Require List FunctionalExtensionality PropExtensionality.

Module Qz3800.
Import Qz1395.
Import Qzfe5 Qzed2 Qzc08 Qz10e4 Qz1321.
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
Import Qz1f09 Qz1ef9 Qz1f0a Qz1c09 Qz1c13 Qz1f38 Qz2125 Qz20f7 Qz22f5 Qz8d7 Qzd4 Qz3 Qz17c Qz1 Qz1eed Qz44f Qz1a9 Qz23 Qz18 Qz186f Qz185f Qz185e Qz1c53 Qz2ac Qz5d5 Qz1390 Qze1 Qz81 Qz11c8 Qz203d Qze3 Qz129b Qze97 Qzf0d Qz12ad Qz5 Qz670 Qz1e Qz159 Qz1c58.
Import Qz927 Qz8e9.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.


Import Qz30cf Qz1060 Qz3220 Qzf7 Qzcca Qz6ad Qz876 Qz32a Qz31f Qz105f Qzfe6 Qzc74 Qze2d Qzab6 Qz8e8 Qze2e Qz8e6 Qz8f Qze0.
Import Qz3662 Qz3660 Qzc0d Qz20d6 Qz21ab Qz129a Qz12ab Qz6a5 Qz233a Qz8f2 Qzd52 Qzdf7 Qz6ac Qz8b7 Qz182f Qz220d Qzc08 Qzd65 Qz8c5 Qz129d Qz129f Qzdf2 Qz4f Qz203d Qz1659 Qz337b Qz55 Qz1ef9 Qz2151 Qz54.
Import Qz1c12.
Import Qzc09.
Import Qz44a Qz153.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qz37dc Qz37dd Qz3504 Qz37de Qz37e1 Qz350c Qz37e0 Qz37e3 Qz37e2 Qzddd Qz4a Qz220e ReceiptHistoryRelocationStep ReceiptHistoryCoveredTransfer ReceiptHistoryCoveredDestroy Qz26b4 Qz26b2 Qz1eb6 Qzc54 Qz3ab Qz37e6 Qz32ef Qz1.
Local Abbreviation commit:=(function_body guestFn_modify_state_commit).
Local Abbreviation clear_storage:=(function_body guestFn_destroy_storage).
Local Abbreviation query:=(function_body guestFn_get_account_optional).

Import Qz37e7 Qz37e8 Qz37e9 Qz37ea Qz37eb Qz37ed Qz37ee Qz37ef Qz37f0 Qz37f1 Qz37f2 Qz37f3 Qz37f4 Qz37f5 Qz37f6 Qz37f7 Qz37f8 Qz37f9 Qz37fa Qz37fb Qz37ff.
Import Qz54 Qz51 Qz318 Qz31e Qz658 Qz150 Qz67 Qz8c Qz184 Qz40 Qz1c Qz1011 Qz173 Qzc0c Qzfe6.
(* The deletion scan: every clear uses a key of the scanned table. *)
Definition deleted_read:exp 64:=panLang.Load One(Op asm.Add[Var Local(strlit "out");panLang.Const(n2w 24)]).
Definition item_args:list(exp 64):=[Var Local(strlit "del");Var Local(strlit "i")].
Definition clear_args(args:list(exp 64)):=match args with [RField k(Var Local x)]=>bool_decide(k=1)&&bool_decide(x=strlit "s")|_=>false end.
Definition clear_effect(f:funname)(args:list(exp 64)):=bool_decide(f=strlit "clear_account_preserving_balance")&&clear_args args.
Definition clear_cut(p:prog 64):=match p with panLang.Call(Some(None,None))f args=>clear_effect f args|_=>false end.
Definition scan_step(p:prog 64):=match p with
|DecCall s sh f [Var Local a;Var Local b] q=>
bool_decide(s=strlit "s")&&bool_decide(f=strlit "htab_item")&&bool_decide(a=strlit "del")&&bool_decide(b=strlit "i")&&
(keeps[strlit "del";strlit "s"]no_prog clear_effect q&&walk[strlit "del";strlit "s"]writer_site late no_prog clear_cut clear_effect(fun _ _=>false)q)
|_=>false end.
Definition no_effect(f:funname)(args:list(exp 64)):=false.
Definition scan_ok p:=match p with
|Dec k One e (Seq(If g a panLang.Skip)panLang.Skip)=>
bool_decide(k=strlit "del")&&(keeps[strlit "del"]scan_step no_effect a&&walk[strlit "del"]writer_site late scan_step scan_step no_effect no_effect a)
|_=>false end.
Definition scan_body:=match deletion_scan with Dec _ _ _ (Seq(If _ a _)_)=>a|_=>panLang.Skip end.
Definition scan_guard:exp 64:=Cmp asm.NotEqual(Var Local(strlit "del"))(panLang.Const(n2w 0)).
Example scan_shape:deletion_scan=Dec(strlit "del")One deleted_read(Seq(If scan_guard scan_body panLang.Skip)panLang.Skip).
Proof. vm_compute;reflexivity. Qed.
Example scan_checked:scan_ok deletion_scan=true.
Proof. vm_compute;reflexivity. Qed.
Lemma pair_field (u:S) x (a b c:panSem.v 64) v:FLOOKUP(locals u)x=Some(panSem.RStruct[a;b;c]) ->eval u(RField 1(Var Local x))=Some v ->v=b.
Proof. intros L E;cbn[eval lookup_kvar]in E;rewrite L in E;vm_compute in E;congruence. Qed.
Import Qz37fd.
Section Scan.
Variables (O:word 64->N->Prop)(ws:word 64)(item:table_instance).
Variables bs pl rows n bo arr tx log buf msg fence first:word 64.
Local Abbreviation Pk:=(cache_packet O ws item bs pl rows n bo arr tx log buf msg fence first).
Local Abbreviation Key:=(packet_key bs tx msg fence first).
Hypothesis Layout:packet_layout O ws item bs pl rows n bo arr tx log buf fence first.
Variables start caller:S.
Hypothesis M0:mapped start.
Hypothesis Base:base_addr start=n2w sourceBase.
Hypothesis Root:reached Qz1e.entry_call start message_continuation caller.
Hypothesis Query:forall s key ret t,reached receipt_prefix caller query s ->Pk s ->has_word s(strlit "addr")key ->Key s key ->
evaluate(query,s)=(Some(panSem.Return ret),t) ->Pk t /\history_relocation_step log s t bs tx msg fence first.
Variable W:word 64->N->Prop.
Local Abbreviation Carry:=(carry O ws item bs pl rows n bo arr tx log buf msg fence first W caller).
Local Abbreviation Ok:=(writer_ok O ws item bs pl rows n bo arr tx log buf msg fence first).
Variables (out del:word 64).
(* A word of the scanned record: owned and outside the written regions, or held
   in scratch. *)
Definition scan_word (a:word 64):=steady O bs log W a \/held_word caller a.
Local Abbreviation Steady:=scan_word.
(* The account writers keep the held scratch. *)
Hypothesis Writers:forall p u f args b ls rt key v t,account_writer f args=true ->calls_here p f args ->
reached receipt_prefix caller p u ->Qz81.entry_call u f args b ls rt ->Pk u ->Key u key ->
has_word(set_locals ls(dec_clock u))(strlit "addr")key ->
evaluate(b,set_locals ls(dec_clock u))=(Some(panSem.Return v),t) ->held u t.
(* The deletion table: steady or held words, and live keys that the account
   writers accept. *)
Definition deletion_rows:=exists count stride keys ord,
(gas_cell caller del 24=Word count /\Steady(del+n2w 24)%w) /\(gas_cell caller del 8=Word stride /\Steady(del+n2w 8)%w) /\
(gas_cell caller del 32=Word keys /\Steady(del+n2w 32)%w) /\(gas_cell caller del 48=Word ord /\Steady(del+n2w 48)%w) /\
(forall off,List.In off[8;24;32;48] ->memaddrs caller(del+n2w off)%w) /\
forall index,w2n index<w2n count ->exists leaf,memory caller(order_slot ord index)=Word leaf /\Steady(order_slot ord index) /\
Key caller(keys+leaf*stride)%w.
Definition scan_facts:=has_word caller(strlit "out")out /\gas_cell caller out 24=Word del /\steady O bs log W(out+n2w 24)%w /\(del<>n2w 0 ->deletion_rows).
Hypothesis Facts:scan_facts.
Lemma scan_caller_mapped:mapped caller.
Proof. exact(path_mapped _ _ _ _ M0 Root). Qed.
Lemma scan_mapped p u:reached receipt_prefix caller p u ->mapped u.
Proof. exact(path_mapped _ _ _ _ scan_caller_mapped). Qed.
Lemma low_zero u:Pk u ->Key u(n2w 0).
Proof.
intro P;left;left;pose proof(packet_ws_span O ws item bs pl rows n bo arr tx log buf msg fence first u P).
change(w2n(n2w 0:word 64))with 0;lia.
Qed.
(* Scratch matters only when the scan runs. *)
Definition scan_carry(u:S):=Carry u /\(del<>n2w 0 ->held caller u).
Lemma scan_carry_word u a:del<>n2w 0 ->scan_carry u ->scan_word a ->memory u a=memory caller a.
Proof. intros Nz(C & Hk) [A|A];[exact(proj2(proj2 C)a A)|exact(proj2(Hk Nz)a A)]. Qed.
Definition scan_inv(u:S):=scan_carry u /\has_word u(strlit "del")del.
Definition row_inv(u:S):=scan_inv u /\exists flag key v,FLOOKUP(locals u)(strlit "s")=Some(panSem.RStruct[flag;ValWord key;v]) /\Key u key.
Lemma row_same K (s t:S):memory_globals t=memory_globals s ->memaddrs t=memaddrs s ->be t=be s ->
(forall k,List.In k K ->FLOOKUP(locals t)k=FLOOKUP(locals s)k) ->List.In(strlit "del")K ->
(scan_inv s ->scan_inv t) /\(List.In(strlit "s")K ->row_inv s ->row_inv t).
Proof.
intros D Dm B L Id.
assert(A:scan_inv s ->scan_inv t).
{ intros((C & Hk) & X);split;[exact(conj(carry_data O ws item bs pl rows n bo arr tx log buf msg fence first W caller s t D Dm B C)(fun Nz0=>held_data caller s t D(Hk Nz0)))|unfold has_word in *;now rewrite L]. }
split;[exact A|intros Is(X & flag & key & v & E & Kk);split;[exact(A X)|exists flag,key,v;split;[now rewrite L|]]].
exact(packet_key_keep bs tx log msg fence first s t key(keep_refl bs tx log msg fence first s t D Dm B)Kk).
Qed.
(* A clear of the selected row. *)
Lemma clear_operand p u f args b ls rt:clear_effect f args=true ->reached receipt_prefix caller p u ->row_inv u ->
Qz81.entry_call u f args b ls rt ->Pk u /\exists key,Key u key /\has_word(set_locals ls(dec_clock u))(strlit "addr")key.
Proof.
intros Good At(((C & _) & _) & flag & key & v & L & K) Enter;split;[exact(proj1 C)|exists key;split;[exact K|]].
unfold clear_effect in Good;apply andb_true_iff in Good as(Name & Good);apply bool_decide_spec in Name;subst f.
assert(Shape:exists k x,args=[RField k(Var Local x)] /\k=1 /\x=strlit "s").
{ unfold clear_args in Good;repeat match type of Good with context[match ?x with _=>_ end]=>destruct x;try discriminate Good end.
apply andb_true_iff in Good as(G1 & G2);apply bool_decide_spec in G1,G2;do 2 eexists;repeat split;assumption. }
destruct Shape as(k & x & -> & -> & ->).
destruct(one_param u _ _ b ls rt _ _ _(proj1(scan_mapped _ u At))(proj2(proj2 credit_decls))Enter)as(_ & w & E & ->).
pose proof(pair_field u _ _ _ _ _ L E)as X;injection X as ->.
unfold has_word;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
Qed.
Lemma clear_keeps p u f args b ls rt v t:clear_effect f args=true ->calls_here p f args ->reached receipt_prefix caller p u ->row_inv u ->
Qz81.entry_call u f args b ls rt ->evaluate(b,set_locals ls(dec_clock u))=(Some(panSem.Return v),t) ->row_inv(set_locals(locals u)t).
Proof.
intros Good Here At Inv Enter Run.
destruct(clear_operand p u f args b ls rt Good At Inv Enter)as(P & key0 & K0 & A0).
assert(Writer:account_writer f args=true).
{ unfold clear_effect in Good;apply andb_true_iff in Good as(Name & _);unfold account_writer;rewrite Name;now rewrite orb_true_r. }
destruct(writer_rule O ws item bs pl rows n bo arr tx log buf msg fence first Layout start caller M0 Base Root Query p u f args b ls rt
Writer Here At Enter P key0 K0 A0 v t Run)as(_ & Pt & Kt).
pose proof(entry_keep bs tx log msg fence first u t ls Kt)as Ku.
pose proof(Writers p u f args b ls rt key0 v t Writer Here At Enter P K0 A0 Run)as Hw.
destruct Inv as(((C & Hk) & X) & flag & key & w & L & K).
split;[split;[|exact X]|exists flag,key,w;split;[exact L|]].
- split;[exact(carry_data O ws item bs pl rows n bo arr tx log buf msg fence first W caller t(set_locals(locals u)t)eq_refl eq_refl eq_refl
(carry_writer O ws item bs pl rows n bo arr tx log buf msg fence first W caller u t C Pt Ku))|].
exact(fun Nz0=>held_data caller t(set_locals(locals u)t)eq_refl(held_trans caller u t(Hk Nz0)Hw)).
- exact(packet_key_keep bs tx log msg fence first u(set_locals(locals u)t)key(keep_locals bs tx log msg fence first u t(locals u)Ku)K).
Qed.
(* The scanned item: an empty result or a live row key. *)
Lemma item_row p u i b ls rt v z:del<>n2w 0 ->reached receipt_prefix caller p u ->scan_inv u ->
Qz81.entry_call u(strlit "htab_item")[Var Local(strlit "del");i]b ls rt ->
evaluate(b,set_locals ls(dec_clock u))=(Some(panSem.Return v),z) ->row_inv(set_var(strlit "s")v(set_locals(locals u)z)).
Proof.
intros Nz At (C & X) Enter Run;pose proof(scan_mapped p u At)as M.
assert(Fn:FLOOKUP guest_table(strlit "htab_item")=Some([(strlit "t",One);(strlit "ordinal",One)],(function_body guestFn_htab_item,Comb[One;One;One])))by(vm_compute;reflexivity).
pose proof(@receipt_read_env HostMemory.HostMemory(strlit "htab_item")eq_refl)as Read.
assert(Data:memory_globals z=memory_globals u).
{ destruct Enter as(vs & A & Look & Tick);rewrite(proj1 M)in Look;exact(Read vs b ls rt Look(set_locals ls(dec_clock u))z _(proj1 M)Run). }
destruct(two_params u _ _ _ b ls rt _ _ _ _(proj1 M)Fn Enter)as(-> & w1 & index & E1 & _ & Ls).
unfold has_word in X;cbn[eval lookup_kvar]in E1;rewrite X in E1;injection E1 as <-.
set(en:=set_locals ls(dec_clock u))in *.
assert(T:has_word en(strlit "t")del /\has_word en(strlit "ordinal")index).
{ unfold has_word,en;rewrite Ls;cbn[set_locals locals];rewrite !FLOOKUP_UPDATE;split;reflexivity. }
destruct T as(T & Or).
destruct Facts as(_ & _ & _ & Rows);destruct(Rows Nz)as(count & stride & keys & ord & (C1 & S1) & (C2 & S2) & (C3 & S3) & (C4 & S4) & Dom & Row).
pose proof(proj1 C)as(P & Kc & _);pose proof(fun a=>scan_carry_word u a Nz C)as Sy.
assert(Slot:forall off w,List.In off[8;24;32;48] ->gas_cell caller del off=Word w ->Steady(del+n2w off)%w ->leaf_table_slot en del off w).
{ intros off w Io G Sc;split;[change(memaddrs u(del+n2w off)%w);rewrite(proj2 M),<-(proj2 scan_caller_mapped);exact(Dom off Io)|].
unfold gas_cell in *;change(memory u(del+n2w off)%w=Word w);rewrite(Sy _ Sc);exact G. }
assert(Same:scan_inv(set_var(strlit "s")v(set_locals(locals u)z))).
{ refine(proj1(row_same[strlit "del"]u(set_var(strlit "s")v(set_locals(locals u)z))Data(eq_trans(proj1(evaluate_invariants _ _ _ _ Run))eq_refl)_ _(or_introl eq_refl))(conj C X)).
- exact(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Run)))).
- intros k [<-|[]];cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity. }
assert(Keep:forall k,Key u k ->Key(set_var(strlit "s")v(set_locals(locals u)z))k).
{ intros k;refine(packet_key_keep bs tx log msg fence first u(set_var(strlit "s")v(set_locals(locals u)z))k(keep_refl bs tx log msg fence first u(set_var(strlit "s")v(set_locals(locals u)z))Data _ _)).
- exact(proj1(evaluate_invariants _ _ _ _ Run)).
- exact(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Run)))). }
split;[exact Same|].
assert(Here:forall w,FLOOKUP(locals(set_var(strlit "s")w(set_locals(locals u)z)))(strlit "s")=Some w)
by(intro w;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(item_return_cases en z del index count v T Or(Slot 24 count ltac:(cbn;auto)C1 S1)Run)as[E|(In0 & Tail)].
- rewrite Here,E;exists(ValWord(n2w 0)),(n2w 0),(ValWord(n2w 0));split;[reflexivity|rewrite <-E;exact(Keep _(low_zero u P))].
- destruct(Row index In0)as(leaf & Leaf & Sl & Kl).
destruct(item_tail_key en z del keys stride ord index leaf v T Or(Slot 32 keys ltac:(cbn;auto)C3 S3)(Slot 8 stride ltac:(cbn;auto)C2 S2)
(Slot 48 ord ltac:(cbn;auto)C4 S4)(eq_trans(Sy _ Sl)Leaf)Tail)as(w & E).
rewrite Here,E;exists(ValWord(n2w 1)),(keys+leaf*stride)%w,w;split;[reflexivity|rewrite <-E;exact(Keep _(Kc _ Kl))].
Qed.

Lemma step_shape p:scan_step p=true ->exists sh q,p=DecCall(strlit "s")sh(strlit "htab_item")item_args q /\
keeps[strlit "del";strlit "s"]no_prog clear_effect q=true /\
walk[strlit "del";strlit "s"]writer_site late no_prog clear_cut clear_effect(fun _ _=>false)q=true.
Proof.
unfold scan_step;intro H;repeat match type of H with context[match ?x with _=>_ end]=>destruct x;try discriminate H end.
repeat rewrite andb_true_iff in H;destruct H as((((A & B) & C) & D) & K & L);apply bool_decide_spec in A,B,C,D;subst.
do 2 eexists;split;[reflexivity|split;assumption].
Qed.
Lemma row_invariant (s t:S):memory_globals t=memory_globals s ->memaddrs t=memaddrs s ->be t=be s ->
(forall k,List.In k[strlit "del";strlit "s"] ->FLOOKUP(locals t)k=FLOOKUP(locals s)k) ->row_inv s ->row_inv t.
Proof. intros D Dm B L;exact(proj2(row_same _ s t D Dm B L(or_introl eq_refl))(or_intror(or_introl eq_refl))). Qed.
Lemma scan_invariant (s t:S):memory_globals t=memory_globals s ->memaddrs t=memaddrs s ->be t=be s ->
(forall k,List.In k[strlit "del"] ->FLOOKUP(locals t)k=FLOOKUP(locals s)k) ->scan_inv s ->scan_inv t.
Proof. intros D Dm B L;exact(proj1(row_same _ s t D Dm B L(or_introl eq_refl))). Qed.
Lemma no_leaf p (s t:S):no_prog p=true ->reached receipt_prefix caller p s ->row_inv s ->evaluate(p,s)=(None,t) ->row_inv t.
Proof. intro Bad;discriminate Bad. Qed.
Lemma step_keeps p s t:del<>n2w 0 ->scan_step p=true ->reached receipt_prefix caller p s ->scan_inv s ->evaluate(p,s)=(None,t) ->scan_inv t.
Proof.
intros Nz Step At Inv Run;destruct(step_shape p Step)as(sh & q & -> & Keep & _).
destruct(normal_bind _ _ _ _ _ _ _ Run)as(vs & b & ls & rt & v & z & u & Args & Look & Call & Tail & ->).
pose proof(ex_intro _ vs(conj Args(conj Look(Qz2d2.normal_bind_clock _ _ _ _ _ _ _ Run))):Qz81.entry_call s(strlit "htab_item")item_args b ls rt)as Enter.
assert(Types:shape_of v=sh /\shape_of v=rt).
{ rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite Args,Look in Run.
destruct(clock s=?0);[discriminate Run|];rewrite fix_clock_evaluate,Call in Run.
destruct(_ && _)%bool eqn:Shapes in Run;[|discriminate Run].
apply andb_true_iff in Shapes as(S1 & S2);apply bool_decide_spec in S1,S2;auto. }
destruct Types as(S1 & S2).
pose proof(item_row _ s _ b ls rt v z Nz At Inv Enter Call)as Row.
pose proof(reached_child _ _ _ _ _ _ At(continuation_run _ _ _ _ _ _ _ _ _ _ _ Enter Call S1 S2))as Next.
pose proof(keeps_sound[strlit "del";strlit "s"]no_prog clear_effect receipt_prefix caller row_inv row_invariant no_leaf
(fun p u f args b ls rt v t E H A I=>clear_keeps p u f args b ls rt v t E H A I)q Keep _ u Next Row Tail)as Final.
refine(scan_invariant u(leave_local s u(strlit "s"))eq_refl eq_refl eq_refl _(proj1 Final)).
intros k [<-|[]];unfold leave_local;cbn[set_locals locals];rewrite FLOOKUP_pan_res_var_thm;destruct(decide _)as[E|_];[discriminate E|reflexivity].
Qed.
Lemma step_sites p s:del<>n2w 0 ->scan_step p=true ->reached receipt_prefix caller p s ->~stopped(fst(evaluate(p,s))) ->scan_inv s ->
forall q u,reached p s q u ->writer_site q=true ->Ok q u.
Proof.
intros Nz Step At Calm Inv q u In0 Mark;destruct(step_shape p Step)as(sh & r & -> & _ & Walk).
pose proof(scan_mapped _ s At)as M;pose proof(proj1 before_checks)as Closed.
destruct(reach_first _ _ _ _ In0)as[(<- & _)|(x & w & Edge & Next)];[discriminate Mark|].
pose proof(reached_child _ _ _ _ _ _ At Edge)as Atw.
assert(Calmw:~stopped(fst(evaluate(x,w))))by(intro B;exact(Calm(child_stopped(DecCall(strlit "s")sh(strlit "htab_item")item_args r)_ _ _ eq_refl Edge B))).
inversion Edge;subst.
- match goal with E:Qz81.entry_call _ _ _ _ _ _ |- _=>
pose proof(excluded_body writer_site late Closed _ _ _ _ _ _(proj1 M)E eq_refl)as Quiet end.
pose proof(excluded_reach _ _ Closed _ _ _ _ (proj1 M:code(set_locals _(dec_clock s))=guest_table)Quiet Next);congruence.
- match goal with E:Qz81.entry_call _ _ _ _ _ _,B:evaluate(_,_)=(Some(panSem.Return _),_) |- _=>
pose proof(item_row _ s _ _ _ _ _ _ Nz At Inv E B)as Row end.
refine(walk_sound[strlit "del";strlit "s"]writer_site late no_prog clear_cut clear_effect(fun _ _=>false)receipt_prefix caller row_inv Ok(proj1 scan_caller_mapped)Closed
row_invariant no_leaf(fun p u f args b ls rt v t E H A I=>clear_keeps p u f args b ls rt v t E H A I)_ _ x Walk _ q u Atw Calmw Row Next Mark).
+ intros; discriminate.
+ intros p s0 Cut At0 _ Inv0 q0 t0 In1 Mark1.
assert(Shape:exists f args,p=panLang.Call(Some(None,None))f args /\clear_effect f args=true).
{ unfold clear_cut in Cut;destruct p;try discriminate Cut;destruct o as[[[?|][?|]]|];try discriminate Cut;do 2 eexists;split;[reflexivity|exact Cut]. }
destruct Shape as(f & args & -> & Eff).
pose proof(scan_mapped _ s0 At0)as M1.
assert(Here:q0=panLang.Call(Some(None,None))f args /\t0=s0).
{ destruct(reach_first _ _ _ _ In1)as[(E & F)|(y & w0 & Edge1 & Next1)];[auto|exfalso].
inversion Edge1;subst.
match goal with E:Qz81.entry_call s0 _ _ _ _ _ |- _=>
pose proof(excluded_body writer_site late Closed _ _ _ _ _ _(proj1 M1)E ltac:(unfold clear_effect in Eff;apply andb_true_iff in Eff as(Name & _);apply bool_decide_spec in Name;subst f;vm_compute;reflexivity))as Quiet end.
pose proof(excluded_reach _ _ Closed _ _ _ _ (proj1 M1:code(set_locals _(dec_clock s0))=guest_table)Quiet Next1);congruence. }
destruct Here as(-> & ->);split;[exact(proj1(proj1(proj1(proj1 Inv0))))|].
intros f0 args0 b0 ls1 rt1 _ [-> ->] Enter.
exact(proj2(clear_operand _ s0 f0 args0 b0 ls1 rt1 Eff At0 Inv0 Enter)).
Qed.

Theorem scan_exit w u:reached receipt_prefix caller deletion_scan w ->scan_carry w ->
FLOOKUP(locals w)(strlit "out")=FLOOKUP(locals caller)(strlit "out") ->evaluate(deletion_scan,w)=(None,u) ->
(exists c,scan_inv c /\memory_globals u=memory_globals c /\memaddrs u=memaddrs c /\be u=be c) /\
forall q t,reached deletion_scan w q t ->writer_site q=true ->Ok q t.
Proof.
intros At C Out Run;pose proof(scan_mapped _ w At)as M.
pose proof scan_checked as Safe;rewrite scan_shape in *;cbn[scan_ok]in Safe;repeat rewrite andb_true_iff in Safe;destruct Safe as(_ & Keep & Walk).
pose proof(proj2(proj2(proj1 C)))as Sy;destruct Facts as(Oc & Od & Sd & _).
pose proof(proj1 before_checks)as Closed.
pose proof Run as Run0;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite ?fix_clock_evaluate in Run.
destruct(eval w deleted_read)as[val|]eqn:Read;[|discriminate Run];destruct(bool_decide _)eqn:Shape;[|discriminate Run].
assert(V:val=ValWord del).
{ refine(loaded_word w _ val(out+n2w 24)%w del Read _ _).
- unfold has_word in Oc;cbn[eval lookup_kvar extra.OPT_MMAP];rewrite Out,Oc.
change(Some(ValWord(out+(n2w 24+n2w 0))%w)=Some(ValWord(out+n2w 24)%w));now rewrite(proj1 WORD_ADD_0).
- rewrite(Sy _ Sd);exact Od. }
subst val;change(set_locals _ w)with(set_var(strlit "del")(ValWord del)w)in Run;set(c:=set_var(strlit "del")(ValWord del)w)in *.
destruct(evaluate(_,c))as[res e]eqn:Body;injection Run as -> <-.
assert(Invc:scan_inv c).
{ split;[exact(conj(carry_data O ws item bs pl rows n bo arr tx log buf msg fence first W caller w c eq_refl eq_refl eq_refl(proj1 C))(fun Nz0=>held_data caller w c eq_refl(proj2 C Nz0)))|].
unfold has_word,c;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity. }
pose proof(reached_child _ _ _ _ _ _ At(dec_run(strlit "del")One deleted_read(Seq(If scan_guard scan_body panLang.Skip)panLang.Skip)w(ValWord del)Read eq_refl))as Atc.
destruct(seq_done _ _ _ _ Body)as(mid & If0 & Skip0).
rewrite evaluate_eqn in Skip0;cbn[evaluate_body]in Skip0;injection Skip0 as <-.
pose proof(reached_child _ _ _ _ _ _ Atc(seq_left_run _ _ _))as Ati.
assert(G:exists g,eval c scan_guard=Some(ValWord g) /\(g=n2w 0 \/del<>n2w 0)).
{ pose proof If0 as I1;rewrite evaluate_eqn in I1;cbn[evaluate_body]in I1.
destruct(eval c scan_guard)as[[[g]| |]|]eqn:Eg;try discriminate I1;exists g;split;[reflexivity|].
destruct(decide(del=n2w 0))as[E|E];[left|right;exact E].
unfold scan_guard in Eg;cbn[eval lookup_kvar]in Eg;rewrite(proj2 Invc),E in Eg.
change(Some(ValWord(n2w 0:word 64))=Some(ValWord g))in Eg;injection Eg as <-;reflexivity. }
destruct G as(g & Eg & Case).
pose proof(branch_run scan_guard scan_body panLang.Skip c g Eg)as Edge.
assert(Calmc:~stopped(fst(evaluate(If scan_guard scan_body panLang.Skip,c))))by exact(none_unstopped _ _ _ If0).
split.
- exists mid;split;[|split;[reflexivity|split;reflexivity]].
rewrite evaluate_eqn in If0;cbn[evaluate_body]in If0;rewrite Eg in If0;cbn[ValWord]in If0.
destruct(negb(bool_decide(g=n2w 0)))eqn:On.
+ assert(Nz:del<>n2w 0)by(destruct Case as[->|Nz];[discriminate On|exact Nz]).
refine(keeps_sound[strlit "del"]scan_step no_effect receipt_prefix caller scan_inv scan_invariant
(fun p s t L A I R=>step_keeps p s t Nz L A I R)_ scan_body Keep c mid(reached_child _ _ _ _ _ _ Ati Edge)Invc If0).
intros p u0 f args b ls rt v t Bad;discriminate Bad.
+ rewrite evaluate_eqn in If0;cbn[evaluate_body]in If0;injection If0 as <-;exact Invc.
- intros q t In0 Mark.
destruct(reach_first _ _ _ _ In0)as[(<- & _)|(x1 & w1 & E1 & N1)];[discriminate Mark|].
inversion E1;subst;match goal with R:eval w deleted_read=Some ?v0 |- _=>assert(v0=ValWord del)by congruence;subst v0 end.
change(set_var(strlit "del")(ValWord del)w)with c in N1.
destruct(reach_first _ _ _ _ N1)as[(<- & _)|(x2 & w2 & E2 & N2)];[discriminate Mark|].
inversion E2;subst.
2:{ destruct(reach_first _ _ _ _ N2)as[(<- & _)|(x3 & w3 & E3 & _)];[discriminate Mark|inversion E3]. }
destruct(reach_first _ _ _ _ N2)as[(<- & _)|(x3 & w3 & E3 & N3)];[discriminate Mark|].
pose proof(child_stopped(If scan_guard scan_body panLang.Skip)_ _ _ eq_refl E3)as Prop0.
inversion E3;subst.
match type of N3 with reached(if negb(bool_decide(?g0=_))then _ else _)_ _ _=>
match goal with R:eval _ _=Some(ValWord g0) |- _=>pose proof(eq_trans(eq_sym R)Eg)as Eqg;injection Eqg as Eqg;rewrite Eqg in N3,Prop0 end end.
destruct(negb(bool_decide(g=n2w 0)))eqn:On.
+ rewrite ?On in Prop0;assert(Nz:del<>n2w 0)by(destruct Case as[->|Nz];[discriminate On|exact Nz]).
refine(walk_sound[strlit "del"]writer_site late scan_step scan_step no_effect no_effect receipt_prefix caller scan_inv Ok(proj1 scan_caller_mapped)Closed
scan_invariant(fun p s t L A I R=>step_keeps p s t Nz L A I R)_ _ _ scan_body Walk _ q t(reached_child _ _ _ _ _ _ Ati Edge)_ Invc N3 Mark).
* intros; discriminate.
* intros; discriminate.
* intros p s Cut0 A0 Good0 I0 q0 t0 R0 Mk;exact(step_sites p s Nz Cut0 A0 Good0 I0 q0 t0 R0 Mk).
* intro B;exact(Calmc(Prop0 B)).
+ destruct(reach_first _ _ _ _ N3)as[(<- & _)|(x4 & w4 & E4 & _)];[discriminate Mark|inversion E4].
Qed.
End Scan.
End Qz3800.

Module Qz3801.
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
Import Qz8c Qz5 Qz3 Qze3.
Open Scope N_scope.
Import Qzd0 Qz288 Qzdf Qz4d Qz1 Qze0 Qz173 Qzf7 Qze7 Qz81 Qz289.
Local Opaque evaluate guest_table.
Import Qz40 Qz64 Qz1c Qz1c6.
Import Qz36b Qz36c Qz16 Qz36a Qz4a Qz18 Qz320 Qz55 Qz56 Qz5c Qz89 Qz76 Qz1c7.
Import Qz1c5 Qz41 Qzd4 Qzf0.
Import Parameters SourceSemantics.

Import Qz365 Qz1ac Qz1ab Qz26 Qz4f Qz67 Qze6 Qz36e Qz2b5 ProtectedGlobal Qz76.
Import Qz371.
Import Qz372 Qz36f Qz68 Qz51 Qz50 Qz373.
Import Qz9e Qz9f Qz69 Qz6a Qz73 Qz63 Qz70 Qz5e Qz8f Qz8e.
Import Qz374 Qz375 Qz90 Qzef.
Import Qz376.
Import Qz377 Qz379 Qz37b.
Import Qz37c Qz37d.
Import Qz37e Qz19a Qz37f Qzfc Qz382.
Import Qz383 Qz1c2.
Import Qz385.
Import Qz388 Qz386 Qz9d Qz362.
Import Qz38b Qz389 Qz38a.
Import Qz144 Qz10c.
Import Qzfd Qz16a.
Import Qz38d Qz3ed.
Import Qz3f5.
Lemma budget_string_long {F} (s t:state 64 F) dst len ret:
mapped s ->has_word s(strlit "dst")dst ->has_word s(strlit "n")len ->
w2n dst+128<dimword 64 ->evaluate(string_long,s)=(Some(panSem.Return ret),t) ->
exists k,1<=k<=9+w2n len /\w2n dst+k<=string_frontier dst /\ret=ValWord(n2w k) /\globals t=globals s /\unchanged_around_bytes s t (w2n dst) k.
Proof.
intros M D Len Fit E;pose proof(proj1 M) as C;destruct(returned_bind_state _ _ _ _ _ _ _ _ E) as (vs & pc & ls & sh & h & mid & last & Args & Look & Header & Tail & ->).
cbn [OPT_MMAP eval] in Args;rewrite D,Len in Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "rlp_write_header")=Some([(strlit "dst",One);(strlit "base",One);(strlit "n",One)],(function_body guestFn_rlp_write_header,One))) by (vm_compute;reflexivity).
unfold lookup_code in Look;rewrite C,Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Header with evaluate(_,?st)=_=>set(entry:=st) in * end.
assert(Base:has_word entry(strlit "dst")dst) by (unfold entry,has_word;cbn [set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Nn:has_word entry(strlit "n")len) by (unfold entry,has_word;cbn [set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(rlp_header_output_range entry mid dst len h C Base Nn ltac:(lia) Header) as (width & Small & -> & G & Prefix).
lazymatch type of Tail with evaluate(_,?st)=_=>set(bound:=st) in * end.
destruct(returning_sequence string_copy _ bound last ret eq_refl Tail) as (u & Copy & Ret).
assert(Db:has_word bound(strlit "dst")dst) by (unfold bound,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact D).
assert(Nb:has_word bound(strlit "n")len) by (unfold bound,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Len).
assert(Hb:has_word bound(strlit "h")(n2w width)) by (unfold bound,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Mb:mapped bound) by exact(mapped_preserved _ entry _ _ Header M).
destruct(completed_string_copy bound u dst len width Mb Db Hb Nb (proj2 Small) Fit Copy) as (End & L & G' & Bytes).
assert(V:eval u(Op asm.Add[loc "h";loc "n"])=Some(ValWord(n2w(width+w2n len)))).
{ cbn [eval loc OPT_MMAP];rewrite L,Hb,Nb;change(Some(ValWord(n2w width+(len+n2w 0))%w)=Some(ValWord(n2w(width+w2n len))));rewrite(proj1 WORD_ADD_0),<-word_add_n2w,n2w_w2n;reflexivity. }
destruct(encoding_return u last _ _ _ V Ret) as (-> & ->).
exists(width+w2n len);split;[lia|split;[lia|split;[reflexivity|split;[exact(eq_trans G' G)|]]]];intros a Outside;change(memory u a=memory s a);rewrite Bytes by (destruct Outside;[left|right];lia).
apply Prefix;destruct Outside;[left|right];lia.
Qed.


Theorem budget_bytes_output {F} (s t:state 64 F) dst len ret:
mapped s ->has_word s(strlit "dst")dst ->has_word s(strlit "n")len ->w2n dst+128<dimword 64 ->
evaluate(encode_bytes,s)=(Some(panSem.Return ret),t) ->
exists k,1<=k<=9+w2n len /\w2n dst+k<=string_frontier dst /\ret=ValWord(n2w k) /\globals t=globals s /\unchanged_around_bytes s t (w2n dst) k.
Proof.
intros M D Len Fit E;eapply(byte_string_cases s t dst len ret);[exact D|exact Len| | |exact E].
- intros (R & G & Mem);exists 1;split;[lia|split;[unfold string_frontier;lia|auto]].
- intros u Cu Dom Du Nu G Mem Run;assert(Mu:mapped u) by (split;[rewrite Cu;apply M|rewrite Dom;apply M]).
destruct(budget_string_long u t dst len ret Mu Du Nu Fit Run) as (k & Lo & Hi & R & Gu & Outside).
exists k;split;[exact Lo|split;[exact Hi|split;[exact R|split;[congruence|intros a H;rewrite <-Mem;exact(Outside a H)]]]].
Qed.

Import Qz15f9.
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
Import Qz8c Qze3.
Import Qz5 Qz3 Qz1 Qz1c6 Qz18 Qz9d Qz38e Qz392 Qz959 Qz389 Qz388 Qz67 Qz2b6 Qz4a Qze7 Qz64.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz414 Qz7 Qz5c5 Qz16a Qz86 Qz8f Qz1c5 Qz156 Qz389.
Import Qz38d Qz3f5.
Import Parameters.
Import Qz15f9 Qz5c3.
Lemma budget_data_call {F} (s u:state 64 F) dest src size p:
mapped s ->eval s dest=Some(ValWord p) ->w2n p+128<dimword 64 ->
evaluate(width_call(strlit "rlp_encode_bytes")[dest;src;size],s)=(None,u) ->
exists bytes,has_word u(strlit "w")(n2w bytes) /\1<=bytes /\w2n p+bytes<=string_frontier p /\
globals u=globals s /\unchanged_around_bytes s u (w2n p) bytes /\
(exists n,eval s size=Some(ValWord n) /\bytes<=9+w2n n) /\
forall k,k<>strlit "w" ->FLOOKUP(locals u)k=FLOOKUP(locals s)k.
Proof.
intros M D Fit Call;destruct(width_call_result _ _ _ _ Call)as(vs & pc & ls & sh & val & z & Args & Look & Run & ->).
cbn [OPT_MMAP]in Args;rewrite D in Args;destruct(eval s src)as[source|]in Args;[|discriminate Args];destruct(eval s size)as[w|]eqn:SizeRead in Args;[|discriminate Args];injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "rlp_encode_bytes")=Some([(strlit "dst",One);(strlit "src",One);(strlit "n",One)],(encode_bytes,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_ && _)%bool eqn:Valid in Look;[injection Look as <- <- <-|discriminate Look].
apply Bool.andb_true_iff in Valid as[_ Shape];apply bool_decide_spec in Shape.
assert(Sh:shape_of w=One)by(repeat match goal with H:list.LIST_REL _ (_::_) _ |- _=>inversion H;clear H;subst end;cbn in *;auto).
destruct w as[[n]| |];try discriminate Sh.
lazymatch type of Run with evaluate(_,?st)=_=>set(entry:=st)in * end.
assert(Base:has_word entry(strlit "dst")p)by(unfold entry,has_word;cbn [set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Nn:has_word entry(strlit "n")n)by(unfold entry,has_word;cbn [set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(budget_bytes_output entry z p n val M Base Nn Fit Run)as(k & Lo & Bound & -> & G & Mem).
exists k;split;[unfold has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity|].
split;[exact(proj1 Lo)|split;[exact Bound|split;[exact G|split;[exact Mem|split;[exists n;exact(conj SizeRead(proj2 Lo))|]]]]].
intros key K;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence.
Qed.
Import Qz15f8 Qz3ef Qz3f1.
Lemma budget_finish_call {F}(s u:state 64 F) a b dst endp:
mapped s ->eval s a=Some(ValWord dst) ->eval s b=Some(ValWord endp) ->
w2n dst+9<=w2n endp ->w2n endp+32<dimword 64 ->
evaluate(width_call(strlit "rlp_finish_list")[a;b],s)=(None,u) ->
exists size,has_word u(strlit "w")(n2w size) /\1<=size /\w2n dst+size<=w2n endp /\
globals u=globals s /\unchanged_around_bytes s u (w2n dst)(w2n endp-w2n dst) /\
forall k,k<>strlit "w" ->FLOOKUP(locals u)k=FLOOKUP(locals s)k.
Proof.
intros M A B Lo Fit Call;destruct(width_call_result _ _ _ _ Call)as(vs & pc & ls & sh & val & z & Args & Look & Run & ->).
cbn [OPT_MMAP]in Args;rewrite A,B in Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "rlp_finish_list")=Some([(strlit "dst",One);(strlit "payload_end",One)],(function_body guestFn_rlp_finish_list,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
set(n:=w2n endp-(w2n dst+9)).
assert(Off:9+n+w2n dst=w2n endp)by(unfold n;lia).
assert(V:(dst+n2w(9+n))%w=endp)by(rewrite <-(n2w_w2n dst)at 1;rewrite word_add_n2w,N.add_comm,Off,n2w_w2n;reflexivity).
lazymatch type of Run with evaluate(_,?st)=_=>set(entry:=st)in * end.
assert(D:has_word entry(strlit "dst")dst)by(unfold entry,has_word;cbn [set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(E:has_word entry(strlit "payload_end")(dst+n2w(9+n))%w)by(rewrite V;unfold entry,has_word;cbn [set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(finish_list_reserved_range entry z dst n val M D E ltac:(lia) Run)as(-> & G & Mem).
pose proof(header_width_bounds(n2w n))as Size.
exists(header_width(n2w n)+n);split;[unfold has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity|].
split;[lia|split;[lia|split;[exact G|split;[intros addr Low;apply Mem;destruct Low;[left|right];lia|]]]].
intros k K;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence.
Qed.
End Qz3801.

Module Qz3802.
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
Import Qz8c Qze3.
Import Qz5 Qz3 Qz1 Qz1c6 Qz18 Qz9d Qz38e Qz392 Qz959 Qz389 Qz388 Qz67 Qz2b6 Qz4a Qze7 Qz64.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz414 Qz7 Qz5c5 Qz16a Qz86 Qz8f Qz1c5 Qz156 Qz389.
Import Qz38d Qz3f5.
Import Parameters.

Import Qz3f1 Qz15f8 Qz3ef Qz1c Qz38d Qz3f5.
Import Qz15f9 Qz15fa Qz19.
Import Qz40 Qz15fd Qz15fc Qz5c3 Qz69f.
Local Ltac at_words:=unfold has_word;cbn [set_var set_locals dec_clock locals];rewrite !FLOOKUP_UPDATE;reflexivity || assumption.
Import Qz15fe Qz5f3 Qz42 Qz8f Qz4d Qz8c.
Import Qz6f5 Qzd4 Qz19d2.

(* Prefix sums for the guest's logs_encoded_bound. The two scans use
   the same pointer array and the same two size fields per descriptor. *)
Definition log_record_at {F}(s:state 64 F) data i:=
load_table(memory s)data(i*8).
Definition row_size_at {F}(s:state 64 F) data i:=
let row:=log_record_at s data i in
64 + w2n(load_table(memory s)row 16)*33 + w2n(load_table(memory s)row 32).
Definition row_limits {F}(s:state 64 F) data n:=
n<=4294967296 /\forall i,i<n ->let row:=log_record_at s data i in
w2n(load_table(memory s)row 16)<=1048576 /\w2n(load_table(memory s)row 32)<=1073741824.

Fixpoint row_prefix {F}(s:state 64 F) data (n:nat):N:=
match n with
| O=>16
| S i=>row_prefix s data i + row_size_at s data (N.of_nat i)
end.
Definition log_budget {F}(s:state 64 F) data (n:N):=row_prefix s data(N.to_nat n).

Lemma budget_next {F}(s:state 64 F) data i:
log_budget s data(i+1)=log_budget s data i+row_size_at s data i.
Proof.
unfold log_budget;rewrite N.add_1_r,N2Nat.inj_succ;cbn[row_prefix];now rewrite N2Nat.id.
Qed.

Lemma budget_fit {F}(s:state 64 F) data n:
row_limits s data n ->forall i,i<=n ->
log_budget s data i<=16+i*1108344896 /\log_budget s data i+400<dimword 64.
Proof.
intros(L & Rows).
assert(B:forall i,i<=n ->log_budget s data i<=16+i*1108344896).
{ intro i;induction i as[|i Step]using N.peano_ind.
- intros;change(16<=16);lia.
- intro I;rewrite <-N.add_1_r,budget_next.
specialize(Step ltac:(lia));specialize(Rows i ltac:(lia)).
unfold row_size_at;cbv zeta in *;lia. }
intros i I;specialize(B i I);split;[exact B|change(dimword 64)with 18446744073709551616;lia].
Qed.
End Qz3802.

Module Qz3803.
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
Import Qz8c Qze3.
Import Qz5 Qz3 Qz1 Qz1c6 Qz18 Qz9d Qz38e Qz392 Qz959 Qz389 Qz388 Qz67 Qz2b6 Qz4a Qze7 Qz64.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz414 Qz7 Qz5c5 Qz16a Qz86 Qz8f Qz1c5 Qz156 Qz389.
Import Qz38d Qz3f5.
Import Parameters.

Import Qz3f1 Qz15f8 Qz3ef Qz1c Qz38d Qz3f5.
Import Qz15f9 Qz15fa Qz19.
Import Qz40 Qz15fd Qz15fc Qz5c3 Qz69f.
Local Ltac at_words:=unfold has_word;cbn [set_var set_locals dec_clock locals];rewrite !FLOOKUP_UPDATE;reflexivity || assumption.
Import Qz15fe Qz5f3 Qz42 Qz8f Qz4d Qz8c.
Import Qz6f5 Qzd4 Qz19d2.

Import Qz3802 Qz75c Qz1852 Qz10e Qz1.

Definition budget_body:=match first_loop(function_body guestFn_logs_encoded_bound)with Some(_,p)=>p|None=>Skip end.
Definition log_index:exp 64:=Op asm.Add[loc "p";Panop Mul[loc "i";panLang.Const(n2w 8)]].
Lemma budget_read {F}(s:state 64 F) data i v:
has_word s(strlit "p")data ->has_word s(strlit "i")(n2w i) ->
eval s(panLang.Load One log_index)=Some v ->v=ValWord(log_record_at s data i).
Proof.
intros P I V;unfold log_record_at,load_table.
refine(Qz1852.loaded_word _ _ _ _ _ _ (Qz6f5.loaded_word _ _) V).
change(eval s(loc "p")=Some(ValWord data))in P.
change(eval s(loc "i")=Some(ValWord(n2w i)))in I.
unfold log_index;cbn[eval extra.OPT_MMAP];rewrite P,I.
change (Some(ValWord(data+(n2w i*n2w 8+n2w 0))%w)=Some(ValWord(data+n2w(i*8))%w)).
rewrite (proj1 WORD_ADD_0),word_mul_n2w;reflexivity.
Qed.

Lemma budget_field {F}(s:state 64 F) row off v:
has_word s(strlit "log")row ->eval s(log_field off)=Some v ->
v=ValWord(load_table(memory s)row off).
Proof.
intros H E;unfold load_table.
exact(Qz1852.loaded_word _ _ _ _ _ (increment_eval s _ _ (n2w off) H)(Qz6f5.loaded_word _ _) E).
Qed.

Definition budget_add:=Op asm.Add[loc "total";panLang.Const(n2w 64);Panop Mul[log_field 16;panLang.Const(n2w 33)];log_field 32].
Lemma budget_addition {F}(s:state 64 F) row x v:
has_word s(strlit "log")row ->has_word s(strlit "total")(n2w x) ->
eval s budget_add=Some v ->
v=ValWord(n2w(x+64+w2n(load_table(memory s)row 16)*33+w2n(load_table(memory s)row 32))).
Proof.
intros L H E.
change(eval s(loc "total")=Some(ValWord(n2w x)))in H.
assert(A:exists a b,eval s(log_field 16)=Some a /\eval s(log_field 32)=Some b).
{ unfold budget_add in E;cbn[eval extra.OPT_MMAP]in E;rewrite H in E.
destruct(eval s(log_field 16))as[[[a]| | ]|]eqn:X;try discriminate E;
destruct(eval s(log_field 32))eqn:Y;try discriminate E;eauto. }
destruct A as(a & b & X & Y).
rewrite(budget_field _ _ _ _ L X)in X;rewrite(budget_field _ _ _ _ L Y)in Y.
assert(T:eval s budget_add=Some(ValWord(n2w(x+64+w2n(load_table(memory s)row 16)*33+w2n(load_table(memory s)row 32))))).
{ apply sum_four_value;[exact H|reflexivity| |rewrite n2w_w2n;exact Y].
rewrite <-word_mul_n2w,n2w_w2n;cbn[eval extra.OPT_MMAP];rewrite X;reflexivity. }
rewrite T in E;now injection E.
Qed.

Lemma budget_step {F}(s t:state 64 F) data n i x:
has_word s(strlit "p")data ->has_word s(strlit "n")n ->
has_word s(strlit "i")(n2w i) ->has_word s(strlit "total")(n2w x) ->
evaluate(budget_body,s)=(None,t) ->
memory t=memory s /\has_word t(strlit "p")data /\has_word t(strlit "n")n /\
has_word t(strlit "i")(n2w(i+1)) /\has_word t(strlit "total")(n2w(x+row_size_at s data i)).
Proof.
intros P Nn I T E.
destruct(normal_decl _ _ _ _ _ _ E)as(v & u & Read & Run & ->).
rewrite(budget_read s data i _ P I Read)in Run.
destruct(seq_done _ _ _ _ Run)as(z & A & B).
destruct(Qz75c.assigned_value _ _ _ _ A)as(y & Y & ->).
set(r:=log_record_at s data i)in *;set(a:=set_var(strlit "log")(ValWord r)s)in *.
assert(L:has_word a(strlit "log")r)by(unfold a;at_words).
assert(H:has_word a(strlit "total")(n2w x))by(unfold a;at_words).
pose proof(budget_addition a _ x y L H Y)as Ey.
subst y.
destruct(Qz75c.assigned_value _ _ _ _ B)as(q & Q & ->).
lazymatch type of Q with eval ?b _=_=>set(d:=b)in * end.
assert(J:has_word d(strlit "i")(n2w i))by(unfold d,a;at_words).
change(eval d(increment(strlit "i")(n2w 1))=Some q)in Q.
rewrite(increment_eval _ _ _ _ J),word_add_n2w in Q;injection Q as <-.
unfold row_size_at;fold r;cbv zeta.
rewrite !N.add_assoc.
split;[reflexivity|].
repeat split;unfold has_word;rewrite leave_local_other by discriminate;
unfold d,a;cbn [set_var locals memory];try rewrite !FLOOKUP_UPDATE;try reflexivity;try assumption.
Qed.
End Qz3803.

Module Qz3804.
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
Import Qz8c Qze3.
Import Qz5 Qz3 Qz1 Qz1c6 Qz18 Qz9d Qz38e Qz392 Qz959 Qz389 Qz388 Qz67 Qz2b6 Qz4a Qze7 Qz64.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz414 Qz7 Qz5c5 Qz16a Qz86 Qz8f Qz1c5 Qz156 Qz389.
Import Qz38d Qz3f5.
Import Parameters.

Import Qz3f1 Qz15f8 Qz3ef Qz1c Qz38d Qz3f5.
Import Qz15f9 Qz15fa Qz19.
Import Qz40 Qz15fd Qz15fc Qz5c3 Qz69f.
Local Ltac at_words:=unfold has_word;cbn [set_var set_locals dec_clock locals];rewrite !FLOOKUP_UPDATE;reflexivity || assumption.
Import Qz15fe Qz5f3 Qz42 Qz8f Qz4d Qz8c.
Import Qz6f5 Qzd4 Qz19d2.

Import Qz3802 Qz75c Qz1852 Qz10e Qz1.

Import Qz3803 Qz11b7 Qz365 Qz73.

Definition budget_loop:=While(Cmp asm.Less(loc "i")(loc "n"))budget_body.

Lemma budget_loop_total {F}(orig s t:state 64 F) data n i:
row_limits orig data n ->i<=n ->memory s=memory orig ->
has_word s(strlit "p")data ->has_word s(strlit "n")(n2w n) ->
has_word s(strlit "i")(n2w i) ->has_word s(strlit "total")(n2w(log_budget orig data i)) ->
evaluate(budget_loop,s)=(None,t) ->
has_word t(strlit "total")(n2w(log_budget orig data n)).
Proof.
intros Bounds;pose proof(proj1 Bounds)as Lim.
remember(clock s)as fuel;revert s i Heqfuel;induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0).
intros s i -> Le Mem P Nn I Tot Run.
pose proof(eval_cmp_less s(loc "i")(loc "n")(n2w i)(n2w n) I Nn)as G.
rewrite small_lt_warm in G by lia.
unfold budget_loop in Run;rewrite evaluate_eqn in Run;cbn [evaluate_body]in Run;rewrite G in Run.
destruct(N.ltb_spec i n)as[L|Ge].
- change(negb(bool_decide((n2w 1:word 64)=n2w 0)))with true in Run.
destruct(clock s=?0)eqn:Time in Run;[discriminate|apply N.eqb_neq in Time].
rewrite fix_clock_evaluate in Run.
destruct(evaluate(budget_body,dec_clock s))as[[r|]u]eqn:B in Run.
+ pose proof(byte_flow_sound budget_body eq_refl _ _ _ B)as Ord;destruct r;try discriminate;contradiction.
+ pose proof(evaluate_clock _ _ _ _ B)as C;change(clock u<=clock s-1)in C.
destruct(budget_step (dec_clock s)u data(n2w n)i(log_budget orig data i) P Nn I Tot B)
as(M & Pu & Nu & J & T).
refine(IH(clock u)ltac:(lia)u(i+1)eq_refl ltac:(lia)(eq_trans M Mem)Pu Nu J _ Run).
rewrite budget_next;unfold row_size_at,log_record_at in T|-*;change(memory(dec_clock s))with(memory s)in T;rewrite Mem in T;exact T.
- assert(i=n)by lia;subst i;injection Run as <-;exact Tot.
Qed.

Definition log_count_at {F}(s:state 64 F) logs:=w2n(load_table(memory s)logs 8).
Definition log_data_at {F}(s:state 64 F) logs:=load_table(memory s)logs 0.
Definition receipt_budget {F}(s:state 64 F) logs:=
log_budget s(log_data_at s logs)(log_count_at s logs).

Theorem logs_bound_return {F}(s t:state 64 F) logs val:
has_word s(strlit "logs")logs ->
row_limits s(log_data_at s logs)(log_count_at s logs) ->
evaluate(function_body guestFn_logs_encoded_bound,s)=(Some(panSem.Return val),t) ->
val=ValWord(n2w(receipt_budget s logs)) /\receipt_budget s logs+400<dimword 64.
Proof.
intros L Limits Run.
split;[|exact(proj2(budget_fit _ _ _ Limits _ (N.le_refl _)))].
destruct(returned_decl _ _ _ _ _ _ _ Run)as(n & z & Nread & Run1 & ->).
pose proof(Qz1852.loaded_word _ _ _ _ _ (increment_eval s _ _ (n2w 8) L)(Qz6f5.loaded_word _ _) Nread)as NE.
change(n=ValWord(load_table(memory s)logs 8))in NE;subst n.
destruct(returned_decl _ _ _ _ _ _ _ Run1)as(p & z1 & Pread & Run2 & ->).
lazymatch type of Pread with eval ?st _=_=>set(u:=st)in * end.
assert(Lu:has_word u(strlit "logs")logs)by(unfold u;at_words).
pose proof(Qz1852.loaded_word _ _ _ _ _ (increment_eval u _ _ (n2w 0) Lu)(Qz6f5.loaded_word _ _) Pread)as PE.
change(p=ValWord(log_data_at s logs))in PE;subst p.
destruct(returned_decl _ _ _ _ _ _ _ Run2)as(total & z2 & T & Run3 & ->).
destruct(returned_decl _ _ _ _ _ _ _ Run3)as(i & z3 & I & Run4 & ->).
injection T as <-;injection I as <-.
lazymatch type of Run4 with evaluate(_,?st)=_=>set(head:=st)in * end.
change(evaluate(Seq budget_loop(panLang.Return(loc "total")),head)=(Some(panSem.Return val),z3))in Run4.
destruct(seq_return_after budget_loop _ head z3 val (fun a b w E=>byte_flow_sound budget_loop eq_refl a b _ E) Run4)as(v & Loop & Tail).
assert(Nn:has_word head(strlit "n")(n2w(log_count_at s logs)))by(unfold log_count_at;rewrite n2w_w2n;unfold head,u;at_words).
pose proof(budget_loop_total s head v _ _ 0 Limits (N.le_0_l _) eq_refl
ltac:(unfold head;at_words) Nn ltac:(unfold head;at_words) ltac:(unfold head;at_words) Loop)as Q.
pose proof(return_value_eval _ _ _ _ Tail)as R.
change(eval v(loc "total")=Some(ValWord(n2w(receipt_budget s logs))))in Q.
rewrite R in Q;now injection Q.
Qed.
End Qz3804.

Module Qz3805.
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
Import Qz8c Qze3.
Import Qz5 Qz3 Qz1 Qz1c6 Qz18 Qz9d Qz38e Qz392 Qz959 Qz389 Qz388 Qz67 Qz2b6 Qz4a Qze7 Qz64.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz414 Qz7 Qz5c5 Qz16a Qz86 Qz8f Qz1c5 Qz156 Qz389.
Import Qz38d Qz3f5.
Import Parameters.

Import Qz3f1 Qz15f8 Qz3ef Qz1c Qz38d Qz3f5.
Import Qz15f9 Qz15fa Qz19.
Import Qz40 Qz15fd Qz15fc Qz5c3 Qz69f.
Local Ltac at_words:=unfold has_word;cbn [set_var set_locals dec_clock locals];rewrite !FLOOKUP_UPDATE;reflexivity || assumption.
Import Qz15fe Qz5f3 Qz42 Qz8f Qz4d Qz8c.
Import Qz6f5 Qzd4 Qz19d2.

Import Qz3802 Qz75c Qz1852 Qz10e Qz1.

Import Qz3801 Qz3803 Qz9d.

Theorem budget_row_finish {F}(s t:state 64 F) row topics endp item len i:
mapped s ->has_word s(strlit "q")row ->has_word s(strlit "tstart")topics ->has_word s(strlit "t")endp ->
has_word s(strlit "log")item ->has_word s(strlit "i")(n2w i) ->
load_table(memory s)item 32=len ->
(w2n(item+n2w 32)%w+8<=w2n row \/w2n endp<=w2n(item+n2w 32)%w) ->
w2n row+9<=w2n topics ->w2n topics+9<=w2n endp ->w2n endp+128<dimword 64 ->
evaluate(finish_log_row,s)=(None,t) ->
exists q,has_word t(strlit "q")q /\w2n row<=w2n q<=w2n endp+9+w2n len /\
globals t=globals s /\unchanged_around_bytes s t(w2n row)(w2n endp+9+w2n len-w2n row) /\
has_word t(strlit "i")(n2w(i+1)).
Proof.
intros M Q T E L I Field Apart R0 R1 Max Run;assert(Phys:heapEnd+256<dimword 64)by(vm_compute;reflexivity).
destruct(seq_done _ _ _ _ Run)as(a & Finish & Tail);destruct(seq_done _ _ _ _ Tail)as(b & Inc & Tail2).
destruct(budget_finish_call s a (loc "tstart")(loc "t") topics endp M T E R1 ltac:(lia) Finish)as(n & Wa & N & End & Ga & A & La).
assert(Ta:has_word a(strlit "tstart")topics)by(unfold has_word;rewrite La by discriminate;exact T).
pose proof(copy_width_effect "r" "tstart" _ _ _ _ Ta Wa Inc)as ->;set(pa:=(topics+n2w n)%w);set(b:=set_var(strlit "r")(ValWord pa)a)in *.
assert(B:has_word b(strlit "r")pa)by(unfold b,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Pa:w2n pa=w2n topics+n)by(unfold pa;apply frame_slot_offset;lia).
assert(Qb:has_word b(strlit "q")row)by(unfold b,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE,La by discriminate;exact Q).
destruct(seq_done _ _ _ _ Tail2)as(c & Data & Tail3);destruct(seq_done _ _ _ _ Tail3)as(d & Inc2 & Tail4).
assert(Ma:mapped a)by exact(mapped_preserved _ _ _ _ Finish M).
destruct(budget_data_call b c (loc "r")(log_field 24)(log_field 32) pa Ma B ltac:(lia) Data)as(k & Wc & K & Bound & Gc & C & (count & Read & Limit) & Lc).
assert(Lb:has_word b(strlit "log")item)by(unfold b,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE,La by discriminate;exact L).
pose proof(budget_field b item 32 _ Lb Read)as Len.
unfold load_table in Len,Field;change(memory b)with(memory a)in Len.
rewrite A in Len by(destruct Apart;[left|right];lia).
rewrite Field in Len;injection Len as ->.
unfold string_frontier in Bound.
unfold string_frontier in Bound.
assert(Rc:has_word c(strlit "r")pa)by(unfold has_word;rewrite Lc by discriminate;exact B).
pose proof(copy_width_effect "r" "r" _ _ _ _ Rc Wc Inc2)as ->;set(pc:=(pa+n2w k)%w);set(d:=set_var(strlit "r")(ValWord pc)c)in *.
assert(Pc:w2n pc=w2n pa+k)by(unfold pc;apply frame_slot_offset;lia).
assert(Rd:has_word d(strlit "r")pc)by(unfold d,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Qd:has_word d(strlit "q")row)by(unfold d,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE,Lc by discriminate;exact Qb).
destruct(seq_done _ _ _ _ Tail4)as(e & Compact & Tail5);destruct(seq_done _ _ _ _ Tail5)as(f & Inc3 & Inc4).
destruct(budget_finish_call d e (loc "q")(loc "r") row pc (mapped_preserved _ _ _ _ Data Ma) Qd Rd ltac:(lia) ltac:(lia) Compact)as(h & We & H & Ce & Ge & Keep & Le).
assert(Qe:has_word e(strlit "q")row)by(unfold has_word;rewrite Le by discriminate;exact Qd).
pose proof(copy_width_effect "q" "q" _ _ _ _ Qe We Inc3)as ->;destruct(assignment_state _ _ _ _ Inc4)as(z & ReadI & ->).
assert(Ie:has_word e(strlit "i")(n2w i)).
{ unfold has_word;rewrite Le by discriminate;unfold d;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE,Lc by discriminate.
unfold b;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE,La by discriminate;exact I. }
lazymatch type of ReadI with eval ?y _=_=>assert(Iy:has_word y(strlit "i")(n2w i))by at_words end.
rewrite(increment_eval _ _ _ _ Iy),word_add_n2w in ReadI;injection ReadI as <-.
exists(row+n2w h)%w;split;[unfold has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity|].
split;[rewrite frame_slot_offset by lia;lia|split;[exact(eq_trans Ge(eq_trans Gc Ga))|]].
split;[|at_words].
intros addr Low;change(memory e addr=memory s addr).
rewrite Keep by(destruct Low;[left|right];lia);change(memory c addr=memory s addr).
rewrite C by(destruct Low;[left|right];lia);apply A;destruct Low;[left|right];lia.
Qed.
End Qz3805.

Module Qz3806.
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
Import Qz8c Qze3.
Import Qz5 Qz3 Qz1 Qz1c6 Qz18 Qz9d Qz38e Qz392 Qz959 Qz389 Qz388 Qz67 Qz2b6 Qz4a Qze7 Qz64.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz414 Qz7 Qz5c5 Qz16a Qz86 Qz8f Qz1c5 Qz156 Qz389.
Import Qz38d Qz3f5.
Import Parameters.

Import Qz3f1 Qz15f8 Qz3ef Qz1c Qz38d Qz3f5.
Import Qz15f9 Qz15fa Qz19.
Import Qz40 Qz15fd Qz15fc Qz5c3 Qz69f.
Local Ltac at_words:=unfold has_word;cbn [set_var set_locals dec_clock locals];rewrite !FLOOKUP_UPDATE;reflexivity || assumption.
Import Qz15fe Qz5f3 Qz42 Qz8f Qz4d Qz8c.
Import Qz6f5 Qzd4 Qz19d2.

Import Qz3802 Qz75c Qz1852 Qz10e Qz1.

Import Qz3803 Qz11b7 Qz365 Qz73.

Import Qz15fb Qz9d.

Theorem indexed_receipt_loop {F} g body n (I:N->state 64 F->Prop):
ordinary_with_bytes body=true ->
(forall j s,j<=n ->I j s ->eval s g=Some(ValWord(if j<?n then n2w 1 else n2w 0))) ->
(forall j s,j<=n ->I j s ->I j(dec_clock s)) ->
(forall j s t,j<n ->I j s ->evaluate(body,s)=(None,t) ->I(j+1)t) ->
forall s t,I 0 s ->evaluate(While g body,s)=(None,t) ->I n t.
Proof.
intros Safe Guard Tick Step s t.
generalize(N.le_0_l n);generalize 0 as i.
remember(clock s)as fuel;revert s Heqfuel;induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0).
intros s -> i Le Is Run.
rewrite evaluate_eqn in Run;cbn [evaluate_body]in Run;rewrite(Guard i s Le Is)in Run.
destruct(N.ltb_spec i n)as[L|Ge].
- change(negb(bool_decide((n2w 1:word 64)=n2w 0)))with true in Run.
destruct(clock s=?0)eqn:Time in Run;[discriminate|apply N.eqb_neq in Time].
rewrite fix_clock_evaluate in Run.
destruct(evaluate(body,dec_clock s))as[[r|]u]eqn:B in Run.
+ pose proof(byte_flow_sound body Safe _ _ _ B)as Ord;destruct r;try discriminate;contradiction.
+ pose proof(evaluate_clock _ _ _ _ B)as C;change(clock u<=clock s-1)in C.
exact(IH(clock u)ltac:(lia)u eq_refl (i+1)ltac:(lia)(Step i _ _ L (Tick i s Le Is) B) Run).
- assert(i=n)by lia;subst i;injection Run as <-;exact Is.
Qed.

Definition topic_written {F}(start s:state 64 F) base j:=
mapped s /\has_word s(strlit "j")(n2w j) /\
(exists p,has_word s(strlit "t")p /\w2n p=base+j*33) /\
globals s=globals start /\unchanged_around_bytes start s base(j*33) /\
forall k,k<>strlit "t" ->k<>strlit "j" ->k<>strlit "w" ->FLOOKUP(locals s)k=FLOOKUP(locals start)k.

Lemma topic_written_next {F}(start s u:state 64 F) base j:
base+(j+1)*33+128<dimword 64 ->topic_written start s base j ->
evaluate(topic_step,s)=(None,u) ->topic_written start u base(j+1).
Proof.
intros Fit (M & J & (p & P & Bound) & G & Mem & Local) Run.
destruct(seq_done _ _ _ _ Run)as(x & Call & Tail);destruct(seq_done _ _ _ _ Tail)as(y & Advance & Inc).
destruct(receipt_fixed_call s x (loc "t") topic_source 32 p M P ltac:(lia) ltac:(lia) Call)as(W & End & Gx & Writes & Kept).
assert(Px:has_word x(strlit "t")p)by(unfold has_word;rewrite Kept by discriminate;exact P).
destruct(assignment_state _ _ _ _ Advance)as(v & Read & ->);cbn [eval OPT_MMAP loc]in Read;rewrite Px,W in Read.
change(Some(ValWord(p+(n2w 33+n2w 0))%w)=Some v)in Read;rewrite(proj1 WORD_ADD_0)in Read;injection Read as <-.
destruct(assignment_state _ _ _ _ Inc)as(z & Z & ->).
assert(Jx:has_word x(strlit "j")(n2w j))by(unfold has_word;rewrite Kept by discriminate;exact J).
lazymatch type of Z with eval ?y _=_=>assert(Jy:has_word y(strlit "j")(n2w j))by at_words end.
rewrite(increment_eval _ _ _ _ Jy),word_add_n2w in Z;injection Z as <-.
split;[exact(mapped_preserved _ _ _ _ Run M)|split;[at_words|split]].
- exists(p+n2w 33)%w;split;[at_words|rewrite frame_slot_offset by lia;lia].
- split;[exact(eq_trans Gx G)|split].
+ intros a A;change(memory x a=memory start a);rewrite Writes by(destruct A;[left|right];lia).
apply Mem;destruct A;[left|right];lia.
+ intros k Kt Kj Kw;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat match goal with |- context[if ?test then _ else _]=>destruct test;try congruence end;rewrite Kept by assumption;apply Local;assumption.
Qed.

Theorem topic_written_all {F}(s t:state 64 F) p n:
mapped s ->has_word s(strlit "t")p ->has_word s(strlit "nt")(n2w n) ->has_word s(strlit "j")(n2w 0) ->
n<=1048576 ->w2n p+n*33+128<dimword 64 ->
evaluate(While topic_guard topic_step,s)=(None,t) ->topic_written s t(w2n p)n.
Proof.
intros M P Nt J Lim Fit.
refine(indexed_receipt_loop topic_guard topic_step n (fun i u=>topic_written s u(w2n p)i)eq_refl _ _ _ s t _).
- intros i u Le (_ & I & _ & _ & _ & Local).
assert(Nu:has_word u(strlit "nt")(n2w n))by(unfold has_word;rewrite Local by discriminate;exact Nt).
unfold topic_guard;rewrite(eval_cmp_less u(loc "j")(loc "nt")(n2w i)(n2w n) I Nu),small_lt_warm by lia;reflexivity.
- intros;assumption.
- intros i u v L;apply topic_written_next;lia.
- split;[exact M|split;[exact J|split;[exists p;split;[exact P|lia]|]]].
split;[reflexivity|split;[intros a _;reflexivity|intros;reflexivity]].
Qed.
End Qz3806.

Module Qz3807.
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
Import Qz8c Qze3.
Import Qz5 Qz3 Qz1 Qz1c6 Qz18 Qz9d Qz38e Qz392 Qz959 Qz389 Qz388 Qz67 Qz2b6 Qz4a Qze7 Qz64.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz414 Qz7 Qz5c5 Qz16a Qz86 Qz8f Qz1c5 Qz156 Qz389.
Import Qz38d Qz3f5.
Import Parameters.

Import Qz3f1 Qz15f8 Qz3ef Qz1c Qz38d Qz3f5.
Import Qz15f9 Qz15fa Qz19.
Import Qz40 Qz15fd Qz15fc Qz5c3 Qz69f.
Local Ltac at_words:=unfold has_word;cbn [set_var set_locals dec_clock locals];rewrite !FLOOKUP_UPDATE;reflexivity || assumption.
Import Qz15fe Qz5f3 Qz42 Qz8f Qz4d Qz8c.
Import Qz6f5 Qzd4 Qz19d2.

Import Qz3802 Qz75c Qz1852 Qz10e Qz1.

Import Qz3801 Qz3803 Qz9d.

Import Qz3805 Qz3806.

Definition log_cell_free (lo hi:N)(a:word 64):=w2n a+8<=lo \/hi<=w2n a.

Theorem budget_row_written {F}(s t:state 64 F) q data i:
mapped s ->has_word s(strlit "q")q ->has_word s(strlit "p")data ->has_word s(strlit "i")(n2w i) ->
let item:=log_record_at s data i in let size:=row_size_at s data i in
w2n q+size<=heapEnd ->w2n(load_table(memory s)item 16)<=1048576 ->
log_cell_free(w2n q)(w2n q+size)(item+n2w 16)%w ->
log_cell_free(w2n q)(w2n q+size)(item+n2w 32)%w ->
evaluate(log_entry_body,s)=(None,t) ->
exists next,has_word t(strlit "q")next /\w2n q<=w2n next<=w2n q+size /\
globals t=globals s /\unchanged_around_bytes s t(w2n q)size /\has_word t(strlit "i")(n2w(i+1)).
Proof.
intros M Q P I item size Max Nt A16 A32 Run.
unfold log_cell_free in A16,A32.
set(top:=load_table(memory s)item 16)in *;set(len:=load_table(memory s)item 32)in *.
assert(Size:size=64+w2n top*33+w2n len)by reflexivity.
assert(Phys:heapEnd+256<dimword 64)by(vm_compute;reflexivity).
destruct(normal_decl _ _ _ _ _ _ Run)as(logval & z & ReadLog & Run1 & ->).
assert(Logval:logval=ValWord item)by exact(budget_read s data i _ P I ReadLog).
destruct(normal_decl _ _ _ _ _ _ Run1)as(r & z1 & Read & Run2 & ->).
set(u:=set_var(strlit "log")logval s)in *.
assert(Qu:has_word u(strlit "q")q)by(unfold u;at_words).
change(eval u(increment(strlit "q")(n2w 9))=Some r)in Read;rewrite(increment_eval _ _ _ _ Qu)in Read;injection Read as <-.
set(r:=(q+n2w 9)%w);set(b:=set_var(strlit "r")(ValWord r)u)in *.
assert(R:w2n r=w2n q+9)by(unfold r;apply frame_slot_offset;lia).
destruct(normal_bind _ _ _ _ _ _ _ Run2)as(vs & pc & ls & sh & val & mid & last & Args & Look & Call & Tail & ->).
change(OPT_MMAP(eval b)[loc "r";log_field 0;Const(n2w 20)]=Some vs)in Args.
assert(Rb:has_word b(strlit "r")r)by(unfold b;at_words).
cbn [OPT_MMAP]in Args;change(eval b(loc "r")=Some(ValWord r))in Rb;rewrite Rb in Args;destruct(eval b(log_field 0))as[src|]in Args;[|discriminate Args];injection Args as <-.
assert(Mb:mapped b)by exact M.
assert(Fn:FLOOKUP guest_table(strlit "rlp_encode_bytes")=Some([(strlit "dst",One);(strlit "src",One);(strlit "n",One)],(encode_bytes,One)))by(vm_compute;reflexivity).
lazymatch type of Look with lookup_code ?cd _ _=_=>change cd with (code b) in Look end;unfold lookup_code in Look;rewrite(proj1 Mb),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in * end.
assert(D:has_word entry(strlit "dst")r)by(unfold entry,has_word;cbn [set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Nn:has_word entry(strlit "n")(n2w 20))by(unfold entry,has_word;cbn [set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(access_string_output entry mid r (n2w 20) val M D Nn ltac:(change(9<=20<=55);lia) ltac:(lia) Call)as(Val & Fit & G & W).
change(val=ValWord(n2w 21))in Val;subst val;change(w2n r+21<=heapEnd+31)in Fit.
set(c:=set_var(strlit "w")(ValWord(n2w 21))(set_locals(locals b)mid))in *.
destruct(seq_done _ _ _ _ Tail)as(d & Advance & Decl).
assert(Rc:has_word c(strlit "r")r)by(unfold c,b;at_words).
assert(Wc:has_word c(strlit "w")(n2w 21))by(unfold c;at_words).
pose proof(copy_width_effect "r" "r" c d r 21 Rc Wc Advance)as ->.
set(ts:=(r+n2w 21)%w);set(d:=set_var(strlit "r")(ValWord ts)c)in *.
assert(Ts:w2n ts=w2n r+21)by(unfold ts;apply frame_slot_offset;lia).
destruct(normal_decl _ _ _ _ _ _ Decl)as(v & z2 & V & Decl2 & ->);assert(Vr:has_word d(strlit "r")ts)by(unfold d;at_words).
change(FLOOKUP(locals d)(strlit "r")=Some v)in V;rewrite Vr in V;injection V as <-.
set(e:=set_var(strlit "tstart")(ValWord ts)d)in *.
destruct(normal_decl _ _ _ _ _ _ Decl2)as(v & z3 & V & Decl3 & ->).
assert(Re:has_word e(strlit "r")ts)by(unfold e;at_words).
change(eval e(increment(strlit "r")(n2w 9))=Some v)in V;rewrite(increment_eval _ _ _ _ Re)in V;injection V as <-.
set(ptr:=(ts+n2w 9)%w);set(f:=set_var(strlit "t")(ValWord ptr)e)in *.
destruct(normal_decl _ _ _ _ _ _ Decl3)as(nt & z4 & ReadNt & Decl4 & ->).
destruct(normal_decl _ _ _ _ _ _ Decl4)as(j & z5 & ReadJ & Both & ->).
lazymatch type of Both with evaluate(_,?st)=_=>set(head:=st)in * end.
change(evaluate(Seq(While topic_guard topic_step)finish_log_row,head)=(None,z5))in Both.
destruct(seq_done _ _ _ _ Both)as(v & Loop & Finish).
assert(Ptr:w2n ptr=w2n ts+9)by(unfold ptr;apply frame_slot_offset;lia).
assert(Hp:has_word head(strlit "t")ptr)by(unfold head,f;at_words).
assert(Ht:has_word head(strlit "tstart")ts)by(unfold head,f,e;at_words).
assert(Hq:has_word head(strlit "q")q)by(unfold head,f,e,d,c,b,u;at_words).
assert(Mh:mapped head)by exact(mapped_preserved _ _ _ _ Call M).
assert(Lf:has_word f(strlit "log")item)by(unfold f,e,d,c,b,u;rewrite Logval;at_words).
pose proof(budget_field f item 16 nt Lf ReadNt)as TN.
unfold load_table in TN;change(memory f)with(memory mid)in TN.
change(unchanged_around_bytes s mid(w2n r)21)in W.
rewrite W in TN by(destruct A16;[left|right];lia).
change(nt=ValWord top)in TN.
assert(Nh:has_word head(strlit "nt")(n2w(w2n top)))by(unfold head;rewrite n2w_w2n,TN;at_words).
assert(Jh:has_word head(strlit "j")(n2w 0))by(unfold head;injection ReadJ as <-;at_words).
destruct(topic_written_all head v ptr (w2n top) Mh Hp Nh Jh Nt ltac:(lia) Loop)
as(Mv & _ & (endp & End & Interval) & Gv & Mem & Local).
assert(Qv:has_word v(strlit "q")q)by(unfold has_word;rewrite Local by discriminate;exact Hq).
assert(Tv:has_word v(strlit "tstart")ts)by(unfold has_word;rewrite Local by discriminate;exact Ht).
assert(Lv:has_word v(strlit "log")item)by(unfold has_word;rewrite Local by discriminate;unfold head;at_words).
assert(Iv:has_word v(strlit "i")(n2w i))by(unfold has_word;rewrite Local by discriminate;unfold head,f,e,d,c,b,u;at_words).
assert(Field:load_table(memory v)item 32=len).
{ unfold load_table;rewrite Mem by(destruct A32;[left|right];lia).
change(memory head)with(memory mid);rewrite W by(destruct A32;[left|right];lia);reflexivity. }
destruct(budget_row_finish v z5 q ts endp item len i Mv Qv Tv End Lv Iv Field
ltac:(destruct A32;[left|right];lia) ltac:(lia) ltac:(lia) ltac:(lia) Finish)as(next & Result & Bound & Gz & Old & Iz).
exists next;split;[repeat (apply leave_word;[discriminate|]);exact Result|split;[lia|split;[exact(eq_trans Gz(eq_trans Gv G))|]]].
split;[|repeat (apply leave_word;[discriminate|]);exact Iz].
intros a Low;change(memory z5 a=memory s a);rewrite Old,Mem by(destruct Low;[left|right];lia).
change(memory mid a=memory s a);apply W;destruct Low;[left|right];lia.
Qed.
End Qz3807.

Module Qz3808.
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
Import Qz8c Qze3.
Import Qz5 Qz3 Qz1 Qz1c6 Qz18 Qz9d Qz38e Qz392 Qz959 Qz389 Qz388 Qz67 Qz2b6 Qz4a Qze7 Qz64.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz414 Qz7 Qz5c5 Qz16a Qz86 Qz8f Qz1c5 Qz156 Qz389.
Import Qz38d Qz3f5.
Import Parameters.

Import Qz3f1 Qz15f8 Qz3ef Qz1c Qz38d Qz3f5.
Import Qz15f9 Qz15fa Qz19.
Import Qz40 Qz15fd Qz15fc Qz5c3 Qz69f.
Local Ltac at_words:=unfold has_word;cbn [set_var set_locals dec_clock locals];rewrite !FLOOKUP_UPDATE;reflexivity || assumption.
Import Qz15fe Qz5f3 Qz42 Qz8f Qz4d Qz8c.
Import Qz6f5 Qzd4 Qz19d2.

Import Qz3802 Qz75c Qz1852 Qz10e Qz1.

Import Qz3801 Qz3803 Qz9d.

Import Qz3805 Qz3806.

Import Qz3807 Qz3804 Qz1603.

Lemma budget_order {F}(s:state 64 F)data i n:
i<=n ->log_budget s data i<=log_budget s data n.
Proof.
revert i;induction n as[|n IH]using N.peano_ind.
- intros i Le;assert(i=0)by lia;subst;lia.
- intros i Le;destruct(N.eq_dec i(N.succ n))as[->|H];[lia|].
specialize(IH i ltac:(lia));rewrite <-N.add_1_r,budget_next;lia.
Qed.

Definition log_sources {F}(s:state 64 F)data n lo hi:=
forall i,i<n ->let row:=log_record_at s data i in
log_cell_free lo hi(data+n2w(i*8))%w /\
log_cell_free lo hi(row+n2w 16)%w /\log_cell_free lo hi(row+n2w 32)%w.

Definition row_progress {F}(orig:state 64 F)data n base i (s:state 64 F):=
mapped s /\has_word s(strlit "p")data /\has_word s(strlit "n")(n2w n) /\
has_word s(strlit "i")(n2w i) /\globals s=globals orig /\
unchanged_around_bytes orig s base(log_budget orig data i) /\
exists p,has_word s(strlit "q")p /\base+9<=w2n p<=base+log_budget orig data i.

Lemma row_progress_step {F}(orig s t:state 64 F)data n base i:
row_limits orig data n ->base+log_budget orig data n<=heapEnd ->
log_sources orig data n base(base+log_budget orig data n) ->
i<n ->row_progress orig data n base i s ->evaluate(log_entry_body,s)=(None,t) ->
row_progress orig data n base(i+1)t.
Proof.
intros Limits Room Sources L (M & P & Nn & I & G & Old & q & Q & Bound) Run.
destruct(Sources i L)as(Arr & A & B);unfold log_cell_free in Arr,A,B.
pose proof(budget_order orig data (i+1)n ltac:(lia))as Max;rewrite budget_next in Max.
assert(R:log_record_at s data i=log_record_at orig data i).
{ unfold log_record_at,load_table;rewrite Old by lia;reflexivity. }
assert(Keep:forall off,off=16 \/off=32 ->
load_table(memory s)(log_record_at s data i)off=load_table(memory orig)(log_record_at orig data i)off).
{ intros off [->| ->];rewrite R;unfold load_table at 1 2;rewrite Old by lia;reflexivity. }
assert(Size:row_size_at s data i=row_size_at orig data i).
{ unfold row_size_at;rewrite (Keep 16 (or_introl eq_refl)),(Keep 32 (or_intror eq_refl));reflexivity. }
destruct(budget_row_written s t q data i M Q P I ltac:(lia)
ltac:(rewrite(Keep 16 (or_introl eq_refl));exact(proj1(proj2 Limits i L)))
ltac:(unfold log_cell_free;rewrite R;lia) ltac:(unfold log_cell_free;rewrite R;lia) Run)
as(next & Next & Span & Gt & W & J).
split;[exact(mapped_preserved _ _ _ _ Run M)|].
split;[unfold has_word;rewrite(framed_sound(strlit "p")log_entry_body eq_refl _ _ _ Run Logic.I);exact P|].
split;[unfold has_word;rewrite(framed_sound(strlit "n")log_entry_body eq_refl _ _ _ Run Logic.I);exact Nn|].
split;[exact J|split;[exact(eq_trans Gt G)|]].
rewrite budget_next;split;[|exists next;split;[exact Next|lia]].
intros addr H;rewrite W by lia;apply Old;lia.
Qed.

Theorem row_progress_all {F}(orig s t:state 64 F)data n base:
row_limits orig data n ->base+log_budget orig data n<=heapEnd ->
log_sources orig data n base(base+log_budget orig data n) ->
row_progress orig data n base 0 s ->evaluate(log_rows,s)=(None,t) ->
row_progress orig data n base n t.
Proof.
intros Limits Room Sources.
refine(indexed_receipt_loop (Cmp asm.Less(loc "i")(loc "n")) log_entry_body n (row_progress orig data n base) eq_refl _ _ _ s t).
- intros i u Le (_ & _ & Nn & I & _);pose proof(proj1 Limits).
rewrite(eval_cmp_less u(loc "i")(loc "n")(n2w i)(n2w n) I Nn),small_lt_warm by lia;reflexivity.
- intros;assumption.
- intros i u v L;apply(row_progress_step orig u v data n base i Limits Room Sources L).
Qed.
End Qz3808.

Module Qz3809.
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
Import Qz8c Qze3.
Import Qz5 Qz3 Qz1 Qz1c6 Qz18 Qz9d Qz38e Qz392 Qz959 Qz389 Qz388 Qz67 Qz2b6 Qz4a Qze7 Qz64.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz414 Qz7 Qz5c5 Qz16a Qz86 Qz8f Qz1c5 Qz156 Qz389.
Import Qz38d Qz3f5.
Import Parameters.

Import Qz3f1 Qz15f8 Qz3ef Qz1c Qz38d Qz3f5.
Import Qz15f9 Qz15fa Qz19.
Import Qz40 Qz15fd Qz15fc Qz5c3 Qz69f.
Local Ltac at_words:=unfold has_word;cbn [set_var set_locals dec_clock locals];rewrite !FLOOKUP_UPDATE;reflexivity || assumption.
Import Qz15fe Qz5f3 Qz42 Qz8f Qz4d Qz8c.
Import Qz6f5 Qzd4 Qz19d2.

Import Qz3802 Qz75c Qz1852 Qz10e Qz1.

Import Qz3801 Qz3803 Qz9d.

Import Qz3805 Qz3806.

Import Qz3807 Qz3804 Qz1603.

Import Qz3808.

Theorem encoded_logs_budget {F}(s t:state 64 F) dst logs ret:
mapped s ->has_word s(strlit "dst")dst ->has_word s(strlit "logs")logs ->
row_limits s(log_data_at s logs)(log_count_at s logs) ->
w2n dst+receipt_budget s logs<=heapEnd ->
log_sources s(log_data_at s logs)(log_count_at s logs)(w2n dst)(w2n dst+receipt_budget s logs) ->
evaluate(function_body guestFn_encode_logs,s)=(Some(panSem.Return ret),t) ->
exists size,1<=size<=receipt_budget s logs /\ret=ValWord(n2w size) /\globals t=globals s /\
unchanged_around_bytes s t(w2n dst)(receipt_budget s logs).
Proof.
intros M D L Limits Room Sources Run;assert(Phys:heapEnd+256<dimword 64)by(vm_compute;reflexivity).
destruct(returned_decl _ _ _ _ _ _ _ Run)as(n & z & Nread & Run1 & ->).
destruct(returned_decl _ _ _ _ _ _ _ Run1)as(p & z1 & Pread & Run2 & ->).
destruct(returned_decl _ _ _ _ _ _ _ Run2)as(q & z2 & Read & Run3 & ->).
lazymatch type of Read with eval ?st _=_=>set(u:=st)in * end.
assert(Du:has_word u(strlit "dst")dst)by(unfold u;at_words).
change(eval u(increment(strlit "dst")(n2w 9))=Some q)in Read;rewrite(increment_eval _ _ _ _ Du)in Read;injection Read as <-.
destruct(returned_decl _ _ _ _ _ _ _ Run3)as(i & z3 & Iread & Run4 & ->).
lazymatch type of Run4 with evaluate(_,?st)=_=>set(head:=st)in * end.
change(evaluate(Seq log_rows finish_logs,head)=(Some(panSem.Return ret),z3))in Run4.
destruct(seq_return_after log_rows finish_logs head z3 ret (fun a b w E=>byte_flow_sound log_rows eq_refl a b _ E) Run4)as(v & Loop & Tail).
assert(Dh:has_word head(strlit "dst")dst)by(unfold head;at_words).
set(base:=(dst+n2w 9)%w);assert(Q:has_word head(strlit "q")base)by(unfold head,base;at_words).
assert(Pos:w2n base=w2n dst+9)by(unfold base;apply frame_slot_offset;lia).
pose proof(Qz1852.loaded_word _ _ _ _ _ (increment_eval s _ _ (n2w 8) L)(Qz6f5.loaded_word _ _) Nread)as NE.
change(n=ValWord(load_table(memory s)logs 8))in NE.
lazymatch type of Pread with eval ?st _=_=>set(u0:=st)in * end.
assert(Lu:has_word u0(strlit "logs")logs)by(unfold u0;at_words).
pose proof(Qz1852.loaded_word _ _ _ _ _ (increment_eval u0 _ _ (n2w 0) Lu)(Qz6f5.loaded_word _ _) Pread)as PE.
change(p=ValWord(log_data_at s logs))in PE.
assert(Init:row_progress s(log_data_at s logs)(log_count_at s logs)(w2n dst)0 head).
{ split;[exact M|split;[unfold head,u;rewrite PE;at_words|]].
split;[unfold log_count_at;rewrite n2w_w2n;unfold head,u,u0;rewrite NE;at_words|].
split;[unfold head;injection Iread as <-;at_words|].
split;[reflexivity|split;[intros a _;reflexivity|exists base;split;[exact Q|]]].
change(w2n dst+9<=w2n base<=w2n dst+16);lia. }
destruct(row_progress_all s head v _ _ _ Limits Room Sources Init Loop)
as(Mv & _ & _ & _ & Gv & Mem & endp & E & Bound).
change(w2n dst+9<=w2n endp<=w2n dst+receipt_budget s logs)in Bound.
assert(Dv:has_word v(strlit "dst")dst)by(unfold has_word;rewrite(framed_sound(strlit "dst")log_rows eq_refl _ _ _ Loop Logic.I);exact Dh).
destruct(returned_bind_state _ _ _ _ _ _ _ _ Tail)as(vs & pc & ls & sh & val & mid & last & Args & Look & Call & R & ->).
change(OPT_MMAP(eval v)[loc "dst";loc "q"]=Some vs)in Args;cbn [OPT_MMAP eval loc]in Args;rewrite Dv,E in Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "rlp_finish_list")=Some([(strlit "dst",One);(strlit "payload_end",One)],(function_body guestFn_rlp_finish_list,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 Mv),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
set(payload:=w2n endp-(w2n dst+9));assert(Off:9+payload+w2n dst=w2n endp)by(unfold payload;lia).
assert(V:(dst+n2w(9+payload))%w=endp)by(rewrite <-(n2w_w2n dst)at 1;rewrite word_add_n2w,N.add_comm,Off,n2w_w2n;reflexivity).
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in * end.
assert(De:has_word entry(strlit "dst")dst)by(unfold entry,has_word;cbn [set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Ee:has_word entry(strlit "payload_end")(dst+n2w(9+payload))%w)by(rewrite V;unfold entry,has_word;cbn [set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(finish_list_reserved_range entry mid dst payload val Mv De Ee ltac:(lia) Call)as(-> & G & W).
set(size:=header_width(n2w payload)+payload)in *.
lazymatch type of R with evaluate(_,?st)=_=>set(bound:=st)in * end.
assert(Result:eval bound(loc "total")=Some(ValWord(n2w size)))by(unfold bound;cbn [eval loc set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(encoding_return _ _ _ _ _ Result R)as(-> & ->).
pose proof(header_width_bounds(n2w payload));exists size;split;[unfold size;lia|split;[reflexivity|split;[exact(eq_trans G Gv)|]]].
intros addr Low;change(memory mid addr=memory s addr);rewrite W by(destruct Low;[left|right];lia);exact(Mem addr Low).
Qed.
End Qz3809.

Module Qz380a.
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
Import Qz8c Qze3.
Import Qz5 Qz3 Qz1 Qz1c6 Qz18 Qz9d Qz38e Qz392 Qz959 Qz389 Qz388 Qz67 Qz2b6 Qz4a Qze7 Qz64.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz414 Qz7 Qz5c5 Qz16a Qz86 Qz8f Qz1c5 Qz156 Qz389.
Import Qz38d Qz3f5.
Import Parameters.

Import Qz3f1 Qz15f8 Qz3ef Qz1c Qz38d Qz3f5.
Import Qz15f9 Qz15fa Qz19.
Import Qz40 Qz15fd Qz15fc Qz5c3 Qz69f.
Local Ltac at_words:=unfold has_word;cbn [set_var set_locals dec_clock locals];rewrite !FLOOKUP_UPDATE;reflexivity || assumption.
Import Qz15fe Qz5f3 Qz42 Qz8f Qz4d Qz8c.
Import Qz6f5 Qzd4 Qz19d2.

Import Qz3802 Qz75c Qz1852 Qz10e Qz1.

Import Qz3801 Qz3803 Qz9d.

Import Qz3805 Qz3806.

Import Qz3807 Qz3804 Qz1603.

Import Qz3808.


Definition log_layout {F}(s:state 64 F) logs (safe:word 64 -> Prop):=
safe(logs+n2w 0)%w /\safe(logs+n2w 8)%w /\
row_limits s(log_data_at s logs)(log_count_at s logs) /\
forall i,i<log_count_at s logs ->
let data:=log_data_at s logs in let row:=log_record_at s data i in
safe(data+n2w(i*8))%w /\safe(row+n2w 16)%w /\safe(row+n2w 32)%w.

Lemma layout_sources {F}(s:state 64 F) logs safe lo hi:
log_layout s logs safe ->(forall a,safe a ->log_cell_free lo hi a) ->
log_sources s(log_data_at s logs)(log_count_at s logs)lo hi.
Proof.
intros (_&_&_&Rows) Free i L;specialize(Rows i L);cbn zeta in *;intuition.
Qed.

Lemma log_layout_frame {F}(s t:state 64 F) logs safe:
log_layout s logs safe ->(forall a,safe a ->memory t a=memory s a) ->
log_layout t logs safe /\receipt_budget t logs=receipt_budget s logs.
Proof.
intros (D&C&(Nmax&Limits)&Rows) Keep.
assert (Data: log_data_at t logs=log_data_at s logs).
{ unfold log_data_at,load_table;rewrite Keep by exact D;reflexivity. }
assert (Count: log_count_at t logs=log_count_at s logs).
{ unfold log_count_at,load_table;rewrite Keep by exact C;reflexivity. }
set (p:=log_data_at s logs) in *.
set (n:=log_count_at s logs) in *.
assert (Row: forall i,i<n ->log_record_at t p i=log_record_at s p i).
{ intros i L;unfold log_record_at,load_table;rewrite Keep by exact(proj1(Rows i L));reflexivity. }
assert (Fields: forall i,i<n ->forall k,k=16 \/ k=32 ->
load_table(memory t)(log_record_at s p i)k=load_table(memory s)(log_record_at s p i)k).
{ intros i L k K;destruct(Rows i L)as(_&X&Y);unfold load_table;
destruct K as [-> | ->];rewrite Keep by assumption;reflexivity. }
unfold log_layout,receipt_budget;rewrite Data,Count;split.
- split;[exact D|];split;[exact C|];split.
+ split;[exact Nmax|];intros i L;cbn zeta;rewrite Row by exact L.
rewrite (Fields i L 16),(Fields i L 32) by auto;apply Limits;exact L.
+ intros i L;cbn zeta;rewrite Row by exact L;exact(Rows i L).
- assert (B:forall i,i<=n ->log_budget t p i=log_budget s p i).
{ intro i;induction i as[|i IH] using N.peano_ind;intro L;[reflexivity|].
rewrite <-N.add_1_r,!budget_next,IH by lia.
assert (L0:i<n) by lia;unfold row_size_at;rewrite Row by lia.
rewrite (Fields i L0 16),(Fields i L0 32) by auto;reflexivity. }
apply B;lia.
Qed.

Import Qz3809 Qz1604 Qz362 Qz88a.
Lemma budget_logs_call {F}(s t:state 64 F) p logs:
mapped s ->has_word s(strlit "p")p ->has_word s(strlit "logs")logs ->
row_limits s(log_data_at s logs)(log_count_at s logs) ->
w2n p+receipt_budget s logs<=heapEnd ->
log_sources s(log_data_at s logs)(log_count_at s logs)(w2n p)(w2n p+receipt_budget s logs) ->
evaluate(receipt_logs_write,s)=(None,t) ->
exists size,has_word t(strlit "w")(n2w size) /\1<=size<=receipt_budget s logs /\globals t=globals s /\unchanged_around_bytes s t (w2n p)(receipt_budget s logs) /\
forall k,k<>strlit "w" ->FLOOKUP(locals t)k=FLOOKUP(locals s)k.
Proof.
intros M P Logs Lim Fit Free Call;destruct(width_call_result _ _ _ _ Call)as(vs & pc & ls & sh & val & z & Args & Look & Run & ->).
change(OPT_MMAP(eval s)[loc "p";loc "logs"]=Some vs)in Args;cbn [OPT_MMAP]in Args;change(eval s(loc "p")=Some(ValWord p))in P;rewrite P in Args;change(eval s(loc "logs")=Some(ValWord logs))in Logs;rewrite Logs in Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "encode_logs")=Some([(strlit "dst",One);(strlit "logs",One)],(function_body guestFn_encode_logs,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Run with evaluate(_,?st)=_=>set(entry:=st)in * end.
assert(D:has_word entry(strlit "dst")p)by(unfold entry,has_word;cbn [set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(L:has_word entry(strlit "logs")logs)by(unfold entry,has_word;cbn [set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert (B:receipt_budget entry logs=receipt_budget s logs).
{ unfold receipt_budget,log_budget;change (row_prefix entry (log_data_at s logs) (N.to_nat(log_count_at s logs))=row_prefix s (log_data_at s logs) (N.to_nat(log_count_at s logs))).
generalize(N.to_nat(log_count_at s logs));intro i;induction i;[reflexivity|cbn[row_prefix];rewrite IHi;reflexivity]. }
pose proof(encoded_logs_budget entry z p logs val M D L Lim)as E;rewrite B in E.
destruct(E Fit Free Run)as(k & Lo & -> & G & W).
exists k;split;[at_words|split;[exact Lo|split;[exact G|split;[exact W|]]]].
intros key K;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence.
Qed.
End Qz380a.

Module Qz380b.
Import Qz15f7.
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
Import Qz8c Qze3.
Import Qz5 Qz3 Qz1 Qz1c6 Qz18 Qz9d Qz38e Qz392 Qz959 Qz389 Qz388 Qz67 Qz2b6 Qz4a Qze7 Qz64.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz414 Qz7 Qz5c5 Qz16a Qz86 Qz8f Qz1c5 Qz156 Qz389.
Import Qz38d Qz3f5.
Import Parameters.

Import Qz3f1 Qz15f8 Qz3ef Qz1c Qz38d Qz3f5.
Import Qz15f9 Qz15fa Qz19.
Import Qz40 Qz15fd Qz15fc Qz5c3 Qz69f.
Local Ltac at_words:=unfold has_word;cbn [set_var set_locals dec_clock locals];rewrite !FLOOKUP_UPDATE;reflexivity || assumption.
Import Qz15fe Qz5f3 Qz42 Qz8f Qz4d Qz8c.
Import Qz1603 Qz362 Qz88a.
Import Qz1604.
Import Qz1605 Qz3801 Qz3804 Qz380a Qz3807 Qz3808.
Lemma optional_tag_frame {F} g val yes no (s t:state 64 F) buf ret:
has_word s(strlit "start")(buf+n2w 1)%w ->
evaluate(Seq(If g(Seq(StoreByte tag_byte_addr val)(panLang.Return yes))Skip)(panLang.Return no),s)=(Some(panSem.Return ret),t) ->
globals t=globals s /\unchanged_around_bytes s t (w2n buf) 1.
Proof.
intros S Run;rewrite evaluate_eqn in Run;cbn [evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
rewrite(evaluate_eqn(If _ _ _))in Run;cbn [evaluate_body]in Run;destruct(eval s g)as[[[test]| |]|]eqn:G;try discriminate Run;destruct(negb _)in Run.
2:{ rewrite(evaluate_eqn Skip)in Run;pose proof(return_state _ _ _ _ Run)as ->;split;[reflexivity|intros a _;reflexivity]. }
lazymatch type of Run with context[evaluate(?p,s)]=>destruct(evaluate(p,s))as[[res|]z]eqn:Body end.
- injection Run as -> ->;destruct(after_byte_store _ _ _ _ _ _ Body)as(u & Put & R);pose proof(return_state _ _ _ _ R)as ->.
assert(D:eval s tag_byte_addr=Some(ValWord buf))by(unfold tag_byte_addr;cbn [eval OPT_MMAP loc];rewrite S;change(Some(ValWord((buf+n2w 1)-n2w 1)%w)=Some(ValWord buf));rewrite WORD_ADD_SUB;reflexivity).
destruct(byte_write_range _ _ _ _ buf (w2n buf) 1 D ltac:(lia) Put)as(_ & Gl & W);split;[exact Gl|exact W].
- destruct(seq_done _ _ _ _ Body)as(u & _ & Bad);rewrite evaluate_eqn in Bad;cbn [evaluate_body]in Bad;destruct(eval u yes);[destruct(_<=?_)|];discriminate Bad.
Qed.
Theorem budget_receipt_tail {F}(s t:state 64 F) buf p g yes no ret logs cap (safe:word 64 -> Prop):
mapped s ->has_word s(strlit "start")(buf+n2w 1)%w ->has_word s(strlit "p")p ->
w2n buf+10<=w2n p ->w2n p<=w2n buf+24 ->
has_word s(strlit "logs")logs ->log_layout s logs safe ->(forall a,safe a ->log_cell_free(w2n buf)cap a) ->
w2n buf+receipt_budget s logs+400<=cap ->cap<=heapEnd ->
evaluate(finish_receipt_tail g yes no,s)=(Some(panSem.Return ret),t) ->
unchanged_around_bytes s t (w2n buf)(cap-w2n buf).
Proof.
intros M S P Low Fit L Layout Protect Room Cap Run;assert(Phys:heapEnd+256<dimword 64)by(vm_compute;reflexivity).
destruct(returning_sequence receipt_bloom_write _ _ _ _ eq_refl Run)as(a & Bloom & Rest).
destruct(returning_sequence(copy_width "p" "p") _ _ _ _ eq_refl Rest)as(b & Inc & Tail).
destruct(budget_data_call s a (loc "p")(loc "bloom")(Const(n2w 256)) p M P ltac:(lia) Bloom)as(n & Wa & N & End & Ga & A & (len & Read & Size) & La).
change(Some(ValWord(n2w 256:word 64))=Some(ValWord len))in Read;injection Read as <-.
change(n<=265)in Size.
unfold string_frontier in End.
assert(Pa:has_word a(strlit "p")p)by(unfold has_word;rewrite La by discriminate;exact P).
pose proof(copy_width_effect "p" "p" a b p n Pa Wa Inc)as ->;set(pb:=(p+n2w n)%w);set(b:=set_var(strlit "p")(ValWord pb)a)in *.
assert(B:has_word b(strlit "p")pb)by(unfold b;at_words).
assert(Pb:w2n pb=w2n p+n)by(unfold pb;apply frame_slot_offset;lia).
assert(Sb:has_word b(strlit "start")(buf+n2w 1)%w)by(unfold b,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE,La by discriminate;exact S).
destruct(returning_sequence receipt_logs_write _ _ _ _ eq_refl Tail)as(c & Logs & Rest2).
destruct(returning_sequence(copy_width "p" "p") _ _ _ _ eq_refl Rest2)as(d & Inc2 & Tail2).
assert(Ma:mapped a)by exact(mapped_preserved _ _ _ _ Bloom M).
assert (Lb:has_word b(strlit "logs")logs)by(unfold b,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE,La by discriminate;exact L).
destruct(log_layout_frame s b logs _ Layout ltac:(intros addr Free;apply Protect in Free;unfold log_cell_free in Free;apply A;lia))as(LayoutB & EqB).
pose proof(layout_sources b logs _ (w2n pb)(w2n pb+receipt_budget b logs) LayoutB
ltac:(intros addr Free;apply Protect in Free;unfold log_cell_free in *;lia)) as Sources.
destruct(budget_logs_call b c pb logs Ma B Lb (proj1(proj2(proj2 LayoutB))) ltac:(lia) Sources Logs)as(k & Wc & K & Gc & C & Lc).
assert(Pc:has_word c(strlit "p")pb)by(unfold has_word;rewrite Lc by discriminate;exact B).
pose proof(copy_width_effect "p" "p" c d pb k Pc Wc Inc2)as ->;set(pd:=(pb+n2w k)%w);set(d:=set_var(strlit "p")(ValWord pd)c)in *.
assert(Pd:w2n pd=w2n pb+k)by(unfold pd;apply frame_slot_offset;lia).
assert(D:has_word d(strlit "p")pd)by(unfold d;at_words).
assert(Sd:has_word d(strlit "start")(buf+n2w 1)%w)by(unfold d,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE,Lc by discriminate;exact Sb).
assert(Start:w2n(buf+n2w 1)%w=w2n buf+1)by(apply frame_slot_offset;lia).
destruct(returning_sequence(finish_at "start" "p") _ _ _ _ eq_refl Tail2)as(e & Compact & Tag).
destruct(budget_finish_call d e (loc "start")(loc "p")(buf+n2w 1)%w pd (mapped_preserved _ _ _ _ Logs Ma) Sd D ltac:(lia) ltac:(lia) Compact)as(h & We & H & Ce & Ge & Keep & Le).
assert(Se:has_word e(strlit "start")(buf+n2w 1)%w)by(unfold has_word;rewrite Le by discriminate;exact Sd).
destruct(optional_tag_frame _ _ _ _ e t buf ret Se Tag)as(_ & W).
intros addr Away;rewrite W,Keep by lia;change(memory c addr=memory s addr).
rewrite C by lia;apply A;lia.
Qed.
End Qz380b.

Module Qz380c.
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
Import Qz8c Qze3.
Import Qz5 Qz3 Qz1 Qz1c6 Qz18 Qz9d Qz38e Qz392 Qz959 Qz389 Qz388 Qz67 Qz2b6 Qz4a Qze7 Qz64.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz414 Qz7 Qz5c5 Qz16a Qz86 Qz8f Qz1c5 Qz156 Qz389.
Import Qz38d Qz3f5.
Import Parameters.

Import Qz3f1 Qz15f8 Qz3ef Qz1c Qz38d Qz3f5.
Import Qz15f9 Qz15fa Qz19.
Import Qz40 Qz15fd Qz15fc Qz5c3 Qz69f.
Local Ltac at_words:=unfold has_word;cbn [set_var set_locals dec_clock locals];rewrite !FLOOKUP_UPDATE;reflexivity || assumption.
Import Qz15fe Qz5f3 Qz42 Qz8f Qz4d Qz8c.
Import ast.
Import Qz15ff Qz14c8 Qz9d.

Lemma masked_bit {F}(s:state 64 F)e bit:
eval s(Op asm.And[e;Const(n2w 2047)])=Some bit ->
exists w,bit=ValWord w /\w2n w<=2047.
Proof.
cbn[eval OPT_MMAP];destruct(eval s e)as[[[v]| | ]|];try discriminate.
intro E;change(Some(ValWord(n2w(N.land(w2n v)(N.ones 11))))=Some bit)in E.
rewrite N.land_ones in E;injection E as <-;eexists;split;[reflexivity|].
rewrite w2n_n2w,N.mod_small by(change(dimword 64)with 18446744073709551616;pose proof(N.mod_lt(w2n v)(2^11)ltac:(discriminate));change(2^11)with 2048 in *;lia).
pose proof(N.mod_lt(w2n v)2048 ltac:(discriminate));change(2^11)with 2048;lia.
Qed.
Lemma bounded_bloom_bit {F}(s t:state 64 F) bloom:
has_word s(strlit "bloom")bloom ->w2n bloom<=heapEnd ->
evaluate(bloom_bits,s)=(None,t) ->has_word t(strlit "bloom")bloom /\unchanged_around_bytes s t (w2n bloom)256.
Proof.
intros B Fit Run.
destruct(normal_decl _ _ _ _ _ _ Run)as(bit & z & Bit & Run1 & ->).
destruct(normal_decl _ _ _ _ _ _ Run1)as(index & z1 & Idx & Run2 & ->).
destruct(normal_decl _ _ _ _ _ _ Run2)as(byte & z2 & Shift & Run3 & ->).
lazymatch type of Shift with eval ?st _=_=>set(u:=st)in * end.
change(eval u(panLang.Shift ast.Lsr(loc "bit_index")(Const(n2w 3)))=Some byte)in Shift.
cbn [eval loc]in Shift;unfold u in Shift;cbn [set_var set_locals locals]in Shift;rewrite FLOOKUP_UPDATE in Shift.
destruct(masked_bit _ _ _ Bit)as(x & -> & Small).
cbn[eval loc OPT_MMAP set_var set_locals locals]in Idx;rewrite FLOOKUP_UPDATE in Idx.
change(Some(ValWord(n2w 2047-x)%w)=Some index)in Idx;injection Idx as <-.
injection Shift as <-.
set(w:=(n2w 2047-x)%w).
set(offset:=word_lsr w 3).
assert(Range:w2n offset<=255).
{ unfold offset;rewrite w2n_lsr;change(w2n w/8<=255).
unfold w;rewrite word_sub_n2w by exact Small.
change(w2n(n2w 2047:word 64))with 2047;rewrite w2n_n2w,N.mod_small by(change(dimword 64)with 18446744073709551616;lia);lia. }
destruct(normal_decl _ _ _ _ _ _ Run3)as(bv & z3 & _ & Stage & ->).
lazymatch type of Stage with evaluate(_,?st)=_=>set(head:=st)in * end.
destruct(seq_done _ _ _ _ Stage)as(a & Store & Advance);destruct(assignment_state _ _ _ _ Advance)as(v & _ & ->).
assert(Bh:has_word head(strlit "bloom")bloom)by(unfold head,u;at_words).
assert(Off:has_word head(strlit "byte_index")offset)by(unfold head,u,offset;at_words).
assert(Addr:eval head(Op asm.Add[loc "bloom";loc "byte_index"])=Some(ValWord(bloom+offset)%w))by(cbn [eval loc OPT_MMAP];rewrite Bh,Off;change(Some(ValWord(bloom+(offset+n2w 0))%w)=Some(ValWord(bloom+offset)%w));rewrite(proj1 WORD_ADD_0);reflexivity).
assert(Room:w2n bloom+w2n offset<dimword 64)by(assert(Phys:heapEnd+2305843009213693951<dimword 64)by(vm_compute;reflexivity);lia).
assert(Pos:w2n(bloom+offset)%w=w2n bloom+w2n offset)by(rewrite <-(n2w_w2n offset)at 1;apply frame_slot_offset;lia).
destruct(byte_write_range _ _ _ _ _ (w2n bloom+w2n offset) 1 Addr ltac:(lia) Store)as(L & _ & W).
split;[repeat (apply leave_word;[discriminate|]);unfold has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE,L;exact Bh|].
intros a' Low;change(memory a a'=memory s a');apply W;destruct Low;[left|right];lia.
Qed.
Theorem bounded_bloom_loop {F}(s t:state 64 F) bloom:
has_word s(strlit "bloom")bloom ->w2n bloom<=heapEnd ->
evaluate(While bloom_guard bloom_bits,s)=(None,t) ->unchanged_around_bytes s t (w2n bloom)256.
Proof.
intros B Fit Run;assert(Inv:has_word t(strlit "bloom")bloom /\unchanged_around_bytes s t (w2n bloom)256).
{ refine(normal_while_invariant(fun u=>has_word u(strlit "bloom")bloom /\unchanged_around_bytes s u (w2n bloom)256) bloom_guard bloom_bits eq_refl (fun _ H=>H) _ s t _ Run).
- intros u v(U & Old) E;destruct(bounded_bloom_bit u v bloom U Fit E)as(V & W);split;[exact V|intros a Low;rewrite W by exact Low;apply Old,Low].
- split;[exact B|intros a _;reflexivity]. }
exact(proj2 Inv).
Qed.
End Qz380c.

Module Qz380d.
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
Import Qz8c Qze3.
Import Qz5 Qz3 Qz1 Qz1c6 Qz18 Qz9d Qz38e Qz392 Qz959 Qz389 Qz388 Qz67 Qz2b6 Qz4a Qze7 Qz64.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz414 Qz7 Qz5c5 Qz16a Qz86 Qz8f Qz1c5 Qz156 Qz389.
Import Qz38d Qz3f5.
Import Parameters.

Import Qz3f1 Qz15f8 Qz3ef Qz1c Qz38d Qz3f5.
Import Qz15f9 Qz15fa Qz19.
Import Qz40 Qz15fd Qz15fc Qz5c3 Qz69f.
Local Ltac at_words:=unfold has_word;cbn [set_var set_locals dec_clock locals];rewrite !FLOOKUP_UPDATE;reflexivity || assumption.
Import Qz15fe Qz5f3 Qz42 Qz8f Qz4d Qz8c.
Import ast.
Import Qz159 Qz15ff Qz800 Qzaf0 Qz4f Qz7fe Qz697 Qz416 Qz41a Qz378 Qz7 Qz55 Qz88a.
Import Qz380c Qz1600 Qz1601 Qz3bc.
Lemma bloom_digest_high {F}(s t:state 64 F) st pad front dst n:
mapped s ->keccak_scratch_layout s st pad front ->has_word s(strlit "n")(n2w n) ->
has_word s(strlit "h")dst ->n<dimword 64 ->w2n dst+32<=dimword 64 ->
evaluate(bloom_digest_call,s)=(None,t) ->
forall a,w2n front<=w2n a ->w2n dst+32<=w2n a ->memory t a=memory s a.
Proof.
intros M (St & Pad & Al & Ap & Sp & Pf) Nn Out Fit Room Call.
destruct(ordinary_call_exit _ _ _ _ _ Call Logic.I)as(vs & pc & ls & sh & val & z & Args & Look & Run & _ & ->).
change(OPT_MMAP(eval s)[loc "entry";loc "n";loc "h"]=Some vs)in Args;cbn [OPT_MMAP eval loc]in Args;rewrite Nn,Out in Args.
destruct(FLOOKUP(locals s)(strlit "entry"))as[v|]in Args;[injection Args as <-|discriminate Args].
assert(Fn:FLOOKUP guest_table(strlit "keccak256")=Some([(strlit "p",One);(strlit "n",One);(strlit "out",One)],(hash_body,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
intros a High Low;lazymatch type of Run with evaluate(_,?entry)=_=>apply(word_keccak256_preserves_frame entry z st pad dst n val (proj1 M) St Pad eq_refl eq_refl Fit Al Ap ltac:(pose proof(w2n_lt front);lia) ltac:(pose proof(w2n_lt front);lia) Room Run (word_points_to a(memory entry a)))end.
- unfold hash_permissions,disjoint_cells,overlaps_bytes;cbn [word_points_to cells];repeat split;intros x Eq Over;subst x;lia.
- reflexivity.
Qed.
Theorem add_to_bloom_high {F}(s t:state 64 F) hp bloom st pad front n ret:
mapped s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->keccak_scratch_layout s st pad front ->
has_word s(strlit "n")(n2w n) ->n<dimword 64 ->has_word s(strlit "bloom")bloom ->w2n bloom<=heapEnd ->
evaluate(function_body guestFn_add_to_bloom,s)=(Some(panSem.Return ret),t) ->
forall a,w2n front<=w2n a ->w2n heap_limit<=w2n a ->w2n bloom+256<=w2n a ->memory t a=memory s a.
Proof.
intros M Heap Fit Layout Nn Small B Cap Run.
destruct(hash_mark_binding _ _ _ hp ret M Heap Run)as(b & fin & Mb & Lb & Data & Alloc & End).
assert(Gb:globals b=globals s)by exact(f_equal snd Data).
assert(Hb:heap_ptr_at b hp)by(unfold heap_ptr_at;rewrite Gb;exact Heap).
destruct(exact_allocate_binding b fin (strlit "h")(Const(n2w 32)) _ 32 hp ret Mb Hb Fit ltac:(vm_compute;reflexivity) eq_refl Alloc)as(c & last & Mc & Lc & Mem & Hc & Room & Top & Body & Last & _ & Gc).
destruct(returning_sequence bloom_digest_call _ _ _ _ eq_refl Body)as(u & Hash & Tail).
assert(Nc:has_word c(strlit "n")(n2w n))by(unfold has_word;rewrite Lc,FLOOKUP_UPDATE,Lb,FLOOKUP_UPDATE;exact Nn).
assert(Bc:has_word c(strlit "bloom")bloom)by(unfold has_word;rewrite Lc,FLOOKUP_UPDATE,Lb,FLOOKUP_UPDATE;exact B).
assert(Dst:has_word c(strlit "h")hp)by(unfold has_word;rewrite Lc,FLOOKUP_UPDATE;reflexivity).
assert(LayoutC:keccak_scratch_layout c st pad front)by(unfold keccak_scratch_layout in *;rewrite Gc,Gb,!FLOOKUP_UPDATE;exact Layout).
pose proof(bloom_digest_high c u st pad front hp n Mc LayoutC Nc Dst Small ltac:(change(w2n(n2w 32:word 64))with 32 in *;pose proof(w2n_lt heap_limit);lia) Hash)as W.
assert(Bu:has_word u(strlit "bloom")bloom)by(unfold has_word;rewrite(framed_sound(strlit "bloom")bloom_digest_call eq_refl _ _ _ Hash Logic.I);exact Bc).
destruct(returned_decl _ _ _ _ _ _ _ Tail)as(idx & z & _ & Both & ->).
set(head:=set_var(strlit "idx")idx u)in *;assert(Bh:has_word head(strlit "bloom")bloom)by(unfold head;at_words).
destruct(seq_return_after (While bloom_guard bloom_bits) _ head z ret (fun a b w E=>byte_flow_sound (While bloom_guard bloom_bits) eq_refl a b _ E) Both)as(v & Loop & Tail2).
destruct(returning_sequence release_payload_mark _ _ _ _ eq_refl Tail2)as(e & Release & R).
pose proof(mapped_preserved _ _ _ _ Hash Mc)as Mu;pose proof(mapped_preserved _ head _ _ Loop Mu)as Mv.
pose proof(release_mark_memory v e (proj1 Mv) Release)as Rel;pose proof(return_state _ _ _ _ R)as ->.
intros a High Low Older;rewrite End,Last;change(memory e a=memory s a);rewrite Rel,(bounded_bloom_loop head v bloom Bh Cap Loop a (or_intror Older));change(memory u a=memory s a);rewrite W,Mem by lia;exact(f_equal(fun x=>fst x a)Data).
Qed.
Section Bloom.
Context {F:Type}(origin:state 64 F)(hp out st pad front addr:word 64).
Hypothesis Hi:w2n hp<=w2n heap_limit.
Hypothesis Cap:w2n out<=heapEnd.
Hypothesis High:w2n front<=w2n addr.
Hypothesis Hlow:w2n heap_limit<=w2n addr.
Hypothesis Olow:w2n out+256<=w2n addr.
Definition bloom_inv (s:state 64 F):=mapped s /\has_word s(strlit "out")out /\heap_ptr_at s hp /\
keccak_scratch_layout s st pad front /\memory s addr=memory origin addr.
Definition bloom_safe p:=forall(s t:state 64 F),bloom_inv s ->evaluate(p,s)=(None,t) ->bloom_inv t.
Lemma bloom_set s k v:k<>strlit "out" ->bloom_inv s ->bloom_inv(set_var k v s).
Proof.
intros Diff(M & O & H & S & W);split;[exact M|split;[unfold has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence|auto]].
Qed.
Lemma bloom_leave s t k:k<>strlit "out" ->bloom_inv t ->bloom_inv(leave_local s t k).
Proof.
intros Diff(M & O & H & S & W);split;[exact M|split;[apply leave_word;assumption|auto]].
Qed.
Lemma bloom_dec k sh e q:k<>strlit "out" ->bloom_safe q ->bloom_safe(Dec k sh e q).
Proof. intros K Step s t Inv Run;destruct(normal_decl _ _ _ _ _ _ Run)as(v & u & _ & Tail & ->);apply bloom_leave;[exact K|apply(Step _ _ (bloom_set _ _ _ K Inv) Tail)]. Qed.
Lemma bloom_seq p q:bloom_safe p ->bloom_safe q ->bloom_safe(Seq p q).
Proof. intros P Q s t Inv Run;destruct(seq_done _ _ _ _ Run)as(u & A & B);exact(Q _ _ (P _ _ Inv A)B). Qed.
Lemma bloom_while g p:ordinary_with_bytes p=true ->bloom_safe p ->bloom_safe(While g p).
Proof. intros Safe Step;exact(normal_while_invariant bloom_inv g p Safe (fun _ H=>H) Step). Qed.
Lemma bloom_assign k e:k<>strlit "out" ->bloom_safe(Assign Local k e).
Proof. intros K s t Inv Run;destruct(assignment_state _ _ _ _ Run)as(v & _ & ->);apply bloom_set;assumption. Qed.
Lemma bloom_add src width:width<dimword 64 ->bloom_safe(discard "add_to_bloom"[loc "out";src;Const(n2w width)]).
Proof.
intros Small s t (M & O & H & S & W) Call;pose proof(mapped_preserved _ _ _ _ Call M)as Mt.
destruct(ordinary_call_exit _ _ _ _ _ Call Logic.I)as(vs & pc & ls & sh & val & z & Args & Look & Run & _ & ->).
change(OPT_MMAP(eval s)[loc "out";src;Const(n2w width)]=Some vs)in Args;cbn [OPT_MMAP]in Args;change(eval s(loc "out")=Some(ValWord out))in O;rewrite O in Args;destruct(eval s src)as[v|]in Args;[|discriminate Args];injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "add_to_bloom")=Some([(strlit "bloom",One);(strlit "entry",One);(strlit "n",One)],(function_body guestFn_add_to_bloom,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Run with evaluate(_,?en)=_=>set(entry:=en)in * end.
assert(B:has_word entry(strlit "bloom")out)by(unfold entry,has_word;cbn [set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Nn:has_word entry(strlit "n")(n2w width))by(unfold entry,has_word;cbn [set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
split;[exact Mt|split;[exact O|split;[exact(add_to_bloom_restores_heap entry z hp val M H Hi Run)|split;[exact(returned_bloom_sponge entry z st pad front val (proj1 M) S Run)|]]]].
exact(eq_trans(add_to_bloom_high entry z hp out st pad front width val M H Hi S Nn Small B Cap Run addr High Hlow Olow)W).
Qed.
Definition bloom_log_row:=match first_loop(function_body guestFn_logs_bloom)with Some(_,p)=>p|None=>Skip end.
Definition bloom_rows:=While(Cmp asm.Less(loc "i")(loc "n"))bloom_log_row.
Lemma checked_bloom_rows:bloom_safe bloom_rows.
Proof.
unfold bloom_rows,bloom_log_row;cbn [first_loop function_body guestFn_logs_bloom body].
repeat first[apply bloom_while;[reflexivity|]|apply bloom_dec;[discriminate|]|apply bloom_seq|apply bloom_assign;discriminate|apply bloom_add;vm_compute;reflexivity].
Qed.
End Bloom.
Theorem logs_bloom_high {F}(s t:state 64 F) hp out st pad front ret:
mapped s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->keccak_scratch_layout s st pad front ->
has_word s(strlit "out")out ->w2n out<=heapEnd ->
evaluate(function_body guestFn_logs_bloom,s)=(Some(panSem.Return ret),t) ->
forall addr,w2n front<=w2n addr ->w2n heap_limit<=w2n addr ->w2n out+256<=w2n addr ->memory t addr=memory s addr.
Proof.
intros M H Hi S O Cap Run addr High Low Old.
destruct(returning_sequence(dynamic_clear(loc "out")(Const(n2w 256))) _ _ _ _ eq_refl Run)as(u & Clear & Tail).
assert(Phys:heapEnd+256<dimword 64)by(vm_compute;reflexivity).
destruct(dynamic_clear_range s u (loc "out")(Const(n2w 256)) out 256 (proj1 M) O eq_refl ltac:(vm_compute;reflexivity) ltac:(lia) Clear)as(L & G & W).
destruct(returned_decl _ _ _ _ _ _ _ Tail)as(n & z & _ & Run1 & ->).
destruct(returned_decl _ _ _ _ _ _ _ Run1)as(p & z1 & _ & Run2 & ->).
destruct(returned_decl _ _ _ _ _ _ _ Run2)as(i & z2 & _ & Both & ->).
lazymatch type of Both with evaluate(_,?st)=_=>set(head:=st)in * end.
destruct(seq_return_after bloom_rows _ head z2 ret (fun a b w E=>byte_flow_sound bloom_rows eq_refl a b _ E) Both)as(v & Loop & Done).
pose proof(return_state _ _ _ _ Done)as ->.
assert(Mu:mapped u)by exact(mapped_preserved _ _ _ _ Clear M).
assert(Bh:has_word head(strlit "out")out)by(unfold head,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE,L;exact O).
assert(Hh:heap_ptr_at head hp)by(change(heap_ptr_at u hp);unfold heap_ptr_at;rewrite G;exact H).
assert(Sh:keccak_scratch_layout head st pad front)by(change(keccak_scratch_layout u st pad front);unfold keccak_scratch_layout;rewrite G;exact S).
assert(Init:bloom_inv s hp out st pad front addr head)by(split;[exact Mu|split;[exact Bh|split;[exact Hh|split;[exact Sh|apply W;right;exact Old]]]]).
exact(proj2(proj2(proj2(proj2(checked_bloom_rows s hp out st pad front addr Hi Cap High Low Old head v Init Loop))))).
Qed.
End Qz380d.

Module Qz380e.
Import Qz15f7.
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
Import Qz8c Qze3.
Import Qz5 Qz3 Qz1 Qz1c6 Qz18 Qz9d Qz38e Qz392 Qz959 Qz389 Qz388 Qz67 Qz2b6 Qz4a Qze7 Qz64.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz414 Qz7 Qz5c5 Qz16a Qz86 Qz8f Qz1c5 Qz156 Qz389.
Import Qz38d Qz3f5.
Import Parameters.

Import Qz3f1 Qz15f8 Qz3ef Qz1c Qz38d Qz3f5.
Import Qz15f9 Qz15fa Qz19.
Import Qz40 Qz15fd Qz15fc Qz5c3 Qz69f.
Local Ltac at_words:=unfold has_word;cbn [set_var set_locals dec_clock locals];rewrite !FLOOKUP_UPDATE;reflexivity || assumption.
Import Qz15fe Qz5f3 Qz42 Qz8f Qz4d Qz8c.
Import ast.
Import Qz159 Qz15ff Qz800 Qzaf0 Qz4f Qz7fe Qz697 Qz416 Qz41a Qz378 Qz7 Qz55 Qz88a.
Import Qz1600 Qz4f6 Qz17c Qz44e.
Import Qz1601 Qz3bc.
Import Qz1602 Qz1605.

Import Qz1606 Qz380b Qz380d Qz3804 Qz380a Qz3807.

Definition receipt_source (front buf a:word 64):=
w2n front<=w2n a /\ log_cell_free (w2n buf)(w2n heap_limit) a.
Lemma budget_bloom_scope {F}(s t:state 64 F) hp buf p st pad front g y no ret logs:
mapped s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->keccak_scratch_layout s st pad front ->
has_word s(strlit "start")(buf+n2w 1)%w ->has_word s(strlit "p")p ->
w2n buf<=w2n hp ->w2n buf+10<=w2n p ->w2n p<=w2n buf+24 ->
has_word s(strlit "logs")logs ->log_layout s logs(receipt_source front buf) ->
w2n buf+receipt_budget s logs+400<=w2n hp ->
evaluate(receipt_bloom_scope g y no,s)=(Some(panSem.Return ret),t) ->
forall addr,receipt_source front buf addr ->memory t addr=memory s addr.
Proof.
intros M H Fit S Start P Older Lo Bound Logs Data Budget Run.
destruct(exact_allocate_binding s t (strlit "bloom")(Const(n2w 256)) _ 256 hp ret M H Fit ltac:(vm_compute;reflexivity) eq_refl Run)as(b & fin & Mb & L & Mem & Hb & Room & Top & Body & Last & _ & G).
destruct(returning_sequence receipt_bloom_call _ _ _ _ eq_refl Body)as(u & Call & Tail).
assert(Ob:has_word b(strlit "bloom")hp)by(unfold has_word;rewrite L,FLOOKUP_UPDATE;reflexivity).
assert(Pb:has_word b(strlit "p")p)by(unfold has_word;rewrite L,FLOOKUP_UPDATE;exact P).
assert(Sb:has_word b(strlit "start")(buf+n2w 1)%w)by(unfold has_word;rewrite L,FLOOKUP_UPDATE;exact Start).
assert(Layout:keccak_scratch_layout b st pad front)by(unfold keccak_scratch_layout in *;rewrite G,!FLOOKUP_UPDATE;exact S).
assert(Mu:mapped u)by exact(mapped_preserved _ _ _ _ Call Mb).
destruct(ordinary_call_exit _ _ _ _ _ Call Logic.I)as(vs & pc & ls & sh & val & z & Args & Look & Bloom & _ & Exit).
change(OPT_MMAP(eval b)[loc "logs";loc "bloom"]=Some vs)in Args;cbn [OPT_MMAP eval loc]in Args;rewrite Ob in Args;assert(Lb:has_word b(strlit "logs")logs)by(unfold has_word;rewrite L,FLOOKUP_UPDATE;exact Logs).
rewrite Lb in Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "logs_bloom")=Some([(strlit "logs",One);(strlit "out",One)],(function_body guestFn_logs_bloom,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 Mb),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Bloom with evaluate(_,?en)=_=>set(entry:=en)in * end.
assert(O:has_word entry(strlit "out")hp)by(unfold entry,has_word;cbn [set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Cap:w2n heap_limit<=heapEnd)by(vm_compute;discriminate || reflexivity).
assert(Keep:forall a,receipt_source front buf a ->memory u a=memory s a).
{ intros a (High&Free);rewrite Exit;change(memory z a=memory s a).
transitivity(memory entry a);[|exact(f_equal(fun m=>m a)Mem)].
destruct Free as[Low|Hi].
- exact(logs_bloom_frame entry z _ hp st pad front val Mb Hb Top Layout O ltac:(lia) Bloom a High ltac:(lia) ltac:(lia)).
- exact(logs_bloom_high entry z _ hp st pad front val Mb Hb Top Layout O ltac:(lia) Bloom a High Hi ltac:(lia)). }
destruct(log_layout_frame s u logs _ Data Keep)as(DataU&Eq).
pose proof(budget_receipt_tail u fin buf p g y no ret logs (w2n heap_limit) _ Mu
ltac:(rewrite Exit;exact Sb) ltac:(rewrite Exit;exact Pb) Lo Bound ltac:(rewrite Exit;exact Lb)
DataU (fun a K=>proj2 K) ltac:(lia) Cap Tail)as Frame.
intros a Safe;rewrite Last,Frame;[apply Keep;exact Safe|destruct Safe as(_&Free);unfold log_cell_free in Free;lia].
Qed.
End Qz380e.

Module Qz380f.
Import Qz15f7.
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
Import Qz8c Qze3.
Import Qz5 Qz3 Qz1 Qz1c6 Qz18 Qz9d Qz38e Qz392 Qz959 Qz389 Qz388 Qz67 Qz2b6 Qz4a Qze7 Qz64.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz414 Qz7 Qz5c5 Qz16a Qz86 Qz8f Qz1c5 Qz156 Qz389.
Import Qz38d Qz3f5.
Import Parameters.

Import Qz3f1 Qz15f8 Qz3ef Qz1c Qz38d Qz3f5.
Import Qz15f9 Qz15fa Qz19.
Import Qz40 Qz15fd Qz15fc Qz5c3 Qz69f.
Local Ltac at_words:=unfold has_word;cbn [set_var set_locals dec_clock locals];rewrite !FLOOKUP_UPDATE;reflexivity || assumption.
Import Qz15fe Qz5f3 Qz42 Qz8f Qz4d Qz8c.
Import ast.
Import Qz159 Qz15ff Qz800 Qzaf0 Qz4f Qz7fe Qz697 Qz416 Qz41a Qz378 Qz7 Qz55 Qz88a.
Import Qz1600 Qz4f6 Qz17c Qz44e.
Import Qz1601 Qz3bc.
Import Qz1602 Qz1605.
Import Qz1606 Qz15fd Qz1604.

Import Qz380e Qz1607 Qz380a Qz3804 Qz3807.
Lemma status_frame {F}(s t:state 64 F)g p:has_word s(strlit "p")p ->
evaluate(receipt_status g,s)=(None,t) ->
locals t=locals s |+(strlit "w",ValWord(n2w 1)) /\globals t=globals s /\unchanged_around_bytes s t (w2n p) 1.
Proof.
intros P Run;assert(Arm:forall n,evaluate(status_arm n,s)=(None,t) ->locals t=locals s |+(strlit "w",ValWord(n2w 1)) /\globals t=globals s /\unchanged_around_bytes s t(w2n p) 1).
{ intros n E;destruct(seq_done _ _ _ _ E)as(u & Put & SetW);destruct(assignment_state _ _ _ _ SetW)as(v & [= <-] & ->).
destruct(byte_write_range (loc "p") _ _ _ p (w2n p) 1 P ltac:(lia) Put)as(L & G & W).
split;[cbn [set_var set_locals locals];now rewrite L|split;[exact G|exact W]]. }
rewrite evaluate_eqn in Run;cbn [receipt_status evaluate_body]in Run;destruct(eval s g)as[[[test]| |]|]in Run;try discriminate Run;destruct(negb _)in Run;[apply(Arm 1)|apply(Arm 128)];exact Run.
Qed.
Theorem budget_fields {F}(s t:state 64 F) buf hp st pad front guard g yes no ret logs:
mapped s ->heap_ptr_at s hp ->w2n buf<=w2n hp<=w2n heap_limit ->keccak_scratch_layout s st pad front ->
has_word s(strlit "start")(buf+n2w 1)%w ->has_word s(strlit "p")(buf+n2w 10)%w ->
has_word s(strlit "logs")logs ->log_layout s logs(receipt_source front buf) ->
w2n buf+receipt_budget s logs+400<=w2n hp ->
evaluate(receipt_fields guard g yes no,s)=(Some(panSem.Return ret),t) ->
forall a,receipt_source front buf a ->memory t a=memory s a.
Proof.
intros M H Room S St P Logs Data Budget Run;assert(Phys:w2n heap_limit+256<=heapEnd /\heapEnd+256<dimword 64)by(vm_compute;split;discriminate || reflexivity).
set(p:=(buf+n2w 10)%w)in *;assert(Pos:w2n p=w2n buf+10)by(unfold p;apply frame_slot_offset;lia).
destruct(seq_return_after(receipt_status guard) _ _ _ _ (fun a b w E=>byte_flow_sound (receipt_status guard) eq_refl a b _ E) Run)as(u & Status & Tail).
destruct(returning_sequence(copy_width "p" "p") _ _ _ _ eq_refl Tail)as(v & Advance & Tail2).
destruct(status_frame s u guard p P Status)as(L & G & W).
assert(Pu:has_word u(strlit "p")p)by(unfold has_word;rewrite L,FLOOKUP_UPDATE;exact P).
assert(Wu:has_word u(strlit "w")(n2w 1))by(unfold has_word;rewrite L,FLOOKUP_UPDATE;reflexivity).
pose proof(copy_width_effect "p" "p" u v p 1 Pu Wu Advance)as ->;set(p1:=(p+n2w 1)%w);set(v:=set_var(strlit "p")(ValWord p1)u)in *.
assert(V:has_word v(strlit "p")p1)by(unfold v;at_words).
assert(Pos1:w2n p1=w2n p+1)by(unfold p1;apply frame_slot_offset;lia).
assert(Sv:has_word v(strlit "start")(buf+n2w 1)%w)by(unfold v,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE,L,FLOOKUP_UPDATE;exact St).
destruct(returning_sequence(width_call(strlit "rlp_encode_word")[loc "p";loc "cumulative_gas"]) _ _ _ _ eq_refl Tail2)as(x & Word & Tail3).
destruct(returning_sequence(copy_width "p" "p") _ _ _ _ eq_refl Tail3)as(y & Inc & Scope).
assert(Both:evaluate(emit_word(loc "cumulative_gas"),v)=(None,y))by(exact(join_normal_steps _ _ _ _ _ Word Inc)).
assert(Mv:mapped v)by exact(mapped_preserved _ _ _ _ Status M).
destruct(word_emission_range v y p1 (loc "cumulative_gas")(proj1 Mv) V ltac:(lia) Both)as(n & Size & Py & Gy & Area).
assert(Pos2:w2n(p1+n2w n)%w=w2n p1+n)by(apply frame_slot_offset;lia).
assert(Sy:has_word y(strlit "start")(buf+n2w 1)%w)by(unfold has_word;rewrite(framed_sound(strlit "start")(emit_word(loc "cumulative_gas"))eq_refl _ _ _ Both Logic.I);exact Sv).
assert(Gy':globals y=globals s)by exact(eq_trans Gy G).
assert(Hy:heap_ptr_at y hp)by(unfold heap_ptr_at;rewrite Gy';exact H).
assert(Layout:keccak_scratch_layout y st pad front)by(unfold keccak_scratch_layout;rewrite Gy';exact S).
assert(Lv:has_word v(strlit "logs")logs)by(unfold v,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE,L,FLOOKUP_UPDATE;exact Logs).
assert(Ly:has_word y(strlit "logs")logs)by(unfold has_word;rewrite(framed_sound(strlit "logs")(emit_word(loc "cumulative_gas"))eq_refl _ _ _ Both Logic.I);exact Lv).
assert(Keep:forall a,receipt_source front buf a ->memory y a=memory s a).
{ intros a (_&Free);unfold log_cell_free in Free;rewrite Area by lia;apply W;lia. }
destruct(log_layout_frame s y logs _ Data Keep)as(DataY&Eq).
pose proof(budget_bloom_scope y t hp buf _ st pad front g yes no ret logs (mapped_preserved _ _ _ _ Both Mv) Hy (proj2 Room) Layout Sy Py (proj1 Room) ltac:(lia) ltac:(lia) Ly DataY ltac:(lia) Scope)as Frame.
intros a Safe;rewrite(Frame a Safe);apply Keep;exact Safe.
Qed.
End Qz380f.

Module Qz3810.
Import Qz15f7.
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
Import Qz8c Qze3.
Import Qz5 Qz3 Qz1 Qz1c6 Qz18 Qz9d Qz38e Qz392 Qz959 Qz389 Qz388 Qz67 Qz2b6 Qz4a Qze7 Qz64.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz414 Qz7 Qz5c5 Qz16a Qz86 Qz8f Qz1c5 Qz156 Qz389.
Import Qz38d Qz3f5.
Import Parameters.

Import Qz3f1 Qz15f8 Qz3ef Qz1c Qz38d Qz3f5.
Import Qz15f9 Qz15fa Qz19.
Import Qz40 Qz15fd Qz15fc Qz5c3 Qz69f.
Local Ltac at_words:=unfold has_word;cbn [set_var set_locals dec_clock locals];rewrite !FLOOKUP_UPDATE;reflexivity || assumption.
Import Qz15fe Qz5f3 Qz42 Qz8f Qz4d Qz8c.
Import ast.
Import Qz159 Qz15ff Qz800 Qzaf0 Qz4f Qz7fe Qz697 Qz416 Qz41a Qz378 Qz7 Qz55 Qz88a.
Import Qz1600 Qz4f6 Qz17c Qz44e.
Import Qz1601 Qz3bc.
Import Qz1602 Qz1605.
Import Qz1606 Qz15fd Qz1604.
Import Qz1607 Qz4f5 Qz380.

Import Qz1608 Qz380f Qz380a Qz3804 Qz380e Qz3807.

Theorem budget_receipt_frame {F}(s t:state 64 F) hp st pad front ret logs:
mapped s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->keccak_scratch_layout s st pad front ->
has_word s(strlit "logs")logs ->log_layout s logs(receipt_source front hp) ->
evaluate(function_body guestFn_encode_receipt,s)=(Some(panSem.Return ret),t) ->
forall addr,receipt_source front hp addr ->memory t addr=memory s addr.
Proof.
intros M H Fit S Logs Rows Run.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Run)as(vs & pc & ls & sh & val & mid & last & Args & Look & Bound & Alloc & ->).
rewrite(proj1 M)in Look;lazymatch type of Bound with evaluate(_,?en)=_=>pose proof(arithmetic_reader_sound 8(strlit "logs_encoded_bound")ltac:(vm_compute;reflexivity)vs pc ls sh Look en mid _ (proj1 M)Bound)as Data end.
injection Data as Mem G;lazymatch type of Alloc with evaluate(_,?en)=_=>set(b:=en)in * end.
assert(Mb:mapped b)by exact(mapped_preserved _ _ _ _ Bound M).
assert(Hb:heap_ptr_at b hp)by(unfold heap_ptr_at;change(globals b)with(globals mid);rewrite G;exact H).
change(OPT_MMAP(eval s)[loc "logs"]=Some vs)in Args;cbn [OPT_MMAP eval loc]in Args;rewrite Logs in Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "logs_encoded_bound")=Some([(strlit "logs",One)],(function_body guestFn_logs_encoded_bound,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Bound with evaluate(_,?en)=_=>set(entry:=en)in * end.
assert(Le:has_word entry(strlit "logs")logs)by(unfold entry,has_word;cbn [set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(log_layout_frame s entry logs _ Rows ltac:(intros;reflexivity))as(Re&Eq).
destruct(logs_bound_return entry mid logs val Le (proj1(proj2(proj2 Re))) Bound)as(V&Small).
rewrite Eq in V,Small.
assert(B:has_word b(strlit "bound")(n2w(receipt_budget s logs)))by(unfold b,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE,V;reflexivity).
assert(Sz:eval b receipt_alloc_size=Some(ValWord(n2w(receipt_budget s logs+400)))).
{ unfold receipt_alloc_size;cbn [eval OPT_MMAP loc];rewrite B;rewrite <-word_add_n2w;reflexivity. }
destruct(exact_allocate_binding b last (strlit "buf")receipt_alloc_size _ (receipt_budget s logs+400) hp ret Mb Hb Fit Small Sz Alloc)as(c & fin & Mc & Lc & Mcb & Hc & Room & Top & Body & Last & _ & Gc).
assert(Buf:has_word c(strlit "buf")hp)by(unfold has_word;rewrite Lc,FLOOKUP_UPDATE;reflexivity).
assert(Layout:keccak_scratch_layout c st pad front)by(unfold keccak_scratch_layout in *;rewrite Gc,!FLOOKUP_UPDATE;change(globals b)with(globals mid);rewrite G;exact S).
destruct(returned_decl _ _ _ _ _ _ _ Body)as(start & z & Read & Run1 & ->).
change(eval c(increment(strlit "buf")(n2w 1))=Some start)in Read;rewrite(increment_eval _ _ _ _ Buf)in Read;injection Read as <-.
set(d:=set_var(strlit "start")(ValWord(hp+n2w 1)%w)c)in *.
assert(St:has_word d(strlit "start")(hp+n2w 1)%w)by(unfold d;at_words).
destruct(returned_decl _ _ _ _ _ _ _ Run1)as(p & z1 & Read & Run2 & ->).
change(eval d(increment(strlit "start")(n2w 9))=Some p)in Read;rewrite(increment_eval _ _ _ _ St),<-WORD_ADD_ASSOC,word_add_n2w in Read;injection Read as <-.
destruct(returned_decl _ _ _ _ _ _ _ Run2)as(w & z2 & _ & Fields & ->).
lazymatch type of Fields with evaluate(_,?en)=_=>set(head:=en)in * end.
assert(A:has_word head(strlit "start")(hp+n2w 1)%w)by(unfold head,d;at_words).
assert(P:has_word head(strlit "p")(hp+n2w 10)%w)by(unfold head;at_words).
change(evaluate(receipt_fields(nonzero_receipt "succeeded")(nonzero_receipt "tx_type")typed_receipt_pair plain_receipt_pair,head)=(Some(panSem.Return ret),z2))in Fields.
assert(Lh:has_word head(strlit "logs")logs).
{ unfold head,d,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE,Lc,FLOOKUP_UPDATE.
unfold b;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Logs. }
assert(Keep:forall a,receipt_source front hp a ->memory head a=memory s a).
{ intros a _;change(memory c a=memory s a);rewrite Mcb;exact(f_equal(fun m=>m a)Mem). }
destruct(log_layout_frame s head logs _ Rows Keep)as(Rh&Eqh).
pose proof(budget_fields head z2 hp _ st pad front _ _ _ _ ret logs Mc Hc ltac:(lia) Layout A P Lh Rh ltac:(lia) Fields)as Frame.
intros addr Safe;change(memory last addr=memory s addr);rewrite Last;change(memory z2 addr=memory s addr).
rewrite(Frame addr Safe);exact(Keep addr Safe).
Qed.
End Qz3810.

Module Qz3811.
Import Qz15f7.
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
Import Qz8c Qze3.
Import Qz5 Qz3 Qz1 Qz1c6 Qz18 Qz9d Qz38e Qz392 Qz959 Qz389 Qz388 Qz67 Qz2b6 Qz4a Qze7 Qz64.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz414 Qz7 Qz5c5 Qz16a Qz86 Qz8f Qz1c5 Qz156 Qz389.
Import Qz38d Qz3f5.
Import Parameters.

Import Qz3f1 Qz15f8 Qz3ef Qz1c Qz38d Qz3f5.
Import Qz15f9 Qz15fa Qz19.
Import Qz40 Qz15fd Qz15fc Qz5c3 Qz69f.
Local Ltac at_words:=unfold has_word;cbn [set_var set_locals dec_clock locals];rewrite !FLOOKUP_UPDATE;reflexivity || assumption.
Import Qz15fe Qz5f3 Qz42 Qz8f Qz4d Qz8c.
Import ast.
Import Qz159 Qz15ff Qz800 Qzaf0 Qz4f Qz7fe Qz697 Qz416 Qz41a Qz378 Qz7 Qz55 Qz88a.
Import Qz1600 Qz4f6 Qz44e.
Import Qz1601 Qz3bc.
Import Qz1602 Qz1605.
Import Qz1606 Qz15fd Qz1604.
Import Qz1607 Qz4f5 Qz380.

Import Qz1608 Qz380f Qz380a Qz3804 Qz380e Qz3807.


Import Qz3810 Qz17c.
Definition receipt_callee f:=List.existsb(fun g=>bool_decide(f=g))(List.map strlit ["add_to_bloom";"alloc";"encode_logs";"encode_receipt";"heap_mark";"heap_release";"keccak256";"keccak_absorb_block";"keccak_f1600";"logs_bloom";"logs_encoded_bound";"memcpy";"memzero";"rlp_be_len";"rlp_encode_bytes";"rlp_encode_list_header";"rlp_encode_word";"rlp_finish_list";"rlp_header_len";"rlp_list_header_len";"rlp_put_be";"rlp_write_header";"trap_with"]).
Lemma receipt_callees_closed:
List.forallb (Qz17c.entry_ok (strlit "scratch_ptr") receipt_callee)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.

Theorem receipt_scratch_frame {F}(s t:state 64 F) hp st pad front ret logs:
mapped s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->keccak_scratch_layout s st pad front ->
w2n front<=w2n heap_limit ->
has_word s(strlit "logs")logs ->log_layout s logs(receipt_source front hp) ->
evaluate(function_body guestFn_encode_receipt,s)=(Some(panSem.Return ret),t) ->
FLOOKUP(globals t)(strlit "scratch_ptr")=FLOOKUP(globals s)(strlit "scratch_ptr") /\
forall a,w2n heap_limit<=w2n a ->memory t a=memory s a.
Proof.
intros M H Fit S Low L Rows Run;split.
- exact(run_keeps_key _ _ receipt_callees_closed (function_body guestFn_encode_receipt,s)(proj1 M) ltac:(vm_compute;reflexivity) _ _ Run).
- intros a Hi;apply(budget_receipt_frame s t hp st pad front ret logs M H Fit S L Rows Run a).
split;[lia|right;exact Hi].
Qed.
End Qz3811.

Module Qz3812.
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
Import Qz5 Qz3 Qz1 Qz40 Qz67 Qz18 Qz55 Qz56 Qz42 Qz378 Qz4f Qz2ef Qz50 Qz4a Qz154 Qz384 Qz629 Qz74 Qz150 Qz51 Qz159.

Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz81 Qze1 Qz1c7 Qz600 Qz62f Qz5ff Qz62d Qz5d5 Qz330 Qz1e.
Import Qzfe4 Qz631 Qz630 Qz628 Qz317.
Import Qzd4 Qz6f9 Qz6f8 Qzfe3 Qz42 Qz316 Qz323 Qz2e0.
Import alignment.
Import Qzfe5 Qzf7 Qzae5 Qze0 Qz2e9 Qzfc Qz4f5 Qz55 Qz479 Qz615 Qz60c Qz31e Qz477 Qz17b Qz17a.
Import Qzfe6 Qz382 Qz173 Qz5c0 Qz895.
Import Qz5fb Qz5fa Qz3b3 Qz2ac.
Import Qzfed Qz105e.
Import Qzfda Qz876 Qz6ad Qz8e6 Qz32a Qz6ac Qz16a Qz9d Qze1.
Import Qz600 Qz3ad Qz31a Qz319 Qz5bd Qz2f2 Qz2db Qz5bf Qz3ac ProtectedGlobal Qz31b Qz333 Qz3ae Qz5be Qzfe8.
Import Qz106c Qz1608 Qz1069 Qz44e Qz17c Qz41a Qz44f Qz105d Qz105f Qz378.

Import Qz160b Qz1609 Qz3811 Qz380e Qz380a.


Import Qz2e4e Qz1058 Qz4f9 Qz44a Qz318.
Definition before_receipt_name f:=outside_transaction f &&negb(bool_decide(f=strlit "encode_receipt")).
Definition logs_owner (p:prog 64):=match p with
|Dec k _ _ _=>bool_decide(k=strlit "logs")
|_=>false end.
Definition logs_binding:prog 64:=Eval vm_compute in
match enclosing_on_spine logs_owner receipt_encoder_entry before_receipt_name receipt_prefix with
|Some q=>q|None=>Skip end.
Lemma logs_enclosed:
enclosing_on_spine logs_owner receipt_encoder_entry before_receipt_name receipt_prefix=Some logs_binding.
Proof. vm_compute;reflexivity. Qed.
Lemma receipt_family_excludes_encoder:
List.forallb(excluded_entry receipt_encoder_entry before_receipt_name)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Local Opaque guestAst receipt_prefix logs_binding.
Theorem encoder_after_logs {F}(s en:state 64 F):
mapped s ->reached receipt_prefix s (function_body guestFn_encode_receipt)en ->
exists u,caller_path logs_owner logs_binding u receipt_prefix s /\
reached logs_binding u(function_body guestFn_encode_receipt)en.
Proof.
intros M R;exact(enclosing_on_spine_sound _ _ _ receipt_family_excludes_encoder _ _ logs_enclosed
s en _ (proj1 M) R encoder_entry_marked).
Qed.
End Qz3812.

Module Qz3813.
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
Import Qz5 Qz3 Qz1 Qz40 Qz67 Qz18 Qz55 Qz56 Qz42 Qz378 Qz4f Qz2ef Qz50 Qz4a Qz154 Qz384 Qz629 Qz74 Qz150 Qz51 Qz159.

Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz81 Qze1 Qz1c7 Qz600 Qz62f Qz5ff Qz62d Qz5d5 Qz330 Qz1e.
Import Qzfe4 Qz631 Qz630 Qz628 Qz317.
Import Qzd4 Qz6f9 Qz6f8 Qzfe3 Qz42 Qz316 Qz323 Qz2e0.
Import alignment.
Import Qzfe5 Qzf7 Qzae5 Qze0 Qz2e9 Qzfc Qz4f5 Qz55 Qz479 Qz615 Qz60c Qz31e Qz477 Qz17b Qz17a.
Import Qzfe6 Qz382 Qz173 Qz5c0 Qz895.
Import Qz5fb Qz5fa Qz3b3 Qz2ac.
Import Qzfed Qz105e.
Import Qzfda Qz876 Qz6ad Qz8e6 Qz32a Qz6ac Qz16a Qz9d Qze1.
Import Qz600 Qz3ad Qz31a Qz319 Qz5bd Qz2f2 Qz2db Qz5bf Qz3ac ProtectedGlobal Qz31b Qz333 Qz3ae Qz5be Qzfe8.
Import Qz106c Qz1608 Qz1069 Qz44e Qz17c Qz41a Qz44f Qz105d Qz105f Qz378.

Import Qz160b Qz1609 Qz3811 Qz380e Qz380a.


Import Qz2e4e Qz1058 Qz4f9 Qz44a Qz318.

Import Qz3812 Qz1623.
Definition rc_owner (p:prog 64):=match p with
|DecCall _ _ f _ _=>bool_decide(f=strlit "encode_receipt")
|_=>false end.
Definition rc_site:prog 64:=Eval vm_compute in
match enclosing_on_spine rc_owner receipt_encoder_entry before_receipt_name logs_binding with
|Some q=>q|None=>Skip end.
Lemma rc_enclosed:
enclosing_on_spine rc_owner receipt_encoder_entry before_receipt_name logs_binding=Some rc_site.
Proof. vm_compute;reflexivity. Qed.

Definition rc_args:list(exp 64):=match rc_site with DecCall _ _ _ a _=>a|_=>[]end.
Definition rc_after:prog 64:=match rc_site with DecCall _ _ _ _ q=>q|_=>Skip end.
Lemma rc_shape:rc_site=DecCall(strlit "rc")(Comb[One;One])(strlit "encode_receipt")rc_args rc_after.
Proof. reflexivity. Qed.
Lemma rc_free:excludes_site receipt_encoder_entry before_receipt_name rc_after=true.
Proof. vm_compute;reflexivity. Qed.

Lemma no_inner_encoder {F}(s en:state 64 F):
code s=guest_table ->reached(function_body guestFn_encode_receipt)s(function_body guestFn_encode_receipt)en ->
s=en.
Proof.
intros C At;destruct(reach_first _ _ _ _ At)as[(_&Eq)|(q&u&Edge&Rest)];[exact Eq|].
exfalso;pose proof(child_code _ _ _ _ C Edge)as Cu.
assert(Ex:excludes_site receipt_encoder_entry before_receipt_name q=true).
{ change(child_run (DecCall(strlit "bound")One(strlit "logs_encoded_bound")[Var Local(strlit "logs")]
(match function_body guestFn_encode_receipt with DecCall _ _ _ _ b=>b|_=>Skip end)) s q u)in Edge.
inversion Edge;subst.
- eapply(excluded_body _ _ receipt_family_excludes_encoder);[exact C|eassumption|reflexivity].
- vm_compute;reflexivity. }
pose proof(excluded_reach _ _ receipt_family_excludes_encoder _ _ _ _ Cu Ex Rest)as Bad.
rewrite encoder_entry_marked in Bad;discriminate.
Qed.

Lemma rc_call_origin {F}(s en:state 64 F):
code s=guest_table ->reached rc_site s(function_body guestFn_encode_receipt)en ->
exists ls rt,Qz81.entry_call s(strlit "encode_receipt")rc_args(function_body guestFn_encode_receipt)ls rt /\
en=set_locals ls(dec_clock s).
Proof.
intros C At;rewrite rc_shape in At.
destruct(reach_first _ _ _ _ At)as[(Eq&_)|(q&u&Edge&Rest)];[discriminate Eq|].
pose proof(child_code _ _ _ _ C Edge)as Cu.
inversion Edge;subst.
- match goal with E:Qz81.entry_call _ _ _ _ _ _ |- _=>pose proof E as (vs & A & L & _) end.
assert(Fn:FLOOKUP guest_table(strlit "encode_receipt")=Some([(strlit "tx_type",One);(strlit "succeeded",One);(strlit "cumulative_gas",One);(strlit "logs",One)],(function_body guestFn_encode_receipt,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ C Fn L)as ->.
eexists _,_;split;[eassumption|symmetry;apply no_inner_encoder;assumption].
- pose proof(excluded_reach _ _ receipt_family_excludes_encoder _ _ _ _ Cu rc_free Rest)as Bad.
rewrite encoder_entry_marked in Bad;discriminate.
Qed.

Theorem receipt_call_path {F}(s en:state 64 F):
mapped s ->reached receipt_prefix s(function_body guestFn_encode_receipt)en ->
exists u v ls rt,caller_path logs_owner logs_binding u receipt_prefix s /\
caller_path rc_owner rc_site v logs_binding u /\
Qz81.entry_call v(strlit "encode_receipt")rc_args(function_body guestFn_encode_receipt)ls rt /\
en=set_locals ls(dec_clock v).
Proof.
intros M R;destruct(encoder_after_logs s en M R)as(u&U&Rest).
pose proof(path_code _ _ (proj1 M) _ _ (cut_path_reaches _ _ _ _ _ U))as Cu.
destruct(enclosing_on_spine_sound _ _ _ receipt_family_excludes_encoder _ _ rc_enclosed
u en _ Cu Rest encoder_entry_marked)as(v&V&Tail).
pose proof(path_code _ _ Cu _ _ (cut_path_reaches _ _ _ _ _ V))as Cv.
destruct(rc_call_origin v en Cv Tail)as(ls&rt&E&Eq).
exists u,v,ls,rt;auto.
Qed.

Lemma receipt_logs_argument {F}(s:state 64 F) logs ls rt:
code s=guest_table ->has_word s(strlit "logs")logs ->
Qz81.entry_call s(strlit "encode_receipt")rc_args(function_body guestFn_encode_receipt)ls rt ->
has_word(set_locals ls(dec_clock s))(strlit "logs")logs.
Proof.
intros C Logs (vs&Args&Look&_).
change(OPT_MMAP(eval s)[panLang.Load One(Op asm.Add[Var Local(strlit "tx");Const(n2w 0)]);
Var Local(strlit "succeeded");panLang.Load One(Op asm.Add[Var Global(strlit "bo");Const(n2w 16)]);Var Local(strlit "logs")]=Some vs)in Args.
cbn [OPT_MMAP]in Args;change(eval s(Var Local(strlit "logs"))=Some(ValWord logs))in Logs;rewrite Logs in Args.
repeat match type of Args with context[eval s ?e]=>destruct(eval s e)in Args;[|discriminate Args]end.
injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "encode_receipt")=Some([(strlit "tx_type",One);(strlit "succeeded",One);(strlit "cumulative_gas",One);(strlit "logs",One)],(function_body guestFn_encode_receipt,Comb[One;One])))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite C,Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <-|discriminate Look].
unfold has_word;cbn [set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity.
Qed.
End Qz3813.

Module Qz3814.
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
Import Qz5 Qz3 Qz1 Qz40 Qz67 Qz18 Qz55 Qz56 Qz42 Qz378 Qz4f Qz2ef Qz50 Qz4a Qz154 Qz384 Qz629 Qz74 Qz150 Qz51 Qz159.

Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz81 Qze1 Qz1c7 Qz600 Qz62f Qz5ff Qz62d Qz5d5 Qz330 Qz1e.
Import Qzfe4 Qz631 Qz630 Qz628 Qz317.
Import Qzd4 Qz6f9 Qz6f8 Qzfe3 Qz42 Qz316 Qz323 Qz2e0.
Import alignment.
Import Qzfe5 Qzf7 Qzae5 Qze0 Qz2e9 Qzfc Qz4f5 Qz55 Qz479 Qz615 Qz60c Qz31e Qz477 Qz17b Qz17a.
Import Qzfe6 Qz382 Qz173 Qz5c0 Qz895.
Import Qz5fb Qz5fa Qz3b3 Qz2ac.
Import Qzfed Qz105e.
Import Qzfda Qz876 Qz6ad Qz8e6 Qz32a Qz6ac Qz16a Qz9d Qze1.
Import Qz600 Qz3ad Qz31a Qz319 Qz5bd Qz2f2 Qz2db Qz5bf Qz3ac ProtectedGlobal Qz31b Qz333 Qz3ae Qz5be Qzfe8.
Import Qz106c Qz1608 Qz1069 Qz44e Qz17c Qz41a Qz44f Qz105d Qz105f Qz378.

Import Qz160b Qz1609 Qz3811 Qz380e Qz380a.


Import Qz2e4e Qz1058 Qz4f9 Qz44a Qz318.

Import Qz3812 Qz1623.

Import Qz64 Qz3813 Qz1b57 Qz1852 Qz30a.
Definition log_test:exp 64:=Cmp asm.Equal(Var Local(strlit "logs"))(Const(n2w 0)).
Definition empty_list:prog 64:=panLang.Call(Some(Some(Local,strlit "logs"),None))(strlit "lst_new")[Const(n2w 8);Const(n2w 1)].
Definition outcome_test:exp 64:=Cmp asm.NotEqual(panLang.Load One(Op asm.Add[Var Local(strlit "out");Const(n2w 32)]))(Const(n2w 0)).
Lemma logs_binding_shape:
logs_binding=Dec(strlit "logs")One(panLang.Load One(Op asm.Add[Var Local(strlit "out");Const(n2w 16)]))
(Seq(If log_test empty_list Skip)
(Dec(strlit "succeeded")One(Const(n2w 1))
(Seq(If outcome_test(Assign Local(strlit "succeeded")(Const(n2w 0)))Skip)rc_site))).
Proof. reflexivity. Qed.

Lemma nonzero_keeps_logs {F}(s t:state 64 F) logs:
has_word s(strlit "logs")logs ->logs<>n2w 0 ->
evaluate(If log_test empty_list Skip,s)=(None,t) ->s=t.
Proof.
intros L Nonzero Run.
assert(Ne:bool_decide(logs=n2w 0)=false)by(destruct(bool_decide(logs=n2w 0))eqn:E;[apply bool_decide_spec in E;contradiction|reflexivity]).
assert(G:eval s log_test=Some(ValWord(n2w 0)))by(unfold log_test;cbn [eval];rewrite L;cbn [ValWord asm.word_cmp];rewrite Ne;reflexivity).
rewrite evaluate_eqn in Run;cbn [evaluate_body]in Run;rewrite G in Run.
change(evaluate(Skip,s)=(None,t))in Run;rewrite evaluate_eqn in Run;now injection Run.
Qed.

Lemma nonzero_logs_path {F}(s v:state 64 F) out logs:
has_word s(strlit "out")out ->gas_cell s out 16=panSem.Word logs ->logs<>n2w 0 ->
caller_path rc_owner rc_site v logs_binding s ->
has_word v(strlit "logs")logs /\ memory v=memory s /\globals v=globals s.
Proof.
intros Out Slot Nz Path;rewrite logs_binding_shape in Path.
destruct(path_dec _ _ _ _ _ _ _ _ Path eq_refl)as(x&Read&Next).
pose proof(Qz1852.loaded_word s _ _ _ _ (increment_eval s _ out (n2w 16) Out) Slot Read)as ->.
destruct(path_seq _ _ _ _ _ _ Next eq_refl)as(a&Test&R).
pose proof(nonzero_keeps_logs (set_var(strlit "logs")(ValWord logs)s) a logs ltac:(unfold has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity) Nz Test)as <-.
destruct(path_dec _ _ _ _ _ _ _ _ R eq_refl)as(y&Val&Later).
destruct(path_seq _ _ _ _ _ _ Later eq_refl)as(b&Status&Last).
pose proof(path_at _ _ _ _ Last eq_refl)as ->.
destruct(if_normal_side _ _ _ _ _ Status)as[Yes|No].
- destruct(assignment_state _ _ _ _ Yes)as(z&_&->).
split;[unfold has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity|auto].
- rewrite evaluate_eqn in No;injection No as <-.
split;[unfold has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity|auto].
Qed.
End Qz3814.

Module Qz3815.
Import Qz15f7.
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
Import Qz8c Qze3.
Import Qz5 Qz3 Qz1 Qz1c6 Qz18 Qz9d Qz38e Qz392 Qz959 Qz389 Qz388 Qz67 Qz2b6 Qz4a Qze7 Qz64.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz414 Qz7 Qz5c5 Qz16a Qz86 Qz8f Qz1c5 Qz156 Qz389.
Import Qz38d Qz3f5.
Import Parameters.

Import Qz3f1 Qz15f8 Qz3ef Qz1c Qz38d Qz3f5.
Import Qz15f9 Qz15fa Qz19.
Import Qz40 Qz15fd Qz15fc Qz5c3 Qz69f.
Local Ltac at_words:=unfold has_word;cbn [set_var set_locals dec_clock locals];rewrite !FLOOKUP_UPDATE;reflexivity || assumption.
Import Qz15fe Qz5f3 Qz42 Qz8f Qz4d Qz8c.
Import ast.
Import Qz159 Qz15ff Qz800 Qzaf0 Qz4f Qz7fe Qz697 Qz416 Qz41a Qz378 Qz7 Qz55 Qz88a.
Import Qz1600 Qz4f6 Qz17c Qz44e.
Import Qz1601 Qz3bc.
Import Qz1602 Qz1605.
Import Qz1606 Qz15fd Qz1604.
Import Qz1607 Qz4f5 Qz380.

Import Qz1608 Qz380f Qz380a Qz3804 Qz380e Qz3807.


Import Qz3802 Qz6f5 Qzd4 Qz1044 Qzde Qz1350.


(* Only the two header words and the pointer, topic count and length of each
   occupied row are read by logs_encoded_bound. *)
Definition receipt_descriptor {F}(s:state 64 F) logs (a:word 64):=
a=(logs+n2w 0)%w \/a=(logs+n2w 8)%w \/
exists i,i<log_count_at s logs /\
let data:=log_data_at s logs in let row:=log_record_at s data i in
a=(data+n2w(i*8))%w \/a=(row+n2w 16)%w \/a=(row+n2w 32)%w.

Lemma log_layout_weaken {F}(s:state 64 F) logs safe (next:word 64->Prop):
log_layout s logs safe ->(forall a,receipt_descriptor s logs a ->safe a ->next a) ->
log_layout s logs next.
Proof.
intros (D&C&Limits&Rows) Step.
split;[apply Step;[left;reflexivity|exact D]|].
split;[apply Step;[right;left;reflexivity|exact C]|].
split;[exact Limits|].
intros i L;specialize(Rows i L);cbn zeta in *.
split;[|split];apply Step;[right;right;exists i;auto|tauto|right;right;exists i;auto|tauto|right;right;exists i;auto|tauto].
Qed.

Theorem descriptor_frame {F}(s t:state 64 F) logs front hp top:
log_layout s logs(receipt_source front hp) ->w2n hp<=w2n top ->
(forall a,receipt_descriptor s logs a ->memory t a=memory s a) ->
log_layout t logs(receipt_source front top) /\receipt_budget t logs=receipt_budget s logs.
Proof.
intros Layout Grow Keep.
assert (Both:log_layout s logs(fun a=>receipt_descriptor s logs a /\receipt_source front top a)).
{ apply(log_layout_weaken s logs _ _ Layout);intros a D (Low&Free);split;[exact D|].
unfold receipt_source,log_cell_free in *;lia. }
destruct(log_layout_frame s t logs _ Both (fun a K=>Keep a(proj1 K)))as(Next&Eq).
split;[apply(log_layout_weaken t logs _ _ Next);intros a _ K;exact(proj2 K)|exact Eq].
Qed.
End Qz3815.

Module Qz3816.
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
Import Qz5 Qz3 Qz1 Qz40 Qz67 Qz18 Qz55 Qz56 Qz42 Qz378 Qz4f Qz2ef Qz50 Qz4a Qz154 Qz384 Qz629 Qz74 Qz150 Qz51 Qz159.

Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz81 Qze1 Qz1c7 Qz600 Qz62f Qz5ff Qz62d Qz5d5 Qz330 Qz1e.
Import Qzfe4 Qz631 Qz630 Qz628 Qz317.
Import Qzd4 Qz6f9 Qz6f8 Qzfe3 Qz42 Qz316 Qz323 Qz2e0.
Import alignment.
Import Qzfe5 Qzf7 Qzae5 Qze0 Qz2e9 Qzfc Qz4f5 Qz55 Qz479 Qz615 Qz60c Qz31e Qz477 Qz17b Qz17a.
Import Qzfe6 Qz382 Qz173 Qz5c0 Qz895.
Import Qz5fb Qz5fa Qz3b3 Qz2ac.
Import Qzfed Qz105e.
Import Qzfda Qz876 Qz6ad Qz8e6 Qz32a Qz6ac Qz16a Qz9d Qze1.
Import Qz600 Qz3ad Qz31a Qz319 Qz5bd Qz2f2 Qz2db Qz5bf Qz3ac ProtectedGlobal Qz31b Qz333 Qz3ae Qz5be Qzfe8.
Import Qz106c Qz1608 Qz1069 Qz44e Qz17c Qz41a Qz44f Qz105d Qz105f Qz378.

Import Qz160b Qz1609 Qz3811 Qz380e Qz380a.


Import Qz2e4e Qz1058 Qz4f9 Qz44a Qz318.

Import Qz3812 Qz1623.

Import Qz64 Qz3813 Qz1b57 Qz1852 Qz30a.

Import Qz3814 Qz3815 Qz3804.

Definition logs_reach_binding {F}(s:state 64 F) out logs (base:word 64):=
forall u,caller_path logs_owner logs_binding u receipt_prefix s ->
has_word u(strlit "out")out /\gas_cell u out 16=panSem.Word logs /\
(exists hp,heap_ptr_at u hp /\w2n base<=w2n hp<=w2n heap_limit) /\
forall a,receipt_descriptor s logs a ->memory u a=memory s a.

Theorem published_log_scratch {F}(s:state 64 F) out logs base:
mapped s ->keccak_scratch_layout s sponge_state_address sponge_pad_address sponge_frontier ->
logs<>n2w 0 ->log_layout s logs(receipt_source sponge_frontier base) ->
logs_reach_binding s out logs base ->
forall en rv t,reached receipt_prefix s (function_body guestFn_encode_receipt)en ->
evaluate(function_body guestFn_encode_receipt,en)=(Some(panSem.Return rv),t) ->
FLOOKUP(globals t)(strlit "scratch_ptr")=FLOOKUP(globals en)(strlit "scratch_ptr") /\
forall a,w2n heap_limit<=w2n a ->memory t a=memory en a.
Proof.
intros M Layout Nz Data Carry en rv t At Run.
pose proof(encoder_entry_layout s M en At Layout)as Actual.
pose proof(path_mapped _ _ _ _ M At)as Me.
destruct(receipt_call_path s en M At)as(u&v&ls&rt&U&V&Enter&Eq).
destruct(Carry u U)as(Out&Slot&(hp&Hp&Low&Hi)&Keep).
destruct(nonzero_logs_path u v out logs Out Slot Nz V)as(L&Mem&G).
pose proof(path_code _ _ (proj1 M) _ _ (cut_path_reaches _ _ _ _ _ U))as Cu.
pose proof(path_code _ _ Cu _ _ (cut_path_reaches _ _ _ _ _ V))as Cv.
assert(Le:has_word en(strlit "logs")logs)by(rewrite Eq;exact(receipt_logs_argument v logs ls rt Cv L Enter)).
assert(He:heap_ptr_at en hp)by(unfold heap_ptr_at;rewrite Eq;change(heap_ptr_at v hp);unfold heap_ptr_at;rewrite G;exact Hp).
assert(Ke:forall a,receipt_descriptor s logs a ->memory en a=memory s a).
{ intros a In;rewrite Eq;change(memory v a=memory s a);rewrite Mem;exact(Keep a In). }
destruct(descriptor_frame s en logs _ _ hp Data Low Ke)as(Rows&_).
assert(Small:w2n sponge_frontier<=w2n heap_limit)by(vm_compute;discriminate).
exact(receipt_scratch_frame en t hp _ _ _ rv logs Me He Hi Actual Small Le Rows Run).
Qed.
End Qz3816.

Module Qz3817.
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
Import Qz5 Qz3 Qz1 Qz40 Qz67 Qz18 Qz55 Qz56 Qz42 Qz378 Qz4f Qz2ef Qz50 Qz4a Qz154 Qz384 Qz629 Qz74 Qz150 Qz51 Qz159.

Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz81 Qze1 Qz1c7 Qz600 Qz62f Qz5ff Qz62d Qz5d5 Qz330 Qz1e.
Import Qzfe4 Qz631 Qz630 Qz628 Qz317.
Import Qzd4 Qz6f9 Qz6f8 Qzfe3 Qz42 Qz316 Qz323 Qz2e0.
Import alignment.
Import Qzfe5 Qzf7 Qzae5 Qze0 Qz2e9 Qzfc Qz4f5 Qz55 Qz479 Qz615 Qz60c Qz31e Qz477 Qz17b Qz17a.
Import Qzfe6 Qz382 Qz173 Qz5c0 Qz895.
Import Qz5fb Qz5fa Qz3b3 Qz2ac.
Import Qzfed Qz105e.
Import Qzfda Qz876 Qz6ad Qz8e6 Qz32a Qz6ac Qz16a Qz9d Qze1.
Import Qz600 Qz3ad Qz31a Qz319 Qz5bd Qz2f2 Qz2db Qz5bf Qz3ac ProtectedGlobal Qz31b Qz333 Qz3ae Qz5be Qzfe8.
Import Qz106c Qz1608 Qz1069 Qz44e Qz17c Qz41a Qz44f Qz105d Qz105f Qz378.

Import Qz160b Qz1609 Qz3811 Qz380e Qz380a.


Import Qz2e4e Qz1058 Qz4f9 Qz44a Qz318.

Import Qz3812 Qz1623.

Import Qz64 Qz3813 Qz1b57 Qz1852 Qz30a.

Import Qz3814 Qz3815 Qz3804.


Import Qz3816 Qz42.
Fixpoint preserves_to (mark:prog 64->bool) k p:bool:=
if mark p then true else match p with
|Dec name _ _ q|DecCall name _ _ _ q=>negb(bool_decide(k=name)) && preserves_to mark k q
|Seq a b=>framed k a && preserves_to mark k b
|_=>false end.
Lemma path_local {F} mark target(t:state 64 F) p s k:
caller_path mark target t p s ->preserves_to mark k p=true ->
FLOOKUP(locals t)k=FLOOKUP(locals s)k.
Proof.
intros Path;induction Path as[Hit|name sh e q st v Off V Sh Path IH|a q st mid Off Step Path IH|name sh f args q st pc ls rt v mid Off Enter Call Sv St Path IH];[reflexivity|..];
cbn[preserves_to];rewrite Off;intros Test;apply Bool.andb_true_iff in Test as(First & Rest);rewrite(IH Rest).
- exact(unshadowed [k] name st st v ltac:(cbn[List.existsb];apply Bool.negb_true_iff in First;rewrite First;reflexivity) k (or_introl eq_refl)).
- exact(framed_sound k a First st mid None Step Logic.I).
- exact(unshadowed [k] name st mid v ltac:(cbn[List.existsb];apply Bool.negb_true_iff in First;rewrite First;reflexivity) k (or_introl eq_refl)).
Qed.

Lemma before_logs_checks:
preserves_to logs_owner (strlit "out") receipt_prefix=true /\
List.forallb(excluded_entry logs_owner Qz3ad.writer_family)(functions guestAst)=true.
Proof. vm_compute;split;reflexivity. Qed.

Definition log_packet_cells {F}(s:state 64 F) out logs (a:word 64):=
a=(out+n2w 16)%w \/receipt_descriptor s logs a.
End Qz3817.

Module Qz3818.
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
Import Qz5 Qz3 Qz1 Qz40 Qz67 Qz18 Qz55 Qz56 Qz42 Qz378 Qz4f Qz2ef Qz50 Qz4a Qz154 Qz384 Qz629 Qz74 Qz150 Qz51 Qz159.

Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz81 Qze1 Qz1c7 Qz600 Qz62f Qz5ff Qz62d Qz5d5 Qz330 Qz1e.
Import Qzfe4 Qz631 Qz630 Qz628 Qz317.
Import Qzd4 Qz6f9 Qz6f8 Qzfe3 Qz42 Qz316 Qz323 Qz2e0.
Import alignment.
Import Qzfe5 Qzf7 Qzae5 Qze0 Qz2e9 Qzfc Qz55 Qz31e Qz477 Qz17b Qz17a.
Import Qzfe6 Qz382 Qz173 Qz5c0 Qz895.
Import Qz5fb Qz5fa Qz3b3 Qz2ac.
Import Qzfed Qz105e.
Import Qzfda Qz876 Qz6ad Qz8e6 Qz32a Qz6ac Qz16a Qz9d Qze1.
Import Qz318 Qz600 Qz3ad Qz31a Qz319 Qz5bd Qz2f2 Qz2db Qz5bf Qz3ac ProtectedGlobal Qz31b Qz333 Qz3ae Qz5be Qzfe8.
Import Qz106c Qz1608 Qz1069 Qz44e Qz17c Qz41a Qz44f Qz105d Qz105f Qz378.
Import Qz1059 Qz1609 Qze6 Qz4f5 Qzfe7 Qz1068 Qz160a Qz479 Qz60c Qz615 Qz50 Qz8c Qz9e Qz105a.

Import Qz54 Qz160b Qz3812 Qz3817 Qz161e Qz19bd.
Definition before_log_leaf p:=counter_store p || arithmetic_read_only receipt_reader p.
Definition before_log_callee f:=receipt_reader f ||receipt_division f ||bool_decide(f=strlit "create_ether").
Lemma before_log_pieces:List.forallb(piece_ok before_log_leaf before_log_callee)(spine_pieces logs_owner receipt_prefix)=true.
Proof. vm_compute;reflexivity. Qed.

Section Before.
Context {F:Type}(s:state 64 F)(bo a:word 64).
Hypothesis M:mapped s.
Hypothesis Bo:FLOOKUP(globals s)(strlit "bo")=Some(ValWord bo).
Hypothesis Apart:forall n,List.In n[0;8;16;48] ->a<>(bo+n2w n)%w.
Definition cell_same (u:state 64 F):=memory u a=memory s a.
Lemma log_cell_same(x y:state 64 F):memory_globals y=memory_globals x ->cell_same x ->cell_same y.
Proof. intros Eq;unfold cell_same;rewrite(f_equal fst Eq:memory y=memory x);auto. Qed.
Lemma log_counter_leaf p:counter_store p=true ->preserves_phrase receipt_prefix s cell_same p.
Proof.
intros K u r v At Live W _.
destruct(counter_shape p K)as(n & o0 & l0 & -> & In).
pose proof(proj2(reached_keeps_key _ _ (proj1 block_output_name_checked) _ _ _ _ (proj1 M) (proj2(proj2(proj2(proj2 field_prefix_checked)))) At))as Name.
rewrite Bo in Name.
unfold cell_same in *;rewrite <-Live.
pose proof(gas_address_eval u (strlit "bo") bo n Name) as A;unfold gas_addr in A.
set(e:=Op o0 l0:exp 64)in *.
destruct(eval u e)as[val|]eqn:V.
2:{ rewrite evaluate_eqn in W;cbn [evaluate_body]in W;rewrite A,V in W;injection W as _ <-;reflexivity. }
destruct(op_returns_word u _ _ _ V)as[w ->].
destruct r as [res|].
- rewrite evaluate_eqn in W;cbn [evaluate_body]in W;rewrite A,V in W;cbn [ValWord]in W.
destruct(mem_stores _ _ _ _)in W;[discriminate W|injection W as _ <-;reflexivity].
- destruct(stored_word _ _ _ _ _ _ A V W)as(_ & _ & Keep);apply Keep.
exact(Apart n In).
Qed.
Lemma log_division_invocation p f args:receipt_division f=true ->preserves_invocation receipt_prefix s cell_same p f args.
Proof.
intros Div;unfold receipt_division in Div;apply bool_decide_spec in Div;subst f.
intros u b ls rt r v At Live Enter E Good;pose proof(path_code _ _ (proj1 M) _ _ At)as Cu.
pose proof(excluded_body memory_store_site division_routines division_has_no_guest_stores u _ _ _ _ _ Cu Enter eq_refl)as Ex.
set(entry:=set_locals ls(dec_clock u))in *.
unfold cell_same in *;rewrite <-Live.
refine(run_memory_cell b entry _ Cu _ (b,entry)(reached_root _ _)(checked_callee u _ _ _ _ _ Cu Enter) r v E).
split;intros;exfalso;match goal with H:reached b entry ?q ?st |- _=>pose proof(excluded_reach _ _ division_has_no_guest_stores b entry q st Cu Ex H)as Bad;discriminate Bad end.
Qed.

Theorem before_log_word:
(forall p args,List.In p(spine_sites before_log_leaf logs_owner receipt_prefix) ->
calls_here p(strlit "create_ether")args ->
preserves_invocation receipt_prefix s cell_same p(strlit "create_ether")args) ->
forall u,caller_path logs_owner logs_binding u receipt_prefix s ->memory u a=memory s a.
Proof.
intros Create u Path.
assert(Frame:forall x y,state_frame y=state_frame x ->cell_same x ->cell_same y).
{ intros x y Eq;unfold cell_same;rewrite(f_equal(@memory _ _)Eq:memory y=memory x);auto. }
refine(Qz161e.path_preserves receipt_prefix s cell_same Frame logs_owner logs_binding u _ _ Path (reached_root _ _) _ eq_refl).
refine(spine_check_sound _ _ _ log_cell_same _ _ _ _ before_log_pieces _ _).
- intros p In Leaf;unfold before_log_leaf in Leaf;destruct(counter_store p)eqn:K;[exact(log_counter_leaf p K)|].
cbn[orb]in Leaf.
intros w r v Aw Live Ev _.
pose proof(arithmetic_read_only_sound _ receipt_read_env p Leaf w v r (path_code _ _ (proj1 M) _ _ Aw) Ev)as Data.
exact(log_cell_same w v Data Live).
- intros p f args In Allow Here;unfold before_log_callee in Allow.
destruct(receipt_reader f)eqn:R.
{ intros w b ls rt r v Aw Live (vs & A & L & Tick) Ev Good.
pose proof(path_code _ _ (proj1 M) _ _ Aw)as Cw;rewrite Cw in L.
pose proof(receipt_read_env f R vs b ls rt L (set_locals ls(dec_clock w)) v r Cw Ev)as Data.
exact(log_cell_same _ v Data Live). }
destruct(receipt_division f)eqn:Dv;[exact(log_division_invocation p f args Dv)|].
cbn[orb]in Allow;apply bool_decide_spec in Allow;subst f;exact(Create p args In Here).
Qed.
End Before.
End Qz3818.

Module Qz3819.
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
Import Qz5 Qz3 Qz1 Qz40 Qz67 Qz18 Qz55 Qz56 Qz42 Qz378 Qz4f Qz2ef Qz50 Qz4a Qz154 Qz384 Qz629 Qz74 Qz150 Qz51 Qz159.

Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz81 Qze1 Qz1c7 Qz600 Qz62f Qz5ff Qz62d Qz5d5 Qz330 Qz1e.
Import Qzfe4 Qz631 Qz630 Qz628 Qz317.
Import Qzd4 Qz6f9 Qz6f8 Qzfe3 Qz42 Qz316 Qz323 Qz2e0.
Import alignment.
Import Qzfe5 Qzf7 Qzae5 Qze0 Qz2e9 Qzfc Qz4f5 Qz55 Qz479 Qz615 Qz60c Qz31e Qz477 Qz17b Qz17a.
Import Qzfe6 Qz382 Qz173 Qz5c0 Qz895.
Import Qz5fb Qz5fa Qz3b3 Qz2ac.
Import Qzfed Qz105e.
Import Qzfda Qz876 Qz6ad Qz8e6 Qz32a Qz6ac Qz16a Qz9d Qze1.
Import Qz600 Qz3ad Qz31a Qz319 Qz5bd Qz2f2 Qz2db Qz5bf Qz3ac ProtectedGlobal Qz31b Qz333 Qz3ae Qz5be Qzfe8.
Import Qz106c Qz1608 Qz1069 Qz44e Qz17c Qz41a Qz44f Qz105f Qz378.

Import Qz160b Qz1609 Qz3811 Qz380e Qz380a.


Import Qz2e4e Qz4f9 Qz44a Qz318.

Import Qz3812 Qz1623.

Import Qz64 Qz3813 Qz1b57 Qz1852 Qz30a.

Import Qz3814 Qz105a Qz1058 Qz194d Qz2e50 Qz2e52 Qz1949 Qz105d.
Definition rows_site:=Seq raw_log_loop after_receipt_rows.
Lemma rows_checks:
List.forallb(excluded_entry raw_loop_parent outside_transaction)(functions guestAst)=true /\
enclosing_on_spine logs_owner raw_loop_parent outside_transaction receipt_prefix=Some logs_binding /\
enclosing_on_spine rc_owner raw_loop_parent outside_transaction logs_binding=Some rc_site /\
checked_spine raw_loop_parent outside_transaction rc_site=true.
Proof. vm_compute;repeat split;reflexivity. Qed.

Theorem rows_call_path {F}(s z:state 64 F):
mapped s ->reached receipt_prefix s rows_site z ->
exists u v,caller_path logs_owner logs_binding u receipt_prefix s /\
caller_path rc_owner rc_site v logs_binding u /\
caller_path raw_loop_parent rows_site z rc_site v.
Proof.
intros M R;destruct rows_checks as(Closed&Outer&Inner&Spine).
destruct(enclosing_on_spine_sound _ _ _ Closed _ _ Outer s z _ (proj1 M) R eq_refl)as(u&U&Rest).
pose proof(path_code _ _ (proj1 M) _ _ (cut_path_reaches _ _ _ _ _ U))as Cu.
destruct(enclosing_on_spine_sound _ _ _ Closed _ _ Inner u z _ Cu Rest eq_refl)as(v&V&Tail).
pose proof(path_code _ _ Cu _ _ (cut_path_reaches _ _ _ _ _ V))as Cv.
exists u,v;split;[exact U|split;[exact V|exact(spine_caller_path _ _ Closed _ Spine v z _ Cv Tail eq_refl)]].
Qed.

Definition receipt_stores (tail:prog 64):=Seq(Store(receipt_field_address false)(receipt_field_source false))
(Seq(Store(receipt_field_address true)(receipt_field_source true))tail).
Definition load_log_count:prog 64:=Dec(strlit "nl")One(panLang.Load One(Op asm.Add[Var Local(strlit "logs");Const(n2w 8)]))
(Dec(strlit "lp")One(panLang.Load One(Op asm.Add[Var Local(strlit "logs");Const(n2w 0)]))(Seq zero_log_index rows_site)).
Lemma rc_after_shape:rc_after=receipt_stores load_log_count.
Proof. reflexivity. Qed.
End Qz3819.

Module Qz381a.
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
Import Qz5 Qz3 Qz1 Qz40 Qz67 Qz18 Qz55 Qz56 Qz42 Qz378 Qz4f Qz2ef Qz50 Qz4a Qz154 Qz384 Qz629 Qz74 Qz150 Qz51 Qz159.

Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz81 Qze1 Qz1c7 Qz600 Qz62f Qz5ff Qz62d Qz5d5 Qz330 Qz1e.
Import Qzfe4 Qz631 Qz630 Qz628 Qz317.
Import Qzd4 Qz6f9 Qz6f8 Qzfe3 Qz42 Qz316 Qz323 Qz2e0.
Import alignment.
Import Qzfe5 Qzf7 Qzae5 Qze0 Qz2e9 Qzfc Qz4f5 Qz55 Qz479 Qz615 Qz60c Qz31e Qz477 Qz17b Qz17a.
Import Qzfe6 Qz382 Qz173 Qz5c0 Qz895.
Import Qz5fb Qz5fa Qz3b3 Qz2ac.
Import Qzfed Qz105e.
Import Qzfda Qz876 Qz6ad Qz8e6 Qz32a Qz6ac Qz16a Qz9d Qze1.
Import Qz600 Qz3ad Qz31a Qz319 Qz5bd Qz2f2 Qz2db Qz5bf Qz3ac ProtectedGlobal Qz31b Qz333 Qz3ae Qz5be Qzfe8.
Import Qz106c Qz1608 Qz1069 Qz44e Qz17c Qz41a Qz44f Qz105f Qz378.

Import Qz160b Qz1609 Qz3811 Qz380e Qz380a.


Import Qz2e4e Qz4f9 Qz44a Qz318.

Import Qz3812 Qz1623.

Import Qz64 Qz3813 Qz1b57 Qz1852 Qz30a.

Import Qz3814 Qz105a Qz1058 Qz194d Qz2e50 Qz2e52 Qz1949 Qz105d.

Import Qz3819 Qz3804 Qz6f5 Qz1262.
Lemma loaded_log_count {F}(s z:state 64 F) logs c:
has_word s(strlit "logs")logs ->caller_path raw_loop_parent rows_site z load_log_count s ->
has_word z(strlit "nl")c ->w2n c=log_count_at s logs.
Proof.
intros L Path Nl;unfold load_log_count in Path.
destruct(path_dec _ _ _ _ _ _ _ _ Path eq_refl)as(n&Read&R).
pose proof(Qz1852.loaded_word _ _ _ _ _ (increment_eval s _ _ (n2w 8) L)(Qz6f5.loaded_word _ _) Read)as ->.
destruct(path_dec _ _ _ _ _ _ _ _ R eq_refl)as(lp&_&Q).
destruct(path_seq _ _ _ _ _ _ Q eq_refl)as(b&Zero&Last).
pose proof(path_at _ _ _ _ Last eq_refl)as ->.
destruct(assignment_state _ _ _ _ Zero)as(w&_&->).
unfold has_word in Nl;cbn [set_var set_locals locals]in Nl;rewrite !FLOOKUP_UPDATE in Nl.
injection Nl as <-;reflexivity.
Qed.

Definition receipt_slots_below {F}(s:state 64 F):=
forall high u dst,reached receipt_prefix s (Store(receipt_field_address high)(receipt_field_source high))u ->
eval u (receipt_field_address high)=Some(ValWord dst) ->w2n dst<w2n heap_limit.

Lemma slot_store_preserves_count {F}(s u v:state 64 F) high logs:
code s=guest_table ->receipt_slots_below s ->w2n heap_limit<=w2n(logs+n2w 8)%w ->
reached receipt_prefix s (Store(receipt_field_address high)(receipt_field_source high))u ->
evaluate(Store(receipt_field_address high)(receipt_field_source high),u)=(None,v) ->
locals v=locals u /\log_count_at v logs=log_count_at u logs.
Proof.
intros C Slots High At E.
destruct(store_eval_frame _ _ _ _ E)as(L&_&_&K);split;[exact L|].
unfold log_count_at,load_table;rewrite K;[reflexivity|].
intros dst val Ad V.
destruct(field_store_typed s u _ _ _ C At ltac:(destruct high;reflexivity) V)as(w&->).
split;[intro Eq;pose proof(Slots high u dst At Ad)as Below;subst dst;exact(N.lt_irrefl _ (N.le_lt_trans _ _ _ High Below))|exact I].
Qed.
End Qz381a.

Module Qz381b.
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
Import Qz5 Qz3 Qz1 Qz40 Qz67 Qz18 Qz55 Qz56 Qz42 Qz378 Qz4f Qz2ef Qz50 Qz4a Qz154 Qz384 Qz629 Qz74 Qz150 Qz51 Qz159.

Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz81 Qze1 Qz1c7 Qz600 Qz62f Qz5ff Qz62d Qz5d5 Qz330 Qz1e.
Import Qzfe4 Qz631 Qz630 Qz628 Qz317.
Import Qzd4 Qz6f9 Qz6f8 Qzfe3 Qz42 Qz316 Qz323 Qz2e0.
Import alignment.
Import Qzfe5 Qzf7 Qzae5 Qze0 Qz2e9 Qzfc Qz4f5 Qz55 Qz479 Qz615 Qz60c Qz31e Qz477 Qz17b Qz17a.
Import Qzfe6 Qz382 Qz173 Qz5c0 Qz895.
Import Qz5fb Qz5fa Qz3b3 Qz2ac.
Import Qzfed Qz105e.
Import Qzfda Qz876 Qz6ad Qz8e6 Qz32a Qz6ac Qz16a Qz9d Qze1.
Import Qz600 Qz3ad Qz31a Qz319 Qz5bd Qz2f2 Qz2db Qz5bf Qz3ac ProtectedGlobal Qz31b Qz333 Qz3ae Qz5be Qzfe8.
Import Qz106c Qz1608 Qz1069 Qz44e Qz17c Qz41a Qz44f Qz105f Qz378.

Import Qz160b Qz1609 Qz3811 Qz380e Qz380a.


Import Qz2e4e Qz4f9 Qz44a Qz318.

Import Qz3812 Qz1623.

Import Qz64 Qz3813 Qz1b57 Qz1852 Qz30a.

Import Qz3814 Qz105a Qz1058 Qz194d Qz2e50 Qz2e52 Qz1949 Qz105d.

Import Qz3819 Qz3804 Qz6f5 Qz1262.

Import Qz381a Qz3816 Qz3815 Qz3802.
Lemma enter_rc {F}(v z:state 64 F):
code v=guest_table ->caller_path raw_loop_parent rows_site z rc_site v ->
exists ls rt rv t,Qz81.entry_call v(strlit "encode_receipt")rc_args(function_body guestFn_encode_receipt)ls rt /\
evaluate(function_body guestFn_encode_receipt,set_locals ls(dec_clock v))=(Some(panSem.Return rv),t) /\
shape_of rv=Comb[One;One] /\shape_of rv=rt /\
caller_path raw_loop_parent rows_site z (receipt_stores load_log_count)
(set_var(strlit "rc")rv(set_locals(locals v)t)).
Proof.
intros C Path;rewrite rc_shape,rc_after_shape in Path.
inversion Path;subst.
match goal with E:Qz81.entry_call _ _ _ _ _ _ |- _=>pose proof E as(vs&A&Look&_) end.
assert(Fn:FLOOKUP guest_table(strlit "encode_receipt")=Some([(strlit "tx_type",One);(strlit "succeeded",One);(strlit "cumulative_gas",One);(strlit "logs",One)],(function_body guestFn_encode_receipt,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ C Fn Look)as ->.
eexists _,_,_,_;split;[eassumption|split;[eassumption|split;[assumption|split;[reflexivity|assumption]]]].
Qed.

Lemma rows_after_rc {F}(s x z:state 64 F) logs c:
code s=guest_table ->receipt_slots_below s ->w2n heap_limit<=w2n(logs+n2w 8)%w ->
reached receipt_prefix s (receipt_stores load_log_count)x ->
caller_path raw_loop_parent rows_site z (receipt_stores load_log_count)x ->
has_word x(strlit "logs")logs ->has_word z(strlit "nl")c ->w2n c=log_count_at x logs.
Proof.
intros C Slots High At Path L Nl;unfold receipt_stores in Path,At.
destruct(path_seq _ _ _ _ _ _ Path eq_refl)as(a&A&Later).
destruct(path_seq _ _ _ _ _ _ Later eq_refl)as(b&B&Rest).
destruct(slot_store_preserves_count s x a false logs C Slots High
(reached_child _ _ _ _ _ _ At (seq_left_run _ _ _)) A)as(La&Ca).
pose proof(reached_child _ _ _ _ _ _ At (seq_right_run _ _ _ _ A))as Next.
destruct(slot_store_preserves_count s a b true logs C Slots High
(reached_child _ _ _ _ _ _ Next (seq_left_run _ _ _)) B)as(Lb&Cb).
rewrite <-Ca,<-Cb;apply(loaded_log_count b z logs c);[unfold has_word;rewrite Lb,La;exact L|exact Rest|exact Nl].
Qed.
End Qz381b.

Module Qz381c.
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
Import Qz5 Qz3 Qz1 Qz40 Qz67 Qz18 Qz55 Qz56 Qz42 Qz378 Qz4f Qz2ef Qz50 Qz4a Qz154 Qz384 Qz629 Qz74 Qz150 Qz51 Qz159.

Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz81 Qze1 Qz1c7 Qz600 Qz62f Qz5ff Qz62d Qz5d5 Qz330 Qz1e.
Import Qzfe4 Qz631 Qz630 Qz628 Qz317.
Import Qzd4 Qz6f9 Qz6f8 Qzfe3 Qz42 Qz316 Qz323 Qz2e0.
Import alignment.
Import Qzfe5 Qzf7 Qzae5 Qze0 Qz2e9 Qzfc Qz4f5 Qz55 Qz479 Qz615 Qz60c Qz31e Qz477 Qz17b Qz17a.
Import Qzfe6 Qz382 Qz173 Qz5c0 Qz895.
Import Qz5fb Qz5fa Qz3b3 Qz2ac.
Import Qzfed Qz105e.
Import Qzfda Qz876 Qz6ad Qz8e6 Qz32a Qz6ac Qz16a Qz9d Qze1.
Import Qz600 Qz3ad Qz31a Qz319 Qz5bd Qz2f2 Qz2db Qz5bf Qz3ac ProtectedGlobal Qz31b Qz333 Qz3ae Qz5be Qzfe8.
Import Qz106c Qz1608 Qz1069 Qz44e Qz17c Qz41a Qz44f Qz105f Qz378.

Import Qz160b Qz1609 Qz3811 Qz380e Qz380a.


Import Qz2e4e Qz4f9 Qz44a Qz318.

Import Qz3812 Qz1623.

Import Qz64 Qz3813 Qz1b57 Qz1852 Qz30a.

Import Qz3814 Qz105a Qz1058 Qz194d Qz2e50 Qz2e52 Qz1949 Qz105d.

Import Qz3819 Qz3804 Qz6f5 Qz1262.

Import Qz381a Qz3816 Qz3815 Qz3802.

Import Qze3 Qz381b.
Theorem published_log_count {F}(s:state 64 F) out logs base:
mapped s ->keccak_scratch_layout s sponge_state_address sponge_pad_address sponge_frontier ->
logs<>n2w 0 ->log_layout s logs(receipt_source sponge_frontier base) ->
logs_reach_binding s out logs base ->
receipt_slots_below s ->w2n heap_limit<=w2n(logs+n2w 8)%w ->
forall z c,reached receipt_prefix s rows_site z ->has_word z(strlit "nl")c ->8*w2n c<dimword 64.
Proof.
intros M Layout Nz Data Carry Slots High z c At Nl.
destruct(rows_call_path s z M At)as(u&v&U&V&Path).
destruct(Carry u U)as(Out&Slot&Hp&Keep).
destruct(nonzero_logs_path u v out logs Out Slot Nz V)as(L&Mem&G).
pose proof(reached_trans _ _ _ _ _ _ (cut_path_reaches _ _ _ _ _ U)(cut_path_reaches _ _ _ _ _ V))as Rc.
pose proof(path_code _ _ (proj1 M) _ _ Rc)as Cv.
destruct(enter_rc v z Cv Path)as(ls&rt&rv&t&Enter&Run&Shape&Result&Post).
rewrite rc_shape,rc_after_shape in Rc.
set(en:=set_locals ls(dec_clock v))in *.
assert(Re:reached receipt_prefix s(function_body guestFn_encode_receipt)en).
{ eapply reached_child;[exact Rc|eapply bound_run;exact Enter]. }
set(x:=set_var(strlit "rc")rv(set_locals(locals v)t))in *.
assert(Rx:reached receipt_prefix s(receipt_stores load_log_count)x).
{ eapply reached_child;[exact Rc|eapply continuation_run;[exact Enter|exact Run|exact Shape|exact Result]]. }
assert(Lx:has_word x(strlit "logs")logs)by(unfold x,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact L).
rewrite(rows_after_rc s x z logs c (proj1 M) Slots High Rx Post Lx Nl).
assert(Ct:log_count_at x logs=log_count_at s logs).
{ pose proof(proj2(published_log_scratch s out logs base M Layout Nz Data Carry en rv t Re Run) _ High)as W.
change(memory t(logs+n2w 8)%w=memory v(logs+n2w 8)%w)in W.
rewrite Mem,Keep in W by(right;left;reflexivity).
change(log_count_at t logs=log_count_at s logs);unfold log_count_at,load_table;rewrite W;reflexivity. }
rewrite Ct;destruct Data as(_&_&(Bound&_)&_).
assert(Lim:8*4294967296<dimword 64)by(vm_compute;reflexivity);lia.
Qed.
End Qz381c.

Module Qz381d.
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
Import Qz5 Qz3 Qz1 Qz40 Qz67 Qz18 Qz55 Qz56 Qz42 Qz378 Qz4f Qz2ef Qz50 Qz4a Qz154 Qz384 Qz629 Qz74 Qz150 Qz51 Qz159.

Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz81 Qze1 Qz1c7 Qz600 Qz62f Qz5ff Qz62d Qz5d5 Qz330 Qz1e.
Import Qzfe4 Qz631 Qz630 Qz628 Qz317.
Import Qzd4 Qz6f9 Qz6f8 Qzfe3 Qz42 Qz316 Qz323 Qz2e0.
Import alignment.
Import Qzfe5 Qzf7 Qzae5 Qze0 Qz2e9 Qzfc Qz55 Qz31e Qz477 Qz17b Qz17a.
Import Qzfe6 Qz382 Qz173 Qz5c0 Qz895.
Import Qz5fb Qz5fa Qz3b3 Qz2ac.
Import Qzfed Qz105e.
Import Qzfda Qz876 Qz6ad Qz8e6 Qz32a Qz6ac Qz16a Qz9d Qze1.
Import Qz318 Qz600 Qz3ad Qz31a Qz319 Qz5bd Qz2f2 Qz2db Qz5bf Qz3ac ProtectedGlobal Qz31b Qz333 Qz3ae Qz5be Qzfe8.
Import Qz106c Qz1608 Qz1069 Qz44e Qz17c Qz41a Qz44f Qz105d Qz105f Qz378.
Import Qz1059 Qz1609 Qze6 Qz4f5 Qzfe7 Qz1068 Qz160a Qz479 Qz60c Qz615 Qz50 Qz8c Qz9e Qz105a.

Import Qz54 Qz160b Qz3812 Qz3817 Qz161e Qz19bd.

Import Qz3818 Qz3816 Qz381c Qz381a Qz3819 Qz3815 Qz380a Qz380e Qz1623.

Definition credit_keeps_logs {F}(s:state 64 F) out logs:=
forall p args,List.In p(spine_sites before_log_leaf logs_owner receipt_prefix) ->
calls_here p(strlit "create_ether")args ->
forall a,log_packet_cells s out logs a ->
preserves_invocation receipt_prefix s (cell_same s a) p(strlit "create_ether")args.

Theorem logs_binding_from_credits {F}(s:state 64 F) bo out logs base:
mapped s ->has_word s(strlit "out")out ->gas_cell s out 16=panSem.Word logs ->
pointer_property(above_floor(w2n base))s ->
FLOOKUP(globals s)(strlit "bo")=Some(ValWord bo) ->
(forall a,log_packet_cells s out logs a ->forall n,List.In n[0;8;16;48] ->a<>(bo+n2w n)%w) ->
credit_keeps_logs s out logs ->logs_reach_binding s out logs base.
Proof.
intros M Out Slot Floor Bo Apart Credits u Path.
assert(Keep:forall a,log_packet_cells s out logs a ->memory u a=memory s a).
{ intros a In;refine(before_log_word s bo a M Bo (Apart a In) _ u Path).
intros p args Site Here;exact(Credits p args Site Here a In). }
split;[unfold has_word;rewrite(path_local _ _ _ _ _ _ Path (proj1 before_logs_checks));exact Out|].
split;[unfold gas_cell;rewrite Keep by(now left);exact Slot|].
split;[|intros a D;apply Keep;right;exact D].
exact(observed_output_floor logs_owner receipt_prefix s u logs_binding _ (proj2 before_logs_checks)
(proj1 M) receipt_heap_track Floor (cut_path_reaches _ _ _ _ _ Path) eq_refl).
Qed.
End Qz381d.

Module Qz381e.
Import Base Classical.
Import finite_map alist.
Import list.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qz5 Qz3 Qze1 Qz81 Qz1e Qz318 Qz6ad Qz5ff Qz32a.
Import words.
Import Qz600 Qz5bf Qz3ad.
Import Qz382 Qz1c3 Qz876 Qz32a.
Import Qzfda Qz5f7 Qz5d5 Qz323 Qz2e0 Qzc5e Qz63 Qz4f Qz18 Qz333 Qz3ac Qzf7 Qz318 Qz31e Qz8b8 Qz2ac Qz4f9 Qz31b Qz44a Qz459 Qz454 Qzfe9 Qz1044 Qz67 Qz1 Qz159.
Import lemmas.
Import panProps.
Import Parameters.
Open Scope N_scope.
Import Qz104c Qzc5b Qzc5a Qze6 Qz50 Qzd4 Qz8c Qz42 Qz40 Qz17c Qz150.
Import Qz104d Qz281c Qz2e42 Qz105d Qz105a Qzfe6 Qz5fa Qz3b3 Qze3.
Local Opaque guestAst guest_table message_wrapper message_continuation.
Import Qz2e43 Qz15eb Qz281c Qz106c Qz1050 Qz104f Qzfed Qze74 Qz160b Qzfdf Qzfda Qz4a Qz479 Qz3ac.
Local Opaque guestAst guest_table message_wrapper message_continuation.
Import Qz44f Qz4f Qz4a Qz106c Qz2e44 Qz381a.
Theorem slots_below_from_room {F}(s:state 64 F) bo arr out j:
mapped s ->FLOOKUP(globals s)(strlit "bo")=Some(ValWord bo) ->
has_word s(strlit "index")(n2w j) ->gas_cell s bo 32=panSem.Word arr ->
w2n sponge_frontier<=w2n bo ->w2n bo+88<=w2n arr ->w2n arr+16*(j+1)+16<=w2n out ->
pointer_property(above_floor(w2n out+96))s ->receipt_sponge s out ->
(forall p args,calls_here p (strlit "create_ether") args ->preserves_invocation receipt_prefix s (field_word bo arr) p (strlit "create_ether") args) ->
receipt_slots_below s.
Proof.
intros M Bo Id Init Front Above Room Floor Sponge Create high u dst At D.
pose proof(proj1 M)as C.
assert(Iw:has_word u(strlit "index")(n2w j))by(unfold has_word;rewrite(reached_receipt_index high s u C At);exact Id).
pose proof(field_destinations_from_room s bo arr out j (j+1) C Bo Id ltac:(lia) Above Room)as Dest.
assert(Fit:w2n out+96<=w2n heap_limit)by(destruct Floor as(hp&_&Lo&Hi);lia).
pose proof(w2n_lt heap_limit)as Top.
pose proof(field_word_to_store s bo arr out M Bo ltac:(lia) ltac:(lia) Floor Sponge Front Create Dest high u At Init)as Keep.
destruct(receipt_field_value high u j dst Iw D)as(b & p & Bu & Read & ->).
rewrite(proj2(reached_keeps_key _ _ (proj1 block_output_name_checked) _ _ _ _ C receipt_keeps_block_name At)),Bo in Bu.
injection Bu as <-;unfold gas_cell in Read;unfold field_word in Keep;rewrite Keep in Read;injection Read as <-.
destruct high;rewrite frame_slot_offset by lia;lia.
Qed.
End Qz381e.

Module Qz381f.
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
Import Qz5 Qz3 Qz1 Qz40 Qz67 Qz18 Qz55 Qz56 Qz42 Qz378 Qz4f Qz2ef Qz50 Qz4a Qz154 Qz384 Qz629 Qz74 Qz150 Qz51 Qz159.

Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz81 Qze1 Qz1c7 Qz600 Qz62f Qz5ff Qz62d Qz5d5 Qz330 Qz1e.
Import Qzfe4 Qz631 Qz630 Qz628 Qz317.
Import Qzd4 Qz6f9 Qz6f8 Qzfe3 Qz42 Qz316 Qz323 Qz2e0.
Import alignment.
Import Qzfe5 Qzf7 Qzae5 Qze0 Qz2e9 Qzfc Qz55 Qz31e Qz477 Qz17b Qz17a.
Import Qzfe6 Qz382 Qz173 Qz5c0 Qz895.
Import Qz5fb Qz5fa Qz3b3 Qz2ac.
Import Qzfed Qz105e.
Import Qzfda Qz876 Qz6ad Qz8e6 Qz32a Qz6ac Qz16a Qz9d Qze1.
Import Qz318 Qz600 Qz3ad Qz31a Qz319 Qz5bd Qz2f2 Qz2db Qz5bf Qz3ac ProtectedGlobal Qz31b Qz333 Qz3ae Qz5be Qzfe8.
Import Qz106c Qz1608 Qz1069 Qz44e Qz17c Qz41a Qz44f Qz105d Qz105f Qz378.
Import Qz1059 Qz1609 Qze6 Qz4f5 Qzfe7 Qz1068 Qz160a Qz479 Qz60c Qz615 Qz50 Qz8c Qz9e Qz105a.

Import Qz54 Qz160b Qz3812 Qz3817 Qz161e Qz19bd.

Import Qz3818 Qz3816 Qz381c Qz381a Qz3819 Qz3815 Qz380a Qz380e Qz1623.


Import Qz381d Qz381e.
Theorem nonzero_scan_inputs {F}(s:state 64 F) bo arr out logs hp j:
mapped s ->has_word s(strlit "out")out ->gas_cell s out 16=panSem.Word logs ->
logs<>n2w 0 ->w2n heap_limit<=w2n(logs+n2w 8)%w ->
heap_ptr_at s hp ->w2n out+96<=w2n hp<=w2n heap_limit ->
receipt_sponge s out ->log_layout s logs(receipt_source sponge_frontier hp) ->
FLOOKUP(globals s)(strlit "bo")=Some(ValWord bo) ->
has_word s(strlit "index")(n2w j) ->gas_cell s bo 32=panSem.Word arr ->
w2n sponge_frontier<=w2n bo ->w2n bo+88<=w2n arr ->w2n arr+16*(j+1)+16<=w2n out ->
(forall a,log_packet_cells s out logs a ->forall n,List.In n[0;8;16;48] ->a<>(bo+n2w n)%w) ->
credit_keeps_logs s out logs ->
(forall p args,calls_here p (strlit "create_ether") args ->preserves_invocation receipt_prefix s (field_word bo arr) p (strlit "create_ether") args) ->
(forall en rv t,reached receipt_prefix s (function_body guestFn_encode_receipt)en ->
evaluate(function_body guestFn_encode_receipt,en)=(Some(panSem.Return rv),t) ->
FLOOKUP(globals t)(strlit "scratch_ptr")=FLOOKUP(globals en)(strlit "scratch_ptr") /\
forall a,w2n heap_limit<=w2n a ->memory t a=memory en a) /\
(forall z c,reached receipt_prefix s rows_site z ->has_word z(strlit "nl")c ->8*w2n c<dimword 64).
Proof.
intros M Out Slot Nz High H Fit Sponge Data Bo Id Cell Front Above Room Apart Credits Create.
assert(Floor:pointer_property(above_floor(w2n out+96))s)by(exists hp;auto).
assert(Top:pointer_property(above_floor(w2n hp))s)by(exists hp;split;[exact H|lia]).
pose proof(logs_binding_from_credits s bo out logs hp M Out Slot Top Bo Apart Credits)as Carry.
pose proof(slots_below_from_room s bo arr out j M Bo Id Cell Front Above Room Floor Sponge Create)as Slots.
split;[exact(published_log_scratch s out logs hp M (proj2 Sponge) Nz Data Carry)|
exact(published_log_count s out logs hp M (proj2 Sponge) Nz Data Carry Slots High)].
Qed.
End Qz381f.

Module Qz3820.
Import Qz1395.
Import Qzfe5 Qzed2 Qzc08 Qz10e4 Qz1321.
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
Import Qz1f09 Qz1ef9 Qz1f0a Qz1c09 Qz1c13 Qz1f38 Qz2125 Qz20f7 Qz22f5 Qz8d7 Qzd4 Qz3 Qz17c Qz1 Qz1eed Qz44f Qz1a9 Qz23 Qz18 Qz186f Qz185f Qz185e Qz1c53 Qz2ac Qz5d5 Qz1390 Qze1 Qz81 Qz11c8 Qz203d Qze3 Qz129b Qze97 Qzf0d Qz12ad Qz5 Qz670 Qz1e Qz159 Qz1c58.
Import Qz927 Qz8e9.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.


Import Qz30cf Qz1060 Qz3220 Qzf7 Qzcca Qz6ad Qz876 Qz32a Qz31f Qz105f Qzfe6 Qzc74 Qze2d Qzab6 Qz8e8 Qze2e Qz8e6 Qz8f Qze0.
Import Qz3662 Qz3660 Qzc0d Qz20d6 Qz21ab Qz129a Qz12ab Qz6a5 Qz233a Qz8f2 Qzd52 Qzdf7 Qz6ac Qz8b7 Qz182f Qz220d Qzc08 Qzd65 Qz8c5 Qz129d Qz129f Qzdf2 Qz4f Qz203d Qz1659 Qz337b Qz55 Qz1ef9 Qz2151 Qz54.
Import Qz1c12.
Import Qzc09.
Import Qz173 Qz17b Qz31e Qz105d Qz5be Qz7c1 Qz319 Qz2db Qzfda Qz4f9 Qz44a.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qz37dc Qz37dd Qz3504 Qz37de Qz37e1 Qz350c Qz37e0 Qz37e3 Qz37e2 Qzddd Qz4a Qz220e ReceiptHistoryRelocationStep ReceiptHistoryCoveredTransfer ReceiptHistoryCoveredDestroy Qz26b4 Qz26b2 Qz1eb6 Qzc54 Qz3ab Qz37e6 Qz32ef Qz1.
Local Abbreviation commit:=(function_body guestFn_modify_state_commit).
Local Abbreviation clear_storage:=(function_body guestFn_destroy_storage).
Local Abbreviation query:=(function_body guestFn_get_account_optional).

Import Qz37e7 Qz37e8 Qz37e9 Qz37ea Qz37eb Qz37ed Qz37ee Qz37ef Qz37f0 Qz37f1 Qz37f2 Qz37f3 Qz37f4 Qz37f5 Qz37f6 Qz37f7 Qz37f8 Qz37f9 Qz37fa.
Import Qz333 Qz50 Qz54 Qz51 Qz318 Qz160b Qz2e52 Qz2e50 Qz1949 Qz1058 Qzfed Qz2e44 Qz2e4b Qz2e4e Qz194f.
Import Qz1011 Qz41a Qz8c Qz2e42 Qz105a Qz164c Qz1608 Qzfe7 Qze0 Qz1623 Qz3ac.
Import Qz37fb Qz37fd Qz37fc.

Import Qz381f Qz106c Qz380e Qz380a Qz473 Qz1069 Qz1068 Qz3817 Qz381d Qz3818 Qz479 Qz31e.
Definition create_marker(p:prog 64):=match p with
|DecCall _ _ f _ _|panLang.Call _ f _=>bool_decide(f=strlit "create_ether")|_=>false end.
Definition early_effect f args:=before_effect f args && negb(is_allocator f).
Example create_walk:
forallb(excluded_entry create_marker late)(functions guestAst)=true /\
walk before_locals create_marker late (fun _=>false) credit_cut early_effect (fun _ _=>false) receipt_prefix=true.
Proof. vm_compute;split;reflexivity. Qed.
Example division_scratch:forallb(Qz17c.entry_ok(strlit "scratch_ptr")division_routines)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Section Before.
Variables (O:word 64->N->Prop)(ws:word 64)(item:table_instance).
Variables bs pl rows n bo arr tx log buf msg fence first:word 64.
Local Abbreviation Pk:=(cache_packet O ws item bs pl rows n bo arr tx log buf msg fence first).
Local Abbreviation Key:=(packet_key bs tx msg fence first).
Hypothesis Layout:packet_layout O ws item bs pl rows n bo arr tx log buf fence first.
Hypothesis Early:w2n sponge_frontier<=w2n ws.
Variables start caller:S.
Hypothesis M0:mapped start.
Hypothesis Base:base_addr start=n2w sourceBase.
Hypothesis Root:reached Qz1e.entry_call start message_continuation caller.
Hypothesis Scratch:keccak_scratch_layout caller sponge_state_address sponge_pad_address sponge_frontier.
Hypothesis Query:forall s key ret t,reached receipt_prefix caller query s ->Pk s ->has_word s(strlit "addr")key ->Key s key ->
evaluate(query,s)=(Some(panSem.Return ret),t) ->Pk t /\history_relocation_step log s t bs tx msg fence first.
Variables (be0 rcs skey fee:word 64)(j:N).
Local Abbreviation Before:=(before_inv O ws item bs pl rows n bo arr tx log buf msg fence first caller rcs j).
Hypothesis Free:free_regions O item bs arr tx msg(before_writes bo rcs j).
Hypothesis Facts:before_facts O bs bo tx log msg fence first caller be0 rcs skey fee j.
Hypothesis Writers:forall p u f args b ls rt key v t,account_writer f args=true ->calls_here p f args ->
reached receipt_prefix caller p u ->Qz81.entry_call u f args b ls rt ->Pk u ->Key u key ->
has_word(set_locals ls(dec_clock u))(strlit "addr")key ->
evaluate(b,set_locals ls(dec_clock u))=(Some(panSem.Return v),t) ->held u t.

Definition credit_live(u:S):=Before u /\held caller u.
Lemma credit_same (s t:S):memory_globals t=memory_globals s ->memaddrs t=memaddrs s ->be t=be s ->
(forall k,List.In k before_locals ->FLOOKUP(locals t)k=FLOOKUP(locals s)k) ->credit_live s ->credit_live t.
Proof.
intros G D B K (Inv&Held);split.
- exact(before_same O ws item bs pl rows n bo arr tx log buf msg fence first caller rcs j s t G D B K Inv).
- exact(held_data caller s t G Held).
Qed.
Lemma credit_live_effects p u f args b ls rt v t:early_effect f args=true ->calls_here p f args ->
reached receipt_prefix caller p u ->credit_live u ->Qz81.entry_call u f args b ls rt ->
evaluate(b,set_locals ls(dec_clock u))=(Some(panSem.Return v),t) ->credit_live(set_locals(locals u)t).
Proof.
intros Good Here At (Inv & Hk) Enter Run;unfold early_effect in Good;apply andb_true_iff in Good as(Good & No);split.
{ exact(before_effects O ws item bs pl rows n bo arr tx log buf msg fence first Layout Early start caller M0 Base Root Scratch Query be0 rcs skey fee j Free Facts
p u f args b ls rt v t Good Here At Inv Enter Run). }
refine(held_data caller t(set_locals(locals u)t)eq_refl(held_trans caller u t Hk _)).
pose proof(path_mapped _ _ _ _(path_mapped _ _ _ _ M0 Root)At)as M;unfold before_effect in Good.
destruct(carry_heap O ws item bs pl rows n bo arr tx log buf msg fence first _ caller u(proj1 Inv))as(hp & H & Al & Lim).
destruct(bool_decide(f=strlit "create_ether"))eqn:Create.
- destruct(sender_operand O ws item bs pl rows n bo arr tx log buf msg fence first start caller M0 Root be0 rcs skey fee j Facts p u f args b ls rt Create Good At Inv Enter)as(P & key & K & A).
assert(Writer:account_writer f args=true)by(unfold account_writer;rewrite Create;reflexivity).
exact(Writers p u f args b ls rt key v t Writer Here At Enter P K A Run).
- destruct(receipt_reader f)eqn:Reader.
{ destruct Enter as(vs & A & Look & Tick);rewrite(proj1 M)in Look.
exact(held_data u u t(receipt_read_env f Reader vs b ls rt Look(set_locals ls(dec_clock u))t _(proj1 M)Run)(held_refl u)). }
destruct(receipt_division f)eqn:Div.
{ unfold receipt_division in Div;apply bool_decide_spec in Div;subst f.
pose proof(excluded_body memory_store_site division_routines division_has_no_guest_stores u _ _ _ _ _ (proj1 M) Enter eq_refl)as Ex.
set(en:=set_locals ls(dec_clock u))in *;split.
- exact(run_keeps_key(strlit "scratch_ptr")division_routines division_scratch(b,en)(proj1 M)(allowed_callee(strlit "scratch_ptr")division_routines division_scratch u _ _ _ _ _ (proj1 M) Enter eq_refl)_ t Run).
- intros a _;refine(run_memory_cell b en a (proj1 M) _ (b,en)(reached_root _ _)(checked_callee u _ _ _ _ _ (proj1 M) Enter) _ t Run).
split;intros;exfalso;match goal with R:reached b en ?q ?st |- _=>
pose proof(excluded_reach _ _ division_has_no_guest_stores b en q st (proj1 M) Ex R)as Bad;discriminate Bad end. }

change(is_allocator f=true)in Good;rewrite Good in No;discriminate.
Qed.
Theorem credit_sites cut:Pk caller ->evaluate(receipt_prefix,caller)=(None,cut) ->
forall q u,reached receipt_prefix caller q u ->create_marker q=true ->credit_live u /\credit_cut q=true.
Proof.
intros P Run q u At0 Mark0.
destruct create_walk as(Closed & Walk).
refine(walk_sound before_locals create_marker late (fun _=>false) credit_cut early_effect(fun _ _=>false)
receipt_prefix caller credit_live (fun q u=>credit_live u /\credit_cut q=true)
(proj1(path_mapped _ _ _ _ M0 Root))Closed credit_same _ credit_live_effects _ _ receipt_prefix Walk caller q u
(reached_root _ _)(none_unstopped _ _ _ Run)
(conj(before_start O ws item bs pl rows n bo arr tx log buf msg fence first caller rcs j P)(held_refl caller))At0 Mark0).
- intros p s t Bad;discriminate Bad.
- intros p u0 f args b ls rt v z Bad;discriminate Bad.
- intros p s Cut At Calm Inv q0 t0 In0 Mark;pose proof Cut as Cut0.
pose proof(path_mapped _ _ _ _(path_mapped _ _ _ _ M0 Root)At)as M.
assert(Shape:exists k f0 args0,p=panLang.Call k f0 args0)by(destruct p;try discriminate Cut;do 3 eexists;reflexivity).
destruct Shape as(k & f0 & args0 & ->).
destruct k as[[[?|][?|]]|];try discriminate Cut;cbn[credit_cut]in Cut;apply andb_true_iff in Cut as(Name0 & Good).
assert(Here:q0=panLang.Call(Some(None,None))f0 args0 /\t0=s).
{ destruct(reach_first _ _ _ _ In0)as[(E & F)|(x & w & Edge & Next)];[auto|exfalso].
inversion Edge;subst.
match goal with E:Qz81.entry_call _ _ _ _ _ _ |- _=>
pose proof(excluded_body create_marker late Closed _ _ _ _ _ _(proj1 M)E ltac:(apply bool_decide_spec in Name0;subst f0;vm_compute;reflexivity))as Quiet end.
pose proof(excluded_reach _ _ Closed _ _ _ _ (proj1 M:code(set_locals _(dec_clock s))=guest_table)Quiet Next);congruence. }

destruct Here as(-> & ->);exact(conj Inv Cut0).
Qed.

Definition credit_address a:=steady O bs log(before_writes bo rcs j)a \/held_word caller a.
Lemma credit_value u a:credit_live u ->credit_address a ->memory u a=memory caller a.
Proof.
intros ((C & _) & Hk)[Steady|Hi].
- exact(proj2(proj2 C)a Steady).
- exact(proj2 Hk a Hi).
Qed.

Lemma credit_memory cut:Pk caller ->evaluate(receipt_prefix,caller)=(None,cut) ->
forall p args,calls_here p(strlit "create_ether")args ->
forall a,credit_address a ->forall u b ls rt r t,reached receipt_prefix caller p u ->
Qz81.entry_call u(strlit "create_ether")args b ls rt ->
evaluate(b,set_locals ls(dec_clock u))=(r,t) ->finish_or_error r ->memory t a=memory u a.
Proof.
intros P Run p args Here a Addr u b ls rt r t At Enter E Finish.
assert(Mark:create_marker p=true)by(destruct p;cbn[calls_here]in Here;try contradiction;destruct Here as[-> ->];reflexivity).
destruct(credit_sites cut P Run p u At Mark)as(Inv & Cut).
assert(Effect:early_effect(strlit "create_ether")args=true).
{ destruct p;try discriminate Cut;destruct Here as[-> ->].
match type of Cut with credit_cut(panLang.Call ?k _ _)=_=>destruct k as[[[?|][?|]]|];try discriminate Cut end.
change(true && sender_args args=true)in Cut;cbn in Cut.
change(sender_args args && true=true);rewrite Cut;reflexivity. }
destruct r as [[| | | |rv|tag err|ev]|];try contradiction.
- pose proof(credit_live_effects p u(strlit "create_ether")args b ls rt rv t Effect Here At Inv Enter E)as After.
exact(eq_trans(credit_value _ a After Addr)(eq_sym(credit_value _ a Inv Addr))).
- change(tag=strlit "EvmErr")in Finish;subst tag.
destruct checked_receipt_family as(Closed & Roots).
pose proof(proj1(path_mapped _ _ _ _(path_mapped _ _ _ _ M0 Root)At))as Cu.
pose proof(excluded_body _ _ Closed u(strlit "create_ether")args b ls rt Cu Enter eq_refl)as Good.
exfalso;exact(closed_exception_free _ _ Closed (b,set_locals ls(dec_clock u)) Cu Good err t E).
Qed.

Theorem credit_frames cut out logs:Pk caller ->evaluate(receipt_prefix,caller)=(None,cut) ->
(forall a,log_packet_cells caller out logs a ->credit_address a) ->
credit_keeps_logs caller out logs /\
forall p args,calls_here p(strlit "create_ether")args ->
preserves_invocation receipt_prefix caller (field_word bo rcs) p(strlit "create_ether")args.
Proof.
intros P Run Cells;split.
- intros p args _ Here a In u b ls rt r t At Same Enter E Finish.
unfold cell_same in *;rewrite (credit_memory cut P Run p args Here a (Cells a In) u b ls rt r t At Enter E Finish);exact Same.
- intros p args Here u b ls rt r t At Same Enter E Finish.
destruct Facts as(_ & _ & _ & _ & (_ & Steady) & _).
unfold field_word in *;rewrite (credit_memory cut P Run p args Here _ (or_introl Steady) u b ls rt r t At Enter E Finish);exact Same.
Qed.

(* The same address classification also separates all four counter stores. *)
Theorem credit_scan cut out logs hp:Pk caller ->evaluate(receipt_prefix,caller)=(None,cut) ->
has_word caller(strlit "out")out ->gas_cell caller out 16=panSem.Word logs ->
logs<>n2w 0 ->w2n heap_limit<=w2n(logs+n2w 8)%w ->
heap_ptr_at caller hp ->w2n out+96<=w2n hp<=w2n heap_limit ->
receipt_sponge caller out ->log_layout caller logs(receipt_source sponge_frontier hp) ->
w2n sponge_frontier<=w2n bo ->w2n bo+88<=w2n rcs ->w2n rcs+16*(j+1)+16<=w2n out ->
(forall a,log_packet_cells caller out logs a ->credit_address a) ->
(forall en rv t,reached receipt_prefix caller(function_body guestFn_encode_receipt)en ->
evaluate(function_body guestFn_encode_receipt,en)=(Some(panSem.Return rv),t) ->held en t) /\
(forall z c,reached receipt_prefix caller receipt_rows z ->has_word z(strlit "nl")c ->8*w2n c<dimword 64).
Proof.
intros P Run Out Slot Nz High H Fit Sponge Data Front Above Room Cells.
destruct(credit_frames cut out logs P Run Cells)as(Logs & Field).
destruct Facts as(Bo & _ & _ & Id & (Cell & _) & _).
assert(Apart:forall a,log_packet_cells caller out logs a ->forall i,List.In i[0;8;16;48] ->a<>(bo+n2w i)%w).
{ intros a In i I Eq;subst a;destruct(Cells _ In)as[(_ & Off)|(Hi & _)].
- assert(W:before_writes bo rcs j(bo+n2w i)%w 8)by(split;[reflexivity|left;exists i;auto]).
specialize(Off _ _ W);lia.
- assert(i<=48)by(destruct I as[<-|[<-|[<-|[<-|[]]]]];lia).
rewrite frame_slot_offset in Hi by(pose proof(w2n_lt hp);lia);lia. }
destruct(nonzero_scan_inputs caller bo rcs out logs hp j (path_mapped _ _ _ _ M0 Root)
Out Slot Nz High H Fit Sponge Data Bo Id Cell Front Above Room Apart Logs Field)as(Encoder & Count).
split;[|exact Count];intros en rv t At E;destruct(Encoder en rv t At E)as(K & Keep).
split;[exact K|intros a (Hi & _);exact(Keep a Hi)].
Qed.
End Before.

Definition credit_publication O bs log bo rcs j (caller:S) out (del:word 64):=del<>n2w 0 ->
exists logs hp,gas_cell caller out 16=panSem.Word logs /\
logs<>n2w 0 /\w2n heap_limit<=w2n(logs+n2w 8)%w /\
heap_ptr_at caller hp /\w2n out+96<=w2n hp<=w2n heap_limit /\
log_layout caller logs(receipt_source sponge_frontier hp) /\
w2n sponge_frontier<=w2n bo /\w2n bo+88<=w2n rcs /\w2n rcs+16*(j+1)+16<=w2n out /\
forall a,log_packet_cells caller out logs a ->credit_address O bs bo log caller rcs j a.
End Qz3820.

Module Qz3821.
Import Qz1395.
Import Qzfe5 Qzed2 Qzc08 Qz10e4 Qz1321.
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
Import Qz1f09 Qz1ef9 Qz1f0a Qz1c09 Qz1c13 Qz1f38 Qz2125 Qz20f7 Qz22f5 Qz8d7 Qzd4 Qz3 Qz17c Qz1 Qz1eed Qz44f Qz1a9 Qz23 Qz18 Qz186f Qz185f Qz185e Qz1c53 Qz2ac Qz5d5 Qz1390 Qze1 Qz81 Qz11c8 Qz203d Qze3 Qz129b Qze97 Qzf0d Qz12ad Qz5 Qz670 Qz1e Qz159 Qz1c58.
Import Qz927 Qz8e9.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.


Import Qz30cf Qz1060 Qz3220 Qzf7 Qzcca Qz6ad Qz876 Qz32a Qz31f Qz105f Qzfe6 Qzc74 Qze2d Qzab6 Qz8e8 Qze2e Qz8e6 Qz8f Qze0.
Import Qz3662 Qz3660 Qzc0d Qz20d6 Qz21ab Qz129a Qz12ab Qz6a5 Qz233a Qz8f2 Qzd52 Qzdf7 Qz6ac Qz8b7 Qz182f Qz220d Qzc08 Qzd65 Qz8c5 Qz129d Qz129f Qzdf2 Qz4f Qz203d Qz1659 Qz337b Qz55 Qz1ef9 Qz2151 Qz54.
Import Qz1c12.
Import Qzc09.
Import Qz173 Qz17b Qz31e Qz105d Qz5be Qz7c1 Qz319 Qz2db Qzfda Qz4f9 Qz44a.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qz37dc Qz37dd Qz3504 Qz37de Qz37e1 Qz350c Qz37e0 Qz37e3 Qz37e2 Qzddd Qz4a Qz220e ReceiptHistoryRelocationStep ReceiptHistoryCoveredTransfer ReceiptHistoryCoveredDestroy Qz26b4 Qz26b2 Qz1eb6 Qzc54 Qz3ab Qz37e6 Qz32ef Qz1.
Local Abbreviation commit:=(function_body guestFn_modify_state_commit).
Local Abbreviation clear_storage:=(function_body guestFn_destroy_storage).
Local Abbreviation query:=(function_body guestFn_get_account_optional).

Import Qz37e7 Qz37e8 Qz37e9 Qz37ea Qz37eb Qz37ed Qz37ee Qz37ef Qz37f0 Qz37f1 Qz37f2 Qz37f3 Qz37f4 Qz37f5 Qz37f6 Qz37f7 Qz37f8 Qz37f9 Qz37fa.
Import Qz333 Qz50 Qz54 Qz51 Qz318 Qz160b Qz2e52 Qz2e50 Qz1949 Qz1058 Qzfed Qz2e44 Qz2e4b Qz2e4e Qz194f.
Import Qz1011 Qz41a Qz8c Qz2e42 Qz105a Qz164c Qz1608 Qzfe7 Qze0 Qz1623 Qz3ac.
Import Qz37fb Qz37ff Qz37fd Qz37fc.
(* Held scratch from the return of the message to the start of the row stage. *)
Definition encoder_keeps_scratch(caller:S)(del:word 64):=del<>n2w 0 ->forall en rv t,
reached receipt_prefix caller(function_body guestFn_encode_receipt)en ->
evaluate(function_body guestFn_encode_receipt,en)=(Some(panSem.Return rv),t) ->held en t.
Definition log_count_small(caller:S)(del:word 64):=del<>n2w 0 ->forall z c,
reached receipt_prefix caller receipt_rows z ->has_word z(strlit "nl")c ->8*w2n c<dimword 64.
Example division_scratch:forallb(Qz17c.entry_ok(strlit "scratch_ptr")division_routines)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Section Before.
Variables (O:word 64->N->Prop)(ws:word 64)(item:table_instance).
Variables bs pl rows n bo arr tx log buf msg fence first:word 64.
Local Abbreviation Pk:=(cache_packet O ws item bs pl rows n bo arr tx log buf msg fence first).
Local Abbreviation Key:=(packet_key bs tx msg fence first).
Hypothesis Layout:packet_layout O ws item bs pl rows n bo arr tx log buf fence first.
Hypothesis Early:w2n sponge_frontier<=w2n ws.
Variables start caller:S.
Hypothesis M0:mapped start.
Hypothesis Base:base_addr start=n2w sourceBase.
Hypothesis Root:reached Qz1e.entry_call start message_continuation caller.
Hypothesis Scratch:keccak_scratch_layout caller sponge_state_address sponge_pad_address sponge_frontier.
Hypothesis Query:forall s key ret t,reached receipt_prefix caller query s ->Pk s ->has_word s(strlit "addr")key ->Key s key ->
evaluate(query,s)=(Some(panSem.Return ret),t) ->Pk t /\history_relocation_step log s t bs tx msg fence first.
Variables (be0 rcs skey fee:word 64)(j:N).
Local Abbreviation Before:=(before_inv O ws item bs pl rows n bo arr tx log buf msg fence first caller rcs j).
Hypothesis Free:free_regions O item bs arr tx msg(before_writes bo rcs j).
Hypothesis Facts:before_facts O bs bo tx log msg fence first caller be0 rcs skey fee j.
Hypothesis Writers:forall p u f args b ls rt key v t,account_writer f args=true ->calls_here p f args ->
reached receipt_prefix caller p u ->Qz81.entry_call u f args b ls rt ->Pk u ->Key u key ->
has_word(set_locals ls(dec_clock u))(strlit "addr")key ->
evaluate(b,set_locals ls(dec_clock u))=(Some(panSem.Return v),t) ->held u t.
Hypothesis Encoder:forall en rv t,reached receipt_prefix caller(function_body guestFn_encode_receipt)en ->
evaluate(function_body guestFn_encode_receipt,en)=(Some(panSem.Return rv),t) ->held en t.
Definition both(u:S):=Before u /\held caller u.
Lemma owned_below (u:S) b len:Pk u ->O b len ->w2n b+len<=w2n heap_limit.
Proof.
intros(_ & (hp & r1 & r2 & r3 & Ptr & Al & Lim & Rest) & _) I.
decompose[and]Rest;match goal with X:forall b0 len0,O b0 len0 ->_ |- _=>pose proof(X b len I) end;lia.
Qed.
Lemma both_leaves p s t:before_leaf p=true ->reached receipt_prefix caller p s ->both s ->evaluate(p,s)=(None,t) ->both t.
Proof.
intros Leaf At (Inv & Hk) Run;split.
- exact(before_leaves O ws item bs pl rows n bo arr tx log buf msg fence first Layout Early start caller M0 Root be0 rcs skey fee j Free Facts p s t Leaf At Inv Run).
- assert(Shape:exists a e,p=panLang.Store a e)by(destruct p;try discriminate Leaf;do 2 eexists;reflexivity);destruct Shape as(a & e & ->).
destruct(before_store O ws item bs pl rows n bo arr tx log buf msg fence first start caller M0 Root be0 rcs skey fee j Facts a e s t Leaf At Inv Run)as(dst & w & Ea & Ev & Reg).
destruct(Free dst 8 Reg)as((B & L & Ob & Lo & Hi) & _).
pose proof(owned_below s B L(proj1(proj1 Inv))Ob)as Cap.
refine(held_trans caller s t Hk(conj(f_equal(fun g=>FLOOKUP g(strlit "scratch_ptr"))(proj2(store_keeps_bindings _ _ _ _ Run)))_)).
intros x (High & _);refine(proj2(proj2(stored_word s t a e dst w Ea Ev Run))x _);intro E;subst x;lia.
Qed.
Lemma both_effects p u f args b ls rt v t:before_effect f args=true ->calls_here p f args ->
reached receipt_prefix caller p u ->both u ->Qz81.entry_call u f args b ls rt ->
evaluate(b,set_locals ls(dec_clock u))=(Some(panSem.Return v),t) ->both(set_locals(locals u)t).
Proof.
intros Good Here At (Inv & Hk) Enter Run;split.
{ exact(before_effects O ws item bs pl rows n bo arr tx log buf msg fence first Layout Early start caller M0 Base Root Scratch Query be0 rcs skey fee j Free Facts
p u f args b ls rt v t Good Here At Inv Enter Run). }
refine(held_data caller t(set_locals(locals u)t)eq_refl(held_trans caller u t Hk _)).
pose proof(path_mapped _ _ _ _(path_mapped _ _ _ _ M0 Root)At)as M;unfold before_effect in Good.
destruct(carry_heap O ws item bs pl rows n bo arr tx log buf msg fence first _ caller u(proj1 Inv))as(hp & H & Al & Lim).
destruct(bool_decide(f=strlit "create_ether"))eqn:Create.
- destruct(sender_operand O ws item bs pl rows n bo arr tx log buf msg fence first start caller M0 Root be0 rcs skey fee j Facts p u f args b ls rt Create Good At Inv Enter)as(P & key & K & A).
assert(Writer:account_writer f args=true)by(unfold account_writer;rewrite Create;reflexivity).
exact(Writers p u f args b ls rt key v t Writer Here At Enter P K A Run).
- destruct(receipt_reader f)eqn:Reader.
{ destruct Enter as(vs & A & Look & Tick);rewrite(proj1 M)in Look.
exact(held_data u u t(receipt_read_env f Reader vs b ls rt Look(set_locals ls(dec_clock u))t _(proj1 M)Run)(held_refl u)). }
destruct(receipt_division f)eqn:Div.
{ unfold receipt_division in Div;apply bool_decide_spec in Div;subst f.
pose proof(excluded_body memory_store_site division_routines division_has_no_guest_stores u _ _ _ _ _ (proj1 M) Enter eq_refl)as Ex.
set(en:=set_locals ls(dec_clock u))in *;split.
- exact(run_keeps_key(strlit "scratch_ptr")division_routines division_scratch(b,en)(proj1 M)(allowed_callee(strlit "scratch_ptr")division_routines division_scratch u _ _ _ _ _ (proj1 M) Enter eq_refl)_ t Run).
- intros a _;refine(run_memory_cell b en a (proj1 M) _ (b,en)(reached_root _ _)(checked_callee u _ _ _ _ _ (proj1 M) Enter) _ t Run).
split;intros;exfalso;match goal with R:reached b en ?q ?st |- _=>
pose proof(excluded_reach _ _ division_has_no_guest_stores b en q st (proj1 M) Ex R)as Bad;discriminate Bad end. }
change(is_allocator f=true)in Good;unfold is_allocator in Good;apply orb_true_iff in Good as[G|G];apply bool_decide_spec in G;subst f.
+ split;[exact(list_call_pointer u t(strlit "lst_new")args b ls rt v(proj1 M)eq_refl Enter Run)|intros a (High & _)].
assert(Fn:FLOOKUP guest_table(strlit "lst_new")=Some([(strlit "esz",One);(strlit "cap",One)],(function_body guestFn_lst_new,One)))by(vm_compute;reflexivity).
destruct Enter as(vs & _ & Look & _);pose proof(mapped_body u _ _ _ _ _ _ _ _(proj1 M)Fn Look)as ->.
exact(list_keeps_scratch(set_locals ls(dec_clock u))t hp v a(proj1 M)H Lim Run High).
+ assert(Fn:FLOOKUP guest_table(strlit "encode_receipt")=Some([(strlit "tx_type",One);(strlit "succeeded",One);(strlit "cumulative_gas",One);(strlit "logs",One)],(function_body guestFn_encode_receipt,Comb[One;One])))by(vm_compute;reflexivity).
assert(Eb:b=function_body guestFn_encode_receipt)by(destruct Enter as(vs & _ & Look & _);exact(mapped_body u _ _ _ _ _ _ _ _(proj1 M)Fn Look));subst b.
refine(held_entry u ls t(Encoder _ v t _ Run)).
eapply reached_child;[exact At|];destruct p;cbn[Qz31e.calls_here]in Here;try contradiction;destruct Here as[-> ->];
first[eapply called_run;exact Enter|eapply bound_run;exact Enter].
Qed.
Theorem before_exit_held cut:Pk caller ->evaluate(receipt_prefix,caller)=(None,cut) ->
exists z t,caller_path raw_loop_parent receipt_rows z receipt_prefix caller /\both z /\evaluate(receipt_rows,z)=(None,t) /\
memory_globals cut=memory_globals t /\memaddrs cut=memaddrs t /\be cut=be t.
Proof.
intros P Run.
refine(spine_sound before_locals before_leaf raw_loop_parent before_effect receipt_prefix caller both
_ both_leaves both_effects receipt_prefix receipt_rows(proj1(proj2(proj2 before_checks)))caller cut(reached_root _ _)(conj _(held_refl caller))Run).
- intros s t D Dm B Lo (Inv & Hk);split;[|exact(held_data caller s t D Hk)].
exact(before_same O ws item bs pl rows n bo arr tx log buf msg fence first caller rcs j s t D Dm B Lo Inv).
- exact(before_start O ws item bs pl rows n bo arr tx log buf msg fence first caller rcs j P).
Qed.
End Before.
End Qz3821.

Module Qz3822.
Import Qz3820.
Import Qz1395.
Import Qzfe5 Qzed2 Qzc08 Qz10e4 Qz1321.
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
Import Qz1f09 Qz1ef9 Qz1f0a Qz1c09 Qz1c13 Qz1f38 Qz2125 Qz20f7 Qz22f5 Qz8d7 Qzd4 Qz3 Qz17c Qz1 Qz1eed Qz44f Qz1a9 Qz23 Qz18 Qz186f Qz185f Qz185e Qz1c53 Qz2ac Qz5d5 Qz1390 Qze1 Qz81 Qz11c8 Qz203d Qze3 Qz129b Qze97 Qzf0d Qz12ad Qz5 Qz670 Qz1e Qz159 Qz1c58.
Import Qz927 Qz8e9.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.


Import Qz30cf Qz1060 Qz3220 Qzf7 Qzcca Qz6ad Qz876 Qz32a Qz31f Qz105f Qzfe6 Qzc74 Qze2d Qzab6 Qz8e8 Qze2e Qz8e6 Qz8f Qze0.
Import Qz3662 Qz3660 Qzc0d Qz20d6 Qz21ab Qz129a Qz12ab Qz6a5 Qz233a Qz8f2 Qzd52 Qzdf7 Qz6ac Qz8b7 Qz182f Qz220d Qzc08 Qzd65 Qz8c5 Qz129d Qz129f Qzdf2 Qz4f Qz203d Qz1659 Qz337b Qz55 Qz1ef9 Qz2151 Qz54.
Import Qz1c12.
Import Qzc09.
Import Qz318 Qz4f9 Qz44a Qz2e50.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qz37dc Qz37dd Qz3504 Qz37de Qz37e1 Qz350c Qz37e0 Qz37e3 Qz37e2 Qzddd Qz4a Qz220e ReceiptHistoryRelocationStep ReceiptHistoryCoveredTransfer ReceiptHistoryCoveredDestroy Qz26b4 Qz26b2 Qz1eb6 Qzc54 Qz3ab Qz37e6 Qz32ef Qz1.
Local Abbreviation commit:=(function_body guestFn_modify_state_commit).
Local Abbreviation clear_storage:=(function_body guestFn_destroy_storage).
Local Abbreviation query:=(function_body guestFn_get_account_optional).

Import Qz37e7 Qz37e8 Qz37e9 Qz37ea Qz37eb Qz37ed Qz37ee Qz37ef Qz37f0 Qz37f1 Qz37f2 Qz37f3 Qz37f4 Qz37f5 Qz37f6 Qz37f7 Qz37f8 Qz37f9 Qz37fa Qz37fb Qz37ff Qz37fd Qz3821 Qz3800.
Import Qz1c Qz1949.
Import Qz41a Qz8b8 Qz3668 Qze0 Qz1623.

(* The row loop compares its counter with the count, so the count is a word. *)
Lemma rows_count_word (z t:S):evaluate(receipt_rows,z)=(None,t) ->exists c,has_word z(strlit "nl")c.
Proof.
intro Run;destruct(seq_done _ _ _ _ Run)as(u & Loop & _);unfold raw_log_loop in Loop.
rewrite evaluate_eqn in Loop;cbn[evaluate_body]in Loop.
destruct(eval z(Cmp asm.Less(Var Local(strlit "i"))(Var Local(strlit "nl"))))as[g|]eqn:G;[|discriminate Loop].
clear Loop;cbn[eval lookup_kvar]in G.
destruct(FLOOKUP(locals z)(strlit "i"))as[[[a]| |]|];try discriminate G;
destruct(FLOOKUP(locals z)(strlit "nl"))as[[[c]| |]|]eqn:N;try discriminate G.
exists c;exact N.
Qed.
Section Exit.
Variables (O:word 64->N->Prop)(ws:word 64)(item:table_instance).
Variables bs pl rows n bo arr tx log buf msg fence first:word 64.
Local Abbreviation Pk:=(cache_packet O ws item bs pl rows n bo arr tx log buf msg fence first).
Local Abbreviation Key:=(packet_key bs tx msg fence first).
Variables (be0 rcs skey fee:word 64)(j:N)(raw rd stb sd:word 64)(rn rc sn sc:N)(out del:word 64).
(* Where the receipt prefix writes and which caller words it reads.  All
   premises speak about the caller state only. *)
Definition prefix_storage (caller:S):=
keccak_scratch_layout caller sponge_state_address sponge_pad_address sponge_frontier /\
free_regions O item bs arr tx msg(prefix_writes bo rcs j raw rd stb sd rc sc) /\
before_facts O bs bo tx log msg fence first caller be0 rcs skey fee j /\
rows_facts O bs bo log caller rcs j raw rd stb sd rn rc sn sc /\
scan_facts O bs tx log msg fence first caller(prefix_writes bo rcs j raw rd stb sd rc sc)out del /\
(* Only needed when the deletion scan runs. *)
credit_publication O bs log bo rcs j caller out del.

Section Run.
Hypothesis Layout:packet_layout O ws item bs pl rows n bo arr tx log buf fence first.
Hypothesis Early:w2n sponge_frontier<=w2n ws.
Variables start caller cut:S.
Hypothesis M0:mapped start.
Hypothesis Base:base_addr start=n2w sourceBase.
Hypothesis Root:reached Qz1e.entry_call start message_continuation caller.
Hypothesis Query:forall s key ret t,reached receipt_prefix caller query s ->Pk s ->has_word s(strlit "addr")key ->Key s key ->
evaluate(query,s)=(Some(panSem.Return ret),t) ->Pk t /\history_relocation_step log s t bs tx msg fence first.
(* The account writers keep scratch above the caller's allocation mark. *)
Definition writers_hold:=forall p u f args b ls rt key v t,account_writer f args=true ->Qz31e.calls_here p f args ->
reached receipt_prefix caller p u ->Qz81.entry_call u f args b ls rt ->Pk u ->Key u key ->
has_word(set_locals ls(dec_clock u))(strlit "addr")key ->
evaluate(b,set_locals ls(dec_clock u))=(Some(panSem.Return v),t) ->held u t.
Hypothesis Writers:writers_hold.
Hypothesis Storage:prefix_storage caller.
Hypothesis P:Pk caller.
Hypothesis Run:evaluate(receipt_prefix,caller)=(None,cut).
Local Abbreviation W:=(prefix_writes bo rcs j raw rd stb sd rc sc).
Local Abbreviation Ok:=(writer_ok O ws item bs pl rows n bo arr tx log buf msg fence first).
Lemma early_free:free_regions O item bs arr tx msg(before_writes bo rcs j).
Proof. intros b len I;exact(proj1(proj2 Storage)b len(or_introl I)). Qed.
Lemma published_scan:encoder_keeps_scratch caller del /\log_count_small caller del.
Proof.
destruct Storage as(Scr & _ & Early0 & _ & (Out & _) & Pub).
assert(Both:del<>n2w 0 ->
(forall en rv t,reached receipt_prefix caller(function_body guestFn_encode_receipt)en ->
evaluate(function_body guestFn_encode_receipt,en)=(Some(panSem.Return rv),t) ->held en t) /\
(forall z c,reached receipt_prefix caller receipt_rows z ->has_word z(strlit "nl")c ->8*w2n c<dimword 64)).
{ intro Nz;destruct(Pub Nz)as(logs & hp & Slot & Nonzero & High & H & Fit & Data & Front & Above & Room & Cells).
assert(LowOut:w2n sponge_frontier<=w2n out)by lia.
exact(credit_scan O ws item bs pl rows n bo arr tx log buf msg fence first Layout Early start caller M0 Base Root Scr Query
be0 rcs skey fee j early_free Early0 Writers cut out logs hp P Run Out Slot Nonzero High H Fit (conj LowOut Scr) Data Front Above Room Cells). }
split;intro Nz;[exact(proj1(Both Nz))|exact(proj2(Both Nz))].
Qed.
Lemma early_exit:exists z t,caller_path raw_loop_parent receipt_rows z receipt_prefix caller /\
before_inv O ws item bs pl rows n bo arr tx log buf msg fence first caller rcs j z /\(del<>n2w 0 ->held caller z) /\
evaluate(receipt_rows,z)=(None,t) /\memory_globals cut=memory_globals t /\memaddrs cut=memaddrs t /\be cut=be t.
Proof.
destruct(decide(del=n2w 0))as[Zero|Nz].
- destruct(before_exit O ws item bs pl rows n bo arr tx log buf msg fence first Layout Early start caller M0 Base Root(proj1 Storage)Query be0 rcs skey fee j
early_free(proj1(proj2(proj2 Storage)))cut P Run)as(z & t & Path & Inv & Rest).
exists z,t;exact(conj Path(conj Inv(conj(fun Nz=>False_ind _(Nz Zero))Rest))).
- pose proof(proj1 published_scan)as Enc;destruct Storage as(Scr & _ & Early0 & _).
destruct(before_exit_held O ws item bs pl rows n bo arr tx log buf msg fence first Layout Early start caller M0 Base Root Scr Query be0 rcs skey fee j
early_free Early0 Writers(Enc Nz)cut P Run)as(z & t & Path & (Inv & Hz) & Rest).
exists z,t;exact(conj Path(conj Inv(conj(fun _=>Hz)Rest))).
Qed.
Lemma rows_state z t:before_inv O ws item bs pl rows n bo arr tx log buf msg fence first caller rcs j z ->(del<>n2w 0 ->held caller z) ->
reached receipt_prefix caller receipt_rows z ->evaluate(receipt_rows,z)=(None,t) ->
(exists c,scan_inv O ws item bs pl rows n bo arr tx log buf msg fence first caller W del c /\
memory_globals t=memory_globals c /\memaddrs t=memaddrs c /\be t=be c) /\
forall q u,reached receipt_rows z q u ->writer_site q=true ->Ok q u.
Proof.
intros Inv Hz At Tail;pose proof(proj2 published_scan)as Small;destruct Storage as(_ & Free & Early0 & Rows & Scan & _).
pose proof(path_mapped _ _ _ _ M0 Root)as Mc.
destruct(rows_exit O ws item bs pl rows n bo arr tx log buf msg fence first Layout Early caller Mc(proj1 Early0)rcs j raw rd stb sd rn rc sn sc Free Rows z t Inv At Tail)
as(w & u & Atw & C & Out & Last & D1 & D2 & D3 & Sites & Keep).
assert(Cw:scan_carry O ws item bs pl rows n bo arr tx log buf msg fence first caller W del w).
{ split;[exact C|intro Nz;refine(held_trans caller z w(Hz Nz)_)].
destruct(rows_count_word z t Tail)as(cnt & Cnt);exact(Keep cnt Cnt(Small Nz z cnt At Cnt)). }
destruct(scan_exit O ws item bs pl rows n bo arr tx log buf msg fence first Layout start caller M0 Base Root Query W out del Writers Scan w u Atw Cw Out Last)
as((c & Inv1 & E1 & E2 & E3) & Good).
split;[exists c;split;[exact Inv1|split;[exact(eq_trans D1 E1)|split;[exact(eq_trans D2 E2)|exact(eq_trans D3 E3)]]]|].
intros q y Aty Mark;exact(Good q y(Sites q y Aty Mark)Mark).
Qed.
(* Normal exit: the packet, every caller key, and every owned word after the
   journal and the key buffer that the prefix does not write. *)
Theorem prefix_exit:carry O ws item bs pl rows n bo arr tx log buf msg fence first W caller cut.
Proof.
destruct early_exit as(z & t & Path & Inv & Hz & Tail & D1 & D2 & D3).
destruct(rows_state z t Inv Hz(cut_path_reaches _ _ _ _ _ Path)Tail)as((c & ((C & _) & _) & E1 & E2 & E3) & _).
exact(carry_data O ws item bs pl rows n bo arr tx log buf msg fence first W caller c cut(eq_trans D1 E1)(eq_trans D2 E2)(eq_trans D3 E3)C).
Qed.
Theorem prefix_writers:forall q u,reached receipt_prefix caller q u ->writer_site q=true ->Ok q u.
Proof.
refine(before_sites O ws item bs pl rows n bo arr tx log buf msg fence first Layout Early start caller M0 Base Root(proj1 Storage)Query be0 rcs skey fee j
early_free(proj1(proj2(proj2 Storage)))cut P Run _).
intros z At Inv _.
destruct early_exit as(z1 & t & Path & Inv1 & Hz1 & Tail & _).
enough(Eq:z=z1)by(rewrite Eq;exact(proj2(rows_state z1 t Inv1 Hz1(cut_path_reaches _ _ _ _ _ Path)Tail))).
destruct before_checks as(_ & _ & _ & (Closed & Where & A & B) & _).
pose proof(proj1(path_mapped _ _ _ _ M0 Root))as Cc.
destruct(Qz2e4e.enclosing_on_spine_sound raw_loop_parent raw_loop_parent late Closed _ _ Where caller z receipt_rows Cc At eq_refl)as(v & Pv & Inside).
destruct(path_same _ _ _ _ _ _ _ Path Pv)as(_ & <-).
pose proof(path_code _ _ Cc _ _(cut_path_reaches _ _ _ _ _ Path))as Cv.
destruct(reach_first _ _ _ _ Inside)as[(_ & E)|(p & w & Edge & Next)];[exact(eq_sym E)||exact E|exfalso].
pose proof(child_code _ _ _ _ Cv Edge)as Cw;inversion Edge;subst.
- pose proof(excluded_reach _ _ Closed _ _ _ _ Cw A Next)as X;discriminate X.
- pose proof(excluded_reach _ _ Closed _ _ _ _ Cw B Next)as X;discriminate X.
Qed.
Theorem prefix_entries:writer_entries O ws item bs pl rows n bo arr tx log buf msg fence first caller.
Proof.
intros p u f args b ls rt Name Here At Enter.
assert(Mark:writer_site p=true)by(destruct p;cbn[Qz31e.calls_here]in Here;try contradiction;destruct Here as[-> ->];exact Name).
destruct(prefix_writers p u At Mark)as(Pu & Good);exact(conj Pu(Good f args b ls rt Name Here Enter)).
Qed.
End Run.

(* The same facts with the certified lookup exit and the usual clock cut. *)
Section Closed.
Variables (input:Basic.InputBlob)(ctxt:list (stcname * struct_info))(s0:S)(k lower:N)(caller cut:S).
Let start:=set_clock k s0.
Hypothesis D:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0.
Hypothesis M0:mapped start.
Hypothesis Base:base_addr start=n2w sourceBase.
Hypothesis Root:reached Qz1e.entry_call start message_continuation caller.
Hypothesis U:unpaired_releases_from Qz1e.entry_call start lower.
Hypothesis Pairs:saved_pair_words Qz1e.entry_call start lower.
Hypothesis World:witness_cache_after_workspaces start ws.
Hypothesis Layout:packet_layout O ws item bs pl rows n bo arr tx log buf fence first.
Hypothesis Storage:prefix_storage caller.
Hypothesis P:Pk caller.
Hypothesis Run:evaluate(receipt_prefix,caller)=(None,cut).
Hypothesis Time:lower<=clock cut.
Lemma prefix_query s key ret t:reached receipt_prefix caller query s ->Pk s ->has_word s(strlit "addr")key ->Key s key ->
evaluate(query,s)=(Some(panSem.Return ret),t) ->Pk t /\history_relocation_step log s t bs tx msg fence first.
Proof.
intros At Ps A K Ev.
pose proof(reached_return_time _ _ _ _ At)as Le;rewrite Run,Ev in Le;cbn[snd]in Le.
exact(packet_query O ws item bs pl rows n bo arr tx log buf msg fence first Layout input ctxt s0 k caller s t key ret lower D Root At U Pairs Ev(N.le_trans _ _ _ Time Le)World Ps A K).
Qed.
Lemma prefix_held:writers_hold caller.
Proof.
intros p u f args b ls rt key v t Name Here At Enter Pu K A Ev.
set(en:=set_locals ls(dec_clock u))in *.
assert(In0:reached receipt_prefix caller b en).
{ eapply reached_child;[exact At|].
destruct p;cbn[Qz31e.calls_here]in Here;try contradiction;destruct Here as[-> ->];
[exact(called_run _ _ _ _ _ _ _ Enter)|exact(bound_run _ _ _ _ _ _ _ _ _ Enter)]. }
assert(Here0:at_prefix start caller b en)
by(split;[exact In0|exact(reached_trans _ _ _ _ _ _ Root(before_mark_call_origins _ _ _ _ _ _ _ _ _ _ At Here Enter))]).
pose proof(path_mapped _ _ _ _ M0(proj2 Here0))as Me.
pose proof(entry_packet O ws item bs pl rows n bo arr tx log buf msg fence first u ls Pu)as Pe.
pose proof(entry_key bs tx log msg fence first u ls key K)as Ke.
pose proof(held_global_words input ctxt s0 k _ D(or_intror(or_introl eq_refl)))as Digest.
assert(Getter:forall s key0 ret w,at_prefix start caller(function_body guestFn_get_account)s ->Pk s ->has_word s(strlit "addr")key0 ->Key s key0 ->
evaluate(function_body guestFn_get_account,s)=(Some(panSem.Return ret),w) ->held s w).
{ intros s key0 ret w Ats Ps As Ks Es.
pose proof(reached_return_time _ _ _ _(proj1 Ats))as Le;rewrite Run,Es in Le;cbn[snd]in Le.
exact(lookup_held O ws item bs pl rows n bo arr tx log buf msg fence first input ctxt s0 k caller s w key0 ret lower D M0
(held_global_words input ctxt s0 k _ D(or_introl eq_refl))U Pairs Ats Ps As Ks Es(N.le_trans _ _ _ Time Le)). }
refine(held_entry u ls t _).
unfold account_writer in Name;apply orb_true_iff in Name as[N0|N0];apply bool_decide_spec in N0;subst f.
- destruct(entry_shape u _ _ b ls rt _ _ _(proj1 Me:code u=guest_table)Enter(proj1(proj2 credit_decls)))as(-> & _).
exact(create_held O ws item bs pl rows n bo arr tx log buf msg fence first Layout start caller M0 Base prefix_query Digest Getter en t key v Here0 Pe Ke A Ev).
- destruct(entry_shape u _ _ b ls rt _ _ _(proj1 Me:code u=guest_table)Enter(proj2(proj2 credit_decls)))as(-> & _).
exact(clear_account_held O ws item bs pl rows n bo arr tx log buf msg fence first Layout start caller M0 Base prefix_query Digest Getter en t key v Here0 Pe Ke A Ev).
Qed.
Theorem receipt_prefix_exit:carry O ws item bs pl rows n bo arr tx log buf msg fence first(prefix_writes bo rcs j raw rd stb sd rc sc)caller cut.
Proof. exact(prefix_exit Layout(proj1 World)start caller cut M0 Base Root prefix_query prefix_held Storage P Run). Qed.




End Closed.
End Exit.
End Qz3822.

Module Qz3823.
Import Qz1684.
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
Import Qzd65 Qz1f0a Qz1c09 Qz20d6 Qz1833 Qz182f Qz184b Qz21ea Qz8b7 Qzd4 Qz46d Qz17c Qz18 Qz22f1 Qz306c Qz3068 Qz5 Qz670 Qzc08 Qz889 Qz159.
Import Qz322c Qz2769 Qz2766 Qz2114 Qz1321 Qz1569 Qz1bc Qz81 Qz54 Qz22e7 Qz1e6f Qz21ab Qze97.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.


Import Qz11bd Qz322d Qzf0d Qz2763 ReceiptHistoryRelocationStep Qz1edc Qz2b2c Qzebc Qze98 Qze96 Qzd52 Qz8f2.
Local Lemma count_row_grow {F}(s:state 64 F)hp hq r:
reusable_instance_ready s hp r ->w2n hp<=w2n hq ->reusable_instance_ready s hq r.
Proof.
intros(Base & Width & Wide & Rep)Le.
split;[exact Base|split;[exact Width|split;[exact Wide|]]].
exact(reusable_contents_frame s s hp hq _ _ _(table_lanes r)_ Rep Le Width eq_refl eq_refl eq_refl(fun _ _ _ _ _=>eq_refl)).
Qed.

(* The directory can be framed separately. Reserve the actual iterator
   sources with the runtime group so that moving a table cannot overlap
   an earlier storage row. *)



Definition iterator_directory_step {F}(s t:state 64 F)tx:=
forall h top outer src,heap_ptr_at s h ->heap_ptr_at t top ->
storage_iterator_directory s tx h outer src ->
storage_iterator_directory t tx top outer src.

(* The prefix need protect only the actual registered source rows.
   Other owned regions can include mutable receipt vectors. *)
Definition iterator_reservation {F} low(s t:state 64 F)bs pl rows n bo arr tx log buf msg fence first:=
let base:=message_table_regions bs pl rows n bo arr tx log (BuilderKeyBuffer buf) fence first in
forall h outer src,heap_ptr_at s h ->storage_iterator_directory s tx h outer src ->
storage_iterator_rows s h src (storage_iterator_segments src) ->
(forall r,List.In r src ->table_bytes r=32 ->low<=w2n(table_address r)) ->
runtime_tables_owning s bs tx msg fence first(fun b len=>base b len \/storage_iterator_segments src b len) ->
runtime_tables_owning t bs tx msg fence first(fun b len=>base b len \/storage_iterator_segments src b len) /\
owns_kept (storage_iterator_segments src) s t.

Theorem count_iterator_update {F}(s t:state 64 F)low bs pl rows n bo arr tx log buf msg fence first:
history_iterator_at low s s bs pl rows n bo arr tx log buf msg fence first ->
iterator_directory_step s t tx ->memaddrs t=memaddrs s ->be t=be s ->
(forall h h',heap_ptr_at s h ->heap_ptr_at t h' ->w2n h<=w2n h') ->
(forall w q,live_cache t w q ->live_cache s w q) ->
iterator_reservation low s t bs pl rows n bo arr tx log buf msg fence first ->
history_iterator_at low t t bs pl rows n bo arr tx log buf msg fence first.
Proof.
intros(h0 & outer & src & hp & old & fresh & warm & Ptr & Dir & Rows & Cache & Floor & Pair & Layout & Sep)
Dirs D B Grow Live Move.
set(base:=message_table_regions bs pl rows n bo arr tx log (BuilderKeyBuffer buf) fence first).
assert(R:runtime_tables_owning s bs tx msg fence first base)by(exists hp,old,fresh,warm;exact Layout).
pose proof(tailfin_ext_runtime s s bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first hp old fresh warm src h0
_ base R Layout eq_refl eq_refl eq_refl (fun r I W=>proj2(Sep r I W)) Rows Ptr)as Ext.
destruct(Move h0 outer src Ptr Dir Rows (fun r I W=>proj1(Sep r I W)) Ext)as((top & os & fs & ws & H & A & Limit & BsEnd & TxEnd & Fence & Msg & Top & Bs & Ts & Bl & Tr & W & Gr & ND & Bounds) & Keep).
pose proof(Grow h0 top Ptr H)as Le.
assert(Next:storage_iterator_rows t h0 src (storage_iterator_segments src)).
{ refine(storage_iterator_rows_kept s t h0 src _ Rows D B _).
intros b len a (r & I & Width & Part) Word.
exact(Keep b len a (ex_intro _ r(conj I(conj Width Part))) Word). }
exists top,outer,src,top,os,fs,ws.
split;[exact H|split].
- exact(Dirs h0 top outer src Ptr H Dir).
- split.
+ intros r I Width;destruct(Next r I Width)as(Rd & Reg);exact(conj(count_row_grow t h0 top r Rd Le)Reg).
+ split;[intros w q Q;exact(Cache w q(Live w q Q))|split;[exact Floor|split;[exact Pair|split]]].
* do 13(split;[assumption|]).
split;[split;[|exact(proj2 Gr)]|exact(conj ND(fun b len S=>Bounds b len(or_introl S)))].
intros r I;destruct(proj1 Gr r I)as(Rd & Away);split;[exact Rd|].
intros b len c k S Reg;exact(Away b len c k(or_introl S)Reg).
* intros r I Width;destruct(Sep r I Width)as(Lo & Apart);split;[exact Lo|].
intros b len c k [Owner|(m & J & Piece)] Part.
-- exact(Apart b len c k(or_introl Owner)Part).
-- pose proof(proj2(proj1 Gr m J)c k b len (or_intror(ex_intro _ r(conj I(conj Width Part)))) Piece)as E.
unfold segment_apart in *;lia.
Qed.

Lemma count_iterator_directory_frame {F}(s t:state 64 F)tx:
storage_outer_snapshot s t tx ->FLOOKUP(globals t)(strlit "ts")=Some(ValWord tx) ->
(forall h h',heap_ptr_at s h ->heap_ptr_at t h' ->w2n h<=w2n h') ->
iterator_directory_step s t tx.
Proof.
intros Snap Ts Grow h top outer src H T D.
destruct(storage_iterator_directory_snapshot s t tx h outer src D Snap Ts)
as(Nm & Slot & (Ready & Shape) & Terms).
exact(conj Nm(conj Slot(conj(conj(count_row_grow t h top outer Ready (Grow h top H T))Shape)Terms))).
Qed.
End Qz3823.

Module Qz3824.
Import Qz1395.
Import Qzfe5 Qzed2 Qzc08 Qz10e4 Qz1321.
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
Import Qz1f09 Qz1ef9 Qz1f0a Qz1c09 Qz1c13 Qz1f38 Qz2125 Qz20f7 Qz22f5 Qz8d7 Qzd4 Qz3 Qz17c Qz1 Qz1eed Qz44f Qz1a9 Qz23 Qz18 Qz186f Qz185f Qz185e Qz1c53 Qz2ac Qz5d5 Qz1390 Qze1 Qz81 Qz11c8 Qz203d Qze3 Qz129b Qze97 Qzf0d Qz12ad Qz5 Qz670 Qz1e Qz159 Qz1c58.
Import Qz927 Qz8e9.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.


Import Qz30cf Qz1060 Qz3220 Qzf7 Qzcca Qz6ad Qz876 Qz32a Qz31f Qz105f Qzfe6 Qzc74 Qze2d Qzab6 Qz8e8 Qze2e Qz8e6 Qz8f Qze0.
Import Qz3662 Qz3660 Qzc0d Qz20d6 Qz21ab Qz129a Qz12ab Qz6a5 Qz233a Qz8f2 Qzd52 Qzdf7 Qz6ac Qz8b7 Qz182f Qz220d Qzc08 Qzd65 Qz8c5 Qz129d Qz129f Qzdf2 Qz4f Qz203d Qz1659 Qz337b Qz55 Qz1ef9 Qz2151 Qz54.
Import Qz1c12.
Import Qzc09.
Import Qz318 Qz4f9 Qz44a Qz2e50.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qz37dc Qz37dd Qz3504 Qz37de Qz37e1 Qz350c Qz37e0 Qz37e3 Qz37e2 Qzddd Qz4a Qz220e ReceiptHistoryRelocationStep ReceiptHistoryCoveredTransfer ReceiptHistoryCoveredDestroy Qz26b4 Qz26b2 Qz1eb6 Qzc54 Qz3ab Qz37e6 Qz32ef Qz1.
Local Abbreviation commit:=(function_body guestFn_modify_state_commit).
Local Abbreviation clear_storage:=(function_body guestFn_destroy_storage).
Local Abbreviation query:=(function_body guestFn_get_account_optional).

Import Qz37e7 Qz37e8 Qz37e9 Qz37ea Qz37eb Qz37ed Qz37ee Qz37ef Qz37f0 Qz37f1 Qz37f2 Qz37f3 Qz37f4 Qz37f5 Qz37f6 Qz37f7 Qz37f8 Qz37f9 Qz37fa Qz37fb Qz37ff Qz3800.
Import Qz41a Qz8b8 Qz3668 Qze0 Qz1623.


Import Qz3800 Qz3822 Qz26ec Qz1659 Qz3823 Qzf0d Qz11bd Qz2114 Qz2766 Qz21ab Qze98 Qz2b2c.
Section Reserve.
Variables (O:word 64->N->Prop)(ws:word 64)(item:table_instance).
Variables bs pl rows n bo arr tx log buf msg fence first:word 64.
Local Abbreviation Pk:=(cache_packet O ws item bs pl rows n bo arr tx log buf msg fence first).
Local Abbreviation Key:=(packet_key bs tx msg fence first).
Variables (be0 rcs skey fee:word 64)(j:N)(raw rd stb sd:word 64)(rn rc sn sc:N)(out del:word 64).

Variable Y:word 64->N->Prop.
Hypothesis Incl:forall b len,O b len ->Y b len.

Lemma steady_lift W a:steady O bs log W a ->steady Y bs log W a.
Proof.
intros((b & len & R & Rest) & Out);split;[exists b,len;exact(conj(Incl b len R)Rest)|exact Out].
Qed.

Lemma scan_word_lift W c a:scan_word O bs log c W a ->scan_word Y bs log c W a.
Proof. intros[A|A];[left;exact(steady_lift W a A)|right;exact A]. Qed.

Lemma list_lift c off l data count cap:
list_facts O bs bo log c rcs j raw rd stb sd rc sc off l data count cap ->
list_facts Y bs bo log c rcs j raw rd stb sd rc sc off l data count cap.
Proof.
intros(H & A & V & L & B & E & F).
exact(conj H(conj(steady_lift _ _ A)(conj V(conj L(conj B(conj E(fun o I=>steady_lift _ _ (F o I)))))))).
Qed.

Lemma storage_lift c:
prefix_storage O item bs bo arr tx log msg fence first be0 rcs skey fee j raw rd stb sd rn rc sn sc out del c ->
prefix_storage Y item bs bo arr tx log msg fence first be0 rcs skey fee j raw rd stb sd rn rc sn sc out del c.
Proof.
intros(Scr & Free & (Bo & Be & Sender & Index & (R & Sr) & F & Sf & K) &
(R1 & R2 & Sep) & (Out & Read & So & Nonzero) & Last).
split;[exact Scr|split].
- intros b len A;destruct(Free b len A)as((B & L & I & Fit) & Apart).
split;[exists B,L;exact(conj(Incl B L I)Fit)|exact Apart].
- split.
+ exact(conj Bo(conj Be(conj Sender(conj Index(conj(conj R(steady_lift _ _ Sr))(conj F(conj(steady_lift _ _ Sf)K))))))).
+ split.
* exact(conj(list_lift _ _ _ _ _ _ R1)(conj(list_lift _ _ _ _ _ _ R2)Sep)).
* split;[|intro Nz;destruct(Last Nz)as(ls & hp & S0 & A0 & B0 & H0 & Fit & Data & Low & Gap & Room & Cells);
exists ls,hp;exact(conj S0(conj A0(conj B0(conj H0(conj Fit(conj Data(conj Low(conj Gap(conj Room
(fun a I=>scan_word_lift (before_writes bo rcs j) c a (Cells a I)))))))))))].
split;[exact Out|split;[exact Read|split;[exact(steady_lift _ _ So)|]]].
intro NZ;destruct(Nonzero NZ)as(count & stride & keys & ord & (C & A) & (D & B) & (E & G) & (H & I) & M & Each).
exists count,stride,keys,ord.
split;[exact(conj C(scan_word_lift _ _ _ A))|split;[exact(conj D(scan_word_lift _ _ _ B))|]].
split;[exact(conj E(scan_word_lift _ _ _ G))|split;[exact(conj H(scan_word_lift _ _ _ I))|split;[exact M|]]].
intros i Lt;destruct(Each i Lt)as(leaf & N & L & Key).
exists leaf;exact(conj N(conj(scan_word_lift _ _ _ L)Key)).
Qed.
End Reserve.

Import Qz1edc Qz54 Qz1f0a.
Section Prefix.
Variables (O:word 64->N->Prop)(ws:word 64)(item:table_instance).
Variables bs pl rows n bo arr tx log buf msg fence first:word 64.
Local Abbreviation Pk:=(cache_packet O ws item bs pl rows n bo arr tx log buf msg fence first).
Local Abbreviation Key:=(packet_key bs tx msg fence first).
Variables (be0 rcs skey fee:word 64)(j:N)(raw rd stb sd:word 64)(rn rc sn sc:N)(out del:word 64).

Local Abbreviation W:=(prefix_writes bo rcs j raw rd stb sd rc sc).
Variables (input:Basic.InputBlob)(ctxt:list (stcname * struct_info))(s0:S)(k lower:N)(caller cut:S).
Let start:=set_clock k s0.
Hypothesis D:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0.
Hypothesis M0:mapped start.
Hypothesis Base:base_addr start=n2w sourceBase.
Hypothesis Root:reached Qz1e.entry_call start message_continuation caller.
Hypothesis U:unpaired_releases_from Qz1e.entry_call start lower.
Hypothesis Pairs:saved_pair_words Qz1e.entry_call start lower.
Hypothesis World:witness_cache_after_workspaces start ws.
Hypothesis Layout:packet_layout O ws item bs pl rows n bo arr tx log buf fence first.
Hypothesis Storage:prefix_storage O item bs bo arr tx log msg fence first be0 rcs skey fee j raw rd stb sd rn rc sn sc out del caller.
Hypothesis P:Pk caller.
Hypothesis Run:evaluate(receipt_prefix,caller)=(None,cut).
Hypothesis Time:lower<=clock cut.

Variable u:S.
Hypothesis Frame:state_frame cut=state_frame u.

(* Add any second reservation to the writer proof. The two groups may
   overlap, since neither group permits table writes into a reserved cell. *)
Lemma count_extra (X:word 64->N->Prop):
runtime_tables_owning caller bs tx msg fence first X ->
cache_packet X ws item bs pl rows n bo arr tx log buf msg fence first u /\
forall a,steady X bs log W a ->memory u a=memory caller a.
Proof.
intros R.
set(Y:=fun b len=>O b len \/X b len).
assert(I:forall b len,O b len ->Y b len)by(intros;now left).
assert(J:runtime_tables_owning caller bs tx msg fence first Y).
{ refine(runtime_table_restriction caller bs tx msg fence first _ Y _
(runtime_combine caller bs tx msg fence first O O X _ R)).
- intros b len [A|A];[now left|right;now right].
- exact(runtime_table_restriction caller bs tx msg fence first O _ (fun b len A=>or_ind (fun H=>H)(fun H=>H) A)(proj1(proj2 P))). }
assert(L:packet_layout Y ws item bs pl rows n bo arr tx log buf fence first).
{ destruct Layout as(A & B & C & E & F & G & H & K).
exact(conj A(conj B(conj C(conj E(conj F(conj G(conj H(fun b len Z=>I b len(K b len Z))))))))). }
pose proof(storage_lift O item bs bo arr tx log msg fence first be0 rcs skey fee j raw rd stb sd rn rc sn sc out del Y I caller Storage)as St.
pose proof(receipt_prefix_exit Y ws item bs pl rows n bo arr tx log buf msg fence first be0 rcs skey fee j raw rd stb sd rn rc sn sc out del
input ctxt s0 k lower caller cut D M0 Base Root U Pairs World L St (conj(proj1 P)(conj J(proj2(proj2 P))))Run Time)as C.
destruct(carry_data Y ws item bs pl rows n bo arr tx log buf msg fence first W caller cut u
(f_equal (@memory_globals HostMemory.HostMemory) (eq_sym Frame))
(f_equal (@memaddrs 64 HostMemory.HostMemory) (eq_sym Frame))
(f_equal (@be 64 HostMemory.HostMemory) (eq_sym Frame)) C)as((Ix & Ry & Rest) & _ & Keep).
split.
- exact(conj Ix(conj(runtime_table_restriction u bs tx msg fence first Y X (fun b len H=>or_intror H) Ry)Rest)).
- intros a A;exact(Keep a (steady_lift X bs log Y (fun b len H=>or_intror H) W a A)).
Qed.

Lemma count_cache_back w q:live_cache u w q ->live_cache caller w q.
Proof.
destruct(count_extra O (proj1(proj2 P)))as((_ & _ & _ & C & _) & _).
intro Live;destruct(Qz21ab.live_cache_unique u ws item w q C Live)as(-> & ->).
exact(proj1(proj2(proj2(proj2 P)))).
Qed.

(* The footprint contains the original receipt vectors. Any replacement
   vector is fresh and is already handled by the writer walk. *)
Hypothesis Older:forall b len,W b len ->w2n b+len<=w2n tx.

Lemma count_extra_above (X:word 64->N->Prop):
runtime_tables_owning caller bs tx msg fence first X ->
runtime_tables_owning u bs tx msg fence first X /\
forall b len,X b len ->w2n tx<=w2n b ->forall a,contained_word b len a ->
memory u a=memory caller a.
Proof.
intros R;destruct(count_extra X R)as((_ & Next & _) & Keep).
split;[exact Next|].
intros b len Owner Lo a Word.
destruct Layout as((_ & KeyEnd) & _ & _ & LogEnd & _).
apply Keep;split.
- exists b,len;exact(conj Owner(conj (N.le_trans _ _ _ LogEnd Lo)(conj (N.le_trans _ _ _ KeyEnd Lo)Word))).
- intros c width S;right;exact(N.le_trans _ _ _(Older c width S)(N.le_trans _ _ _ Lo(proj1 Word))).
Qed.

Theorem count_reserved_iterator (packet:word 64):
w2n msg+176<=w2n packet ->
iterator_reservation (w2n packet+96) caller u bs pl rows n bo arr tx log buf msg fence first.
Proof.
intros Fit h outer src Ptr Dir Rows Lo R.
destruct(count_extra_above _ R)as(Next & Keep).
split;[exact Next|].
intros b len a Part Word.
refine(Keep b len(or_intror Part)_ a Word).
destruct Part as(r & InR & Width & Piece).
pose proof(reusable_segment_above_address caller h r b len(proj1(Rows r InR Width))Piece).
pose proof(Lo r InR Width).
destruct R as(hp & old & fresh & warm & _ & _ & _ & _ & Tx & Fence & _).
lia.
Qed.
End Prefix.
End Qz3824.

Module Qz3825.
Import Qz1395.
Import Qzfe5 Qzed2 Qzc08 Qz10e4 Qz1321.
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
Import Qz1f09 Qz1ef9 Qz1f0a Qz1c09 Qz1c13 Qz1f38 Qz2125 Qz20f7 Qz22f5 Qz8d7 Qzd4 Qz3 Qz17c Qz1 Qz1eed Qz44f Qz1a9 Qz23 Qz18 Qz186f Qz185f Qz185e Qz1c53 Qz2ac Qz5d5 Qz1390 Qze1 Qz81 Qz11c8 Qz203d Qze3 Qz129b Qze97 Qzf0d Qz12ad Qz5 Qz670 Qz1e Qz159 Qz1c58.
Import Qz927 Qz8e9.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.


Import Qz30cf Qz1060 Qz3220 Qzf7 Qzcca Qz6ad Qz876 Qz32a Qz31f Qz105f Qzfe6 Qzc74 Qze2d Qzab6 Qz8e8 Qze2e Qz8e6 Qz8f Qze0.
Import Qz3662 Qz3660 Qzc0d Qz20d6 Qz21ab Qz129a Qz12ab Qz6a5 Qz233a Qz8f2 Qzd52 Qzdf7 Qz6ac Qz8b7 Qz182f Qz220d Qzc08 Qzd65 Qz8c5 Qz129d Qz129f Qzdf2 Qz4f Qz203d Qz1659 Qz337b Qz55 Qz1ef9 Qz2151 Qz54.
Import Qz1c12.
Import Qzc09.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qz37dc Qz37dd Qz3504 Qz37de Qz37e1 Qz350c Qz37e0 Qz37e3 Qz37e2 Qzddd Qz4a Qz220e ReceiptHistoryRelocationStep ReceiptHistoryCoveredTransfer ReceiptHistoryCoveredDestroy Qz26b4 Qz26b2 Qz1eb6 Qzc54 Qz3ab Qz37e6 Qz32ef Qz1.
Local Abbreviation commit:=(function_body guestFn_modify_state_commit).
Local Abbreviation clear_storage:=(function_body guestFn_destroy_storage).
Local Abbreviation query:=(function_body guestFn_get_account_optional).

Import Qz1395.
Import Qzfe5 Qzed2 Qz10e4 Qz1321.
Import Qz927 Qz8e9.
Import Qz30cf Qz1060 Qz3220 Qzf7 Qzcca Qz6ad Qz876 Qz32a Qz31f Qz105f Qzc74 Qze2d Qzab6 Qz8e8 Qze2e Qz8e6 Qz8f Qze0.
Import Qz3662 Qz3660 Qzc0d Qz20d6 Qz21ab Qz129a Qz12ab Qz6a5 Qz233a Qz8f2 Qzd52 Qzdf7 Qz6ac Qz8b7 Qz182f Qz220d Qzc08 Qzd65 Qz8c5 Qz129d Qz129f Qzdf2 Qz203d Qz1659 Qz337b Qz55 Qz1ef9 Qz2151 Qz54.
Import Qz1c12.
Import Qzc09.
Import Qz4f9 Qzfbb Qz31e.
Import Qz37dc Qz37dd Qz3504 Qz37de Qz37e1 Qz350c Qz37e0 Qz37e3 Qz37e2 Qz4a Qz220e ReceiptHistoryRelocationStep ReceiptHistoryCoveredTransfer ReceiptHistoryCoveredDestroy Qz26b4 Qz26b2 Qz1eb6 Qzc54 Qz3ab Qz37e6 Qz32ef Qz1.
Import Qz37e7 Qz37e8 Qz37e9 Qz37ea Qz37eb Qz37ed Qz37ee Qz37ef Qz37f0 Qz37f1 Qz37f2 Qz37f3 Qz37f4.
Import Qz649 Qz1218 Qz318 Qz44a Qz4f5 Qzab5 Qz1194 Qz2409 Qz109d Qzddd Qz4f Qz137b Qz1d21 Qz1b3e Qz19d2 Qz450 Qz186f Qzfe6 Qz8c3.
Import Qz37f5 Qz37f6 Qz3822.

(* Packet and operand key at every entry of get_account, modify_state_commit
   and destroy_storage reached inside the receipt prefix. *)
Local Abbreviation destroy_account:=(function_body guestFn_destroy_account).
Local Abbreviation set_account:=(function_body guestFn_set_account).
Local Abbreviation get_account:=(function_body guestFn_get_account).
Local Abbreviation create:=(function_body guestFn_create_ether).
Local Abbreviation clear_account:=(function_body guestFn_clear_account_preserving_balance).
Local Abbreviation copy_body:=(function_body guestFn_acct_copy).
Definition account_mark(p:prog 64):bool:=match p with
|DecCall x _ f _ _=>bool_decide(x=strlit "a")&&bool_decide(f=strlit "get_account_optional")
|Seq(panLang.Call(Some(None,None))f _)(DecCall _ _ g _ _)=>bool_decide(f=strlit "set_account")&&bool_decide(g=strlit "acct_is_empty")
|_=>false end.
Definition storage_mark(p:prog 64):bool:=match p with Dec x _ _ _=>bool_decide(x=strlit "outer")|_=>false end.
Definition account_names:=Eval vm_compute in quiet_names account_mark 200 tail_names.
Definition storage_names:=Eval vm_compute in quiet_names storage_mark 200 tail_names.
Definition account_quiet f:=existsb(fun k=>bool_decide(k=f))account_names.
Definition storage_quiet f:=existsb(fun k=>bool_decide(k=f))storage_names.
Definition below(p:prog 64):bool*bool:=match p with
|DecCall _ _ f _ b=>(account_quiet f&&excludes_site account_mark account_quiet b,false)
|Seq a b=>(excludes_site account_mark account_quiet a&&excludes_site account_mark account_quiet b,false)
|Dec _ _ _ b=>(false,excludes_site storage_mark storage_quiet b)|_=>(false,false) end.
Definition copied_to mark allow(p:prog 64):bool:=match p with Seq((panLang.Call(Some(Some(Local,dst),None))f [Var Local _])as c)q=>
bool_decide(f=strlit "acct_copy")&&bool_decide(dst=strlit "a")&&negb(mark p)&&excludes_site mark allow c&&
walk[strlit "addr";strlit "a"]mark allow account_store commits(calm_effect(fun _ _=>false)no_name)(fun _ _=>false)q|_=>false end.
Definition get_call(f:funname)(args:list(exp 64)):=bool_decide(f=strlit "get_account")&&lookup_helper f args.
Definition clear_call(f:funname)(args:list(exp 64)):=bool_decide(f=strlit "destroy_storage")&&addr_first args&&Nat.eqb(List.length args)1.
Definition destroy_only(f:funname)(args:list(exp 64)):=bool_decide(f=strlit "destroy_account")&&addr_first args&&Nat.eqb(List.length args)1.
Definition storage_only(f:funname)(args:list(exp 64)):=bool_decide(f=strlit "destroy_storage").
Example account_closed:forallb(excluded_entry account_mark account_quiet)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Example storage_closed:forallb(excluded_entry storage_mark storage_quiet)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Example mark_bodies:(account_mark get_account,account_mark commit,storage_mark clear_storage)=(true,true,true).
Proof. vm_compute;reflexivity. Qed.


Example account_entry_walks:forallb(walk[strlit "addr"]account_mark account_quiet no_prog(copied_to account_mark account_quiet)(calm_effect account_calls no_name)get_call)[create;clear_account]=true.
Proof. vm_compute;reflexivity. Qed.
Example storage_entry_walks:forallb(walk[strlit "addr"]storage_mark storage_quiet no_prog(copied_to storage_mark storage_quiet)(calm_effect account_calls no_name)storage_only)[create;clear_account]=true.
Proof. vm_compute;reflexivity. Qed.
Example destroy_walk:walk[strlit "addr"]storage_mark storage_quiet no_prog no_prog(calm_effect destroy_call no_name)clear_call destroy_account=true.
Proof. vm_compute;reflexivity. Qed.
Example commit_walk:walk[strlit "addr"]storage_mark storage_quiet no_prog no_prog(calm_effect commit_call no_name)destroy_only commit=true.
Proof. vm_compute;reflexivity. Qed.
Example prefix_entry_walks:walk[]account_mark account_quiet store_leaf no_prog(fun _ _=>true)account_writer receipt_prefix=true /\
walk[]storage_mark storage_quiet store_leaf no_prog(fun _ _=>true)account_writer receipt_prefix=true.
Proof. vm_compute;split;reflexivity. Qed.

Section Entries.
Variables (O:word 64->N->Prop)(ws:word 64)(item:table_instance).
Variables bs pl rows n bo arr tx log buf msg fence first:word 64.
Local Abbreviation Pk:=(cache_packet O ws item bs pl rows n bo arr tx log buf msg fence first).
Local Abbreviation Key:=(packet_key bs tx msg fence first).
Local Abbreviation Inv:=(inv O ws item bs pl rows n bo arr tx log buf msg fence first).
Local Abbreviation Rule:=(rule O ws item bs pl rows n bo arr tx log buf msg fence first).
Local Abbreviation keep:=(fun s t:S=>history_relocation_step log s t bs tx msg fence first).
Hypothesis Layout:packet_layout O ws item bs pl rows n bo arr tx log buf fence first.
(* One mark at a time. *)
Section Marked.
Variables (mark:prog 64->bool)(allow:funname->bool)(Site:prog 64->S->Prop).
Hypothesis Closed:forallb(excluded_entry mark allow)(functions guestAst)=true.
Definition marked (p:prog 64)(s:S):Prop:=~stopped(fst(evaluate(p,s))) ->forall q t,reached p s q t ->mark q=true ->Site q t.
Theorem marked_walk (en:S) key body cut calls nested:mapped en ->Pk en ->has_word en(strlit "addr")key ->
walk[strlit "addr"]mark allow no_prog cut(calm_effect calls no_name)nested body=true ->
(forall p u f args b ls rt,calls f args=true ->calls_here p f args ->reached body en p u ->Inv en key u ->
Qz81.entry_call u f args b ls rt ->Rule b(set_locals ls(dec_clock u))) ->
(forall p u f args b ls rt,nested f args=true ->calls_here p f args ->reached body en p u ->Inv en key u ->
Qz81.entry_call u f args b ls rt ->marked b(set_locals ls(dec_clock u))) ->
(forall p s,cut p=true ->reached body en p s ->Inv en key s ->marked p s) ->marked body en.
Proof.
intros M P A Walk Rules Nested CutSite Calm.
assert(Same:forall s t:S,memory_globals t=memory_globals s ->memaddrs t=memaddrs s ->be t=be s ->
(forall k,List.In k[strlit "addr"] ->FLOOKUP(locals t)k=FLOOKUP(locals s)k) ->Inv en key s ->Inv en key t).
{ intros s t D Dm B Loc (Ps & Ks & As).
split;[exact(packet_data O ws item bs pl rows n bo arr tx log buf msg fence first s t D Dm B Ps)|].
split;[exact(keep_trans bs tx log msg fence first en s t Ks(keep_refl bs tx log msg fence first s t D Dm B))|unfold has_word;rewrite Loc by(left;reflexivity);exact As]. }
assert(Init:Inv en key en)by exact(conj P(conj(keep_refl bs tx log msg fence first en en eq_refl eq_refl eq_refl)A)).
intros q0 t0;refine(walk_sound[strlit "addr"]mark allow no_prog cut(calm_effect calls no_name)nested body en(Inv en key)Site(proj1 M)Closed
Same ltac:(intros;discriminate)_ _ (fun p s C At Good I=>CutSite p s C At I Good)body Walk en q0 t0(reached_root _ _)Calm Init).
- intros p u f args b ls rt w t Eff Here At Iu Enter Ev.
unfold calm_effect in Eff;repeat rewrite orb_true_iff in Eff;destruct Eff as[[N0|R]|F0];[| |discriminate F0].
+ destruct(Rules p u f args b ls rt N0 Here At Iu Enter w t Ev)as(_ & Pt & Kt);destruct Iu as(Pu & Ku & Au).
pose proof(entry_keep bs tx log msg fence first u t ls Kt)as Kt0.
split;[exact(packet_locals O ws item bs pl rows n bo arr tx log buf msg fence first t _ Pt)|split;[|exact Au]].
exact(keep_trans bs tx log msg fence first en u _ Ku(keep_locals bs tx log msg fence first u t _ Kt0)).
+ pose proof Enter as(vs & _ & Look & _);pose proof(path_code _ _ (proj1 M) _ _ At)as Cu.
pose proof(arithmetic_reader_sound 10 f R vs b ls rt ltac:(rewrite <-Cu;exact Look) _ _ _ (Cu:code(set_locals ls(dec_clock u))=guest_table)Ev)as D.
destruct(evaluate_invariants _ _ _ _ Ev)as(Dm & _ & B & _).
exact(Same u(set_locals(locals u)t)D Dm B(fun _ _=>eq_refl)Iu).
- intros p u f args b ls rt w y N0 Here At Iu Enter Ev.
exact(Nested p u f args b ls rt N0 Here At Iu Enter(return_unstopped _ _ _ _ Ev)).
Qed.
Hypothesis Commit:forall (en:S) key,mapped en ->Pk en ->Key en key ->has_word en(strlit "addr")key ->marked commit en.
Hypothesis Plain:forall p,commits p=true ->mark p=false.
Hypothesis PlainCall:forall o f args,mark(panLang.Call o f args)=false.
Hypothesis PlainReturn:forall e,mark(panLang.Return e)=false.
Lemma marked_commits (s:S) key p:mapped s ->Pk s ->Key s key ->has_word s(strlit "addr")key ->commits p=true ->marked p s.
Proof.
intros M P K A Shape;pose proof(Plain p Shape)as Un.
destruct p;try discriminate Shape;destruct p1;try discriminate Shape;destruct o as[[[dst|][h|]]|];try discriminate Shape;
destruct l as[|e1[|e2[|]]];try discriminate Shape;destruct e1;try discriminate Shape;destruct v;try discriminate Shape;
try(destruct e2;try discriminate Shape;destruct v;try discriminate Shape);destruct p2;try discriminate Shape;destruct e;try discriminate Shape.
rename w into ret0;cbn[commits]in Shape;rewrite !andb_true_iff in Shape;destruct Shape as((F0 & X) & Y);apply bool_decide_spec in F0,X,Y;subst.
assert(Enters:forall b ls rt,Qz81.entry_call s(strlit "modify_state_commit")[Var Local(strlit "addr");Var Local(strlit "a")]b ls rt ->
marked b(set_locals ls(dec_clock s))).
{ intros b ls rt Enter.
destruct(addr_entry s _ [Var Local(strlit "addr");Var Local(strlit "a")] b ls rt commit key _(proj1 M)(proj2(proj2(proj2(proj2 account_decls))))
ltac:(right;exists(strlit "a");split;[reflexivity|split;[intro E;discriminate E|reflexivity]])eq_refl A Enter)as(-> & Ae & _).
exact(Commit _ key(entry_mapped s ls M)(entry_packet O ws item bs pl rows n bo arr tx log buf msg fence first s ls P)(entry_key bs tx log msg fence first s ls key K)Ae). }
intros Calm q t At Mark.
destruct(reach_first _ _ _ _ At)as[(<- & _)|(x & u & Edge & Tail)];[congruence|].
pose proof(child_stopped(Seq _ _)_ _ _ eq_refl Edge)as Prop1.
inversion Edge;subst.
- destruct(reach_first _ _ _ _ Tail)as[(<- & _)|(y & w & Inner & Rest)];[rewrite PlainCall in Mark;discriminate Mark|].
pose proof(child_stopped(panLang.Call(Some(None,None))_ _)_ _ _ eq_refl Inner)as Prop2.
inversion Inner;subst.
match goal with E:Qz81.entry_call u _ _ y ?ls ?rt |- _=>exact(Enters y ls rt E(fun B=>Calm(Prop1(Prop2 B)))q t Rest Mark) end.
- destruct(reach_first _ _ _ _ Tail)as[(<- & _)|(y & w & Inner & _)];[rewrite PlainReturn in Mark;discriminate Mark|inversion Inner].
Qed.

Lemma marked_tail (s u:S) hp top key q:mapped u ->Pk s ->Key s key ->ProofBatch0138.Qz37f5.copied_account s hp top key u ->w2n hp+56<=w2n heap_limit ->
walk[strlit "addr";strlit "a"]mark allow account_store commits(calm_effect(fun _ _=>false)no_name)(fun _ _=>false)q=true ->
marked q u.
Proof.
intros M P K Init Room Walk Calm.
assert(Out:forall t,ProofBatch0138.Qz37f5.copied_account s hp top key t ->Pk t /\keep s t).
{ intros t (H & Names & _);exact(packet_heap_keep O ws item bs pl rows n bo arr tx log buf msg fence first Layout s t hp top P H Names). }
assert(Same:forall x t:S,memory_globals t=memory_globals x ->memaddrs t=memaddrs x ->be t=be x ->
(forall k,List.In k[strlit "addr";strlit "a"] ->FLOOKUP(locals t)k=FLOOKUP(locals x)k) ->ProofBatch0138.Qz37f5.copied_account s hp top key x ->ProofBatch0138.Qz37f5.copied_account s hp top key t).
{ intros x t D Dm B Loc (H & Names & A1 & A2).
pose proof(f_equal fst D:memory t=memory x)as Mem;pose proof(f_equal snd D:globals t=globals x)as G.
split;[|split;[rewrite G;exact Names|split;unfold has_word;rewrite Loc by(cbn;auto);assumption]].
destruct H as[H1 H2 H3 H4 H5 H6 H7 H8 H9];constructor;unfold heap_ptr_at in *;rewrite ?G,?Mem,?Dm,?B;assumption. }
intros q0 t0;refine(walk_sound[strlit "addr";strlit "a"]mark allow account_store commits(calm_effect(fun _ _=>false)no_name)(fun _ _=>false)q u(ProofBatch0138.Qz37f5.copied_account s hp top key)Site(proj1 M)Closed
Same _ _ ltac:(intros;discriminate)_ q Walk u q0 t0(reached_root _ _)Calm Init).
- intros p x t Leaf At (H & Names & A1 & A2) Run.
pose proof(path_mapped _ _ _ _ M At)as Mx.
destruct p;try discriminate Leaf;destruct e;try discriminate Leaf;destruct b;try discriminate Leaf;
destruct l as[|e1[|e2[|]]];try discriminate Leaf;destruct e1;try discriminate Leaf;destruct v;try discriminate Leaf;destruct e2;try discriminate Leaf.
cbn[account_store]in Leaf;apply andb_true_iff in Leaf as(N0 & Off);apply bool_decide_spec in N0;apply N.leb_le in Off;subst.
destruct(store_above_frame x t _ _ Run(proj2 Mx))as(Lo & G & Dm & B & Mem).
split;[|split;[rewrite G;exact Names|unfold has_word;rewrite Lo;exact(conj A1 A2)]].
destruct H as[H1 H2 H3 H4 H5 H6 H7 H8 H9];constructor;unfold heap_ptr_at in *;rewrite ?G,?Dm,?B;try assumption.
intros y Low;rewrite <-(H9 y Low);apply Mem;intros dst Ev.
cbn[eval extra.OPT_MMAP]in Ev;unfold has_word in A2;rewrite A2 in Ev.
change(Some(ValWord(hp+(w+n2w 0))%w)=Some(ValWord dst))in Ev;rewrite(proj1 WORD_ADD_0)in Ev.
assert(E:dst=(hp+w)%w)by(injection Ev;intro E;exact(eq_sym E));clear Ev;subst dst.
pose proof(w2n_lt heap_limit)as Small;rewrite wadd by lia;lia.
- intros p x f args b ls rt v t Eff Here At Ix Enter Ev.
pose proof(path_mapped _ _ _ _ M At)as Mx.
unfold calm_effect in Eff;cbn[no_name]in Eff;rewrite orb_false_r in Eff;cbn in Eff.
pose proof Enter as(vs & _ & Look & _).
pose proof(arithmetic_reader_sound 10 f Eff vs b ls rt ltac:(rewrite <-(proj1 Mx);exact Look) _ _ _ (proj1 Mx:code(set_locals ls(dec_clock x))=guest_table)Ev)as D.
destruct(evaluate_invariants _ _ _ _ Ev)as(Dm & _ & B & _).
exact(Same x(set_locals(locals x)t)D Dm B(fun _ _=>eq_refl)Ix).
- intros p x C At Good Ix;pose proof(path_mapped _ _ _ _ M At)as Mx.
destruct(Out x Ix)as(Px & Kx).
refine(marked_commits x key p Mx Px(packet_key_keep bs tx log msg fence first s x key Kx K)(proj1(proj2(proj2 Ix)))C Good).
Qed.
Lemma marked_copy (s:S) key p:mapped s ->Pk s ->Key s key ->has_word s(strlit "addr")key ->copied_to mark allow p=true ->marked p s.
Proof.
intros M P K A Shape.
destruct p;try discriminate Shape;destruct p1;try discriminate Shape;destruct o as[[[[[] dst]|][h|]]|];try discriminate Shape;
destruct l as[|e1[|]];try discriminate Shape;destruct e1;try discriminate Shape;destruct v;try discriminate Shape.
cbn[copied_to]in Shape;rewrite !andb_true_iff in Shape;destruct Shape as((((F0 & X) & Un) & Off) & Walk);
apply bool_decide_spec in F0,X;apply negb_true_iff in Un;subst.
intros Calm q0 t0 At0 Mark0.
destruct(reach_first _ _ _ _ At0)as[(<- & _)|(x & u0 & Edge & Tail)];[congruence|].
pose proof(child_stopped(Seq _ _)_ _ _ eq_refl Edge)as Prop1.
enough(Next:forall u,evaluate(panLang.Call(Some(Some(Local,strlit "a"),None))(strlit "acct_copy")[Var Local m0],s)=(None,u) ->marked p2 u).
{ inversion Edge;subst.
- pose proof(excluded_reach mark allow Closed _ _ _ _ (proj1 M)Off Tail);congruence.
- match goal with E:evaluate(_,s)=(None,u0) |- _=>exact(Next u0 E(fun B=>Calm(Prop1 B))q0 t0 Tail Mark0) end. }
- intros u Run;destruct(proj2(assigned_exit _ _ _ _ _ _ Run)eq_refl)as(b & ls & rt & v & w & Enter & Ev & Eu).
destruct(entry_shape s _ _ b ls rt _ _ _(proj1 M)Enter(proj1 credit_decls))as(-> & _).
pose proof P as((RM & _) & _);destruct RM as(hp & old & fresh & warm & Ptr & Al & Lim & _).
destruct(acct_copy_range(set_locals ls(dec_clock s))w hp v M Ptr Lim Ev)as(-> & Span & G & Mem).
destruct(evaluate_invariants _ _ _ _ Ev)as(Dm & _ & B & _).
refine(marked_tail s u hp(heap_next hp(n2w 56))key _ _ P K _ _ Walk);[subst u;exact(conj(eq_trans(evaluate_code_invariant _ _ _ _ Ev)(proj1 M))(eq_trans Dm(proj2 M)))| |lia].
assert(Gu:globals u=globals s|+(strlit "heap_ptr",ValWord(heap_next hp(n2w 56))))by(subst u;exact G).
assert(Other:forall k,k<>strlit "heap_ptr" ->FLOOKUP(globals u)k=FLOOKUP(globals s)k).
{ intros k Ne;rewrite Gu,FLOOKUP_UPDATE;destruct(decide _)as[E|_];[contradiction(Ne(eq_sym E))|reflexivity]. }
split;[|split;[|split]].
+ constructor.
* exact Ptr.
* unfold heap_ptr_at;rewrite Gu,FLOOKUP_UPDATE;destruct(decide _)as[_|N0];[reflexivity|contradiction(N0 eq_refl)].
* exact(aligned_heap_next hp(n2w 56)).
* lia.
* apply Other;discriminate.
* apply Other;discriminate.
* subst u;exact Dm.
* subst u;exact B.
* intros y Low;subst u;exact(Mem y(or_introl Low)).
+ intros k I;apply Other;cbn in I;intros ->;repeat destruct I as[I|I];try discriminate I;exact I.
+ subst u;unfold has_word in *;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[E|_];[discriminate E|exact A].
+ subst u;unfold has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|N0];[reflexivity|contradiction(N0 eq_refl)].
Qed.
End Marked.

(* A body whose mark occurs only at its own head. *)
Lemma self_marked mark allow Site p (en:S):forallb(excluded_entry mark allow)(functions guestAst)=true ->mapped en ->
(forall x u,child_run p en x u ->excludes_site mark allow x=true) ->(mark p=true ->Site p en) ->marked mark Site p en.
Proof.
intros Closed M Off Self _ q t At Mark.
destruct(reach_first _ _ _ _ At)as[(<- & <-)|(x & u & Edge & Tail)];[exact(Self Mark)|].
pose proof(excluded_reach mark allow Closed _ _ _ _ (child_code _ _ _ _ (proj1 M)Edge)(Off x u Edge)Tail);congruence.
Qed.
Definition account_site(q:prog 64)(t:S):Prop:=q=get_account \/q=commit ->Pk t /\exists key,has_word t(strlit "addr")key /\Key t key.
Definition storage_site(q:prog 64)(t:S):Prop:=q=clear_storage ->Pk t.
Lemma get_below (en:S) x u:mapped en ->child_run get_account en x u ->excludes_site account_mark account_quiet x=true.
Proof.
intros M Edge;inversion Edge;subst.
- match goal with E:Qz81.entry_call _ _ _ _ _ _ |- _=>exact(excluded_body account_mark account_quiet account_closed _ _ _ _ _ _(proj1 M)E eq_refl) end.
- exact(eq_refl:excludes_site account_mark account_quiet(match get_account with DecCall _ _ _ _ b=>b|_=>panLang.Skip end)=true).
Qed.
Lemma commit_below (en:S) x u:child_run commit en x u ->excludes_site account_mark account_quiet x=true.
Proof. intro Edge;inversion Edge;subst;vm_compute;reflexivity. Qed.
Lemma clear_below (en:S) x u:child_run clear_storage en x u ->excludes_site storage_mark storage_quiet x=true.
Proof. intro Edge;inversion Edge;subst;vm_compute;reflexivity. Qed.


Lemma get_entry (en:S) key:mapped en ->Pk en ->Key en key ->has_word en(strlit "addr")key ->marked account_mark account_site get_account en.
Proof.
intros M P K A;refine(self_marked account_mark account_quiet account_site get_account en account_closed M(fun x u E=>get_below en x u M E)_).
intros _ _;exact(conj P(ex_intro _ key(conj A K))).
Qed.
Lemma commit_entry (en:S) key:mapped en ->Pk en ->Key en key ->has_word en(strlit "addr")key ->marked account_mark account_site commit en.
Proof.
intros M P K A;refine(self_marked account_mark account_quiet account_site commit en account_closed M(commit_below en)_).
intros _ _;exact(conj P(ex_intro _ key(conj A K))).
Qed.
Lemma storage_entry (en:S):mapped en ->Pk en ->marked storage_mark storage_site clear_storage en.
Proof. intros M P;exact(self_marked storage_mark storage_quiet storage_site clear_storage en storage_closed M(clear_below en)(fun _ _=>P)). Qed.
Lemma destroy_entry (en:S) key:mapped en ->Pk en ->Key en key ->has_word en(strlit "addr")key ->marked storage_mark storage_site destroy_account en.
Proof.
intros M P K A;refine(marked_walk storage_mark storage_quiet storage_site storage_closed en key destroy_account no_prog destroy_call clear_call M P A destroy_walk _ _ ltac:(intros;discriminate)).
- intros p u f args b ls rt Name Here At Iu Enter;pose proof(path_mapped _ _ _ _ M At)as Mu.
unfold destroy_call in Name;rewrite orb_true_iff,!andb_true_iff in Name;destruct Name as[((F0 & First) & Len)|((F0 & First) & Len)];apply bool_decide_spec in F0;subst f.
+ destruct(account_operand O ws item bs pl rows n bo arr tx log buf msg fence first en u key _ args b ls rt clear_storage 1 First Len(proj1(proj2(proj2 account_decls)))(or_introl eq_refl)Mu K Iu Enter)as(-> & Me & Pe & _).
exact(destroy_storage_rule O ws item bs pl rows n bo arr tx log buf msg fence first Layout _ Me Pe).
+ destruct(account_operand O ws item bs pl rows n bo arr tx log buf msg fence first en u key _ args b ls rt set_account 2 First Len(proj1(proj2 account_decls))(or_intror eq_refl)Mu K Iu Enter)as(-> & Me & Pe & Ke & Ae).
exact(set_account_rule O ws item bs pl rows n bo arr tx log buf msg fence first Layout _ key Me Pe Ke Ae).
- intros p u f args b ls rt Name Here At Iu Enter;pose proof(path_mapped _ _ _ _ M At)as Mu.
unfold clear_call in Name;rewrite !andb_true_iff in Name;destruct Name as((F0 & First) & Len);apply bool_decide_spec in F0;subst f.
destruct(account_operand O ws item bs pl rows n bo arr tx log buf msg fence first en u key _ args b ls rt clear_storage 1 First Len(proj1(proj2(proj2 account_decls)))(or_introl eq_refl)Mu K Iu Enter)as(-> & Me & Pe & _).
exact(storage_entry _ Me Pe).
Qed.
Lemma commit_storage (en:S) key:mapped en ->Pk en ->Key en key ->has_word en(strlit "addr")key ->marked storage_mark storage_site commit en.
Proof.
intros M P K A;refine(marked_walk storage_mark storage_quiet storage_site storage_closed en key commit no_prog commit_call destroy_only M P A commit_walk _ _ ltac:(intros;discriminate)).
- intros p u f args b ls rt Name Here At Iu Enter;pose proof(path_mapped _ _ _ _ M At)as Mu.
unfold commit_call in Name;rewrite orb_true_iff,!andb_true_iff in Name;destruct Name as[((F0 & First) & Len)|((F0 & First) & Len)];apply bool_decide_spec in F0;subst f.
+ destruct(account_operand O ws item bs pl rows n bo arr tx log buf msg fence first en u key _ args b ls rt destroy_account 1 First Len(proj1(proj2(proj2(proj2 account_decls))))(or_introl eq_refl)Mu K Iu Enter)as(-> & Me & Pe & Ke & Ae).
exact(destroy_account_rule O ws item bs pl rows n bo arr tx log buf msg fence first Layout _ key Me Pe Ke Ae).
+ destruct(account_operand O ws item bs pl rows n bo arr tx log buf msg fence first en u key _ args b ls rt set_account 2 First Len(proj1(proj2 account_decls))(or_intror eq_refl)Mu K Iu Enter)as(-> & Me & Pe & Ke & Ae).
exact(set_account_rule O ws item bs pl rows n bo arr tx log buf msg fence first Layout _ key Me Pe Ke Ae).
- intros p u f args b ls rt Name Here At Iu Enter;pose proof(path_mapped _ _ _ _ M At)as Mu.
unfold destroy_only in Name;rewrite !andb_true_iff in Name;destruct Name as((F0 & First) & Len);apply bool_decide_spec in F0;subst f.
destruct(account_operand O ws item bs pl rows n bo arr tx log buf msg fence first en u key _ args b ls rt destroy_account 1 First Len(proj1(proj2(proj2(proj2 account_decls))))(or_introl eq_refl)Mu K Iu Enter)as(-> & Me & Pe & Ke & Ae).
exact(destroy_entry _ key Me Pe Ke Ae).
Qed.
Lemma commits_plain p:commits p=true ->account_mark p=false /\storage_mark p=false.
Proof. intro H;destruct p;try discriminate H;destruct p1;try discriminate H;destruct o as[[[?|][?|]]|];try discriminate H;destruct p2;try(cbn in H;repeat match type of H with context[match ?x with _=>_ end]=>destruct x;try discriminate H end);split;reflexivity. Qed.

Section Writers.
Variables start caller:S.
Hypothesis M0:mapped start.
Hypothesis Base:base_addr start=n2w sourceBase.
Hypothesis Root:reached Qz1e.entry_call start message_continuation caller.
Hypothesis Query:forall s key ret t,reached receipt_prefix caller query s ->Pk s ->has_word s(strlit "addr")key ->Key s key ->
evaluate(query,s)=(Some(panSem.Return ret),t) ->Pk t /\keep s t.
Section Body.
Variables (en:S)(key:word 64)(p:prog 64).
Hypothesis In0:List.In p[create;clear_account].
Hypothesis Here0:at_prefix start caller p en.
Hypothesis P:Pk en.
Hypothesis K:Key en key.
Hypothesis A:has_word en(strlit "addr")key.
Lemma body_mapped:mapped en.
Proof. exact(prefix_mapped start caller M0 _ _ Here0). Qed.
Lemma body_get q u f args b ls rt:get_call f args=true ->calls_here q f args ->reached p en q u ->Inv en key u ->Qz81.entry_call u f args b ls rt ->
at_prefix start caller b(set_locals ls(dec_clock u)) /\b=get_account /\mapped(set_locals ls(dec_clock u)) /\Pk(set_locals ls(dec_clock u)) /\
Key(set_locals ls(dec_clock u))key /\has_word(set_locals ls(dec_clock u))(strlit "addr")key.
Proof.
intros Name Here At Iu Enter;split.
- refine(prefix_inside start caller _ _ _ _ Here0 _);eapply reached_child;[exact At|].
destruct q;cbn[Qz31e.calls_here]in Here;try contradiction;destruct Here as[-> ->];
[exact(called_run _ _ _ _ _ _ _ Enter)|exact(bound_run _ _ _ _ _ _ _ _ _ Enter)].
- unfold get_call in Name;apply andb_true_iff in Name as(F0 & Name);apply bool_decide_spec in F0;subst f;apply andb_true_iff in Name as(First & Len).
exact(account_operand O ws item bs pl rows n bo arr tx log buf msg fence first en u key _ args b ls rt get_account 1 First Len
(proj2(proj2(proj2 lookup_decls)))(or_introl eq_refl)(path_mapped _ _ _ _ body_mapped At)K Iu Enter).
Qed.
Lemma body_storage q u f args b ls rt:storage_only f args=true ->reached p en q u ->Inv en key u ->Qz81.entry_call u f args b ls rt ->
b=clear_storage /\mapped(set_locals ls(dec_clock u)) /\Pk(set_locals ls(dec_clock u)).
Proof.
intros Name At Iu Enter;pose proof(path_mapped _ _ _ _ body_mapped At)as Mu;apply bool_decide_spec in Name;subst f.
destruct(entry_shape u _ _ b ls rt _ _ _(proj1 Mu)Enter(proj1(proj2(proj2 account_decls))))as(-> & _).
exact(conj eq_refl(conj(entry_mapped u ls Mu)(entry_packet O ws item bs pl rows n bo arr tx log buf msg fence first u ls(proj1 Iu)))).
Qed.
Lemma body_calls q u f args b ls rt:account_calls f args=true ->calls_here q f args ->reached p en q u ->Inv en key u ->
Qz81.entry_call u f args b ls rt ->Rule b(set_locals ls(dec_clock u)).
Proof.
intros Name Here At Iu Enter;unfold account_calls in Name;destruct(bool_decide(f=strlit "get_account"))eqn:F0.
- assert(N1:get_call f args=true)by(unfold get_call;rewrite F0;exact Name).
destruct(body_get q u f args b ls rt N1 Here At Iu Enter)as(Edge & -> & Me & Pe & Ke & Ae).
exact(get_account_rule O ws item bs pl rows n bo arr tx log buf msg fence first Layout start caller M0 Base Query _ key Edge Pe Ke Ae).
- destruct(body_storage q u f args b ls rt Name At Iu Enter)as(-> & Me & Pe);exact(destroy_storage_rule O ws item bs pl rows n bo arr tx log buf msg fence first Layout _ Me Pe).
Qed.
Theorem body_accounts:marked account_mark account_site p en.
Proof.
pose proof account_entry_walks as W;rewrite List.forallb_forall in W;specialize(W p In0).
refine(marked_walk account_mark account_quiet account_site account_closed en key p _ account_calls get_call body_mapped P A W body_calls _ _).
- intros q u f args b ls rt Name Here At Iu Enter.
destruct(body_get q u f args b ls rt Name Here At Iu Enter)as(_ & -> & Me & Pe & Ke & Ae);exact(get_entry _ key Me Pe Ke Ae).
- intros q s C At Is.
exact(marked_copy account_mark account_quiet account_site account_closed commit_entry(fun q H=>proj1(commits_plain q H))(fun _ _ _=>eq_refl)(fun _=>eq_refl)s key q
(path_mapped _ _ _ _ body_mapped At)(proj1 Is)(inv_key O ws item bs pl rows n bo arr tx log buf msg fence first en key s K Is)(proj2(proj2 Is))C).
Qed.
Theorem body_storages:marked storage_mark storage_site p en.
Proof.
pose proof storage_entry_walks as W;rewrite List.forallb_forall in W;specialize(W p In0).
refine(marked_walk storage_mark storage_quiet storage_site storage_closed en key p _ account_calls storage_only body_mapped P A W body_calls _ _).
- intros q u f args b ls rt Name Here At Iu Enter.
destruct(body_storage q u f args b ls rt Name At Iu Enter)as(-> & Me & Pe);exact(storage_entry _ Me Pe).
- intros q s C At Is.
exact(marked_copy storage_mark storage_quiet storage_site storage_closed commit_storage(fun q H=>proj2(commits_plain q H))(fun _ _ _=>eq_refl)(fun _=>eq_refl)s key q
(path_mapped _ _ _ _ body_mapped At)(proj1 Is)(inv_key O ws item bs pl rows n bo arr tx log buf msg fence first en key s K Is)(proj2(proj2 Is))C).
Qed.
End Body.

Variable cut:S.
Hypothesis Entries:writer_entries O ws item bs pl rows n bo arr tx log buf msg fence first caller.
Hypothesis Run:evaluate(receipt_prefix,caller)=(None,cut).
Lemma writer_origin q u f args b ls rt:account_writer f args=true ->calls_here q f args ->reached receipt_prefix caller q u ->
Qz81.entry_call u f args b ls rt ->exists key,List.In b[create;clear_account] /\at_prefix start caller b(set_locals ls(dec_clock u)) /\
Pk(set_locals ls(dec_clock u)) /\Key(set_locals ls(dec_clock u))key /\has_word(set_locals ls(dec_clock u))(strlit "addr")key.
Proof.
intros Name Here At Enter;destruct(Entries q u f args b ls rt Name Here At Enter)as(Pu & key & Ku & Au);exists key.
pose proof(path_mapped _ _ _ _ (path_mapped _ _ _ _ M0 Root)At)as Mu.
split;[|split;[split|split;[exact(entry_packet O ws item bs pl rows n bo arr tx log buf msg fence first u ls Pu)|split;[exact(entry_key bs tx log msg fence first u ls key Ku)|exact Au]]]].
- unfold account_writer in Name;apply orb_true_iff in Name as[N0|N0];apply bool_decide_spec in N0;subst f.
+ destruct(entry_shape u _ _ b ls rt _ _ _(proj1 Mu)Enter(proj1(proj2 credit_decls)))as(-> & _);left;reflexivity.
+ destruct(entry_shape u _ _ b ls rt _ _ _(proj1 Mu)Enter(proj2(proj2 credit_decls)))as(-> & _);right;left;reflexivity.
- eapply reached_child;[exact At|].
destruct q;cbn[Qz31e.calls_here]in Here;try contradiction;destruct Here as[-> ->];
[exact(called_run _ _ _ _ _ _ _ Enter)|exact(bound_run _ _ _ _ _ _ _ _ _ Enter)].
- exact(reached_trans _ _ _ _ _ _ Root(before_mark_call_origins _ _ _ _ _ _ _ _ _ _ At Here Enter)).
Qed.
Theorem prefix_accounts q t:reached receipt_prefix caller q t ->account_mark q=true ->account_site q t.
Proof.
refine(walk_sound[]account_mark account_quiet store_leaf no_prog(fun _ _=>true)account_writer receipt_prefix caller(fun _=>True)account_site(proj1(path_mapped _ _ _ _ M0 Root))account_closed
_ _ _ _ _ receipt_prefix(proj1 prefix_entry_walks)caller q t(reached_root _ _)(none_unstopped _ _ _ Run)Logic.I).
all:try(intros;exact Logic.I);try(intros;discriminate).
intros q0 u f args b ls rt v z Name Here At _ Enter Ev.
destruct(writer_origin q0 u f args b ls rt Name Here At Enter)as(key & I & Edge & Pe & Ke & Ae).
exact(body_accounts _ key b I Edge Pe Ke Ae(return_unstopped _ _ _ _ Ev)).
Qed.
Theorem prefix_storages q t:reached receipt_prefix caller q t ->storage_mark q=true ->storage_site q t.
Proof.
refine(walk_sound[]storage_mark storage_quiet store_leaf no_prog(fun _ _=>true)account_writer receipt_prefix caller(fun _=>True)storage_site(proj1(path_mapped _ _ _ _ M0 Root))storage_closed
_ _ _ _ _ receipt_prefix(proj2 prefix_entry_walks)caller q t(reached_root _ _)(none_unstopped _ _ _ Run)Logic.I).
all:try(intros;exact Logic.I);try(intros;discriminate).
intros q0 u f args b ls rt v z Name Here At _ Enter Ev.
destruct(writer_origin q0 u f args b ls rt Name Here At Enter)as(key & I & Edge & Pe & Ke & Ae).
exact(body_storages _ key b I Edge Pe Ke Ae(return_unstopped _ _ _ _ Ev)).
Qed.
(* The three helper entries, at the callee's own first state. *)
Theorem helper_entries:
(forall x,reached receipt_prefix caller get_account x ->Pk x /\exists key,has_word x(strlit "addr")key /\Key x key) /\
(forall x,reached receipt_prefix caller commit x ->Pk x /\exists key,has_word x(strlit "addr")key /\Key x key) /\
(forall x,reached receipt_prefix caller clear_storage x ->Pk x).
Proof.
pose proof(f_equal(fun p=>fst(fst p))mark_bodies:account_mark get_account=true)as M1.
pose proof(f_equal(fun p=>snd(fst p))mark_bodies:account_mark commit=true)as M2.
pose proof(f_equal snd mark_bodies:storage_mark clear_storage=true)as M3.
split;[|split];intros x At.
- exact(prefix_accounts _ x At M1(or_introl eq_refl)).
- exact(prefix_accounts _ x At M2(or_intror eq_refl)).
- exact(prefix_storages _ x At M3 eq_refl).
Qed.
End Writers.


Section Closed.
Variables (be0 rcs skey fee:word 64)(j:N)(raw rd stb sd:word 64)(rn rc sn sc:N)(out del:word 64).
Variables (input:Basic.InputBlob)(ctxt:list (stcname * struct_info))(s0:S)(k lower:N)(caller cut:S).
Let start:=set_clock k s0.
Hypothesis D:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0.
Hypothesis M0:mapped start.
Hypothesis Base:base_addr start=n2w sourceBase.
Hypothesis Root:reached Qz1e.entry_call start message_continuation caller.
Hypothesis U:unpaired_releases_from Qz1e.entry_call start lower.
Hypothesis Pairs:saved_pair_words Qz1e.entry_call start lower.
Hypothesis World:witness_cache_after_workspaces start ws.
Hypothesis Storage:prefix_storage O item bs bo arr tx log msg fence first be0 rcs skey fee j raw rd stb sd rn rc sn sc out del caller.
Hypothesis P:Pk caller.
Hypothesis Run:evaluate(receipt_prefix,caller)=(None,cut).
Hypothesis Time:lower<=clock cut.

Definition helper_key (x:S):=exists key,has_word x(strlit "addr")key /\
(Qz1ebf.separated_block_account_key bs key \/reserved_address_key x bs tx msg fence first key).
Theorem receipt_prefix_helpers:
(forall x,reached receipt_prefix caller get_account x ->Pk x /\helper_key x) /\
(forall x,reached receipt_prefix caller commit x ->Pk x /\helper_key x) /\
(forall x,reached receipt_prefix caller clear_storage x ->Pk x).
Proof.
pose proof(prefix_query O ws item bs pl rows n bo arr tx log buf msg fence first input ctxt s0 k lower caller cut D Root U Pairs World Layout Run Time)as Query.
pose proof(prefix_held O ws item bs pl rows n bo arr tx log buf msg fence first input ctxt s0 k lower caller cut D M0 Base Root U Pairs World Layout Run Time)as Held.
pose proof(prefix_entries O ws item bs pl rows n bo arr tx log buf msg fence first be0 rcs skey fee j raw rd stb sd rn rc sn sc out del Layout(proj1 World)start caller cut M0 Base Root Query Held Storage P Run)as Entries.
destruct(helper_entries start caller M0 Base Root Query cut Entries Run)as(A & B & C).
assert(Form:forall x,(exists key,has_word x(strlit "addr")key /\Key x key) ->helper_key x).
{ intros x(key & E & [K|K]);exists key;split;[exact E|left;exact K|exact E|right;exact K]. }
split;[|split;[|exact C]];intros x At;[destruct(A x At)as(Px & Ex)|destruct(B x At)as(Px & Ex)];exact(conj Px(Form x Ex)).
Qed.
End Closed.
End Entries.
End Qz3825.

Module Qz3826.
Import Base Classical.
Import finite_map alist.
Import list.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qz5 Qz3 Qze1 Qz81 Qz1e Qz318 Qz6ad Qz5ff Qz32a.
Import words.
Import Qz600 Qz5bf Qz3ad.
Import Qz382 Qz1c3 Qz876 Qz32a.
Import Qzfda Qz5f7 Qz5d5 Qz323 Qz2e0 Qzc5e Qz63 Qz4f Qz18 Qz333 Qz3ac Qzf7 Qz318 Qz31e Qz8b8 Qz2ac Qz4f9 Qz31b Qz44a Qz459 Qz454 Qzfe9 Qz1044 Qz67 Qz1 Qz159.
Import lemmas.
Import panProps.
Import Parameters.
Open Scope N_scope.
Import Qz104c Qzc5b Qzc5a Qze6 Qz50 Qzd4 Qz8c Qz42 Qz40 Qz17c Qz150.
Import Qz104d Qz281c Qz2e42 Qz105d Qz105a Qzfe6 Qz5fa Qz3b3 Qze3.
Local Opaque guestAst guest_table message_wrapper message_continuation.
Import Qz2e43 Qz15eb Qz281c Qz106c Qz1050 Qz104f Qzfed Qze74 Qz160b Qzfdf Qzfda Qz4a Qz479 Qz3ac.
Local Opaque guestAst guest_table message_wrapper message_continuation.
(* The two marked receipt field stores are the only field_store_mark sites reachable from the
   receipt prefix. *)
Import Qz378 Qz2e44 Qz2e45 Qz105c.
Import Qz1655 Qz15ec Qzd1f Qz44f Qz5be Qz333.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Theorem count_receipt_fields (start first site ret:S) out bo arr rcs frame:
let caller:=set_var(strlit "out")(ValWord out)(set_locals(locals site)ret)in
mapped start ->mapped caller ->reached Qz1e.entry_call start invoke_message site ->
FLOOKUP(globals caller)(strlit "bo")=Some(ValWord bo) ->
encoded_descriptor_seed start first bo arr ->gas_cell first bo 32=Word rcs ->
field_word bo rcs caller ->w2n arr<=w2n out ->w2n out+96<=dimword 64 ->
pointer_property(above_floor(w2n out+96))caller ->receipt_sponge caller out ->
w2n sponge_frontier<=w2n bo ->
(forall p args,calls_here p (strlit "create_ether") args ->
preserves_invocation receipt_prefix caller (field_word bo rcs) p (strlit "create_ether") args) ->
(forall a,cells frame a ->w2n a+8<=w2n bo+88) ->
receipt_fields_separate caller frame.
Proof.
intros caller M Mc Site Bo
(pub & count & txs & ptr & Pub & Count & (_ & _ & _ & Fields) & Gap & Above & Room)
Cell Init Order Fit Floor Sponge Front Create Cells high u dst At D a Own.
destruct(Fields 32 ptr ltac:(cbn;tauto))as(_ & _ & E);unfold gas_cell in E,Cell;rewrite Cell in E;injection E as <-.
pose proof(proj1 Mc)as Cc.
destruct(receipt_store_ordinal high start site ret u out M Cc Site At)
as(pub2 & n2 & j & Pub2 & N2 & Id & _ & Lt).
pose proof(unique_receipt_allocation start pub2 pub(proj1 M)Pub2 Pub)as ->.
unfold has_word in N2,Count;rewrite Count in N2;injection N2 as <-.
assert(IdC:has_word caller(strlit "index")(n2w j))by(unfold has_word;rewrite <-(reached_receipt_index high caller u Cc At);exact Id).
pose proof(field_destinations_from_room caller bo rcs out j (w2n count) Cc Bo IdC Lt ltac:(lia) ltac:(lia))as Dest.
pose proof(field_word_to_store caller bo rcs out Mc Bo ltac:(lia) Fit Floor Sponge Front Create Dest high u At Init)as Keep.
destruct(receipt_field_value high u j dst Id D)as(b & p & Bu & Read & Addr).
rewrite(proj2(reached_keeps_key _ _ (proj1 block_output_name_checked) _ _ _ _ Cc receipt_keeps_block_name At)),Bo in Bu.
injection Bu as <-;unfold gas_cell in Read;unfold field_word in Keep;rewrite Keep in Read;injection Read as <-.
subst dst;pose proof(Cells a Own);intro Eq;apply(f_equal w2n)in Eq;destruct high;rewrite frame_slot_offset in Eq by lia;lia.
Qed.
End Qz3826.

Module Qz3827.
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
Import Qze1 Qz23 Qz18cb Qz1773 Qzc14 Qz144c Qzc5f Qz144b Qz101e Qz1011 Qzc5b Qzc5a Qz81 Qz31e Qz1010 Qz1 Qz1e Qz18 Qz5 Qz3 Qze3 Qz450 Qz5d5 Qz6f8 Qz8ad Qz4f Qz159 Qz67 Qz18d3 Qz4a.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import Qz104d Qz32b Qz31f Qz1c3 Qzfdf Qz51 Qz50 Qz8c Qzd4 Qz44f Qz330 Qz44a Qzfda Qz17c Qz4a.
Import Qz18d4 Qz1c2 Qz173 Qzc5a.
Import Qz18e1 Qz18e2 Qz323 Qz2ac Qz18e3 Qz41a Qz38a.
Import Qz64f Qz1443 Qzfe7 Qz600 Qz18dd Qz18d9 Qz1934 Qz3ad Qz3ac Qz3ab Qzfec Qzfea Qz64e.
Import Qz1453 Qz9e Qz18de Qz18df Qze0 Qz54.
Import Qz1454 Qz1938 Qz1939 Qz193a Qzbb3 Qzbb4 Qz1906 Qz18d5 Qz18d7 Qzb5b.
Import Qz144e Qz18b6 Qz770 Qzded Qz74 Qz150.

Import Qz193b Qz193c Qz105c Qz105e Qz1044 Qz1058 Qz710 Qzfeb.

Import Qz193d Qz104c Qzfe9.
Import Qz1947 Qz1946 Qz1128 Qz184 Qz1af.
Import Qz1948 Qz40 Qz2d2 Qz69f.
Import Qz1c Qz64.
Import Qz1949 Qz5f3 Qz1c5 Qz318.
Import Qz4f9.
Import Qz194d Qz2e49 Qz2e48 Qz1371 Qz378.
Import Qz2e4b Qz164d Qz2e4e Qz2e4f Qz1623.
Import Qz2e50 Qz194f Qz2e51 Qz2e4a Qz164b Qzfe6 Qzfc ProtectedGlobal Qz2b5 Qz382 Qz194e Qz194c Qze50 Qz1393.
Import Qz2e52 Qz1043.
Import Qz2e57 Qz3677 Qzd57 Qzd1f Qz3678.
Import HostMemory.
Open Scope N_scope.

(* Changing only the array pointer would break the reconstructed catalog.
   Hence the read set must cover it, even when supplied abstractly. *)
Lemma count_array_read {F}(s:state 64 F) hp bs pl rows n bo arr c read:
heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->
receipt_read_set s hp bs pl rows n bo arr c read ->read(bo+n2w 56)%w.
Proof.
intros Ptr Fit (_ & _ & Restore).
apply NNPP;intro Miss.
set(t:=set_memory (combin.UPDATE (bo+n2w 56)%w (panSem.Word(n2w 0)) (memory s)) s).
assert(Keep:forall a,read a ->memory t a=memory s a).
{ intros a A;unfold t;cbn [memory set_memory];rewrite combin.APPLY_UPDATE_THM.
destruct(decide _);congruence. }
destruct(Restore t hp Ptr ltac:(lia) eq_refl eq_refl Keep ltac:(intros;reflexivity))
as(_ & (idx & h & key & log & bs0 & tab & _ & _ & _ & _ & _ & _ & _ & Gap & (_ & _ & _ & Fields) & _) & _).
destruct(Fields 56 arr ltac:(cbn;auto))as(_ & _ & Value).
unfold gas_cell,t in Value;cbn [memory set_memory]in Value;rewrite combin.APPLY_UPDATE_THM in Value.
destruct(decide _)in Value;[|congruence].
injection Value as <-;change(w2n(n2w 0:word 64))with 0 in Gap;lia.
Qed.

Theorem count_slots_from_loop {F}(caller:state 64 F)bo arr pl rows n bs frame:
mapped caller ->
(forall s,caller_path raw_loop_parent (Seq raw_log_loop after_raw_loop)s(receipt_part false)caller ->
exists c raw stable read,receipt_catalog_pair s bo arr pl rows n bs c raw stable read /\forall a,cells frame a ->read a) ->
receipt_vector_slots caller frame.
Proof.
intros M Seed flag tail u ptr Path Operand.
set(q:=DecCall(list_slot_name flag)One(strlit "lst_push")(receipt_list_args flag)tail)in *.
destruct stable_loop_routes as(Owner & Replace & Marked & _ & Safe & _).
assert(Origin:forall mark,forallb(excluded_entry mark outside_transaction)(functions guestAst)=true ->
enclosing_on_spine raw_loop_parent mark outside_transaction receipt_prefix=Some(Seq raw_log_loop after_receipt_rows) ->
mark q=true ->exists s c raw stable read,mapped s /\receipt_catalog_pair s bo arr pl rows n bs c raw stable read /\
(forall a,cells frame a ->read a) /\reached(Seq raw_log_loop after_receipt_rows)s q u).
{ intros mark Closed Which Hit;destruct(enclosing_on_spine_sound raw_loop_parent mark outside_transaction Closed _ _ Which caller u _ (proj1 M) Path Hit)as(s & Prefix & Within).
destruct(Seed s (replaced_caller_path raw_loop_parent (Seq raw_log_loop after_raw_loop) _ _ _ _ Prefix eq_refl _ Replace))as(c & raw & stable & read & Pair & Covers).
exists s,c,raw,stable,read;exact(conj(path_mapped _ _ _ _ M(cut_path_reaches _ _ _ _ _ Prefix))(conj Pair(conj Covers Within))). }
assert(Mu:mapped u)by exact(path_mapped _ _ _ _ M Path).
enough(Live:exists read,vector_storage_frame u ptr read /\forall a,cells frame a ->read a).
{ destruct Live as(read & Vec & Covers);intros z rv Run;destruct(separated_storage_slot u ptr read Mu Vec z rv Run)as(slot & V & K).
exists slot;split;[exact V|intros a W;exact(K a(Covers a W))]. }
destruct flag.
- pose proof(proj1 ProofBatch0077.Qz194f.exclude_stable_push)as Closed.
destruct(Origin stable_push_mark Closed Owner eq_refl)as(s & c & raw & stable & read & Ms & Pair & Covers & Within).
destruct(reach_first _ _ _ _ Within)as[(E & _)|(p & v & Edge & Next)];[discriminate E|].
inversion Edge;subst.
+ exfalso;pose proof(excluded_reach _ _ Closed _ _ _ _ (child_code _ _ _ _ (proj1 Ms)Edge) Safe Next)as Off;discriminate Off.
+ match goal with Run:evaluate(raw_log_loop,_)=(None,_)|-_=>
pose proof(raw_loop_catalog_pair _ _ _ _ _ _ _ _ _ _ _ _ Ms Pair Run)as After;
pose proof(mapped_preserved _ _ _ _ Run Ms)as Mv end.
destruct(enclosing_on_spine_sound stable_push_mark stable_push_mark outside_transaction Closed _ _ Marked
_ _ _ (proj1 Mv) Next eq_refl)as(entry & Keep & Nested).
pose proof(path_mapped _ _ _ _ Mv(cut_path_reaches _ _ _ _ _ Keep))as Ment.
pose proof(stable_root_only _ _ _ (proj1 Ment) Nested eq_refl)as Eq;subst u.
exists read;split;[exact(stable_storage_after_rows _ _ _ _ _ _ _ _ _ _ _ _ _ Mv After Keep Operand)|exact Covers].
- destruct raw_loop_receipt_path as(RawOwner & No);pose proof(proj1 raw_push_closed)as Closed.
destruct(Origin raw_push_mark Closed RawOwner eq_refl)as(s & c & raw & stable & read & Ms & Pair & Covers & Within).
destruct(reach_first _ _ _ _ Within)as[(E & _)|(p & v & Edge & Next)];[discriminate E|].
inversion Edge;subst.
+ destruct(reached_raw_catalog_storage _ u _ bo arr pl rows n bs c raw read Ms (proj1 Pair) Next eq_refl)as(Bo & (Dom & Ptr) & _ & Vec & _).
pose proof(read_stored_scalar u _ _ _ (gas_address_eval u _ _ _ Bo) Dom Ptr)as E.
change(eval u(gas_load(strlit "bo")(list_slot_offset false))=Some(ValWord raw))in E;rewrite E in Operand;injection Operand as <-.
exists read;auto.
+ exfalso;pose proof(excluded_reach _ _ Closed _ _ _ _ (child_code _ _ _ _ (proj1 Ms)Edge) No Next)as Off;discriminate Off.
Qed.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Definition count_cell (bs bo a:word 64):=
w2n a+8<=w2n bs \/a=(bo+n2w 56)%w \/a=(bo+n2w 64)%w.

Theorem count_receipt_slots (start caller:S)bo arr pl rows n bs frame:
mapped caller ->loop_cache_layout start caller bo arr pl rows n bs ->
(forall a,cells frame a ->count_cell bs bo a) ->receipt_vector_slots caller frame.
Proof.
intros M Layout Cells.
apply(count_slots_from_loop caller bo arr pl rows n bs frame M).
intros s Path;destruct(Layout s Path)as(c & raw & stable & read & hp & Pair & H & Live & Cover).
exists c,raw,stable,read;split;[exact Pair|].
pose proof Pair as((_ & _ & _ & (h & data & count & cap & A & _ & _ & _ & _ & (_ & Limit) & _) &
base & P & Cat) & _).
unfold heap_ptr_at in A,P;rewrite H in A,P;injection A as <-;injection P as <-.
intros a Own;destruct(Cells a Own)as[Low|[->| ->]].
- apply Cover;right;now left.
- exact(count_array_read s hp bs pl rows n bo arr c read H Limit Cat).
- exact(proj1(proj2 Cat)).
Qed.
End Qz3827.

Module Qz3828.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qz18 Qz378 Qz81 Qze1 Qz5 Qzfed Qz2e41 Qz1d7a Qz1644 Qz67 Qz4a Qz17c Qzfda Qzfe6 Qz615 Qz479 Qz333 Qz5be Qz31e Qz8c Qz2ac Qz3ac Qze6 Qz600 Qz54 Qz2e46 Qz106c Qz160c Qz105c Qz44f Qz2e45 Qz105d Qz1609.
Open Scope N_scope.
Local Opaque evaluate.

Import HostMemory.
Import Qz3827 Qz3677 Qz2e55 Qz2e47.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Theorem count_prefix_frame (start s t:S) bo out arr pl rows n bs frame:
mapped s ->FLOOKUP(globals s)(strlit "bo")=Some(ValWord bo) ->
w2n bs+80<=w2n bo ->w2n bo+88<=w2n out ->pointer_property(above_floor(w2n out+96))s ->
receipt_sponge s out ->loop_cache_layout start s bo arr pl rows n bs ->
(forall a,cells frame a ->w2n sponge_frontier<=w2n a /\count_cell bs bo a) ->
older_receipt_field_accounts s frame ->evaluate(receipt_prefix,s)=(None,t) ->
holds frame(memory s) ->holds frame(memory t).
Proof.
intros M Bo Order Space Floor Sponge Loop Cells (Field & Calls0) Run.
pose proof(w2n_lt out)as Fit.
assert(Window:frame_window frame(w2n sponge_frontier)(w2n out)).
{ intros a A;destruct(Cells a A)as(L & [E|[E|E]]);split;try assumption;try lia;
rewrite E,frame_slot_offset by lia;lia. }
pose proof(receipt_mutations_and_fields s out frame M Floor Sponge Window Field
(count_receipt_slots start s bo arr pl rows n bs frame M Loop (fun a A=>proj2(Cells a A))) Calls0)as Sites.
destruct(settlement_existing_writers s out frame M Floor
(fun a Own=>proj2(Window a Own)) Sites)as(Rest & Calls).
apply(receipt_prefix_frame_from_sites s t frame (proj1 M));[|exact Calls|exact Run].
intros p In Store;destruct(receipt_block_store p)eqn:Counter;[|exact(Rest p In Store Counter)].
assert(Member:List.In p(filter receipt_block_store(invariant_sites receipt_leaf receipt_prefix)))
by(apply filter_In;auto).
rewrite receipt_counter_sites_checked in Member;apply in_map_iff in Member as([n0 name] & <- & Site).
assert(Small:n0<=48).
{ cbn [receipt_counters List.In] in Site;destruct Site as[E|[E|[E|[E|[]]]]];injection E as <- <-;lia. }
intros u r v At Live Write Flow;apply(holds_local frame(memory u));[|exact Live].
intros a Own;pose proof(proj2(reached_keeps_key _ _ (proj1 block_output_name_checked) _ _ _ _ (proj1 M)
(eq_refl:keeps_key(strlit "bo")outside_block_callers receipt_prefix=true) At))as Name.
destruct(proj2(Cells a Own))as[Low|[->| ->]].
- assert(Before:w2n a<w2n(bo+n2w n0)%w)by(rewrite frame_slot_offset by lia;lia).
exact(proj2(proj2(mapped_store_effect_before u v _ _ (bo+n2w n0)%w a r
(path_mapped _ _ _ _ M At)(gas_address_eval u _ bo n0 (eq_trans Name Bo)) Before Write))).
- exact(receipt_counter_other_word u v bo 56 n0 name r (eq_trans Name Bo) ltac:(lia) ltac:(lia) ltac:(lia) Write).
- exact(receipt_counter_other_word u v bo 64 n0 name r (eq_trans Name Bo) ltac:(lia) ltac:(lia) ltac:(lia) Write).
Qed.
End Qz3828.

Module Qz3829.
Import Base Classical.
Import finite_map alist.
Import list.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qz5 Qz3 Qze1 Qz81 Qz1e Qz318 Qz6ad Qz5ff Qz32a.
Import words.
Import Qz600 Qz5bf Qz3ad.
Import Qz382 Qz1c3 Qz876 Qz32a.
Import Qzfda Qz5f7 Qz5d5 Qz323 Qz2e0 Qzc5e Qz63 Qz4f Qz18 Qz333 Qz3ac Qzf7 Qz318 Qz31e Qz8b8 Qz2ac Qz4f9 Qz31b Qz44a Qz459 Qz454 Qzfe9 Qz1044 Qz67 Qz1 Qz159.
Import lemmas.
Import panProps.
Import Parameters.
Open Scope N_scope.
Import Qz104c Qzc5b Qzc5a Qze6 Qz50 Qzd4 Qz8c Qz42 Qz40 Qz17c Qz150.
Import Qz104d Qz281c Qz2e42 Qz105d Qz105a Qzfe6 Qz5fa Qz3b3 Qze3.
Local Opaque guestAst guest_table message_wrapper message_continuation.
Import Qz2e43 Qz15eb Qz281c Qz106c Qz1050 Qz104f Qzfed Qze74 Qz160b Qzfdf Qzfda Qz4a Qz479 Qz3ac.
Local Opaque guestAst guest_table message_wrapper message_continuation.
(* The two marked receipt field stores are the only field_store_mark sites reachable from the
   receipt prefix. *)
Import Qz378 Qz2e44 Qz2e45 Qz105c.
Import Qz1655 Qz15ec Qzd1f Qz44f Qz5be Qz333.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).


Import Qz3826 Qz3828 Qz3827 Qz3677 Qz2e3f Qz1dc1 Qz1264 Qz2e47 Qz54 Qz173 Qz1609 Qz615 Qz105c Qzfe6 Qz18 Qz1e Qz382 Qz473 Qz36fb Qz37bc.

(* The account calls are the only remaining writers. The pointer word
   is needed only during the lead-up to the descriptor stores. *)
Definition count_account_words (start caller:S) (bs bo:word 64):=
forall p f args,(f=strlit "create_ether" \/f=strlit "clear_account_preserving_balance") ->
calls_here p f args ->
forall u b ls rt r v,reached receipt_prefix caller p u ->
Qz81.entry_call u f args b ls rt ->evaluate(b,set_locals ls(dec_clock u))=(r,v) ->
finish_or_error r ->
forall a,low_spot start a ->
(count_cell bs bo a \/a=(bo+n2w 32)%w) ->memory v a=memory u a.

Theorem count_prefix_words (start first site ret cut merge:S) ls out lower bo arr pl rows n bs rcs:
let caller:=set_var(strlit "out")(ValWord out)(set_locals(locals site)ret)in
mapped start ->base_addr start=n2w sourceBase ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
reached Qz1e.entry_call start invoke_message site ->
Qz81.entry_call site(strlit "process_message_call")[Var Local(strlit "m")]message_wrapper ls One ->
evaluate(message_wrapper,set_locals ls(dec_clock site))=(Some(panSem.Return(ValWord out)),ret) ->
lower<=clock ret ->reached Qz1e.entry_call start message_continuation caller ->
evaluate(receipt_prefix,caller)=(None,cut) ->state_frame cut=state_frame merge ->
FLOOKUP(globals caller)(strlit "bo")=Some(ValWord bo) ->
low_spot start bo ->w2n bs+80<=w2n bo ->w2n arr<=w2n out ->
encoded_descriptor_seed start first bo arr ->gas_cell first bo 32=Word rcs ->field_word bo rcs caller ->
loop_cache_layout start caller bo arr pl rows n bs ->
count_account_words start caller bs bo ->
forall a,low_spot start a ->count_cell bs bo a ->memory merge a=memory caller a.
Proof.
intros caller M Base U P Visit Call Run Time Cont Exec Frame Bo Spot Order FitArr Seed Cell Init Loop Accounts a LowSpot Watch.
pose proof(proj1 LowSpot)as Low;pose proof(proj1 Spot)as Front.
pose proof(path_mapped _ _ _ _ M Cont)as Mc.
assert(Entry:reached Qz1e.entry_call start message_wrapper(set_locals ls(dec_clock site)))
by(eapply reached_child;[exact Visit|eapply bound_run;exact Call]).
pose proof(returned_receipt_sponge start _ ret out M Base Entry Run)as Sp.
destruct(raised_transaction_cut _ _ _ U P)as(U1 & P1).
destruct(reached_settlement_floor start caller lower bo M Base U1 P1 Cont Time Bo)
as(ptr & Out & Space & Fit & Floor).
assert(Nm:has_word caller(strlit "out")out)by apply hw_new.
assert(ptr=out)by(unfold has_word in Out,Nm;rewrite Nm in Out;now injection Out).
subst ptr.
assert(Top:w2n a+8<=w2n bo+88).
{ destruct Watch as[L|[->| ->]];[lia|rewrite frame_slot_offset by lia;lia|rewrite frame_slot_offset by lia;lia]. }
change(memory(state_frame merge)a=memory caller a);rewrite <-Frame.
refine(count_prefix_frame start caller cut bo out arr pl rows n bs
(word_points_to a(memory caller a)) Mc Bo Order Space Floor Sp Loop
ltac:(intros x ->;auto) _ Exec eq_refl).
split.
- refine(count_receipt_fields start first site ret out bo arr rcs _ M Mc Visit Bo Seed Cell Init FitArr Fit Floor Sp Front _ _).
+ intros p args Here u b ls0 rt r v At Live Enter E Done.
unfold field_word in *.
rewrite(Accounts p _ args (or_introl eq_refl) Here u b ls0 rt r v At Enter E Done
(bo+n2w 32)%w (low_spot_up start bo (bo+n2w 32)%w Spot ltac:(rewrite frame_slot_offset by lia;lia))(or_intror eq_refl));exact Live.
+ intros x ->;exact Top.
- intros p f args _ Kind Here u b ls0 rt r v At Live Enter E Done.
exact(eq_trans(Accounts p f args Kind Here u b ls0 rt r v At Enter E Done a LowSpot (or_introl Watch)) Live).
Qed.
End Qz3829.

Module Qz382a.
Import Qz31e.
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
Import Qz1c6 Qz3 Qzdd1 Qz10a4 Qz378 Qz18 Qz2ac Qze1 Qz81 Qz54 Qzbfc Qz679 Qz5 Qz159 Qz173 Qz4f.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation credit_body:=(function_body guestFn_create_ether).
Local Abbreviation lookup_body:=(function_body guestFn_get_account).
Local Abbreviation commit_body:=(function_body guestFn_modify_state_commit).

Import HostMemory.
Import Qz15f2 Qz3300 Qz3220 Qz32ff Qz109e Qzd50 Qz8cb Qzd57 Qz1393 Qz5.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).


Import Qz3301 Qz365a Qz164f Qzfe6 Qz479 Qz477 Qz615.

Import Qz15f3 Qz3829 Qz3827 Qz8b8 Qz36fb Qz44f Qzf0d Qzd65 Qze97 Qz8b7 Qz107e Qz8f2 Qzd52 Qz670 Qz4a.
Import Parameters.

(* Mirrors the two regions in the account-credit proof. *)
Definition count_account_exit (start x y:S) bs pl rows n bo arr :=
exists tx log buf msg fence first,
runtime_message_tables x bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first /\
w2n log+journal_bytes<=w2n bo /\w2n(block_key_address bs)+64<=w2n bo /\
forall X,runtime_tables_owning x bs tx msg fence first X ->
runtime_tables_owning y bs tx msg fence first X /\
forall b len p,X b len ->contained_word b len p ->
((w2n log+journal_bytes<=w2n b /\w2n(block_key_address bs)+64<=w2n b) \/
(w2n p+8<=w2n bs /\low_spot start p)) ->memory y p=memory x p.

Lemma count_exit_word (start x y:S) bs pl rows n bo arr a:
count_account_exit start x y bs pl rows n bo arr ->
low_spot start a ->(count_cell bs bo a \/a=(bo+n2w 32)%w) ->
memory y a=memory x a /\exists hp,heap_ptr_at y hp /\w2n a+8<=w2n hp<=w2n heap_limit.
Proof.
intros(tx & log & buf & msg & fence & first & Tables & Log & Key & Step) Low Kind.
set(X:=message_table_regions bs pl rows n bo arr tx log (BuilderKeyBuffer buf) fence first).
destruct(Step X Tables)as((top & os & fs & warm & H & _ & Max & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Span) & Keep).
assert(Bo:X bo 72)by(left;left;right;right;right;left;left;right;left;auto).
pose proof(Span bo 72 Bo)as(_ & _ & End).
pose proof(w2n_lt top).
destruct Kind as[[Small|Off]|Off].
- assert(R:X(n2w 88)(w2n bs+80-88))by(left;left;right;right;right;right;right;auto).
pose proof(Span _ _ R)as(_ & _ & Limit).
change(w2n(n2w 88:word 64))with 88 in Limit.
pose proof(proj1 Low)as Front;change(w2n sponge_frontier)with 2701132496 in Front.
split;[apply(Keep _ _ a R);[unfold contained_word;change(w2n(n2w 88:word 64))with 88;lia|right;auto]|exists top;split;[exact H|lia]].
- assert(A:contained_word bo 72 a)by(unfold contained_word;destruct Off as[->| ->];rewrite frame_slot_offset by lia;lia).
split;[apply(Keep _ _ a Bo A);left;auto|exists top;split;[exact H|unfold contained_word in A;lia]].
- subst a;assert(A:contained_word bo 72 (bo+n2w 32)%w)by(unfold contained_word;rewrite frame_slot_offset by lia;lia).
split;[apply(Keep _ _ _ Bo A);left;auto|exists top;split;[exact H|unfold contained_word in A;lia]].
Qed.

Definition count_account_steps (start s:S) lower bs pl rows n bo arr:=
forall body,List.In body [function_body guestFn_destroy_storage;lookup_body;commit_body] ->
forall x y rv,reached receipt_prefix s body x ->evaluate(body,x)=(Some(panSem.Return rv),y) ->
lower<=clock y ->count_account_exit start x y bs pl rows n bo arr.

Theorem count_account_calls (start s cut:S) lower bs pl rows n bo arr:
mapped s ->evaluate(receipt_prefix,s)=(None,cut) ->lower<=clock cut ->
count_account_steps start s lower bs pl rows n bo arr ->count_account_words start s bs bo.
Proof.
intros M Exec Time Steps p f args Name Here u body ls rt r t At Enter Run Flow a Low Kind.
pose proof(path_code _ _ (proj1 M) _ _ At)as Cu.
destruct(receipt_mutator_returns u t f args body ls rt r Cu ltac:(unfold receipt_mutator_name;tauto) Enter Run Flow)as[rv ->].
assert(Child:reached receipt_prefix s body(set_locals ls(dec_clock u))).
{ eapply reached_child;[exact At|];destruct p;cbn[calls_here]in Here;try contradiction;destruct Here as[-> ->];
first[eapply called_run;exact Enter|eapply bound_run;exact Enter]. }
set(frame:=word_points_to a(memory u a)).
set(L:=fun z:S=>holds frame(memory z)).
assert(Leaf:forall cmd,List.In cmd [function_body guestFn_destroy_storage;lookup_body;commit_body] ->
returning_account_leaf receipt_prefix s cmd L (funded_heap_assertion frame)).
{ intros cmd In x y val Reach E Live.
pose proof(reached_return_time _ _ _ _ Reach)as T;rewrite Exec,E in T;cbn [snd]in T.
destruct(count_exit_word start x y bs pl rows n bo arr a (Steps cmd In x y val Reach E ltac:(lia)) Low Kind)
as(Eq & hp & H & Bound).
split;[exact(eq_trans Eq Live)|exists hp;split;[exact H|split;[intros b ->;exact(proj1 Bound)|exact(proj2 Bound)]]]. }
assert(Destroy:returning_account_leaf receipt_prefix s (function_body guestFn_destroy_storage)L L).
{ intros x y v A B C;exact(proj1(Leaf _ (or_introl eq_refl) x y v A B C)). }
pose proof(Leaf lookup_body (or_intror(or_introl eq_refl)))as Lookup.
assert(Commit:returning_account_leaf receipt_prefix s commit_body (funded_heap_assertion frame)L).
{ intros x y v A B (C & _);exact(proj1(Leaf _ (or_intror(or_intror(or_introl eq_refl))) x y v A B C)). }
destruct Enter as(vs & _ & Look & _).
destruct Name as[->| ->].
- assert(Fn:FLOOKUP guest_table(strlit "create_ether")=Some([(strlit "addr",One);(strlit "amount",Comb[One;One;One;One])],(function_body guestFn_create_ether,One)))by(vm_compute;reflexivity).
pose proof(mapped_body u _ _ _ _ _ _ _ _ Cu Fn Look)as ->.
exact(credit_preserves_older_frame receipt_prefix s frame M Lookup Commit _ _ _ Child Run eq_refl).
- assert(Fn:FLOOKUP guest_table(strlit "clear_account_preserving_balance")=Some([(strlit "addr",One)],(function_body guestFn_clear_account_preserving_balance,One)))by(vm_compute;reflexivity).
pose proof(mapped_body u _ _ _ _ _ _ _ _ Cu Fn Look)as ->.
exact(clear_preserves_older_frame receipt_prefix s frame M Destroy Lookup Commit _ _ _ Child Run eq_refl).
Qed.
End Qz382a.

Module Qz382b.
(* The payload row words lie below the block state and above both scratch areas. *)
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
Import Qz220d Qz1386 Qz1c51 Qz54 Qz55 Qzf0d Qz670 Qzddd.
Import Qz220a Qzd52 Qz8f2.
Import Qz1631 Qz36fb.
Open Scope N_scope.

(* Reserved cache regions after the journal and the key workspace. *)
Definition history_relocation_step {F}(log:word 64)(x y:state 64 F)bs tx msg fence first :=
forall owns,runtime_tables_owning x bs tx msg fence first owns ->
runtime_tables_owning y bs tx msg fence first owns /\
forall b len,owns b len ->True ->
forall p,(contained_word b len p /\w2n p+8<=w2n bs) ->memory y p=memory x p.

Lemma history_relocation_data {F}(log:word 64)(x y:state 64 F)bs tx msg fence first:
memory_globals y=memory_globals x ->memaddrs y=memaddrs x ->be y=be x ->
history_relocation_step log x y bs tx msg fence first.
Proof.
intros D A B owns R;split;[exact(owning_data_same x y bs tx msg fence first owns R D A B)|].
now rewrite(f_equal fst D:memory y=memory x).
Qed.

Lemma history_relocation_frame {F}(log:word 64)(x y:state 64 F)bs tx msg fence first:
state_frame y=state_frame x ->history_relocation_step log x y bs tx msg fence first.
Proof.
intro E;exact(history_relocation_data log x y bs tx msg fence first (f_equal (@memory_globals _)E)
(f_equal (@memaddrs 64 _)E)(f_equal (@be 64 _)E)).
Qed.

Lemma history_relocation_trans {F}(log:word 64)(s x y:state 64 F)bs tx msg fence first:
history_relocation_step log s x bs tx msg fence first ->history_relocation_step log x y bs tx msg fence first ->
history_relocation_step log s y bs tx msg fence first.
Proof.
intros A B owns R;destruct(A owns R)as(Rx & X);destruct(B owns Rx)as(Ry & Y).
split;[exact Ry|intros b len I L p W;exact(eq_trans(Y b len I L p W)(X b len I L p W))].
Qed.

Definition history_transfer_step {F}(log:word 64)(s t:state 64 F)bs tx msg fence first :=
covered_step s t tx msg /\history_relocation_step log s t bs tx msg fence first.

Lemma history_transfer_data {F}(log:word 64)(s t:state 64 F)bs tx msg fence first:
memory_globals t=memory_globals s ->memaddrs t=memaddrs s ->be t=be s ->
history_transfer_step log s t bs tx msg fence first.
Proof.
intros D A B;exact(conj(covered_data s t tx msg D A B)(history_relocation_data log s t bs tx msg fence first D A B)).
Qed.

Lemma history_transfer_trans {F}(log:word 64)(s x t:state 64 F)bs tx msg fence first:
history_transfer_step log s x bs tx msg fence first ->history_transfer_step log x t bs tx msg fence first ->
history_transfer_step log s t bs tx msg fence first.
Proof.
intros(C & R)(E & S);exact(conj(covered_trans s x t tx msg C E)(history_relocation_trans log s x t bs tx msg fence first R S)).
Qed.
End Qz382b.

Module Qz382c.
(* The payload row words lie below the block state and above both scratch areas. *)
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.


Import Qzd65 Qz220e Qz182f Qzd4 Qz3 Qz1e66 Qz1 Qz1386 Qzd52 Qzdcd Qz18 Qzdf2 Qz129e Qz1c4d Qz2ac Qzd5d Qz81 Qz129a Qzed2 Qz1659 Qz1c2f Qzdd3 Qz1eae Qze97 Qz152e Qz129c Qz670 Qzc08 Qz6a5 Qz159 Qz129f Qz129d Qz8c5 Qzebc Qz4f.
Import ReceiptHistoryRelocationStep.
Open Scope N_scope.


Import Qz1631 Qz36fb.
Import Qz382b.
Lemma history_relocation_journal {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp stop:
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->
heap_ptr_at s hp ->heap_ptr_at t stop ->aligned 3 stop ->w2n hp<=w2n stop<=w2n heap_limit ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->
FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") ->
memaddrs t=memaddrs s ->be t=be s ->journal_older_frame s t hp log ->
history_relocation_step log s t bs tx msg fence first.
Proof.
intros R H T Al Span Before After BG TG D B Write X RX.
set(base:=message_table_regions bs pl rows n bo arr tx log builder fence first).
set(O:=fun ptr len=>base ptr len \/X ptr len).
pose proof(join_reservations s bs tx msg fence first base X R RX)as Tables.
assert(J:O log journal_bytes).
{ left;unfold base;left;left;unfold withdrawal_block_regions;right;right;right;left;right;split;reflexivity. }
split.
- apply(runtime_table_restriction t bs tx msg fence first O X(fun ptr len I=>or_intror I)).
exact(reserved_tables_across_journal s t bs tx msg fence first hp stop O log Tables H T Al Span Before After J BG TG D B Write).
- intros b len I _ p [W Below].
destruct RX as(h & _ & _ & _ & Ptr & _ & _ & _ & TF & FM & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bounds).
pose proof(heap_fold s hp h H Ptr)as Eq;subst h.
destruct(Bounds b len I)as(_ & _ & End);unfold contained_word in W;apply Write;lia.
Qed.

Local Abbreviation commit := (function_body guestFn_modify_state_commit).
Local Abbreviation jset := (function_body guestFn_jset).
Local Definition account_row:=Build_record_table 16 20 24 32.

Import panProps.
Import Qz1631 Qz36fb.
Import Qz382b.
Local Opaque evaluate.
Theorem history_relocation_commit_jset {F}(en s t:state 64 F)
bs pl rows n bo arr tx log builder msg fence first ret:
let R:=fun st=>runtime_message_tables st bs pl rows n bo arr tx log builder msg fence first in
mapped en ->R s ->read_indexes s bs tx ->transaction_fields_after_record s tx ->
(forall spec,List.In spec tx_rows ->linked_transaction_field s tx spec) ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->
FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) ->
reached commit en jset s ->
(forall z hp row key,has_word s(strlit "key")key ->reached jset s (function_body guestFn_htab_set)z ->
heap_ptr_at z hp ->gas_cell z tx 16=Word(table_address row) ->reusable_instance_ready z hp row ->
has_word z(strlit "key")key ->table_bytes row=20 ->w2n tx+72<=w2n(table_address row) ->
runtime_set_key z hp row key) ->
evaluate(jset,s)=(Some(panSem.Return ret),t) ->
history_relocation_step log s t bs tx msg fence first.
Proof.
intros R Map Tables Reads Floor Links Before After Log Cap Visit Supported Run.
pose proof Tables as(hp & old & fresh & warm & Ptr & Al & Limit & BsTx & TxFence & Fence & Msg & First & Block & Ts & _).
destruct(commit_jset_operands en s tx (proj1 Map)Visit Ts)as(tab & key & value & _ & Field & T & K & V).
destruct(returning_jset_writer_frame jset s s t hp log tab key value ret
(path_mapped _ _ _ _ Map Visit)Ptr Limit ltac:(pose proof(w2n_lt hp);lia)Log Cap T K V (reached_root _ _)Run)
as(z & last & rv & stop & count & At & Eval & End & _ & Tab & Key & Value & Align & Span & _ &
Names & Domain & Byte & Write).
assert(Stop:heap_ptr_at z stop)by(unfold heap_ptr_at;rewrite Names,!FLOOKUP_UPDATE;reflexivity).
assert(Layout:R z /\read_indexes z bs tx).
{ apply(runtime_journal_keeps_read_indexes s z bs pl rows n bo arr tx log builder msg fence first
hp stop Tables Reads Ptr Stop Align Span Before After);try assumption.
- rewrite Names,!FLOOKUP_UPDATE;reflexivity.
- rewrite Names,!FLOOKUP_UPDATE;reflexivity.
- intros addr Low Away;exact(Write addr(or_introl Low)Away). }
assert(Own:message_table_regions bs pl rows n bo arr tx log builder fence first log journal_bytes).
{ left;left;unfold withdrawal_block_regions;right;right;right;left;right;split;reflexivity. }
destruct(old_owned_region_keeps_transaction_fields s z bs pl rows n bo arr tx log builder msg fence first
hp stop log journal_bytes Tables Ptr Stop (proj1 Span)Own After Domain Byte
(fun addr Low Away=>Write addr(or_introl Low)ltac:(lia)))as(Cells & RowFrame).
assert(Slot:gas_cell z tx 16=Word tab)by(rewrite Cells by(lia);exact Field).
assert(Member:List.In account_row tx_rows)by(right;left;reflexivity).
destruct(runtime_transaction_field_row z bs pl rows n bo arr tx log builder msg fence first
account_row tab(proj1 Layout)Member Slot)as(h & row & Hp & Hi & Address & RowBinding & Ready & Apart).
unfold heap_ptr_at in Stop,Hp;rewrite Stop in Hp;injection Hp as <-;subst tab.
assert(Size:table_bytes row=20)by(exact(proj1(proj2 RowBinding))).
assert(Lower:w2n tx+72<=w2n(table_address row))by(exact(Floor account_row _ Member Field)).
pose proof(Supported z stop row key K At Stop Slot Ready Key Size Lower)as Query.
pose proof(path_mapped _ _ _ _(path_mapped _ _ _ _ Map Visit)At)as MapZ.
assert(Row:truncate_row z stop row).
{ destruct(RowFrame account_row Member(Links account_row Member))
as(h & current & H & Current & Linked).
change(gas_cell z tx 16=Word(table_address current))in Current.
rewrite Slot in Current;injection Current as Address.
assert(Eq:current=row)by(exact(reusable_address_unique z h stop current row (proj1 Linked)Ready(eq_sym Address))).
subst current;exact(conj Ready(proj2 Linked)). }
refine(history_relocation_trans log s z t bs tx msg fence first _ (history_relocation_trans log z last t bs tx msg fence first _
(history_relocation_frame log last t _ _ _ _ _ End))).
- refine(history_relocation_journal s z bs pl rows n bo arr tx log builder msg fence first hp stop Tables Ptr Stop Align Span Before After _ _ Domain Byte _).
+ rewrite Names,!FLOOKUP_UPDATE;reflexivity.
+ rewrite Names,!FLOOKUP_UPDATE;reflexivity.
+ intros addr Low Away;exact(Write addr(or_introl Low)Away).
- intros X RX.
set(base:=message_table_regions bs pl rows n bo arr tx log builder fence first).
set(O:=fun ptr len=>base ptr len \/X ptr len).
pose proof(join_reservations z bs tx msg fence first base X (proj1 Layout) RX)as Group.
assert(BsR:O bs 80)by(left;left;left;left;split;reflexivity).
assert(TxR:O tx 72)by(left;left;right;split;reflexivity).
assert(MsgR:O fence(w2n first-w2n fence))by(left;right;split;reflexivity).
destruct Query as[Q|Q].
+ destruct(owning_supported_set z last bs pl rows n bo arr tx log builder msg fence first O
transaction_fields account_row row stop key value rv Group BsR TxR MsgR Member Slot Row Stop Align Hi
Q MapZ Tab Key Value Eval)as(_ & _ & _ & _ & _ & _ & _ & Post & Keep).
split;[exact(runtime_table_restriction last bs tx msg fence first O X(fun ptr len I=>or_intror I)Post)|].
intros ptr len I _ p W;exact(Keep ptr len p (or_intror I) (proj1 W)).
+ destruct(owning_heap_read_set false z last bs pl rows n bo arr tx log builder msg fence first O
transaction_fields account_row row stop key value rv Group BsR TxR MsgR Member Slot Row Stop Align Hi
Q MapZ Tab Key Value Eval)as(_ & _ & _ & _ & _ & _ & _ & _ & Post & Keep).
split;[exact(runtime_table_restriction last bs tx msg fence first O X(fun ptr len I=>or_intror I)Post)|].
intros ptr len I _ p W;exact(Keep ptr len p (or_intror I) (proj1 W)).
Qed.
End Qz382c.

Module Qz382d.
(* The payload row words lie below the block state and above both scratch areas. *)
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.

Import Qzd65 Qz225c Qz220e Qz182f Qzd4 Qz3 Qz16e2 Qzd52 Qzdcd Qz18 Qzdf2 Qz129e Qz2ac Qzd5d Qz81 Qz129a Qzed2 Qz1659 Qz1834 Qz16de Qze97 Qz129c Qzc08 Qz6a5 Qz159 Qz129f Qz129d Qz8c5 Qzebc.
Import ReceiptHistoryRelocationStep Qz32aa.
Import Qz1631 Qz36fb.
Import Qz382b.
Import Qz382c.
Open Scope N_scope.

Local Abbreviation clear_storage := (function_body guestFn_destroy_storage).
Local Abbreviation journal_del := (function_body guestFn_jdel).
Local Definition storage_outer_row:=Build_record_table 32 20 24 8.

Theorem history_relocation_jdel {F}(en s t:state 64 F)
bs pl rows n bo arr tx log builder msg fence first ret:
let R:=fun st=>runtime_message_tables st bs pl rows n bo arr tx log builder msg fence first in
mapped en ->R s ->read_indexes s bs tx ->transaction_fields_after_record s tx ->
(forall spec,List.In spec tx_rows ->linked_transaction_field s tx spec) ->
FLOOKUP(globals en)(strlit "ts")=Some(ValWord tx) ->
gas_cell s tx 32=gas_cell en tx 32 ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->
FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) ->
reached clear_storage en journal_del s ->
evaluate(journal_del,s)=(Some(panSem.Return ret),t) ->
history_relocation_step log s t bs tx msg fence first.
Proof.
intros R Map Layout Indexes Floor Links Ts Outer Before After Log Cap Visit Run.
destruct(clear_storage_delete_operands en s tx (proj1 Map)Visit Ts)as(tab & key & _ & Field & Table & Operand).
destruct(runtime_jdel_prepares_table_delete_frame clear_storage en s t bs pl rows n bo arr tx log builder
msg fence first tab key ret Map Layout Before After Log Cap Table Operand Visit Run)
as[Early|(z & last & value & Seen & Eval & Exit & Tables & T & K & Fields & Keep &
hp & stop & Ptr & Stop & Align & Span & Bs & Tx & Domain & Byte & Writes)].
- destruct(evaluate_invariants _ _ _ _ Run)as(Domain & _ & Byte & _).
exact(history_relocation_data log s t bs tx msg fence first Early Domain Byte).
- assert(Frame:journal_older_frame s z hp log).
{ intros a Low Away;exact(Writes a(or_introl Low)Away). }
assert(Own:message_table_regions bs pl rows n bo arr tx log builder fence first log journal_bytes).
{ left;left;unfold withdrawal_block_regions;right;right;right;left;right;split;reflexivity. }
destruct(old_owned_region_keeps_transaction_fields s z bs pl rows n bo arr tx log builder msg fence first
hp stop log journal_bytes Layout Ptr Stop (proj1 Span)Own After Domain Byte (fun a Low Outside=>Frame a Low ltac:(lia)))as(Old & RowFrame).
assert(Slot:gas_cell z tx 32=Word tab)by(rewrite Fields by lia;now rewrite Outer,Field).
assert(Member:List.In storage_outer_row tx_rows)by(right;right;right;left;reflexivity).
destruct(runtime_transaction_field_row z bs pl rows n bo arr tx log builder msg fence first
storage_outer_row tab Tables Member Slot)as(h & row & Hp & Hi & Address & _ & Ready & Apart).
unfold heap_ptr_at in Stop,Hp;rewrite Stop in Hp;injection Hp as <-;subst tab.
assert(Selected:truncate_row z stop row).
{ destruct(RowFrame storage_outer_row Member(Links storage_outer_row Member))
as(h & current & H & Current & Linked).
change(gas_cell z tx 32=Word(table_address current))in Current.
rewrite Slot in Current;injection Current as Address.
assert(Eq:current=row)by(exact(reusable_address_unique z h stop current row (proj1 Linked)Ready(eq_sym Address))).
subst current;exact(conj Ready(proj2 Linked)). }
pose proof(path_mapped _ _ _ _ Map Seen)as M.
refine(history_relocation_trans log s z t bs tx msg fence first
(history_relocation_journal s z bs pl rows n bo arr tx log builder msg fence first hp stop
Layout Ptr Stop Align Span Before After Bs Tx Domain Byte Frame)
(history_relocation_trans log z last t bs tx msg fence first _ (history_relocation_frame log last t _ _ _ _ _ Exit))).
intros X RX.
set(base:=message_table_regions bs pl rows n bo arr tx log builder fence first).
set(O:=fun ptr len=>base ptr len \/X ptr len).
pose proof(join_reservations z bs tx msg fence first base X Tables RX)as Group.
destruct(reserved_linked_delete z last bs pl rows n bo arr tx log builder msg fence first
transaction_fields storage_outer_row (table_address row) value O (fun b len I=>or_introl I)
Group Member Slot M T Eval)as(Post & Saved & _).
+ intros _ h r H Bind ReadyR.
destruct Bind as((_ & Cell) & _ & _).
change(gas_cell z tx 32=Word(table_address r))in Cell.
rewrite Slot in Cell;injection Cell as Id.
assert(Eq:r=row)by(exact(reusable_address_unique z h stop r row ReadyR Ready(eq_sym Id))).
subst r;exact(proj2 Selected).
+ split;[exact(runtime_table_restriction last bs tx msg fence first O X(fun ptr len I=>or_intror I)Post)|].
intros ptr len I _ p W;exact(Saved ptr len p (or_intror I) (proj1 W)).
Qed.
End Qz382d.

Module Qz382e.
(* The payload row words lie below the block state and above both scratch areas. *)
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.

Import Qzd65 Qzdef Qz4f5 Qz220a Qz220c Qz1f3a Qzd4 Qz3 Qz1eaa Qz1ead Qz16e8 Qz1 Qz318 Qz16a Qz12a4 Qz18 Qzdf7 Qze78 Qze89 Qz2ac Qz123e Qz12a3 Qze1 Qz31e Qze38 Qz81 Qz1eab Qz129a Qz55 Qzed2 Qze97 Qz129c Qz5 Qz670 Qzc08 Qz8f2 Qz6ac Qz6a5 Qzf83 Qz159 Qzc06 Qz129f Qz173 Qz129d Qz8c5 Qz1e69 Qzebc.
Import Qz220e Qz182f Qz1659 Qz1d04 Qz1c4d Qzdf2.
Import ReceiptHistoryRelocationStep.
Import Qz1631 Qz36fb.
Import Qz382b.
Open Scope N_scope.

Local Abbreviation clear_storage := (function_body guestFn_destroy_storage).
Local Abbreviation table_set := (function_body guestFn_htab_set).
Local Abbreviation storage_key := (function_body guestFn_sk_make).
Local Definition mark_call f:=bool_decide(f=strlit "htab_set").
Local Definition key_call f:=bool_decide(f=strlit "sk_make").
Definition storage_clear_summarized_call f:=mark_call f||key_call f||bool_decide(f=strlit "jdel").
Local Definition clear_site(p:prog 64):bool:=
match p with Call _ f _|DecCall _ _ f _ _=>storage_clear_summarized_call f|_=>false end.
Local Definition clear_names:=Eval vm_compute in call_closure 5000 [](Qze78.callees clear_storage).
Local Definition in_clear f:=existsb(fun k=>bool_decide(k=f))clear_names.
Local Definition prefix_callee f:=arithmetic_reader 10 f||mark_call f||key_call f.
Local Definition prefix_leaf p:=arithmetic_read_only(arithmetic_reader 10)p.

Local Example storage_clear_prefix_checked:
forallb(excluded_entry clear_site in_clear)(functions guestAst)=true /\
reached_prefix_check clear_site in_clear prefix_leaf prefix_callee clear_storage=true.
Proof. vm_compute;split;reflexivity. Qed.

Local Example clear_prefix_decls:
FLOOKUP guest_table(strlit "htab_set")=Some(
[(strlit "t",One);(strlit "key",One);(strlit "value",One)],(table_set,One)) /\
FLOOKUP guest_table(strlit "sk_make")=Some([(strlit "addr",One);(strlit "key",One)],(storage_key,One)) /\
evm_quiet_fn(strlit "htab_set")=true /\evm_quiet_fn(strlit "sk_make")=true.
Proof. vm_compute;repeat split;reflexivity. Qed.

Local Opaque evaluate guest_table arithmetic_reader arithmetic_read_only.

Local Definition storage_mark_row:=Build_record_table 24 52 56 32.

Lemma marked_links {F}(s:state 64 F)tx:
(forall spec,List.In spec tx_rows ->linked_transaction_field s tx spec) ->remaining_links s tx.
Proof. intro L;split;apply L;cbn[tx_rows List.In];tauto. Qed.

Theorem history_clear_prefix_effects {F}(en caller:state 64 F)site f args
bs pl rows n bo arr tx log builder msg fence first:
let R:=fun st=>runtime_message_tables st bs pl rows n bo arr tx log builder msg fence first in
mapped en ->R en ->read_indexes en bs tx ->transaction_fields_after_record en tx ->
storage_key_order bs tx ->FLOOKUP(globals en)sk_key=Some(ValWord(block_key_address bs)) ->
(forall spec,List.In spec tx_rows ->linked_transaction_field en tx spec) ->
reached clear_storage en site caller ->calls_here site f args ->storage_clear_summarized_call f=true ->
covered_step en caller tx msg /\history_relocation_step log en caller bs tx msg fence first.
Proof.
intros R Map Ready Reads Floor Order Key Linked At Call Marker.
set(P:=fun s=>covered_step en s tx msg /\history_relocation_step log en s bs tx msg fence first).
assert(Same:forall s t,memory_globals t=memory_globals s ->memaddrs t=memaddrs s ->be t=be s ->P s ->P t).
{ intros s t Data Dom Byte (Cov & Rel);split.
- exact(covered_trans en s t tx msg Cov (covered_data s t tx msg Data Dom Byte)).
- exact(history_relocation_trans log en s t bs tx msg fence first Rel (history_relocation_data log s t _ _ _ _ _ Data Dom Byte)). }
assert(Seed:P en)by exact(conj(covered_data en en tx msg eq_refl eq_refl eq_refl)(history_relocation_frame log en en _ _ _ _ _ eq_refl)).
assert(MemberMark:List.In storage_mark_row tx_rows)by(right;right;left;reflexivity).
assert(Fit:w2n(block_key_address bs)+52<=dimword 64).
{ pose proof(proj2 Order);pose proof(w2n_lt tx);lia. }
set(Q:=fun s=>R s /\read_indexes s bs tx /\transaction_fields_after_record s tx /\
(forall spec,List.In spec tx_rows ->linked_transaction_field s tx spec) /\
(forall off,off+8<=72 ->gas_cell s tx off=gas_cell en tx off) /\
(forall a,scratchStart<=w2n a ->memory s a=memory en a) /\
(forall a,contained_word msg 176 a ->memory s a=memory en a)).
assert(Transfer:forall s t,memory_globals t=memory_globals s ->memaddrs t=memaddrs s ->be t=be s ->Q s ->Q t).
{ intros s t Data Dom Byte (Tables & Indexes & Ordered & Links & Cells & Scratch & Message);split.
- exact(runtime_message_tables_same_data s t bs pl rows n bo arr tx log builder msg fence first Data Dom Byte Tables).
- split.
+ exact(read_indexes_data s t bs tx Indexes(f_equal snd Data)Dom Byte(f_equal fst Data)).
+ assert(Keep:forall off,gas_cell t tx off=gas_cell s tx off)
by(intro off;exact(f_equal(fun m=>m(tx+n2w off)%w)(f_equal fst Data))).
split;[apply(transaction_field_floor_frame s t tx Ordered);intros spec _;apply Keep|].
split.
* intros spec Member;exact(linked_transaction_field_data s t tx spec Data Dom Byte(Links spec Member)).
* split.
{ intros off FitOff;rewrite Keep;exact(Cells off FitOff). }
split.
{ intros a High;rewrite(f_equal fst Data:memory t=memory s);exact(Scratch a High). }
intros a Cell;rewrite(f_equal fst Data:memory t=memory s);exact(Message a Cell). }
assert(Mark:clear_site site=true).
{ destruct site;cbn[calls_here]in Call;try contradiction;destruct Call as[-> ->];exact Marker. }
destruct storage_clear_prefix_checked as(Closed & Prefix).
refine(framed_reached_prefix clear_storage en P Same Map clear_site in_clear prefix_leaf prefix_callee
clear_storage en site caller _ _ Closed Prefix (reached_root _ _) Seed At Mark).
- intros p Good s r t Visit Live Run Flow.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
exact(Same s t (arithmetic_read_only_sound _ (@arithmetic_reader_sound F 10) p Good s t r
(path_code _ _ (proj1 Map) _ _ Visit)Run)Dom Byte Live).
- intros p name xs Good Here s body ls rt r t Visit Live Enter Run Flow.
unfold prefix_callee in Good;repeat rewrite orb_true_iff in Good;destruct Good as[[Read|Write]|Make].
all:pose proof(path_code _ _ (proj1 Map) _ _ Visit)as Code.
all:pose proof Enter as(vs & Operands & Lookup & Tick).
+ rewrite Code in Lookup.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
exact(Same s t (@arithmetic_reader_sound F 10 name Read vs body ls rt Lookup
(set_locals ls(dec_clock s))t r Code Run)Dom Byte Live).
+ unfold mark_call in Write;apply bool_decide_spec in Write;subst name.
destruct(quiet_call_finishes_as_return s t (strlit "htab_set")xs body ls rt r Code
(proj1(proj2(proj2 clear_prefix_decls)))Enter Run Flow)as(ret & ->).
pose proof(mapped_body s _ _ _ _ _ _ _ _ Code (proj1 clear_prefix_decls)Lookup)as ->.
set(z:=set_locals ls(dec_clock s))in *.
assert(Entered:reached clear_storage en table_set z).
{ refine(reached_child _ _ _ _ _ _ Visit _).
destruct p;cbn[calls_here]in Here;try contradiction;destruct Here as[-> ->].
- exact(called_run _ _ _ _ _ _ _ Enter).
- exact(bound_run _ _ _ _ _ _ _ _ _ Enter). }
pose proof(indexed_storage_clear_reached_call_with_message en s p (strlit "htab_set") xs
bs pl rows n bo arr tx log builder msg fence first Map Ready Reads Floor Order Key Linked Visit Here
ltac:(vm_compute;reflexivity))as Init.
destruct(Transfer s z eq_refl eq_refl eq_refl Init)as(Tables & Indexes & Ordered & Links & _).
assert(Operand:has_word z(strlit "key")(block_key_address bs)).
{ exact(clear_storage_mark_entry_key en s p xs (block_key_address bs)ls rt
(proj1 Map)Key Fit Visit Here Enter). }
assert(Rows:forall hp row,gas_cell z tx 24=Word(table_address row) ->
reusable_instance_ready z hp row ->truncate_row z hp row).
{ intros hp row Slot ReadyRow.
destruct(Links storage_mark_row MemberMark)as(h & current & H & Current & L).
change(gas_cell z tx 24=Word(table_address current))in Current.
rewrite Slot in Current;injection Current as Address.
assert(Eq:current=row)by(exact(reusable_address_unique z h hp current row (proj1 L) ReadyRow (eq_sym Address))).
subst current;exact(conj ReadyRow(proj2 L)). }
assert(Supported:forall hp row key,heap_ptr_at z hp ->gas_cell z tx 24=Word(table_address row) ->
reusable_instance_ready z hp row ->has_word z(strlit "key")key ->truncate_row z hp row /\
supported_set_key(table_address row)(array_order(table_arrays_at row))
(array_capacity(table_arrays_at row))key hp(table_bytes row)).
{ intros hp row key Heap Slot Row KeyRead;split;[exact(Rows hp row Slot Row)|].
assert(Eq:key=block_key_address bs)by(unfold has_word in Operand,KeyRead;rewrite Operand in KeyRead;now injection KeyRead);subst key.
destruct(runtime_transaction_field_row z bs pl rows n bo arr tx log builder msg fence first
storage_mark_row (table_address row)Tables MemberMark Slot)as(h & actual & Hp & _ & Address & Binding & Actual & _).
unfold heap_ptr_at in Heap,Hp;rewrite Heap in Hp;injection Hp as <-.
assert(SameRow:actual=row)by(exact(reusable_address_unique z hp hp actual row Actual Row Address)).
subst actual;left;left.
apply(installed_storage_key_below_transaction_field z bs tx storage_mark_row row Ordered MemberMark
(proj2 Order)Slot).
rewrite(proj1(proj2 Binding));reflexivity. }
pose proof Tables as(hp & old & fresh & warm & Ptr & Align & Hi & _ & _ & _ & _ & _ & _ & Ts & _).
destruct(clear_storage_set_operands en z tx (proj1 Map)Entered Ts)as(tab & key & _ & Field & T & K & V).
destruct(runtime_transaction_field_row z bs pl rows n bo arr tx log builder msg fence first
storage_mark_row tab Tables MemberMark Field)as(h & row & Hp & _ & Address & _ & ReadyRow & _).
unfold heap_ptr_at in Ptr,Hp;rewrite Ptr in Hp;injection Hp as <-;subst tab.
destruct(Supported hp row key Ptr Field ReadyRow K)as(Selected & Query).
destruct(Same s z eq_refl eq_refl eq_refl Live)as(Cov & Rel).
split;[refine(covered_trans en z t tx msg Cov _)|refine(history_relocation_trans log en z t bs tx msg fence first Rel _)].
2:{ intros X RX.
set(base:=message_table_regions bs pl rows n bo arr tx log builder fence first).
set(O:=fun ptr len=>base ptr len \/X ptr len).
pose proof(join_reservations z bs tx msg fence first base X Tables RX)as Group.
assert(BsR:O bs 80)by(left;left;left;left;split;reflexivity).
assert(TxR:O tx 72)by(left;left;right;split;reflexivity).
assert(MsgR:O fence(w2n first-w2n fence))by(left;right;split;reflexivity).
destruct(owning_supported_set z t bs pl rows n bo arr tx log builder msg fence first O
transaction_fields storage_mark_row row hp key (n2w 1) ret Group BsR TxR MsgR MemberMark Field Selected Ptr Align Hi
Query (path_mapped _ _ _ _ Map Entered) T K V Run)as(_ & _ & _ & _ & _ & _ & _ & Post & Keep).
split;[exact(runtime_table_restriction t bs tx msg fence first O X(fun ptr len I=>or_intror I)Post)|].
intros ptr len I _ p0 W;exact(Keep ptr len p0 (or_intror I) (proj1 W)). }
exact(covered_set z t bs pl rows n bo arr tx log builder msg fence first hp storage_mark_row row key (n2w 1) ret
Tables MemberMark Field Selected Ptr Align Hi Query (path_mapped _ _ _ _ Map Entered) T K V Run (marked_links z tx Links)).
+ unfold key_call in Make;apply bool_decide_spec in Make;subst name.
destruct(quiet_call_finishes_as_return s t (strlit "sk_make")xs body ls rt r Code
(proj2(proj2(proj2 clear_prefix_decls)))Enter Run Flow)as(ret & ->).
pose proof(mapped_body s _ _ _ _ _ _ _ _ Code (proj1(proj2 clear_prefix_decls))Lookup)as ->.
set(z:=set_locals ls(dec_clock s))in *.
assert(Entered:reached clear_storage en storage_key z).
{ refine(reached_child _ _ _ _ _ _ Visit _).
destruct p;cbn[calls_here]in Here;try contradiction;destruct Here as[-> ->].
- exact(called_run _ _ _ _ _ _ _ Enter).
- exact(bound_run _ _ _ _ _ _ _ _ _ Enter). }
pose proof(indexed_storage_clear_reached_call_with_message en s p (strlit "sk_make") xs
bs pl rows n bo arr tx log builder msg fence first Map Ready Reads Floor Order Key Linked Visit Here
ltac:(vm_compute;reflexivity))as Init.
destruct(Transfer s z eq_refl eq_refl eq_refl Init)as(Tables & Indexes & Ordered & Links & _).
assert(Installed:FLOOKUP(globals z)sk_key=Some(ValWord(block_key_address bs))).
{ rewrite(transfer_table_bindings_at_reached en z clear_storage storage_key
(or_intror(or_introl eq_refl))(proj1 Map)Entered).
- exact Key.
- cbn[sk_key transfer_table_bindings List.map List.In];tauto. }
destruct(returning_indexed_storage_key z t bs pl rows n bo arr tx log builder msg fence first
ret Code Installed Order Tables Indexes Run)as(Next & ReadNext).
destruct(storage_key_range z t (block_key_address bs)ret Code Installed Fit Run)as(Names & Words).
pose proof Tables as(hp & old & fresh & warm & Ptr & _ & Hi & _ & TxFence & Fence & Msg & First & _).
assert(Stop:heap_ptr_at t hp)by(unfold heap_ptr_at;now rewrite Names).
assert(Buffer:message_table_regions bs pl rows n bo arr tx log builder fence first (block_key_address bs)64)
by(left;apply active_key_region).
destruct(evaluate_invariants _ _ _ _ Run)as(Domain & _ & Byte & _).
assert(Writes:forall a,w2n a+8<=w2n hp ->
(w2n a+8<=w2n(block_key_address bs) \/w2n(block_key_address bs)+64<=w2n a) ->
memory t a=memory z a)by(intros a _ Bounds;apply Words;lia).
destruct(Same s z eq_refl eq_refl eq_refl Live)as(Cov & Rel).
split;[refine(covered_trans en z t tx msg Cov _)|refine(history_relocation_trans log en z t bs tx msg fence first Rel _)].
2:{ intros X RX.
set(base:=message_table_regions bs pl rows n bo arr tx log builder fence first).
set(O:=fun ptr len=>base ptr len \/X ptr len).
pose proof(join_reservations z bs tx msg fence first base X Tables RX)as Group.
pose proof(owning_storage_key_frame z t bs tx msg fence first O Group (or_introl Buffer)
(proj1 Order)(proj2 Order) Names Domain Byte Words)as Post.
split;[exact(runtime_table_restriction t bs tx msg fence first O X(fun ptr len I=>or_intror I)Post)|].
intros ptr len I _ p0 (W & Below);apply Words;left;pose proof(proj1 Order);lia. }
apply(covered_frame z t tx msg hp hp Ptr Stop (N.le_refl _) Domain Byte (marked_links z tx Links)).
exact(record_frame_owned z t bs pl rows n bo arr tx log builder msg fence first hp (block_key_address bs) 64
Tables Next Ptr Buffer (proj2 Order) Domain Byte Writes).
Qed.
End Qz382e.

Module Qz382f.
(* The payload row words lie below the block state and above both scratch areas. *)
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.

Import Qz220f Qz225a Qz220a Qzd4 Qz3 Qz1ead Qzd52 Qz18 Qzdf7 Qz12a3 Qz129a Qz54 Qz55 Qze97 Qz8f2 Qz1eb3 Qz6ac Qz6a5 Qz129f Qz129d Qz8c5 Qz1e69.
Import Qz225b Qz220e Qz225d Qz225c Qz225e.
Import ReceiptHistoryRelocationStep Qz32a9 Qz32ab.
Import Qz1631 Qz36fb.
Import Qz382b.
Import Qz382d.
Import Qz382e.
Open Scope N_scope.

Local Abbreviation clear_storage := (function_body guestFn_destroy_storage).
Local Abbreviation journal_del := (function_body guestFn_jdel).

Theorem history_covered_destroy_storage {F}(en t:state 64 F)
bs pl rows n bo arr tx log builder msg fence first ret:
let R:=fun st=>runtime_message_tables st bs pl rows n bo arr tx log builder msg fence first in
mapped en ->R en ->read_indexes en bs tx ->transaction_fields_after_record en tx ->
(forall spec,List.In spec tx_rows ->linked_transaction_field en tx spec) ->
storage_key_order bs tx ->FLOOKUP(globals en)sk_key=Some(ValWord(block_key_address bs)) ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->
FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) ->
evaluate(clear_storage,en)=(Some(panSem.Return ret),t) ->
history_transfer_step log en t bs tx msg fence first.
Proof.
intros R Map Ready Reads Floor Links Order Key Before After Log Cap Run.
set(P:=fun st=>R st /\read_indexes st bs tx /\transaction_fields_after_record st tx /\
(forall spec,List.In spec tx_rows ->linked_transaction_field st tx spec)).
assert(Same:forall u v,memory_globals v=memory_globals u ->memaddrs v=memaddrs u ->be v=be u ->P u ->P v).
{ intros u v Data Dom Byte (Tables & Indexes & Ordered & Linked);split.
- exact(runtime_message_tables_same_data u v bs pl rows n bo arr tx log builder msg fence first Data Dom Byte Tables).
- split.
+ exact(read_indexes_data u v bs tx Indexes(f_equal snd Data)Dom Byte(f_equal fst Data)).
+ split.
* apply(transaction_field_floor_frame u v tx Ordered);intros spec _.
exact(f_equal(fun m=>m(tx+n2w(record_offset spec))%w)(f_equal fst Data)).
* intros spec Member;exact(linked_transaction_field_data u v tx spec Data Dom Byte(Linked spec Member)). }
destruct(returning_storage_clear_cut en t ret (proj1 Map)Run)
as[Early|(caller & z & last & value & At & Seen & Entry & Eval & Exit)].
- destruct(evaluate_invariants _ _ _ _ Run)as(Domain & _ & Byte & _).
exact(history_transfer_data log en t bs tx msg fence first Early Domain Byte).
- destruct(indexed_storage_clear_reached_call_with_message en caller (storage_clear_delete_call)(strlit "jdel")storage_clear_delete_args
bs pl rows n bo arr tx log builder msg fence first Map Ready Reads Floor Order Key Links At
ltac:(split;reflexivity)ltac:(vm_compute;reflexivity))
as(Tables & Indexes & Ordered & Linked & Whole & Scratch & Message).
destruct(Same caller z (f_equal (@memory_globals F) Entry)(f_equal (@memaddrs 64 F) Entry)
(f_equal (@be 64 F) Entry)(conj Tables(conj Indexes(conj Ordered Linked))))as(TablesZ & IndexesZ & OrderedZ & LinkedZ).
assert(Outer:gas_cell z tx 32=gas_cell en tx 32).
{ change(gas_cell(state_frame z)tx 32=gas_cell en tx 32);rewrite Entry;exact(Whole 32 ltac:(lia)). }
pose proof Ready as(hp & old & fresh & warm & Ptr & Align & Hi & BsTx & TxFence & Fence & Msg & First & Bs & Ts & _).
pose proof(transfer_table_bindings_at_reached en z clear_storage journal_del
(or_intror(or_introl eq_refl))(proj1 Map)Seen)as Binding.
assert(J:FLOOKUP(globals z)(strlit "journal")=Some(ValWord log))
by(rewrite Binding;[exact Log|cbn[transfer_table_bindings List.map List.In];tauto]).
assert(C:FLOOKUP(globals z)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)))
by(rewrite Binding;[exact Cap|cbn[transfer_table_bindings List.map List.In];tauto]).
refine(history_transfer_trans log en caller t bs tx msg fence first _ (history_transfer_trans log caller z t bs tx msg fence first _
(history_transfer_trans log z last t bs tx msg fence first _ (history_transfer_data log last t bs tx msg fence first (f_equal (@memory_globals F) Exit)
(f_equal (@memaddrs 64 F) Exit)(f_equal (@be 64 F) Exit))))).
+ exact(history_clear_prefix_effects en caller storage_clear_delete_call (strlit "jdel") storage_clear_delete_args
bs pl rows n bo arr tx log builder msg fence first Map Ready Reads Floor Order Key Links At
ltac:(split;reflexivity) ltac:(vm_compute;reflexivity)).
+ exact(history_transfer_data log caller z bs tx msg fence first (f_equal (@memory_globals F) Entry)
(f_equal (@memaddrs 64 F) Entry)(f_equal (@be 64 F) Entry)).
+ exact(conj(covered_jdel en z last bs pl rows n bo arr tx log builder msg fence first value
Map TablesZ IndexesZ OrderedZ LinkedZ Ts Outer Before After J C Seen Eval)
(history_relocation_jdel en z last bs pl rows n bo arr tx log builder msg fence first value
Map TablesZ IndexesZ OrderedZ LinkedZ Ts Outer Before After J C Seen Eval)).
Qed.
End Qz382f.

Module Qz3830.
(* The payload row words lie below the block state and above both scratch areas. *)
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.

Import Qz4f5 Qz225f Qz2260 Qz220a Qzd4 Qz3 Qz1eaf Qz1 Qzd52 Qz18 Qzdf7 Qz2ac Qz12a3 Qz81 Qz129a Qz54 Qz55 Qz64f Qz1eb5 Qz1eb4 Qze97 Qz152e Qz5 Qzc08 Qz8f2 Qz6ac Qz6a5 Qz159 Qz129f Qz129d Qz8c5 Qz1e69.
Import Qz225b Qz220e Qz225d Qz225c Qz225e.
Import ReceiptHistoryRelocationStep ReceiptHistoryCoveredDestroy Qz32aa.
Import Qz1631 Qz36fb.
Import Qz382b.
Import Qz382c.
Import Qz382f.
Open Scope N_scope.

Local Abbreviation commit := (function_body guestFn_modify_state_commit).
Local Abbreviation clear_storage := (function_body guestFn_destroy_storage).
Local Abbreviation jset := (function_body guestFn_jset).

Local Definition commit_writer f:=bool_decide(f=strlit "jset")||bool_decide(f=strlit "destroy_storage").
Local Example commit_writer_decls:
FLOOKUP guest_table(strlit "jset")=Some(
[(strlit "t",One);(strlit "key",One);(strlit "value",One)],(jset,One)) /\
FLOOKUP guest_table(strlit "destroy_storage")=Some([(strlit "addr",One)],(clear_storage,One)).
Proof. vm_compute;split;reflexivity. Qed.

Local Opaque evaluate guest_table arithmetic_reader.


Theorem history_covered_modify_commit {F}(en t:state 64 F)
bs pl rows n bo arr tx log builder msg fence first ret:
let R:=fun st=>runtime_message_tables st bs pl rows n bo arr tx log builder msg fence first in
mapped en ->R en ->read_indexes en bs tx ->transaction_fields_after_record en tx ->
(forall spec,List.In spec tx_rows ->linked_transaction_field en tx spec) ->
storage_key_order bs tx ->FLOOKUP(globals en)sk_key=Some(ValWord(block_key_address bs)) ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->
FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) ->
(forall before z hp row key,reached commit en jset before ->has_word before(strlit "key")key ->
reached jset before (function_body guestFn_htab_set)z ->
heap_ptr_at z hp ->gas_cell z tx 16=Word(table_address row) ->reusable_instance_ready z hp row ->
has_word z(strlit "key")key ->table_bytes row=20 ->w2n tx+72<=w2n(table_address row) ->runtime_set_key z hp row key) ->
evaluate(commit,en)=(Some(panSem.Return ret),t) ->
history_transfer_step log en t bs tx msg fence first.
Proof.
intros R Map Ready Reads Floor Links Order Key Before After Log Cap Supported Run.
pose proof(proj1 Map)as Code.
set(P:=fun st=>R st /\read_indexes st bs tx /\transaction_fields_after_record st tx /\
(forall spec,List.In spec tx_rows ->linked_transaction_field st tx spec) /\
history_transfer_step log en st bs tx msg fence first).
assert(Same:forall u v,memory_globals v=memory_globals u ->memaddrs v=memaddrs u ->be v=be u ->P u ->P v).
{ intros u v Data Dom Byte (Tables & Indexes & Ordered & Linked & Cov).
refine(conj (runtime_message_tables_same_data u v bs pl rows n bo arr tx log builder msg fence first Data Dom Byte Tables)
(conj (read_indexes_data u v bs tx Indexes(f_equal snd Data)Dom Byte(f_equal fst Data))
(conj _ (conj _ (history_transfer_trans log en u v bs tx msg fence first Cov (history_transfer_data log u v bs tx msg fence first Data Dom Byte)))))).
- apply(transaction_field_floor_frame u v tx Ordered);intros spec _.
exact(f_equal(fun m=>m(tx+n2w(record_offset spec))%w)(f_equal fst Data)).
- intros spec Member;exact(linked_transaction_field_data u v tx spec Data Dom Byte(Linked spec Member)). }
assert(Writers:returning_frame_calls commit en P commit_writer).
{ intros f vs body ls rt Check Lookup u v value Visit Eval Inv.
destruct(Same (state_frame u)u eq_refl eq_refl eq_refl Inv)as(Tables & Indexes & Ordered & Linked & Cov).
pose proof(transfer_table_bindings_at_reached en u commit body (or_introl eq_refl)Code Visit)as Bind.
assert(J:FLOOKUP(globals u)(strlit "journal")=Some(ValWord log))
by(rewrite Bind;[exact Log|cbn[transfer_table_bindings List.map List.In];tauto]).
assert(C:FLOOKUP(globals u)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)))
by(rewrite Bind;[exact Cap|cbn[transfer_table_bindings List.map List.In];tauto]).
unfold commit_writer in Check;apply orb_true_iff in Check as[Write|Destroy].
- apply bool_decide_spec in Write;subst f;unfold lookup_code in Lookup;rewrite(proj1 commit_writer_decls)in Lookup.
destruct(_ && _)%bool in Lookup;[injection Lookup as <- _ _|discriminate Lookup].
destruct(returning_indexed_commit_jset_keeps_fields_and_message en u v bs pl rows n bo arr tx log builder msg fence first value
Map Tables Indexes Ordered Linked Before After J C Visit (fun z hp row key=>Supported u z hp row key Visit)Eval)
as(New & NewIndexes & NewOrder & NewLinks & KeepMessage).
apply(Same v (state_frame v)eq_refl eq_refl eq_refl).
refine(conj New(conj NewIndexes(conj NewOrder(conj NewLinks (history_transfer_trans log en u v bs tx msg fence first Cov _))))).
exact(conj(covered_commit_jset en u v bs pl rows n bo arr tx log builder msg fence first value
Map Tables Indexes Ordered Linked Before After J C Visit (fun z hp row key=>Supported u z hp row key Visit)Eval)
(history_relocation_commit_jset en u v bs pl rows n bo arr tx log builder msg fence first value
Map Tables Indexes Ordered Linked Before After J C Visit (fun z hp row key=>Supported u z hp row key Visit)Eval)).
- apply bool_decide_spec in Destroy;subst f;unfold lookup_code in Lookup;rewrite(proj2 commit_writer_decls)in Lookup.
destruct(_ && _)%bool in Lookup;[injection Lookup as <- _ _|discriminate Lookup].
assert(K:FLOOKUP(globals u)sk_key=Some(ValWord(block_key_address bs)))
by(rewrite Bind;[exact Key|cbn[sk_key transfer_table_bindings List.map List.In];tauto]).
destruct(returning_indexed_storage_clear_with_message u v bs pl rows n bo arr tx log builder msg fence first value
(path_mapped _ _ _ _ Map Visit)Tables Indexes Ordered Linked Order K Before After J C Eval)
as(New & NewIndexes & NewOrder & NewLinks & Keep & KeepMessage).
apply(Same v (state_frame v)eq_refl eq_refl eq_refl).
refine(conj New(conj NewIndexes(conj NewOrder(conj NewLinks (history_transfer_trans log en u v bs tx msg fence first Cov _))))).
exact(history_covered_destroy_storage u v bs pl rows n bo arr tx log builder msg fence first value
(path_mapped _ _ _ _ Map Visit)Tables Indexes Ordered Linked Order K Before After J C Eval). }
destruct(returning_indexed_commit_frame en t ret P Code Same Writers Run
(conj Ready(conj Reads(conj Floor(conj Links (history_transfer_data log en en bs tx msg fence first eq_refl eq_refl eq_refl))))))
as(_ & _ & _ & _ & Cov);exact Cov.
Qed.
End Qz3830.

Module Qz3831.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.


Import Qzd65 Qzf0d Qz229a Qz225c Qz182f Qz242f Qz1839 Qzd4 Qz3 Qz1e66 Qz1e67 Qz1 Qzd52 Qz184 Qz18 Qzdf2 Qz129e Qz2ac Qzd5d Qz81 Qz129a Qzf19 Qz54 Qz55 Qzed2 Qz1659 Qzdd3 Qz1eae Qze97 Qz129c Qz1ea9 Qz670 Qzc08 Qz6a5 Qz159 Qz129f Qz129d Qz8c5 Qzebc.
Open Scope N_scope.

Local Abbreviation commit := (function_body guestFn_modify_state_commit).
Local Abbreviation jset := (function_body guestFn_jset).
Local Definition account_row:=Build_record_table 16 20 24 32.

Local Lemma transaction_field_fits spec:List.In spec tx_rows ->record_offset spec+8<=72.
Proof.
cbn[tx_rows List.In];intros[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]]];vm_compute;discriminate.
Qed.

Import Qz233a Qz261f Qz2621 Qz2622 Qz2620.

Theorem reserved_count_jset {F}(en s t:state 64 F)
bs pl rows n bo arr tx log builder msg fence first ret ca:
let R:=fun st=>runtime_message_tables st bs pl rows n bo arr tx log builder msg fence first in
mapped en ->R s ->read_indexes s bs tx ->transaction_fields_after_record s tx ->
(forall spec,List.In spec tx_rows ->linked_transaction_field s tx spec) ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->
FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) ->
reached commit en jset s ->
has_word en(strlit "addr")ca ->reserved_address_key s bs tx msg fence first ca ->
evaluate(jset,s)=(Some(panSem.Return ret),t) ->
ReceiptHistoryRelocationStep.history_relocation_step log s t bs tx msg fence first /\
Qz382b.history_relocation_step log s t bs tx msg fence first.
Proof.
intros R Map Tables Reads Floor Links Before After Log Cap Visit Addr NewKey Run.
pose proof Tables as(hp & old & fresh & warm & Ptr & Al & Limit & BsTx & TxFence & Fence & Msg & First & Block & Ts & _).
destruct(commit_jset_operands en s tx (proj1 Map)Visit Ts)as(tab & key & value & _ & Field & T & K & V).
destruct(returning_jset_writer_frame jset s s t hp log tab key value ret
(path_mapped _ _ _ _ Map Visit)Ptr Limit ltac:(pose proof(w2n_lt hp);lia)Log Cap T K V (reached_root _ _)Run)
as(z & last & rv & stop & count & At & Eval & End & _ & Tab & Key & Value & Align & Span & _ &
Names & Domain & Byte & Write).
assert(Stop:heap_ptr_at z stop)by(unfold heap_ptr_at;rewrite Names,!FLOOKUP_UPDATE;reflexivity).
assert(Layout:R z /\read_indexes z bs tx).
{ apply(runtime_journal_keeps_read_indexes s z bs pl rows n bo arr tx log builder msg fence first
hp stop Tables Reads Ptr Stop Align Span Before After);try assumption.
- rewrite Names,!FLOOKUP_UPDATE;reflexivity.
- rewrite Names,!FLOOKUP_UPDATE;reflexivity.
- intros addr Low Away;exact(Write addr(or_introl Low)Away). }
assert(Own:message_table_regions bs pl rows n bo arr tx log builder fence first log journal_bytes).
{ left;left;unfold withdrawal_block_regions;right;right;right;left;right;split;reflexivity. }
destruct(old_owned_region_keeps_transaction_fields s z bs pl rows n bo arr tx log builder msg fence first
hp stop log journal_bytes Tables Ptr Stop (proj1 Span)Own After Domain Byte
(fun addr Low Away=>Write addr(or_introl Low)ltac:(lia)))as(Cells & RowFrame).
assert(Slot:gas_cell z tx 16=Word tab)by(rewrite Cells by(lia);exact Field).
assert(Member:List.In account_row tx_rows)by(right;left;reflexivity).
destruct(runtime_transaction_field_row z bs pl rows n bo arr tx log builder msg fence first
account_row tab(proj1 Layout)Member Slot)as(h & row & Hp & Hi & Address & RowBinding & Ready & Apart).
unfold heap_ptr_at in Stop,Hp;rewrite Stop in Hp;injection Hp as <-;subst tab.
pose proof(modify_state_commit_journal_key en s ca (proj1 Map)Addr Visit)as Exact.
change(FLOOKUP(locals s)(strlit "key")=Some(ValWord ca))in Exact.
assert(EqKey:key=ca)by(unfold has_word in K;rewrite Exact in K;now injection K).
subst key.
assert(Pass:preserves_reservations s z bs tx msg fence first).
{ intros X RX;refine(proj1(relocation_journal s z bs pl rows n bo arr tx log builder msg fence first
hp stop Tables Ptr Stop Align Span Before After _ _ Domain Byte _ X RX)).
- rewrite Names,!FLOOKUP_UPDATE;reflexivity.
- rewrite Names,!FLOOKUP_UPDATE;reflexivity.
- intros addr Low Away;exact(Write addr(or_introl Low)Away). }
pose proof(reserved_address_key_row z bs tx msg fence first ca account_row stop row
(reserved_address_key_keep s z _ _ _ _ _ _ Pass NewKey)Member eq_refl Slot Stop Ready)as Query.
pose proof(path_mapped _ _ _ _(path_mapped _ _ _ _ Map Visit)At)as MapZ.
assert(Row:truncate_row z stop row).
{ destruct(RowFrame account_row Member(Links account_row Member))
as(h & current & H & Current & Linked).
change(gas_cell z tx 16=Word(table_address current))in Current.
rewrite Slot in Current;injection Current as Address.
assert(Eq:current=row)by(exact(reusable_address_unique z h stop current row (proj1 Linked)Ready(eq_sym Address))).
subst current;exact(conj Ready(proj2 Linked)). }
assert(SetFrame:forall X,runtime_tables_owning z bs tx msg fence first X ->
runtime_tables_owning last bs tx msg fence first X /\
forall b len a,X b len ->contained_word b len a ->memory last a=memory z a).
{ intros X RX.
set(base:=message_table_regions bs pl rows n bo arr tx log builder fence first).
set(O:=fun ptr len=>base ptr len \/X ptr len).
pose proof(join_reservations z bs tx msg fence first base X (proj1 Layout) RX)as Group.
assert(BsR:O bs 80)by(left;left;left;left;split;reflexivity).
assert(TxR:O tx 72)by(left;left;right;split;reflexivity).
assert(MsgR:O fence(w2n first-w2n fence))by(left;right;split;reflexivity).
assert(Q:resident_tx_key z (table_address row) ca)by(exists stop,row;exact(conj Stop(conj eq_refl(conj Row Query)))).
destruct(resident_tx_tables z last bs tx msg fence first account_row (table_address row) ca value rv
O BsR TxR MsgR MapZ Group Member Q Slot Tab Key Value Eval)as(Post & Keep & _).
split;[exact(runtime_table_restriction last bs tx msg fence first O X(fun ptr len I=>or_intror I)Post)|].
intros b len a I W;exact(Keep b len a (or_intror I) W). }
split.
- refine(ReceiptHistoryRelocationStep.history_relocation_trans log s z t bs tx msg fence first _
(ReceiptHistoryRelocationStep.history_relocation_trans log z last t bs tx msg fence first _
(ReceiptHistoryRelocationStep.history_relocation_frame log last t _ _ _ _ _ End))).
+ refine(Qz32aa.history_relocation_journal s z bs pl rows n bo arr tx log builder msg fence first hp stop Tables Ptr Stop Align Span Before After _ _ Domain Byte _).
* rewrite Names,!FLOOKUP_UPDATE;reflexivity.
* rewrite Names,!FLOOKUP_UPDATE;reflexivity.
* intros addr Low Away;exact(Write addr(or_introl Low)Away).
+ intros X RX;destruct(SetFrame X RX)as(Post & Keep);split;[exact Post|].
intros b len I _ a W;exact(Keep b len a I W).
- refine(Qz382b.history_relocation_trans log s z t bs tx msg fence first _
(Qz382b.history_relocation_trans log z last t bs tx msg fence first _
(Qz382b.history_relocation_frame log last t _ _ _ _ _ End))).
+ refine(Qz382c.history_relocation_journal s z bs pl rows n bo arr tx log builder msg fence first hp stop Tables Ptr Stop Align Span Before After _ _ Domain Byte _).
* rewrite Names,!FLOOKUP_UPDATE;reflexivity.
* rewrite Names,!FLOOKUP_UPDATE;reflexivity.
* intros addr Low Away;exact(Write addr(or_introl Low)Away).
+ intros X RX;destruct(SetFrame X RX)as(Post & Keep);split;[exact Post|].
intros b len I _ a W;exact(Keep b len a I (proj1 W)).
Qed.
End Qz3831.

Module Qz3832.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.

Import Qz4f5 Qz225f Qz2260 Qz220a Qzd4 Qz3 Qz1eaf Qz1 Qzd52 Qz18 Qzdf7 Qz2ac Qz12a3 Qz81 Qz129a Qz54 Qz55 Qz64f Qz1eb5 Qz1eb4 Qze97 Qz152e Qz5 Qzc08 Qz8f2 Qz6ac Qz6a5 Qz159 Qz129f Qz129d Qz8c5 Qz1e69.
Import Qz225b Qz220e Qz225d Qz225c Qz225e.
Import ReceiptHistoryRelocationStep ReceiptHistoryCoveredDestroy Qz32aa.
Open Scope N_scope.

Local Abbreviation commit := (function_body guestFn_modify_state_commit).
Local Abbreviation clear_storage := (function_body guestFn_destroy_storage).
Local Abbreviation jset := (function_body guestFn_jset).

Local Definition commit_writer f:=bool_decide(f=strlit "jset")||bool_decide(f=strlit "destroy_storage").
Local Example commit_writer_decls:
FLOOKUP guest_table(strlit "jset")=Some(
[(strlit "t",One);(strlit "key",One);(strlit "value",One)],(jset,One)) /\
FLOOKUP guest_table(strlit "destroy_storage")=Some([(strlit "addr",One)],(clear_storage,One)).
Proof. vm_compute;split;reflexivity. Qed.

Local Opaque evaluate guest_table arithmetic_reader.


Import Qz233a Qz2623 Qz3831.


Definition count_move {F} log (s t:state 64 F)bs tx msg fence first:=
history_relocation_step log s t bs tx msg fence first /\
Qz382b.history_relocation_step log s t bs tx msg fence first.
Lemma count_move_trans {F} log (s u t:state 64 F)bs tx msg fence first:
count_move log s u bs tx msg fence first ->count_move log u t bs tx msg fence first ->
count_move log s t bs tx msg fence first.
Proof.
intros (H & L)(H' & L');split.
- exact(history_relocation_trans log s u t bs tx msg fence first H H').
- exact(Qz382b.history_relocation_trans log s u t bs tx msg fence first L L').
Qed.
Lemma count_move_data {F} log (s t:state 64 F)bs tx msg fence first:
memory_globals t=memory_globals s ->memaddrs t=memaddrs s ->be t=be s ->count_move log s t bs tx msg fence first.
Proof.
intros D M B;split.
- exact(history_relocation_data log s t bs tx msg fence first D M B).
- exact(Qz382b.history_relocation_data log s t bs tx msg fence first D M B).
Qed.

Theorem reserved_count_commit {F}(en t:state 64 F)
bs pl rows n bo arr tx log builder msg fence first ret:
let R:=fun st=>runtime_message_tables st bs pl rows n bo arr tx log builder msg fence first in
mapped en ->R en ->read_indexes en bs tx ->transaction_fields_after_record en tx ->
(forall spec,List.In spec tx_rows ->linked_transaction_field en tx spec) ->
storage_key_order bs tx ->FLOOKUP(globals en)sk_key=Some(ValWord(block_key_address bs)) ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->
FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) ->
forall ca,has_word en(strlit "addr")ca ->reserved_address_key en bs tx msg fence first ca ->
evaluate(commit,en)=(Some(panSem.Return ret),t) ->
count_move log en t bs tx msg fence first.
Proof.
intros R Map Ready Reads Floor Links Order Key Before After Log Cap ca Addr Res Run.
pose proof(proj1 Map)as Code.
set(P:=fun st=>R st /\read_indexes st bs tx /\transaction_fields_after_record st tx /\
(forall spec,List.In spec tx_rows ->linked_transaction_field st tx spec) /\
count_move log en st bs tx msg fence first).
assert(Same:forall u v,memory_globals v=memory_globals u ->memaddrs v=memaddrs u ->be v=be u ->P u ->P v).
{ intros u v Data Dom Byte (Tables & Indexes & Ordered & Linked & Cov).
refine(conj (runtime_message_tables_same_data u v bs pl rows n bo arr tx log builder msg fence first Data Dom Byte Tables)
(conj (read_indexes_data u v bs tx Indexes(f_equal snd Data)Dom Byte(f_equal fst Data))
(conj _ (conj _ (count_move_trans log en u v bs tx msg fence first Cov (count_move_data log u v bs tx msg fence first Data Dom Byte)))))).
- apply(transaction_field_floor_frame u v tx Ordered);intros spec _.
exact(f_equal(fun m=>m(tx+n2w(record_offset spec))%w)(f_equal fst Data)).
- intros spec Member;exact(linked_transaction_field_data u v tx spec Data Dom Byte(Linked spec Member)). }
assert(Writers:returning_frame_calls commit en P commit_writer).
{ intros f vs body ls rt Check Lookup u v value Visit Eval Inv.
destruct(Same (state_frame u)u eq_refl eq_refl eq_refl Inv)as(Tables & Indexes & Ordered & Linked & Cov).
pose proof(transfer_table_bindings_at_reached en u commit body (or_introl eq_refl)Code Visit)as Bind.
assert(J:FLOOKUP(globals u)(strlit "journal")=Some(ValWord log))
by(rewrite Bind;[exact Log|cbn[transfer_table_bindings List.map List.In];tauto]).
assert(C:FLOOKUP(globals u)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)))
by(rewrite Bind;[exact Cap|cbn[transfer_table_bindings List.map List.In];tauto]).
unfold commit_writer in Check;apply orb_true_iff in Check as[Write|Destroy].
- apply bool_decide_spec in Write;subst f;unfold lookup_code in Lookup;rewrite(proj1 commit_writer_decls)in Lookup.
destruct(_ && _)%bool in Lookup;[injection Lookup as <- _ _|discriminate Lookup].
assert(AtKey:reserved_address_key u bs tx msg fence first ca).
{ refine(reserved_address_key_keep en u _ _ _ _ _ _ _ Res).
intros X RX;exact(proj1(proj1 Cov X RX)). }
destruct(reserved_address_jset en u v bs pl rows n bo arr tx log builder msg fence first value ca
Map Tables Indexes Ordered Linked Before After J C Visit Addr AtKey Eval)
as(New & NewIndexes & NewOrder & NewLinks & _).
apply(Same v (state_frame v)eq_refl eq_refl eq_refl).
refine(conj New(conj NewIndexes(conj NewOrder(conj NewLinks (count_move_trans log en u v bs tx msg fence first Cov _))))).
exact(reserved_count_jset en u v bs pl rows n bo arr tx log builder msg fence first value ca
Map Tables Indexes Ordered Linked Before After J C Visit Addr AtKey Eval).
- apply bool_decide_spec in Destroy;subst f;unfold lookup_code in Lookup;rewrite(proj2 commit_writer_decls)in Lookup.
destruct(_ && _)%bool in Lookup;[injection Lookup as <- _ _|discriminate Lookup].
assert(K:FLOOKUP(globals u)sk_key=Some(ValWord(block_key_address bs)))
by(rewrite Bind;[exact Key|cbn[sk_key transfer_table_bindings List.map List.In];tauto]).
destruct(returning_indexed_storage_clear_with_message u v bs pl rows n bo arr tx log builder msg fence first value
(path_mapped _ _ _ _ Map Visit)Tables Indexes Ordered Linked Order K Before After J C Eval)
as(New & NewIndexes & NewOrder & NewLinks & Keep & KeepMessage).
apply(Same v (state_frame v)eq_refl eq_refl eq_refl).
refine(conj New(conj NewIndexes(conj NewOrder(conj NewLinks (count_move_trans log en u v bs tx msg fence first Cov _))))).
split.
exact(proj2(history_covered_destroy_storage u v bs pl rows n bo arr tx log builder msg fence first value
(path_mapped _ _ _ _ Map Visit)Tables Indexes Ordered Linked Order K Before After J C Eval)).
exact(proj2(Qz382f.history_covered_destroy_storage u v bs pl rows n bo arr tx log builder msg fence first value
(path_mapped _ _ _ _ Map Visit)Tables Indexes Ordered Linked Order K Before After J C Eval)). }
destruct(returning_indexed_commit_frame en t ret P Code Same Writers Run
(conj Ready(conj Reads(conj Floor(conj Links (count_move_data log en en bs tx msg fence first eq_refl eq_refl eq_refl))))))
as(_ & _ & _ & _ & Cov);exact Cov.
Qed.
End Qz3832.

Module Qz3833.
(* The payload row words lie below the block state and above both scratch areas. *)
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
Import Qz1c5b Qzd65 Qz2244 Qz129a Qz2258 Qz182f Qz22f6 Qz3 Qz1 Qz44f Qz12bc Qz186f Qz1c51 Qz5d5 Qz81 Qzf19 Qz2f53 Qz203d Qze3 Qze99 Qze97 Qzf0d Qz5 Qz1e Qzddd Qz1c58.
Import Qz1631 Qz36fb.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Theorem transfer_getter_tracked input ctxt initial k s t ret lower bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let start:=set_clock k initial in
reached Qz1e.entry_call start(function_body guestFn_get_account)s ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
evaluate(function_body guestFn_get_account,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
w2n sponge_frontier<=w2n bs ->
forall key,receipt_query s bs tx key ->has_word s(strlit "addr")key ->
(runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first /\read_indexes s bs tx) ->
forall X,runtime_tables_owning s bs tx msg fence first X ->frozen X (low_spot start) s t.
Proof.
intros D start Visit U P Run Time Sponge key Query Ka Ix X RX.
pose proof(proj1 Ix)as RM.
set(base:=message_table_regions bs pl rows n bo arr tx log builder fence first).
set(O:=fun ptr len=>base ptr len \/X ptr len).
pose proof(join_reservations s bs tx msg fence first base X RM RX)as Tables.
assert(BsR:O bs 80)by(left;left;left;left;split;reflexivity).
assert(TxR:O tx 72)by(left;left;right;split;reflexivity).
assert(MsgR:O fence(w2n first-w2n fence))by(left;right;split;reflexivity).
assert(P88:O(n2w 88)(w2n bs+80-88))by(left;left;left;right;right;right;right;right;split;reflexivity).
assert(Watch:frozen O (low_spot start) s t).
{ destruct Query as[Separated|(TxKey & BlockKey)].
- assert(L:lookup_key s bs tx key).
{ destruct Separated as[Lo|Hi];[exact(Qz2258.transfer_low_key s bs pl rows n bo arr tx log builder msg fence first key RM (proj2 Ix) Lo)|now left]. }
destruct(key_facts_of_lookup s bs tx key (proj2 Ix) L)as(Tx & Bl).
exact(proj2(proj2(tri_account_tables_k (low_spot start) input ctxt initial k(function_body guestFn_get_account)s s t ret bs pl rows n bo arr tx log builder msg fence first O
D Visit(reached_root _ _) RM Tables BsR TxR MsgR Sponge key Tx Bl Ka
(witness_tri input ctxt initial k s t ret lower bs pl rows n bo arr tx log builder msg fence first O s D Visit U P Run Time Sponge P88)Run))).
- assert(Pair:runtime_message_tables t bs pl rows n bo arr tx log builder msg fence first /\
runtime_tables_owning t bs tx msg fence first O /\frozen O (low_spot start) s t).
{ refine(returning_account_frame_k input ctxt initial k(function_body guestFn_get_account)s s t ret
(fun u=>runtime_message_tables u bs pl rows n bo arr tx log builder msg fence first /\
runtime_tables_owning u bs tx msg fence first O /\frozen O (low_spot start) s u)
D Visit(reached_root _ _)(conj RM(conj Tables(fun a _=>eq_refl))) _ _ _ _ Run).
- intros u v E (R & A & Fz);split;[exact(runtime_msg_state_frame u v _ _ _ _ _ _ _ _ _ _ _ _ E R)|].
exact(conj(preserve_reservations_frame u v bs tx msg fence first E O A)(frozen_frame O (low_spot start) s u v E Fz)).
- intros u((hp & _ & _ & _ & H & Al & Hi & B & T & Fm & Mf & End & _) & _).
exists hp;split;[exact H|split;[exact Al|lia]].
- intros u v hp next (R & A & Fz) Fr;split.
+ exact(runtime_heap_frame u v bs pl rows n bo arr tx log builder msg fence first hp next R Fr).
+ split;[exact(owning_heap_frame u v _ _ _ _ _ _ hp next A Fr)|].
intros a T;rewrite(table_older_words _ _ _ _ Fr a(tracked_below u (low_spot start) bs tx msg fence first O hp a A(table_heap_before _ _ _ _ Fr)T));exact(Fz a T).
- intros en last v At Fr Ad (R & A & Fz) Opt.
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ At Run Opt)as Ck.
pose proof(reached_trans _ _ _ _ _ _ Visit At)as Site.
destruct(resident_layout input ctxt initial k en last v lower bs pl rows n bo arr tx log builder msg fence first
D Site U P Opt ltac:(lia) Sponge key (table_resident_key_frame s en tx 8 20 key Fr TxKey)
(table_resident_key_frame s en bs 72 20 key Fr BlockKey) (Ad key Ka) R O A BsR TxR MsgR P88)
as(Post & Own & Keep).
exact(conj Post(conj Own(fun a H=>eq_trans(Keep a H)(Fz a H)))). }
exact(proj2(proj2 Pair)). }
intros a (Lo & b & len & R & C);apply Watch;split;[exact Lo|exists b,len;exact(conj(or_intror R) C)].
Qed.
End Qz3833.

Module Qz3834.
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
Import Qz1c5b Qz1280 Qzd65 Qz1cfc Qz2221 Qz2a47 Qz182f Qz8b7 Qz3 Qz1 Qz1d01 Qz44f Qz23 Qz1299 Qz1296 Qz12bc Qz127e Qz18 Qz186f Qzdf7 Qz2ac Qz5d5 Qz81 Qz129a Qzf19 Qz54 Qz32cb Qz32cc Qze3 Qze97 Qzf0d Qz5 Qz1e Qz8f2 Qz173 Qz1c58.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import Qz4f5 Qz225f Qz2260 Qz220a Qzd4 Qz3 Qz1eaf Qz1 Qzd52 Qz18 Qzdf7 Qz2ac Qz12a3 Qz81 Qz129a Qz54 Qz55 Qz64f Qz1eb5 Qz1eb4 Qze97 Qz152e Qz5 Qzc08 Qz8f2 Qz6ac Qz6a5 Qz159 Qz129f Qz129d Qz8c5 Qz1e69.
Import Qz225b Qz220e Qz225d Qz225c Qz225e.
Import ReceiptHistoryRelocationStep ReceiptHistoryCoveredDestroy Qz32aa.
Open Scope N_scope.

Local Abbreviation commit := (function_body guestFn_modify_state_commit).
Local Abbreviation clear_storage := (function_body guestFn_destroy_storage).
Local Abbreviation jset := (function_body guestFn_jset).

Import Qz382a Qz32ad Qz12ab Qz1659 Qz670 Qz8b8.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation lookup:=(function_body guestFn_get_account).

Import Qz3832 Qz1e67 Qz233a Qz3152 Qz2f53 Qz1ebf.


Definition count_address (s:S) bs tx msg fence first addr :=
separated_block_account_key bs addr \/reserved_address_key s bs tx msg fence first addr.

Definition count_set_keys (en:S) tx:=
(forall before z hp row key,reached commit en jset before ->has_word before(strlit "key")key ->
reached jset before (function_body guestFn_htab_set)z ->
heap_ptr_at z hp ->gas_cell z tx 16=Word(table_address row) ->reusable_instance_ready z hp row ->
has_word z(strlit "key")key ->table_bytes row=20 ->w2n tx+72<=w2n(table_address row) ->runtime_set_key z hp row key) .

Definition count_helper (en:S) body bs pl rows n bo arr:=
exists tx log buf msg fence first,
indexed_transfer_tables en bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first /\
storage_key_order bs tx /\FLOOKUP(globals en)sk_key=Some(ValWord(block_key_address bs)) /\
w2n sponge_frontier<=w2n bs /\w2n bs+80<=w2n log /\w2n log+journal_bytes<=w2n tx /\
w2n log+journal_bytes<=w2n bo /\w2n(block_key_address bs)+64<=w2n bo /\
FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) /\
FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) /\
(body=commit ->exists key,has_word en(strlit "addr")key /\count_address en bs tx msg fence first key) /\
(body=lookup ->exists key,has_word en(strlit "addr")key /\count_address en bs tx msg fence first key).

Lemma count_mutation (start s t:S) bs pl rows n bo arr tx log buf msg fence first:
runtime_message_tables s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ->
w2n log+journal_bytes<=w2n bo ->w2n(block_key_address bs)+64<=w2n bo ->
ReceiptHistoryRelocationStep.history_relocation_step log s t bs tx msg fence first ->
Qz382b.history_relocation_step log s t bs tx msg fence first ->
count_account_exit start s t bs pl rows n bo arr.
Proof.
intros R Log Key Hi Lo.
exists tx,log,buf,msg,fence,first;split;[exact R|split;[exact Log|split;[exact Key|]]].
intros X RX;split;[exact(proj1(Hi X RX))|].
intros b len p Own A [Above|(Below & _)].
- exact(proj2(Hi X RX)b len Own Above p A).
- exact(proj2(Lo X RX)b len Own Logic.I p (conj A Below)).
Qed.

Theorem count_helper_exit input ctxt s0 k lower (s t:S) body ret bs pl rows n bo arr:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
mapped s ->(body=lookup ->reached Qz1e.entry_call start lookup s) ->
List.In body [clear_storage;lookup;commit] ->evaluate(body,s)=(Some(panSem.Return ret),t) ->
lower<=clock t ->count_helper s body bs pl rows n bo arr ->
count_account_exit start s t bs pl rows n bo arr.
Proof.
intros D start U P Ms Origin Kind Run Time
(tx & log & buf & msg & fence & first & (RM & Reads & Fields & Links) & Order & Key & Front &
Before & After & LogBo & KeyBo & Log & Cap & Supported & Query).
destruct Kind as[<-|[<-|[<-|[]]]].
- refine(count_mutation start s t bs pl rows n bo arr tx log buf msg fence first RM LogBo KeyBo _ _).
+ exact(proj2(ReceiptHistoryCoveredDestroy.history_covered_destroy_storage s t bs pl rows n bo arr tx log _ msg fence first ret
Ms RM Reads Fields Links Order Key Before After Log Cap Run)).
+ exact(proj2(Qz382f.history_covered_destroy_storage s t bs pl rows n bo arr tx log _ msg fence first ret
Ms RM Reads Fields Links Order Key Before After Log Cap Run)).
- pose proof(Origin eq_refl)as Site.
destruct(Query eq_refl)as(addr & Addr & Lookup).
set(builder:=BuilderKeyBuffer buf).
assert(Ix:indexed_transfer_tables s bs pl rows n bo arr tx log builder msg fence first)
by exact(conj RM(conj Reads(conj Fields Links))).
assert(Q:receipt_query s bs tx addr).
{ destruct Lookup as[L|R];[now left|right;exact(reserved_address_key_reads s bs tx msg fence first addr R Reads)]. }
exists tx,log,buf,msg,fence,first;split;[exact RM|split;[exact LogBo|split;[exact KeyBo|]]].
intros X RX;split.
{ destruct Lookup as[L|R].
- exact(proj1(getter_relocation input ctxt s0 k s t ret lower bs pl rows n bo arr tx log builder msg fence first addr
D Site U P Run Time Front Addr L Ix X RX)).
- destruct(reserved_account_frames input ctxt s0 k s t addr lower bs pl rows n bo arr tx log builder msg fence first ret
D Site U P Ix Addr R Front Run Time)as(_ & Rel & _).
exact(proj1(Rel X RX)). }
intros b len a I W [(High & _)|(_ & Low)].
+ refine(Qz32b1.transfer_getter_tracked input ctxt s0 k s t ret lower bs pl rows n bo arr tx log builder msg fence first
D Site U P Run Time Front addr Q Addr (conj RM Reads) X RX a _).
split;[unfold contained_word in W;lia|exists b,len;exact(conj I W)].
+ refine(Qz3833.transfer_getter_tracked input ctxt s0 k s t ret lower bs pl rows n bo arr tx log builder msg fence first
D Site U P Run Time Front addr Q Addr (conj RM Reads) X RX a _).
split;[exact Low|exists b,len;exact(conj I W)].
- destruct(Supported eq_refl)as(ca & Addr & [Sep|ResKey]).
+ assert(Keys:count_set_keys s tx).
{ intros u z hp row key Visit Arg _ _ _ _ _ Width Lower.
pose proof(modify_state_commit_journal_key s u ca (proj1 Ms) Addr Visit)as Exact.
change(FLOOKUP(locals u)(strlit "key")=Some(ValWord ca))in Exact.
assert(key=ca)by(unfold has_word in Arg;rewrite Exact in Arg;now injection Arg).
destruct Order as(Lo & Hi);subst key;left;rewrite Width;destruct Sep as[Small|High];[left;left;lia|right;exact High]. }
refine(count_mutation start s t bs pl rows n bo arr tx log buf msg fence first RM LogBo KeyBo _ _).
* exact(proj2(Qz32ad.history_covered_modify_commit s t bs pl rows n bo arr tx log _ msg fence first ret
Ms RM Reads Fields Links Order Key Before After Log Cap Keys Run)).
* exact(proj2(Qz3830.history_covered_modify_commit s t bs pl rows n bo arr tx log _ msg fence first ret
Ms RM Reads Fields Links Order Key Before After Log Cap Keys Run)).
+ destruct(reserved_count_commit s t bs pl rows n bo arr tx log _ msg fence first ret
Ms RM Reads Fields Links Order Key Before After Log Cap ca Addr ResKey Run)as(Hi & Lo).
exact(count_mutation start s t bs pl rows n bo arr tx log buf msg fence first RM LogBo KeyBo Hi Lo).
Qed.
End Qz3834.

Module Qz3835.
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
Import Qzcb8 Qz1101 Qz1051 Qz3 Qz17c Qzcb7 Qz107e Qzd59 Qzcc2 Qz5d5 Qze1 Qz81 Qz54 Qz1050 Qz5 Qz1e Qz1f4c Qz1400.
Open Scope N_scope.

Import Qz176b Qzc5c Qz173 Qz13d2 Qzcb0 Qz3b8 Qze0 Qz4a6 Qz1c2 Qz18 Qzd46 Qz63 Qz4f Qz159 Qz4a Qz23 Qzf7 Qz55 Qz2ac Qze3 Qz450 Qz111f Qz10e3 Qz4ff Qz31b.


Import Qz13ac Qz1435 Qzd65 Qzd62 Qz8b7 Qzd57 Qz140e Qzd1f Qzf0d Qz6ac Qz6ad Qz1433 Qz1c7 Qze1 Qz81 Qz118d Qzd4 Qz628 Qz5ff Qz1393 Qz1394 Qz1 Qz3ab Qz8f2 Qzd52.
Import Qz12bc Qz12ab Qzdf7.
Local Abbreviation commit := (function_body guestFn_modify_state_commit).
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation lookup:=(function_body guestFn_get_account).


Import Qz3834 Qzfe6 Qz382 Qz37ba Qz37cd.
Local Definition inside_tx f:=after_builder_name f && after_init_name f.
Local Definition helper_keys:=[sk_key;strlit "journal";strlit "journal_cap"].
Local Example helper_keys_ok:
forallb(fun k=>forallb(Qz17c.entry_ok k inside_tx)(functions guestAst) &&
keeps_key k inside_tx tx_body && keeps_key k inside_tx receipt_prefix) helper_keys=true.
Proof. vm_compute;reflexivity. Qed.

Definition helper_tables (x:S) body bs pl rows n bo arr:=
exists tx log buf msg fence first,
indexed_transfer_tables x bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first /\
FLOOKUP(globals x)(strlit "journal")=Some(ValWord log) /\
w2n log+journal_bytes<=w2n tx /\
(body=commit ->exists key,has_word x(strlit "addr")key /\count_address x bs tx msg fence first key) /\
(body=lookup ->exists key,has_word x(strlit "addr")key /\count_address x bs tx msg fence first key).

Theorem count_helper_from_tables (start en caller x:S) body bo arr pl rows n bs cell:
code en=guest_table ->block_places start bo pl bs cell ->
count_state start en bo arr pl rows n bs cell ->
FLOOKUP(globals en)sk_key=Some(ValWord(block_key_address bs)) ->
reached tx_body en message_continuation caller ->reached receipt_prefix caller body x ->
helper_tables x body bs pl rows n bo arr ->count_helper x body bs pl rows n bo arr.
Proof.
intros C (b & _ & _ & _ & _ & Sw & Wb & _ & Klo & _) State Sk Visit R
(tx & log & buf & msg & fence & first & Tables & Log & End & Keys).
assert(Names:forall k,List.In k helper_keys ->FLOOKUP(globals x)k=FLOOKUP(globals en)k).
{ intros k I;pose proof helper_keys_ok as OK;apply forallb_forall with(x:=k)in OK;[|exact I].
apply andb_true_iff in OK as(Pair & Pre);apply andb_true_iff in Pair as(Closed & Body).
rewrite(proj2(reached_keeps_key _ _ Closed _ _ _ _ (path_code _ _ C _ _ Visit) Pre R)).
exact(proj2(reached_keeps_key _ _ Closed _ _ _ _ C Body Visit)). }
pose proof State as((((_ & (idx & hp & key & j & hdr & tab & _ & Key & J & Cap & _ & Gap & Fit & _) & _) & _) & _) & _).
rewrite Sk in Key;injection Key as <-.
rewrite (Names (strlit "journal") ltac:(right;left;reflexivity)),J in Log;injection Log as <-.
exists tx,j,buf,msg,fence,first.
split;[exact Tables|split;[unfold storage_key_order;split;lia|]].
rewrite (Names sk_key ltac:(left;reflexivity)), (Names (strlit "journal") ltac:(right;left;reflexivity)),
(Names (strlit "journal_cap") ltac:(right;right;left;reflexivity)).
split;[exact Sk|];do 5(split;[lia|]);exact(conj J(conj Cap Keys)).
Qed.
End Qz3835.

Module Qz3836.
Import Qz1395.
Import Qzfe5 Qzed2 Qzc08 Qz10e4 Qz1321.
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
Import Qz1f09 Qz1ef9 Qz1f0a Qz1c09 Qz1c13 Qz1f38 Qz2125 Qz20f7 Qz22f5 Qz8d7 Qzd4 Qz3 Qz17c Qz1 Qz1eed Qz44f Qz1a9 Qz23 Qz18 Qz186f Qz185f Qz185e Qz1c53 Qz2ac Qz5d5 Qz1390 Qze1 Qz81 Qz11c8 Qz203d Qze3 Qz129b Qze97 Qzf0d Qz12ad Qz5 Qz670 Qz1e Qz159 Qz1c58.
Import Qz927 Qz8e9.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.


Import Qz30cf Qz1060 Qz3220 Qzf7 Qzcca Qz6ad Qz876 Qz32a Qz31f Qz105f Qzfe6 Qzc74 Qze2d Qzab6 Qz8e8 Qze2e Qz8e6 Qz8f Qze0.
Import Qz3662 Qz3660 Qzc0d Qz20d6 Qz21ab Qz129a Qz12ab Qz6a5 Qz233a Qz8f2 Qzd52 Qzdf7 Qz6ac Qz8b7 Qz182f Qz220d Qzc08 Qzd65 Qz8c5 Qz129d Qz129f Qzdf2 Qz4f Qz203d Qz1659 Qz337b Qz55 Qz1ef9 Qz2151 Qz54.
Import Qz1c12.
Import Qzc09.
Import Qz44a Qz318.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qz37dc Qz37dd Qz3504 Qz37de Qz37e1 Qz350c Qz37e0 Qz37e3 Qz37e2 Qzddd Qz4a Qz220e ReceiptHistoryRelocationStep ReceiptHistoryCoveredTransfer ReceiptHistoryCoveredDestroy Qz26b4 Qz26b2 Qz1eb6 Qzc54 Qz3ab Qz37e6 Qz32ef Qz1.
Local Abbreviation commit:=(function_body guestFn_modify_state_commit).
Local Abbreviation clear_storage:=(function_body guestFn_destroy_storage).
Local Abbreviation query:=(function_body guestFn_get_account_optional).

Import Qz160d Qz6ad Qzcca Qz876 Qz8eb Qze1 Qz1e51 Qzd54 Qz1d56 Qz17c Qz44d Qz608 Qz1e Qz453 Qz44f Qz23 Qz44e Qz41a Qz3ae Qz7c1.
Import Qzf7 Qzfe6.
Local Abbreviation S0:=(state 64 HostMemory.HostMemory).
Example tail_marks:forallb(excluded_entry tail_marker early_calls)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Example continuation_after_start:
before_cut tail_marker ProofBatch0085.Qz1d56.journal_entry_mark ProofBatch0085.Qz1d56.before_journal_name message_continuation=false.
Proof. vm_compute;reflexivity. Qed.
Example scratch_names:forallb(fun k=>forallb(entry_ok k after_keccak_init)(functions guestAst)&&keeps_key k after_keccak_init initialized_attempt_tail)
[strlit "keccak_st";strlit "keccak_pad"]=true.
Proof. vm_compute;reflexivity. Qed.
Lemma skip_before_tail {F} a b (s dest:state 64 F) p:
code s=guest_table ->excludes_site tail_marker early_calls a=true ->tail_marker(Seq a b)=false ->tail_marker p=true ->
reached(Seq a b)s p dest ->exists u,evaluate(a,s)=(None,u) /\reached b u p dest.
Proof.
intros C Early Off Mark Visit;destruct(reach_first _ _ _ _ Visit) as [(<- & <-)|(q & t & Edge & Tail)];[congruence|].
inversion Edge;subst.
- pose proof(excluded_reach _ _ tail_marks _ _ _ _ C Early Tail);congruence.
- eauto.
Qed.
Theorem tail_scratch {F}(s u:state 64 F):mapped s ->base_addr s=n2w sourceBase ->reached Qz1e.entry_call s initialized_attempt_tail u ->
keccak_scratch_layout u sponge_state_address sponge_pad_address sponge_frontier.
Proof.
intros M Base Path;assert(Mark:tail_marker initialized_attempt_tail=true)by(vm_compute;reflexivity).
destruct(reach_first _ _ _ _ Path) as [(E & _)|(q & t & Edge & Tail)];[rewrite <-E in Mark;discriminate Mark|].
inversion Edge;subst.
match goal with E:Qz81.entry_call _ _ _ _ _ _ |- _=>destruct E as (vs & Args & L & _);
unfold lookup_code in L;rewrite(proj1 M),entry_declaration in L;destruct(_ && _)%bool in L;[injection L as <- _ _|discriminate] end.
lazymatch type of Tail with reached _ ?x _ _=>change(reached(function_body guestFn_main)x initialized_attempt_tail u) in Tail end.
rewrite main_scratch_prefix in Tail.
lazymatch type of Tail with reached _ ?x _ _=>set(entry:=x) in Tail end.
assert(C:code entry=guest_table) by exact(proj1 M).
destruct(skip_before_tail first_initializer _ entry u _ C eq_refl eq_refl Mark Tail) as (a & Mem & T1).
pose proof(evaluate_code_invariant _ _ _ _ Mem) as Ca;rewrite C in Ca.
destruct(skip_before_tail sha_start _ a u _ Ca eq_refl eq_refl Mark T1) as (b & Sha & T2).
pose proof(evaluate_code_invariant _ _ _ _ Sha) as Cb;rewrite Ca in Cb.
destruct(skip_before_tail sponge_start _ b u _ Cb eq_refl eq_refl Mark T2) as (c & Sponge & T3).
exact(fixed_runtime_scratch_layout entry a b c M Base Mem Sha Sponge _ u T3).
Qed.
(* Names and early addresses at the message continuation. *)
Theorem continuation_layout input ctxt s0 k (caller:S0) bs tx:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->base_addr start=n2w sourceBase ->reached Qz1e.entry_call start message_continuation caller ->
FLOOKUP(globals caller)(strlit "bs")=Some(ValWord bs) ->FLOOKUP(globals caller)(strlit "ts")=Some(ValWord tx) ->w2n bs+80<=w2n tx ->
keccak_scratch_layout caller sponge_state_address sponge_pad_address sponge_frontier /\
FLOOKUP(globals caller)sk_key=Some(ValWord(block_key_address bs)) /\
exists log,FLOOKUP(globals caller)(strlit "journal")=Some(ValWord log) /\FLOOKUP(globals caller)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) /\
w2n(block_key_address bs)+64<=w2n log /\w2n log+journal_bytes<=w2n tx.
Proof.
intros D start M Base Root Bs Ts Pos;pose proof(proj1 M)as C.
destruct ProofBatch0085.Qz1d56.journal_entry_checks as(_ & _ & _ & Closed & Good).
destruct(reached_cut _ _ _ Closed _ _ _ _ C Good continuation_after_start Root)as(q & st & Q & At & Path).
pose proof(reached_selected tail_marker _ _ _ _ C At Q)as In0;rewrite unique_initialized_tail in In0;destruct In0 as[<-|[]].
pose proof(tail_scratch start st M Base At)as Scr.
destruct(tail_transaction_floor input ctxt s0 k st _ caller bs tx D At Path Bs Ts Pos)as(j & Lo & Hi & J).
destruct(initialized_block_key_address input ctxt s0 k st D At)as(base & BG & Key).
pose proof(path_code _ _ C _ _ At)as Cs.
pose proof scratch_names as N0;cbn[forallb]in N0;rewrite !andb_true_iff in N0;destruct N0 as((N1 & N2) & (N3 & N4) & _).
split;[|split].
- unfold keccak_scratch_layout in *;rewrite(proj2(reached_keeps_key _ _ N1 _ _ _ _ Cs N2 Path)),(proj2(reached_keeps_key _ _ N3 _ _ _ _ Cs N4 Path));exact Scr.
- destruct initialized_tail_checked as(_ & _ & _ & _ & Stable & Keeps & _).
rewrite(proj2(reached_keeps_key _ _ (proj1 block_pointer_after_init) _ _ _ _ Cs (proj2 block_pointer_after_init) Path)),BG in Bs;injection Bs as <-.
rewrite(proj2(reached_keeps_key _ _ Keeps _ _ _ _ Cs Stable Path));exact Key.
- destruct journal_globals_fixed as((JStable & JK) & CStable & CK).
destruct(initialized_tail_journal start st M Base At)as(key & log & stop & (_ & _ & Cap & _) & _).
exists j;split;[rewrite(proj2(reached_keeps_key _ _ JK _ _ _ _ Cs JStable Path));exact J|split;[|exact(conj Lo Hi)]].
rewrite(proj2(reached_keeps_key _ _ CK _ _ _ _ Cs CStable Path));exact Cap.
Qed.
End Qz3836.

Module Qz3837.
Import Qz3820.
Import Qz1395.
Import Qzfe5 Qzed2 Qzc08 Qz10e4 Qz1321.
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
Import Qz1f09 Qz1ef9 Qz1f0a Qz1c09 Qz1c13 Qz1f38 Qz2125 Qz20f7 Qz22f5 Qz8d7 Qzd4 Qz3 Qz17c Qz1 Qz1eed Qz44f Qz1a9 Qz23 Qz18 Qz186f Qz185f Qz185e Qz1c53 Qz2ac Qz5d5 Qz1390 Qze1 Qz81 Qz11c8 Qz203d Qze3 Qz129b Qze97 Qzf0d Qz12ad Qz5 Qz670 Qz1e Qz159 Qz1c58.
Import Qz927 Qz8e9.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.


Import Qz30cf Qz1060 Qz3220 Qzf7 Qzcca Qz6ad Qz876 Qz32a Qz31f Qz105f Qzfe6 Qzc74 Qze2d Qzab6 Qz8e8 Qze2e Qz8e6 Qz8f Qze0.
Import Qz3662 Qz3660 Qzc0d Qz20d6 Qz21ab Qz129a Qz12ab Qz6a5 Qz233a Qz8f2 Qzd52 Qzdf7 Qz6ac Qz8b7 Qz182f Qz220d Qzc08 Qzd65 Qz8c5 Qz129d Qz129f Qzdf2 Qz4f Qz203d Qz1659 Qz337b Qz55 Qz1ef9 Qz2151 Qz54.
Import Qz1c12.
Import Qzc09.
Import Qz173.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qz37dc Qz37dd Qz3504 Qz37de Qz37e1 Qz350c Qz37e0 Qz37e3 Qz37e2 Qzddd Qz4a Qz220e ReceiptHistoryRelocationStep ReceiptHistoryCoveredTransfer ReceiptHistoryCoveredDestroy Qz26b4 Qz26b2 Qz1eb6 Qzc54 Qz3ab Qz37e6 Qz32ef Qz1.
Local Abbreviation commit:=(function_body guestFn_modify_state_commit).
Local Abbreviation clear_storage:=(function_body guestFn_destroy_storage).
Local Abbreviation query:=(function_body guestFn_get_account_optional).

Import Qz37e8 Qz37f5 Qz37f6 Qz37f7 Qz37f8 Qz37f9 Qz37fb Qz37ff Qz3800 Qz3822 Qz3825 Qz3836.
Import Qz3220 Qz1768 Qz1615 Qzd56 Qz6ad Qzd54 Qz17c Qzd50 Qzd57 Qz10d5 Qz41a Qz3668 Qz1c09 Qzc0d Qz11c8 Qz12ab Qzf0d.

Import Qz3821.
Section Caller.
Variables bs pl rows n bo arr:word 64.
(* What remains open: the tables as the message leaves them, the ownership of
   the block records that the receipt code writes, and the words it reads. *)
Definition message_return (ws:word 64)(item:table_instance)(caller:S):=
exists O tx log buf msg fence first be0 rcs skey fee j raw rd stb sd rn rc sn sc out del,
indexed_transfer_tables caller bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first /\
runtime_tables_owning caller bs tx msg fence first O /\
FLOOKUP(globals caller)(strlit "journal")=Some(ValWord log) /\
(forall b len,cache_ownership ws item bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->O b len) /\
free_regions O item bs arr tx msg(prefix_writes bo rcs j raw rd stb sd rc sc) /\
before_facts O bs bo tx log msg fence first caller be0 rcs skey fee j /\
rows_facts O bs bo log caller rcs j raw rd stb sd rn rc sn sc /\
scan_facts O bs tx log msg fence first caller(prefix_writes bo rcs j raw rd stb sd rc sc)out del /\
credit_publication O bs log bo rcs j caller out del.

Variables (input:Basic.InputBlob)(ctxt:list(mlstring*struct_info))(s0:S)(k lower:N)(en caller cut b:S)(cells:word 64).
Let start:=set_clock k s0.
Hypothesis D:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0.
Hypothesis M0:mapped start.
Hypothesis Base:base_addr start=n2w sourceBase.
Hypothesis U:unpaired_releases_from Qz1e.entry_call start lower.
Hypothesis Pairs:saved_pair_words Qz1e.entry_call start lower.
Hypothesis Front:w2n sponge_frontier<=w2n bs.
Hypothesis En:reached Qz1e.entry_call start tx_body en.
Hypothesis Guard:guarded_transaction_state b bo arr pl rows n bs cells en.
Hypothesis Path:reached tx_body en message_continuation caller.


(* Bounds of the journal and the key buffer against the block output. *)




Hypothesis Cache:entry_cache start caller bs arr.
Hypothesis Return:forall ws item,witness_cache_after_workspaces start ws ->
(exists hp,heap_ptr_at caller hp /\witness_storage_cache caller hp ws item) ->cache_placed caller ws bs ->message_return ws item caller.
Hypothesis Run:evaluate(receipt_prefix,caller)=(None,cut).
Hypothesis Time:lower<=clock cut.


(* The first two clauses of receipt_writer_inputs. *)


(* One packet for the normal exit and for the helper entries. *)


End Caller.
End Qz3837.

Module Qz3838.
Import Qz1395.
Import Qzfe5 Qzed2 Qzc08 Qz10e4 Qz1321.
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
Import Qz1f09 Qz1ef9 Qz1f0a Qz1c09 Qz1c13 Qz1f38 Qz2125 Qz20f7 Qz22f5 Qz8d7 Qzd4 Qz3 Qz17c Qz1 Qz1eed Qz44f Qz1a9 Qz23 Qz18 Qz186f Qz185f Qz185e Qz1c53 Qz2ac Qz5d5 Qz1390 Qze1 Qz81 Qz11c8 Qz203d Qze3 Qz129b Qze97 Qzf0d Qz12ad Qz5 Qz670 Qz1e Qz159 Qz1c58.
Import Qz927 Qz8e9.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.


Import Qz30cf Qz1060 Qz3220 Qzf7 Qzcca Qz6ad Qz876 Qz32a Qz31f Qz105f Qzfe6 Qzc74 Qze2d Qzab6 Qz8e8 Qze2e Qz8e6 Qz8f Qze0.
Import Qz3662 Qz3660 Qzc0d Qz20d6 Qz21ab Qz129a Qz12ab Qz6a5 Qz233a Qz8f2 Qzd52 Qzdf7 Qz6ac Qz8b7 Qz182f Qz220d Qzc08 Qzd65 Qz8c5 Qz129d Qz129f Qzdf2 Qz4f Qz203d Qz1659 Qz337b Qz55 Qz1ef9 Qz2151 Qz54.
Import Qz1c12.
Import Qzc09.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qz37dc Qz37dd Qz3504 Qz37de Qz37e1 Qz350c Qz37e0 Qz37e3 Qz37e2 Qzddd Qz4a Qz220e ReceiptHistoryRelocationStep ReceiptHistoryCoveredTransfer ReceiptHistoryCoveredDestroy Qz26b4 Qz26b2 Qz1eb6 Qzc54 Qz3ab Qz37e6 Qz32ef Qz1.
Local Abbreviation commit:=(function_body guestFn_modify_state_commit).
Local Abbreviation clear_storage:=(function_body guestFn_destroy_storage).
Local Abbreviation query:=(function_body guestFn_get_account_optional).

Import Qz1395.
Import Qzfe5 Qzed2 Qz10e4 Qz1321.
Import Qz927 Qz8e9.
Import Qz30cf Qz1060 Qz3220 Qzf7 Qzcca Qz6ad Qz876 Qz32a Qz31f Qz105f Qzfe6 Qzc74 Qze2d Qzab6 Qz8e8 Qze2e Qz8e6 Qz8f Qze0.
Import Qz3662 Qz3660 Qzc0d Qz20d6 Qz21ab Qz129a Qz12ab Qz6a5 Qz233a Qz8f2 Qzd52 Qzdf7 Qz6ac Qz8b7 Qz182f Qz220d Qzc08 Qzd65 Qz8c5 Qz129d Qz129f Qzdf2 Qz4f Qz203d Qz1659 Qz337b Qz55 Qz1ef9 Qz2151 Qz54.
Import Qz1c12.
Import Qzc09.

Import Qz1768 Qz173 Qz64 Qz150 Qz1c5 Qzef Qz330 Qzc0c Qz11ab Qz3822 Qz327 Qz600 Qzfe8 Qz105d Qzfda Qz4f9 Qz31e Qz1386 Qz378 Qz44a Qz1af Qz2d2 Qz184 Qz7c1 Qz319 Qz2db.
Import Qz37dc Qz37dd Qz3504 Qz37de Qz37e1 Qz350c Qz37e0 Qz37e3 Qz37e2 Qzddd Qz4a Qz220e ReceiptHistoryRelocationStep ReceiptHistoryCoveredTransfer ReceiptHistoryCoveredDestroy Qz26b4 Qz26b2 Qz1eb6 Qzc54 Qz3ab Qz37e6 Qz32ef Qz1.
Import Qz37e7 Qz37e8 Qz37e9 Qz37ea Qz37eb Qz37ed Qz37ee Qz37ef Qz37f0 Qz37f1 Qz37f2 Qz37f3 Qz37f4 Qz37f5 Qz37f6 Qz37f7 Qz37f8 Qz37f9 Qz37fa Qz37fb.
Import Qz333 Qz50 Qz54 Qz51 Qz318 Qz160b Qz2e52 Qz2e50 Qz1949 Qz1058 Qz2e44 Qz2e4b Qz2e4e Qz194f.
Import Qz1011 Qz41a Qz8c Qz2e42 Qze0 Qz1623 Qz3ac Qz194a Qz1371 Qz105c Qz710 Qz1044 Qz40 Qz1c Qz3672 Qz3ad Qz2e51 Qz164d.
Import Qze50 Qz3675.
Import Qz5f3 Qz37ff Qz5be Qzfea Qzfec Qzfeb Qz105a Qzfed Qz1059 Qz1057 Qzae5 Qz31f Qz194d Qz164b Qz17a Qz2766 Qz615 Qz2e57.
Import alist.
(* directory_word, directory_store_clear and directory_push_header are copied
   from ReceiptCountDirectoryWords.v (lead/count-return). *)
Definition directory_word (tx:word 64) outer (a:word 64):=
a=(tx+n2w 32)%w \/exists b len,instance_segments outer b len /\contained_word b len a.

Definition directory_store_clear (caller:S) tx outer:=
forall a e s,List.In (panLang.Store a e)(invariant_sites receipt_leaf receipt_prefix) ->
reached receipt_prefix caller (panLang.Store a e)s ->
forall dst v,eval s a=Some(ValWord dst) ->eval s e=Some v ->
forall c,directory_word tx outer c ->misses_words c dst(flatten v).

Definition directory_push_header (caller:S)(tx:word 64):=
forall s,reached receipt_prefix caller (function_body guestFn_lst_push)s ->
exists l data n cap,
FLOOKUP(locals s)(strlit "l")=Some(ValWord l) /\
FLOOKUP(locals s)(strlit "esz")=Some(ValWord(n2w 8)) /\
gas_cell s l 0=panSem.Word data /\gas_cell s l 8=panSem.Word n /\gas_cell s l 16=panSem.Word cap /\
w2n l+24<=w2n tx /\w2n n<=w2n cap /\w2n cap<=w2n heap_limit.

Section Vectors.
Variables (O:word 64->N->Prop)(ws:word 64)(item:table_instance).
Variables bs pl rows n bo arr tx log buf msg fence first:word 64.
Local Abbreviation Pk:=(cache_packet O ws item bs pl rows n bo arr tx log buf msg fence first).
Local Abbreviation Key:=(packet_key bs tx msg fence first).
Hypothesis Layout:packet_layout O ws item bs pl rows n bo arr tx log buf fence first.
Hypothesis Early:w2n sponge_frontier<=w2n ws.
Variable caller:S.
Hypothesis Mc:mapped caller.
Hypothesis Bo:FLOOKUP(globals caller)(strlit "bo")=Some(ValWord bo).
Variables (rcs:word 64)(j:N).
Variables (raw rd stb sd:word 64)(rn rc sn sc:N).
Local Abbreviation Writes0:=(before_writes bo rcs j).
Local Abbreviation Inv0:=(before_inv O ws item bs pl rows n bo arr tx log buf msg fence first caller rcs j).
Local Abbreviation Steady0:=(steady O bs log Writes0).
Local Abbreviation prefix_writes:=(prefix_writes bo rcs j raw rd stb sd rc sc).
Hypothesis Free:free_regions O item bs arr tx msg prefix_writes.
Hypothesis Facts:rows_facts O bs bo log caller rcs j raw rd stb sd rn rc sn sc.
Definition loop_words (hp:word 64):footprint:=fun a:word 64=>w2n a+8<=w2n hp /\(outside prefix_writes a \/exists o,List.In o[0;8;16] /\a=(stb+n2w o)%w).
Definition push_words (hp:word 64):footprint:=fun a:word 64=>w2n a+8<=w2n hp /\outside prefix_writes a.
Lemma raw_push_vector (s u:S) q l P:mapped s ->FLOOKUP(globals s)(strlit "bo")=Some(ValWord bo) ->P(bo+n2w 40)%w ->
leaf_table_slot s bo 40 l ->vector_storage_frame s l P ->reached raw_log_loop s q u ->raw_push_mark q=true ->
FLOOKUP(globals u)(strlit "bo")=Some(ValWord bo) /\leaf_table_slot u bo 40 l /\vector_storage_frame u l P.
Proof.
intros M Bo0 Cell Slot Live At Mark;remember(clock s)as fuel;revert s M Bo0 Slot Live At Heqfuel.
induction fuel as[n0 IH]using(well_founded_induction N.lt_wf_0);intros s M Bo0 Slot Live At ->.
destruct(reach_first _ _ _ _ At)as[(Eq & _)|(child & v & E & Next)];[subst q;discriminate Mark|].
unfold raw_log_loop in E;inversion E;subst.
- assert(u=dec_clock s)as ->.
{ destruct(reach_first _ _ _ _ Next)as[(_ & <-)|(q1 & v1 & E1 & N1)];[reflexivity|exfalso].
pose proof(proj1 raw_push_closed)as Closed.
assert(Off:excludes_site raw_push_mark outside_transaction q1=true).
{ unfold raw_log_row in E1;inversion E1;subst;[eapply excluded_body;[exact Closed|exact(proj1 M:code(dec_clock s)=guest_table)|eassumption|reflexivity]|reflexivity]. }
pose proof(excluded_reach _ _ Closed _ _ _ _(child_code _ _ _ _(proj1 M:code(dec_clock s)=guest_table)E1)Off N1);congruence. }
exact(conj Bo0(conj Slot Live)).
- match goal with H:?r=None \/?r=Some panSem.Continue |- _=>destruct H as[->| ->]end.
+ lazymatch goal with Run:evaluate(raw_log_row,dec_clock s)=(None,?z) |- _=>
pose proof(evaluate_clock _ _ _ _ Run)as Drop;change(clock z<=clock s-1)in Drop;
destruct(raw_log_row_separated(dec_clock s)z bo l P M Bo0 Slot Live Run)as(New & Kept);
refine(IH(clock z) ltac:(lia) z (mapped_preserved _ _ _ _ Run M)_ _ New Next eq_refl);
[rewrite(run_keeps_key _ _ (proj1 block_output_name_checked) (_,dec_clock s) (proj1 M) (eq_refl:keeps_key(strlit "bo")outside_block_callers raw_log_row=true) _ _ Run);exact Bo0
|split;[rewrite(proj1(evaluate_invariants _ _ _ _ Run));exact(proj1 Slot)|unfold gas_cell in *;rewrite Kept by exact Cell;exact(proj2 Slot)]]end.
+ exfalso;lazymatch goal with H:evaluate(raw_log_row,_)=(Some panSem.Continue,_) |- _=>exact(byte_flow_sound raw_log_row eq_refl _ _ _ H)end.
Qed.
Lemma rows_vectors z hp:Inv0 z ->reached receipt_prefix caller receipt_rows z ->heap_ptr_at z hp ->
(forall q u,reached raw_log_loop z q u ->raw_push_mark q=true ->
FLOOKUP(globals u)(strlit "bo")=Some(ValWord bo) /\leaf_table_slot u bo 40 raw /\vector_storage_frame u raw(loop_words hp)) /\
forall u1 x,evaluate(raw_log_loop,z)=(None,u1) ->caller_path stable_push_mark stable_push x after_receipt_rows u1 ->
FLOOKUP(globals x)(strlit "bo")=Some(ValWord bo) /\leaf_table_slot x bo 72 stb /\vector_storage_frame x stb(push_words hp).
Proof.
intros Inv At H;pose proof(path_mapped _ _ _ _ Mc At)as Mz.
pose proof Inv as((Pz & Kz & Sz) & Lz);destruct Facts as(Raw & Stb & Hdr & Data).
pose proof Pz as((RM & _) & _);destruct RM as(hq & old & fresh & warm & Hq & Al & Lim & _).
pose proof(heap_fold z hp hq H Hq)as E;subst hq;clear Hq.
assert(Names:forall p s k,List.In k fixed_names ->reached receipt_prefix caller p s ->FLOOKUP(globals s)k=FLOOKUP(globals caller)k).
{ intros p s k I V;exact(fixed_name receipt_prefix p caller s None k I(proj1 Mc)(or_introl eq_refl)(or_introl V)). }
(* The raw loop. *)
pose(P1:=loop_words hp);pose(P2:=push_words hp).
assert(Head:forall o,List.In o[0;8;16] ->w2n(stb+n2w o)%w=w2n stb+o).
{ intros o Io;destruct Stb as(_ & _ & _ & _ & _ & Hd & _);rewrite frame_slot_offset;[reflexivity|].
pose proof(w2n_lt sd);cbn in Io;intuition lia. }
assert(Below:forall b len,prefix_writes b len ->w2n b+len<=w2n hp).
{ intros b len I;destruct Pz as(_ & (hq & _ & _ & _ & Hq & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Fit) & _).
pose proof(heap_fold z hp hq H Hq)as E;subst hq.
destruct(Free b len I)as((B & L & Own & B1 & B2) & _);destruct(Fit B L Own)as(_ & _ & End);lia. }
assert(Rraw:prefix_writes raw 24)by(right;left;left;split;reflexivity).
assert(Rrd:prefix_writes rd(8*rc))by(right;left;right;split;reflexivity).
assert(Rstb:prefix_writes stb 24)by(right;right;left;split;reflexivity).
assert(Rsd:prefix_writes sd(8*sc))by(right;right;right;split;reflexivity).
destruct(list_at O ws item bs pl rows n bo arr tx log buf msg fence first Early caller Mc rcs j raw rd stb sd rc sc Free z hp 40 raw rd rn rc P1 Inv H Mz Raw Rrd)as(Slot1 & Live1).
{ intros a(Hi & [Free1|(o & Io & ->)]);(split;[exact Hi|]).
- pose proof(Free1 _ _ Rraw);pose proof(Free1 _ _ Rrd);lia.
- pose proof(Head o Io)as E;unfold segment_apart in Hdr,Data;cbn in Io;intuition lia. }
pose proof(eq_trans(Names _ z(strlit "bo")ltac:(left;reflexivity)At)Bo)as Bz.
assert(Slot40:P1(bo+n2w 40)%w).
{ destruct Raw as(_ & Sc & _);split;[|left;exact(proj2 Sc)].
exact(proj2(steady_span O ws item bs pl rows n bo arr tx log buf msg fence first Layout Early Writes0 caller z hp _(proj1 Inv)H(steady_weaken O bs bo log rcs j raw rd stb sd rc sc _ Sc))). }
split.
{ intros q u Vis Mark;exact(raw_push_vector z u q raw(loop_words hp)Mz Bz Slot40 Slot1 Live1 Vis Mark). }
intros u1 x Loop Path1.
pose proof(mapped_preserved _ _ _ _ Loop Mz)as M1.
assert(Atx:reached receipt_prefix caller stable_push x).
{ refine(reached_trans _ _ _ _ _ _ At _);refine(reached_trans _ _ _ _ _ _(reached_child _ _ _ _ _ _(reached_root _ _)(seq_right_run _ _ _ _ Loop))_).
exact(cut_path_reaches _ _ _ _ _ Path1). }
pose proof(path_mapped _ _ _ _ Mc Atx)as Mx.
destruct(raw_log_loop_separated z u1 bo raw P1 Mz Bz Slot40 Slot1 Live1 Loop)as(_ & Keep1).
pose proof rows_loop_marks as Safe;repeat rewrite andb_true_iff in Safe;destruct Safe as((A1 & A2) & A3).
pose proof(resuming_aligned_floor raw_log_loop z u1(w2n hp)None(proj1 Mz)A1 A2 A3(ex_intro _ hp(conj H(conj(conj(N.le_refl _)Lim)Al)))Loop Logic.I)as Top1.
clear A1 A2 A3;pose proof rows_tail_marks as Safe;repeat rewrite andb_true_iff in Safe;destruct Safe as((A1 & A2) & A3).
destruct stable_loop_routes as(_ & _ & _ & Replace & _).
destruct Top1 as(hp1 & H1 & (Grow1 & Lim1) & Al1).
pose proof(cut_path_reaches _ _ _ _ _ Path1)as At1.
destruct(stable_push_after_copy u1 x stable_site hp1 M1 H1 Lim1
(cut_path_reaches _ _ _ _ _(replaced_caller_path stable_push_mark stable_site _ _ _ _ Path1 eq_refl _ Replace))eq_refl)as(_ & Keep2).
assert(NoInit:forall p s args,reached after_receipt_rows u1 p s ->calls_here p(strlit "mem_init")args ->False).
{ intros q y args Visit Here;destruct permanent_sponge_checks as(Closed & _).
pose proof(excluded_reach _ _ Closed _ _ _ _ (proj1 M1) A3 Visit)as Off.
destruct q;cbn[Qz31e.calls_here]in Here;try contradiction;destruct Here as[-> _];discriminate Off. }
pose proof(runtime_aligned_floor after_receipt_rows u1(w2n hp)(proj1 M1)NoInit stable_push_mark rows_observed A1 A2
(ex_intro _ hp1(conj H1(conj(conj Grow1 Lim1)Al1)))stable_push x At1 rows_mark)as Top2.
(* The stable push. *)
pose proof(eq_trans(Names _ x(strlit "bo")ltac:(left;reflexivity)Atx)Bo)as Bx.
assert(Kept:forall a,P1 a ->memory x a=memory z a).
{ intros a I;rewrite Keep2 by(destruct I as(Hi & _);lia);exact(Keep1 a I). }
pose proof Top2 as(hx & Hx & (Growx & Limx) & _).
destruct(list_at O ws item bs pl rows n bo arr tx log buf msg fence first Early caller Mc rcs j raw rd stb sd rc sc Free z hp 72 stb sd sn sc P2 Inv H Mz Stb Rsd)as((Dom72 & Slot72) & (hz & dz & nz & cz & Hz & Vz & Pos & Size & Hd & (End & _) & Sep)).
{ intros a(Hi & Free1);split;[exact Hi|];pose proof(Free1 _ _ Rstb);pose proof(Free1 _ _ Rsd);lia. }
pose proof(heap_fold z hp hz H Hz)as E;subst hz.
assert(Slot72x:leaf_table_slot x bo 72 stb).
{ split;[rewrite(proj2 Mx);rewrite <-(proj2 Mz);exact Dom72|unfold gas_cell in *;rewrite Kept;[exact Slot72|]].
destruct Stb as(_ & Sc & _);split;[|left;exact(proj2 Sc)].
exact(proj2(steady_span O ws item bs pl rows n bo arr tx log buf msg fence first Layout Early Writes0 caller z hp _(proj1 Inv)H(steady_weaken O bs bo log rcs j raw rd stb sd rc sc _ Sc))). }
assert(Live2:vector_storage_frame x stb P2).
{ exists hx,dz,nz,cz;split;[exact Hx|split;[|split;[exact Pos|split;[exact Size|split;[exact Hd|split;[lia|]]]]]].
- assert(Hw:forall o,List.In o[0;8;16] ->memory x(stb+n2w o)%w=memory z(stb+n2w o)%w).
{ intros o Io;apply Kept;split;[rewrite(Head o Io);pose proof(Below _ _ Rstb);cbn in Io;intuition lia|right;exists o;auto]. }
unfold vector_words,gas_cell in *;rewrite !Hw by(cbn;auto);exact Vz.
- intros a I;destruct(Sep a I);split;[lia|assumption]. }
exact(conj Bx(conj Slot72x Live2)).
Qed.
End Vectors.

Definition store_node (p:prog 64):=match p with panLang.Store _ _=>true|_=>false end.
Definition early_stop p:=raw_loop_parent p || before_leaf p.
Definition one_word s:=match s with One=>true|_=>false end.
Definition push_entry_mark(p:prog 64):=match p with
|Dec k One (panLang.Load One(Op asm.Add[Var Local l;panLang.Const w]))(Dec c One _ _)=>
bool_decide(k=strlit "n") && bool_decide(c=strlit "cap") && bool_decide(l=strlit "l") && bool_decide(w=n2w 8)
|_=>false end.
Definition push_node b:=if b:bool then stable_push_mark else raw_push_mark.
Definition other_push p:=push_command p && negb(raw_push_mark p || stable_push_mark p).
Definition is_push_call f:=bool_decide(f=strlit "lst_push").
Example early_store_checks:
forallb(excluded_entry before_leaf late)(functions guestAst)=true /\
walk before_locals before_leaf late before_leaf early_stop before_effect(fun _ _=>false)receipt_prefix=true /\
excludes_site before_leaf late receipt_rows=true /\
forallb(excluded_entry raw_loop_parent Qz3ad.writer_family)(functions guestAst)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
(* Every direct store of the receipt prefix. *)
Example direct_store_sites:
filter(fun p=>store_node p && negb(before_leaf p))(invariant_sites receipt_leaf receipt_prefix)=
[pushed_store false;stable_length_write;stable_element_store;pushed_store true].
Proof. vm_compute;reflexivity. Qed.
Example copied_length_checks:
forallb(excluded_entry stable_write_seq outside_transaction_entry)(functions guestAst)=true /\
checked_spine stable_write_seq outside_transaction_entry receipt_prefix=true /\
shape_spine stable_write_seq(strlit "nl")one_word false receipt_prefix=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
(* The only two calls of lst_push below the receipt prefix. *)
Example push_entry_checks:
(forallb(declaration_origin push_entry_mark is_push_call)(functions guestAst)=true /\
forallb(excluded_entry(disallowed_parent push_entry_mark no_origin)(fun _=>true))(functions guestAst)=true) /\
excludes_site(disallowed_parent push_entry_mark no_origin)(fun _=>true)receipt_prefix=true /\
push_entry_mark receipt_prefix=false /\push_entry_mark(function_body guestFn_lst_push)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
(* Every function that the receipt prefix can call. *)
Definition prefix_callees:=Eval vm_compute in Qze78.call_closure 5000 [](Qze78.callees receipt_prefix).
Definition below_prefix f:=existsb(fun g=>bool_decide(g=f))prefix_callees.
Example push_call_checks:
forallb(excluded_entry other_push below_prefix)(functions guestAst)=true /\excludes_site other_push below_prefix receipt_prefix=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Example push_call_sites:forall b,
forallb(fun p=>match bound_call_signature p with Some _=>true|_=>false end)(guest_sites(push_node b)receipt_prefix)=true /\
List.Forall(fun p=>bound_call_signature p=receipt_push_signature b)(guest_sites(push_node b)receipt_prefix).
Proof. destruct b;vm_compute;repeat constructor. Qed.
Lemma one_word_shape sh:one_word sh=true ->sh=One.
Proof. destruct sh;try discriminate;reflexivity. Qed.
Lemma vector_weaken (s:S) l (P Q:footprint):(forall a,Q a ->P a) ->vector_storage_frame s l P ->vector_storage_frame s l Q.
Proof. intros Sub(hp & d & c & k & H & V & A & B & C & E & Sep);exists hp,d,c,k;repeat(split;[assumption|]);intros a I;exact(Sep a(Sub a I)). Qed.
Lemma misses_one c dst w:c<>dst ->misses_words c dst(flatten(ValWord w:panSem.v 64)).
Proof. intro N;split;[exact N|exact I]. Qed.

Section Directory.
Variables (O:word 64->N->Prop)(ws:word 64)(item:table_instance).
Variables bs pl rows n bo arr tx log buf msg fence first:word 64.
Local Abbreviation Pk:=(cache_packet O ws item bs pl rows n bo arr tx log buf msg fence first).
Local Abbreviation Key:=(packet_key bs tx msg fence first).
Variables (be0 rcs skey fee:word 64)(j:N)(raw rd stb sd:word 64)(rn rc sn sc:N)(out del:word 64).
Hypothesis Layout:packet_layout O ws item bs pl rows n bo arr tx log buf fence first.
Hypothesis Early:w2n sponge_frontier<=w2n ws.
Variables start caller cut:S.
Hypothesis M0:mapped start.
Hypothesis Base:base_addr start=n2w sourceBase.
Hypothesis Root:reached Qz1e.entry_call start message_continuation caller.
Hypothesis Query:forall s key ret t,reached receipt_prefix caller query s ->Pk s ->has_word s(strlit "addr")key ->Key s key ->
evaluate(query,s)=(Some(panSem.Return ret),t) ->Pk t /\history_relocation_step log s t bs tx msg fence first.
Hypothesis Storage:prefix_storage O item bs bo arr tx log msg fence first be0 rcs skey fee j raw rd stb sd rn rc sn sc out del caller.
Hypothesis P:Pk caller.
Hypothesis Run:evaluate(receipt_prefix,caller)=(None,cut).
Local Abbreviation W:=(prefix_writes bo rcs j raw rd stb sd rc sc).
Local Abbreviation Inv0:=(before_inv O ws item bs pl rows n bo arr tx log buf msg fence first caller rcs j).
Local Abbreviation Words:=(push_words bo rcs j raw rd stb sd rc sc).
Lemma dir_mapped:mapped caller.
Proof. exact(path_mapped _ _ _ _ M0 Root). Qed.
Lemma dir_free:free_regions O item bs arr tx msg(before_writes bo rcs j).
Proof. intros b len I;exact(proj1(proj2 Storage)b len(or_introl I)). Qed.
Lemma dir_rows:exists z,caller_path raw_loop_parent receipt_rows z receipt_prefix caller /\Inv0 z.
Proof.
destruct(before_exit O ws item bs pl rows n bo arr tx log buf msg fence first Layout Early start caller M0 Base Root(proj1 Storage)Query be0 rcs skey fee j
dir_free(proj1(proj2(proj2 Storage)))cut P Run)as(z & t & Path & Inv & _);exists z;exact(conj Path Inv).
Qed.
Lemma dir_heap hp:heap_ptr_at caller hp ->w2n hp<=w2n heap_limit /\w2n first+88<=w2n hp /\w2n tx+72<=w2n fence /\w2n fence<=w2n msg /\w2n msg+176<=w2n first.
Proof.
intro H;destruct P as(_ & (hq & old & fresh & warm & Hq & _ & Lim & _ & A & B & C & D & _) & _).
pose proof(heap_fold caller hp hq H Hq)as E;subst hq;auto.
Qed.
(* The directory words are below the heap end and outside every written region. *)
Lemma directory_outside hp outer src:heap_ptr_at caller hp ->storage_iterator_directory caller tx hp outer src ->
forall c,directory_word tx outer c ->Words hp c.
Proof.
intros H (_ & (_ & Slot) & Row & _) c I;destruct(dir_heap hp H)as(Lim & Hi & A & B & C).
destruct Storage as(_ & Free & _).
destruct I as[->|(b & len & Seg & Con)].
- assert(E:w2n(tx+n2w 32)%w=w2n tx+32)by(apply frame_slot_offset;pose proof(w2n_lt fence);lia).
split;[lia|intros b len I;destruct(Free b len I)as(_ & _ & Off & _);lia].
- pose proof(row_segments_below caller hp outer b len Row Seg)as Below;destruct Con as(C1 & C2);split;[lia|].
intros b0 len0 I;destruct(Free b0 len0 I)as((B0 & L0 & Own & D1 & D2) & _).
destruct P as(_ & (hq & old & fresh & warm & Hq & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Fresh & _ & (Group & _) & _) & _).
pose proof(heap_fold caller hp hq H Hq)as E;subst hq.
assert(Fourth:exists f,List.In f fresh /\represents_block_row caller tx(Build_record_table 32 20 24 8)f).
{ unfold tx_rows in Fresh;inversion Fresh as[|? f1 ? r1 _ T1];subst;inversion T1 as[|? f2 ? r2 _ T2];subst;inversion T2 as[|? f3 ? r3 _ T3];subst;
inversion T3 as[|? f4 ? r4 E4 _];subst;exists f4;split;[cbn;tauto|exact E4]. }
destruct Fourth as(f & Nf & (_ & Cell) & _ & _).
change(gas_cell caller tx 32=panSem.Word(table_address f))in Cell.
rewrite Slot in Cell;injection Cell as Same.
destruct(Group f)as(Ready & Apart);[apply List.in_or_app;left;apply List.in_or_app;right;exact Nf|].
pose proof(reusable_address_unique caller hp hp outer f(proj1 Row)Ready Same)as Eq;subst f.
pose proof(Apart B0 L0 b len Own Seg)as Gap;unfold segment_apart in Gap;lia.
Qed.
(* The list header and its room at every reached push. *)
Theorem push_vectors hp:heap_ptr_at caller hp ->forall flag tail u l,
reached receipt_prefix caller(DecCall(list_slot_name flag)One(strlit "lst_push")(receipt_list_args flag)tail)u ->
eval u(gas_load(strlit "bo")(list_slot_offset flag))=Some(ValWord l) ->
l=(if flag then stb else raw) /\vector_storage_frame u l(Words hp).
Proof.
intros H flag tail u l At Operand;pose proof dir_mapped as Mc;destruct dir_rows as(z & Path & Inv).
pose proof(cut_path_reaches _ _ _ _ _ Path)as Atz;pose proof(path_mapped _ _ _ _ Mc Atz)as Mz.
destruct(dir_heap hp H)as(Lim & _).
destruct(observed_output_floor raw_loop_parent receipt_prefix caller z receipt_rows(w2n hp)(proj2(proj2(proj2 early_store_checks)))(proj1 Mc)receipt_heap_track
(ex_intro _ hp(conj H(conj(N.le_refl _)Lim)))Atz eq_refl)as(hz & Hz & Grow & _).
destruct Storage as(_ & Free & Facts & Rows & _).
destruct(rows_vectors O ws item bs pl rows n bo arr tx log buf msg fence first Layout Early caller Mc(proj1 Facts)rcs j raw rd stb sd rn rc sn sc Free Rows z hz Inv Atz Hz)as(Vraw & Vstb).
set(q:=DecCall(list_slot_name flag)One(strlit "lst_push")(receipt_list_args flag)tail)in *.
destruct stable_loop_routes as(Owner & _ & Marked & _ & Safe & _).
assert(Origin:forall mark,forallb(excluded_entry mark outside_transaction)(functions guestAst)=true ->
enclosing_on_spine raw_loop_parent mark outside_transaction receipt_prefix=Some(Seq raw_log_loop after_receipt_rows) ->
mark q=true ->reached(Seq raw_log_loop after_receipt_rows)z q u).
{ intros mark Closed Which Hit;destruct(enclosing_on_spine_sound raw_loop_parent mark outside_transaction Closed _ _ Which caller u _(proj1 Mc)At Hit)as(s & Prefix & Within).
destruct(path_same _ _ _ _ _ _ _ Path Prefix)as(_ & <-);exact Within. }
assert(Got:forall x,FLOOKUP(globals u)(strlit "bo")=Some(ValWord bo) ->leaf_table_slot u bo(list_slot_offset flag)x ->l=x).
{ intros x Bu(Dom & Cell).
pose proof(read_stored_scalar u _ _ _(gas_address_eval u _ _ _ Bu)Dom Cell)as E.
change(eval u(gas_load(strlit "bo")(list_slot_offset flag))=Some(ValWord x))in E;rewrite E in Operand;injection Operand as <-;reflexivity. }
destruct flag.
- pose proof(proj1 ProofBatch0077.Qz194f.exclude_stable_push)as Closed.
pose proof(Origin stable_push_mark Closed Owner eq_refl)as Within.
destruct(reach_first _ _ _ _ Within)as[(E & _)|(p & v & Edge & Next)];[discriminate E|].
inversion Edge;subst.
+ exfalso;pose proof(excluded_reach _ _ Closed _ _ _ _(child_code _ _ _ _(proj1 Mz)Edge)Safe Next)as Off;discriminate Off.
+ match goal with X:evaluate(raw_log_loop,_)=(None,_)|-_=>rename X into Loop end.
pose proof(mapped_preserved _ _ _ _ Loop Mz)as Mv.
destruct(enclosing_on_spine_sound stable_push_mark stable_push_mark outside_transaction Closed _ _ Marked
_ _ _(proj1 Mv)Next eq_refl)as(entry & Keep & Nested).
pose proof(path_mapped _ _ _ _ Mv(cut_path_reaches _ _ _ _ _ Keep))as Ment.
pose proof(stable_root_only _ _ _(proj1 Ment)Nested eq_refl)as Eq;subst u.
destruct(Vstb _ _ Loop Keep)as(Bu & Slot & Vec);pose proof(Got stb Bu Slot);subst l.
split;[reflexivity|refine(vector_weaken _ _ _ _ _ Vec)];intros a(Hi & Off);split;[lia|exact Off].
- destruct raw_loop_receipt_path as(RawOwner & No);pose proof(proj1 raw_push_closed)as Closed.
pose proof(Origin raw_push_mark Closed RawOwner eq_refl)as Within.
destruct(reach_first _ _ _ _ Within)as[(E & _)|(p & v & Edge & Next)];[discriminate E|].
inversion Edge;subst.
+ destruct(Vraw _ _ Next eq_refl)as(Bu & Slot & Vec);pose proof(Got raw Bu Slot);subst l.
split;[reflexivity|refine(vector_weaken _ _ _ _ _ Vec)];intros a(Hi & Off);split;[lia|left;exact Off].
+ exfalso;pose proof(excluded_reach _ _ Closed _ _ _ _(child_code _ _ _ _(proj1 Mz)Edge)No Next)as Off;discriminate Off.
Qed.
Definition word_frame(Q:footprint):heap_assertion:=Build_heap_assertion Q(fun _=>True)(fun _ _ _ _=>I).
Lemma push_slots hp:heap_ptr_at caller hp ->receipt_vector_slots caller(word_frame(Words hp)).
Proof.
intros H flag tail u l At Operand;destruct(push_vectors hp H flag tail u l At Operand)as(_ & Vec).
exact(separated_storage_slot u l _(path_mapped _ _ _ _ dir_mapped At)Vec).
Qed.
(* The six counter and record stores before the log loops. *)
Lemma early_stores a e s dst v:reached receipt_prefix caller(panLang.Store a e)s ->before_leaf(panLang.Store a e)=true ->
eval s a=Some(ValWord dst) ->eval s e=Some v ->(exists w,v=ValWord w) /\before_writes bo rcs j dst 8.
Proof.
intros At Leaf Ea Ev;pose proof dir_mapped as Mc.
pose proof(proj1(proj2(proj2 Storage)))as Facts;pose proof Facts as(Bo & _ & _ & Ix & (Rc & Rs) & _).
set(Site:=fun(q:prog 64)(u:S)=>forall a e dst v,q=panLang.Store a e ->eval u a=Some(ValWord dst) ->eval u e=Some v ->
(exists w,v=ValWord w) /\before_writes bo rcs j dst 8).
enough(Good:Site(panLang.Store a e)s)by exact(Good a e dst v eq_refl Ea Ev).
destruct early_store_checks as(Closed & Walk & Rows & _).
refine(walk_sound before_locals before_leaf late before_leaf early_stop before_effect(fun _ _=>false)receipt_prefix caller Inv0 Site(proj1 Mc)Closed
(before_same O ws item bs pl rows n bo arr tx log buf msg fence first caller rcs j)
(before_leaves O ws item bs pl rows n bo arr tx log buf msg fence first Layout Early start caller M0 Root be0 rcs skey fee j dir_free Facts)
(before_effects O ws item bs pl rows n bo arr tx log buf msg fence first Layout Early start caller M0 Base Root(proj1 Storage)Query be0 rcs skey fee j dir_free Facts)
_ _ receipt_prefix Walk caller(panLang.Store a e)s(reached_root _ _)(none_unstopped _ _ _ Run)
(before_start O ws item bs pl rows n bo arr tx log buf msg fence first caller rcs j P)At Leaf).
{ intros p u0 f args b ls rt v0 z Bad;discriminate Bad. }
clear a e s dst v At Leaf Ea Ev;intros p s Cut At _ Inv q u In0 Mark;unfold early_stop in Cut;apply orb_true_iff in Cut as[Cut|Leaf].
{ pose proof(rows_only caller s p(proj1 Mc)At Cut)as ->;exfalso.
pose proof(excluded_reach _ _ Closed _ _ _ _(path_code _ _(proj1 Mc)_ _ At)Rows In0);congruence. }
assert(Shape:exists a e,p=panLang.Store a e)by(destruct p;try discriminate Leaf;do 2 eexists;reflexivity);destruct Shape as(a & e & ->).
assert(Here:q=panLang.Store a e /\u=s).
{ destruct(reach_first _ _ _ _ In0)as[(E & F)|(x & w & Edge & _)];[auto|inversion Edge]. }
destruct Here as(-> & ->);intros a0 e0 dst v [= <- <-] Ea Ev;clear Mark In0.
destruct Inv as(C & L).
pose proof(eq_trans(proj2(before_path start caller M0 Root _ s At)_ ltac:(left;reflexivity))Bo)as Bu.
apply orb_true_iff in Leaf as[Leaf|Leaf].
- unfold block_leaf in Leaf;repeat match type of Leaf with context[match ?x with _=>_ end]=>destruct x;try discriminate Leaf end.
apply andb_true_iff in Leaf as(G1 & G2);apply bool_decide_spec in G1;subst.
unfold block_offset in G2;apply existsb_exists in G2 as(c & Ic & G2);apply bool_decide_spec in G2;subst.
split;[exact(op_word s _ _ v Ev)|split;[reflexivity|left;exists c;split;[exact Ic|]]].
pose proof(eq_trans(eq_sym Ea)(gas_address_eval s(strlit "bo")bo c Bu))as X;injection X as X;exact X.
- destruct(field_site_shape caller s a e(proj1 Mc)At Leaf)as(h & -> & ->).
assert(Member:List.In(receipt_field_address h,receipt_field_source h)remaining_receipt_stores)
by(destruct h;unfold receipt_field_source;cbn[remaining_receipt_stores List.In];auto).
split;[exact(remaining_receipt_store_shape caller s _ _ v(proj1 Mc)At Member Ev)|split;[reflexivity|right;exists h]].
assert(Is:has_word s(strlit "index")(n2w j))by(unfold has_word;rewrite L by(cbn;tauto);exact Ix).
destruct(receipt_field_value h s j dst Is Ea)as(bo' & rcs' & Bo' & Cell & ->).
rewrite Bu in Bo';injection Bo' as <-.
unfold gas_cell in Cell,Rc;rewrite(proj2(proj2 C)_ Rs),Rc in Cell;injection Cell as <-;reflexivity.
Qed.
(* The length of the copied log list is one word. *)
Lemma copied_length_word s v:reached receipt_prefix caller stable_length_write s ->eval s(Var Local(strlit "nl"))=Some v ->exists w,v=ValWord w.
Proof.
intros At Ev;pose proof(proj1 dir_mapped)as C.
destruct(receipt_parent _ _ _ _ _(proj1 stable_store_origins)C At eq_refl)as(p & x & Parent & Edge & Seen).
destruct copied_length_checks as(Closed & Check & Shape).
pose proof(spine_caller_path _ _ Closed _ Check _ _ _ C Parent Seen)as Way.
destruct(shape_spine_sound _ _ _ _ _ _ _ _ one_word_shape Way false Shape ltac:(discriminate))as(r & Var & Sh).
destruct p;try discriminate Seen;cbn [stable_write_seq]in Seen;apply andb_true_iff in Seen as(L & R).
apply negb_true_iff in R;destruct(seq_child_cases _ _ _ _ _ Edge)as[[E ->]|[E _]];subst;[|discriminate R].
destruct(shaped_one r Sh)as(w & ->);cbn [eval]in Ev;rewrite Var in Ev;injection Ev as <-;eauto.
Qed.
(* The copied list lies above the heap end of the caller. *)
Lemma copied_length_address hp s dst:heap_ptr_at caller hp ->reached receipt_prefix caller stable_length_write s ->
eval s(increment(strlit "stable_logs")(n2w 8))=Some(ValWord dst) ->w2n hp<=w2n dst.
Proof.
intros H At Ea;destruct(dir_heap hp H)as(Lim & Hi & A & B & C).
assert(E:w2n(n2w(w2n hp-96):word 64)=w2n hp-96)by(rewrite w2n_n2w;apply N.mod_small;pose proof(w2n_lt hp);lia).
assert(Room:w2n(n2w(w2n hp-96):word 64)+96<=w2n hp)by(rewrite E;lia).
destruct(stable_binding_pointer caller s(n2w(w2n hp-96))dir_mapped
(ex_intro _ hp(conj H(conj Room Lim)))At)as(top & Top & Lo & Cap).
rewrite(increment_eval _ _ _(n2w 8)Top)in Ea;injection Ea as <-.
rewrite frame_slot_offset;[lia|change(w2n heap_limit)with 2952790016 in Cap;change(dimword 64)with 18446744073709551616;lia].
Qed.
Lemma copied_element_address hp s dst:heap_ptr_at caller hp ->reached receipt_prefix caller stable_element_store s ->
eval s(log_index_address(strlit "stable_lp"))=Some(ValWord dst) ->w2n hp<=w2n dst.
Proof.
intros H At Ea;destruct(dir_heap hp H)as(Lim & Hi & A & B & C);pose proof dir_mapped as M.
assert(E:w2n(n2w(w2n hp-96):word 64)=w2n hp-96)by(rewrite w2n_n2w;apply N.mod_small;pose proof(w2n_lt hp);lia).
assert(Room:w2n(n2w(w2n hp-96):word 64)+96<=w2n hp)by(rewrite E;lia).
pose proof(ex_intro _ hp(conj H(conj Room Lim)):pointer_property(above_floor(w2n(n2w(w2n hp-96):word 64)+96))caller)as Floor.
enough(Cur:exists data,stable_cursor s data /\w2n hp<=w2n data).
{ destruct Cur as(data & (i & Ptr & Ix & Bound) & Le);rewrite(log_index_value s _ data i Ptr Ix)in Ea;injection Ea as <-.
rewrite frame_slot_offset by exact Bound;lia. }
destruct stable_element_paths as(Closed & Rt & Bad & Shapes & Ex).
destruct(reached_cut _ _ _ Closed _ _ _ _(proj1 M)Rt Bad At)as(p & x & Read & Seen & Path).
pose proof(reached_selected _ _ _ _ _(proj1 M)Seen Read)as Member.
pose proof(in_map read_signature _ _ Member)as Shape;rewrite Shapes in Shape.
assert(Eq:read_signature p=stable_signature)by(destruct Shape as[<-|[<-|[]]];reflexivity).
destruct(stable_read_spine _ Eq)as(rest & -> & Off).
destruct(reach_first _ _ _ _ Path)as[(E0 & _)|(q & y & E0 & Next)];[discriminate E0|];inversion E0;subst.
match goal with V:eval x stable_ptr_read=Some ?val |- _=>
destruct(stable_buffer_read caller x _ _ val M Floor Seen V)as(data & -> & Older & Top) end.
destruct(reach_first _ _ _ _ Next)as[(E1 & _)|(q & z & E1 & R0)];[discriminate E1|];inversion E1;subst.
{ pose proof(excluded_reach _ _ Ex zero_log_index(set_var(strlit "stable_lp")(ValWord data)x)_ _ ltac:(exact(path_code _ _(proj1 M)_ _ Seen))eq_refl R0)as X;discriminate X. }
lazymatch goal with Zero:evaluate(zero_log_index,_)=(None,?z) |- _ =>
destruct(assignment_state _ _ _ _ Zero)as(v & [= <-] & ->) end.
destruct(reach_first _ _ _ _ R0)as[(E2 & _)|(q & w & E2 & R1)];[discriminate E2|];inversion E2;subst.
- exists data;split;[|lia].
lazymatch type of R1 with reached stable_copy_loop ?st _ _=>apply(reachable_stable_cursor st s data stable_element_store)end;[exact(path_mapped _ _ _ _ M Seen)| |exact R1].
exists 0;split;[apply bind_other;[discriminate|apply bind_same]|split;[apply bind_same|pose proof(w2n_lt data);lia]].
- exfalso;lazymatch type of R1 with reached ?tail ?st _ _ =>
pose proof(excluded_reach _ _ Ex tail st stable_element_store s
ltac:(eapply child_code;[|exact E2];exact(path_code _ _(proj1 M)_ _ Seen))Off R1)as X;discriminate X end.
Qed.
(* No direct store of the prefix writes a directory word. *)
Theorem prefix_store_clear hp outer src:heap_ptr_at caller hp ->storage_iterator_directory caller tx hp outer src ->
directory_store_clear caller tx outer.
Proof.
intros H Dir a e s Site At dst v Ea Ev c Word;pose proof dir_mapped as Mc.
destruct(directory_outside hp outer src H Dir c Word)as(Hi & Off).
enough(Good:(exists w,v=ValWord w) /\c<>dst)by(destruct Good as((w & ->) & Ne);exact(misses_one c dst w Ne)).
assert(Above:w2n hp<=w2n dst ->c<>dst)by(intros Le ->;lia).
destruct(before_leaf(panLang.Store a e))eqn:Leaf.
{ destruct(early_stores a e s dst v At Leaf Ea Ev)as(Val & Reg);split;[exact Val|intros ->].
pose proof(Off dst 8(or_introl Reg));lia. }
assert(In0:List.In(panLang.Store a e)(filter(fun p=>store_node p && negb(before_leaf p))(invariant_sites receipt_leaf receipt_prefix)))
by(apply filter_In;split;[exact Site|rewrite Leaf;reflexivity]).
rewrite direct_store_sites in In0.
assert(Push:forall b,pushed_store b=panLang.Store a e ->(exists w,v=ValWord w) /\c<>dst).
{ intros b Eq;pose proof At as At0;rewrite <-Eq in At0;unfold pushed_store in Eq;injection Eq as <- <-;split.
- refine(remaining_receipt_store_shape caller s _ _ v(proj1 Mc)At _ Ev);destruct b;cbn;tauto.
- exact(pushed_destination_separate b caller s _ dst(proj1 Mc)(push_slots hp H)At0 Ea c(conj Hi Off)). }
destruct In0 as[E|[E|[E|[E|[]]]]];[exact(Push false E)| | |exact(Push true E)].
- unfold stable_length_write in E;injection E as <- <-;split;[exact(copied_length_word s v At Ev)|apply Above;exact(copied_length_address hp s dst H At Ea)].
- unfold stable_element_store in E;injection E as <- <-;split;[exact(scalar_load_word _ _ _ Ev)|apply Above;exact(copied_element_address hp s dst H At Ea)].
Qed.
(* Both list headers end below the transaction record. *)
Hypothesis RawLow:w2n raw+24<=w2n tx.
Hypothesis StableLow:w2n stb+24<=w2n tx.
Theorem prefix_push_header hp:heap_ptr_at caller hp ->directory_push_header caller tx.
Proof.
intros H s At;pose proof(proj1 dir_mapped)as C.
destruct push_entry_checks as((Dc & Oc) & Rt & Rm & Bm).
destruct(reached_incoming push_entry_mark no_origin is_push_call Dc Oc receipt_prefix caller s _ C Rt Rm At Bm)
as(p & u & Seen & Edge & [Bad|(f & args & ls & rt & Name & Here & Enter & ->)]);[discriminate Bad|].
unfold is_push_call in Name;apply bool_decide_spec in Name;subst f.
pose proof(path_code _ _ C _ _ Seen)as Cu.
assert(Push:push_command p=true)by(destruct p;cbn[Qz31e.calls_here]in Here;try contradiction;destruct Here as[-> _];reflexivity).
destruct push_call_checks as(Closed & Safe).
pose proof(excluded_reach _ _ Closed _ _ _ _ C Safe Seen)as Only;unfold other_push in Only;rewrite Push in Only.
assert(Which:exists b,push_node b p=true).
{ destruct(raw_push_mark p)eqn:R;[exists false;exact R|destruct(stable_push_mark p)eqn:T;[exists true;exact T|discriminate Only]]. }
destruct Which as(b & Mark);destruct(push_call_sites b)as(_ & Sites);rewrite List.Forall_forall in Sites.
destruct(push_signature_site b p(Sites p(reached_selected _ _ _ _ _ C Seen Mark)))as(tail & ->).
cbn[Qz31e.calls_here]in Here;destruct Here as(_ & <-).
destruct(receipt_push_entry b u _ _ _ Cu Enter)as(l & Operand & _ & ->).
destruct(push_vectors hp H b tail u l Seen Operand)as(Which & (top & data & cnt & cap & Top & (V1 & V2 & V3) & Pos & Size & Hd & (End & Lim) & _)).
assert(Small:cap<dimword 64)by(pose proof(w2n_lt top);lia).
exists l,data,(n2w cnt),(n2w cap);split;[reflexivity|split;[reflexivity|]].
split;[exact V1|split;[exact V2|split;[exact V3|split;[destruct b;subst l;assumption|]]]].
rewrite !w2n_n2w,!N.mod_small by lia;lia.
Qed.
End Directory.

(* The same facts from the caller's premises. *)
Import Qz3837.


Section Caller.
Variables bs pl rows n bo arr:word 64.
Variables (input:Basic.InputBlob)(ctxt:list(mlstring*struct_info))(s0:S)(k lower:N)(en caller cut b:S)(cells:word 64).
Let start:=set_clock k s0.
Hypothesis D:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0.
Hypothesis M0:mapped start.
Hypothesis Base:base_addr start=n2w sourceBase.
Hypothesis U:unpaired_releases_from Qz1e.entry_call start lower.
Hypothesis Pairs:saved_pair_words Qz1e.entry_call start lower.
Hypothesis Front:w2n sponge_frontier<=w2n bs.
Hypothesis En:reached Qz1e.entry_call start tx_body en.
Hypothesis Guard:guarded_transaction_state b bo arr pl rows n bs cells en.
Hypothesis Path:reached tx_body en message_continuation caller.
Hypothesis Cache:entry_cache start caller bs arr.
Hypothesis Return:forall ws item,witness_cache_after_workspaces start ws ->
(exists hp,heap_ptr_at caller hp /\witness_storage_cache caller hp ws item) ->cache_placed caller ws bs ->message_return bs pl rows n bo arr ws item caller.
Hypothesis Run:evaluate(receipt_prefix,caller)=(None,cut).
Hypothesis Time:lower<=clock cut.


End Caller.
End Qz3838.

Module Qz3839.
Import Qz3838.
Import Qz1395.
Import Qzfe5 Qzed2 Qzc08 Qz10e4 Qz1321.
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
Import Qz1f09 Qz1ef9 Qz1f0a Qz1c09 Qz1c13 Qz1f38 Qz2125 Qz20f7 Qz22f5 Qz8d7 Qzd4 Qz3 Qz17c Qz1 Qz1eed Qz44f Qz1a9 Qz23 Qz18 Qz186f Qz185f Qz185e Qz1c53 Qz2ac Qz5d5 Qz1390 Qze1 Qz81 Qz11c8 Qz203d Qze3 Qz129b Qze97 Qzf0d Qz12ad Qz5 Qz670 Qz1e Qz159 Qz1c58.
Import Qz927 Qz8e9.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.


Import Qz30cf Qz1060 Qz3220 Qzf7 Qzcca Qz6ad Qz876 Qz32a Qz31f Qz105f Qzfe6 Qzc74 Qze2d Qzab6 Qz8e8 Qze2e Qz8e6 Qz8f Qze0.
Import Qz3662 Qz3660 Qzc0d Qz20d6 Qz21ab Qz129a Qz12ab Qz6a5 Qz233a Qz8f2 Qzd52 Qzdf7 Qz6ac Qz8b7 Qz182f Qz220d Qzc08 Qzd65 Qz8c5 Qz129d Qz129f Qzdf2 Qz4f Qz203d Qz1659 Qz337b Qz55 Qz1ef9 Qz2151 Qz54.
Import Qz1c12.
Import Qzc09.
Import Qz318 Qz4f9 Qz44a Qz2e50.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qz37dc Qz37dd Qz3504 Qz37de Qz37e1 Qz350c Qz37e0 Qz37e3 Qz37e2 Qzddd Qz4a Qz220e ReceiptHistoryRelocationStep ReceiptHistoryCoveredTransfer ReceiptHistoryCoveredDestroy Qz26b4 Qz26b2 Qz1eb6 Qzc54 Qz3ab Qz37e6 Qz32ef Qz1.
Local Abbreviation commit:=(function_body guestFn_modify_state_commit).
Local Abbreviation clear_storage:=(function_body guestFn_destroy_storage).
Local Abbreviation query:=(function_body guestFn_get_account_optional).

Import Qz37e7 Qz37e8 Qz37e9 Qz37ea Qz37eb Qz37ed Qz37ee Qz37ef Qz37f0 Qz37f1 Qz37f2 Qz37f3 Qz37f4 Qz37f5 Qz37f6 Qz37f7 Qz37f8 Qz37f9 Qz37fa Qz37fb Qz37ff Qz3800.
Import Qz41a Qz8b8 Qz3668 Qze0 Qz1623.


Import Qz3822 Qz26ec Qz1659 Qz3823 Qzf0d Qz11bd Qz2114 Qz2766 Qz21ab Qze98 Qz2b2c.

Import Qz3824 Qz22f1 Qz12ab Qz129f Qz1f0a.
Definition payment_packet (start caller:S) bs pl rows n bo arr tx log buf msg fence first:=
exists O ws item be0 rcs skey fee j raw rd stb sd rn rc sn sc out del,
witness_cache_after_workspaces start ws /\
packet_layout O ws item bs pl rows n bo arr tx log buf fence first /\
prefix_storage O item bs bo arr tx log msg fence first be0 rcs skey fee j raw rd stb sd rn rc sn sc out del caller /\
cache_packet O ws item bs pl rows n bo arr tx log buf msg fence first caller /\
cache_record_gaps bs tx msg item /\
forall b len,prefix_writes bo rcs j raw rd stb sd rc sc b len ->w2n b+len<=w2n tx.

Section Receipt.
Variables (input:Basic.InputBlob)(ctxt:list (stcname * struct_info))(s0:S)(k lower:N)(caller cut:S).
Let start:=set_clock k s0.
Hypothesis D:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0.
Hypothesis M0:mapped start.
Hypothesis Base:base_addr start=n2w sourceBase.
Hypothesis Root:reached Qz1e.entry_call start message_continuation caller.
Hypothesis U:unpaired_releases_from Qz1e.entry_call start lower.
Hypothesis Pairs:saved_pair_words Qz1e.entry_call start lower.
Hypothesis Run:evaluate(receipt_prefix,caller)=(None,cut).
Hypothesis Time:lower<=clock cut.

Variable u:S.
Hypothesis Frame:state_frame cut=state_frame u.


Theorem payment_packet_facts bs pl rows n bo arr tx log buf msg fence first (packet:word 64):
payment_packet start caller bs pl rows n bo arr tx log buf msg fence first ->
w2n msg+176<=w2n packet ->
Qz3838.directory_push_header caller tx /\
(forall hp outer src,heap_ptr_at caller hp ->storage_iterator_directory caller tx hp outer src ->
Qz3838.directory_store_clear caller tx outer) /\
transaction_fields_after_record caller tx /\
receipt_cache_owner u bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first /\
indexed_transfer_tables u bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first /\
(forall w q,live_cache u w q ->live_cache caller w q) /\
iterator_reservation (w2n packet+96) caller u bs pl rows n bo arr tx log buf msg fence first.
Proof.
intros(O & ws & item & be0 & rcs & skey & fee & j & raw & rd & stb & sd & rn & rc & sn & sc & out & del &
World & Layout & Storage & P & Gaps & Older) Fit.
destruct(count_extra O ws item bs pl rows n bo arr tx log buf msg fence first be0 rcs skey fee j raw rd stb sd rn rc sn sc out del
input ctxt s0 k lower caller cut D M0 Base Root U Pairs World Layout Storage P Run Time u Frame O(proj1(proj2 P)))
as((Ix & Ry & _ & Live & Placed) & _).
pose proof(prefix_query O ws item bs pl rows n bo arr tx log buf msg fence first input ctxt s0 k lower caller cut D Root U Pairs World Layout Run Time)as Query.
pose proof P as(_ & (hp & _ & _ & _ & H & _) & _).
split.
{ exact(prefix_push_header O ws item bs pl rows n bo arr tx log buf msg fence first be0 rcs skey fee j raw rd stb sd rn rc sn sc out del Layout(proj1 World)
start caller cut M0 Base Root Query Storage P Run
(Older raw 24 ltac:(right;left;left;split;reflexivity))
(Older stb 24 ltac:(right;right;left;split;reflexivity))hp H). }
split.
{ exact(prefix_store_clear O ws item bs pl rows n bo arr tx log buf msg fence first be0 rcs skey fee j raw rd stb sd rn rc sn sc out del Layout(proj1 World)
start caller cut M0 Base Root Query Storage P Run). }
split;[exact(proj1(proj2(proj2(proj1 P))))|split].
- exists ws,item;split;[exact Gaps|split;[exact Placed|split;[exact Live|]]].
destruct Layout as(_ & _ & _ & _ & _ & _ & _ & Incl).
exact(runtime_table_restriction u bs tx msg fence first O _ Incl Ry).
- split;[exact Ix|split].
+ exact(count_cache_back O ws item bs pl rows n bo arr tx log buf msg fence first be0 rcs skey fee j raw rd stb sd rn rc sn sc out del
input ctxt s0 k lower caller cut D M0 Base Root U Pairs World Layout Storage P Run Time u Frame).
+ exact(count_reserved_iterator O ws item bs pl rows n bo arr tx log buf msg fence first be0 rcs skey fee j raw rd stb sd rn rc sn sc out del
input ctxt s0 k lower caller cut D M0 Base Root U Pairs World Layout Storage P Run Time u Frame Older packet Fit).
Qed.
End Receipt.
End Qz3839.

Module Qz383a.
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
Import Qz1c5b Qz221a Qz2244 Qz24c6 Qz3 Qz1 Qz44f Qz23 Qz1ebf Qz12bc Qz18 Qz186f Qz2ac Qz5d5 Qz81 Qz203d Qze3 Qze99 Qz5 Qz1e.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import Qz1c5b Qzd65 Qz220f Qz220a Qz2257 Qz6aa Qz3 Qz1 Qz318 Qz44f Qz319 Qz2db Qz1ebf Qz12bc Qz184 Qzc0c Qz5be Qz5d5 Qz7c1 Qzd5d Qze1 Qz81 Qz129a Qzed2 Qzc54 Qz1293 Qze97 Qz5 Qz12ab Qzc08 Qz1e Qz6a5 Qz159 Qzd60 Qz8c5 Qzebc.
Import Qz2258 Qz2f53 Qz3823 Qz2180 Qz184f Qz1f10 Qz2401 Qz26fa Qz2763 Qzd4 Qz670.
Local Abbreviation account:=(function_body guestFn_get_account).
Local Example account_heap_checked:check_marks [] account=true /\writes_other_heap account=true /\
excludes_site mem_init_mark after_memory_init account=true.
Proof. vm_compute;repeat split;reflexivity. Qed.

Theorem count_getter_query input ctxt initial k s t ret lower bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let start:=set_clock k initial in
reached Qz1e.entry_call start(function_body guestFn_get_account)s ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
evaluate(function_body guestFn_get_account,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
w2n sponge_frontier<=w2n bs ->
forall key,receipt_query s bs tx key ->has_word s(strlit "addr")key ->
(runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first /\ read_indexes s bs tx) ->
query_effect bs pl rows n bo arr tx log builder msg fence first s t.
Proof.
intros D start Visit U P Run Time Sponge key Query Ka Ix.
destruct Query as[Separated|(TxKey & BlockKey)].
{ assert(L:lookup_key s bs tx key).
{ destruct Separated as[Lo|Hi];[exact(Qz2258.transfer_low_key s bs pl rows n bo arr tx log builder msg fence first key (proj1 Ix) (proj2 Ix) Lo)|now left]. }
destruct(key_facts_of_lookup s bs tx key (proj2 Ix) L)as(Tx & Bl).
exact(account_query_effect input ctxt initial k s t ret lower bs pl rows n bo arr tx log builder msg fence first
D Visit U P Run Time Sponge key Tx Bl Ka (proj1 Ix)). }
pose proof(proj1 Ix)as RM.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst initial D)|exact(declaration_domain guestAst _ initial D)]).
pose proof(path_mapped _ _ _ _ M Visit)as Ms.
refine(returning_account_frame_k input ctxt initial k(function_body guestFn_get_account)s s t ret
(query_effect bs pl rows n bo arr tx log builder msg fence first s)
D Visit(reached_root _ _)(query_frame bs pl rows n bo arr tx log builder msg fence first s s RM eq_refl) _ _ _ _ Run).
- intros u v E A;exact(query_trans bs pl rows n bo arr tx log builder msg fence first s u v A
(query_frame bs pl rows n bo arr tx log builder msg fence first u v (proj1 A) E)).
- intros u((hp & _ & _ & _ & H & Al & Hi & B & T & Fm & Mf & End & _) & _).
exists hp;split;[exact H|split;[exact Al|lia]].
- intros u v hp next A Fr.
pose proof(runtime_heap_frame u v bs pl rows n bo arr tx log builder msg fence first hp next (proj1 A)Fr)as Rv.
destruct Fr as[H _ _ _ _ _ Dom Byte Keep].
refine(query_trans bs pl rows n bo arr tx log builder msg fence first s u v A
(query_heap_words bs pl rows n bo arr tx log builder msg fence first u v hp (proj1 A)Rv H Dom Byte _)).
intros addr _;exact(Keep addr).
- intros en last v At Fr Ad A Opt.
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ At Run Opt)as Ck.
exact(query_trans bs pl rows n bo arr tx log builder msg fence first s en last A
(resident_query_effect input ctxt initial k en last v lower bs pl rows n bo arr tx log builder msg fence first
D (reached_trans _ _ _ _ _ _ Visit At) U P Opt ltac:(lia) Sponge key
(table_resident_key_frame s en tx 8 20 key Fr TxKey)
(table_resident_key_frame s en bs 72 20 key Fr BlockKey) (Ad key Ka) (proj1 A))).
Qed.

Theorem count_iterator_getter input ctxt initial k s t ret lower bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let start:=set_clock k initial in
reached Qz1e.entry_call start(function_body guestFn_get_account)s ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
evaluate(function_body guestFn_get_account,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
w2n sponge_frontier<=w2n bs ->
forall key,receipt_query s bs tx key ->has_word s(strlit "addr")key ->
(runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first /\ read_indexes s bs tx) ->
iterator_directory_step s t tx.
Proof.
intros D start Visit U P Run Time Sponge key Query Ka Ix.
destruct(count_getter_query input ctxt initial k s t ret lower bs pl rows n bo arr tx log builder msg fence first
D Visit U P Run Time Sponge key Query Ka Ix)as(Rt & Dom & Byte & Fields & Keep).
destruct Rt as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Ts & _).
destruct account_heap_checked as(Marks & Pure & No).
pose proof(path_code _ start (evaluate_decls_functions _ guestAst initial D) _ _ Visit)as C.
intros hp top outer src H T Dir.
pose proof Dir as(_ & (_ & Field) & Row & _).
destruct(proj1 Ix)as(h & _ & _ & _ & P0 & _ & Hi & _).
unfold heap_ptr_at in H,P0;rewrite H in P0;injection P0 as <-.
destruct(returning_marked_heap_floor account s t (w2n hp) ret C Marks Pure No
(ex_intro _ hp(conj H(conj(N.le_refl _)Hi))) Run)as(last & Pt & Le & _).
refine(count_iterator_directory_frame s t tx (conj Dom(conj Byte _)) Ts _ hp top outer src H T Dir).
- split;[apply Fields;right;left;reflexivity|].
intros h1 r Ready F0 b len a Part W.
rewrite Field in F0;injection F0 as E.
pose proof(reusable_address_unique s hp h1 outer r (proj1 Row) Ready E)as Id;subst r.
exact(Keep hp H 32 outer ltac:(right;left;reflexivity) Field Row b len a Part W).
- intros p q A B;unfold heap_ptr_at in A,B,Pt;rewrite H in A;rewrite Pt in B;injection A as <-;injection B as <-;exact Le.
Qed.
End Qz383a.

Module Qz383b.
Import Qz2763 Qz26fa Qzc08 Qz4a Qze99 Qz153c Qz178a Qzefe Qz1eac Qz1c7 Qze50 Qzc06 Qzeed.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.

Import Qzd65 Qzdef Qz4f5 Qz220a Qz220c Qz1f3a Qzd4 Qz3 Qz1eaa Qz1ead Qz16e8 Qz1 Qz318 Qz16a Qz12a4 Qz18 Qzdf7 Qze78 Qze89 Qz2ac Qz123e Qz12a3 Qze1 Qz31e Qze38 Qz81 Qz1eab Qz129a Qz55 Qzed2 Qze97 Qz129c Qz5 Qz670 Qzc08 Qz8f2 Qz6ac Qz6a5 Qzf83 Qz159 Qzc06 Qz129f Qz173 Qz129d Qz8c5 Qz1e69 Qzebc.
Import Qz220e Qz182f Qz1659 Qz1d04 Qz1c4d Qzdf2.
Import ReceiptHistoryRelocationStep.
Open Scope N_scope.

Local Abbreviation clear_storage := (function_body guestFn_destroy_storage).
Local Abbreviation table_set := (function_body guestFn_htab_set).
Local Abbreviation storage_key := (function_body guestFn_sk_make).
Local Definition mark_call f:=bool_decide(f=strlit "htab_set").
Local Definition key_call f:=bool_decide(f=strlit "sk_make").
Definition storage_clear_summarized_call f:=mark_call f||key_call f||bool_decide(f=strlit "jdel").
Local Definition clear_site(p:prog 64):bool:=
match p with Call _ f _|DecCall _ _ f _ _=>storage_clear_summarized_call f|_=>false end.
Local Definition clear_names:=Eval vm_compute in call_closure 5000 [](Qze78.callees clear_storage).
Local Definition in_clear f:=existsb(fun k=>bool_decide(k=f))clear_names.
Local Definition prefix_callee f:=arithmetic_reader 10 f||mark_call f||key_call f.
Local Definition prefix_leaf p:=arithmetic_read_only(arithmetic_reader 10)p.

Local Example storage_clear_prefix_checked:
forallb(excluded_entry clear_site in_clear)(functions guestAst)=true /\
reached_prefix_check clear_site in_clear prefix_leaf prefix_callee clear_storage=true.
Proof. vm_compute;split;reflexivity. Qed.

Local Example clear_prefix_decls:
FLOOKUP guest_table(strlit "htab_set")=Some(
[(strlit "t",One);(strlit "key",One);(strlit "value",One)],(table_set,One)) /\
FLOOKUP guest_table(strlit "sk_make")=Some([(strlit "addr",One);(strlit "key",One)],(storage_key,One)) /\
evm_quiet_fn(strlit "htab_set")=true /\evm_quiet_fn(strlit "sk_make")=true.
Proof. vm_compute;repeat split;reflexivity. Qed.

Local Opaque evaluate guest_table arithmetic_reader arithmetic_read_only.

Local Definition storage_mark_row:=Build_record_table 24 52 56 32.

Theorem count_clear_outer {F}(en caller:state 64 F)site f args
bs pl rows n bo arr tx log builder msg fence first:
let R:=fun st=>runtime_message_tables st bs pl rows n bo arr tx log builder msg fence first in
mapped en ->R en ->read_indexes en bs tx ->transaction_fields_after_record en tx ->
storage_key_order bs tx ->FLOOKUP(globals en)sk_key=Some(ValWord(block_key_address bs)) ->
(forall spec,List.In spec tx_rows ->linked_transaction_field en tx spec) ->
reached clear_storage en site caller ->calls_here site f args ->storage_clear_summarized_call f=true ->
transaction_outer_words en caller tx.
Proof.
intros R Map Ready Reads Floor Order Key Linked At Call Marker.
set(P:=fun s=>transaction_outer_words en s tx).
assert(Same:forall s t,memory_globals t=memory_globals s ->memaddrs t=memaddrs s ->be t=be s ->P s ->P t).
{ intros s t Data Dom Byte (Cell & Keep).
assert(E:memory t=memory s)by exact(f_equal fst Data).
split;[unfold gas_cell in *;now rewrite E|].
intros h src R0 F0 b len a Part W;rewrite E;exact(Keep h src R0 F0 b len a Part W). }
assert(Seed:P en)by exact(proj2(proj2(storage_outer_snapshot_start en tx))).
set(peer:=Build_record_table 32 20 24 8).
assert(OuterMember:List.In peer tx_rows)by(right;right;right;left;reflexivity).
assert(MemberMark:List.In storage_mark_row tx_rows)by(right;right;left;reflexivity).
assert(Fit:w2n(block_key_address bs)+52<=dimword 64).
{ pose proof(proj2 Order);pose proof(w2n_lt tx);lia. }
set(Q:=fun s=>R s /\read_indexes s bs tx /\transaction_fields_after_record s tx /\
(forall spec,List.In spec tx_rows ->linked_transaction_field s tx spec) /\
(forall off,off+8<=72 ->gas_cell s tx off=gas_cell en tx off) /\
(forall a,scratchStart<=w2n a ->memory s a=memory en a) /\
(forall a,contained_word msg 176 a ->memory s a=memory en a)).
assert(Transfer:forall s t,memory_globals t=memory_globals s ->memaddrs t=memaddrs s ->be t=be s ->Q s ->Q t).
{ intros s t Data Dom Byte (Tables & Indexes & Ordered & Links & Cells & Scratch & Message);split.
- exact(runtime_message_tables_same_data s t bs pl rows n bo arr tx log builder msg fence first Data Dom Byte Tables).
- split.
+ exact(read_indexes_data s t bs tx Indexes(f_equal snd Data)Dom Byte(f_equal fst Data)).
+ assert(Keep:forall off,gas_cell t tx off=gas_cell s tx off)
by(intro off;exact(f_equal(fun m=>m(tx+n2w off)%w)(f_equal fst Data))).
split;[apply(transaction_field_floor_frame s t tx Ordered);intros spec _;apply Keep|].
split.
* intros spec Member;exact(linked_transaction_field_data s t tx spec Data Dom Byte(Links spec Member)).
* split.
{ intros off FitOff;rewrite Keep;exact(Cells off FitOff). }
split.
{ intros a High;rewrite(f_equal fst Data:memory t=memory s);exact(Scratch a High). }
intros a Cell;rewrite(f_equal fst Data:memory t=memory s);exact(Message a Cell). }
assert(Mark:clear_site site=true).
{ destruct site;cbn[calls_here]in Call;try contradiction;destruct Call as[-> ->];exact Marker. }
destruct storage_clear_prefix_checked as(Closed & Prefix).
refine(framed_reached_prefix clear_storage en P Same Map clear_site in_clear prefix_leaf prefix_callee
clear_storage en site caller _ _ Closed Prefix (reached_root _ _) Seed At Mark).
- intros p Good s r t Visit Live Run Flow.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
exact(Same s t (arithmetic_read_only_sound _ (@arithmetic_reader_sound F 10) p Good s t r
(path_code _ _ (proj1 Map) _ _ Visit)Run)Dom Byte Live).
- intros p name xs Good Here s body ls rt r t Visit Live Enter Run Flow.
unfold prefix_callee in Good;repeat rewrite orb_true_iff in Good;destruct Good as[[Read|Write]|Make].
all:pose proof(path_code _ _ (proj1 Map) _ _ Visit)as Code.
all:pose proof Enter as(vs & Operands & Lookup & Tick).
+ rewrite Code in Lookup.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
exact(Same s t (@arithmetic_reader_sound F 10 name Read vs body ls rt Lookup
(set_locals ls(dec_clock s))t r Code Run)Dom Byte Live).
+ unfold mark_call in Write;apply bool_decide_spec in Write;subst name.
destruct(quiet_call_finishes_as_return s t (strlit "htab_set")xs body ls rt r Code
(proj1(proj2(proj2 clear_prefix_decls)))Enter Run Flow)as(ret & ->).
pose proof(mapped_body s _ _ _ _ _ _ _ _ Code (proj1 clear_prefix_decls)Lookup)as ->.
set(z:=set_locals ls(dec_clock s))in *.
assert(Entered:reached clear_storage en table_set z).
{ refine(reached_child _ _ _ _ _ _ Visit _).
destruct p;cbn[calls_here]in Here;try contradiction;destruct Here as[-> ->].
- exact(called_run _ _ _ _ _ _ _ Enter).
- exact(bound_run _ _ _ _ _ _ _ _ _ Enter). }
pose proof(indexed_storage_clear_reached_call_with_message en s p (strlit "htab_set") xs
bs pl rows n bo arr tx log builder msg fence first Map Ready Reads Floor Order Key Linked Visit Here
ltac:(vm_compute;reflexivity))as Init.
destruct(Transfer s z eq_refl eq_refl eq_refl Init)as(Tables & Indexes & Ordered & Links & _).
assert(Operand:has_word z(strlit "key")(block_key_address bs)).
{ exact(clear_storage_mark_entry_key en s p xs (block_key_address bs)ls rt
(proj1 Map)Key Fit Visit Here Enter). }
assert(Rows:forall hp row,gas_cell z tx 24=Word(table_address row) ->
reusable_instance_ready z hp row ->truncate_row z hp row).
{ intros hp row Slot ReadyRow.
destruct(Links storage_mark_row MemberMark)as(h & current & H & Current & L).
change(gas_cell z tx 24=Word(table_address current))in Current.
rewrite Slot in Current;injection Current as Address.
assert(Eq:current=row)by(exact(reusable_address_unique z h hp current row (proj1 L) ReadyRow (eq_sym Address))).
subst current;exact(conj ReadyRow(proj2 L)). }
assert(Supported:forall hp row key,heap_ptr_at z hp ->gas_cell z tx 24=Word(table_address row) ->
reusable_instance_ready z hp row ->has_word z(strlit "key")key ->truncate_row z hp row /\
supported_set_key(table_address row)(array_order(table_arrays_at row))
(array_capacity(table_arrays_at row))key hp(table_bytes row)).
{ intros hp row key Heap Slot Row KeyRead;split;[exact(Rows hp row Slot Row)|].
assert(Eq:key=block_key_address bs)by(unfold has_word in Operand,KeyRead;rewrite Operand in KeyRead;now injection KeyRead);subst key.
destruct(runtime_transaction_field_row z bs pl rows n bo arr tx log builder msg fence first
storage_mark_row (table_address row)Tables MemberMark Slot)as(h & actual & Hp & _ & Address & Binding & Actual & _).
unfold heap_ptr_at in Heap,Hp;rewrite Heap in Hp;injection Hp as <-.
assert(SameRow:actual=row)by(exact(reusable_address_unique z hp hp actual row Actual Row Address)).
subst actual;left;left.
apply(installed_storage_key_below_transaction_field z bs tx storage_mark_row row Ordered MemberMark
(proj2 Order)Slot).
rewrite(proj1(proj2 Binding));reflexivity. }
pose proof Tables as(hp & old & fresh & warm & Ptr & Align & Hi & _ & _ & _ & _ & _ & _ & Ts & _).
destruct(clear_storage_set_operands en z tx (proj1 Map)Entered Ts)as(tab & key & _ & Field & T & K & V).
destruct(runtime_transaction_field_row z bs pl rows n bo arr tx log builder msg fence first
storage_mark_row tab Tables MemberMark Field)as(h & row & Hp & _ & Address & _ & ReadyRow & _).
unfold heap_ptr_at in Ptr,Hp;rewrite Ptr in Hp;injection Hp as <-;subst tab.
destruct(Supported hp row key Ptr Field ReadyRow K)as(Selected & Query).
refine(transaction_outer_trans en z t tx (Same s z eq_refl eq_refl eq_refl Live)
(Qz1c7.reached_domain _ _ _ _ Entered)
(Qze50.reached_byte_order _ _ _ _ Entered) _).
destruct(Links peer OuterMember)as(h0 & other & Heap & Other & Row).
unfold heap_ptr_at in Ptr,Heap;rewrite Ptr in Heap;injection Heap as <-.
change(gas_cell z tx 32=Word(table_address other))in Other.
destruct(returning_transaction_set_keeps_linked_fields z t bs pl rows n bo arr tx log builder msg fence first
hp storage_mark_row row key (n2w 1) ret Tables MemberMark Field Selected Ptr Align Hi Query
(path_mapped _ _ _ _ Map Entered)T K V Run)as(_ & Cells & _).
split;[apply Cells;lia|].
intros h1 src R0 F0 c len a Seg W.
rewrite Other in F0;injection F0 as Eq.
pose proof(reusable_address_unique z hp h1 other src (proj1 Row) R0 Eq)as Id;subst src.
pose proof(runtime_transaction_rows_apart z bs pl rows n bo arr tx log builder msg fence first
hp storage_mark_row peer row other Tables Ptr MemberMark OuterMember ltac:(discriminate)
Field (proj1 Selected) Other (proj1 Row))as Apart.
destruct(proj1 Row)as(Base & Width & Wide & Contents).
destruct(reusable_table_contents_segments z hp _ _ _ _ Contents Base Wide c len Seg)as(Low & Len & Top).
exact(reusable_set_segment z t hp row key (n2w 1) ret (proj1 Selected)Ptr Hi (path_mapped _ _ _ _ Map Entered)
T K V Run c len a Low Len Top((proj1(apart_as_segments _ _))Apart c len Seg)W).
+ unfold key_call in Make;apply bool_decide_spec in Make;subst name.
destruct(quiet_call_finishes_as_return s t (strlit "sk_make")xs body ls rt r Code
(proj2(proj2(proj2 clear_prefix_decls)))Enter Run Flow)as(ret & ->).
pose proof(mapped_body s _ _ _ _ _ _ _ _ Code (proj1(proj2 clear_prefix_decls))Lookup)as ->.
set(z:=set_locals ls(dec_clock s))in *.
assert(Entered:reached clear_storage en storage_key z).
{ refine(reached_child _ _ _ _ _ _ Visit _).
destruct p;cbn[calls_here]in Here;try contradiction;destruct Here as[-> ->].
- exact(called_run _ _ _ _ _ _ _ Enter).
- exact(bound_run _ _ _ _ _ _ _ _ _ Enter). }
pose proof(indexed_storage_clear_reached_call_with_message en s p (strlit "sk_make") xs
bs pl rows n bo arr tx log builder msg fence first Map Ready Reads Floor Order Key Linked Visit Here
ltac:(vm_compute;reflexivity))as Init.
destruct(Transfer s z eq_refl eq_refl eq_refl Init)as(Tables & Indexes & Ordered & Links & _).
assert(Installed:FLOOKUP(globals z)sk_key=Some(ValWord(block_key_address bs))).
{ rewrite(transfer_table_bindings_at_reached en z clear_storage storage_key
(or_intror(or_introl eq_refl))(proj1 Map)Entered).
- exact Key.
- cbn[sk_key transfer_table_bindings List.map List.In];tauto. }
destruct(returning_indexed_storage_key z t bs pl rows n bo arr tx log builder msg fence first
ret Code Installed Order Tables Indexes Run)as(Next & ReadNext).
destruct(storage_key_range z t (block_key_address bs)ret Code Installed Fit Run)as(Names & Words).
pose proof Tables as(hp & old & fresh & warm & Ptr & _ & Hi & _ & TxFence & Fence & Msg & First & _).
refine(transaction_outer_trans en z t tx (Same s z eq_refl eq_refl eq_refl Live)
(Qz1c7.reached_domain _ _ _ _ Entered)
(Qze50.reached_byte_order _ _ _ _ Entered) _).
destruct(Links peer OuterMember)as(h0 & other & Heap & Other & Row).
unfold heap_ptr_at in Ptr,Heap;rewrite Ptr in Heap;injection Heap as <-.
change(gas_cell z tx 32=Word(table_address other))in Other.
pose proof(Ordered peer _ OuterMember Other)as Low.
pose proof(proj2 Order)as End.
split.
{ unfold gas_cell;apply Words;right;rewrite frame_slot_offset by (pose proof(w2n_lt first);lia);lia. }
intros h1 src R0 F0 c len a Seg W.
rewrite Other in F0;injection F0 as Eq.
pose proof(reusable_address_unique z hp h1 other src (proj1 Row) R0 Eq)as Id;subst src.
pose proof(earlier_region_apart z hp other (block_key_address bs) 64 Row ltac:(lia)
(block_key_address bs) 64 c len (conj eq_refl eq_refl) Seg)as Apart.
apply Words;unfold contained_word in W;unfold segment_apart in Apart;lia.
Qed.
End Qz383b.

Module Qz383c.
Import Qz3823 Qz2766 Qz16df.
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
Import Qz145b Qz1456 Qz6a4 Qzc0c Qzc09 Qzc06 Qzc08 Qze97 Qze99 Qze96 Qz679 Qz184 Qz4f Qz3 Qz1 Qz18 Qz5 Qz631 Qz6a1 Qz54 Qz6a5 Qz31e Qz8c5 Qz81 Qz670 Qz4a Qz159 Qze1 Qze3.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz145c Qz145d Qz1458 Qz629 Qz649.
Import Qz145f Qz1460 Qz143a.
Import Qz67b Qz143b Qz1431.
Import Qz143c Qz682 Qz1010 Qz1454 Qz1461.
Import Permutation.
Import Qz1463 Qz153 Qz14e.
Import Qz1464 Qz1459 Qze96 Qz189.
Import lemmas.
Import Qz515 Qz678 Qz514 Qz153 Qz158.
Import Qzdd3 Qzdcd Qzd52 Qzd97 Qzd57 Qzd4 Qz378.

Import Qz1465.
Import Qzead Qzebc Qz11a8 Qz68b Qz683.
Import Qz1466 Qzf13 Qzed5 Qz11b0 Qz11aa Qz66e.
Import Qz1467 Qz11ab Qzeed Qz11a9 Qz64c Qz3ab Qz2ac.
Import Qz16de Qze9f Qz55.
Import Qz16df Qz1522 Qze9a.
Import Qz153c Qz16e0 Qz1524 Qzad2 Qzd54 Qz17c.
Theorem count_iterator_delete {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first addr ret:
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->
FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) ->
(forall tab,leaf_table_slot s tx 32 tab ->w2n tx+72<=w2n tab /\has_word s(strlit "t")tab) ->
mapped s ->has_word s(strlit "key")addr ->
evaluate(function_body guestFn_jdel,s)=(Some(panSem.Return ret),t) ->
iterator_directory_step s t tx.
Proof.
intros Tables Lo Hi J Cap Field M K Run hp top outer prior H Pt (Ts & (Valid & Slot) & R & Owned).
destruct(Field _ (conj Valid Slot))as(Order & T).
assert(JL:w2n log+journal_bytes<=w2n(table_address outer))by lia.
destruct(journal_remove_registered_table s t bs pl rows n bo arr tx log builder msg fence first outer prior addr ret Tables Lo Hi J Cap
(journal_before_linked_row s hp log outer R JL) M T K ltac:(intros h P;unfold heap_ptr_at in H,P;rewrite H in P;injection P as <-;exact R)Owned Run)
as(next0 & P0 & Al & Fit & Row & Own & Index).
unfold heap_ptr_at in Pt,P0;rewrite Pt in P0;injection P0 as <-.
pose proof(row_segments_below s hp outer(table_address outer)88 R(or_introl(conj eq_refl eq_refl)))as Upper.
pose proof(w2n_lt hp)as End.
set(x:=(tx+n2w 32)%w).
assert(Pos:w2n x=w2n tx+32)by(unfold x;rewrite frame_slot_offset by lia;reflexivity).
assert(Word:memory t x=memory s x).
{ destruct(runtime_jdel_prepares_table_delete_frame_named _ s s t bs pl rows n bo arr tx log builder msg fence first _ addr ret
M Tables Lo Hi J Cap T K(reached_root _ s)Run)
as[Early|(en & fin & rv & At & Del & Exit & _ & Te & Ke & _ & _ & h & next & Ptr & Pn & A & Grow & _ & _ & _ & _ & Dom & Byte & Mem)].
- unfold memory_globals in Early;injection Early as Same Names;rewrite Same;reflexivity.
- unfold heap_ptr_at in Ptr,H;rewrite H in Ptr;injection Ptr as <-.
assert(Ri:truncate_row en next outer).
{ apply(raise_row_bound en hp next outer);[|lia];apply(truncate_row_segments s en hp outer R Dom Byte).
intros b len a Seg Cell;pose proof(row_segments_below s hp outer b len R Seg).
pose proof(journal_before_linked_row s hp log outer R JL log journal_bytes b len(conj eq_refl eq_refl)Seg).
apply Mem;unfold contained_word in Cell;unfold segment_apart in *;[left;lia|lia]. }
pose proof(runtime_delete_writes en fin outer next rv(proj1 Ri)(proj1(path_mapped _ _ _ _ M At))Te Del)as Writes.
change(memory(state_frame t)x=memory s x);rewrite Exit;transitivity(memory en x).
+ apply Writes;intros(b & len & Seg & Start & Finish).
pose proof(earlier_region_apart s hp outer tx 72 R Order tx 72 b len(conj eq_refl eq_refl)Seg)as Apart.
unfold segment_apart in Apart;destruct Apart;lia.
+ apply Mem;[left;lia|lia]. }
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _).
assert(SlotT:leaf_table_slot t tx 32(table_address outer)).
{ split;[rewrite Dom;exact Valid|unfold gas_cell in *;change(memory t x=panSem.Word(table_address outer));rewrite Word;exact Slot]. }
refine(conj _(conj SlotT(conj Row Own))).
rewrite(run_keeps_key _ _ (proj1 message_transaction_pointer)(function_body guestFn_jdel,s)(proj1 M)eq_refl _ _ Run);exact Ts.
Qed.
End Qz383c.

Module Qz383d.
Import Qz383b.
Import Qz3823 Qz383c Qz2763 Qz2766 Qz26fa Qz16e2 Qz1c7 Qze50 Qz2ac Qz81 Qz8b8 Qz55 Qz159 Qz1 Qz184 Qzc06 Qz4a Qzd4.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.

Import Qz220f Qz225a Qz220a Qzd4 Qz3 Qz1ead Qzd52 Qz18 Qzdf7 Qz12a3 Qz129a Qz54 Qz55 Qze97 Qz8f2 Qz1eb3 Qz6ac Qz6a5 Qz129f Qz129d Qz8c5 Qz1e69.
Import Qz225b Qz220e Qz225d Qz225c Qz225e.
Import ReceiptHistoryRelocationStep Qz32a9 Qz32ab.
Open Scope N_scope.

Local Abbreviation clear_storage := (function_body guestFn_destroy_storage).
Local Abbreviation journal_del := (function_body guestFn_jdel).

Lemma iterator_data {F}(s t:state 64 F)tx:
memory_globals t=memory_globals s ->memaddrs t=memaddrs s ->be t=be s ->
iterator_directory_step s t tx.
Proof.
intros Data D B h top outer src H T Dir.
assert(E:globals t=globals s)by exact(f_equal snd Data).
unfold heap_ptr_at in T,H;rewrite E,H in T;injection T as <-.
refine(storage_iterator_directory_snapshot s t tx h outer src Dir _ _).
- split;[exact D|split;[exact B|]].
assert(Same:memory t=memory s)by exact(f_equal fst Data).
split;[unfold gas_cell;now rewrite Same|intros p x Ready Field b len a Part W;now rewrite Same].
- rewrite E;exact(proj1 Dir).
Qed.

Theorem count_iterator_destroy {F}(en t:state 64 F)
bs pl rows n bo arr tx log builder msg fence first ret:
let R:=fun st=>runtime_message_tables st bs pl rows n bo arr tx log builder msg fence first in
mapped en ->R en ->read_indexes en bs tx ->transaction_fields_after_record en tx ->
(forall spec,List.In spec tx_rows ->linked_transaction_field en tx spec) ->
storage_key_order bs tx ->FLOOKUP(globals en)sk_key=Some(ValWord(block_key_address bs)) ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->
FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) ->
evaluate(clear_storage,en)=(Some(panSem.Return ret),t) ->
iterator_directory_step en t tx.
Proof.
intros R Map Ready Reads Floor Links Order Key Before After Log Cap Run.
set(P:=fun st=>R st /\read_indexes st bs tx /\transaction_fields_after_record st tx /\
(forall spec,List.In spec tx_rows ->linked_transaction_field st tx spec)).
assert(Same:forall u v,memory_globals v=memory_globals u ->memaddrs v=memaddrs u ->be v=be u ->P u ->P v).
{ intros u v Data Dom Byte (Tables & Indexes & Ordered & Linked);split.
- exact(runtime_message_tables_same_data u v bs pl rows n bo arr tx log builder msg fence first Data Dom Byte Tables).
- split.
+ exact(read_indexes_data u v bs tx Indexes(f_equal snd Data)Dom Byte(f_equal fst Data)).
+ split.
* apply(transaction_field_floor_frame u v tx Ordered);intros spec _.
exact(f_equal(fun m=>m(tx+n2w(record_offset spec))%w)(f_equal fst Data)).
* intros spec Member;exact(linked_transaction_field_data u v tx spec Data Dom Byte(Linked spec Member)). }
destruct(returning_storage_clear_cut en t ret (proj1 Map)Run)
as[Early|(caller & z & last & value & At & Seen & Entry & Eval & Exit)].
- destruct(evaluate_invariants _ _ _ _ Run)as(Domain & _ & Byte & _).
exact(iterator_data en t tx Early Domain Byte).
- destruct(indexed_storage_clear_reached_call_with_message en caller (storage_clear_delete_call)(strlit "jdel")storage_clear_delete_args
bs pl rows n bo arr tx log builder msg fence first Map Ready Reads Floor Order Key Links At
ltac:(split;reflexivity)ltac:(vm_compute;reflexivity))
as(Tables & Indexes & Ordered & Linked & Whole & Scratch & Message).
destruct(Same caller z (f_equal (@memory_globals F) Entry)(f_equal (@memaddrs 64 F) Entry)
(f_equal (@be 64 F) Entry)(conj Tables(conj Indexes(conj Ordered Linked))))as(TablesZ & IndexesZ & OrderedZ & LinkedZ).
assert(Outer:gas_cell z tx 32=gas_cell en tx 32).
{ change(gas_cell(state_frame z)tx 32=gas_cell en tx 32);rewrite Entry;exact(Whole 32 ltac:(lia)). }
pose proof Ready as(hp & old & fresh & warm & Ptr & Align & Hi & BsTx & TxFence & Fence & Msg & First & Bs & Ts & _).
pose proof(transfer_table_bindings_at_reached en z clear_storage journal_del
(or_intror(or_introl eq_refl))(proj1 Map)Seen)as Binding.
assert(J:FLOOKUP(globals z)(strlit "journal")=Some(ValWord log))
by(rewrite Binding;[exact Log|cbn[transfer_table_bindings List.map List.In];tauto]).
assert(C:FLOOKUP(globals z)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)))
by(rewrite Binding;[exact Cap|cbn[transfer_table_bindings List.map List.In];tauto]).
destruct(clear_storage_delete_operands en z tx (proj1 Map) Seen Ts)as(tab & addr & _ & Field & Target & K).
assert(Del:iterator_directory_step z last tx).
{ refine(count_iterator_delete z last bs pl rows n bo arr tx log builder msg fence first addr value
TablesZ Before After J C _ (path_mapped _ _ _ _ Map Seen) K Eval).
intros x (_ & Val);split.
- exact(OrderedZ (Build_record_table 32 20 24 8) x ltac:(right;right;right;left;reflexivity) Val).
- rewrite Outer,Field in Val;injection Val as <-;exact Target. }
destruct(proj1(history_clear_prefix_effects en caller storage_clear_delete_call (strlit "jdel") storage_clear_delete_args
bs pl rows n bo arr tx log builder msg fence first Map Ready Reads Floor Order Key Links At
ltac:(split;reflexivity) ltac:(vm_compute;reflexivity))hp Ptr)as(h & H & Grow & _).
assert(Hz:heap_ptr_at z h)by(change(heap_ptr_at(state_frame z)h);rewrite Entry;exact H).
intros h0 top outer src Hp Top Dir.
assert(Hl:heap_ptr_at last top).
{ change(heap_ptr_at(state_frame t)top)in Top;rewrite Exit in Top;exact Top. }
refine(iterator_data last t tx (f_equal (@memory_globals F) Exit)
(f_equal (@memaddrs 64 F) Exit)(f_equal (@be 64 F) Exit) top top outer src Hl Top
(Del h top outer src Hz Hl _)).
unfold heap_ptr_at in Hp,Ptr;rewrite Ptr in Hp;injection Hp as <-.
destruct TablesZ as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Tz & _).
refine(count_iterator_directory_frame en z tx _ Tz _ hp h outer src Ptr Hz Dir).
+ exact(storage_outer_snapshot_frame en caller z tx Entry
(conj(Qz1c7.reached_domain _ _ _ _ At)
(conj(Qze50.reached_byte_order _ _ _ _ At)(count_clear_outer en caller storage_clear_delete_call (strlit "jdel") storage_clear_delete_args
bs pl rows n bo arr tx log builder msg fence first Map Ready Reads Floor Order Key Links At
ltac:(split;reflexivity) ltac:(vm_compute;reflexivity))))).
+ intros p q P0 Q0;unfold heap_ptr_at in P0,Q0,Hz;rewrite Ptr in P0;rewrite Hz in Q0;injection P0 as <-;injection Q0 as <-;exact Grow.
Qed.
End Qz383d.

Module Qz383e.
Import Qz3823 Qz383d Qz26fa Qz2763 Qz178a Qzefe Qzf79 Qz4a Qze99 Qz11ab Qz1522 Qzeed Qz184 Qz2766 Qz670.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.


Import Qzd65 Qz220f Qz220a Qz220c Qzd4 Qz3 Qz1e66 Qz1 Qzd52 Qz18 Qzdf2 Qz129e Qz2ac Qzd5d Qz81 Qz129a Qz55 Qzed2 Qzdd3 Qz1eae Qze97 Qz152e Qz129c Qzc08 Qz6a5 Qz159 Qz129f Qz129d Qz8c5 Qzebc.
Open Scope N_scope.

Local Abbreviation commit := (function_body guestFn_modify_state_commit).
Local Abbreviation jset := (function_body guestFn_jset).
Local Definition account_row:=Build_record_table 16 20 24 32.

Import panProps.
Local Opaque evaluate.

Local Definition outer_row:=Build_record_table 32 20 24 8.

Lemma iterator_chain {F}(s u t:state 64 F)tx hp:
heap_ptr_at u hp ->iterator_directory_step s u tx ->iterator_directory_step u t tx ->
iterator_directory_step s t tx.
Proof. intros H A B h top outer src P Q D;exact(B hp top outer src H Q (A h hp outer src P H D)). Qed.

Lemma iterator_peer_set {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first spec tab key value ret:
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->
List.In spec tx_rows ->spec<>outer_row ->gas_cell s tx(record_offset spec)=Word tab ->
mapped s ->has_word s(strlit "t")tab ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
iterator_directory_step s t tx.
Proof.
intros R Member Diff Slot M T K V Run.
destruct(runtime_transaction_field_row s bs pl rows n bo arr tx log builder msg fence first
spec tab R Member Slot)as(hp & row & Hp & Hi & Address & _ & Ready & Apart);subst tab.
pose proof R as(h & old & fresh & warm & Ptr & Al & _ & _ & Tx & Fence & Msg & First & _ & Ts & _ & _ & _ & _ & _ & Bounds).
unfold heap_ptr_at in Ptr,Hp;rewrite Hp in Ptr;injection Ptr as <-.
destruct(setter_layout_globals s t hp ret M Hp Al Hi Run)as(Keys & stop & Stop & _ & Grow & _).
assert(TxR:message_table_regions bs pl rows n bo arr tx log builder fence first tx 72)
by(left;right;split;reflexivity).
destruct(Bounds tx 72 TxR)as(Low & Len & Top).
pose proof(reusable_set_segment s t hp row key value ret Ready Hp Hi M T K V Run)as W.
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
refine(count_iterator_directory_frame s t tx (conj D(conj B _)) _ _).
- split.
+ unfold gas_cell;apply(W tx 72 _ Low Len Top ((proj1(apart_as_segments _ _))Apart tx 72 TxR)).
unfold contained_word;rewrite frame_slot_offset by (pose proof(w2n_lt hp);lia);lia.
+ intros h1 src R0 F0 b len a Part WordAt.
assert(O:List.In outer_row tx_rows)by(right;right;right;left;reflexivity).
destruct(runtime_transaction_field_row s bs pl rows n bo arr tx log builder msg fence first
outer_row (table_address src) R O F0)as(h2 & other & H & _ & E & _ & A & _).
unfold heap_ptr_at in H;rewrite Hp in H;injection H as <-.
pose proof(reusable_address_unique s hp h1 other src A R0 E)as Id;subst other.
pose proof(runtime_transaction_rows_apart s bs pl rows n bo arr tx log builder msg fence first
hp spec outer_row row src R Hp Member O Diff Slot Ready F0 A)as Sep.
destruct A as(Base & Width & Wide & Contents).
destruct(reusable_table_contents_segments s hp _ _ _ _ Contents Base Wide b len Part)as(L & Size & Bound).
exact(W b len a L Size Bound ((proj1(apart_as_segments _ _))Sep b len Part)WordAt).
- rewrite Keys;[exact Ts|right;left;reflexivity].
- intros p q P Q;unfold heap_ptr_at in P,Q,Stop;rewrite Hp in P;rewrite Stop in Q;injection P as <-;injection Q as <-;exact Grow.
Qed.

Theorem count_iterator_jset {F}(en s t:state 64 F)
bs pl rows n bo arr tx log builder msg fence first ret:
let R:=fun st=>runtime_message_tables st bs pl rows n bo arr tx log builder msg fence first in
mapped en ->R s ->read_indexes s bs tx ->transaction_fields_after_record s tx ->
(forall spec,List.In spec tx_rows ->linked_transaction_field s tx spec) ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->
FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) ->
reached commit en jset s ->
evaluate(jset,s)=(Some(panSem.Return ret),t) ->
iterator_directory_step s t tx.
Proof.
intros R Map Tables Reads Floor Links Before After Log Cap Visit Run.
pose proof Tables as(hp & old & fresh & warm & Ptr & Al & Limit & BsTx & TxFence & Fence & Msg & First & Block & Ts & _).
destruct(commit_jset_operands en s tx (proj1 Map)Visit Ts)as(tab & key & value & _ & Field & T & K & V).
destruct(returning_jset_writer_frame jset s s t hp log tab key value ret
(path_mapped _ _ _ _ Map Visit)Ptr Limit ltac:(pose proof(w2n_lt hp);lia)Log Cap T K V (reached_root _ _)Run)
as(z & last & rv & stop & count & At & Eval & End & _ & Tab & Key & Value & Align & Span & _ &
Names & Domain & Byte & Write).
assert(Stop:heap_ptr_at z stop)by(unfold heap_ptr_at;rewrite Names,!FLOOKUP_UPDATE;reflexivity).
assert(Layout:R z /\read_indexes z bs tx).
{ apply(runtime_journal_keeps_read_indexes s z bs pl rows n bo arr tx log builder msg fence first
hp stop Tables Reads Ptr Stop Align Span Before After);try assumption.
- rewrite Names,!FLOOKUP_UPDATE;reflexivity.
- rewrite Names,!FLOOKUP_UPDATE;reflexivity.
- intros addr Low Away;exact(Write addr(or_introl Low)Away). }
assert(Own:message_table_regions bs pl rows n bo arr tx log builder fence first log journal_bytes).
{ left;left;unfold withdrawal_block_regions;right;right;right;left;right;split;reflexivity. }
destruct(old_owned_region_keeps_transaction_fields s z bs pl rows n bo arr tx log builder msg fence first
hp stop log journal_bytes Tables Ptr Stop (proj1 Span)Own After Domain Byte
(fun addr Low Away=>Write addr(or_introl Low)ltac:(lia)))as(Cells & RowFrame).
assert(Slot:gas_cell z tx 16=Word tab)by(rewrite Cells by(lia);exact Field).
pose proof(path_mapped _ _ _ _(path_mapped _ _ _ _ Map Visit)At)as MapZ.
assert(Prefix:iterator_directory_step s z tx).
{ intros h top outer src H Q Dir.
unfold heap_ptr_at in H,Q;rewrite Ptr in H;rewrite Stop in Q;injection H as <-;injection Q as <-.
pose proof Dir as(_ & (_ & Field0) & Row & _).
assert(O:List.In outer_row tx_rows)by(right;right;right;left;reflexivity).
assert(L:w2n log+journal_bytes<=w2n(table_address outer))
by (pose proof(Floor outer_row _ O Field0);lia).
refine(count_iterator_directory_frame s z tx (conj Domain(conj Byte _)) _ _ hp stop outer src Ptr Stop Dir).
- split;[apply Cells;lia|].
intros h1 r Ready F0 b len a Part W.
rewrite Field0 in F0;injection F0 as E.
pose proof(reusable_address_unique s hp h1 outer r (proj1 Row) Ready E)as Id;subst r.
pose proof(row_segments_below s hp outer b len Row Part).
pose proof(journal_before_linked_row s hp log outer Row L log journal_bytes b len(conj eq_refl eq_refl)Part).
apply Write;unfold contained_word in W;unfold segment_apart in *;[left;lia|lia].
- rewrite Names,!FLOOKUP_UPDATE;exact Ts.
- intros p q P0 Q0;unfold heap_ptr_at in P0,Q0;rewrite Ptr in P0;rewrite Stop in Q0;injection P0 as <-;injection Q0 as <-;exact(proj1 Span). }
refine(iterator_chain s z t tx stop Stop Prefix _).
destruct(setter_layout_globals z last stop rv MapZ Stop Align (proj2 Span) Eval)as(_ & hi & H & _).
refine(iterator_chain z last t tx hi H _ (iterator_data last t tx (f_equal (@memory_globals F) End)
(f_equal (@memaddrs 64 F) End)(f_equal (@be 64 F) End))).
exact(iterator_peer_set z last bs pl rows n bo arr tx log builder msg fence first account_row tab key value rv
(proj1 Layout) ltac:(right;left;reflexivity) ltac:(discriminate) Slot MapZ Tab Key Value Eval).
Qed.
End Qz383e.

Module Qz383f.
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
Import Qz3823 Qz383e Qz383d Qz3834 Qz182f Qz233a Qz2623 Qz1e67 Qz2f53 Qz3831.
Import Qz4f5 Qz225f Qz2260 Qz220a Qzd4 Qz3 Qz1eaf Qz1 Qzd52 Qz18 Qzdf7 Qz2ac Qz12a3 Qz81 Qz129a Qz54 Qz55 Qz64f Qz1eb5 Qz1eb4 Qze97 Qz152e Qz5 Qzc08 Qz8f2 Qz6ac Qz6a5 Qz159 Qz129f Qz129d Qz8c5 Qz1e69.
Import Qz225b Qz220e Qz225d Qz225c Qz225e.
Import ReceiptHistoryRelocationStep ReceiptHistoryCoveredDestroy Qz32aa.
Open Scope N_scope.

Local Abbreviation commit := (function_body guestFn_modify_state_commit).
Local Abbreviation clear_storage := (function_body guestFn_destroy_storage).
Local Abbreviation jset := (function_body guestFn_jset).

Local Definition commit_writer f:=bool_decide(f=strlit "jset")||bool_decide(f=strlit "destroy_storage").
Local Example commit_writer_decls:
FLOOKUP guest_table(strlit "jset")=Some(
[(strlit "t",One);(strlit "key",One);(strlit "value",One)],(jset,One)) /\
FLOOKUP guest_table(strlit "destroy_storage")=Some([(strlit "addr",One)],(clear_storage,One)).
Proof. vm_compute;split;reflexivity. Qed.

Local Opaque evaluate guest_table arithmetic_reader.


Import Qz233a Qz2623 Qz3831.


Theorem count_iterator_commit (en t:state 64 HostMemory.HostMemory)
bs pl rows n bo arr tx log builder msg fence first ret:
let R:=fun st=>runtime_message_tables st bs pl rows n bo arr tx log builder msg fence first in
mapped en ->R en ->read_indexes en bs tx ->transaction_fields_after_record en tx ->
(forall spec,List.In spec tx_rows ->linked_transaction_field en tx spec) ->
storage_key_order bs tx ->FLOOKUP(globals en)sk_key=Some(ValWord(block_key_address bs)) ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->
FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) ->
forall ca,has_word en(strlit "addr")ca ->count_address en bs tx msg fence first ca ->
evaluate(commit,en)=(Some(panSem.Return ret),t) ->
iterator_directory_step en t tx.
Proof.
intros R Map Ready Reads Floor Links Order Key Before After Log Cap ca Addr Res Run.
pose proof(proj1 Map)as Code.
set(P:=fun st=>R st /\read_indexes st bs tx /\transaction_fields_after_record st tx /\
(forall spec,List.In spec tx_rows ->linked_transaction_field st tx spec) /\
count_address st bs tx msg fence first ca /\iterator_directory_step en st tx).
assert(Same:forall u v,memory_globals v=memory_globals u ->memaddrs v=memaddrs u ->be v=be u ->P u ->P v).
{ intros u v Data Dom Byte (Tables & Indexes & Ordered & Linked & Live & Cov).
refine(conj (runtime_message_tables_same_data u v bs pl rows n bo arr tx log builder msg fence first Data Dom Byte Tables)
(conj (read_indexes_data u v bs tx Indexes(f_equal snd Data)Dom Byte(f_equal fst Data))
(conj _ (conj _ (conj _ _))))).
- apply(transaction_field_floor_frame u v tx Ordered);intros spec _.
exact(f_equal(fun m=>m(tx+n2w(record_offset spec))%w)(f_equal fst Data)).
- intros spec Member;exact(linked_transaction_field_data u v tx spec Data Dom Byte(Linked spec Member)).
- destruct Live as[L|Q];[now left|right].
refine(reserved_address_key_keep u v _ _ _ _ _ _ _ Q).
intros X RX;exact(proj1(history_relocation_data log u v bs tx msg fence first Data Dom Byte X RX)).
- destruct Tables as(hp & _ & _ & _ & H & _).
exact(iterator_chain en u v tx hp H Cov(iterator_data u v tx Data Dom Byte)). }
assert(Writers:returning_frame_calls commit en P commit_writer).
{ intros f vs body ls rt Check Lookup u v value Visit Eval Inv.
destruct(Same (state_frame u)u eq_refl eq_refl eq_refl Inv)as(Tables & Indexes & Ordered & Linked & Live & Cov).
pose proof(transfer_table_bindings_at_reached en u commit body (or_introl eq_refl)Code Visit)as Bind.
assert(J:FLOOKUP(globals u)(strlit "journal")=Some(ValWord log))
by(rewrite Bind;[exact Log|cbn[transfer_table_bindings List.map List.In];tauto]).
assert(C:FLOOKUP(globals u)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)))
by(rewrite Bind;[exact Cap|cbn[transfer_table_bindings List.map List.In];tauto]).
pose proof Tables as(hp & _ & _ & _ & Ptr & _).
unfold commit_writer in Check;apply orb_true_iff in Check as[Write|Destroy].
- apply bool_decide_spec in Write;subst f;unfold lookup_code in Lookup;rewrite(proj1 commit_writer_decls)in Lookup.
destruct(_ && _)%bool in Lookup;[injection Lookup as <- _ _|discriminate Lookup].
apply(Same v (state_frame v)eq_refl eq_refl eq_refl).
assert(Dir:iterator_directory_step en v tx).
{ exact(iterator_chain en u v tx hp Ptr Cov
(count_iterator_jset en u v bs pl rows n bo arr tx log builder msg fence first value
Map Tables Indexes Ordered Linked Before After J C Visit Eval)). }
destruct Live as[Sep|AtKey].
+ assert(Keys:count_set_keys en tx).
{ intros u0 z hp0 row key Visit0 Arg _ _ _ _ _ Width Lower.
pose proof(modify_state_commit_journal_key en u0 ca (proj1 Map) Addr Visit0)as Exact.
change(FLOOKUP(locals u0)(strlit "key")=Some(ValWord ca))in Exact.
assert(key=ca)by(unfold has_word in Arg;rewrite Exact in Arg;now injection Arg).
destruct Order as(Lo & Hi);subst key;left;rewrite Width;destruct Sep as[Small|High];[left;left;lia|right;exact High]. }
destruct(returning_indexed_commit_jset_keeps_fields_and_message en u v bs pl rows n bo arr tx log builder msg fence first value
Map Tables Indexes Ordered Linked Before After J C Visit (fun z h row key=>Keys u z h row key Visit)Eval)
as(A & B & L & N & _).
exact(conj A(conj B(conj L(conj N(conj(or_introl Sep)Dir))))).
+ destruct(reserved_address_jset en u v bs pl rows n bo arr tx log builder msg fence first value ca
Map Tables Indexes Ordered Linked Before After J C Visit Addr AtKey Eval)
as(A & B & L & N & Keep & _).
exact(conj A(conj B(conj L(conj N(conj(or_intror(reserved_address_key_keep u v _ _ _ _ _ _ Keep AtKey))Dir))))).
- apply bool_decide_spec in Destroy;subst f;unfold lookup_code in Lookup;rewrite(proj2 commit_writer_decls)in Lookup.
destruct(_ && _)%bool in Lookup;[injection Lookup as <- _ _|discriminate Lookup].
assert(K:FLOOKUP(globals u)sk_key=Some(ValWord(block_key_address bs)))
by(rewrite Bind;[exact Key|cbn[sk_key transfer_table_bindings List.map List.In];tauto]).
destruct(returning_indexed_storage_clear_with_message u v bs pl rows n bo arr tx log builder msg fence first value
(path_mapped _ _ _ _ Map Visit)Tables Indexes Ordered Linked Order K Before After J C Eval)
as(New & NewIndexes & NewOrder & NewLinks & Keep & KeepMessage).
apply(Same v (state_frame v)eq_refl eq_refl eq_refl).
refine(conj New(conj NewIndexes(conj NewOrder(conj NewLinks(conj _ _))))).
+ destruct Live as[L|Q];[now left|right].
refine(reserved_address_key_keep u v _ _ _ _ _ _ _ Q).
intros X RX;exact(proj1(proj2(history_covered_destroy_storage u v bs pl rows n bo arr tx log builder msg fence first value
(path_mapped _ _ _ _ Map Visit)Tables Indexes Ordered Linked Order K Before After J C Eval)X RX)).
+ exact(iterator_chain en u v tx hp Ptr Cov
(count_iterator_destroy u v bs pl rows n bo arr tx log builder msg fence first value
(path_mapped _ _ _ _ Map Visit)Tables Indexes Ordered Linked Order K Before After J C Eval)). }
destruct(returning_indexed_commit_frame en t ret P Code Same Writers Run
(conj Ready(conj Reads(conj Floor(conj Links(conj Res(iterator_data en en tx eq_refl eq_refl eq_refl)))))))
as(_ & _ & _ & _ & _ & Cov);exact Cov.
Qed.
End Qz383f.

Module Qz3840.
Import Qz4f Qzd4 Qz159 Qz3834 Qz383a Qz383f Qz3823 Qz383d Qz2766 Qz383e.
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
Import Qz1c5b Qz1280 Qzd65 Qz1cfc Qz2221 Qz2a47 Qz182f Qz8b7 Qz3 Qz1 Qz1d01 Qz44f Qz23 Qz1299 Qz1296 Qz12bc Qz127e Qz18 Qz186f Qzdf7 Qz2ac Qz5d5 Qz81 Qz129a Qzf19 Qz54 Qz32cb Qz32cc Qze3 Qze97 Qzf0d Qz5 Qz1e Qz8f2 Qz173 Qz1c58.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import Qz4f5 Qz225f Qz2260 Qz220a Qzd4 Qz3 Qz1eaf Qz1 Qzd52 Qz18 Qzdf7 Qz2ac Qz12a3 Qz81 Qz129a Qz54 Qz55 Qz64f Qz1eb5 Qz1eb4 Qze97 Qz152e Qz5 Qzc08 Qz8f2 Qz6ac Qz6a5 Qz159 Qz129f Qz129d Qz8c5 Qz1e69.
Import Qz225b Qz220e Qz225d Qz225c Qz225e.
Import ReceiptHistoryRelocationStep ReceiptHistoryCoveredDestroy Qz32aa.
Open Scope N_scope.

Local Abbreviation commit := (function_body guestFn_modify_state_commit).
Local Abbreviation clear_storage := (function_body guestFn_destroy_storage).
Local Abbreviation jset := (function_body guestFn_jset).

Import Qz382a Qz32ad Qz12ab Qz1659 Qz670 Qz8b8.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation lookup:=(function_body guestFn_get_account).

Import Qz3832 Qz1e67 Qz233a Qz3152 Qz2f53 Qz1ebf.



Definition count_live {F} tx outer src(s:state 64 F):=
exists hp,heap_ptr_at s hp /\w2n hp<=w2n heap_limit /\w2n tx+72<=w2n hp /\
storage_iterator_directory s tx hp outer src.

Lemma count_live_data {F}(s t:state 64 F)tx outer src:
memory_globals t=memory_globals s ->memaddrs t=memaddrs s ->be t=be s ->
count_live tx outer src s ->count_live tx outer src t.
Proof.
intros D M B(hp & H & Hi & Fit & Dir).
assert(T:heap_ptr_at t hp)by(unfold heap_ptr_at;rewrite(f_equal snd D:globals t=globals s);exact H).
exists hp;exact(conj T(conj Hi(conj Fit(iterator_data s t tx D M B hp hp outer src H T Dir)))).
Qed.

Lemma count_live_frame {F}(s t:state 64 F)tx outer src:state_frame t=state_frame s ->
count_live tx outer src s ->count_live tx outer src t.
Proof.
intro E;exact(count_live_data s t tx outer src(f_equal (@memory_globals F) E)
(f_equal (@memaddrs 64 F) E)(f_equal (@be 64 F) E)).
Qed.
Theorem count_helper_live input ctxt s0 k lower (s t:S) body ret bs pl rows n bo arr:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
mapped s ->(body=lookup ->reached Qz1e.entry_call start lookup s) ->
List.In body [clear_storage;lookup;commit] ->evaluate(body,s)=(Some(panSem.Return ret),t) ->
lower<=clock t ->count_helper s body bs pl rows n bo arr ->
forall tx outer src,count_live tx outer src s ->count_live tx outer src t.
Proof.
intros D start U P Ms Origin Kind Run Time Work tx0 outer src (hp & H & Hi & Fit & Dir).
destruct(count_helper_exit input ctxt s0 k lower s t body ret bs pl rows n bo arr
D U P Ms Origin Kind Run Time Work)as(tx1 & j & b & m & f & a & Tables & _ & _ & Step).
destruct(Step (message_table_regions bs pl rows n bo arr tx1 j (BuilderKeyBuffer b) f a) Tables)
as((top & os & fs & ws & T & _ & Max & _ & Bound & Fence & Msg & First & _) & _).
pose proof Tables as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Name & _).
pose proof(proj1 Dir)as Ts;rewrite Ts in Name;injection Name as <-.
exists top;split;[exact T|split;[exact Max|split;[lia|]]].
destruct Work as(tx & log & buf & msg & fence & first & (RM & Reads & Fields & Links) & Order & Key & Front &
Before & After & LogBo & KeyBo & Log & Cap & Supported & Query).
pose proof RM as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Nm & _).
rewrite Ts in Nm;injection Nm as <-.
set(builder:=BuilderKeyBuffer buf).
enough(Advance:iterator_directory_step s t tx0)by exact(Advance hp top outer src H T Dir).
destruct Kind as[<-|[<-|[<-|[]]]].
- exact(count_iterator_destroy s t bs pl rows n bo arr tx0 log builder msg fence first ret
Ms RM Reads Fields Links Order Key Before After Log Cap Run).
- destruct(Query eq_refl)as(addr & Addr & Lookup).
refine(count_iterator_getter input ctxt s0 k s t ret lower bs pl rows n bo arr tx0 log builder msg fence first
D (Origin eq_refl) U P Run Time Front addr _ Addr (conj RM Reads)).
destruct Lookup as[L|R];[now left|right;exact(reserved_address_key_reads s bs tx0 msg fence first addr R Reads)].
- destruct(Supported eq_refl)as(addr & Addr & OK).
exact(count_iterator_commit s t bs pl rows n bo arr tx0 log builder msg fence first ret
Ms RM Reads Fields Links Order Key Before After Log Cap addr Addr OK Run).
Qed.
End Qz3840.

Module Qz3841.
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
Import Qz1c6 Qz3 Qzdd1 Qz1 Qz10a4 Qz15f2 Qz4a Qz51 Qz378 Qz18 Qz2ac Qze1 Qz81 Qz54 Qzbfc Qz679 Qz5 Qz74 Qz159 Qz173 Qz4f.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation clear_body:=(function_body guestFn_clear_account_preserving_balance).

Import Qzc08 Qz15f3 Qz3840 Qz3823 Qz11ab Qzed2 Qz2766 Qzd4 Qz670 Qz26fa Qz2763.
Local Abbreviation credit_body:=(function_body guestFn_create_ether).
Local Abbreviation lookup_body:=(function_body guestFn_get_account).
Local Abbreviation commit_body:=(function_body guestFn_modify_state_commit).

Lemma count_live_older {F}(s t:state 64 F)tx outer src hp top:
count_live tx outer src s ->heap_ptr_at s hp ->heap_ptr_at t top ->
w2n hp<=w2n top<=w2n heap_limit ->
FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") ->
memaddrs t=memaddrs s ->be t=be s ->
(forall a,w2n a+8<=w2n hp ->memory t a=memory s a) ->
count_live tx outer src t.
Proof.
intros(h & P & Hi & Fit & Dir)H T (Le & Cap) G D B W.
unfold heap_ptr_at in H,P;rewrite H in P;injection P as <-.
pose proof Dir as(Ts & (_ & Field) & Row & _).
exists top;split;[exact T|split;[exact Cap|split;[lia|]]].
refine(count_iterator_directory_frame s t tx (conj D(conj B _)) (eq_trans G Ts) _ hp top outer src H T Dir).
- split.
+ unfold gas_cell;apply W;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
+ intros h1 r Ready F0 b len a Part C;rewrite Field in F0;injection F0 as E.
pose proof(reusable_address_unique s hp h1 outer r (proj1 Row) Ready E)as Id;subst r.
pose proof(row_segments_below s hp outer b len Row Part).
apply W;unfold contained_word in C;lia.
- intros p q A Z;unfold heap_ptr_at in A,Z,T;rewrite H in A;rewrite T in Z;injection A as <-;injection Z as <-;exact Le.
Qed.

Section Live.
Context {F}(root:prog 64)(start:state 64 F)(tx:word 64)(outer:table_instance)(src:list table_instance).
Local Abbreviation L:=(count_live tx outer src).
Hypothesis M:mapped start.
Hypothesis Lookup:returning_account_leaf root start lookup_body L L.
Hypothesis Commit:returning_account_leaf root start commit_body L L.

Lemma commit_balance_live mid post rv:
reached root start commit_balance mid ->L mid ->
evaluate(commit_balance,mid)=(Some(panSem.Return rv),post) ->L post.
Proof.
intros At Ready After.
set(args:=[Var Local(strlit "addr");Var Local(strlit "a")]:list(exp 64)).
destruct(returning_sequence (Call(Some(None,None))(strlit "modify_state_commit")args)(panLang.Return(Const(n2w 0))) mid post rv eq_refl After)as(u & Invoke & Ret).
destruct(returning_local_call mid u None(strlit "modify_state_commit")args Invoke)as(body & ps & sh & v & last & Entry & CallRun & Frame & _).
assert(AtCall:reached root start (Call(Some(None,None))(strlit "modify_state_commit")args)mid)by(eapply reached_child;[exact At|apply seq_left_run]).
assert(Child:reached root start body(set_locals ps(dec_clock mid)))by(eapply reached_child;[exact AtCall|eapply called_run;exact Entry]).
destruct Entry as(xs & _ & D & _).
assert(Fn2:FLOOKUP guest_table(strlit "modify_state_commit")=Some([(strlit "addr",One);(strlit "a",One)],(commit_body,One)))by(vm_compute;reflexivity).
pose proof(mapped_body mid _ _ _ _ _ _ _ _ (path_code _ _ (proj1 M) _ _ At) Fn2 D)as ->.
pose proof(Commit _ _ _ Child CallRun (count_live_frame mid (set_locals ps(dec_clock mid)) _ _ _ eq_refl Ready))as Kept.
rewrite evaluate_eqn in Ret;cbn [evaluate_body eval]in Ret;injection Ret as _ <-.
exact(count_live_frame last (empty_locals u) _ _ _ Frame Kept).
Qed.

Theorem count_credit_live:returning_account_leaf root start credit_body L L.
Proof.
intros s t rv Site Run Input;pose proof(path_mapped _ _ _ _ M Site)as Ms.
destruct(binding_returns_with_clock _ _ _ _ _ _ _ _ _ _ Site Run)as(vs & pc & ls & rt & ret & z & fin & A & Lk & Enter & Look & Next & Rest & End & Cfin).
assert(Fn:FLOOKUP guest_table(strlit "get_account")=Some([(strlit "addr",One)],(lookup_body,One)))by(vm_compute;reflexivity).
pose proof(mapped_body s _ _ _ _ _ _ _ _(proj1 Ms)Fn Lk)as ->.
pose proof(Lookup _ _ _ Enter Look (count_live_frame s (set_locals ls(dec_clock s)) _ _ _ eq_refl Input))as Live.
pose proof Live as(hp & H & Hi & _).
lazymatch type of Rest with evaluate(_,?st)=_=>set(b:=st)in * end.
destruct(account_update_before_commit _ start b fin hp rv M Next H Hi Rest)as(mid & post & At & After & Finish & _ & (G & W) & Range & Dom & Byte).
assert(Ready:L mid).
{ refine(count_live_older b mid tx outer src hp (heap_next hp(n2w 56)) (count_live_frame z b _ _ _ eq_refl Live) H _ ltac:(lia) _ Dom Byte W).
- unfold heap_ptr_at;rewrite G,FLOOKUP_UPDATE;reflexivity.
- rewrite G,FLOOKUP_UPDATE;reflexivity. }
exact(count_live_frame fin t _ _ _ End (count_live_frame post fin _ _ _ Finish(commit_balance_live mid post rv At Ready After))).
Qed.
End Live.
End Qz3841.

Module Qz3842.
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
Import Qz1c6 Qz3 Qzdd1 Qz1 Qz10a4 Qz15f2 Qz4a Qz51 Qz378 Qz18 Qz2ac Qze1 Qz81 Qz54 Qzbfc Qz679 Qz5 Qz74 Qz159 Qz173 Qz4f.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation clear_body:=(function_body guestFn_clear_account_preserving_balance).

Import Qzc08 Qz15f3 Qz3840 Qz3823 Qz11ab Qzed2 Qz2766 Qzd4 Qz670 Qz26fa Qz2763.
Local Abbreviation credit_body:=(function_body guestFn_create_ether).
Local Abbreviation lookup_body:=(function_body guestFn_get_account).
Local Abbreviation commit_body:=(function_body guestFn_modify_state_commit).

Import Qz3841.

Lemma account_field_older {F}(s t:state 64 F)hp off value:
mapped s ->has_word s(strlit "a")hp ->w2n hp+off<dimword 64 ->
evaluate(Store(increment(strlit "a")(n2w off))value,s)=(None,t) ->
globals t=globals s /\has_word t(strlit "a")hp /\
forall a,w2n a+8<=w2n hp ->memory t a=memory s a.
Proof.
intros M A Room E;destruct(store_keeps_bindings _ _ _ _ E)as(L & G).
split;[exact G|split;[unfold has_word;rewrite L;exact A|]].
intros x Cell;refine(store_above s t _ _ _ (w2n hp) M (increment_eval _ _ _ _ A) _ E x ltac:(lia)).
rewrite frame_slot_offset by exact Room;lia.
Qed.
Section Live.
Context {F}(root:prog 64)(start:state 64 F)(tx:word 64)(outer:table_instance)(src:list table_instance).
Local Abbreviation L:=(count_live tx outer src).
Hypothesis M:mapped start.
Hypothesis Lookup:returning_account_leaf root start lookup_body L L.
Hypothesis Commit:returning_account_leaf root start commit_body L L.

Hypothesis Destroy:returning_account_leaf root start (function_body guestFn_destroy_storage) L L.
Theorem count_clear_live:returning_account_leaf root start clear_body L L.
Proof.
intros s t rv Site Run Live;pose proof(path_mapped _ _ _ _ M Site)as Ms.
set(args:=[Var Local(strlit "addr")]:list(exp 64)).
destruct(returning_sequence (Call(Some(None,None))(strlit "destroy_storage")args) clear_after_destroy s t rv eq_refl Run)as(u & Invoke & Tail).
destruct(returning_local_call s u None(strlit "destroy_storage")args Invoke)as(body & ps & sh & v & last & Entry & CallRun & Frame & _).
assert(AtCall:reached root start (Call(Some(None,None))(strlit "destroy_storage")args)s)by(eapply reached_child;[exact Site|apply seq_left_run]).
assert(Child:reached root start body(set_locals ps(dec_clock s)))by(eapply reached_child;[exact AtCall|eapply called_run;exact Entry]).
destruct Entry as(xs & _ & D & _).
assert(Fn:FLOOKUP guest_table(strlit "destroy_storage")=Some([(strlit "addr",One)],(function_body guestFn_destroy_storage,One)))by(vm_compute;reflexivity).
pose proof(mapped_body s _ _ _ _ _ _ _ _ (proj1 Ms) Fn D)as ->.
pose proof(Destroy _ _ _ Child CallRun(count_live_frame s (set_locals ps(dec_clock s)) _ _ _ eq_refl Live))as La.
pose proof(count_live_frame last u _ _ _ Frame La)as Lu.
assert(AtU:reached root start clear_after_destroy u)by(eapply reached_child;[exact Site|apply seq_right_run;exact Invoke]).
destruct(binding_returns_with_clock _ _ _ _ _ _ _ _ _ _ AtU Tail)as(vs & pc & ls & rt & ret & z & fin & A & Lk & Enter & Look & Next & Rest & End & _).
assert(Fn2:FLOOKUP guest_table(strlit "get_account")=Some([(strlit "addr",One)],(function_body guestFn_get_account,One)))by(vm_compute;reflexivity).
pose proof(mapped_body u _ _ _ _ _ _ _ _ (path_code _ _ (proj1 M) _ _ AtU) Fn2 Lk)as ->.
pose proof(Lookup _ _ _ Enter Look(count_live_frame u (set_locals ls(dec_clock u)) _ _ _ eq_refl Lu))as Lz.
pose proof Lz as(hp & H & Hi & _).
lazymatch type of Rest with evaluate(_,?st)=_=>set(b:=st)in * end.
destruct(returning_sequence account_copy_call clear_first_store b fin rv eq_refl Rest)as(c & Copy & Writes).
pose proof(path_mapped _ _ _ _ M Next)as Mb.
destruct(fresh_account_copy_call b c hp Mb H Hi Copy)as(Ac & Range & (G & W)).
assert(AtC:reached root start clear_first_store c)by(eapply reached_child;[exact Next|apply seq_right_run;exact Copy]).
destruct(returning_sequence (Store(increment(strlit "a")(n2w 0))(Const(n2w 0))) clear_last_store c fin rv eq_refl Writes)as(d & Zero & More).
pose proof(w2n_lt(heap_next hp(n2w 56)))as Limit.
destruct(account_field_older c d hp 0 _ (path_mapped _ _ _ _ M AtC) Ac ltac:(lia) Zero)as(Gd & Ad & Wd).
assert(AtD:reached root start clear_last_store d)by(eapply reached_child;[exact AtC|apply seq_right_run;exact Zero]).
destruct(returning_sequence (Store(increment(strlit "a")(n2w 48))(Var Global(strlit "empty_code_hash"))) commit_balance d fin rv eq_refl More)as(mid & Hash & After).
destruct(account_field_older d mid hp 48 _ (path_mapped _ _ _ _ M AtD) Ad ltac:(lia) Hash)as(Gm & _ & Wm).
assert(At:reached root start commit_balance mid)by(eapply reached_child;[exact AtD|apply seq_right_run;exact Hash]).
destruct(evaluate_invariants _ _ _ _ Copy)as(Dc & _ & Bc & _).
destruct(evaluate_invariants _ _ _ _ Zero)as(Dd & _ & Bd & _).
destruct(evaluate_invariants _ _ _ _ Hash)as(Dm & _ & Bm & _).
assert(Ready:L mid).
{ refine(count_live_older b mid tx outer src hp (heap_next hp(n2w 56))
(count_live_frame z b _ _ _ eq_refl Lz) H _ ltac:(lia) _ (eq_trans Dm(eq_trans Dd Dc)) (eq_trans Bm(eq_trans Bd Bc)) _).
- unfold heap_ptr_at;rewrite Gm,Gd,G,FLOOKUP_UPDATE;reflexivity.
- rewrite Gm,Gd,G,FLOOKUP_UPDATE;reflexivity.
- intros x B;exact(eq_trans(Wm x B)(eq_trans(Wd x B)(W x B))). }
exact(count_live_frame fin t _ _ _ End
(commit_balance_live root start tx outer src M Commit mid fin rv At Ready After)).
Qed.
End Live.
End Qz3842.

Module Qz3843.
Import Qz31e.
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
Import Qz1c6 Qz3 Qzdd1 Qz10a4 Qz378 Qz18 Qz2ac Qze1 Qz81 Qz54 Qzbfc Qz679 Qz5 Qz159 Qz173 Qz4f.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation credit_body:=(function_body guestFn_create_ether).
Local Abbreviation lookup_body:=(function_body guestFn_get_account).
Local Abbreviation commit_body:=(function_body guestFn_modify_state_commit).

Import HostMemory.
Import Qz15f2 Qz3300 Qz3220 Qz32ff Qz109e Qzd50 Qz8cb Qzd57 Qz1393 Qz5.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).


Import Qz3301 Qz365a Qz164f Qzfe6 Qz479 Qz477 Qz615.

Import Qz15f3 Qz3829 Qz3827 Qz8b8 Qz36fb Qz44f Qzf0d Qzd65 Qze97 Qz8b7 Qz107e Qz8f2 Qzd52 Qz670 Qz4a.
Import Parameters.


Import Qz3840 Qz3842 Qz3841 Qz3505 Qz3823 Qz64f Qz64e Qz67 Qz4f5 Qz55 Qz82 Qz2766.
Local Abbreviation clear_body:=(function_body guestFn_clear_account_preserving_balance).

Definition listed_leaf (leaf:prog 64->bool) root (p:prog 64):=
leaf p && bool_decide(List.In p(invariant_sites leaf root)).
Lemma listed_control leaf root allow p:
checked_frame_control leaf allow p=true ->
(forall q,List.In q(invariant_sites leaf p) ->List.In q(invariant_sites leaf root)) ->
checked_frame_control (listed_leaf leaf root) allow p=true.
Proof.
induction p;cbn[checked_frame_control invariant_sites];intros Check Sub;
lazymatch type of Check with context[if leaf ?q then _ else _] =>
unfold listed_leaf at 1;destruct(leaf q)eqn:L;
[assert(H:bool_decide(List.In q(invariant_sites leaf root))=true)
by(apply bool_decide_spec;apply Sub;left;reflexivity);rewrite H;reflexivity|]
end;cbn[andb];try exact Check;try discriminate Check.
all:try solve[apply IHp;assumption].
all:apply Bool.andb_true_iff in Check as[A B];apply Bool.andb_true_iff;split.
all:try assumption.
all:try solve[apply IHp;[assumption|intros;apply Sub;right;assumption]].
all:first[apply IHp1;[exact A|intros;apply Sub;apply in_or_app;left;assumption]
|apply IHp2;[exact B|intros;apply Sub;apply in_or_app;right;assumption]].
Qed.
Definition directory_leaf:=listed_leaf receipt_leaf receipt_prefix.
Local Example receipt_normal_checked:
checked_frame_control directory_leaf receipt_callee receipt_prefix=true.
Proof. apply listed_control;[vm_compute;reflexivity|auto]. Qed.

Lemma receipt_division_normal (s t:S)ret:
code s=guest_table ->
evaluate(function_body guestFn_udiv_small5,s)=(Some(panSem.Return ret),t) ->
memory_globals t=memory_globals s.
Proof.
intros C E;pose proof E as Run.
destruct(returned_bind_state _ _ _ _ _ _ _ _ E)as(vs & pc & ls & rt & v & z & last & Args & L & _).
cbn [extra.OPT_MMAP eval]in Args.
destruct(FLOOKUP(locals s)(strlit "x"))as[x|]eqn:X;[|discriminate].
injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "udiv")=Some([(strlit "a",One);(strlit "b",One)],(function_body guestFn_udiv,One)))by(vm_compute;reflexivity).
rewrite C in L.
unfold lookup_code in L.
rewrite Fn in L.
destruct(_ && _)%bool eqn:A in L;[clear L|discriminate L].
apply Bool.andb_true_iff in A as[_ Shape];apply bool_decide_spec in Shape.
inversion Shape as[|a b xs ys Eq Tail];subst a b xs ys.
destruct x as[[w]|fs|name fs];[exact(division_data s t w ret C X Run)|discriminate Eq|discriminate Eq].
Qed.

Definition directory_leafs (caller:S) tx outer src :=
forall body,List.In body [function_body guestFn_destroy_storage;lookup_body;commit_body] ->
returning_account_leaf receipt_prefix caller body (count_live tx outer src)(count_live tx outer src).

Definition directory_writes (caller:S) tx outer src:=
let L:=count_live tx outer src in
(forall p,List.In p(invariant_sites receipt_leaf receipt_prefix) ->receipt_store p=true ->normal_frame receipt_prefix caller L p) /\
returning_frame_calls receipt_prefix caller L
(fun f=>existsb(fun k=>bool_decide(f=k))(map strlit ["lst_new";"encode_receipt";"lst_push"])).

Theorem count_directory_walk (caller cut:S) tx outer src:
mapped caller ->evaluate(receipt_prefix,caller)=(None,cut) ->
directory_leafs caller tx outer src ->directory_writes caller tx outer src ->
count_live tx outer src caller ->count_live tx outer src cut.
Proof.
intros M Run Steps (Stores & Others) Init.
set(P:=count_live tx outer src (F:=HostMemory.HostMemory)).
assert(Calls:returning_frame_calls receipt_prefix caller P receipt_callee).
{ intros f vs body ls rt Check Lookup u v value Visit Eval Inv.
pose proof(path_code _ _ (proj1 M)_ _ Visit)as Cu.
pose proof(count_live_frame (state_frame u) u _ _ _ eq_refl Inv)as I.
apply(count_live_frame v(state_frame v)_ _ _ eq_refl).
unfold receipt_callee in Check;repeat rewrite Bool.orb_true_iff in Check;destruct Check as[R|[D|W]].
- destruct(evaluate_invariants _ _ _ _ Eval)as(Dom & _ & Byte & _).
exact(count_live_data u v _ _ _ (receipt_read_env f R vs body ls rt Lookup u v _ Cu Eval)Dom Byte I).
- unfold receipt_division in D;apply bool_decide_spec in D;subst f.
assert(Fn:FLOOKUP guest_table(strlit "udiv_small5")=Some([(strlit "x",One)],(function_body guestFn_udiv_small5,One)))by(vm_compute;reflexivity).
unfold lookup_code in Lookup;rewrite Fn in Lookup;destruct(_ && _)%bool in Lookup;[injection Lookup as <- _ _|discriminate Lookup].
destruct(evaluate_invariants _ _ _ _ Eval)as(Dom & _ & Byte & _).
exact(count_live_data u v _ _ _ (receipt_division_normal u v value Cu Eval)Dom Byte I).
- destruct(decide(f=strlit "create_ether"))as[->|N].
+ assert(Fn:FLOOKUP guest_table(strlit "create_ether")=Some([(strlit "addr",One);(strlit "amount",Comb[One;One;One;One])],(credit_body,One)))by(vm_compute;reflexivity).
unfold lookup_code in Lookup;rewrite Fn in Lookup;destruct(_ && _)%bool in Lookup;[injection Lookup as <- _ _|discriminate Lookup].
exact(count_credit_live _ _ tx outer src M (Steps _ (or_intror(or_introl eq_refl)))
(Steps _ (or_intror(or_intror(or_introl eq_refl)))) u v value Visit Eval I).
+ destruct(decide(f=strlit "clear_account_preserving_balance"))as[->|K].
* assert(Fn:FLOOKUP guest_table(strlit "clear_account_preserving_balance")=Some([(strlit "addr",One)],(clear_body,One)))by(vm_compute;reflexivity).
unfold lookup_code in Lookup;rewrite Fn in Lookup;destruct(_ && _)%bool in Lookup;[injection Lookup as <- _ _|discriminate Lookup].
exact(count_clear_live _ _ tx outer src M (Steps _ (or_intror(or_introl eq_refl)))
(Steps _ (or_intror(or_intror(or_introl eq_refl))))(Steps _ (or_introl eq_refl)) u v value Visit Eval I).
* apply(count_live_frame (state_frame v)v _ _ _ eq_refl).
refine(Others f vs body ls rt _ Lookup u v value Visit Eval Inv).
unfold receipt_mutator,receipt_writers in W.
apply existsb_exists in W as(k & Mem & Eq);apply bool_decide_spec in Eq;subst k.
apply existsb_exists;exists f;split;[cbn[List.map List.In]in *;intuition congruence|apply bool_decide_spec;reflexivity]. }
assert(Leaf:forall p,directory_leaf p=true ->normal_frame receipt_prefix caller P p).
{ intros p Q;unfold directory_leaf,listed_leaf in Q;apply Bool.andb_true_iff in Q as(Q & Found).
apply bool_decide_spec in Found;unfold receipt_leaf in Q;destruct(receipt_store p)eqn:St in Q;[exact(Stores p Found St)|].
intros x y r Visit E _ I;change(arithmetic_read_only receipt_reader p=true)in Q.
destruct(evaluate_invariants _ _ _ _ E)as(D & _ & B & _).
exact(count_live_data (state_frame x)(state_frame y) _ _ _
(arithmetic_read_only_sound _ receipt_read_env p Q x y r(path_code _ _ (proj1 M)_ _ Visit) E)D B I). }
apply(count_live_frame (state_frame cut)cut _ _ _ eq_refl).
exact(checked_normal_frame_control receipt_prefix caller P(proj1 M)directory_leaf receipt_callee Calls Leaf
receipt_prefix receipt_normal_checked caller cut None(reached_root _ _) Run Logic.I
(count_live_frame caller (state_frame caller)_ _ _ eq_refl Init)).
Qed.
End Qz3843.

Module Qz3844.
Import Qz31e.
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
Import Qz1c6 Qz3 Qzdd1 Qz10a4 Qz378 Qz18 Qz2ac Qze1 Qz81 Qz54 Qzbfc Qz679 Qz5 Qz159 Qz173 Qz4f.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation credit_body:=(function_body guestFn_create_ether).
Local Abbreviation lookup_body:=(function_body guestFn_get_account).
Local Abbreviation commit_body:=(function_body guestFn_modify_state_commit).

Import HostMemory.
Import Qz15f2 Qz3300 Qz3220 Qz32ff Qz109e Qzd50 Qz8cb Qzd57 Qz1393 Qz5.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).


Import Qz3301 Qz365a Qz164f Qzfe6 Qz479 Qz477 Qz615.

Import Qz15f3 Qz3829 Qz3827 Qz8b8 Qz36fb Qz44f Qzf0d Qzd65 Qze97 Qz8b7 Qz107e Qz8f2 Qzd52 Qz670 Qz4a.
Import Parameters.


Import Qz3840 Qz3842 Qz3841 Qz3505 Qz3823 Qz64f Qz64e Qz67 Qz4f5 Qz55 Qz82 Qz2766.
Local Abbreviation clear_body:=(function_body guestFn_clear_account_preserving_balance).


Import Qz7c1 Qz18c1 Qz3843 Qz17a Qzfc9 Qzc08 Qzed2 Qz11ab Qzd4 Qz153c Qz2763 Qz17c Qzad2 Qz44f Qzc54 Qz319 Qz5be Qz318 Qz2db Qz160b Qz1608 Qz41a Qzfe7 Qz710.

Definition directory_word (tx:word 64) outer (a:word 64):=
a=(tx+n2w 32)%w \/exists b len,instance_segments outer b len /\contained_word b len a.

Lemma directory_word_range (s:S)tx outer src hp:
heap_ptr_at s hp ->count_live tx outer src s ->
w2n sponge_frontier<=w2n tx ->w2n tx+72<=w2n(table_address outer) ->
forall a,directory_word tx outer a ->w2n tx<=w2n a /\w2n a+8<=w2n hp.
Proof.
intros H (h & P & _ & Fit & _ & _ & Row & _) Low First a [->|(b & len & Seg & C)].
- unfold heap_ptr_at in H,P;rewrite H in P;injection P as <-;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
- unfold heap_ptr_at in H,P;rewrite H in P;injection P as <-.
pose proof(row_segments_below s hp outer b len Row Seg).
pose proof(earlier_region_apart s hp outer (n2w 0) (w2n tx) Row ltac:(change(w2n(n2w 0:word 64))with 0;lia)
(n2w 0) (w2n tx) b len (conj eq_refl eq_refl) Seg)as Apart.
unfold contained_word in C;unfold segment_apart in Apart;change(w2n(n2w 0:word 64))with 0 in Apart;lia.
Qed.

Lemma directory_word_step (s t:S)tx outer src hp top:
count_live tx outer src s ->heap_ptr_at s hp ->heap_ptr_at t top ->
w2n hp<=w2n top<=w2n heap_limit ->
FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") ->
memaddrs t=memaddrs s ->be t=be s ->
(forall a,directory_word tx outer a ->memory t a=memory s a) ->
count_live tx outer src t.
Proof.
intros(h & P & _ & Fit & Dir)H T (Le & Cap) G D B W.
unfold heap_ptr_at in H,P;rewrite H in P;injection P as <-.
pose proof Dir as(Ts & (_ & Field) & Row & _).
exists top;split;[exact T|split;[exact Cap|split;[lia|]]].
refine(count_iterator_directory_frame s t tx (conj D(conj B _)) (eq_trans G Ts) _ hp top outer src H T Dir).
- split;[apply W;left;reflexivity|].
intros h1 r Ready F0 b len a Part C;rewrite Field in F0;injection F0 as E.
pose proof(reusable_address_unique s hp h1 outer r (proj1 Row) Ready E)as Id;subst r.
apply W;right;exists b,len;auto.
- intros p q A Z;unfold heap_ptr_at in A,Z,T;rewrite H in A;rewrite T in Z;injection A as <-;injection Z as <-;exact Le.
Qed.

Definition directory_store_clear (caller:S) tx outer:=
forall a e s,List.In (panLang.Store a e)(invariant_sites receipt_leaf receipt_prefix) ->
reached receipt_prefix caller (panLang.Store a e)s ->
forall dst v,eval s a=Some(ValWord dst) ->eval s e=Some v ->
forall c,directory_word tx outer c ->misses_words c dst(flatten v).

Lemma directory_stores (caller:S) tx outer src:
directory_store_clear caller tx outer ->
forall p,List.In p(invariant_sites receipt_leaf receipt_prefix) ->receipt_store p=true ->normal_frame receipt_prefix caller (count_live tx outer src) p.
Proof.
intros Clear p Site Store s t r At E N I.
destruct p;try discriminate Store.
pose proof(count_live_frame (state_frame s) s _ _ _ eq_refl I)as Live.
pose proof Live as(h & H & Hi & _).
assert(Word:forall c,directory_word tx outer c ->memory t c=memory s c /\globals t=globals s).
{ intros c C;refine(Qzfc9.store_keeps s t _ _ _ c E _);intros dst v A V;exact(Clear _ _ s Site At dst v A V c C). }
pose proof(proj2(Word _ (or_introl eq_refl)))as G.
destruct(evaluate_invariants _ _ _ _ E)as(D & _ & B & _).
apply(count_live_frame t(state_frame t)_ _ _ eq_refl).
refine(directory_word_step s t tx outer src h h Live H _ ltac:(lia) _ D B (fun c C=>proj1(Word c C))).
- unfold heap_ptr_at;now rewrite G.
- now rewrite G.
Qed.

Local Example directory_allocators:forallb(fun p=>check_marks [] p && writes_other_heap p && excludes_site mem_init_mark after_memory_init p &&
keeps_key(strlit "ts")preserves_transaction_pointer p)
[function_body guestFn_lst_new;function_body guestFn_encode_receipt;function_body guestFn_lst_push]=true.
Proof. vm_compute;reflexivity. Qed.

Definition directory_push_header (caller:S)(tx:word 64):=
forall s,reached receipt_prefix caller (function_body guestFn_lst_push)s ->
exists l data n cap,
FLOOKUP(locals s)(strlit "l")=Some(ValWord l) /\
FLOOKUP(locals s)(strlit "esz")=Some(ValWord(n2w 8)) /\
gas_cell s l 0=panSem.Word data /\gas_cell s l 8=panSem.Word n /\gas_cell s l 16=panSem.Word cap /\
w2n l+24<=w2n tx /\w2n n<=w2n cap /\w2n cap<=w2n heap_limit.

Theorem directory_writes_from_ranges (caller:S) tx outer src:
mapped caller ->keccak_scratch_layout caller sponge_state_address sponge_pad_address sponge_frontier ->
w2n sponge_frontier<=w2n tx ->w2n tx+72<=w2n(table_address outer) ->
directory_store_clear caller tx outer ->directory_push_header caller tx ->
directory_writes caller tx outer src.
Proof.
intros M Scratch Low First Stores Header;split;[exact(directory_stores caller tx outer src Stores)|].
intros f vs body ls rt Check Lookup u v value Visit Eval Inv.
pose proof(path_mapped _ _ _ _ M Visit)as Mu.
pose proof(count_live_frame (state_frame u) u _ _ _ eq_refl Inv)as I.
pose proof I as(hp & H & Hi & _).
assert(Kind:List.In body[function_body guestFn_lst_new;function_body guestFn_encode_receipt;function_body guestFn_lst_push]).
{ apply existsb_exists in Check as(k & Mem & Eq);apply bool_decide_spec in Eq;subst k.
cbn[List.map List.In]in Mem;destruct Mem as[<-|[<-|[<-|[]]]].
- assert(Fn:FLOOKUP guest_table(strlit "lst_new")=Some([(strlit "esz",One);(strlit "cap",One)],(function_body guestFn_lst_new,One)))by(vm_compute;reflexivity).
unfold lookup_code in Lookup;rewrite Fn in Lookup;destruct(_ && _)%bool in Lookup;[injection Lookup as <- _ _|discriminate Lookup];left;reflexivity.
- assert(Fn:FLOOKUP guest_table(strlit "encode_receipt")=Some([(strlit "tx_type",One);(strlit "succeeded",One);(strlit "cumulative_gas",One);(strlit "logs",One)],(function_body guestFn_encode_receipt,Comb[One;One])))by(vm_compute;reflexivity).
unfold lookup_code in Lookup;rewrite Fn in Lookup;destruct(_ && _)%bool in Lookup;[injection Lookup as <- _ _|discriminate Lookup];right;left;reflexivity.
- assert(Fn:FLOOKUP guest_table(strlit "lst_push")=Some([(strlit "l",One);(strlit "esz",One)],(function_body guestFn_lst_push,One)))by(vm_compute;reflexivity).
unfold lookup_code in Lookup;rewrite Fn in Lookup;destruct(_ && _)%bool in Lookup;[injection Lookup as <- _ _|discriminate Lookup];right;right;left;reflexivity. }
pose proof directory_allocators as Safe;apply forallb_forall with(x:=body)in Safe;[|exact Kind].
repeat rewrite Bool.andb_true_iff in Safe;destruct Safe as(((Marks & Pure) & No) & Pres).
destruct(returning_marked_heap_floor body u v (w2n hp)value (proj1 Mu) Marks Pure No
(ex_intro _ hp(conj H(conj(N.le_refl _)Hi))) Eval)as(top & Pt & Le & Limit).
destruct(evaluate_invariants _ _ _ _ Eval)as(D & _ & B & _).
apply(count_live_frame v(state_frame v)_ _ _ eq_refl).
refine(directory_word_step u v tx outer src hp top I H Pt (conj Le Limit)
(run_keeps_key _ _ (proj1 message_transaction_pointer) (body,u)(proj1 Mu)Pres _ _ Eval) D B _).
intros a W;destruct(directory_word_range u tx outer src hp H I Low First a W)as(Lo & End).
destruct Kind as[<-|[<-|[<-|[]]]].
- exact(fresh_list_keeps_cell u v hp _ a Mu H Hi End Eval).
- exact(encoded_receipt_frame u v hp _ _ _ _ Mu H Hi (encoder_entry_layout caller M u Visit Scratch) Eval a ltac:(lia) End).
- destruct(Header u Visit)as(l & data & n & cap & L & Size & A & N & C & Bound & Count & Fit).
refine(lst_push_keep u v l (n2w 8)data n cap hp a value (proj1 Mu)L Size A N C _ Count _ H Hi End ltac:(right;lia) Eval).
+ pose proof(w2n_lt tx);lia.
+ change(w2n heap_limit)with 2952790016 in Fit;change(w2n(n2w 8:word 64))with 8.
change(dimword 64)with 18446744073709551616;lia.
Qed.
End Qz3844.

Module Qz3845.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qz111f Qz107e Qz114b Qz114a Qz1180 Qz1390 Qz1391 Qz10e3 Qzd57 Qzc65 Qzc70 Qz383 Qz81 Qz159 Qz4a Qz450 Qz31b Qz5d5 Qz54 Qz8de Qz51 Qz44f Qz18 Qz1e Qz5 Qz3 Qze1 Qz2ac Qz5f7 Qz4f Qz63 Qze78 Qz17c Qz6ac Qzd1f Qz3ab Qzce2 Qzc01 Qzcd7.
Open Scope N_scope.

Import Qz670 Qz8c Qzd4 Qz1393 Qz15ef Qz15f0.

Import Qz15f1 Qze6 Qzfed Qz1615 Qz1617 Qzfe6 Qz615.

Import Qz1619 Qzce2 Qzc01 Qzd50.
Import Qz1618 Qzc09 Qzc06 Qzc08 Qz10e1 Qz10e0 Qzd5d Qzd63 Qz6a5 Qzc0c Qz6aa Qz116d Qz107e.
Import Qz8f2 Qz161a Qz2e48 Qz1643 Qz161b.
Definition receipt_directory_witness {F}(s:state 64 F)(hp bs arr:word 64) cell directory parts records zones keybuf floor:=
catalog_directory s hp directory parts records zones /\
block_catalog_views s hp bs parts records zones /\
catalog_address_floor directory records zones floor /\w2n arr+128<=floor<=w2n hp /\
FLOOKUP(globals s)(strlit "bal_key_buf")=Some(ValWord keybuf) /\
w2n(block_key_address bs)+64<=w2n arr+128 /\
catalog_protected_region parts records zones bs 80 /\
catalog_protected_region parts records zones cell 8 /\
catalog_protected_region parts records zones keybuf 64 /\
catalog_protected_region parts records zones (block_key_address bs)52.
Theorem selected_directory_frame {F}(s t:state 64 F)bo arr pl rows n bs cell hp top directory parts records zones keybuf floor:
mapped s ->heap_ptr_at s hp ->heap_ptr_at t top ->w2n hp<=w2n top<=w2n heap_limit ->
memaddrs t=memaddrs s ->be t=be s ->
(forall off,off=48 \/off=56 ->memory t(pl+n2w off)%w=memory s(pl+n2w off)%w) ->
(forall off,off=56 \/off=64 ->memory t(bo+n2w off)%w=memory s(bo+n2w off)%w) ->
(forall a,contained_word bs 80 a ->memory t a=memory s a) ->
(forall log buf items,instance_group s hp (buffer_block_regions bs pl rows n log bo arr buf)items ->
List.Forall2(represents_block_row s bs)(block_rows++[account_index_table])items ->
forall q,List.In q items ->instance_ready s hp q ->
forall b len,instance_segments q b len ->forall a,contained_word b len a ->memory t a=memory s a) ->
(forall q,FLOOKUP(globals s)(builder_index_name false)=Some(ValWord(table_address q)) ->
instance_ready s hp q ->forall b len,instance_segments q b len ->forall a,contained_word b len a ->memory t a=memory s a) ->
(forall tab,gas_cell s bs 72=Word tab ->forall a,instance_ready s hp(address_table tab a) ->
forall b len,instance_segments(address_table tab a)b len ->forall x,contained_word b len x ->memory t x=memory s x) ->
receipt_directory_witness s hp bs arr cell directory parts records zones keybuf floor ->
(forall b len,directory_read_piece s hp directory parts records zones b len ->forall a,contained_word b len a ->memory t a=memory s a) ->
(forall k,List.In k decoder_catalog_globals ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->
prior_withdrawal_catalog s bo arr pl rows n bs cell ->prior_withdrawal_catalog t bo arr pl rows n bs cell.
Proof.
intros M H Top Span D B PayloadWord OutputWord Header Peer Builder ReadTab
(Dir & Views & Address & Floor & Buf & KeyEnd & Block & Cell & Buffer & KeyReg) DirWords Keys (Payload & (idx & Journal) & Index & _).
destruct Journal as(h & key & log & hdr & tab & Old & Sk & J & Capacity & Low & Before & End & Gap & Out & Read).
unfold heap_ptr_at in Old;rewrite H in Old;injection Old as <-.
destruct Payload as(Bs & PlLow & PlEnd & RLo & REnd & Rows & N).
pose proof Read as(Name & _ & _ & Head & TabEnd & _);rewrite Bs in Name;injection Name as <-.
assert(Names:forall k,List.In k decoder_catalog_globals ->FLOOKUP(globals t)k=FLOOKUP(globals s)k)by exact Keys.
Ltac key_eq K:=apply K;unfold decoder_catalog_globals;cbn[List.In];tauto.
destruct(catalog_index_piece_frame s t bs pl rows n bo arr hp top H Top (proj1 Span) ltac:(lia) D B Header Peer Builder ltac:(key_eq Names) ltac:(key_eq Names) ltac:(key_eq Names) Index)as(NewIndex & Transport).
split.
- split;[rewrite Keys by(unfold decoder_catalog_globals;cbn[List.In];tauto);exact Bs|].
split;[exact PlLow|split;[exact PlEnd|split;[exact RLo|split;[exact REnd|]]]].
split;unfold gas_cell;rewrite PayloadWord by auto;assumption.
- split;[|split;[exact NewIndex|]].
+ exists idx,top,key,log,bs,tab;split;[exact Top|].
repeat first [split;[rewrite Keys by(unfold decoder_catalog_globals;cbn[List.In];tauto);assumption|]|split;[assumption|]].
split.
* destruct Out as(Bo & Width & (q & Ptr & Fit & Lim) & Fields);rewrite H in Ptr;injection Ptr as <-.
split;[rewrite Keys by(unfold decoder_catalog_globals;cbn[List.In];tauto);exact Bo|split;[exact Width|split;[exists top;split;[exact Top|lia]|]]].
intros off v In;destruct(Fields off v In)as(Sz & Dom & Value).
assert(Small:off+8<=72)by(destruct In as[[= <- _]|[[= <- _]|[]]];lia).
split;[exact Sz|split;[now rewrite D|]];unfold gas_cell;rewrite OutputWord;[exact Value|destruct In as[[= E _]|[[= E _]|[]]];lia].
* apply(catalog_read_table_frame s t hp top bs tab _ Read (proj1 Span) ltac:(key_eq Names) D B).
-- apply Header;unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
-- apply ReadTab;exact(proj2(proj1(proj2 Read))).
+ exists top,directory,parts,records,zones,keybuf,floor;split.
* refine(catalog_directory_piece_frame s t hp top directory parts parts records zones Dir M D B Top (proj1 Span)(or_introl eq_refl) _ _).
-- key_eq Names.
-- exact DirWords.
* split;[exact(Transport parts records zones Views)|split;[exact Address|split;[lia|]]].
split;[rewrite Keys by(unfold decoder_catalog_globals;cbn[List.In];tauto);exact Buf|auto].
Qed.
End Qz3845.

Module Qz3846.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qz111f Qz107e Qz114b Qz114a Qz1180 Qz1390 Qz1391 Qz10e3 Qzd57 Qzc65 Qzc70 Qz383 Qz81 Qz159 Qz4a Qz450 Qz31b Qz5d5 Qz54 Qz8de Qz51 Qz44f Qz18 Qz1e Qz5 Qz3 Qze1 Qz2ac Qz5f7 Qz4f Qz63 Qze78 Qz17c Qz6ac Qzd1f Qz3ab Qzce2 Qzc01 Qzcd7.
Open Scope N_scope.

Import Qz670 Qz8c Qzd4 Qz1393 Qz15ef Qz15f0.

Import Qz15f1 Qze6 Qzfed Qz1615 Qz1617 Qzfe6 Qz615.

Import Qz1619 Qzce2 Qzc01 Qzd50.
Import Qz1618 Qzc09 Qzc06 Qzc08 Qz10e1 Qz10e0 Qzd5d Qzd63 Qz6a5 Qzc0c Qz6aa Qz116d Qz107e.
Import Qz161a Qzd60 Qz10e4 Qzed2 Qz1180.
Import Qz1643 Qz161b.
Import Qz2e48 Qz3845 Qz1620 Qz1656 Qz1044.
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
Import Qze1 Qz23 Qz18cb Qz1773 Qzc14 Qz144c Qzc5f Qz144b Qz101e Qz1011 Qzc5b Qz81 Qz31e Qz1010 Qz1 Qz1e Qz18 Qz5 Qz3 Qze3 Qz450 Qz5d5 Qz6f8 Qz8ad Qz4f Qz159 Qz67 Qz18d3.

Import Qz104d Qz32b Qz31f Qz1c3 Qzfdf Qz51 Qz50 Qz8c Qzd4 Qz44f Qz330 Qz44a Qzfda Qz17c Qz4a.
Import Qz18d4 Qz1c2 Qz173 Qzc5a.
Import Qz18e1 Qz18e2 Qz323 Qz2ac Qz18e3 Qz41a Qz38a.
Import Qz64f Qz1443 Qzfe7 Qz600 Qz18dd Qz18d9 Qz1934 Qz3ad Qz3ac Qz3ab Qzfec Qzfea Qz64e.
Import Qz1453 Qz9e Qz18de Qz18df Qze0 Qz54.
Import Qz1454 Qz1938 Qz1939 Qz193a Qzbb3 Qzbb4 Qz1906 Qz18d5 Qz18d7 Qzb5b.
Import Qz144e Qz18b6 Qz770 Qzded Qz74 Qz150.

Import Qz193b Qz193c Qz105c Qz105e Qz1044 Qz1058 Qz710 Qzfeb.

Import Qz193d Qz104c Qzfe9.
Import Qz1947 Qz1946 Qz1128 Qz184 Qz1af.
Import Qz1948 Qz40 Qz2d2 Qz69f.
Import Qz1c Qz64.
Import Qz1949 Qz5f3 Qz1c5 Qz318.
Import Qz4f9.
Import Qz194d Qz2e49 Qz2e48 Qz1371 Qz378.
Import Qz2e4b Qz164d Qz2e4e Qz2e4f Qz1623.
Import Qz2e50 Qz194f Qz2e51 Qz2e4a Qz164b Qzfe6 Qzfc ProtectedGlobal Qz2b5 Qz382 Qz194e Qz194c Qze50 Qz1393.
Import Qz2e52 Qz1043.
Import HostMemory.
Import Qz194a Qz17c.

Import Qz2e57.

Import Qz3675 Qz3676 Qz670 Qzc08 Qz3220 Qzc0d Qz1643 Qz3677 Qz3678 Qz1104 Qz1147 Qz1767 Qz2e4a Qz194b Qz114d.
Local Opaque evaluate guestAst guest_table.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
(* Words below the heap pointer and outside a set of regions. *)
Definition outside_regions (V:word 64->N->Prop)(hp a:word 64):=
w2n a+8<=w2n hp /\forall b len,V b len ->w2n a+8<=w2n b \/w2n b+len<=w2n a.

Definition region_catalog {F}(s:state 64 F)hp bs (bo arr cell:word 64)(V:word 64->N->Prop):=
(forall b len,V b len ->w2n bo+88<=w2n b) /\
represented_rows s bs (fun items=>forall r,List.In r items ->apart_from V r) /\
(forall r,FLOOKUP(globals s)(builder_index_name false)=Some(ValWord(table_address r)) ->
instance_ready s hp r ->apart_from V r) /\
exists dir parts records zones buf floor,
receipt_directory_witness s hp bs arr cell dir parts records zones buf floor /\
forall b len,V b len ->catalog_protected_region parts records zones b len.

Lemma region_cover_apart (parts:word 64->N->Prop)p k c l:
covers_list_region parts p k ->(forall b n,parts b n ->segment_apart b n c l) ->segment_apart c l p k.
Proof. intros(b & n & Pb & Lo & Hi) Sep;specialize(Sep b n Pb);unfold segment_apart in *;lia. Qed.

Lemma region_piece_apart {F}(s:state 64 F)hp dir parts records zones b len q n:
catalog_directory s hp dir parts records zones ->
directory_read_piece s hp dir parts records zones b len ->
catalog_protected_region parts records zones q n ->segment_apart b len q n.
Proof.
intros Cat J (Cover & Rec & Zone).
destruct J as[J|[(Rr & ->)|(ad & kind & Rr & Slot & ->)]].
- destruct J as(ks & ns & ord & pos & cap & _ & _ & _ & _ & Sep & Seg).
refine(region_cover_apart parts q n b len Cover _).
intros c l I;destruct(Sep c l I)as(A & B & C & D).
destruct Seg as[(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]];assumption.
- exact(Rec b Rr).
- destruct(catalog_lists _ _ _ _ _ (proj2(proj2(proj2(proj2(proj2 Cat))))) ad Rr kind)
as(l & d & j & c & A & _ & _ & _ & _ & _ & _ & _ & (u & sz & I & Lu & Hu) & _).
rewrite A in Slot;injection Slot as ->.
pose proof(Zone ad kind u sz Rr I);unfold segment_apart in *;lia.
Qed.

Lemma contained_outside (V:word 64->N->Prop) hp b len a:
(forall p k,V p k ->segment_apart p k b len) ->contained_word b len a ->w2n a+8<=w2n hp ->
outside_regions V hp a.
Proof.
intros Sep I Low;split;[exact Low|intros p k P;specialize(Sep p k P)].
unfold segment_apart in Sep;unfold contained_word in I;lia.
Qed.

Theorem region_read_set {F}(s:state 64 F)hp bs pl rows n bo arr cell V:
mapped s ->heap_ptr_at s hp ->prior_withdrawal_catalog s bo arr pl rows n bs cell ->
w2n bs+80<=w2n bo ->region_catalog s hp bs bo arr cell V ->
receipt_read_set s hp bs pl rows n bo arr cell(outside_regions V hp).
Proof.
intros M H C Order (Low & Rows & Index & dir & parts & records & zones & buf & floor & W & Protect).
pose proof W as(Dir & Views & Addr & Range & _).
pose proof(catalog_read_word_below s hp bs pl rows n bo arr cell H C)as Below.
pose proof C as((_ & _ & P & _) & (idx & h & key & log & hdr & tab & Old & _ & _ & _ & _ & _ & _ & End & _) & Idx & _).
assert(BoFit:w2n bo+88<dimword 64)by(pose proof(w2n_lt arr);lia).
assert(PlFit:w2n pl+64<dimword 64)by lia.
assert(Early:forall a,w2n a+8<=w2n bo+88 ->w2n a+8<=w2n hp ->outside_regions V hp a).
{ intros a U B;split;[exact B|intros b len R;left;pose proof(Low b len R);lia]. }
assert(Out:forall off,off=56 \/off=64 ->outside_regions V hp(bo+n2w off)%w).
{ intros off O;apply Early;[destruct O as[->| ->];rewrite frame_slot_offset by lia;lia|apply Below;now apply read_output]. }
assert(Member:forall log buf0 items,instance_group s hp(buffer_block_regions bs pl rows n log bo arr buf0)items ->
List.Forall2(represents_block_row s bs)(block_rows++[account_index_table])items ->
forall q,List.In q items ->instance_ready s hp q ->forall b len,instance_segments q b len ->
forall a,contained_word b len a ->outside_regions V hp a).
{ intros log0 buf0 items Group R q In Ready b len Sg a I.
apply(contained_outside V hp b len a);[|exact I|].
- intros p k In0;exact(Rows hp items R (fun item It=>proj1(proj1 Group item It)) q In p k b len In0 Sg).
- apply Below;eapply read_table;[exact Ready|exact Sg|exact I|left;eauto 7]. }
split;[intros a (Bound & _);exact Bound|split;[apply Out;auto|]].
intros t top T Grow D Byte Keep Keys.
apply(selected_directory_frame s t bo arr pl rows n bs cell hp top dir parts records zones buf floor M H T Grow D Byte).
- intros off O;apply Keep;apply Early;[destruct O as[->| ->];rewrite frame_slot_offset by lia;lia|apply Below;now apply read_payload].
- intros;apply Keep;auto.
- intros a I;apply Keep;apply Early;[unfold contained_word in I;lia|apply Below;now apply read_block].
- intros;apply Keep;eapply Member;eassumption.
- intros q Name Ready b len Sg a I;apply Keep;apply(contained_outside V hp b len a);[|exact I|].
+ intros p k In0;exact(Index q Name Ready p k b len In0 Sg).
+ apply Below;eapply read_table;[exact Ready|exact Sg|exact I|right;now left].
- intros tab0 Slot arrays Ready b len Sg a I.
destruct Idx as(h1 & log1 & buf0 & items & r & Old1 & _ & _ & _ & _ & _ & R & Group & _).
unfold heap_ptr_at in Old1;rewrite H in Old1;injection Old1 as <-.
destruct(row_binding_member s bs _ items account_index_table R ltac:(apply in_or_app;right;now left))
as(pre & peer & post & Formula & (Cell & Width & Stride)).
assert(In:List.In peer items)by(rewrite Formula;apply in_or_app;right;now left).
assert(PE:instance_ready s hp peer)by exact(proj1(proj1 Group peer In)).
assert(A:table_address peer=tab0).
{ destruct Cell as(_ & X);change(gas_cell s bs 72=Word(table_address peer))in X;congruence. }
assert(E:address_table tab0 arrays=peer)by(apply(reusable_address_unique s hp hp _ _
(fresh_instance_is_reusable s hp _ Ready)(fresh_instance_is_reusable s hp peer PE));exact(eq_sym A)).
rewrite E in Sg;apply Keep;exact(Member log1 buf0 items Group R peer In PE b len Sg a I).
- exact W.
- intros b len Piece a I;apply Keep;apply(contained_outside V hp b len a);[|exact I|].
+ intros p k In0;pose proof(region_piece_apart s hp dir parts records zones b len p k Dir Piece (Protect p k In0));unfold segment_apart in *;lia.
+ pose proof(directory_piece_bounds s hp dir parts records zones Dir b len Piece);unfold contained_word in I;lia.
- exact Keys.
- exact C.
Qed.
End Qz3846.

Module Qz3847.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qz111f Qz107e Qz114b Qz114a Qz1180 Qz1390 Qz1391 Qz10e3 Qzd57 Qzc65 Qzc70 Qz383 Qz81 Qz159 Qz4a Qz450 Qz31b Qz5d5 Qz54 Qz8de Qz51 Qz44f Qz18 Qz1e Qz5 Qz3 Qze1 Qz2ac Qz5f7 Qz4f Qz63 Qze78 Qz17c Qz6ac Qzd1f Qz3ab Qzce2 Qzc01 Qzcd7.
Open Scope N_scope.

Import Qz670 Qz8c Qzd4 Qz1393 Qz15ef Qz15f0.

Import Qz15f1 Qze6 Qzfed Qz1615 Qz1617 Qzfe6 Qz615.

Import Qz1619 Qzce2 Qzc01 Qzd50.
Import Qz1618 Qzc09 Qzc06 Qzc08 Qz10e1 Qz10e0 Qzd5d Qzd63 Qz6a5 Qzc0c Qz6aa Qz116d Qz107e.
Import Qz161a Qzd60 Qz10e4 Qzed2 Qz1180.
Import Qz1643 Qz161b.
Import Qz2e48 Qz3845 Qz1620 Qz1656 Qz1044.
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
Import Qze1 Qz23 Qz18cb Qz1773 Qzc14 Qz144c Qzc5f Qz144b Qz101e Qz1011 Qzc5b Qz81 Qz31e Qz1010 Qz1 Qz1e Qz18 Qz5 Qz3 Qze3 Qz450 Qz5d5 Qz6f8 Qz8ad Qz4f Qz159 Qz67 Qz18d3.

Import Qz104d Qz32b Qz31f Qz1c3 Qzfdf Qz51 Qz50 Qz8c Qzd4 Qz44f Qz330 Qz44a Qzfda Qz17c Qz4a.
Import Qz18d4 Qz1c2 Qz173 Qzc5a.
Import Qz18e1 Qz18e2 Qz323 Qz2ac Qz18e3 Qz41a Qz38a.
Import Qz64f Qz1443 Qzfe7 Qz600 Qz18dd Qz18d9 Qz1934 Qz3ad Qz3ac Qz3ab Qzfec Qzfea Qz64e.
Import Qz1453 Qz9e Qz18de Qz18df Qze0 Qz54.
Import Qz1454 Qz1938 Qz1939 Qz193a Qzbb3 Qzbb4 Qz1906 Qz18d5 Qz18d7 Qzb5b.
Import Qz144e Qz18b6 Qz770 Qzded Qz74 Qz150.

Import Qz193b Qz193c Qz105c Qz105e Qz1044 Qz1058 Qz710 Qzfeb.

Import Qz193d Qz104c Qzfe9.
Import Qz1947 Qz1946 Qz1128 Qz184 Qz1af.
Import Qz1948 Qz40 Qz2d2 Qz69f.
Import Qz1c Qz64.
Import Qz1949 Qz5f3 Qz1c5 Qz318.
Import Qz4f9.
Import Qz194d Qz2e49 Qz2e48 Qz1371 Qz378.
Import Qz2e4b Qz164d Qz2e4e Qz2e4f Qz1623.
Import Qz2e50 Qz194f Qz2e51 Qz2e4a Qz164b Qzfe6 Qzfc ProtectedGlobal Qz2b5 Qz382 Qz194e Qz194c Qze50 Qz1393.
Import Qz2e52 Qz1043.
Import HostMemory.
Import Qz194a Qz17c.

Import Qz2e57.

Import Qz3675 Qz3676 Qz670 Qzc08 Qz3220 Qzc0d Qz1643 Qz3677 Qz3678 Qz1104 Qz1147 Qz1767 Qz2e4a Qz194b Qz114d.
Local Opaque evaluate guestAst guest_table.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qz3846.
(* The four live regions of the two receipt vectors. *)
Definition vector_regions (raw rdata:word 64)(rcap:N)(stable sdata:word 64)(scap:N)(b:word 64)(len:N):=
(b=raw /\len=24) \/(b=rdata /\len=8*rcap) \/(b=stable /\len=24) \/(b=sdata /\len=8*scap).

Definition vector_fits (s:S)(l data:word 64)(count cap:N)(hp:word 64):=
vector_words s l data count cap /\0<cap /\count<=cap /\w2n l+24<=w2n data /\
w2n data+8*cap<=w2n hp<=w2n heap_limit.

(* Relocated arrays of the witness cache stay clear of the vectors. *)
Definition cache_clear (s:S)(hp arr:word 64)(V:word 64->N->Prop):=
forall world item,witness_storage_cache s hp world item ->
forall b len,instance_segments item b len ->w2n arr+128<=w2n b ->forall p k,V p k ->segment_apart p k b len.

Definition loop_vectors (s:S) bo arr pl rows n bs:=
exists c raw rdata rn rcap stable sdata sn scap hp,
let V:=vector_regions raw rdata rcap stable sdata scap in
heap_ptr_at s hp /\prior_withdrawal_catalog s bo arr pl rows n bs c /\
leaf_table_slot s bo 40 raw /\leaf_table_slot s bo 72 stable /\
vector_fits s raw rdata rn rcap hp /\vector_fits s stable sdata sn scap hp /\
segment_apart raw 24 stable 24 /\segment_apart rdata (8*rcap) stable 24 /\
region_catalog s hp bs bo arr c V /\cache_clear s hp arr V.

Lemma outside_vector_word (V:word 64->N->Prop) hp a (l data:word 64) cap:
outside_regions V hp a ->V l 24 ->V data (8*cap) ->
w2n a+8<=w2n hp /\(w2n a+8<=w2n l \/w2n l+24<=w2n a) /\(w2n a+8<=w2n data \/w2n data+8*cap<=w2n a).
Proof. intros(B & Out) L D;split;[exact B|split;apply Out;assumption]. Qed.

Theorem loop_vectors_pair (s:S) bo arr pl rows n bs:
mapped s ->w2n bs+80<=w2n bo ->loop_vectors s bo arr pl rows n bs ->
exists c raw stable read hp,receipt_catalog_pair s bo arr pl rows n bs c raw stable read /\
heap_ptr_at s hp /\forall a,cache_loop_word s hp bs pl rows n bo arr a ->read a.
Proof.
intros M Order (c & raw & rdata & rn & rcap & stable & sdata & sn & scap & hp & H & C & SlotR & SlotS & FitR & FitS & Heads & Tail & Reg & Cache).
set(V:=vector_regions raw rdata rcap stable sdata scap)in *.
pose proof C as(_ & (idx & h & key & log & hdr & tab & Old & _ & _ & _ & _ & _ & _ & End & Out & _) & _).
unfold heap_ptr_at in Old;rewrite H in Old;injection Old as <-.
assert(BoFit:w2n bo+88<dimword 64)by(pose proof(w2n_lt arr);lia).
destruct Out as(Bo & _ & (q & Ptr & BoHp & _) & _).
unfold heap_ptr_at in Ptr;rewrite H in Ptr;injection Ptr as <-.
pose proof Reg as(Low & Rows & _).
assert(Early:forall a,w2n a+8<=w2n bo+88 ->outside_regions V hp a).
{ intros a U;split;[lia|intros b len R;left;pose proof(Low b len R);lia]. }
assert(Rh:V raw 24)by(left;auto).
assert(Rd:V rdata (8*rcap))by(right;left;auto).
assert(Sh:V stable 24)by(right;right;left;auto).
assert(Sd:V sdata (8*scap))by(right;right;right;auto).
destruct FitR as(Wr & Pr & Nr & Lr & Er & Limit).
destruct FitS as(Ws & Ps & Ns & Ls & Es & _).
exists c,raw,stable,(outside_regions V hp),hp;split;[|split;[exact H|]].
- split;[|split;[exact SlotS|split]].
+ split;[exact Bo|split;[exact SlotR|split;[apply Early;rewrite frame_slot_offset by lia;lia|split]]].
* exists hp,rdata,rn,rcap;repeat(split;[first[assumption|split;assumption]|]).
intros a R;exact(outside_vector_word V hp a raw rdata rcap R Rh Rd).
* exists hp;split;[exact H|exact(region_read_set s hp bs pl rows n bo arr c V M H C Order Reg)].
+ exists hp,rdata,rn,rcap;repeat(split;[first[assumption|split;assumption]|]).
pose proof(Low _ _ Rh);pose proof(Low _ _ Rd).
intros a [->|[->|(off & In & ->)]];try(rewrite frame_slot_offset by lia;repeat split;lia).
unfold segment_apart in Heads,Tail.
destruct In as[<-|[<-|[<-|[]]]];rewrite frame_slot_offset by(pose proof(w2n_lt sdata);lia);repeat split;lia.
+ exists hp,sdata,sn,scap;repeat(split;[first[assumption|split;assumption]|]).
intros a R;exact(outside_vector_word V hp a stable sdata scap R Sh Sd).
- intros a [R|[R|(world & item & b & len & Live & Seg & High & Word)]].
+ destruct R as[a Word|log0 buf items tab0 b len a Group Bind I Seg Word].
* apply Early;unfold contained_word in Word;lia.
* pose proof(instance_span s hp tab0 b len (proj1(proj1 Group tab0 I)) Seg)as Span.
apply(contained_outside V hp b len a);[|exact Word|unfold contained_word in Word;lia].
intros p k In0;exact(Rows hp items Bind (fun item It=>proj1(proj1 Group item It)) tab0 I p k b len In0 Seg).
+ apply Early;lia.
+ pose proof(instance_span s hp item b len (proj2(proj2(proj2(proj2 Live)))) Seg)as Span.
apply(contained_outside V hp b len a);[|exact Word|unfold contained_word in Word;lia].
intros p k In0;exact(Cache world item Live b len Seg High p k In0).
Qed.

Theorem loop_geometry_from_vectors (start caller:S) bo arr pl rows n bs:
mapped caller ->w2n bs+80<=w2n bo ->
(forall s,caller_path raw_loop_parent (Seq raw_log_loop after_raw_loop)s(receipt_part false)caller ->
entry_cache start s bs arr ->loop_vectors s bo arr pl rows n bs) ->
loop_geometry start caller bo arr pl rows n bs.
Proof.
intros M Order Each s Path Live.
exact(loop_vectors_pair s bo arr pl rows n bs
(path_mapped _ _ _ _ M (cut_path_reaches _ _ _ _ _ Path)) Order (Each s Path Live)).
Qed.
End Qz3847.

Module Qz3848.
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
Import Qz1612 Qz1c09 Qz20d6 Qzd4 Qz3 Qz17c Qz1 Qz1393 Qz44f Qz176c Qzd1b Qz1391 Qz18 Qz5d5 Qze1 Qz8c7 Qz81 Qz321f Qz3220 Qz5 Qzc08 Qz1e Qz8cb Qzce0 Qz159 Qz8f.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation sysbody:=(function_body guestFn_process_unchecked_system_transaction).

Import HostMemory.

Import Qz32ff Qz1777 Qz38a Qz1768.

Import Qz1656 Qzc0c Qz184 Qzc08 Qzc06 Qz670 Qzd4 Qz378 Qz1644 Qz29c Qz175 Qze0 Qzfc Qzd7f Qz8b8 Qz628 Qze3 Qz81 Qz54 Qzf7 Qz5ff Qzfe6.
Import Qz18 Qz2ac Qz173 Qz4f Qz5fa.
Import Qz1c6 Qz164a Qz1615.

Import Qz1649 Qz1061.

Import Qz351d.
Import Qze1.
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
Import Qz1c6 Qzc5b Qzd4 Qz144e Qze0 Qz18 Qz186f Qz382 Qz2ac Qz190a Qz81 Qz18dd Qz3504 Qzbfc Qzf7 Qz5 Qz1e Qzbb4 Qz38a Qz173 Qzfe5 Qz1908.
Open Scope N_scope.

Import Qz37cd Qz37ba Qz107e Qz8f2.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).


Import Qz37da Qz369e Qz36fd Qz366d Qz2c3a Qz2c29 Qz2c05 Qz2c39 Qz3221 Qz306c Qz1c09 Qz37aa Qz378f Qz369d Qz1051 Qz1631 Qzd57 Qz356d Qz10e3 Qz13a3 Qz11c8.

(* Select the old registry from the same state as the transaction guard.
   The count invariant makes it available at the aligned fresh-tx call. *)
Import Qz3847 Qz3846 Qz184 Qz37db.
(* The two log vectors of the block, read from memory. *)
Definition block_vectors (s:state 64 HostMemory.HostMemory)(bo raw rdata:word 64)(rn rcap:N)(stable sdata:word 64)(sn scap:N):=
exists hp,heap_ptr_at s hp /\leaf_table_slot s bo 40 raw /\leaf_table_slot s bo 72 stable /\
vector_fits s raw rdata rn rcap hp /\vector_fits s stable sdata sn scap hp.
Definition vector_area (s:state 64 HostMemory.HostMemory)(bo b:word 64)(len:N):=
exists raw rdata rn rcap stable sdata sn scap,
block_vectors s bo raw rdata rn rcap stable sdata sn scap /\vector_regions raw rdata rcap stable sdata scap b len.
(* The archived regions and the inner tables are apart from V. *)
Definition archive_apart (V P:word 64->N->Prop)(Inner:table_instance->Prop):=
forall b len,P b len \/scan_archive_segments Inner b len ->forall c k,V c k ->segment_apart b len c k.
Import Qz3581 Qz358e Qz2c05 Qz2c39 Qz369e Qz3794 Qzed2 Qz10e4 Qz359a Qz3796 Qz2c1e Qz17e1 Qz17fa Qz11bd.
(* What the old scan's private regions keep free: the builder key, the two
   builder indices, and a way to read the accounts without entering them.
   The accounts can also be read without entering the storage index. *)
Definition archive_private (sys:state 64 HostMemory.HostMemory)(buf:word 64) registry regions (P:word 64->N->Prop):=
avoids_scan P buf 64 /\
(forall top which ix,heap_ptr_at sys top ->FLOOKUP(globals sys)(builder_index_name which)=Some(ValWord(table_address ix)) ->
instance_ready sys top ix ->forall c k,instance_segments ix c k ->avoids_scan P c k) /\
forall tx,heap_ptr_at sys tx ->history_read_seed sys (bounded_reads (bounded_reads (registry_clear_area registry regions) tx)) /\
forall ix,FLOOKUP(globals sys)(builder_index_name true)=Some(ValWord(table_address ix)) ->instance_ready sys tx ix ->
table_bytes ix=60 /\history_read_seed sys (bounded_reads (bounded_reads (away_index ix) tx)).
Lemma archive_private_from_facts (sys last prior:state 64 HostMemory.HostMemory) bs arr buf prev hp dir packet registry regions records zones X:
storage_cache_header sys bs ->
saved_scan_apart sys bs arr prev last hp dir prior packet registry regions records zones X ->
saved_scan_facts last sys hp dir bs arr buf records zones X ->
archive_private sys buf registry regions (scan_private last hp dir registry regions X).
Proof.
intros Header Saved Facts.
pose proof Saved as(ws & pl & msg & Group & Accounts & _).
pose proof Facts as(parts & Buf & Cover & _ & _ & _ & _ & Back & _ & _ & Storage).
assert(Avoid:forall c k,X c k ->avoids_scan (scan_private last hp dir registry regions X) c k).
{ intros c k I p n J.
destruct(scan_private_span X prior last hp registry regions packet dir Group Accounts p n J)as(_ & _ & _ & Away).
exact(Away c k I). }
split;[exact(Avoid buf 64 Buf)|split].
- intros top which ix H Name Ready c k Seg.
destruct which.
+ destruct(Storage top H Header)as(st & K & _ & Good & _ & _ & In).
assert(ix=st).
{ refine(reusable_address_unique sys top top ix st (fresh_instance_is_reusable sys top ix Ready)
(fresh_instance_is_reusable sys top st Good) _);rewrite Name in K;now injection K. }
subst st;exact(Avoid c k(In c k Seg)).
+ destruct(Back top ix H Ready Name)as(h0 & H0 & A & G).
exact(Avoid c k(Cover h0 ix H0 A(or_intror G) c k Seg)).
- intros tx H;split.
{ exact(saved_private_history_seed_apart last sys prior bs arr prev hp dir packet registry regions records zones X buf tx Saved Facts H). }
intros ix Name Ready.
destruct Facts as(ps & _ & _ & Pair & Free & D & Carry & Origin & Back2 & Cat & _).
split.
+ destruct(Storage tx H Header)as(st & K & Size & Good & _).
assert(ix=st).
{ refine(reusable_address_unique sys tx tx ix st (fresh_instance_is_reusable sys tx ix Ready)
(fresh_instance_is_reusable sys tx st Good) _);rewrite Name in K;now injection K. }
subst st;exact Size.
+ exact(proj2(stored_index_facts_apart last sys prior bs arr prev hp dir packet registry regions records zones X ps tx ix buf
Saved D Pair Free Cat Carry Origin Back2 H Name Ready)).
Qed.
(* One archive selection of the block's system scan, apart from the log vectors. *)
Definition selected_archive (sys:state 64 HostMemory.HostMemory) bo bs arr buf v prev Inner hp registry regions private:=
scan_archive sys bs arr buf v prev Inner hp registry regions private /\
archive_apart (vector_area sys bo) private Inner /\archive_private sys buf registry regions private.
Definition selected_scan (sys:state 64 HostMemory.HostMemory) bo bs arr:=
forall buf,FLOOKUP(globals sys)builder_key=Some(ValWord buf) ->
exists v prev Inner hp registry regions private,selected_archive sys bo bs arr buf v prev Inner hp registry regions private.
(* The selection of count_scan_origin, for an archive apart from the log vectors. *)
Theorem selected_scan_origin (start sys:S) bo arr pl rows n bs cell:
mapped start ->base_addr start=n2w sourceBase ->
reached Qz1e.entry_call start tx_body sys ->selected_scan sys bo bs arr ->
count_state start sys bo arr pl rows n bs cell ->
exists buf v prev inner hp registry regions private,
selected_archive sys bo bs arr buf v prev inner hp registry regions private /\
cache_buffer_order bs buf prev /\
history_read_seed sys (bounded_reads (outside_cache sys)) /\
(forall tx,(forall h,heap_ptr_at sys h ->w2n h<=w2n tx) ->
forall packet,history_bands bs arr tx packet prev).
Proof.
intros M B Root Sel (((Cat & Entry & Linked & Reads & Order) & Arch & Addr) & Count).
assert(Fresh:reached Qz1e.entry_call start Qz8c7.fresh_tx_call sys).
{ change tx_body with (Seq Qz8c7.fresh_tx_call (transaction_after_fresh false)) in Root.
eapply reached_child;[exact Root|apply seq_left_run]. }
destruct(fresh_tx_site_heap start sys Qz8c7.fresh_tx_call M B eq_refl Fresh)
as(top & Pt & _ & Hi & Al).
destruct Cat as((_ & Low & Before & _) & _ & (h & log & buf & items & index & _ & _ & K & _) & _).
destruct(Sel buf K)
as(v & prev & inner & hp & registry & regions & private & (Saved & Clear)).
pose proof Saved as(_ & _ & _ & Live & _).
exists buf,v,prev,inner,hp,registry,regions,private.
refine(conj (conj Saved Clear)(conj (Order buf K v prev Live)(conj Reads _))).
intros tx Limit packet c k Seg.
destruct Entry as(h0 & world & item & H & (Base & _) & Witness & _ & Layout).
destruct Live as(h1 & H1 & _ & _ & _ & Witness1).
pose proof(same_history_item sys h0 h1 world v item prev Witness Witness1)as E;subst item.
destruct(Layout c k Seg)as[Old|[New _]];[now left|right;left].
split;[exact New|].
refine(N.le_trans _ _ _ _ (Limit h0 H)).
exact(proj2(proj2(cache_regions_fit sys h0 world prev (N.le_trans sourceBase (w2n sponge_frontier) _ ltac:(vm_compute;discriminate) Base) Witness c k(or_intror Seg)))).
Qed.
End Qz3848.

Module Qz3849.
Import Qz367b Qz17e2 Qz1393 Qz10e3 Qz31b.
Import Qz36a0 Qz3582 Qz3581.
Import Qz367d.
Import Qz369f Qz17fa.
Import Qz2c05.
Import Qz36a1 Qz2c3a Qz2c39 Qze50 Qz173 Qz2ac.
Import Qz369e Qz356e.
Import Qz31dc Qz170a Qz4a Qz140e Qz17ec.
Import Qz36a2 Qz21ab Qz55.
Import Qz18 Qz36a3 Qz36fc Qz366d Qz8b8 Qz1655 Qz10d5.
Import Qz2c25 Qz36dc Qz36de Qz36dd Qz369d Qz30c9 Qz3419.
Import Qz36ba Qz36da.
Import Qz36a6 Qz36a8 Qz2c04 Qz11bd Qz2756.
Import Qz342b.
Import Qz30bf.
Import Qz30be.
Import Qz2697.
Import Qzd4 Qz670.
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
Import Qzd65 Qz1c09 Qz273e Qz1c3 Qz107e Qz1051 Qz8b7 Qz271a Qz1094 Qz3 Qz1 Qz11b7 Qzd62 Qz1569 Qz44f Qz2b0c Qz1281 Qz170b Qz178e Qz1812 Qz1819 Qz1321 Qzdf7 Qz1765 Qz8e9 Qz5d5 Qz11b3 Qz81 Qz11c8 Qz54 Qz2c29 Qz22f1 Qz3221 Qz3444 Qz3449 Qz3226 Qz3262 Qz344a Qz322d Qz341a Qz3229 Qz2c35 Qz322a Qz341d Qz306c Qz30c7 Qz1783 Qz5 Qzc08 Qz1e Qz8f2 Qz17e7 Qz17a4 Qz1803 Qz181a Qz2766 Qz2114 Qz2763 Qz1778 Qz628 Qz5ff Qz180d Qz159 Qz129f Qz1631 Qz17ff.
Import Qz13d2 Qz13d0 Qz13d1 Qz32a Qz318 Qz1750 Qz3b8 Qz174f.
Import extra.
Local Example output_unique_check:
forallb(excluded_entry alloc_output_mark outside_beacon)(functions guestAst)=true /\
guest_sites(fun p=>negb(separated alloc_output_mark outside_beacon p)) Qz1e.entry_call=[].
Proof. vm_compute;split;reflexivity. Qed.
Import Qz36a7.
Import Qz1684.
Import Qz2c1c Qz1149 Qz118c Qz114a Qz11b8 Qz17a8 Qz17a3 Qz11b4.
Import Qz3445 Qz3446 Qz1801 Qz180e Qz6f5.
Import Qz30c2 Qz2b57.
Import Qz3447 Qz3448 Qzc06 Qz10e4.
Import Qz369c.
Import Qz36a4 Qz36a5.
Import Qz1ef9 Qz17c Qze1 Qz3443 Qze3.
Import Qz10d1.
Import Qz111f Qzed2 Qz1144.
Import Qz2c26 Qz2bf8 Qz15b3 Qz2b15 Qz1180 Qz16ac Qz16af Qz116d Qzc0d.
Import Qz118d Qzf0d.
Import Qz17b7 Qzc09 Qz2bf9 Qz114e Qz1136 Qz114d Qz369b.
Import Qz2c27 Qz3227 Qz1709 Qz15b5.
Import Qz36a9 Qz36aa Qz36ab Qz182e.
Import Qz343b Qz26ec.
Import Qz343d Qz3440 Qz3441.
Import Qz27a4 Qz273a Qz2b32 Qz3442.
Import Qz17fc Qz6aa Qzd60 Qz6a5 Qze97.
Import Qz36ac Qz36ad Qz36ae Qz36af Qz36b0 Qz36b1 Qz36b2 Qz36b3 Qz36b4 Qz36b5 Qz36b7.
Import Qz36b8 Qze99 Qz36b9.
Import Qz273d Qz927.
Open Scope N_scope.
(* Instantiate the account scan after publication, choosing its reserve
   from the published iterator. The registry includes the new packet. *)
Local Opaque guest_table guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import Qz37db Qz36fd Qz37ba Qz37cd Qz21ab Qz3221.
Import Qz3503 Qz11e1 Qz13a3 Qz17c Qz44a Qz330 Qze1 Qze3 Qzf0d.
Local Definition merge_mark(p:prog 64):=match p with
|panLang.Call _ f _=>bool_decide(f=strlit "incorporate_tx_into_block")
|_=>false end.
Local Example fresh_no_merge:
forallb(excluded_entry merge_mark Qz3503.fresh_member)(functions guestAst)=true /\
excludes_site merge_mark Qz3503.fresh_member Qz11e1.fresh_tx_call=true.
Proof. vm_compute;split;reflexivity. Qed.

Lemma count_record_base (start sys en:S) tx:
mapped start ->base_addr start=n2w sourceBase ->
reached Qz1e.entry_call start tx_body sys ->
reached tx_body sys system_incorporate_call en ->
FLOOKUP(globals en)(strlit "ts")=Some(ValWord tx) ->heap_ptr_at sys tx.
Proof.
intros M Base Root Route Ts.
pose proof(path_code _ _ (proj1 M) _ _ Root)as C.
assert(After:exists mid,evaluate(Qz11e1.fresh_tx_call,sys)=(None,mid) /\
reached(transaction_after_fresh false)mid system_incorporate_call en).
{ destruct(reach_first _ _ _ _ Route)as[(Bad & _)|(q & mid & Step & More)].
- discriminate Bad.
- destruct(Qz330.seq_child_cases Qz11e1.fresh_tx_call
(transaction_after_fresh false) sys mid q Step)as[(-> & ->)|(-> & Run)].
+ destruct fresh_no_merge as[Closed Safe].
pose proof(excluded_reach _ _ Closed _ _ _ _ C Safe More)as Bad.
change(true=false)in Bad;discriminate Bad.
+ exists mid;exact(conj Run More). }
destruct After as(mid & Run & More).
assert(Left:reached Qz1e.entry_call start Qz11e1.fresh_tx_call sys).
{ change tx_body with (Seq Qz11e1.fresh_tx_call (transaction_after_fresh false))in Root.
eapply reached_child;[exact Root|apply seq_left_run]. }
destruct(fresh_tx_publishes_heap_base start sys mid M Base Left Run)as(base & stop & Heap & Name & _).
destruct edit_room_checks as(Closed & Safe & _).
pose proof(eq_trans(evaluate_code_invariant _ _ _ _ Run)C)as Cm.
pose proof(eq_trans(proj2(reached_keeps_key _ _ Closed _ _ _ _ Cm Safe More))Name)as Same.
rewrite Ts in Same;injection Same as ->;exact Heap.
Qed.

Import Qz3747 Qz54.
Import Qz3848.
Definition count_scan_work (sys en b:S) bs pl rows n bo arr :=
forall buf v prev (Inner:table_instance->Prop) hp0 registry oldRegions private,
selected_archive sys bo bs arr buf v prev Inner hp0 registry oldRegions private ->
exists tx log cell dir floor packet stop msg fence first tailfin initialX,
let Q:=scan_archive_segments Inner in
let owns:=add_interval(message_table_regions bs pl rows n bo arr tx log (BuilderKeyBuffer buf) fence first)packet stop in
w2n arr+128<=floor /\
message_warm_order b msg /\
receipt_cache_owner en bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first /\
owns_kept (required_scan_read sys dir) sys en /\
history_source_publication tailfin en bs pl rows n bo arr tx log buf msg fence first packet stop /\
96<=w2n stop-w2n packet /\
history_iterator_at (w2n packet+96) tailfin en bs pl rows n bo arr tx log buf msg fence first /\
owns_kept private sys b /\
count_motion sys en packet /\
(forall p,FLOOKUP(globals sys)(builder_index_name true)=Some(ValWord p) ->unchanged_index_header sys b p) /\
transaction_fields_after_record b tx /\named_storage_index_covered b initialX /\
account_scan_workspace b bs tx buf arr msg owns initialX /\
registered_scan_with b bs pl rows n bo arr tx log buf cell dir floor packet (w2n stop-w2n packet) msg fence first owns
(fun hp parts records zones=>
registry_reservations (avoids_scan private) initialX hp0 hp packet /\
private_storage_apart registry oldRegions records zones /\
exists ix,FLOOKUP(globals b)(builder_index_name true)=Some(ValWord(table_address ix)) /\
table_bytes ix=60 /\catalog_instance b hp parts records zones ix) /\
w2n msg+176<=w2n packet /\
(forall c l,Q c l ->runtime_tables_owning b bs tx msg fence first(fun p k=>owns p k \/(p=c /\k=l))) /\
account_snapshot sys b bs tx /\
owns_kept Q sys b /\
FLOOKUP(globals sys)(strlit "ws")=Some(ValWord cell) /\
FLOOKUP(globals sys)(strlit "journal")=Some(ValWord log).


Import Qz15c1 Qz15bc Qz1394 Qzf0d Qz118d Qz159.
Import Qze99 Qz1144 Qz15be Qze97 Qzc08 Qz15c2 Qz107e.
Import Qz16af Qz16ac Qz1136 Qz15c3.
Import Qz17b5 Qz1783 Qz11b3 Qz11b7.
Lemma count_witness_frame {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns (extra final:word 64 ->(word 64->N->Prop)->(word 64->Prop)->list_zones->Prop):
(forall hp parts records zones,extra hp parts records zones ->final hp parts records zones) ->
state_frame t=state_frame s ->
registered_scan_with s bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns extra ->
registered_scan_with t bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns final.
Proof.
intros Transfer Frame [Tables (hp & parts & records & zones & old & fresh & index & H & Dir & B & T & Group & Strong & Sep & Name & Width & Start & Ready & Apart & Scratch & Safe & Floor & Bound & Regions & ((Packet & Heat) & More) & IX)].
assert(Move:forall h reg rs,reusable_instance_group s h reg rs ->reusable_instance_group t h reg rs).
{ intros h reg rs G;eapply runtime_group_data_frame;[exact G|reflexivity|exact(f_equal (@memaddrs 64 F) Frame)|exact(f_equal (@be 64 F) Frame)|].
intros;exact(f_equal(fun z=>memory z _) Frame). }
split.
- destruct Tables as(h & os & fs & ws & Ptr & A & Max & Bs & TxBound & Fence & Msg & Top & BG & TG & O & R & W & Group0 & Unique & Bounds).
exists h,os,fs,ws;do 15(split;[shelve|]). Unshelve. all:try assumption.
all:try exact(Move _ _ _ Group0).
all:match goal with |- ?Z => let app := eval pattern t in Z in lazymatch app with ?P _ => change(P(state_frame t));rewrite Frame;assumption end end.
- exists hp,parts,records,zones,old,fresh,index;do 18(split;[shelve|]). Unshelve. all:try assumption.
all:try exact(Move _ _ _ Group).
all:try match goal with |- (_ /\ catalog_warm_rows _ _ _ _ _ _) /\ _ =>
split;[|exact(Transfer _ _ _ _ More)] end.
all:try match goal with |- _ /\ catalog_warm_rows _ _ _ _ _ _ =>
split;[exact Packet|eapply catalog_warm_rows_after_growth;[exact Dir|split;[auto|split;intros;now left]|reflexivity|exact(f_equal (@memaddrs 64 F) Frame)|exact(f_equal (@be 64 F) Frame)|exact Heat|intros;exact(f_equal(fun z=>memory z _) Frame)]] end.
all:try exact(catalog_directory_same_frame s t hp dir parts records zones Frame Dir).
all:match goal with |- ?Z => let app := eval pattern t in Z in lazymatch app with ?P _ => change(P(state_frame t));rewrite Frame;assumption end end.
Qed.

Import Qz16da.
Lemma count_scan_at_builder (sys en b:S) bs pl rows n bo arr:
state_frame b=state_frame en ->
count_scan_work sys en en bs pl rows n bo arr ->
count_scan_work sys en b bs pl rows n bo arr.
Proof.
intros Frame Work buf v prev Inner hp0 registry oldRegions private Archive.
destruct(Work buf v prev Inner hp0 registry oldRegions private Archive)
as(tx & log & name & dir & floor & packet & stop & msg & fence & first & tailfin & initialX &
ArrFloor & Warm & Owner & DirKeep & SourcePub & Size & Iterator & PrivateKeep &
Motion & Header & Name & Index & Workspace & Input & FitPacket &
Watch & Snap & Keep & WSName & LogName).
exists tx,log,name,dir,floor,packet,stop,msg,fence,first,tailfin,initialX.
cbn zeta.
do 19(split;[shelve|]). Unshelve.
all:try assumption.
all:try exact(account_snapshot_frame sys en b bs tx Frame Snap).
all:try exact(account_workspace_frame en b bs tx buf arr msg _ initialX Frame Workspace).
all:try solve[intros c l Seg;exact(runtime_tables_frame en b bs tx msg fence first _ Frame(Watch c l Seg))].
all:try solve[match goal with |- ?Z => let app := eval pattern b in Z in lazymatch app with ?P _ => change(P(state_frame b));rewrite Frame;assumption end end].
eapply count_witness_frame;[|exact Frame|exact Input].
intros hp parts records zones (A & B & ix & K & W & Cat).
split;[exact A|split;[exact B|exists ix;split;[|split;[exact W|]]]].
all:match goal with |- ?Z => let app := eval pattern b in Z in lazymatch app with ?P _ => change(P(state_frame b));rewrite Frame;assumption end end.
Qed.

Theorem count_scan_entry (start sys out en b:S) bo arr pl rows n bs cell:
mapped start ->base_addr start=n2w sourceBase ->
reached Qz1e.entry_call start tx_body sys ->
count_state start sys bo arr pl rows n bs cell ->
block_places start bo pl bs cell ->reached Qz1e.entry_call start output_init out ->
reached tx_body sys system_incorporate_call en ->
selected_scan sys bo bs arr ->count_scan_work sys en b bs pl rows n bo arr ->
ordinary_scan_entry sys out en b bs pl rows n bo arr.
Proof.
intros M Base Root State (root & Rb & Pl & _ & _ & _ & _ & _ & _ & Bound) Init MergePath Sel Work.
assert(PLName:has_word out(strlit "pl")pl).
{ destruct beacon_payload_route as(Route & Slot).
destruct(recover_route _ _ _ _ start root Route(proj1 M)Rb)as(o & Visit & Path).
pose proof(preserved_lexical_slot _ _ _ _ _ _ _ Route Slot (proj1(path_mapped _ _ _ _ M Visit))Path)as KeepPl.
destruct output_unique_check as[Closed Static].
pose proof(unique_marked_state _ _ Closed Qz1e.entry_call start output_init out o (proj1 M) Static eq_refl Init Visit)as Same.
rewrite Same. unfold has_word in *;rewrite <-KeepPl;exact Pl. }
destruct(selected_scan_origin start sys bo arr pl rows n bs cell M Base Root Sel State)
as(buf & v & prev & Inner & hp0 & registry & oldRegions & private & Chosen & Order & Reads & Old).
pose proof(proj1 Chosen)as Archive.
destruct(Work buf v prev Inner hp0 registry oldRegions private Chosen)
as(tx & log & name & dir & floor & packet & stop & msg & fence & first & tailfin & initialX &
ArrFloor & Warm & Owner & DirKeep & SourcePub & Size & Iterator & PrivateKeep &
(boundary & Top & Steps) & Header & Name & Index & Workspace & Input & FitPacket &
Watch & Snap & Keep).
pose proof(Steps v prev (proj1(proj2(proj2(proj2 Archive)))))as Move.
assert(Limit:forall h,heap_ptr_at sys h ->w2n h<=w2n tx).
{ destruct Owner as(_ & _ & _ & _ & _ & hp & old & fresh & warm & _ & _ & _ & _ & _ & _ & _ & _ & _ & Ts & _).
pose proof(count_record_base start sys en tx M Base Root MergePath Ts)as Ptr.
intros h H;unfold heap_ptr_at in Ptr,H;rewrite Ptr in H;injection H as <-;lia. }
pose proof Input as((h1 & os & fs & ws1 & Pt & _ & _ & BsEnd & TxEnd & StartMsg & _) & _).
pose proof State as(((((_ & Low & PL & _) & (idx & hh & key & j & bs0 & tab & _ & _ & _ & _ & _ & _ & _ & BA & _) &
(hcat & jcat & kcat & members & acct & Hcat & _ & Kcat & Align & ArrBuf & EndBuf & _) & _) & _) & _) & _).
pose proof(Limit hcat Hcat).
exists tx,log,buf,name,dir,floor,packet,stop,msg,fence,first,tailfin,prev,v,initialX,hp0,registry,oldRegions,private,Inner.
split;[exact ArrFloor|split;[exact Warm|split;[exact Owner|split]]].
{ intros w q Live.
exact(history_bands_step bs arr tx packet boundary prev q ltac:(lia) ltac:(lia) ltac:(lia)
ltac:(lia) Top (Move w q Live) (Old tx Limit packet)). }
do 8 (split;[assumption|]). split.
{ intros w0 i w q L Live.
destruct(Qz21ab.live_cache_unique sys v prev w0 i (proj1(proj2(proj2(proj2 Archive)))) L)as(_ & ->).
intros p k Lo Wide Upper;exact(Move w q Live p k Lo Wide ltac:(lia)). }
do 10 (split;[assumption|]);exact Keep.
Qed.
End Qz3849.

Module Qz384a.
Import Qz37d9.
Import Qz3839.
Import Qz3844 Qz129f Qz8c5 Qz6a5 Qz2766 Qz41a Qz44f.
Import Qz3840 Qz3843 Qzfe6.
Import Qz1c7 Qzf7.
Import Qz3823.
Import Qz367b Qz17e2 Qz1393 Qz10e3 Qz31b.
Import Qz36a0 Qz3582 Qz3581.
Import Qz367d.
Import Qz369f Qz17fa.
Import Qz2c05.
Import Qz36a1 Qz2c3a Qz2c39 Qze50 Qz173 Qz2ac.
Import Qz369e Qz356e.
Import Qz31dc Qz170a Qz4a Qz140e Qz17ec.
Import Qz36a2 Qz21ab Qz55.
Import Qz18 Qz36a3 Qz36fc Qz366d Qz8b8 Qz1655 Qz10d5.
Import Qz2c25 Qz36dc Qz36de Qz36dd Qz369d Qz30c9 Qz3419.
Import Qz36ba Qz36da.
Import Qz36a6 Qz36a8 Qz2c04 Qz11bd Qz2756.
Import Qz342b.
Import Qz30bf.
Import Qz30be.
Import Qz2697.
Import Qzd4 Qz670.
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
Import Qzd65 Qz1c09 Qz273e Qz1c3 Qz107e Qz1051 Qz8b7 Qz271a Qz1094 Qz3 Qz1 Qz11b7 Qzd62 Qz1569 Qz44f Qz2b0c Qz1281 Qz170b Qz178e Qz1812 Qz1819 Qz1321 Qzdf7 Qz1765 Qz8e9 Qz5d5 Qz11b3 Qz81 Qz11c8 Qz54 Qz2c29 Qz22f1 Qz3221 Qz3444 Qz3449 Qz3226 Qz3262 Qz344a Qz322d Qz341a Qz3229 Qz2c35 Qz322a Qz341d Qz306c Qz30c7 Qz1783 Qz5 Qzc08 Qz1e Qz8f2 Qz17e7 Qz17a4 Qz1803 Qz181a Qz2766 Qz2114 Qz2763 Qz1778 Qz628 Qz5ff Qz180d Qz159 Qz129f Qz1631 Qz17ff.
Import Qz13d2 Qz13d0 Qz13d1 Qz32a Qz318 Qz1750 Qz3b8 Qz174f.
Import extra.
Import Qz36a7.
Import Qz1684.
Import Qz2c1c Qz1149 Qz118c Qz114a Qz11b8 Qz17a8 Qz17a3 Qz11b4.
Import Qz3445 Qz3446 Qz1801 Qz180e Qz6f5.
Import Qz30c2 Qz2b57.
Import Qz3447 Qz3448 Qzc06 Qz10e4.
Import Qz369c.
Import Qz36a4 Qz36a5.
Import Qz1ef9 Qz17c Qze1 Qz3443 Qze3.
Import Qz10d1.
Import Qz111f Qzed2 Qz1144.
Import Qz2c26 Qz2bf8 Qz15b3 Qz2b15 Qz1180 Qz16ac Qz16af Qz116d Qzc0d.
Import Qz118d Qzf0d.
Import Qz17b7 Qzc09 Qz2bf9 Qz114e Qz1136 Qz114d Qz369b.
Import Qz2c27 Qz3227 Qz1709 Qz15b5.
Import Qz36a9 Qz36aa Qz36ab Qz182e.
Import Qz343b Qz26ec.
Import Qz343d Qz3440 Qz3441.
Import Qz27a4 Qz273a Qz2b32 Qz3442.
Import Qz17fc Qz6aa Qzd60 Qz6a5 Qze97.
Import Qz36ac Qz36ad Qz36ae Qz36af Qz36b0 Qz36b1 Qz36b2 Qz36b3 Qz36b4 Qz36b5 Qz36b7.
Import Qz36b8 Qze99 Qz36b9.
Import Qz273d Qz927.
Open Scope N_scope.
(* Instantiate the account scan after publication, choosing its reserve
   from the published iterator. The registry includes the new packet. *)
Local Opaque guest_table guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import Qz37db Qz36fd Qz37ba Qz37cd Qz21ab Qz3221.
Import Qz3503 Qz11e1 Qz13a3 Qz17c Qz44a Qz330 Qze1 Qze3 Qzf0d.

Import Qz3849 Qz3588 Qz3549 Qz357e Qz1659 Qz11bd Qz369e Qz3419 Qz369d Qz367c.

(* Both earlier storage regions can use one preservation theorem. The
   fresh transaction record begins at the previous heap pointer. *)
Theorem count_archive_words (sys caller u:S) bs arr buf v prev Inner hp0 registry oldRegions private
tx msg fence first owns:
scan_archive sys bs arr buf v prev Inner hp0 registry oldRegions private ->
heap_ptr_at sys tx ->w2n bs+80<=w2n arr+128 ->w2n(block_key_address bs)<=w2n arr+128 ->
high_target_words sys sys caller bs tx arr ->
owns_kept private caller u ->owns_kept (scan_archive_segments Inner) caller u ->
runtime_tables_owning u bs tx msg fence first (prior_reservation sys bs tx arr owns) ->
owns_kept private sys u /\owns_kept (scan_archive_segments Inner) sys u /\
forall c l,scan_archive_segments Inner c l ->
runtime_tables_owning u bs tx msg fence first(fun p k=>owns p k \/(p=c /\k=l)).
Proof.
intros (_ & _ & (last & dir & origin & packet & records & zones & X & Saved & -> & Clear) &
_ & _ & Installed & _) Ptr Floor Key Kept PV QV Group.
assert(Limit:forall h,heap_ptr_at sys h ->w2n h<=w2n tx).
{ intros h H;unfold heap_ptr_at in Ptr,H;rewrite Ptr in H;injection H as <-;lia. }
split.
- pose proof(clear_scan_kept sys sys caller bs tx arr _ Floor Key (Clear tx Ptr) Kept)as Old.
intros b len a Part W;exact(eq_trans(PV b len a Part W)(Old b len a (or_introl Part) W)).
- split.
+ intros c l a (q & I & Seg) W.
destruct(Installed q I)as((Bounds & _) & T).
exact(eq_trans(QV c l a (ex_intro _ q (conj I Seg)) W)(Kept q (T tx Limit) c l Seg (proj1(Bounds c l Seg)) a W)).
+ intros c l (q & I & Seg).
refine(runtime_table_restriction u bs tx msg fence first _ _ _ Group).
intros b len [B|(-> & ->)];[now left|right].
exists q;exact(conj(proj2(Installed q I)tx Limit) Seg).
Qed.

Import Qz12ab Qz1281 Qz129a.
Import Qz3747 Qz54.
Import Qz3848.
Definition payment_scan (start sys caller b:S) bs pl rows n bo arr :=
forall buf v prev (Inner:table_instance->Prop) hp0 registry oldRegions private,
selected_archive sys bo bs arr buf v prev Inner hp0 registry oldRegions private ->
exists tx log cell dir floor packet stop msg fence first initialX,
let owns:=add_interval(message_table_regions bs pl rows n bo arr tx log (BuilderKeyBuffer buf) fence first)packet stop in
w2n arr+128<=floor /\
message_warm_order b msg /\
payment_packet start caller bs pl rows n bo arr tx log buf msg fence first /\
owns_kept (required_scan_read sys dir) sys b /\
96<=w2n stop-w2n packet /\
history_iterator_at (w2n packet+96) caller caller bs pl rows n bo arr tx log buf msg fence first /\
high_target_words sys sys caller bs tx arr /\
owns_kept private caller b /\owns_kept (scan_archive_segments Inner) caller b /\
count_motion sys caller packet /\
(forall p,FLOOKUP(globals sys)(builder_index_name true)=Some(ValWord p) ->unchanged_index_header sys b p) /\
named_storage_index_covered b initialX /\
account_scan_workspace b bs tx buf arr msg owns initialX /\
registered_scan_with b bs pl rows n bo arr tx log buf cell dir floor packet (w2n stop-w2n packet) msg fence first owns
(fun hp parts records zones=>
registry_reservations (avoids_scan private) initialX hp0 hp packet /\
private_storage_apart registry oldRegions records zones /\
exists ix,FLOOKUP(globals b)(builder_index_name true)=Some(ValWord(table_address ix)) /\
table_bytes ix=60 /\catalog_instance b hp parts records zones ix) /\
w2n msg+176<=w2n packet /\
runtime_tables_owning b bs tx msg fence first (prior_reservation sys bs tx arr owns) /\
account_snapshot sys b bs tx /\
FLOOKUP(globals sys)(strlit "ws")=Some(ValWord cell) /\
FLOOKUP(globals sys)(strlit "journal")=Some(ValWord log).



Theorem payment_scan_inputs (start sys caller u:S) bo arr pl rows n bs cell:
mapped start ->base_addr start=n2w sourceBase ->
reached Qz1e.entry_call start tx_body sys ->
count_state start sys bo arr pl rows n bs cell ->
reached tx_body sys system_incorporate_call u ->
w2n bs+80<=w2n bo ->w2n(block_key_address bs)+52<=w2n bo ->
reached message_continuation caller system_incorporate_call u ->
w2n sponge_frontier<=w2n bs ->
keccak_scratch_layout caller sponge_state_address sponge_pad_address sponge_frontier ->
mapped caller ->forall cut,evaluate(receipt_prefix,caller)=(None,cut) ->
state_frame cut=state_frame u ->
(forall tx outer src,directory_leafs caller tx outer src) ->
(forall tx log buf msg fence first (packet:word 64),
payment_packet start caller bs pl rows n bo arr tx log buf msg fence first ->
w2n msg+176<=w2n packet ->
directory_push_header caller tx /\
(forall hp outer src,heap_ptr_at caller hp ->storage_iterator_directory caller tx hp outer src ->
directory_store_clear caller tx outer) /\
transaction_fields_after_record caller tx /\
receipt_cache_owner u bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first /\
indexed_transfer_tables u bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first /\
(forall w q,live_cache u w q ->live_cache caller w q) /\
iterator_reservation (w2n packet+96) caller u bs pl rows n bo arr tx log buf msg fence first) ->
selected_scan sys bo bs arr ->payment_scan start sys caller u bs pl rows n bo arr ->
count_scan_work sys u u bs pl rows n bo arr /\linked_block_index u bs.
Proof.
intros M Base Root State Route Low Key Reach Front Scratch MC cut Run Frame Leaves Packets Sel Work.
pose proof(Qz1c7.reached_domain _ _ _ _ Reach)as Dom.
pose proof(Qze50.reached_byte_order _ _ _ _ Reach)as Byte.
split.
- intros buf v prev Inner hp0 registry oldRegions private Archive.
destruct(Work buf v prev Inner hp0 registry oldRegions private Archive)
as(tx & log & name & dir & floor & packet & stop & msg & fence & first & initialX &
ArrFloor & Warm & Data & DirKeep & Size & Iter & Kept & PV & QV &
OldMotion & Header & Index & Workspace & Input & FitPacket &
Protected & Snap & WSName & LogName).
destruct(Packets tx log buf msg fence first packet Data FitPacket)as(Push & Clear & Ordered & Owner & (RM & Reads & Name & Fields) & Live & Move).
pose proof RM as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Ts & _).
pose proof(count_record_base start sys u tx M Base Root Route Ts)as Ptr.
pose proof State as((((_ & (idx & hh & key & j & b & tab & _ & _ & _ & _ & _ & _ & _ & Gap & _) & _) & _) & _) & _).
destruct(count_archive_words sys caller u bs arr buf v prev Inner hp0 registry oldRegions private tx msg fence first _
(proj1 Archive) Ptr ltac:(lia) ltac:(lia) Kept PV QV Protected)as(Private & Keep & Watch).
assert(SourcePub:history_source_publication u u bs pl rows n bo arr tx log buf msg fence first packet stop).
{ split;[exact(proj1 Input)|split;[reflexivity|split;[reflexivity|split;intros;reflexivity]]]. }
assert(Dirs:iterator_directory_step caller u tx).
{ intros hp top outer src H T Dir.
pose proof Iter as(_ & _ & _ & h & _ & _ & _ & _ & _ & _ & _ & _ & _ &
(P & _ & Max & BsLow & Tx & Fence & Msg & First & _) & _).
unfold heap_ptr_at in H,P;rewrite H in P;injection P as <-.
assert(Initial:count_live tx outer src caller)by(exists hp;exact(conj H(conj Max(conj (ltac:(lia):w2n tx+72<=w2n hp) Dir)))).
assert(Outer:w2n tx+72<=w2n(table_address outer)).
{ exact(Ordered (Build_record_table 32 20 24 8) _ ltac:(right;right;right;left;reflexivity) (proj2(proj1(proj2 Dir)))). }
pose proof(directory_writes_from_ranges caller tx outer src MC Scratch ltac:(lia) Outer (Clear hp outer src H Dir) Push)as Writes.
destruct(count_live_frame cut u tx outer src (eq_sym Frame)
(count_directory_walk caller cut tx outer src MC Run (Leaves tx outer src)Writes Initial))
as(last & End & _ & _ & Final).
unfold heap_ptr_at in End,T;rewrite T in End;injection End as <-;exact Final. }
assert(Grow:forall h top,heap_ptr_at caller h ->heap_ptr_at u top ->w2n h<=w2n top).
{ intros h top H T.
destruct Iter as(_ & _ & _ & oldhp & _ & _ & _ & _ & _ & _ & _ & _ & _ &
(P & _ & Limit & _) & _).
unfold heap_ptr_at in H,P;rewrite H in P;injection P as <-.
exact(count_receipt_heap caller cut u (proj1 MC) Run Frame h top H Limit T). }
pose proof(count_iterator_update caller u (w2n packet+96) bs pl rows n bo arr tx log buf msg fence first Iter Dirs Dom Byte Grow Live Move)as Iterator.
assert(Motion:count_motion sys u packet).
{ destruct OldMotion as(bound & Size0 & Steps);exists bound;split;[exact Size0|].
intros w q A w' q' B;exact(Steps w q A w' q' (Live w' q' B)). }
exists tx,log,name,dir,floor,packet,stop,msg,fence,first,u,initialX.
cbn zeta;do 19(split;[assumption|]);exact LogName.
- destruct(selected_scan_origin start sys bo arr pl rows n bs cell M Base Root Sel State)
as(buf & v & prev & Inner & hp0 & registry & oldRegions & private & Archive & _).
destruct(Work buf v prev Inner hp0 registry oldRegions private Archive)
as(tx & log & name & dir & floor & packet & stop & msg & fence & first & initialX &
_ & _ & Data & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & FitPacket & _).
destruct(Packets tx log buf msg fence first packet Data FitPacket)as(_ & _ & _ & _ & (_ & (_ & Link) & _) & _).
exact Link.
Qed.
End Qz384a.

Module Qz384b.
Import Qz1395.
Import Qzfe5 Qzed2 Qzc08 Qz10e4 Qz1321.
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
Import Qz1f09 Qz1ef9 Qz1f0a Qz1c09 Qz1c13 Qz1f38 Qz2125 Qz20f7 Qz22f5 Qz8d7 Qzd4 Qz3 Qz17c Qz1 Qz1eed Qz44f Qz1a9 Qz23 Qz18 Qz186f Qz185f Qz185e Qz1c53 Qz2ac Qz5d5 Qz1390 Qze1 Qz81 Qz11c8 Qz203d Qze3 Qz129b Qze97 Qzf0d Qz12ad Qz5 Qz670 Qz1e Qz159 Qz1c58.
Import Qz927 Qz8e9.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.


Import Qz30cf Qz1060 Qz3220 Qzf7 Qzcca Qz6ad Qz876 Qz32a Qz31f Qz105f Qzfe6 Qzc74 Qze2d Qzab6 Qz8e8 Qze2e Qz8e6 Qz8f Qze0.
Import Qz3662 Qz3660 Qzc0d Qz20d6 Qz21ab Qz129a Qz12ab Qz6a5 Qz233a Qz8f2 Qzd52 Qzdf7 Qz6ac Qz8b7 Qz182f Qz220d Qzc08 Qzd65 Qz8c5 Qz129d Qz129f Qzdf2 Qz4f Qz203d Qz1659 Qz337b Qz55 Qz1ef9 Qz2151 Qz54.
Import Qz1c12.
Import Qzc09.
Import Qz318 Qz4f9 Qz44a Qz2e50.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qz37dc Qz37dd Qz3504 Qz37de Qz37e1 Qz350c Qz37e0 Qz37e3 Qz37e2 Qzddd Qz4a Qz220e ReceiptHistoryRelocationStep ReceiptHistoryCoveredTransfer ReceiptHistoryCoveredDestroy Qz26b4 Qz26b2 Qz1eb6 Qzc54 Qz3ab Qz37e6 Qz32ef Qz1.
Local Abbreviation commit:=(function_body guestFn_modify_state_commit).
Local Abbreviation clear_storage:=(function_body guestFn_destroy_storage).
Local Abbreviation query:=(function_body guestFn_get_account_optional).

Import Qz37e7 Qz37e8 Qz37e9 Qz37ea Qz37eb Qz37ed Qz37ee Qz37ef Qz37f0 Qz37f1 Qz37f2 Qz37f3 Qz37f4 Qz37f5 Qz37f6 Qz37f7 Qz37f8 Qz37f9 Qz37fa Qz37fb Qz37ff Qz3800.
Import Qz41a Qz8b8 Qz3668 Qze0 Qz1623.


Import Qz3822 Qz26ec Qz1659 Qz3823 Qzf0d Qz11bd Qz2114 Qz2766 Qz21ab Qze98 Qz2b2c.

Import Qz3824 Qz22f1 Qz12ab Qz129f Qz1f0a.

Import Qz173 Qz37ba Qz3825 Qz3835 Qz3839 Qz384a Qz37db Qz36fd.
Import Qz3848.
Section Receipt.
Variables (input:Basic.InputBlob)(ctxt:list (stcname * struct_info))(s0:S)(k lower:N)(caller cut:S).
Let start:=set_clock k s0.
Hypothesis D:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0.
Hypothesis M0:mapped start.
Hypothesis Base:base_addr start=n2w sourceBase.
Hypothesis Root:reached Qz1e.entry_call start message_continuation caller.
Hypothesis U:unpaired_releases_from Qz1e.entry_call start lower.
Hypothesis Pairs:saved_pair_words Qz1e.entry_call start lower.
Hypothesis Run:evaluate(receipt_prefix,caller)=(None,cut).
Hypothesis Time:lower<=clock cut.


Theorem payment_helper_tables sys bs pl rows n bo arr cell u:
reached Qz1e.entry_call start tx_body sys ->
count_state start sys bo arr pl rows n bs cell ->
selected_scan sys bo bs arr ->payment_scan start sys caller u bs pl rows n bo arr ->
forall body,List.In body [function_body guestFn_destroy_storage;function_body guestFn_get_account;function_body guestFn_modify_state_commit] ->
forall x,reached receipt_prefix caller body x ->helper_tables x body bs pl rows n bo arr.
Proof.
intros Visit State Sel Scan body K x R.
destruct(selected_scan_origin start sys bo arr pl rows n bs cell M0 Base Visit Sel State)
as(buf & v & prev & Inner & hp0 & registry & oldRegions & private & Archive & _).
destruct(Scan buf v prev Inner hp0 registry oldRegions private Archive)
as(tx & log & name & dir & floor & packet & stop & msg & fence & first & initialX & _ & _ &
(O & ws & item & be0 & rcs & skey & fee & j & raw & rd & stb & sd & rn & rc & sn & sc & out & del &
World & Layout & Storage & P & _) & _).
destruct(receipt_prefix_helpers O ws item bs pl rows n bo arr tx log buf msg fence first Layout be0 rcs skey fee j raw rd stb sd rn rc sn sc out del
input ctxt s0 k lower caller cut D M0 Base Root U Pairs World Storage P Run Time)as(Get & Commit & Clear).
assert(Px:cache_packet O ws item bs pl rows n bo arr tx log buf msg fence first x).
{ destruct K as[<-|[<-|[<-|[]]]];[exact(Clear x R)|exact(proj1(Get x R))|exact(proj1(Commit x R))]. }
destruct Px as(Ix & _ & (J & _) & _).
destruct Layout as(_ & _ & _ & End & _).
exists tx,log,buf,msg,fence,first;split;[exact Ix|split;[exact J|split;[exact End|split]]].
- intros ->;exact(proj2(Commit x R)).
- intros ->;exact(proj2(Get x R)).
Qed.
End Receipt.
End Qz384b.

Module Qz384c.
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
Import Qzcb8 Qz1101 Qz1051 Qz3 Qz17c Qzcb7 Qz107e Qzd59 Qzcc2 Qz5d5 Qze1 Qz81 Qz54 Qz1050 Qz5 Qz1e Qz1f4c Qz1400.
Open Scope N_scope.

Import Qz176b Qzc5c Qz173 Qz13d2 Qzcb0 Qz3b8 Qze0 Qz4a6 Qz1c2 Qz18 Qzd46 Qz63 Qz4f Qz159 Qz4a Qz23 Qzf7 Qz55 Qz2ac Qze3 Qz450 Qz111f Qz10e3 Qz4ff Qz31b.


Import Qz13ac Qz1435 Qzd65 Qzd62 Qz8b7 Qzd57 Qz140e Qzd1f Qzf0d Qz6ac Qz6ad Qz1433 Qz1c7 Qze1 Qz81 Qz118d Qzd4 Qz628 Qz5ff Qz1393 Qz1394 Qz1 Qz3ab Qz8f2 Qzd52.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Definition count_keys:=[sk_key;strlit "journal";strlit "journal_cap";strlit "bal_key_buf";strlit "bo"].
Local Definition inside_tx f:=after_builder_name f && after_init_name f.
Local Example count_keys_ok:
forallb(fun k=>forallb(Qz17c.entry_ok k inside_tx)(functions guestAst) &&
keeps_key k inside_tx tx_body && keeps_key k inside_tx system_incorporate_call) count_keys=true.
Proof. vm_compute;reflexivity. Qed.

Theorem count_catalog_mark (sys en mark:S) bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop:
let owns:=add_interval(message_table_regions bs pl rows n bo arr tx log (BuilderKeyBuffer buf) fence first)packet stop in
code sys=guest_table ->reached tx_body sys system_incorporate_call en ->
evaluate(system_incorporate_call,en)=(None,mark) ->
prior_withdrawal_catalog sys bo arr pl rows n bs cell ->
FLOOKUP(globals sys)sk_key=Some(ValWord(block_key_address bs)) ->
FLOOKUP(globals sys)(strlit "journal")=Some(ValWord log) ->
FLOOKUP(globals sys)builder_key=Some(ValWord buf) ->
w2n bs+80<=w2n(block_key_address bs) ->w2n arr+128<=floor ->
w2n arr+128<=w2n buf ->w2n buf+64<=w2n tx ->
(forall a,system_early_catalog_cells pl bo a ->memory en a=memory sys a) ->
(forall a,system_early_catalog_cells pl bo a ->memory mark a=memory en a) ->
growing_runtime_catalog bs pl rows n bo arr tx log buf cell dir msg fence first floor owns packet(w2n stop-w2n packet)mark ->
prior_withdrawal_catalog mark bo arr pl rows n bs cell.
Proof.
intros owns C At Run (Payload & (idx & Journal) & (front & j & k & items & r & _ & _ & K & Al & _) & top & d & ps & rs & zs & kb & low & _ & _ & _ & _ & _ & Limit & _)
Key Log Buf Order Floor Base End Earlier After (Tables & Cat).
change(FLOOKUP(globals sys)builder_key=Some(ValWord k))in K;rewrite Buf in K;injection K as <-.
pose proof(path_code _ _ C _ _ At)as Ce.
assert(Globals:forall key,List.In key count_keys ->FLOOKUP(globals mark)key=FLOOKUP(globals sys)key).
{ intros key I;pose proof count_keys_ok as OK;apply forallb_forall with(x:=key)in OK;[|exact I].
apply andb_true_iff in OK as(Pair & Call);apply andb_true_iff in Pair as(Closed & Body).
rewrite(run_keeps_key _ _ Closed (system_incorporate_call,en) Ce Call _ _ Run).
exact(proj2(reached_keeps_key _ _ Closed _ _ _ _ C Body At)). }
pose proof Tables as(hp & os & fs & ws & H & A & Cap & _ & _ & _ & _ & _ & B & _).
destruct Cat as(h & parts & records & zones & old & fresh & ix & Ptr & Dir & D1 & D2 & G & R & Apart & Ix & Width & High & Ready & Gap & BufGap & Sep & AF & Bound & Regions & _).
unfold heap_ptr_at in Ptr,H;rewrite H in Ptr;injection Ptr as <-.
pose proof(proj1 Payload)as Bs.
assert(Keep:forall a,system_early_catalog_cells pl bo a ->memory mark a=memory sys a)
by(intros a I;exact(eq_trans(After a I)(Earlier a I))).
refine(reusable_system_catalog_after_return sys mark bs pl rows n bo arr tx log buf cell dir floor idx idx (w2n hp) msg fence first
_ Journal Key Bs Log _ _ _ (runtime_tables_with_packet mark bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first packet stop Tables) _).
- constructor;try assumption;split;lia.
- intros key I;apply Globals;unfold count_keys;cbn[List.In]in *;tauto.
- destruct Journal as(h0 & key & j0 & owner & tab & _ & _ & _ & _ & _ & _ & _ & _ & (Bo & Fit & _ & Fields) & _).
split;[rewrite Globals by(unfold count_keys;cbn[List.In];tauto);exact Bo|split;[exact Fit|split;[exists hp;split;[exact H|lia]|]]].
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _).
intros off v I;destruct(Fields off v I)as(Sz & Dom0 & Read).
split;[exact Sz|split;[rewrite Dom,(reached_domain _ _ _ _ At);exact Dom0|]].
unfold gas_cell;rewrite Keep;[exact Read|].
unfold system_early_catalog_cells;destruct I as[[= <- <-]|[[= <- <-]|[]]];cbn[List.In];tauto.
- destruct Payload as(_ & P & PE & L & RE & Row & Count).
split;[exact B|];repeat split;try assumption;unfold gas_cell;rewrite Keep by(unfold system_early_catalog_cells;cbn[List.In];tauto);assumption.
- exists hp,parts,records,zones,old,fresh,ix;do 17(split;[assumption|]).
exact(catalog_reads_before_frontier mark hp dir parts records zones (w2n hp) Dir (N.le_refl _)).
Qed.
End Qz384c.

Module Qz384d.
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
Import Qz1612 Qz1c09 Qz20d6 Qzd4 Qz3 Qz17c Qz1 Qz1393 Qz44f Qz176c Qzd1b Qz1391 Qz18 Qz5d5 Qze1 Qz8c7 Qz81 Qz321f Qz3220 Qz5 Qzc08 Qz1e Qz8cb Qzce0 Qz159 Qz8f.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation sysbody:=(function_body guestFn_process_unchecked_system_transaction).

Import HostMemory.

Import Qz32ff Qz1777 Qz38a Qz1768.

Import Qz1656 Qzc0c Qz184 Qzc08 Qzc06 Qz670 Qzd4 Qz378 Qz1644 Qz29c Qz175 Qze0 Qzfc Qzd7f Qz8b8 Qz628 Qze3 Qz81 Qz54 Qzf7 Qz5ff Qzfe6.
Import Qz18 Qz2ac Qz173 Qz4f Qz5fa.
Import Qz1c6 Qz164a Qz1615.

Import Qz1649 Qz1061.

Import Qz351d.
Import Qze1.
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
Import Qz1c6 Qzc5b Qzd4 Qz144e Qze0 Qz18 Qz186f Qz382 Qz2ac Qz190a Qz81 Qz18dd Qz3504 Qzbfc Qzf7 Qz5 Qz1e Qzbb4 Qz38a Qz173 Qzfe5 Qz1908.
Open Scope N_scope.

Import Qz37cd Qz37ba Qz107e Qz8f2.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).


Import Qz37da Qz369e Qz36fd Qz366d Qz2c3a Qz2c29 Qz2c05 Qz2c39 Qz3221 Qz306c Qz1c09 Qz37aa Qz378f Qz369d Qz1051 Qz1631 Qzd57 Qz356d Qz10e3 Qz13a3 Qz11c8.


Import Qz1281 Qz140e Qz10d5 Qz450 Qz23 Qz2c25 Qz31dc Qz2c1c Qz1768 Qze3 Qz5fa.

Import Qz36fc Qz384c Qz6ac.
(* Recover the cache and its read seed at the transaction merge. The other
   postconditions refer only to this merge, before settlement and release. *)
Theorem count_after_incorporation input ctxt s0 k lower bo arr pl rows n bs cell (sys en mark:S):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
block_places start bo pl bs cell ->
reached Qz1e.entry_call start tx_body sys ->reached tx_body sys system_incorporate_call en ->
evaluate(system_incorporate_call,en)=(None,mark) ->lower<=clock mark ->
count_state start sys bo arr pl rows n bs cell ->
input_nibble_order start pl ->w2n(block_key_address bs)+52<=w2n bo ->
entry_cache start en bs arr ->ordinary_scan_sites start sys en bs pl rows n bo arr ->
linked_block_index en bs ->(forall a,system_early_catalog_cells pl bo a ->memory en a=memory sys a) ->
FLOOKUP(globals sys)(strlit "ws")=Some(ValWord cell) ->
FLOOKUP(globals sys)sk_key=Some(ValWord(block_key_address bs)) ->
address_passed start sys en pl bs ->
count_state start mark bo arr pl rows n bs cell.
Proof.
intros D start U P (b & _ & _ & _ & _ & _ & _ & Sponge & Key & Bound) R Visit Inc Time
(((Cat & _ & _ & _ & _) & _ & Addr) & Count) Nib BO Before Sites Linked Earlier CellName Sk Passed.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
pose proof Cat as((_ & Low & PL & _) & (idx & h & key & log & bs0 & tab & _ & _ & _ & _ & _ & _ & _ & BA & _) &
_ & top & directory & parts & records & zones & buf & floor & _ & _ & _ & Span & _).
pose proof(w2n_lt top).
destruct(ordinary_scan_effects input ctxt s0 k sys en mark bs pl rows n bo arr lower D M
(declaration_base _ _ _ D) U P R Visit Inc Time Nib Sponge PL Key BO Bound BA (ex_intro _ cell Cat) Sites)as(Steps & Finish).
pose proof(path_code _ _ (proj1 M) _ _ (reached_trans _ _ _ _ _ _ R Visit))as Code.
pose proof(builder_cache_from_entry start en mark bs arr Code Inc ltac:(lia) ltac:(lia) ltac:(lia) Steps Before)as Cache.
specialize(Finish Before).
destruct Finish as((NewArchive & (dir & Reads & Zones) & Order) & _ & (Out & _) & Keep & Late & LowKeep &
tx & j & buf1 & cell1 & dir1 & floor1 & packet & stop & msg & fence & first &
Floor & Base & End & _ & _ & Cell1 & Log & Buf & Catalog).
rewrite CellName in Cell1;injection Cell1 as <-.
pose proof(count_catalog_mark sys en mark bs pl rows n bo arr tx j buf1 cell dir1 floor1 msg fence first packet stop
(path_code _ _ (proj1 M) _ _ R) Visit Inc Cat Sk Log Buf Key Floor Base End Earlier Late Catalog)as Post.
assert(Archive:archive_ready mark bs arr)by(intros hp0 H0 Al;exact NewArchive).
pose proof(Keep Linked)as Link.
assert(Same:gas_cell mark bo 64=gas_cell sys bo 64)by(unfold gas_cell;rewrite Out by lia;apply Earlier;unfold system_early_catalog_cells;cbn[List.In];tauto).
refine(conj(conj(conj Post(conj Cache(conj Link(conj(cache_area_seed mark dir Reads Zones)Order)))) (conj Archive _))(eq_trans Same Count)).
intros b1 name p Root In Bind Spot PlRoom Room.
rewrite(LowKeep p Spot ltac:(lia)).
exact(eq_trans(Passed b1 name p Root In Bind Spot PlRoom Room)(Addr b1 name p Root In Bind Spot PlRoom Room)).
Qed.
End Qz384d.

Module Qz384e.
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
Import Qz1612 Qz1c09 Qz20d6 Qzd4 Qz3 Qz17c Qz1 Qz1393 Qz44f Qz176c Qzd1b Qz1391 Qz18 Qz5d5 Qze1 Qz8c7 Qz81 Qz321f Qz3220 Qz5 Qzc08 Qz1e Qz8cb Qzce0 Qz159 Qz8f.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation sysbody:=(function_body guestFn_process_unchecked_system_transaction).

Import HostMemory.

Import Qz32ff Qz1777 Qz38a Qz1768.

Import Qz1656 Qzc0c Qz184 Qzc08 Qzc06 Qz670 Qzd4 Qz378 Qz1644 Qz29c Qz175 Qze0 Qzfc Qzd7f Qz8b8 Qz628 Qze3 Qz81 Qz54 Qzf7 Qz5ff Qzfe6.
Import Qz18 Qz2ac Qz173 Qz4f Qz5fa.
Import Qz1c6 Qz164a Qz1615.

Import Qz1649 Qz1061.

Import Qz351d.
Import Qze1.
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
Import Qz1c6 Qzc5b Qzd4 Qz144e Qze0 Qz18 Qz186f Qz382 Qz2ac Qz190a Qz81 Qz18dd Qz3504 Qzbfc Qzf7 Qz5 Qz1e Qzbb4 Qz38a Qz173 Qzfe5 Qz1908.
Open Scope N_scope.

Import Qz37cd Qz37ba Qz107e Qz8f2.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).


Import Qz37da Qz369e Qz36fd Qz366d Qz2c3a Qz2c29 Qz2c05 Qz2c39 Qz3221 Qz306c Qz1c09 Qz37aa Qz378f Qz369d Qz1051 Qz1631 Qzd57 Qz356d Qz10e3 Qz13a3 Qz11c8.


Import Qz1281 Qz10d5 Qz450 Qz23 Qz2c25 Qz31dc Qz2c1c Qz1768 Qze3 Qz5fa.


Import Qz3849 Qz384d Qz36a3 Qz36dd Qzc0d Qz1c3.
Import Qzc5c Qz176b Qz1050 Qz1400 Qz1638 Qz4ff Qz31b Qz1473 Qz876 Qz32a Qzcca Qz6ad Qzc74 Qz6ac Qz17c Qzcb8.
Import Qz1ef9 Qz140e.
Local Example count_beacon: first_system_site=beacon_call_site.
Proof. vm_compute;reflexivity. Qed.

Import Qz1750 Qz1822 Qz36fb.
Theorem count_initial_order input ctxt s0 k lower (en:S) bo arr pl rows n bs cell:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
block_places start bo pl bs cell ->reached Qz1e.entry_call start tx_body en ->
lower<=clock en ->count_state start en bo arr pl rows n bs cell ->
(low_spot start pl /\FLOOKUP(globals en)(strlit "ws")=Some(ValWord cell)) /\
w2n(block_key_address bs)+52<=w2n bo /\FLOOKUP(globals en)sk_key=Some(ValWord(block_key_address bs)).
Proof.
intros D start U P (b & Rb & Pl & Ws & _) At Time State.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
split.
- destruct(reached_transaction_history_path start en M At)as(init & _ & _ & _ & _ & _ & Init & Through & _).
destruct(systems_before_loop start init M Init)as(first & First & Path).
pose proof(path_clock_bound _ _ _ _ Through).
pose proof(path_clock_bound _ _ _ _ (route_reaches _ _ _ _ _ Path)).
pose proof(reached_trans _ _ _ _ _ _ (route_reaches _ _ _ _ _ Path) Through)as ToEn.
pose proof(proj2(reached_keeps_key _ _ (proj1 Qz1ef9.ws_pointer_after_init) _ _ _ _
(path_code _ _ (proj1 M) _ _ First) (eq_refl:keeps_key(strlit "ws")after_init_name first_system_site=true) ToEn))as Same.
rewrite count_beacon in First.
pose proof(unique_beacon_call_state start first b (proj1 M) First Rb)as ->.
destruct(initialized_beacon_spans input ctxt s0 k b lower D U P ltac:(lia) Rb)
as(p & hdr & out & count & _ & Nib & _ & LocalPl & _).
destruct(beacon_payload_key input ctxt s0 k b lower pl D U P Rb ltac:(lia) Pl)as(Sp & Key).
pose proof(beacon_payload_digits input ctxt s0 k b lower pl D U P Rb ltac:(lia) Pl)as Digit.
unfold has_word in Pl,LocalPl;rewrite Pl in LocalPl;injection LocalPl as <-;exact(conj (conj Sp(conj Nib(conj Key Digit)))(eq_trans Same Ws)).
- assert(Fresh:reached Qz1e.entry_call start Qz8c7.fresh_tx_call en).
{ change tx_body with (Seq Qz8c7.fresh_tx_call (transaction_after_fresh false)) in At.
eapply reached_child;[exact At|apply seq_left_run]. }
destruct fresh_after_state_init_checks as(Closed & Safe & Bad).
destruct(reached_cut _ _ _ Closed _ _ _ _ (proj1 M)Safe Bad Fresh)as(q & st & Cut & Init & Next).
pose proof(reached_selected tail_marker _ _ _ _ (proj1 M)Init Cut)as Mem.
rewrite unique_initialized_tail in Mem;destruct Mem as[<-|[]].
destruct(Qzcca.initialized_block_key_address input ctxt s0 k st D Init)as(b0 & B & K).
pose proof(path_code _ _ (proj1 M) _ _ Init)as C.
destruct initialized_tail_checked as(_ & _ & _ & _ & Stable & Keeps & _).
pose proof(proj2(reached_keeps_key _ _ Keeps _ _ _ _ C Stable Next))as SK.
destruct Qzc74.block_pointer_after_init as(F & G).
pose proof(proj2(reached_keeps_key _ _ F _ _ _ _ C G Next))as BS.
pose proof State as(((((Bind & _) & (idx & h & key & j & owner & tab & _ & Key & _ & _ & _ & After & End & _) & _) & _) & _) & _).
rewrite BS,B in Bind;injection Bind as <-.
rewrite SK,K in Key;injection Key as <-;split;[lia|now rewrite SK].
Qed.

Import Qz22f1 Qzf0d Qz1395 Qze97 Qz10e4 Qz1f0a Qz10d0 Qz1ef9 Qz3221 Qz1050.

(* The owner at incorporation gives a table disjoint from each represented
   block row. The placement bands select the low or high side of the block. *)
Lemma count_owner_cache (start sys out en b:S) bs pl rows n bo arr:
mapped start ->reached Qz1e.entry_call start tx_body sys ->
reached tx_body sys system_incorporate_call en ->
(exists cell,prior_withdrawal_catalog sys bo arr pl rows n bs cell) ->entry_cache start sys bs arr ->
ordinary_scan_entry sys out en b bs pl rows n bo arr ->
entry_cache start en bs arr.
Proof.
intros M Root Visit (cell0 & _ & _ & (hcat & jcat & kcat & members & acct & Hcat & _ & Kcat & Align & ArrBuf & EndBuf & _) & _) (hp0 & world & old & _ & Work & (Name & _) & _)
(tx & log & buf & cell & dir & floor & packet & stop & msg & fence & first & tailfin & prev & v & initialX & heap0 & savedRows & savedRegions & Private & Inner &
ArrFloor & Warm & (ws & item & _ & Place & Live & Tables) & Positions & Buffer & PrevReads & DirKeep & SourcePub & Size & Iterator &
Archive & PrivateKeep & Move & Header & Limit & Fields & Index & Workspace & Input & PLName & FitPacket & _).
pose proof(path_code _ _ (proj1 M) _ _ Root)as C.
pose proof(proj2(reached_keeps_key _ _ (proj1 ws_pointer_after_init) _ _ _ _ C
(eq_refl:keeps_key(strlit "ws")after_init_name tx_body=true) Visit))as W.
pose proof Live as(hp & H & _ & _ & _ & Witness).
pose proof(proj1 Witness)as K;rewrite W,Name in K;injection K as <-.
exists hp,world,item;refine(conj H(conj Work(conj Witness(conj Place _)))).
destruct Tables as(h & os & fs & warm & _ & _ & _ & _ & EndTx & StartMsg & _ & _ & _ & _ & O & _ & _ & (Rows & _) & _).
pose proof(Limit hcat Hcat).
intros c k Seg.
destruct(Positions world item Live c k Seg)as[L|[B|B]];[now left|right|right].
all:split;[lia|];intros top xs X Ready.
all:assert(R:forall r,List.In r os ->List.In r ((os++fs)++warm))
by(intros r I;apply List.in_or_app;left;apply List.in_or_app;now left).
all:pose proof(reusable_bound_rows_agree en h top bs _ os xs O X
(fun r I=>proj1(Rows r(R r I))) (fun r I=>fresh_instance_is_reusable en top r(Ready r I)))as <-.
all:intros r I p len G;exact(proj2(Rows r(R r I)) c k p len (or_intror(or_intror Seg)) G).
Qed.

Import Qz36fc.
Import Qz3848.
Definition transaction_count_inputs (start:S) lower :=
forall bo arr pl rows n bs cell en fin rv,
transaction_places start bo arr pl rows n bs cell ->
reached Qz1e.entry_call start tx_body en ->
evaluate(tx_body,en)=(Some(panSem.Return rv),fin) ->lower<=clock fin ->
count_state start en bo arr pl rows n bs cell ->
forall site ls mid val caller z,caller_path process_message_binding invoke_message site tx_body en ->
reached tx_body en invoke_message site ->
Qz81.entry_call site(strlit "process_message_call")[Var Local(strlit "m")]message_wrapper ls One ->
evaluate(message_wrapper,set_locals ls(dec_clock site))=(Some(panSem.Return val),mid) ->
lower<=clock mid ->caller=set_var(strlit "out")val(set_locals(locals site)mid) ->
reached tx_body en message_continuation caller ->
evaluate(message_continuation,caller)=(Some(panSem.Return rv),z) ->lower<=clock z ->
forall u mark,reached message_continuation caller system_incorporate_call u ->
evaluate(system_incorporate_call,u)=(None,mark) ->lower<=clock mark ->
(exists cut,evaluate(receipt_prefix,caller)=(None,cut) /\state_frame cut=state_frame u /\clock cut=clock u) ->

selected_scan en bo bs arr /\count_scan_work en u u bs pl rows n bo arr /\
linked_block_index u bs /\(forall a,system_early_catalog_cells pl bo a ->memory u a=memory en a) /\
address_passed start en u pl bs.

Theorem count_returns_from_inputs input ctxt s0 k lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
transaction_count_inputs start lower ->later_transaction_returns start lower.
Proof.
intros D start U P Work.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
refine(count_returns_from_merge start lower M _).
intros bo arr pl rows n bs cell en fin rv Origins Root Tx Cut State
site ls mid val caller z Path Seen Entry Body Time Name Visit End Tz u mark Reach Inc Tmark Prefix.
destruct(Work bo arr pl rows n bs cell en fin rv Origins Root Tx Cut State
site ls mid val caller z Path Seen Entry Body Time Name Visit End Tz u mark Reach Inc Tmark Prefix)
as(Sel & Sites & Link & Count & After).
pose proof(proj1 Origins)as Places.
pose proof(evaluate_clock _ _ _ _ Tx)as Bound.
destruct(count_initial_order input ctxt s0 k lower en bo arr pl rows n bs cell D U P Places Root ltac:(lia) State)as(((_ & Nib & _) & CellName) & BO & Sk).
pose proof(reached_trans _ _ _ _ _ _ Visit Reach)as Route.
assert(Before:entry_cache start u bs arr).
{ pose proof State as(((Cat & Cache & _) & _) & _).
destruct(incorporation_after_output start u (proj1 M) (reached_trans _ _ _ _ _ _ Root Route))as(out & Init & To).
exact(count_owner_cache start en out u u bs pl rows n bo arr M Root Route (ex_intro _ cell Cat) Cache
(count_scan_entry start en out u u bo arr pl rows n bs cell M (declaration_base _ _ _ D) Root State Places Init Route Sel Sites)). }
refine(count_after_incorporation input ctxt s0 k lower bo arr pl rows n bs cell en u mark
D U P Places Root (reached_trans _ _ _ _ _ _ Visit Reach) Inc Tmark State Nib BO Before _ Link Count CellName Sk After).
intros out Init To world Key Workspaces b final Build Frame Run hp item Ptr WC Seed.
exact(count_scan_entry start en out u b bo arr pl rows n bs cell M (declaration_base _ _ _ D) Root State Places Init Route Sel
(count_scan_at_builder en u b bs pl rows n bo arr Frame Sites)).
Qed.
End Qz384e.

Module Qz384f.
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
Import Qz5 Qz3 Qz1 Qz40 Qz67 Qz18 Qz55 Qz56 Qz42 Qz378 Qz4f Qz2ef Qz50 Qz4a Qz154 Qz384 Qz629 Qz74 Qz150 Qz51 Qz159.

Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz81 Qze1 Qz1c7 Qz600 Qz62f Qz5ff Qz62d Qz5d5 Qz330 Qz1e.
Import Qzfe4 Qz631 Qz630 Qz628 Qz317.
Import Qzd4 Qz6f9 Qz6f8 Qzfe3 Qz42 Qz316 Qz323 Qz2e0.
Import alignment.
Import Qzfe5 Qzf7 Qzae5 Qze0 Qz2e9 Qzfc Qz4f5 Qz55 Qz479 Qz615 Qz60c Qz31e Qz477 Qz17b Qz17a.
Import Qz382 Qz173 Qz5c0 Qz895.
Import Qzfe8 Qz5fb Qz5fa Qz3b3 Qz2ac.
Import Qzfed Qz105e.
Import Qzfda Qz876 Qz6ad Qz8e6 Qz32a Qz6ac Qz17c Qz16a Qz9d Qze1.
Import Qze3 Qz31f Qz105f Qzfe6 Qz378 Qz318.
Local Abbreviation query:=(function_body guestFn_get_account).
Definition count_query_entry(p:prog 64):=match p with
|DecCall a _ f [Var Local addr] (Seq (If _ (Call _ g []) panLang.Skip) (panLang.Return (Var Local b))) =>
bool_decide(a=strlit "a") &&bool_decide(f=strlit "get_account_optional") &&bool_decide(addr=strlit "addr") &&bool_decide(g=strlit "acct_empty") &&bool_decide(b=strlit "a")
|_=>false end.
Definition count_query_name f:=bool_decide(f=strlit "get_account").
Example count_query_origin:
forallb(declaration_origin count_query_entry count_query_name)(functions guestAst)=true /\
forallb(excluded_entry(disallowed_parent count_query_entry(fun _=>false))(fun _=>true))(functions guestAst)=true /\
count_query_entry query=true /\excludes_site(disallowed_parent count_query_entry(fun _=>false))(fun _=>true)receipt_prefix=true /\
count_query_entry receipt_prefix=false.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem count_lookup_source {F}(start caller en:state 64 F):
code start=guest_table ->reached Qz1e.entry_call start message_continuation caller ->
reached receipt_prefix caller query en ->reached Qz1e.entry_call start query en.
Proof.
intros C Root At;destruct count_query_origin as(Decl & Parents & Mark & Good & Off).
pose proof(path_code _ _ C _ _ Root)as Cc.
destruct(reached_incoming count_query_entry (fun _=>false)count_query_name Decl Parents receipt_prefix caller en query Cc Good Off At Mark)
as(p & u & Visit & _ & [Bad|(f & args & ls & rt & _ & Here & Enter & ->)]);[discriminate Bad|].
exact(reached_trans _ _ _ _ _ _ Root (before_mark_call_origins tx_merge_marker message_continuation caller p u f args query ls rt Visit Here Enter)).
Qed.
End Qz384f.

Module Qz3850.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz81 Qze1 Qze0 Qz5bf Qz17c Qz3ad Qz5c0 Qz317 Qz600 Qz5fa Qz5ff Qz382 Qz3b3 Qz1 Qz3ab Qz333 Qz3ac ProtectedGlobal Qz6ac Qz628 Qz318.
Open Scope N_scope.

Import Parameters.
Import Qz6ad Qz876 Qz877 Qz32b Qz330 Qz88f Qz8f Qz173 Qz7 Qz55 Qz8c Qz18.
Import Qze3 Qz4ff Qz32a Qz890 Qz8b9 Qz8d0 Qz4a6 Qz4a5 Qz4f9 Qz3b8 Qz1e Qzf7 Qz159 Qz4f Qz31e Qz2db.
Import SourceSemantics.
Import Qz2ac Qz23 Qz453 Qz8d4 Qz6aa Qz6a4 Qz6a6 Qz6a5 Qz184 Qz64a Qz4a Qz44a Qz1e Qz874.
Import Qz8cb Qz8dd Qz676.
Local Opaque guestAst guest_table.
Import Qz8de.
Import lemmas.
Import Qz450 Qzd4 Qz1 Qz67 Qz8c Qz4a Qz8ec Qz44f Qz8eb.
Import Qz8f3 Qz8ea Qz32a Qz876 Qz8e6 Qz32b Qz7c5 Qz8f4 Qz362 Qz883 Qz44a Qz2ac Qz173 Qze6 Qz55.
Local Abbreviation sysbody:=(function_body guestFn_process_unchecked_system_transaction).
Import Qz1c6 Qz8f5 Qzc75 Qz3b8 Qzc72.
Import Qzcae Qzcaf Qzc77.
Import Qzcb0 Qzd1b Qzcc0 Qz2ac Qz50 Qzd4.
Import Qzd20 Qz1c3 Qz6a5 Qz8c Qz4f Qz159 Qz679.
Import Qz150.
Import Qzd21 Qzc5b Qzc5a Qz104d.
Import Qz163a Qz163e Qzcb9 Qzd1f Qz4a Qz5d5 Qz31b.
Import Qz163f Qzcb8 Qzd23 Qzcc1 Qz1400.
Import Qz1641 Qz1639 Qz1044 Qzd46.
Import Qz15ec.
Theorem named_beacon_vectors input ctxt s0 k sys lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start sysbody sys ->lower<=clock sys ->unpaired_releases_from Qz1e.entry_call start lower ->
saved_pair_words Qz1e.entry_call start lower ->
exists pub b bo rcs req count logs logdata stable data,
reached Qz1e.entry_call start receipt_alloc pub /\has_word pub(strlit "ntx")count /\
reached Qz1e.entry_call start beacon_call_site b /\reached beacon_call_site b sysbody sys /\
w2n bo+88<=w2n rcs /\w2n rcs+w2n count*16+16<=w2n logs /\
w2n logs+24<=w2n logdata /\w2n logdata+128<=w2n req /\
w2n req+128<=w2n stable /\w2n stable+24<=w2n data /\
output_fields b bo(w2n data+128)[(80,count);(72,stable);(56,req);(40,logs);(32,rcs);(64,n2w 0)] /\
installed_builder_regions b (w2n data+128) /\vector_words b logs logdata 0 16 /\ vector_words b stable data 0 16.
Proof.
intros D start Sys Cut U P.
destruct(initialized_request_count_zero input ctxt s0 k sys lower D Sys Cut U P)
as(s & hdr & bo & hp & fp & sp & At & Path & Bo & Low & Room & Ptr & Ord & Tab & Zero).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
assert(F0:output_fields s bo(w2n bo+88)[(64,n2w 0)]).
{ split;[exact Bo|split;[lia|split;[exists hp;exact(conj(proj1 Ptr)(conj Room(proj1(proj2 Ord))))|]]].
intros j x [E|[]];inversion E;subst;split;[lia|exact Zero]. }
destruct(both_receipt_vectors_at_builder s sys bo(path_mapped _ _ _ _ M At)F0 Path)
as(pub & b & rcs & req & count & logs & logdata & stable & data & Pub & Later & Count & T & Next &
Rcs & Amount & Logs & Logdata & Req & Stable & Fb & Lw & Sw & CountSlot).
pose proof(reached_trans _ _ _ _ _ _ At Pub)as Root.
pose proof(initialized_timed_receipt_count_size input ctxt s0 k lower D U P pub count Root
ltac:(pose proof(path_clock_bound _ _ _ _ Later);lia) Count)as Size.
assert(Bytes:w2n(array_bytes count)=w2n count*16+16).
{ unfold array_bytes,word_mul,word_add;rewrite !w2n_n2w.
change(dimword 64)with 18446744073709551616 in *;rewrite !N.mod_small by lia;lia. }
rewrite Bytes,N.add_assoc in Amount.
pose proof(reached_trans _ _ _ _ _ _ At T)as Full;pose proof(path_mapped _ _ _ _ M Full)as Mb.
pose proof(bal_site_arenas start b lower M (declaration_base _ _ _ D) U P Full ltac:(pose proof(path_clock_bound _ _ _ _ Next);lia))as Arena.
assert(AllFields:output_fields b bo(w2n data+128)[(80,count);(72,stable);(56,req);(40,logs);(32,rcs);(64,n2w 0)]).
{ destruct Fb as(G & LowB & H & Cells);split;[exact G|split;[exact LowB|split;[exact H|]]].
intros j x [E|I];[injection E as <- <-;split;[lia|exact CountSlot]|exact(Cells _ _ I)]. }
rewrite bal_site_shape in Next.
destruct(reach_first _ _ _ _ Next)as[(Bad & _)|(p & cal & E & R)];[discriminate Bad|];inversion E;subst.
{ pose proof(excluded_reach _ _ (proj1 header_excludes_system) bal_call _ _ _ (proj1 Mb) eq_refl R)as Bad;discriminate Bad. }
match goal with H:evaluate(bal_call,_)=(None,_) |- _=>pose proof(returning_bal_fields _ _ bo _ _ Mb Arena AllFields H)as AfterFields;
destruct(returning_builder_regions _ _ (w2n data+128) Mb Arena (proj1(proj2(proj2 Fb))) H)
as(Installed & edge & Floor & _ & _ & Keep) end.
destruct(reach_first _ _ _ _ R)as[(Bad & _)|(q & next & Sk & End)];[discriminate Bad|];inversion Sk;subst.
{ pose proof(excluded_reach _ _ (proj1 header_excludes_system) panLang.Skip _ _ _ (child_code _ _ _ _ (proj1 Mb) E) eq_refl End)as Bad;discriminate Bad. }
match goal with H:evaluate(panLang.Skip,_)=(None,_) |- _=>rewrite evaluate_eqn in H;injection H as <- end.
lazymatch type of Keep with forall a, _ ->memory ?fin a=_ =>
assert(Frame:output_publication_frame b fin (strlit "ntx") bo (w2n data+128))
by(split;[intros j w Ne H;unfold has_word;rewrite(discard_call_locals _ _ _ _ ltac:(eassumption));exact H|intros a _ EndA;apply Keep;lia]) end.
destruct(proj1(proj2(proj2 Fb)))as(h & _ & Bound & _);pose proof(w2n_lt h).
eexists pub,_,bo,rcs,req,count,logs,logdata,stable,data;split;[exact Root|split;[exact Count|]];split;[eapply reached_child;[eapply reached_child;[exact Full|exact E]|exact Sk]|].
refine(conj End(conj Rcs(conj Amount(conj Logs(conj Logdata(conj Req(conj Stable(conj AfterFields(conj Installed(conj _ _)))))))))).
- eapply published_vector_words;[exact Frame|lia|lia|lia|exact Lw].
- eapply published_vector_words;[exact Frame|lia|lia|lia|exact Sw].
Qed.
End Qz3850.

Module Qz3851.
Import Qz23 Qz31b.
Import SourceSemantics.
Import Qz450.
Import Qz2ac Qz4f Qz54.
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
Import Qz3 Qz1393 Qz18 Qz5d5 Qz81 Qz5 Qz1e Qz173 Qze3.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import Qzcc1 Qz2dfd Qzcb8 Qz1655 Qzc5c Qz2e64 Qz1400.
Local Abbreviation body:=(function_body guestFn_process_unchecked_system_transaction).

Import Qz2e00 Qz3850 Qzc5b Qz15ec Qz8c Qz1 Qzd4 Qzd1f Qz4a Qz150.
Definition allocation_count_at {F}(start b:state 64 F) bo:=
forall pub count,reached Qz1e.entry_call start receipt_alloc pub ->has_word pub(strlit "ntx")count ->
gas_cell b bo 80=panSem.Word count.

Theorem count_receipt_seeds input ctxt s0 k b bo arr pl rows n bs ws high en:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1e.entry_call start high ->saved_pair_words Qz1e.entry_call start high ->
reached Qz1e.entry_call start beacon_call_site b ->prior_withdrawal_catalog b bo arr pl rows n bs ws ->
reached Qz1e.entry_call start tx_body en ->high<=clock en ->
encoded_descriptor_seed start b bo arr /\receipt_vector_seed b bs pl rows n bo arr ws /\allocation_count_at start b bo.
Proof.
intros D start U P Rb Cat At T.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
pose proof(declaration_base _ _ _ D)as B.
destruct(reached_transaction_history_path start en M At)as(init0 & _ & _ & _ & _ & _ & Init0 & Through & _).
pose proof(path_clock_bound _ _ _ _ Through)as InitT.
destruct(before_loop_system_returns input ctxt s0 k init0 high bo 24 D M B U P Init0 ltac:(lia) ltac:(lia))
as(first & z0 & h0 & t0 & First & _ & RunB & _ & _ & Th0 & RunH & Tt0 & _).
pose proof(unique_beacon_call_state start first b (proj1 M) First Rb)as ->.
rewrite(proj2 beacon_call_shape)in RunB.
destruct(open_system_call2 b z0 beacon_args (proj1(path_mapped _ _ _ _ M Rb)) RunB)
as(ls0 & rv0 & fin0 & Done0 & -> & Reach0 & _).
set(sys:=set_locals ls0(dec_clock b))in *.
assert(Rsys:reached beacon_call_site b body sys).
{ rewrite(proj1 beacon_call_shape),(proj2 beacon_call_shape);eapply reached_trans;[|exact Reach0].
eapply reached_child;[apply reached_root|apply seq_left_run]. }
assert(Tsys:high<=clock sys)by(change(clock h0<=clock fin0)in Th0;pose proof(evaluate_clock _ _ _ _ Done0);pose proof(evaluate_clock _ _ _ _ RunH);lia).
pose proof(reached_trans _ _ _ _ _ _ Rb Rsys)as Root.
split.
- exact(first_encoded_descriptor_seed input ctxt s0 k sys high b b bs pl rows n bo arr ws D Root Tsys U P Rb eq_refl Cat).
- split;[exact(first_receipt_vector_geometry input ctxt s0 k sys high b b bs pl rows n bo arr ws D Root Tsys U P Rb eq_refl Cat)|].
destruct(named_beacon_vectors input ctxt s0 k sys high D Root Tsys U P)
as(pub & b' & out & rcs & req & cnt & logs & data & stable & data' & Pub & Count & At' & _ & _ & _ & _ & _ & _ & _ & (Output & _ & _ & Fields) & _).
pose proof(unique_beacon_call_state start b' b (proj1 M) At' Rb)as ->.
pose proof Cat as(_ & (idx & h & key & log & hdr & tab & _ & _ & _ & _ & _ & _ & _ & _ & (Bo & _) & _) & _).
rewrite Output in Bo;injection Bo as <-.
intros q n0 Rq Nq.
pose proof(unique_receipt_allocation start q pub(proj1 M)Rq Pub)as ->.
unfold has_word in Nq,Count;rewrite Count in Nq;injection Nq as <-.
exact(proj2(proj2(Fields 80 cnt (or_introl eq_refl)))).
Qed.

(* A single count controls both the descriptor array and the raw log header. *)
Theorem count_vector_order {F}(start b:state 64 F)bs pl rows n bo arr ws rcs:
receipt_vector_seed b bs pl rows n bo arr ws ->allocation_count_at start b bo ->
gas_cell b bo 32=panSem.Word rcs ->
exists raw stable,gas_cell b bo 40=panSem.Word raw /\gas_cell b bo 72=panSem.Word stable /\
(forall pub count,reached Qz1e.entry_call start receipt_alloc pub ->has_word pub(strlit "ntx")count ->
w2n rcs+w2n count*16+16<=w2n raw) /\w2n arr<=w2n stable.
Proof.
intros (rc & cnt & raw & data & stable & data' & (_ & _ & _ & Fields) & _ & _ & Size & _ & _ & Order & _) Counts Cell.
destruct(Fields 32 rc ltac:(cbn;tauto))as(_ & _ & Rc).
rewrite Rc in Cell;injection Cell as <-.
exists raw,stable;split;[exact(proj2(proj2(Fields 40 raw ltac:(cbn;tauto))))|].
split;[exact(proj2(proj2(Fields 72 stable ltac:(cbn;tauto))))|split;[|lia]].
intros pub count Pub Ntx.
pose proof(Counts pub count Pub Ntx)as E.
rewrite (proj2(proj2(Fields 80 cnt (or_introl eq_refl))))in E;injection E as <-;exact Size.
Qed.
End Qz3851.

Module Qz3852.
Import Qz37d9 Qz37db Qz369e Qz159.
Import Qz384b.
Import Qz3839.
Import Qz106c Qz44f Qz41a.
Import Qz3840 Qz3843.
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
Import Qz1612 Qz1c09 Qz20d6 Qzd4 Qz3 Qz17c Qz1 Qz1393 Qz44f Qz176c Qzd1b Qz1391 Qz18 Qz5d5 Qze1 Qz8c7 Qz81 Qz321f Qz3220 Qz5 Qzc08 Qz1e Qz8cb Qzce0 Qz159 Qz8f.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation sysbody:=(function_body guestFn_process_unchecked_system_transaction).

Import HostMemory.

Import Qz32ff Qz1777 Qz38a Qz1768.

Import Qz1656 Qzc0c Qz184 Qzc08 Qzc06 Qz670 Qzd4 Qz378 Qz1644 Qz29c Qz175 Qze0 Qzfc Qzd7f Qz8b8 Qz628 Qze3 Qz81 Qz54 Qzf7 Qz5ff Qzfe6.
Import Qz18 Qz2ac Qz173 Qz4f Qz5fa.
Import Qz1c6 Qz164a Qz1615.

Import Qz1649 Qz1061.

Import Qz351d.
Import Qze1.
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
Import Qz1c6 Qzc5b Qzd4 Qz144e Qze0 Qz18 Qz186f Qz382 Qz2ac Qz190a Qz81 Qz18dd Qz3504 Qzbfc Qzf7 Qz5 Qz1e Qzbb4 Qz38a Qz173 Qzfe5 Qz1908.
Open Scope N_scope.

Import Qz37cd Qz37ba Qz107e Qz8f2.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).


Import Qz37da Qz369e Qz36fd Qz366d Qz2c3a Qz2c29 Qz2c05 Qz2c39 Qz3221 Qz306c Qz1c09 Qz37aa Qz378f Qz369d Qz1051 Qz1631 Qzd57 Qz356d Qz10e3 Qz13a3 Qz11c8.


Import Qz1281 Qz10d5 Qz450 Qz23 Qz2c25 Qz31dc Qz2c1c Qz1768 Qze3 Qz5fa.


Import Qz3849 Qz384d Qz36a3 Qz36dd Qzc0d Qz1c3.
Import Qzc5c Qz176b Qz1050 Qz1400 Qz1638 Qz4ff Qz31b Qz1473 Qz876 Qz32a Qzcca Qz6ad Qzc74 Qz6ac Qz17c Qzcb8.
Import Qz1ef9 Qz140e.
Import Qz382a Qz384e Qz3829 Qz3827 Qz3677 Qz1750 Qz1822 Qz36fb Qz37bc Qzfda Qz3b3 Qz4a Qz1655 Qz160b Qz36fc.

Import Qz384a Qz3835 Qz384f Qz3834 Qz3851 Qz2e00 Qzcc1 Qz2dfd.

(* The catalog words and system addresses need to be framed only as
   far as the returned message. The two fee credits and the account
   cleanup are the only callees left to check in the receipt prefix. *)
Import Qz3848.
Definition count_payment_inputs (start:S) lower :=
forall bo arr pl rows n bs cell en fin rv,
block_places start bo pl bs cell ->
forall first rcs,reached Qz1e.entry_call start beacon_call_site first ->
prior_withdrawal_catalog first bo arr pl rows n bs cell ->
encoded_descriptor_seed start first bo arr ->gas_cell first bo 32=Word rcs ->
receipt_vector_seed first bs pl rows n bo arr cell ->allocation_count_at start first bo ->
reached Qz1e.entry_call start tx_body en ->
evaluate(tx_body,en)=(Some(panSem.Return rv),fin) ->lower<=clock fin ->
count_state start en bo arr pl rows n bs cell ->
forall site ls mid val caller z,caller_path process_message_binding invoke_message site tx_body en ->
reached tx_body en invoke_message site ->
Qz81.entry_call site(strlit "process_message_call")[Var Local(strlit "m")]message_wrapper ls One ->
evaluate(message_wrapper,set_locals ls(dec_clock site))=(Some(panSem.Return val),mid) ->
lower<=clock mid ->caller=set_var(strlit "out")val(set_locals(locals site)mid) ->
reached tx_body en message_continuation caller ->
evaluate(message_continuation,caller)=(Some(panSem.Return rv),z) ->lower<=clock z ->
forall u mark,reached message_continuation caller system_incorporate_call u ->
evaluate(system_incorporate_call,u)=(None,mark) ->lower<=clock mark ->
(exists cut,evaluate(receipt_prefix,caller)=(None,cut) /\state_frame cut=state_frame u /\clock cut=clock u) ->

selected_scan en bo bs arr /\payment_scan start en caller u bs pl rows n bo arr /\
(forall a,system_early_catalog_cells pl bo a ->memory caller a=memory en a) /\
address_passed start en caller pl bs /\
field_word bo rcs caller /\
loop_cache_layout start caller bo arr pl rows n bs.

Theorem count_returns_from_payment input ctxt s0 k lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
count_payment_inputs start lower ->later_transaction_returns start lower.
Proof.
intros D start U P Work.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
refine(count_returns_from_inputs input ctxt s0 k lower D U P _).
intros bo arr pl rows n bs cell en fin rv (Places & first & Rb & Cat) Root Tx Cut State
site ls mid val caller z Path Seen Entry Body Time Name Visit End Tz u mark Reach Inc Tmark Prefix.
pose proof(evaluate_clock _ _ _ _ Tx)as Bound.
destruct(count_receipt_seeds input ctxt s0 k first bo arr pl rows n bs cell lower en D U P Rb Cat Root ltac:(lia))as(Seed & Vectors & Ntx).
pose proof Seed as(pub & count & txs & rcs & _ & _ & (_ & _ & _ & Fields) & _).
destruct(Fields 32 rcs ltac:(cbn;tauto))as(_ & _ & Cell).
destruct(Work bo arr pl rows n bs cell en fin rv Places first rcs Rb Cat Seed Cell Vectors Ntx Root Tx Cut State
site ls mid val caller z Path Seen Entry Body Time Name Visit End Tz u mark Reach Inc Tmark Prefix)
as(Sel & Scan & Count & After & Init & Layout).
destruct(count_initial_order input ctxt s0 k lower en bo arr pl rows n bs cell D U P Places Root ltac:(lia) State)as((PlSpot & _) & KeyBound & Sk).
pose proof Places as(_ & _ & _ & _ & _ & _ & _ & _ & _ & Order).
pose proof State as(((((_ & _ & PlBs & _) & (idx & hh & key & j & bs0 & tab & _ & _ & _ & _ & _ & _ & _ & Gap & (Bo & _) & _) & _) & _) & _) & _).
pose proof(low_spot_up start pl bo PlSpot ltac:(lia))as BoSpot.
pose proof(path_code _ _ (proj1 M) _ _ Root)as C.
assert(Above:forall hp,heap_ptr_at site hp ->w2n arr<=w2n hp).
{ destruct(count_scan_origin start en bo arr pl rows n bs cell M (declaration_base _ _ _ D) Root State)
as(buf & v & prev & Inner & hp0 & registry & oldRegions & private &
(_ & _ & _ & (top & Pt & _ & Max & _) & _) & _).
destruct State as((((_ & _ & (h & l & buf' & items & index & H & _ & _ & _ & Low & High & _) & _) & _) & _) & _).
unfold heap_ptr_at in H,Pt;rewrite Pt in H;injection H as <-.
exact(count_invocation_heap en site arr top C Seen Pt ltac:(lia) Max). }
pose proof(eq_trans(proj2(reached_keeps_key _ _ (proj1 block_output_name_checked) _ _ _ _ C
(eq_refl:keeps_key(strlit "bo")outside_block_callers tx_body=true) Visit))Bo)as Bc.
pose proof(reached_trans _ _ _ _ _ _ Root Seen)as RSite.
assert(Msg:reached Qz1e.entry_call start message_wrapper(set_locals ls(dec_clock site)))
by(eapply reached_child;[exact RSite|eapply bound_run;exact Entry]).
destruct(message_buffer_allocated _ _ _ (path_code _ _ (proj1 M) _ _ Msg) Body)as(out & -> & Ptr & _).
destruct Prefix as(cut & Run & Frame & Clock).
pose proof(evaluate_clock _ _ _ _ Inc)as Tinc.
pose proof(reached_trans _ _ _ _ _ _ Root Visit)as Cont.
pose proof(payment_helper_tables input ctxt s0 k lower caller cut D M (declaration_base _ _ _ D)
Cont U P Run ltac:(lia) en bs pl rows n bo arr cell u Root State Sel Scan)as Steps.
assert(Exits:count_account_steps start caller lower bs pl rows n bo arr).
{ intros body K x y ret R E T. pose proof(evaluate_clock _ _ _ _ E)as L.
refine(count_helper_exit input ctxt s0 k lower x y body ret bs pl rows n bo arr D U P
(path_mapped _ _ _ _ (path_mapped _ _ _ _ M Cont) R) _ K E T
(count_helper_from_tables start en caller x body bo arr pl rows n bs cell C Places State Sk Visit R
(Steps body K x R))).
intros ->;exact(count_lookup_source start caller x (proj1 M) Cont R). }
assert(Leaves:forall tx outer src,directory_leafs caller tx outer src).
{ intros tx0 outer src body K x y ret R E.
pose proof(reached_return_time _ _ _ _ R)as Cost;rewrite Run,E in Cost;cbn[snd]in Cost.
pose proof(evaluate_clock _ _ _ _ E)as L.
refine(count_helper_live input ctxt s0 k lower x y body ret bs pl rows n bo arr D U P
(path_mapped _ _ _ _ (path_mapped _ _ _ _ M Cont) R) _ K E ltac:(lia)
(count_helper_from_tables start en caller x body bo arr pl rows n bs cell C Places State Sk Visit R
(Steps body K x R)) tx0 outer src).
intros ->;exact(count_lookup_source start caller x (proj1 M) Cont R). }
assert(Scratch:keccak_scratch_layout caller sponge_state_address sponge_pad_address sponge_frontier).
{ rewrite Name;exact(proj2(returned_receipt_sponge start _ mid out M (declaration_base _ _ _ D) Msg Body)). }
pose proof(proj1 PlSpot)as Front.
destruct(payment_scan_inputs start en caller u bo arr pl rows n bs cell M (declaration_base _ _ _ D)
Root State (reached_trans _ _ _ _ _ _ Visit Reach) Order KeyBound Reach ltac:(lia) Scratch (path_mapped _ _ _ _ M Cont) cut Run Frame Leaves
(payment_packet_facts input ctxt s0 k lower caller cut D M (declaration_base _ _ _ D) Cont U P Run ltac:(lia) u Frame bs pl rows n bo arr) Sel Scan)as(Sites & Link).
split;[exact Sel|split;[exact Sites|split;[exact Link|]]].
pose proof(count_account_calls start caller cut lower bs pl rows n bo arr
(path_mapped _ _ _ _ M (reached_trans _ _ _ _ _ _ Root Visit)) Run ltac:(lia) Exits)as Accounts.
subst caller.
pose proof(count_prefix_words start first site mid cut u ls out lower bo arr pl rows n bs rcs M
(declaration_base _ _ _ D) U P RSite Entry Body Time (reached_trans _ _ _ _ _ _ Root Visit)
Run Frame Bc BoSpot Order (Above out Ptr) Seed Cell Init Layout Accounts)as Keep.
split.
- intros a A;refine(eq_trans (Keep a _ _) (Count a A)).
+ apply(low_spot_up start pl a PlSpot).
destruct A as[<-|[<-|[<-|[<-|[]]]]];rewrite frame_slot_offset by(pose proof(w2n_lt arr);lia);lia.
+ destruct A as[<-|[<-|[<-|[<-|[]]]]];unfold count_cell;
first[solve[right;auto]|left;rewrite frame_slot_offset by(pose proof(w2n_lt arr);lia);lia].
- intros b key0 a R K Lookup Spot Lo Hi.
assert(CA:count_cell bs bo a)by(left;lia).
exact(eq_trans(Keep a Spot CA)(After b key0 a R K Lookup Spot Lo Hi)).
Qed.
End Qz3852.

Module Qz3853.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qz111f Qz107e Qz114b Qz114a Qz1180 Qz1390 Qz1391 Qz10e3 Qzd57 Qzc65 Qzc70 Qz383 Qz81 Qz159 Qz4a Qz450 Qz31b Qz5d5 Qz54 Qz8de Qz51 Qz44f Qz18 Qz1e Qz5 Qz3 Qze1 Qz2ac Qz5f7 Qz4f Qz63 Qze78 Qz17c Qz6ac Qzd1f Qz3ab Qzce2 Qzc01 Qzcd7.
Open Scope N_scope.

Import Qz670 Qz8c Qzd4 Qz1393 Qz15ef Qz15f0.

Import Qz15f1 Qze6 Qzfed Qz1615 Qz1617 Qzfe6 Qz615.

Import Qz1619 Qzce2 Qzc01 Qzd50.
Import Qz1618 Qzc09 Qzc06 Qzc08 Qz10e1 Qz10e0 Qzd5d Qzd63 Qz6a5 Qzc0c Qz6aa Qz116d Qz107e.
Import Qz161a Qzd60 Qz10e4 Qzed2 Qz1180.
Import Qz1643 Qz161b.
Import Qz2e48 Qz3845 Qz1620 Qz1656 Qz1044.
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
Import Qze1 Qz23 Qz18cb Qz1773 Qzc14 Qz144c Qzc5f Qz144b Qz101e Qz1011 Qzc5b Qz81 Qz31e Qz1010 Qz1 Qz1e Qz18 Qz5 Qz3 Qze3 Qz450 Qz5d5 Qz6f8 Qz8ad Qz4f Qz159 Qz67 Qz18d3.

Import Qz104d Qz32b Qz31f Qz1c3 Qzfdf Qz51 Qz50 Qz8c Qzd4 Qz44f Qz330 Qz44a Qzfda Qz17c Qz4a.
Import Qz18d4 Qz1c2 Qz173 Qzc5a.
Import Qz18e1 Qz18e2 Qz323 Qz2ac Qz18e3 Qz41a Qz38a.
Import Qz64f Qz1443 Qzfe7 Qz600 Qz18dd Qz18d9 Qz1934 Qz3ad Qz3ac Qz3ab Qzfec Qzfea Qz64e.
Import Qz1453 Qz9e Qz18de Qz18df Qze0 Qz54.
Import Qz1454 Qz1938 Qz1939 Qz193a Qzbb3 Qzbb4 Qz1906 Qz18d5 Qz18d7 Qzb5b.
Import Qz144e Qz18b6 Qz770 Qzded Qz74 Qz150.

Import Qz193b Qz193c Qz105c Qz105e Qz1044 Qz1058 Qz710 Qzfeb.

Import Qz193d Qz104c Qzfe9.
Import Qz1947 Qz1946 Qz1128 Qz184 Qz1af.
Import Qz1948 Qz40 Qz2d2 Qz69f.
Import Qz1c Qz64.
Import Qz1949 Qz5f3 Qz1c5 Qz318.
Import Qz4f9.
Import Qz194d Qz2e49 Qz2e48 Qz1371 Qz378.
Import Qz2e4b Qz164d Qz2e4e Qz2e4f Qz1623.
Import Qz2e50 Qz194f Qz2e51 Qz2e4a Qz164b Qzfe6 Qzfc ProtectedGlobal Qz2b5 Qz382 Qz194e Qz194c Qze50 Qz1393.
Import Qz2e52 Qz1043.
Import HostMemory.
Import Qz194a Qz17c.

Import Qz2e57.

Import Qz3675 Qz3676 Qz670 Qzc08 Qz3220 Qzc0d Qz1643 Qz3677 Qz3678 Qz1104 Qz1147 Qz1767 Qz2e4a Qz194b Qz114d.
Local Opaque evaluate guestAst guest_table.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import Qz3846 Qz3847 Qz3845 Qz161a.

(* The state of loop_vectors with every witness named, so that a frame keeps the same vectors. *)
Definition vectors_at (s:S) hp bo arr pl rows n bs c raw rdata rn rcap stable sdata sn scap:=
let V:=vector_regions raw rdata rcap stable sdata scap in
heap_ptr_at s hp /\prior_withdrawal_catalog s bo arr pl rows n bs c /\
leaf_table_slot s bo 40 raw /\leaf_table_slot s bo 72 stable /\
vector_fits s raw rdata rn rcap hp /\vector_fits s stable sdata sn scap hp /\
segment_apart raw 24 stable 24 /\segment_apart rdata (8*rcap) stable 24 /\
region_catalog s hp bs bo arr c V /\cache_clear s hp arr V.

Lemma vectors_at_loop (s:S) hp bo arr pl rows n bs c raw rdata rn rcap stable sdata sn scap:
vectors_at s hp bo arr pl rows n bs c raw rdata rn rcap stable sdata sn scap ->
loop_vectors s bo arr pl rows n bs.
Proof. intros V;exists c,raw,rdata,rn,rcap,stable,sdata,sn,scap,hp;exact V. Qed.

Definition header_word (l a:word 64):=exists off,(off=0 \/off=8 \/off=16) /\a=(l+n2w off)%w.

(* Every word that vectors_at reads. *)
Definition vector_loop_read (s:S)hp bs pl rows n bo arr c raw stable a:=
catalog_read_word s hp bs pl rows n bo arr c a \/a=(bo+n2w 40)%w \/a=(bo+n2w 72)%w \/
header_word raw a \/header_word stable a.

Lemma cache_rows_in_catalog (s:S)hp bs pl rows n bo arr c a:
cache_row_read s hp bs pl rows n bo arr a ->catalog_read_word s hp bs pl rows n bo arr c a.
Proof.
intros [w W|log buf items tab b len w G B I Sg W];[now apply read_block|].
eapply read_table;[exact(proj1(proj1 G tab I))|exact Sg|exact W|left;eauto 7].
Qed.

(* Cache arrays of the later state are arrays of the earlier one, or newly allocated. *)
Definition cache_origin (s t:S)(hp top arr:word 64):=
forall world item,witness_storage_cache t top world item ->
forall b len,instance_segments item b len ->w2n arr+128<=w2n b ->
w2n hp<=w2n b \/exists w old,witness_storage_cache s hp w old /\instance_segments old b len.

Lemma vector_fits_keep (s t:S) l data count cap hp top:
(forall a,header_word l a ->memory t a=memory s a) ->w2n hp<=w2n top<=w2n heap_limit ->
vector_fits s l data count cap hp ->vector_fits t l data count cap top.
Proof.
intros Keep Span ((A & B & C) & Pos & Sz & Hd & End);split;[|repeat split;first[assumption|lia]].
unfold vector_words,gas_cell in *;split;[|split];rewrite Keep;try assumption;
match goal with |-header_word l(l+n2w ?o)%w=>exists o;auto end.
Qed.

Lemma vector_regions_fit (s:S) hp bo arr pl rows n bs c raw rdata rn rcap stable sdata sn scap b len:
vectors_at s hp bo arr pl rows n bs c raw rdata rn rcap stable sdata sn scap ->
vector_regions raw rdata rcap stable sdata scap b len ->w2n b+len<=w2n hp.
Proof.
intros (_ & _ & _ & _ & (_ & _ & _ & R1 & R2) & (_ & _ & _ & S1 & S2) & _) [(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]];lia.
Qed.

Theorem vectors_at_frame (s t:S) hp top bo arr pl rows n bs c raw rdata rn rcap stable sdata sn scap:
mapped s ->w2n bs+80<=w2n bo ->
vectors_at s hp bo arr pl rows n bs c raw rdata rn rcap stable sdata sn scap ->
heap_ptr_at t top ->w2n hp<=w2n top<=w2n heap_limit ->memaddrs t=memaddrs s ->be t=be s ->
(forall k,List.In k decoder_catalog_globals ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->
(forall a,vector_loop_read s hp bs pl rows n bo arr c raw stable a ->memory t a=memory s a) ->
cache_origin s t hp top arr ->
vectors_at t top bo arr pl rows n bs c raw rdata rn rcap stable sdata sn scap.
Proof.
intros M Order At Top Span D B Keys Keep Origin.
pose proof(fun b len=>vector_regions_fit _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ b len At)as Fit.
destruct At as(H & Cat & SlotR & SlotS & FitR & FitS & Heads & Tail & (Low & Rows & Index & W) & Cache).
destruct W as(dir & parts & records & zones & buf & floor & W & Protect).
set(V:=vector_regions raw rdata rcap stable sdata scap)in *.
assert(BsHp:w2n bs+80<=w2n hp).
{ assert(R:V raw 24)by(left;auto);pose proof(Low raw 24 R);pose proof(Fit raw 24 R);lia. }
pose proof Cat as(_ & _ & Idx & _).
pose proof W as(Dir & Views & Addr & Range & Buf & KeyEnd & Block & Cell & Buffer & KeyReg).
assert(PeerKeep:forall log buf0 items,instance_group s hp (buffer_block_regions bs pl rows n log bo arr buf0)items ->
List.Forall2(represents_block_row s bs)(block_rows++[account_index_table])items ->
forall q,List.In q items ->instance_ready s hp q ->
forall b len,instance_segments q b len ->forall a,contained_word b len a ->memory t a=memory s a).
{ intros;apply Keep;left;apply cache_rows_in_catalog;eapply cache_segment;eassumption. }
assert(HeadKeep:forall a,contained_word bs 80 a ->memory t a=memory s a)
by(intros;apply Keep;left;apply read_block;assumption).
assert(IndexKeep:forall q,FLOOKUP(globals s)(builder_index_name false)=Some(ValWord(table_address q)) ->
instance_ready s hp q ->forall b len,instance_segments q b len ->forall a,contained_word b len a ->memory t a=memory s a)
by(intros;apply Keep;left;eapply read_table;[eassumption|eassumption|eassumption|right;left;assumption]).
assert(DirKeep:forall b len,directory_read_piece s hp dir parts records zones b len ->
forall a,contained_word b len a ->memory t a=memory s a)
by(intros;apply Keep;left;eapply read_directory;eassumption).
assert(Name:forall k,List.In k decoder_catalog_globals ->FLOOKUP(globals t)k=FLOOKUP(globals s)k)by exact Keys.
assert(Kin:forall k,List.In k [strlit "journal";strlit "bal_key_buf";strlit "bal_accounts";builder_index_name false] ->
FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros k I;apply Name;unfold decoder_catalog_globals;cbn[List.In]in I |-*;tauto. }
assert(Next:prior_withdrawal_catalog t bo arr pl rows n bs c).
{ refine(selected_directory_frame s t bo arr pl rows n bs c hp top dir parts records zones buf floor M H Top Span D B
_ _ HeadKeep PeerKeep IndexKeep _ W DirKeep Keys Cat).
- intros off O;apply Keep;left;apply read_payload,O.
- intros off O;apply Keep;left;apply read_output,O.
- intros tab0 Slot arrays Ready b len Sg a I.
destruct Idx as(h1 & log1 & buf0 & items & r & Old1 & _ & _ & _ & _ & _ & R & Group & _).
unfold heap_ptr_at in Old1;rewrite H in Old1;injection Old1 as <-.
destruct(row_binding_member s bs _ items account_index_table R ltac:(apply in_or_app;right;now left))
as(pre & peer & post & Formula & (Cl & Width & Stride)).
assert(In:List.In peer items)by(rewrite Formula;apply in_or_app;right;now left).
assert(PE:instance_ready s hp peer)by exact(proj1(proj1 Group peer In)).
assert(A:table_address peer=tab0).
{ destruct Cl as(_ & X);change(gas_cell s bs 72=Word(table_address peer))in X;congruence. }
assert(E:address_table tab0 arrays=peer)by(apply(reusable_address_unique s hp hp _ _
(fresh_instance_is_reusable s hp _ Ready)(fresh_instance_is_reusable s hp peer PE));exact(eq_sym A)).
rewrite E in Sg;exact(PeerKeep log1 buf0 items Group R peer In PE b len Sg a I). }
assert(NewDir:catalog_directory t top dir parts records zones).
{ refine(catalog_directory_piece_frame s t hp top dir parts parts records zones Dir M D B Top (proj1 Span)(or_introl eq_refl) _ DirKeep).
apply Kin;cbn;tauto. }
split;[exact Top|split;[exact Next|]].
split;[split;[rewrite D;exact(proj1 SlotR)|unfold gas_cell;rewrite Keep by(right;now left);exact(proj2 SlotR)]|].
split;[split;[rewrite D;exact(proj1 SlotS)|unfold gas_cell;rewrite Keep by(right;right;now left);exact(proj2 SlotS)]|].
split;[apply(vector_fits_keep s t _ _ _ _ hp top);[intros;apply Keep;right;right;right;now left|exact Span|exact FitR]|].
split;[apply(vector_fits_keep s t _ _ _ _ hp top);[intros;apply Keep;do 4 right;assumption|exact Span|exact FitS]|].
split;[exact Heads|split;[exact Tail|split]].
- split;[exact Low|split;[|split]].
+ exact(catalog_rows_keep s t bs pl rows n bo arr c hp _ Cat H D B (fun a R=>Keep a(or_introl(cache_rows_in_catalog _ _ _ _ _ _ _ _ c a R))) Rows).
+ intros r Nm Ready.
destruct Idx as(h1 & log1 & buf0 & items & r0 & Old1 & _ & _ & _ & _ & _ & _ & _ & _ & _ & Nm0 & _ & _ & Ready0 & _).
unfold heap_ptr_at in Old1;rewrite H in Old1;injection Old1 as <-.
assert(ReadyT:instance_ready t top r0).
{ destruct Ready0 as(Base & Wd & Wide & Content);split;[exact Base|split;[exact Wd|split;[exact Wide|]]].
refine(table_contents_frame s t hp top _ _ _ (table_lanes r0) _ Content (proj1 Span) Wd eq_refl D B _).
intros b len a Seg Word;exact(IndexKeep r0 Nm0 (conj Base(conj Wd(conj Wide Content))) b len Seg a Word). }
assert(E:r=r0).
{ apply(reusable_address_unique t top top r r0 (fresh_instance_is_reusable t top r Ready)(fresh_instance_is_reusable t top r0 ReadyT)).
rewrite(Kin(builder_index_name false))in Nm by(cbn;tauto);rewrite Nm0 in Nm;injection Nm as E;now symmetry. }
subst r;exact(Index r0 Nm0 Ready0).
+ exists dir,parts,records,zones,buf,floor;split;[|exact Protect].
split;[exact NewDir|split;[|split;[exact Addr|split;[lia|]]]].
* refine(proj2(catalog_index_piece_frame s t bs pl rows n bo arr hp top H Top (proj1 Span) _ D B HeadKeep PeerKeep IndexKeep
(Kin _ _)(Kin _ _)(Kin _ _) Idx) parts records zones Views);first[exact BsHp|cbn;tauto].
* split;[rewrite Kin by(cbn;tauto);exact Buf|auto].
- intros world item Live b len Seg High p k In.
destruct(Origin world item Live b len Seg High)as[New|(w & old & Was & Segment)].
+ pose proof(Fit p k In);unfold segment_apart;lia.
+ exact(Cache w old Was b len Segment High p k In).
Qed.
End Qz3853.

Module Qz3854.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qz111f Qz107e Qz114b Qz114a Qz1180 Qz1390 Qz1391 Qz10e3 Qzd57 Qzc65 Qzc70 Qz383 Qz81 Qz159 Qz4a Qz450 Qz31b Qz5d5 Qz54 Qz8de Qz51 Qz44f Qz18 Qz1e Qz5 Qz3 Qze1 Qz2ac Qz5f7 Qz4f Qz63 Qze78 Qz17c Qz6ac Qzd1f Qz3ab Qzce2 Qzc01 Qzcd7.
Open Scope N_scope.

Import Qz670 Qz8c Qzd4 Qz1393 Qz15ef Qz15f0.

Import Qz15f1 Qze6 Qzfed Qz1615 Qz1617 Qzfe6 Qz615.

Import Qz1619 Qzce2 Qzc01 Qzd50.
Import Qz1618 Qzc09 Qzc06 Qzc08 Qz10e1 Qz10e0 Qzd5d Qzd63 Qz6a5 Qzc0c Qz6aa Qz116d Qz107e.
Import Qz161a Qzd60 Qz10e4 Qzed2 Qz1180.
Import Qz1643 Qz161b.
Import Qz2e48 Qz3845 Qz1620 Qz1656 Qz1044.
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
Import Qze1 Qz23 Qz18cb Qz1773 Qzc14 Qz144c Qzc5f Qz144b Qz101e Qz1011 Qzc5b Qz81 Qz31e Qz1010 Qz1 Qz1e Qz18 Qz5 Qz3 Qze3 Qz450 Qz5d5 Qz6f8 Qz8ad Qz4f Qz159 Qz67 Qz18d3.

Import Qz104d Qz32b Qz31f Qz1c3 Qzfdf Qz51 Qz50 Qz8c Qzd4 Qz44f Qz330 Qz44a Qzfda Qz17c Qz4a.
Import Qz18d4 Qz1c2 Qz173 Qzc5a.
Import Qz18e1 Qz18e2 Qz323 Qz2ac Qz18e3 Qz41a Qz38a.
Import Qz64f Qz1443 Qzfe7 Qz600 Qz18dd Qz18d9 Qz1934 Qz3ad Qz3ac Qz3ab Qzfec Qzfea Qz64e.
Import Qz1453 Qz9e Qz18de Qz18df Qze0 Qz54.
Import Qz1454 Qz1938 Qz1939 Qz193a Qzbb3 Qzbb4 Qz1906 Qz18d5 Qz18d7 Qzb5b.
Import Qz144e Qz18b6 Qz770 Qzded Qz74 Qz150.

Import Qz193b Qz193c Qz105c Qz105e Qz1044 Qz1058 Qz710 Qzfeb.

Import Qz193d Qz104c Qzfe9.
Import Qz1947 Qz1946 Qz1128 Qz184 Qz1af.
Import Qz1948 Qz40 Qz2d2 Qz69f.
Import Qz1c Qz64.
Import Qz1949 Qz5f3 Qz1c5 Qz318.
Import Qz4f9.
Import Qz194d Qz2e49 Qz2e48 Qz1371 Qz378.
Import Qz2e4b Qz164d Qz2e4e Qz2e4f Qz1623.
Import Qz2e50 Qz194f Qz2e51 Qz2e4a Qz164b Qzfe6 Qzfc ProtectedGlobal Qz2b5 Qz382 Qz194e Qz194c Qze50 Qz1393.
Import Qz2e52 Qz1043.
Import HostMemory.
Import Qz194a Qz17c.

Import Qz2e57.

Import Qz3675 Qz3676 Qz670 Qzc08 Qz3220 Qzc0d Qz1643 Qz3677 Qz3678 Qz1104 Qz1147 Qz1767 Qz2e4a Qz194b Qz114d.
Local Opaque evaluate guestAst guest_table.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import Qz3846 Qz3847 Qz3853 Qz366f Qz1c09 Qz20d6 Qz1620 Qz10e0 Qzd5d Qzd57 Qzd4f.

(* A catalog reads nothing below the payload record. *)
Lemma catalog_read_word_above (s:S)hp bs pl rows n bo arr c lo:
heap_ptr_at s hp ->prior_withdrawal_catalog s bo arr pl rows n bs c ->
lo<=w2n pl ->lo<=w2n bo ->w2n bs+80<=w2n bo ->
forall a,catalog_read_word s hp bs pl rows n bo arr c a ->lo<=w2n a.
Proof.
intros H Cat Pl Bo Order a R.
pose proof Cat as((_ & PlLow & PlEnd & _) & (idx & h0 & key & log0 & hdr & tab0 & _ & _ & _ & _ & _ & _ & _ & BoEnd & _) &
(h & log & buf & items & r & Ptr & _ & _ & _ & BufLo & BufHi & Bind & Group & _ & Bounds & Name & _ & RLow & RReady & _) & _).
unfold heap_ptr_at in Ptr;rewrite H in Ptr;injection Ptr as <-.
assert(Small:w2n bo+88<dimword 64)by(pose proof(w2n_lt arr);lia).
assert(Row:forall q,List.In q items ->w2n bs+80<=w2n(table_address q)).
{ intros q In;pose proof(proj1 Group q In)as(Ready & Sep).
assert(Seg:instance_segments q(table_address q)88)by(left;split;reflexivity).
assert(Own:buffer_block_regions bs pl rows n log bo arr buf(n2w 88)(w2n bs+80-88))
by(unfold buffer_block_regions,withdrawal_block_regions;right;right;right;right;right;auto).
pose proof(Sep _ _ _ _ Own Seg)as Apart.
unfold segment_apart in Apart;change(w2n(n2w 88:word 64))with 88 in Apart.
pose proof(proj1 Ready)as Min;unfold sourceBase in Min;lia. }
destruct R as[off O|off O|a I|tab b len a Ready Seg I Which|dir parts records zones floor b len a Dir Views Address Floor Cell Piece I].
- destruct O as[->| ->];rewrite frame_slot_offset by lia;lia.
- destruct O as[->| ->];rewrite frame_slot_offset by lia;lia.
- unfold contained_word in I;lia.
- pose proof(instance_segment_after_header s hp tab Ready b len Seg)as Head.
enough(w2n bs+80<=w2n(table_address tab))by(unfold contained_word in I;lia).
destruct Which as[(log1 & buf1 & xs & G1 & B1 & In)|[Nm|(d & arrays & Slot & ->)]].
+ assert(xs=items)by(exact(bound_instance_list_unique s hp hp bs _ xs items B1 Bind
(fun q Q=>proj1(proj1 G1 q Q))(fun q Q=>proj1(proj1 Group q Q)))).
subst xs;exact(Row tab In).
+ rewrite Name in Nm;injection Nm as E;rewrite <-E;lia.
+ destruct(row_binding_member s bs _ items account_index_table Bind ltac:(apply in_or_app;right;now left))
as(pre & peer & post & Formula & ((_ & X) & _)).
change(gas_cell s bs 72=Word(table_address peer))in X;rewrite X in Slot;injection Slot as E.
change(table_address(address_table d arrays))with d;rewrite <-E.
apply Row;rewrite Formula;apply in_or_app;right;now left.
- pose proof(catalog_read_piece_floor s hp dir parts records zones floor
(proj2(proj2(proj2(proj2(proj2 Dir))))) Address b len Piece).
unfold contained_word in I;lia.
Qed.

(* The entry cache names one cache; if its words survive, no other cache can appear. *)
Lemma entry_cache_origin (start s t:S)hp top bs arr:
entry_cache start s bs arr ->heap_ptr_at s hp ->w2n hp<=w2n top ->memaddrs t=memaddrs s ->be t=be s ->
FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals s)(strlit "ws") ->
(forall a,w2n sponge_frontier<=w2n a ->w2n a+8<=w2n hp ->w2n a+8<=w2n bs \/w2n arr+128<=w2n a ->memory t a=memory s a) ->
cache_origin s t hp top arr.
Proof.
intros (h & world & item & Ptr & Work & Cache & Place & Gap) H Grow D B Name Keep w q Live b len Seg High.
unfold heap_ptr_at in Ptr;rewrite H in Ptr;injection Ptr as <-.
pose proof Work as(Low & _).
pose proof(cache_regions_fit s hp world item (N.le_trans sourceBase (w2n sponge_frontier) _ ltac:(vm_compute;discriminate) Low) Cache)as Fit.
pose proof Cache as(_ & (_ & Slot) & _ & Room & Ready).
destruct Place as(lo & hi & Min & Forest).
pose proof Forest as(tab & _ & _ & _ & _ & Eq & End & _).
unfold gas_cell in Slot;rewrite Eq in Slot;injection Slot as ->.
assert(Next:witness_storage_cache t top world item).
{ refine(cache_regions_frame s t hp top world item Cache Grow Name D B _).
intros p k a Reg [L R];specialize(Fit p k Reg);apply Keep;[|lia|].
- destruct Reg as[(-> & ->)|Sg];[lia|].
pose proof(instance_segment_after_header s hp item Ready p k Sg);lia.
- destruct Reg as[(-> & ->)|Sg];[left;lia|destruct(Gap p k Sg)as[E|(E & _)];lia]. }
destruct Next as(W1 & (_ & S1) & _ & _ & R1).
destruct Live as(W2 & (_ & S2) & _ & _ & R2).
rewrite W1 in W2;injection W2 as <-;rewrite S1 in S2;injection S2 as E.
assert(q=item)by exact(reusable_address_unique t top top q item (fresh_instance_is_reusable t top q R2)
(fresh_instance_is_reusable t top item R1)(eq_sym E)).
subst q;right;exists world,item;exact(conj Cache Seg).
Qed.

Theorem vectors_at_window (start s t:S) hp top bo arr pl rows n bs c raw rdata rn rcap stable sdata sn scap (hit:word 64->Prop):
mapped s ->w2n bs+80<=w2n bo ->w2n sponge_frontier<=w2n pl ->
entry_cache start s bs arr ->
vectors_at s hp bo arr pl rows n bs c raw rdata rn rcap stable sdata sn scap ->
heap_ptr_at t top ->w2n hp<=w2n top<=w2n heap_limit ->memaddrs t=memaddrs s ->be t=be s ->
(forall k,List.In k decoder_catalog_globals ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->
FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals s)(strlit "ws") ->
(forall a,w2n sponge_frontier<=w2n a ->w2n a+8<=w2n hp ->~hit a ->memory t a=memory s a) ->
(forall a,hit a ->w2n bo<=w2n a /\w2n a+8<=w2n arr) ->
(forall a,hit a ->~vector_loop_read s hp bs pl rows n bo arr c raw stable a) ->
vectors_at t top bo arr pl rows n bs c raw rdata rn rcap stable sdata sn scap /\
forall P,represented_rows s bs P ->represented_rows t bs P.
Proof.
intros M Order Front Live At Top Span D B Keys Ws Keep Where Miss.
pose proof(fun b len=>vector_regions_fit _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ b len At)as Fit.
pose proof At as(H & Cat & _ & _ & _ & _ & _ & _ & (Low & _) & _).
assert(PlBs:w2n pl+64<=w2n bs)by(pose proof Cat as((_ & _ & E & _) & _);exact E).
assert(Raw:vector_regions raw rdata rcap stable sdata scap raw 24)by(left;auto).
assert(Stb:vector_regions raw rdata rcap stable sdata scap stable 24)by(right;right;left;auto).
pose proof(Low _ _ Raw);pose proof(Low _ _ Stb);pose proof(Fit _ _ Raw);pose proof(Fit _ _ Stb).
assert(Hd:forall l a,w2n bo+88<=w2n l ->w2n l+24<=w2n hp ->header_word l a ->w2n sponge_frontier<=w2n a /\w2n a+8<=w2n hp).
{ intros l a Lo Hi (off & O & ->);destruct O as[->|[->| ->]];rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia. }
assert(Reads:forall a,vector_loop_read s hp bs pl rows n bo arr c raw stable a ->memory t a=memory s a).
{ intros a R;enough(w2n sponge_frontier<=w2n a /\w2n a+8<=w2n hp)by(apply Keep;[tauto|tauto|exact(fun X=>Miss a X R)]).
destruct R as[R|[->|[->|[R|R]]]].
+ split;[exact(catalog_read_word_above s hp bs pl rows n bo arr c _ H Cat Front ltac:(lia) Order a R)|
exact(catalog_read_word_below s hp bs pl rows n bo arr c H Cat a R)].
+ rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
+ rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
+ exact(Hd raw a ltac:(lia) ltac:(lia) R).
+ exact(Hd stable a ltac:(lia) ltac:(lia) R). }
split.
2:{ intros P;exact(catalog_rows_keep s t bs pl rows n bo arr c hp P Cat H D B
(fun a R=>Reads a(or_introl(cache_rows_in_catalog _ _ _ _ _ _ _ _ c a R)))). }
refine(vectors_at_frame s t hp top bo arr pl rows n bs c raw rdata rn rcap stable sdata sn scap M Order At Top Span D B Keys Reads _).
- refine(entry_cache_origin start s t hp top bs arr Live H (proj1 Span) D B Ws _).
intros a Lo Hi Off;apply Keep;[exact Lo|exact Hi|intro X;pose proof(Where a X);lia].
Qed.

(* Encoding a receipt or allocating a list writes only scratch and fresh heap. *)
Corollary vectors_at_heap (start s t:S) hp top bo arr pl rows n bs c raw rdata rn rcap stable sdata sn scap:
mapped s ->w2n bs+80<=w2n bo ->w2n sponge_frontier<=w2n pl ->
entry_cache start s bs arr ->
vectors_at s hp bo arr pl rows n bs c raw rdata rn rcap stable sdata sn scap ->
heap_ptr_at t top ->w2n hp<=w2n top<=w2n heap_limit ->memaddrs t=memaddrs s ->be t=be s ->
(forall k,List.In k decoder_catalog_globals ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->
FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals s)(strlit "ws") ->
(forall a,w2n sponge_frontier<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a) ->
vectors_at t top bo arr pl rows n bs c raw rdata rn rcap stable sdata sn scap /\
forall P,represented_rows s bs P ->represented_rows t bs P.
Proof.
intros M O P L A T Sp D B K W Keep.
refine(vectors_at_window start s t hp top bo arr pl rows n bs c raw rdata rn rcap stable sdata sn scap (fun _=>False)
M O P L A T Sp D B K W (fun a X Y _=>Keep a X Y) _ _);intros a [].
Qed.
End Qz3854.

Module Qz3855.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qz111f Qz107e Qz114b Qz114a Qz1180 Qz1390 Qz1391 Qz10e3 Qzd57 Qzc65 Qzc70 Qz383 Qz81 Qz159 Qz4a Qz450 Qz31b Qz5d5 Qz54 Qz8de Qz51 Qz44f Qz18 Qz1e Qz5 Qz3 Qze1 Qz2ac Qz5f7 Qz4f Qz63 Qze78 Qz17c Qz6ac Qzd1f Qz3ab Qzce2 Qzc01 Qzcd7.
Open Scope N_scope.

Import Qz670 Qz8c Qzd4 Qz1393 Qz15ef Qz15f0.

Import Qz15f1 Qze6 Qzfed Qz1615 Qz1617 Qzfe6 Qz615.

Import Qz1619 Qzce2 Qzc01 Qzd50.
Import Qz1618 Qzc09 Qzc06 Qzc08 Qz10e1 Qz10e0 Qzd5d Qzd63 Qz6a5 Qzc0c Qz6aa Qz116d Qz107e.
Import Qz161a Qzd60 Qz10e4 Qzed2 Qz1180.
Import Qz1643 Qz161b.
Import Qz2e48 Qz3845 Qz1620 Qz1656 Qz1044.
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
Import Qze1 Qz23 Qz18cb Qz1773 Qzc14 Qz144c Qzc5f Qz144b Qz101e Qz1011 Qzc5b Qz81 Qz31e Qz1010 Qz1 Qz1e Qz18 Qz5 Qz3 Qze3 Qz450 Qz5d5 Qz6f8 Qz8ad Qz4f Qz159 Qz67 Qz18d3.

Import Qz104d Qz32b Qz31f Qz1c3 Qzfdf Qz51 Qz50 Qz8c Qzd4 Qz44f Qz330 Qz44a Qzfda Qz17c Qz4a.
Import Qz18d4 Qz1c2 Qz173 Qzc5a.
Import Qz18e1 Qz18e2 Qz323 Qz2ac Qz18e3 Qz41a Qz38a.
Import Qz64f Qz1443 Qzfe7 Qz600 Qz18dd Qz18d9 Qz1934 Qz3ad Qz3ac Qz3ab Qzfec Qzfea Qz64e.
Import Qz1453 Qz9e Qz18de Qz18df Qze0 Qz54.
Import Qz1454 Qz1938 Qz1939 Qz193a Qzbb3 Qzbb4 Qz1906 Qz18d5 Qz18d7 Qzb5b.
Import Qz144e Qz18b6 Qz770 Qzded Qz74 Qz150.

Import Qz193b Qz193c Qz105c Qz105e Qz1044 Qz1058 Qz710 Qzfeb.

Import Qz193d Qz104c Qzfe9.
Import Qz1947 Qz1946 Qz1128 Qz184 Qz1af.
Import Qz1948 Qz40 Qz2d2 Qz69f.
Import Qz1c Qz64.
Import Qz1949 Qz5f3 Qz1c5 Qz318.
Import Qz4f9.
Import Qz194d Qz2e49 Qz2e48 Qz1371 Qz378.
Import Qz2e4b Qz164d Qz2e4e Qz2e4f Qz1623.
Import Qz2e50 Qz194f Qz2e51 Qz2e4a Qz164b Qzfe6 Qzfc ProtectedGlobal Qz2b5 Qz382 Qz194e Qz194c Qze50 Qz1393.
Import Qz2e52 Qz1043.
Import HostMemory.
Import Qz194a Qz17c.

Import Qz2e57.

Import Qz3675 Qz3676 Qz670 Qzc08 Qz3220 Qzc0d Qz1643 Qz3677 Qz3678 Qz1104 Qz1147 Qz1767 Qz2e4a Qz194b Qz114d.
Local Opaque evaluate guestAst guest_table.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import Qz3846 Qz3847 Qz3853 Qz3854 Qz1620 Qz10e0 Qzd5d Qzd57 Qzd4f Qz1656 Qzfed Qz15f1 Qzfe6 Qz3300.

Lemma store_misses (s:S)hp bo arr pl rows n bs c raw rdata rn rcap stable sdata sn scap (dst:word 64):
vectors_at s hp bo arr pl rows n bs c raw rdata rn rcap stable sdata sn scap ->w2n bs+80<=w2n bo ->
w2n bo<=w2n dst ->w2n dst+8<=w2n arr ->
(forall off,List.In off [40;56;64;72] ->dst<>(bo+n2w off)%w) ->
~header_word raw dst ->~header_word stable dst ->
represented_rows s bs (fun items=>forall r,List.In r items ->forall b len,instance_segments r b len ->~contained_word b len dst) ->
~vector_loop_read s hp bs pl rows n bo arr c raw stable dst.
Proof.
intros (H & Cat & _) Order Lo Hi Slots Raw Stb Rows R.
pose proof Cat as((_ & PlLow & PlEnd & _) & _ &
(h & log & buf & items & r & Ptr & _ & _ & _ & BufLo & BufHi & Bind & Group & _ & Bounds & Name & _ & RLow & RReady & _) & _).
unfold heap_ptr_at in Ptr;rewrite H in Ptr;injection Ptr as <-.
assert(Peer:forall q,List.In q items ->forall b len,instance_segments q b len ->~contained_word b len dst)
by(exact(Rows hp items Bind (fun q Q=>proj1(proj1 Group q Q)))).
destruct R as[R|[E|[E|[E|E]]]];[|exact(Slots 40 ltac:(cbn;tauto) E)|exact(Slots 72 ltac:(cbn;tauto) E)|exact(Raw E)|exact(Stb E)].
remember dst as a eqn:Ea.
destruct R as[off O|off O|a I|tab b len a Ready Seg I Which|dir parts records zones floor b len a Dir Views Address Floor Cell Piece I].
- assert(w2n(pl+n2w off)%w=w2n pl+off)by(apply frame_slot_offset;pose proof(w2n_lt bs);lia);lia.
- refine(Slots off _ eq_refl);destruct O as[->| ->];cbn;tauto.
- unfold contained_word in I;lia.
- destruct Which as[(log1 & buf1 & xs & G1 & B1 & In)|[Nm|(d & arrays & Slot & ->)]].
+ assert(xs=items)by(exact(bound_instance_list_unique s hp hp bs _ xs items B1 Bind
(fun q Q=>proj1(proj1 G1 q Q))(fun q Q=>proj1(proj1 Group q Q)))).
subst xs;exact(Peer tab In b len Seg I).
+ rewrite Name in Nm;injection Nm as E.
pose proof(instance_segment_after_header s hp tab Ready b len Seg)as Head.
rewrite <-E in Head;unfold contained_word in I;lia.
+ destruct(row_binding_member s bs _ items account_index_table Bind ltac:(apply in_or_app;right;now left))
as(pre & peer & post & Formula & ((_ & X) & _)).
change(gas_cell s bs 72=Word(table_address peer))in X;rewrite X in Slot;injection Slot as E.
assert(In:List.In peer items)by(rewrite Formula;apply in_or_app;right;now left).
assert(Q:address_table d arrays=peer)by(apply(reusable_address_unique s hp hp _ _
(fresh_instance_is_reusable s hp _ Ready)(fresh_instance_is_reusable s hp peer (proj1(proj1 Group peer In))));exact(eq_sym E)).
rewrite Q in Seg;exact(Peer peer In b len Seg I).
- pose proof(catalog_read_piece_floor s hp dir parts records zones floor
(proj2(proj2(proj2(proj2(proj2 Dir))))) Address b len Piece).
unfold contained_word in I;lia.
Qed.

Lemma header_word_range (l a:word 64):w2n l+24<=dimword 64 ->header_word l a ->w2n l<=w2n a /\w2n a+8<=w2n l+24.
Proof. intros B (off & O & ->);destruct O as[->|[->| ->]];rewrite frame_slot_offset by lia;lia. Qed.

(* The four block counters sit beside the vector slots of the block record. *)
Theorem counter_keeps_vectors (start s t:S) hp bo arr pl rows n bs c raw rdata rn rcap stable sdata sn scap p r:
mapped s ->w2n bs+80<=w2n bo ->w2n sponge_frontier<=w2n pl ->w2n heap_limit>=w2n hp ->
List.In p(invariant_sites receipt_leaf receipt_prefix) ->receipt_block_store p=true ->
entry_cache start s bs arr ->
vectors_at s hp bo arr pl rows n bs c raw rdata rn rcap stable sdata sn scap ->
evaluate(p,s)=(r,t) ->gas_cell t bo 32=gas_cell s bo 32 /\vectors_at t hp bo arr pl rows n bs c raw rdata rn rcap stable sdata sn scap /\
forall P,represented_rows s bs P ->represented_rows t bs P.
Proof.
intros M Order Front Limit In Site Live At Run.
assert(Member:List.In p(filter receipt_block_store(invariant_sites receipt_leaf receipt_prefix)))by(apply filter_In;auto).
rewrite receipt_counter_sites_checked in Member;apply in_map_iff in Member as([off name] & <- & Choice).
assert(Small:List.In off [0;8;16;48])
by(cbn[receipt_counters List.In]in Choice;destruct Choice as[E|[E|[E|[E|[]]]]];injection E as <- <-;cbn;tauto).
pose proof(fun b len=>vector_regions_fit _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ b len At)as Fit.
pose proof At as(H & Cat & _ & _ & _ & _ & _ & _ & (Low & _) & _).
pose proof Cat as(_ & (idx & h & key & log0 & hdr & tab0 & _ & _ & _ & _ & _ & _ & _ & BoArr & (Bo & _) & _) & Ix & _).
destruct(receipt_counter_write s t bo off name r Bo Run)as(G & Word).
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
assert(Fits:w2n bo+88<dimword 64)by(pose proof(w2n_lt arr);lia).
assert(Dst:w2n(bo+n2w off)%w=w2n bo+off)
by(cbn in Small;apply frame_slot_offset;lia).
assert(Raw:vector_regions raw rdata rcap stable sdata scap raw 24)by(left;auto).
assert(Stb:vector_regions raw rdata rcap stable sdata scap stable 24)by(right;right;left;auto).
pose proof(Low _ _ Raw);pose proof(Low _ _ Stb);pose proof(Fit _ _ Raw);pose proof(Fit _ _ Stb).
pose proof(w2n_lt hp)as HpB.
assert(Bound:off<=48)by(cbn in Small;lia).
split.
{ unfold gas_cell;apply Word;intro E;apply(f_equal w2n)in E;rewrite Dst,frame_slot_offset in E by lia;cbn in Small;lia. }
refine(vectors_at_window start s t hp hp bo arr pl rows n bs c raw rdata rn rcap stable sdata sn scap (fun a=>a=(bo+n2w off)%w)
M Order Front Live At ltac:(unfold heap_ptr_at;rewrite G;exact H) ltac:(lia) D B (fun k _=>f_equal(fun g=>FLOOKUP g k)G)
(f_equal(fun g=>FLOOKUP g (strlit "ws"))G) (fun a _ _ Ne=>Word a Ne) _ _).
- intros a ->;rewrite Dst;lia.
- intros a ->;refine(store_misses s hp bo arr pl rows n bs c raw rdata rn rcap stable sdata sn scap _ At Order _ _ _ _ _ _);[rewrite Dst;lia|rewrite Dst;lia| | | |].
+ intros o O E;apply(f_equal w2n)in E;rewrite Dst,frame_slot_offset in E by(cbn in O;lia).
cbn in Small,O;lia.
+ intro X;pose proof(header_word_range raw _ ltac:(lia) X);lia.
+ intro X;pose proof(header_word_range stable _ ltac:(lia) X);lia.
+ destruct Ix as(h1 & log & buf & items & q & Ptr & _ & _ & _ & _ & _ & Bind & Group & _).
intros h2 xs Bx Rx x Ix b len Seg I.
assert(xs=items)by(exact(bound_instance_list_unique s h2 h1 bs _ xs items Bx Bind Rx(fun q Q=>proj1(proj1 Group q Q)))).
subst xs.
assert(Own:buffer_block_regions bs pl rows n log bo arr buf bo 72)
by(unfold buffer_block_regions,withdrawal_block_regions,journal_output_regions,request_output_regions;auto 12).
pose proof(proj2(proj1 Group x Ix) _ _ _ _ Own Seg)as Apart.
unfold segment_apart in Apart;unfold contained_word in I;lia.
Qed.

(* A descriptor store lands in the array between the block record and the request array. *)
Theorem descriptor_keeps_vectors (start s t:S) hp bo arr pl rows n bs c raw rdata rn rcap stable sdata sn scap (dst:word 64):
mapped s ->w2n bs+80<=w2n bo ->w2n sponge_frontier<=w2n pl ->w2n heap_limit>=w2n hp ->
entry_cache start s bs arr ->block_receipt_rows s bs bo arr ->
vectors_at s hp bo arr pl rows n bs c raw rdata rn rcap stable sdata sn scap ->
w2n bo+88<=w2n dst ->w2n dst+8<=w2n arr ->
segment_apart raw 24 dst 8 ->segment_apart stable 24 dst 8 ->
globals t=globals s ->memaddrs t=memaddrs s ->be t=be s ->(forall a,a<>dst ->memory t a=memory s a) ->
vectors_at t hp bo arr pl rows n bs c raw rdata rn rcap stable sdata sn scap /\
forall P,represented_rows s bs P ->represented_rows t bs P.
Proof.
intros M Order Front Limit Live Sep At Lo Hi Ra Sa G D B Word.
pose proof(fun b len=>vector_regions_fit _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ b len At)as Fit.
pose proof At as(H & _).
assert(Raw:vector_regions raw rdata rcap stable sdata scap raw 24)by(left;auto).
assert(Stb:vector_regions raw rdata rcap stable sdata scap stable 24)by(right;right;left;auto).
pose proof(Fit _ _ Raw);pose proof(Fit _ _ Stb);pose proof(w2n_lt hp);pose proof(w2n_lt arr).
refine(vectors_at_window start s t hp hp bo arr pl rows n bs c raw rdata rn rcap stable sdata sn scap (fun a=>a=dst)
M Order Front Live At ltac:(unfold heap_ptr_at;rewrite G;exact H) ltac:(lia) D B (fun k _=>f_equal(fun g=>FLOOKUP g k)G)
(f_equal(fun g=>FLOOKUP g (strlit "ws"))G) (fun a _ _ Ne=>Word a Ne) _ _).
- intros a ->;lia.
- intros a ->;refine(store_misses s hp bo arr pl rows n bs c raw rdata rn rcap stable sdata sn scap _ At Order _ _ _ _ _ _);[lia|lia| | | |].
+ intros o O E;apply(f_equal w2n)in E;rewrite frame_slot_offset in E by(cbn in O;lia);cbn in O;lia.
+ intro X;pose proof(header_word_range raw _ ltac:(lia) X);unfold segment_apart in Ra;lia.
+ intro X;pose proof(header_word_range stable _ ltac:(lia) X);unfold segment_apart in Sa;lia.
+ intros h xs Bx Rx x Ix b len Seg I;pose proof(Sep h xs Bx Rx x Ix b len Seg)as Apart.
unfold segment_apart,receipt_region_size in Apart;unfold contained_word in I;lia.
Qed.
End Qz3855.

Module Qz3856.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qz111f Qz107e Qz114b Qz114a Qz1180 Qz1390 Qz1391 Qz10e3 Qzd57 Qzc65 Qzc70 Qz383 Qz81 Qz159 Qz4a Qz450 Qz31b Qz5d5 Qz54 Qz8de Qz51 Qz44f Qz18 Qz1e Qz5 Qz3 Qze1 Qz2ac Qz5f7 Qz4f Qz63 Qze78 Qz17c Qz6ac Qzd1f Qz3ab Qzce2 Qzc01 Qzcd7.
Open Scope N_scope.

Import Qz670 Qz8c Qzd4 Qz1393 Qz15ef Qz15f0.

Import Qz15f1 Qze6 Qzfed Qz1615 Qz1617 Qzfe6 Qz615.

Import Qz1619 Qzce2 Qzc01 Qzd50.
Import Qz1618 Qzc09 Qzc06 Qzc08 Qz10e1 Qz10e0 Qzd5d Qzd63 Qz6a5 Qzc0c Qz6aa Qz116d Qz107e.
Import Qz161a Qzd60 Qz10e4 Qzed2 Qz1180.
Import Qz1643 Qz161b.
Import Qz2e48 Qz3845 Qz1620 Qz1656 Qz1044.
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
Import Qze1 Qz23 Qz18cb Qz1773 Qzc14 Qz144c Qzc5f Qz144b Qz101e Qz1011 Qzc5b Qz81 Qz31e Qz1010 Qz1 Qz1e Qz18 Qz5 Qz3 Qze3 Qz450 Qz5d5 Qz6f8 Qz8ad Qz4f Qz159 Qz67 Qz18d3.

Import Qz104d Qz32b Qz31f Qz1c3 Qzfdf Qz51 Qz50 Qz8c Qzd4 Qz44f Qz330 Qz44a Qzfda Qz17c Qz4a.
Import Qz18d4 Qz1c2 Qz173 Qzc5a.
Import Qz18e1 Qz18e2 Qz323 Qz2ac Qz18e3 Qz41a Qz38a.
Import Qz64f Qz1443 Qzfe7 Qz600 Qz18dd Qz18d9 Qz1934 Qz3ad Qz3ac Qz3ab Qzfec Qzfea Qz64e.
Import Qz1453 Qz9e Qz18de Qz18df Qze0 Qz54.
Import Qz1454 Qz1938 Qz1939 Qz193a Qzbb3 Qzbb4 Qz1906 Qz18d5 Qz18d7 Qzb5b.
Import Qz144e Qz18b6 Qz770 Qzded Qz74 Qz150.

Import Qz193b Qz193c Qz105c Qz105e Qz1044 Qz1058 Qz710 Qzfeb.

Import Qz193d Qz104c Qzfe9.
Import Qz1947 Qz1946 Qz1128 Qz184 Qz1af.
Import Qz1948 Qz40 Qz2d2 Qz69f.
Import Qz1c Qz64.
Import Qz1949 Qz5f3 Qz1c5 Qz318.
Import Qz4f9.
Import Qz194d Qz2e49 Qz2e48 Qz1371 Qz378.
Import Qz2e4b Qz164d Qz2e4e Qz2e4f Qz1623.
Import Qz2e50 Qz194f Qz2e51 Qz2e4a Qz164b Qzfe6 Qzfc ProtectedGlobal Qz2b5 Qz382 Qz194e Qz194c Qze50 Qz1393.
Import Qz2e52 Qz1043.
Import HostMemory.
Import Qz194a Qz17c.

Import Qz2e57.

Import Qz3675 Qz3676 Qz670 Qzc08 Qz3220 Qzc0d Qz1643 Qz3677 Qz3678 Qz1104 Qz1147 Qz1767 Qz2e4a Qz194b Qz114d.
Local Opaque evaluate guestAst guest_table.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import Qz3846 Qz3847 Qz3853 Qz3854 Qz3855 Qz1620 Qz1656 Qzfed Qz15f1 Qz3670 Qz366a Qzfe6 Qz3300 Qz161e Qz3673 Qz2e50 Qz2e52 Qz105a Qz105d Qz2e42 Qz3671 Qz164c Qz1648 Qz1608 Qz160b Qzfe7 Qz366f Qz1645 Qz60c Qz479 Qz477 Qz473 Qz2e51 Qz55 Qz4f5 Qz319 Qz164d Qz105c Qz44f Qz1646 Qz17b Qz17c Qz318 ProtectedGlobal.

(* The statements run before the raw log loop, and nothing after it. *)
Fixpoint loop_sites(p:prog 64):list(prog 64):=
if raw_loop_parent p then [] else match p with
|Seq a b=>invariant_sites before_leaf a++loop_sites b
|Dec _ _ _ b=>loop_sites b
|DecCall _ _ _ _ b=>p::loop_sites b
|_=>[] end.
Definition field_store high:prog 64:=panLang.Store(receipt_field_address high)(receipt_field_source high).
Definition call_other name(p:prog 64):=match p with Call _ f _|DecCall _ _ f _ _=>negb(bool_decide(f=name))|_=>true end.
Example loop_sites_checked:
filter receipt_store(loop_sites receipt_prefix)=
filter receipt_block_store(invariant_sites receipt_leaf receipt_prefix)++[field_store false;field_store true] /\
forallb(call_other(strlit "clear_account_preserving_balance"))(loop_sites receipt_prefix)=true.
Proof. vm_compute;split;reflexivity. Qed.

Lemma loop_spine (root:prog 64)(s:S)(P:S->Prop) p:
mapped s ->(forall x y,mapped x ->memory_globals y=memory_globals x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y) ->
before_loop_check p=true ->
(forall q,List.In q(loop_sites p) ->receipt_leaf q=true ->preserves_phrase root s P q) ->
(forall q f args,List.In q(loop_sites p) ->no_push f=true ->calls_here q f args ->preserves_invocation root s P q f args) ->
spine_ok root s P raw_loop_parent p.
Proof.
intros M Transfer;induction p;cbn [before_loop_check spine_ok loop_sites];
lazymatch goal with |-context[if raw_loop_parent ?q then _ else _]=>destruct(raw_loop_parent q)eqn:Mark;[intros;exact Logic.I|]end;
rewrite Bool.andb_true_iff;intros(Off & Check) Leaf Call;try discriminate Check.
- exact(IHp Check Leaf Call).
- apply Bool.andb_true_iff in Check as(A & B);apply Bool.andb_true_iff in A as(Run & Plain);split.
+ refine(framed_sites_sound root s P Transfer before_leaf p1 _ no_push _ M Run).
* intros q In L;apply Leaf;[apply in_or_app;now left|].
rewrite forallb_forall in Plain;specialize(Plain q In);unfold simple_site in Plain;now rewrite L in Plain.
* intros;eapply Call;try eassumption;apply in_or_app;now left.
+ apply IHp2;[exact B|intros;apply Leaf;auto;apply in_or_app;now right|intros;eapply Call;try eassumption;apply in_or_app;now right].
- apply Bool.andb_true_iff in Check as(A & B);split.
+ eapply Call;[now left|exact A|split;reflexivity].
+ apply IHp;[exact B|intros;apply Leaf;auto;now right|intros;eapply Call;try eassumption;now right].
Qed.

Lemma spine_ok_mapped (root:prog 64)(s:S)(P:S->Prop):mapped s ->
forall mark p,spine_ok root s P mark p ->spine_ok root s(fun v=>mapped v /\P v)mark p.
Proof.
intros M mark.
assert(Ev:forall p(x:S)r y,mapped x ->evaluate(p,x)=(r,y) ->mapped y).
{ intros p x r y (C & D) E;destruct(evaluate_invariants _ _ _ _ E)as(Da & _ & _ & _ & _ & _ & Co & _).
split;[rewrite Co;exact C|rewrite Da;exact D]. }
induction p;cbn [spine_ok];
lazymatch goal with |-context[if mark ?q then _ else _]=>destruct(mark q);[tauto|]|_=>idtac end;try tauto;
try(intros (A & B);split;[|auto]);try auto.
- intros x r y At (Mx & I) E Flow;split;[exact(Ev _ _ _ _ Mx E)|exact(A x r y At I E Flow)].
- intros x b ls rt r y At (Mx & I) Enter E Flow;split;[exact(Ev b (set_locals ls(dec_clock x)) r y Mx E)|exact(A x b ls rt r y At I Enter E Flow)].
Qed.

Section Prefix.
Context (start caller:S)(bo arr pl rows n bs c raw rdata:word 64)(rn rcap:N)(stable sdata:word 64)(sn scap:N)(rcs:word 64).
Definition loop_ready (u:S):=
entry_cache start u bs arr /\exists hp,w2n hp<=w2n heap_limit /\
vectors_at u hp bo arr pl rows n bs c raw rdata rn rcap stable sdata sn scap /\
block_receipt_rows u bs bo arr /\gas_cell u bo 32=Word rcs.

Hypothesis Mapped:mapped caller.
Hypothesis Order:w2n bs+80<=w2n bo.
Hypothesis Front:w2n sponge_frontier<=w2n pl.

Lemma ready_heap (s t:S) hp top:
mapped s ->loop_ready s ->heap_ptr_at s hp ->heap_ptr_at t top ->w2n hp<=w2n top<=w2n heap_limit ->memaddrs t=memaddrs s ->be t=be s ->
(forall k,List.In k decoder_catalog_globals ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->
FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals s)(strlit "ws") ->
(forall a,w2n sponge_frontier<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a) ->loop_ready t.
Proof.
intros M (Live & h & Lim & At & Rows & Slot) H T Span D B K W Keep.
pose proof At as(Ptr & Cat & _).
unfold heap_ptr_at in Ptr;rewrite H in Ptr;injection Ptr as <-.
pose proof Cat as((_ & _ & PlBs & _) & _).
destruct(vectors_at_heap start s t hp top bo arr pl rows n bs c raw rdata rn rcap stable sdata sn scap M Order Front Live At T Span D B K W Keep)
as(Next & Row).
split;[exact(sponge_entry_cache start s t bs pl rows n bo arr c hp top Cat ltac:(lia) H T (proj1 Span) D B W Keep Live)|].
exists top;split;[exact(proj2 Span)|split;[exact Next|split;[exact(Row _ Rows)|]]].
pose proof(vector_regions_fit _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ raw 24 At (or_introl(conj eq_refl eq_refl))).
pose proof At as(_ & _ & _ & _ & _ & _ & _ & _ & (Low & _) & _).
pose proof(Low raw 24 (or_introl(conj eq_refl eq_refl))).
unfold gas_cell in *;rewrite Keep;[exact Slot| |];rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
Qed.

Lemma ready_transfer (s t:S):
mapped s ->memory_globals t=memory_globals s ->memaddrs t=memaddrs s ->be t=be s ->loop_ready s ->loop_ready t.
Proof.
intros M E D B R;pose proof R as(_ & hp & Lim & (H & _) & _).
pose proof(f_equal snd E:globals t=globals s)as G;pose proof(f_equal fst E:memory t=memory s)as W.
refine(ready_heap s t hp hp M R H _ (conj(N.le_refl _)Lim) D B _ _ _);unfold heap_ptr_at;intros;rewrite ?G,?W;auto.
Qed.

Lemma ready_list p args:calls_here p(strlit "lst_new")args ->
preserves_invocation receipt_prefix caller loop_ready p(strlit "lst_new")args.
Proof.
intros _ u b ls rt r v At Live Enter E Done.
assert(Fn:FLOOKUP guest_table(strlit "lst_new")=Some([(strlit "esz",One);(strlit "cap",One)],(function_body guestFn_lst_new,One)))by(vm_compute;reflexivity).
pose proof(path_mapped _ _ _ _ Mapped At)as Mu;pose proof Enter as(vs & A & L & _).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 Mu) Fn L)as ->.
set(en:=set_locals ls(dec_clock u))in *.
pose proof(ready_transfer u en Mu eq_refl eq_refl eq_refl Live)as Re.
pose proof Re as(_ & hp & Lim & (H & _) & _).
destruct list_catalog_checks as(Marks & Heap & No & Keys).
destruct(evaluate_invariants _ _ _ _ E)as(D & _ & Byte & _).
assert(Resume:heap_resumes r)by(destruct r as[[| | | | | |]|];cbn in Done|-*;tauto).
destruct(resuming_marked_heap_floor _ en v (w2n hp) r (proj1 Mu) Marks Heap No
(ex_intro _ hp(conj H(conj (N.le_refl _) Lim))) E Resume)as(top & Next & Span).
refine(ready_heap en v hp top Mu Re H Next Span D Byte _ _ (fun a _ End=>fresh_list_keeps_cell en v hp r a Mu H Lim End E)).
- intros k InK;rewrite List.forallb_forall in Keys;specialize(Keys k InK);apply Bool.andb_true_iff in Keys as(C & B).
exact(run_keeps_key _ _ C (_,en)(proj1 Mu) B r v E).
- assert(K:forallb(Qz17c.entry_ok(strlit "ws")list_alloc_name)(functions guestAst) &&
keeps_key(strlit "ws")list_alloc_name(function_body guestFn_lst_new)=true)by(vm_compute;reflexivity).
apply Bool.andb_true_iff in K as(C & B);exact(run_keeps_key _ _ C (_,en)(proj1 Mu) B r v E).
Qed.

Lemma ready_division (s t:S)args b ls sh r:
mapped s ->Qz81.entry_call s(strlit "udiv_small5")args b ls sh ->
evaluate(b,set_locals ls(dec_clock s))=(r,t) ->loop_ready s ->loop_ready t.
Proof.
intros M Enter Run Ready;pose proof Ready as(_ & hp & Lim & (H & _) & _).
pose proof(excluded_body memory_store_site division_routines division_has_no_guest_stores s _ _ _ _ _ (proj1 M) Enter eq_refl)as Ex.
set(en:=set_locals ls(dec_clock s))in *.
assert(Mem:forall a,memory t a=memory s a).
{ intros a;refine(run_memory_cell b en a (proj1 M) _ (b,en)(reached_root _ _)(checked_callee s _ _ _ _ _ (proj1 M) Enter) r t Run).
split;intros;exfalso;match goal with X:reached b en ?q ?st |- _=>
pose proof(excluded_reach _ _ division_has_no_guest_stores b en q st (proj1 M) Ex X)as Bad;discriminate Bad end. }
assert(Closed:forallb(fun k=>forallb(Qz17c.entry_ok k division_routines)(functions guestAst))
(strlit "heap_ptr"::strlit "ws"::decoder_catalog_globals)=true)by(vm_compute;reflexivity).
rewrite List.forallb_forall in Closed.
assert(Keys:forall k,List.In k(strlit "heap_ptr"::strlit "ws"::decoder_catalog_globals) ->FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros k In;pose proof(Closed k In)as Q.
exact(run_keeps_key k division_routines Q (b,en)(proj1 M)(allowed_callee k division_routines Q s _ _ _ _ _ (proj1 M) Enter eq_refl) r t Run). }
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
refine(ready_heap s t hp hp M Ready H _ (conj(N.le_refl _)Lim) Dom Byte (fun k In=>Keys k(or_intror(or_intror In)))
(Keys _ (or_intror(or_introl eq_refl))) (fun a _ _=>Mem a)).
unfold heap_ptr_at;rewrite Keys by(now left);exact H.
Qed.

Hypothesis Scratch:keccak_scratch_layout caller sponge_state_address sponge_pad_address sponge_frontier.
Lemma ready_encoder p args:calls_here p(strlit "encode_receipt")args ->
preserves_invocation receipt_prefix caller loop_ready p(strlit "encode_receipt")args.
Proof.
intros Here u b ls rt r v At Live Enter E Done.
assert(Fn:FLOOKUP guest_table(strlit "encode_receipt")=Some([(strlit "tx_type",One);(strlit "succeeded",One);(strlit "cumulative_gas",One);(strlit "logs",One)],(function_body guestFn_encode_receipt,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(path_mapped _ _ _ _ Mapped At)as Mu;pose proof Enter as(vs & A & L & _).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 Mu) Fn L)as ->.
set(en:=set_locals ls(dec_clock u))in *.
assert(Re:reached receipt_prefix caller(function_body guestFn_encode_receipt)en).
{ eapply reached_child;[exact At|];destruct p;cbn[calls_here]in Here;try contradiction;destruct Here as[-> ->];
first[eapply called_run;exact Enter|eapply bound_run;exact Enter]. }
destruct r as[[| | | |rv|tag err|ev]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Done;subst tag;exfalso;exact(encoder_no_error u args ls rt err v (proj1 Mu) Enter E). }
pose proof(ready_transfer u en Mu eq_refl eq_refl eq_refl Live)as Ready.
pose proof Ready as(_ & hp & Lim & (H & _) & _).
destruct encoder_catalog_checks as(Marks & Heap & No & Keys).
destruct(evaluate_invariants _ _ _ _ E)as(D & _ & Byte & _).
destruct(resuming_marked_heap_floor _ en v (w2n hp) _ (proj1 Mu) Marks Heap No
(ex_intro _ hp(conj H(conj (N.le_refl _) Lim))) E Logic.I)as(top & Next & Span).
refine(ready_heap en v hp top Mu Ready H Next Span D Byte _ _
(encoded_receipt_frame en v hp _ _ _ rv Mu H Lim (encoder_entry_layout caller Mapped en Re Scratch) E)).
- intros k InK;rewrite List.forallb_forall in Keys;specialize(Keys k InK);apply Bool.andb_true_iff in Keys as(C & B).
exact(run_keeps_key _ _ C (_,en)(proj1 Mu) B _ v E).
- pose proof encoder_cache_key as K;apply Bool.andb_true_iff in K as(C & B).
exact(run_keeps_key _ _ C (_,en)(proj1 Mu) B _ v E).
Qed.

(* The descriptor pair of this transaction lies in the array, before both vectors. *)
Definition descriptor_sites:=forall high u,reached receipt_prefix caller(field_store high)u ->
exists j,has_word u(strlit "index")(n2w j) /\w2n rcs+16*j+16<=w2n arr /\
w2n rcs+16*j+16<=w2n raw /\w2n rcs+16*j+16<=w2n stable.
Hypothesis Array:w2n bo+88<=w2n rcs.
Hypothesis Sites:descriptor_sites.

Lemma ready_field high:preserves_phrase receipt_prefix caller loop_ready(field_store high).
Proof.
intros u r t At Live Run Flow.
destruct(Sites high u At)as(j & Id & Ja & Jr & Js).
pose proof(path_mapped _ _ _ _ Mapped At)as Mu.
assert(Member:List.In(receipt_field_address high,receipt_field_source high)remaining_receipt_stores)
by(destruct high;unfold receipt_field_source;cbn[remaining_receipt_stores List.In];auto).
unfold field_store in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
destruct(eval u(receipt_field_address high))as[[[dst]| |]|]eqn:A;try solve[injection Run as _ <-;exact Live].
destruct(eval u(receipt_field_source high))as[v|]eqn:E;[|injection Run as _ <-;exact Live].
destruct(remaining_receipt_store_shape caller u _ _ v (proj1 Mapped) At Member E)as[q ->].
cbn[ValWord flatten mem_stores]in Run;unfold mem_store in Run.
destruct(classical_dec(pred_set.IN dst(memaddrs u)));injection Run as _ <-;[|exact Live].
destruct Live as(Cache & hp & Lim & V & Rows & Slot).
pose proof V as(H & Cat & _).
pose proof Cat as(_ & (idx & h & key & log & hdr & tab & _ & _ & _ & _ & _ & _ & _ & BoArr & (Bo & _) & _) & _).
destruct(receipt_field_value high u j dst Id A)as(owner & ptr & Bu & Field & Addr).
rewrite Bo in Bu;injection Bu as <-;rewrite Slot in Field;injection Field as <-.
pose proof(w2n_lt arr).
assert(Dst:w2n dst=w2n rcs+(16*j+(if high then 8 else 0)))by(rewrite Addr;apply frame_slot_offset;destruct high;lia).
match goal with |-loop_ready ?fin=>set(t:=fin)in * end.
assert(Word:forall a,a<>dst ->memory t a=memory u a).
{ intros a Ne;unfold t;cbn[set_memory memory];rewrite combin.APPLY_UPDATE_THM.
destruct(decide _)as[Eq|_];[congruence|reflexivity]. }
assert(Range:w2n bo+88<=w2n dst /\w2n dst+8<=w2n arr)by(destruct high;lia).
destruct(descriptor_keeps_vectors start u t hp bo arr pl rows n bs c raw rdata rn rcap stable sdata sn scap dst
Mu Order Front ltac:(lia) Cache Rows V ltac:(lia) ltac:(lia) ltac:(unfold segment_apart;destruct high;lia)
ltac:(unfold segment_apart;destruct high;lia) eq_refl eq_refl eq_refl Word)as(Next & Row).
split.
- refine(descriptor_cache_frame start u t bs pl rows n bo arr c hp hp Cat H H (N.le_refl _) Rows Order ltac:(lia) eq_refl eq_refl eq_refl _ Cache).
intros a _ Out;apply Word;intros ->;lia.
- exists hp;split;[exact Lim|split;[exact Next|split;[exact(Row _ Rows)|]]].
unfold gas_cell in *;rewrite Word;[exact Slot|].
intro X;apply(f_equal w2n)in X;rewrite frame_slot_offset in X by lia;lia.
Qed.

Lemma ready_counter p:List.In p(invariant_sites receipt_leaf receipt_prefix) ->receipt_block_store p=true ->
preserves_phrase receipt_prefix caller loop_ready p.
Proof.
intros In Store u r t At Live Run Flow;pose proof(path_mapped _ _ _ _ Mapped At)as Mu.
destruct Live as(Cache & hp & Lim & V & Rows & Slot).
pose proof V as(H & Cat & _).
pose proof Cat as(_ & (idx & h & key & log & hdr & tab & _ & _ & _ & _ & _ & _ & _ & BoArr & _) & _).
destruct(counter_keeps_vectors start u t hp bo arr pl rows n bs c raw rdata rn rcap stable sdata sn scap p r
Mu Order Front ltac:(lia) In Store Cache V Run)as(Cell & Next & Row).
split;[exact(receipt_counter_cache start u t bo arr pl rows n bs c p r In Store Cat Order BoArr Run Cache)|].
exists hp;split;[exact Lim|split;[exact Next|split;[exact(Row _ Rows)|now rewrite Cell]]].
Qed.

(* The remaining writer of the prefix: the two fee credits. *)





End Prefix.

(* With the credits and the call-site facts, the loop entry carries both vectors. *)
End Qz3856.

Module Qz3857.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Qzd65 Qz8b7 Qzd4 Qz3 Qz1e66 Qz1 Qz4a Qzd52 Qz16ee Qz18 Qz129e Qz2ac Qzd5d Qz81 Qzed2 Qz3506 Qz3508 Qz1379 Qzdd3 Qz1382 Qze97 Qz129c Qz5 Qzc08 Qz233a Qz6a5 Qz159 Qz129f Qz129d.
Import Qz37df Qz129a Qz54 Qz55 Qz670 Qz1eae Qzebc Qz8c5 Qze99 Qz3504.
Import Qz37e0 Qz350c Qzf13.
Import Qz37e1 Qz1e6b Qz1e67 Qz1e69 Qz1eb4.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Local Abbreviation commit := (function_body guestFn_modify_state_commit).
Local Abbreviation js := (function_body guestFn_jset).
Local Definition account_row:=Build_record_table 16 20 24 32.




Local Abbreviation clear_storage:=(function_body guestFn_destroy_storage).

Definition clear_account_key {F}(t:state 64 F)tx key:=
exists hp r,heap_ptr_at t hp /\gas_cell t tx 16=Word(table_address r) /\
truncate_row t hp r /\resident_read_key hp r key.

Theorem credit_index_clear {F}(s t:state 64 F)bo saved ret key bs tx:
mapped s ->credit_clear_journal s bo ->
FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) ->
FLOOKUP(globals s)(strlit "ts")=Some(ValWord tx) ->
credit_index_state s bs tx key ->
evaluate(clear_storage,s)=(Some(panSem.Return ret),t) ->joint_credit bo saved s ->
clear_account_key t tx key ->
joint_credit bo saved t /\bound_credit_index t bs tx key.
Proof.
intros M Pack Bg Tg (Ix & Floor & Links & _) Run Live Query.
pose proof Pack as(base & pl & rows & n & arr & other & log & buf & msg & fence & first & Tables & Before & After & Gap & J & Cap & Order & Key & Buffer).
pose proof Tables as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bs & Ts & _).
rewrite Bg in Bs;injection Bs as <-;rewrite Tg in Ts;injection Ts as <-.
split.
- refine(credit_clear s t bo saved ret M Pack _ Run Live).
intros b x B X;rewrite Bg in B;injection B as <-;rewrite Tg in X;injection X as <-.
exact(conj Ix(conj Floor Links)).
- destruct(returning_indexed_storage_clear s t bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first ret
M Tables Ix Floor Links Order Key Before After J Cap Run)as(Final & Reads & New & Linked & _).
destruct Final as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & NewB & NewT & _).
exact(conj NewB(conj NewT(conj Reads(conj New(conj Linked Query))))).
Qed.

Definition credit_commit_seed {F}(entry:state 64 F) bo saved:=
exists bs tx key,credit_index_inputs entry bs tx key /\
forall u v value,reached commit entry clear_storage u ->
evaluate(clear_storage,u)=(Some(panSem.Return value),v) ->
joint_credit bo saved u ->credit_clear_journal u bo ->
FLOOKUP(globals u)(strlit "bs")=Some(ValWord bs) ->
FLOOKUP(globals u)(strlit "ts")=Some(ValWord tx) ->
credit_index_state u bs tx key ->clear_account_key v tx key.
End Qz3857.

Module Qz3858.
Import Base Classical.
Import words alignment.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import finite_map.
Import Qzd65 Qzd4 Qzef0 Qz4a Qz55 Qzed2 Qz3857 Qz1379 Qze99 Qze97 Qz129c Qz178a Qz5 Qz670 Qzc08 Qz6a5 Qz159 Qz8c5 Qzeed Qzebc.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Local Definition account_row:=Build_record_table 16 20 24 32.

Lemma clear_key_data {F}(s t:state 64 F)tx key:
memory_globals t=memory_globals s ->memaddrs t=memaddrs s ->be t=be s ->
clear_account_key s tx key ->clear_account_key t tx key.
Proof.
intros D M B (hp & r & H & Slot & Row & Q).
pose proof(f_equal fst D:memory t=memory s)as Mem.
exists hp,r;split;[unfold heap_ptr_at;rewrite(f_equal snd D:globals t=globals s);exact H|].
split;[unfold gas_cell;now rewrite Mem|exact(conj(truncate_row_data s t hp r Mem M B Row) Q)].
Qed.

(* A write can change the transaction's storage tables, the scratch key or
   the journal. Only the account slot and its own table have to be framed. *)
Lemma clear_key_segments {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp stop key
(region:word 64->N->Prop):
let owns:=message_table_regions bs pl rows n bo arr tx log builder fence first in
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->
heap_ptr_at s hp ->heap_ptr_at t stop ->w2n hp<=w2n stop ->
memaddrs t=memaddrs s ->be t=be s ->
(forall r,gas_cell s tx 16=Word(table_address r) ->reusable_instance_ready s hp r ->
apart_from owns r ->(forall b n c k,instance_segments r b n ->region c k ->segment_apart b n c k)) ->
gas_cell t tx 16=gas_cell s tx 16 ->
(forall b len a,88<=w2n b ->24<=len ->w2n b+len<=w2n hp ->
(forall c k,region c k ->segment_apart b len c k) ->contained_word b len a ->memory t a=memory s a) ->
clear_account_key s tx key ->clear_account_key t tx key.
Proof.
intros owns Tables Ptr Stop Grow Domain Byte Apart Field Write (h & r & H & Slot & Row & Q).
unfold heap_ptr_at in Ptr,H;rewrite Ptr in H;injection H as <-.
exists stop,r;split;[exact Stop|split;[now rewrite Field|split;[|exact(widen_resident_read_key hp stop r key Q Grow)]]].
apply(widen_truncate_row t hp stop r Grow).
refine(truncate_row_segments s t hp r Row Domain Byte _).
destruct(runtime_transaction_field_row s bs pl rows n bo arr tx log builder msg fence first
account_row _ Tables ltac:(right;left;reflexivity) Slot)as(top & actual & Top & _ & Id & _ & Ready & Sep).
assert(Eq:actual=r)by exact(reusable_address_unique s top hp actual r Ready(proj1 Row)Id).
subst actual.
intros b len a Seg Cell.
pose proof Row as((Base & Width & Wide & Contents) & _).
destruct(reusable_table_contents_segments s hp _ _ _ _ Contents Base Wide b len Seg)as(Low & Len & End).
refine(Write b len a Low Len End _ Cell).
intros d l D;exact(Apart r Slot (proj1 Row) Sep _ _ _ _ Seg D).
Qed.

Lemma clear_key_owned {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp stop key base size:
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->
heap_ptr_at s hp ->heap_ptr_at t stop ->w2n hp<=w2n stop ->
memaddrs t=memaddrs s ->be t=be s ->
message_table_regions bs pl rows n bo arr tx log builder fence first base size ->
w2n base+size<=w2n tx ->
(forall a,w2n a+8<=w2n hp ->(w2n a+8<=w2n base \/w2n base+size<=w2n a) ->
memory t a=memory s a) ->
clear_account_key s tx key ->clear_account_key t tx key.
Proof.
intros R H N Grow D B Own Low W.
refine(clear_key_segments s t bs pl rows n bo arr tx log builder msg fence first hp stop key
(fun c l=>c=base /\l=size) R H N Grow D B _ _ _).
- intros r _ _ Apart b len c k Seg [-> ->].
pose proof(Apart _ _ _ _ Own Seg)as Sep;unfold segment_apart in *;tauto.
- pose proof R as(top & _ & _ & _ & P & _ & _ & _ & Tx & Fence & Msg & First & _).
unfold heap_ptr_at in H,P;rewrite H in P;injection P as <-.
unfold gas_cell;apply W;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
- intros b len a _ _ Top Sep Cell.
specialize(Sep base size(conj eq_refl eq_refl)).
unfold contained_word in Cell;unfold segment_apart in Sep;apply W;lia.
Qed.

Lemma clear_key_peer {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp stop key spec row:
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->
heap_ptr_at s hp ->heap_ptr_at t stop ->w2n hp<=w2n stop ->
memaddrs t=memaddrs s ->be t=be s ->
List.In spec tx_rows ->spec<>account_row ->
gas_cell s tx(record_offset spec)=Word(table_address row) ->reusable_instance_ready s hp row ->
(forall b len a,88<=w2n b ->24<=len ->w2n b+len<=w2n hp ->
apart_from(fun c k=>c=b /\k=len)row ->contained_word b len a ->memory t a=memory s a) ->
clear_account_key s tx key ->clear_account_key t tx key.
Proof.
intros R H N Grow D B I Ne Slot Ready W.
refine(clear_key_segments s t bs pl rows n bo arr tx log builder msg fence first hp stop key
(instance_segments row) R H N Grow D B _ _ _).
- intros r Field Live _;exact(runtime_transaction_rows_apart s bs pl rows n bo arr tx log builder msg fence first
hp spec account_row row r R H I ltac:(right;left;reflexivity) Ne Slot Ready Field Live).
- destruct(runtime_transaction_field_row s bs pl rows n bo arr tx log builder msg fence first
spec _ R I Slot)as(top & actual & _ & _ & Id & _ & A & Apart).
assert(Eq:actual=row)by exact(reusable_address_unique s top hp actual row A Ready Id);subst actual.
pose proof R as(h & _ & _ & _ & Ptr & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bounds).
unfold heap_ptr_at in Ptr,H;rewrite H in Ptr;injection Ptr as <-.
assert(Own:message_table_regions bs pl rows n bo arr tx log builder fence first tx 72)by(left;right;auto).
destruct(Bounds _ _ Own)as(Lo & _ & Hi).
unfold gas_cell;refine(W tx 72 _ Lo ltac:(lia) Hi _ _).
+ intros b l c k [-> ->] Seg;exact(Apart _ _ _ _ Own Seg).
+ unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
- intros b l a Lo Len Top Sep Cell;refine(W b l a Lo Len Top _ Cell).
intros x n0 c k [-> ->] Seg;exact(Sep c k Seg).
Qed.
End Qz3858.

Module Qz3859.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qzd4 Qz3 Qz16e2 Qzd52 Qz18 Qz2ac Qz81 Qz55 Qz3858 Qz3857 Qze9a Qz16de Qze9f Qze97 Qze9b Qz129c Qz5 Qz6a5 Qz159 Qz8c5.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Local Abbreviation clear_storage:=(function_body guestFn_destroy_storage).
Local Abbreviation table_set:=(function_body guestFn_htab_set).
Local Abbreviation journal_del:=(function_body guestFn_jdel).
Local Definition storage_mark_row:=Build_record_table 24 52 56 32.
Local Definition storage_outer_row:=Build_record_table 32 20 24 8.

Theorem credit_delete_key {F}(en s t:state 64 F)
bs pl rows n bo arr tx log builder msg fence first ret addr:
mapped en ->runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->
FLOOKUP(globals en)(strlit "ts")=Some(ValWord tx) ->
gas_cell s tx 32=gas_cell en tx 32 ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->
FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) ->
reached clear_storage en journal_del s ->
evaluate(journal_del,s)=(Some(panSem.Return ret),t) ->
clear_account_key s tx addr ->clear_account_key t tx addr.
Proof.
intros Map Layout Ts Outer Before After Log Cap Visit Run Seed.
pose proof Layout as(h & past & fresh & warm & Ptr & Al & Fit & Bs & Tx & Fence & Msg & First & _ & _ & _ & _ & _ & _ & _ & Bounds).
destruct(clear_storage_delete_operands en s tx (proj1 Map)Visit Ts)as(tab & key & _ & Slot & T & K).
destruct(runtime_jdel_prepares_table_delete_frame_named clear_storage en s t bs pl rows n bo arr tx log builder
msg fence first tab key ret Map Layout Before After Log Cap T K Visit Run)
as[Early|(inside & last & v & Seen & Eval & End & Live & Table & Key & Fields & Keep &
hp & stop & Heap & Stop & Align & Span & BsG & TxG & _ & _ & Domain & Byte & Writes)].
- destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _);exact(clear_key_data s t tx addr Early D B Seed).
- unfold heap_ptr_at in Ptr,Heap;rewrite Ptr in Heap;injection Heap as <-.
assert(AtField:gas_cell inside tx 32=Word tab)by(rewrite Fields by lia;now rewrite Outer,Slot).
destruct(runtime_transaction_field_row inside bs pl rows n bo arr tx log builder msg fence first
storage_outer_row tab Live ltac:(unfold storage_outer_row;cbn[tx_rows List.In];tauto)AtField)
as(next & row & Next & Hi & Address & _ & Ready & Apart).
subst tab.

assert(Inside:clear_account_key inside tx addr).
{ refine(clear_key_owned s inside bs pl rows n bo arr tx log builder msg fence first h stop addr log journal_bytes
Layout Ptr Stop (proj1 Span) Domain Byte _ After _ Seed).
- left;left;right;right;right;left;right;split;reflexivity.
- intros a Low Away;exact(Writes a (or_introl Low) ltac:(lia)). }
apply(clear_key_data last t tx addr (f_equal (@memory_globals F) End)
(f_equal (@memaddrs 64 F) End)(f_equal (@be 64 F) End)).
pose proof(proj1(path_mapped _ _ _ _ Map Seen))as C.
assert(Hlast:heap_ptr_at last next).
{ unfold heap_ptr_at;rewrite(delete_global_read inside last (strlit "heap_ptr") v
ltac:(right;right;left;reflexivity) C Eval);exact Next. }
destruct(evaluate_invariants _ _ _ _ Eval)as(D & _ & B & _).
refine(clear_key_peer inside last bs pl rows n bo arr tx log builder msg fence first next next addr storage_outer_row row
Live Next Hlast (N.le_refl _) D B ltac:(right;right;right;left;reflexivity)
ltac:(discriminate) AtField Ready _ Inside).
intros b len a Low Len Top ApartCell WordCell.
exact(runtime_delete_writes inside last row next v Ready C Table Eval a
(apart_cell row b len a ApartCell WordCell)).
Qed.
End Qz3859.

Module Qz385a.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qz3 Qz16e8 Qz18 Qz2ac Qz81 Qz3858 Qz3857 Qzc54 Qzefe Qze97 Qz129c Qz5 Qzc08 Qz6a5 Qz159 Qz8c5.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Local Abbreviation clear_storage:=(function_body guestFn_destroy_storage).
Local Abbreviation table_set:=(function_body guestFn_htab_set).
Local Abbreviation journal_del:=(function_body guestFn_jdel).
Local Definition storage_mark_row:=Build_record_table 24 52 56 32.
Local Definition storage_outer_row:=Build_record_table 32 20 24 8.

Theorem credit_mark_key {F}(en s t:state 64 F)
bs pl rows n bo arr tx log builder msg fence first ret addr:
mapped en ->runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->
reached clear_storage en table_set s ->evaluate(table_set,s)=(Some(panSem.Return ret),t) ->
clear_account_key s tx addr ->clear_account_key t tx addr.
Proof.
intros Map Layout Visit Run Seed.
pose proof Layout as(h & past & fresh & warm & Ptr & Al & Fit & Bs & Tx & Fence & Msg & First & Block & Ts & BlockRows & TxRows & WarmRows & Group & Distinct & Bounds).
destruct(clear_storage_set_operands en s tx (proj1 Map)Visit Ts)as(tab & key & _ & Field & T & K & V).
destruct(runtime_transaction_field_row s bs pl rows n bo arr tx log builder msg fence first
storage_mark_row tab Layout ltac:(unfold storage_mark_row;cbn[tx_rows List.In];tauto)Field)
as(hp & row & Hp & Hi & Address & _ & Ready & Apart).
unfold heap_ptr_at in Ptr,Hp;rewrite Ptr in Hp;injection Hp as <-;subst tab.

destruct(returning_marked_heap_floor table_set s t (w2n h) ret (proj1(path_mapped _ _ _ _ Map Visit))
ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity)
(ex_intro _ h (conj Ptr (conj (N.le_refl _) Hi))) Run)as(stop & Next & Grow & _).
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
refine(clear_key_peer s t bs pl rows n bo arr tx log builder msg fence first h stop addr storage_mark_row row
Layout Ptr Next Grow D B ltac:(right;right;left;reflexivity)
ltac:(discriminate) Field Ready _ Seed).
intros b len a Low Len Top Sep Cell.
exact(reusable_set_segment s t h row key(n2w 1)ret Ready Ptr Hi
(path_mapped _ _ _ _ Map Visit)T K V Run b len a Low Len Top
((proj1(apart_as_segments _ _))Sep _ _ (conj eq_refl eq_refl)) Cell).
Qed.
End Qz385a.

Module Qz385b.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzdef Qz4f5 Qz8b7 Qzd4 Qz3 Qz17c Qz16e2 Qz1ead Qz3509 Qz318 Qz16a Qz12a4 Qzd52 Qz18 Qzdf7 Qze78 Qze89 Qz2ac Qz123e Qz12a3 Qze1 Qz31e Qze38 Qz81 Qz129a Qz54 Qz55 Qz3858 Qz3859 Qz3857 Qz37e1 Qz385a Qze97 Qz5 Qz8f2 Qz1eb3 Qz6ac Qz159 Qz129f Qz173 Qz129d Qz8c5 Qz1e69.
Open Scope N_scope.

Local Abbreviation clear_storage := (function_body guestFn_destroy_storage).
Local Abbreviation table_set := (function_body guestFn_htab_set).
Local Abbreviation journal_del := (function_body guestFn_jdel).
Local Abbreviation sk_make := (function_body guestFn_sk_make).

Local Definition clear_callees:=Eval vm_compute in call_closure 5000 [](Qze78.callees clear_storage).
Local Definition in_clear f:=existsb(fun k=>bool_decide(k=f))clear_callees.
Local Definition mark_call f:=bool_decide(f=strlit "htab_set").
Local Definition key_call f:=bool_decide(f=strlit "sk_make").
Local Definition clear_prefix_call f:=arithmetic_reader 10 f||mark_call f||key_call f.
Local Definition clear_prefix_leaf p:=arithmetic_read_only(arithmetic_reader 10)p.

Local Example clear_prefix_checked:
forallb(excluded_entry delete_site in_clear)(functions guestAst)=true /\
reached_prefix_check delete_site in_clear clear_prefix_leaf clear_prefix_call clear_storage=true.
Proof. vm_compute;split;reflexivity. Qed.

Local Example clear_prefix_decls:
FLOOKUP guest_table(strlit "htab_set")=Some(
[(strlit "t",One);(strlit "key",One);(strlit "value",One)],(table_set,One)) /\
FLOOKUP guest_table(strlit "sk_make")=Some([(strlit "addr",One);(strlit "key",One)],(sk_make,One)) /\
evm_quiet_fn(strlit "htab_set")=true /\evm_quiet_fn(strlit "sk_make")=true.
Proof. vm_compute;repeat split;reflexivity. Qed.

Local Opaque evaluate guest_table arithmetic_reader arithmetic_read_only.

Theorem credit_clear_key {F}(en t:state 64 F)
bs pl rows n bo arr tx log builder msg fence first ret addr:
let R:=fun st=>runtime_message_tables st bs pl rows n bo arr tx log builder msg fence first in
mapped en ->R en ->read_indexes en bs tx ->transaction_fields_after_record en tx ->
(forall spec,List.In spec tx_rows ->linked_transaction_field en tx spec) ->
storage_key_order bs tx ->FLOOKUP(globals en)sk_key=Some(ValWord(block_key_address bs)) ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->
FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) ->
w2n(block_key_address bs)+64<=w2n bo ->w2n log+journal_bytes<=w2n bo ->
evaluate(clear_storage,en)=(Some(panSem.Return ret),t) ->
clear_account_key en tx addr ->clear_account_key t tx addr.
Proof.
intros R Map Ready Reads Floor Links Order Sk Before After Log Cap Buffer Below Run0 Seed.
set(buf:=block_key_address bs)in *.
destruct(returning_storage_clear_cut en t ret (proj1 Map)Run0)
as[Early|(caller & z0 & last & value & At & Seen0 & Entry & Eval & Exit)].
- destruct(evaluate_invariants _ _ _ _ Run0)as(D & _ & B & _);exact(clear_key_data en t tx addr Early D B Seed).
- assert(Key:forall z,reached clear_storage en sk_make z ->FLOOKUP(globals z)sk_key=Some(ValWord buf)).
{ intros z Rz;destruct clear_record_checks as(_ & _ & ClosedSk & RootSk).
exact(eq_trans(proj2(reached_keeps_key _ _ ClosedSk _ _ _ _ (proj1 Map)RootSk Rz))Sk). }
set(P:=fun z:state 64 F=>clear_account_key z tx addr).
assert(Same:forall u v,memory_globals v=memory_globals u ->memaddrs v=memaddrs u ->be v=be u ->P u ->P v)
by(intros u v;exact(clear_key_data u v tx addr)).
destruct clear_prefix_checked as(Closed & Check).
assert(Prefix:P caller).
{ refine(framed_reached_prefix clear_storage en P Same Map delete_site in_clear clear_prefix_leaf clear_prefix_call
clear_storage en storage_clear_delete_call caller _ _ Closed Check (reached_root _ _) Seed At eq_refl).
- intros p Good u out v Seen Live Run _;destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _);refine(Same u v _ D B Live).
exact(arithmetic_read_only_sound _ (@arithmetic_reader_sound F 10) p Good u v out
(path_code _ _ (proj1 Map) _ _ Seen)Run).
- intros p f args Allowed Here u body ls rt out v Seen Live Call Run Flow.
unfold clear_prefix_call in Allowed;repeat rewrite orb_true_iff in Allowed.
pose proof(path_code _ _ (proj1 Map) _ _ Seen)as Code.
set(z:=set_locals ls(dec_clock u))in *.
assert(AtBody:reached clear_storage en body z).
{ refine(reached_child _ _ _ _ _ _ Seen _).
destruct p;cbn[calls_here]in Here;try contradiction;destruct Here as[-> ->].
- exact(called_run _ _ _ _ _ _ _ Call).
- exact(bound_run _ _ _ _ _ _ _ _ _ Call). }
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
pose proof Call as(vs & Args & Lookup & Tick).
destruct clear_prefix_decls as(SetDecl & KeyDecl & SetQuiet & KeyQuiet).
destruct Allowed as[[Pure|Write]|Make].
+ rewrite Code in Lookup;refine(Same u v _ D B Live).
exact(@arithmetic_reader_sound F 10 f Pure vs body ls rt Lookup z v out Code Run).
+ unfold mark_call in Write;apply bool_decide_spec in Write;subst f.
destruct(quiet_call_finishes_as_return u v(strlit "htab_set")args body ls rt out
Code SetQuiet Call Run Flow)as(rv & ->).
pose proof(mapped_body u _ _ _ _ _ _ _ _ Code SetDecl Lookup)as ->.
pose proof(proj1(indexed_storage_clear_reached_call en u p (strlit "htab_set") args
bs pl rows n bo arr tx log builder msg fence first Map Ready Reads Floor Order Sk Links Seen Here eq_refl))as Tables.
assert(Rz:R z)by exact(runtime_message_tables_same_data u z bs pl rows n bo arr tx log builder msg fence first eq_refl eq_refl eq_refl Tables).
exact(credit_mark_key en z v bs pl rows n bo arr tx log builder msg fence first rv addr Map Rz AtBody Run (Same u z eq_refl eq_refl eq_refl Live)).
+ unfold key_call in Make;apply bool_decide_spec in Make;subst f.
destruct(quiet_call_finishes_as_return u v(strlit "sk_make")args body ls rt out
Code KeyQuiet Call Run Flow)as(rv & ->).
pose proof(mapped_body u _ _ _ _ _ _ _ _ Code KeyDecl Lookup)as ->.
destruct(storage_key_range z v buf rv Code (Key z AtBody)
ltac:(pose proof(w2n_lt bo);lia)Run)as(Names & Words).
pose proof(proj1(indexed_storage_clear_reached_call en u p (strlit "sk_make") args
bs pl rows n bo arr tx log builder msg fence first Map Ready Reads Floor Order Sk Links Seen Here eq_refl))as Tables.
pose proof Tables as(hp & old & fresh & warm & Ptr & _).
assert(Next:heap_ptr_at v hp)by(unfold heap_ptr_at;rewrite Names;exact Ptr).
refine(clear_key_owned u v bs pl rows n bo arr tx log builder msg fence first hp hp addr buf 64
Tables Ptr Next (N.le_refl _) D B _ (proj2 Order) _ Live).
* left;apply active_key_region.
* intros a _ Bounds;apply Words;lia. }
destruct(indexed_storage_clear_reached_call en caller storage_clear_delete_call (strlit "jdel") storage_clear_delete_args
bs pl rows n bo arr tx log builder msg fence first Map Ready Reads Floor Order Sk Links At
ltac:(split;reflexivity) eq_refl)as(Tables & _ & _ & _ & Whole & _).
assert(TablesZ:R z0)by exact(runtime_message_tables_same_data caller z0 bs pl rows n bo arr tx log builder msg fence first
(f_equal (@memory_globals F) Entry)(f_equal (@memaddrs 64 F) Entry)(f_equal (@be 64 F) Entry) Tables).
assert(Outer:gas_cell z0 tx 32=gas_cell en tx 32).
{ change(gas_cell(state_frame z0)tx 32=gas_cell en tx 32);rewrite Entry;exact(Whole 32 ltac:(lia)). }
pose proof Ready as(hp & old & fresh & warm & Ptr & Align & Hi & BsTx & TxFence & Fence & Msg & First & Bs & Ts & _).
pose proof(transfer_table_bindings_at_reached en z0 clear_storage journal_del
(or_intror(or_introl eq_refl))(proj1 Map)Seen0)as Binding.
assert(J:FLOOKUP(globals z0)(strlit "journal")=Some(ValWord log))
by(rewrite Binding;[exact Log|cbn[transfer_table_bindings List.map List.In];tauto]).
assert(C:FLOOKUP(globals z0)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)))
by(rewrite Binding;[exact Cap|cbn[transfer_table_bindings List.map List.In];tauto]).
apply(Same last t (f_equal (@memory_globals F) Exit)(f_equal (@memaddrs 64 F) Exit)(f_equal (@be 64 F) Exit)).
exact(credit_delete_key en z0 last bs pl rows n bo arr tx log builder msg fence first value addr
Map TablesZ Ts Outer Before After J C Seen0 Eval
(Same caller z0 (f_equal (@memory_globals F) Entry)(f_equal (@memaddrs 64 F) Entry)(f_equal (@be 64 F) Entry) Prefix)).
Qed.

Lemma credit_commit_from_inputs {F}(entry:state 64 F) bo saved:
mapped entry ->(exists bs tx key,credit_index_inputs entry bs tx key) ->
credit_commit_seed entry bo saved.
Proof.
intros M (bs & tx & key & Inputs).
exists bs,tx,key;split;[exact Inputs|].
intros u v value Visit Eval Live
(base & pl & rows & n & arr & other & log & buf & msg & fence & first & Tables & Before & After & Gap & J & Cap & Order & Key & Buffer)
Bg Tg (Ix & Floor & Links & Resident).
pose proof Tables as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bs & Ts & _).
rewrite Bg in Bs;injection Bs as <-;rewrite Tg in Ts;injection Ts as <-.
exact(credit_clear_key u v bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first value key
(path_mapped _ _ _ _ M Visit) Tables Ix Floor Links Order Key Before After J Cap Buffer Gap Eval Resident).
Qed.
End Qz385b.

Module Qz385c.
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
Import Qz109e Qz10a4 Qz4f5 Qz1c6 Qzdd1 Qz1 Qz2dd Qz18 Qz2ac Qz81 Qz54 Qzbfc Qz5 Qz159 Qz4f.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Lemma account_update_with_address {F} root (start b fin:state 64 F) hp rv key:
has_word b(strlit "addr")key ->mapped start ->reached root start after_account_lookup b ->heap_ptr_at b hp ->w2n hp<=w2n heap_limit ->
evaluate(after_account_lookup,b)=(Some(panSem.Return rv),fin) ->
exists mid post,reached root start commit_balance mid /\
evaluate(commit_balance,mid)=(Some(panSem.Return rv),post) /\state_frame fin=state_frame post /\clock fin=clock post /\
fresh_allocation_frame b mid hp(heap_next hp(n2w 56)) /\w2n hp+56<=w2n(heap_next hp(n2w 56))<=w2n heap_limit /\
memaddrs mid=memaddrs b /\be mid=be b /\has_word mid(strlit "addr")key.
Proof.
intros Addr M Next H Hi Rest.
destruct(returning_sequence account_copy_call after_account_copy b fin rv eq_refl Rest)as(u & Copy & Add).
pose proof(path_mapped _ _ _ _ M Next)as Mb.
destruct(fresh_account_copy_call b u hp Mb H Hi Copy)as(Ac & Range & Fr).
assert(AtU:reached root start after_account_copy u)by(eapply reached_child;[exact Next|apply seq_right_run;exact Copy]).
destruct(binding_returns_with_clock _ _ _ _ _ _ _ _ _ _ AtU Add)as(args & add & l & sh & nb & sum & post & Args & Lk & SumAt & Plus & St & Rem & Finish & Cpost).
pose proof(return_bind_width _ _ _ _ _ u fin rv args add l sh nb sum Add Args Lk Plus)as Shape.
pose proof(path_mapped _ _ _ _ M AtU)as Mu;rewrite(proj1 Mu)in Lk.
lazymatch type of Plus with evaluate(_,?en)=_=>pose proof(arithmetic_reader_sound 8 (strlit "u256_add") ltac:(vm_compute;reflexivity) args add l sh Lk en sum _ (proj1 Mu) Plus)as Data end.
lazymatch type of Rem with evaluate(_,?en)=_=>set(st:=en)in * end.
assert(Word:has_word st(strlit "a")hp)by(unfold st,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Ac).
assert(Nb:FLOOKUP(locals st)(strlit "nb")=Some nb)by(unfold st;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(returning_sequence (Store(Op asm.Add[Var Local(strlit "a");Const(n2w 8)])(Var Local(strlit "nb")))commit_balance st post rv eq_refl Rem)as(mid & StoreRun & After).
assert(AtMid:reached root start commit_balance mid)by(eapply reached_child;[exact St|apply seq_right_run;exact StoreRun]).
destruct(copied_balance_store st mid hp nb Word Nb Shape ltac:(pose proof(w2n_lt(heap_next hp(n2w 56)));lia) StoreRun)as(Gm & Keep).
assert(Fm:fresh_allocation_frame b mid hp(heap_next hp(n2w 56))).
{ destruct Fr as(G & W);injection Data as Md Gd;split;[rewrite Gm;change(globals sum=globals b |+(strlit "heap_ptr",ValWord(heap_next hp(n2w 56))));rewrite Gd;exact G|intros a Old;rewrite Keep by exact Old;change(memory sum a=memory b a);rewrite Md;exact(W a Old)]. }
destruct(evaluate_invariants _ _ _ _ Copy)as(Du & _ & Bu & _);destruct(evaluate_invariants _ _ _ _ Plus)as(Ds & _ & Bs & _);destruct(evaluate_invariants _ _ _ _ StoreRun)as(Dm & _ & Bm & _).
exists mid,post;split;[exact AtMid|split;[exact After|split;[exact Finish|split;[exact Cpost|split;[exact Fm|split;[exact Range|]]]]]].
split;[rewrite Dm;change(memaddrs sum=memaddrs b);rewrite Ds;exact Du|].
split;[rewrite Bm;change(be sum=be b);rewrite Bs;exact Bu|].
assert(AddrU:has_word u(strlit "addr")key).
{ unfold has_word;rewrite(frame_slot_sound(strlit "addr")account_copy_call eq_refl _ _ _ Copy I);exact Addr. }
unfold has_word;rewrite(frame_slot_sound(strlit "addr")(Store(Op asm.Add[Var Local(strlit "a");Const(n2w 8)])(Var Local(strlit "nb")))eq_refl _ _ _ StoreRun I).
unfold st;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact AddrU.
Qed.
End Qz385c.

Module Qz385d.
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
Import Qz2ef Qz2409 Qz23b0 Qz182f Qz22f6 Qz3 Qz1 Qz450 Qz44f Qz23 Qz1c74 Qz1321 Qz18 Qz186f Qze7 Qz2ac Qz5d5 Qze3e Qz81 Qzf19 Qzbfc Qz203d Qze3 Qze97 Qzf0d Qz5 Qzab5 Qz1e Qz16da Qz1c58.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.

Import ListNotations.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Local Abbreviation optional_body := (function_body guestFn_get_account_optional).
Local Abbreviation final_account := (panLang.Return(Var Local(strlit "a"))).
Local Abbreviation empty_test := (If empty_sender_test empty_sender_call panLang.Skip).

Local Example optional_decl:
FLOOKUP guest_table(strlit "get_account_optional")=Some([(strlit "addr",One)],(optional_body,One)).
Proof. vm_compute;reflexivity. Qed.

Theorem payment_lookup_frozen input ctxt s0 k (en z:S) ret lower bs pl rows n bo arr tx log builder msg fence first target (owns:word 64->N->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start(function_body guestFn_get_account)en ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
lower<=clock z ->w2n sponge_frontier<=w2n bs ->runtime_tables_owning en bs tx msg fence first owns ->
owns bs 80 ->owns tx 72 ->owns fence(w2n first-w2n fence) ->owns(n2w 88)(w2n bs+80-88) ->
runtime_message_tables en bs pl rows n bo arr tx log builder msg fence first ->
table_resident_key_at en tx 8 20 target ->table_resident_key_at en bs 72 20 target ->
has_word en(strlit "addr")target ->
evaluate(function_body guestFn_get_account,en)=(Some(panSem.Return ret),z) ->
runtime_tables_owning z bs tx msg fence first owns /\ frozen owns bs en z.
Proof.
intros D start Root U P Time Sponge Seed BsR TxR MsgR P88 RM Tk Bk Addr Run.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 Root)as M.
pose proof(reached_root (function_body guestFn_get_account)en)as Visit.
destruct(reached_optional_return_high input ctxt s0 k en z ret D Root Run)as(args & ls0 & result & y & A0 & L0 & Get0 & HighK).
rewrite get_account_shape in Visit,Run,Root.
destruct(binding_returns_with_clock _ _ _ _ _ _ _ _ _ _ Visit Run)
as(vs & body & ls & rt & value & mid & last & Args & Lookup & ReadSite & Get & Post & Tail & Frame & _).
rewrite A0 in Args;injection Args as <-.
rewrite(proj1 M),L0 in Lookup;injection Lookup as Eb Els Er;subst body ls rt.
pose proof(eq_trans(eq_sym Get)Get0)as Same;injection Same as Ev Ez;subst value mid.
destruct(unary_entry_value _ _ _ _ _ _ _ _ optional_decl L0)as(m0 & -> & Lm & _).

assert(Em:m0=target).
{ cbn[extra.OPT_MMAP eval]in A0;unfold has_word in Addr;change(FLOOKUP(locals en)(strlit "addr"))with(eval en(Qze7.loc "addr"))in Addr;rewrite Addr in A0;injection A0 as E;exact(eq_sym E). }
subst m0.
set(e:=set_locals ls0(dec_clock en))in *.
assert(K:has_word e(strlit "addr")target)by(unfold has_word,e;cbn[set_locals locals];exact Lm).

pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ ReadSite Run Get0)as T.
destruct(resident_layout input ctxt s0 k e y result lower bs pl rows n bo arr tx log builder msg fence first
D (reached_trans _ _ _ _ _ _ Root ReadSite) U P Get0 ltac:(lia) Sponge target
(table_resident_key_frame en e _ _ _ _ eq_refl Tk)
(table_resident_key_frame en e _ _ _ _ eq_refl Bk) K
(runtime_msg_state_frame en e _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM) owns (runtime_tables_frame en e bs tx msg fence first owns eq_refl Seed) BsR TxR MsgR P88)as(Ry & Slot & Frozen).
pose proof Ry as(hp & old & fresh & warm & L).
pose proof L as(Ptr & Align & Lim & Bt & Tf & Fm & Mf & Fh & _).
destruct(empty_fresh start en y (set_var(strlit "a")result(set_locals(locals en)y)) last z _ hp ret
M0 (Qz450.declaration_base _ _ _ D) Root Post Ptr Align Lim ltac:(lia) eq_refl Tail Frame HighK)as(stop & Out).
split.
2:{ intros a Tr;rewrite(fresh_low _ _ _ _ Out a (N.le_trans _ _ _ Sponge(proj1 Tr))
(tracked_below y bs tx msg fence first owns hp a Slot Ptr Tr)).
exact(Frozen a Tr). }
pose proof(fresh_globals _ _ _ _ Out)as G.
refine(layout_reservations y z bs pl rows n bo arr tx log builder msg fence first hp stop old fresh warm L
(fresh_new _ _ _ _ Out)(fresh_aligned _ _ _ _ Out)(fresh_span _ _ _ _ Out)
(G (strlit "bs") ltac:(discriminate))(G (strlit "ts") ltac:(discriminate))(fresh_domain _ _ _ _ Out)(fresh_byte _ _ _ _ Out)_ owns Slot).
intros a Cell.
exact(fresh_low _ _ _ _ Out a (N.le_trans _ _ _ Sponge
(lookup_layout_above_block y _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ L a Cell))
(lookup_layout_below y _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ L a Cell)).
Qed.
End Qz385d.

Module Qz385e.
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
Import Qzd65 Qz2ef Qz2409 Qz23b0 Qz22f3 Qzd4 Qz3 Qz1 Qz450 Qz44f Qz4a Qz23 Qz1c50 Qz1c74 Qz1321 Qz18 Qz186f Qze7 Qz2ac Qz5d5 Qze3e Qz81 Qzf19 Qzbfc Qz203d Qze3 Qze97 Qz12ad Qz5 Qz670 Qzab5 Qz1e Qz6a5 Qz159 Qz1c58.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.

Import ListNotations.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Local Abbreviation optional_body := (function_body guestFn_get_account_optional).
Local Abbreviation final_account := (panLang.Return(Var Local(strlit "a"))).
Local Abbreviation empty_test := (If empty_sender_test empty_sender_call panLang.Skip).

Local Example optional_decl:
FLOOKUP guest_table(strlit "get_account_optional")=Some([(strlit "addr",One)],(optional_body,One)).
Proof. vm_compute;reflexivity. Qed.

Lemma output_extent (s:S) bs pl rows n bo arr tx log builder msg fence first hp:
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->
heap_ptr_at s hp -> w2n bs<=w2n bo ->
contained_word bo 72 (bo+n2w 32)%w /\ w2n bs<=w2n(bo+n2w 32)%w /\ w2n(bo+n2w 32)%w+8<=w2n hp.
Proof.
intros R H Gap.
assert(Own:message_table_regions bs pl rows n bo arr tx log builder fence first bo 72)
by(left;left;right;right;right;left;left;right;left;auto).
destruct R as(h & old & fresh & warm & Ptr & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bounds).
unfold heap_ptr_at in Ptr,H;rewrite Ptr in H;injection H as <-.
pose proof(proj2(proj2(Bounds bo 72 Own)))as Fit.
assert(Pos:w2n(bo+n2w 32)%w=w2n bo+32)by(rewrite frame_slot_offset by(pose proof(w2n_lt h);lia);reflexivity).
unfold contained_word;lia.
Qed.

Theorem resident_receipt_optional input ctxt initial k s t ret lower bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let start:=set_clock k initial in
reached Qz1e.entry_call start(function_body guestFn_get_account_optional)s ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
evaluate(function_body guestFn_get_account_optional,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
w2n sponge_frontier<=w2n bs ->
forall key,table_resident_key_at s tx 8 20 key ->table_resident_key_at s bs 72 20 key ->has_word s(strlit "addr")key ->
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->
w2n bs<=w2n bo ->
runtime_message_tables t bs pl rows n bo arr tx log builder msg fence first /\ gas_cell t bo 32=gas_cell s bo 32.
Proof.
intros D start Visit U P Run Time Sponge key Kp Kb Ka RM Gap.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst initial D)|exact(declaration_domain guestAst _ initial D)]).
pose proof(path_mapped _ _ _ _ M Visit)as Ms.
set(owns:=message_table_regions bs pl rows n bo arr tx log builder fence first).
assert(Own:owns bo 72)by(left;left;right;right;right;left;left;right;left;auto).
pose proof RM as(h & _ & _ & _ & Ptr & _).
pose proof(proj1(output_extent s _ _ _ _ _ _ _ _ _ _ _ _ h RM Ptr Gap))as Cell.
refine(resident_optional bs pl rows n bo arr tx log builder msg fence first
(function_body guestFn_get_account_optional) s Ms (fun st=>gas_cell st bo 32=gas_cell s bo 32) _ _ _ _ s t key ret
(reached_root _ _) RM Kp Kb Ka Run eq_refl).
- intros x y R E I;exact(eq_trans(f_equal(fun st:S=>gas_cell st bo 32) E)I).
- intros x y addr R T Mx _ A Mark I.
exact(eq_trans(owning_transaction_read_mark_owned x y bs tx msg fence first owns (Build_record_table 8 20 24 32) "addr" addr R (or_introl eq_refl) Mx A Mark bo 72 _ Own Cell)I).
- intros x y addr v R T Mx _ _ Mark I.
exact(eq_trans(owning_block_read_mark_owned x y bs tx msg fence first owns v R Mx Mark bo 72 _ Own Cell)I).
- intros x y rv AtW Rm Read I.
pose proof(Qze3.reached_trans _ _ _ _ _ _ Visit AtW)as Where.
destruct(indexed_witness_nibble_order input ctxt initial k x D Where)as(bs' & nib & B & Nib & Before).
pose proof Rm as(hp & old & fresh & warm & H & Al & Hi & BsTx & TxF & Fence & Msg & First & Bs & _).
rewrite Bs in B;injection B as <-.
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ AtW Run Read)as Tl.
destruct(returning_witness_block_heap_effect input ctxt initial k x y lower bs hp nib rv D Where U P ltac:(lia) H Al ltac:(lia) Sponge Nib Before Read)
as(next & Hn & Aln & Span & BG & TG & Dom & Be & Keep).
split;[exact(returning_witness_keeps_runtime_tables input ctxt initial k x y lower bs pl rows n bo arr tx log builder msg fence first nib rv D Where U P ltac:(lia) Rm Sponge Nib Before Read)|].
pose proof(output_extent x _ _ _ _ _ _ _ _ _ _ _ _ hp Rm H Gap)as(_ & Lo & HiWord).
exact(eq_trans(Keep (bo+n2w 32)%w ltac:(lia) ltac:(lia))I).
Qed.

Theorem resident_receipt_lookup input ctxt s0 k (en z:S) ret lower bs pl rows n bo arr tx log builder msg fence first target:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start(function_body guestFn_get_account)en ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
lower<=clock z ->w2n sponge_frontier<=w2n bs ->w2n bs<=w2n bo ->
runtime_message_tables en bs pl rows n bo arr tx log builder msg fence first ->
table_resident_key_at en tx 8 20 target ->table_resident_key_at en bs 72 20 target ->
has_word en(strlit "addr")target ->
evaluate(function_body guestFn_get_account,en)=(Some(panSem.Return ret),z) ->
runtime_message_tables z bs pl rows n bo arr tx log builder msg fence first /\ gas_cell z bo 32=gas_cell en bo 32.
Proof.
intros D start Root U P Time Sponge Gap RM Tk Bk Addr Run.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 Root)as M.
pose proof(reached_root (function_body guestFn_get_account)en)as Visit.
destruct(reached_optional_return_high input ctxt s0 k en z ret D Root Run)as(args & ls0 & result & y & A0 & L0 & Get0 & HighK).
rewrite get_account_shape in Visit,Run,Root.
destruct(binding_returns_with_clock _ _ _ _ _ _ _ _ _ _ Visit Run)
as(vs & body & ls & rt & value & mid & last & Args & Lookup & ReadSite & Get & Post & Tail & Frame & _).
rewrite A0 in Args;injection Args as <-.
rewrite(proj1 M),L0 in Lookup;injection Lookup as Eb Els Er;subst body ls rt.
pose proof(eq_trans(eq_sym Get)Get0)as Same;injection Same as Ev Ez;subst value mid.
destruct(unary_entry_value _ _ _ _ _ _ _ _ optional_decl L0)as(m0 & -> & Lm & _).

assert(Em:m0=target).
{ cbn[extra.OPT_MMAP eval]in A0;unfold has_word in Addr;change(FLOOKUP(locals en)(strlit "addr"))with(eval en(Qze7.loc "addr"))in Addr;rewrite Addr in A0;injection A0 as E;exact(eq_sym E). }
subst m0.
set(e:=set_locals ls0(dec_clock en))in *.
assert(K:has_word e(strlit "addr")target)by(unfold has_word,e;cbn[set_locals locals];exact Lm).

pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ ReadSite Run Get0)as T.
destruct(resident_receipt_optional input ctxt s0 k e y result lower bs pl rows n bo arr tx log builder msg fence first
D (reached_trans _ _ _ _ _ _ Root ReadSite) U P Get0 ltac:(lia) Sponge target
(table_resident_key_frame en e _ _ _ _ eq_refl Tk)
(table_resident_key_frame en e _ _ _ _ eq_refl Bk) K
(runtime_msg_state_frame en e _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM) Gap)as(Ry & Slot).
pose proof Ry as(hp & old & fresh & warm & L).
pose proof L as(Ptr & Align & Lim & Bt & Tf & Fm & Mf & Fh & _).
destruct(empty_fresh start en y (set_var(strlit "a")result(set_locals(locals en)y)) last z _ hp ret
M0 (Qz450.declaration_base _ _ _ D) Root Post Ptr Align Lim ltac:(lia) eq_refl Tail Frame HighK)as(stop & Out).
split.
2:{ pose proof(output_extent y _ _ _ _ _ _ _ _ _ _ _ _ hp Ry Ptr Gap)as(_ & Lo & HiWord).
exact(eq_trans(fresh_low _ _ _ _ Out (bo+n2w 32)%w ltac:(lia) ltac:(lia))Slot). }
exists stop,old,fresh,warm.
pose proof(fresh_globals _ _ _ _ Out)as G.
refine(runtime_lookup_layout_frame y z bs pl rows n bo arr tx log builder msg fence first hp stop old fresh warm L
(fresh_new _ _ _ _ Out)(fresh_aligned _ _ _ _ Out)(fresh_span _ _ _ _ Out)
(G (strlit "bs") ltac:(discriminate))(G (strlit "ts") ltac:(discriminate))(fresh_domain _ _ _ _ Out)(fresh_byte _ _ _ _ Out)_).
intros a Cell.
exact(fresh_low _ _ _ _ Out a (N.le_trans _ _ _ Sponge
(lookup_layout_above_block y _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ L a Cell))
(lookup_layout_below y _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ L a Cell)).
Qed.
End Qz385e.

Module Qz385f.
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
Import Qz8b7 Qzd4 Qz3 Qz1 Qz44f Qz1c4d Qz5d5 Qze1 Qz81 Qz129a Qz54 Qz55 Qz350c Qz37de Qz37e3 Qz37e1 Qz3506 Qz37e6 Qz3504 Qz385e Qz5 Qz1e Qz129f Qz129d.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import SourceSemantics Parameters.
Local Abbreviation lookup_body:=(function_body guestFn_get_account).

Definition credit_site_ready {F}(s:state 64 F) key:=settlement_read s key /\credit_clear_fields s.

Lemma credit_site_frame {F}(u s:state 64 F)key:
state_frame s=state_frame u ->credit_site_ready u key ->credit_site_ready s key.
Proof.
intros Frame ((bs & tx & B & T & Ix & Mode) & Fields).
assert(G:globals s=globals u)by exact(f_equal (@globals 64 F) Frame).
split.
- exists bs,tx;rewrite G;refine(conj B(conj T(conj (read_indexes_state_frame u s bs tx Frame Ix) _))).
destruct Mode as[Low|(m & f & a & Al & owns & R & Own)];[now left|right].
exists m,f,a;split;[exact Al|exists owns;exact(conj(owning_state_frame u s bs tx m f a owns Frame R) Own)].
- intros b x Bg Tg;rewrite G in Bg,Tg.
destruct(Fields b x Bg Tg)as(I & L & Rows).
split;[exact(read_indexes_state_frame u s b x Frame I)|split].
+ apply(transaction_field_floor_frame u s x L);intros;unfold gas_cell;rewrite(f_equal (@memory 64 F) Frame:memory s=memory u);reflexivity.
+ intros spec InRow;exact(linked_transaction_field_data u s x spec (f_equal (@memory_globals F) Frame)
(f_equal (@memaddrs 64 F) Frame)(f_equal (@be 64 F) Frame)(Rows spec InRow)).
Qed.

Theorem credit_site_lookup input ctxt s0 k lower bo word s t rv addr:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
reached Qz1e.entry_call start lookup_body s ->
evaluate(lookup_body,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->
joint_credit bo word s ->has_word s(strlit "addr")addr ->credit_site_ready s addr ->
(forall bs,FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) ->w2n sponge_frontier<=w2n bs /\w2n bs<=w2n bo) ->
joint_credit bo word t /\after_credit_lookup t addr.
Proof.
intros D start U P Root Run Time (Group & Slot) Addr (Read & Fields) Bounds.
pose proof Group as(bs & pl & rows & n & arr & tx & log & buf & msg & fence & first & Journal & Tables).
pose proof(journal_return s t lookup_body _ log (path_code Qz1e.entry_call start (evaluate_decls_functions _ guestAst s0 D) _ _ Root) eq_refl Run Journal)as Kept.
pose proof Tables as(hp & old & fresh & warm & Ptr & A & Cap & Pos & X & Y & Z & Top & Bs & Ts & _).
destruct(Bounds bs Bs)as(Front & Gap).
destruct(settlement_read_resident s bo addr bs tx Group Read Bs Ts)as(Tk & Bk).
assert(Seed:credit_lookup_inputs s bs tx addr).
{ refine(conj Bs(conj Ts(conj Addr(conj Fields _)))).
destruct Read as(b & x & B & T & _ & Mode).
rewrite Bs in B;injection B as <-;rewrite Ts in T;injection T as <-.
destruct Mode as[Low|Reg];[left;lia|now right]. }
destruct(indexed_credit_lookup input ctxt s0 k s t rv lower bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first addr
D Root U P Time Front (credit_lookup_seed s bo bs tx addr Group Seed) Tables Tk Bk Addr Run)as(End & After).
split.
- split;[exists bs,pl,rows,n,arr,tx,log,buf,msg,fence,first;exact(conj Kept End)|].
exact(eq_trans(proj2(resident_receipt_lookup input ctxt s0 k s t rv lower bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first addr
D Root U P Time Front Gap Tables Tk Bk Addr Run))Slot).
- destruct End as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & B & T & _).
exists bs,tx;exact(conj B(conj T After)).
Qed.
End Qz385f.

Module Qz3860.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1bd0 Qzfc Qz32a Qz1011 Qz81 Qz55 Qz3510 Qz3505 Qzf7 Qz5 Qz1010 Qzfe5 Qzfe6.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import List.
Import ListNotations.

Definition sender_credit:=ether_call[sender_operand;credit_amount "gra"].



Fixpoint pair_after_bindings(p:prog 64):option(prog 64*prog 64):=
match p with
|Dec _ _ _ q=>pair_after_bindings q
|DecCall _ _ f _ q=>if credit_reader f then pair_after_bindings q else None
|Seq a(Seq b rest)=>match collect_sites ether_mark rest with nil=>Some(a,b)|_=>None end
|_=>None end.
End Qz3860.

Module Qz3861.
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
Import Qz105f Qzd4 Qz3 Qz1 Qz378 Qz615 Qz186f Qz81 Qz54 Qz55 Qz3510 Qz350c Qz3512 Qz3860 Qz2e47 Qz385f Qz3504 Qz3511 Qz679 Qzf7 Qz5 Qz1010 Qz173 Qzfe6.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation credit_body:=(function_body guestFn_create_ether).
Local Abbreviation lookup_body:=(function_body guestFn_get_account).
Local Abbreviation commit_body:=(function_body guestFn_modify_state_commit).

Import SourceSemantics Parameters.
Import HostMemory.
Lemma credit_address_ready {F}(s:state 64 F)bo key:
settlement_group s bo ->credit_clear_fields s ->credit_address s key ->credit_site_ready s key.
Proof.
intros (bs & pl & rows & n & arr & tx & log & buf & msg & fence & first & _ &
_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & B & T & _) Fields Addr.
split;[|exact Fields].
exists bs,tx;exact(conj B(conj T(conj(proj1(Fields bs tx B T))(Addr bs tx B T)))).
Qed.













Import Qz352c.
End Qz3861.

Module Qz3862.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Qzd65 Qz8b7 Qzd4 Qz3 Qz1e67 Qz1 Qz18 Qz2ac Qz81 Qz55 Qz385b Qz3857 Qz37e1 Qz37e0 Qz3506 Qz3508 Qz352c Qz3504 Qz1e6b Qz1659 Qz5 Qz6a5.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Local Abbreviation commit := (function_body guestFn_modify_state_commit).
Local Abbreviation js := (function_body guestFn_jset).
Local Definition account_row:=Build_record_table 16 20 24 32.

Local Abbreviation clear_storage:=(function_body guestFn_destroy_storage).
End Qz3862.

Module Qz3863.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.

Import Qzd65 Qz225c Qz182f Qz1839 Qz8b7 Qzd4 Qz3 Qz1e66 Qz1e67 Qz1 Qzd52 Qz18 Qz129e Qz2ac Qzd5d Qz81 Qz129a Qz54 Qzed2 Qz37e0 Qz3506 Qz3508 Qz352c Qz3504 Qz1620 Qz1659 Qzdd3 Qz1eae Qze97 Qz129c Qz5 Qz670 Qzc08 Qz233a Qz8f2 Qz6a5 Qz159 Qz8c5 Qzebc.
Open Scope N_scope.

Local Abbreviation commit := (function_body guestFn_modify_state_commit).
Local Abbreviation jset := (function_body guestFn_jset).
Local Definition account_row:=Build_record_table 16 20 24 32.

Local Opaque evaluate guest_table guestAst.
End Qz3863.

Module Qz3864.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Qzd4 Qz3 Qz1 Qz18 Qz2ac Qz81 Qz37e1 Qz37e0 Qz3506 Qz3508 Qz3862 Qz352c Qz3863 Qze3 Qz5 Qz6a5.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Local Abbreviation commit := (function_body guestFn_modify_state_commit).
Local Abbreviation js := (function_body guestFn_jset).
Local Definition account_row:=Build_record_table 16 20 24 32.

Local Abbreviation clear_storage:=(function_body guestFn_destroy_storage).




Local Abbreviation credit_body:=(function_body guestFn_create_ether).
End Qz3864.

Module Qz3865.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.

Import Qzd65 Qz225c Qz220e Qz182f Qzd4 Qz3 Qz16e2 Qz16e8 Qzd52 Qzdcd Qz18 Qzdf2 Qzc0c Qz129e Qz2ac Qzd5d Qz81 Qz129a Qz54 Qzed2 Qz1659 Qz1834 Qzefe Qz16de Qze97 Qzf0d Qz129c Qz670 Qzc08 Qz6a5 Qz159 Qz129f Qzd60 Qz129d Qz8c5 Qzebc Qz4f.
Open Scope N_scope.

Local Abbreviation clear_storage:=(function_body guestFn_destroy_storage).
Local Abbreviation table_set:=(function_body guestFn_htab_set).
Local Abbreviation journal_del:=(function_body guestFn_jdel).
Local Definition storage_mark_row:=Build_record_table 24 52 56 32.
Local Definition storage_outer_row:=Build_record_table 32 20 24 8.
End Qz3865.

Module Qz3866.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz4f5 Qz220f Qz220e Qzd4 Qz3 Qz17c Qz16e2 Qz1ead Qz3509 Qz318 Qz16a Qzd52 Qz18 Qzdf7 Qze78 Qze89 Qz123e Qz12a3 Qze1 Qz31e Qze38 Qz81 Qz129a Qz54 Qz55 Qz3865 Qze97 Qzf0d Qz5 Qz670 Qz8f2 Qz1eb3 Qz6ac Qz16da Qz129f Qz173 Qz129d Qz8c5 Qz1e69.
Open Scope N_scope.

Local Abbreviation clear_storage := (function_body guestFn_destroy_storage).
Local Abbreviation table_set := (function_body guestFn_htab_set).
Local Abbreviation journal_del := (function_body guestFn_jdel).
Local Abbreviation sk_make := (function_body guestFn_sk_make).

Local Definition clear_callees:=Eval vm_compute in call_closure 5000 [](Qze78.callees clear_storage).
Local Definition in_clear f:=existsb(fun k=>bool_decide(k=f))clear_callees.
Local Definition mark_call f:=bool_decide(f=strlit "htab_set").
Local Definition key_call f:=bool_decide(f=strlit "sk_make").
Local Definition clear_prefix_call f:=arithmetic_reader 10 f||mark_call f||key_call f.
Local Definition clear_prefix_leaf p:=arithmetic_read_only(arithmetic_reader 10)p.

Local Example clear_prefix_checked:
forallb(excluded_entry delete_site in_clear)(functions guestAst)=true /\
reached_prefix_check delete_site in_clear clear_prefix_leaf clear_prefix_call clear_storage=true.
Proof. vm_compute;split;reflexivity. Qed.

Local Example clear_prefix_decls:
FLOOKUP guest_table(strlit "htab_set")=Some(
[(strlit "t",One);(strlit "key",One);(strlit "value",One)],(table_set,One)) /\
FLOOKUP guest_table(strlit "sk_make")=Some([(strlit "addr",One);(strlit "key",One)],(sk_make,One)) /\
evm_quiet_fn(strlit "htab_set")=true /\evm_quiet_fn(strlit "sk_make")=true.
Proof. vm_compute;repeat split;reflexivity. Qed.

Local Opaque evaluate guest_table arithmetic_reader arithmetic_read_only.
End Qz3866.

Module Qz3867.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.

Import Qzd65 Qz8b7 Qz3 Qz18 Qz2ac Qz3864 Qz352c Qz3866 Qz3504 Qz1620 Qz1659 Qze97 Qz5 Qz670 Qz8f2 Qz6a5.
Open Scope N_scope.

Local Abbreviation commit := (function_body guestFn_modify_state_commit).
Local Abbreviation jset := (function_body guestFn_jset).
Local Definition account_row:=Build_record_table 16 20 24 32.

Local Opaque evaluate guest_table guestAst.

Local Abbreviation clear_storage:=(function_body guestFn_destroy_storage).
End Qz3867.

Module Qz3868.
(* The payload row words lie below the block state and above both scratch areas. *)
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
Import Qz1c5b Qzd65 Qz2244 Qz182f Qz22f6 Qz3 Qz1 Qz44f Qz12bc Qz186f Qz1c51 Qz5d5 Qz81 Qzf19 Qz2f53 Qz203d Qze3 Qze99 Qze97 Qzf0d Qz5 Qz1e Qzddd Qz1c58.
Import Qz1631 Qz36fb.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Theorem history_getter_tracked input ctxt initial k s t ret lower bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let start:=set_clock k initial in
reached Qz1e.entry_call start(function_body guestFn_get_account)s ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
evaluate(function_body guestFn_get_account,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
w2n sponge_frontier<=w2n bs ->
forall key,receipt_query s bs tx key ->has_word s(strlit "addr")key ->
lookup_indexes s bs pl rows n bo arr tx log builder msg fence first ->
forall X,runtime_tables_owning s bs tx msg fence first X ->frozen X (low_spot start) s t.
Proof.
intros D start Visit U P Run Time Sponge key Query Ka Ix X RX.
pose proof(proj1 Ix)as RM.
set(base:=message_table_regions bs pl rows n bo arr tx log builder fence first).
set(O:=fun ptr len=>base ptr len \/X ptr len).
pose proof(join_reservations s bs tx msg fence first base X RM RX)as Tables.
assert(BsR:O bs 80)by(left;left;left;left;split;reflexivity).
assert(TxR:O tx 72)by(left;left;right;split;reflexivity).
assert(MsgR:O fence(w2n first-w2n fence))by(left;right;split;reflexivity).
assert(P88:O(n2w 88)(w2n bs+80-88))by(left;left;left;right;right;right;right;right;split;reflexivity).
assert(Watch:frozen O (low_spot start) s t).
{ destruct Query as[Separated|(TxKey & BlockKey)].
- assert(L:lookup_key s bs tx key).
{ destruct Separated as[Lo|Hi];[exact(paid_low_key s bs pl rows n bo arr tx log builder msg fence first key Ix Lo)|now left]. }
destruct(key_facts_of_lookup s bs tx key (proj2(proj2 Ix)) L)as(Tx & Bl).
exact(proj2(proj2(tri_account_tables_k (low_spot start) input ctxt initial k(function_body guestFn_get_account)s s t ret bs pl rows n bo arr tx log builder msg fence first O
D Visit(reached_root _ _) RM Tables BsR TxR MsgR Sponge key Tx Bl Ka
(witness_tri input ctxt initial k s t ret lower bs pl rows n bo arr tx log builder msg fence first O s D Visit U P Run Time Sponge P88)Run))).
- assert(Pair:runtime_message_tables t bs pl rows n bo arr tx log builder msg fence first /\
runtime_tables_owning t bs tx msg fence first O /\frozen O (low_spot start) s t).
{ refine(returning_account_frame_k input ctxt initial k(function_body guestFn_get_account)s s t ret
(fun u=>runtime_message_tables u bs pl rows n bo arr tx log builder msg fence first /\
runtime_tables_owning u bs tx msg fence first O /\frozen O (low_spot start) s u)
D Visit(reached_root _ _)(conj RM(conj Tables(fun a _=>eq_refl))) _ _ _ _ Run).
- intros u v E (R & A & Fz);split;[exact(runtime_msg_state_frame u v _ _ _ _ _ _ _ _ _ _ _ _ E R)|].
exact(conj(preserve_reservations_frame u v bs tx msg fence first E O A)(frozen_frame O (low_spot start) s u v E Fz)).
- intros u((hp & _ & _ & _ & H & Al & Hi & B & T & Fm & Mf & End & _) & _).
exists hp;split;[exact H|split;[exact Al|lia]].
- intros u v hp next (R & A & Fz) Fr;split.
+ exact(runtime_heap_frame u v bs pl rows n bo arr tx log builder msg fence first hp next R Fr).
+ split;[exact(owning_heap_frame u v _ _ _ _ _ _ hp next A Fr)|].
intros a T;rewrite(table_older_words _ _ _ _ Fr a(tracked_below u (low_spot start) bs tx msg fence first O hp a A(table_heap_before _ _ _ _ Fr)T));exact(Fz a T).
- intros en last v At Fr Ad (R & A & Fz) Opt.
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ At Run Opt)as Ck.
pose proof(reached_trans _ _ _ _ _ _ Visit At)as Site.
destruct(resident_layout input ctxt initial k en last v lower bs pl rows n bo arr tx log builder msg fence first
D Site U P Opt ltac:(lia) Sponge key (table_resident_key_frame s en tx 8 20 key Fr TxKey)
(table_resident_key_frame s en bs 72 20 key Fr BlockKey) (Ad key Ka) R O A BsR TxR MsgR P88)
as(Post & Own & Keep).
exact(conj Post(conj Own(fun a H=>eq_trans(Keep a H)(Fz a H)))). }
exact(proj2(proj2 Pair)). }
intros a (Lo & b & len & R & C);apply Watch;split;[exact Lo|exists b,len;exact(conj(or_intror R) C)].
Qed.
End Qz3868.

Module Qz3869.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import panSem panProps.
Import alist.
Import Base Classical.
Import words.
Import extra.
Import option.
Import alignment.
Import asm.
Import Ast HostMemory.
Import Parameters.
Import SourceSemantics.
Import SourceSemantics Parameters.
Import HostMemory.
Import Classical.
Import panProps.
Import Qzd65 Qz225c Qz182f Qz1839 Qz8b7 Qzd4 Qz3 Qz1e66 Qz1e67 Qz1 Qzd52 Qz18 Qz129e Qz2ac Qzd5d Qz81 Qz129a Qz54 Qzed2 Qz37e0 Qz3506 Qz3508 Qz352c Qz3504 Qz1620 Qz1659 Qzdd3 Qz1eae Qze97 Qz129c Qz5 Qz670 Qzc08 Qz233a Qz8f2 Qz6a5 Qz159 Qz8c5 Qzebc Qz55 Qz385b Qz3857 Qz37e1 Qz1e6b Qz2ef Qz1c6 Qz10d5 Qz186f Qz15b0 Qze1 Qz385c Qz37e3 Qzbfc Qz679 Qzddd Qz173 Qz1c58 Qz4f Qz2409 Qz23b0 Qz22f6 Qz450 Qz44f Qz23 Qz1c74 Qz1321 Qze7 Qz5d5 Qze3e Qzf19 Qz203d Qze3 Qzf0d Qzab5 Qz1e Qz16da Qz37de Qz385d Qz385f Qz105f Qz3510 Qz3861 Qz3860 Qzf7 Qz1010 Qzfe6 Qz3864 Qz3867 ReceiptHistoryRelocationStep Qz32aa ReceiptHistoryCoveredDestroy Qzdf7 Qz16ee.
Import Qz220d.
Import Qz1379.
Import Qz1c5b.
Import Qze99.
Import Qz1c51.
Import Qz12a3.
Import Qz4a.

Import panLang.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation commit := (function_body guestFn_modify_state_commit).
Local Abbreviation commit_body := (function_body guestFn_modify_state_commit).
Local Abbreviation jset := (function_body guestFn_jset).
Local Abbreviation clear_storage := (function_body guestFn_destroy_storage).
Local Abbreviation credit_body := (function_body guestFn_create_ether).
Local Abbreviation lookup_body := (function_body guestFn_get_account).
Local Definition account_row:=Build_record_table 16 20 24 32.

(* Words an account credit leaves alone: those of a reserved region above the
   journal and the key buffer, and those below the block state. *)
Definition kept_word (start:S)(log bs b p:word 64):=
(w2n log+journal_bytes<=w2n b /\w2n(block_key_address bs)+64<=w2n b) \/
(w2n p+8<=w2n bs /\Qz36fb.low_spot start p).
Definition kept_step (start:S)(log:word 64)(s t:S)bs tx msg fence first:=
forall X,runtime_tables_owning s bs tx msg fence first X ->
runtime_tables_owning t bs tx msg fence first X /\
forall b len p,X b len ->contained_word b len p ->kept_word start log bs b p ->memory t p=memory s p.

Lemma kept_trans start log (s x t:S)bs tx msg fence first:
kept_step start log s x bs tx msg fence first ->kept_step start log x t bs tx msg fence first ->
kept_step start log s t bs tx msg fence first.
Proof.
intros A B X R;destruct(A X R)as(Rx & Ka);destruct(B X Rx)as(Rt & Kb).
split;[exact Rt|intros b len p I W K;exact(eq_trans(Kb b len p I W K)(Ka b len p I W K))].
Qed.

Lemma kept_data start log (s t:S)bs tx msg fence first:
memory_globals t=memory_globals s ->memaddrs t=memaddrs s ->be t=be s ->kept_step start log s t bs tx msg fence first.
Proof.
intros D A B X R;split;[exact(owning_data_same s t bs tx msg fence first X R D A B)|].
now rewrite(f_equal fst D:memory t=memory s).
Qed.

Lemma kept_both start log (s t:S)bs tx msg fence first:
history_relocation_step log s t bs tx msg fence first ->
Qz382b.history_relocation_step log s t bs tx msg fence first ->
kept_step start log s t bs tx msg fence first.
Proof.
intros A B X R;destruct(A X R)as(Rt & Hi);destruct(B X R)as(_ & Lo).
split;[exact Rt|intros b len p I W [K|(K & _)]].
- exact(Hi b len I K p W).
- exact(Lo b len I Logic.I p (conj W K)).
Qed.

(* The account key is already resident, so the setter writes only its own table. *)
Theorem kept_jset (start en s t:S) bs pl rows n bo arr tx log builder msg fence first ret key:
mapped en ->reached commit en jset s ->
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->
bound_credit_index s bs tx key ->has_word s(strlit "key")key ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->
FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) ->
evaluate(jset,s)=(Some(panSem.Return ret),t) ->
runtime_message_tables t bs pl rows n bo arr tx log builder msg fence first /\
kept_step start log s t bs tx msg fence first.
Proof.
intros Map Visit Tables (Bg & Tg & Reads & Floor & Links & h0 & r0 & H0 & Old & OldRow & Resident) K0 Before After Log Cap Run.
pose proof Tables as(hp & old & fresh & warm & Ptr & Al & Limit & BsTx & TxFence & Fence & Msg & First & Block & Ts & _).
destruct(commit_jset_operands en s tx (proj1 Map)Visit Ts)as(tab & arg & value & _ & Field & T & K & V).
unfold has_word in K0,K;rewrite K0 in K;injection K as <-.
destruct(returning_jset_writer_frame jset s s t hp log tab key value ret
(path_mapped _ _ _ _ Map Visit)Ptr Limit ltac:(pose proof(w2n_lt hp);lia)Log Cap T K0 V (reached_root _ _)Run)
as(z & last & rv & stop & count & At & Eval & End & _ & Tab & Key & Value & Align & Span & _ &
Names & Domain & Byte & Write).
assert(Stop:heap_ptr_at z stop)by(unfold heap_ptr_at;rewrite Names,!FLOOKUP_UPDATE;reflexivity).
set(R:=fun st:S=>runtime_message_tables st bs pl rows n bo arr tx log builder msg fence first).
assert(Layout:R z /\read_indexes z bs tx).
{ apply(runtime_journal_keeps_read_indexes s z bs pl rows n bo arr tx log builder msg fence first
hp stop Tables Reads Ptr Stop Align Span Before After);try assumption.
- rewrite Names,!FLOOKUP_UPDATE;reflexivity.
- rewrite Names,!FLOOKUP_UPDATE;reflexivity.
- intros addr Low Away;exact(Write addr(or_introl Low)Away). }
assert(Own:message_table_regions bs pl rows n bo arr tx log builder fence first log journal_bytes).
{ left;left;unfold withdrawal_block_regions;right;right;right;left;right;split;reflexivity. }
destruct(old_owned_region_keeps_transaction_fields s z bs pl rows n bo arr tx log builder msg fence first
hp stop log journal_bytes Tables Ptr Stop (proj1 Span)Own After Domain Byte
(fun addr Low Away=>Write addr(or_introl Low)ltac:(lia)))as(Cells & RowFrame).
assert(Slot:gas_cell z tx 16=Word tab)by(rewrite Cells by(lia);exact Field).
assert(Member:List.In account_row tx_rows)by(right;left;reflexivity).
destruct(runtime_transaction_field_row s bs pl rows n bo arr tx log builder msg fence first
account_row tab Tables Member Field)as(h & row & H & _ & Address & _ & Ready & Apart).
unfold heap_ptr_at in H,Ptr,H0;rewrite Ptr in H,H0;injection H as <-;injection H0 as <-;subst tab.
rewrite Field in Old;injection Old as Same.
assert(Chosen:r0=row)by exact(reusable_address_unique s hp hp r0 row(proj1 OldRow)Ready (eq_sym Same)).
subst r0.
assert(Carry:reusable_instance_ready z stop row).
{ refine(journal_prefix_reusable_row s z hp stop log row Ready _ (proj1 Span) Domain Byte Write).
intros x len b n0 [-> ->] Seg;exact(Apart _ _ _ _ Own Seg). }
pose proof(path_mapped _ _ _ _(path_mapped _ _ _ _ Map Visit)At)as MapZ.
assert(Row:truncate_row z stop row).
{ destruct(RowFrame account_row Member(Links account_row Member))as(h & current & H & Current & Linked).
change(gas_cell z tx 16=Word(table_address current))in Current.
unfold heap_ptr_at in Stop,H;rewrite Stop in H;injection H as <-.
rewrite Slot in Current;injection Current as Adr.
assert(Eq:current=row)by exact(reusable_address_unique z stop stop current row (proj1 Linked)Carry(eq_sym Adr)).
subst current;exact Linked. }
pose proof(widen_resident_read_key hp stop row key Resident (proj1 Span))as Query.
assert(Q:resident_tx_key z (table_address row) key)by(exists stop,row;exact(conj Stop(conj eq_refl(conj Row Query)))).
assert(Step:forall X,runtime_tables_owning s bs tx msg fence first X ->
runtime_tables_owning t bs tx msg fence first X /\
forall b len p,X b len ->contained_word b len p ->kept_word start log bs b p ->memory t p=memory s p).
{ intros X RX.
set(base:=message_table_regions bs pl rows n bo arr tx log builder fence first).
set(O:=fun ptr len=>base ptr len \/X ptr len).
pose proof(join_reservations s bs tx msg fence first base X Tables RX)as Group.
assert(GroupZ:runtime_tables_owning z bs tx msg fence first O).
{ refine(proj1(history_relocation_journal s z bs pl rows n bo arr tx log builder msg fence first
hp stop Tables Ptr Stop Align Span Before After _ _ Domain Byte _ O Group)).
- rewrite Names,!FLOOKUP_UPDATE;reflexivity.
- rewrite Names,!FLOOKUP_UPDATE;reflexivity.
- intros addr Low Away;exact(Write addr(or_introl Low)Away). }
assert(BsR:O bs 80)by(left;left;left;left;split;reflexivity).
assert(TxR:O tx 72)by(left;left;right;split;reflexivity).
assert(MsgR:O fence(w2n first-w2n fence))by(left;right;split;reflexivity).
destruct(resident_tx_tables z last bs tx msg fence first account_row (table_address row) key value rv
O BsR TxR MsgR MapZ GroupZ Member Q Slot Tab Key Value Eval)as(Post & Keep & _).
split;[exact(runtime_tables_frame last t bs tx msg fence first X End
(runtime_table_restriction last bs tx msg fence first O X(fun ptr len I=>or_intror I)Post))|].
intros b len p I W Zone.
rewrite(f_equal (fun u:S=>memory u p)End:memory t p=memory last p),(Keep b len p (or_intror I) W).
pose proof RX as(h1 & _ & _ & _ & H1 & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bounds).
unfold heap_ptr_at in H1;rewrite Ptr in H1;injection H1 as <-;destruct(Bounds b len I)as(_ & _ & Fit).
apply Write;[left;unfold contained_word in W;lia|].
unfold contained_word in W;destruct Zone as[(Hi & _)|(Lo & _)];lia. }
split;[exact(proj1(Step _ Tables))|exact Step].
Qed.

Lemma low_lookup input ctxt initial k s t ret lower bs pl rows n bo arr tx log builder msg fence first key (O:word 64->N->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let start:=set_clock k initial in
reached Qz1e.entry_call start lookup_body s ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
evaluate(lookup_body,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->w2n sponge_frontier<=w2n bs ->
table_resident_key_at s tx 8 20 key ->table_resident_key_at s bs 72 20 key ->has_word s(strlit "addr")key ->
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->
runtime_tables_owning s bs tx msg fence first O ->
O bs 80 ->O tx 72 ->O fence(w2n first-w2n fence) ->O(n2w 88)(w2n bs+80-88) ->
Qz36fb.frozen O (Qz36fb.low_spot start) s t.
Proof.
intros D start Visit U P Run Time Sponge TxKey BlockKey Ka RM Tables BsR TxR MsgR P88.
set(low:=Qz36fb.low_spot start).
set(Q:=fun u:S=>runtime_message_tables u bs pl rows n bo arr tx log builder msg fence first /\
runtime_tables_owning u bs tx msg fence first O /\Qz36fb.frozen O low s u).
enough(Pair:Q t)by exact(proj2(proj2 Pair)).
refine(returning_account_frame_k input ctxt initial k lookup_body s s t ret Q
D Visit(reached_root _ _)(conj RM(conj Tables(fun a _=>eq_refl))) _ _ _ _ Run).
- intros u v E (R & A & Fz);split;[exact(runtime_msg_state_frame u v _ _ _ _ _ _ _ _ _ _ _ _ E R)|].
exact(conj(runtime_tables_frame u v bs tx msg fence first O E A)(Qz36fb.frozen_frame O low s u v E Fz)).
- intros u((hp & _ & _ & _ & H & Al & Hi & B & X & Fm & Mf & End & _) & _).
exists hp;split;[exact H|split;[exact Al|lia]].
- intros u v hp next (R & A & Fz) Fr;split.
+ exact(runtime_heap_frame u v bs pl rows n bo arr tx log builder msg fence first hp next R Fr).
+ split;[exact(owning_heap_frame u v _ _ _ _ _ _ hp next A Fr)|].
intros a W;rewrite(table_older_words _ _ _ _ Fr a(Qz36fb.tracked_below u low bs tx msg fence first O hp a A(table_heap_before _ _ _ _ Fr)W));exact(Fz a W).
- intros en last v At Fr Ad (R & A & Fz) Opt.
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ At Run Opt)as Ck.
pose proof(reached_trans _ _ _ _ _ _ Visit At)as Site.
destruct(Qz36fb.resident_layout input ctxt initial k en last v lower bs pl rows n bo arr tx log builder msg fence first
D Site U P Opt ltac:(lia) Sponge key (table_resident_key_frame s en tx 8 20 key Fr TxKey)
(table_resident_key_frame s en bs 72 20 key Fr BlockKey) (Ad key Ka) R O A BsR TxR MsgR P88)
as(Post & Own & Keep).
exact(conj Post(conj Own(fun a H=>eq_trans(Keep a H)(Fz a H)))).
Qed.

Theorem kept_lookup input ctxt s0 k lower bo s t rv addr bs pl rows n arr tx log buf msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
reached Qz1e.entry_call start lookup_body s ->
evaluate(lookup_body,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->
has_word s(strlit "addr")addr ->credit_site_ready s addr ->w2n sponge_frontier<=w2n bs ->w2n bs+80<=w2n log ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->
runtime_message_tables s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ->
runtime_message_tables t bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first /\
kept_step start log s t bs tx msg fence first.
Proof.
intros D start U P Root Run Time Addr (Read & _) Sponge Before J RM.
set(base:=message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first).
pose proof RM as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bs & Ts & _).
assert(Group:settlement_group s bo)by(exists bs,pl,rows,n,arr,tx,log,buf,msg,fence,first;auto).
destruct(settlement_read_resident s bo addr bs tx Group Read Bs Ts)as(Tk & Bk).
assert(Step:kept_step start log s t bs tx msg fence first).
{ intros X RX;set(O:=fun ptr len=>base ptr len \/X ptr len).
pose proof(join_reservations s bs tx msg fence first base X RM RX)as Tables.
assert(BsR:O bs 80)by(left;left;left;left;split;reflexivity).
assert(TxR:O tx 72)by(left;left;right;split;reflexivity).
assert(MsgR:O fence(w2n first-w2n fence))by(left;right;split;reflexivity).
assert(P88:O(n2w 88)(w2n bs+80-88))by(left;left;left;right;right;right;right;right;split;reflexivity).
destruct(payment_lookup_frozen input ctxt s0 k s t rv lower bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first addr O
D Root U P Time Sponge Tables BsR TxR MsgR P88 RM Tk Bk Addr Run)as(Final & Hi).
pose proof(low_lookup input ctxt s0 k s t rv lower bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first addr O
D Root U P Run Time Sponge Tk Bk Addr RM Tables BsR TxR MsgR P88)as Lo.
split;[exact(runtime_table_restriction t bs tx msg fence first O X(fun ptr len I=>or_intror I) Final)|].
intros b len p I W [(High & _)|(_ & Low)].
- apply Hi;split;[unfold contained_word in W;lia|exists b,len;exact(conj(or_intror I)W)].
- apply Lo;split;[exact Low|exists b,len;exact(conj(or_intror I)W)]. }
exact(conj(proj1(Step base RM))Step).
Qed.

(* The commit writes the journal and the resident account's row, possibly after clearing its storage. *)
Theorem kept_commit (start entry t:S) bo saved key bs pl rows n arr tx log buf msg fence first ret:
mapped entry ->has_word entry(strlit "addr")key ->
joint_credit bo saved entry ->
(exists b x k,credit_index_inputs entry b x k) ->
(forall p s w,reached commit entry p s ->joint_credit bo w s ->credit_clear_journal s bo) ->
FLOOKUP(globals entry)(strlit "journal")=Some(ValWord log) ->
runtime_message_tables entry bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ->
evaluate(commit,entry)=(Some(panSem.Return ret),t) ->
runtime_message_tables t bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first /\
kept_step start log entry t bs tx msg fence first.
Proof.
intros M Addr Joint Inputs Sites Journal Tables Run.
destruct(credit_commit_from_inputs entry bo saved M Inputs)as(b0 & x0 & k & (Bg & Tg & Named & Index) & Clear).
unfold has_word in Named,Addr;rewrite Addr in Named;injection Named as <-.
pose proof Tables as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bs0 & Ts0 & _).
rewrite Bg in Bs0;injection Bs0 as ->;rewrite Tg in Ts0;injection Ts0 as ->.
set(R:=fun z:S=>runtime_message_tables z bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first).
set(P:=fun z:S=>joint_credit bo saved z /\bound_credit_index z bs tx key /\
FLOOKUP(globals z)(strlit "journal")=Some(ValWord log) /\R z /\kept_step start log entry z bs tx msg fence first).
assert(Same:forall s z,memory_globals z=memory_globals s ->memaddrs z=memaddrs s ->be z=be s ->P s ->P z).
{ intros s z Data Dom Byte ((Group & Slot) & Rows & J & Rs & Step).
refine(conj (conj (settlement_group_same s z bo Data Dom Byte Group) _)
(conj (bound_credit_data s z bs tx key Data Dom Byte Rows)(conj _(conj
(runtime_message_tables_same_data s z bs pl rows n bo arr tx log _ msg fence first Data Dom Byte Rs)
(kept_trans start log entry s z _ _ _ _ _ Step (kept_data start log s z _ _ _ _ _ Data Dom Byte)))))).
- unfold gas_cell;rewrite(f_equal fst Data:memory z=memory s);exact Slot.
- rewrite(f_equal snd Data:globals z=globals s);exact J. }
enough(Done:P t)by(destruct Done as(_ & _ & _ & A & B);exact(conj A B)).
refine(observed_commit_return entry t P ret M Run _ (fun s z _=>Same s z) _
(conj Joint(conj (conj Bg(conj Tg Index))(conj Journal(conj Tables (kept_data start log entry entry _ _ _ _ _ eq_refl eq_refl eq_refl)))))).
- intros s z E;exact(Same s z (f_equal (@memory_globals _) E)(f_equal (@memaddrs 64 _) E)(f_equal (@be 64 _) E)).
- intros b u v value Kind Visit Eval (Current & (B & X & I) & J & Ru & Step).
pose proof(Sites b u saved Visit Current)as Pack.
pose proof Pack as(b1 & p1 & r1 & n1 & a1 & x1 & l1 & f1 & m1 & e1 & g1 & T1 & Before & After & _ & J1 & Cap & Order & KeyG & _).
pose proof T1 as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & B1 & X1 & _).
rewrite B in B1;injection B1 as <-;rewrite X in X1;injection X1 as <-;rewrite J in J1;injection J1 as <-.
pose proof(path_mapped _ _ _ _ M Visit)as Mu.
destruct Kind as[->| ->].
+ pose proof(modify_state_commit_journal_key entry u key (proj1 M) Addr Visit)as K.
destruct(credit_index_set entry u v bo saved value key bs tx M Visit Pack B X K I Eval Current)as(Jv & Bv).
destruct(kept_jset start entry u v bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first value key
M Visit Ru (conj B(conj X I)) K Before After J Cap Eval)as(Rv & Next).
exact(conj Jv(conj Bv(conj(journal_return u v jset _ log (proj1 Mu) eq_refl Eval J)(conj Rv
(kept_trans start log entry u v _ _ _ _ _ Step Next))))).
+ destruct(credit_index_clear u v bo saved value key bs tx Mu Pack B X I Eval Current
(Clear u v value Visit Eval Current Pack B X I))as(Jv & Bv).
destruct I as(Reads & Floor & Links & _).
pose proof(kept_both start log u v bs tx msg fence first
(proj2(history_covered_destroy_storage u v bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first value
Mu Ru Reads Floor Links Order KeyG Before After J Cap Eval))
(proj2(Qz382f.history_covered_destroy_storage u v bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first value
Mu Ru Reads Floor Links Order KeyG Before After J Cap Eval)))as Next.
exact(conj Jv(conj Bv(conj(journal_return u v clear_storage _ log (proj1 Mu) eq_refl Eval J)(conj (proj1(Next _ Ru))
(kept_trans start log entry u v _ _ _ _ _ Step Next))))).
Qed.

Theorem kept_credit input ctxt s0 k lower bo word s t rv target bs pl rows n arr tx log buf msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
reached Qz1e.entry_call start credit_body s ->
evaluate(credit_body,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->
has_word s(strlit "addr")target ->credit_site_ready s target ->joint_credit bo word s ->
(forall p u w,reached credit_body s p u ->joint_credit bo w u ->credit_clear_journal u bo) ->
w2n sponge_frontier<=w2n bs /\w2n bs+80<=w2n log ->w2n bs<=w2n bo ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->
runtime_message_tables s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ->
runtime_message_tables t bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first /\
kept_step start log s t bs tx msg fence first.
Proof.
intros D0 start U P Root Run Cut Target Ready Joint Sites Order Below Journal0 Tables0.
assert(M0:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D0)(declaration_domain guestAst _ s0 D0)).
pose proof(path_mapped _ _ _ _ M0 Root)as Ms.
pose proof(reached_root credit_body s)as Site.
destruct(binding_returns_with_clock _ _ _ _ _ _ _ _ _ _ Site Run)as(vs & pc & ls & rt & ret & z & fin & A & L & Enter & Look & Next & Rest & End & Cfin).
assert(Fn:FLOOKUP guest_table(strlit "get_account")=Some([(strlit "addr",One)],(lookup_body,One)))by(vm_compute;reflexivity).
pose proof(mapped_body s _ _ _ _ _ _ _ _(proj1 Ms)Fn L)as ->.
rewrite(proj1 Ms) in L.
destruct(unary_entry_value _ _ _ _ _ _ _ _ Fn L)as(addr & -> & Addr & _).
assert(Key:has_word s(strlit "addr")addr).
{ change(extra.OPT_MMAP(eval s)[Var Local(strlit "addr")]=Some[ValWord addr])in A.
cbn[extra.OPT_MMAP eval]in A.
destruct(FLOOKUP(locals s)(strlit "addr"))eqn:K;[injection A as ->;exact K|discriminate A]. }
unfold has_word in Target,Key;rewrite Key in Target;injection Target as <-.
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ Enter Run Look)as Tl.
set(q:=set_locals ls(dec_clock s))in *.
pose proof(reached_trans _ _ _ _ _ _ Root Enter)as RootQ.
pose proof(joint_credit_frame bo word s q eq_refl Joint)as Jq.
pose proof(credit_site_frame s q addr eq_refl Ready)as Rq.
pose proof(runtime_tables_frame s q bs tx msg fence first _ eq_refl Tables0)as Tq.
destruct(kept_lookup input ctxt s0 k lower bo q z ret addr bs pl rows n arr tx log buf msg fence first
D0 U P RootQ Look ltac:(lia) Addr Rq (proj1 Order) (proj2 Order) Journal0 Tq)as(TablesZ & StepZ).
destruct(credit_site_lookup input ctxt s0 k lower bo word q z ret addr D0 U P RootQ Look ltac:(lia) Jq Addr Rq
ltac:(intros b B;pose proof Tq as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bs & _);change(globals q)with(globals s)in B;change(globals q)with(globals s)in Bs;
rewrite Bs in B;injection B as <-;exact(conj (proj1 Order) Below)))as(JointZ & Fields).
pose proof(proj1 JointZ)as Group.
lazymatch type of Rest with evaluate(_,?st)=_=>set(b:=st)in * end.
pose proof TablesZ as(hp & old & fresh & warm & H & _ & Hi & _).
assert(AddrB:has_word b(strlit "addr")addr)by(unfold b,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Key).
destruct(account_update_with_address _ s b fin hp rv addr AddrB Ms Next H Hi Rest)as(mid & post & At & After & Finish & _ & (G & W) & Range & Dom & Byte & AddrMid).
assert(Hp:heap_ptr_at mid(heap_next hp(n2w 56)))by(unfold heap_ptr_at;rewrite G,FLOOKUP_UPDATE;reflexivity).
set(args:=[Var Local(strlit "addr");Var Local(strlit "a")]:list(exp 64)).
destruct(returning_sequence (Call(Some(None,None))(strlit "modify_state_commit")args)(panLang.Return(Const(n2w 0))) mid post rv eq_refl After)as(u & Invoke & Ret).
destruct(returning_local_call mid u None(strlit "modify_state_commit")args Invoke)as(body & ps & sh & v & last & Entry & CallRun & Frame & _).
assert(AtCall:reached credit_body s (Call(Some(None,None))(strlit "modify_state_commit")args)mid)by(eapply reached_child;[exact At|apply seq_left_run]).
assert(Child:reached credit_body s body(set_locals ps(dec_clock mid)))by(eapply reached_child;[exact AtCall|eapply called_run;exact Entry]).
destruct Entry as(xs & Args & D & _).
assert(Fn2:FLOOKUP guest_table(strlit "modify_state_commit")=Some([(strlit "addr",One);(strlit "a",One)],(commit_body,One)))by(vm_compute;reflexivity).
pose proof(mapped_body mid _ _ _ _ _ _ _ _ (path_code _ _ (proj1 Ms) _ _ At) Fn2 D)as ->.
assert(Bound:has_word (set_locals ps(dec_clock mid))(strlit "addr")addr).
{ unfold args in Args;cbn[extra.OPT_MMAP eval] in Args.
unfold has_word in AddrMid;rewrite AddrMid in Args.
destruct(FLOOKUP(locals mid)(strlit "a"))as[value|];[|discriminate Args];injection Args as <-.
unfold lookup_code in D;rewrite (path_code _ _ (proj1 Ms) _ _ At),Fn2 in D.
destruct(_ && _)%bool in D;[injection D as Eps Er;subst ps sh;reflexivity|discriminate D]. }
assert(Copy:table_heap_frame z (set_locals ps(dec_clock mid)) hp(heap_next hp(n2w 56))).
{ constructor;[exact H|exact Hp| | | | |exact Dom|exact Byte|exact W].
- unfold heap_next;apply aligned_align.
- lia.
- change(FLOOKUP(globals mid)(strlit "bs")=FLOOKUP(globals b)(strlit "bs"));rewrite G,FLOOKUP_UPDATE;reflexivity.
- change(FLOOKUP(globals mid)(strlit "ts")=FLOOKUP(globals b)(strlit "ts"));rewrite G,FLOOKUP_UPDATE;reflexivity. }
pose proof(lookup_to_commit _ _ bo addr _ _ Group Fields Copy Bound)as Seed.
set(e:=set_locals ps(dec_clock mid))in *.
assert(Je:FLOOKUP(globals e)(strlit "journal")=Some(ValWord log)).
{ change(FLOOKUP(globals mid)(strlit "journal")=Some(ValWord log));rewrite G,FLOOKUP_UPDATE.
exact(journal_return q z lookup_body _ log (path_code _ _ (proj1 M0) _ _ RootQ) eq_refl Look Journal0). }
assert(StepE:kept_step start log z e bs tx msg fence first).
{ destruct Copy as [Ha Next1 Al Span B1 T1 D1 E1 Words];intros X RX.
split;[exact(reserved_tables_across_older_frame z e bs tx msg fence first hp (heap_next hp(n2w 56)) X RX Ha Next1 Al Span B1 T1 D1 E1 Words)|].
intros b0 len p I W0 _;apply Words.
pose proof RX as(h1 & _ & _ & _ & H1 & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bounds).
unfold heap_ptr_at in H1,Ha;rewrite Ha in H1;injection H1 as <-;destruct(Bounds b0 len I)as(_ & _ & Fit);unfold contained_word in W0;lia. }
pose proof(proj1(StepE _ TablesZ))as TablesE.
assert(Slot:joint_credit bo word e).
{ split;[exists bs,pl,rows,n,arr,tx,log,buf,msg,fence,first;exact(conj Je TablesE)|].
rewrite <-(proj2 JointZ);unfold gas_cell;apply W.
pose proof(settlement_floor z bo hp Group H)as Fit.
rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia. }
destruct(kept_commit start e last bo word addr bs pl rows n arr tx log buf msg fence first v
(path_mapped _ _ _ _ Ms Child) Bound Slot Seed
(fun p x w Visit Cr=>Sites p x w(reached_trans _ _ _ _ _ _ Child Visit)Cr) Je TablesE CallRun)as(_ & StepL).
rewrite evaluate_eqn in Ret;cbn [evaluate_body eval]in Ret;injection Ret as _ <-.
assert(Returned:state_frame t=state_frame last)by exact(eq_trans (eq_trans End Finish) Frame).
assert(All:kept_step start log s t bs tx msg fence first).
{ refine(kept_trans start log s q t _ _ _ _ _ (kept_data start log s q _ _ _ _ _ eq_refl eq_refl eq_refl) _).
refine(kept_trans start log q z t _ _ _ _ _ StepZ (kept_trans start log z e t _ _ _ _ _ StepE
(kept_trans start log e last t _ _ _ _ _ StepL (kept_data start log last t _ _ _ _ _ _ _ _)))).
- exact(f_equal (@memory_globals _) Returned).
- exact(f_equal (@memaddrs 64 _) Returned).
- exact(f_equal (@be 64 _) Returned). }
exact(conj(proj1(All _ Tables0))All).
Qed.
End Qz3869.

Module Qz386a.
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
Import Qz8f2 Qz1393 Qzd57 Qzd41 Qzd4 Qz44f.


Import alignment.
Import Qz118b Qzd64 Qz114e Qz1157 Qz10e4 Qzed2 Qzc08 Qzc09 Qzc0c Qz1390 Qz10e3 Qzd5d Qz8c5 Qz116d Qz1144 Qzd5a Qzd5e Qz10e0 Qz10e1 Qz670 Qzcb7 Qz159.
Import Qze97 Qz1394 Qzd65.
Import Qz6a5 Qze9a Qze9b Qze9f Qz10c2 Qzc06 Qz1 Qze3 Qz18 Qz5 Qz3 Qze1 Qz81 Qz184 Qzd4 Qz378 Qz6a4.
Import Qz107e Qz114b Qz114a Qze99 Qzf0d Qzd52 Qzdcd Qz111f Qz6aa Qzd60 Qz6a8 Qzd5b Qz118d Qz1180.
Import Qz8b7.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qzd65 Qzd4 Qz3 Qz1 Qzd57 Qz4a Qzd52 Qzdcd Qz18 Qz2ac Qzd5d Qzf19 Qz54 Qz81 Qzdd3 Qze97 Qz5 Qz670 Qz159 Qz4f.



Import Qze99 Qzc0c Qz6aa Qzd60 Qz6a8 Qzd5b Qz8c5 Qzc06 Qzf0d.
Import Qz1395 Qz114d Qz118c.
Import Qz1396 Qz15bb Qz1136 Qz1105.
Import Qz15c5 Qz1321.
Import Qze98.
Import Qz15b3 Qz1120 Qz1149 Qz1119 Qz1103 Qz118d Qz15b5.
Import Qz672 Qz189 Qz1102 Qz631 Qz111e Qz64a Qz673.
Import Qz675 Qz1104 Qz1044 Qz2bf8 Qz114a Qz2c1c Qz1c09.
Import HostMemory.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import Qz2c26 Qz3846 Qz3845.
Import panLang.
Open Scope N_scope.

(* Two catalogs of one directory, read at the same state: the first keeps the
   block rows apart, the second keeps the regions V apart. *)
Definition joined_parts (parts V:word 64->N->Prop)(b:word 64)(n:N):=parts b n \/V b n.
Definition cut_zones (zones:list_zones)(V:word 64->N->Prop):list_zones:=
fun ad k b n=>covers_list_region(zones ad k)b n /\forall p m,V p m ->segment_apart b n p m.

Lemma index_with_regions {F}(s:state 64 F)hp tab size stride parts (records:word 64->Prop)(V:word 64->N->Prop):
(forall p n b len,directory_table_piece s hp tab size stride parts p n ->V b len ->segment_apart p n b len) ->
builder_index s hp tab size stride parts(fun _ p=>records p) ->
builder_index s hp tab size stride (joined_parts parts V)(fun _ p=>records p).
Proof.
intros Ceiling Index.
assert(Widen:forall ks ns ord pos cap,insertion_table_layout s tab ks ns ord pos size stride cap ->
w2n ord+(cap+1)*8<=w2n hp ->2<=cap ->gas_cell s tab 80=Word(n2w cap) ->
separated_segments parts tab stride ks ns ord cap ->separated_segments (joined_parts parts V)tab stride ks ns ord cap).
{ intros ks ns ord pos cap Layout End Min Installed Apart q n [Q|Q];[exact(Apart q n Q)|].
assert(Sep:forall c k,table_segment tab ks ns ord cap stride c k ->segment_apart q n c k).
{ intros c k S;destruct(Ceiling c k q n (ex_intro _ ks(ex_intro _ ns(ex_intro _ ord(ex_intro _ pos(ex_intro _ cap
(conj Layout(conj End(conj Min(conj Installed(conj Apart S)))))))))) Q)as[L|R];[now right|now left]. }
unfold table_outside_segment;repeat split;apply Sep;unfold table_segment;auto 6. }
destruct Index as[(ks & ns & ord & half & Layout & Head & Root & Min & Ak & An & Ao & End & Apart)|(Pop & Rows)].
- left;exists ks,ns,ord,half;split;[exact Layout|split;[exact Head|split;[exact Root|split;[exact Min|]]]].
split;[exact Ak|split;[exact An|split;[exact Ao|split;[exact End|]]]].
exact(Widen _ _ _ _ _ Layout End ltac:(lia)(proj2(Head 80(n2w(2*half))ltac:(auto))) Apart).
- right;destruct Pop as(ks & ns & ord & half & pos & next & Apart & Ready & Nx & Twice & Min & Ak & An & Ao & End).
split.
+ exists ks,ns,ord,half,pos,next;split;[|exact(conj Ready(conj Nx(conj Twice(conj Min(conj Ak(conj An(conj Ao End)))))))].
exact(Widen _ _ _ _ _ (proj1(proj1 Ready)) End ltac:(lia)(proj2(proj2(proj1 Ready) 80(n2w(2*half))ltac:(auto))) Apart).
+ destruct Rows as(nodes & next0 & N0 & N1 & Values);exists nodes,next0;split;[exact N0|split;[exact N1|]].
intros i v R Tag W future Same;apply(Values i v R Tag W future);intros p n x Q Cell;apply(Same p n x (or_introl Q) Cell).
Qed.

Theorem join_region_catalog {F}(s:state 64 F)hp dir parts records zones parts0 records0 zones0 (V:word 64->N->Prop):
catalog_directory s hp dir parts records zones ->catalog_directory s hp dir parts0 records0 zones0 ->
(forall b len,V b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n hp) ->
(forall b len,V b len ->catalog_protected_region parts0 records0 zones0 b len) ->
let more:=joined_parts parts V in let rs:=necessary_record s hp dir in let zs:=cut_zones zones V in
catalog_directory s hp dir more rs zs /\
(forall b len,V b len ->catalog_protected_region more rs zs b len) /\
forall c k,catalog_protected_region parts records zones c k ->catalog_protected_region more rs zs c k.
Proof.
intros D D0 Fit Prot more rs zs.
pose proof(minimize_directory _ _ _ _ _ _ D)as(H & Name & Base & Bounds & Index & Lists).
assert(Away:forall c k p len,directory_read_piece s hp dir parts rs zones c k ->V p len ->segment_apart c k p len).
{ intros c k p len J In.
pose proof(region_piece_apart s hp dir parts0 records0 zones0 c k p len D0 (necessary_piece _ _ _ _ _ _ _ _ _ _ D0 J) (Prot p len In))as A.
unfold segment_apart in *;lia. }
split.
- refine(conj H(conj Name(conj Base(conj _ (conj _ _))))).
+ intros c k [J|J];[exact(Bounds c k J)|exact(Fit c k J)].
+ exact(index_with_regions s hp dir 20 24 parts rs V (fun c k p len J In=>Away c k p len (or_introl J) In)Index).
+ destruct Lists as[At Rc Cov Sep Pair Lim];constructor.
* intros ad A k;destruct(At ad A k)as(l & data & n & cap & Slot & W & Used & Cap & Width & Order & Next & Span & Hd & Buf).
pose proof(proj2(proj2(proj2(proj2(proj2 D0)))))as [At0 _ _ _ _ _].
destruct(At0 ad (A _ _ _ D0) k)as(l0 & data0 & n0 & cap0 & Slot0 & W0 & _ & Cap0 & _ & _ & _ & Span0 & Hd0 & Buf0).
pose proof(eq_trans(eq_sym Slot)Slot0)as E;injection E as <-.
destruct W as(Wd & Wn & Wc),W0 as(Wd0 & Wn0 & Wc0).
pose proof(eq_trans(eq_sym Wd)Wd0)as E;injection E as <-.
pose proof(eq_trans(eq_sym Wc)Wc0)as E;injection E as E.
exists l,data,n,cap;do 8(split;[first[assumption|repeat split;assumption]|]).
assert(Lt:forall x,0<account_list_width k ->x*account_list_width k<=w2n heap_limit ->x<dimword 64).
{ intros x Pos X;pose proof(w2n_lt heap_limit);nia. }
assert(Ec:cap=cap0).
{ rewrite !N.mod_small in E by(apply Lt;[assumption|lia]);exact E. }
subst cap0.
assert(Clear:forall c m,covers_list_region(zones0 ad k)c m ->forall p q,V p q ->segment_apart c m p q).
{ intros c m (b & z & J & L & U) p q In.
pose proof(proj2(proj2(Prot p q In)) ad k b z (A _ _ _ D0) J)as X;unfold segment_apart in *;lia. }
split;[exists l,24;split;[split;[exact Hd|exact(Clear _ _ Hd0)]|lia]|].
exists data,(cap*account_list_width k);split;[split;[exact Buf|exact(Clear _ _ Buf0)]|lia].
* intros ad A;destruct(Rc ad A)as(c & n & J & B);exists c,n;split;[now left|exact B].
* intros ad k c n A ((b & m & J & L & U) & _).
destruct(Cov ad k b m A J)as(q & r & Old & Q & R);exists q,r;split;[now left|lia].
* intros ad peer k c n A B ((b & m & J & L & U) & _).
specialize(Sep ad peer k b m A B J);unfold segment_apart in *;lia.
* intros ad peer k j A B Diff c n q r ((b & m & J & L & U) & _) ((v & t & W & X & Y) & _).
specialize(Pair ad peer k j A B Diff b m v t J W);unfold segment_apart in *;lia.
* intros ad k c n A ((b & m & J & L & U) & _);specialize(Lim ad k b m A J);lia.
- split.
+ intros p len In;split;[exists p,len;split;[right;exact In|lia]|split].
* intros ad A;pose proof(Away ad 40 p len (or_intror(or_introl(conj A eq_refl))) In);unfold segment_apart in *;lia.
* intros ad k c n A (_ & Clear);specialize(Clear p len In);unfold segment_apart in *;lia.
+ intros c n ((b & m & J & L & U) & Ad & Zone);split;[exists b,m;split;[now left|lia]|split].
* intros ad A;exact(Ad ad (A _ _ _ D)).
* intros ad k q r A ((v & t & W & X & Y) & _).
specialize(Zone ad k v t (A _ _ _ D) W);unfold segment_apart in *;lia.
Qed.
End Qz386a.

Module Qz386b.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qz111f Qz107e Qz114b Qz114a Qz1180 Qz1390 Qz1391 Qz10e3 Qzd57 Qzc65 Qzc70 Qz383 Qz81 Qz159 Qz4a Qz450 Qz31b Qz5d5 Qz54 Qz8de Qz51 Qz44f Qz18 Qz1e Qz5 Qz3 Qze1 Qz2ac Qz5f7 Qz4f Qz63 Qze78 Qz17c Qz6ac Qzd1f Qz3ab Qzce2 Qzc01 Qzcd7.
Import Qz8f2.
Import Qz118c.
Open Scope N_scope.

Import Qz670 Qz8c Qzd4 Qz1393 Qz15ef Qz15f0.

Import Qz15f1 Qze6 Qzfed Qz1615 Qz1617 Qzfe6 Qz615.

Import Qz1619 Qzce2 Qzc01 Qzd50.
Import Qz1618 Qzc09 Qzc06 Qzc08 Qz10e1 Qz10e0 Qzd5d Qzd63 Qz6a5 Qzc0c Qz6aa Qz116d Qz107e.
Import Qz161a Qzd60 Qz10e4 Qzed2 Qz1180.
Import Qz1643 Qz161b.
Import Qz2e48 Qz3845 Qz1620 Qz1656 Qz1044.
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
Import Qze1 Qz23 Qz18cb Qz1773 Qzc14 Qz144c Qzc5f Qz144b Qz101e Qz1011 Qzc5b Qz81 Qz31e Qz1010 Qz1 Qz1e Qz18 Qz5 Qz3 Qze3 Qz450 Qz5d5 Qz6f8 Qz8ad Qz4f Qz159 Qz67 Qz18d3.

Import Qz104d Qz32b Qz31f Qz1c3 Qzfdf Qz51 Qz50 Qz8c Qzd4 Qz44f Qz330 Qz44a Qzfda Qz17c Qz4a.
Import Qz18d4 Qz1c2 Qz173 Qzc5a.
Import Qz18e1 Qz18e2 Qz323 Qz2ac Qz18e3 Qz41a Qz38a.
Import Qz64f Qz1443 Qzfe7 Qz600 Qz18dd Qz18d9 Qz1934 Qz3ad Qz3ac Qz3ab Qzfec Qzfea Qz64e.
Import Qz1453 Qz9e Qz18de Qz18df Qze0 Qz54.
Import Qz1454 Qz1938 Qz1939 Qz193a Qzbb3 Qzbb4 Qz1906 Qz18d5 Qz18d7 Qzb5b.
Import Qz144e Qz18b6 Qz770 Qzded Qz74 Qz150.

Import Qz193b Qz193c Qz105c Qz105e Qz1044 Qz1058 Qz710 Qzfeb.

Import Qz193d Qz104c Qzfe9.
Import Qz1947 Qz1946 Qz1128 Qz184 Qz1af.
Import Qz1948 Qz40 Qz2d2 Qz69f.
Import Qz1c Qz64.
Import Qz1949 Qz5f3 Qz1c5 Qz318.
Import Qz4f9.
Import Qz194d Qz2e49 Qz2e48 Qz1371 Qz378.
Import Qz2e4b Qz164d Qz2e4e Qz2e4f Qz1623.
Import Qz2e50 Qz194f Qz2e51 Qz2e4a Qz164b Qzfe6 Qzfc ProtectedGlobal Qz2b5 Qz382 Qz194e Qz194c Qze50 Qz1393.
Import Qz2e52 Qz1043.
Import HostMemory.
Import Qz194a Qz17c.

Import Qz2e57.

Import Qz3675 Qz3676 Qz670 Qzc08 Qz3220 Qzc0d Qz1643 Qz3677 Qz3678 Qz1104 Qz1147 Qz1767 Qz2e4a Qz194b Qz114d.
Local Opaque evaluate guestAst guest_table.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import Qz3846 Qz3847 Qz3853 Qz366f Qz20d6 Qz1620 Qz10e0 Qzd5d Qzd57 Qzd4f.

(* A catalog reads nothing below the payload record. *)
Import Qz3855 Qz3670 Qz366a Qz3300 Qz161e Qz3673 Qz105a Qz105d Qz2e42 Qz3671 Qz164c Qz1648 Qz1608 Qz160b Qz1645 Qz60c Qz479 Qz477 Qz473 Qz55 Qz4f5 Qz319 Qz1646 Qz17b Qz386a Qz3854 Qz3856 Qz1433 Qz1394 Qze97 Qzf0d Qz2bf8 Qz114a Qz1432 Qz118d Qz2c26 Qz111f Qz114d Qzc0c Qzc08.
Import Qz8b7 Qz13ac Qz1f32 Qz1f34 Qz1c09.

Import panLang.
Open Scope N_scope.

(* Everything the raw log loop reads above the block state, apart from the
   block rows, which an account read may move. *)
Definition loop_region (s:S)hp bo arr (V:word 64->N->Prop)(b:word 64)(len:N):=
V b len \/(b=bo /\len=receipt_region_size bo arr) \/
(exists dir parts zones,FLOOKUP(globals s)(strlit "bal_accounts")=Some(ValWord dir) /\
directory_read_piece s hp dir parts (necessary_record s hp dir) zones b len) \/
(exists r,FLOOKUP(globals s)(builder_index_name false)=Some(ValWord(table_address r)) /\
instance_ready s hp r /\instance_segments r b len) \/
(exists w item,witness_storage_cache s hp w item /\instance_segments item b len /\w2n arr+128<=w2n b).

Theorem loop_ready_restored (start s t:S)hp top bo arr pl rows n bs c raw rdata rn rcap stable sdata sn scap rcs
tx log buf dir floor ceiling msg fence first (X:word 64->N->Prop):
let V:=vector_regions raw rdata rcap stable sdata scap in
mapped s ->w2n bs+80<=w2n bo ->Qz36fb.low_spot start pl ->
(forall w,FLOOKUP(globals s)(strlit "ws")=Some(ValWord w) ->Qz36fb.low_spot start w) ->
loop_ready start bo arr pl rows n bs c raw rdata rn rcap stable sdata sn scap rcs s ->
heap_ptr_at s hp ->heap_ptr_at t top ->w2n hp<=w2n top<=w2n heap_limit ->memaddrs t=memaddrs s ->be t=be s ->
(forall k,List.In k decoder_catalog_globals ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->
FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals s)(strlit "ws") ->
(forall b len p,loop_region s hp bo arr V b len ->contained_word b len p ->memory t p=memory s p) ->
(forall p,Qz36fb.low_spot start p ->w2n p+8<=w2n bs ->memory t p=memory s p) ->
(forall b len,loop_region s hp bo arr V b len ->X b len) ->
runtime_tables_owning t bs tx msg fence first X ->
runtime_message_tables t bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ->
runtime_catalog_before t bs pl rows n bo arr tx log buf c dir floor ceiling ->
system_builder_geometry s bs tx arr buf floor ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->
FLOOKUP(globals s)sk_key=Some(ValWord(block_key_address bs)) ->
loop_ready start bo arr pl rows n bs c raw rdata rn rcap stable sdata sn scap rcs t /\
forall b len,loop_region t top bo arr V b len ->loop_region s hp bo arr V b len.
Proof.
intros V M Order PlLow WorldLow (Live & h & Lim & At & _ & Slot) H Top Span D B Keys Ws High Low Own Tx Group Scan Geo Jn Sk.
pose proof At as(Ptr & _);unfold heap_ptr_at in Ptr;rewrite H in Ptr;injection Ptr as <-.
pose proof(fun b len=>vector_regions_fit _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ b len At)as Fit.
pose proof At as(_ & Cat & SlotR & SlotS & FitR & FitS & Heads & Tail & (VLow & Rows & Index & W) & Cache).
destruct W as(d0 & parts0 & records0 & zones0 & buf0 & floor0 & W & Protect).
pose proof W as(Dir0 & _ & Addr0 & Range0 & _).
pose proof Cat as((Bs & Pl88 & PlBs & RowsLow & RowsEnd & Pay48 & Pay56) & (idx & Out) & Idx & _).
pose proof Out as(ho & key & log0 & hdr & tab0 & Ho & Ks & Js & Jc & _ & _ & BoLow & BoArr & Fields & _).
assert(Small:w2n bo+88<dimword 64)by(pose proof(w2n_lt arr);lia).
assert(BoWord:forall off,off<=80 ->memory t(bo+n2w off)%w=memory s(bo+n2w off)%w).
{ intros off O;apply(High bo(receipt_region_size bo arr));[right;left;auto|].
unfold contained_word,receipt_region_size;rewrite frame_slot_offset by lia;lia. }
assert(PlWord:forall off,off=48 \/off=56 ->memory t(pl+n2w off)%w=memory s(pl+n2w off)%w).
{ intros off O;assert(E:w2n(pl+n2w off)%w=w2n pl+off)by(apply frame_slot_offset;pose proof(w2n_lt bs);destruct O as[-> | ->];lia).
apply Low;[apply(Qz37bc.low_spot_up start pl);[exact PlLow|lia]|destruct O as[-> | ->];lia]. }
assert(HeadWord:forall l,V l 24 ->forall a,header_word l a ->memory t a=memory s a).
{ intros l In a (off & O & ->);apply(High l 24);[left;exact In|].
pose proof(Fit l 24 In);unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt hp);destruct O as[->|[->| ->]];lia).
destruct O as[->|[->| ->]];lia. }
assert(Vr:V raw 24)by(left;auto).
assert(Vs:V stable 24)by(right;right;left;auto).
(* the witness cache *)
pose proof Live as(h1 & world & item & P1 & Work & Wc & Place & Gap).
unfold heap_ptr_at in P1;rewrite H in P1;injection P1 as <-.
pose proof Wc as(WsName & (WsDom & WsSlot) & ItemWidth & ItemRoom & ItemReady).
pose proof(WorldLow world WsName)as WLow.
pose proof(cache_regions_fit s hp world item (N.le_trans sourceBase (w2n sponge_frontier) _ ltac:(vm_compute;discriminate) (proj1 Work)) Wc)as CFit.
destruct Place as(lo & hi & Min & Forest).
pose proof Forest as(tab & bound & kinds & live & child & Eq & TabEnd & BoundLe & Graph).
unfold gas_cell in WsSlot;rewrite Eq in WsSlot;injection WsSlot as ETab;rewrite <-ETab in ItemRoom;pose proof(f_equal (@w2n 64) ETab)as NTab.
assert(CacheWord:forall p k,cache_regions world item p k ->forall a,contained_word p k a ->memory t a=memory s a).
{ intros p k Reg a In;destruct Reg as[(-> & ->)|Sg].
- apply Low;[apply(Qz37bc.low_spot_up start world);[exact WLow|unfold contained_word in In;lia]|unfold contained_word in In;lia].
- pose proof(instance_segment_after_header s hp item ItemReady p k Sg)as Head;unfold contained_word in In.
destruct(Gap p k Sg)as[E|(E & _)].
+ apply Low;[apply(Qz37bc.low_spot_up start world);[exact WLow|lia]|lia].
+ apply(High p k);[do 4 right;exists world,item;exact(conj Wc(conj Sg E))|exact In]. }
assert(NewCache:witness_storage_cache t top world item)
by exact(cache_regions_frame s t hp top world item Wc (proj1 Span) Ws D B (fun p k a R I=>CacheWord p k R a I)).
(* the runtime rows at t *)
pose proof Tx as(ht & old & fresh & warm & Ht & Al & Lt & _ & _ & _ & _ & _ & Bt & Tt & Ro & Rf & Rw & RGroup & _ & XFit).
unfold heap_ptr_at in Ht;rewrite Top in Ht;injection Ht as <-.
assert(RowApart:represented_rows t bs (fun items=>forall r,List.In r items ->apart_from X r)).
{ intros h items Bind Ready r In.
assert(E:items=old).
{ refine(bound_reusable_rows_unique t h top bs _ items old Bind Ro _ _).
- intros q Q;exact(fresh_instance_is_reusable t h q (Ready q Q)).
- intros q Q;exact(proj1(proj1 RGroup q ltac:(apply in_or_app;left;apply in_or_app;now left))). }
subst items;exact(proj2(proj1 RGroup r ltac:(apply in_or_app;left;apply in_or_app;now left))). }
assert(NewLive:entry_cache start t bs arr).
{ exists top,world,item;split;[exact Top|split;[exact Work|split;[exact NewCache|split]]].
- exists lo,hi;split;[exact Min|].
refine(cache_bounded_frame s t world bs lo hi tab Forest Eq _ _).
+ exact ItemRoom.
+ intros a A1 A2;apply Low;[apply(Qz37bc.low_spot_up start world);[exact WLow|lia]|lia].
- intros b len Sg;destruct(Gap b len Sg)as[E|(E & _)];[now left|right;split;[exact E|]].
intros h items Bind Ready r In c0 k0 Sc.
refine(RowApart h items Bind Ready r In b len c0 k0 _ Sc).
apply Own;do 4 right;exists world,item;exact(conj Wc(conj Sg E)). }
(* the directory *)
assert(Kin:forall k,List.In k [strlit "journal";strlit "bal_key_buf";strlit "bal_accounts";builder_index_name false;sk_key;strlit "journal_cap";strlit "bs";strlit "bo"] ->
FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros k I;apply Keys;unfold decoder_catalog_globals;cbn[List.In]in I |-*;tauto. }
destruct Geo as [GBuf GOrder GKeyEnd GBase GAlign GHigh GFloor].
pose proof(minimize_directory _ _ _ _ _ _ Dir0)as Mini.
assert(NewDir:catalog_directory t top d0 parts0 (necessary_record s hp d0) zones0).
{ refine(catalog_directory_piece_frame s t hp top d0 parts0 parts0 _ zones0 Mini M D B Top (proj1 Span)(or_introl eq_refl) _ _).
- apply Kin;cbn;tauto.
- intros b len Pc a In;refine(High b len a _ In);right;right;left;exists d0,parts0,zones0;split;[exact(proj1(proj2 Dir0))|exact Pc]. }
assert(Protect0:forall b len,V b len ->catalog_protected_region parts0 (necessary_record s hp d0) zones0 b len).
{ intros b len In;destruct(Protect b len In)as(C1 & C2 & C3);split;[exact C1|split].
- intros ad A;exact(C2 ad(A _ _ _ Dir0)).
- intros ad k p l A;exact(C3 ad k p l(A _ _ _ Dir0)). }
assert(IndexSame:forall r,FLOOKUP(globals t)(builder_index_name false)=Some(ValWord(table_address r)) ->instance_ready t top r ->
FLOOKUP(globals s)(builder_index_name false)=Some(ValWord(table_address r)) /\instance_ready s hp r).
{ intros r Nm Ready.
destruct Idx as(h1 & log1 & buf1 & items & r0 & Old1 & _ & _ & _ & _ & _ & _ & _ & _ & _ & Nm0 & _ & _ & Ready0 & _).
unfold heap_ptr_at in Old1;rewrite H in Old1;injection Old1 as <-.
assert(ReadyT:instance_ready t top r0).
{ pose proof Ready0 as(Base & Wd & Wide & Content);split;[exact Base|split;[exact Wd|split;[exact Wide|]]].
refine(table_contents_frame s t hp top _ _ _ (table_lanes r0) _ Content (proj1 Span) Wd eq_refl D B _).
intros b len a Seg Word;refine(High b len a _ Word);do 3 right;left;exists r0;split;[exact Nm0|split;[exact Ready0|exact Seg]]. }
assert(E:r=r0).
{ apply(reusable_address_unique t top top r r0 (fresh_instance_is_reusable t top r Ready)(fresh_instance_is_reusable t top r0 ReadyT)).
rewrite(Kin(builder_index_name false))in Nm by(cbn;tauto);rewrite Nm0 in Nm;injection Nm as E;now symmetry. }
subst r;exact(conj Nm0 Ready0). }
assert(CacheSame:forall w it,witness_storage_cache t top w it ->w=world /\it=item).
{ intros w it (L1 & (_ & L2) & _ & _ & L3);destruct NewCache as(N1 & (_ & N2) & _ & _ & N3).
rewrite N1 in L1;injection L1 as <-;unfold gas_cell in L2,N2;rewrite N2 in L2;injection L2 as E;split;[reflexivity|].
exact(reusable_address_unique t top top it item (fresh_instance_is_reusable t top it L3)(fresh_instance_is_reusable t top item N3)(eq_sym E)). }
split.
2:{ intros b len [R|[R|[R|[R|R]]]].
- now left.
- right;now left.
- right;right;left;destruct R as(dn & ps & zs & Nm & Pc).
assert(dn=d0)by(rewrite(proj1(proj2 NewDir))in Nm;now injection Nm);subst dn.
exists d0,parts0,zones0;split;[exact(proj1(proj2 Dir0))|].
refine(directory_read_piece_origin s t hp top d0 parts0 parts0 _ zones0 Mini _ b len (necessary_piece _ _ _ _ _ _ _ _ _ _ NewDir Pc)).
intros p k J a In;refine(High p k a _ In);right;right;left;exists d0,parts0,zones0;split;[exact(proj1(proj2 Dir0))|exact J].
- do 3 right;left;destruct R as(r & Nm & Ready & Sg);destruct(IndexSame r Nm Ready)as(Q1 & Q2);exists r;auto.
- do 4 right;destruct R as(w & it & Wt & Sg & Hb);destruct(CacheSame w it Wt)as(-> & ->).
exists world,item;exact(conj Wc(conj Sg Hb)). }
split;[exact NewLive|exists top;split;[exact(proj2 Span)|]].
(* the payload and the output record *)
assert(NewCat:prior_withdrawal_catalog t bo arr pl rows n bs c).
{ refine(reusable_system_catalog_after_return s t bs pl rows n bo arr tx log buf c dir floor idx idx ceiling msg fence first
ltac:(constructor;assumption) Out _ Bs Jn _ _ _ Group Scan).
- exact Sk.
- intros k I;apply Kin;cbn[List.In]in I |-*;tauto.
- destruct Fields as(F1 & F2 & F3 & F4);split;[rewrite Kin by(cbn;tauto);exact F1|split;[exact F2|split]].
+ destruct F3 as(hf & Hf & Fl);unfold heap_ptr_at in H;rewrite H in Hf;injection Hf as <-.
exists top;split;[exact Top|lia].
+ intros off v In;destruct(F4 off v In)as(O & Dm & Cell);split;[exact O|split;[rewrite D;exact Dm|]].
unfold gas_cell in *;rewrite BoWord by lia;exact Cell.
- split;[rewrite Kin by(cbn;tauto);exact Bs|do 4(split;[assumption|])].
unfold gas_cell in *;rewrite !PlWord by tauto;exact(conj Pay48 Pay56). }
split;[split;[exact Top|split;[exact NewCat|]]|split].
2:{ intros h items Bind Ready q Q b bytes Sg.
refine(RowApart h items Bind Ready q Q bo _ b bytes _ Sg);apply Own;right;left;auto. }
2:{ unfold gas_cell in *;rewrite BoWord by lia;exact Slot. }
split;[split;[rewrite D;exact(proj1 SlotR)|unfold gas_cell;rewrite BoWord by lia;exact(proj2 SlotR)]|].
split;[split;[rewrite D;exact(proj1 SlotS)|unfold gas_cell;rewrite BoWord by lia;exact(proj2 SlotS)]|].
split;[apply(vector_fits_keep s t _ _ _ _ hp top);[exact(HeadWord raw Vr)|exact Span|exact FitR]|].
split;[apply(vector_fits_keep s t _ _ _ _ hp top);[exact(HeadWord stable Vs)|exact Span|exact FitS]|].
split;[exact Heads|split;[exact Tail|split]].
- split;[exact VLow|split;[|split]].
+ intros h items Bind Ready r In b n0 c0 k0 Vb;exact(RowApart h items Bind Ready r In b n0 c0 k0(Own b n0(or_introl Vb))).
+ intros r Nm Ready;destruct(IndexSame r Nm Ready)as(Q1 & Q2);exact(Index r Q1 Q2).
+ pose proof NewCat as(_ & _ & _ & hw & dw & pw & rw & zw & bufw & fw & DirW & Views & AddrW & RangeW & BufW & KeyEndW & Pr1 & Pr2 & Pr3 & Pr4).
pose proof(proj1 DirW)as Hw;unfold heap_ptr_at in Hw;rewrite Top in Hw;injection Hw as <-.
assert(dw=d0)by(pose proof(proj1(proj2 DirW))as E1;pose proof(proj1(proj2 NewDir))as E2;rewrite E1 in E2;now injection E2);subst dw.
destruct(join_region_catalog t top d0 pw rw zw parts0 (necessary_record s hp d0) zones0 V DirW NewDir)as(J & JV & JP).
{ intros b len In;pose proof(proj1(proj2(proj2(proj2 Dir0))));pose proof(VLow b len In);pose proof(Fit b len In).
destruct(XFit b len (Own b len(or_introl In)))as(X1 & X2 & X3);lia. }
{ exact Protect0. }
exists d0,(joined_parts pw V),(necessary_record t top d0),(cut_zones zw V),bufw,fw;split;[|exact JV].
split;[exact J|split;[split|split]].
* intros its Bind Ready r In b len Sg;exact(JP b len(proj1 Views its Bind Ready r In b len Sg)).
* intros r Nm Ready b len Sg;exact(JP b len(proj2 Views r Nm Ready b len Sg)).
* destruct AddrW as(Q1 & Q2 & Q3);split;[exact Q1|split].
-- intros ad A;exact(Q2 ad(A _ _ _ DirW)).
-- intros ad k b len A ((q & r & J0 & L & U) & _);specialize(Q3 ad k q r(A _ _ _ DirW)J0);lia.
* exact(conj RangeW(conj BufW(conj KeyEndW(conj(JP _ _ Pr1)(conj(JP _ _ Pr2)(conj(JP _ _ Pr3)(JP _ _ Pr4))))))).
- intros w0 it Lv b len Sg Hb p k In.
destruct(CacheSame w0 it Lv)as(-> & ->).
exact(Cache world item Wc b len Sg Hb p k In).
Qed.
End Qz386b.

Module Qz386c.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import panSem panProps.
Import alist.
Import Base Classical.
Import words.
Import extra.
Import option.
Import alignment.
Import asm.
Import Ast HostMemory.
Import Parameters.
Import SourceSemantics.
Import SourceSemantics Parameters.
Import HostMemory.
Import Classical.
Import panProps.
Import Qzd65 Qz225c Qz182f Qz1839 Qz8b7 Qzd4 Qz3 Qz1e66 Qz1e67 Qz1 Qzd52 Qz18 Qz129e Qz2ac Qzd5d Qz81 Qz129a Qz54 Qzed2 Qz37e0 Qz3506 Qz3508 Qz352c Qz3504 Qz1620 Qz1659 Qzdd3 Qz1eae Qze97 Qz129c Qz5 Qz670 Qzc08 Qz233a Qz8f2 Qz6a5 Qz159 Qz8c5 Qzebc Qz55 Qz385b Qz3857 Qz37e1 Qz1e6b Qz2ef Qz1c6 Qz10d5 Qz186f Qz15b0 Qze1 Qz385c Qz37e3 Qzbfc Qz679 Qzddd Qz173 Qz1c58 Qz4f Qz2409 Qz23b0 Qz22f6 Qz450 Qz44f Qz23 Qz1c74 Qz1321 Qze7 Qz5d5 Qze3e Qzf19 Qz203d Qze3 Qzf0d Qzab5 Qz1e Qz16da Qz37de Qz385d Qz385f Qz105f Qz3510 Qz3861 Qz3860 Qzf7 Qz1010 Qzfe6 Qz3864 Qz3867 ReceiptHistoryRelocationStep Qz32aa ReceiptHistoryCoveredDestroy Qzdf7 Qz16ee.
Import Qz220d.
Import Qz1379.
Import Qz1c5b.
Import Qze99.
Import Qz1c51.
Import Qz12a3.
Import Qz4a.

Import panLang.
Import Qz6ad.
Import Qz17c.
Open Scope N_scope.
Import Qz1 Qzd65 Qz21bc Qz8b7 Qz3 Qzd62 Qz44f Qz1a9 Qz23 Qz18 Qz2ac Qz5d5 Qz15af Qz81 Qz8b8 Qz2f98 Qz304e Qz304f Qz2f97 Qz2e2c Qz2e21 Qz15bf Qz1d2a Qze3 Qz5 Qzd2a Qz1e Qz8f2 Qz1631 Qz22e7 Qz229a Qz182f Qz26ec Qz662 Qz673 Qz670 Qzf0d Qz22e9 Qz1e66 Qz1e67 Qz2348 Qz31cb Qz15c3 Qz2d29 Qz1e6b Qz159 Qzddd Qz8c5 Qz1e69 Qzdef Qz10d5 Qzd4 Qz16e2 Qz16a Qz4a Qz2e13 Qz54 Qz31c8 Qz2347 Qz31c9 Qz2e16 Qz2e17 Qz6a5 Qz32c3 Qz33d0 Qz32d8 Qz3869 Qz1e6f Qz304c.
Import panLang.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation commit := (function_body guestFn_modify_state_commit).
Local Abbreviation commit_body := (function_body guestFn_modify_state_commit).
Local Abbreviation jset := (function_body guestFn_jset).
Local Abbreviation clear_storage := (function_body guestFn_destroy_storage).
Local Abbreviation credit_body := (function_body guestFn_create_ether).
Local Abbreviation lookup_body := (function_body guestFn_get_account).
Local Definition account_row:=Build_record_table 16 20 24 32.

(* The getter of any owned address keeps the registered tables and their links. *)
Theorem owned_getter input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop (owns:word 64->N->Prop) en mid val key:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
input_nibble_order start pl ->w2n sponge_frontier<=w2n pl ->w2n pl<=w2n bs ->w2n pl<=floor ->w2n pl<=w2n arr+128 ->
under_output start lookup_body en ->reached Qz1e.entry_call start lookup_body en ->
evaluate(lookup_body,en)=(Some(panSem.Return val),mid) ->lower<=clock mid ->w2n msg+176<=w2n packet ->
(forall b len,add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop b len ->owns b len) ->
has_word en(strlit "addr")key ->owned_query 20 owns key ->
registered_heap en bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) ->
caller_table_links en ->
registered_heap mid bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) /\caller_table_links mid.
Proof.
intros D start U P Nib Sponge Pl Floor Arr Origin Root Run Time Room Included Arg Query Reg Links.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
assert(B:owns bs 80)by(apply Included;left;left;left;left;auto).
assert(X:owns tx 72)by(apply Included;left;left;right;auto).
exact(payment_deploy_links _ (or_intror(or_introl eq_refl)) input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns en mid val
D U P Nib Sponge Pl Floor Arr Origin Root Run Time Room Included (ex_intro _ key(conj Arg Query))
(payment_deploy_setters _ (or_intror(or_introl eq_refl)) en lower bs tx msg fence first owns key
(path_mapped _ _ _ _ M Root) B X Arg Query) Reg Links).
Qed.

Theorem registered_credit input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop (owns:word 64->N->Prop) s t rv target:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let reg:=fun u=>registered_heap u bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) /\caller_table_links u in
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
input_nibble_order start pl ->w2n sponge_frontier<=w2n pl ->w2n pl<=w2n bs ->
under_output start credit_body s ->reached Qz1e.entry_call start credit_body s ->
evaluate(credit_body,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->w2n msg+176<=w2n packet ->
(forall b len,add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop b len ->owns b len) ->
has_word s(strlit "addr")target ->owned_query 20 owns target ->
creation_journal_names s log ->creation_journal_bounds bs tx log bo arr floor ->
FLOOKUP(globals s)(strlit "sk_buf")=Some(ValWord(block_key_address bs)) ->w2n(block_key_address bs)+64<=w2n arr+128 ->
reg s ->reg t.
Proof.
intros D0 start reg U P Nib Sponge PlBs (out & Out & Under) Root Run Cut Room Included Target Query (Jn & Cap) Geo KeyG KeyEnd (Reg & Links).
assert(M0:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D0)(declaration_domain guestAst _ s0 D0)).
pose proof(path_mapped _ _ _ _ M0 Root)as Ms.
pose proof(reached_root credit_body s)as Site.
assert(Low:w2n pl<=floor /\w2n pl<=w2n arr+128)by(destruct Geo as(G1 & G2 & G3 & G4 & G5);lia).
destruct(binding_returns_with_clock _ _ _ _ _ _ _ _ _ _ Site Run)as(vs & pc & ls & rt & ret & z & fin & A & L & Enter & Look & Next & Rest & End & Cfin).
assert(Fn:FLOOKUP guest_table(strlit "get_account")=Some([(strlit "addr",One)],(lookup_body,One)))by(vm_compute;reflexivity).
pose proof(mapped_body s _ _ _ _ _ _ _ _(proj1 Ms)Fn L)as ->.
rewrite(proj1 Ms) in L.
destruct(unary_entry_value _ _ _ _ _ _ _ _ Fn L)as(addr & -> & Addr & _).
assert(Key:has_word s(strlit "addr")addr).
{ change(extra.OPT_MMAP(eval s)[Var Local(strlit "addr")]=Some[ValWord addr])in A.
cbn[extra.OPT_MMAP eval]in A.
destruct(FLOOKUP(locals s)(strlit "addr"))eqn:K;[injection A as ->;exact K|discriminate A]. }
unfold has_word in Target,Key;rewrite Key in Target;injection Target as <-.
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ Enter Run Look)as Tl.
set(q:=set_locals ls(dec_clock s))in *.
pose proof(reached_trans _ _ _ _ _ _ Root Enter)as RootQ.
destruct(owned_getter input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns q z ret addr
D0 U P Nib Sponge PlBs (proj1 Low)(proj2 Low) (ex_intro _ out(conj Out(reached_trans _ _ _ _ _ _ Under Enter))) RootQ Look ltac:(lia) Room Included Addr Query
(registered_message_frame s q _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Reg)
(caller_table_links_frame s q eq_refl Links))as(RegZ & LinksZ).
pose proof(proj1 RegZ)as TablesZ.
lazymatch type of Rest with evaluate(_,?st)=_=>set(b:=st)in * end.
pose proof TablesZ as(hp & old & fresh & warm & H & _ & Hi & _).
assert(AddrB:has_word b(strlit "addr")addr)by(unfold b,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Key).
destruct(account_update_with_address _ s b fin hp rv addr AddrB Ms Next H Hi Rest)as(mid & post & At & After & Finish & _ & (G & W) & Range & Dom & Byte & AddrMid).
assert(Hp:heap_ptr_at mid(heap_next hp(n2w 56)))by(unfold heap_ptr_at;rewrite G,FLOOKUP_UPDATE;reflexivity).
set(args:=[Var Local(strlit "addr");Var Local(strlit "a")]:list(exp 64)).
destruct(returning_sequence (Call(Some(None,None))(strlit "modify_state_commit")args)(panLang.Return(Const(n2w 0))) mid post rv eq_refl After)as(u & Invoke & Ret).
destruct(returning_local_call mid u None(strlit "modify_state_commit")args Invoke)as(body & ps & sh & v & last & Entry & CallRun & Frame & _).
assert(AtCall:reached credit_body s (Call(Some(None,None))(strlit "modify_state_commit")args)mid)by(eapply reached_child;[exact At|apply seq_left_run]).
assert(Child:reached credit_body s body(set_locals ps(dec_clock mid)))by(eapply reached_child;[exact AtCall|eapply called_run;exact Entry]).
destruct Entry as(xs & Args & D & _).
assert(Fn2:FLOOKUP guest_table(strlit "modify_state_commit")=Some([(strlit "addr",One);(strlit "a",One)],(commit_body,One)))by(vm_compute;reflexivity).
pose proof(mapped_body mid _ _ _ _ _ _ _ _ (path_code _ _ (proj1 Ms) _ _ At) Fn2 D)as ->.
assert(Bound:has_word (set_locals ps(dec_clock mid))(strlit "addr")addr).
{ unfold args in Args;cbn[extra.OPT_MMAP eval] in Args.
unfold has_word in AddrMid;rewrite AddrMid in Args.
destruct(FLOOKUP(locals mid)(strlit "a"))as[value|];[|discriminate Args];injection Args as <-.
unfold lookup_code in D;rewrite (path_code _ _ (proj1 Ms) _ _ At),Fn2 in D.
destruct(_ && _)%bool in D;[injection D as Eps Er;subst ps sh;reflexivity|discriminate D]. }
assert(Copy:table_heap_frame z (set_locals ps(dec_clock mid)) hp(heap_next hp(n2w 56))).
{ constructor;[exact H|exact Hp| | | | |exact Dom|exact Byte|exact W].
- unfold heap_next;apply aligned_align.
- lia.
- change(FLOOKUP(globals mid)(strlit "bs")=FLOOKUP(globals b)(strlit "bs"));rewrite G,FLOOKUP_UPDATE;reflexivity.
- change(FLOOKUP(globals mid)(strlit "ts")=FLOOKUP(globals b)(strlit "ts"));rewrite G,FLOOKUP_UPDATE;reflexivity. }
set(e:=set_locals ps(dec_clock mid))in *.
assert(Owned:owns packet(w2n stop-w2n packet))by(apply Included;right;auto).
pose proof(path_mapped _ _ _ _ Ms Child)as Me.
assert(Mz:mapped z).
{ pose proof(path_mapped _ _ _ _ Ms Enter)as Mq;destruct(evaluate_invariants _ _ _ _ Look)as(Dz & _ & _ & _ & _ & _ & Cz & _).
split;[rewrite Cz;exact(proj1 Mq)|rewrite Dz;exact(proj2 Mq)]. }
assert(Name:forall k0,k0<>strlit "heap_ptr" ->FLOOKUP(globals e)k0=FLOOKUP(globals z)k0).
{ intros k0 Ne;change(FLOOKUP(globals mid)k0=FLOOKUP(globals b)k0);rewrite G,FLOOKUP_UPDATE.
destruct(decide _)as[Eq|_];[congruence|reflexivity]. }
assert(RegE:registered_heap e bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet)).
{ refine(registered_table_heap_frame z e _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp (heap_next hp(n2w 56)) Mz RegZ Owned Room Copy _ _);apply Name;discriminate. }
pose proof(payment_runtime_frame z e bs tx msg fence first owns hp (heap_next hp(n2w 56)) TablesZ Copy LinksZ)as LinksE.
assert(Keep:forall k0,(k0=strlit "journal" \/k0=strlit "journal_cap" \/k0=strlit "sk_buf") ->FLOOKUP(globals e)k0=FLOOKUP(globals s)k0).
{ intros k0 K0;rewrite Name by(destruct K0 as[->|[->| ->]];discriminate).
assert(C:forallb(fun g=>forallb(Qz17c.entry_ok g after_init_name)(functions guestAst) && keeps_key g after_init_name lookup_body)
[strlit "journal";strlit "journal_cap";strlit "sk_buf"]=true)by(vm_compute;reflexivity).
rewrite List.forallb_forall in C;specialize(C k0 ltac:(cbn;destruct K0 as[->|[->| ->]];tauto)).
apply Bool.andb_true_iff in C as(C1 & C2).
exact(run_keeps_key k0 _ C1 (lookup_body,q)(path_code _ _ (proj1 M0) _ _ RootQ) C2 _ z Look). }
assert(NamesE:creation_journal_names e log)by(split;rewrite Keep by tauto;assumption).
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ Child Run CallRun)as Tc.
assert(Last:registered_heap last bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) /\caller_table_links last).
{ refine(payment_mutable_commit e last lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns addr v
Me Bound Query Included Room NamesE Geo _ RegE CallRun ltac:(lia) LinksE).
intros u0 v0 value At0 R0 L0 Eval0 T0.
pose proof(transfer_table_bindings_at_reached e u0 commit clear_storage (or_introl eq_refl)(proj1 Me) At0)as Bind.
refine(payment_destroy_storage u0 v0 lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns value
(path_mapped _ _ _ _ Me At0) Included Room _ Geo _ KeyEnd R0 Eval0 T0 L0).
- split;rewrite Bind;first[exact(proj1 NamesE)|exact(proj2 NamesE)|cbn[transfer_table_bindings List.map List.In];tauto].
- rewrite Bind by(cbn[transfer_table_bindings List.map List.In];tauto);rewrite Keep by tauto;exact KeyG. }
rewrite evaluate_eqn in Ret;cbn [evaluate_body eval]in Ret;injection Ret as _ <-.
assert(Returned:state_frame t=state_frame last)by exact(eq_trans (eq_trans End Finish) Frame).
exact(conj(registered_message_frame last t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Returned (proj1 Last))
(caller_table_links_frame last t Returned (proj2 Last))).
Qed.
End Qz386c.

Module Qz386d.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qz111f Qz107e Qz114b Qz114a Qz1180 Qz1390 Qz1391 Qz10e3 Qzd57 Qzc65 Qzc70 Qz383 Qz81 Qz159 Qz4a Qz450 Qz31b Qz5d5 Qz54 Qz8de Qz51 Qz44f Qz18 Qz1e Qz5 Qz3 Qze1 Qz2ac Qz5f7 Qz4f Qz63 Qze78 Qz17c Qz6ac Qzd1f Qz3ab Qzce2 Qzc01 Qzcd7.
Import Qz8f2.
Import Qz118c.
Import Qz2db.
Import Qz319.
Import Qz7c1.
Import Qz5be.
Import Qz2bf8.
Import Qz3856.
Import Qzc54.
Open Scope N_scope.

Import Qz670 Qz8c Qzd4 Qz1393 Qz15ef Qz15f0.

Import Qz15f1 Qze6 Qzfed Qz1615 Qz1617 Qzfe6 Qz615.

Import Qz1619 Qzce2 Qzc01 Qzd50.
Import Qz1618 Qzc09 Qzc06 Qzc08 Qz10e1 Qz10e0 Qzd5d Qzd63 Qz6a5 Qzc0c Qz6aa Qz116d Qz107e.
Import Qz161a Qzd60 Qz10e4 Qzed2 Qz1180.
Import Qz1643 Qz161b.
Import Qz2e48 Qz3845 Qz1620 Qz1656 Qz1044.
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
Import Qze1 Qz23 Qz18cb Qz1773 Qzc14 Qz144c Qzc5f Qz144b Qz101e Qz1011 Qzc5b Qz81 Qz31e Qz1010 Qz1 Qz1e Qz18 Qz5 Qz3 Qze3 Qz450 Qz5d5 Qz6f8 Qz8ad Qz4f Qz159 Qz67 Qz18d3.

Import Qz104d Qz32b Qz31f Qz1c3 Qzfdf Qz51 Qz50 Qz8c Qzd4 Qz44f Qz330 Qz44a Qzfda Qz17c Qz4a.
Import Qz18d4 Qz1c2 Qz173 Qzc5a.
Import Qz18e1 Qz18e2 Qz323 Qz2ac Qz18e3 Qz41a Qz38a.
Import Qz64f Qz1443 Qzfe7 Qz600 Qz18dd Qz18d9 Qz1934 Qz3ad Qz3ac Qz3ab Qzfec Qzfea Qz64e.
Import Qz1453 Qz9e Qz18de Qz18df Qze0 Qz54.
Import Qz1454 Qz1938 Qz1939 Qz193a Qzbb3 Qzbb4 Qz1906 Qz18d5 Qz18d7 Qzb5b.
Import Qz144e Qz18b6 Qz770 Qzded Qz74 Qz150.

Import Qz193b Qz193c Qz105c Qz105e Qz1044 Qz1058 Qz710 Qzfeb.

Import Qz193d Qz104c Qzfe9.
Import Qz1947 Qz1946 Qz1128 Qz184 Qz1af.
Import Qz1948 Qz40 Qz2d2 Qz69f.
Import Qz1c Qz64.
Import Qz1949 Qz5f3 Qz1c5 Qz318.
Import Qz4f9.
Import Qz194d Qz2e49 Qz2e48 Qz1371 Qz378.
Import Qz2e4b Qz164d Qz2e4e Qz2e4f Qz1623.
Import Qz2e50 Qz194f Qz2e51 Qz2e4a Qz164b Qzfe6 Qzfc ProtectedGlobal Qz2b5 Qz382 Qz194e Qz194c Qze50 Qz1393.
Import Qz2e52 Qz1043.
Import HostMemory.
Import Qz194a Qz17c.

Import Qz2e57.

Import Qz3675 Qz3676 Qz670 Qzc08 Qz3220 Qzc0d Qz1643 Qz3677 Qz3678 Qz1104 Qz1147 Qz1767 Qz2e4a Qz194b Qz114d.
Import Qzd65 Qz225c Qz182f Qz1839 Qz8b7 Qz1e66 Qz1e67 Qzd52 Qz129e Qz129a Qz37e0 Qz3506 Qz3508 Qz352c Qz3504 Qz1659 Qzdd3 Qz1eae Qze97 Qz129c Qz233a Qz8c5 Qzebc Qz55 Qz385b Qz3857 Qz37e1 Qz1e6b Qz2ef Qz1c6 Qz10d5 Qz186f Qz15b0 Qz385c Qz37e3 Qzbfc Qz679 Qzddd Qz1c58 Qz2409 Qz23b0 Qz22f6 Qz1c74 Qz1321 Qze7 Qze3e Qzf19 Qz203d Qzf0d Qzab5 Qz16da Qz37de Qz385d Qz385f Qz105f Qz3510 Qz3861 Qz3860 Qzf7 Qz3864 Qz3867 ReceiptHistoryRelocationStep Qz32aa ReceiptHistoryCoveredDestroy Qzdf7 Qz16ee Qz220d Qz1379 Qz1c5b Qze99 Qz1c51 Qz12a3 Qz6ad Qz304c Qz21bc Qz1e6f Qzd62 Qz1a9 Qz15af Qz8b8 Qz2f98 Qz304e Qz304f Qz2f97 Qz2e2c Qz2e21 Qz15bf Qz1d2a Qzd2a Qz1631 Qz22e7 Qz229a Qz26ec Qz662 Qz673 Qz22e9 Qz2348 Qz31cb Qz15c3 Qz2d29 Qz1e69 Qzdef Qz16e2 Qz16a Qz2e13 Qz31c8 Qz2347 Qz31c9 Qz2e16 Qz2e17 Qz32c3 Qz33d0 Qz32d8 Qz3869 Qz386b Qz386c Qz3846 Qz3847 Qz3853 Qz3701 Qz3511 Qz1646.
Import alignment.
Import panLang.
Import Qz1069.

Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation credit_body := (function_body guestFn_create_ether).
Local Abbreviation low_spot:=Qz36fb.low_spot.

Example credit_heap_checks:check_marks [] credit_body=true /\writes_other_heap credit_body=true /\
excludes_site mem_init_mark after_memory_init credit_body=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Example credit_key_checks:
forallb(fun g=>forallb(Qz17c.entry_ok g receipt_family_member)(functions guestAst) && keeps_key g receipt_family_member credit_body)
(strlit "ws"::strlit "ts"::decoder_catalog_globals)=true.
Proof. vm_compute;reflexivity. Qed.

Lemma loop_region_above (s:S)hp bo arr pl rows n bs c raw rdata rn rcap stable sdata sn scap:
let V:=vector_regions raw rdata rcap stable sdata scap in
vectors_at s hp bo arr pl rows n bs c raw rdata rn rcap stable sdata sn scap ->
forall b len,loop_region s hp bo arr V b len ->w2n bo<=w2n b.
Proof.
intros V (H & Cat & _ & _ & _ & _ & _ & _ & (Low & _ & _ & dir & parts & records & zones & buf & floor & (Dir & _ & Addr & Range & _) & _) & _) b len R.
pose proof Cat as(_ & (idx & h0 & key & log0 & hdr & tab0 & _ & _ & _ & _ & _ & _ & _ & BoEnd & _) & (h & log & buf0 & items & r & Ptr & _ & _ & _ & _ & _ & _ & _ & _ & _ & Name & _ & RLow & RReady & _) & _).
unfold heap_ptr_at in Ptr;rewrite H in Ptr;injection Ptr as <-.
destruct R as[R|[(-> & _)|[(d & ps & zs & Nm & Pc)|[(q & Nm & Ready & Sg)|(w & it & _ & _ & High)]]]].
- specialize(Low b len R);lia.
- lia.
- assert(d=dir)by(rewrite(proj1(proj2 Dir))in Nm;now injection Nm);subst d.
pose proof(catalog_read_piece_floor s hp dir parts records zones floor
(proj2(proj2(proj2(proj2(proj2 Dir))))) Addr b len (necessary_piece _ _ _ _ _ _ _ _ _ _ Dir Pc));lia.
- pose proof(instance_segment_after_header s hp q Ready b len Sg)as Head.
rewrite Name in Nm;injection Nm as E;rewrite <-E in Head;lia.
- lia.
Qed.

Section Settled.
Context (start:S)(bo arr pl rows n bs c raw rdata:word 64)(rn rcap:N)(stable sdata:word 64)(sn scap:N)(rcs:word 64)
(tx log buf dir:word 64)(floor:N)(msg fence first packet stop:word 64)(owns:word 64->N->Prop)
(held:word 64->word_lab 64->Prop).
Let V:=vector_regions raw rdata rcap stable sdata scap.
Let ready:=loop_ready start bo arr pl rows n bs c raw rdata rn rcap stable sdata sn scap rcs.
Let base:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop.

(* The loop's reads are intact and reserved next to the transaction's registered tables. *)
Definition settled (u:S):=
ready u /\
registered_heap u bs pl rows n bo arr tx log buf c dir floor msg fence first owns packet(w2n stop-w2n packet) /\
caller_table_links u /\
(exists hp,heap_ptr_at u hp /\forall b len,loop_region u hp bo arr V b len ->owns b len) /\
creation_journal_names u log /\FLOOKUP(globals u)(strlit "bal_key_buf")=Some(ValWord buf) /\
FLOOKUP(globals u)sk_key=Some(ValWord(block_key_address bs)) /\
forall p v,held p v ->memory u p=v.

(* The part of the layout no state changes. *)
Definition settled_order:=
(forall b len,base b len ->owns b len) /\w2n msg+176<=w2n packet /\
creation_journal_bounds bs tx log bo arr floor /\w2n(block_key_address bs)+64<=w2n bo /\
storage_key_order bs tx /\w2n arr+128<=w2n buf /\aligned 3 buf /\w2n buf+64<=w2n tx /\
low_spot start pl /\w2n pl<=w2n bs /\
forall p v,held p v ->exists b len,owns b len /\contained_word b len p /\w2n log+journal_bytes<=w2n b /\w2n(block_key_address bs)+64<=w2n b.

(* A credited account: an input address below the block tables or a reserved one. *)
Definition credited (target:word 64):=
88<=w2n target /\w2n target+27<=w2n bs+80 \/aligned 3 target /\owns target 24.

End Settled.

Theorem settled_credit input ctxt s0 k lower out en u v rv target bo arr pl rows n bs c raw rdata rn rcap stable sdata sn scap rcs
tx log buf dir floor msg fence first packet stop owns held:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
reached Qz1e.entry_call start output_init out ->reached output_init out tx_body en ->
lower<=clock en ->FLOOKUP(globals en)(strlit "bo")=Some(ValWord bo) ->
reached tx_body en credit_body u ->settled_order start bo arr pl rows n bs tx log buf floor msg fence first packet stop owns held ->
(forall w,FLOOKUP(globals u)(strlit "ws")=Some(ValWord w) ->low_spot start w) ->
has_word u(strlit "addr")target ->credited bs owns target ->
evaluate(credit_body,u)=(Some(panSem.Return rv),v) ->lower<=clock v ->
settled start bo arr pl rows n bs c raw rdata rn rcap stable sdata sn scap rcs tx log buf dir floor msg fence first packet stop owns held u ->
settled start bo arr pl rows n bs c raw rdata rn rcap stable sdata sn scap rcs tx log buf dir floor msg fence first packet stop owns held v.
Proof.
intros D start U P Out UnderEn Limit BoName Visit (Base & Room & Geo & KeyBo & KeyTx & BufLo & BufAl & BufHi & PlLow & PlBs & HeldAt) World Addr Target Run Cut
(Ready & Reg & Links & (hp & H & Region) & Names & BufG & Sk & Held).
assert(M0:mapped start)by(exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D))).
pose proof(reached_trans _ _ _ _ _ _ Out (reached_trans _ _ _ _ _ _ UnderEn Visit))as Root.
pose proof(path_mapped _ _ _ _ M0 Root)as Mu.
pose proof Geo as(G1 & G2 & G3 & G4 & G5).
pose proof PlLow as(PlSp & PlNib & _).
pose proof Reg as(Tables & Packet).
assert(Msg:runtime_message_tables u bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first)
by exact(runtime_table_restriction u bs tx msg fence first owns _ (fun b len I=>Base b len(or_introl I)) Tables).
assert(P88:owns(n2w 88)(w2n bs+80-88))by(apply Base;left;left;left;right;right;right;right;right;split;reflexivity).
pose proof Tables as(h1 & o1 & f1 & w1 & Ptr1 & _ & Lim1 & _ & _ & _ & _ & _ & Bs1 & Ts1 & _ & _ & _ & _ & _ & Bounds).
unfold heap_ptr_at in H,Ptr1;rewrite H in Ptr1;injection Ptr1 as <-.
assert(Query:owned_query 20 owns target).
{ destruct Target as[(T1 & T2)|(Al & Own)];[|exact(created_address_owned u bs tx msg fence first target owns Tables Own Al)].
pose proof(w2n_lt(block_key_address bs))as KLt;pose proof(w2n_lt tx)as TLt.
split;[lia|].
intros a(j & J & ->);exists(n2w 88),(w2n bs+80-88);split;[exact P88|].
unfold contained_word;change(w2n(n2w 88:word 64))with 88;rewrite(query_cell_address target 20 j ltac:(lia) J);lia. }
assert(Group:settlement_group u bo)by(exists bs,pl,rows,n,arr,tx,log,buf,msg,fence,first;exact(conj(proj1 Names)Msg)).
assert(Site:credit_site_ready u target).
{ refine(credit_address_ready u bo target Group (payment_fields_from_links u bo Group Links) _).
intros b0 t0 B0 T0;rewrite Bs1 in B0;injection B0 as <-;rewrite Ts1 in T0;injection T0 as <-.
destruct Target as[(_ & T2)|(Al & Own)];[left;exact T2|right;exists msg,fence,first;split;[exact Al|exists owns;exact(conj Tables Own)]]. }
destruct Ready as(Live & h2 & Lim2 & At & Rows & Slot).
pose proof(proj1 At)as Ptr2;unfold heap_ptr_at in Ptr2;rewrite H in Ptr2;injection Ptr2 as <-.
pose proof(fun p x w Vx Cx=>settlement_journal input ctxt s0 k en bo lower D U P (reached_trans _ _ _ _ _ _ Out UnderEn) Limit BoName p x w (reached_trans _ _ _ _ _ _ Visit Vx) Cx)as Clear.
destruct(kept_credit input ctxt s0 k lower bo (Word rcs) u v rv target bs pl rows n arr tx log buf msg fence first
D U P Root Run Cut Addr Site (conj Group Slot) Clear (conj (N.le_trans _ _ _ PlSp PlBs) G1) ltac:(lia) (proj1 Names) Msg)as(MsgV & Step).
destruct(registered_credit input ctxt s0 k lower bs pl rows n bo arr tx log buf c dir floor msg fence first packet stop owns u v rv target
D U P PlNib PlSp PlBs (ex_intro _ out(conj Out(reached_trans _ _ _ _ _ _ UnderEn Visit))) Root Run Cut Room Base Addr Query Names Geo Sk ltac:(lia) (conj Reg Links))
as(RegV & LinksV).
destruct(Step owns Tables)as(TablesV & Keep).
assert(Keys:forall g,List.In g(strlit "ws"::strlit "ts"::decoder_catalog_globals) ->FLOOKUP(globals v)g=FLOOKUP(globals u)g).
{ intros g In;pose proof credit_key_checks as Ck;rewrite List.forallb_forall in Ck;specialize(Ck g In);apply Bool.andb_true_iff in Ck as(Ca & Cb).
exact(run_keeps_key g _ Ca (credit_body,u)(proj1 Mu) Cb _ v Run). }
assert(Dec:forall g,List.In g decoder_catalog_globals ->FLOOKUP(globals v)g=FLOOKUP(globals u)g)by(intros;apply Keys;cbn;tauto).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
destruct credit_heap_checks as(Ck1 & Ck2 & Ck3).
destruct(returning_marked_heap_floor _ u v (w2n hp) _ (proj1 Mu) Ck1 Ck2 Ck3 (ex_intro _ hp(conj H(conj(N.le_refl _)Lim1))) Run)as(top & Top & Span).
pose proof(loop_region_above u hp bo arr pl rows n bs c raw rdata rn rcap stable sdata sn scap At)as Above.
destruct(loop_ready_restored start u v hp top bo arr pl rows n bs c raw rdata rn rcap stable sdata sn scap rcs
tx log buf dir floor (w2n top) msg fence first owns)as(ReadyV & Back);try assumption.
- lia.
- split;[exact Live|exists hp;exact(conj Lim2(conj At(conj Rows Slot)))].
- apply Keys;now left.
- intros b len p R I;refine(Keep b len p (Region b len R) I (or_introl _));specialize(Above b len R);lia.
- intros p Lo End;refine(Keep _ _ p P88 _ (or_intror(conj End Lo))).
destruct Lo as(Lo & _);assert(88<=w2n sponge_frontier)by(vm_compute;discriminate).
unfold contained_word;change(w2n(n2w 88:word 64))with 88;lia.
- exact(registered_catalog_at_heap v bs pl rows n bo arr tx log buf c dir floor packet (w2n stop-w2n packet) top Top (proj2 RegV)).
- constructor;first[assumption|lia].
- exact(proj1 Names).
- split;[exact ReadyV|split;[exact RegV|split;[exact LinksV|split]]].
+ exists top;split;[exact Top|intros b len R;exact(Region b len(Back b len R))].
+ destruct Names as(N1 & N2);split;[|split;[|split]];try split;try(rewrite Dec by(cbn;tauto);assumption).
intros p w Hw;destruct(HeldAt p w Hw)as(b & len & In & W & L1 & L2).
rewrite(Keep b len p In W (or_introl(conj L1 L2)));exact(Held p w Hw).
Qed.
End Qz386d.

Module Qz386e.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qz111f Qz107e Qz114b Qz114a Qz1180 Qz1390 Qz1391 Qz10e3 Qzd57 Qzc65 Qzc70 Qz383 Qz81 Qz159 Qz4a Qz450 Qz31b Qz5d5 Qz54 Qz8de Qz51 Qz44f Qz18 Qz1e Qz5 Qz3 Qze1 Qz2ac Qz5f7 Qz4f Qz63 Qze78 Qz17c Qz6ac Qzd1f Qz3ab Qzce2 Qzc01 Qzcd7.
Import Qz8f2.
Import Qz118c.
Import Qz2db.
Import Qz319.
Import Qz7c1.
Import Qz5be.
Import Qz2bf8.
Import Qz3856.
Import Qzc54.
Import Qz874.
Open Scope N_scope.

Import Qz670 Qz8c Qzd4 Qz1393 Qz15ef Qz15f0.

Import Qz15f1 Qze6 Qzfed Qz1615 Qz1617 Qzfe6 Qz615.

Import Qz1619 Qzce2 Qzc01 Qzd50.
Import Qz1618 Qzc09 Qzc06 Qzc08 Qz10e1 Qz10e0 Qzd5d Qzd63 Qz6a5 Qzc0c Qz6aa Qz116d Qz107e.
Import Qz161a Qzd60 Qz10e4 Qzed2 Qz1180.
Import Qz1643 Qz161b.
Import Qz2e48 Qz3845 Qz1620 Qz1656 Qz1044.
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
Import Qze1 Qz23 Qz18cb Qz1773 Qzc14 Qz144c Qzc5f Qz144b Qz101e Qz1011 Qzc5b Qz81 Qz31e Qz1010 Qz1 Qz1e Qz18 Qz5 Qz3 Qze3 Qz450 Qz5d5 Qz6f8 Qz8ad Qz4f Qz159 Qz67 Qz18d3.

Import Qz104d Qz32b Qz31f Qz1c3 Qzfdf Qz51 Qz50 Qz8c Qzd4 Qz44f Qz330 Qz44a Qzfda Qz17c Qz4a.
Import Qz18d4 Qz1c2 Qz173 Qzc5a.
Import Qz18e1 Qz18e2 Qz323 Qz2ac Qz18e3 Qz41a Qz38a.
Import Qz64f Qz1443 Qzfe7 Qz600 Qz18dd Qz18d9 Qz1934 Qz3ad Qz3ac Qz3ab Qzfec Qzfea Qz64e.
Import Qz1453 Qz9e Qz18de Qz18df Qze0 Qz54.
Import Qz1454 Qz1938 Qz1939 Qz193a Qzbb3 Qzbb4 Qz1906 Qz18d5 Qz18d7 Qzb5b.
Import Qz144e Qz18b6 Qz770 Qzded Qz74 Qz150.

Import Qz193b Qz193c Qz105c Qz105e Qz1044 Qz1058 Qz710 Qzfeb.

Import Qz193d Qz104c Qzfe9.
Import Qz1947 Qz1946 Qz1128 Qz184 Qz1af.
Import Qz1948 Qz40 Qz2d2 Qz69f.
Import Qz1c Qz64.
Import Qz1949 Qz5f3 Qz1c5 Qz318.
Import Qz4f9.
Import Qz194d Qz2e49 Qz2e48 Qz1371 Qz378.
Import Qz2e4b Qz164d Qz2e4e Qz2e4f Qz1623.
Import Qz2e50 Qz194f Qz2e51 Qz2e4a Qz164b Qzfe6 Qzfc ProtectedGlobal Qz2b5 Qz382 Qz194e Qz194c Qze50 Qz1393.
Import Qz2e52 Qz1043.
Import HostMemory.
Import Qz194a Qz17c.

Import Qz2e57.

Import Qz3675 Qz3676 Qz670 Qzc08 Qz3220 Qzc0d Qz1643 Qz3677 Qz3678 Qz1104 Qz1147 Qz1767 Qz2e4a Qz194b Qz114d.
Import Qzd65 Qz225c Qz182f Qz1839 Qz8b7 Qz1e66 Qz1e67 Qzd52 Qz129e Qz129a Qz37e0 Qz3506 Qz3508 Qz352c Qz3504 Qz1659 Qzdd3 Qz1eae Qze97 Qz129c Qz233a Qz8c5 Qzebc Qz55 Qz385b Qz3857 Qz37e1 Qz1e6b Qz2ef Qz1c6 Qz10d5 Qz186f Qz15b0 Qz385c Qz37e3 Qzbfc Qz679 Qzddd Qz1c58 Qz2409 Qz23b0 Qz22f6 Qz1c74 Qz1321 Qze7 Qze3e Qzf19 Qz203d Qzf0d Qzab5 Qz16da Qz37de Qz385d Qz385f Qz105f Qz3510 Qz3861 Qz3860 Qzf7 Qz3864 Qz3867 ReceiptHistoryRelocationStep Qz32aa ReceiptHistoryCoveredDestroy Qzdf7 Qz16ee Qz220d Qz1379 Qz1c5b Qze99 Qz1c51 Qz12a3 Qz6ad Qz304c Qz21bc Qz1e6f Qzd62 Qz1a9 Qz15af Qz8b8 Qz2f98 Qz304e Qz304f Qz2f97 Qz2e2c Qz2e21 Qz15bf Qz1d2a Qzd2a Qz1631 Qz22e7 Qz229a Qz26ec Qz662 Qz673 Qz22e9 Qz2348 Qz31cb Qz15c3 Qz2d29 Qz1e69 Qzdef Qz16e2 Qz16a Qz2e13 Qz31c8 Qz2347 Qz31c9 Qz2e16 Qz2e17 Qz32c3 Qz33d0 Qz32d8 Qz3869 Qz386b Qz386c Qz3846 Qz3847 Qz3853 Qz3701 Qz3511 Qz1646.
Import alignment.
Import panLang.
Import Qz1069.

Open Scope N_scope.
Import Qz3854 Qz3855 Qz3670 Qz366a Qz3300 Qz161e Qz3673 Qz105a Qz105d Qz2e42 Qz3671 Qz164c Qz1648 Qz1608 Qz160b Qz366f Qz1645 Qz60c Qz479 Qz477 Qz473 Qz4f5 Qz17b Qz386d Qz3505 Qz651.
Import panLang.

Import Qz105f Qzfe5.
Open Scope N_scope.
Import alignment.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation credit_body := (function_body guestFn_create_ether).
Local Abbreviation low_spot:=Qz36fb.low_spot.

(* The two fee credits open the receipt prefix's first statement sequence. *)
Definition credit_parent (p:prog 64):bool:=match p with
|Seq(Call _ f _) _=>bool_decide(f=strlit "create_ether") |_=>false end.
Fixpoint before_credit (p:prog 64):option(prog 64):=
if credit_parent p then Some p else
if raw_loop_parent p then None else match p with
|Dec k _ _ b=>if bool_decide(k=strlit "sender") then None else before_credit b
|DecCall k _ f _ b=>if negb(bool_decide(k=strlit "sender")) && (receipt_reader f || receipt_division f) then before_credit b else None
|_=>None end.
Definition after_credits:prog 64:=match before_credit receipt_prefix with Some(Seq _ (Seq _ q))=>q |_=>Skip end.
Definition sender_credit:=ether_call[sender_operand;credit_amount "gra"].
Definition coinbase_credit:=ether_call[fee_operand;credit_amount "tf"].
Definition credits_skipped:nat:=(length(loop_sites receipt_prefix)-length(loop_sites after_credits))%nat.
Example credits_checked:
before_credit receipt_prefix=Some(Seq sender_credit(Seq coinbase_credit after_credits)) /\
before_loop_check after_credits=true /\
skipn credits_skipped(loop_sites receipt_prefix)=loop_sites after_credits /\
forallb(call_other(strlit "create_ether"))(loop_sites after_credits)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.

Lemma settled_same (start s t:S) bo arr pl rows n bs c raw rdata rn rcap stable sdata sn scap rcs tx log buf dir floor msg fence first packet stop owns held:
settled_order start bo arr pl rows n bs tx log buf floor msg fence first packet stop owns held ->
mapped s ->(forall a,memory t a=memory s a) ->memaddrs t=memaddrs s ->be t=be s ->
(forall k,List.In k(strlit "heap_ptr"::strlit "ts"::strlit "ws"::decoder_catalog_globals) ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->
(forall w,FLOOKUP(globals s)(strlit "ws")=Some(ValWord w) ->low_spot start w) ->
settled start bo arr pl rows n bs c raw rdata rn rcap stable sdata sn scap rcs tx log buf dir floor msg fence first packet stop owns held s ->settled start bo arr pl rows n bs c raw rdata rn rcap stable sdata sn scap rcs tx log buf dir floor msg fence first packet stop owns held t.
Proof.
intros (Base & Room & Geo & KeyBo & KeyTx & BufLo & BufAl & BufHi & PlLow & PlBs & HeldAt) M Mem D B Keys World
(Ready & Reg & Links & (hp & H & Region) & Names & BufG & Sk & Held).
pose proof Geo as(G1 & G2 & G3 & G4 & G5).
assert(Dec:forall g,List.In g decoder_catalog_globals ->FLOOKUP(globals t)g=FLOOKUP(globals s)g)by(intros;apply Keys;cbn;tauto).
pose proof Reg as((h1 & o1 & f1 & w1 & Ptr1 & Al & Lim1 & _) & _).
pose proof H as H0;unfold heap_ptr_at in H,Ptr1;rewrite H in Ptr1;injection Ptr1 as <-.
assert(Ht:heap_ptr_at t hp)by(unfold heap_ptr_at;rewrite Keys by(now left);exact H).
assert(Fr:table_heap_frame s t hp hp).
{ constructor;[exact H0|exact Ht|exact Al|exact(conj(N.le_refl _)Lim1)|apply Keys;cbn;tauto|apply Keys;cbn;tauto|exact D|exact B|intros;apply Mem]. }
assert(RegT:registered_heap t bs pl rows n bo arr tx log buf c dir floor msg fence first owns packet(w2n stop-w2n packet)).
{ refine(registered_table_heap_frame s t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp hp M Reg _ Room Fr _ _);[apply Base;right;auto|apply Dec|apply Dec];cbn;tauto. }
pose proof Ready as(Live & h2 & Lim2 & At & Rows & Slot).
pose proof(proj1 At)as Ptr2;unfold heap_ptr_at in Ptr2;rewrite H in Ptr2;injection Ptr2 as <-.
destruct(loop_ready_restored start s t hp hp bo arr pl rows n bs c raw rdata rn rcap stable sdata sn scap rcs
tx log buf dir floor (w2n hp) msg fence first owns)as(ReadyT & Back);try assumption.
- lia.
- exact(conj(N.le_refl _)Lim1).
- apply Keys;cbn;tauto.
- intros;apply Mem.
- intros;apply Mem.
- exact(proj1 RegT).
- exact(runtime_table_restriction t bs tx msg fence first owns _ (fun b len I=>Base b len(or_introl I)) (proj1 RegT)).
- exact(registered_catalog_at_heap t bs pl rows n bo arr tx log buf c dir floor packet (w2n stop-w2n packet) hp Ht (proj2 RegT)).
- constructor;first[assumption|lia].
- exact(proj1 Names).
- split;[exact ReadyT|split;[exact RegT|split;[exact(payment_runtime_frame s t bs tx msg fence first owns hp hp (proj1 Reg) Fr Links)|split]]].
+ exists hp;split;[exact Ht|intros b len R;exact(Region b len(Back b len R))].
+ destruct Names as(N1 & N2);split;[|split;[|split]];try split;try(rewrite Dec by(cbn;tauto);assumption).
intros p v Hv;rewrite Mem;exact(Held p v Hv).
Qed.

(* The helper calls between the message and the credits leave the memory alone. *)
Definition quiet_globals:=strlit "heap_ptr"::strlit "ts"::strlit "ws"::strlit "be"::decoder_catalog_globals.
Example quiet_globals_checked:
forallb(fun k=>forallb(Qz17c.entry_ok k division_routines)(functions guestAst))quiet_globals=true.
Proof. vm_compute;reflexivity. Qed.
Lemma quiet_helper (s t:S)f args b ls sh r:
mapped s ->receipt_reader f || receipt_division f=true ->Qz81.entry_call s f args b ls sh ->
evaluate(b,set_locals ls(dec_clock s))=(r,t) ->
(forall a,memory t a=memory s a) /\forall k,List.In k quiet_globals ->FLOOKUP(globals t)k=FLOOKUP(globals s)k.
Proof.
intros M Quiet Enter Run;destruct(receipt_reader f)eqn:R.
- pose proof Enter as(vs & A & L & _);rewrite(proj1 M)in L.
pose proof(receipt_read_env f R vs b ls sh L (set_locals ls(dec_clock s)) t r (proj1 M) Run)as Data.
pose proof(f_equal fst Data:memory t=memory s)as W;pose proof(f_equal snd Data:globals t=globals s)as G.
split;intros;[now rewrite W|now rewrite G].
- cbn[orb]in Quiet;unfold receipt_division in Quiet;apply bool_decide_spec in Quiet;subst f.
pose proof(excluded_body memory_store_site division_routines division_has_no_guest_stores s _ _ _ _ _ (proj1 M) Enter eq_refl)as Ex.
set(en:=set_locals ls(dec_clock s))in *;split.
+ intros a;refine(run_memory_cell b en a (proj1 M) _ (b,en)(reached_root _ _)(checked_callee s _ _ _ _ _ (proj1 M) Enter) r t Run).
split;intros;exfalso;match goal with X:reached b en ?q ?st |- _=>
pose proof(excluded_reach _ _ division_has_no_guest_stores b en q st (proj1 M) Ex X)as Bad;discriminate Bad end.
+ intros k In;pose proof quiet_globals_checked as Ck;rewrite List.forallb_forall in Ck;specialize(Ck k In).
exact(run_keeps_key k division_routines Ck (b,en)(proj1 M)(allowed_callee k division_routines Ck s _ _ _ _ _ (proj1 M) Enter eq_refl) r t Run).
Qed.

Lemma path_to_credit (start:S) bo arr pl rows n bs c raw rdata rn rcap stable sdata sn scap rcs tx log buf dir floor msg fence first packet stop owns held target u q p s:
caller_path raw_loop_parent target u p s ->before_credit p=Some q ->
settled_order start bo arr pl rows n bs tx log buf floor msg fence first packet stop owns held ->
mapped s ->(forall w,FLOOKUP(globals s)(strlit "ws")=Some(ValWord w) ->low_spot start w) ->
settled start bo arr pl rows n bs c raw rdata rn rcap stable sdata sn scap rcs tx log buf dir floor msg fence first packet stop owns held s ->
exists s1,reached p s q s1 /\caller_path raw_loop_parent target u q s1 /\mapped s1 /\
(forall w,FLOOKUP(globals s1)(strlit "ws")=Some(ValWord w) ->low_spot start w) /\
settled start bo arr pl rows n bs c raw rdata rn rcap stable sdata sn scap rcs tx log buf dir floor msg fence first packet stop owns held s1 /\
FLOOKUP(locals s1)(strlit "sender")=FLOOKUP(locals s)(strlit "sender") /\
FLOOKUP(globals s1)(strlit "be")=FLOOKUP(globals s)(strlit "be").
Proof.
intros Path First Order;revert First.
induction Path as[Mk|k sh e b s v Mk Ev Sh Path IH|a b s mid Mk Ev Path IH|k sh f args r s pc ls rt v mid Mk Enter Ev S1 S2 Path IH];intros First M World Set0.
- cbn[before_credit]in First.
exfalso;destruct target;try discriminate Mk;match type of Mk with raw_loop_parent(Seq ?a _)=true=>destruct a end;try discriminate Mk.
cbn[before_credit credit_parent]in First;repeat match type of First with context[if ?b then _ else _]=>destruct b end;discriminate First.
- cbn[before_credit credit_parent]in First;rewrite Mk in First;destruct(bool_decide(k=strlit "sender"))eqn:K;[discriminate First|].
destruct(IH First)as(s1 & At & Rest & M1 & W1 & Set1 & Sn & Be1).
+ exact M.
+ exact World.
+ exact(settled_same start s (set_var k v s) bo arr pl rows n bs c raw rdata rn rcap stable sdata sn scap rcs tx log buf dir floor msg fence first packet stop owns held Order M (fun _=>eq_refl) eq_refl eq_refl (fun _ _=>eq_refl) World Set0).
+ exists s1;split;[eapply reached_trans;[eapply reached_child;[apply reached_root|eapply dec_run;eassumption]|exact At]|].
split;[exact Rest|split;[exact M1|split;[exact W1|split;[exact Set1|split;[|exact Be1]]]]].
rewrite Sn;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[E|_];[|reflexivity].
exfalso;first[rewrite E in K|rewrite <-E in K];rewrite(proj2(bool_decide_spec _) eq_refl)in K;discriminate K.
- cbn[before_credit]in First;destruct(credit_parent(Seq a b))eqn:Cp;[|rewrite Mk in First;discriminate First].
injection First as <-;exists s;split;[apply reached_root|split;[exact(after_seq _ _ _ _ _ _ _ Mk Ev Path)|auto]].
- cbn[before_credit credit_parent]in First;rewrite Mk in First;destruct(bool_decide(k=strlit "sender"))eqn:K;[discriminate First|].
cbn[negb andb]in First;destruct(receipt_reader f || receipt_division f)eqn:Q;[|discriminate First].
destruct(quiet_helper s mid f args pc ls rt _ M Q Enter Ev)as(Mem & Keys).
destruct(evaluate_invariants _ _ _ _ Ev)as(Dm & _ & By & _ & _ & _ & Co & _).
set(next:=set_var k v(set_locals(locals s)mid))in *.
assert(Mn:mapped next)by(split;[exact(eq_trans Co (proj1 M))|change(memaddrs mid=memaddrs s)in Dm;change(memaddrs next)with(memaddrs mid);rewrite Dm;exact(proj2 M)]).
destruct(IH First)as(s1 & At & Rest & M1 & W1 & Set1 & Sn & Be1).
+ exact Mn.
+ intros w W;apply World;rewrite <-W;symmetry;apply Keys;unfold quiet_globals;cbn;tauto.
+ refine(settled_same start s next bo arr pl rows n bs c raw rdata rn rcap stable sdata sn scap rcs tx log buf dir floor msg fence first packet stop owns held Order M Mem Dm By _ World Set0).
intros g In;apply Keys;unfold quiet_globals;cbn[List.In]in In |-*;tauto.
+ exists s1;split;[eapply reached_trans;[eapply reached_child;[apply reached_root|eapply continuation_run;eassumption]|exact At]|].
split;[exact Rest|split;[exact M1|split;[exact W1|split;[exact Set1|split]]]].
* rewrite Sn;unfold next;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[E|_];[|reflexivity].
exfalso;first[rewrite E in K|rewrite <-E in K];rewrite(proj2(bool_decide_spec _) eq_refl)in K;discriminate K.
* rewrite Be1;apply Keys;unfold quiet_globals;cbn;tauto.
Qed.

(* After the credits nothing is written but the output record, the receipt array and fresh memory. *)
Lemma ready_after_credits (start caller:S) bo arr pl rows n bs c raw rdata rn rcap stable sdata sn scap rcs s u:
mapped caller ->w2n bs+80<=w2n bo ->w2n sponge_frontier<=w2n pl ->
keccak_scratch_layout caller sponge_state_address sponge_pad_address sponge_frontier ->
w2n bo+88<=w2n rcs ->descriptor_sites caller arr raw stable rcs ->
reached receipt_prefix caller after_credits s ->
loop_ready start bo arr pl rows n bs c raw rdata rn rcap stable sdata sn scap rcs s ->
caller_path raw_loop_parent(Seq raw_log_loop after_receipt_rows)u after_credits s ->
loop_ready start bo arr pl rows n bs c raw rdata rn rcap stable sdata sn scap rcs u.
Proof.
intros Mapped Order Front Scratch Array Sites0 Reach Ready Full.
set(ready:=loop_ready start bo arr pl rows n bs c raw rdata rn rcap stable sdata sn scap rcs)in *.
set(P:=fun v:S=>mapped v /\ready v).
assert(Frame:forall x y:S,state_frame y=state_frame x ->P x ->P y).
{ intros x y E (Mx & R);pose proof(f_equal (@code 64 _) E:code y=code x)as Co;pose proof(f_equal (@memaddrs 64 _) E:memaddrs y=memaddrs x)as Da.
split;[split;[rewrite Co;exact(proj1 Mx)|rewrite Da;exact(proj2 Mx)]|].
refine(ready_transfer _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Order Front x y Mx _ Da (f_equal (@be 64 _) E) R).
exact(f_equal (fun z:S=>(memory z,globals z)) E). }
assert(Data:forall x y:S,mapped x ->memory_globals y=memory_globals x ->memaddrs y=memaddrs x ->be y=be x ->ready x ->ready y)
by exact (ready_transfer _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Order Front).
enough(Spine:spine_ok receipt_prefix caller ready raw_loop_parent after_credits).
{ refine(proj2(path_preserves receipt_prefix caller P Frame raw_loop_parent _ u _ s Full Reach _ (conj (path_mapped _ _ _ _ Mapped Reach) Ready))).
exact(spine_ok_mapped receipt_prefix caller ready Mapped raw_loop_parent after_credits Spine). }
clear Frame P.
destruct credits_checked as(_ & Check & Skip & NoEther).
assert(Sub:forall p,List.In p(loop_sites after_credits) ->List.In p(loop_sites receipt_prefix)).
{ intros p In;rewrite <-Skip in In;rewrite <-(firstn_skipn credits_skipped (loop_sites receipt_prefix));apply in_or_app;now right. }
destruct loop_sites_checked as(Stores & Other).
apply loop_spine;[exact Mapped|exact Data|exact Check| |].
- intros p In0 Leaf;pose proof(Sub p In0)as In;unfold receipt_leaf in Leaf;destruct(receipt_store p)eqn:Store in Leaf.
+ assert(I:List.In p(filter receipt_store(loop_sites receipt_prefix)))by(apply filter_In;auto).
rewrite Stores in I;apply in_app_or in I as[I|[<-|[<-|[]]]];[|eapply ready_field;eassumption|eapply ready_field;eassumption].
apply filter_In in I as(I & B);eapply ready_counter;eassumption.
+ change(arithmetic_read_only receipt_reader p=true)in Leaf;intros x r v At Live E Flow.
pose proof(arithmetic_read_only_sound _ receipt_read_env p Leaf x v r (path_code _ _ (proj1 Mapped) _ _ At) E)as Dt.
destruct(evaluate_invariants _ _ _ _ E)as(D & _ & B & _);exact(Data x v (path_mapped _ _ _ _ Mapped At) Dt D B Live).
- intros p f args In0 Allow Here;pose proof(Sub p In0)as In;unfold no_push in Allow;apply Bool.andb_true_iff in Allow as(Allow & NoPush).
unfold receipt_callee in Allow;destruct(receipt_reader f)eqn:R in Allow.
+ intros x b ls rt r v At Live (vs & A & L & Tick) E Good.
pose proof(path_code _ _ (proj1 Mapped) _ _ At)as Cu;rewrite Cu in L.
pose proof(receipt_read_env f R vs b ls rt L (set_locals ls(dec_clock x)) v r Cu E)as Dt.
destruct(evaluate_invariants _ _ _ _ E)as(D & _ & B & _);exact(Data x v (path_mapped _ _ _ _ Mapped At) Dt D B Live).
+ destruct(receipt_division f)eqn:Div in Allow.
* unfold receipt_division in Div;apply bool_decide_spec in Div;subst f.
intros x b ls rt r v At Live Enter E Good;refine(ready_division _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ x v args b ls rt r _ Enter E Live);first[assumption|exact(path_mapped _ _ _ _ Mapped At)].
* change(receipt_mutator f=true)in Allow;unfold receipt_mutator in Allow;apply existsb_exists in Allow as(name & Mem & Eq).
apply bool_decide_spec in Eq;subst name.
rewrite forallb_forall in Other;specialize(Other p In);rewrite forallb_forall in NoEther;specialize(NoEther p In0).
cbn[receipt_writers List.map List.In]in Mem;destruct Mem as[<-|[<-|[<-|[<-|[<-|[]]]]]].
-- exfalso;destruct p;cbn[calls_here]in Here;try contradiction;destruct Here as[-> _];discriminate NoEther.
-- eapply ready_list;eassumption.
-- eapply ready_encoder;eassumption.
-- discriminate NoPush.
-- exfalso;destruct p;cbn[calls_here]in Here;try contradiction;destruct Here as[-> _];discriminate Other.
Qed.

(* One returning credit call, run from its statement. *)
Lemma credit_statement (s t:S)f args:
mapped s ->evaluate(Call(Some(None,None))(strlit "create_ether")[f;args],s)=(None,t) ->
exists ps rv v target,reached (Call(Some(None,None))(strlit "create_ether")[f;args]) s credit_body(set_locals ps(dec_clock s)) /\
eval s f=Some(ValWord target) /\has_word(set_locals ps(dec_clock s))(strlit "addr")target /\
evaluate(credit_body,set_locals ps(dec_clock s))=(Some(panSem.Return rv),v) /\
state_frame t=state_frame v /\locals t=locals s /\
exists sh,Qz81.entry_call s(strlit "create_ether")[f;args]credit_body ps sh.
Proof.
intros M Run.
destruct(returning_local_call s t None(strlit "create_ether")[f;args] Run)as(body & ps & sh & rv & v & Entry & CallRun & Frame & Loc).
pose proof Entry as(xs & Args & D & _).
assert(Fn:FLOOKUP guest_table(strlit "create_ether")=Some([(strlit "addr",One);(strlit "amount",Comb[One;One;One;One])],(credit_body,One)))by(vm_compute;reflexivity).
pose proof(mapped_body s _ _ _ _ _ _ _ _ (proj1 M) Fn D)as ->.
destruct(credit_operand s f args ps sh (fun key=>eval s f=Some(ValWord key)) (proj1 M) Entry (fun _ E=>E))as(key & Arg & Val).
exists ps,rv,v,key;split;[|exact(conj Val(conj Arg(conj CallRun(conj Frame(conj Loc(ex_intro _ sh Entry))))))].
eapply reached_child;[apply reached_root|eapply called_run;exact Entry].
Qed.

Lemma settled_frame (start s t:S) bo arr pl rows n bs c raw rdata rn rcap stable sdata sn scap rcs tx log buf dir floor msg fence first packet stop owns held:
state_frame t=state_frame s ->settled start bo arr pl rows n bs c raw rdata rn rcap stable sdata sn scap rcs tx log buf dir floor msg fence first packet stop owns held s ->settled_order start bo arr pl rows n bs tx log buf floor msg fence first packet stop owns held ->
mapped s ->(forall w,FLOOKUP(globals s)(strlit "ws")=Some(ValWord w) ->low_spot start w) ->settled start bo arr pl rows n bs c raw rdata rn rcap stable sdata sn scap rcs tx log buf dir floor msg fence first packet stop owns held t.
Proof.
intros E Set0 Order M World.
pose proof(f_equal (fun z:S=>memory z) E:memory t=memory s)as W;pose proof(f_equal (fun z:S=>globals z) E:globals t=globals s)as G.
refine(settled_same start s t bo arr pl rows n bs c raw rdata rn rcap stable sdata sn scap rcs tx log buf dir floor msg fence first packet stop owns held Order M _ (f_equal (@memaddrs 64 _) E)(f_equal (@be 64 _) E) _ World Set0);intros;[now rewrite W|now rewrite G].
Qed.

Example fee_key_checks:
forallb(fun g=>forallb(Qz17c.entry_ok g receipt_family_member)(functions guestAst) && keeps_key g receipt_family_member credit_body)
(strlit "be"::strlit "ws"::decoder_catalog_globals)=true.
Proof. vm_compute;reflexivity. Qed.

(* From the message's return to the raw log loop: one reserved state suffices. *)
Theorem loop_geometry_from_settled input ctxt s0 k lower out en caller cut env sender fee bo arr pl rows n bs c raw rdata rn rcap stable sdata sn scap rcs tx log buf dir floor msg fence first packet stop owns held:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
reached Qz1e.entry_call start output_init out ->reached output_init out tx_body en ->
lower<=clock en ->FLOOKUP(globals en)(strlit "bo")=Some(ValWord bo) ->
reached tx_body en message_continuation caller ->
evaluate(receipt_prefix,caller)=(None,cut) ->lower<=clock cut ->
(forall w,FLOOKUP(globals caller)(strlit "ws")=Some(ValWord w) ->low_spot start w) ->
keccak_scratch_layout caller sponge_state_address sponge_pad_address sponge_frontier ->
w2n bo+88<=w2n rcs ->descriptor_sites caller arr raw stable rcs ->
settled_order start bo arr pl rows n bs tx log buf floor msg fence first packet stop owns held ->
settled start bo arr pl rows n bs c raw rdata rn rcap stable sdata sn scap rcs tx log buf dir floor msg fence first packet stop owns held caller ->
has_word caller(strlit "sender")sender ->credited bs owns sender ->
FLOOKUP(globals caller)(strlit "be")=Some(ValWord env) ->held(env+n2w 32)%w(Word fee) ->credited bs owns fee ->
loop_geometry start caller bo arr pl rows n bs /\
Qz3677.loop_cache_layout start caller bo arr pl rows n bs.
Proof.
intros D start U P Out UnderEn Limit BoName Visit Run Cut World Scratch Array Sites Order Set0 Sender Sd Env Fee Fd.
assert(M0:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M0 (reached_trans _ _ _ _ _ _ Out (reached_trans _ _ _ _ _ _ UnderEn Visit)))as Mapped.
pose proof Order as(_ & _ & Geo & KeyBo & _ & _ & _ & _ & PlLow & _).
pose proof Geo as(G1 & G2 & G3 & G4 & G5).
enough(All:forall s,caller_path raw_loop_parent (Seq raw_log_loop after_raw_loop)s(receipt_part false)caller ->
entry_cache start s bs arr /\loop_vectors s bo arr pl rows n bs).
{ split.
- apply(loop_geometry_from_vectors start caller bo arr pl rows n bs Mapped ltac:(lia));intros s Path _;exact(proj2(All s Path)).
- intros s Path;destruct(All s Path)as(Live & Vectors).
destruct(loop_vectors_pair s bo arr pl rows n bs
(path_mapped _ _ _ _ Mapped (cut_path_reaches _ _ _ _ _ Path)) ltac:(lia) Vectors)
as(c0 & raw0 & stable0 & read & hp & Pair & Ptr & Cover).
exists c0,raw0,stable0,read,hp;exact(conj Pair(conj Ptr(conj Live Cover))). }
intros s Path.
destruct checked_loop_prefix as(_ & Replace).
pose proof(replaced_caller_path raw_loop_parent (Seq raw_log_loop after_receipt_rows) _ _ _ _ Path eq_refl _ Replace)as Full.
destruct credits_checked as(First & _).
destruct(path_to_credit start bo arr pl rows n bs c raw rdata rn rcap stable sdata sn scap rcs tx log buf dir floor msg fence first packet stop owns held _ s _ _ caller Full First Order Mapped World Set0)
as(s1 & R1 & Path1 & M1 & W1 & Set1 & Sn1 & Be1).
inversion Path1;subst;try discriminate.
match goal with E:evaluate(sender_credit,_)=(None,?m),Q:caller_path _ _ _ _ ?m |- _=>rename m into s2,E into Ev1,Q into Path2 end.
inversion Path2;subst;try discriminate.
match goal with E:evaluate(coinbase_credit,_)=(None,?m),Q:caller_path _ _ _ _ ?m |- _=>rename m into s3,E into Ev2,Q into Path3 end.
assert(Rs2:reached receipt_prefix caller (Seq coinbase_credit after_credits) s2)
by(eapply reached_child;[exact R1|eapply seq_right_run;exact Ev1]).
assert(Rs3:reached receipt_prefix caller after_credits s3)by(eapply reached_child;[exact Rs2|eapply seq_right_run;exact Ev2]).
(* one credit from its statement *)
assert(Pay:forall f amount x y rest target,reached receipt_prefix caller (Seq(ether_call[f;amount])rest) x ->
evaluate(ether_call[f;amount],x)=(None,y) ->(forall key,eval x f=Some(ValWord key) ->key=target) ->credited bs owns target ->
(forall w,FLOOKUP(globals x)(strlit "ws")=Some(ValWord w) ->low_spot start w) ->
settled start bo arr pl rows n bs c raw rdata rn rcap stable sdata sn scap rcs tx log buf dir floor msg fence first packet stop owns held x ->
settled start bo arr pl rows n bs c raw rdata rn rcap stable sdata sn scap rcs tx log buf dir floor msg fence first packet stop owns held y /\locals y=locals x /\
forall g,List.In g(strlit "be"::strlit "ws"::decoder_catalog_globals) ->FLOOKUP(globals y)g=FLOOKUP(globals x)g).
{ intros f amount x y rest target Rx Ev Arg Credited Wx Sx.
pose proof(path_mapped _ _ _ _ Mapped Rx)as Mx.
destruct(credit_statement x y f amount Mx Ev)as(ps & rv & v & t0 & Child & Arg0 & Addr & Body & Fr & Loc & sh & Entry).
pose proof(Arg _ Arg0);subst t0.
assert(Rb:reached receipt_prefix caller credit_body(set_locals ps(dec_clock x)))
by(refine(reached_trans _ _ _ _ _ _ Rx (reached_trans _ _ _ _ _ _ _ Child));eapply reached_child;[apply reached_root|apply seq_left_run]).
assert(Real:reached message_continuation caller credit_body(set_locals ps(dec_clock x))).
{ refine(before_mark_call_origins tx_merge_marker message_continuation caller (ether_call[f;amount]) x _ _ _ ps sh _ (conj eq_refl eq_refl) Entry).
eapply reached_child;[exact Rx|apply seq_left_run]. }
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ Rb Run Body)as Tv.
assert(Se:settled start bo arr pl rows n bs c raw rdata rn rcap stable sdata sn scap rcs tx log buf dir floor msg fence first packet stop owns held(set_locals ps(dec_clock x)))by exact(settled_frame start x (set_locals ps(dec_clock x)) bo arr pl rows n bs c raw rdata rn rcap stable sdata sn scap rcs tx log buf dir floor msg fence first packet stop owns held eq_refl Sx Order Mx Wx).
pose proof(settled_credit input ctxt s0 k lower out en _ v rv target bo arr pl rows n bs c raw rdata rn rcap stable sdata sn scap rcs tx log buf dir floor msg fence first packet stop owns held D U P Out UnderEn Limit BoName
(reached_trans _ _ _ _ _ _ Visit Real) Order Wx Addr Credited Body ltac:(lia) Se)as Sv.
assert(Keys:forall g,List.In g(strlit "be"::strlit "ws"::decoder_catalog_globals) ->FLOOKUP(globals v)g=FLOOKUP(globals x)g).
{ intros g In;pose proof fee_key_checks as Ck;rewrite List.forallb_forall in Ck;specialize(Ck g In);apply Bool.andb_true_iff in Ck as(Ca & Cb).
exact(run_keeps_key g _ Ca (credit_body,set_locals ps(dec_clock x))(proj1 Mx) Cb _ v Body). }
assert(Mv:mapped v)by(destruct(evaluate_invariants _ _ _ _ Body)as(Dv & _ & _ & _ & _ & _ & Cv & _);split;[rewrite Cv;exact(proj1 Mx)|rewrite Dv;exact(proj2 Mx)]).
split;[|split;[exact Loc|]].
- refine(settled_frame start v y bo arr pl rows n bs c raw rdata rn rcap stable sdata sn scap rcs tx log buf dir floor msg fence first packet stop owns held Fr Sv Order Mv _).
intros w W;apply Wx;rewrite <-W;symmetry;apply Keys;cbn;tauto.
- intros g In;rewrite(f_equal (fun z:S=>globals z) Fr:globals y=globals v);exact(Keys g In). }
destruct(Pay sender_operand _ s1 s2 _ sender R1 Ev1 ltac:(intros key K;cbn in K;rewrite Sn1 in K;unfold has_word in Sender;rewrite Sender in K;now injection K) Sd W1 Set1)as(Set2 & Loc2 & Keys2).
assert(W2:forall w,FLOOKUP(globals s2)(strlit "ws")=Some(ValWord w) ->low_spot start w)
by(intros w W;apply W1;rewrite <-W;symmetry;apply Keys2;cbn;tauto).
assert(FeeArg:forall key,eval s2 fee_operand=Some(ValWord key) ->key=fee).
{ assert(Be2:FLOOKUP(globals s2)(strlit "be")=Some(ValWord env))by(rewrite Keys2 by(now left);rewrite Be1;exact Env).
pose proof Set2 as(_ & _ & _ & _ & _ & _ & _ & Held);pose proof(Held _ _ Fee)as Cell.
intros key Eval;destruct(table_field_loaded s2 (strlit "be") 32 _ Eval)as(holder & w & G & _ & Read & Eq).
rewrite Be2 in G;injection G as <-;injection Eq as <-.
unfold gas_cell in Read;rewrite Cell in Read;now injection Read. }
destruct(Pay fee_operand _ s2 s3 _ fee Rs2 Ev2 FeeArg Fd W2 Set2)as(Set3 & _ & _).
pose proof(ready_after_credits start caller bo arr pl rows n bs c raw rdata rn rcap stable sdata sn scap rcs s3 s Mapped ltac:(lia) (proj1 PlLow) Scratch Array Sites Rs3 (proj1 Set3) Path3)
as(Live & hp & _ & V & _).
split;[exact Live|].
exact(vectors_at_loop _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ V).
Qed.
End Qz386e.

Module Qz386f.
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
Import alignment.
Import list.
Import extra.
Import SourceSemantics Parameters.
Import Qz76 Qz3ae Qz44c Qz3 Qz17c Qz450 Qz138d Qz318 Qz32a Qz23 Qz3ad Qz6ad Qz138f Qz876 Qz44a Qz7 Qz41a Qz453 Qz18 Qz2ac Qze1 Qz31e Qz81 Qz88f Qz3ab Qz330 Qz32b Qze3 Qz138e Qz8e8 Qz5 Qz1e Qz44d Qz8e6 Qz890 Qz159 Qz173 Qz8f Qz63 Qz11c6.
Import Qzc0d Qz883 Qz77f Qz4f Qzc08 Qz679 Qz40 Qz88d Qzd3b Qzb00 Qz3b8 Qz4fa Qz2e9 Qz8ea Qz56 Qz55 Qz54 Qze50 Qzc06 Qz184 Qzd4 Qze2d Qz927 Qz44f Qz11c7 Qz625 Qz8e9 Qzc46 Qzc3d Qzc3f Qzc3e Qze2f Qz11c8 Qz3653 Qz1822 Qz1d56.
Import panLang.

Import Qz1ef9.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.
Example state_key_marks:
forallb(excluded_entry state_init_mark key_startup_callees)(functions guestAst)=true /\
forallb(excluded_entry state_init_mark writer_family)(functions guestAst)=true.
Proof. vm_compute;split;reflexivity. Qed.
Theorem evm_key_before_state {F}(s t u:state 64 F)p:
mapped s ->guest_arenas s ->evaluate(evm_start,s)=(None,t) ->
reached after_key_startup t p u ->state_init_mark p=true ->
exists key,sourceBase<=w2n key /\aligned 3 key /\FLOOKUP(globals u)evm_key_name=Some(ValWord key) /\allocated_through(w2n key+128)(globals u).
Proof.
intros M A Run At Mark;destruct(evm_start_global s t M A Run)as(key & hp & B & Al & K & H & Fit).
pose proof(eq_trans(evaluate_code_invariant _ _ _ _ Run)(proj1 M))as Ct.
destruct evm_startup_checks as(_ & Obs & Closed & Safe & Pure & Marks & Writes).
exists key;refine(conj B(conj Al(conj _ _))).
- rewrite(proj2(reached_keeps_key _ _ Closed _ _ _ _ Ct Safe At));exact K.
- refine(runtime_heap_floor after_key_startup t(w2n key+128)Ct _ state_init_mark (proj2 state_key_marks) Marks Writes _ p u At Mark).
+ intros q y args Visit Here;pose proof(excluded_reach _ _ (proj1(proj2(proj2 mpt_scratch_checks))) _ _ _ _ Ct Pure Visit)as No.
destruct q;cbn[calls_here]in Here;try contradiction;destruct Here as[-> _];discriminate No.
+ exists hp;exact(conj H Fit).
Qed.

Lemma state_key_action_before {F} p q(e u:state 64 F)target:
state_init_mark(Seq p q)=false ->code e=guest_table ->excludes_site state_init_mark key_startup_callees p=true ->state_init_mark target=true ->
reached(Seq p q)e target u ->exists mid,evaluate(p,e)=(None,mid) /\reached q mid target u.
Proof.
intros Off C Check Mark Path;destruct(reach_first _ _ _ _ Path)as[(<- & <-)|(body & x & Edge & Tail)];[rewrite Off in Mark;discriminate Mark|].
inversion Edge;subst;[pose proof(excluded_reach _ _ (proj1 state_key_marks) _ _ _ _ C Check Tail)as No;rewrite No in Mark;discriminate Mark|eauto].
Qed.
Lemma state_key_spine_install {F} xs(e u:state 64 F)p:
forallb(fun a=>negb(state_init_mark(Seq a Skip)) && (excludes_site state_init_mark key_startup_callees a && arena_check checkpoint_env a))xs=true ->
mapped e ->guest_arenas e ->state_init_mark p=true ->reached(key_spine xs)e p u ->
exists key,sourceBase<=w2n key /\aligned 3 key /\
FLOOKUP(globals(key_startup_state e(List.app xs [evm_start])))evm_key_name=Some(ValWord key) /\
FLOOKUP(globals u)evm_key_name=Some(ValWord key) /\allocated_through(w2n key+128)(globals u).
Proof.
revert e;induction xs as[|a rest IH];intros e Check M A Mark Path.
- destruct(state_key_action_before evm_start after_key_startup e u p ltac:(vm_compute;reflexivity)(proj1 M)eq_refl Mark Path)as(t & Run & R).
destruct(evm_key_before_state e t u p M A Run R Mark)as(key & B & Al & K & Floor).
exists key;refine(conj B(conj Al(conj _(conj K Floor)))).
unfold key_startup_state;cbn[List.app List.fold_left];rewrite Run;cbn[snd].
destruct evm_startup_checks as(_ & _ & Closed & Safe & _).
rewrite <-(proj2(reached_keeps_key _ _ Closed _ _ _ _ (proj1(mapped_preserved _ _ _ _ Run M)) Safe R));exact K.
- cbn[forallb]in Check;apply andb_true_iff in Check as[H Rest];apply andb_true_iff in H as[Off0 H];apply andb_true_iff in H as[No Good].
assert(Off:state_init_mark(Seq a(key_spine rest))=false)by(apply Bool.negb_true_iff in Off0;exact Off0).
destruct(state_key_action_before a(key_spine rest)e u p Off (proj1 M)No Mark Path)as(mid & Run & R).
destruct(IH mid Rest(mapped_preserved _ _ _ _ Run M)(arena_check_sound checkpoint_env checkpoint_env_sound _ Good e mid None M A Run Logic.I)Mark R)
as(key & B & Al & Init & End & Floor).
exists key;refine(conj B(conj Al(conj _(conj End Floor)))).
unfold key_startup_state;cbn[List.app List.fold_left];rewrite Run;exact Init.
Qed.
Theorem state_init_evm_key {F}(start u:state 64 F)p:
mapped start ->base_addr start=n2w sourceBase ->state_init_mark p=true ->reached Qz1e.entry_call start p u ->
exists key,sourceBase<=w2n key /\aligned 3 key /\FLOOKUP(globals(installed_evm_key_state start))evm_key_name=Some(ValWord key) /\
FLOOKUP(globals u)evm_key_name=Some(ValWord key) /\allocated_through(w2n key+128)(globals u).
Proof.
intros M Base Mark Path;destruct(reach_first _ _ _ _ Path)as[(E & <-)|(q & t & Edge & Tail)];[rewrite <-E in Mark;discriminate Mark|].
inversion Edge;subst.
match goal with E:Qz81.entry_call _ _ _ _ _ _|-_=>destruct E as(vs & Args & Look & Fuel)end.
cbn[extra.OPT_MMAP]in Args;injection Args as <-.
unfold lookup_code in Look;rewrite(proj1 M),entry_declaration in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
set(en:=set_locals FEMPTY(dec_clock start));change(reached(Seq first_initializer(key_spine key_startup_actions))en p u)in Tail.
destruct(state_key_action_before first_initializer _ en u p ltac:(vm_compute;reflexivity)(proj1 M)eq_refl Mark Tail)as(mid & Mem & Rest).
destruct(state_key_spine_install key_startup_actions mid u p ltac:(vm_compute;reflexivity)(mapped_preserved _ _ _ _ Mem M)(first_initializer_arenas en mid M Base Mem)Mark Rest)
as(key & B & Al & Init & K & Floor).
exists key;refine(conj B(conj Al(conj _(conj K Floor)))).
unfold installed_evm_key_state,key_startup_state;fold en;cbn[List.fold_left];rewrite Mem;exact Init.
Qed.

(* The witness world comes after the installed key buffer. *)
Theorem initialized_world_key input ctxt s0 k st w:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start initialized_attempt_tail st ->
FLOOKUP(globals st)(strlit "ws")=Some(ValWord w) ->installed_key_before start w.
Proof.
intros D start Site World.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qz23.declaration_domain _ _ _ D)).
destruct(recover_sole_parent _ _ _ _ _ initialized_tail_parent (proj1 M) Site eq_refl)as(pre & P & Edge).
rewrite initialize_then_tail_shape in Edge;destruct(seq_child_cases _ _ _ _ _ Edge)as[[Bad _]|[_ Returned]].
{ assert(Ne:initialized_attempt_tail<>discard "state_init" state_setup_args)by(vm_compute;discriminate);exfalso;apply Ne;exact Bad. }
destruct(ordinary_call_exit _ _ _ _ _ Returned Logic.I)as(vs & body & ls & sh & v & last & Args & Look & Run & _ & ->).
pose proof(path_code _ _ (proj1 M) _ _ P)as C.
assert(Fn:FLOOKUP guest_table(strlit "state_init")=
Some([(strlit "nodedb",One);(strlit "state_root",One);(strlit "codedb",One)],
(function_body guestFn_state_init,One)))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ C Fn Look)as ->.
assert(At:reached Qz1e.entry_call start(function_body guestFn_state_init)(set_locals ls(dec_clock pre))).
{ eapply reached_child;[eapply reached_child;[exact P|rewrite initialize_then_tail_shape;apply seq_left_run]|].
apply called_run with(rt:=sh);exists vs;split;[exact Args|split;[exact Look|]].
exact(returned_discard_has_clock _ _ _ _ Returned). }
destruct(state_init_witness_cache_at_frontier (set_locals ls(dec_clock pre)) last v
(path_mapped _ _ _ _ M At) (installed_initializer_arenas input ctxt s0 k D _ At) Run)
as(hp & ws & bs & item & Ptr & Bound & Low & Named & Older & Incoming & Own).

pose proof(proj1 Own)as Name;cbn[set_kvar set_globals set_locals globals]in World,Name.
rewrite World in Name;injection Name as <-.
destruct(state_init_evm_key start (set_locals ls(dec_clock pre)) (function_body guestFn_state_init) M (declaration_base _ _ _ D) eq_refl At)
as(key & _ & _ & Key & _ & (hq & Hq & Room)).
unfold heap_ptr_at in Incoming;rewrite Incoming in Hq;injection Hq as <-.
intros kb Kb;rewrite Key in Kb;injection Kb as <-;exact(proj1 Room).
Qed.

Theorem world_low_spot input ctxt s0 k p (x:state 64 HostMemory.HostMemory) w:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
before_cut tail_marker ProofBatch0085.Qz1d56.journal_entry_mark ProofBatch0085.Qz1d56.before_journal_name p=false ->
reached Qz1e.entry_call start p x ->FLOOKUP(globals x)(strlit "ws")=Some(ValWord w) ->Qz36fb.low_spot start w.
Proof.
intros D start Cut At W.
destruct(world_order input ctxt s0 k p x w D Cut At W)as(Sp & _ & (digits & Dg & DgRoom) & nib & Nb & NbRoom).
split;[exact Sp|split;[|split]].
- intros b B;fold start in Nb;rewrite B in Nb;injection Nb as <-;exact NbRoom.
- assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
destruct ProofBatch0085.Qz1d56.journal_entry_checks as(_ & _ & _ & Closed & Good).
destruct(reached_cut _ _ _ Closed _ _ _ _ (proj1 M) Good Cut At)as(q & st & Q & Init & Path).
pose proof(reached_selected tail_marker _ _ _ _ (proj1 M) Init Q)as In;rewrite unique_initialized_tail in In;destruct In as[<-|[]].
rewrite(proj2(reached_keeps_key _ _ (proj1 ws_pointer_after_init) _ _ _ _ (path_code _ _ (proj1 M) _ _ Init) (proj2 ws_pointer_after_init)Path))in W.
exact(initialized_world_key input ctxt s0 k st w D Init W).
- intros d Hd;unfold heap_ptr_at in Hd,Dg;fold start in Dg;rewrite Hd in Dg;injection Dg as <-;exact DgRoom.
Qed.
End Qz386f.

Module Qz3870.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qz111f Qz107e Qz114b Qz114a Qz1180 Qz1390 Qz1391 Qz10e3 Qzd57 Qzc65 Qzc70 Qz383 Qz81 Qz159 Qz4a Qz450 Qz31b Qz5d5 Qz54 Qz8de Qz51 Qz44f Qz18 Qz1e Qz5 Qz3 Qze1 Qz2ac Qz5f7 Qz4f Qz63 Qze78 Qz17c Qz6ac Qzd1f Qz3ab Qzce2 Qzc01 Qzcd7.
Import Qz8f2.
Import Qz118c.
Import Qz2db.
Import Qz319.
Import Qz7c1.
Import Qz5be.
Import Qz2bf8.
Import Qz3856.
Import Qzc54.
Import Qz874.
Open Scope N_scope.

Import Qz670 Qz8c Qzd4 Qz1393 Qz15ef Qz15f0.

Import Qz15f1 Qze6 Qzfed Qz1615 Qz1617 Qzfe6 Qz615.

Import Qz1619 Qzce2 Qzc01 Qzd50.
Import Qz1618 Qzc09 Qzc06 Qzc08 Qz10e1 Qz10e0 Qzd5d Qzd63 Qz6a5 Qzc0c Qz6aa Qz116d Qz107e.
Import Qz161a Qzd60 Qz10e4 Qzed2 Qz1180.
Import Qz1643 Qz161b.
Import Qz2e48 Qz3845 Qz1620 Qz1656 Qz1044.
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
Import Qze1 Qz23 Qz18cb Qz1773 Qzc14 Qz144c Qzc5f Qz144b Qz101e Qz1011 Qzc5b Qz81 Qz31e Qz1010 Qz1 Qz1e Qz18 Qz5 Qz3 Qze3 Qz450 Qz5d5 Qz6f8 Qz8ad Qz4f Qz159 Qz67 Qz18d3.

Import Qz104d Qz32b Qz31f Qz1c3 Qzfdf Qz51 Qz50 Qz8c Qzd4 Qz44f Qz330 Qz44a Qzfda Qz17c Qz4a.
Import Qz18d4 Qz1c2 Qz173 Qzc5a.
Import Qz18e1 Qz18e2 Qz323 Qz2ac Qz18e3 Qz41a Qz38a.
Import Qz64f Qz1443 Qzfe7 Qz600 Qz18dd Qz18d9 Qz1934 Qz3ad Qz3ac Qz3ab Qzfec Qzfea Qz64e.
Import Qz1453 Qz9e Qz18de Qz18df Qze0 Qz54.
Import Qz1454 Qz1938 Qz1939 Qz193a Qzbb3 Qzbb4 Qz1906 Qz18d5 Qz18d7 Qzb5b.
Import Qz144e Qz18b6 Qz770 Qzded Qz74 Qz150.

Import Qz193b Qz193c Qz105c Qz105e Qz1044 Qz1058 Qz710 Qzfeb.

Import Qz193d Qz104c Qzfe9.
Import Qz1947 Qz1946 Qz1128 Qz184 Qz1af.
Import Qz1948 Qz40 Qz2d2 Qz69f.
Import Qz1c Qz64.
Import Qz1949 Qz5f3 Qz1c5 Qz318.
Import Qz4f9.
Import Qz194d Qz2e49 Qz2e48 Qz1371 Qz378.
Import Qz2e4b Qz164d Qz2e4e Qz2e4f Qz1623.
Import Qz2e50 Qz194f Qz2e51 Qz2e4a Qz164b Qzfe6 Qzfc ProtectedGlobal Qz2b5 Qz382 Qz194e Qz194c Qze50 Qz1393.
Import Qz2e52 Qz1043.
Import HostMemory.
Import Qz194a Qz17c.

Import Qz2e57.

Import Qz3675 Qz3676 Qz670 Qzc08 Qz3220 Qzc0d Qz1643 Qz3677 Qz3678 Qz1104 Qz1147 Qz1767 Qz2e4a Qz194b Qz114d.
Import Qzd65 Qz225c Qz182f Qz1839 Qz8b7 Qz1e66 Qz1e67 Qzd52 Qz129e Qz129a Qz37e0 Qz3506 Qz3508 Qz352c Qz3504 Qz1659 Qzdd3 Qz1eae Qze97 Qz129c Qz233a Qz8c5 Qzebc Qz55 Qz385b Qz3857 Qz37e1 Qz1e6b Qz2ef Qz1c6 Qz10d5 Qz186f Qz15b0 Qz385c Qz37e3 Qzbfc Qz679 Qzddd Qz1c58 Qz2409 Qz23b0 Qz22f6 Qz1c74 Qz1321 Qze7 Qze3e Qzf19 Qz203d Qzf0d Qzab5 Qz16da Qz37de Qz385d Qz385f Qz105f Qz3510 Qz3861 Qz3860 Qzf7 Qz3864 Qz3867 ReceiptHistoryRelocationStep Qz32aa ReceiptHistoryCoveredDestroy Qzdf7 Qz16ee Qz220d Qz1379 Qz1c5b Qze99 Qz1c51 Qz12a3 Qz6ad Qz304c Qz21bc Qz1e6f Qzd62 Qz1a9 Qz15af Qz8b8 Qz2f98 Qz304e Qz304f Qz2f97 Qz2e2c Qz2e21 Qz15bf Qz1d2a Qzd2a Qz1631 Qz22e7 Qz229a Qz26ec Qz662 Qz673 Qz22e9 Qz2348 Qz31cb Qz15c3 Qz2d29 Qz1e69 Qzdef Qz16e2 Qz16a Qz2e13 Qz31c8 Qz2347 Qz31c9 Qz2e16 Qz2e17 Qz32c3 Qz33d0 Qz32d8 Qz3869 Qz386b Qz386c Qz3846 Qz3847 Qz3853 Qz3701 Qz3511 Qz1646.
Import alignment.
Import panLang.
Import Qz1069.

Open Scope N_scope.
Import Qz3854 Qz3855 Qz3670 Qz366a Qz3300 Qz161e Qz3673 Qz105a Qz105d Qz2e42 Qz3671 Qz164c Qz1648 Qz1608 Qz160b Qz366f Qz1645 Qz60c Qz479 Qz477 Qz473 Qz4f5 Qz17b Qz386d Qz3505 Qz651.
Import panLang.

Open Scope N_scope.
Import alignment.
Import Qz386e Qz386f Qz281c Qz15ec Qz3513 Qz1655 Qz106c Qz3b3 Qz876 Qz1d56 Qz1822 Qz44c.
Import panLang.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

(* The receipt descriptors stay inside the receipt array, which ends below both vector headers. *)
Theorem descriptor_sites_from_seed (start first site ret:S)out bo arr raw stable rcs:
mapped start ->reached Qz1e.entry_call start invoke_message site ->mapped ret ->
encoded_descriptor_seed start first bo arr ->gas_cell first bo 32=Word rcs ->
(forall pub count,reached Qz1e.entry_call start receipt_alloc pub ->has_word pub(strlit "ntx")count ->
w2n rcs+w2n count*16+16<=w2n raw) ->w2n arr<=w2n stable ->
descriptor_sites (set_var(strlit "out")(ValWord out)(set_locals(locals site)ret)) arr raw stable rcs.
Proof.
intros M Site Mr (pub & count & txs & rcs0 & Pub & Count & (_ & _ & _ & Fields) & _ & _ & End) Cell RawEnd StEnd high u At.
assert(rcs0=rcs).
{ destruct(Fields 32 rcs0 ltac:(cbn;tauto))as(_ & _ & E);unfold gas_cell in E,Cell;rewrite Cell in E;now injection E. }
subst rcs0.
destruct(receipt_store_ordinal high start site ret u out M (proj1 Mr) Site At)as(pub2 & n2 & j & Pub2 & N2 & Id & _ & Lt).
pose proof(unique_receipt_allocation start pub2 pub(proj1 M)Pub2 Pub)as ->.
unfold has_word in N2,Count;rewrite Count in N2;injection N2 as <-.
specialize(RawEnd pub count Pub Count);exists j;split;[exact Id|lia].
Qed.

(* The raw log loop's geometry from the reserved layout at the message's return. *)
Theorem loop_geometry_from_return input ctxt s0 k lower out0 en caller cut b env sender fee bo arr pl rows n bs c raw rdata rn rcap stable sdata sn scap rcs tx log buf dir floor msg fence first packet stop owns held:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
reached Qz1e.entry_call start output_init out0 ->reached output_init out0 tx_body en ->
FLOOKUP(globals en)(strlit "bo")=Some(ValWord bo) ->
reached tx_body en message_continuation caller ->
evaluate(receipt_prefix,caller)=(None,cut) ->lower<=clock cut ->
encoded_descriptor_seed start b bo arr ->gas_cell b bo 32=Word rcs ->
(forall pub count,reached Qz1e.entry_call start receipt_alloc pub ->has_word pub(strlit "ntx")count ->
w2n rcs+w2n count*16+16<=w2n raw) ->w2n arr<=w2n stable ->
settled_order start bo arr pl rows n bs tx log buf floor msg fence first packet stop owns held ->
settled start bo arr pl rows n bs c raw rdata rn rcap stable sdata sn scap rcs tx log buf dir floor msg fence first packet stop owns held caller ->
has_word caller(strlit "sender")sender ->credited bs owns sender ->
FLOOKUP(globals caller)(strlit "be")=Some(ValWord env) ->held(env+n2w 32)%w(Word fee) ->credited bs owns fee ->
loop_geometry start caller bo arr pl rows n bs /\
Qz3677.loop_cache_layout start caller bo arr pl rows n bs.
Proof.
intros D start U P Out Under BoName Msg Run Cut Seed Cell RawEnd StEnd Order Set0 Sender Sd Env Fee Fd.
assert(M0:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
pose proof(reached_trans _ _ _ _ _ _ Out Under)as Root.
pose proof(evaluate_clock _ _ _ _ Run)as Tc.
pose proof(path_clock_bound _ _ _ _ Msg)as Te.
destruct(fee_origin start en caller lower M0 Root Msg ltac:(lia))as(site & ls & ret & val & Site & TimeS & Enter & Body & TimeR & Eq).
pose proof(reached_trans _ _ _ _ _ _ Root Site)as RootS.
assert(Re:reached Qz1e.entry_call start message_wrapper(set_locals ls(dec_clock site)))by(eapply reached_child;[exact RootS|eapply bound_run;exact Enter]).
pose proof(path_mapped _ _ _ _ M0 Re)as Me.
destruct(message_buffer_allocated _ ret val (proj1 Me) Body)as(out & -> & _).
pose proof(returned_receipt_sponge start _ ret out M0 (declaration_base _ _ _ D) Re Body)as(_ & Scratch).
assert(Mr:mapped ret)by(destruct(evaluate_invariants _ _ _ _ Body)as(Dv & _ & _ & _ & _ & _ & Cv & _);split;[rewrite Cv;exact(proj1 Me)|rewrite Dv;exact(proj2 Me)]).
assert(Array:w2n bo+88<=w2n rcs).
{ destruct Seed as(pub & count & txs & rcs0 & _ & _ & (_ & _ & _ & Fields) & A1 & A2 & _).
destruct(Fields 32 rcs0 ltac:(cbn;tauto))as(_ & _ & E);unfold gas_cell in E,Cell;rewrite Cell in E;injection E as <-;lia. }
refine(loop_geometry_from_settled input ctxt s0 k lower out0 en caller cut env sender fee bo arr pl rows n bs c raw rdata rn rcap stable sdata sn scap rcs tx log buf dir floor msg fence first packet stop owns held
D U P Out Under _ BoName Msg Run Cut _ _ Array _ Order Set0 Sender Sd Env Fee Fd).
- lia.
- intros w W;refine(world_low_spot input ctxt s0 k message_continuation caller w D _ (reached_trans _ _ _ _ _ _ Root Msg) W);vm_compute;reflexivity.
- rewrite Eq;exact Scratch.
- rewrite Eq;exact(descriptor_sites_from_seed start b site ret out bo arr raw stable rcs M0 RootS Mr Seed Cell RawEnd StEnd).
Qed.
End Qz3870.

Module Qz3871.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz22e9 Qzd4 Qz3 Qz4e8 Qz2b5 Qze11 Qz1 Qze48 Qz450 Qzd62 Qze50 Qz15bc Qz8b1 Qz23 Qz170b Qz18 Qz1da Qz36d Qz8af Qz1e0b Qz2ac Qz5d5 Qz3d2 Qze01 Qze45 Qz36e Qz139d Qz139b Qzd78 Qz81 Qz8b8 Qz54 Qz55 Qz3323 Qz3327 Qz2347 Qz1dc7 Qz15bf Qz15c3 Qz1dc0 Qz170e Qz16af Qz1d2a Qz1dc1 Qz3b4 Qze3 Qzf0d Qz1dc5 Qz5 Qz1e Qz899 Qz159 Qzddd Qz1c7 Qz22e7.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Definition payment_link_writers {F}(start:state 64 F) lower bo arr pl rows n bs ws msg tx log buf dir floor fence first (base:word 64->N->Prop) :=
forall after last frame packet stop,
let owns:=add_interval base packet stop in
let registered:=fun s=>runtime_tables_owning s bs tx msg fence first owns /\
runtime_registered_packet s bs pl rows n bo arr tx log buf ws dir floor packet(w2n stop-w2n packet) in
let scan:=fun s=>registered_scan_tables s bs pl rows n bo arr tx log buf ws dir floor packet(w2n stop-w2n packet)msg fence first owns /\index_message_separation s msg in
wrapper_packet_origin start lower process_child_tail after msg packet ->
reached Qz1e.entry_call start process_child_tail after ->
evaluate(process_child_tail,after)=(Some(panSem.Return(ValWord frame)),last) ->lower<=clock last ->
(exists rec,FLOOKUP(globals after)(strlit "cur_cont")=Some(ValWord rec) /\scratchStart<=w2n rec /\w2n rec+24<dimword 64) ->
has_word after(strlit "child")frame ->has_word after(strlit "msg")msg ->
opened_child_layout after frame ->captured_frame_packet after frame ->gas_cell after frame 112=panSem.Word msg ->
message_warm_handle after frame msg ->w2n msg+176<=w2n packet ->w2n packet+96<=w2n stop ->registered after ->
payment_child_context after bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns ->
forall p en r z,
(preparation_or_driver_writer after p en frame r \/p=prep_handler /\~snapshot_matches en /\active_child en frame /\has_word en(strlit "msg")msg /\scan en /\
~(exists te,gas_cell after msg 8=Word te /\gas_cell after te 152=Word(n2w 0)) /\r=Some(panSem.Return(ValWord frame))) ->
reached process_child_tail after p en ->evaluate(p,en)=(r,z) ->lower<=clock z ->
registered en ->registered z ->caller_table_links en ->caller_table_links z.

Theorem payment_tail_steps input ctxt s0 k lower bo arr pl rows n bs ws msg tx log buf dir floor fence first base watch:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
base fence(w2n first-w2n fence) ->
ordinary_child_writers_for start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first base watch ->
payment_link_writers start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first base ->
payment_open_tail start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first base.
Proof.
intros D start U P Slab Writers Sites after last frame packet stop owns registered Origin Root Run Cut Cur Child Named Layout Saved Link Handle Room Span Init ContextA Final Links.
specialize(Sites after last frame packet stop Origin Root Run Cut Cur Child Named Layout Saved Link Handle Room Span Init ContextA).
destruct ContextA as(Scan & Pl & Bo & ArrTx & Recipient & FreeHead).
specialize(Writers after last frame packet stop Origin Root Run Cut Cur Child Named Layout Saved Link Handle Room Span Scan Pl Bo ArrTx Recipient FreeHead Init).
set(Good:=fun s=>registered s /\caller_table_links s).
assert(Initial:Good after)by exact(conj Init Links).
assert(Owned:owns packet(w2n stop-w2n packet))by(right;auto).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M Root)as Ma.
destruct(raised_transaction_cut _ _ _ U P)as(U' & P').
assert(Exit:forall s t,state_frame t=state_frame s ->Good s ->Good t).
{ intros s t Fm [Reg W];split;[exact(registered_message_frame s t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Fm Reg)|].
exact(caller_table_links_frame s t Fm W). }
assert(Heap:forall s t h,registered s ->table_heap_frame s t h h ->caller_table_links s ->caller_table_links t).
{ intros s t h (Tables & _) [H T A S B G Dom Byte Keep].
pose proof Tables as(hp & os & fs & ws0 & Ptr & _ & _ & _ & _ & _ & Low & High & _).
unfold heap_ptr_at in Ptr,H;rewrite H in Ptr;injection Ptr as <-.
refine(payment_links_packet s t bs tx msg fence first h h owns h 0 Tables H T
(N.le_refl _) ltac:(lia) (or_intror eq_refl) B G Dom Byte _).
intros x Bound _;exact(Keep x Bound). }
assert(Move:forall s t,mapped s ->memory_globals t=memory_globals s ->memaddrs t=memaddrs s ->be t=be s ->Good s ->Good t).
{ intros s t Ms Eq Dom Byte ((Group & Cat) & W).
pose proof(f_equal fst Eq:memory t=memory s)as Mem;pose proof(f_equal snd Eq:globals t=globals s)as Gl.
pose proof Group as(hp & old & fresh & warm & Ptr & Align & High & _).
assert(Fr:table_heap_frame s t hp hp).
{ constructor;[exact Ptr|unfold heap_ptr_at;now rewrite Gl|exact Align|exact(conj(N.le_refl _)High)|now rewrite Gl|now rewrite Gl|exact Dom|exact Byte|intros a Bound;now rewrite Mem]. }
split;[refine(registered_table_heap_frame s t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp hp Ms
(conj Group Cat) Owned Room Fr _ _);now rewrite Gl|exact(Heap s t hp (conj Group Cat) Fr W)]. }
assert(Prepared:forall post,reached process_child_tail after prepared post ->evaluate(prepared,post)=(Some(panSem.Return(ValWord frame)),last) ->
active_child post frame ->Good post ->caller_table_links last).
{ intros post To Ev Active (Reg & W).
destruct(registered_prepared_driver input ctxt s0 k lower post last frame bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet _
D U' P' (reached_trans _ _ _ _ _ _ Root To) Cut Active Reg Owned Room Ev)
as(launch & en & mid & rv & head & finish & out & Visit & Entry & In & InitRun & Head & Fh & Drive & T & Fend & (h & HF & Cells) & RegEn & Older & MessageLink & Geometry & Quiet).
pose proof(reached_trans _ _ _ _ _ _ To Visit)as ToLaunch.
assert(L:caller_table_links en)by exact(caller_table_links_frame launch en In (Heap post launch h Reg HF W)).
assert(Time:lower<=clock mid).
{ pose proof(reached_return_time _ _ _ _ (reached_trans _ _ _ _ _ _ ToLaunch Entry))as A.
rewrite Run,InitRun in A;cbn[snd]in A;lia. }
assert(Gmid:Good mid).
{ destruct(classic(quiet_system_message en frame))as[Silent|ActiveStart].
- destruct Geometry as(EvEn & Fr & Empty & rec & Name & Low & Gap).
pose proof(path_mapped _ _ _ _ Ma (reached_trans _ _ _ _ _ _ ToLaunch Entry))as Me.
pose proof(proj1 RegEn)as(hp & os & fs & ws0 & Ptr & Align & High & _).
destruct(quiet_start_heap_frame en mid frame rec rv hp startup_catalog_keys handler_catalog_keys ltac:(cbn;tauto)
Me Empty EvEn Name Fr Low Gap Silent Ptr Align High InitRun)as(Framed & K).
split;[|exact(Heap en mid hp RegEn Framed L)].
refine(registered_table_heap_frame en mid _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp hp Me RegEn Owned Room Framed _ _);
apply K;cbn;tauto.
- pose proof(reached_trans _ _ _ _ _ _ ToLaunch Entry)as Start.
assert(K:preparation_or_driver_writer after (function_body guestFn_frame_start) en frame (Some(panSem.Return rv))).
{ right;split;[right;auto|eexists;reflexivity]. }
pose proof(proj1(proj1(Writers _ _ _ _ (or_introl K) Start InitRun Time RegEn)))as R.
split;[exact R|exact(Sites _ en _ mid (or_introl K)
Start InitRun Time RegEn R L)]. }
destruct Gmid as(Rm & Lm).
apply(caller_table_links_frame finish last Fend).
exact(Sites driver head (Some(panSem.Return out)) finish (or_introl(or_intror(conj (or_introl eq_refl)(ex_intro _ out eq_refl))))
(reached_trans _ _ _ _ _ _ ToLaunch Head) Drive T
(registered_message_frame mid head _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Fh Rm)
(registered_message_frame last finish _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (eq_sym Fend) Final)
(caller_table_links_frame mid head Fh Lm)). }
pose proof(proj1(proj2 Layout))as Active.
destruct(saved_child_preparation_path after last (ValWord frame)msg(proj1 Ma) Named Run)as[Skip|(raised & depth & finish & v & Prep & To & Eq & Body & Result)].
- destruct Skip as(post & At & Same & Normal).
apply(Prepared post At Normal).
+ unfold active_child;rewrite(f_equal snd Same:globals post=globals after);exact Active.
+ exact(Move after post Ma Same (reached_domain _ _ _ _ At)(Qze50.reached_byte_order _ _ _ _ At) Initial).
- pose proof(reached_trans _ _ _ _ _ _ Prep To)as Depth.
pose proof(path_mapped _ _ _ _ Ma Depth)as Md.
pose proof(reached_domain _ _ _ _ Depth)as Dom;pose proof(Qze50.reached_byte_order _ _ _ _ Depth)as Byte.
assert(Gd:Good depth)by(exact(Move after depth Ma Eq Dom Byte Initial)).
pose proof(reached_return_time _ _ _ _ Depth)as T;rewrite Run,Body in T;cbn[snd]in T.
assert(K:preparation_or_driver_writer after depth_prepare depth frame (preparation_outcome raised v))by(left;split;[reflexivity|split;[exact Eq|exists raised,v;reflexivity]]).
pose proof(proj1(proj1(Writers _ _ _ _ (or_introl K) Depth Body ltac:(lia) (proj1 Gd))))as R.
pose proof(conj R (Sites _ depth _ finish (or_introl K)
Depth Body ltac:(lia) (proj1 Gd) R (proj2 Gd)))as Gf.
destruct raised.
+ destruct Result as(handler & done & Entry & Same & Handler & End & Msg & SavedBank & Snap).
destruct(Exit finish handler Same Gf)as(RegH & WordsH).
pose proof(reached_return_time _ _ _ _ Entry)as A;rewrite Run,Handler in A;cbn[snd]in A.
assert(N:has_word handler(strlit "msg")msg)by(unfold has_word;rewrite Msg;exact Named).
assert(Live:active_child handler frame).
{ unfold active_child;rewrite(f_equal (@globals _ _) Same:globals handler=globals finish).
rewrite(full_globals_sound _ _ (@checked_keys_sound _ _) _ (proj1 depth_frame_keys) depth finish _ (proj1 Md) Body).
rewrite(f_equal snd Eq:globals depth=globals after);exact(proj1(proj2 Layout)). }
apply(caller_table_links_frame done last End).
destruct(classic(snapshot_matches handler))as[Match|No].
{ refine(payment_matched_handler start handler done lower frame msg _ bs tx fence first owns
M (declaration_base _ _ _ D) U' P' (reached_trans _ _ _ _ _ _ Root Entry) _
(proj1 Layout) Live N Match Handler (or_introl Slab) (proj1 RegH) WordsH).
pose proof(evaluate_clock _ _ _ _ Handler);lia. }
assert(Auth:~(exists te,gas_cell after msg 8=Word te /\gas_cell after te 152=Word(n2w 0))).
{ intros(te & Env & Zero);apply No,Snap.
pose proof(f_equal fst Eq:memory depth=memory after)as Mem.
pose proof(f_equal snd Eq:globals depth=globals after)as Gl.
pose proof(proj1 Layout)as Rec.
assert(Cells:handler_frame_cells frame)by(apply constructor_cells;rewrite <-(proj2 Md);apply(scalar_frame_access depth frame _ Md Rec);[lia|reflexivity|lia|reflexivity]).
pose proof(proj1 Init)as(h & os & fs & ws0 & Ptr & Al & Max & _ & _ & _ & Fit & EndHeap & _).
change(w2n h<=scratchStart)in Max.
rewrite <-Gl;refine(empty_depth_keeps_journal depth finish frame msg te _ Md _ Rec Cells _ ltac:(lia) _ _ Body _);
[rewrite Gl;exact(proj1(proj2 Layout))|unfold gas_cell;now rewrite Mem|unfold gas_cell;now rewrite Mem|unfold gas_cell;now rewrite Mem|reflexivity]. }
assert(SlabOwned:owns fence(w2n first-w2n fence))by(left;exact Slab).
pose proof(registered_scan_same_data after depth _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Ma
(f_equal fst Eq)(f_equal snd Eq) Dom Byte SlabOwned Scan)as Sd.
pose proof(proj2(Writers _ _ _ _ (or_introl K) Depth Body ltac:(lia)(proj1 Gd))
eq_refl (ex_intro _ v eq_refl) Sd)as Sf.
pose proof(registered_scan_same_data finish handler _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
(mapped_preserved _ _ _ _ Body Md) (f_equal (@memory _ _) Same) (f_equal (@globals _ _) Same)
(f_equal (@memaddrs _ _) Same) (f_equal (@be _ _) Same) SlabOwned Sf)as Sh.
exact(Sites _ handler _ done (or_intror(conj eq_refl(conj No(conj Live(conj N(conj Sh(conj Auth eq_refl)))))))
Entry Handler ltac:(lia) RegH (registered_message_frame last done _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (eq_sym End) Final) WordsH).
+ destruct Result as(post & At & Same & Normal).
apply(Prepared post At Normal).
* unfold active_child;rewrite(f_equal snd Same:globals post=globals finish).
rewrite(full_globals_sound _ _ (@checked_keys_sound _ _) _ (proj1 depth_frame_keys) depth finish _ (proj1 Md) Body).
rewrite(f_equal snd Eq:globals depth=globals after);exact Active.
* destruct(evaluate_invariants _ _ _ _ Body)as(Df & _ & Bf & _).
apply(Move finish post (mapped_preserved _ _ _ _ Body Md) Same);[rewrite Df,Dom;exact(reached_domain _ _ _ _ At)|
rewrite Bf,Byte;exact(Qze50.reached_byte_order _ _ _ _ At)|exact Gf].
Qed.
End Qz3871.

Module Qz3872.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qzd4 Qze11 Qz1 Qzd62 Qz15bc Qz8b1 Qz170b Qz36d Qz8af Qz1e0b Qze01 Qze45 Qz81 Qz3327 Qz3871 Qz1dc7 Qz16af Qz1d2a Qz3b4 Qzf0d Qz5 Qz1e Qz899 Qz22e7.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Definition payment_joint_writers {F}(start:state 64 F) lower bo arr pl rows n bs ws msg tx log buf dir floor fence first (base:word 64->N->Prop)(watch:word 64->Prop) :=
forall after last frame packet stop,
let owns:=add_interval base packet stop in
let registered:=fun s=>runtime_tables_owning s bs tx msg fence first owns /\
runtime_registered_packet s bs pl rows n bo arr tx log buf ws dir floor packet(w2n stop-w2n packet) in
let scan:=fun s=>registered_scan_tables s bs pl rows n bo arr tx log buf ws dir floor packet(w2n stop-w2n packet)msg fence first owns /\index_message_separation s msg in
wrapper_packet_origin start lower process_child_tail after msg packet ->
reached Qz1e.entry_call start process_child_tail after ->
evaluate(process_child_tail,after)=(Some(panSem.Return(ValWord frame)),last) ->lower<=clock last ->
(exists rec,FLOOKUP(globals after)(strlit "cur_cont")=Some(ValWord rec) /\scratchStart<=w2n rec /\w2n rec+24<dimword 64) ->
has_word after(strlit "child")frame ->has_word after(strlit "msg")msg ->
opened_child_layout after frame ->captured_frame_packet after frame ->gas_cell after frame 112=panSem.Word msg ->
message_warm_handle after frame msg ->w2n msg+176<=w2n packet ->w2n packet+96<=w2n stop ->registered after ->
payment_child_context after bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns ->
forall p en r z,
(preparation_or_driver_writer after p en frame r \/p=prep_handler /\~snapshot_matches en /\active_child en frame /\has_word en(strlit "msg")msg /\scan en /\
~(exists te,gas_cell after msg 8=Word te /\gas_cell after te 152=Word(n2w 0)) /\r=Some(panSem.Return(ValWord frame))) ->
reached process_child_tail after p en ->evaluate(p,en)=(r,z) ->lower<=clock z ->
registered en ->
(registered z /\forall a,watch a ->memory z a=memory en a) /\
(p=depth_prepare ->(exists v,r=preparation_outcome true v) ->scan en ->scan z) /\
(caller_table_links en ->caller_table_links z).

Theorem payment_writer_views {F}(start:state 64 F) lower bo arr pl rows n bs ws msg tx log buf dir floor fence first base watch:
payment_joint_writers start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first base watch ->
ordinary_child_writers_for start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first base watch /\
payment_link_writers start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first base.
Proof.
intros Joint;split.
- unfold ordinary_child_writers_for, ordinary_child_writer_at;cbv zeta;intros after last frame packet stop Origin Root Run Cut Cur Child Named Layout Saved Link Handle
Room Span Scan Pl Bo ArrTx Recipient FreeHead Init p en r z Kind To Ev Time Reg.
destruct(Joint after last frame packet stop Origin Root Run Cut Cur Child Named Layout Saved Link Handle Room Span Init
(conj Scan(conj Pl(conj Bo(conj ArrTx(conj Recipient FreeHead))))) p en r z Kind To Ev Time Reg)
as(Returned & Raise & _).
exact(conj Returned Raise).
- unfold payment_link_writers;cbv zeta;intros after last frame packet stop Origin Root Run Cut Cur Child Named Layout Saved Link Handle
Room Span Init ContextA p en r z Kind To Ev Time Reg _.
exact(proj2(proj2(Joint after last frame packet stop Origin Root Run Cut Cur Child Named Layout Saved Link Handle
Room Span Init ContextA p en r z Kind To Ev Time Reg))).
Qed.
End Qz3872.

Module Qz3873.
Import Qz304c.
Import panLang.
Import string.
Import mlstring.
Import Base Classical.
Import words.
Import panSem.
Import Ast.
Import Qzd65 Qz8b7 Qz3 Qz1 Qz2e03 Qzd62 Qz44f Qz15bc Qz5d5 Qz673 Qz81 Qz3217 Qz304e Qz1d2a Qzf0d Qz5 Qz1e Qz1631 Qz22e7.
Import Qz304f Qz18 Qz23 Qz2ac.
Import Qz1e14 Qz17ea Qzcee Qzd14 Qz17e9 Qze3 Qz31e Qze1 Qz4a Qzd4 Qz1e62 Qz15bf Qz670 Qz159.
Import Qz3610 Qz2e04 Qz1e6f Qz308e.
Open Scope N_scope.

Import SourceSemantics.
Import panProps.

Local Opaque evaluate guest_table guestAst.

Section Creation.
Context {F:Type}.
Variables (start:state 64 F) (lower:N) (bo arr pl rows n bs ws:word 64).
Definition payment_creation_steps msg tx log buf dir floor fence first (base:word 64->N->Prop)(watch:word 64->Prop)(bridge:state 64 F->word 64->word 64->Prop):=forall en mid val packet stop,
let child:=function_body guestFn_process_create_message in
let owns:=add_interval base packet stop in
let registered:=fun s=>runtime_tables_owning s bs tx msg fence first owns /\
runtime_registered_packet s bs pl rows n bo arr tx log buf ws dir floor packet(w2n stop-w2n packet) in
has_word en(strlit "msg")msg ->bridge en packet stop ->sender_aligned en msg base ->
wrapper_packet_origin start lower child en msg packet ->reached Qz1e.entry_call start child en ->evaluate(child,en)=(Some(panSem.Return val),mid) ->
lower<=clock mid ->w2n msg+176<=w2n packet ->w2n packet+96<=w2n stop ->
(forall a,watch a ->w2n a+8<=w2n packet) ->
registered en ->registered mid -> caller_table_links en ->
payment_bag en bs pl rows n bo arr tx log buf msg fence first ->caller_table_links mid.
End Creation.

Theorem payment_eligibility input ctxt s0 k lower bo arr pl rows n bs ws msg tx log buf dir floor fence first (base:word 64->N->Prop) watch (seed:state 64 HostMemory.HostMemory->word 64->word 64->Prop) bridge:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
input_nibble_order start pl ->w2n sponge_frontier<=w2n pl ->w2n pl<=w2n bs ->
w2n pl<=floor ->w2n pl<=w2n arr+128 ->
(forall b len,message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->base b len) ->
(forall en packet stop,seed en packet stop ->creation_deploy_operand en bs tx msg fence first(add_interval base packet stop) /\creation_journal_names en log /\creation_placement en msg) ->
payment_creation_steps start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first base watch bridge ->
payment_creation_children start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first base watch seed bridge.
Proof.
intros D start U P Nib Sponge Pl Floor Arr Included Seed Steps en mid child val packet stop owns registered
Kind Origin Root Run Time Room Fit Before Init Final Links Al Bag.
destruct Kind as[(-> & Entry)|(-> & Named & Bridge)].
- destruct(Seed en packet stop Entry)as(OperandSeed & Journal & Placement).
pose proof OperandSeed as((key & extra & Addr & Gr & Operand) & _).
set(wide:=fun b len=>owns b len \/extra b len).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
assert(Protect:forall b len,message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->wide b len)
by(intros b len R;left;left;exact(Included _ _ R)).
pose proof Gr as(h0 & os0 & fs0 & ws0 & Ptr0 & _ & _ & Bt & Tf & Fm & Mf & _).
set(a:=(msg+n2w 16)%w).
assert(Offset:w2n a=w2n msg+16)by(unfold a;apply frame_slot_offset;pose proof(w2n_lt packet);lia).
assert(Sub:forall x len,add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop x len ->wide x len)
by(intros x len [R|R];left;[left;now apply Included|now right]).
assert(Out:caller_table_links mid /\registered_heap mid bs pl rows n bo arr tx log buf ws dir floor msg fence first wide packet(w2n stop-w2n packet) /\
forall q,q=a ->memory mid q=memory en q).
{ refine(payment_observed_links _ (or_introl eq_refl) input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop wide en mid val
(fun q=>q=a) D U P Nib Sponge Pl Floor Arr (wrapper_under_output input ctxt s0 k lower _ _ _ _ D Origin) Root Run Time Room Sub ltac:(intros q ->;lia) _
(payment_deploy_setters _ (or_introl eq_refl) en lower bs tx msg fence first wide key (path_mapped _ _ _ _ M Root)
ltac:(apply Protect;left;left;left;auto) ltac:(apply Protect;left;right;auto) Addr Operand) (conj Gr (proj2 Init)) Links).
split.
- refine(creation_read_setters _ en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop wide
(fun q=>q=a) (or_introl eq_refl) (path_mapped _ _ _ _ M Root) Sub _ (ex_intro _ key(conj Addr Operand))).
intros q ->;exists fence,(w2n first-w2n fence);split;[apply Protect;right;auto|unfold contained_word;lia].
- intros body x z v Kind At Ev Cut Reg.
pose proof(reached_trans _ _ _ _ _ _ Root At)as To.
destruct(wrapper_path_nibble input ctxt s0 k lower _ en msg packet body x pl D Origin At Nib)as(nib & Bound & Gap).
pose proof(path_code _ _ (proj1 M) _ _ To)as C.
split.
+ exact(account_witness_mode false body input ctxt s0 k x z lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet _ nib v wide
Kind ltac:(left;left;apply Included;left;left;right;right;right;right;right;auto) D To Bound ltac:(lia) ltac:(lia) ltac:(lia) U P Reg Ev Cut).
+ destruct(proj1 Reg)as(h & old & fresh & warm & Ptr & Align & Max & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Fits).
intros q ->;pose proof(Fits packet (w2n stop-w2n packet)(or_introl(or_intror(conj eq_refl eq_refl)))).
destruct Kind as[->| ->].
* apply(witness_word_kept x z a v C);[|exact Ev].
apply(initialized_witness_word input ctxt s0 k x z h nib a lower v D To Ptr Max ltac:(lia) Bound);try assumption;lia.
* apply(witness_word_kept_sr x z a v C);[|exact Ev].
apply(initialized_witness_word_sr input ctxt s0 k x z h nib a lower v D To Ptr Max ltac:(lia) Bound);try assumption;lia.
}
split;[exact(proj1 Out)|intro E;split;[exact(sender_aligned_keep en mid msg base (proj2(proj2 Out)a eq_refl) Al)|]].
destruct Bag as(world & kb & X & Old);exists world,kb,X.
exact(root_deploy_bundle input ctxt s0 k lower en mid val bs pl rows n bo arr tx log buf msg fence first world kb packet owns X
D Origin U P Run Time ltac:(lia) Links Journal OperandSeed Placement Old).
- split;[exact(Steps en mid val packet stop Named Bridge Al Origin Root Run Time Room Fit Before Init Final Links Bag)|intro E;discriminate E].
Qed.
End Qz3873.

Module Qz3874.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz22e9 Qz8b7 Qz3 Qz1e6f Qz16f5 Qz167d Qz473 Qz18 Qz3b5 Qz2ac Qz123e Qz31e Qz81 Qz2485 Qz15bf Qz5 Qz173 Qzf41 Qz22e7.
Import Qz184b.
Open Scope N_scope.

Import alignment.
Section Writers.
Context {F:Type}(entry:state 64 F)(lower:N)
(bs pl rows count bo arr tx log buf ws dir:word 64)(floor:N)(msg fence first packet stop:word 64)
(owns:word 64->N->Prop).
Let bytes:=w2n stop-w2n packet.
Local Abbreviation reg s extra:=(registered_heap s bs pl rows count bo arr tx log buf ws dir floor msg fence first extra packet bytes).

Local Abbreviation undo:=(function_body guestFn_state_restore).
Definition payment_live_sites:=forall q args s ls rt rv z,
reached creation_body entry q s ->calls_here q(strlit "state_restore")args ->
Qz81.entry_call s(strlit "state_restore")args undo ls rt ->
let call:=set_locals ls(dec_clock s)in evaluate(undo,call)=(Some(panSem.Return rv),z) ->lower<=clock z ->
reg call owns ->caller_table_links call ->FLOOKUP(locals call)(strlit "snap")<>FLOOKUP(globals call)(strlit "journal_n") ->
exists address,rollback_live call bs pl rows count bo arr tx first log(n2w 0)address (BuilderKeyBuffer buf) msg fence first.
Theorem payment_live_step:mapped entry ->creation_journal_bounds bs tx log bo arr floor ->
payment_live_sites ->
forall q args s body ls rt r z,reached creation_body entry q s ->calls_here q(strlit "state_restore")args ->
Qz81.entry_call s(strlit "state_restore")args body ls rt ->
let call:=set_locals ls(dec_clock s)in evaluate(body,call)=(r,z) ->finish_or_error r ->lower<=clock z ->
reg call owns ->caller_table_links call ->caller_table_links z /\epilogue_protected call z.
Proof.
intros M Bounds Live.
intros q args s body ls rt r z At Here Enter call Ev Flow Time R Links.
pose proof(path_mapped _ _ _ _ M At)as Ms.
assert(Fn:FLOOKUP guest_table(strlit "state_restore")=Some([(strlit "snap",One)],(undo,One)))by(vm_compute;reflexivity).
destruct(quiet_call_finishes_as_return s z _ _ _ _ _ _ (proj1 Ms) restore_quiet Enter Ev Flow)as(rv & ->).
pose proof Enter as(vs & Args & Lookup & Tick).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 Ms) Fn Lookup)as ->.
destruct(classical_dec(FLOOKUP(locals call)(strlit "snap")=FLOOKUP(globals call)(strlit "journal_n")))as[Eq|Ne].
- pose proof(unchanged_restore call z rv Eq Ev)as ->.
exact(conj(caller_table_links_frame call (empty_locals call) eq_refl Links)(epilogue_frame _ _ eq_refl)).
- destruct(Live q args s ls rt rv z At Here Enter Ev Time R Links Ne)as(address & Seed).
exact(payment_restore_live call z bs pl rows count bo arr tx log buf address msg fence first floor rv Ms Links Bounds Seed Ev).
Qed.
End Writers.
End Qz3874.

Module Qz3875.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.

Import Qz1f3e Qz1ef9 Qz26ec Qz3 Qz17c Qz32a Qz23 Qz876 Qz18 Qz2ac Qze1 Qz1d56 Qz81 Qz11c8 Qz308e Qze3 Qz5 Qz1e Qz18a1.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

(* No caller packet is suspended before the first iteration. Drop the
   extra ownership while retaining all internal cache separation. *)
Lemma startup_forget {F}(s:state 64 F)bs pl rows n bo arr tx log buf msg fence first ws kb X:
store_bundle s bs pl rows n bo arr tx log buf msg fence first ws kb X ->
store_bundle s bs pl rows n bo arr tx log buf msg fence first ws kb (fun _ _=>False).
Proof.
intros(R & item & address & L & Place & Gap & J & _ & Rows & Sep).
split;[exact(runtime_subset s bs tx msg fence first _ X R (fun _ _ E=>False_rect _ E))|].
exists item,address,L;refine(conj Place(conj Gap(conj J(conj _ (conj Rows _))))).
- intros b len E;contradiction.
- intros q I b len c k [E|Cell] Seg;[contradiction|exact(Sep q I b len c k (or_intror Cell) Seg)].
Qed.

Lemma startup_workspace input ctxt s0 k s t ret bs pl rows n bo arr tx log buf msg fence first ws kb X:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start (function_body guestFn_frame_start)s ->
evaluate(function_body guestFn_frame_start,s)=(Some(panSem.Return ret),t) ->
store_bundle s bs pl rows n bo arr tx log buf msg fence first ws kb X ->
witness_cache_after_workspaces start ws.
Proof.
intros D start Root Run (_ & item & address & L & (_ & (hp & _ & _ & _ & _ & (Ws & _)) & _) & _).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
destruct(frame_start_bound_result s t ret (proj1(path_mapped _ _ _ _ M Root)) Run)
as(en & z & before & last & Entry & C0 & At & _).
pose proof(reached_trans _ _ _ _ _ _ Root At)as Pro.
destruct ProofBatch0085.Qz1d56.journal_entry_checks as(_ & _ & _ & Closed & Good).
destruct(reached_cut _ _ _ Closed _ _ _ _ (proj1 M) Good Qz1f3e.prologue_requires_initialization Pro)as(q & st & Q & Init & Path).
pose proof(reached_selected tail_marker _ _ _ _ (proj1 M) Init Q)as In;rewrite unique_initialized_tail in In;destruct In as[<-|[]].
pose proof(path_code _ _ (proj1 M) _ _ Init)as C.
assert(Name:FLOOKUP(globals en)(strlit "ws")=Some(ValWord ws))
by(rewrite(f_equal globals Entry:globals en=globals s);exact Ws).
rewrite(proj2(reached_keeps_key _ _ (proj1 ws_pointer_after_init) _ st _ en C (proj2 ws_pointer_after_init) Path))in Name.
destruct(initialized_attempt_witness_cache input ctxt s0 k st D Init)
as(h & other & block & row & _ & _ & _ & _ & _ & Work & (Other & _) & _).
rewrite Name in Other;injection Other as <-;exact Work.
Qed.
End Qz3875.

Module Qz3876.
Import Base Classical.
Import words.
Import panSem.
Import Qzd65 Qz26ec Qz229a Qzd4 Qz3051 Qz2fd9 Qz2fa9 Qze97 Qzf0d Qz12ab Qz233a Qz8f2 Qz22e7.
Open Scope N_scope.

Lemma creation_transfer_inputs {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first owns:
runtime_tables_owning s bs tx msg fence first owns ->
(forall b len,message_table_regions bs pl rows n bo arr tx log builder fence first b len ->owns b len) ->
w2n(block_key_address bs)+59<=w2n tx ->caller_table_links s ->
creation_payment_fields s msg fence owns ->
indexed_transfer_tables s bs pl rows n bo arr tx log builder msg fence first /\
exists sender recipient,gas_cell s msg 16=Word sender /\gas_cell s msg 32=Word recipient /\
reserved_address_key s bs tx msg fence first sender /\reserved_address_key s bs tx msg fence first recipient.
Proof.
intros R Sub Gap Links (_ & _ & (dst & To & Query) & Place & src & FromCell & _ & Align & Owned).
split.
- pose proof R as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bs & Ts & _).
destruct(Links bs tx Bs Ts)as(Fields & Rows & _).
pose proof(receipt_lookup_indexes s bs pl rows n bo arr tx log builder msg fence first
(runtime_subset s bs tx msg fence first _ owns R Sub) Links Gap)as Ix.
exact(conj(proj1 Ix)(conj(proj2(proj2 Ix))(conj Fields Rows))).
- exists src,dst;refine(conj FromCell(conj To(conj (conj Align(ex_intro _ owns(conj R Owned))) _))).
destruct(Place dst To)as(Al & Low).
destruct(owned_created_key s bs tx msg fence first owns dst R Al Low Query)as(A & _ & Held).
exact(conj A Held).
Qed.
End Qz3876.

Module Qz3877.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import lemmas.
Import panLang.
Import alignment.
Import SourceSemantics Parameters.
Import asm.
Import HostMemory.
Import Qz26ba Qz17c Qz2b5 Qz3c8 Qzd52 Qz3 Qz1ba Qz18 ProtectedGlobal Qz55 Qz3309 Qz308e Qz30b5 Qz30ce Qz5 Qzddd.
Import Qz30e2.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate guest_table.
Local Abbreviation T:=(state 64 HostMemory.HostMemory).

Local Example exception_storage:
forallb(fun k=>call_global_check k(preserves_key k 5)exception_fn)storage_globals=true.
Proof. vm_compute;reflexivity. Qed.

Section Storage.
Context (bs pl rows n bo arr tx log buf msg fence first ws kb:word 64)(X:word 64->N->Prop).
Local Abbreviation B:=(fun x:T=>store_bundle x bs pl rows n bo arr tx log buf msg fence first ws kb X).
Hypothesis Before:w2n bs+80<=w2n log.
Hypothesis After:w2n log+journal_bytes<=w2n tx.

Lemma storage_startup_frames:startup_frames B.
Proof.
split.
- intros x y Same Dom Byte.
apply(store_operand x y _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After).
exact(conj(f_equal snd Same)(conj Dom(conj Byte(fun a _=>f_equal(fun d=>fst d a)Same)))).
- intros x y hp q r M [Ptr Stop Al Span Bs Ts Dom Byte Keep] Kind Run Old.
refine(ordinary_world_bundle x y hp hp bs pl rows n bo arr tx log buf msg fence first ws kb X
Ptr Stop Al Span Dom Byte _ Before After (fun a _=>Keep a) Old).
intros k I;destruct Kind as[->|G];[|now rewrite G].
exact(full_globals_sound k _ (preserves_key_sound k 5) exception_fn
(proj1(forallb_forall _ _)exception_storage k I) x y _ (proj1 M) Run).
Qed.

Lemma storage_startup_emit x ls z h top value:
let en:=set_locals ls(dec_clock x)in
mapped en ->evaluate(function_body guestFn_emit_transfer_log,en)=(Some(panSem.Return value),z) ->
table_heap_frame en z h top ->B x ->B z.
Proof.
intros en M Run [Ptr Stop Al Span Bs Ts Dom Byte Keep] Old.
refine(ordinary_world_bundle x z h top bs pl rows n bo arr tx log buf msg fence first ws kb X
Ptr Stop Al Span Dom Byte _ Before After (fun a _=>Keep a) Old).
intros k I.
pose proof(proj1(forallb_forall _ _)storage_global_check k I)as Check.
apply andb_true_iff in Check as[Pair _];apply andb_true_iff in Pair as[C H].
exact(run_keeps_key _ _ C (function_body guestFn_emit_transfer_log,en)(proj1 M) H _ _ Run).
Qed.
End Storage.
End Qz3877.

Module Qz3878.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qzd65 Qz8b7 Qzd4 Qz3 Qz1e6f Qz2e35 Qzd62 Qz172e Qz44f Qz4a Qz23 Qzd52 Qz18 Qz2ac Qz5d5 Qz81 Qz3051 Qz1e68 Qz1c70 Qz15bf Qz1dc0 Qz1d2a Qz5 Qz670 Qz1e Qz1631.
Import Qz361d Qz3309 Qz22e7.
Import Qz171a.
Import Qz3c9 Qzde.
Import HostMemory.
Import Qz26ec Qz182f Qz361e Qz30ba Qz3876 Qz3877 Qz308e Qz317f Qz55 Qz54 Qze3 Qz11c8 Qz8f2 Qz12ab Qz233a Qz473 Qz3dc Qz8b1.
Import Qz30b8.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Theorem payment_creation_storage input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns s child t ret world kb (X:word 64->N->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let startup:=function_body guestFn_frame_start in
let reg:=fun u=>registered_heap u bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) in
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
input_nibble_order start pl ->w2n sponge_frontier<=w2n pl ->w2n pl<=w2n bs ->w2n pl<=w2n arr+128 ->w2n pl<=floor ->
wrapper_packet_origin start lower startup s msg packet ->reached Qz1e.entry_call start startup s ->
w2n msg+176<=w2n packet ->
(forall b len,add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop b len ->owns b len) ->
creation_payment_fields s msg fence owns ->startup_geometry s child ->gas_cell s child 112=Word msg ->
creation_journal_bounds bs tx log bo arr floor ->
(forall en,reached startup s (function_body guestFn_move_ether) en ->creation_journal_names en log) ->
(exists rec,FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) /\scratchStart<=w2n(rec+n2w 103)%w /\w2n rec+104<=w2n child /\fresh_logs_above s child(rec+n2w 103)%w) ->
commit_rows s tx fence ->evaluate(startup,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->reg s ->caller_table_links s ->
w2n(block_key_address bs)+59<=w2n tx ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->
witness_cache_after_workspaces start world ->(forall b len,X b len ->owns b len) ->
let Inv:=fun y=>store_bundle y bs pl rows n bo arr tx log buf msg fence first world kb X in
Inv s ->
reg t /\caller_table_links t /\Inv t /\
(forall a,receipt_low msg fence a \/receipt_high child a ->memory t a=memory s a).
Proof.
intros D start startup reg U P Nib Sponge Bl Arr Floor Origin Root Room Sub Fields
Geometry Link Geo Journal Logs Ready Run Cut R Links Bound J Work SubX Inv Old.
pose proof Geo as(Before & LT & BA & AT & _).
assert(After:w2n log+journal_bytes<=w2n tx)by lia.
refine(payment_creation_start_with input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns s child t ret
D U P Nib Sponge Bl Arr Floor Origin Root Room Sub Fields Geometry Link Geo Journal Logs Ready Run Cut R Links
Inv (storage_startup_frames bs pl rows n bo arr tx log buf msg fence first world kb X Before After) Old _).
split;[|exact(storage_startup_emit bs pl rows n bo arr tx log buf msg fence first world kb X Before After)].
intros p To E Time site args x body ls rt r z Here Visit Enter Call Flow End.
destruct(creation_transfer_inputs s bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first owns
(proj1 R) (fun b len K=>Sub _ _ (or_introl K)) Bound Links Fields)as(Init & sender & dst & FromCell & ToCell & Src & Dst).
destruct(evaluate(prologue,p))as[o last]eqn:Body;cbn[snd]in Time.
assert(Cells:forall q i,gas_cell p q i=gas_cell s q i)by(intros;unfold gas_cell;now rewrite(f_equal memory E:memory p=memory s)).
assert(G:globals p=globals s)by exact(f_equal globals E).
pose proof(preserve_reservations_frame s p bs tx msg fence first E)as Pass.
refine(proj1(pinned_motion bs pl rows n bo arr tx log buf msg fence first world kb X p z
(store_bundle_frame s p _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After E Old) _)).
intros tag Seed.
exact(transfer_switch_reserved tag buf world X kb input ctxt s0 k lower p o last child msg bs pl rows n bo arr tx log msg fence first sender dst
D U P (reached_trans _ _ _ _ _ _ Root To) Work
Seed
Body Time ltac:(unfold active_child;rewrite G;exact(proj1 Geometry)) (proj1(proj2 Geometry)) (eq_trans(Cells _ _)Link)
(indexed_transfer_tables_same_data s p _ _ _ _ _ _ _ _ _ _ _ _ (f_equal memory_globals E)(f_equal memaddrs E)(f_equal be E) Init)
ltac:(rewrite G;exact J) (eq_trans(Cells _ _)FromCell) (eq_trans(Cells _ _)ToCell)
(or_intror(reserved_address_key_keep s p _ _ _ _ _ _ Pass Src))
(or_intror(reserved_address_key_keep s p _ _ _ _ _ _ Pass Dst))
site x args body ls rt Visit Here Enter r z Call Flow
(runtime_subset z bs tx msg fence first X owns End SubX)).
Qed.
End Qz3878.

Module Qz3879.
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
Import Qz1ef9 Qz229a Qz8b7 Qz3 Qz17c Qz1 Qz44f Qz23 Qz6ad Qzd52 Qze2e Qz927 Qz18 Qz8e9 Qz382 Qz5d5 Qze1 Qz81 Qz11c8 Qz2fd9 Qz3624 Qz15f5 Qz308e Qz1d2a Qze3 Qz8e8 Qzf0d Qz5 Qz1e Qz8f2 Qz22e7 Qzab6.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Theorem pre_getter_bundle input ctxt s0 k lower s t ret bs pl rows n bo arr tx log buf msg fence first ws kb key packet:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
wrapper_packet_origin start lower (function_body guestFn_get_pre_state_account)s msg packet ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
evaluate(function_body guestFn_get_pre_state_account,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->w2n sponge_frontier<=w2n bs ->
w2n(block_key_address bs)+59<=w2n tx ->caller_table_links s ->
created_key s bs tx msg fence first key ->has_word s(strlit "addr")key ->
runtime_tables_owning t bs tx msg fence first (fun _ _=>False) ->
store_bundle s bs pl rows n bo arr tx log buf msg fence first ws kb (fun _ _=>False) ->
store_bundle t bs pl rows n bo arr tx log buf msg fence first ws kb (fun _ _=>False).
Proof.
intros D start (site & ls & ret0 & At & Enter & _ & _ & _ & _ & Later) U P Run Time Before After Sponge Gap Links Key Name RT
(_ & item & address & L & Place & Gaps & J & Empty & Rows & Sep).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
assert(Wrapper:reached Qz1e.entry_call start message_wrapper(set_locals ls(dec_clock site))).
{ eapply reached_child;[exact At|eapply bound_run;exact Enter]. }
destruct(wrapper_after_attempt_init start _ (proj1 M) Wrapper)as(st & Init & From).
pose proof(reached_trans _ _ _ _ _ _ From Later)as Path.
pose proof(path_code _ _ (proj1 M) _ _ Init)as C.
assert(Origin:forall p u,reached initialized_attempt_tail st p u ->
FLOOKUP(globals u)nibble_key=FLOOKUP(globals(startup_mpt_state start))nibble_key).
{ intros p u Route.
assert(Stable:keeps_key nibble_key after_mpt_calls initialized_attempt_tail=true)by(vm_compute;reflexivity).
rewrite(proj2(reached_keeps_key _ _ (proj1 nibble_key_checked) _ _ _ _ C Stable Route)).
exact(initialized_attempt_nibble_origin input ctxt s0 k st D Init). }
pose proof Place as(_ & (hp & _ & _ & _ & _ & (Ws & _)) & _).
rewrite(proj2(reached_keeps_key _ _ (proj1 ws_pointer_after_init) _ st _ s C (proj2 ws_pointer_after_init) Path))in Ws.
destruct(initialized_attempt_witness_cache input ctxt s0 k st D Init)
as(h & other & block & row & _ & _ & _ & _ & _ & Work & (Other & _) & _).
rewrite Ws in Other;injection Other as <-.
pose proof Rows as(_ & (_ & _ & _ & _ & _ & RM & _) & _).
pose proof(receipt_lookup_indexes s bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first RM Links Gap)as Ix.
destruct(created_key_reads s bs tx msg fence first key Key (proj2(proj2 Ix)))as(Tx & Bl).
destruct(pre_getter_rows_placed input ctxt s0 k lower initialized_attempt_tail st s t bs pl rows n bo arr tx first log
(n2w 0) address (BuilderKeyBuffer buf) msg fence first (w2n tx) L key ret ws item kb D Origin M Init Path U P
(conj Place Rows) Before After Sponge Work Tx Bl Name Run Time)as(PlaceT & RowsT).
split;[exact RT|exists item,address,L;auto 8].
Qed.
End Qz3879.

Module Qz387a.
Import Qz304c.
Import Qz2fac Qz1b65 Qz2e5 Qz60b.
Import Qz2e04.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz22e9 Qzd4 Qz3 Qz4e8 Qz2b5 Qze11 Qz1 Qze48 Qz450 Qze50 Qz8b1 Qz23 Qze0 Qz18 Qz3b5 Qz1da Qz3b7 Qz36d Qz8af Qz2ac Qz5d5 Qz3d2 Qze01 Qze45 Qz36e Qz139d Qz139b Qzd78 Qz81 Qz8b8 Qz54 Qz55 Qz361c Qz3323 Qz2348 Qz1dc7 Qz15bf Qz15c3 Qz1dc0 Qz1d2a Qz1dc1 Qz3b4 Qze3 Qz1dc5 Qz5 Qz1e Qz899 Qz159 Qzddd Qz1c7 Qz22e7.
Import Qz3051.
Import Qze17 Qz2e39 Qz304e Qz304f Qz1631 Qz44f Qzd65 Qzd62 Qz8b7 Qz184 Qz2e0f Qzf0d Qz670 Qz2faa Qz3620 Qz3621 Qzf0c Qz1dc2 Qz361f Qz4a Qz2e3b Qz172e Qz2e1e Qzd08 Qz60f Qz1e68 Qz2e2f Qz361e Qz1e6f.
Import Qz171a Qze6f Qz18a2 Qz26ea Qz18a4 Qz234e Qz15af Qze93 Qz1c71.
Import Qz175d Qz1759 Qz3053 Qzd2a.
Import Qz305d Qz305a Qz2e0c Qz3052.
Import Qz1c70 Qz2e23 Qze63 Qz3b9 Qz2e2c Qz673.
Import Qz8f2.
Import Qz2349.
Import Qz3061.
Import Qz305c.
Import Qz31b3 Qz30e4 Qz308e Qz30e3 Qz3875 Qz3878 Qz30ba Qzd52.
Import Qz3879 Qz3626 Qz2fa9 Qz26ec Qz30b5.
Import Qz30ce.
Import Qz30e2.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Section Creation.
Context {F:Type}(entry:state 64 F)(lower:N)
(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)(msg fence first packet stop:word 64)
(owns:word 64->N->Prop).
Local Abbreviation reg s:=(registered_heap s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet (w2n stop-w2n packet)).
Local Abbreviation linked s:=(reg s /\caller_table_links s).
Definition payment_creation_body_sites (start:state 64 F):=forall s ls rt child z,
caller_path(child_binding(strlit "process_message"))create_route s creation_body entry ->
reached creation_body entry create_route s ->
Qz81.entry_call s(strlit "process_message")[Var Local(strlit "msg")]process_body ls rt ->
let call:=set_locals ls(dec_clock s)in has_word call(strlit "msg")msg ->
evaluate(process_body,call)=(Some(panSem.Return(ValWord child)),z) ->lower<=clock z ->
linked call ->
forall after last hp, table_heap_frame call after hp hp ->reached creation_body entry process_child_tail after ->
wrapper_packet_origin start lower process_child_tail after msg packet ->reached Qz1e.entry_call start process_child_tail after ->
evaluate(process_child_tail,after)=(Some(panSem.Return(ValWord child)),last) ->lower<=clock last ->
(exists rec,FLOOKUP(globals after)(strlit "cur_cont")=Some(ValWord rec) /\scratchStart<=w2n rec /\w2n rec+24<dimword 64) ->
has_word after(strlit "child")child ->has_word after(strlit "msg")msg ->
opened_child_layout after child ->captured_frame_packet after child ->gas_cell after child 112=panSem.Word msg ->
message_warm_handle after child msg ->linked after ->creation_payment_fields after msg fence owns ->
(forall x rv y,reached process_child_tail after driver x ->evaluate(driver,x)=(Some(panSem.Return rv),y) ->
lower<=clock y ->linked x ->reg y ->driver_stack_placed x ->
~settled_root_entry x ->~matched_empty_root x ->
payment_storage_sites bs pl rows n bo arr tx log buf ws dir floor msg fence first packet (w2n stop-w2n packet) owns start x lower).
End Creation.

Theorem payment_creation_body input ctxt s0 k lower entry bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop (owns:word 64->N->Prop)(seen:word 64->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
payment_seeds start lower ->
owns packet (w2n stop-w2n packet) ->owns fence(w2n first-w2n fence) ->w2n msg+176<=w2n packet ->
digit_workspace_before start pl ->input_nibble_order start pl ->w2n sponge_frontier<=w2n pl ->w2n pl<=w2n bs ->w2n pl<=floor ->w2n pl<=w2n arr+128 ->
(forall b len,add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop b len ->owns b len) ->
(forall st,caller_path(child_binding(strlit "process_message"))create_route st creation_body entry ->
lower<=clock st ->commit_rows st tx fence) ->
w2n(block_key_address bs)+64<=w2n arr+128 ->creation_journal_bounds bs tx log bo arr floor ->creation_journal_names entry log ->mapped entry ->
creation_restore_sites entry lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet (w2n stop-w2n packet) owns seen ->
payment_creation_restore entry lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet (w2n stop-w2n packet) owns ->
payment_publications entry lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet (w2n stop-w2n packet) owns creation_body ->
(forall u world kb X,caller_path(child_binding(strlit "process_message"))create_route u creation_body entry ->
lower<=clock u ->store_bundle entry bs pl rows n bo arr tx log buf msg fence first world kb X ->
store_bundle u bs pl rows n bo arr tx log buf msg fence first world kb X) ->
(exists world kb X,store_bundle entry bs pl rows n bo arr tx log buf msg fence first world kb X) ->
payment_creation_body_sites entry lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns start ->
payment_creation_opened entry lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns start.
Proof.
intros D start U P SeedHeads Owned Slab Room Digit Nib Sponge Bl Floor Arr Sub RouteRows KeyEnd Geo Journal Me0 SaveRestore LiveRestore Publish ToSite StartBag All site ls rt frame mid Path SitePath Enter call Arg ECall TimeCall Pre after last cap OpenFrame OpenGlobals InsideTail Origin Root Run Cut Cur Child Named Layout Saved Link Handle Initial Final Fields.
pose proof(All site ls rt frame mid Path SitePath Enter Arg ECall TimeCall Pre after last cap OpenFrame InsideTail Origin Root Run Cut Cur Child Named Layout Saved Link Handle Initial Fields)as DriveLinks.
set(registered:=fun st:state 64 HostMemory.HostMemory=>registered_heap st bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet (w2n stop-w2n packet)).
set(Good:=fun st=>registered st /\caller_table_links st).
destruct Initial as(Init & Links);assert(Initial:Good after)by exact(conj Init Links).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M Root)as Ma.
destruct(raised_transaction_cut _ _ _ U P)as(U' & P').
assert(Exit:forall s t,state_frame t=state_frame s ->Good s ->Good t).
{ intros u t Fm [Reg W];split;[exact(registered_message_frame u t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Fm Reg)|].
exact(caller_table_links_frame u t Fm W). }
assert(Heap:forall s t h,registered s ->table_heap_frame s t h h ->caller_table_links s ->caller_table_links t).
{ intros u t h (Tables & _) Fm;exact(payment_runtime_frame u t bs tx msg fence first owns h h Tables Fm). }
assert(Move:forall s t,mapped s ->memory_globals t=memory_globals s ->memaddrs t=memaddrs s ->be t=be s ->Good s ->Good t).
{ intros u t Ms Eq Dom Byte ((Group & Cat) & W).
pose proof(f_equal fst Eq:memory t=memory u)as Mem;pose proof(f_equal snd Eq:globals t=globals u)as Gl.
pose proof Group as(hp & old & fresh & warm & Ptr & Align & High & _ & _ & MsgLow & MsgHigh & Top & _).
assert(Fr:table_heap_frame u t hp hp).
{ constructor;[exact Ptr|unfold heap_ptr_at;now rewrite Gl|exact Align|exact(conj(N.le_refl _)High)|now rewrite Gl|now rewrite Gl|exact Dom|exact Byte|intros a Bound;now rewrite Mem]. }
split;[refine(registered_table_heap_frame u t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp hp Ms
(conj Group Cat) Owned Room Fr _ _);now rewrite Gl|exact(Heap u t hp (conj Group Cat) Fr W)]. }
assert(Prefix:owns(n2w 88)(w2n bs+80-88))by(apply Sub;left;left;left;right;right;right;right;right;auto).
set(Ready:=fun u:state 64 HostMemory.HostMemory=>commit_rows u tx fence).
assert(RowsExit:forall s t,state_frame t=state_frame s ->Ready s ->Ready t).
{ intros u t E H;change(Ready(state_frame t));now rewrite E. }
assert(RowsMove:forall s t,Good s ->memory_globals t=memory_globals s ->memaddrs t=memaddrs s ->be t=be s ->Ready s ->Ready t).
{ intros u t ((G & _) & _) E Dom Byte Q.
pose proof G as(h & os & fs & ws0 & Ptr & Align & High & _ & _ & MsgLow & MsgHigh & Top & _).
pose proof(f_equal fst E:memory t=memory u)as Mem;pose proof(f_equal snd E:globals t=globals u)as Gl.
refine(commit_rows_heap_frame u t bs tx msg fence first owns h h G Prefix _ Q).
constructor;[exact Ptr|unfold heap_ptr_at;now rewrite Gl|exact Align|exact(conj(N.le_refl _)High)|now rewrite Gl|now rewrite Gl|exact Dom|exact Byte|intros a Bound;now rewrite Mem]. }
assert(RowsCall:Ready call).
{ change(Ready site);apply(RouteRows site Path).
pose proof(evaluate_clock _ _ _ _ ECall)as CTime;change(clock mid<=clock site-1)in CTime;lia. }
pose proof(commit_rows_heap_frame call after bs tx msg fence first owns cap cap (proj1(proj1 Pre)) Prefix OpenFrame RowsCall)as RowsAfter.
set(watch:=receipt_low msg fence).
pose proof(proj1 Init)as(_ & _ & _ & _ & _ & _ & _ & Bt & Tf & Fm & Mf & _).
assert(Range:forall a,watch a ->w2n pl<=w2n a /\w2n a+8<=w2n packet).
{ intros a A;pose proof(receipt_low_bound after msg fence owns a Fields A);lia. }
assert(Inside:forall a,watch a ->contained_word fence (w2n first-w2n fence) a).
{ intros a A;pose proof(receipt_low_bound after msg fence owns a Fields A);unfold contained_word;lia. }
pose proof Cur as(rootRec & RootCur & RootLow & _).
pose proof Layout as(RootRecord & _ & sameRec & RootKey & RootGap).
rewrite RootCur in RootKey;injection RootKey as <-.
pose proof(opened_creation_logs input ctxt s0 k after frame rootRec D Root Layout RootCur)as Logs0.
set(Above:=creation_start_cells frame rootRec).
set(Kept:=fun u:state 64 HostMemory.HostMemory=>forall a,watch a \/Above a ->memory u a=memory after a).
assert(Stack0:placed_stack after frame).
{ destruct(initialized_preparation_stack input ctxt s0 k lower after D U' P'
(reached_trans _ _ _ _ _ _ Root(child_tail_preparation_site after)) ltac:(pose proof(evaluate_clock _ _ _ _ Run);lia))
as(other & rec0 & _ & _ & _ & Named0 & _ & _ & Stack0).
unfold active_child in Named0;rewrite(proj1(proj2 Layout))in Named0;injection Named0 as <-;exact Stack0. }
assert(AboveStack:forall a,operand_stack_field frame a ->Above a).
{ intros a A;destruct(operand_stack_field_offset frame rootRec a RootRecord RootGap A)as((Away & _) & Lower).
split;[lia|intros i K;apply Away;cbn[List.In] in K |- *;tauto]. }
pose proof Geo as(BL & LB & OB & AX & _).
assert(LX:w2n log+journal_bytes<=w2n tx)by lia.
set(Bag:=fun (x:state 64 HostMemory.HostMemory) world kb=>store_bundle x bs pl rows n bo arr tx log buf msg fence first world kb (fun _ _=>False)).
set(Carry:=fun x=>forall world kb,Bag after world kb ->Bag x world kb).
assert(CarryMove:forall x y,memory_globals y=memory_globals x ->memaddrs y=memaddrs x ->be y=be x ->Carry x ->Carry y).
{ intros x y Same Dm By Ix w b Old.
apply(store_operand x y _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ BL LX);[|exact(Ix w b Old)].
exact(conj(f_equal snd Same)(conj Dm(conj By(fun a _=>f_equal(fun d=>fst d a)Same)))). }
assert(Prepared:forall post,reached process_child_tail after prepared post ->evaluate(prepared,post)=(Some(panSem.Return(ValWord frame)),last) ->
Carry post ->active_child post frame ->Good post ->Kept post ->Ready post ->placed_stack post frame ->FLOOKUP(globals post)(strlit "cur_cont")=Some(ValWord rootRec) ->Good last).
{ intros post To Ev Transport Active (Reg & W) Preserve RowsPost StackPost PostCur.
destruct(registered_prepared_driver input ctxt s0 k lower post last frame bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet _
D U' P' (reached_trans _ _ _ _ _ _ Root To) Cut Active Reg Owned Room Ev)
as(launch & en & started & rv & head & finish & out & Visit & Entry & In & InitRun & Head & Fh & Drive & T & Fend & (h & HF & Cells) & RegEn & Older & MessageLink & Geometry & Quiet).
pose proof(reached_trans _ _ _ _ _ _ To Visit)as ToLaunch.
assert(L:caller_table_links en)by exact(caller_table_links_frame launch en In (Heap post launch h Reg HF W)).
assert(Time:lower<=clock started).
{ pose proof(reached_return_time _ _ _ _ (reached_trans _ _ _ _ _ _ ToLaunch Entry))as A.
rewrite Run,InitRun in A;cbn[snd]in A;lia. }
pose proof(path_mapped _ _ _ _ Ma (reached_trans _ _ _ _ _ _ ToLaunch Entry))as MStart.
pose proof(reached_trans _ _ _ _ _ _ ToLaunch Head)as HeadSite.
assert(StackEn:startup_stack en frame rootRec).
{ split;[exact(proj1 Geometry)|split].
- rewrite(f_equal (@globals _ _) In:globals en=globals launch),(proj1 Cells);exact PostCur.
- split;[exact(proj1(proj2(proj2 Geometry)))|].
change(placed_stack(state_frame en)frame);rewrite In.
exact(snapshot_placed_fields post launch frame rootRec RootRecord RootGap StackPost (proj1 Cells) (proj2 Cells rootRec PostCur)). }
assert(KeptEn:forall a,watch a ->memory en a=memory after a).
{ intros a A;exact(eq_trans(Older _ _ a Slab (Inside a A))(Preserve a(or_introl A))). }
assert(FieldsEn:creation_payment_fields en msg fence owns).
{ apply(creation_payment_frame after en msg fence owns Fields).
intros a A;exact(KeptEn a(or_introl A)). }
assert(HighEn:forall a,Above a ->memory en a=memory after a).
{ intros a A;exact(eq_trans(f_equal(fun z=>memory z a)In)
(eq_trans(creation_snapshot_packet post launch frame rootRec RootRecord RootGap PostCur Cells a A)
(Preserve a(or_intror A)))). }
destruct(creation_start_packet after en frame rootRec msg RootRecord RootGap Logs0 Link HighEn)as(LogsEn & LinkEn).
assert(HeightEn:gas_cell en frame 16=Word(n2w 0)).
{ refine(eq_trans(HighEn _ (AboveStack _ (ex_intro _ 16(conj _ eq_refl)))) _).
- cbn;auto.
- exact(initialized_preparation_height input ctxt s0 k after frame D
(reached_trans _ _ _ _ _ _ Root(child_tail_preparation_site after)) (proj1(proj2 Layout))). }
pose proof(reached_trans _ _ _ _ _ _ ToLaunch Entry)as Start.
assert(StartupOrigin:wrapper_packet_origin start lower (function_body guestFn_frame_start)en msg packet).
{ destruct Origin as(o & l & ret & V & E & Ex & C & N & Hp & Earlier0);exists o,l,ret.
exact(conj V(conj E(conj Ex(conj C(conj N(conj Hp(reached_trans _ _ _ _ _ _ Earlier0 Start))))))). }
assert(StartupJournal:forall x,reached (function_body guestFn_frame_start) en (function_body guestFn_move_ether) x ->creation_journal_names x log).
{ intros x Seen;refine(creation_journal_reached creation_body entry _ x log (proj1 Me0) ltac:(split;reflexivity) _ Journal).
exact(reached_trans _ _ _ _ _ _ InsideTail(reached_trans _ _ _ _ _ _ Start Seen)). }
assert(Inputs:creation_payment_fields en msg fence owns /\commit_rows en tx fence /\gas_cell en frame 112=Word msg /\
(exists ptr,FLOOKUP(globals en)(strlit "cur_cont")=Some(ValWord ptr) /\scratchStart<=w2n(ptr+n2w 103)%w /\w2n ptr+104<=w2n frame /\fresh_logs_above en frame(ptr+n2w 103)%w)).
{ split.
* exact FieldsEn.
* split;[exact(RowsExit launch en In(commit_rows_heap_frame post launch bs tx msg fence first owns h h (proj1 Reg) Prefix HF RowsPost))|].
split;[exact LinkEn|exists rootRec;split].
-- rewrite(f_equal (@globals _ _) In:globals en=globals launch),(proj1 Cells);exact PostCur.
-- split;[rewrite frame_slot_offset by(pose proof(w2n_lt frame);lia);lia|exact(conj RootGap LogsEn)]. }
pose proof Inputs as(Flds & RowsEn & MsgEn & Logs).
assert(Gplaced:Good started /\driver_stack_placed head /\
(forall a,watch a \/receipt_high frame a ->memory started a=memory en a)).
{ destruct(payment_creation_start input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns en frame started rv
D U P Nib Sponge Bl Arr Floor StartupOrigin (reached_trans _ _ _ _ _ _ Root Start) Room Sub Flds Geometry MsgEn Geo StartupJournal Logs RowsEn InitRun Time RegEn L)as(Rs & Ls & Held).
split;[exact(conj Rs Ls)|split;[|exact Held]].
exact(start_driver_stack_layout start en started head lower frame rootRec rv M (declaration_base _ _ _ D) U P
(reached_trans _ _ _ _ _ _ Root HeadSite)
(N.le_trans _ _ _ T(evaluate_clock _ _ _ _ Drive)) Fh MStart StackEn RootRecord RootLow RootGap InitRun (fun a K=>Held a(or_intror(or_introl(or_introl K))))). }
apply(Exit finish last Fend).
pose proof(registered_message_frame last finish _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (eq_sym Fend) Final)as Rf.
destruct Gplaced as(Gstarted & StackHead & Retained).
assert(HighFields:forall a,startup_observed_field frame a ->memory started a=memory en a)
by exact(fun a K=>Retained a(or_intror(or_introl K))).
assert(TargetEq:gas_cell started msg 32=gas_cell en msg 32).
{ apply Retained;left;left;right;right;now left. }
assert(Unique:forall ev,active_child head ev ->ev=frame).
{ intros ev Key;assert(A:active_child head frame).
{ change(active_child(state_frame head)frame);rewrite Fh;exact(startup_active_child en started frame rv MStart (proj1 Geometry) InitRun). }
unfold active_child in A,Key;rewrite A in Key;now injection Key. }
assert(EmptyHead:forall ev,active_child head ev ->cell_nat head ev 16=0).
{ intros ev Key;rewrite(Unique ev Key);unfold cell_nat.
assert(Z:gas_cell head frame 16=Word(n2w 0)).
{ change(gas_cell(state_frame head)frame 16=Word(n2w 0));rewrite Fh.
refine(eq_trans(HighFields _ (or_introl(ex_intro _ 16(conj _ eq_refl)))) HeightEn);cbn;auto. }
rewrite Z;reflexivity. }
assert(OwnedHead:balance_target_owned owns head).
{ intros ev Key;rewrite(Unique ev Key).
destruct FieldsEn as(_ & _ & (dst & Name & Query) & _).
exists msg,dst;split.
- pose proof(proj1 RegEn)as(hp & os & fs & ws0 & Ptr & Align & High & _ & _ & MsgLow & MsgHigh & Top & _).
change(w2n hp<=scratchStart)in High;lia.
- split.
+ change(gas_cell(state_frame head)frame 112=Word msg);rewrite Fh;exact(eq_trans(HighFields _ (or_intror eq_refl))LinkEn).
+ split;[change(gas_cell(state_frame head)msg 32=Word dst);rewrite Fh;exact(eq_trans TargetEq Name)|exact Query]. }
pose proof(Exit started head Fh Gstarted)as Gh.
refine(payment_driver_active bs pl rows n bo arr tx log buf ws dir floor msg fence first packet (w2n stop-w2n packet) owns head finish out lower
(path_mapped _ _ _ _ Ma HeadSite) Owned Room (conj Gh StackHead)
_ Drive T).
intros More Different.
assert(RootQuery:receipt_root_query head msg owns).
{ intros key Cell.
destruct FieldsEn as(_ & _ & (dst & Name & Query) & _).
change(gas_cell(state_frame head)msg 32=Word key)in Cell.
rewrite Fh in Cell;change(gas_cell started msg 32=Word key)in Cell.
rewrite TargetEq,Name in Cell;injection Cell as <-;exact Query. }
assert(RootLocation:creation_placement head msg).
{ apply(creation_placement_keep en head msg).
- change(gas_cell(state_frame head)msg 32=gas_cell en msg 32);rewrite Fh;exact TargetEq.
- exact(proj1(proj2(proj2(proj2 FieldsEn)))). }
assert(InitialTargets:root_structure (initial_frames head) ->
target_stack head bs msg (initial_frames head)).
{ intro InitialRoot.
assert(Ptr:forall ev,active_child head ev ->gas_cell head ev 112=Word msg).
{ intros ev A;rewrite(Unique ev A).
change(gas_cell(state_frame head)frame 112=Word msg);rewrite Fh.
exact(eq_trans(HighFields _ (or_intror eq_refl))LinkEn). }
assert(K:exists key,gas_cell head msg 32=Word key).
{ destruct FieldsEn as(_ & _ & (dst & Name & _) & _).
exists dst;change(gas_cell(state_frame head)msg 32=Word dst);rewrite Fh;exact(eq_trans TargetEq Name). }
destruct K as(dst & Name).
intros ev rec tail (HeadActive & HeadCur & HeadChain).
exact(target_stack_seed head bs msg InitialRoot Ptr (ex_intro _ dst(conj Name(RootLocation dst Name))) ev rec tail
(conj HeadActive(conj HeadCur(spill_chain_memory (initial_frames head) head ev rec _ eq_refl HeadChain)))). }
assert(LaunchLinks:forall child,active_child head child ->child_message_links head child msg).
{ intros child A;rewrite(Unique child A).
refine(receipt_links_at_head after head frame rootRec msg fence RootRecord RootGap _ _ _).
- exact(receipt_open_links input ctxt s0 k lower after frame msg D U' P' Root
(N.le_trans _ _ _ Cut(evaluate_clock _ _ _ _ Run)) Child Named (proj1(proj1(proj1 Fields)))
(runtime_access_handles after bs tx msg fence first owns (proj1 Init))).
- intros a K;change(memory(state_frame head)a=memory after a);rewrite Fh.
exact(eq_trans(Retained a(or_introl K))(KeptEn a K)).
- intros a K B;change(memory(state_frame head)a=memory after a);rewrite Fh.
exact(eq_trans(Retained a(or_intror K))(HighEn a B)). }
assert(LoopJournal:forall x,reached driver head Qz1b4.frame_loop x ->creation_journal_names x log).
{ intros x Seen;refine(creation_journal_reached creation_body entry _ x log (proj1 Me0) ltac:(split;reflexivity) _ Journal).
exact(reached_trans _ _ _ _ _ _ InsideTail(reached_trans _ _ _ _ _ _ HeadSite Seen)). }
pose proof(DriveLinks head out finish HeadSite Drive T Gh Rf StackHead More Different)as Sites.
assert(EntryStorage:lower+1<=clock head ->storage_entry head bs pl rows n bo arr tx log buf msg fence first).
{ intro TimeHead.
destruct StartBag as(world & kb & Prev & EntryBag).
assert(SiteTime:lower<=clock site).
{ pose proof(evaluate_clock _ _ _ _ ECall)as CTime;change(clock mid<=clock site-1)in CTime;lia. }
pose proof(store_bundle_frame site call _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ BL LX eq_refl
(ToSite site world kb Prev Path SiteTime EntryBag))as InputBag.
pose proof OpenFrame as[Pin Pout AlignOpen SpanOpen _ _ DomainOpen ByteOpen OlderOpen].
pose proof(ordinary_world_bundle call after cap cap bs pl rows n bo arr tx log buf msg fence first world kb Prev
Pin Pout AlignOpen SpanOpen DomainOpen ByteOpen OpenGlobals BL LX (fun a _=>OlderOpen a) InputBag)as Seed0.
set(X:=fun (_:word 64) (_:N)=>False).
pose proof(Transport world kb(startup_forget after _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Seed0))as Bundle.
pose proof Geo as(Before & LT & BA & AT & _).
assert(After:w2n log+journal_bytes<=w2n tx)by lia.
pose proof(snapshot_bundle post launch en h bs pl rows n bo arr tx log buf msg fence first world kb X
Before After HF Cells In Bundle)as Opened.
pose proof(startup_workspace input ctxt s0 k en started rv bs pl rows n bo arr tx log buf msg fence first world kb X
D (reached_trans _ _ _ _ _ _ Root Start) InitRun Opened)as Work.
pose proof(creation_journal_reached creation_body entry _ en log (proj1 Me0) ltac:(split;reflexivity)
(reached_trans _ _ _ _ _ _ InsideTail Start) Journal)as Names.
destruct(payment_creation_storage input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns en frame started rv world kb
(fun _ _=>False)
D U P Nib Sponge Bl Arr Floor StartupOrigin (reached_trans _ _ _ _ _ _ Root Start) Room Sub Flds Geometry MsgEn Geo StartupJournal Logs RowsEn InitRun Time RegEn L
ltac:(lia) (proj1 Names) Work (fun _ _ E=>False_rect _ E)
(startup_forget en bs pl rows n bo arr tx log buf msg fence first world kb X Opened))as(_ & _ & Stored & _).
right;right;left;exists world,kb,(fun _ _=>False).
exact(store_bundle_frame started head _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Fh Stored). }
exact(payment_driver_children bs pl rows n bo arr tx log buf ws dir floor msg fence first packet (w2n stop-w2n packet) owns entry head lower seen
(path_mapped _ _ _ _ Ma HeadSite) Owned Room (reached_trans _ _ _ _ _ _ InsideTail HeadSite) SaveRestore LiveRestore Publish
(payment_balance_sites input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns process_child_tail after head
D U P Digit Nib Sponge Bl Floor Arr (wrapper_under_output input ctxt s0 k lower _ _ _ _ D Origin) Root HeadSite Room Sub KeyEnd Geo EmptyHead OwnedHead
(payment_storage_sound bs pl rows n bo arr tx log buf ws dir floor msg fence first packet (w2n stop-w2n packet) owns
input ctxt s0 k head lower D U P SeedHeads (proj1 M) (reached_trans _ _ _ _ _ _ Root HeadSite)
Digit Sponge Bl Floor Arr (fun x len X=>Sub x len(or_introl X)) KeyEnd Geo LoopJournal (proj1(proj1 Gh)) RootQuery InitialTargets LaunchLinks EmptyHead
(path_mapped _ _ _ _ Ma HeadSite) Owned Room OwnedHead
(fun a b op Here=>payment_balance_key_frame input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns
process_child_tail after a b op D U P Digit Nib Sponge Bl Floor Arr (wrapper_under_output input ctxt s0 k lower _ _ _ _ D Origin) Root
(reached_trans _ _ _ _ _ _ HeadSite Here) Room Sub KeyEnd Geo)
EntryStorage Sites))). }
pose proof(proj1(proj2 Layout))as Active.
destruct(saved_child_preparation_path after last (ValWord frame)msg(proj1 Ma) Named Run)as[Skip|(raised & depth & finish & v & Prep & To & Eq & Body & Result)].
- destruct Skip as(post & At & Same & Normal).
apply(Prepared post At Normal).
+ exact(CarryMove after post Same (reached_domain _ _ _ _ At)(Qze50.reached_byte_order _ _ _ _ At)(fun _ _ h=>h)).
+ unfold active_child;rewrite(f_equal snd Same:globals post=globals after);exact Active.
+ exact(Move after post Ma Same (reached_domain _ _ _ _ At)(Qze50.reached_byte_order _ _ _ _ At) Initial).
+ intros a _;now rewrite(f_equal fst Same:memory post=memory after).
+ exact(RowsMove after post Initial Same (reached_domain _ _ _ _ At)(Qze50.reached_byte_order _ _ _ _ At) RowsAfter).
+ exact(placed_stack_same_data after post frame Same Stack0).
+ rewrite(f_equal snd Same:globals post=globals after);exact RootCur.
- pose proof(reached_trans _ _ _ _ _ _ Prep To)as Depth.
pose proof(reached_trans _ _ _ _ _ _ Root Depth)as RootDepth.
assert(Order:scratch_order(w2n rootRec)(globals depth)).
{ destruct(reached_depth_record_order start depth (proj1 M) RootDepth)as(_ & current & NameCur & Bound).
rewrite(f_equal snd Eq:globals depth=globals after),RootCur in NameCur;injection NameCur as <-;exact Bound. }
pose proof(path_mapped _ _ _ _ Ma Depth)as Md.
pose proof(reached_domain _ _ _ _ Depth)as Dom;pose proof(Qze50.reached_byte_order _ _ _ _ Depth)as Byte.
assert(Gd:Good depth)by(exact(Move after depth Ma Eq Dom Byte Initial)).
pose proof(reached_return_time _ _ _ _ Depth)as T;rewrite Run,Body in T;cbn[snd]in T.
set(Tracked:=fun u=>Good u /\Ready u /\Kept u).
assert(KeepExit:forall s t,state_frame t=state_frame s ->Tracked s ->Tracked t).
{ intros u t E (G & Q & H);split;[exact(Exit u t E G)|split;[exact(RowsExit u t E Q)|intros a A;rewrite(f_equal (@memory _ _) E:memory t=memory u);exact(H a A)]]. }
set(Both:=fun x=>Tracked x /\Carry x).
assert(BothExit:forall s t,state_frame t=state_frame s ->Both s ->Both t).
{ intros a b FrameB (Tr & I);split;[exact(KeepExit a b FrameB Tr)|].
intros w j Old;exact(store_bundle_frame a b _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ BL LX FrameB (I w j Old)). }
assert(Gboth:Both finish).
{ destruct Fields as(((_ & _ & Env & Empty) & _) & Zero & (key & Addr & Query) & PlaceKey & Sender).
pose proof(f_equal fst Eq:memory depth=memory after)as Mem.
pose proof(f_equal snd Eq:globals depth=globals after)as Gl.
pose proof(proj1 Layout)as Rec.
destruct(empty_depth_finished_dispatch raised depth finish frame msg fence v (proj1 Md)
ltac:(unfold active_child;now rewrite Gl) (scalar_frame_access depth frame 112 Md Rec ltac:(lia) eq_refl)
ltac:(unfold gas_cell;now rewrite Mem) ltac:(unfold gas_cell;now rewrite Mem) ltac:(unfold gas_cell;now rewrite Mem) Body)
as(dispatch & ended & rv & ToBody & Frame & Eval & End).
pose proof(path_mapped _ _ _ _ Md ToBody)as Ms.
apply(BothExit ended finish End).
refine(creation_dispatch_split Both frame (fun u t _=>BothExit u t) _ raised dispatch ended msg key rv Ms _ _ _ _ Eval
(BothExit depth dispatch Frame (conj (conj Gd (conj (RowsMove after depth Initial Eq Dom Byte RowsAfter) _))
(CarryMove after depth Eq Dom Byte (fun _ _ h=>h)))) _).
- intros flag fa fb result MapA (Tr & CarryA) Live RunA;split.
2:{ intros w j Old;exact(after_read_storage flag fa fb frame result bs pl rows n bo arr tx log buf msg fence first w j _
Rec MapA Live RunA BL LX (CarryA w j Old)). }
refine(creation_after_read Tracked frame Rec _ _ _ flag fa fb result MapA (conj Tr Live) RunA).
* intros u t Mu E Dom' Byte' (G & Q & H);split;[exact(Move u t Mu E Dom' Byte' G)|].
split;[exact(RowsMove u t G E Dom' Byte' Q)|].
intros a A;rewrite(f_equal fst E:memory t=memory u);exact(H a A).
* intros u (((G & _) & _) & _);destruct G as(h & os & fs & ws0 & Ptr & Al & Max & _);exists h;auto.
* intros u t h Mu Fr A I Cell ((R & W) & Q & H);split.
-- split;[exact(registered_table_heap_frame u t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h h Mu R Owned Room Fr A I)|exact(Heap u t h R Fr W)].
-- split;[exact(commit_rows_heap_frame u t bs tx msg fence first owns h h (proj1 R) Prefix Fr Q)|].
intros a [B|B].
2:{ exact(eq_trans(Cell a(proj2 B))(H a(or_intror B))). }
rewrite(table_older_words _ _ _ _ Fr);[exact(H a(or_introl B))|].
pose proof(proj1 R)as(h1 & os & fs & ws0' & Ptr & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Fits).
pose proof(eq_trans(eq_sym Ptr)(table_heap_before _ _ _ _ Fr))as E;injection E as <-.
pose proof(Fits _ _ Owned);pose proof(Range a B);lia.
- unfold active_child;rewrite(f_equal (@globals _ _) Frame:globals dispatch=globals depth),Gl;exact Active.
- split;[exact(scalar_frame_access dispatch frame 112 Ms Rec ltac:(lia) eq_refl)|].
unfold gas_cell;rewrite(f_equal (@memory _ _) Frame:memory dispatch=memory depth),Mem;exact Link.
- unfold gas_cell;rewrite(f_equal (@memory _ _) Frame:memory dispatch=memory depth),Mem;exact Zero.
- unfold gas_cell;rewrite(f_equal (@memory _ _) Frame:memory dispatch=memory depth),Mem;exact Addr.
- intros a _;now rewrite Mem.
- intros x fin value Earlier Name Read (((R & W) & Q & H) & CarryX).
pose proof(reached_trans _ _ _ _ _ _ Depth(reached_trans _ _ _ _ _ _ ToBody Earlier))as Nested.
pose proof(reached_trans _ _ _ _ _ _ Root Nested)as ToRead.
assert(O:wrapper_packet_origin start lower (function_body guestFn_get_pre_state_account)x msg packet).
{ destruct Origin as(o & l & ret & V & E & Ex & C & N & Hp & Earlier0);exists o,l,ret.
exact(conj V(conj E(conj Ex(conj C(conj N(conj Hp(reached_trans _ _ _ _ _ _ Earlier0 Nested))))))). }
pose proof(reached_return_time _ _ _ _ Nested)as Time;rewrite Run,Read in Time;cbn[snd]in Time.
pose proof(registered_account_read_updates _ (or_intror eq_refl) input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns watch x fin value key
D U P Nib Sponge Bl Arr Floor O ToRead Read ltac:(lia) Room Range Sub
(fun a A=>ex_intro _ fence(ex_intro _ _ (conj Slab(Inside a A)))) Name Query)as Updates.
destruct(payment_observed_links _ (or_intror(or_intror eq_refl)) input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns x fin value watch
D U P Nib Sponge Bl Floor Arr (wrapper_under_output input ctxt s0 k lower _ _ _ _ D O) ToRead Read ltac:(lia) Room Sub (fun a A=>proj2(Range a A)) Updates
(payment_deploy_setters _ (or_intror(or_intror eq_refl)) x lower bs tx msg fence first owns key (path_mapped _ _ _ _ M ToRead)
ltac:(apply Sub;left;left;left;left;auto) ltac:(apply Sub;left;left;right;auto) Name Query) R W)as(Wf & Rf & Kf).
split.
2:{ intros world kb Old.
destruct(PlaceKey key Addr)as(Al & Low).
exact(pre_getter_bundle input ctxt s0 k lower x fin value bs pl rows n bo arr tx log buf msg fence first world kb key packet
D O U P Read ltac:(lia) BL LX ltac:(lia) ltac:(lia) W
(owned_created_key x bs tx msg fence first owns key (proj1 R) Al Low Query) Name
(runtime_subset fin bs tx msg fence first _ owns (proj1 Rf) (fun _ _ E=>False_rect _ E))
(CarryX world kb Old)). }
split;[exact(conj Rf Wf)|].
split;[|].
{ exact(proj1(regular_account_read _ input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns watch x fin value
(or_intror(or_intror eq_refl)) ProofBatch0119.Qz2e0f.pre_getter_checked D U P Nib Sponge Bl O ToRead Read ltac:(lia) Room
(fun a A=>proj2(Range a A)) Sub (ex_intro _ key(conj Name Query)) Updates R Q)). }
intros a [A|A];[exact(eq_trans(Kf a A)(H a(or_introl A)))|].
pose proof(proj1 A)as HighCell.
exact(eq_trans(creation_pre_read_high input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns depth x fin value key a (w2n rootRec)
D U P Nib Sponge Bl Arr Floor O RootDepth (reached_trans _ _ _ _ _ _ ToBody Earlier) Order ltac:(lia) ltac:(lia) Read ltac:(lia) Room Sub Name Query R)
(H a(or_intror A))). }
destruct Gboth as((Gf & RowsF & KeptF) & CarryF).
destruct raised.
+ destruct Result as(handler & done & Entry & Same & Handler & End & Msg & SavedBank & Snap).
destruct(Exit finish handler Same Gf)as(RegH & WordsH).
pose proof(reached_return_time _ _ _ _ Entry)as A;rewrite Run,Handler in A;cbn[snd]in A.
assert(N:has_word handler(strlit "msg")msg)by(unfold has_word;rewrite Msg;exact Named).
assert(Live:active_child handler frame).
{ unfold active_child;rewrite(f_equal (@globals _ _) Same:globals handler=globals finish).
rewrite(full_globals_sound _ _ (@checked_keys_sound _ _) _ (proj1 depth_frame_keys) depth finish _ (proj1 Md) Body).
rewrite(f_equal snd Eq:globals depth=globals after);exact(proj1(proj2 Layout)). }
assert(Done:registered done)by exact(registered_message_frame last done _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (eq_sym End) Final).
apply(Exit done last End).
destruct(classic(snapshot_matches handler))as[Match|No].
{ split;[exact Done|].
refine(payment_matched_handler start handler done lower frame msg _ bs tx fence first owns
M (declaration_base _ _ _ D) U' P' (reached_trans _ _ _ _ _ _ Root Entry) _
(proj1 Layout) Live N Match Handler Slab (proj1 RegH) WordsH).
pose proof(evaluate_clock _ _ _ _ Handler);lia. }
assert(Auth:~(exists te,gas_cell after msg 8=Word te /\gas_cell after te 152=Word(n2w 0))).
{ intros(te & Env & Zero);apply No,Snap.
pose proof(f_equal fst Eq:memory depth=memory after)as Mem.
pose proof(f_equal snd Eq:globals depth=globals after)as Gl.
pose proof(proj1 Layout)as Rec.
assert(Cells:handler_frame_cells frame)by(apply constructor_cells;rewrite <-(proj2 Md);apply(scalar_frame_access depth frame _ Md Rec);[lia|reflexivity|lia|reflexivity]).
pose proof(proj1 Init)as(h & os & fs & ws0 & Ptr & Al & Max & _ & _ & _ & Fit & EndHeap & _).
change(w2n h<=scratchStart)in Max.
rewrite <-Gl;refine(empty_depth_keeps_journal depth finish frame msg te _ Md _ Rec Cells _ ltac:(lia) _ _ Body _);
[rewrite Gl;exact(proj1(proj2 Layout))|unfold gas_cell;now rewrite Mem|unfold gas_cell;now rewrite Mem|unfold gas_cell;now rewrite Mem|reflexivity]. }
exfalso;apply Auth;exists fence;exact(proj2(proj2(proj1(proj1 Fields)))).
+ destruct Result as(post & At & Same & Normal).
apply(Prepared post At Normal).
* destruct(evaluate_invariants _ _ _ _ Body)as(Df & _ & Bf & _).
apply(CarryMove finish post Same);[rewrite Df,Dom;exact(reached_domain _ _ _ _ At)|
rewrite Bf,Byte;exact(Qze50.reached_byte_order _ _ _ _ At)|exact CarryF].
* unfold active_child;rewrite(f_equal snd Same:globals post=globals finish).
rewrite(full_globals_sound _ _ (@checked_keys_sound _ _) _ (proj1 depth_frame_keys) depth finish _ (proj1 Md) Body).
rewrite(f_equal snd Eq:globals depth=globals after);exact Active.
* destruct(evaluate_invariants _ _ _ _ Body)as(Df & _ & Bf & _).
apply(Move finish post (mapped_preserved _ _ _ _ Body Md) Same);[rewrite Df,Dom;exact(reached_domain _ _ _ _ At)|
rewrite Bf,Byte;exact(Qze50.reached_byte_order _ _ _ _ At)|exact Gf].
* intros a A;rewrite(f_equal fst Same:memory post=memory finish);exact(KeptF a A).
* destruct(evaluate_invariants _ _ _ _ Body)as(Df & _ & Bf & _).
apply(RowsMove finish post Gf Same);[rewrite Df,Dom;exact(reached_domain _ _ _ _ At)|
rewrite Bf,Byte;exact(Qze50.reached_byte_order _ _ _ _ At)|exact RowsF].
* apply(placed_stack_same_data finish post frame Same).
apply(depth_stack_from_fields depth finish frame false v (proj1 Md) (placed_stack_same_data after depth frame Eq Stack0) Body).
intros a A;rewrite(KeptF a(or_intror(AboveStack a A)));now rewrite(f_equal fst Eq:memory depth=memory after).
* rewrite(f_equal snd Same:globals post=globals finish).
rewrite(full_globals_sound _ _ (@checked_keys_sound _ _) _ (proj2 depth_frame_keys) depth finish _ (proj1 Md) Body).
rewrite(f_equal snd Eq:globals depth=globals after);exact RootCur.
Qed.
End Qz387a.

Module Qz387b.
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
Import Qz2fd0 Qz2ef Qz229a Qz2449 Qz8b7 Qzd4 Qz3 Qz1 Qz250d Qz1e6f Qz2e03 Qz2e06 Qz1b57 Qz19d2 Qz44f Qz23 Qzd52 Qze0 Qz18 Qz3b5 Qz3b7 Qz382 Qz2ac Qz5d5 Qz2022 Qz11fd Qz81 Qz30d2 Qz30e1 Qz30ba Qz2fd9 Qz2fa9 Qz15f5 Qz308e Qz30b5 Qz2e3e Qz1d2a Qze3 Qz5 Qz12ab Qz1e Qz8f2 Qz22e7.
Import Qz30e2.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation after_mark:=(Seq(discard_call(strlit "increment_nonce")[Var Local(strlit "target")])create_route).

Theorem root_creation_prefix input ctxt initial k lower (entry s:S) msg packet bs pl rows n bo arr tx log buf fence first owns world kb X:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let start:=set_clock k initial in
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
wrapper_packet_origin start lower creation_body entry msg packet ->
has_word entry(strlit "msg")msg ->creation_journal_seed entry bs tx log msg fence first owns ->
caller_table_links entry ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
w2n(block_key_address bs)+59<=w2n tx ->w2n sponge_frontier<=w2n bs ->
caller_path(child_binding(strlit "process_message"))create_route s creation_body entry ->
lower<=clock s ->
store_bundle entry bs pl rows n bo arr tx log buf msg fence first world kb X ->
store_bundle s bs pl rows n bo arr tx log buf msg fence first world kb X.
Proof.
intros D start U P (site & l & v & Seen & Bound & _ & _ & _ & _ & Later) Msg
(((Storage & _) & Key) & Names & _ & _ & Place & _) Links BL LX Gap Sponge Path Cut Seed.
assert(Map:mapped start)by exact(conj(evaluate_decls_functions _ guestAst initial D)(declaration_domain _ _ _ D)).
assert(Wrapper:reached Qz1e.entry_call start message_wrapper(set_locals l(dec_clock site))).
{ eapply reached_child;[exact Seen|eapply bound_run;exact Bound]. }
destruct(wrapper_after_attempt_init start _ (proj1 Map) Wrapper)as(st & Init & From).
pose proof(reached_trans _ _ _ _ _ _ From Later)as Route.
pose proof(path_mapped _ _ _ _ (path_mapped _ _ _ _ Map Wrapper) Later)as M.
destruct(cleared_creation_prefix entry s msg tx fence M Msg Storage Path)as(z & AtZ & Rest & Data & Dom & Byte & Named).
destruct(Qz19d2.path_seq_r creation_body entry _ create_route s _ after_mark z AtZ Rest eq_refl)as(marked & Execute & After & AtMark).
destruct(Qz19d2.path_seq_r creation_body entry _ create_route s _ create_route marked AtMark After eq_refl)as(charged & Inc & EndPath & _).
pose proof(Qz1b57.path_at _ _ _ _ EndPath eq_refl)as SameSite;subst charged.
pose proof(path_mapped _ _ _ _ M AtZ)as Mz.
destruct(creation_key_data entry z bs tx msg fence first owns Data Dom Byte Key)as(key & extra & Field & Gr & Operand).
assert(Target:gas_cell entry msg 32=Word key)by(unfold gas_cell in *;now rewrite(f_equal fst Data:memory z=memory entry)in Field).
pose proof(Named key Target)as LocalKey.
destruct(Place key Target)as(Al & Low).
pose proof(owned_created_key z bs tx msg fence first _ key Gr Al Low Operand)as Kz.
assert(Bz:store_bundle z bs pl rows n bo arr tx log buf msg fence first world kb X).
{ refine(store_operand entry z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ BL LX _ Seed).
exact(conj(f_equal snd Data)(conj Dom(conj Byte(fun a _=>f_equal(fun d=>fst d a)Data)))). }
set(builder:=BuilderKeyBuffer buf).
assert(Tz:indexed_transfer_tables z bs pl rows n bo arr tx log builder msg fence first).
{ pose proof Bz as(_ & item & address & L & _ & _ & _ & _ & (_ & (_ & _ & _ & _ & _ & RM & _) & _) & _).
pose proof(caller_table_links_data entry z Data Dom Byte Links)as W.
pose proof(receipt_lookup_indexes z bs pl rows n bo arr tx log builder msg fence first RM W Gap)as Ix.
pose proof RM as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & B & T & _).
destruct(W bs tx B T)as(Order & Fields & _).
exact(conj RM(conj(proj2(proj2 Ix))(conj Order Fields))). }
destruct(plain_call_none z marked _ _ Execute)as(pc & ls & sh & rv & fin & (args & Actual & Lookup & Tick) & Body & Shape & ->).
assert(Fn:FLOOKUP guest_table(strlit "mark_account_created")=Some([(strlit "addr",One)],(function_body guestFn_mark_account_created,One)))by(vm_compute;reflexivity).
rewrite(proj1 Mz)in Lookup;destruct(unary_entry_value _ _ _ _ _ _ _ _ Fn Lookup)as(w & -> & Addr & ->).
cbn[extra.OPT_MMAP eval]in Actual;unfold has_word in LocalKey;rewrite LocalKey in Actual;injection Actual as <-.
set(en:=set_locals ls(dec_clock z))in *.
destruct(prelude_frame_tables z en bs pl rows n bo arr tx log builder msg fence first key eq_refl Tz Kz)as(Te & Ke).
pose proof(ordinary_creation_mark_bundle en fin bs pl rows n bo arr tx log buf msg fence first key rv world kb X Mz BL LX Te Addr Ke Body
(store_bundle_frame z en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ BL LX eq_refl Bz))as Bf.
destruct(resident_mark_created en fin bs pl rows n bo arr tx log builder msg fence first key rv Mz Te Addr Ke Body)as(Tf & Keep & _).
pose proof(created_key_keep en fin bs tx msg fence first key Keep Ke)as Kf.
set(m:=set_locals(locals z)fin)in *.
pose proof(path_mapped _ _ _ _ M AtMark)as Mm.
destruct(plain_call_none m s _ _ Inc)as(b & ll & rt & value & last & Enter & Call & _ & ->).
pose proof Enter as(vs & Act & Look & _).
assert(Decl:FLOOKUP guest_table(strlit "increment_nonce")=Some([(strlit "addr",One)],(function_body guestFn_increment_nonce,One)))by(vm_compute;reflexivity).
rewrite(proj1 Mm)in Look;destruct(unary_entry_value _ _ _ _ _ _ _ _ Decl Look)as(w & -> & Arg & ->).
cbn[extra.OPT_MMAP eval]in Act;change(FLOOKUP(locals z)(strlit "target"))with(FLOOKUP(locals m)(strlit "target"))in LocalKey.
rewrite LocalKey in Act;injection Act as <-.
set(u:=set_locals ll(dec_clock m))in *.
assert(V:reached creation_body entry (function_body guestFn_increment_nonce)u).
{ eapply reached_child;[exact(reached_child _ _ _ _ _ _ AtMark(seq_left_run _ _ _))|eapply called_run;exact Enter]. }
destruct(prelude_frame_tables fin u bs pl rows n bo arr tx log builder msg fence first key eq_refl Tf Kf)as(Tu & Ku).
pose proof(proj1(creation_journal_reached creation_body entry _ u log (proj1 M) ltac:(split;reflexivity) V Names))as J.
apply(store_bundle_frame last (set_locals(locals m)last) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ BL LX eq_refl).
exact(ordinary_attempt_nonce_bundle X world kb input ctxt initial k st u last key lower bs pl rows n bo arr tx log buf msg fence first value
D Init (reached_trans _ _ _ _ _ _ Route V) U P Mm Tu Arg (or_intror Ku) J Sponge Call Cut
(store_bundle_frame fin u _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ BL LX eq_refl Bf)).
Qed.
End Qz387b.

Module Qz387c.
Import panLang.
Import string.
Import mlstring.
Import Base Classical.
Import words.
Import panSem.
Import Ast.
Import Qzd4 Qz3 Qz1 Qz450 Qzd62 Qz15bc Qz23 Qz3de Qz18 Qz1da Qz2ac Qz5d5 Qz673 Qz81 Qz8b8 Qz3052 Qz3873 Qz2e3e Qz1d2a Qze3 Qzf0d Qz5 Qz2e3d Qz1e Qz22e7 Qz897.
Import Qzd65 Qz1659 Qz32d9 Qz2e1c Qz2e03 Qz670 Qz8b7.
Import Qz3614 Qz3615 Qz1631 Qz44f Qz1e6f.
Import Qz1b0b Qz2349 Qz33d3 Qz33cf Qz3874 Qz361c Qz387a.
Import Qz8f2 Qz3050 Qz2e02.
Import Qzd2a.
Import Qz3061.
Import Qz31b3.
Import Qz387b.
Import Qz304c Qz33d4.
Open Scope N_scope.

Import SourceSemantics.
Import panProps.

Local Opaque evaluate guest_table guestAst.

Section Creation.
Context {F:Type}.
Variables (start:state 64 F) (lower:N) (bo arr pl rows n bs ws:word 64).
Definition payment_creation_sources msg tx log buf dir floor fence first (base:word 64->N->Prop)(watch:word 64->Prop):=forall en mid val packet stop,
let child:=function_body guestFn_process_create_message in
let owns:=add_interval base packet stop in
let registered:=fun s=>runtime_tables_owning s bs tx msg fence first owns /\
runtime_registered_packet s bs pl rows n bo arr tx log buf ws dir floor packet(w2n stop-w2n packet) in
has_word en(strlit "msg")msg ->creation_journal_seed en bs tx log msg fence first owns ->
wrapper_packet_origin start lower child en msg packet ->reached Qz1e.entry_call start child en ->evaluate(child,en)=(Some(panSem.Return val),mid) ->
lower<=clock mid ->w2n msg+176<=w2n packet ->w2n packet+96<=w2n stop ->
(forall a,watch a ->w2n a+8<=w2n packet) ->
registered en ->registered mid -> caller_table_links en ->
forall target sender (extra:word 64->N->Prop),let protected:=fun b len=>owns b len \/extra b len in
gas_cell en msg 32=Word target ->gas_cell en msg 16=Word sender ->
runtime_tables_owning en bs tx msg fence first protected ->
owned_query 20 protected target ->owned_query 20 protected sender ->
payment_live_sites en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop protected /\
payment_creation_body_sites en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop protected start.
End Creation.

Theorem payment_creation_from_sources input ctxt s0 k lower bo arr pl rows n bs ws msg tx log buf dir floor fence first base watch:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
payment_seeds start lower ->
digit_workspace_before start pl ->input_nibble_order start pl ->w2n sponge_frontier<=w2n pl ->w2n pl<=w2n bs ->
w2n pl<=w2n arr+128 ->w2n pl<=floor ->w2n(block_key_address bs)+64<=w2n arr+128 ->creation_journal_bounds bs tx log bo arr floor ->
(forall b len,message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->base b len) ->
payment_watched_for start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first base watch ->
payment_creation_sources start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first base watch ->
payment_creation_steps start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first base watch
(fun st packet stop=>creation_journal_seed st bs tx log msg fence first(add_interval base packet stop)).
Proof.
intros D start U P SeedHeads Digit Nib Sponge Bl Arr Floor KeyEnd Bounds Included Watched Sources en mid val packet stop child owns registered Named Seed0 (other & Other & Al & Hold) Origin Root Run Time Room Fit Before Init Final Links Bag.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
specialize(Sources en mid val packet stop Named Seed0 Origin Root Run Time Room Fit Before Init Final Links).
specialize(Watched en mid val packet stop Named Seed0 Origin Root Run Time Room Fit Before Init).
pose proof Seed0 as(Seed & Names & Env & Zero & Loc & SenderSeed).
destruct(proj2 Seed)as(target & previous & TargetCell & Gr0 & Q0).
destruct(sender_and_operand en bs tx msg fence first owns previous target Gr0 Q0 SenderSeed)
as(key_region & sender & TargetTables & TargetQuery & SenderCell & SenderQuery).
rewrite SenderCell in Other;injection Other as <-.
set(protected:=fun b len=>owns b len \/key_region b len).
set(seen:=fun a=>watch a \/a=(msg+n2w 32)%w \/a=(msg+n2w 24)%w \/environment_word msg fence a \/a=(msg+n2w 48)%w \/a=(msg+n2w 16)%w).
specialize(Watched target sender key_region TargetCell SenderCell TargetTables TargetQuery SenderQuery).
specialize(Sources target sender key_region TargetCell SenderCell TargetTables TargetQuery SenderQuery).
destruct Watched as(Watched & RouteRows).
assert(Protect:forall b len,add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->protected b len).
{ intros b len [B|B];left;[left;now apply Included|now right]. }
assert(BroadKey:creation_key_at_route en bs tx msg fence first protected).
{ exists target,(fun _ _=>False);split;[exact TargetCell|split].
- apply(runtime_table_restriction en bs tx msg fence first protected _);[intros b len [O|[]];exact O|exact TargetTables].
- destruct TargetQuery as(FitK & Words);split;[exact FitK|].
intros a W;destruct(Words a W)as(b & len & O & C);exists b,len;exact(conj(or_introl O)C). }
assert(Mark:payment_creation_mark en bs pl rows n bo arr tx log buf ws dir floor msg fence first packet (w2n stop-w2n packet) protected).
{ intros s t Ms Data Dom Byte Target Eval (R & W).
destruct(mark_creation_target_keeps_query en s t bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop protected
Protect Ms R BroadKey Data Dom Byte Target Eval)as(Cold & NamedKey & KeptKey & Rt & Keep).
split;[exact(conj NamedKey(conj KeptKey(Cold(proj1 Seed))))|].
exact(conj Rt(payment_mark_call en s t bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop protected
Protect Ms R BroadKey Data Dom Byte Target Eval W)). }
assert(Nonce:payment_creation_nonce en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet (w2n stop-w2n packet) protected).
{ intros s t At Key (R & W) Eval Cut.
exact(payment_nonce_call en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet (w2n stop-w2n packet) protected s t
(path_mapped _ _ _ _ (path_mapped _ _ _ _ M Root) At) At Cut Key R (Protect _ _ (or_intror(conj eq_refl eq_refl))) Room W
(payment_nonce_closed input ctxt s0 k lower bo arr pl rows n bs ws msg tx log buf dir floor fence first en packet stop protected
D U P Nib Sponge Bl Arr Floor Protect Bounds Names Origin Root Room) Eval). }
destruct Sources as(Live & BodySites).
assert(Install:payment_publications en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet
(w2n stop-w2n packet) protected child).
{ exact(payment_code_publications input ctxt s0 k lower child en bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop protected
D U P Nib Sponge Bl Arr Floor Protect KeyEnd Bounds Names ltac:(split;reflexivity)
(wrapper_under_output input ctxt s0 k lower _ _ _ _ D Origin) Root Room). }
assert(Restore:payment_creation_restore en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet (w2n stop-w2n packet) protected).
{ intros q args s undoBody ls rt r z At Here Enter call Ev Flow Cut (R & W).
exact(payment_live_step en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop protected
(path_mapped _ _ _ _ M Root) Bounds Live q args s undoBody ls rt r z At Here Enter Ev Flow Cut R W). }
pose proof Bounds as(BL & LB & BA & AT & _).
pose proof(payment_creation_open input ctxt s0 k lower en bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop protected
D U P Origin Root (Protect _ _ (or_intror(conj eq_refl eq_refl))) Room
(payment_creation_body input ctxt s0 k lower en bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop protected seen
D U P SeedHeads (Protect _ _ (or_intror(conj eq_refl eq_refl))) ltac:(apply Protect;left;right;auto) Room Digit Nib Sponge Bl Floor Arr Protect RouteRows KeyEnd Bounds Names (path_mapped _ _ _ _ M Root)
(proj2(proj1(proj2(proj2(proj2 Watched))))) Restore Install
(fun u world kb X=>root_creation_prefix input ctxt s0 k lower en u msg packet bs pl rows n bo arr tx log buf fence first owns world kb X
D U P Origin Named Seed0 Links BL ltac:(lia) ltac:(lia) ltac:(lia)) Bag BodySites))as Process.
refine(proj2(payment_creation_flow en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet
(w2n stop-w2n packet) protected seen mid val (path_mapped _ _ _ _ M Root) Run Time
(or_introl(or_intror(conj eq_refl eq_refl))) Room _ _ Named (proj1(proj1 Seed))
(conj Env(conj Zero(conj(ex_intro _ target(conj TargetCell TargetQuery))(conj Loc(ex_intro _ sender(conj SenderCell(conj SenderQuery(conj Al(or_introl(or_introl Hold)))))))))) _
Watched Mark Nonce Restore Process _ (conj (conj TargetTables (proj2 Init)) Links))).
unfold child in Root,Run.
+ exact(Qz3de.installed_frame_words input ctxt s0 k Qz1e.entry_call _ en _ D Root (or_introl eq_refl)).
+ intros s t fr Visit Exec;unfold child in Run;pose proof(reached_return_time _ _ _ _ Visit)as T;change(clock(snd(evaluate(function_body guestFn_process_create_message,en)))<=clock(snd(evaluate(Qz1da.process_body,s))))in T;rewrite Run,Exec in T;cbn[snd]in T.
refine(Qz897.wrapper_frame_record start s t _ fr lower M (Qz450.declaration_base _ _ _ D)
_ _ (or_introl eq_refl) (reached_trans _ _ _ _ _ _ Root Visit) Exec ltac:(lia)).
* intros a x f args b ls sh Ok At Here Enter Cut Arena;exact(U a x f args b ls sh Ok At Here Enter ltac:(lia) Arena).
* intros tag x scratch frame At Cut S A;exact(P tag x scratch frame At ltac:(lia) S A).
+ intros a [Field|[->|[->| ->]]];unfold seen;auto 8.

+ intros call fin ptr len value At OriginKey Code Len Small Range Exec Cut Pre.
destruct(payment_deposit_target en call msg ptr seen protected (or_intror(or_introl eq_refl))
(ex_intro _ target(conj TargetCell TargetQuery)) OriginKey)as(dst & Address & Query).
refine(Install call fin ptr len value At _ Code Len Small Range Exec Cut Pre).
exists dst,protected;exact(conj Address(conj(proj1(proj1 Pre))Query)).
Qed.
End Qz387c.

Module Qz387d.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qz111f Qz107e Qz114b Qz114a Qz1180 Qz1390 Qz1391 Qz10e3 Qzd57 Qzc65 Qzc70 Qz383 Qz81 Qz159 Qz4a Qz450 Qz31b Qz5d5 Qz54 Qz8de Qz51 Qz44f Qz18 Qz1e Qz5 Qz3 Qze1 Qz2ac Qz5f7 Qz4f Qz63 Qze78 Qz17c Qz6ac Qzd1f Qz3ab Qzce2 Qzc01 Qzcd7.
Import Qz8f2.
Import Qz118c.
Import Qz2db.
Import Qz319.
Import Qz7c1.
Import Qz5be.
Import Qz2bf8.
Import Qz3856.
Import Qzc54.
Import Qz874.
Import Qz140e.
Import Qzd66.
Import Qz164a.
Import Qzd54.
Import Qz1051.
Import Qz15bc.
Open Scope N_scope.

Import Qz670 Qz8c Qzd4 Qz1393 Qz15ef Qz15f0.

Import Qz15f1 Qze6 Qzfed Qz1615 Qz1617 Qzfe6 Qz615.

Import Qz1619 Qzce2 Qzc01 Qzd50.
Import Qz1618 Qzc09 Qzc06 Qzc08 Qz10e1 Qz10e0 Qzd5d Qzd63 Qz6a5 Qzc0c Qz6aa Qz116d Qz107e.
Import Qz161a Qzd60 Qz10e4 Qzed2 Qz1180.
Import Qz1643 Qz161b.
Import Qz2e48 Qz3845 Qz1620 Qz1656 Qz1044.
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
Import Qze1 Qz23 Qz18cb Qz1773 Qzc14 Qz144c Qzc5f Qz144b Qz101e Qz1011 Qzc5b Qz81 Qz31e Qz1010 Qz1 Qz1e Qz18 Qz5 Qz3 Qze3 Qz450 Qz5d5 Qz6f8 Qz8ad Qz4f Qz159 Qz67 Qz18d3.

Import Qz104d Qz32b Qz31f Qz1c3 Qzfdf Qz51 Qz50 Qz8c Qzd4 Qz44f Qz330 Qz44a Qzfda Qz17c Qz4a.
Import Qz18d4 Qz1c2 Qz173 Qzc5a.
Import Qz18e1 Qz18e2 Qz323 Qz2ac Qz18e3 Qz41a Qz38a.
Import Qz64f Qz1443 Qzfe7 Qz600 Qz18dd Qz18d9 Qz1934 Qz3ad Qz3ac Qz3ab Qzfec Qzfea Qz64e.
Import Qz1453 Qz9e Qz18de Qz18df Qze0 Qz54.
Import Qz1454 Qz1938 Qz1939 Qz193a Qzbb3 Qzbb4 Qz1906 Qz18d5 Qz18d7 Qzb5b.
Import Qz144e Qz18b6 Qz770 Qzded Qz74 Qz150.

Import Qz193b Qz193c Qz105c Qz105e Qz1044 Qz1058 Qz710 Qzfeb.

Import Qz193d Qz104c Qzfe9.
Import Qz1947 Qz1946 Qz1128 Qz184 Qz1af.
Import Qz1948 Qz40 Qz2d2 Qz69f.
Import Qz1c Qz64.
Import Qz1949 Qz5f3 Qz1c5 Qz318.
Import Qz4f9.
Import Qz194d Qz2e49 Qz2e48 Qz1371 Qz378.
Import Qz2e4b Qz164d Qz2e4e Qz2e4f Qz1623.
Import Qz2e50 Qz194f Qz2e51 Qz2e4a Qz164b Qzfe6 Qzfc ProtectedGlobal Qz2b5 Qz382 Qz194e Qz194c Qze50 Qz1393.
Import Qz2e52 Qz1043.
Import HostMemory.
Import Qz194a Qz17c.

Import Qz2e57.

Import Qz3675 Qz3676 Qz670 Qzc08 Qz3220 Qzc0d Qz1643 Qz3677 Qz3678 Qz1104 Qz1147 Qz1767 Qz2e4a Qz194b Qz114d.
Import Qzd65 Qz225c Qz182f Qz1839 Qz8b7 Qz1e66 Qz1e67 Qzd52 Qz129e Qz129a Qz37e0 Qz3506 Qz3508 Qz352c Qz3504 Qz1659 Qzdd3 Qz1eae Qze97 Qz129c Qz233a Qz8c5 Qzebc Qz55 Qz385b Qz3857 Qz37e1 Qz1e6b Qz2ef Qz1c6 Qz10d5 Qz186f Qz15b0 Qz385c Qz37e3 Qzbfc Qz679 Qzddd Qz1c58 Qz2409 Qz23b0 Qz22f6 Qz1c74 Qz1321 Qze7 Qze3e Qzf19 Qz203d Qzf0d Qzab5 Qz16da Qz37de Qz385d Qz385f Qz105f Qz3510 Qz3861 Qz3860 Qzf7 Qz3864 Qz3867 ReceiptHistoryRelocationStep Qz32aa ReceiptHistoryCoveredDestroy Qzdf7 Qz16ee Qz220d Qz1379 Qz1c5b Qze99 Qz1c51 Qz12a3 Qz6ad Qz304c Qz21bc Qz1e6f Qzd62 Qz1a9 Qz15af Qz8b8 Qz2f98 Qz304e Qz304f Qz2f97 Qz2e2c Qz2e21 Qz15bf Qz1d2a Qzd2a Qz1631 Qz22e7 Qz229a Qz26ec Qz662 Qz673 Qz22e9 Qz2348 Qz31cb Qz15c3 Qz2d29 Qz1e69 Qzdef Qz16e2 Qz16a Qz2e13 Qz31c8 Qz2347 Qz31c9 Qz2e16 Qz2e17 Qz32c3 Qz33d0 Qz32d8 Qz3869 Qz386b Qz386c Qz3846 Qz3847 Qz3853 Qz3701 Qz3511 Qz1646.
Import alignment.
Import panLang.
Import Qz1069.

Open Scope N_scope.
Import Qz3854 Qz3855 Qz3670 Qz366a Qz3300 Qz161e Qz3673 Qz105a Qz105d Qz2e42 Qz3671 Qz164c Qz1648 Qz1608 Qz160b Qz366f Qz1645 Qz60c Qz479 Qz477 Qz473 Qz4f5 Qz17b Qz386d Qz3505 Qz651.
Import panLang.

Open Scope N_scope.
Import alignment.
Import Qz386e Qz386f Qz281c Qz15ec Qz3513 Qz1655 Qz106c Qz3b3 Qz876 Qz1d56 Qz1822 Qz44c.
Import panLang.
Import Qz3870 Qz3326.
Import panLang.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

(* One of the registered block, transaction or message access tables. *)
Definition runtime_row (s:S)bs tx msg r:=
exists hp old fresh warm,heap_ptr_at s hp /\
List.Forall2(represents_block_row s bs)(block_rows++[account_index_table])old /\
List.Forall2(represents_block_row s tx)tx_rows fresh /\
List.Forall2(represents_block_row s msg)message_access_rows warm /\
(forall q,List.In q((old++fresh)++warm) ->reusable_instance_ready s hp q) /\List.In r((old++fresh)++warm).

Definition with_loop_region (s:S)bo arr (V owns:word 64->N->Prop) b len:=
owns b len \/exists hp,heap_ptr_at s hp /\loop_region s hp bo arr V b len.

(* What the message has to respect besides its registered tables: both receipt vectors keep clear
   of the directory and the witness cache, and the later loop's reads of every table. *)
Definition loop_reserved (s:S)bs bo arr c V tx msg:=
forall hp,heap_ptr_at s hp ->region_catalog s hp bs bo arr c V /\cache_clear s hp arr V /\
forall b len,loop_region s hp bo arr V b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n hp /\
forall r,runtime_row s bs tx msg r ->forall q k,instance_segments r q k ->segment_apart b len q k.

Lemma widen_runtime_tables (s:S)bs bo arr c V tx msg fence first owns:
loop_reserved s bs bo arr c V tx msg ->runtime_tables_owning s bs tx msg fence first owns ->
runtime_tables_owning s bs tx msg fence first(with_loop_region s bo arr V owns).
Proof.
intros Res (hp & old & fresh & warm & H & A & Max & X1 & X2 & X3 & X4 & X5 & B & T & O & R & W & (Items & Pairs) & Unique & Bounds).
destruct(Res hp H)as(_ & _ & Fresh).
exists hp,old,fresh,warm;do 13(split;[assumption|]);split;[split;[|exact Pairs]|split;[exact Unique|]].
- intros r In;destruct(Items r In)as(Ready & Apart);split;[exact Ready|].
intros b k q l [Old|(h & Hh & Reg)] Seg;[exact(Apart b k q l Old Seg)|].
unfold heap_ptr_at in H,Hh;rewrite H in Hh;injection Hh as <-.
apply(proj2(proj2(proj2(Fresh b k Reg))) r);[exists hp,old,fresh,warm;do 4(split;[assumption|]);split;[intros x X;exact(proj1(Items x X))|exact In]|exact Seg].
- intros b k [Old|(h & Hh & Reg)];[exact(Bounds b k Old)|].
unfold heap_ptr_at in H,Hh;rewrite H in Hh;injection Hh as <-.
destruct(Fresh b k Reg)as(F1 & F2 & F3 & _);auto.
Qed.

(* The words the loop keeps from the message site. *)
Definition loop_watch pl bo raw stable (held:word 64->word_lab 64->Prop) a:=
system_early_catalog_cells pl bo a \/a=(bo+n2w 32)%w \/a=(bo+n2w 40)%w \/a=(bo+n2w 72)%w \/
header_word raw a \/header_word stable a \/exists v,held a v.

Theorem settled_at_return (start site ret:S) lower ls msg ptr packet bo arr pl rows n bs c raw rdata rn rcap stable sdata sn scap rcs tx log buf dir floor fence first owns held:
let V:=vector_regions raw rdata rcap stable sdata scap in
let s:=set_locals ls(dec_clock site)in
let watch:=loop_watch pl bo raw stable held in
mapped start ->reached Qz1e.entry_call start invoke_message site ->
Qz81.entry_call site(strlit "process_message_call")[Var Local(strlit "m")]message_wrapper ls One ->
evaluate(message_wrapper,s)=(Some(panSem.Return(ValWord packet)),ret) ->lower<=clock ret ->
wrapper_entry_layout bo arr pl rows n bs c s msg ptr tx log buf dir floor fence first ->heap_ptr_at s packet ->
(forall b len,message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->
owns bo(receipt_region_size bo arr) ->
message_tables_owning s bs tx msg fence first owns ->
(forall a,watch a ->w2n a+8<=w2n packet) ->
(sourceBase<=w2n ptr ->registered_process_returns_at_for start lower bo arr pl rows n bs c s msg tx log buf dir floor fence first owns watch) ->
(sourceBase<=w2n ptr ->payment_process_links start lower bo arr pl rows n bs c s msg tx log buf dir floor fence first owns watch) ->
payment_creation_links start lower bo arr pl rows n bs c s msg tx log buf dir floor fence first owns watch ->
caller_table_links site ->transaction_request_invariant bo arr pl rows n bs(fun x=>x=c)site ->
creation_journal_names site log ->FLOOKUP(globals site)(strlit "bal_key_buf")=Some(ValWord buf) ->
leaf_table_slot site bo 40 raw ->leaf_table_slot site bo 72 stable ->gas_cell site bo 32=Word rcs ->
vector_fits site raw rdata rn rcap packet ->vector_fits site stable sdata sn scap packet ->
segment_apart raw 24 stable 24 ->segment_apart rdata(8*rcap)stable 24 ->
(forall p v,held p v ->memory site p=v) ->
entry_cache start ret bs arr ->
(forall stop,runtime_tables_owning ret bs tx msg fence first(add_interval owns packet stop) ->
runtime_registered_packet ret bs pl rows n bo arr tx log buf c dir floor packet(w2n stop-w2n packet) ->
prior_withdrawal_catalog ret bo arr pl rows n bs c ->loop_reserved ret bs bo arr c V tx msg) ->
exists stop,settled start bo arr pl rows n bs c raw rdata rn rcap stable sdata sn scap rcs tx log buf dir floor msg fence first packet stop
(with_loop_region ret bo arr V(add_interval owns packet stop)) held ret.
Proof.
intros V s watch M At Enter Run Cut Layout Hp Cover OwnRec Tables Room Process PLinks CLinks Links Inv Names BufG RawSlot StSlot Rcs RawFit StFit Sep1 Sep2 Held Cache Resv.
pose proof Layout as(Msg & MsgIn & Ptr & Kind & Geo & Sk & J & _ & Before).
destruct(payment_wrapper_execution start lower bo arr pl rows n bs c site ls ret msg ptr packet tx log buf dir floor fence first owns watch
M At Enter Run Cut Msg MsgIn Ptr Kind Hp Cover Tables Before Room Process PLinks CLinks (caller_table_links_frame site s eq_refl Links))as(LinksT & stop & Own & Reg & Keep).
assert(Child:reached Qz1e.entry_call start message_wrapper s)by(eapply reached_child;[exact At|eapply bound_run;exact Enter]).
pose proof(path_mapped _ _ _ _ M Child)as Ms.
assert(Mem:forall a,watch a ->memory ret a=memory site a)by(intros a W;exact(Keep a W(Room a W))).
destruct(registered_wrapper_layout s ret packet bs pl rows n bo arr tx log buf c dir floor msg fence first stop owns
Ms Run (ordinary_request_frame bo arr pl rows n bs (fun x=>x=c) site s (path_mapped _ _ _ _ M At) eq_refl Inv) Geo Sk J Cover OwnRec Own Reg(fun a E=>Mem a(or_introl E)))as((_ & Cat) & Rows).
exists stop.
specialize(Resv stop Own Reg(Cat c eq_refl)).
pose proof Own as(top & _ & _ & _ & Top & _ & Lim & _).
destruct(Resv top Top)as(RegC & Clear & Bounds).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _).
assert(Grow:w2n packet<=w2n top).
{ pose proof Own as(h & _ & _ & _ & Hh & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bd).
unfold heap_ptr_at in Top,Hh;rewrite Top in Hh;injection Hh as <-.
destruct(Bd packet _ (or_intror(conj eq_refl eq_refl)))as(_ & _ & E);lia. }
assert(Fits:forall l d k cp,(l=raw \/l=stable) ->vector_fits site l d k cp packet ->vector_fits ret l d k cp top).
{ intros l d k cp Which F;refine(vector_fits_keep site ret l d k cp packet top _ (conj Grow Lim) F).
intros a W;apply Mem;unfold watch,loop_watch;destruct Which as[-> | ->];tauto. }
split;[|split;[|split;[exact LinksT|split;[|split;[|split;[|split]]]]]].
- split;[exact Cache|exists top;split;[exact Lim|split;[|split;[exact Rows|]]]].
+ split;[exact Top|split;[exact(Cat c eq_refl)|]].
split;[destruct RawSlot as(D1 & E1);split;[rewrite Dom;exact D1|unfold gas_cell in *;rewrite Mem;[exact E1|unfold watch,loop_watch;tauto]]|].
split;[destruct StSlot as(D1 & E1);split;[rewrite Dom;exact D1|unfold gas_cell in *;rewrite Mem;[exact E1|unfold watch,loop_watch;tauto]]|].
split;[exact(Fits _ _ _ _ (or_introl eq_refl) RawFit)|split;[exact(Fits _ _ _ _ (or_intror eq_refl) StFit)|]].
split;[exact Sep1|split;[exact Sep2|exact(conj RegC Clear)]].
+ unfold gas_cell in *;rewrite Mem;[exact Rcs|unfold watch,loop_watch;tauto].
- split;[exact(widen_runtime_tables ret bs bo arr c V tx msg fence first _ Resv Own)|exact Reg].
- exists top;split;[exact Top|intros b len R;right;exists top;exact(conj Top R)].
- destruct Names as(N1 & N2);split.
+ rewrite(run_keeps_key _ _ (proj2(proj1 journal_globals_fixed))(message_wrapper,s)(proj1 Ms) eq_refl _ _ Run);exact N1.
+ rewrite(run_keeps_key _ _ (proj2(proj2 journal_globals_fixed))(message_wrapper,s)(proj1 Ms) eq_refl _ _ Run);exact N2.
- change(FLOOKUP(globals ret)builder_key=Some(ValWord buf));rewrite(run_keeps_key _ _ (proj1 builder_key_checks)(message_wrapper,s)(proj1 Ms) (proj2(proj2(proj2 builder_key_checks))) _ _ Run);exact BufG.
- destruct initialized_tail_checked as(_ & _ & _ & _ & _ & Table & _).
rewrite(run_keeps_key _ _ Table (message_wrapper,s)(proj1 Ms) (eq_refl:keeps_key sk_key after_init_name message_wrapper=true) _ _ Run);exact Sk.
- intros p v H;rewrite Mem;[exact(Held p v H)|unfold watch,loop_watch;right;right;right;right;right;right;exists v;exact H].
Qed.

(* The part of settled_order known before the message allocates its packet. *)
Definition site_order (start:S) (bo arr bs pl tx log buf:word 64) (floor:N) (msg packet:word 64) (owns:word 64->N->Prop) (held:word 64->word_lab 64->Prop):=
w2n msg+176<=w2n packet /\creation_journal_bounds bs tx log bo arr floor /\w2n(block_key_address bs)+64<=w2n bo /\
storage_key_order bs tx /\w2n arr+128<=w2n buf /\aligned 3 buf /\w2n buf+64<=w2n tx /\
Qz36fb.low_spot start pl /\w2n pl<=w2n bs /\
forall p v,held p v ->exists b len,owns b len /\contained_word b len p /\w2n log+journal_bytes<=w2n b /\w2n(block_key_address bs)+64<=w2n b.

Lemma settled_order_widen (start:S) bo arr pl rows n bs tx log buf floor msg fence first packet stop owns held (more:word 64->N->Prop):
(forall b len,message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->
site_order start bo arr bs pl tx log buf floor msg packet owns held ->
(forall b len,add_interval owns packet stop b len ->more b len) ->
settled_order start bo arr pl rows n bs tx log buf floor msg fence first packet stop more held.
Proof.
intros Base (X1 & X2 & X3 & X4 & X5 & X6 & X7 & X8 & X9 & Held) More.
split;[intros b len [B|B];apply More;[left;exact(Base b len B)|right;exact B]|].
do 9(split;[assumption|]);intros p v H;destruct(Held p v H)as(b & len & O & Rest);exists b,len;split;[apply More;left;exact O|exact Rest].
Qed.

(* The layout at the message site, the writer frames of the message for the widened regions, and
   the separation of the later loop's reads at its return. *)
Definition loop_site_layout (start site ret:S) lower ls packet bo arr pl rows n bs c raw rdata rn rcap stable sdata sn scap rcs tx log buf dir floor msg ptr fence first owns held:=
let V:=vector_regions raw rdata rcap stable sdata scap in
let s:=set_locals ls(dec_clock site)in
let watch:=loop_watch pl bo raw stable held in
wrapper_entry_layout bo arr pl rows n bs c s msg ptr tx log buf dir floor fence first /\
(forall b len,message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) /\
owns bo(receipt_region_size bo arr) /\
message_tables_owning s bs tx msg fence first owns /\
(forall a,watch a ->w2n a+8<=w2n packet) /\
((sourceBase<=w2n ptr ->registered_process_returns_at_for start lower bo arr pl rows n bs c s msg tx log buf dir floor fence first owns watch) /\
(sourceBase<=w2n ptr ->payment_process_links start lower bo arr pl rows n bs c s msg tx log buf dir floor fence first owns watch) /\
payment_creation_links start lower bo arr pl rows n bs c s msg tx log buf dir floor fence first owns watch) /\
(caller_table_links site /\transaction_request_invariant bo arr pl rows n bs(fun x=>x=c)site /\
creation_journal_names site log /\FLOOKUP(globals site)(strlit "bal_key_buf")=Some(ValWord buf)) /\
(leaf_table_slot site bo 40 raw /\leaf_table_slot site bo 72 stable /\gas_cell site bo 32=Word rcs /\
vector_fits site raw rdata rn rcap packet /\vector_fits site stable sdata sn scap packet /\
segment_apart raw 24 stable 24 /\segment_apart rdata(8*rcap)stable 24 /\
forall p v,held p v ->memory site p=v) /\
site_order start bo arr bs pl tx log buf floor msg packet owns held /\
forall stop,runtime_tables_owning ret bs tx msg fence first(add_interval owns packet stop) ->
runtime_registered_packet ret bs pl rows n bo arr tx log buf c dir floor packet(w2n stop-w2n packet) ->
prior_withdrawal_catalog ret bo arr pl rows n bs c ->loop_reserved ret bs bo arr c V tx msg.

Theorem loop_geometry_from_message input ctxt s0 k lower out0 en caller cut b env sender fee site ls ret packet
bo arr pl rows n bs c raw rdata rn rcap stable sdata sn scap rcs tx log buf dir floor msg ptr fence first owns held:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
reached Qz1e.entry_call start output_init out0 ->reached output_init out0 tx_body en ->
FLOOKUP(globals en)(strlit "bo")=Some(ValWord bo) ->
reached tx_body en message_continuation caller ->
evaluate(receipt_prefix,caller)=(None,cut) ->lower<=clock cut ->
encoded_descriptor_seed start b bo arr ->gas_cell b bo 32=Word rcs ->
(forall pub count,reached Qz1e.entry_call start receipt_alloc pub ->has_word pub(strlit "ntx")count ->
w2n rcs+w2n count*16+16<=w2n raw) ->w2n arr<=w2n stable ->
reached tx_body en invoke_message site ->
Qz81.entry_call site(strlit "process_message_call")[Var Local(strlit "m")]message_wrapper ls One ->
evaluate(message_wrapper,set_locals ls(dec_clock site))=(Some(panSem.Return(ValWord packet)),ret) ->lower<=clock ret ->
caller=set_var(strlit "out")(ValWord packet)(set_locals(locals site)ret) ->entry_cache start caller bs arr ->
loop_site_layout start site ret lower ls packet bo arr pl rows n bs c raw rdata rn rcap stable sdata sn scap rcs tx log buf dir floor msg ptr fence first owns held ->
has_word caller(strlit "sender")sender ->credited bs owns sender ->
FLOOKUP(globals caller)(strlit "be")=Some(ValWord env) ->held(env+n2w 32)%w(Word fee) ->credited bs owns fee ->
loop_geometry start caller bo arr pl rows n bs /\
Qz3677.loop_cache_layout start caller bo arr pl rows n bs.
Proof.
intros D start U P Out Under BoName Msg Run Cut Seed Cell RawEnd StEnd Site Enter Body Tr Eq Cache
(Layout & Cover & OwnRec & Tables & Room & (Pr & Pl & Cl) & (Links & Inv & Names & BufG) & (L1 & L2 & Rcs & F1 & F2 & S1 & S2 & Held) & Order & Res)
Sender Sd Env Fee Fd.
assert(M0:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
pose proof(reached_trans _ _ _ _ _ _ Out Under)as Root.
pose proof(reached_trans _ _ _ _ _ _ Root Site)as RootS.
assert(Re:reached Qz1e.entry_call start message_wrapper(set_locals ls(dec_clock site)))by(eapply reached_child;[exact RootS|eapply bound_run;exact Enter]).
pose proof(path_mapped _ _ _ _ M0 Re)as Me.
pose proof(mapped_preserved _ _ _ _ Body Me)as Mr.
destruct(message_buffer_allocated _ ret _ (proj1 Me) Body)as(o & E & Hp & _);injection E as <-.
assert(CacheR:entry_cache start ret bs arr).
{ rewrite Eq in Cache;exact Cache. }
destruct(settled_at_return start site ret lower ls msg ptr packet bo arr pl rows n bs c raw rdata rn rcap stable sdata sn scap rcs tx log buf dir floor fence first owns held
M0 RootS Enter Body Tr Layout Hp Cover OwnRec Tables Room Pr Pl Cl Links Inv Names BufG L1 L2 Rcs F1 F2 S1 S2 Held CacheR Res)as(stop & Done).
set(more:=with_loop_region ret bo arr(vector_regions raw rdata rcap stable sdata scap)(add_interval owns packet stop))in *.
assert(Wide:settled_order start bo arr pl rows n bs tx log buf floor msg fence first packet stop more held)
by(apply(settled_order_widen _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ owns _ _ Cover);[exact Order|intros;now left]).
assert(Grow:forall t,credited bs owns t ->credited bs more t)by(intros t [L|(Al & O)];[now left|right;split;[exact Al|left;left;exact O]]).
assert(World:forall w,FLOOKUP(globals ret)(strlit "ws")=Some(ValWord w) ->Qz36fb.low_spot start w).
{ intros w W;refine(world_low_spot input ctxt s0 k message_continuation caller w D _ (reached_trans _ _ _ _ _ _ Root Msg) _);[vm_compute;reflexivity|rewrite Eq;exact W]. }
refine(loop_geometry_from_return input ctxt s0 k lower out0 en caller cut b env sender fee bo arr pl rows n bs c raw rdata rn rcap stable sdata sn scap rcs tx log buf dir floor msg fence first packet stop more held
D U P Out Under BoName Msg Run Cut Seed Cell RawEnd StEnd Wide _ Sender (Grow _ Sd) Env Fee (Grow _ Fd)).
rewrite Eq;refine(settled_same start ret _ bo arr pl rows n bs c raw rdata rn rcap stable sdata sn scap rcs tx log buf dir floor msg fence first packet stop more held Wide Mr _ _ _ _ World Done);intros;reflexivity.
Qed.
End Qz387d.

Module Qz387e.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qz111f Qz107e Qz114b Qz114a Qz1180 Qz1390 Qz1391 Qz10e3 Qzd57 Qzc65 Qzc70 Qz383 Qz81 Qz159 Qz4a Qz450 Qz31b Qz5d5 Qz54 Qz8de Qz51 Qz44f Qz18 Qz1e Qz5 Qz3 Qze1 Qz2ac Qz5f7 Qz4f Qz63 Qze78 Qz17c Qz6ac Qzd1f Qz3ab Qzce2 Qzc01 Qzcd7.
Import Qz8f2.
Import Qz118c.
Import Qz1149.
Import Qzd65.
Import Qze97.
Import Qz1432.
Import Qz8c5.
Import Qzd62.
Open Scope N_scope.

Import Qz670 Qz8c Qzd4 Qz1393 Qz15ef Qz15f0.

Import Qz15f1 Qze6 Qzfed Qz1615 Qz1617 Qzfe6 Qz615.

Import Qz1619 Qzce2 Qzc01 Qzd50.
Import Qz1618 Qzc09 Qzc06 Qzc08 Qz10e1 Qz10e0 Qzd5d Qzd63 Qz6a5 Qzc0c Qz6aa Qz116d Qz107e.
Import Qz161a Qzd60 Qz10e4 Qzed2 Qz1180.
Import Qz1643 Qz161b.
Import Qz2e48 Qz3845 Qz1620 Qz1656 Qz1044.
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
Import Qze1 Qz23 Qz18cb Qz1773 Qzc14 Qz144c Qzc5f Qz144b Qz101e Qz1011 Qzc5b Qz81 Qz31e Qz1010 Qz1 Qz1e Qz18 Qz5 Qz3 Qze3 Qz450 Qz5d5 Qz6f8 Qz8ad Qz4f Qz159 Qz67 Qz18d3.

Import Qz104d Qz32b Qz31f Qz1c3 Qzfdf Qz51 Qz50 Qz8c Qzd4 Qz44f Qz330 Qz44a Qzfda Qz17c Qz4a.
Import Qz18d4 Qz1c2 Qz173 Qzc5a.
Import Qz18e1 Qz18e2 Qz323 Qz2ac Qz18e3 Qz41a Qz38a.
Import Qz64f Qz1443 Qzfe7 Qz600 Qz18dd Qz18d9 Qz1934 Qz3ad Qz3ac Qz3ab Qzfec Qzfea Qz64e.
Import Qz1453 Qz9e Qz18de Qz18df Qze0 Qz54.
Import Qz1454 Qz1938 Qz1939 Qz193a Qzbb3 Qzbb4 Qz1906 Qz18d5 Qz18d7 Qzb5b.
Import Qz144e Qz18b6 Qz770 Qzded Qz74 Qz150.

Import Qz193b Qz193c Qz105c Qz105e Qz1044 Qz1058 Qz710 Qzfeb.

Import Qz193d Qz104c Qzfe9.
Import Qz1947 Qz1946 Qz1128 Qz184 Qz1af.
Import Qz1948 Qz40 Qz2d2 Qz69f.
Import Qz1c Qz64.
Import Qz1949 Qz5f3 Qz1c5 Qz318.
Import Qz4f9.
Import Qz194d Qz2e49 Qz2e48 Qz1371 Qz378.
Import Qz2e4b Qz164d Qz2e4e Qz2e4f Qz1623.
Import Qz2e50 Qz194f Qz2e51 Qz2e4a Qz164b Qzfe6 Qzfc ProtectedGlobal Qz2b5 Qz382 Qz194e Qz194c Qze50 Qz1393.
Import Qz2e52 Qz1043.
Import HostMemory.
Import Qz194a Qz17c.

Import Qz2e57.

Import Qz3675 Qz3676 Qz670 Qzc08 Qz3220 Qzc0d Qz1643 Qz3677 Qz3678 Qz1104 Qz1147 Qz1767 Qz2e4a Qz194b Qz114d.
Import Qz386b Qz387d Qz386a Qz16ac Qz15bc Qz118d Qz2bf8 Qzf0d.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Lemma table_segment_size (s:S)hp tab parts b len:
directory_table_piece s hp tab 20 24 parts b len ->24<=len.
Proof.
intros(ks & ns & ord & pos & cap & _ & _ & Cap & _ & _ & [(_ & ->)|[(_ & ->)|[(_ & ->)|(_ & ->)]]]);lia.
Qed.

(* The separations the message has to re-establish for the later loop: the directory next to the
   receipt vectors and the warm rows, the account index and the witness cache next to all of them. *)
Definition reads_clear (t:S)bs pl rows n bo arr tx log buf c dir floor msg packet bytes (V:word 64->N->Prop):=
packet_catalog_with t bs pl rows n bo arr tx log buf c dir floor packet bytes
(fun hp parts records zones=>(forall b len,V b len ->catalog_protected_region parts records zones b len) /\
catalog_warm_rows t hp parts records zones msg) /\
(forall hp r,heap_ptr_at t hp ->FLOOKUP(globals t)(builder_index_name false)=Some(ValWord(table_address r)) ->
instance_ready t hp r ->apart_from V r /\
forall warm,List.Forall2(represents_block_row t msg)message_access_rows warm ->
(forall q,List.In q warm ->reusable_instance_ready t hp q) ->forall q,List.In q warm ->apart_from(instance_segments r)q) /\
forall hp w item,heap_ptr_at t hp ->witness_storage_cache t hp w item ->
forall b len,instance_segments item b len ->w2n arr+128<=w2n b ->
(forall p k,V p k ->segment_apart p k b len) /\
forall r,runtime_row t bs tx msg r ->forall q k,instance_segments r q k ->segment_apart b len q k.




(* The three separations suffice for the message site's layout. *)
End Qz387e.

Module Qz387f.
Import panLang.
Import string.
Import mlstring.
Import Base Classical.
Import words.
Import panSem.
Import Ast.
Import Qzd65 Qz8b7 Qzd4 Qz3 Qz1 Qz2e02 Qz1e6f Qz2e03 Qz2e1c Qz2e0e Qz2e1b Qz450 Qzd62 Qz44f Qz4a Qz23 Qzd52 Qz18 Qz2e0b Qz1e15 Qz2ac Qz5d5 Qz2022 Qz2e3c Qz673 Qz81 Qz8b8 Qz54 Qz55 Qz1e68 Qz2e1a Qz2e3e Qz2e11 Qz15bf Qz1e6b Qz2e0c Qz1d2a Qz1659 Qz1e63 Qz2e0f Qze3 Qzf0d Qz670 Qzd2a Qz1e Qz8f2 Qz1631.
Import Qze0 Qz3b7 Qz3b5.
Open Scope N_scope.

Import SourceSemantics.
Import panProps.

Import FunctionalExtensionality PropExtensionality.
Import Qz3050 Qzd5d Qzd5e Qze97 Qzc08 Qz15bc Qz2e2c Qz2e29 Qz2e28 Qz201a Qz171e Qz15bd Qz2026 Qz18c5 Qz2e19 Qz2e0b Qz2e0a.

(* The catalog protects the entire interval [88,bs+80). Moving its
   redundant 64-byte interval within this range does not change it. *)
Definition internal_base (bs a:word 64):=88<=w2n a /\w2n a<=w2n bs.

Lemma move_record bs pl lo rows n log bo arr builder tx r:
internal_base bs pl -> internal_base bs lo ->
apart_from(plus_tx_record(withdrawal_block_regions bs pl rows n log bo arr builder tx)tx)r ->
apart_from(plus_tx_record(withdrawal_block_regions bs lo rows n log bo arr builder tx)tx)r.
Proof.
intros P [L H] A b len c k B C.
destruct B as[[Q|[[-> ->]|Q]]|Q].
- apply A;[left;left;exact Q|exact C].
- specialize(A (n2w 88) (w2n bs+80-88) c k
(or_introl(or_intror(or_intror(or_intror(or_intror(or_intror(conj eq_refl eq_refl))))))) C).
unfold segment_apart in *;change(w2n(n2w 88:word 64))with 88 in A;lia.
- apply A;[left;right;right;exact Q|exact C].
- apply A;[right;exact Q|exact C].
Qed.

Definition packet_at {F}(bs pl:word 64)(s:state 64 F):=packet_catalog_with s bs pl.

Lemma move_packet {F} bs pl lo:internal_base bs pl -> internal_base bs lo ->
@packet_at F bs pl = @packet_at F bs lo.
Proof.
intros P L.
repeat (apply functional_extensionality_dep;intro).
unfold packet_at,packet_catalog_with,reusable_instance_group.
cbv zeta.
match goal with |- context[apart_from(plus_tx_record(withdrawal_block_regions bs pl ?rs ?n ?lg ?bo ?arr ?b ?tx) ?tx)] =>
assert(E:apart_from(plus_tx_record(withdrawal_block_regions bs pl rs n lg bo arr b tx)tx)=
apart_from(plus_tx_record(withdrawal_block_regions bs lo rs n lg bo arr b tx)tx))
by (apply functional_extensionality_dep;intro r;apply propositional_extensionality;split;
apply move_record;assumption)
end.
rewrite E;reflexivity.
Qed.

Lemma move_updates {F}(start:state 64 F) lower bo arr pl lo rows n bs ws:
internal_base bs pl -> internal_base bs lo ->
creation_updates_for start lower bo arr pl rows n bs ws =
creation_updates_for start lower bo arr lo rows n bs ws.
Proof.
intros P L.
unfold creation_updates_for,creation_publication_with,creation_replay_sites,restore_writer_sites,
creation_opened_sites,registered_driver_sites,driver_finish_writers,registered_opcode_leaf,
child_finish_sites,other_finish_site,registered_return_buffer,return_area,return_buffer_catalog,
child_deposit_publications,collection_layouts,registered_heap,runtime_registered_packet.
change (@packet_catalog_with F) with (fun s b p=>@packet_at F b p s).
cbv beta.
rewrite (@move_packet F bs pl lo P L);reflexivity.
Qed.

Lemma move_watched {F}(start:state 64 F) lower bo arr pl lo rows n bs ws:
internal_base bs pl -> internal_base bs lo ->
payment_watched_for start lower bo arr pl rows n bs ws =
payment_watched_for start lower bo arr lo rows n bs ws.
Proof.
intros P L.
unfold payment_watched_for,payment_creation_watches,creation_nonce_children,nonce_getter_effect,
nonce_site_effect,creation_call_sites,creation_plain_sites,creation_process_site,creation_restore_sites,
registered_heap,runtime_registered_packet.
change (@packet_catalog_with F) with (fun s b p=>@packet_at F b p s).
cbv beta.
rewrite (@move_packet F bs pl lo P L);reflexivity.
Qed.

Import Qz1e6e.

Lemma move_layouts {F}(start:state 64 F) lower bo arr pl lo rows n bs ws:
internal_base bs pl -> internal_base bs lo ->
creation_child_layouts_between start lower bo arr pl rows n bs ws =
creation_child_layouts_between start lower bo arr lo rows n bs ws.
Proof.
intros P L.
unfold creation_child_layouts_between,runtime_registered_packet.
change (@packet_catalog_with F) with (fun s b p=>@packet_at F b p s).
cbv beta.
rewrite (@move_packet F bs pl lo P L);reflexivity.
Qed.
End Qz387f.
