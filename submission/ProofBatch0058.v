From Candidate Require Import ProofBatch0000 ProofBatch0014 ProofBatch0005 ProofBatch0036 ProofBatch0024 ProofBatch0003 ProofBatch0007 ProofBatch0006 ProofBatch0009 ProofBatch0012 ProofBatch0027 ProofBatch0026 ProofBatch0045 ProofBatch0033 ProofBatch0013 ProofBatch0004 ProofBatch0001 ProofBatch0019 ProofBatch0046 ProofBatch0055 ProofBatch0018 ProofBatch0023 ProofBatch0022 ProofBatch0016 ProofBatch0015 ProofBatch0054 ProofBatch0041 ProofBatch0057 ProofBatch0056 ProofBatch0047 ProofBatch0037 ProofBatch0042 ProofBatch0030 ProofBatch0011 ProofBatch0034 ProofBatch0049 ProofBatch0038 ProofBatch0043 ProofBatch0035 ProofBatch0039 ProofBatch0029 ProofBatch0050 ProofBatch0040 ProofBatch0052 ProofBatch0021 ProofBatch0053 ProofBatch0051 ProofBatch0044 ProofBatch0028 ProofBatch0025 ProofBatch0008 ProofBatch0031 ProofBatch0010 ProofBatch0048 ProofBatch0032.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.HOL.src.list.src.list Require extra.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.pancake Require panLang.
From Galette.cakeml.pancake.semantics Require panSem panProps.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.cakeml.compiler.encoders.asm Require asm.
From InitE.Guest Require Ast.
From InitE.InitE Require SourceSemantics Parameters.
From Galette.cakeml.compiler.backend.proofs Require stack_removeProof.
From Galette.cakeml.compiler.backend Require backend_common.
From Galette.HOL.src.list.src Require list.
From Galette.HOL.src.combin Require combin.

Module Qzf80.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Qzf Qzd Qz1d0 Qza1 Qz483 Qz487 Qz488.
Open Scope N_scope.
Local Opaque evaluate.
Import Qza0 Qz30f Qzb0.
Fixpoint fallthrough_check(leaf:prog 64->bool)(allow:funname->bool)(p:prog 64):bool:=
if leaf p then true else match p with
|Seq a b|If _ a b=>fallthrough_check leaf allow a &&fallthrough_check leaf allow b
|Dec _ _ _ q=>fallthrough_check leaf allow q
|DecCall _ _ f _ q=>allow f &&fallthrough_check leaf allow q
|Call(Some(None,None))f _=>allow f
|_=>false end.
Section preservation.
Context {F:Type}(root:prog 64)(start:state 64 F)(P:state 64 F->Prop).
Definition fallthrough_preserves p:=forall x t,reached root start p x ->P x ->evaluate(p,x)=(None,t) ->P t.
Definition returned_invocation site f args:=forall x b ls rt rv t,reached root start site x ->P x ->
Qz1d0.entry_call x f args b ls rt ->evaluate(b,set_locals ls(dec_clock x))=(Some(panSem.Return rv),t) ->P t.
Variable transfer:forall x y,state_frame y=state_frame x ->P x ->P y.
Variables (leaf:prog 64->bool)(allow:funname->bool).
Hypothesis leaves:forall q,leaf q=true ->fallthrough_preserves q.
Hypothesis calls:forall site f args,allow f=true ->calls_here site f args ->returned_invocation site f args.
Theorem fallthrough_check_sound p:fallthrough_check leaf allow p=true ->fallthrough_preserves p.
Proof.
induction p;cbn [fallthrough_check];lazymatch goal with |-context[if leaf ?q then _ else _]=>destruct(leaf q)eqn:H;[intros _;apply leaves;exact H|]end;try discriminate.
- intros Check x t R Px E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;destruct(eval x e)as[v|]eqn:V;[|discriminate].
destruct(bool_decide _)eqn:S in E;[apply bool_decide_spec in S|discriminate].
lazymatch type of E with context[evaluate(p,?st)]=>set(en:=st)in E end.
destruct(evaluate(p,en))as[r z]eqn:B in E;injection E as -> <-.
eapply(transfer z);[reflexivity|];apply(IHp Check en z);[eapply reached_child;[exact R|eapply dec_run;eassumption]|exact(transfer x en eq_refl Px)|exact B].
- intros Check x t R Px E;apply andb_true_iff in Check as[A B];rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(p1,x))as[[r|]z]eqn:L in E;[discriminate|].
apply(IHp2 B z t);[exact(reached_child _ _ _ _ _ _ R(seq_right_run _ _ _ _ L))|apply(IHp1 A x z);[eapply reached_child;[exact R|constructor]|exact Px|exact L]|exact E].
- intros Check x t R Px E;apply andb_true_iff in Check as[A B];rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval x e)as[[[w]| |]|]eqn:V in E;try discriminate.
pose proof(branch_run e p1 p2 x w V)as Path;destruct(negb _)in E,Path;[exact(IHp1 A x t(reached_child _ _ _ _ _ _ R Path)Px E)|exact(IHp2 B x t(reached_child _ _ _ _ _ _ R Path)Px E)].
- destruct o as[[dst handler]|];try discriminate;destruct dst,handler;try discriminate.
intros Check x t R Px E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A in E;[|discriminate];destruct(lookup_code _ _ _)as[[b [ls rt]]|]eqn:L in E;[|discriminate].
destruct(clock x=?0)eqn:Tick in E;[discriminate|apply N.eqb_neq in Tick];rewrite fix_clock_evaluate in E.
destruct(evaluate(b,_))as[[r|]z]eqn:B in E;[destruct r|];try discriminate.
destruct(negb _)in E;[discriminate|injection E as <-].
eapply(transfer z);[reflexivity|];lazymatch type of R with reached _ _ ?site _=>eapply(calls site _ _ Check (conj eq_refl eq_refl) x b ls rt _ z R Px)end;[exists vs;auto|exact B].
- intros Check x t R Px E;apply andb_true_iff in Check as[Allow Check].
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A in E;[|discriminate].
destruct(lookup_code _ _ _)as[[b [ls rt]]|]eqn:L in E;[|discriminate];destruct(clock x=?0)eqn:Tick in E;[discriminate|apply N.eqb_neq in Tick];rewrite fix_clock_evaluate in E.
destruct(evaluate(b,_))as[[r|]z]eqn:B in E;[destruct r|];try discriminate.
destruct(_ && _)%bool eqn:Sh in E;[apply andb_true_iff in Sh as[S T];apply bool_decide_spec in S,T|discriminate].
lazymatch type of E with context[evaluate(p,?st)]=>set(en:=st)in E end;destruct(evaluate(p,en))as[o u]eqn:Body in E;injection E as -> <-.
lazymatch type of L with lookup_code _ ?f _=_=>lazymatch type of A with extra.OPT_MMAP _ ?args=_=>assert(Enter:Qz1d0.entry_call x f args b ls rt)by(exists vs;auto)end end.
assert(At:reached root start p en)by(eapply reached_child;[exact R|eapply continuation_run;[exact Enter|exact B|exact S|exact T]]).
eapply(transfer u);[reflexivity|];apply(IHp Check en u At);[apply(transfer z en eq_refl)|exact Body].
lazymatch type of R with reached _ _ ?site _=>eapply(calls site _ _ Allow (conj eq_refl eq_refl) x b ls rt _ z R Px)end;[exists vs;auto|exact B].
Qed.
End preservation.
End Qzf80.

Module Qzf81.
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
Import Qz6f Qzeb Qzd Qzf Qz4cf Qz4d4 Qzc4 Qz11.
Open Scope N_scope.
Import Qzb Qz1e Qz12c Qz12b Qz190 Qz136 Qz352 Qz960 Qz4ff.
Import Qz423 Qz1ba Qz9d Qz9c Qzb4 Qz22 Qz8e.
Import Qz972 Qz277 Qz27c Qz99 Qzc7 Qz1d0 Qza8 Qz278.
Import Qz982 Qze06 Qz27b Qz1d1 Qz24e Qz2e3 Qza1 Qza2 Qz4fe Qz2ce Qz36b Qz1db Qz209 Qzb0 Qz250 Qz34d Qz311 Qze07 Qz1e2.
Import Qze08.
Import alignment.
Import Qze09 Qzdac Qzdab Qz1dd Qz2ef Qz1e3 Qzaf Qz769 Qzda6 Qz191 Qz26 Qz96 Qz2d2 Qz4ae Qz2d0 Qze06 Qz15 Qz377 Qz1d0.
Import SourceSemantics Parameters.
Import Qze0a Qze05.
Import Qz4f7 Qze0c Qzddc Qzdd4 Qz1a0 Qz4f8.
Import Qz258 Qz18e Qzf0c Qzecf Qzf0e Qzdff Qze0d Qzf14 Qzf64 Qzf65 Qzf33 Qzf11 Qzf1f Qzddd Qzf67 Qz257 ProtectedGlobal Qza12 Qza0c Qza0f Qze32.
Import Qzf74 Qzf38 Qzf73 Qzf77 Qz2d4.
Import Qzf78 Qzda3.
Import Qzf76 Qzf75 Qzf57.
Import Qzf7b.
Import Qza0 Qza1.
Import Qzf7f Qz986 Qz490.
Import Qzf7d Qzf69 Qz279 Qz1d1 Qz24e Qzf7a.
Definition message_setup_state {F}(s:state 64 F) ev rec root bs pl rows n bo arr tx log builder msg fence first:=
guest_arenas s /\child_arena s rec /\startup_stack s ev rec /\child_message_links s ev msg /\
root_driver_memory s bs pl rows n bo arr tx log builder msg fence first root.
Lemma message_setup_same {F}(s t:state 64 F) ev rec root bs pl rows n bo arr tx log builder msg fence first:
memory_globals t=memory_globals s ->memaddrs t=memaddrs s ->be t=be s ->
message_setup_state s ev rec root bs pl rows n bo arr tx log builder msg fence first ->
message_setup_state t ev rec root bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros E D B ((h & f & top & Ptr & Ord) & Ar & St & Link & a & b & G).
pose proof(f_equal snd E:globals t=globals s)as Gl;split;[exists h,f,top;split;[unfold arena_pointers in *;now rewrite Gl|exact Ord]|].
split;[unfold child_arena in *;now rewrite Gl|split;[exact(startup_stack_data s t ev rec E St)|split;[exact(child_message_links_frame s t ev msg(f_equal fst E)Link)|]]].
exists a,b;exact(linked_driver_same_data s t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ E D B G).
Qed.
End Qzf81.

Module Qzf82.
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
Import Qz6f Qzeb Qzd Qzf Qz4cf Qz4d4 Qzc4 Qz11.
Open Scope N_scope.
Import Qzb Qz1e Qz12c Qz12b Qz190 Qz136 Qz352 Qz960 Qz4ff.
Import Qz423 Qz1ba Qz9d Qz9c Qzb4 Qz22 Qz8e.
Import Qz972 Qz277 Qz27c Qz99 Qzc7 Qz1d0 Qza8 Qz278.
Import Qz982 Qze06 Qz27b Qz1d1 Qz24e Qz2e3 Qza1 Qza2 Qz4fe Qz2ce Qz36b Qz1db Qz209 Qzb0 Qz250 Qz34d Qz311 Qze07 Qz1e2.
Import Qze08.
Import alignment.
Import Qze09 Qzdac Qzdab Qz1dd Qz2ef Qz1e3 Qzaf Qz769 Qzda6 Qz191 Qz26 Qz96 Qz2d2 Qz4ae Qz2d0 Qze06 Qz15 Qz377 Qz1d0.
Import SourceSemantics Parameters.
Import Qze0a Qze05.
Import Qz4f7 Qze0c Qzddc Qzdd4 Qz1a0.
Import Qz258 Qz18e Qzf0c Qzecf Qzdff Qze0d Qzf14 Qzf64 Qzf65 Qzf33 Qzf11 Qzf1f Qzddd Qzf67 Qz257 ProtectedGlobal Qza12 Qza0c Qza0f Qze32.
Import Qzf74 Qzf38 Qzf73 Qzf77 Qz2d4.
Import Qzf78 Qzda3.
Import Qzf76 Qzf75 Qzf57.
Import Qzf7b.
Import Qza0 Qza1.
Import Qzf7f Qz986 Qz490.
Import Qzf7d Qzf69 Qz279 Qz1d1 Qz24e Qzf7a.
Import Qzd9f Qzee9 Qzf81 Qz2da Qz9c Qz96 Qz4f8 Qzf0e.
Theorem message_setup_slot_frame {F}(s t:state 64 F)ev rec root bs pl rows n bo arr tx log builder msg fence first:
frame_record ev ->frame_record root ->(root=ev \/w2n ev+280<=w2n root) ->
globals t=globals s ->memaddrs t=memaddrs s ->be t=be s ->
(forall addr,(forall i,List.In i [32;64;72;184] ->addr<>(ev+n2w i)%w) ->memory t addr=memory s addr) ->
message_setup_state s ev rec root bs pl rows n bo arr tx log builder msg fence first ->
message_setup_state t ev rec root bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros Fe Fr Order Gl Dom End Mem ((hp & fp & top & Ptr & Ord) & Ar & (Ev & Cur & Empty & Stack) & (La & Lb) & a & b & G).
assert(Fields:forall off,List.In off [8;16;168;176;232] ->memory t(ev+n2w off)%w=memory s(ev+n2w off)%w).
{ intros off H;apply Mem;intros i I E;apply Qzb4.offset_equal in E;cbn in H,I;change(dimword 64)with 18446744073709551616 in *;intuition lia. }
assert(Low:forall addr,w2n addr+8<=scratchStart ->memory t addr=memory s addr).
{ intros addr H;apply Mem;intros i I;apply scratch_frame_slot_disjoint;try exact Fe;cbn in I;intuition lia. }
assert(Root:forall off,off=168 \/off=176 ->gas_cell t root off=gas_cell s root off).
{ intros off I;destruct Order as[->|Above];[apply Fields;cbn;intuition congruence|].
unfold gas_cell;apply Mem;intros i J;apply above_field_disjoint;[pose proof(proj1(proj2 Fr))as Roof;change(w2n root+280<=2965299200)in Roof;rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia|cbn in J;intuition lia]. }
assert(New:linked_driver_memory t bs pl rows n bo arr tx log builder msg fence first root a b).
{ apply(linked_driver_heap_words s t bs pl rows n bo arr tx log builder msg fence first root a b G);try assumption;intros;now rewrite Gl. }
split;[exists hp,fp,top;split;[unfold arena_pointers in *;now rewrite Gl|exact Ord]|split;[unfold child_arena in *;now rewrite Gl|split]].
- split;[unfold active_child;now rewrite Gl|split;[now rewrite Gl|split;[unfold empty_word in *;now rewrite Gl|]]].
destruct Stack as(base & sp & cap & f & upper & B & S & C & More);exists base,sp,cap,f,upper;unfold gas_cell in *;rewrite !Fields by(cbn;intuition congruence);rewrite Gl;repeat split; tauto || lia.
- split;[|exists a,b;exact New].
destruct G as(_ & (h & A & B & _) & (L & R));destruct New as(_ & (h' & A' & B' & _) & (L' & R')).
assert(W:forall off,off=168 \/off=176 ->load_table(memory t)ev off=load_table(memory s)ev off)by(intros off I;unfold load_table;rewrite Fields by(cbn;intuition congruence);reflexivity).
unfold child_message_links;rewrite !W by auto;split;congruence.
Qed.
End Qzf82.

Module Qzf83.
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
Import Qz6f Qzeb Qzd Qzf Qz4cf Qz4d4 Qzc4 Qz11.
Open Scope N_scope.
Import Qzb Qz1e Qz12c Qz12b Qz190 Qz136 Qz352 Qz960 Qz4ff.
Import Qz423 Qz1ba Qz9d Qz9c Qzb4 Qz22 Qz8e.
Import Qz972 Qz277 Qz27c Qz99 Qzc7 Qz1d0 Qza8 Qz278.
Import Qz982 Qze06 Qz27b Qz1d1 Qz24e Qz2e3 Qza1 Qza2 Qz4fe Qz2ce Qz36b Qz1db Qz209 Qzb0 Qz250 Qz34d Qz311 Qze07 Qz1e2.
Import Qze08.
Import alignment.
Import Qze09 Qzdac Qzdab Qz1dd Qz2ef Qz1e3 Qzaf Qz769 Qzda6 Qz191 Qz26 Qz96 Qz2d2 Qz4ae Qz2d0 Qze06 Qz15 Qz377 Qz1d0.
Import SourceSemantics Parameters.
Import Qze0a Qze05.
Import Qz4f7 Qze0c Qzddc Qzdd4 Qz1a0.
Import Qz258 Qz18e Qzf0c Qzecf Qzdff Qze0d Qzf14 Qzf64 Qzf65 Qzf33 Qzf11 Qzf1f Qzddd Qzf67 Qz257 ProtectedGlobal Qza12 Qza0c Qza0f Qze32.
Import Qzf74 Qzf38 Qzf73 Qzf77 Qz2d4.
Import Qzf78 Qzda3.
Import Qzf76 Qzf75 Qzf57.
Import Qzf7b.
Import Qza0 Qza1.
Import Qzf7f Qz986 Qz490.
Import Qzf7d Qzf69 Qz279 Qz1d1 Qz24e Qzf7a.
Import Qzd9f Qzee9 Qzf81 Qz2da Qz9c Qz96 Qz4f8 Qzf0e.
Import Qzf82 Qzf43 Qze15 Qze14 Qz505 Qz785 Qz487 Qzeeb.
Definition setup_leaf(p:prog 64):=(match p with panLang.Store a e=>slot_write [32;64;72;184] a e | _=>false end) ||arithmetic_read_only(arithmetic_reader 5)p.
Definition setup_effect_names:=List.map strlit ["charge_gas";"extend_memory_cost2";"warm_address";"calculate_delegation_cost";"ext_code_of";"extend_memory"].
Definition setup_read_or_effect f:=member_name setup_effect_names f ||arithmetic_reader 12 f.


Import Qz30f Qz489 Qzc4 Qz1d0.
Lemma setup_store_step {F}(s t:state 64 F)a e r ev rec root bs pl rows n bo arr tx log builder msg fence first:
frame_record ev ->frame_record root ->(root=ev \/w2n ev+280<=w2n root) ->
slot_write [32;64;72;184] a e=true ->message_setup_state s ev rec root bs pl rows n bo arr tx log builder msg fence first ->
evaluate(panLang.Store a e,s)=(r,t) ->launch_flow r ->message_setup_state t ev rec root bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros Fr Root Sep Slot P Run Flow;pose proof Run as E.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s a)as[[[addr]| |]|]eqn:A, (eval s e)as[v|]eqn:V;try solve[injection E as <- <-;contradiction].
destruct(mem_stores _ _ _ _)eqn:S in E;injection E as <- <-;[|contradiction].
destruct(checked_slot_word _ _ _ s ev addr v Slot (proj1(proj1(proj2(proj2 P)))) A V)as(i & scalar & J & -> & ->).
pose proof(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
apply(message_setup_slot_frame s _ ev rec root bs pl rows n bo arr tx log builder msg fence first Fr Root Sep (proj2(store_keeps_bindings _ _ _ _ Run)) D B);[|exact P].
intros x H;apply(proj2(proj2(stored_word _ _ _ _ _ _ A V Run)));exact(H i J).
Qed.
End Qzf83.

Module Qzf84.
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
Import Qzd5 Qzd4 Qzd Qzb0 Qzb Qz96 Qzc7 Qz136 Qz8a Qzf Qz1e Qzd9 Qzc4 Qz9c Qz9d Qz197.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz6f Qzeb Qz1e4 Qz99 Qz1bd Qz12c Qzb4 Qz1e5 Qz1e8 Qz1e9 Qz1fe Qz1e7 Qz190.
Import Qz11 Qz1ff Qz55a Qz55b Qz99a Qz1c4.
Lemma discarded_prefix_locals {F} (s t:state 64 F) f args tail ret:
evaluate(Seq(Call(Some(None,None)) f args)tail,s)=(Some(panSem.Return ret),t) ->
exists u,locals u=locals s /\evaluate(tail,u)=(Some(panSem.Return ret),t).
Proof.
intros E;destruct(seq_return_after (Call(Some(None,None)) f args) tail s t ret
(frame_statement_exit (Call(Some(None,None)) f args) eq_refl) E)as(u & R & T).
exists u;split;[exact(discard_call_locals _ _ _ _ R)|exact T].
Qed.

Theorem masked_actual_key {F}(s t:state 64 F)child ret:
FLOOKUP(globals s)(strlit "ev")=Some(ValWord child) ->
evaluate(function_body guestFn_to_address_masked,s)=(Some(panSem.Return ret),t) ->
ret=ValWord(child+n2w 240)%w.
Proof.
intros Ev Run;destruct(returned_decl _ _ _ _ _ _ _ Run)as(v & fin & Base & Body & ->).
change(eval s(gas_addr(strlit "ev")240)=Some v)in Base;rewrite(gas_address_eval s _ child 240 Ev)in Base;injection Base as <-.
destruct(discarded_prefix_locals _ _ _ _ _ _ Body)as(u & U & R1).
destruct(discarded_prefix_locals _ _ _ _ _ _ R1)as(v & V & R2).
destruct(discarded_prefix_locals _ _ _ _ _ _ R2)as(w & W & End).
assert(A:has_word w(strlit "a")(child+n2w 240)%w).
{ unfold has_word;rewrite W,V,U;apply bind_same. }
rewrite evaluate_eqn in End;cbn [evaluate_body eval]in End;rewrite A in End;
destruct(_<=?_)in End;[injection End as <- _;reflexivity|discriminate End].
Qed.
End Qzf84.

Module Qzf85.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzd Qzf Qzb Qz2da Qz258 Qz256 Qzfa Qz9f4 Qzd9e Qz3c6 Qz136 Qz96 Qz12c Qzd9f Qzda2 Qz275 Qz2c4 Qz200 Qz206 Qz1d0 Qza0.
Open Scope N_scope.
Import Parameters.
Import Qze04 Qzd80 Qzd8c Qzdfe Qz1e Qz257 ProtectedGlobal Qz255 Qz1a0 Qz9b Qz1e3.
Import Qze74 Qz361.
Import Qzc4 Qz1e8 Qz4d6 Qzee8 Qz4d0 Qz4c7 Qz12c Qz96.
Import Qzee9 Qzeeb Qze14 Qz1e2 Qz489 Qz30f Qze0d Qze13 Qz483 Qz2ef Qz160 Qz133 Qz1dd.
Import Qzeec Qzeed Qz2e8 Qz2d0 Qz200 Qzee7 Qzeb Qz6f Qz487 Qza1.
Import Qzef3 Qzef4 Qzef0 Qzef2.
Local Opaque guest_table guestAst evaluate dispatcher.
Import Qzf15 Qz506.
Import Qzf33 Qzf37 Qzf0e.
Import Qzf76 Qzf38.
Import Qz490 Qz986 Qz2e3 Qz24e Qz1d1 Qzdaa.
Import Qz1ff Qze06 Qz1e8 Qzf34 Qz1e Qz962 Qz963 Qz1e5 Qzc4 Qz9c.
Import Qzf7e Qzb0 Qz250.
Import Qz4f8 Qzf84 Qz197.
Section OperandTracking.
Variable operand_name:mlstring.
Definition tracks_to (bound:bool) k f :=
if decide(k=operand_name) then bool_decide(f=strlit "to_address_masked") else bound.
Fixpoint scanned_to fuel (p:prog 64) (bound:bool):bool:=
match fuel,p with
| S k,DecCall name _ f _ rest =>
match operand_binding_price f with Some _=>scanned_to k rest(tracks_to bound name f)|None=>bound end
| _,_=>bound end.
Lemma binding_tracks_to {F}(s mid:state 64 F)ev bound k f args:
mapped s ->active_child s ev ->binding_reaches s mid k f args ->
(bound=true ->has_word s operand_name(ev+n2w 240)%w) ->
tracks_to bound k f=true ->has_word mid operand_name(ev+n2w 240)%w.
Proof.
intros M Ev (vs & p & ls & rt & val & z & _ & L & Call & ->) Prev.
unfold tracks_to;destruct(decide _)as[->|Other].
- unfold bool_decide;destruct(decide _)as[->|D];[intros _|discriminate].
assert(Fn:FLOOKUP guest_table(strlit "to_address_masked")=Some([(strlit "v",Comb[One;One;One;One])],(function_body guestFn_to_address_masked,One)))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 M) Fn L)as ->.
pose proof(masked_actual_key (set_locals ls(dec_clock s)) z ev val Ev Call)as ->;apply bind_same.
- intro B;apply bind_other;[exact Other|exact(Prev B)].
Qed.
Theorem scanned_operands_with_to {F} fuel p root(start s t:state 64 F) ev rec ret tail n (bound:bool) bs pl rows count bo arr tx log builder msg fence first a b:
scan_message_operands fuel p=(tail,n) ->mapped s ->frame_record ev ->
linked_frame_state s ev rec bs pl rows count bo arr tx log builder msg fence first a b ->reached root start p s ->
(bound=true ->has_word s operand_name(ev+n2w 240)%w) ->
evaluate(p,s)=(Some(panSem.Return ret),t) ->
exists u last,reached root start tail u /\evaluate(tail,u)=(Some(panSem.Return ret),last) /\state_frame t=state_frame last /\
linked_frame_state u ev rec bs pl rows count bo arr tx log builder msg fence first a b /\above_active_frame s u ev /\globals u=globals s /\(scanned_to fuel p bound=true ->has_word u operand_name(ev+n2w 240)%w).
Proof.
revert p s t tail n bound;induction fuel as[|k IH];intros p s t tail n bound Scan M Fr Live Site Prev Run.
Ltac same_operands Scan s t:=injection Scan as <- <-;exists s,t;split;[assumption|split;[assumption|split;[reflexivity|split;[assumption|split;[intros addr _;reflexivity|split;[reflexivity|assumption]]]]]].
- same_operands Scan s t.
- destruct p;try solve[same_operands Scan s t].
lazymatch type of Scan with context[scan_message_operands _ (DecCall _ _ ?name _ ?q)]=>set(f:=name)in *;set(rest:=q)in * end.
cbn [scanned_to];cbn [scan_message_operands]in Scan;destruct(operand_binding_price f)as[cost|]eqn:Price;[|same_operands Scan s t].
destruct(scan_message_operands k rest)as[q consumed]eqn:Next;injection Scan as <- <-.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Run)as(vs & body & ls & rt & val & z & last & Args & Look & Call & Body & End).
pose proof(returned_continuation_reached _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Site Run Args Look Call)as At.
lazymatch type of Body with evaluate(_,?u)=_=>set(mid:=u)in * end.
lazymatch type of Site with reached _ _ (DecCall ?key _ _ ?es _) _=>assert(Bind:binding_reaches s mid key f es)by(exists vs,body,ls,rt,val,z;auto) end.
destruct(linked_operand_binding s mid _ f _ ev rec cost bs pl rows count bo arr tx log builder msg fence first a b Price M Fr Live Bind)as(New & Hi & Gl).
assert(Mid:mapped mid)by exact(mapped_preserved _ _ _ _ Call M).
pose proof(binding_tracks_to s mid ev bound _ f _ M (proj1(proj1 Live)) Bind Prev)as NextTo.
destruct(IH rest mid last q consumed _ Next Mid Fr New At NextTo Body)as(u & fin & Reach & Eval & Data & Group & High & Gend & To).
exists u,fin;split;[exact Reach|split;[exact Eval|split;[rewrite End;exact Data|split;[exact Group|]]]].
split;[intros addr H;rewrite(High addr H);exact(Hi addr H)|split;[exact(eq_trans Gend Gl)|exact To]].
Qed.

End OperandTracking.
Definition masked_operand_name (op:N):=if ((op=?242)||(op=?244))%bool then strlit "code_address0" else strlit "to".
Example call_operands_track_to:forall op,op=241 \/op=242 \/op=244 \/op=250 ->scanned_to (masked_operand_name op) 8(function_body(opcode_decl op)) false=true.
Proof. intros op [->|[->|[->| ->]]];vm_compute;reflexivity. Qed.
End Qzf85.

Module Qzf86.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz963 Qz279 Qz1dd Qz1d1 Qz24e Qz2da Qz257 Qz37d Qz163 Qza1 Qzf Qzd Qz1d0 Qz490 Qz256 Qzd6 Qz96 Qz136 Qz99 Qz12c Qz981 Qz769.
Open Scope N_scope.
Import Qz1e2 Qz27a Qz6f Qzeb Qzb Qz982 Qz984 Qz960 Qz980 Qz352 Qz795 Qz250 Qz79b Qz79c Qz248 Qz459 Qz30f Qz255 Qz22 ProtectedGlobal Qz258 Qz256 Qz2c6 Qz1d8 Qz1e6 Qzb0 Qz2e3.
Import asm.
Import panLang.
Import Qz799 Qz30f Qzc4 Qz79b.
Import Qz985 Qz505 Qz96.
Theorem expansion_cost_separates_address {F}(s:state 64 F) ev addr:
code s=guest_table ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->addr<>(ev+n2w 32)%w ->table_writes_separate expansion_cost s addr.
Proof.
intros C Ev Away;destruct expansion_cost_shape as(Body & Scalar & Globals).
apply(direct_writer_footprint cost_slot (fun _ _=>false)cost_read _ _ _ Body).
- intros p u f args b ls rt At _ Pure En;pose proof(path_code _ _ C _ _ At)as Cu.
pose proof(excluded_body any_store cost_read cost_readers_closed u f args b ls rt Cu En Pure)as Clean.
split;intros a e st dst;[intros v Reach|intro Reach];pose proof(excluded_reach any_store cost_read cost_readers_closed _ (set_locals ls(dec_clock u)) _ st Cu Clean Reach)as Bad;discriminate Bad.
- intros a e u dst v At Ok D V;apply cost_slot_address in Ok;subst a.
pose proof(proj2(reached_keeps_key _ _ (proj1 active_writer_table) _ _ _ _ C Globals At))as G.
rewrite(gas_address_eval u _ ev 32(eq_trans G Ev))in D;injection D as <-.
destruct(scoped_stores_scalar any_store cost_read cost_readers_closed expansion_cost FEMPTY Scalar s u _ e C
ltac:(intros k sh Bad;discriminate Bad) At eq_refl v V)as(w & ->).
split;[exact Away|exact Logic.I].
- intros a e st dst At Bad;discriminate Bad.
Qed.

Lemma setup_helper_globals {F}(s t:state 64 F)p r:
(p=expansion_cost \/p=function_body guestFn_charge_gas) ->code s=guest_table ->evaluate(p,s)=(r,t) ->globals t=globals s.
Proof.
intros Kind C Run;apply fmap_eq_flookup;intro k.
assert(Env:@global_env k F(arithmetic_reader 12)).
{ intros f H vs body ls rt L x y q Code Exec;pose proof(arithmetic_reader_sound 12 f H vs body ls rt L x y q Code Exec)as E;now rewrite(f_equal snd E:globals y=globals x). }
assert(Static:call_global_check k(arithmetic_reader 12)p=true)by(destruct Kind as[->| ->];vm_compute;reflexivity).
exact(full_globals_sound k _ Env p Static s t r C Run).
Qed.
End Qzf86.

Module Qzf87.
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
Import Qz6f Qzeb Qzd Qzf Qz4cf Qz4d4 Qzc4 Qz11.
Open Scope N_scope.
Import Qzb Qz1e Qz12c Qz12b Qz190 Qz136 Qz352 Qz960 Qz4ff.
Import Qz423 Qz1ba Qz9d Qz9c Qzb4 Qz22 Qz8e.
Import Qz972 Qz277 Qz27c Qz99 Qzc7 Qz1d0 Qza8 Qz278.
Import Qz982 Qze06 Qz27b Qz1d1 Qz24e Qz2e3 Qza1 Qza2 Qz4fe Qz2ce Qz36b Qz1db Qz209 Qzb0 Qz250 Qz34d Qz311 Qze07 Qz1e2.
Import Qze08.
Import alignment.
Import Qze09 Qzdac Qzdab Qz1dd Qz2ef Qz1e3 Qzaf Qz769 Qzda6 Qz191 Qz26 Qz96 Qz2d2 Qz4ae Qz2d0 Qze06 Qz15 Qz377 Qz1d0.
Import SourceSemantics Parameters.
Import Qze0a Qze05.
Import Qz4f7 Qze0c Qzddc Qzdd4 Qz1a0 Qz4f8.
Import Qz258 Qz18e Qzf0c Qzecf Qzf0e Qzdff Qze0d Qzf14 Qzf64 Qzf65 Qzf33 Qzf11 Qzf1f Qzddd Qzf67 Qz257 ProtectedGlobal Qza12 Qza0c Qza0f Qze32.
Import Qzf74 Qzf38 Qzf73 Qzf77 Qz2d4.
Import Qzf78 Qzda3.
Import Qzf76 Qzf75 Qzf57.
Import Qzf7b.
Import Qza0 Qza1.
Import Qzf7f Qz986 Qz490.
Import Qzf7d Qzf69 Qz279 Qz1d1 Qz24e Qzf7a.
Import Qzf81 Qz30f Qz489.
Import Qz255 Qzf86 Qz985 Qzf83 Qzf82 Qz256 Qz2da Qzc4.
Theorem gas_setup_invocation {F} op(s:state 64 F)ev rec root bs pl rows n bo arr tx log builder msg fence first site f args:
mapped s ->frame_record ev ->frame_record root ->(root=ev \/w2n ev+280<=w2n root) ->
(f=strlit "charge_gas" \/f=strlit "extend_memory_cost2") ->
preserves_invocation(setup_prefix op)s (fun u=>message_setup_state u ev rec root bs pl rows n bo arr tx log builder msg fence first)site f args.
Proof.
intros M Fr Root Sep Kind u body ls rt r t At Live Enter Run Flow.
pose proof(path_mapped _ _ _ _ M At)as Mu;pose proof Enter as(vs & _ & Look & _).
set(en:=set_locals ls(dec_clock u))in *;pose proof(proj1(proj1(proj2(proj2 Live))))as Ev.
assert(B:body=expansion_cost \/body=function_body guestFn_charge_gas).
{ destruct Kind as[->| ->].
- right;assert(Fn:FLOOKUP guest_table(strlit "charge_gas")=Some([(strlit "amount",One)],(function_body guestFn_charge_gas,One)))by(vm_compute;reflexivity).
exact(mapped_body _ _ _ _ _ _ _ _ _ (proj1 Mu) Fn Look).
- left;assert(Fn:FLOOKUP guest_table(strlit "extend_memory_cost2")=Some([(strlit "s1",Comb [One;One;One;One]);(strlit "n1",Comb [One;One;One;One]);(strlit "s2",Comb [One;One;One;One]);(strlit "n2",Comb [One;One;One;One])],(expansion_cost,Comb [One;One])))by(vm_compute;reflexivity).
exact(mapped_body _ _ _ _ _ _ _ _ _ (proj1 Mu) Fn Look). }
pose proof(evaluate_invariants _ _ _ _ Run)as(Dom & _ & End & _).
apply(message_setup_slot_frame u t ev rec root bs pl rows n bo arr tx log builder msg fence first Fr Root Sep (setup_helper_globals en t body r B (proj1 Mu) Run) Dom End);[|exact Live].
intros addr Away;assert(Safe:table_writes_separate body en addr).
{ destruct B as[->| ->].
- apply(expansion_cost_separates_address en ev addr (proj1 Mu) Ev);apply Away;cbn;auto.
- apply(frame_slots_separate (function_body guestFn_charge_gas) en ev (member_name []) [64;184] addr (proj1 Mu) Ev (slot_globals_checked [] 0 eq_refl) (slot_calls_checked [] _ eq_refl) eq_refl).
intros i [<-|[<-|[]]];apply Away;cbn;auto. }
exact(run_memory_cell body en addr (proj1 Mu) Safe (body,en)(reached_root _ _) (Qz256.checked_callee _ _ _ _ _ _ (proj1 Mu) Enter) r t Run).
Qed.
End Qzf87.

Module Qzf88.
Import Qza14.
Import Qza2a.
Import Qz7ca Qzb48 Qz96 Qzb49 Qzb33.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzf Qzd Qz1d0 Qz1dd Qz1d1 Qz7b4 Qz257 Qz5d5 Qz7b5 Qz7b3 Qz7d2 Qz7ce Qz7b0 Qz348 Qz34b Qzb Qz432 Qz5d4 Qz5d6 ProtectedGlobal Qz84f Qz7b1 Qz248.
Open Scope N_scope.

Import Parameters.
Import Qz9af Qz9b0 Qz9b1 Qz34e Qz7ad Qz9c8 Qzc7 Qz1e2 Qz11 Qza1 Qzc4 Qz1e.
Import Qz1e3 Qz50f Qz342 Qz9c9 Qz9d4 Qz9dd Qz4b6 Qz4b5 Qz509 Qz351 Qz15 Qz1db Qz1a0 Qz9b Qz30f Qz306.
Import SourceSemantics.
Import Qz2ef Qz26 Qz462 Qz9e1 Qz84d Qz847 Qz849 Qz848 Qz1bd Qz7f3 Qz96 Qz459 Qz15 Qz988.
Import Qz9ca Qz9d8 Qz81f.
Local Opaque guestAst guest_table.
Import Qz9d9.
Import lemmas.
Import Qz45f Qz12c Qzb Qzb0 Qzc4 Qz96 Qz9fb Qz9fa.
Import Qza02 Qz9f9 Qz342 Qz9b0 Qz9f7 Qz34e Qz637 Qza15 Qz3b0 Qz9bd Qz459 Qz2ef Qz1e2 Qz1d4 Qza1.
Import Qza1e Qza1f Qza20 Qza17.
Import Qzb2d Qzb2e.
Import Qzb4a Qzb2f.
Import Qzb4b Qzb4c Qzb66 Qzba8 Qzbe5 Qzb67 Qzba5 Qzba4 Qz6a7 Qza29 Qz45e.
Import Qzbe6 Qzbe9.
Import Qz30c Qzc82 Qzc8b Qzc8c.
Import Qzc8d Qzcb7 Qzcb8 Qzcad Qz2c1.
Import Qzcb9 Qzcbf Qzcbd Qzcc0 Qz7a5 Qzc7.
Import Qzce3 Qzce4 Qzcaf Qzc9b Qzc98 Qz24e Qz2e3 Qz50a Qz50f Qzc81 Qzaf Qz257.
Import Qzce5 Qz208 Qza16.
Import Qzce8 Qzce7 Qz2be Qzceb Qzcf0.
Import Qzcf1 Qzd39 Qzd3a Qzd3b Qzd3c Qzd3d.
Import Qzd5f Qzd5d Qzd5b Qzd60.
Import Qzd71 Qzd72 Qzcf9 Qzcfb Qzcfa Qza0.
Import Qza01 Qzc44.
Import Qzd73 Qzc45 Qza12 Qzd02 Qzcef Qzd74 Qzd69 Qzd6c.
Import Qzc42 Qz89e Qzd75 Qz5bd.
Import Qza0c Qz80c Qza11 Qz80b Qz819.
Import alignment.
Import Qzd79 Qzd78 Qzd7a Qz9a8.
Import Qzd7b Qzd7f Qzd8a Qz84b.
Import Qzd8b.
Import Qzd80 Qzd7d.
Import Qzd8c.
Import Qz192 Qzd8d Qze01 Qze00 Qzd81 Qzdff Qza0f Qz2da Qze02 Qz5cc ProtectedGlobal Qz257.
Definition delete_family:=member_name(List.map strlit ["htab_find_leaf";"memeq"]).
Definition delete_keeps k:=forallb(Qz257.entry_ok k delete_family)(functions guestAst) && keeps_key k delete_family(function_body guestFn_htab_del).
Lemma delete_globals_checked:List.forallb delete_keeps(List.map strlit ["bs";"ts";"heap_ptr";"cur_cont"])=true.
Proof. vm_compute;reflexivity. Qed.
Lemma delete_global_read {F}(s t:state 64 F)k ret:List.In k(List.map strlit ["bs";"ts";"heap_ptr";"cur_cont"]) ->
code s=guest_table ->evaluate(function_body guestFn_htab_del,s)=(Some(panSem.Return ret),t) ->FLOOKUP(globals t)k=FLOOKUP(globals s)k.
Proof.
intros I C E;pose proof delete_globals_checked as Check;rewrite forallb_forall in Check;specialize(Check k I).
apply Bool.andb_true_iff in Check as(Closed & Body);exact(run_keeps_key k delete_family Closed (_,s) C Body _ _ E).
Qed.
Import Qze5e Qze33 Qze5d Qz19f Qze2a Qze32.
Theorem runtime_message_empty_set {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first o row tab value ret:
let owns:=message_table_regions bs pl rows n bo arr tx log builder fence first in
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->List.In row(owner_rows o) ->
gas_cell s(owner_record o bs tx msg)(record_offset row)=Word tab ->mapped s ->has_word s(strlit "t")tab ->
root_known_empty s tab ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
runtime_message_tables t bs pl rows n bo arr tx log builder msg fence first /\
(forall b len a,owns b len ->contained_word b len a ->memory t a=memory s a) /\
forall a,w2n heap_limit<=w2n a ->memory t a=memory s a.
Proof.
intros owns (hp & old & fresh & warm & H & Al & Limit & BsFit & TxFit & Floor & Top & First & Bs & Ts & Block & Tx & Warm & Group & Unique & Bounds) Member Slot M T Empty V Run.
assert(Sel:exists pre item post,(old++fresh)++warm=pre++item::post /\represents_block_row s (owner_record o bs tx msg)row item).
{ destruct o;cbn[owner_rows]in Member;cbn[owner_record].
- destruct(row_binding_member _ _ _ _ _ Block Member)as(pre & item & post & -> & Binding).
exists pre,item,(post++(fresh++warm));split;[repeat rewrite <-app_assoc;reflexivity|exact Binding].
- destruct(row_binding_member _ _ _ _ _ Tx Member)as(pre & item & post & -> & Binding).
exists(old++pre),item,(post++warm);split;[repeat rewrite <-app_assoc;reflexivity|exact Binding].
- destruct(row_binding_member _ _ _ _ _ Warm Member)as(pre & item & post & -> & Binding).
exists((old++fresh)++pre),item,post;split;[repeat rewrite <-app_assoc;reflexivity|exact Binding]. }
destruct Sel as(pre & r & post & ListEq & Bind);pose proof Bind as((_ & Field) & Size & Str).
rewrite Slot in Field;injection Field as Addr. rewrite ListEq in Unique,Group.
assert(R:List.In r(pre++r::post))by(apply in_or_app;right;left;reflexivity).
pose proof(proj1(proj1 Group r R))as Ready.
assert(Arg:has_word s(strlit "t")(table_address r))by(congruence).
assert(ER:root_known_empty s(table_address r))by(congruence).
destruct(empty_linked_set s t hp r value ret Ready ER M Arg V Run)as(Glob & (B & Wi & Wide & Contents) & Linked).
pose proof(empty_set_preserves_segment s t hp r value ret Ready ER M Arg V Run)as Writes.
pose proof(proj1(evaluate_invariants _ _ _ _ Run))as Dom.
destruct(runtime_segment_member s t hp owns pre r post Group Unique Dom (proj1(proj2(proj2(evaluate_invariants _ _ _ _ Run)))) Writes Contents)as(Kept & W).
assert(High:forall a,w2n heap_limit<=w2n a ->memory t a=memory s a).
{ intros a Big;apply(Writes a 8 a);[|unfold contained_word;lia].
apply(proj1(apart_as_segments (fun b len=>b=a /\len=8)r));[|exact(conj eq_refl eq_refl)].
intros b len c width [-> ->] Seg;right.
destruct Ready as(Base & Width & Step & Rep);destruct(reusable_table_contents_segments s hp _ _ _ _ Rep Base Step c width Seg)as(_ & _ & End);lia. }
split;[|exact(conj W High)];rewrite <-ListEq in Kept,Unique.
assert(BsR:owns bs 80)by(left;left;left;auto).
assert(TxR:owns tx 72)by(left;right;auto).
assert(MsgR:owns fence(w2n first-w2n fence))by(right;auto).
assert(Bframe:table_bindings_frame s t bs 80).
{ split;[exact Dom|intros c C;apply(W bs 80 c);[exact BsR|exact C]]. }
assert(Tframe:table_bindings_frame s t tx 72).
{ split;[exact Dom|intros c C;apply(W tx 72 c);[exact TxR|exact C]]. }
assert(Mframe:table_bindings_frame s t msg 176).
{ split;[exact Dom|intros c [L E];apply(W fence (w2n first-w2n fence)c);[exact MsgR|split;lia]]. }
exists hp,old,fresh,warm.
assert(Ptr:heap_ptr_at t hp)by(unfold heap_ptr_at;rewrite Glob;exact H).
split;[exact Ptr|split;[exact Al|split;[exact Limit|split;[exact BsFit|split;[exact TxFit|split;[exact Floor|split;[exact Top|split;[exact First|]]]]]]]].
split;[rewrite Glob;exact Bs|split;[rewrite Glob;exact Ts|]].
split.
- apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|exact Bframe|exact Block].
intros row0 InR;apply in_app_or in InR as[Old|[<-|[]]];[exact(planned_offsets _ _ block_rows_checked _ Old)|reflexivity].
- split.
+ apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|exact Tframe|exact Tx].
intros row0 InR;unfold tx_rows in InR;cbn[List.In]in InR;repeat destruct InR as[<-|InR];try contradiction;reflexivity || (vm_compute;discriminate).
+ split.
* apply(transfer_table_bindings s t msg _ _ 176 ltac:(pose proof(w2n_lt hp);lia));[|exact Mframe|exact Warm].
intros row0 [<-|[<-|[]]];vm_compute;discriminate.
* exact(conj Kept(conj Unique Bounds)).
Qed.
End Qzf88.

Module Qzf89.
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
Import Qz6f Qzeb Qzd Qzf Qz4cf Qz4d4 Qzc4 Qz11.
Open Scope N_scope.
Import Qzb Qz1e Qz12c Qz12b Qz190 Qz136 Qz352 Qz960 Qz4ff.
Import Qz423 Qz1ba Qz9d Qz9c Qzb4 Qz22 Qz8e.
Import Qz972 Qz277 Qz27c Qz99 Qzc7 Qz1d0 Qza8 Qz278.
Import Qz982 Qze06 Qz27b Qz1d1 Qz24e Qz2e3 Qza1 Qza2 Qz4fe Qz2ce Qz36b Qz1db Qz209 Qzb0 Qz250 Qz34d Qz311 Qze07 Qz1e2.
Import Qze08.
Import alignment.
Import Qze09 Qzdac Qzdab Qz1dd Qz2ef Qz1e3 Qzaf Qz769 Qzda6 Qz191 Qz26 Qz96 Qz2d2 Qz4ae Qz2d0 Qze06 Qz15 Qz377 Qz1d0.
Import SourceSemantics Parameters.
Import Qze0a Qze05.
Import Qz4f7 Qze0c Qzddc Qzdd4 Qz1a0.
Import Qz258 Qz18e Qzf0c Qzecf Qzf0e Qzdff Qze0d Qzf14 Qzf64 Qzf65 Qzf33 Qzf11 Qzf1f Qzddd Qzf67 Qz257 ProtectedGlobal Qza0c Qza0f Qze32.
Import Qzf74 Qzf38 Qzf73 Qzf77 Qz2d4.
Import Qzf78 Qzda3.
Import Qzf76 Qzf75 Qzf57.
Import Qzf7b.
Import Qza0 Qza1.
Import Qzf7f Qz986 Qz490.
Import Qzf7d Qzf69 Qz279 Qz1d1 Qz24e Qzf7a.
Import Qzf80 Qz2da Qzf81 Qzf83 Qz30f Qz489.
Import Qze33 Qze5d Qzf88 Qze02 Qze6a Qzd80 Qz848 Qz19f Qza12 Qz819 Qzd7d Qz4f8 Qzd9f.
Theorem first_warm_account_setup {F}(s t:state 64 F) ev rec root bs pl rows n bo arr tx log builder msg fence first value ret:
frame_record ev ->frame_record root ->mapped s ->
let tab:=load_table(memory s)ev 168 in
message_setup_state s ev rec root bs pl rows n bo arr tx log builder msg fence first ->
root_known_empty s tab ->has_word s(strlit "t")tab ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
message_setup_state t ev rec root bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros EvFr Fr M tab ((hp0 & fp & top & Ptr & Ord) & Ar & (Ev & Cur & Empty & Stack) & (Av & Sv) & a & b & Tables & (floor & Rows) & (A & B)) Zero Tab Val Run.
destruct(rebase_child_rows s bs pl rows n bo arr tx log builder msg fence first root floor a b Tables Rows A B)as(hp & H & Al & Limit & Pa & Pb & Wa & Wb & Ra & Rb & Apart & Ca & Cb).
assert(Addr:table_address a=tab)by(unfold tab;congruence).
assert(Field:gas_cell s msg 152=panSem.Word tab)by(unfold tab;rewrite Av;apply load_cell_word).
pose proof(runtime_message_empty_set s t bs pl rows n bo arr tx log builder msg fence first warm_fields (Build_record_table 152 20 24 4) tab value ret Tables (or_introl eq_refl) Field M Tab Zero Val Run)as(New & Regions & High).
rewrite <-Addr in Zero,Tab;destruct(empty_linked_set s t hp a value ret (proj1 Ra) Zero M Tab Val Run)as(Gl & RaT).
pose proof(empty_set_preserves_segment s t hp a value ret (proj1 Ra) Zero M Tab Val Run)as SeparatedRanges.
pose proof(evaluate_invariants _ _ _ _ Run)as(D & _ & Byte & _).
pose proof(truncate_row_segments s t hp b Rb D Byte(fun base len addr Seg=>SeparatedRanges base len addr (proj1(apart_as_segments _ _)Apart base len Seg)))as RbT.
assert(Word:forall child,frame_record child ->forall i,i<=272 ->memory t(child+n2w i)%w=memory s(child+n2w i)%w).
{ intros child(Floor & Roof & _) i Small;change(w2n child+280<=2965299200)in Roof;apply High;change(scratchStart<=w2n(child+n2w i)%w);rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia. }
assert(Msg:forall i,i<=160 ->memory t(msg+n2w i)%w=memory s(msg+n2w i)%w).
{ intros i Bound;destruct Tables as(h & old & fresh & warm & _ & _ & _ & _ & _ & Floor & End & _).
apply(Regions fence (w2n first-w2n fence));[right;auto|unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt first);lia);lia]. }
split;[exists hp0,fp,top;split;[unfold arena_pointers in *;now rewrite Gl|exact Ord]|split;[unfold child_arena in *;now rewrite Gl|split]].
- split;[unfold active_child;now rewrite Gl|split;[now rewrite Gl|split;[unfold empty_word in *;now rewrite Gl|]]].
destruct Stack as(base & sp & cap & f & upper & S1 & S2 & S3 & Rest);exists base,sp,cap,f,upper;unfold gas_cell in *;rewrite !(Word ev EvFr) by lia;rewrite Gl;auto 8.
- split;[unfold child_message_links,load_table in *;rewrite !(Word ev EvFr),!Msg by lia;auto|].
exists a,b;split;[exact New|split].
+ exists hp;unfold child_access_rows,load_table;rewrite !(Word root Fr) by lia;exact(conj Pa(conj Pb(conj Wa(conj Wb(conj RaT(conj RbT(conj Apart(conj Ca Cb)))))))).
+ unfold child_message_links,load_table in *;rewrite !(Word root Fr),!Msg by lia;auto.
Qed.
End Qzf89.

Module Qzf8a.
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
Import Qzd Qzb Qzf Qzb0 Qz6f Qzeb Qz19e Qz1b5 Qz1ae Qz1e Qzfc Qz175 Qz191 Qz12c Qzc4.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1a0 Qz19b Qz96 Qz9b Qz9c Qz9d Qz99 Qzc7 Qzc4 Qz8a Qzf Qzd Qz19d Qz199 Qzb4 Qz197 Qz22 Qz136 Qzfe Qzd5.
Import Qz19c Qzd6 Qz1b5 Qz1b6 Qz1b9.
Import Qz1ba.
Import Qz1bb Qz1b7.
Import Qz195 Qz19a.
Import Qz1bd Qz1bc.
Import Qz1be Qz1bf.
Import Qz1c0.
Import Qz510.
Import Qz511 Qz1ad Qz1b8 Qz19f Qz192 Qza0.
Import Qz519 Qz517 Qz1ac Qz1a1 Qz51d Qz51c Qz1ab.
Import Parameters.
Import Qz51e Qz525 Qz524 Qz1aa.
Import Qz198 Qz52c Qz515.
Import Qza0f Qza10 Qza0d Qza0e Qza0c.
Import alignment.
Import Qza12 Qza13 Qzd81 Qze03 Qza0f Qz592 Qze19 Qze02 Qzd80 Qzc45.
Import Qzd90 Qz53c Qz55d Qz531 Qze1a Qze1b Qze1c Qza0d Qze1e Qz53d Qz318 Qze00 Qze24 Qz537.
Import Qze25 Qze2c Qze29 Qze1f.
Import Qze2d Qz19f Qz525.
Import Qze2e Qze2f Qze32 Qze2a.
Import Qze33 Qz55b.
Import Qze35 Qze52 Qze4e Qze51 Qz80c Qz80b Qz817 Qzdff.
Definition table_insertion_space {F}(s:state 64 F)(tab:word 64):=
gas_cell s tab 72<>Word(n2w 0) \/gas_cell s tab 64<>gas_cell s tab 80.
Theorem separated_set_with_room {F}(s t:state 64 F)hp r key value ret:
let a:=table_arrays_at r in let tab:=table_address r in let size:=table_bytes r in
truncate_row s hp r ->table_insertion_space s tab ->separated_query tab(array_order a)(array_capacity a)key size ->
w2n key+size<=dimword 64 ->mapped s ->has_word s(strlit "t")tab ->has_word s(strlit "key")key ->
FLOOKUP(locals s)(strlit "value")=Some(Val value) ->evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
truncate_row t hp r.
Proof.
intros a tab size (Ready & Shape) Space Sep Fit M T K V Run.
destruct Shape as[Empty|(pos & frontier & live & tag & slots & root & Pos & Row)];[exact(proj2(empty_linked_set s t hp r value ret Ready Empty M T V Run))|].
set(cap:=array_capacity a).
assert(Spare:~(slots=[] /\w2n frontier=cap)).
{ intros(-> & Full);pose proof(proj1(proj2 Row))as Head.
pose proof(proj2(Head 72 (n2w 0) (or_introl eq_refl)))as Free.
pose proof(proj2(Head 64 frontier (or_intror(or_introl eq_refl))))as Next.
pose proof(proj2(Head 80 (n2w cap) (or_intror(or_intror(or_introl eq_refl)))))as Cap.
destruct Space as[No|No];apply No;[exact Free|unfold tab;rewrite Next,Cap,<-Full;now rewrite n2w_w2n]. }
pose proof Row as(Lay & Head & Pool & Bal & Nx & Rest);change(0<w2n frontier<=cap)in Nx.
assert(Room:allocation_room frontier slots cap).
{ intro E;subst slots;assert(Ne:w2n frontier<>cap)by tauto.
unfold pool_balance in Bal;assert(Z:(w2n pos=?0)=false)by(apply N.eqb_neq;lia);rewrite Z in Bal;change(w2n frontier=2*w2n pos+0)in Bal.
unfold cap,array_capacity in *;lia. }
destruct Ready as(Base & Width & Step & Min & Ak & An & Ao & End & Rep).
destruct(public_nongrowing_set s t r pos frontier live tag slots root value key ret Base An Pos Row Room Sep Fit M T V K Width Run)as[Old|(p & d & New)].
+ split;[exact(conj Base(conj Width(conj Step(linked_contents t r hp _ _ _ _ _ _ Min Ak An Ao End Pos Old))))|right;do 6 eexists;exact(conj Pos Old)].
+ pose proof Lay as((_ & _ & Limit) & _ & _ & Bound & _);change(w2n heap_limit)with 2952790016 in Limit.
assert(P:0<w2n(pos+n2w 1)%w)by(rewrite frame_slot_offset;[lia|change(dimword 64)with 18446744073709551616;lia]).
split;[exact(conj Base(conj Width(conj Step(linked_contents t r hp _ _ _ _ _ _ Min Ak An Ao End P New))))|right;do 6 eexists;exact(conj P New)].
Qed.
End Qzf8a.

Module Qzf8b.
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
Import Qz6f Qzeb Qzd Qzf Qz4cf Qz4d4 Qzc4 Qz11.
Open Scope N_scope.
Import Qzb Qz1e Qz12c Qz12b Qz190 Qz136 Qz352 Qz960 Qz4ff.
Import Qz423 Qz1ba Qz9d Qz9c Qzb4 Qz22 Qz8e.
Import Qz972 Qz277 Qz27c Qz99 Qzc7 Qz1d0 Qza8 Qz278.
Import Qz982 Qze06 Qz27b Qz1d1 Qz24e Qz2e3 Qza1 Qza2 Qz4fe Qz2ce Qz36b Qz1db Qz209 Qzb0 Qz250 Qz34d Qz311 Qze07 Qz1e2.
Import Qze08.
Import alignment.
Import Qze09 Qzdac Qzdab Qz1dd Qz2ef Qz1e3 Qzaf Qz769 Qzda6 Qz191 Qz26 Qz96 Qz2d2 Qz4ae Qz2d0 Qze06 Qz15 Qz377 Qz1d0.
Import SourceSemantics Parameters.
Import Qze0a Qze05.
Import Qz4f7 Qze0c Qzddc Qzdd4 Qz1a0.
Import Qz258 Qz18e Qzf0c Qzecf Qzf0e Qzdff Qze0d Qzf14 Qzf64 Qzf65 Qzf33 Qzf11 Qzf1f Qzddd Qzf67 Qz257 ProtectedGlobal Qza0c Qza0f Qze32.
Import Qzf74 Qzf38 Qzf73 Qzf77 Qz2d4.
Import Qzf78 Qzda3.
Import Qzf76 Qzf75 Qzf57.
Import Qzf7b.
Import Qza0 Qza1.
Import Qzf7f Qz986 Qz490.
Import Qzf7d Qzf69 Qz279 Qz1d1 Qz24e Qzf7a.
Import Qzf80 Qz2da Qzf81 Qzf83 Qz30f Qz489.
Import Qz9b Qze33 Qze5d Qzf88 Qze02 Qze6a Qzd80 Qz848 Qz19f Qza12 Qz819 Qzd7d Qz4f8 Qzd9f.
Import Qz7f5 Qz382 Qz432.
Definition setter_layout_keys:=List.map strlit ["bs";"ts";"frame_mem_ptr";"scratch_ptr";"ev";"cur_cont";"evm_empty"].
Example setter_layout_check:forallb(fun k=>call_global_check k(preserves_key k 8)(function_body guestFn_htab_set))setter_layout_keys=true.
Proof. vm_compute;reflexivity. Qed.
Theorem setter_layout_globals {F}(s t:state 64 F)hp ret:
mapped s ->heap_ptr_at s hp ->aligned 3 hp ->w2n hp<=w2n heap_limit ->
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
(forall k,List.In k setter_layout_keys ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) /\
exists stop,heap_ptr_at t stop /\aligned 3 stop /\w2n hp<=w2n stop<=w2n heap_limit.
Proof.
intros M Hp Al Cap Run;split.
- intros k In;exact(full_globals_sound k _ (preserves_key_sound k 8) _ ((proj1(forallb_forall _ _))setter_layout_check k In) s t _ (proj1 M) Run).
- destruct(setter_keeps_frontier(w2n hp)s t _ M (ex_intro _ hp(conj Hp(conj(N.le_refl _)Cap)))Run Logic.I)as(stop & H & Bounds).
destruct(setter_keeps_heap_alignment s t _ M (ex_intro _ hp(conj Hp Al))Run Logic.I)as(h & A & B).
rewrite H in A;injection A as <-;exists stop;auto.
Qed.
End Qzf8b.

Module Qzf8c.
Import Qza14.
Import Qza2a.
Import Qz7ca Qzb48 Qz96 Qzb49 Qzb33.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzf Qzd Qz1d0 Qz1dd Qz1d1 Qz7b4 Qz257 Qz5d5 Qz7b5 Qz7b3 Qz7d2 Qz7ce Qz7b0 Qz348 Qz34b Qzb Qz432 Qz5d4 Qz5d6 ProtectedGlobal Qz84f Qz7b1 Qz248.
Open Scope N_scope.

Import Parameters.
Import Qz9af Qz9b0 Qz9b1 Qz34e Qz7ad Qz9c8 Qzc7 Qz1e2 Qz11 Qza1 Qzc4 Qz1e.
Import Qz1e3 Qz50f Qz342 Qz9c9 Qz9d4 Qz9dd Qz4b6 Qz4b5 Qz509 Qz351 Qz15 Qz1db Qz1a0 Qz9b Qz30f Qz306.
Import SourceSemantics.
Import Qz2ef Qz26 Qz462 Qz9e1 Qz84d Qz847 Qz849 Qz848 Qz1bd Qz7f3 Qz96 Qz459 Qz15 Qz988.
Import Qz9ca Qz9d8 Qz81f.
Local Opaque guestAst guest_table.
Import Qz9d9.
Import lemmas.
Import Qz45f Qz12c Qzb Qzb0 Qzc4 Qz96 Qz9fb Qz9fa.
Import Qza02 Qz9f9 Qz342 Qz9b0 Qz9f7 Qz34e Qz637 Qza15 Qz3b0 Qz9bd Qz459 Qz2ef Qz1e2 Qz1d4 Qza1.
Import Qza1e Qza1f Qza20 Qza17.
Import Qzb2d Qzb2e.
Import Qzb4a Qzb2f.
Import Qzb4b Qzb4c Qzb66 Qzba8 Qzbe5 Qzb67 Qzba5 Qzba4 Qz6a7 Qza29 Qz45e.
Import Qzbe6 Qzbe9.
Import Qz30c Qzc82 Qzc8b Qzc8c.
Import Qzc8d Qzcb7 Qzcb8 Qzcad Qz2c1.
Import Qzcb9 Qzcbf Qzcbd Qzcc0 Qz7a5 Qzc7.
Import Qzce3 Qzce4 Qzcaf Qzc9b Qzc98 Qz24e Qz2e3 Qz50a Qz50f Qzc81 Qzaf Qz257.
Import Qzce5 Qz208 Qza16.
Import Qzce8 Qzce7 Qz2be Qzceb Qzcf0.
Import Qzcf1 Qzd39 Qzd3a Qzd3b Qzd3c Qzd3d.
Import Qzd5f Qzd5d Qzd5b Qzd60.
Import Qzd71 Qzd72 Qzcf9 Qzcfb Qzcfa Qza0.
Import Qza01 Qzc44.
Import Qzd73 Qzc45 Qza12 Qzd02 Qzcef Qzd74 Qzd69 Qzd6c.
Import Qzc42 Qz89e Qzd75 Qz5bd.
Import Qza0c Qz80c Qza11 Qz80b Qz819.
Import alignment.
Import Qze00 Qzd81 Qzd8d Qza0f Qz3c6.
Import Qzdff.
Theorem bounded_segment_member {F}(s t:state 64 F)hp stop owns prefix r suffix:
let members:=prefix++r::suffix in
reusable_instance_group s hp owns members ->List.NoDup(map table_address members) ->
w2n hp<=w2n stop ->(forall b n,owns b n ->88<=w2n b /\24<=n /\w2n b+n<=w2n hp) ->
memaddrs t=memaddrs s ->be t=be s ->(forall b n a,88<=w2n b /\24<=n /\w2n b+n<=w2n hp ->table_outside_segment b n (table_address r)(array_keys(table_arrays_at r))(array_nodes(table_arrays_at r))(array_order(table_arrays_at r))(array_capacity(table_arrays_at r))(table_stride r) ->contained_word b n a ->memory t a=memory s a) ->
reusable_table_contents t stop(table_address r)(table_bytes r)(table_stride r)(table_arrays_at r) ->
reusable_instance_group t stop owns members /\
forall b n a,owns b n ->contained_word b n a ->memory t a=memory s a.
Proof.
intros members(Items & Pairs) Unique Le Bounds Dom Byte Writes New.
assert(R:List.In r members)by(unfold members;apply in_or_app;right;left;reflexivity).
split.
- split;[|exact Pairs];intros q Q;destruct(Items q Q)as((Base & Width & Wide & Rep) & Apart);split;[|exact Apart].
split;[exact Base|split;[exact Width|split;[exact Wide|]]].
destruct(classical_dec(q=r))as[->|Other];[exact New|].
assert(InRest:List.In q(prefix++suffix)).
{ unfold members in Q;apply in_app_or in Q as[Left|[Eq|Right]];apply in_or_app;auto;congruence. }
assert(Diff:table_address r<>table_address q).
{ intro Eq;unfold members in Unique;rewrite map_app in Unique;cbn[map]in Unique.
apply(List.NoDup_remove_2 (map table_address prefix)(map table_address suffix)(table_address r) Unique);rewrite <-map_app,Eq;apply in_map;exact InRest. }
apply(reusable_contents_frame s t hp stop _ _ _ (table_lanes q)_ Rep Le Width eq_refl Dom Byte).
intros b n a Seg Cell;apply(Writes b n a);[exact(reusable_table_contents_segments s hp _ _ _ _ Rep Base Wide b n Seg)|exact(proj1(apart_as_segments _ _)(Pairs r q R Q Diff)b n Seg)|exact Cell].
- intros b n a O Cell;apply(Writes b n a);[exact(Bounds b n O)|exact(proj1(apart_as_segments _ _)(proj2(Items r R))b n O)|exact Cell].
Qed.
End Qzf8c.

Module Qzf8d.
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
Import Qz6f Qzeb Qzd Qzf Qz4cf Qz4d4 Qzc4 Qz11.
Open Scope N_scope.
Import Qzb Qz1e Qz12c Qz12b Qz190 Qz136 Qz352 Qz960 Qz4ff.
Import Qz423 Qz1ba Qz9d Qz9c Qzb4 Qz22 Qz8e.
Import Qz972 Qz277 Qz27c Qz99 Qzc7 Qz1d0 Qza8 Qz278.
Import Qz982 Qze06 Qz27b Qz1d1 Qz24e Qz2e3 Qza1 Qza2 Qz4fe Qz2ce Qz36b Qz1db Qz209 Qzb0 Qz250 Qz34d Qz311 Qze07 Qz1e2.
Import Qze08.
Import alignment.
Import Qze09 Qzdac Qzdab Qz1dd Qz2ef Qz1e3 Qzaf Qz769 Qzda6 Qz191 Qz26 Qz96 Qz2d2 Qz4ae Qz2d0 Qze06 Qz15 Qz377 Qz1d0.
Import SourceSemantics Parameters.
Import Qze0a Qze05.
Import Qz4f7 Qze0c Qzddc Qzdd4 Qz1a0.
Import Qz258 Qz18e Qzf0c Qzecf Qzf0e Qzdff Qze0d Qzf14 Qzf64 Qzf65 Qzf33 Qzf11 Qzf1f Qzddd Qzf67 Qz257 ProtectedGlobal Qze32.
Import Qzf74 Qzf38 Qzf73 Qzf77 Qz2d4.
Import Qzf78 Qzda3.
Import Qzf76 Qzf75 Qzf57.
Import Qzf7b.
Import Qza0 Qza1.
Import Qzf7f Qz986 Qz490.
Import Qzf7d Qzf69 Qz279 Qz1d1 Qz24e Qzf7a.
Import Qzf80 Qz2da Qzf81 Qzf83 Qz30f Qz489.
Import Qz9b Qze33 Qze5d Qzf88 Qze02 Qze6a Qzd80 Qz848 Qz19f Qza12 Qz819 Qzd7d Qz4f8 Qzd9f.
Import Qz84d Qz84b Qzd7b Qzd81 Qzf8c Qzf0f Qze5e Qza0f Qz89e Qzc45 Qza0c.
Theorem runtime_member_after_set {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first o row r hp stop:
let owns:=message_table_regions bs pl rows n bo arr tx log builder fence first in
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->
List.In row(owner_rows o) ->gas_cell s(owner_record o bs tx msg)(record_offset row)=Word(table_address r) ->
heap_ptr_at s hp ->heap_ptr_at t stop ->aligned 3 stop ->w2n hp<=w2n stop<=w2n heap_limit ->
reusable_instance_ready s hp r -> reusable_instance_ready t stop r ->memaddrs t=memaddrs s ->be t=be s ->
FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") ->
(forall base bytes addr,88<=w2n base /\24<=bytes /\w2n base+bytes<=w2n hp ->
table_outside_segment base bytes(table_address r)(array_keys(table_arrays_at r))(array_nodes(table_arrays_at r))(array_order(table_arrays_at r))(array_capacity(table_arrays_at r))(table_stride r) ->contained_word base bytes addr ->memory t addr=memory s addr) ->
runtime_message_tables t bs pl rows n bo arr tx log builder msg fence first /\
forall base bytes addr,owns base bytes ->contained_word base bytes addr ->memory t addr=memory s addr.
Proof.
intros owns (h & old & fresh & warm & H & Al & Limit & BsFit & TxFit & Floor & Top & First & Bs & Ts & Block & Tx & Warm & Group & Unique & Bounds) Member Slot Hp Ptr Ast (Le & Lim) Ready New Dom Byte Bg Tg Writes.
unfold heap_ptr_at in H,Hp;rewrite Hp in H;injection H as <-.
assert(Sel:exists pre item post,(old++fresh)++warm=pre++item::post /\represents_block_row s (owner_record o bs tx msg)row item).
{ destruct o;cbn[owner_rows]in Member;cbn[owner_record].
- destruct(row_binding_member _ _ _ _ _ Block Member)as(pre & item & post & -> & Binding).
exists pre,item,(post++(fresh++warm));split;[repeat rewrite <-app_assoc;reflexivity|exact Binding].
- destruct(row_binding_member _ _ _ _ _ Tx Member)as(pre & item & post & -> & Binding).
exists(old++pre),item,(post++warm);split;[repeat rewrite <-app_assoc;reflexivity|exact Binding].
- destruct(row_binding_member _ _ _ _ _ Warm Member)as(pre & item & post & -> & Binding).
exists((old++fresh)++pre),item,post;split;[repeat rewrite <-app_assoc;reflexivity|exact Binding]. }
destruct Sel as(pre & actual & post & ListEq & Bind);pose proof Bind as((_ & Field) & Sz & Str).
rewrite Slot in Field;injection Field as Ident;rewrite ListEq in Unique,Group.
assert(R:List.In actual(pre++actual::post))by(apply in_or_app;right;left;reflexivity).
pose proof(proj1(proj1 Group actual R))as Actual.
assert(Eq:r=actual)by(eapply reusable_address_unique;[exact Ready|exact Actual|congruence]);subst actual.
destruct(bounded_segment_member s t hp stop owns pre r post Group Unique Le Bounds Dom Byte Writes (proj2(proj2(proj2 New))))as(Kept & W).
split;[|exact W];rewrite <-ListEq in Kept,Unique.
assert(BsR:owns bs 80)by(left;left;left;auto).
assert(TxR:owns tx 72)by(left;right;auto).
assert(MsgR:owns fence(w2n first-w2n fence))by(right;auto).
assert(Bframe:table_bindings_frame s t bs 80).
{ split;[exact Dom|intros c C;apply(W bs 80 c);[exact BsR|exact C]]. }
assert(Tframe:table_bindings_frame s t tx 72).
{ split;[exact Dom|intros c C;apply(W tx 72 c);[exact TxR|exact C]]. }
assert(Mframe:table_bindings_frame s t msg 176).
{ split;[exact Dom|intros c [L E];apply(W fence (w2n first-w2n fence)c);[exact MsgR|split;lia]]. }
exists stop,old,fresh,warm.
split;[exact Ptr|split;[exact Ast|split;[exact Lim|split;[exact BsFit|split;[exact TxFit|split;[exact Floor|split;[exact Top|split;[lia|]]]]]]]].
split;[rewrite Bg;exact Bs|split;[rewrite Tg;exact Ts|]].
split.
- apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|exact Bframe|exact Block].
intros row0 InR;apply in_app_or in InR as[Old|[<-|[]]];[exact(planned_offsets _ _ block_rows_checked _ Old)|reflexivity].
- split.
+ apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|exact Tframe|exact Tx].
intros row0 InR;unfold tx_rows in InR;cbn[List.In]in InR;repeat destruct InR as[<-|InR];try contradiction;reflexivity || (vm_compute;discriminate).
+ split.
* apply(transfer_table_bindings s t msg _ _ 176 ltac:(pose proof(w2n_lt hp);lia));[|exact Mframe|exact Warm].
intros row0 [<-|[<-|[]]];vm_compute;discriminate.
* split;[exact Kept|split;[exact Unique|intros b len Ow;specialize(Bounds b len Ow);lia]].
Qed.
End Qzf8d.

Module Qzf8e.
Import Qza14.
Import Qza2a.
Import Qz7ca Qzb48 Qz96 Qzb49 Qzb33.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzf Qzd Qz1d0 Qz1dd Qz1d1 Qz7b4 Qz257 Qz5d5 Qz7b5 Qz7b3 Qz7d2 Qz7ce Qz7b0 Qz348 Qz34b Qzb Qz432 Qz5d4 Qz5d6 ProtectedGlobal Qz84f Qz7b1 Qz248.
Open Scope N_scope.

Import Parameters.
Import Qz9af Qz9b0 Qz9b1 Qz34e Qz7ad Qz9c8 Qzc7 Qz1e2 Qz11 Qza1 Qzc4 Qz1e.
Import Qz1e3 Qz50f Qz342 Qz9c9 Qz9d4 Qz9dd Qz4b6 Qz4b5 Qz509 Qz351 Qz15 Qz1db Qz1a0 Qz9b Qz30f Qz306.
Import SourceSemantics.
Import Qz2ef Qz26 Qz462 Qz9e1 Qz84d Qz847 Qz849 Qz848 Qz1bd Qz7f3 Qz96 Qz459 Qz15 Qz988.
Import Qz9ca Qz9d8 Qz81f.
Local Opaque guestAst guest_table.
Import Qz9d9.
Import lemmas.
Import Qz45f Qz12c Qzb Qzb0 Qzc4 Qz96 Qz9fb Qz9fa.
Import Qza02 Qz9f9 Qz342 Qz9b0 Qz9f7 Qz34e Qz637 Qza15 Qz3b0 Qz9bd Qz459 Qz2ef Qz1e2 Qz1d4 Qza1.
Import Qza1e Qza1f Qza20 Qza17.
Import Qzb2d Qzb2e.
Import Qzb4a Qzb2f.
Import Qzb4b Qzb4c Qzb66 Qzba8 Qzbe5 Qzb67 Qzba5 Qzba4 Qz6a7 Qza29 Qz45e.
Import Qzbe6 Qzbe9.
Import Qz30c Qzc82 Qzc8b Qzc8c.
Import Qzc8d Qzcb7 Qzcb8 Qzcad Qz2c1.
Import Qzcb9 Qzcbf Qzcbd Qzcc0 Qz7a5 Qzc7.
Import Qzce3 Qzce4 Qzcaf Qzc9b Qzc98 Qz24e Qz2e3 Qz50a Qz50f Qzc81 Qzaf Qz257.
Import Qzce5 Qz208 Qza16.
Import Qzce8 Qzce7 Qz2be Qzceb Qzcf0.
Import Qzcf1 Qzd39 Qzd3a Qzd3b Qzd3c Qzd3d.
Import Qzd5f Qzd5d Qzd5b Qzd60.
Import Qzd71 Qzd72 Qzcf9 Qzcfb Qzcfa Qza0.
Import Qza01 Qzc44.
Import Qzd73 Qzc45 Qza12 Qzd02 Qzcef Qzd74 Qzd69 Qzd6c.
Import Qzc42 Qz89e Qzd75 Qz5bd.
Import Qza0c Qz80c Qza11 Qz80b Qz819.
Import alignment.
Import Qze00 Qzd81 Qzd8d Qza0f Qz3c6.
Import Qzdff.
Import Qze6c Qze35.
Theorem relocated_segment_member {F}(s t:state 64 F) hp stop owns prefix r suffix ns ord:
let members:=prefix++r::suffix in let moved:=relocated_row r hp ns ord in
reusable_instance_group s hp owns members ->List.NoDup(map table_address members) ->
w2n hp<=w2n stop ->(forall b n,owns b n ->88<=w2n b /\24<=n /\w2n b+n<=w2n hp) ->
memaddrs t=memaddrs s ->be t=be s ->(forall b n a,88<=w2n b /\24<=n /\w2n b+n<=w2n hp ->table_outside_segment b n (table_address r)(array_keys(table_arrays_at r))(array_nodes(table_arrays_at r))(array_order(table_arrays_at r))(array_capacity(table_arrays_at r))(table_stride r) ->contained_word b n a ->memory t a=memory s a) ->
reusable_instance_ready t stop moved ->
reusable_instance_group t stop owns (prefix++moved::suffix) /\
forall b n a,owns b n ->contained_word b n a ->memory t a=memory s a.
Proof.
intros members moved (Items & Pairs) Unique Le Bounds Dom Byte Writes New.
assert(R:List.In r members)by(unfold members;apply in_or_app;right;left;reflexivity).
assert(Old:forall q,List.In q(prefix++suffix) ->List.In q members /\table_address r<>table_address q).
{ intros q Q;split.
- unfold members;apply in_app_or in Q as[L|S];apply in_or_app;auto;right;right;exact S.
- intro Eq;unfold members in Unique;rewrite map_app in Unique;cbn[map]in Unique.
apply(List.NoDup_remove_2 (map table_address prefix)(map table_address suffix)(table_address r) Unique);rewrite <-map_app,Eq;apply in_map;exact Q. }
assert(Class:forall q,List.In q(prefix++moved::suffix) ->q=moved \/List.In q(prefix++suffix)).
{ intros q Q;apply in_app_or in Q as[L|[E|S]];[right;apply in_or_app;auto|auto|right;apply in_or_app;auto]. }
assert(Transport:forall (P:word 64->N->Prop),apart_from P r ->
(forall b n,P b n ->w2n b+n<=w2n hp) ->apart_from P moved).
{ intros P Apart Upper b n c k B Seg;apply(relocated_row_keeps_segment_apart t r hp ns ord stop b n New (Upper b n B));[apply(Apart b n _ _ B);left;auto|exact(conj eq_refl eq_refl)|exact Seg]. }
assert(Peer:forall q,List.In q(prefix++suffix) ->apart_from(instance_segments q)moved).
{ intros q Q;destruct(Old q Q)as[I D];apply Transport;[exact(Pairs r q R I D)|].
destruct(Items q I)as((Base & Width & Wide & Rep) & _);intros b n S;exact(proj2(proj2(reusable_table_contents_segments s hp _ _ _ _ Rep Base Wide b n S))). }
split.
- split.
+ intros q Q;destruct(Class q Q)as[->|Rest].
* split;[exact New|apply Transport;[exact(proj2(Items r R))|intros b n O;exact(proj2(proj2(Bounds b n O)))] ].
* destruct(Old q Rest)as[I D];destruct(Items q I)as((Base & Width & Wide & Rep) & Apart).
split;[|exact Apart];split;[exact Base|split;[exact Width|split;[exact Wide|]]].
apply(reusable_contents_frame s t hp stop _ _ _ (table_lanes q)_ Rep Le Width eq_refl Dom Byte).
intros b n a Seg Cell;apply(Writes b n a);[exact(reusable_table_contents_segments s hp _ _ _ _ Rep Base Wide b n Seg)|exact(proj1(apart_as_segments _ _)(Pairs r q R I D)b n Seg)|exact Cell].
+ intros a b A B D;destruct(Class a A)as[->|I],(Class b B)as[->|J];[congruence|apply Peer;assumption|apply apart_instances,Peer;assumption|exact(Pairs a b (proj1(Old a I))(proj1(Old b J)) D)].
- intros b n a O Cell;apply(Writes b n a);[exact(Bounds b n O)|exact(proj1(apart_as_segments _ _)(proj2(Items r R))b n O)|exact Cell].
Qed.
End Qzf8e.

Module Qzf8f.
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
Import Qz6f Qzeb Qzd Qzf Qz4cf Qz4d4 Qzc4 Qz11.
Open Scope N_scope.
Import Qzb Qz1e Qz12c Qz12b Qz190 Qz136 Qz352 Qz960 Qz4ff.
Import Qz423 Qz1ba Qz9d Qz9c Qzb4 Qz22 Qz8e.
Import Qz972 Qz277 Qz27c Qz99 Qzc7 Qz1d0 Qza8 Qz278.
Import Qz982 Qze06 Qz27b Qz1d1 Qz24e Qz2e3 Qza1 Qza2 Qz4fe Qz2ce Qz36b Qz1db Qz209 Qzb0 Qz250 Qz34d Qz311 Qze07 Qz1e2.
Import Qze08.
Import alignment.
Import Qze09 Qzdac Qzdab Qz1dd Qz2ef Qz1e3 Qzaf Qz769 Qzda6 Qz191 Qz26 Qz96 Qz2d2 Qz4ae Qz2d0 Qze06 Qz15 Qz377 Qz1d0.
Import SourceSemantics Parameters.
Import Qze0a Qze05.
Import Qz4f7 Qze0c Qzddc Qzdd4 Qz1a0.
Import Qz258 Qz18e Qzf0c Qzecf Qzf0e Qzdff Qze0d Qzf14 Qzf64 Qzf65 Qzf33 Qzf11 Qzf1f Qzddd Qzf67 Qz257 ProtectedGlobal Qze32.
Import Qzf74 Qzf38 Qzf73 Qzf77 Qz2d4.
Import Qzf78 Qzda3.
Import Qzf76 Qzf75 Qzf57.
Import Qzf7b.
Import Qza0 Qza1.
Import Qzf7f Qz986 Qz490.
Import Qzf7d Qzf69 Qz279 Qz1d1 Qz24e Qzf7a.
Import Qzf80 Qz2da Qzf81 Qzf83 Qz30f Qz489.
Import Qz9b Qze33 Qze5d Qzf88 Qze02 Qze6a Qzd80 Qz848 Qz19f Qza12 Qz819 Qzd7d Qz4f8 Qzd9f.
Import Qz84d Qz84b Qzd7b Qzd81 Qzf8c Qzf0f Qze5e Qza0f Qz89e Qzc45 Qza0c.
Import Qze35 Qzf8e.
Definition relocate_member r hp ns ord q :=
if classical_dec(table_address q=table_address r) then relocated_row q hp ns ord else q.
Lemma relocate_member_address r hp ns ord q:
table_address(relocate_member r hp ns ord q)=table_address q.
Proof. unfold relocate_member;destruct(classical_dec _);reflexivity. Qed.
Lemma relocate_member_bindings {F}(s:state 64 F)b rows members r hp ns ord:
List.Forall2(represents_block_row s b)rows members ->
List.Forall2(represents_block_row s b)rows (map(relocate_member r hp ns ord)members).
Proof. intro H;induction H;cbn[map];constructor;auto.
unfold relocate_member;destruct(classical_dec _);exact H.
Qed.
Theorem runtime_relocated_member_after_set {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first o row r hp stop ns ord:
let owns:=message_table_regions bs pl rows n bo arr tx log builder fence first in
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->
List.In row(owner_rows o) ->gas_cell s(owner_record o bs tx msg)(record_offset row)=Word(table_address r) ->
heap_ptr_at s hp ->heap_ptr_at t stop ->aligned 3 stop ->w2n hp<=w2n stop<=w2n heap_limit ->
reusable_instance_ready s hp r -> reusable_instance_ready t stop (relocated_row r hp ns ord) ->memaddrs t=memaddrs s ->be t=be s ->
FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") ->
(forall base bytes addr,88<=w2n base /\24<=bytes /\w2n base+bytes<=w2n hp ->
table_outside_segment base bytes(table_address r)(array_keys(table_arrays_at r))(array_nodes(table_arrays_at r))(array_order(table_arrays_at r))(array_capacity(table_arrays_at r))(table_stride r) ->contained_word base bytes addr ->memory t addr=memory s addr) ->
runtime_message_tables t bs pl rows n bo arr tx log builder msg fence first /\
forall base bytes addr,owns base bytes ->contained_word base bytes addr ->memory t addr=memory s addr.
Proof.
intros owns (h & old & fresh & warm & H & Al & Limit & BsFit & TxFit & Floor & Top & First & Bs & Ts & Block & Tx & Warm & Group & Unique & Bounds) Member Slot Hp Ptr Ast (Le & Lim) Ready New Dom Byte Bg Tg Writes.
unfold heap_ptr_at in H,Hp;rewrite Hp in H;injection H as <-.
assert(Sel:exists pre item post,(old++fresh)++warm=pre++item::post /\represents_block_row s (owner_record o bs tx msg)row item).
{ destruct o;cbn[owner_rows]in Member;cbn[owner_record].
- destruct(row_binding_member _ _ _ _ _ Block Member)as(pre & item & post & -> & Binding).
exists pre,item,(post++(fresh++warm));split;[repeat rewrite <-app_assoc;reflexivity|exact Binding].
- destruct(row_binding_member _ _ _ _ _ Tx Member)as(pre & item & post & -> & Binding).
exists(old++pre),item,(post++warm);split;[repeat rewrite <-app_assoc;reflexivity|exact Binding].
- destruct(row_binding_member _ _ _ _ _ Warm Member)as(pre & item & post & -> & Binding).
exists((old++fresh)++pre),item,post;split;[repeat rewrite <-app_assoc;reflexivity|exact Binding]. }
destruct Sel as(pre & actual & post & ListEq & Bind);pose proof Bind as((_ & Field) & Sz & Str).
rewrite Slot in Field;injection Field as Ident;rewrite ListEq in Unique,Group.
assert(R:List.In actual(pre++actual::post))by(apply in_or_app;right;left;reflexivity).
pose proof(proj1(proj1 Group actual R))as Actual.
assert(Eq:r=actual)by(eapply reusable_address_unique;[exact Ready|exact Actual|congruence]);subst actual.
destruct(relocated_segment_member s t hp stop owns pre r post ns ord Group Unique Le Bounds Dom Byte Writes New)as(Kept & W).
split;[|exact W].
set(move:=relocate_member r hp ns ord).
assert(Fixed:forall l,~List.In(table_address r)(map table_address l) ->map move l=l).
{ intros l;induction l as[|x xs IH];cbn[map];[reflexivity|]. intro No;rewrite IH by(intro I;apply No;right;exact I).
unfold move,relocate_member;destruct(classical_dec _)as[E|D];[exfalso;apply No;left;exact E|reflexivity]. }
assert(No:~List.In(table_address r)(map table_address pre++map table_address post)).
{ rewrite map_app in Unique;cbn[map]in Unique;exact(List.NoDup_remove_2 _ _ _ Unique). }
assert(Changed:map move((old++fresh)++warm)=pre++relocated_row r hp ns ord::post).
{ rewrite ListEq,map_app;cbn[map];rewrite (Fixed pre),(Fixed post) by(intro I;apply No;apply in_or_app;auto).
unfold move,relocate_member;destruct(classical_dec _)as[_|D];congruence. }
rewrite <-Changed,!map_app in Kept;rewrite <-ListEq in Unique.
assert(BsR:owns bs 80)by(left;left;left;auto).
assert(TxR:owns tx 72)by(left;right;auto).
assert(MsgR:owns fence(w2n first-w2n fence))by(right;auto).
assert(Bframe:table_bindings_frame s t bs 80).
{ split;[exact Dom|intros c C;apply(W bs 80 c);[exact BsR|exact C]]. }
assert(Tframe:table_bindings_frame s t tx 72).
{ split;[exact Dom|intros c C;apply(W tx 72 c);[exact TxR|exact C]]. }
assert(Mframe:table_bindings_frame s t msg 176).
{ split;[exact Dom|intros c [L E];apply(W fence (w2n first-w2n fence)c);[exact MsgR|split;lia]]. }
exists stop,(map move old),(map move fresh),(map move warm).
split;[exact Ptr|split;[exact Ast|split;[exact Lim|split;[exact BsFit|split;[exact TxFit|split;[exact Floor|split;[exact Top|split;[lia|]]]]]]]].
split;[rewrite Bg;exact Bs|split;[rewrite Tg;exact Ts|]].
split.
- apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|exact Bframe|apply relocate_member_bindings;exact Block].
intros row0 InR;apply in_app_or in InR as[Old|[<-|[]]];[exact(planned_offsets _ _ block_rows_checked _ Old)|reflexivity].
- split.
+ apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|exact Tframe|apply relocate_member_bindings;exact Tx].
intros row0 InR;unfold tx_rows in InR;cbn[List.In]in InR;repeat destruct InR as[<-|InR];try contradiction;reflexivity || (vm_compute;discriminate).
+ split.
* apply(transfer_table_bindings s t msg _ _ 176 ltac:(pose proof(w2n_lt hp);lia));[|exact Mframe|apply relocate_member_bindings;exact Warm].
intros row0 [<-|[<-|[]]];vm_compute;discriminate.
* split;[exact Kept|split;[rewrite <-!map_app,map_map;change(List.NoDup(map (fun q=>table_address(move q))((old++fresh)++warm)));replace (map (fun q=>table_address(move q))((old++fresh)++warm)) with (map table_address ((old++fresh)++warm)) by(apply map_ext;intro q;symmetry;apply relocate_member_address);exact Unique|intros b len Ow;specialize(Bounds b len Ow);lia]].
Qed.
End Qzf8f.

Module Qzf90.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz128 Qz8a Qzd Qzf Qzb Qzc4 Qzd9 Qz136 Qza0 Qz99 Qzb0 Qz25 Qz191 Qz8e.
Import Qz192 Qz1f Qz12c Qz9c Qz171.
Import asm.
Import Qz193 Qz13a Qz9d Qz129.
Import Qz194 Qz8b.
Import Qz195.
Import Qz197.
Import Qz1a7.
Import Qz196 Qz1e Qzf6 Qz70 Qz6f Qzeb Qzbf.
Import Qz1a8 Qz1d0 Qz1a9.
Import alignment.
Import Qz571.
Import Qz18e.
Import Qzb Qzb0 Qz6f Qzeb Qz19e Qz1b5 Qz1ae Qz1e Qzfc Qz175 Qz191 Qz12c.
Import Qz1a0 Qz19b Qz96 Qz9b Qz9c Qz9d Qz99 Qzc7 Qzc4 Qz8a Qzf Qzd Qz19d Qz199 Qzb4 Qz197 Qz22 Qz136 Qz1b8 Qzfe Qzd5.
Import Qz1b9.
Import Qz1bf.
Import Qz54e Qz52e Qz572 Qz327.
Import Qz195 Qz573 Qz574.
Import Qz129 Qz575.
Import Qz52f.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import Qz572 Qz574 Qz571 Qz18e Qz19d.
Import Parameters SourceSemantics.
Import Qz318 Qz576 Qz577 Qz1bf Qz1a0 Qz537 Qz1e Qz96.
Import Qz57a Qz57b Qz1b9 Qz19a Qz1bd.
Import Qz1ba.
Import Qz1b6 Qz19c Qz54f Qz1bb.
Import Qz1c0.
Import Qz806 Qz807 Qz57c Qz568 Qz569.
Import Qz808 Qz809 Qz80a Qz7e4 Qz5a2 Qz595 Qz591 Qz559 Qz546 Qz54c.

Import Qz7e3 Qz99e Qz80b Qz3c6.
Definition growth_query tab heap key size :=
allocated_query tab heap key size \/ (w2n heap_limit<=w2n key /\w2n key+size<=dimword 64).
Lemma node_preserves_growth_query {F}(s t:state 64 F) tab heap cap stride next ret key size d:
code s=guest_table ->has_word s(strlit "t")tab ->node_header s tab(n2w 0)next cap stride ->
heap_ptr_at s heap ->w2n tab+88<=w2n heap ->w2n heap<=w2n heap_limit ->cap<dimword 64 ->
growth_fits cap stride ->allocated_growth_fits cap stride ->
evaluate(function_body guestFn_htab_new_node,s)=(Some(panSem.Return ret),t) ->
growth_query tab heap key size ->w2n d/8<size ->key_bit t key d=key_bit s key d.
Proof.
intros C T Head Hp Room Limit Small Fit Large Run [Foot|(High & Bound)] J.
- exact(allocating_node_preserves_query s t tab heap cap stride next ret key size d C T Head Hp Room Limit Small Fit Large Run Foot J).
- unfold key_bit;f_equal;apply(frame_byte_from_cell _ _ _ _ _ Run).
assert(Above:w2n heap_limit<=w2n(byte_align(byte_offset key(w2n d/8)))).
{ rewrite(query_cell_address key size _)by assumption;change(2952790016<=w2n key)in High;change(2952790016<=(w2n key+w2n d/8)/8*8);lia. }
apply(node_allocation_external s t tab heap cap stride next ret C T Head Hp Room Limit Small Fit Large Run _ (or_intror Above)).
intros off O E;apply(f_equal w2n)in E;unfold growth_header_offset in O;rewrite frame_slot_offset in E by(pose proof(w2n_lt heap);lia);lia.
Qed.
Theorem growth_staged_key_facts {F}(s t:state 64 F) tab heap keys old order root size pos nl idx cap stride lanes live tag p n d key witness side ret:
let bits:=(n2w size*n2w 8)%w in let count:=(pos+n2w 1)%w in
mapped s ->sourceBase<=w2n heap ->insertion_table_layout s tab keys old order count size stride cap ->
staged_leaf_index s tab old order root(n2w size)pos nl cap live tag ->insertion_parent live tag(recorded_edge s old)root d p n ->
has_word s(strlit "t")tab ->node_header s tab(n2w 0)idx cap stride ->heap_ptr_at s heap ->w2n heap<=w2n heap_limit ->
aligned 3 old ->aligned 3 order ->w2n order+(cap+1)*8<=w2n heap ->cap<w2n idx<=2*cap ->w2n nl<=cap ->
growth_fits cap stride ->allocated_growth_fits cap stride ->stride=8*lanes ->aligned 3 keys ->aligned 3 heap ->
sourceBase<=w2n keys ->growth_query tab heap key size ->live n ->w2n d<w2n bits ->
staged_key_facts s old bits live tag (fun i=>slot_address keys i stride) n witness d nl key side ->
evaluate(function_body guestFn_htab_new_node,s)=(Some(panSem.Return ret),t) ->
exists ns ord,insertion_table_layout t tab heap ns ord count size stride (2*cap) /\
staged_leaf_index t tab ns ord root(n2w size)pos nl (2*cap) live tag /\
insertion_parent live tag(recorded_edge t ns)root d p n /\
staged_key_facts t ns bits live tag (fun i=>slot_address heap i stride) n witness d nl key side.
Proof.
intros bits count M Base Lay Stage Parent T Head Hp Lim An Ao End Grow BL Fit Large Str Ak Ah KB KLow Live Strict Facts Run.
destruct(growing_staged_allocator s t tab heap keys old order root size pos nl idx cap stride live tag p n d ret M Base Lay Stage Parent T Head Hp Lim An Ao End Grow BL Fit Large Run) as(_ & ns & ord & Lay2 & Stage2 & Parent2).
exists ns,ord;split;[exact Lay2|split;[exact Stage2|split;[exact Parent2|]]].
pose proof Lay as(R & KeyLow & KeyEnd & _ & Width & _ & _ & Ks & Ns & _ & Os).
pose proof R as(HLow & NR & OR);pose proof Stage as(_ & (Tree & _ & Bounds & _) & _);pose proof Stage2 as(_ & (Tree2 & _) & _).
destruct(growing_allocator_contents s t tab heap old order idx cap stride ret (proj1 M) R (proj2 Ns)(proj2 Os) T Head Hp Lim An Ao End (proj1 Grow) Fit Large Run) as(moved & ord2 & Ptr & _ & _ & _ & _ & _ & _ & Copy & _).
pose proof Lay2 as(_ & _ & _ & _ & _ & _ & _ & _ & (_ & Ptr2) & _);rewrite Ptr2 in Ptr;injection Ptr as <-.
assert(Keys:=growing_node_key_bit s t tab heap keys idx cap stride lanes size ret Str Width M T Head Hp KB KeyLow ltac:(lia) Lim Ak Ah (proj2 Ks) (proj1 Grow) Fit Large Run).
assert(SmallBits:w2n bits<=size*8) by(unfold bits;rewrite word_mul_n2w,w2n_n2w;apply N.Div0.mod_le).
apply(move_staged_key_facts s t old ns bits live tag (fun i=>slot_address keys i stride)(fun i=>slot_address heap i stride) n witness d nl key side Tree Tree2 Live Strict).
- intros i b V _;unfold node_word;destruct b;f_equal;[pose proof(Copy i 2 (Bounds i V) ltac:(lia)) as E|pose proof(Copy i 1 (Bounds i V) ltac:(lia)) as E];cbn in E;rewrite E;reflexivity.
- intros i q [V| ->] B;[apply Keys;[exact(Bounds i V)|lia]|apply Keys;lia].
- eapply(node_preserves_growth_query s t tab heap cap stride idx ret key size d (proj1 M) T Head Hp ltac:(lia) Lim ltac:(pose proof(w2n_lt idx);lia) Fit Large Run KLow).
apply N.Div0.div_lt_upper_bound;lia.
- exact Facts.
Qed.
End Qzf90.

Module Qzf91.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz128 Qz8a Qzd Qzf Qzb Qzc4 Qzd9 Qz136 Qza0 Qz99 Qzb0 Qz25 Qz191 Qz8e.
Import Qz192 Qz1f Qz12c Qz9c Qz171.
Import asm.
Import Qz193 Qz13a Qz9d Qz129.
Import Qz194 Qz8b.
Import Qz195.
Import Qz197.
Import Qz1a7.
Import Qz196 Qz1e Qzf6 Qz70 Qz6f Qzeb Qzbf.
Import Qz1a8 Qz1d0 Qz1a9.
Import alignment.
Import Qz96 Qz571 Qz52e.
Import Qzc7 Qz572 Qz19d Qz18e.
Import Qz19e Qz1b5 Qz1ae Qzfc Qz175.
Import Qz1a0 Qz19b Qz9b Qz199 Qzb4 Qz22 Qz1b8 Qzfe Qzd5.
Import Qz1b9.
Import Qz1bf.
Import Qz54e Qz327.
Import Qz573 Qz574.
Import Qz575.
Import Qz52f.
Open Scope N_scope.
Local Opaque guest_table evaluate.

Import Parameters SourceSemantics.
Import Qz318 Qz576 Qz577 Qz537.
Import Qz57a Qz57b Qz19a Qz1bd.
Import Qz1ba.
Import Qz1b6 Qz19c Qz54f Qz1bb.
Import Qz1c0.
Import Qz806 Qz807 Qz57c Qz568 Qz569.
Import Qz512 Qz5a6 Qz808 Qz540.
Import Qz5a2 Qz591.

Open Scope N_scope.
Local Opaque guest_table evaluate.

Import Qz1b7 Qz55d Qz814 Qz56f Qz564 Qz566.
Import Qz592 Qz5b1 Qz595.
Import Qz80b Qz80c Qz815 Qz80d.
Import Qz7e7 Qzf90.
Definition growth_query_bounds tab heap key size :=
(allocated_query tab heap key size /\w2n key+size<=w2n heap) \/
(w2n heap_limit<=w2n key /\w2n key+size<=dimword 64).
Lemma bounded_growth_query tab heap key size:
growth_query_bounds tab heap key size ->growth_query tab heap key size /\w2n key+size<=dimword 64.
Proof. intros[[Q End]|[High Fit]];unfold growth_query;pose proof(w2n_lt heap);tauto || intuition lia. Qed.
Lemma moved_query_regions tab heap nodes ord cap stride key size:
growth_query_bounds tab heap key size ->array_ranges tab nodes ord cap ->
w2n heap+(cap+1)*stride<=w2n nodes ->disjoint_table_query tab heap nodes ord cap stride key size.
Proof.
intros[[Q End]|[High Fit]](Header & NEnd & OEnd) Keys.
- split;[left;exact End|intros a J];destruct(Q a J)as(B & H).
split;[exact H|split;[left;exact B|split;left;lia]].
- split;[right;lia|]. intros a(j & J & ->).
unfold outside_array;rewrite(query_cell_address key size _)by assumption.
change(2952790016<=w2n key)in High;change(w2n ord+(cap+1)*8<=2952790016)in OEnd;repeat split;right;lia.
Qed.
Theorem growth_internal_keys {F} (s t:state 64 F) tab heap keys old order root size pos nl idx cap stride lanes live tag p n d key witness side ret:
let count:=(pos+n2w 1)%w in
mapped s ->sourceBase<=w2n heap ->insertion_table_layout s tab keys old order count size stride cap ->
staged_leaf_index s tab old order root(n2w size)pos nl cap live tag ->insertion_parent live tag(recorded_edge s old)root d p n ->
has_word s(strlit "t")tab ->has_word s(strlit "bit")d ->node_header s tab(n2w 0)idx cap stride ->heap_ptr_at s heap ->w2n heap<=w2n heap_limit ->
aligned 3 old ->aligned 3 order ->w2n order+(cap+1)*8<=w2n heap ->cap<w2n idx<=2*cap ->w2n nl<=cap ->
growth_fits cap stride ->allocated_growth_fits cap stride ->
stride=8*lanes ->aligned 3 keys ->aligned 3 heap ->sourceBase<=w2n keys ->growth_query_bounds tab heap key size ->live n ->
w2n d<w2n(n2w size*n2w 8:word 64)%w ->staged_key_facts s old(n2w size*n2w 8)%w live tag(fun i=>slot_address keys i stride)n witness d nl key side ->
evaluate(function_body guestFn_htab_new_internal,s)=(Some(panSem.Return ret),t) ->
ret=ValWord idx /\exists nodes ord,initialized_split t tab heap nodes ord root size stride pos idx nl n p d (2*cap) live tag /\w2n heap+(2*cap+1)*stride<=w2n nodes /\staged_key_facts t nodes(n2w size*n2w 8)%w live tag(fun i=>slot_address heap i stride)n witness d nl key side.
Proof.
intros count M Base Layout Stage Par T Bit Head Hp Lim Al AO End Bound BL Fit Large Str Ak Ah KB Foot Sub Small Facts Run.
pose proof Stage as (_ & (_ & _ & Bounds & _) & _);assert(Fresh:~live idx) by(intro L;specialize(Bounds idx L);lia).
assert(Dist:idx<>nl) by(intros ->;lia).
pose proof(proj1 M) as C.
change(evaluate(DecCall(strlit "n")One(strlit "htab_new_node")[Var Local(strlit "t")] internal_after_alloc,s)=(Some(panSem.Return ret),t)) in Run.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Run) as (vs & pc & ls & sh & id & z & fin & Args & Look & Call & Tail & ->).
cbn [extra.OPT_MMAP eval] in Args;rewrite T in Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "htab_new_node")=Some([(strlit "t",One)],(function_body guestFn_htab_new_node,One))) by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite C,Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st) in * end.
destruct(growth_staged_key_facts entry z tab heap keys old order root size pos nl idx cap stride lanes live tag p n d key witness side id M Base Layout Stage Par eq_refl Head Hp Lim Al AO End Bound BL Fit Large Str Ak Ah KB (proj1(bounded_growth_query _ _ _ _ Foot)) Sub Small Facts Call) as(nodes & ord & Layout2 & Stage2 & Parent & Moved).
destruct(unused_allocation_header entry z tab heap idx cap stride id (proj1 M) eq_refl Head Hp ltac:(pose proof(proj1 Layout) as(G0 & G1 & G2);lia) Lim ltac:(pose proof(w2n_lt idx);lia) Fit Large Call) as(-> & _).
lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st) in * end.
pose proof(next_leaf_layout pre tab heap nodes ord count size stride (2*cap) idx Layout2 ltac:(lia)) as Ready.
pose proof Layout2 as(_ & _ & Room & _ & Width & _).
destruct(initialize_region_split pre fin tab heap nodes ord size stride (2*cap) root pos idx nl n p d live tag key witness side ret Ready Stage2 Parent Fresh Dist ltac:(lia) Sub Small Moved Room Width (moved_query_regions _ _ _ _ _ _ _ _ Foot (proj1 Layout2) Room) (proj2(bounded_growth_query _ _ _ _ Foot)) (bind_same _ _ _) ltac:(apply bind_other;[discriminate|exact T]) ltac:(apply bind_other;[discriminate|exact Bit]) Tail) as(Ret & Done & Keys).
split;[exact Ret|exists nodes,ord;exact(conj Done(conj Room Keys))].
Qed.

Theorem growth_internal_routed {F} (s t:state 64 F) tab heap keys old order root size pos nl idx cap stride lanes live tag p n d key witness side ret:
let count:=(pos+n2w 1)%w in
mapped s ->sourceBase<=w2n heap ->insertion_table_layout s tab keys old order count size stride cap ->
staged_leaf_index s tab old order root(n2w size)pos nl cap live tag ->insertion_parent live tag(recorded_edge s old)root d p n ->
has_word s(strlit "t")tab ->has_word s(strlit "d")d ->has_word s(strlit "nl")nl ->has_word s(strlit "n")n ->has_word s(strlit "p")p ->node_header s tab(n2w 0)idx cap stride ->heap_ptr_at s heap ->w2n heap<=w2n heap_limit ->
aligned 3 old ->aligned 3 order ->w2n order+(cap+1)*8<=w2n heap ->cap<w2n idx<=2*cap ->w2n nl<=cap ->
w2n pos<=cap ->nl<>n2w 0 ->(forall i,live i ->i<>n2w 0) ->~live nl ->live n ->w2n d<w2n(tag n) ->
growth_fits cap stride ->allocated_growth_fits cap stride ->
stride=8*lanes ->aligned 3 keys ->aligned 3 heap ->sourceBase<=w2n keys ->growth_query_bounds tab heap key size ->
has_word s(strlit "key")key ->w2n d<w2n(n2w size*n2w 8:word 64)%w ->
staged_key_facts s old(n2w size*n2w 8)%w live tag(fun i=>slot_address keys i stride)n witness d nl key side ->
evaluate(insertion_internal,s)=(Some(panSem.Return ret),t) ->
exists nodes ord,routed_index t tab nodes ord(splice_root p idx root)size count (2*cap)(inserted_live live idx nl)(inserted_tag tag idx nl d(n2w size*n2w 8)%w)(fun i=>slot_address heap i stride).
Proof.
intros count M Base Lay Stage Par T Bit L N P Head Hp Lim Al AO End Bound BL Pos LZ NZ Free Sub Strict Fit Large Str Ak Ah KB Foot Key Small Facts Run.
pose proof Stage as (_ & (_ & _ & Bounds & _) & _);assert(Fresh:~live idx) by(intro V;specialize(Bounds idx V);lia).
assert(Dist:idx<>nl) by(intros ->;lia).
assert(IZ:idx<>n2w 0) by(intro E;rewrite E in Bound;change(cap<0<=2*cap) in Bound;lia).
pose proof(proj1 M) as Code.
change insertion_internal with (DecCall(strlit "ni")One(strlit "htab_new_internal")[Var Local(strlit "t");Var Local(strlit "d")]insertion_relink) in Run.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Run) as (vs & pc & ls & sh & id & z & fin & Args & Look & Call & Tail & ->).
cbn [extra.OPT_MMAP eval] in Args;rewrite T,Bit in Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "htab_new_internal")=Some([(strlit "t",One);(strlit "bit",One)],(function_body guestFn_htab_new_internal,One))) by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite Code,Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st) in * end.
destruct(growth_internal_keys entry z tab heap keys old order root size pos nl idx cap stride lanes live tag p n d key witness side id M Base Lay Stage Par eq_refl eq_refl Head Hp Lim Al AO End Bound BL Fit Large Str Ak Ah KB Foot Sub Small Facts Call) as(-> & ns & ord & Ready & AllKeys & (Located & Leaf & Part & Prefix & Opp) & Query & NewBit & Earlier).
lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st) in * end.
pose proof Ready as((Range & BoundI & CPos & Low & KeyRoom & Size & _) & _).
exists ns,ord;change(routed_index fin tab ns ord(splice_root p idx root)size count (2*cap)(inserted_live live idx nl)(inserted_tag tag idx nl d(n2w size*n2w 8)%w)(fun i=>slot_address heap i stride)).
apply(publish_region_split pre fin tab heap ns ord root size stride pos idx nl n p d (2*cap) live tag key witness side ret Ready NZ ltac:(lia) ltac:(lia) Dist IZ LZ Fresh Free Sub Strict Located Leaf Part Prefix Query NewBit Earlier Opp).
- exact AllKeys.
- destruct Lay as(_ & _ & _ & _ & Width & _);exact Width.
- exact(moved_query_regions _ _ _ _ _ _ _ _ Foot Range AllKeys).
- exact(proj2(bounded_growth_query _ _ _ _ Foot)).
- apply bind_other;[discriminate|exact T].
- apply bind_same.
- apply bind_other;[discriminate|exact L].
- apply bind_other;[discriminate|exact N].
- apply bind_other;[discriminate|exact P].
- apply bind_other;[discriminate|exact Key].
- apply bind_other;[discriminate|exact Bit].
- exact Tail.
Qed.
End Qzf91.

Module Qzf92.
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
Import Qzd Qzb Qzf Qzb0 Qz6f Qzeb Qz19e Qz1b5 Qz1ae Qz1e Qzfc Qz175 Qz191 Qz12c Qzc4.
Import Qz55b Qz5b1.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1a0 Qz19b Qz96 Qz9b Qz9c Qz9d Qz99 Qzc7 Qz8a Qz19d Qz199 Qzb4 Qz197 Qz22 Qz136 Qz1b8 Qzfe Qzd5.
Import Qz19c Qzd6 Qz1b6 Qz1b9.
Import Qz1ba.
Import Qz1bb Qz1b7.
Import Qz1bc Qz195 Qz19a.
Import Qz1bd.
Import Qz1be Qz1bf.
Import Qz1f.

Import Qz522 Qz515 Qz537 Qz538.
Import Qz53c Qz541.
Import Qz198 Qz52e.
Import Qz55c Qz55d Qz55e.
Import Qz55f.
Import Qz53d Qz560.
Import Qz561 Qz540 Qz523 Qz51f Qz524 Qz1c0.
Import Qz562 Qz56f Qz564 Qz566 Qz570 Qz568 Qz569.
Import alignment.
Import Parameters.
Import Qz57c.
Import Qz5b2 Qz5a2 Qz591 Qz559 Qz55a Qz592.


Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz80f Qz5be Qz5b4.

Open Scope N_scope.
Local Opaque evaluate guest_table.



Import Qz583 Qz582 Qz57f Qz1b3 Qza0 Qz7f Qz54d Qz1c1 Qz7a.
Import Qz5b3 Qz587.
Import Qz5b6.
Import Qz812 Qz5c9 Qz813.

Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz59a Qz1b0 Qz1c3 Qz5a0.
Import Qz5a1 Qz534 Qz192 Qz1ad Qz54c.



Import Qz7f4.
Import Qz5bd.
Import Qz80b Qz80c Qz80d Qz816.
Import Qzf91.
Definition external_table_query tab heap keys nodes ord cap stride key size :=
growth_query_bounds tab heap key size /\disjoint_table_query tab keys nodes ord cap stride key size.
Theorem external_pair_routed {F} (s t:state 64 F) tab heap keys nodes order pos size stride lanes cap root next n p d live tag key witness side value ret:
let ni:=(next+n2w 1)%w in let count:=(pos+n2w 1)%w in let bits:=(n2w size*n2w 8)%w in let stored:=fun i=>slot_address keys i stride in
insertion_table_layout s tab keys nodes order pos size stride cap ->
indexed_rollback_table s tab nodes order root(n2w size)pos cap live tag ->
node_header s tab(n2w 0)next cap stride ->w2n next=cap ->w2n pos<cap ->next<>n2w 0 ->
(forall i,live i ->i<>n2w 0) ->~live ni ->~live next ->live n ->
insertion_parent live tag(recorded_edge s nodes)root d p n ->w2n d<w2n(tag n) ->
split_key_facts s nodes bits live tag stored n witness d side ->key_bit s key d=Some side ->
(forall q,w2n q<w2n d ->key_bit s key q=key_bit s(stored witness)q) ->
heap_ptr_at s heap ->w2n heap<=w2n heap_limit ->sourceBase<=w2n keys ->aligned 3 keys ->aligned 3 nodes ->aligned 3 order ->aligned 3 heap ->
w2n order+(cap+1)*8<=w2n heap ->stride=8*lanes ->2<=cap ->external_table_query tab heap keys nodes order cap stride key size ->has_word s(strlit "key")key ->
mapped s ->has_word s(strlit "t")tab ->has_word s(strlit "d")d ->
FLOOKUP(locals s)(strlit "value")=Some(Val value) ->has_word s(strlit "n")n ->has_word s(strlit "p")p ->
evaluate(insertion_allocations,s)=(Some(panSem.Return ret),t) ->
exists ns ord,routed_index t tab ns ord(splice_root p ni root)size count (2*cap)(inserted_live live ni next)(inserted_tag tag ni next d bits)(fun i=>slot_address heap i stride).
Proof.
intros ni count bits stored Lay (Ranges & _ & _ & _ & _ & _ & Root & Tree & Index) Head Room Pos LZ NZ Fresh Free Sub Par Strict Facts Query Earlier Hp Lim KB Ak An Ao Ah End Str Min Sep K M T Bit V N P Run.
change insertion_allocations with (DecCall(strlit "nl")One(strlit "htab_new_leaf")[Var Local(strlit "t");Var Local(strlit "key");Var Local(strlit "value")]insertion_internal) in Run.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Run) as (vs & pc & ls & sh & id & z & fin & Args & Look & Call & Tail & ->).
cbn [extra.OPT_MMAP eval] in Args;rewrite T,K,V in Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "htab_new_leaf")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(function_body guestFn_htab_new_leaf,One))) by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st) in * end.
pose proof Ranges as (_ & _ & OR);change(w2n heap_limit) with 2952790016 in OR.
assert(Small:cap+2<dimword 64) by(change(dimword 64) with 18446744073709551616;lia).
assert(B:w2n next<=cap) by lia.
assert(IS:w2n ni=w2n next+1) by(apply frame_slot_offset;lia).
assert(CS:w2n count=w2n pos+1) by(apply frame_slot_offset;lia).
destruct(in_capacity_leaf_layout entry z tab next size stride keys nodes order pos cap value id M eq_refl eq_refl Head B Pos Lay Call) as (-> & Gl & Next & Layout).
destruct(in_capacity_leaf_fields entry z tab next size stride keys nodes order pos cap value _ M eq_refl eq_refl Head B Pos Lay Call) as (Tag & E1 & Back).
destruct(unused_leaf_old_records entry z tab next size stride keys nodes order pos cap value _ M eq_refl eq_refl Head B Pos Lay Call) as (Old & Entries).
lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st) in * end.
assert(Dom:memaddrs pre=memaddrs s) by exact(proj1(evaluate_invariants _ _ _ _ Call)).
pose proof Tree as (_ & _ & Bounds & _).
assert(Field:forall i off,live i ->off<32 ->memory pre(node_field_word nodes i(n2w off))=memory s(node_field_word nodes i(n2w off))).
{ intros i off Valid Low;apply Old;[apply Bounds;exact Valid|intro Eq;apply Free;rewrite <-Eq;exact Valid|exact Low]. }
assert(Tr:rollback_tree pre nodes root bits cap live tag).
{ apply(rollback_tree_transfer s pre nodes nodes root bits cap live tag Tree);intros i off Val Low;split;[exact(Field i off Val Low)|rewrite Dom;auto]. }
assert(Pr:insertion_parent live tag(recorded_edge pre nodes)root d p n).
{ destruct Par as [R|(VP & Cut & Edge)];[left;exact R|right;split;[exact VP|split;[exact Cut|]]].
unfold recorded_edge,node_link in *;rewrite(Field p 8 VP ltac:(reflexivity)),(Field p 16 VP ltac:(reflexivity));exact Edge. }
assert(Stage:staged_leaf_index pre tab nodes order root(n2w size)pos next cap live tag).
{ split;[exact(unused_leaf_header_slot entry z tab next size stride keys nodes order pos cap value _ M eq_refl eq_refl Head B Pos Lay Call 56 root ltac:(lia) ltac:(discriminate) ltac:(discriminate) Root)|split;[exact Tr|]].
split;[rewrite word_mul_n2w;exact Tag|split;[exact Back|]].
intros j J;change(w2n j<w2n count) in J;destruct(N.lt_ge_cases(w2n j)(w2n pos)) as [Prior|Last].
- destruct(Index j Prior) as (oldleaf & E & Valid);exists oldleaf;split;[change(memory pre) with (memory z);rewrite(Entries j Prior);exact E|left;exact Valid].
- assert(Eq:j=pos) by(apply word_eq_w2n;lia);subst j;exists next;split;[exact E1|right;reflexivity]. }
pose proof(region_leaf_key_facts entry z tab keys nodes order pos size stride cap root next n witness d key side live tag value (ValWord next) Lay Head Tree Sub Free B Pos ltac:(apply(N.lt_le_trans _ _ _ Strict);exact(proj1(proj2(proj1 Tree n Sub))))) as KF.
specialize(KF Facts Query Earlier (proj2 Sep) (proj2(bounded_growth_query _ _ _ _ (proj1 Sep))) M eq_refl eq_refl eq_refl Call).
pose proof Lay as(_ & KL & KR & _ & Width & _).
assert(Hp2:heap_ptr_at pre heap) by(change(heap_ptr_at z heap);unfold heap_ptr_at;rewrite Gl;exact Hp).
assert(Fits:growth_fits cap stride /\allocated_growth_fits cap stride).
{ unfold growth_fits,allocated_growth_fits;split;intros j [->|[->| ->]];change(dimword 64) with 18446744073709551616;pose proof Ranges as(HL & NR & OR2);change(w2n heap_limit) with 2952790016 in OR2;nia. }
exact(growth_internal_routed pre fin tab heap keys nodes order root size pos next ni cap stride lanes live tag p n d key witness side ret
(mapped_preserved _ _ _ _ Call M) ltac:(destruct Ranges as(_ & NR & _);lia) Layout Stage Pr
ltac:(apply bind_other;[discriminate|exact T]) ltac:(apply bind_other;[discriminate|exact Bit]) (bind_same _ _ _)
ltac:(apply bind_other;[discriminate|exact N]) ltac:(apply bind_other;[discriminate|exact P]) Next Hp2 Lim An Ao End ltac:(lia) B ltac:(lia) LZ NZ Free Sub Strict (proj1 Fits)(proj2 Fits) Str Ak Ah KB (proj1 Sep)
ltac:(apply bind_other;[discriminate|exact K]) ltac:(apply(N.lt_le_trans _ _ _ Strict);exact(proj1(proj2(proj1 Tree n Sub)))) KF Tail).
Qed.
End Qzf92.

Module Qzf93.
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
Import Qzd Qzb Qzf Qzb0 Qz6f Qzeb Qz19e Qz1b5 Qz1ae Qz1e Qzfc Qz175 Qz191 Qz12c Qzc4.
Import Qz55b Qz5b1.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1a0 Qz19b Qz96 Qz9b Qz9c Qz9d Qz99 Qzc7 Qzc4 Qz8a Qzf Qzd Qz19d Qz199 Qzb4 Qz197 Qz22 Qz136 Qz1b8 Qzfe Qzd5.
Import Qz19c Qzd6 Qz1b5 Qz1b6 Qz1b9.
Import Qz1ba.
Import Qz1bb Qz1b7.
Import Qz195 Qz19a.
Import Qz1bd Qz1bc.
Import Qz1be Qz1bf.
Import Qz1f.

Import Qz522 Qz515 Qz538.
Import Qz53c Qz541.
Import Qz537 Qz198 Qz52e.
Import Qz55c Qz55d Qz55e.
Import Qz55f.
Import Qz53d Qz560.
Import Qz561 Qz540 Qz523 Qz51f Qz524 Qz1c0.
Import Qz562 Qz56f Qz564 Qz566 Qz570 Qz568 Qz569.
Import alignment.
Import Parameters.
Import Qz57c.
Import Qz5b2 Qz5a2 Qz591 Qz559 Qz55a Qz592.
Import Qz1b6 Qz1b9.
Import Qz80f Qz5be Qz5b4.
Import Qz813.
Import Qzdc6 Qzdc7 Qzdbe Qz52e.
Import Qz817 Qzdc8 Qzdcb Qzdca Qz5a0 Qz5bd.
Import Qzf92.
Theorem external_linked_pair_ready {F} (s t:state 64 F) tab heap keys nodes order pos size stride lanes cap root next n p d live tag key witness side value ret:
let ni:=(next+n2w 1)%w in let count:=(pos+n2w 1)%w in let bits:=(n2w size*n2w 8)%w in let stored:=fun i=>slot_address keys i stride in
insertion_table_layout s tab keys nodes order pos size stride cap ->
linked_journal_table s tab nodes order root(n2w size)pos cap live tag ->
node_header s tab(n2w 0)next cap stride ->w2n next=cap ->w2n pos<cap ->next<>n2w 0 ->
(forall i,live i ->i<>n2w 0) ->~live ni ->~live next ->live n ->
insertion_parent live tag(recorded_edge s nodes)root d p n ->w2n d<w2n(tag n) ->
split_key_facts s nodes bits live tag stored n witness d side ->key_bit s key d=Some side ->
(forall q,w2n q<w2n d ->key_bit s key q=key_bit s(stored witness)q) ->
heap_ptr_at s heap ->w2n heap<=w2n heap_limit ->sourceBase<=w2n keys ->aligned 3 keys ->aligned 3 nodes ->aligned 3 order ->aligned 3 heap ->
w2n order+(cap+1)*8<=w2n heap ->stride=8*lanes ->2<=cap ->external_table_query tab heap keys nodes order cap stride key size ->has_word s(strlit "key")key ->
mapped s ->has_word s(strlit "t")tab ->has_word s(strlit "d")d ->
FLOOKUP(locals s)(strlit "value")=Some(Val value) ->has_word s(strlit "n")n ->has_word s(strlit "p")p ->
evaluate(insertion_allocations,s)=(Some(panSem.Return ret),t) ->
exists ns ord,linked_ready t tab heap ns ord size stride (2*cap) count(ni+n2w 1)%w.
Proof.
intros ni count bits stored Lay Journal Head Room Pos LZ NZ Fresh Free Sub Par Strict Facts Query Earlier Hp Lim KB Ak An Ao Ah End Str Min Sep K M T Bit V N P Run.
pose proof(proj1 Journal) as Index.
destruct(external_pair_routed s t tab heap keys nodes order pos size stride lanes cap root next n p d live tag key witness side value ret Lay Index Head Room Pos LZ NZ Fresh Free Sub Par Strict Facts Query Earlier Hp Lim KB Ak An Ao Ah End Str Min Sep K M T Bit V N P Run) as(ns & ord & Routed).
pose proof Index as(Ranges & _ & _ & _ & _ & _ & _ & (_ & _ & Bounds & _) & _).
assert(BN:w2n n<=cap) by exact(Bounds n Sub).
assert(BP:w2n p<=cap) by(destruct Par as[(-> & _)|(Valid & _)];[apply N.le_0_l|exact(Bounds p Valid)]).
destruct(internal_growth_pair_layout s t tab heap keys nodes order pos size stride cap next n p d value ret (conj Lay Head) Hp ltac:(destruct Ranges as(A & B & _);lia) Lim Min Room Pos BN BP M T Bit V N P Run) as(nodes2 & order2 & Layout).
pose proof Layout as((_ & _ & _ & _ & _ & _ & _ & _ & (_ & NPtr) & _ & (_ & OPtr)) & _).
pose proof Routed as((_ & _ & _ & _ & (_ & N2) & (_ & O2) & _) & _).
rewrite NPtr in N2;injection N2 as <-;rewrite OPtr in O2;injection O2 as <-.
pose proof Lay as(_ & KL & KR & _ & Width & _).
assert(Fits:growth_fits cap stride /\allocated_growth_fits cap stride).
{ unfold growth_fits,allocated_growth_fits;split;intros j [->|[->| ->]];change(dimword 64) with 18446744073709551616;pose proof Ranges as(HL & NR & OR2);change(w2n heap_limit) with 2952790016 in OR2;nia. }
destruct(last_fresh_pair_journal s t tab heap keys nodes order pos size stride cap root next n p d live tag value ret Lay Journal Head Room ltac:(destruct Ranges as(_ & NR & _);lia) Hp Lim An Ao End (proj1 Fits)(proj2 Fits) Pos LZ NZ Free Sub Par Strict M T Bit V N P Run) as(ns1 & od1 & J).
pose proof(proj1 J) as(_ & _ & _ & _ & [_ NP] & [_ OP] & _).
rewrite NPtr in NP;injection NP as <-;rewrite OPtr in OP;injection OP as <-.
exists nodes2,order2;split;[exact Layout|exists(splice_root p ni root),(inserted_live live ni next),(inserted_tag tag ni next d bits);split;[exact(conj Routed J)|]].
pose proof Ranges as(_ & _ & OR);change(w2n heap_limit) with 2952790016 in OR.
assert(NI:w2n ni=cap+1) by(unfold ni;rewrite frame_slot_offset by(change(dimword 64) with 18446744073709551616;lia);lia).
intros i [Valid|[->| ->]];rewrite frame_slot_offset by(change(dimword 64) with 18446744073709551616;lia).
- split;[destruct(N.eq_dec(w2n i)0) as[Z|Ne];[exfalso;apply(NZ i Valid);apply word_eq_w2n;exact Z|lia]|pose proof(Bounds i Valid);lia].
- lia.
- lia.
Qed.

Import Qz583 Qz582 Qz559 Qz57f Qz1b3 Qza0 Qz7f Qz54d Qz1c1 Qz7a.
Import Qz5b3 Qz5a2 Qz592 Qz587 Qz591 Qz55a.
Import Qz5b4 Qz5b6.
Import Qz812 Qz5c9 Qz813 Qz5be.
Import Qzdc8 Qzdbe.

Theorem searched_external_journal {F} (s t:state 64 F) tab heap keys nodes order pos size stride lanes cap root next d live tag value key side leaf ret:
let ni:=(next+n2w 1)%w in let count:=(pos+n2w 1)%w in let bits:=(n2w size*n2w 8)%w in let stored:=fun i=>slot_address keys i stride in
insertion_table_layout s tab keys nodes order pos size stride cap ->
linked_journal_table s tab nodes order root(n2w size)pos cap live tag ->
node_header s tab(n2w 0)next cap stride ->0<w2n next ->w2n next=cap ->w2n pos<cap ->
heap_ptr_at s heap ->w2n heap<=w2n heap_limit ->sourceBase<=w2n keys ->aligned 3 keys ->aligned 3 nodes ->aligned 3 order ->aligned 3 heap ->w2n order+(cap+1)*8<=w2n heap ->stride=8*lanes ->2<=cap ->external_table_query tab heap keys nodes order cap stride key size ->
(forall i,live i ->0<w2n i<w2n next) ->mapped s ->has_word s(strlit "t")tab ->has_word s(strlit "d")d ->
FLOOKUP(locals s)(strlit "value")=Some(Val value) ->has_word s(strlit "key")key ->
w2n d<w2n bits ->tag leaf=bits ->partitioned_keys s nodes live tag stored bits ->shared_key_prefix s nodes live tag stored bits ->key_bit s key d=Some side ->key_bit s(stored leaf)d=Some(negb side) ->
(forall q,w2n q<w2n d ->key_bit s key q=key_bit s(stored leaf)q) ->
lookup_path(lookup_next s nodes key tag)(fun j=>j=n2w 0 \/tag j=bits)root leaf ->
evaluate(insertion_setup insertion_allocations,s)=(Some(panSem.Return ret),t) ->
exists ns ord,linked_ready t tab heap ns ord size stride (2*cap) count(ni+n2w 1)%w /\table_array_storage t tab (2*cap).
Proof.
intros ni count bits stored Lay Index Head Nonzero Room Pos Hp Lim KB Ak An Ao Ah End Str Min Sep Before M T D V Key Cut Leaf Parts Prefix Query Opp Earlier Path Run.
pose proof(proj1 Index) as ((Lo & NR & OR) & _ & _ & _ & [ND NV] & _ & [RD RV] & (Tree & Top & _) & _).
pose proof Lay as (_ & KL & KR & _ & W & _);change(w2n heap_limit) with 2952790016 in OR.
assert(NZ:forall i,live i ->i<>n2w 0) by(intros i L Eq;specialize(Before i L);rewrite Eq in Before;change(0<0<w2n next) in Before;lia).
destruct(insertion_setup_strict s t insertion_allocations nodes root bits live tag d key stored leaf ret NZ Tree Top D Cut Key Leaf Parts ltac:(rewrite Query,Opp;destruct side;discriminate) Path
(header_read_at s tab 40 nodes T ND NV)(header_read_at s tab 56 root T RD RV) Run) as (u & fin & (i & p & I & L & P & Par & Strict & Located) & Fr & Loc & Tail & Final).
assert(Tu:has_word u(strlit "t")tab) by(unfold has_word;rewrite(Loc(strlit "t")eq_refl ltac:(discriminate) ltac:(discriminate) ltac:(discriminate));exact T).
assert(Du:has_word u(strlit "d")d) by(unfold has_word;rewrite(Loc(strlit "d")eq_refl ltac:(discriminate) ltac:(discriminate) ltac:(discriminate));exact D).
assert(Vu:FLOOKUP(locals u)(strlit "value")=Some(Val value)) by(rewrite(Loc(strlit "value")eq_refl ltac:(discriminate) ltac:(discriminate) ltac:(discriminate));exact V).
assert(Ku:has_word u(strlit "key")key) by(unfold has_word;rewrite(Loc(strlit "key")eq_refl ltac:(discriminate) ltac:(discriminate) ltac:(discriminate));exact Key).
assert(Facts:split_key_facts s nodes bits live tag stored i leaf d side).
{ split;[exact Located|split;[exact Leaf|split;[exact Parts|split;[exact Prefix|]]]].
intros x X Desc;rewrite(Prefix i x leaf L X Leaf Desc Located d Strict);exact Opp. }
assert(IS:w2n ni=w2n next+1) by(apply frame_slot_offset;change(dimword 64) with 18446744073709551616;lia).
assert(LZ:next<>n2w 0) by(intros E;rewrite E in Nonzero;change(0<0) in Nonzero;lia).
assert(Fresh:~live ni) by(intro Valid;specialize(Before ni Valid);lia).
assert(Free:~live next) by(intro Valid;specialize(Before next Valid);lia).
assert(Post:exists ns ord,linked_ready fin tab heap ns ord size stride (2*cap) count(ni+n2w 1)%w).
{ apply(external_linked_pair_ready u fin tab heap keys nodes order pos size stride lanes cap root next i p d live tag key leaf side value ret);try assumption.
all:first [change(heap_ptr_at(state_frame u)heap)|change(insertion_table_layout(state_frame u)tab keys nodes order pos size stride cap)|change(linked_journal_table(state_frame u)tab nodes order root(n2w size)pos cap live tag)|change(node_header(state_frame u)tab(n2w 0)next cap stride)|change(insertion_parent live tag(recorded_edge(state_frame u)nodes)root d p i)|change(mapped(state_frame u))|change(split_key_facts(state_frame u)nodes bits live tag stored i leaf d side)|change(key_bit(state_frame u)key d=Some side)|change(forall q,w2n q<w2n d ->key_bit(state_frame u)key q=key_bit(state_frame u)(stored leaf)q)];rewrite Fr;assumption. }
assert(Frame:table_array_storage fin tab (2*cap)).
{ apply(internal_growth_pair_storage u fin tab heap keys nodes order pos size stride cap next i p d value ret);try assumption.
- change(fresh_layout(state_frame u)tab keys nodes order pos size stride cap next);rewrite Fr;exact(conj Lay Head).
- change(heap_ptr_at(state_frame u)heap);rewrite Fr;exact Hp.
- lia.
- pose proof(Before i L);lia.
- destruct Par as[(-> & _)|(VP & _)];[apply N.le_0_l|pose proof(Before p VP);lia].
- change(mapped(state_frame u));rewrite Fr;exact M. }
destruct Post as(ns & ord & Post);exists ns,ord;split;[|change(table_array_storage(state_frame t)tab (2*cap));rewrite <-Final;exact Frame];change(linked_ready(state_frame t)tab heap ns ord size stride (2*cap) count(ni+n2w 1)%w);rewrite <-Final;exact Post.
Qed.

Import Qz583 Qz582 Qz559 Qz57f Qz1b3 Qz7f Qz54d Qz1c1 Qz7a.
Import Qz592 Qz591 Qz1b0 Qz1c3 Qza0 Qz5a0.
Import Qz5a1 Qz534 Qz192 Qz1ad Qz19a Qz54c.
Import Qz55a.

Import Qz5c9 Qz59a Qz5b6 Qz5b4 Qz5be.
Import Qzdc7 Qzdc8 Qzdca Qzdbe.

Theorem external_linked_comparison {F} (s t:state 64 F) tab heap keys nodes order pos size stride lanes cap root next live tag value key leaf ret:
let stored:=fun i=>slot_address keys i stride in let bits:=(n2w size*n2w 8)%w in
insertion_table_layout s tab keys nodes order pos size stride cap ->routed_index s tab nodes order root size pos cap live tag stored ->linked_journal_table s tab nodes order root(n2w size)pos cap live tag ->
node_header s tab(n2w 0)next cap stride ->0<w2n next ->w2n next=cap ->w2n pos<cap ->
heap_ptr_at s heap ->w2n heap<=w2n heap_limit ->sourceBase<=w2n keys ->aligned 3 keys ->aligned 3 nodes ->aligned 3 order ->aligned 3 heap ->w2n order+(cap+1)*8<=w2n heap ->stride=8*lanes ->2<=cap ->external_table_query tab heap keys nodes order cap stride key size ->
(forall i,live i ->0<w2n i<w2n next) ->mapped s ->has_word s(strlit "t")tab ->
FLOOKUP(locals s)(strlit "value")=Some(Val value) ->has_word s(strlit "key")key ->
has_word s(strlit "klen")(n2w size) ->table_key_width size ->has_word s(strlit "leaf")leaf ->live leaf ->tag leaf=bits ->
eval s existing_key_address=Some(ValWord(stored leaf)) ->lookup_path(lookup_next s nodes key tag)(fun j=>j=n2w 0 \/tag j=bits)root leaf ->
evaluate(set_comparison,s)=(Some(panSem.Return ret),t) ->growing_linked_result t tab heap keys nodes order size stride cap pos next.
Proof.
intros stored bits Lay Routed Link Head Nonzero Room Pos Hp Lim KB Ak An Ao Ah End Str Min Sep Before M T V Key Len Width Leaf Live Tag A Path Run.
destruct(table_key_prefix_path s t (stored leaf)key size ret M Key A Len Width Run) as [(f & w & fin & Ne & Up & Frame)|(f & g & d & fin & side & Small & Side & Opp & Earlier & New & Frame)].
- left;split.
+ lazymatch type of Up with evaluate(_,?st)=_=>set(pre:=st) in Up end.
pose proof(Before leaf Live) as LL.
change(fresh_layout(state_frame t)tab keys nodes order pos size stride cap next);rewrite Frame.
exact(existing_fresh_layout pre fin tab keys nodes order pos size stride cap next leaf value ret (conj Lay Head) ltac:(lia)
ltac:(unfold pre,has_word;cbn [set_clock set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact T)
ltac:(unfold pre,has_word;cbn [set_clock set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Leaf)
ltac:(unfold pre;cbn [eval set_clock set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact V) Up).
+ exists root,live,tag;split;[|exact Before];split.
2:{ change(linked_journal_table(state_frame t)tab nodes order root(n2w size)pos cap live tag);rewrite Frame.
lazymatch type of Up with evaluate(_,?st)=_=>set(pre:=st) in Up end.
apply(update_existing_linked pre fin tab nodes order root(n2w size)pos cap live tag leaf value ret Link Live Tag);try exact Up;
unfold pre,has_word;cbn [eval set_clock set_var set_locals locals];rewrite FLOOKUP_UPDATE;assumption. }
apply(routed_index_frame fin t _ _ _ _ _ _ _ _ _ _ Frame).
lazymatch type of Up with evaluate(_,?st)=_=>set(pre:=st) in Up end.
pose proof Lay as (_ & LK & KN & _ & Size & _).
apply(update_existing_routed pre fin tab keys nodes order root size stride pos cap live tag leaf value ret Routed LK KN Size Live).
* rewrite <-word_mul_n2w;exact Tag.
* unfold pre,has_word;cbn [set_clock set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact T.
* unfold pre,has_word;cbn [set_clock set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Leaf.
* unfold pre;cbn [eval set_clock set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact V.
* exact Up.
- right;lazymatch type of New with evaluate(_,?st)=_=>set(pre:=st) in New end.
destruct Routed as (Index & Part & Prefix).
assert(Cut:w2n d<w2n bits) by(unfold bits;rewrite word_mul_n2w,w2n_n2w,N.mod_small;[exact Small|exact(proj2(table_key_width_fits _ Width))]).
assert(Tu:has_word pre(strlit "t")tab) by(unfold pre,has_word;cbn [set_clock set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T).
assert(Ku:has_word pre(strlit "key")key) by(unfold pre,has_word;cbn [set_clock set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Key).
assert(Vu:FLOOKUP(locals pre)(strlit "value")=Some(Val value)) by(unfold pre;cbn [set_clock set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact V).
assert(Du:has_word pre(strlit "d")d) by apply bind_same.
destruct(searched_external_journal pre fin tab heap keys nodes order pos size stride lanes cap root next d live tag value key side leaf ret Lay Link Head Nonzero Room Pos Hp Lim KB Ak An Ao Ah End Str Min Sep Before M Tu Du Vu Ku Cut Tag ltac:(rewrite word_mul_n2w;exact Part) ltac:(rewrite word_mul_n2w;exact Prefix) Side Opp Earlier Path New) as(ns & ord & Ready & Storage).
exists ns,ord;split;[|change(table_array_storage(state_frame t)tab (2*cap));rewrite Frame;exact Storage];change(linked_ready(state_frame t)tab heap ns ord size stride (2*cap)(pos+n2w 1)%w((next+n2w 1)+n2w 1)%w);rewrite Frame;exact Ready.
Qed.
Theorem external_linked_set {F} (s t:state 64 F) tab heap keys nodes order pos size stride lanes cap next value key ret:
linked_ready s tab keys nodes order size stride cap pos next ->0<w2n next ->w2n next=cap ->w2n pos<cap ->
heap_ptr_at s heap ->w2n heap<=w2n heap_limit ->sourceBase<=w2n keys ->aligned 3 keys ->aligned 3 nodes ->aligned 3 order ->aligned 3 heap ->w2n order+(cap+1)*8<=w2n heap ->stride=8*lanes ->2<=cap ->external_table_query tab heap keys nodes order cap stride key size ->
mapped s ->has_word s(strlit "t")tab ->
FLOOKUP(locals s)(strlit "value")=Some(Val value) ->has_word s(strlit "key")key ->
table_key_width size ->evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
growing_linked_result t tab heap keys nodes order size stride cap pos next.
Proof.
intros ((Lay & Head) & root & live & tag & [Routed Link] & Before) Nonzero Room Pos Hp Lim KB Ak An Ao Ah After Lanes Min Sep M T V K Width Run.
set(stored:=fun i=>slot_address keys i stride) in *.
pose proof Routed as ((R & _ & Len & _ & Ns & _ & Root & (Tree & Top & _) & _) & _).
pose proof Lay as (_ & _ & _ & _ & _ & _ & Str & Ks & _).
destruct(returned_decl _ _ _ _ _ _ _ Run) as (len & last1 & Read & R1 & ->).
change(eval s (table_arg 0)=Some len) in Read;rewrite(header_read_at _ _ _ _ T (proj1 Len) (proj2 Len)) in Read;injection Read as <-.
destruct(returned_decl _ _ _ _ _ _ _ R1) as (str & last2 & ReadS & R2 & ->).
assert(T1:has_word (set_var(strlit "klen")(ValWord(n2w size))s)(strlit "t")tab) by(apply bind_other;[discriminate|exact T]).
change(eval(set_var(strlit "klen")(ValWord(n2w size))s)(table_arg 8)=Some str) in ReadS.
rewrite(header_read_at _ _ _ _ T1 (proj1 Str)(proj2 Str)) in ReadS;injection ReadS as <-.
lazymatch type of R2 with evaluate(_,?st)=_=>set(before:=st) in * end.
assert (Tb:has_word before (strlit "t") tab) by (unfold before,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T).
destruct(returned_bind_state _ _ _ _ _ _ _ _ R2) as (vs & b & ls & rt & val & z & u & A & L & Call & Tail & ->);clear Run R1 R2.
assert(Kb:has_word before(strlit "key")key) by(unfold before,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact K).
cbn [extra.OPT_MMAP eval] in A;rewrite Tb,Kb in A;injection A as <-.
assert (Fn:FLOOKUP guest_table(strlit "htab_find_leaf")=Some([(strlit "t",One);(strlit "key",One)],(function_body guestFn_htab_find_leaf,One))) by (vm_compute;reflexivity).
unfold lookup_code in L;change(code before) with (code s) in L;rewrite (proj1 M),Fn in L;destruct(_ && _)%bool in L;[|discriminate L].
injection L as B LS RT;subst b ls rt.
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st) in * end.
destruct(lookup_routed_result entry z tab(n2w size)nodes root live tag key val eq_refl eq_refl Len Ns Root Tree Top Call) as (leaf & -> & Valid & Path).
destruct(lookup_terminal_result entry z tab(n2w size)nodes root live tag _ eq_refl Len Ns Root Tree Top Call) as (other & Eq & _ & Terminal);injection Eq as <-.
assert(NZ:leaf<>n2w 0) by(intro Eq;pose proof(Before leaf Valid) as B;rewrite Eq in B;change(0<0<w2n next) in B;lia).
destruct Terminal as [Zero|Tag];[contradiction|].
pose proof(leaf_preserves_frame entry z _ (proj1 M) Call) as Frame.
destruct(returned_decl _ _ _ _ _ _ _ Tail) as (keyptr & last & KR & End & ->).
lazymatch type of KR with eval ?q _=_=>set(lookup_end:=q) in * end.
assert(Tl:has_word lookup_end(strlit "t")tab) by(unfold lookup_end,before,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T).
assert(KSlot:leaf_table_slot lookup_end tab 32 keys) by(change(leaf_table_slot(state_frame z)tab 32 keys);rewrite Frame;exact Ks).
change(eval lookup_end(table_arg 32)=Some keyptr) in KR;rewrite(header_read_at _ _ _ _ Tl(proj1 KSlot)(proj2 KSlot)) in KR;injection KR as <-.
lazymatch type of End with evaluate(_,?st)=_=>set(st0:=st) in * end.
assert(F0:state_frame st0=state_frame s) by exact Frame.
assert(L:has_word st0(strlit "leaf")leaf) by(unfold st0,lookup_end,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
change(evaluate(Seq(If zero_leaf_guard first_insert_arm panLang.Skip)set_comparison,st0)=(Some(panSem.Return ret),last)) in End.
rewrite evaluate_eqn in End;cbn [evaluate_body] in End;rewrite fix_clock_evaluate,(evaluate_eqn (If _ _ _)) in End;cbn [evaluate_body] in End.
assert (Z:eval st0 zero_leaf_guard=Some(ValWord(n2w 0))).
{ cbn [zero_leaf_guard eval];rewrite L;cbn [ValWord word_cmp];destruct(bool_decide(leaf=n2w 0)) eqn:Q;[apply bool_decide_spec in Q;contradiction|reflexivity]. }
rewrite Z in End;change (negb(bool_decide((n2w 0:word 64)=n2w 0))) with false in End.
rewrite(evaluate_eqn panLang.Skip) in End;cbn [evaluate_body] in End.
assert(Adr:eval st0 existing_key_address=Some(ValWord(stored leaf))).
{ unfold existing_key_address,st0,lookup_end,before;cbn [eval extra.OPT_MMAP set_var set_locals locals];rewrite !FLOOKUP_UPDATE.
change(Some(ValWord(keys+(leaf*n2w stride+n2w 0))%w)=Some(ValWord(slot_address keys leaf stride))).
unfold slot_address,byte_offset;rewrite(proj1 WORD_ADD_0),<-(n2w_w2n leaf) at 1;rewrite word_mul_n2w;reflexivity. }
change(growing_linked_result last tab heap keys nodes order size stride cap pos next).
apply(external_linked_comparison st0 last tab heap keys nodes order pos size stride lanes cap root next live tag value key leaf ret).
- change(insertion_table_layout(state_frame st0)tab keys nodes order pos size stride cap);rewrite F0;exact Lay.
- exact(routed_index_frame s st0 _ _ _ _ _ _ _ _ _ _ F0 Routed).
- change(linked_journal_table(state_frame st0)tab nodes order root(n2w size)pos cap live tag);rewrite F0;exact Link.
- change(node_header(state_frame st0)tab(n2w 0)next cap stride);rewrite F0;exact Head.
- exact Nonzero.
- exact Room.
- exact Pos.
- change(heap_ptr_at(state_frame st0)heap);rewrite F0;exact Hp.
- exact Lim.
- exact KB.
- exact Ak.
- exact An.
- exact Ao.
- exact Ah.
- exact After.
- exact Lanes.
- exact Min.
- exact Sep.
- exact Before.
- exact(mapped_preserved _ entry _ _ Call M).
- unfold st0,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Tl.
- unfold st0,lookup_end,before;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact V.
- unfold st0,lookup_end,before,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact K.
- unfold st0,lookup_end,before,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity.
- exact Width.
- exact L.
- exact Valid.
- exact Tag.
- exact Adr.
- change(lookup_path(lookup_next(state_frame st0)nodes key tag)(fun j=>j=n2w 0 \/tag j=(n2w size*n2w 8)%w)root leaf);rewrite F0;exact Path.
- exact End.
Qed.
End Qzf93.

Module Qzf94.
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
Import Qzd Qzb Qzf Qzb0 Qz6f Qzeb Qz19e Qz1b5 Qz1ae Qz1e Qzfc Qz175 Qz191 Qz12c Qzc4.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1a0 Qz19b Qz96 Qz9b Qz9c Qz9d Qz99 Qzc7 Qzc4 Qz8a Qzf Qzd Qz19d Qz199 Qzb4 Qz197 Qz22 Qz136 Qzfe Qzd5.
Import Qz19c Qzd6 Qz1b5 Qz1b6 Qz1b9.
Import Qz1ba.
Import Qz1bb Qz1b7.
Import Qz195 Qz19a.
Import Qz1bd Qz1bc.
Import Qz1be Qz1bf.
Import Qz1c0.
Import Qz510.
Import Qz511 Qz1ad Qz1b8 Qz19f Qz192 Qza0.
Import Qz519 Qz517 Qz1ac Qz1a1 Qz51d Qz51c Qz1ab.
Import Parameters.
Import Qz51e Qz525 Qz524 Qz1aa.
Import Qz198 Qz52c Qz515.
Import Qza0f Qza10 Qza0d Qza0e Qza0c.
Import alignment.
Import Qza12 Qza13 Qzd81 Qze03 Qza0f Qz592 Qze19 Qze02 Qzd80 Qzc45.
Import Qzd90 Qz53c Qz55d Qz531 Qze1a Qze1b Qze1c Qza0d Qze1e Qz53d Qz318 Qze00 Qze24 Qz537.
Import Qze25 Qze2c Qze29 Qze1f.
Import Qze2d Qz19f Qz525.
Import Qze2e Qze2f Qze32 Qze2a.
Import Qze34 Qzdc8 Qzdcb Qzdcc Qz5c9 Qz817.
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
Import Qzd Qzb Qzf Qzb0 Qz6f Qzeb Qz19e Qz1b5 Qz1ae Qz1e Qzfc Qz175 Qz191 Qz12c Qzc4.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1a0 Qz19b Qz96 Qz9b Qz9c Qz9d Qz99 Qzc7 Qzc4 Qz8a Qzf Qzd Qz19d Qz199 Qzb4 Qz197 Qz22 Qz136 Qzfe Qzd5.
Import Qz19c Qzd6 Qz1b5 Qz1b6 Qz1b9.
Import Qz1ba.
Import Qz1bb Qz1b7.
Import Qz195 Qz19a.
Import Qz1bd Qz1bc.
Import Qz1be Qz1bf.
Import Qz1c0.
Import Qz510.
Import Qz511 Qz1ad Qz1b8 Qz19f Qz192 Qza0.
Import Qz519 Qz517 Qz1ac Qz1a1 Qz51d Qz51c Qz1ab.
Import Parameters.
Import Qz51e Qz525 Qz524 Qz1aa.
Import Qz198 Qz52c Qz515.
Import Qza0f Qza10 Qza0d Qza0e Qza0c.
Import alignment.
Import Qza12 Qza13 Qzd81 Qze03 Qza0f Qz592 Qze19 Qze02 Qzd80 Qzc45.
Import Qzd90 Qz53c Qz55d Qz531 Qze1a Qze1b Qze1c Qza0d Qze1e Qz53d Qz318 Qze00 Qze24 Qz537.
Import Qze25 Qze2c Qze29 Qze1f.
Import Qze2d Qz19f Qz525.
Import Qze2e Qze2f Qze32 Qze2a.
Import Qze33 Qz55b.
Import Qze35 Qze52 Qze4e Qze51 Qz80c Qz80b Qz817 Qzdff.
Import Qzf26.
Import Qz55a Qzf92 Qzf93 Qzf91 Qzf90.
Theorem external_growing_row {F}(s t:state 64 F)hp r pos frontier live tag root key value ret:
let a:=table_arrays_at r in let tab:=table_address r in let cap:=array_capacity a in let size:=table_bytes r in
reusable_instance_ready s hp r ->0<w2n pos ->linked_row_at s r pos frontier live tag [] root ->w2n frontier=cap ->
heap_ptr_at s hp ->aligned 3 hp ->w2n hp<=w2n heap_limit ->
external_table_query tab hp(array_keys a)(array_nodes a)(array_order a)cap(Qza12.table_stride r)key size ->
mapped s ->has_word s(strlit "t")tab ->has_word s(strlit "key")key ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
truncate_row t hp r \/exists nodes order stop,heap_ptr_at t stop /\aligned 3 stop /\truncate_row t stop(relocated_row r hp nodes order).
Proof.
intros a tab cap size (Base & Width & Wide & Min & Ak & An & Ao & End & Rep) Pos Row AtCap Heap Align Limit KeyRoom M T K V Run.
pose proof(linked_ready_from_row s r pos frontier live tag root Row)as Ready.
pose proof Row as(Lay & Head & Pool & Bal & Nx & Bound & Journal & Part & Prefix).
pose proof Lay as((Lo & NR & OR) & KLo & _).
assert(E:(w2n pos=?0)=false)by(apply N.eqb_neq;lia);pose proof Bal as B;unfold pool_balance in B;rewrite E in B;change(w2n frontier=2*w2n pos+0)in B.
assert(Room:w2n pos<cap)by lia.
change(sourceBase<=w2n tab)in Base.
assert(KBase:sourceBase<=w2n(array_keys a))by(change(w2n tab+88<=w2n(array_keys a))in KLo;lia).
assert(Cap:2<=cap)by(unfold cap,array_capacity,a;lia).
destruct(external_linked_set s t tab hp(array_keys a)(array_nodes a)(array_order a)pos size(Qza12.table_stride r)(table_lanes r)cap frontier value key ret Ready (proj1 Nx) AtCap Room Heap Limit KBase Ak An Ao Align End eq_refl Cap KeyRoom M T V K Width Run)
as[Same|(ns & ord & New & ks' & ns' & ord' & stop & KCell & NCell & OCell & Aks & Ans & Aord & Hp & Stop & Top)].
- left;destruct(linked_ready_to_row t r pos frontier Same Bal Nx)as(l & g & rt & Link).
split;[exact(conj Base(conj Width(conj Wide(linked_contents t r hp _ _ _ _ _ _ Min Ak An Ao End Pos Link))))|right;do 6 eexists;exact(conj Pos Link)].
- set(q:=relocated_row r hp ns ord);set(cnt:=(pos+n2w 1)%w);set(next:=((frontier+n2w 1)+n2w 1)%w).
assert(Fit:cap+3<dimword 64)by(change(w2n heap_limit)with 2952790016 in OR;change(dimword 64)with 18446744073709551616;change(cap+3<18446744073709551616);change(w2n(array_order a)+(cap+1)*8<=2952790016)in OR;lia).
assert(Cn:w2n cnt=w2n pos+1)by(unfold cnt;rewrite frame_slot_offset by lia;reflexivity).
assert(Nn:w2n next=w2n frontier+2)by(unfold next;rewrite !frame_slot_offset by(rewrite ?frame_slot_offset by lia;lia);lia).
assert(Bal':pool_balance cnt next [])by(unfold pool_balance;rewrite Cn,Nn;replace(w2n pos+1=?0)with false by(symmetry;apply N.eqb_neq;lia);cbn[length];lia).
assert(Nx':0<w2n next<=array_capacity(table_arrays_at q))by(change(0<w2n next<=2*cap);lia).
destruct(linked_ready_to_row t q cnt next New Bal' Nx')as(l & g & rt & Link).
pose proof Link as(Lt & _);destruct Lt as(_ & _ & _ & _ & _ & _ & _ & (_ & Ks) & (_ & Ns) & _ & (_ & Os)).
change(gas_cell t tab 32=Word hp)in Ks;change(gas_cell t tab 40=Word ns)in Ns;change(gas_cell t tab 48=Word ord)in Os.
rewrite Ks in KCell;injection KCell as <-;rewrite Ns in NCell;injection NCell as <-;rewrite Os in OCell;injection OCell as <-.
right;exists ns,ord,stop;split;[exact Hp|split;[exact Stop|split]].
+ split;[exact Base|split;[exact Width|split;[exact Wide|apply(linked_contents t q stop cnt next l g [] rt);[change(1<=cap);lia|exact Aks|exact Ans|exact Aord|exact Top|lia|exact Link]]]].
+ right;exists cnt,next,l,g,[],rt;split;[lia|exact Link].
Qed.
Theorem public_set_high_key {F}(s t:state 64 F)hp r key value ret:
let a:=table_arrays_at r in let tab:=table_address r in let size:=table_bytes r in
truncate_row s hp r ->heap_ptr_at s hp ->aligned 3 hp ->w2n hp<=w2n heap_limit ->
w2n heap_limit<=w2n key -> w2n key+size<=dimword 64 ->mapped s ->has_word s(strlit "t")tab ->has_word s(strlit "key")key ->
FLOOKUP(locals s)(strlit "value")=Some(Val value) ->evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
truncate_row t hp r \/exists nodes order stop,heap_ptr_at t stop /\aligned 3 stop /\truncate_row t stop(relocated_row r hp nodes order).
Proof.
intros a tab size (Ready & Shape) Heap Al Lim High KeyFit M T K V Run.
pose proof Ready as(_ & _ & _ & _ & _ & _ & _ & End0 & pos0 & z & ls & free & Lay0 & _).
assert(Q:external_table_query tab hp(array_keys a)(array_nodes a)(array_order a)(array_capacity a)(Qza12.table_stride r)key size).
{ split;[right;auto|apply(moved_query_regions tab (array_keys a) (array_nodes a) (array_order a) (array_capacity a) (Qza12.table_stride r) key size);[right;auto|exact(proj1 Lay0)|exact(proj1(proj2(proj2 Lay0))) ] ]. }
assert(Sep:separated_query tab(array_order a)(array_capacity a)key size)by(left;unfold key_above_table;exact(N.le_trans _ _ _ End0 (N.le_trans _ _ _ Lim High))).
destruct Shape as[Empty|(pos & frontier & live & tag & slots & root & Pos & Row)].
{ left;exact(proj2(empty_linked_set s t hp r value ret Ready Empty M T V Run)). }
set(cap:=array_capacity a).
destruct(classical_dec(slots=[] /\w2n frontier=cap))as[(-> & Full)|Spare].
- exact(external_growing_row s t hp r pos frontier live tag root key value ret Ready Pos Row Full Heap Al Lim Q M T K V Run).
- left;pose proof Row as(Lay & Head & Pool & Bal & Nx & Rest);change(0<w2n frontier<=cap)in Nx.
assert(Room:allocation_room frontier slots cap).
{ intro E;subst slots;assert(Ne:w2n frontier<>cap)by tauto.
unfold pool_balance in Bal;assert(Z:(w2n pos=?0)=false)by(apply N.eqb_neq;lia);rewrite Z in Bal;change(w2n frontier=2*w2n pos+0)in Bal.
unfold cap,array_capacity in *;lia. }
destruct Ready as(Base & Width & Step & Min & Ak & An & Ao & End & Rep).
destruct(public_nongrowing_set s t r pos frontier live tag slots root value key ret Base An Pos Row Room Sep KeyFit M T V K Width Run)as[Old|(p & d & New)].
+ split;[exact(conj Base(conj Width(conj Step(linked_contents t r hp _ _ _ _ _ _ Min Ak An Ao End Pos Old))))|right;do 6 eexists;exact(conj Pos Old)].
+ pose proof Lay as((_ & _ & Limit) & _ & _ & Bound & _);change(w2n heap_limit)with 2952790016 in Limit.
assert(P:0<w2n(pos+n2w 1)%w)by(rewrite frame_slot_offset;[lia|change(dimword 64)with 18446744073709551616;lia]).
split;[exact(conj Base(conj Width(conj Step(linked_contents t r hp _ _ _ _ _ _ Min Ak An Ao End P New))))|right;do 6 eexists;exact(conj P New)].
Qed.
End Qzf94.

Module Qzf95.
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
Import Qzd Qzb Qzf Qzb0 Qz6f Qzeb Qz19e Qz1b5 Qz1ae Qz1e Qzfc Qz175 Qz191 Qz12c Qzc4.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1a0 Qz19b Qz96 Qz9b Qz9c Qz9d Qz99 Qzc7 Qzc4 Qz8a Qzf Qzd Qz19d Qz199 Qzb4 Qz197 Qz22 Qz136 Qzfe Qzd5.
Import Qz19c Qzd6 Qz1b5 Qz1b6 Qz1b9.
Import Qz1ba.
Import Qz1bb Qz1b7.
Import Qz195 Qz19a.
Import Qz1bd Qz1bc.
Import Qz1be Qz1bf.
Import Qz1c0.
Import Qz510.
Import Qz511 Qz1ad Qz1b8 Qz19f Qz192 Qza0.
Import Qz519 Qz517 Qz1ac Qz1a1 Qz51d Qz51c Qz1ab.
Import Parameters.
Import Qz51e Qz525 Qz524 Qz1aa.
Import Qz198 Qz52c Qz515.
Import Qza0f Qza10 Qza0d Qza0e Qza0c.
Import alignment.
Import Qza12 Qza13 Qzd81 Qze03 Qza0f Qz592 Qze19 Qze02 Qzd80 Qzc45.
Import Qzd90 Qz53c Qz55d Qz531 Qze1a Qze1b Qze1c Qza0d Qze1e Qz53d Qz318 Qze00 Qze24 Qz537.
Import Qze25 Qze2c Qze29 Qze1f.
Import Qze2d Qz19f Qz525.
Import Qze2e Qze2f Qze32 Qze2a.
Import Qze33 Qz55b.
Import Qze35 Qze52 Qze4e Qze51 Qz80c Qz80b Qz817 Qzdff.
Import Qzf26.
Import Qz55a Qzf94 Qzf27.
Definition supported_set_key tab ord cap key hp size :=
relative_table_key tab ord cap key hp size \/ (w2n heap_limit<=w2n key /\w2n key+size<=dimword 64).
Lemma supported_query_separation {F}(s:state 64 F)tab hp ks ns ord pos cap key size stride:
insertion_table_layout s tab ks ns ord pos size stride cap ->w2n ord+(cap+1)*8<=w2n hp ->aligned 3 hp ->
w2n hp<=w2n heap_limit ->supported_set_key tab ord cap key hp size ->
separated_query tab ord cap key size /\w2n key+size<=dimword 64.
Proof.
intros Lay End Al Limit [Rel|(High & Fit)].
- destruct(relative_key_query s tab hp ks ns ord pos cap key size stride Lay End Al Rel)as(Sep & _ & Room & _);split;[exact Sep|pose proof(w2n_lt hp);lia].
- split;[left;unfold key_above_table;lia|exact Fit].
Qed.
Theorem public_set_supported_key {F}(s t:state 64 F)hp r key value ret:
let a:=table_arrays_at r in let tab:=table_address r in let size:=table_bytes r in
truncate_row s hp r ->heap_ptr_at s hp ->aligned 3 hp ->w2n hp<=w2n heap_limit ->
supported_set_key tab(array_order a)(array_capacity a)key hp size ->mapped s ->has_word s(strlit "t")tab ->has_word s(strlit "key")key ->
FLOOKUP(locals s)(strlit "value")=Some(Val value) ->evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
truncate_row t hp r \/exists nodes order stop,heap_ptr_at t stop /\aligned 3 stop /\truncate_row t stop(relocated_row r hp nodes order).
Proof.
intros a tab size R H Al Lim [Rel|(High & Fit)] M T K V Run.
- exact(public_set_relative_key s t hp r key value ret R H Al Lim Rel M T K V Run).
- exact(public_set_high_key s t hp r key value ret R H Al Lim High Fit M T K V Run).
Qed.
End Qzf95.

Module Qzf96.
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
Import Qz6f Qzeb Qzd Qzf Qz4cf Qz4d4 Qzc4 Qz11.
Open Scope N_scope.
Import Qzb Qz1e Qz12c Qz12b Qz190 Qz136 Qz352 Qz960 Qz4ff.
Import Qz423 Qz1ba Qz9d Qz9c Qzb4 Qz22 Qz8e.
Import Qz972 Qz277 Qz27c Qz99 Qzc7 Qz1d0 Qza8 Qz278.
Import Qz982 Qze06 Qz27b Qz1d1 Qz24e Qz2e3 Qza1 Qza2 Qz4fe Qz2ce Qz36b Qz1db Qz209 Qzb0 Qz250 Qz34d Qz311 Qze07 Qz1e2.
Import Qze08.
Import alignment.
Import Qze09 Qzdac Qzdab Qz1dd Qz2ef Qz1e3 Qzaf Qz769 Qzda6 Qz191 Qz26 Qz96 Qz2d2 Qz4ae Qz2d0 Qze06 Qz15 Qz377 Qz1d0.
Import SourceSemantics Parameters.
Import Qze0a Qze05.
Import Qz4f7 Qze0c Qzddc Qzdd4 Qz1a0.
Import Qz258 Qz18e Qzf0c Qzecf Qzf0e Qzdff Qze0d Qzf14 Qzf64 Qzf65 Qzf33 Qzf11 Qzf1f Qzddd Qzf67 Qz257 ProtectedGlobal Qze32.
Import Qzf74 Qzf38 Qzf73 Qzf77 Qz2d4.
Import Qzf78 Qzda3.
Import Qzf76 Qzf75 Qzf57.
Import Qzf7b.
Import Qza0 Qza1.
Import Qzf7f Qz986 Qz490.
Import Qzf7d Qzf69 Qz279 Qz1d1 Qz24e Qzf7a.
Import Qzf80 Qz2da Qzf81 Qzf83 Qz30f Qz489.
Import Qz9b Qze33 Qze5d Qzf88 Qze02 Qze6a Qzd80 Qz848 Qz19f Qza12 Qz819 Qzd7d Qz4f8 Qzd9f.
Import Qz84d Qz84b Qzd7b Qzd81 Qzf8c Qzf0f Qze5e Qza0f Qz89e Qzc45 Qza0c.
Import Qze35 Qzf8e.
Import Qze6d Qzf8f Qzf8d Qzf27 Qzf26 Qzf28 Qzf8b Qz55b Qz80c.
Import Qzf95.
Theorem runtime_supported_set {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first o row r hp key value ret:
let owns:=message_table_regions bs pl rows n bo arr tx log builder fence first in
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->
List.In row(owner_rows o) ->gas_cell s(owner_record o bs tx msg)(record_offset row)=Word(table_address r) ->
truncate_row s hp r ->heap_ptr_at s hp ->aligned 3 hp ->w2n hp<=w2n heap_limit ->
supported_set_key(table_address r)(array_order(table_arrays_at r))(array_capacity(table_arrays_at r))key hp(table_bytes r) ->
mapped s ->has_word s(strlit "t")(table_address r) ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
exists stop target,heap_ptr_at t stop /\ w2n hp<=w2n stop<=w2n heap_limit /\
table_address target=table_address r /\table_bytes target=table_bytes r /\truncate_row t stop target /\
runtime_message_tables t bs pl rows n bo arr tx log builder msg fence first /\
forall base bytes addr,owns base bytes ->contained_word base bytes addr ->memory t addr=memory s addr.
Proof.
intros owns Tables Member Field R H Al Limit Rel M T K V Run.
pose proof(proj1 R)as Ready;pose proof Ready as(_ & _ & _ & _ & _ & _ & _ & End & pos & idx & live & slots & Layout & _).
destruct(supported_query_separation s _ hp _ _ _ pos _ key _ _ Layout End Al Limit Rel)as(Sep & Fit).
pose proof(public_separated_key_frame s t hp r key value ret R H Limit Sep Fit M T K V Run)as Keep.
destruct(setter_layout_globals s t hp ret M H Al Limit Run)as(Keys & stop & Ptr & Ast & Span).
pose proof(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
pose proof(Keys(strlit "bs")ltac:(cbn;auto))as Bg;pose proof(Keys(strlit "ts")ltac:(cbn;auto))as Tg.
destruct(public_set_supported_key s t hp r key (Word value) ret R H Al Limit Rel M T K V Run)as[Same|(ns & ord & stop2 & Hp2 & _ & Grown)].
- pose proof(widen_truncate_row t hp stop r (proj1 Span) Same)as New.
exists stop,r;split;[exact Ptr|split;[exact Span|split;[reflexivity|split;[reflexivity|split;[exact New|]]]]].
exact(runtime_member_after_set s t bs pl rows n bo arr tx log builder msg fence first o row r hp stop Tables Member Field H Ptr Ast Span Ready (proj1 New) Dom Byte Bg Tg (fun b n a Bound=>Keep b n a(or_intror Bound))).
- unfold heap_ptr_at in Hp2,Ptr;rewrite Ptr in Hp2;injection Hp2 as <-.
exists stop,(relocated_row r hp ns ord);split;[exact Ptr|split;[exact Span|split;[reflexivity|split;[reflexivity|split;[exact Grown|]]]]].
exact(runtime_relocated_member_after_set s t bs pl rows n bo arr tx log builder msg fence first o row r hp stop ns ord Tables Member Field H Ptr Ast Span Ready (proj1 Grown) Dom Byte Bg Tg (fun b n a Bound=>Keep b n a(or_intror Bound))).
Qed.
Theorem runtime_relative_set {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first o row r hp key value ret:
let owns:=message_table_regions bs pl rows n bo arr tx log builder fence first in
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->
List.In row(owner_rows o) ->gas_cell s(owner_record o bs tx msg)(record_offset row)=Word(table_address r) ->
truncate_row s hp r ->heap_ptr_at s hp ->aligned 3 hp ->w2n hp<=w2n heap_limit ->
relative_table_key(table_address r)(array_order(table_arrays_at r))(array_capacity(table_arrays_at r))key hp(table_bytes r) ->
mapped s ->has_word s(strlit "t")(table_address r) ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
exists stop target,heap_ptr_at t stop /\ w2n hp<=w2n stop<=w2n heap_limit /\
table_address target=table_address r /\table_bytes target=table_bytes r /\truncate_row t stop target /\
runtime_message_tables t bs pl rows n bo arr tx log builder msg fence first /\
forall base bytes addr,owns base bytes ->contained_word base bytes addr ->memory t addr=memory s addr.
Proof.
intros owns Tables Member Field R H Al Limit Rel M T K V Run.
exact(runtime_supported_set s t bs pl rows n bo arr tx log builder msg fence first o row r hp key value ret Tables Member Field R H Al Limit (or_introl Rel) M T K V Run).
Qed.
End Qzf96.

Module Qzf97.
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
Import Qzd Qzb Qzf Qzb0 Qz6f Qzeb Qz19e Qz1b5 Qz1ae Qz1e Qzfc Qz175 Qz191 Qz12c Qzc4.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1a0 Qz19b Qz96 Qz9b Qz9c Qz9d Qz99 Qzc7 Qzc4 Qz8a Qzf Qzd Qz19d Qz199 Qzb4 Qz197 Qz22 Qz136 Qzfe Qzd5.
Import Qz19c Qzd6 Qz1b5 Qz1b6 Qz1b9.
Import Qz1ba.
Import Qz1bb Qz1b7.
Import Qz195 Qz19a.
Import Qz1bd Qz1bc.
Import Qz1be Qz1bf.
Import Qz1c0.
Import Qz510.
Import Qz511 Qz1ad Qz1b8 Qz19f Qz192 Qza0.
Import Qz519 Qz517 Qz1ac Qz1a1 Qz51d Qz51c Qz1ab.
Import Parameters.
Import Qz51e Qz525 Qz524 Qz1aa.
Import Qz198 Qz52c Qz515.
Import Qza0f Qza10 Qza0d Qza0e Qza0c.
Import alignment.
Import Qza12 Qza13 Qzd81 Qze03 Qza0f Qz592 Qze19 Qze02 Qzd80 Qzc45.
Import Qzd90 Qz53c Qz55d Qz531 Qze1a Qze1b Qze1c Qza0d Qze1e Qz53d Qz318 Qze00 Qze24 Qz537.
Import Qze25 Qze2c Qze29 Qze1f.
Import Qze2d Qz19f Qz525.
Import Qze2e Qze2f Qze32 Qze2a.
Import Qze33 Qz55b.
Import Qze52 Qze4e Qze51 Qz80c Qz80b Qz817.
Import Qze59 Qze5d Qz819 Qz5be Qze34.
Import Qze67 Qze68 Qze35 Qze6a Qze5e.
Import Qze01.
Import Qze6b Qze6c Qz769.
Import Qze6d Qzf11.
Import Qzf25 Qzf26 Qzf27 Qzf28 Qzdff.
Import Qzf95.
Theorem supported_set_with_peer {F}(s t:state 64 F)hp r peer child key value ret:
truncate_row s hp r ->truncate_row s hp peer ->apart_from(instance_segments peer)r ->
frame_record child ->
heap_ptr_at s hp ->aligned 3 hp ->w2n hp<=w2n heap_limit ->supported_set_key (table_address r)(array_order(table_arrays_at r))(array_capacity(table_arrays_at r))key hp(table_bytes r) ->
mapped s ->has_word s(strlit "t")(table_address r) ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
(forall off,off+8<=280 ->load_table(memory t)child off=load_table(memory s)child off) /\
exists stop target,w2n hp<=w2n stop /\table_address target=table_address r /\table_bytes target=table_bytes r /\
truncate_row t stop target /\truncate_row t stop peer /\apart_from(instance_segments peer)target /\
apart_from(fun b n=>b=child /\n=280)target.
Proof.
intros R P Apart Fr Ptr Al Limit Relative M T K V Run.
pose proof R as((Base & Width0 & Wide & Min & Ak & An & Ao & End0 & pos0 & z & ls & slots0 & Lay0 & _) & _).
destruct(supported_query_separation s _ hp _ _ _ pos0 _ key _ _ Lay0 End0 Al Limit Relative)as(Sep0 & KeyFit).
pose proof(public_separated_key_frame s t hp r key value ret R Ptr Limit Sep0 KeyFit M T K V Run)as W.
pose proof P as((PB & PW & PS & PC) & _).
assert(Pt:truncate_row t hp peer).
{ apply(truncate_row_segments s t hp peer P (proj1(evaluate_invariants _ _ _ _ Run))(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Run))))).
intros b len c Seg Own;destruct(reusable_table_contents_segments s hp _ _ _ _ PC PB PS b len Seg)as(Low & Len & Top).
exact(W b len c (or_intror(conj Low(conj Len Top)))(proj1(apart_as_segments _ _)Apart b len Seg)Own). }
split.
- destruct Fr as(Low & Hi & _);change(w2n heap_limit<=w2n child)in Low;change(w2n child+280<=2965299200)in Hi.
intros off Off;unfold load_table;f_equal;apply(W child 280 _).
+ left;rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia.
+ apply(proj1(apart_as_segments _ _)(older_instance_apart_child s hp r child(proj1 R)ltac:(lia))child 280(conj eq_refl eq_refl)).
+ unfold contained_word;rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia.
- destruct(public_set_supported_key s t hp r key (Word value)ret R Ptr Al Limit Relative M T K V Run)as[Same|(ns & ord & stop & H & Align & New)].
+ pose proof(older_instance_apart_child t heap_limit r child(proj1(truncate_row_heap_limit t hp r Same))(proj1 Fr))as Child.
exists hp,r;exact(conj(N.le_refl _)(conj eq_refl(conj eq_refl(conj Same(conj Pt(conj Apart Child)))))).
+ set(q:=relocated_row r hp ns ord).
pose proof(proj1 New)as Ready;pose proof Ready as(_ & _ & _ & Min2 & Ak2 & An2 & Ao2 & End & pos & next & live & slots & Layout & _).
pose proof Layout as((_ & NR & _) & _ & KN & _).
cbn[relocated_row table_arrays_at array_keys array_nodes array_order]in End,NR,KN.
assert(Grow:w2n hp<=w2n stop)by lia.
pose proof(older_instance_apart_child t heap_limit q child(proj1(truncate_row_heap_limit t stop q New))(proj1 Fr))as Child.
pose proof(relocated_sibling_apart s t hp stop r peer ns ord(proj1 P)(proj1 New)Apart)as Sep.
exists stop,q;exact(conj Grow(conj eq_refl(conj eq_refl(conj New(conj(widen_truncate_row t hp stop peer Grow Pt)(conj Sep Child)))))).
Qed.
End Qzf97.

Module Qzf98.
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
Import Qz6f Qzeb Qzd Qzf Qz4cf Qz4d4 Qzc4 Qz11.
Open Scope N_scope.
Import Qzb Qz1e Qz12c Qz12b Qz190 Qz136 Qz352 Qz960 Qz4ff.
Import Qz423 Qz1ba Qz9d Qz9c Qzb4 Qz22 Qz8e.
Import Qz972 Qz277 Qz27c Qz99 Qzc7 Qz1d0 Qza8 Qz278.
Import Qz982 Qze06 Qz27b Qz1d1 Qz24e Qz2e3 Qza1 Qza2 Qz4fe Qz2ce Qz36b Qz1db Qz209 Qzb0 Qz250 Qz34d Qz311 Qze07 Qz1e2.
Import Qze08.
Import alignment.
Import Qze09 Qzdac Qzdab Qz1dd Qz2ef Qz1e3 Qzaf Qz769 Qzda6 Qz191 Qz26 Qz96 Qz2d2 Qz4ae Qz2d0 Qze06 Qz15 Qz377 Qz1d0.
Import SourceSemantics Parameters.
Import Qze0a Qze05.
Import Qz4f7 Qze0c Qzddc Qzdd4 Qz1a0.
Import Qz258 Qz18e Qzf0c Qzecf Qzf0e Qze0d Qzf14 Qzf64 Qzf65 Qzf33 Qzf11 Qzf1f Qzddd Qzf67 Qz257 ProtectedGlobal Qza0f Qze32.
Import Qzf74 Qzf38 Qzf73 Qzf77 Qz2d4.
Import Qzf78 Qzda3.
Import Qzf76 Qzf75 Qzf57.
Import Qzf7b.
Import Qza0 Qza1.
Import Qzf7f Qz986 Qz490.
Import Qzf7d Qzf69 Qz279 Qz1d1 Qz24e Qzf7a.
Import Qzf80 Qz2da Qzf81 Qzf83 Qz30f Qz489.
Import Qze33 Qze5d Qzf88 Qze02 Qze6a Qzd80 Qz848 Qz19f Qza12 Qz819 Qzd7d Qz4f8 Qzd9f.
Import Qzf8a Qzf28 Qz55b Qz55a Qzf8b Qzf8d Qzd81 Qze6d Qz9b Qzdff Qza0c.
Import Qz1c0 Qz1bd Qz1b6.
Import Qzf26 Qzf27 Qzf96 Qzf29.
Import Qzf95 Qzf97.
Definition warm_relative_key {F}(s:state 64 F) tab key :=
exists hp,heap_ptr_at s hp /\supported_set_key tab (load_table(memory s)tab 48) (w2n(load_table(memory s)tab 80)) key hp 20.
Theorem relative_warm_set {F}(s t:state 64 F) ev rec root bs pl rows n bo arr tx log builder msg fence first key value ret:
frame_record ev ->frame_record root ->mapped s ->
let tab:=load_table(memory s)ev 168 in
message_setup_state s ev rec root bs pl rows n bo arr tx log builder msg fence first ->
warm_relative_key s tab key ->
has_word s(strlit "t")tab ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
message_setup_state t ev rec root bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros EvFr Fr M tab ((hp0 & fp & top & (Hp0 & Fp & Top) & Ord) & Ar & (Ev & Cur & Empty & Stack) & (Av & Sv) & a & b & Tables & (floor & Rows) & (A & B)) (start & Start & Rel) Tab K V Run.
destruct(rebase_child_rows s bs pl rows n bo arr tx log builder msg fence first root floor a b Tables Rows A B)as(hp & H & Al & Limit & Pa & Pb & Wa & Wb & Ra & Rb & Apart & Ca & Cb).
assert(Addr:table_address a=tab)by(unfold tab;congruence).
assert(Field:gas_cell s msg 152=panSem.Word(table_address a))by(rewrite Addr;unfold tab;rewrite Av;apply load_cell_word).
rewrite <-Addr in Tab,Rel;unfold heap_ptr_at in Start,H;rewrite H in Start;injection Start as <-.
pose proof(proj1 Ra)as Ready;pose proof Ready as(Base & Width & Wide & Contents);pose proof Contents as(_ & _ & _ & _ & End & _).
destruct Contents as(_ & _ & _ & _ & _ & pos & next & live & slots & Lay & Header & _).
pose proof Lay as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Order).
destruct(Header 80 _ (or_intror(or_intror(or_introl eq_refl))))as(_ & Cap).
unfold load_table in Rel;unfold gas_cell in Order,Cap;rewrite Order,Cap in Rel;cbn[theWord]in Rel.
rewrite w2n_n2w,N.mod_small in Rel by(pose proof(w2n_lt hp);lia);rewrite <-Wa in Rel.
destruct(supported_query_separation s _ hp _ _ _ pos _ key _ _ Lay End Al Limit Rel)as(Sep & Fit).
pose proof(public_separated_key_frame s t hp a key value ret Ra H Limit Sep Fit M Tab K V Run)as Keep.
destruct(runtime_supported_set s t bs pl rows n bo arr tx log builder msg fence first warm_fields (Build_record_table 152 20 24 4) a hp key value ret Tables (or_introl eq_refl) Field Ra H Al Limit Rel M Tab K V Run)as(stop & tgt & Hp & Span & _ & _ & _ & New & Regions).
destruct(setter_layout_globals s t hp ret M H Al Limit Run)as(Keys & stop2 & H2 & Sal & _).
unfold heap_ptr_at in H2,Hp;rewrite Hp in H2;injection H2 as <-.
destruct(supported_set_with_peer s t hp a b root key value ret Ra Rb Apart Fr H Al Limit Rel M Tab K V Run)as(_ & roof & target & _ & Ta & Tw & RaT & RbT & SepT & ChildT).
pose proof(proj2(proj2(proj2 Ready)))as Contents.
assert(High:forall addr,w2n heap_limit<=w2n addr ->memory t addr=memory s addr).
{ intros addr Big;apply(Keep addr 8 addr(or_introl Big));[|unfold contained_word;lia].
apply(proj1(apart_as_segments(fun base len=>base=addr /\len=8)a));[|exact(conj eq_refl eq_refl)].
intros base len c width [-> ->] Seg;right;destruct(reusable_table_contents_segments s hp _ _ _ _ Contents Base Wide c width Seg)as(_ & _ & Roof);lia. }
assert(Word:forall child,frame_record child ->forall i,i<=272 ->memory t(child+n2w i)%w=memory s(child+n2w i)%w).
{ intros child(Floor & Roof & _) i Small;change(w2n child+280<=2965299200)in Roof;apply High;change(scratchStart<=w2n(child+n2w i)%w);rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia. }
assert(Msg:forall i,i<=160 ->memory t(msg+n2w i)%w=memory s(msg+n2w i)%w).
{ intros i Bound;destruct Tables as(h & old & fresh & warm & _ & _ & _ & _ & _ & Floor & MsgEnd & _).
apply(Regions fence (w2n first-w2n fence));[right;auto|unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt first);lia);lia]. }
assert(Updated:ordered_arenas stop fp top).
{ destruct Ord as(Bs & Lm & Floor & ArenaOrder & Ceiling & Al0 & AlF & AlT);unfold heap_ptr_at in H;rewrite Hp0 in H;injection H as <-;unfold ordered_arenas;change(w2n hp0<=w2n stop<=scratchStart)in Span;change(w2n heap_limit)with scratchStart;repeat split;assumption ||lia. }
split;[exists stop,fp,top;split;[unfold arena_pointers;split;[exact Hp|rewrite !Keys by(cbn;intuition congruence);auto]|exact Updated]|split;[destruct Ar as(f & u & Fptr & U & Ge);exists f,u;rewrite !Keys by(cbn;intuition congruence);auto|split]].
- split;[unfold active_child;rewrite Keys by(cbn;intuition congruence);exact Ev|split;[rewrite Keys by(cbn;intuition congruence);exact Cur|split;[destruct Empty as(w & W);exists w;rewrite Keys by(cbn;intuition congruence);exact W|]]].
destruct Stack as(base & sp & cap & f & upper & S1 & S2 & S3 & Rest);exists base,sp,cap,f,upper;unfold gas_cell in *;rewrite !(Word ev EvFr) by lia;rewrite !Keys by(cbn;intuition congruence);auto 8.
- split;[unfold child_message_links,load_table in *;rewrite !(Word ev EvFr),!Msg by lia;auto|].
exists target,b;split;[exact New|split].
+ exists roof;unfold child_access_rows,load_table;rewrite Ta,Tw;rewrite !(Word root Fr) by lia;exact(conj Pa(conj Pb(conj Wa(conj Wb(conj RaT(conj RbT(conj SepT(conj ChildT Cb)))))))).
+ unfold child_message_links,load_table in *;rewrite !(Word root Fr),!Msg by lia;auto.
Qed.
End Qzf98.

Module Qzf99.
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
Import Qz6f Qzeb Qzd Qzf Qz4cf Qz4d4 Qzc4 Qz11.
Open Scope N_scope.
Import Qzb Qz1e Qz12c Qz12b Qz190 Qz136 Qz352 Qz960 Qz4ff.
Import Qz423 Qz1ba Qz9d Qz9c Qzb4 Qz22 Qz8e.
Import Qz972 Qz277 Qz27c Qz99 Qzc7 Qz1d0 Qza8 Qz278.
Import Qz982 Qze06 Qz27b Qz1d1 Qz24e Qz2e3 Qza1 Qza2 Qz4fe Qz2ce Qz36b Qz1db Qz209 Qzb0 Qz250 Qz34d Qz311 Qze07 Qz1e2.
Import Qze08.
Import alignment.
Import Qze09 Qzdac Qzdab Qz1dd Qz2ef Qz1e3 Qzaf Qz769 Qzda6 Qz191 Qz26 Qz96 Qz2d2 Qz4ae Qz2d0 Qze06 Qz15 Qz377 Qz1d0.
Import SourceSemantics Parameters.
Import Qze0a Qze05.
Import Qz4f7 Qze0c Qzddc Qzdd4 Qz1a0.
Import Qz258 Qz18e Qzf0c Qzecf Qzf0e Qze0d Qzf14 Qzf64 Qzf65 Qzf33 Qzf11 Qzf1f Qzddd Qzf67 Qz257 ProtectedGlobal Qza0f Qze32.
Import Qzf74 Qzf38 Qzf73 Qzf77 Qz2d4.
Import Qzf78 Qzda3.
Import Qzf76 Qzf75 Qzf57.
Import Qzf7b.
Import Qza0 Qza1.
Import Qzf7f Qz986 Qz490.
Import Qzf7d Qzf69 Qz279 Qz1d1 Qz24e Qzf7a.
Import Qzf80 Qz2da Qzf81 Qzf83 Qz30f Qz489.
Import Qze33 Qze5d Qzf88 Qze02 Qze6a Qzd80 Qz848 Qz19f Qza12 Qz819 Qzd7d Qz4f8 Qzd9f.
Import Qzf8a Qzf28 Qz55b Qz55a Qzf8b Qzf8d Qzd81 Qze6d Qz9b Qzdff Qza0c.
Import Qz1c0 Qz1bd Qz1b6.
Definition warm_key_position {F}(s:state 64 F) tab key :=
scratchStart<=w2n key \/ separated_query tab (load_table(memory s)tab 48) (w2n(load_table(memory s)tab 80)) key 20.
Theorem positioned_warm_set_with_room {F}(s t:state 64 F) ev rec root bs pl rows n bo arr tx log builder msg fence first key value ret:
frame_record ev ->frame_record root ->mapped s ->
let tab:=load_table(memory s)ev 168 in
message_setup_state s ev rec root bs pl rows n bo arr tx log builder msg fence first ->
table_insertion_space s tab ->warm_key_position s tab key ->w2n key+20<=dimword 64 ->
has_word s(strlit "t")tab ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
message_setup_state t ev rec root bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros EvFr Fr M tab ((hp0 & fp & top & (Hp0 & Fp & Top) & Ord) & Ar & (Ev & Cur & Empty & Stack) & (Av & Sv) & a & b & Tables & (floor & Rows) & (A & B)) Space HighKey Fit Tab K V Run.
destruct(rebase_child_rows s bs pl rows n bo arr tx log builder msg fence first root floor a b Tables Rows A B)as(hp & H & Al & Limit & Pa & Pb & Wa & Wb & Ra & Rb & Apart & Ca & Cb).
assert(Addr:table_address a=tab)by(unfold tab;congruence).
assert(Field:gas_cell s msg 152=panSem.Word(table_address a))by(rewrite Addr;unfold tab;rewrite Av;apply load_cell_word).
rewrite <-Addr in Space,Tab.
pose proof(proj1 Ra)as Ready;pose proof Ready as(Base & Width & Wide & Contents);pose proof Contents as(_ & _ & _ & _ & End & _).
assert(Sep:separated_query(table_address a)(array_order(table_arrays_at a))(array_capacity(table_arrays_at a))key(table_bytes a)).
{ destruct HighKey as[HighKey|Rel].
2:{ rewrite <-Addr in Rel. destruct Contents as(_ & _ & _ & _ & _ & pos & next & live & slots & Lay & Header & _).
destruct Lay as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Order).
destruct(Header 80 _ (or_intror(or_intror(or_introl eq_refl))))as(_ & Cap).
unfold load_table in Rel;unfold gas_cell in Order,Cap;rewrite Order,Cap in Rel;cbn[theWord]in Rel.
rewrite w2n_n2w,N.mod_small in Rel by(pose proof(w2n_lt hp);lia). now rewrite Wa. }
left;unfold key_above_table;change(w2n(array_order(table_arrays_at a))+(array_capacity(table_arrays_at a)+1)*8<=w2n hp)in End;change(w2n hp<=scratchStart)in Limit;lia. }
rewrite <-Wa in Fit;pose proof(separated_set_with_room s t hp a key (Word value) ret Ra Space Sep Fit M Tab K V Run)as RaT.
destruct(setter_layout_globals s t hp ret M H Al Limit Run)as(Keys & stop & Hp & Sal & Span).
pose proof(widen_truncate_row t hp stop a (proj1 Span) RaT)as NewA.
pose proof(public_separated_key_frame s t hp a key value ret Ra H Limit Sep Fit M Tab K V Run)as Keep.
pose proof(evaluate_invariants _ _ _ _ Run)as(D & _ & Byte & _).
destruct(runtime_member_after_set s t bs pl rows n bo arr tx log builder msg fence first warm_fields (Build_record_table 152 20 24 4) a hp stop Tables (or_introl eq_refl) Field H Hp Sal Span Ready(proj1 NewA) D Byte (Keys (strlit "bs") ltac:(cbn;auto)) (Keys (strlit "ts") ltac:(cbn;auto)) (fun base len addr Bounds=>Keep base len addr(or_intror Bounds)))as(New & Regions).
assert(High:forall addr,w2n heap_limit<=w2n addr ->memory t addr=memory s addr).
{ intros addr Big;apply(Keep addr 8 addr(or_introl Big));[|unfold contained_word;lia].
apply(proj1(apart_as_segments(fun base len=>base=addr /\len=8)a));[|exact(conj eq_refl eq_refl)].
intros base len c width [-> ->] Seg;right;destruct(reusable_table_contents_segments s hp _ _ _ _ Contents Base Wide c width Seg)as(_ & _ & Roof);lia. }
assert(RbT:truncate_row t hp b).
{ apply(truncate_row_segments s t hp b Rb D Byte);intros base len addr Seg.
destruct(proj1 Rb)as(Bb & _ & Wd & Cb0);apply(Keep base len addr(or_intror(reusable_table_contents_segments s hp _ _ _ _ Cb0 Bb Wd base len Seg))(proj1(apart_as_segments _ _)Apart base len Seg)). }
assert(Word:forall child,frame_record child ->forall i,i<=272 ->memory t(child+n2w i)%w=memory s(child+n2w i)%w).
{ intros child(Floor & Roof & _) i Small;change(w2n child+280<=2965299200)in Roof;apply High;change(scratchStart<=w2n(child+n2w i)%w);rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia. }
assert(Msg:forall i,i<=160 ->memory t(msg+n2w i)%w=memory s(msg+n2w i)%w).
{ intros i Bound;destruct Tables as(h & old & fresh & warm & _ & _ & _ & _ & _ & Floor & MsgEnd & _).
apply(Regions fence (w2n first-w2n fence));[right;auto|unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt first);lia);lia]. }
assert(Updated:ordered_arenas stop fp top).
{ destruct Ord as(Bs & Lm & Floor & Order & Ceiling & Al0 & AlF & AlT);unfold heap_ptr_at in H;rewrite Hp0 in H;injection H as <-;unfold ordered_arenas;change(w2n hp0<=w2n stop<=scratchStart)in Span;change(w2n heap_limit)with scratchStart;repeat split;assumption ||lia. }
split;[exists stop,fp,top;split;[unfold arena_pointers;split;[exact Hp|rewrite !Keys by(cbn;intuition congruence);auto]|exact Updated]|split;[destruct Ar as(f & u & Fptr & U & Ge);exists f,u;rewrite !Keys by(cbn;intuition congruence);auto|split]].
- split;[unfold active_child;rewrite Keys by(cbn;intuition congruence);exact Ev|split;[rewrite Keys by(cbn;intuition congruence);exact Cur|split;[destruct Empty as(w & W);exists w;rewrite Keys by(cbn;intuition congruence);exact W|]]].
destruct Stack as(base & sp & cap & f & upper & S1 & S2 & S3 & Rest);exists base,sp,cap,f,upper;unfold gas_cell in *;rewrite !(Word ev EvFr) by lia;rewrite !Keys by(cbn;intuition congruence);auto 8.
- split;[unfold child_message_links,load_table in *;rewrite !(Word ev EvFr),!Msg by lia;auto|].
exists a,b;split;[exact New|split].
+ exists hp;unfold child_access_rows,load_table;rewrite !(Word root Fr) by lia;exact(conj Pa(conj Pb(conj Wa(conj Wb(conj RaT(conj RbT(conj Apart(conj Ca Cb)))))))).
+ unfold child_message_links,load_table in *;rewrite !(Word root Fr),!Msg by lia;auto.
Qed.
End Qzf99.

Module Qzf9a.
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
Import Qz6f Qzeb Qzd Qzf Qz4cf Qz4d4 Qzc4 Qz11.
Open Scope N_scope.
Import Qzb Qz1e Qz12c Qz12b Qz190 Qz136 Qz352 Qz960 Qz4ff.
Import Qz423 Qz1ba Qz9d Qz9c Qzb4 Qz22 Qz8e.
Import Qz972 Qz277 Qz27c Qz99 Qzc7 Qz1d0 Qza8 Qz278.
Import Qz982 Qze06 Qz27b Qz1d1 Qz24e Qz2e3 Qza1 Qza2 Qz4fe Qz2ce Qz36b Qz1db Qz209 Qzb0 Qz250 Qz34d Qz311 Qze07 Qz1e2.
Import Qze08.
Import alignment.
Import Qze09 Qzdac Qzdab Qz1dd Qz2ef Qz1e3 Qzaf Qz769 Qzda6 Qz191 Qz26 Qz96 Qz2d2 Qz4ae Qz2d0 Qze06 Qz15 Qz377 Qz1d0.
Import SourceSemantics Parameters.
Import Qze0a Qze05.
Import Qz4f7 Qze0c Qzddc Qzdd4 Qz1a0.
Import Qz258 Qz18e Qzf0c Qzecf Qzf0e Qzdff Qze0d Qzf14 Qzf64 Qzf65 Qzf33 Qzf11 Qzf1f Qzddd Qzf67 Qz257 ProtectedGlobal Qza0c Qza0f Qze32.
Import Qzf74 Qzf38 Qzf73 Qzf77 Qz2d4.
Import Qzf78 Qzda3.
Import Qzf76 Qzf75 Qzf57.
Import Qzf7b.
Import Qza0 Qza1.
Import Qzf7f Qz986 Qz490.
Import Qzf7d Qzf69 Qz279 Qz1d1 Qz24e Qzf7a.
Import Qzf80 Qz2da Qzf81 Qzf83 Qz30f Qz489.
Import Qze33 Qze5d Qzf88 Qze02 Qze6a Qzd80 Qz848 Qz19f Qza12 Qz819 Qzd7d Qz4f8 Qzd9f.
Import Qz822 Qz2c1 Qza27 Qz1e6 Qz1bd Qzc4.
Import Qzf89 Qzf24.
Import Qzf98 Qzf99 Qzf8a.
Definition supported_warm_entry {F}(s:state 64 F) ev :=
let tab:=load_table(memory s)ev 168 in root_known_empty s tab \/
(table_insertion_space s tab /\exists key,has_word s(strlit "addr")key /\warm_key_position s tab key /\w2n key+20<=dimword 64) \/
(exists key,has_word s(strlit "addr")key /\warm_relative_key s tab key).

Theorem warm_account_setup {F}(s t:state 64 F)child rec root bs pl rows n bo arr tx log builder msg fence first ret:
frame_record child ->frame_record root ->mapped s ->
message_setup_state s child rec root bs pl rows n bo arr tx log builder msg fence first ->
supported_warm_entry s child ->
evaluate(function_body guestFn_warm_address,s)=(Some(panSem.Return ret),t) ->
message_setup_state t child rec root bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros Fr Root M Live Empty Run.
set(tab:=load_table(memory s)child 168)in *;pose proof(proj1(proj1(proj2(proj2 Live))))as Ev.
assert(D:memaddrs s(child+n2w 168)%w)by(apply(scalar_frame_access s child 168 M Fr);[lia|reflexivity]).
pose proof(load_cell_word s child 168)as Slot.
change(evaluate(Seq warm_mark (panLang.Return(panLang.Const(n2w 0))),s)=(Some(panSem.Return ret),t))in Run;destruct(returning_sequence warm_mark _ s t ret eq_refl Run)as(mid & Write & End).
assert(EndFrame:state_frame t=state_frame mid).
{ rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;destruct(_<=?_)in End;injection End as _ <-;reflexivity. }
destruct(returning_local_call s mid None _ _ Write)as(pc & l & rt & rv & fin & (vals & Read & L & _) & SetCall & Inner & _).
change(extra.OPT_MMAP(eval s)[frame_slot 168;Var Local(strlit "addr");panLang.Const(n2w 1)]=Some vals)in Read.
cbn[extra.OPT_MMAP]in Read;rewrite(frame_slot_read s child 168 tab Ev D Slot)in Read.
change(eval s(Var Local(strlit "addr")))with(FLOOKUP(locals s)(strlit "addr"))in Read;destruct(FLOOKUP(locals s)(strlit "addr"))as[key|]eqn:K in Read;[|discriminate];injection Read as <-.
assert(Fs:FLOOKUP guest_table(strlit "htab_set")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(function_body guestFn_htab_set,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fs in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of SetCall with evaluate(_,?st)=_=>set(en:=st)in * end.
assert(At:message_setup_state en child rec root bs pl rows n bo arr tx log builder msg fence first)by(exact(message_setup_same s en child rec root bs pl rows n bo arr tx log builder msg fence first eq_refl eq_refl eq_refl Live)).
assert(Post:message_setup_state fin child rec root bs pl rows n bo arr tx log builder msg fence first).
{ destruct Empty as[Z|[(Space & addr & Addr & High & Fit)|(addr & Addr & Relative)]].
- exact(first_warm_account_setup en fin child rec root bs pl rows n bo arr tx log builder msg fence first (Word(n2w 1)) rv Fr Root M At Z eq_refl eq_refl SetCall).
- unfold has_word in Addr;rewrite K in Addr;injection Addr as ->.
exact(positioned_warm_set_with_room en fin child rec root bs pl rows n bo arr tx log builder msg fence first addr (n2w 1) rv Fr Root M At Space High Fit eq_refl eq_refl eq_refl SetCall).
- unfold has_word in Addr;rewrite K in Addr;injection Addr as ->.
exact(relative_warm_set en fin child rec root bs pl rows n bo arr tx log builder msg fence first addr (n2w 1) rv Fr Root M At Relative eq_refl eq_refl eq_refl SetCall). }
assert(FrT:state_frame t=state_frame fin)by(now rewrite EndFrame,Inner).
exact(message_setup_same fin t child rec root bs pl rows n bo arr tx log builder msg fence first(f_equal (@memory_globals _)FrT)(f_equal (@memaddrs _ _)FrT)(f_equal (@be _ _)FrT)Post).
Qed.




Lemma masked_warm_entry {F}(s:state 64 F) ev rec root bs pl rows n bo arr tx log builder msg fence first:
frame_record ev ->message_setup_state s ev rec root bs pl rows n bo arr tx log builder msg fence first ->
has_word s(strlit "addr")(ev+n2w 240)%w ->supported_warm_entry s ev.
Proof.
intros(Floor & Roof & _) ((hp & fp & top & (Hp & _) & _) & _) Addr.
right;right;exists(ev+n2w 240)%w;split;[exact Addr|exists hp;split;[exact Hp|right]].
change(scratchStart<=w2n ev)in Floor;change(w2n ev+280<=2965299200)in Roof.
change(scratchStart<=w2n(ev+n2w 240)%w /\w2n(ev+n2w 240)%w+20<=18446744073709551616).
rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
End Qzf9a.

Module Qzf9b.
Import Base.
Import string.
Import words.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import finite_map.
Import asm.
Import Qza0 Qzb Qzd Qzf.
Open Scope N_scope.
Local Opaque evaluate.

Lemma empty_expansion_returns {F}(s t:state 64 F)ret:
has_word s(strlit "expand_by")(n2w 0) ->evaluate(function_body guestFn_extend_memory,s)=(Some(panSem.Return ret),t) ->
state_frame t=state_frame s.
Proof.
intros Zero Run;rewrite evaluate_eqn in Run;cbn[function_body guestFn_extend_memory body evaluate_body]in Run;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in Run;cbn[evaluate_body eval]in Run.
unfold has_word in Zero;rewrite Zero in Run;change(word_cmp Equal (n2w 0)(n2w 0:word 64))with true in Run;cbn[ValWord]in Run.
change(bool_decide(n2w 1=n2w 0:>word 64))with false in Run;cbn iota in Run.
rewrite(evaluate_eqn(panLang.Return _))in Run;cbn[evaluate_body eval]in Run;destruct(_<=?_)in Run;injection Run as _ <-;reflexivity.
Qed.
End Qzf9b.

Module Qzf9c.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Qzf Qzd Qz1d0 Qza1 Qz483 Qz487 Qz488.
Open Scope N_scope.
Local Opaque evaluate.
Import Qza0 Qz30f Qzb0.
Import Qzb Qzf80 Qz8e Qz197.
Fixpoint keeps_operand_on_descent key (leaf:prog 64->bool)(p:prog 64):bool:=
if leaf p then true else match p with
|Seq a b=>framed key a && (keeps_operand_on_descent key leaf a && keeps_operand_on_descent key leaf b)
|If _ a b=>keeps_operand_on_descent key leaf a && keeps_operand_on_descent key leaf b
|Dec name _ _ q|DecCall name _ _ _ q=>negb(bool_decide(name=key)) &&keeps_operand_on_descent key leaf q
|_=>true end.
Lemma distinct_operand (k j:mlstring): negb(bool_decide(k=j))=true ->k<>j.
Proof. intros N ->;assert(T:bool_decide(j=j)=true)by(apply bool_decide_spec;reflexivity);rewrite T in N;discriminate. Qed.
Section preservation.
Context {F:Type}(root:prog 64)(start:state 64 F)(P:state 64 F->Prop)(key:mlstring)(w:word 64).
Definition operand_invocation site f args:=forall x b ls rt rv t,reached root start site x ->P x ->has_word x key w ->
Qz1d0.entry_call x f args b ls rt ->evaluate(b,set_locals ls(dec_clock x))=(Some(panSem.Return rv),t) ->P t.
Variable transfer:forall x y,state_frame y=state_frame x ->P x ->P y.
Variables (leaf:prog 64->bool)(allow:funname->bool).
Section key_leaves.
Hypothesis leaves:forall q,leaf q=true ->forall x t,reached root start q x ->P x ->has_word x key w ->evaluate(q,x)=(None,t) ->P t.
Hypothesis calls:forall site f args,allow f=true ->calls_here site f args ->operand_invocation site f args.
Theorem operand_leaf_check_sound p:fallthrough_check leaf allow p=true ->keeps_operand_on_descent key leaf p=true ->forall x t,reached root start p x ->P x ->has_word x key w ->evaluate(p,x)=(None,t) ->P t.
Proof.
induction p;cbn [fallthrough_check keeps_operand_on_descent];lazymatch goal with |-context[if leaf ?q then _ else _]=>destruct(leaf q)eqn:H;[intros _ _ x t R Px Key E;exact(leaves q H x t R Px Key E)|]end;try discriminate.
- intros Check Keep x t R Px Key E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;destruct(eval x e)as[v|]eqn:V;[|discriminate].
destruct(bool_decide _)eqn:S in E;[apply bool_decide_spec in S|discriminate].
lazymatch type of E with context[evaluate(p,?st)]=>set(en:=st)in E end.
destruct(evaluate(p,en))as[r z]eqn:B in E;injection E as -> <-.
eapply(transfer z);[reflexivity|];apply andb_true_iff in Keep as[No Sh];eapply(IHp Check Sh en z);[eapply reached_child;[exact R|eapply dec_run;eassumption]|exact(transfer x en eq_refl Px)|apply bind_other;[apply distinct_operand;exact No|exact Key]|exact B].
- intros Check Keep x t R Px Key E;apply andb_true_iff in Check as[A B];rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(p1,x))as[[r|]z]eqn:L in E;[discriminate|].
apply andb_true_iff in Keep as[Frame AB];apply andb_true_iff in AB as[KA KB].
apply(IHp2 B KB z t);[exact(reached_child _ _ _ _ _ _ R(seq_right_run _ _ _ _ L))|apply(IHp1 A KA x z);[eapply reached_child;[exact R|constructor]|exact Px|exact Key|exact L]|unfold has_word;rewrite(framed_sound key p1 Frame x z None L Logic.I);exact Key|exact E].
- intros Check Keep x t R Px Key E;apply andb_true_iff in Check as[A B];rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval x e)as[[[cond]| |]|]eqn:V in E;try discriminate.
apply andb_true_iff in Keep as[KA KB];pose proof(branch_run e p1 p2 x cond V)as Path;destruct(negb _)in E,Path;[exact(IHp1 A KA x t(reached_child _ _ _ _ _ _ R Path)Px Key E)|exact(IHp2 B KB x t(reached_child _ _ _ _ _ _ R Path)Px Key E)].
- destruct o as[[dst handler]|];try discriminate;destruct dst,handler;try discriminate.
intros Check Keep x t R Px Key E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A in E;[|discriminate];destruct(lookup_code _ _ _)as[[b [ls rt]]|]eqn:L in E;[|discriminate].
destruct(clock x=?0)eqn:Tick in E;[discriminate|apply N.eqb_neq in Tick];rewrite fix_clock_evaluate in E.
destruct(evaluate(b,_))as[[r|]z]eqn:B in E;[destruct r|];try discriminate.
destruct(negb _)in E;[discriminate|injection E as <-].
eapply(transfer z);[reflexivity|];lazymatch type of R with reached _ _ ?site _=>eapply(calls site _ _ Check (conj eq_refl eq_refl) x b ls rt _ z R Px Key)end;[exists vs;auto|exact B].
- intros Check Keep x t R Px Key E;apply andb_true_iff in Check as[Allow Check].
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A in E;[|discriminate].
destruct(lookup_code _ _ _)as[[b [ls rt]]|]eqn:L in E;[|discriminate];destruct(clock x=?0)eqn:Tick in E;[discriminate|apply N.eqb_neq in Tick];rewrite fix_clock_evaluate in E.
destruct(evaluate(b,_))as[[r|]z]eqn:B in E;[destruct r|];try discriminate.
destruct(_ && _)%bool eqn:Sh in E;[apply andb_true_iff in Sh as[S T];apply bool_decide_spec in S,T|discriminate].
lazymatch type of E with context[evaluate(p,?st)]=>set(en:=st)in E end;destruct(evaluate(p,en))as[o u]eqn:Body in E;injection E as -> <-.
lazymatch type of L with lookup_code _ ?f _=_=>lazymatch type of A with extra.OPT_MMAP _ ?args=_=>assert(Enter:Qz1d0.entry_call x f args b ls rt)by(exists vs;auto)end end.
assert(At:reached root start p en)by(eapply reached_child;[exact R|eapply continuation_run;[exact Enter|exact B|exact S|exact T]]).
eapply(transfer u);[reflexivity|];apply andb_true_iff in Keep as[No Shd];apply(IHp Check Shd en u At);[apply(transfer z en eq_refl)|apply bind_other;[apply distinct_operand;exact No|exact Key]|exact Body].
lazymatch type of R with reached _ _ ?site _=>eapply(calls site _ _ Allow (conj eq_refl eq_refl) x b ls rt _ z R Px Key)end;[exists vs;auto|exact B].
Qed.
End key_leaves.
Hypothesis leaves:forall q,leaf q=true ->fallthrough_preserves root start P q.
Hypothesis calls:forall site f args,allow f=true ->calls_here site f args ->operand_invocation site f args.


End preservation.
End Qzf9c.

Module Qzf9d.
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
Import Qz6f Qzeb Qzd Qzf Qz4cf Qz4d4 Qzc4 Qz11.
Open Scope N_scope.
Import Qzb Qz1e Qz12c Qz12b Qz190 Qz136 Qz352 Qz960 Qz4ff.
Import Qz423 Qz1ba Qz9d Qz9c Qzb4 Qz22 Qz8e.
Import Qz972 Qz277 Qz27c Qz99 Qzc7 Qz1d0 Qza8 Qz278.
Import Qz982 Qze06 Qz27b Qz1d1 Qz24e Qz2e3 Qza1 Qza2 Qz4fe Qz2ce Qz36b Qz1db Qz209 Qzb0 Qz250 Qz34d Qz311 Qze07 Qz1e2.
Import Qze08.
Import alignment.
Import Qze09 Qzdac Qzdab Qz1dd Qz2ef Qz1e3 Qzaf Qz769 Qzda6 Qz191 Qz26 Qz96 Qz2d2 Qz4ae Qz2d0 Qze06 Qz15 Qz377 Qz1d0.
Import SourceSemantics Parameters.
Import Qze0a Qze05.
Import Qz4f7 Qze0c Qzddc Qzdd4 Qz1a0 Qz4f8.
Import Qz258 Qz18e Qzf0c Qzecf Qzf0e Qzdff Qze0d Qzf14 Qzf64 Qzf65 Qzf33 Qzf11 Qzf1f Qzddd Qzf67 Qz257 ProtectedGlobal Qza12 Qza0c Qza0f Qze32.
Import Qzf74 Qzf38 Qzf73 Qzf77 Qz2d4.
Import Qzf78 Qzda3.
Import Qzf76 Qzf75 Qzf57.
Import Qzf7b.
Import Qza0 Qza1.
Import Qzf7f Qz986 Qz490.
Import Qzf7d Qzf69 Qz1d1 Qz24e Qzf7a.
Import Qzf81 Qz30f Qz489.
Import Qz255 Qzf86 Qz985 Qzf83 Qzf82 Qz256 Qz2da Qzc4.
Import Qzf80 Qzf87 Qz505 Qz279.
Import Qzf9a Qzf9b Qz19f.
Import Qzf85 Qzf9c.
Lemma warm_actual_operand {F}(x:state 64 F) name addr p ls rt:
mapped x ->has_word x name addr ->
Qz1d0.entry_call x(strlit "warm_address")[Var Local name]p ls rt ->
has_word(set_locals ls(dec_clock x))(strlit "addr")addr.
Proof.
intros M Key (vs & Args & Look & _).
cbn[extra.OPT_MMAP eval] in Args;rewrite Key in Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "warm_address")=Some([(strlit "addr",One)],(function_body guestFn_warm_address,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-;reflexivity|discriminate Look].
Qed.
End Qzf9d.

Module Qzf9e.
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
Import Qz6f Qzeb Qzd Qzf Qz4cf Qz4d4 Qzc4 Qz11.
Open Scope N_scope.
Import Qzb Qz1e Qz12c Qz12b Qz190 Qz136 Qz352 Qz960 Qz4ff.
Import Qz423 Qz1ba Qz9d Qz9c Qzb4 Qz22 Qz8e.
Import Qz972 Qz277 Qz27c Qz99 Qzc7 Qz1d0 Qza8 Qz278.
Import Qz982 Qze06 Qz27b Qz1d1 Qz24e Qz2e3 Qza1 Qza2 Qz4fe Qz2ce Qz36b Qz1db Qz209 Qzb0 Qz250 Qz34d Qz311 Qze07 Qz1e2.
Import Qze08.
Import alignment.
Import Qze09 Qzdac Qzdab Qz1dd Qz2ef Qz1e3 Qzaf Qz769 Qzda6 Qz191 Qz26 Qz96 Qz2d2 Qz4ae Qz2d0 Qze06 Qz15 Qz377 Qz1d0.
Import SourceSemantics Parameters.
Import Qze0a Qze05.
Import Qz4f7 Qze0c Qzddc Qzdd4 Qz1a0 Qz4f8.
Import Qz258 Qz18e Qzf0c Qzecf Qzf0e Qzdff Qze0d Qzf14 Qzf64 Qzf65 Qzf33 Qzf11 Qzf1f Qzddd Qzf67 Qz257 ProtectedGlobal Qza12 Qza0c Qza0f Qze32.
Import Qzf74 Qzf38 Qzf73 Qzf77 Qz2d4.
Import Qzf78 Qzda3.
Import Qzf76 Qzf75 Qzf57.
Import Qzf7b.
Import Qza0 Qza1.
Import Qzf7f Qz986 Qz490.
Import Qzf7d Qzf69 Qz1d1 Qz24e Qzf7a.
Import Qzf81 Qz30f Qz489.
Import Qz255 Qzf86 Qz985 Qzf83 Qzf82 Qz256 Qz2da Qzc4.
Import Qzf80 Qzf87 Qz505 Qz279.
Import Qzf9b.
Definition post_price_allow f:=setup_read_or_effect f &&
negb(bool_decide(f=strlit "warm_address")||bool_decide(f=strlit "calculate_delegation_cost")).


Lemma ordinary_setup_leaf {F} op(s:state 64 F)ev rec root bs pl rows n bo arr tx log builder msg fence first q:
mapped s ->frame_record ev ->frame_record root ->(root=ev \/w2n ev+280<=w2n root) ->
setup_leaf q=true ->fallthrough_preserves(setup_prefix op)s(fun u=>message_setup_state u ev rec root bs pl rows n bo arr tx log builder msg fence first)q.
Proof.
intros M Fr Root Sep Q x t At Px Run;apply orb_true_iff in Q as[Store|Read].
+ destruct q;try discriminate Store;eapply setup_store_step;[exact Fr|exact Root|exact Sep|exact Store|exact Px|exact Run|exact Logic.I].
+ pose proof(arithmetic_read_only_sound _ (arithmetic_reader_sound 5) q Read x t None (path_code _ _ (proj1 M) _ _ At) Run)as E.
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _);exact(message_setup_same x t ev rec root bs pl rows n bo arr tx log builder msg fence first E D B Px).
Qed.
End Qzf9e.

Module Qzf9f.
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
Import Qz6f Qzeb Qzd Qzf Qz4cf Qz4d4 Qzc4 Qz11.
Open Scope N_scope.
Import Qzb Qz1e Qz12c Qz12b Qz190 Qz136 Qz352 Qz960 Qz4ff.
Import Qz423 Qz1ba Qz9d Qz9c Qzb4 Qz22 Qz8e.
Import Qz972 Qz277 Qz27c Qz99 Qzc7 Qz1d0 Qza8 Qz278.
Import Qz982 Qze06 Qz27b Qz1d1 Qz24e Qz2e3 Qza1 Qza2 Qz4fe Qz2ce Qz36b Qz1db Qz209 Qzb0 Qz250 Qz34d Qz311 Qze07 Qz1e2.
Import Qze08.
Import alignment.
Import Qze09 Qzdac Qzdab Qz1dd Qz2ef Qz1e3 Qzaf Qz769 Qzda6 Qz191 Qz26 Qz96 Qz2d2 Qz4ae Qz2d0 Qze06 Qz15 Qz377 Qz1d0.
Import SourceSemantics Parameters.
Import Qze0a Qze05.
Import Qz4f7 Qze0c Qzddc Qzdd4 Qz1a0.
Import Qz258 Qz18e Qzf0c Qzecf Qzf0e Qze0d Qzf14 Qzf64 Qzf65 Qzf33 Qzf11 Qzf1f Qzddd Qzf67 Qz257 ProtectedGlobal Qza0f Qze32.
Import Qzf74 Qzf38 Qzf73 Qzf77 Qz2d4.
Import Qzf78 Qzda3.
Import Qzf76 Qzf75 Qzf57.
Import Qzf7b.
Import Qza0 Qza1.
Import Qzf7f Qz986 Qz490.
Import Qzf7d Qzf69 Qz279 Qz1d1 Qz24e Qzf7a.
Import Qzf80 Qz2da Qzf81 Qzf83 Qz30f Qz489.
Import Qze33 Qze5d Qzf88 Qze02 Qze6a Qzd80 Qz848 Qz19f Qza12 Qz819 Qzd7d Qz4f8 Qzd9f.
Import Qzf8a Qzf28 Qz55b Qz55a Qzf8b Qzf8d Qzd81 Qze6d Qz9b Qzdff Qza0c.
Import Qz1c0 Qz1bd Qz1b6.
Import Qzf26 Qzf27 Qzf96 Qzf29.
Import Qzf95 Qzf97.
Import Qzdfe Qzf30.
Theorem fresh_heap_setup {F}(s t:state 64 F)ev rec root bs pl rows n bo arr tx log builder msg fence first hp stop:
frame_record ev ->frame_record root ->table_heap_frame s t hp stop ->
(forall k,k<>strlit "heap_ptr" ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->
(forall a,scratchStart<=w2n a ->memory t a=memory s a) ->
message_setup_state s ev rec root bs pl rows n bo arr tx log builder msg fence first ->
message_setup_state t ev rec root bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros EvFr Fr Heap Keys High ((hp0 & fp & top & (Hp0 & Fp & Top) & Ord) & Ar & (Ev & Cur & Empty & Stack) & (Av & Sv) & a & b & Tables & (floor & Rows) & Links).
pose proof(runtime_heap_frame s t bs pl rows n bo arr tx log builder msg fence first hp stop Tables Heap)as New.
destruct Heap as[H Hp Sal Span Bg Tg D Byte Low].
assert(Word:forall child,frame_record child ->forall i,i<=272 ->memory t(child+n2w i)%w=memory s(child+n2w i)%w).
{ intros child(Floor & Roof & _) i Small;change(w2n child+280<=2965299200)in Roof;apply High;rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia. }
destruct(dispatch_output_child_rows s t bs pl rows n bo arr tx log builder msg fence first root floor a b hp Tables H Rows Links D Byte (fun addr B _=>Low addr B)(fun i I=>Word root Fr i ltac:(lia)))as(Rt & Lt).
assert(Msg:forall i,i<=160 ->memory t(msg+n2w i)%w=memory s(msg+n2w i)%w).
{ intros i B;destruct Tables as(h & old & fresh & warm & Ptr & _ & _ & _ & _ & _ & Roof & Above & _).
unfold heap_ptr_at in H,Ptr;rewrite H in Ptr;injection Ptr as <-;apply Low;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia. }
assert(Updated:ordered_arenas stop fp top).
{ destruct Ord as(Bs & Lm & Floor & ArenaOrder & Ceiling & Al0 & AlF & AlT);unfold heap_ptr_at in H;rewrite Hp0 in H;injection H as <-;unfold ordered_arenas;change(w2n hp0<=w2n stop<=scratchStart)in Span;change(w2n heap_limit)with scratchStart;repeat split;assumption ||lia. }
split;[exists stop,fp,top;split;[unfold arena_pointers;split;[exact Hp|rewrite !Keys by discriminate;auto]|exact Updated]|split;[destruct Ar as(f & u & Fptr & U & Ge);exists f,u;rewrite !Keys by discriminate;auto|split]].
- split;[unfold active_child;rewrite Keys by discriminate;exact Ev|split;[rewrite Keys by discriminate;exact Cur|split;[destruct Empty as(w & W);exists w;rewrite Keys by discriminate;exact W|]]].
destruct Stack as(base & sp & cap & f & upper & S1 & S2 & S3 & Rest);exists base,sp,cap,f,upper;unfold gas_cell in *;rewrite !(Word ev EvFr) by lia;rewrite !Keys by discriminate;auto 8.
- split;[unfold child_message_links,load_table in *;rewrite !(Word ev EvFr),!Msg by lia;auto|].
exists a,b;exact(conj New(conj(ex_intro _ hp Rt)Lt)).
Qed.
End Qzf9f.

Module Qzfa0.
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
Import Qz6f Qzeb Qzd Qzf Qz4cf Qz4d4 Qzc4 Qz11.
Open Scope N_scope.
Import Qzb Qz1e Qz12c Qz12b Qz190 Qz136 Qz352 Qz960 Qz4ff.
Import Qz423 Qz1ba Qz9d Qz9c Qzb4 Qz22 Qz8e.
Import Qz972 Qz277 Qz27c Qz99 Qzc7 Qz1d0 Qza8 Qz278.
Import Qz982 Qze06 Qz27b Qz1d1 Qz24e Qz2e3 Qza1 Qza2 Qz4fe Qz2ce Qz36b Qz1db Qz209 Qzb0 Qz250 Qz34d Qz311 Qze07 Qz1e2.
Import Qze08.
Import alignment.
Import Qze09 Qzdac Qzdab Qz1dd Qz2ef Qz1e3 Qzaf Qz769 Qzda6 Qz191 Qz26 Qz96 Qz2d2 Qz4ae Qz2d0 Qze06 Qz15 Qz377 Qz1d0.
Import SourceSemantics Parameters.
Import Qze0a Qze05.
Import Qz4f7 Qze0c Qzddc Qzdd4 Qz1a0.
Import Qz258 Qz18e Qzf0c Qzecf Qzf0e Qze0d Qzf14 Qzf64 Qzf65 Qzf33 Qzf11 Qzf1f Qzddd Qzf67 Qz257 ProtectedGlobal Qza0f Qze32.
Import Qzf74 Qzf38 Qzf73 Qzf77 Qz2d4.
Import Qzf78 Qzda3.
Import Qzf76 Qzf75 Qzf57.
Import Qzf7b.
Import Qza0 Qza1.
Import Qzf7f Qz986 Qz490.
Import Qzf7d Qzf69 Qz279 Qz1d1 Qz24e Qzf7a.
Import Qzf80 Qz2da Qzf81 Qzf83 Qz30f Qz489.
Import Qze33 Qze5d Qzf88 Qze02 Qze6a Qzd80 Qz848 Qz19f Qza12 Qz819 Qzd7d Qz4f8 Qzd9f.
Import Qzf8a Qzf28 Qz55b Qz55a Qzf8b Qzf8d Qzd81 Qze6d Qz9b Qzdff Qza0c.
Import Qz1c0 Qz1bd Qz1b6.
Import Qzf26 Qzf27 Qzf96 Qzf29.
Import Qzf95 Qzf97.
Import Qzdfe Qzf30.
Import Qzf98.
Lemma fresh_address_key {F}(s t:state 64 F)ev rec root bs pl rows n bo arr tx log builder msg fence first hp stop:
frame_record ev ->message_setup_state s ev rec root bs pl rows n bo arr tx log builder msg fence first ->
heap_ptr_at s hp ->heap_ptr_at t stop ->w2n hp+20<=w2n stop ->
(forall addr,w2n addr+8<=w2n hp ->memory t addr=memory s addr) ->
(forall addr,scratchStart<=w2n addr ->memory t addr=memory s addr) ->
warm_relative_key t(load_table(memory t)ev 168)hp.
Proof.
intros (Floor & Roof & _) (_ & _ & _ & (Av & Sv) & a & b & Tables & (floor & Rows) & A & B) Hp Ht Size Low High.
destruct(rebase_child_rows s bs pl rows n bo arr tx log builder msg fence first root floor a b Tables Rows A B)as(h & H & Al & Limit & Pa & Pb & Wa & Wb & Ra & _).
unfold heap_ptr_at in H,Hp;rewrite Hp in H;injection H as <-.
pose proof(proj1 Ra)as(_ & _ & _ & _ & _ & _ & _ & End & pos & next & live & slots & Lay & Header & _).
pose proof Lay as((HL & NR & _) & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Order).
destruct(Header 80 _ (or_intror(or_intror(or_introl eq_refl))))as(_ & Cap).
assert(Handle:load_table(memory t)ev 168=table_address a).
{ unfold load_table;rewrite High;[change(load_table(memory s)ev 168=table_address a);congruence|].
change(w2n ev+280<=2965299200)in Roof;rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia. }
exists stop;split;[exact Ht|left;right;split;[|auto]].
rewrite Handle;unfold load_table,key_above_table;rewrite !Low by(rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia).
unfold gas_cell in Order,Cap;rewrite Order,Cap;cbn[theWord];rewrite w2n_n2w,N.mod_small by(pose proof(w2n_lt hp);lia);exact End.
Qed.
End Qzfa0.

Module Qzfa1.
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
Import Qz6f Qzeb Qzd Qzf Qz4cf Qz4d4 Qzc4 Qz11.
Open Scope N_scope.
Import Qzb Qz1e Qz12c Qz12b Qz190 Qz136 Qz352 Qz960 Qz4ff.
Import Qz423 Qz1ba Qz9d Qz9c Qzb4 Qz22 Qz8e.
Import Qz972 Qz277 Qz27c Qz99 Qzc7 Qz1d0 Qza8 Qz278.
Import Qz982 Qze06 Qz27b Qz1d1 Qz24e Qz2e3 Qza1 Qza2 Qz4fe Qz2ce Qz36b Qz1db Qz209 Qzb0 Qz250 Qz34d Qz311 Qze07 Qz1e2.
Import Qze08.
Import alignment.
Import Qze09 Qzdac Qzdab Qz1dd Qz2ef Qz1e3 Qzaf Qz769 Qzda6 Qz191 Qz26 Qz96 Qz2d2 Qz4ae Qz2d0 Qze06 Qz15 Qz377 Qz1d0.
Import SourceSemantics Parameters.
Import Qze0a Qze05.
Import Qz4f7 Qze0c Qzddc Qzdd4 Qz1a0.
Import Qz258 Qz18e Qzf0c Qzecf Qzf0e Qze0d Qzf14 Qzf64 Qzf65 Qzf33 Qzf11 Qzf1f Qzddd Qzf67 Qz257 ProtectedGlobal Qza0f Qze32.
Import Qzf74 Qzf38 Qzf73 Qzf77 Qz2d4.
Import Qzf78 Qzda3.
Import Qzf76 Qzf75 Qzf57.
Import Qzf7b.
Import Qza0 Qza1.
Import Qzf7f Qz986 Qz490.
Import Qzf7d Qzf69 Qz279 Qz1d1 Qz24e Qzf7a.
Import Qzf80 Qz2da Qzf81 Qzf83 Qz30f Qz489.
Import Qze33 Qze5d Qzf88 Qze02 Qze6a Qzd80 Qz848 Qz19f Qza12 Qz819 Qzd7d Qz4f8 Qzd9f.
Import Qzf8a Qzf28 Qz55b Qz55a Qzf8b Qzf8d Qzd81 Qze6d Qz9b Qzdff Qza0c.
Import Qz1c0 Qz1bd Qz1b6.
Import Qzf26 Qzf27 Qzf96 Qzf29.
Import Qzf95 Qzf97.
Import Qzdfe Qzf30.
Import Qz197 Qz2c1 Qzf9f Qze9a Qz13b Qzd5 Qz1b8 Qz822 Qz136.
Definition copy_twenty name(src:exp 64):prog 64:=
panLang.Call(Some(None,None))(strlit "memcpy")[Var Local name;src;panLang.Const(n2w 20)].
Definition alloc_copy_twenty name src rest:prog 64:=
DecCall name One(strlit "alloc")[panLang.Const(n2w 24)](Seq(copy_twenty name src)rest).
Lemma copy_twenty_frame {F}(s t:state 64 F)name src dst:
mapped s ->has_word s name dst ->w2n dst+20<=dimword 64 ->evaluate(copy_twenty name src,s)=(None,t) ->
locals t=locals s /\globals t=globals s /\unchanged_around_bytes s t (w2n dst) 20.
Proof.
intros M Key Room Run;destruct(returning_local_call s t None _ _ Run)as(b & ls & rt & ret & z & (vs & Args & Look & _) & Body & Frame & Loc).
cbn [extra.OPT_MMAP]in Args;change(eval s(Var Local name))with(FLOOKUP(locals s)name)in Args;rewrite Key in Args;destruct(eval s src)as[v|]in Args;[injection Args as <-|discriminate Args].
unfold lookup_code in Look;rewrite(proj1 M),(proj2 scan_code_lookup)in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Body with evaluate(_,?en)=_=>pose proof(copied_range en z dst 20 ret eq_refl eq_refl ltac:(reflexivity) Room Body)as Cells;pose proof(memcpy_globals en z _ (proj1 M) Body)as Globals end.
split;[exact Loc|split;[change(globals(state_frame t)=globals s);rewrite Frame;exact Globals|]].
intros q Away;change(memory(state_frame t)q=memory s q);rewrite Frame;exact(Cells q Away).
Qed.
Import Qzfa0 Qzf98.
Theorem returning_alloc_copy_key {F}(s t:state 64 F)name src rest ev rec root bs pl rows n bo arr tx log builder msg fence first ret:
mapped s ->frame_record ev ->frame_record root ->
let P:=fun u=>message_setup_state u ev rec root bs pl rows n bo arr tx log builder msg fence first in
P s ->evaluate(alloc_copy_twenty name src rest,s)=(Some(panSem.Return ret),t) ->
exists hp stop u last,heap_ptr_at s hp /\ aligned 3 hp /\w2n hp+24<=w2n stop /\heap_ptr_at u stop /\
warm_relative_key u(load_table(memory u)ev 168)hp /\has_word u name hp /\P u /\reached(alloc_copy_twenty name src rest)s rest u /\
evaluate(rest,u)=(Some(panSem.Return ret),last) /\state_frame t=state_frame last.
Proof.
intros M Ev Root P Live Run;pose proof Live as((hp & fp & top & (Ptr & _) & Ord) & _).
pose proof Ord as(_ & Ceiling & _ & _ & _ & Al & _).
pose proof(reached_root(alloc_copy_twenty name src rest)s)as Site;unfold alloc_copy_twenty in Run.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Run)as(vs & b & ls & rt & val & z & last & Args & Look & Alloc & Body & Exit).
pose proof(returned_continuation_reached _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Site Run Args Look Alloc)as At.
injection Args as <-;unfold lookup_code in Look;rewrite(proj1 M),alloc_lookup_fields in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Alloc with evaluate(_,?en)=_=>destruct(heap_alloc_return en z (n2w 24) val (proj1 M) eq_refl Alloc)as(p & H & Room & Limit & -> & Mem & Gl)end.
change(heap_ptr_at s p)in H;unfold heap_ptr_at in H;rewrite Ptr in H;injection H as <-.
specialize(Room Ceiling);change(w2n hp+24<=w2n(heap_next hp(n2w 24)))in Room.
lazymatch type of Body with evaluate(_,?st)=_=>set(before:=st)in * end.
destruct(returning_sequence (copy_twenty name src) rest before last ret eq_refl Body)as(u & Copy & Tail).
assert(Mb:mapped before)by exact(mapped_preserved _ _ _ _ Alloc M).
assert(K:has_word before name hp)by apply bind_same.
destruct(copy_twenty_frame before u name src hp Mb K ltac:(pose proof(w2n_lt(heap_next hp(n2w 24)));lia) Copy)as(Names & Globals & Kept).
set(stop:=heap_next hp(n2w 24))in *.
assert(BG:globals u=globals s |+(strlit "heap_ptr",ValWord stop))by exact(eq_trans Globals Gl).
assert(S:heap_ptr_at u stop)by(unfold heap_ptr_at;rewrite BG,FLOOKUP_UPDATE;reflexivity).
assert(Keys:forall k,k<>strlit "heap_ptr" ->FLOOKUP(globals u)k=FLOOKUP(globals s)k).
{ intros k Ne;rewrite BG,FLOOKUP_UPDATE;destruct(decide _);congruence. }
pose proof(evaluate_invariants _ _ _ _ Alloc)as(D1 & _ & B1 & _);pose proof(evaluate_invariants _ _ _ _ Copy)as(D2 & _ & B2 & _).
assert(Fresh:P u).
{ apply(fresh_heap_setup s u ev rec root bs pl rows n bo arr tx log builder msg fence first hp stop Ev Root);[constructor|exact Keys| |exact Live].
- exact Ptr.
- exact S.
- unfold stop,heap_next;apply aligned_align.
- lia.
- apply Keys;discriminate.
- apply Keys;discriminate.
- exact(eq_trans D2 D1).
- exact(eq_trans B2 B1).
- intros q B;rewrite(Kept q)by(left;exact B);exact(f_equal(fun m=>m q)Mem).
- intros q B;rewrite(Kept q)by(right;change(w2n stop<=scratchStart)in Limit;lia);exact(f_equal(fun m=>m q)Mem). }
assert(Key:warm_relative_key u(load_table(memory u)ev 168)hp).
{ apply(fresh_address_key s u ev rec root bs pl rows n bo arr tx log builder msg fence first hp stop Ev Live Ptr S ltac:(lia));intros q B;rewrite(Kept q);[exact(f_equal(fun m=>m q)Mem)|left;exact B|exact(f_equal(fun m=>m q)Mem)|right;change(w2n stop<=scratchStart)in Limit;lia]. }
exists hp,stop,u,last;split;[exact Ptr|split;[exact Al|split;[exact Room|split;[exact S|split;[exact Key|split;[unfold has_word;rewrite Names;exact K|split;[exact Fresh|split;[eapply reached_child;[exact At|apply seq_right_run;exact Copy]|split;[exact Tail|now rewrite Exit]]]]]]]]].
Qed.
Theorem returning_alloc_copy {F}(s t:state 64 F)name src rest ev rec root bs pl rows n bo arr tx log builder msg fence first ret:
mapped s ->frame_record ev ->frame_record root ->
let P:=fun u=>message_setup_state u ev rec root bs pl rows n bo arr tx log builder msg fence first in
P s ->evaluate(alloc_copy_twenty name src rest,s)=(Some(panSem.Return ret),t) ->
exists hp stop u last,heap_ptr_at s hp /\ aligned 3 hp /\w2n hp+24<=w2n stop /\heap_ptr_at u stop /\
has_word u name hp /\P u /\reached(alloc_copy_twenty name src rest)s rest u /\
evaluate(rest,u)=(Some(panSem.Return ret),last) /\state_frame t=state_frame last.
Proof.
intros M Fr R P Live Run;destruct(returning_alloc_copy_key s t name src rest ev rec root bs pl rows n bo arr tx log builder msg fence first ret M Fr R Live Run)as(h & stop & u & last & Hp & Al & Room & Ptr & _ & Tail).
exists h,stop,u,last;exact(conj Hp(conj Al(conj Room(conj Ptr Tail)))).
Qed.
End Qzfa1.

Module Qzfa2.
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
Import Qz6f Qzeb Qzd Qzf Qz4cf Qz4d4 Qzc4 Qz11.
Open Scope N_scope.
Import Qzb Qz1e Qz12c Qz12b Qz190 Qz136 Qz352 Qz960 Qz4ff.
Import Qz423 Qz1ba Qz9d Qz9c Qzb4 Qz22 Qz8e.
Import Qz972 Qz277 Qz27c Qz99 Qzc7 Qz1d0 Qza8 Qz278.
Import Qz982 Qze06 Qz27b Qz1d1 Qz24e Qz2e3 Qza1 Qza2 Qz4fe Qz2ce Qz36b Qz1db Qz209 Qzb0 Qz250 Qz34d Qz311 Qze07 Qz1e2.
Import Qze08.
Import alignment.
Import Qze09 Qzdac Qzdab Qz1dd Qz2ef Qz1e3 Qzaf Qz769 Qzda6 Qz191 Qz26 Qz96 Qz2d2 Qz4ae Qz2d0 Qze06 Qz15 Qz377 Qz1d0.
Import SourceSemantics Parameters.
Import Qze0a Qze05.
Import Qz4f7 Qze0c Qzddc Qzdd4 Qz1a0.
Import Qz258 Qz18e Qzf0c Qzecf Qzf0e Qze0d Qzf14 Qzf64 Qzf65 Qzf33 Qzf11 Qzf1f Qzddd Qzf67 Qz257 ProtectedGlobal Qza0f Qze32.
Import Qzf74 Qzf38 Qzf73 Qzf77 Qz2d4.
Import Qzf78 Qzda3.
Import Qzf76 Qzf75 Qzf57.
Import Qzf7b.
Import Qza0 Qza1.
Import Qzf7f Qz986 Qz490.
Import Qzf7d Qzf69 Qz279 Qz1d1 Qz24e Qzf7a.
Import Qz2da Qzf81 Qzf83 Qz30f Qz489.
Import Qze33 Qze5d Qzf88 Qze02 Qze6a Qzd80 Qz848 Qz19f Qza12 Qz819 Qzd7d Qz4f8 Qzd9f.
Import Qzf8a Qzf28 Qz55b Qz55a Qzf8b Qzf8d Qzd81 Qze6d Qz9b Qzdff Qza0c.
Import Qz1c0 Qz1bd Qz1b6.
Import Qzf26 Qzf27 Qzf96 Qzf29.
Import Qzf95 Qzf97.
Import Qzdfe Qzf30.
Import Qz2c1 Qzf9f Qze9a Qz13b Qzd5 Qz1b8 Qz822 Qz136.
Import Qz505 Qzfa1 Qz197 Qzf80.
Definition cost_program:=function_body guestFn_calculate_delegation_cost.
Definition cost_validate:=match cost_program with DecCall _ _ _ _ q=>q|_=>panLang.Skip end.
Definition cost_decision:=match cost_validate with DecCall _ _ _ _ q=>q|_=>panLang.Skip end.
Definition cost_guard:=match cost_decision with Seq g _=>g|_=>panLang.Skip end.
Definition cost_buffer:=match cost_decision with Seq _ b=>b|_=>panLang.Skip end.
Definition cost_query:=match cost_buffer with DecCall _ _ _ _ (Seq _ q)=>q|_=>panLang.Skip end.
Definition cost_src:exp 64:=Op Add[RField 0(Var Local(strlit "code"));panLang.Const(n2w 3)].
Example cost_buffer_shape:cost_buffer=alloc_copy_twenty(strlit "da")cost_src cost_query.
Proof. reflexivity. Qed.
Example delegation_readers:arithmetic_reader 12(strlit "is_valid_delegation")=true /\
arithmetic_read_only(arithmetic_reader 12)cost_guard=true /\arithmetic_read_only(arithmetic_reader 12)cost_query=true.
Proof. vm_compute;auto. Qed.
Theorem delegation_from_code {F}(s t:state 64 F)ev rec root bs pl rows n bo arr tx log builder msg fence first ret:
mapped s ->frame_record ev ->frame_record root ->
let P:=fun u=>message_setup_state u ev rec root bs pl rows n bo arr tx log builder msg fence first in
P s ->evaluate(cost_program,s)=(Some(panSem.Return ret),t) ->
(forall b ls rt val z,Qz1d0.entry_call s(strlit "ext_code_of")[Var Local(strlit "addr")]b ls rt ->
evaluate(b,set_locals ls(dec_clock s))=(Some(panSem.Return val),z) ->P z) ->P t.
Proof.
intros M Ev Root P Live Run Code.
assert(Same:forall x y:state 64 F,state_frame y=state_frame x ->P x ->P y).
{ intros x y E;apply(message_setup_same x y ev rec root bs pl rows n bo arr tx log builder msg fence first);[exact(f_equal (@memory_globals _) E)|exact(f_equal (@memaddrs _ _) E)|exact(f_equal (@be _ _) E)]. }
assert(Read:forall p x y r,mapped x ->P x ->arithmetic_read_only(arithmetic_reader 12)p=true ->evaluate(p,x)=(r,y) ->P y).
{ intros p x y r Mx Px Check E. pose proof(arithmetic_read_only_sound _ (arithmetic_reader_sound 12) p Check x y r (proj1 Mx) E)as G.
destruct(evaluate_invariants _ _ _ _ E)as(D & _ & B & _);exact(message_setup_same x y ev rec root bs pl rows n bo arr tx log builder msg fence first G D B Px). }
change(evaluate(DecCall(strlit "code")(Comb[One;One])(strlit "ext_code_of")[Var Local(strlit "addr")]cost_validate,s)=(Some(panSem.Return ret),t))in Run.
pose proof(returned_bind_has_clock _ _ _ _ _ _ _ _ Run)as Tick.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Run)as(vs & b & ls & rt & val & z & last & Args & Look & Call & Tail & Exit).
assert(Pz:P z)by(eapply(Code b ls rt val);[exists vs;auto|exact Call]).
apply(Same last t);[now rewrite Exit|].
lazymatch type of Tail with evaluate(_,?st)=_=>set(mid:=st)in * end.
assert(Mm:mapped mid)by exact(mapped_preserved _ _ _ _ Call M).
change(evaluate(DecCall(strlit "v")One(strlit "is_valid_delegation")[RField 0(Var Local(strlit "code"));RField 1(Var Local(strlit "code"))]cost_decision,mid)=(Some(panSem.Return ret),last))in Tail.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Tail)as(ws & pc & l & ty & v & y & fin & A & L & Validate & Decision & End).
rewrite(proj1 Mm)in L.
pose proof(arithmetic_reader_sound 12 _ (proj1 delegation_readers) ws pc l ty L (set_locals l(dec_clock mid)) y _ (proj1 Mm) Validate)as Ec.
destruct(evaluate_invariants _ _ _ _ Validate)as(D & _ & B & _).
assert(Py:P y)by(exact(message_setup_same mid y ev rec root bs pl rows n bo arr tx log builder msg fence first Ec D B (Same z mid eq_refl Pz))).
apply(Same fin last);[now rewrite End|].
lazymatch type of Decision with evaluate(_,?st)=_=>set(gate:=st)in * end.
assert(Mg:mapped gate)by exact(mapped_preserved _ _ _ _ Validate Mm).
assert(Pg:P gate)by(exact(Same y gate eq_refl Py)).
change(evaluate(Seq cost_guard cost_buffer,gate)=(Some(panSem.Return ret),fin))in Decision.
rewrite evaluate_eqn in Decision;cbn[evaluate_body]in Decision;rewrite fix_clock_evaluate in Decision.
destruct(evaluate(cost_guard,gate))as[[r|]after]eqn:Guard in Decision.
- injection Decision as -> <-;exact(Read cost_guard gate after _ Mg Pg (proj1(proj2 delegation_readers)) Guard).
- pose proof(Read cost_guard gate after _ Mg Pg (proj1(proj2 delegation_readers)) Guard)as Pa.
assert(Ma:mapped after)by exact(mapped_preserved _ _ _ _ Guard Mg).
rewrite cost_buffer_shape in Decision.
destruct(returning_alloc_copy after fin (strlit "da")cost_src cost_query ev rec root bs pl rows n bo arr tx log builder msg fence first ret Ma Ev Root Pa Decision)
as(hp & stop & u & out & _ & _ & _ & _ & _ & Pu & R & Q & Eq).
apply(Same out fin Eq);exact(Read cost_query u out _ (path_mapped _ _ _ _ Ma R) Pu (proj2(proj2 delegation_readers)) Q).
Qed.
End Qzfa2.

Module Qzfa3.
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
Import Qz6f Qzeb Qzd Qzf Qz4cf Qz4d4 Qzc4 Qz11.
Open Scope N_scope.
Import Qzb Qz1e Qz12c Qz12b Qz190 Qz136 Qz352 Qz960 Qz4ff.
Import Qz423 Qz1ba Qz9d Qz9c Qzb4 Qz22 Qz8e.
Import Qz972 Qz277 Qz27c Qz99 Qzc7 Qz1d0 Qza8 Qz278.
Import Qz982 Qze06 Qz27b Qz1d1 Qz24e Qz2e3 Qza1 Qza2 Qz4fe Qz2ce Qz36b Qz1db Qz209 Qzb0 Qz250 Qz34d Qz311 Qze07 Qz1e2.
Import Qze08.
Import alignment.
Import Qze09 Qzdac Qzdab Qz1dd Qz2ef Qz1e3 Qzaf Qz769 Qzda6 Qz191 Qz26 Qz96 Qz2d2 Qz4ae Qz2d0 Qze06 Qz15 Qz377 Qz1d0.
Import SourceSemantics Parameters.
Import Qze0a Qze05.
Import Qz4f7 Qze0c Qzddc Qzdd4 Qz1a0.
Import Qz258 Qz18e Qzf0c Qzecf Qzf0e Qze0d Qzf14 Qzf64 Qzf65 Qzf33 Qzf11 Qzf1f Qzddd Qzf67 Qz257 ProtectedGlobal Qza0f Qze32.
Import Qzf74 Qzf38 Qzf73 Qzf77 Qz2d4.
Import Qzf78 Qzda3.
Import Qzf76 Qzf75 Qzf57.
Import Qzf7b.
Import Qza0 Qza1.
Import Qzf7f Qz986 Qz490.
Import Qzf7d Qzf69 Qz279 Qz1d1 Qz24e Qzf7a.
Import Qz2da Qzf81 Qzf83 Qz30f Qz489.
Import Qze33 Qze5d Qzf88 Qze02 Qze6a Qzd80 Qz848 Qz19f Qza12 Qz819 Qzd7d Qz4f8 Qzd9f.
Import Qzf8a Qzf28 Qz55b Qz55a Qzf8b Qzf8d Qzd81 Qze6d Qz9b Qzdff Qza0c.
Import Qz1c0 Qz1bd Qz1b6.
Import Qzf26 Qzf27 Qzf96 Qzf29.
Import Qzf95 Qzf97.
Import Qzdfe Qzf30.
Import Qz2c1 Qzf9f Qze9a Qz13b Qzd5 Qz1b8 Qz822 Qz136.
Import Qz505 Qzfa1 Qz197 Qzf80.
Import Qzfa2.
Definition pricing_result(tag:N)name(fee:N):exp 64:=
panLang.RStruct[panLang.Const(n2w tag);Var Local name;panLang.Const(n2w fee)].
Lemma pricing_return {F}(s t:state 64 F)tag name fee ret:
evaluate(panLang.Return(pricing_result tag name fee),s)=(Some(panSem.Return ret),t) ->
exists addr,FLOOKUP(locals s)name=Some addr /\ret=panSem.RStruct[ValWord(n2w tag);addr;ValWord(n2w fee)].
Proof.
intro E;rewrite evaluate_eqn in E;cbn[evaluate_body pricing_result eval extra.OPT_MMAP]in E.
destruct(FLOOKUP(locals s)name)as[v|]eqn:L in E;cbn in E;try discriminate E;destruct(_<=?_)in E;[injection E as <- _;exists v;auto|discriminate E].
Qed.
Lemma pricing_branch {F}(s t:state 64 F)g tag name fee r:
evaluate(If g(panLang.Return(pricing_result tag name fee))panLang.Skip,s)=(r,t) ->
(r=None ->t=s) /\ (forall ret,r=Some(panSem.Return ret) ->exists addr,FLOOKUP(locals s)name=Some addr /\ret=panSem.RStruct[ValWord(n2w tag);addr;ValWord(n2w fee)]).
Proof.
intro E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;destruct(eval s g)as[[[w]| |]|]in E;try solve[injection E as <- <-;split;intros;discriminate].
destruct(negb _)in E.
- split;[intros ->;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;destruct(eval s _)in E;[destruct(_<=?_)in E|];discriminate E|intros ret ->;eapply pricing_return;exact E].
- rewrite evaluate_eqn in E;cbn[evaluate_body]in E;injection E as <- <-;split;[auto|intros;discriminate].
Qed.
Lemma cost_guard_zero {F}(s t:state 64 F)ret:evaluate(cost_guard,s)=(Some(panSem.Return ret),t) ->
exists addr,ret=panSem.RStruct[ValWord(n2w 0);addr;ValWord(n2w 0)].
Proof.
intro E;change(evaluate(If (Cmp Equal (Var Local(strlit "v"))(panLang.Const(n2w 0)))(panLang.Return(pricing_result 0(strlit "addr")0))panLang.Skip,s)=(Some(panSem.Return ret),t))in E.
destruct(proj2(pricing_branch _ _ _ _ _ _ _ E)ret eq_refl)as(addr & _ & ->);eauto.
Qed.
Lemma cost_query_key {F}(s t:state 64 F)hp ret:
has_word s(strlit "da")hp ->evaluate(cost_query,s)=(Some(panSem.Return ret),t) ->
exists fee,ret=panSem.RStruct[ValWord(n2w 1);ValWord hp;ValWord(n2w fee)].
Proof.
intros Key E;destruct(returned_bind_state _ _ _ _ _ _ _ _ E)as(vs & b & ls & rt & val & z & last & Args & Look & Run & Tail & Exit).
lazymatch type of Tail with evaluate(_,?st)=_=>set(mid:=st)in * end.
assert(Km:has_word mid(strlit "da")hp)by(apply bind_other;[discriminate|exact Key]).
change(evaluate(Seq(If (Cmp NotEqual (Var Local(strlit "warm"))(panLang.Const(n2w 0)))(panLang.Return(pricing_result 1(strlit "da")100))panLang.Skip)(panLang.Return(pricing_result 1(strlit "da")3000)),mid)=(Some(panSem.Return ret),last))in Tail.
rewrite evaluate_eqn in Tail;cbn[evaluate_body]in Tail;rewrite fix_clock_evaluate in Tail.
destruct(evaluate(If _ _ _,mid))as[[r|]u]eqn:G in Tail.
- injection Tail as -> <-;destruct(proj2(pricing_branch _ _ _ _ _ _ _ G)ret eq_refl)as(a & A & ->);exists 100;unfold has_word in Km;congruence.
- pose proof(proj1(pricing_branch _ _ _ _ _ _ _ G)eq_refl)as ->.
destruct(pricing_return _ _ _ _ _ _ Tail)as(a & A & ->);exists 3000;unfold has_word in Km;congruence.
Qed.
End Qzfa3.

Module Qzfa4.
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
Import Qz6f Qzeb Qzd Qzf Qz4cf Qz4d4 Qzc4 Qz11.
Open Scope N_scope.
Import Qzb Qz1e Qz12c Qz12b Qz190 Qz136 Qz352 Qz960 Qz4ff.
Import Qz423 Qz1ba Qz9d Qz9c Qzb4 Qz22 Qz8e.
Import Qz972 Qz277 Qz27c Qz99 Qzc7 Qz1d0 Qza8 Qz278.
Import Qz982 Qze06 Qz27b Qz1d1 Qz24e Qz2e3 Qza1 Qza2 Qz4fe Qz2ce Qz36b Qz1db Qz209 Qzb0 Qz250 Qz34d Qz311 Qze07 Qz1e2.
Import Qze08.
Import alignment.
Import Qze09 Qzdac Qzdab Qz1dd Qz2ef Qz1e3 Qzaf Qz769 Qzda6 Qz191 Qz26 Qz96 Qz2d2 Qz4ae Qz2d0 Qze06 Qz15 Qz377 Qz1d0.
Import SourceSemantics Parameters.
Import Qze0a Qze05.
Import Qz4f7 Qze0c Qzddc Qzdd4 Qz1a0.
Import Qz258 Qz18e Qzf0c Qzecf Qzf0e Qze0d Qzf14 Qzf64 Qzf65 Qzf33 Qzf11 Qzf1f Qzddd Qzf67 Qz257 ProtectedGlobal Qza0f Qze32.
Import Qzf74 Qzf38 Qzf73 Qzf77 Qz2d4.
Import Qzf78 Qzda3.
Import Qzf76 Qzf75 Qzf57.
Import Qzf7b.
Import Qza0 Qza1.
Import Qzf7f Qz986 Qz490.
Import Qzf7d Qzf69 Qz279 Qz1d1 Qz24e Qzf7a.
Import Qz2da Qzf81 Qzf83 Qz30f Qz489.
Import Qze33 Qze5d Qzf88 Qze02 Qze6a Qzd80 Qz848 Qz19f Qza12 Qz819 Qzd7d Qz4f8 Qzd9f.
Import Qzf8a Qzf28 Qz55b Qz55a Qzf8b Qzf8d Qzd81 Qze6d Qz9b Qzdff Qza0c.
Import Qz1c0 Qz1bd Qz1b6.
Import Qzf26 Qzf27 Qzf96 Qzf29.
Import Qzf95 Qzf97.
Import Qzdfe Qzf30.
Import Qz2c1 Qzf9f Qze9a Qz13b Qzd5 Qz1b8 Qz822 Qz136.
Import Qz505 Qzfa1 Qz197 Qzf80.
Import Qzfa3 Qzfa2 Qzf98.
Definition priced_address {F}(s:state 64 F)ev ret:=
(exists addr,ret=panSem.RStruct[ValWord(n2w 0);addr;ValWord(n2w 0)]) \/
exists key fee,ret=panSem.RStruct[ValWord(n2w 1);ValWord key;ValWord(n2w fee)] /\warm_relative_key s(load_table(memory s)ev 168)key.
Lemma priced_address_data {F}(s t:state 64 F)ev ret:
memory_globals t=memory_globals s ->priced_address s ev ret ->priced_address t ev ret.
Proof.
intros E [Z|(key & fee & R & hp & Hp & Rel)];[left;exact Z|right;exists key,fee;split;[exact R|exists hp]].
pose proof(f_equal fst E:memory t=memory s)as Mem;pose proof(f_equal snd E:globals t=globals s)as Gl.
unfold heap_ptr_at in *;rewrite Mem,Gl;auto.
Qed.
Theorem delegation_returns_placed_address {F}(s t:state 64 F)ev rec root bs pl rows n bo arr tx log builder msg fence first ret:
mapped s ->frame_record ev ->frame_record root ->
let P:=fun u=>message_setup_state u ev rec root bs pl rows n bo arr tx log builder msg fence first in
P s ->evaluate(cost_program,s)=(Some(panSem.Return ret),t) ->
(forall b ls rt val z,Qz1d0.entry_call s(strlit "ext_code_of")[Var Local(strlit "addr")]b ls rt ->
evaluate(b,set_locals ls(dec_clock s))=(Some(panSem.Return val),z) ->P z) ->priced_address t ev ret.
Proof.
intros M Ev Root P Live Run Code.
assert(Same:forall x y:state 64 F,state_frame y=state_frame x ->P x ->P y).
{ intros x y E;apply(message_setup_same x y ev rec root bs pl rows n bo arr tx log builder msg fence first);[exact(f_equal (@memory_globals _) E)|exact(f_equal (@memaddrs _ _) E)|exact(f_equal (@be _ _) E)]. }
assert(Read:forall p x y r,mapped x ->P x ->arithmetic_read_only(arithmetic_reader 12)p=true ->evaluate(p,x)=(r,y) ->P y).
{ intros p x y r Mx Px Check E. pose proof(arithmetic_read_only_sound _ (arithmetic_reader_sound 12) p Check x y r (proj1 Mx) E)as G.
destruct(evaluate_invariants _ _ _ _ E)as(D & _ & B & _);exact(message_setup_same x y ev rec root bs pl rows n bo arr tx log builder msg fence first G D B Px). }
change(evaluate(DecCall(strlit "code")(Comb[One;One])(strlit "ext_code_of")[Var Local(strlit "addr")]cost_validate,s)=(Some(panSem.Return ret),t))in Run.
pose proof(returned_bind_has_clock _ _ _ _ _ _ _ _ Run)as Tick.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Run)as(vs & b & ls & rt & val & z & last & Args & Look & Call & Tail & Exit).
assert(Pz:P z)by(eapply(Code b ls rt val);[exists vs;auto|exact Call]).
apply(priced_address_data last t);[now rewrite Exit|].
lazymatch type of Tail with evaluate(_,?st)=_=>set(mid:=st)in * end.
assert(Mm:mapped mid)by exact(mapped_preserved _ _ _ _ Call M).
change(evaluate(DecCall(strlit "v")One(strlit "is_valid_delegation")[RField 0(Var Local(strlit "code"));RField 1(Var Local(strlit "code"))]cost_decision,mid)=(Some(panSem.Return ret),last))in Tail.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Tail)as(ws & pc & l & ty & v & y & fin & A & L & Validate & Decision & End).
rewrite(proj1 Mm)in L.
pose proof(arithmetic_reader_sound 12 _ (proj1 delegation_readers) ws pc l ty L (set_locals l(dec_clock mid)) y _ (proj1 Mm) Validate)as Ec.
destruct(evaluate_invariants _ _ _ _ Validate)as(D & _ & B & _).
assert(Py:P y)by(exact(message_setup_same mid y ev rec root bs pl rows n bo arr tx log builder msg fence first Ec D B (Same z mid eq_refl Pz))).
apply(priced_address_data fin last);[now rewrite End|].
lazymatch type of Decision with evaluate(_,?st)=_=>set(gate:=st)in * end.
assert(Mg:mapped gate)by exact(mapped_preserved _ _ _ _ Validate Mm).
assert(Pg:P gate)by(exact(Same y gate eq_refl Py)).
change(evaluate(Seq cost_guard cost_buffer,gate)=(Some(panSem.Return ret),fin))in Decision.
rewrite evaluate_eqn in Decision;cbn[evaluate_body]in Decision;rewrite fix_clock_evaluate in Decision.
destruct(evaluate(cost_guard,gate))as[[r|]after]eqn:Guard in Decision.
- injection Decision as -> <-;left;exact(cost_guard_zero gate after ret Guard).
- pose proof(Read cost_guard gate after _ Mg Pg (proj1(proj2 delegation_readers)) Guard)as Pa.
assert(Ma:mapped after)by exact(mapped_preserved _ _ _ _ Guard Mg).
rewrite cost_buffer_shape in Decision.
destruct(returning_alloc_copy_key after fin (strlit "da")cost_src cost_query ev rec root bs pl rows n bo arr tx log builder msg fence first ret Ma Ev Root Pa Decision)
as(hp & stop & u & out & _ & _ & _ & _ & Placed & Key & Pu & R & Q & Eq).
apply(priced_address_data out fin ev ret (f_equal (@memory_globals _)Eq)).
pose proof(arithmetic_read_only_sound _ (arithmetic_reader_sound 12) cost_query (proj2(proj2 delegation_readers)) u out _ (proj1(path_mapped _ _ _ _ Ma R)) Q)as Data.
apply(priced_address_data u out ev ret Data);right;destruct(cost_query_key u out hp ret Key Q)as(fee & V);exists hp,fee;auto.
Qed.
End Qzfa4.

Module Qzfa5.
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
Import Qz6f Qzeb Qzd Qzf Qz4cf Qz4d4 Qzc4 Qz11.
Open Scope N_scope.
Import Qzb Qz1e Qz12c Qz12b Qz190 Qz136 Qz352 Qz960 Qz4ff.
Import Qz423 Qz1ba Qz9d Qz9c Qzb4 Qz22 Qz8e.
Import Qz972 Qz277 Qz27c Qz99 Qzc7 Qz1d0 Qza8 Qz278.
Import Qz982 Qze06 Qz27b Qz1d1 Qz24e Qz2e3 Qza1 Qza2 Qz4fe Qz2ce Qz36b Qz1db Qz209 Qzb0 Qz250 Qz34d Qz311 Qze07 Qz1e2.
Import Qze08.
Import alignment.
Import Qze09 Qzdac Qzdab Qz1dd Qz2ef Qz1e3 Qzaf Qz769 Qzda6 Qz191 Qz26 Qz96 Qz2d2 Qz4ae Qz2d0 Qze06 Qz15 Qz377 Qz1d0.
Import SourceSemantics Parameters.
Import Qze0a Qze05.
Import Qz4f7 Qze0c Qzddc Qzdd4 Qz1a0 Qz4f8.
Import Qz258 Qz18e Qzf0c Qzecf Qzf0e Qzdff Qze0d Qzf14 Qzf64 Qzf65 Qzf33 Qzf11 Qzf1f Qzddd Qzf67 Qz257 ProtectedGlobal Qza12 Qza0c Qza0f Qze32.
Import Qzf74 Qzf38 Qzf73 Qzf77 Qz2d4.
Import Qzf78 Qzda3.
Import Qzf76 Qzf75 Qzf57.
Import Qzf7b.
Import Qza0 Qza1.
Import Qzf7f Qz986 Qz490.
Import Qzf7d Qzf69 Qz1d1 Qz24e Qzf7a.
Import Qzf81 Qz30f Qz489.
Import Qz255 Qzf86 Qz985 Qzf83 Qzf82 Qz256 Qz2da Qzc4.
Import Qzf80 Qzf87 Qz505 Qz279.
Import Qzf9a Qzf9b Qz19f.
Import Qzf85 Qzf9c.
Import Qzfa2 Qzf9d.
Import Qz822 Qzee9 Qzfa4 Qzf98 Qz197 Qzb4.
Lemma gas_keeps_warm_key {F}(s t:state 64 F)ev rec root bs pl rows n bo arr tx log builder msg fence first key:
frame_record ev ->message_setup_state s ev rec root bs pl rows n bo arr tx log builder msg fence first ->
globals t=globals s ->
(forall addr,(forall i,List.In i [64;184] ->addr<>(ev+n2w i)%w) ->memory t addr=memory s addr) ->
warm_relative_key s(load_table(memory s)ev 168)key ->warm_relative_key t(load_table(memory t)ev 168)key.
Proof.
intros Fr (_ & _ & _ & (Av & Sv) & a & b & Tables & (floor & Rows) & A & B) Gl Mem (hp & Hp & Rel).
destruct(rebase_child_rows s bs pl rows n bo arr tx log builder msg fence first root floor a b Tables Rows A B)as(h & H & Al & Limit & Pa & Pb & Wa & Wb & Ra & _).
unfold heap_ptr_at in H,Hp;rewrite Hp in H;injection H as <-.
pose proof(proj1 Ra)as(_ & _ & _ & _ & _ & _ & _ & End & pos & next & live & slots & ((HL & NR & _) & _) & _).
assert(Tab:load_table(memory s)ev 168=table_address a)by congruence.
assert(Hd:load_table(memory t)ev 168=load_table(memory s)ev 168).
{ unfold load_table;rewrite Mem;[reflexivity|]. intros i [<-|[<-|[]]] E;apply Qzb4.offset_equal in E;change(dimword 64)with 18446744073709551616 in *;lia. }
assert(Word:forall i,i<=80 ->load_table(memory t)(table_address a)i=load_table(memory s)(table_address a)i).
{ intros i Small;unfold load_table;rewrite Mem;[reflexivity|]. intros j J;apply scratch_frame_slot_disjoint;[exact Fr|cbn in J;intuition lia|rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);change(w2n hp<=scratchStart)in Limit;lia]. }
exists hp;split;[unfold heap_ptr_at;now rewrite Gl|]. rewrite Hd,Tab in *;now rewrite !Word by lia.
Qed.
Definition delegation_charge:prog 64:=panLang.Call(Some(None,None))(strlit "charge_gas")[RField 2(Var Local(strlit "dl"))].
Theorem delegation_charge_key {F}(s t:state 64 F)ev rec root bs pl rows n bo arr tx log builder msg fence first key:
mapped s ->frame_record ev ->frame_record root ->(root=ev \/w2n ev+280<=w2n root) ->
let P:=fun u=>message_setup_state u ev rec root bs pl rows n bo arr tx log builder msg fence first in
P s ->warm_relative_key s(load_table(memory s)ev 168)key ->evaluate(delegation_charge,s)=(None,t) ->
P t /\warm_relative_key t(load_table(memory t)ev 168)key /\locals t=locals s.
Proof.
intros M Fr Root Geo P Live Key E;destruct(returning_local_call s t None _ _ E)as(p & ls & rt & rv & z & Enter & Run & Frame & Loc).
pose proof Enter as(vs & _ & Look & _).
assert(Fn:FLOOKUP guest_table(strlit "charge_gas")=Some([(strlit "amount",One)],(function_body guestFn_charge_gas,One)))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 M) Fn Look)as ->.
set(en:=set_locals ls(dec_clock s))in *.
assert(Gl:globals t=globals s)by(change(globals(state_frame t)=globals s);rewrite Frame;exact(setup_helper_globals en z _ _ (or_intror eq_refl)(proj1 M) Run)).
assert(Mem:forall addr,(forall i,List.In i [64;184] ->addr<>(ev+n2w i)%w) ->memory t addr=memory s addr).
{ intros addr Away;change(memory(state_frame t)addr=memory s addr);rewrite Frame.
assert(Safe:table_writes_separate (function_body guestFn_charge_gas) en addr).
{ apply(frame_slots_separate (function_body guestFn_charge_gas) en ev (member_name []) [64;184] addr (proj1 M) (proj1(proj1(proj2(proj2 Live)))) (slot_globals_checked [] 0 eq_refl) (slot_calls_checked [] _ eq_refl) eq_refl Away). }
exact(run_memory_cell (function_body guestFn_charge_gas) en addr (proj1 M) Safe (_,en)(reached_root _ _) (Qz256.checked_callee _ _ _ _ _ _ (proj1 M) Enter) _ z Run). }
split;[|exact(conj(gas_keeps_warm_key s t ev rec root bs pl rows n bo arr tx log builder msg fence first key Fr Live Gl Mem Key)Loc)].
destruct(evaluate_invariants _ _ _ _ E)as(D & _ & B & _).
apply(message_setup_slot_frame s t ev rec root bs pl rows n bo arr tx log builder msg fence first Fr Root Geo Gl D B);[|exact Live].
intros addr Apart;apply Mem;intros i [<-|[<-|[]]];apply Apart;cbn;auto.
Qed.
End Qzfa5.

Module Qzfa6.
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
Import Qz6f Qzeb Qzd Qzf Qz4cf Qz4d4 Qzc4 Qz11.
Open Scope N_scope.
Import Qzb Qz1e Qz12c Qz12b Qz190 Qz136 Qz352 Qz960 Qz4ff.
Import Qz423 Qz1ba Qz9d Qz9c Qzb4 Qz22 Qz8e.
Import Qz972 Qz277 Qz27c Qz99 Qzc7 Qz1d0 Qza8 Qz278.
Import Qz982 Qze06 Qz27b Qz1d1 Qz24e Qz2e3 Qza1 Qza2 Qz4fe Qz2ce Qz36b Qz1db Qz209 Qzb0 Qz250 Qz34d Qz311 Qze07 Qz1e2.
Import Qze08.
Import alignment.
Import Qze09 Qzdac Qzdab Qz1dd Qz2ef Qz1e3 Qzaf Qz769 Qzda6 Qz191 Qz26 Qz96 Qz2d2 Qz4ae Qz2d0 Qze06 Qz15 Qz377 Qz1d0.
Import SourceSemantics Parameters.
Import Qze0a Qze05.
Import Qz4f7 Qze0c Qzddc Qzdd4 Qz1a0 Qz4f8.
Import Qz258 Qz18e Qzf0c Qzecf Qzf0e Qzdff Qze0d Qzf14 Qzf64 Qzf65 Qzf33 Qzf11 Qzf1f Qzddd Qzf67 Qz257 ProtectedGlobal Qza12 Qza0c Qza0f Qze32.
Import Qzf74 Qzf38 Qzf73 Qzf77 Qz2d4.
Import Qzf78 Qzda3.
Import Qzf76 Qzf75 Qzf57.
Import Qzf7b.
Import Qza0 Qza1.
Import Qzf7f Qz986 Qz490.
Import Qzf7d Qzf69 Qz1d1 Qz24e Qzf7a.
Import Qzf81 Qz30f Qz489.
Import Qz255 Qzf86 Qz985 Qzf83 Qzf82 Qz256 Qz2da Qzc4.
Import Qzf80 Qzf87 Qz505 Qz279.
Import Qzf9a Qzf9b Qz19f.
Import Qzf85 Qzf9c.
Import Qzfa2 Qzf9d.
Import Qz822 Qzee9 Qzfa4 Qzf98 Qz197 Qzb4.
Import Qzfa5 Qzfa3.
Definition delegated_warm:prog 64:=panLang.Call(Some(None,None))(strlit "warm_address")[Var Local(strlit "code_address")].
Definition delegation_gate:prog 64:=If (Cmp NotEqual(RField 0(Var Local(strlit "dl")))(panLang.Const(n2w 0))) (Seq delegation_charge delegated_warm) panLang.Skip.
Lemma delegated_warm_key {F}(s t:state 64 F)ev rec root bs pl rows n bo arr tx log builder msg fence first key:
mapped s ->frame_record ev ->frame_record root ->
let P:=fun u=>message_setup_state u ev rec root bs pl rows n bo arr tx log builder msg fence first in
P s ->has_word s(strlit "code_address")key ->warm_relative_key s(load_table(memory s)ev 168)key ->
evaluate(delegated_warm,s)=(None,t) ->P t.
Proof.
intros M Fr Root P Live Word Key E;destruct(returning_local_call s t None _ _ E)as(p & ls & rt & rv & z & Enter & Run & Frame & Loc).
pose proof(warm_actual_operand s _ _ _ _ _ M Word Enter)as Addr.
pose proof Enter as(vs & _ & Look & _).
assert(Fn:FLOOKUP guest_table(strlit "warm_address")=Some([(strlit "addr",One)],(function_body guestFn_warm_address,One)))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 M) Fn Look)as ->.
set(en:=set_locals ls(dec_clock s))in *.
apply(message_setup_same z t ev rec root bs pl rows n bo arr tx log builder msg fence first(f_equal (@memory_globals _)Frame)(f_equal (@memaddrs _ _)Frame)(f_equal (@be _ _)Frame)).
apply(warm_account_setup en z ev rec root bs pl rows n bo arr tx log builder msg fence first rv Fr Root M);[exact(message_setup_same s en ev rec root bs pl rows n bo arr tx log builder msg fence first eq_refl eq_refl eq_refl Live)|right;right;exists key;auto|exact Run].
Qed.
Theorem priced_gate_setup {F}(s t:state 64 F)ev rec root bs pl rows n bo arr tx log builder msg fence first ret:
mapped s ->frame_record ev ->frame_record root ->(root=ev \/w2n ev+280<=w2n root) ->
let P:=fun u=>message_setup_state u ev rec root bs pl rows n bo arr tx log builder msg fence first in
P s ->priced_address s ev ret ->FLOOKUP(locals s)(strlit "dl")=Some ret ->
(forall key fee,ret=panSem.RStruct[ValWord(n2w 1);ValWord key;ValWord(n2w fee)] ->has_word s(strlit "code_address")key) ->
evaluate(delegation_gate,s)=(None,t) ->P t.
Proof.
intros M Fr Root Geo P Live Priced Dl Project E.
change(evaluate(If (Cmp NotEqual(RField 0(Var Local(strlit "dl")))(panLang.Const(n2w 0))) (Seq delegation_charge delegated_warm) panLang.Skip,s)=(None,t))in E.
rewrite evaluate_eqn in E;cbn[evaluate_body eval]in E;rewrite Dl in E.
destruct Priced as[(other & ->)|(key & fee & R & Placed)].
- change(evaluate(panLang.Skip,s)=(None,t))in E;rewrite evaluate_eqn in E;injection E as <-;exact Live.
- pose proof(Project key fee R)as Word;subst ret.
change(evaluate(Seq delegation_charge delegated_warm,s)=(None,t))in E.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E;destruct(evaluate(delegation_charge,s))as[[r|]mid]eqn:C in E;[discriminate|].
destruct(delegation_charge_key s mid ev rec root bs pl rows n bo arr tx log builder msg fence first key M Fr Root Geo Live Placed C)as(Pm & At & L).
refine(delegated_warm_key mid t ev rec root bs pl rows n bo arr tx log builder msg fence first key (mapped_preserved _ _ _ _ C M) Fr Root Pm _ At E).
unfold has_word;now rewrite L.
Qed.
End Qzfa6.

Module Qzfa7.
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
Import Qz6f Qzeb Qzd Qzf Qz4cf Qz4d4 Qzc4 Qz11.
Open Scope N_scope.
Import Qzb Qz1e Qz12c Qz12b Qz190 Qz136 Qz352 Qz960 Qz4ff.
Import Qz423 Qz1ba Qz9d Qz9c Qzb4 Qz22 Qz8e.
Import Qz972 Qz277 Qz27c Qz99 Qzc7 Qz1d0 Qza8 Qz278.
Import Qz982 Qze06 Qz27b Qz1d1 Qz24e Qz2e3 Qza1 Qza2 Qz4fe Qz2ce Qz36b Qz1db Qz209 Qzb0 Qz250 Qz34d Qz311 Qze07 Qz1e2.
Import Qze08.
Import alignment.
Import Qze09 Qzdac Qzdab Qz1dd Qz2ef Qz1e3 Qzaf Qz769 Qzda6 Qz191 Qz26 Qz96 Qz2d2 Qz4ae Qz2d0 Qze06 Qz15 Qz377 Qz1d0.
Import SourceSemantics Parameters.
Import Qze0a Qze05.
Import Qz4f7 Qze0c Qzddc Qzdd4 Qz1a0 Qz4f8.
Import Qz258 Qz18e Qzf0c Qzecf Qzf0e Qzdff Qze0d Qzf14 Qzf64 Qzf65 Qzf33 Qzf11 Qzf1f Qzddd Qzf67 Qz257 ProtectedGlobal Qza12 Qza0c Qza0f Qze32.
Import Qzf74 Qzf38 Qzf73 Qzf77 Qz2d4.
Import Qzf78 Qzda3.
Import Qzf76 Qzf75 Qzf57.
Import Qzf7b.
Import Qza0 Qza1.
Import Qzf7f Qz986 Qz490.
Import Qzf7d Qzf69 Qz1d1 Qz24e Qzf7a.
Import Qzf81 Qz30f Qz489.
Import Qz255 Qzf86 Qz985 Qzf83 Qzf82 Qz256 Qz2da Qzc4.
Import Qzf80 Qzf87 Qz505 Qz279.
Import Qzf9a Qzf9b Qz19f.
Import Qzf85 Qzf9c.
Import Qzfa2 Qzf9d.


Lemma entered_setup_site {F} root(start x:state 64 F)site f args p ls rt:
reached root start site x ->calls_here site f args ->Qz1d0.entry_call x f args p ls rt ->
reached root start p(set_locals ls(dec_clock x)).
Proof. intros R Here E;eapply reached_child;[exact R|];destruct site;cbn[calls_here]in Here;try contradiction;destruct Here as[-> ->];first[eapply called_run;exact E|eapply bound_run;exact E]. Qed.
End Qzfa7.

Module Qzfa8.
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
Import Qz6f Qzeb Qzd Qzf Qz4cf Qz4d4 Qzc4 Qz11.
Open Scope N_scope.
Import Qzb Qz1e Qz12c Qz12b Qz190 Qz136 Qz352 Qz960 Qz4ff.
Import Qz423 Qz1ba Qz9d Qz9c Qzb4 Qz22 Qz8e.
Import Qz972 Qz277 Qz27c Qz99 Qzc7 Qz1d0 Qza8 Qz278.
Import Qz982 Qze06 Qz27b Qz1d1 Qz24e Qz2e3 Qza1 Qza2 Qz4fe Qz2ce Qz36b Qz1db Qz209 Qzb0 Qz250 Qz34d Qz311 Qze07 Qz1e2.
Import Qze08.
Import alignment.
Import Qze09 Qzdac Qzdab Qz1dd Qz2ef Qz1e3 Qzaf Qz769 Qzda6 Qz191 Qz26 Qz96 Qz2d2 Qz4ae Qz2d0 Qze06 Qz15 Qz377 Qz1d0.
Import SourceSemantics Parameters.
Import Qze0a Qze05.
Import Qz4f7 Qze0c Qzddc Qzdd4 Qz1a0 Qz4f8.
Import Qz258 Qz18e Qzf0c Qzecf Qzf0e Qzdff Qze0d Qzf14 Qzf64 Qzf65 Qzf33 Qzf11 Qzf1f Qzddd Qzf67 Qz257 ProtectedGlobal Qza12 Qza0c Qza0f Qze32.
Import Qzf74 Qzf38 Qzf73 Qzf77 Qz2d4.
Import Qzf78 Qzda3.
Import Qzf76 Qzf75 Qzf57.
Import Qzf7b.
Import Qza0 Qza1.
Import Qzf7f Qz986 Qz490.
Import Qzf7d Qzf69 Qz1d1 Qz24e Qzf7a.
Import Qzf81 Qz30f Qz489.
Import Qz255 Qzf86 Qz985 Qzf83 Qzf82 Qz256 Qz2da Qzc4.
Import Qzf80 Qzf87 Qz505 Qz279.
Import Qzf9a Qzf9b Qz19f.
Import Qzf85 Qzf9c.
Import Qzf9d.
Import Qz822 Qzee9 Qzfa4 Qzf98 Qz197 Qzb4.
Import Qzfa5 Qzfa3.
Import Qzfa6 Qzfa2 Qzfa7 Qz918.
Definition after_price rest:=Dec(strlit "code_address")One(RField 1(Var Local(strlit "dl")))(Seq delegation_gate rest).
Definition price_and_warm name rest:=DecCall(strlit "dl")(Comb[One;One;One])(strlit "calculate_delegation_cost")[Var Local name](after_price rest).
End Qzfa8.

Module Qzfa9.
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
Import Qz6f Qzeb Qzd Qzf Qz4cf Qz4d4 Qzc4 Qz11.
Open Scope N_scope.
Import Qzb Qz1e Qz12c Qz12b Qz190 Qz136 Qz352 Qz960 Qz4ff.
Import Qz423 Qz1ba Qz9d Qz9c Qzb4 Qz22 Qz8e.
Import Qz972 Qz277 Qz27c Qz99 Qzc7 Qz1d0 Qza8 Qz278.
Import Qz982 Qze06 Qz27b Qz1d1 Qz24e Qz2e3 Qza1 Qza2 Qz4fe Qz2ce Qz36b Qz1db Qz209 Qzb0 Qz250 Qz34d Qz311 Qze07 Qz1e2.
Import Qze08.
Import alignment.
Import Qze09 Qzdac Qzdab Qz1dd Qz2ef Qz1e3 Qzaf Qz769 Qzda6 Qz191 Qz26 Qz96 Qz2d2 Qz4ae Qz2d0 Qze06 Qz15 Qz377 Qz1d0.
Import SourceSemantics Parameters.
Import Qze0a Qze05.
Import Qz4f7 Qze0c Qzddc Qzdd4 Qz1a0 Qz4f8.
Import Qz258 Qz18e Qzf0c Qzecf Qzf0e Qzdff Qze0d Qzf14 Qzf64 Qzf65 Qzf33 Qzf11 Qzf1f Qzddd Qzf67 Qz257 ProtectedGlobal Qza12 Qza0c Qza0f Qze32.
Import Qzf74 Qzf38 Qzf73 Qzf77 Qz2d4.
Import Qzf78 Qzda3.
Import Qzf76 Qzf75 Qzf57.
Import Qzf7b.
Import Qza0 Qza1.
Import Qzf7f Qz986 Qz490.
Import Qzf7d Qzf69 Qz1d1 Qz24e Qzf7a.
Import Qzf81 Qz30f Qz489.
Import Qz255 Qzf86 Qz985 Qzf83 Qzf82 Qz256 Qz2da Qzc4.
Import Qzf80 Qzf87 Qz505 Qz279.
Import Qzf9a Qzf9b Qz19f.

Import Qzfa2 Qzf9d.
Import Qz822 Qzee9 Qzfa4 Qzf98 Qz197 Qzb4.
Import Qzfa5 Qzfa3.
Import Qzf85 Qzf9c Qzf9e Qzfa8.
Definition original_warm name:prog 64:=panLang.Call(Some(None,None))(strlit "warm_address")[Var Local name].
Lemma original_warm_returns {F}(s t:state 64 F)name ev rec root bs pl rows n bo arr tx log builder msg fence first:
mapped s ->frame_record ev ->frame_record root ->
let P:=fun u=>message_setup_state u ev rec root bs pl rows n bo arr tx log builder msg fence first in
P s ->has_word s name(ev+n2w 240)%w ->evaluate(original_warm name,s)=(None,t) ->P t.
Proof.
intros M Fr Root P Live Word E;destruct(returning_local_call s t None _ _ E)as(p & ls & rt & rv & z & Enter & Run & Frame & Loc).
pose proof(warm_actual_operand s _ _ _ _ _ M Word Enter)as Addr.
pose proof Enter as(vs & _ & Look & _).
assert(Fn:FLOOKUP guest_table(strlit "warm_address")=Some([(strlit "addr",One)],(function_body guestFn_warm_address,One)))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 M) Fn Look)as ->.
set(en:=set_locals ls(dec_clock s))in *.
assert(Pen:P en)by exact(message_setup_same s en ev rec root bs pl rows n bo arr tx log builder msg fence first eq_refl eq_refl eq_refl Live).
apply(message_setup_same z t ev rec root bs pl rows n bo arr tx log builder msg fence first(f_equal (@memory_globals _)Frame)(f_equal (@memaddrs _ _)Frame)(f_equal (@be _ _)Frame)).
exact(warm_account_setup en z ev rec root bs pl rows n bo arr tx log builder msg fence first rv Fr Root M Pen (masked_warm_entry en ev rec root bs pl rows n bo arr tx log builder msg fence first Fr Pen Addr) Run).
Qed.
Fixpoint after_warm_tail(p:prog 64):prog 64:=
match p with
|Dec _ _ _ q|Seq _ q=>after_warm_tail q
|DecCall _ _ f _ q=>if bool_decide(f=strlit "calculate_delegation_cost")
then match q with Dec _ _ _ (Seq _ rest)=>rest|_=>panLang.Skip end else after_warm_tail q
|_=>panLang.Skip end.
Definition lookup_tail op:=after_warm_tail(setup_prefix op).
End Qzfa9.

Module Qzfaa.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz963 Qz279 Qz1dd Qz1d1 Qz24e Qz2da Qz257 Qz37d Qz163 Qza1 Qzf Qzd Qz1d0 Qz490 Qz256 Qzd6 Qz96 Qz136 Qz99 Qz12c Qz981 Qz769.
Open Scope N_scope.
Import Qz1e2 Qz27a Qz6f Qzeb Qzb Qz982 Qz984 Qz960 Qz980 Qz352 Qz795 Qz250 Qz79b Qz79c Qz248 Qz459 Qz30f Qz255 Qz22 ProtectedGlobal Qz258 Qz256 Qz2c6 Qz1d8 Qz1e6 Qzb0 Qz2e3.
Import asm.
Import panLang.
Import Qz799 Qz30f Qzc4 Qz79b.
Import Qz98b Qz985 Qz9a.
Definition expand_body:=function_body guestFn_extend_memory.
Definition expand_slot (a e:exp 64):=match a with Op Add [Var Global k;Const w]=>bool_decide(k=strlit "ev")&&(bool_decide(w=n2w 32)||bool_decide(w=n2w 40))|_=>false end.
Definition expand_mark (p:prog 64):=match p with Store a e=>expand_slot a e|_=>false end.
Definition expand_helpers:=Eval vm_compute in grow_preparation 12 (List.map strlit ["frame_mem_alloc";"memzero"]).
Definition expand_member:=member_name expand_helpers.
Definition alloc_helpers:=Eval vm_compute in grow_preparation 12 [strlit "frame_mem_alloc"].
Definition alloc_member:=member_name alloc_helpers.
Example expand_helpers_closed:forallb(excluded_entry expand_mark expand_member)(functions guestAst)=true /\
forallb(excluded_entry any_store alloc_member)(functions guestAst)=true.
Proof. vm_compute;auto. Qed.
Example expand_syntax:
direct_writer_check expand_slot(fun _ _=>false)(fun f=>alloc_member f||bool_decide(f=strlit "memzero"))expand_body=true /\
scalar_store_scope expand_mark expand_member FEMPTY expand_body=true /\keeps_key(strlit "ev")leaves_active expand_body=true.
Proof. vm_compute;auto. Qed.
Lemma expand_slot_address a e:expand_slot a e=true ->exists i,(i=32 \/i=40) /\a=gas_addr(strlit "ev")i.
Proof. intro Q;unfold expand_slot in Q;repeat first[discriminate Q|match type of Q with context[match ?x with _=>_ end]=>destruct x end].
apply andb_true_iff in Q as(K & W);apply bool_decide_spec in K;subst;apply orb_true_iff in W as[Q|Q];apply bool_decide_spec in Q;subst;eauto.
Qed.
Definition below_frame_zeroes {F}(s:state 64 F)(ev:word 64):=forall p u args b ls rt,
reached expand_body s p u ->calls_here p(strlit "memzero")args ->Qz1d0.entry_call u(strlit "memzero")args b ls rt ->
exists dst size,has_word(set_locals ls(dec_clock u))(strlit "dst")dst /\has_word(set_locals ls(dec_clock u))(strlit "n")(n2w size) /\w2n dst+size<=w2n ev.
End Qzfaa.

Module Qzfab.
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
Import Qz6f Qzeb Qzd Qzf Qz4cf Qz4d4 Qzc4 Qz11.
Open Scope N_scope.
Import Qzb Qz1e Qz12c Qz12b Qz190 Qz136 Qz352 Qz960 Qz4ff.
Import Qz423 Qz1ba Qz9d Qz9c Qzb4 Qz22 Qz8e.
Import Qz972 Qz277 Qz27c Qz99 Qzc7 Qz1d0 Qza8 Qz278.
Import Qz982 Qze06 Qz27b Qz1d1 Qz24e Qz2e3 Qza1 Qza2 Qz4fe Qz2ce Qz36b Qz1db Qz209 Qzb0 Qz250 Qz34d Qz311 Qze07 Qz1e2.
Import Qze08.
Import alignment.
Import Qze09 Qzdac Qzdab Qz1dd Qz2ef Qz1e3 Qzaf Qz769 Qzda6 Qz191 Qz26 Qz96 Qz2d2 Qz4ae Qz2d0 Qze06 Qz15 Qz377 Qz1d0.
Import SourceSemantics Parameters.
Import Qze0a Qze05.
Import Qz4f7 Qze0c Qzddc Qzdd4 Qz1a0 Qz4f8.
Import Qz258 Qz18e Qzf0c Qzecf Qzf0e Qzdff Qze0d Qzf14 Qzf64 Qzf65 Qzf33 Qzf11 Qzf1f Qzddd Qzf67 Qz257 ProtectedGlobal Qza12 Qza0c Qza0f Qze32.
Import Qzf74 Qzf38 Qzf73 Qzf77 Qz2d4.
Import Qzf78 Qzda3.
Import Qzf76 Qzf75 Qzf57.
Import Qzf7b.
Import Qza0 Qza1.
Import Qzf7f Qz986 Qz490.
Import Qzf7d Qzf69 Qz1d1 Qz24e Qzf7a.
Import Qzf81 Qz30f Qz489.
Import Qz255 Qzf86 Qz985 Qzf83 Qzf82 Qz256 Qz2da Qzc4.
Import Qzf80 Qzf87 Qz505 Qz279.
Import Qzf9a Qzf9b Qz19f.
Import Qzf85 Qzf9c.
Import Qzfa2 Qzf9d.
Import Qz822 Qzee9 Qzfa4 Qzf98 Qz197 Qzb4.
Import Qzd9f Qz355 Qzed Qz25f Qz2e9 Qzdfe.
Definition expansion_names:=member_name(map strlit ["frame_mem_alloc";"memzero"]).
Lemma expansion_arenas {F}(s t:state 64 F)ret:mapped s ->guest_arenas s ->
evaluate(function_body guestFn_extend_memory,s)=(Some(panSem.Return ret),t) ->guest_arenas t.
Proof.
intros M A E;refine(arena_check_sound expansion_names _ (function_body guestFn_extend_memory) eq_refl s t _ M A E Logic.I).
intros f Allow vs b ls sh L x y val Mx Ax Run;change(bool_decide(strlit "frame_mem_alloc"=f)||(bool_decide(strlit "memzero"=f)||false)=true)in Allow.
repeat rewrite orb_true_iff in Allow;destruct Allow as[X|[X|X]];[apply bool_decide_spec in X|apply bool_decide_spec in X|discriminate X];subst f.
- assert(Fn:FLOOKUP guest_table(strlit "frame_mem_alloc")=Some([(strlit "n",One)],(function_body guestFn_frame_mem_alloc,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite Fn in L;destruct(_ && _)%bool in L;[injection L as <- _ _|discriminate L]. exact(frame_allocation_ordered (set_locals ls x) y val (proj1 Mx) Ax Run).
- assert(Fn:FLOOKUP guest_table(strlit "memzero")=Some([(strlit "dst",One);(strlit "n",One)],(function_body guestFn_memzero,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite Fn in L;destruct(_ && _)%bool in L;[injection L as <- _ _|discriminate L].
destruct Ax as(h & fp & sp & Ptr & Ord);exists h,fp,sp;split;[unfold arena_pointers;rewrite(memzero_keeps_globals (set_locals ls x) y _ (proj1 Mx) Run);exact Ptr|exact Ord].
Qed.
Definition expansion_global_keys:=map strlit ["heap_ptr";"bs";"ts";"scratch_ptr";"ev";"cur_cont";"evm_empty"].
Definition expansion_memory {F}(s t:state 64 F)ev:=
(forall a,w2n a+8<=scratchStart ->memory t a=memory s a) /\
(forall a,w2n ev<=w2n a ->a<>(ev+n2w 32)%w ->a<>(ev+n2w 40)%w ->memory t a=memory s a).
Theorem expanded_setup_frame {F}(s t:state 64 F)ev rec root bs pl rows n bo arr tx log builder msg fence first:
frame_record ev ->frame_record root ->(root=ev \/w2n ev+280<=w2n root) ->
guest_arenas t ->
(forall k,List.In k expansion_global_keys ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->
memaddrs t=memaddrs s ->be t=be s ->expansion_memory s t ev ->
message_setup_state s ev rec root bs pl rows n bo arr tx log builder msg fence first ->
message_setup_state t ev rec root bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros Fr Root Geo Arenas Keys D Byte (Heap & High) (_ & (oldfp & sp & _ & SP & OldBound) & (Ev & Cur & Empty & Stack) & (Av & Sv) & a & b & G).
destruct Arenas as(h & fp & top & (Hp & Fp & Top) & Ord);pose proof Ord as(_ & _ & Start & Order & Roof & _).
assert(TopS:FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord top))by(rewrite <-Keys by(cbn;auto 9);exact Top).
rewrite SP in TopS;injection TopS as <-.
assert(Field:forall off,List.In off [8;16;168;176;232] ->gas_cell t ev off=gas_cell s ev off).
{ intros off I;unfold gas_cell;apply High;[destruct Fr as(_ & Fit & _);change(w2n ev+280<=2965299200)in Fit;rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;cbn in I;intuition lia);lia| |];intro E;apply Qzb4.offset_equal in E;change(dimword 64)with 18446744073709551616 in *;cbn in I;intuition lia. }
assert(RFields:forall off,off=168 \/off=176 ->gas_cell t root off=gas_cell s root off).
{ intros off I;destruct Geo as[->|Later];[apply Field;cbn;intuition congruence|].
unfold gas_cell;apply High;[destruct Root as(_ & Fit & _);change(w2n root+280<=2965299200)in Fit;rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia| |];apply above_field_disjoint;[rewrite frame_slot_offset by(pose proof(proj1(proj2 Root))as Fit;change(w2n root+280<=2965299200)in Fit;change(dimword 64)with 18446744073709551616;lia);lia|lia|rewrite frame_slot_offset by(pose proof(proj1(proj2 Root))as Fit;change(w2n root+280<=2965299200)in Fit;change(dimword 64)with 18446744073709551616;lia);lia|lia]. }
assert(New:linked_driver_memory t bs pl rows n bo arr tx log builder msg fence first root a b).
{ apply(linked_driver_heap_words s t bs pl rows n bo arr tx log builder msg fence first root a b G);try assumption.
intros k In;apply Keys;cbn in In|-*;tauto. }
split;[exists h,fp,sp;exact(conj(conj Hp(conj Fp Top))Ord)|split;[exists fp,sp;exact(conj Fp(conj Top(conj Order(proj2 OldBound))))|split]].
- split;[unfold active_child;rewrite Keys by(cbn;auto 9);exact Ev|split;[rewrite Keys by(cbn;auto 9);exact Cur|split;[destruct Empty as(v & Ve);exists v;rewrite Keys by(cbn;auto 9);exact Ve|]]].
destruct Stack as(base & cur & cap & f & u & B & S & C & Le & Cap & Place & Bound & OldTop & _ & _ & _ & Upper);rewrite SP in OldTop;injection OldTop as <-.
exists base,cur,cap,fp,sp;rewrite !Field by(cbn;auto 6);repeat split;auto;lia.
- split;[|exists a,b;exact New].
destruct G as(_ & (_ & Pa & Pb & _) & A & B);destruct New as(_ & (_ & Qa & Qb & _) & X & Y).
unfold child_message_links;assert(Slots:forall off,off=168 \/off=176 ->load_table(memory t)ev off=load_table(memory s)ev off).
{ intros i I;unfold load_table;f_equal;apply Field;cbn;intuition congruence. }
rewrite !Slots by auto;split;congruence.
Qed.
End Qzfab.

Module Qzfac.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz963 Qz279 Qz1dd Qz1d1 Qz24e Qz2da Qz257 Qz37d Qz163 Qza1 Qzf Qzd Qz1d0 Qz490 Qz256 Qzd6 Qz96 Qz136 Qz99 Qz12c Qz981 Qz769.
Open Scope N_scope.
Import Qz1e2 Qz27a Qz6f Qzeb Qzb Qz982 Qz984 Qz960 Qz980 Qz352 Qz795 Qz250 Qz79b Qz79c Qz248 Qz459 Qz30f Qz255 Qz22 ProtectedGlobal Qz258 Qz256 Qz2c6 Qz1d8 Qz1e6 Qzb0 Qz2e3.
Import asm.
Import panLang.
Import Qz799 Qz30f Qzc4 Qz79b.
Import Qz98b Qz985 Qz9a.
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
Import Qz6f Qzeb Qzd Qzf Qz4cf Qz4d4 Qzc4 Qz11.
Open Scope N_scope.
Import Qzb Qz1e Qz12c Qz12b Qz190 Qz136 Qz352 Qz960 Qz4ff.
Import Qz423 Qz1ba Qz9d Qz9c Qzb4 Qz22 Qz8e.
Import Qz972 Qz277 Qz27c Qz99 Qzc7 Qz1d0 Qza8 Qz278.
Import Qz982 Qze06 Qz27b Qz1d1 Qz24e Qz2e3 Qza1 Qza2 Qz4fe Qz2ce Qz36b Qz1db Qz209 Qzb0 Qz250 Qz34d Qz311 Qze07 Qz1e2.
Import Qze08.
Import alignment.
Import Qze09 Qzdac Qzdab Qz1dd Qz2ef Qz1e3 Qzaf Qz769 Qzda6 Qz191 Qz26 Qz96 Qz2d2 Qz4ae Qz2d0 Qze06 Qz15 Qz377 Qz1d0.
Import SourceSemantics Parameters.
Import Qze0a Qze05.
Import Qz4f7 Qze0c Qzddc Qzdd4 Qz1a0 Qz4f8.
Import Qz258 Qz18e Qzf0c Qzecf Qzf0e Qzdff Qze0d Qzf14 Qzf64 Qzf65 Qzf33 Qzf11 Qzf1f Qzddd Qzf67 Qz257 ProtectedGlobal Qza12 Qza0c Qza0f Qze32.
Import Qzf74 Qzf38 Qzf73 Qzf77 Qz2d4.
Import Qzf78 Qzda3.
Import Qzf76 Qzf75 Qzf57.
Import Qzf7b.
Import Qza0 Qza1.
Import Qzf7f Qz986 Qz490.
Import Qzf7d Qzf69 Qz1d1 Qz24e Qzf7a.
Import Qzf81 Qz489.
Import Qz255 Qzf86 Qzf83 Qzf82 Qz256 Qz2da.
Import Qzf80 Qzf87 Qz505 Qz279.
Import Qzf9a Qzf9b Qz19f.
Import Qzf85 Qzf9c.
Import Qzfa2 Qzf9d.
Import Qz822 Qzee9 Qzfa4 Qzf98 Qz197 Qzb4.
Import Qzd9f Qz355 Qzed Qz25f Qz2e9 Qzdfe.
Import Qz799 Qz30f Qzc4 Qz79b.
Import Qz98b Qz985 Qz9a.
Import Qzf08 Qzfaa Qzfab.


Definition expand_keeps_global k:Prop:=forallb(Qz257.entry_ok k expand_member)(functions guestAst)=true /\keeps_key k expand_member expand_body=true.
Example expand_preserves_keys:List.Forall expand_keeps_global expansion_global_keys.
Proof. repeat (apply Forall_cons;[unfold expand_keeps_global;split;vm_compute;reflexivity|]);constructor. Qed.



Lemma expansion_export {F}(s t:state 64 F) k rv:List.In k expansion_global_keys ->
code s=guest_table ->evaluate(expand_body,s)=(Some(panSem.Return rv),t) ->FLOOKUP(globals t)k=FLOOKUP(globals s)k.
Proof.
intros I C E;destruct(proj1(Forall_forall _ _)expand_preserves_keys k I)as(Closed & Body);exact(run_keeps_key k expand_member Closed (expand_body,s) C Body _ t E).
Qed.
End Qzfac.

Module Qzfad.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Qzfab Qz355 Qzf81 Qz1e Qz9d Qzf82 Qz9c Qzc4 Qz136 Qzaf Qz6f Qza1 Qz15 Qz489 Qz2c1 Qz2da Qzf83.
Import string.
Import mlstring.
Open Scope N_scope.







Import Qzb.
Definition expansion_tail dst len : prog 64 :=
Seq (dynamic_clear dst len)
(Seq (panLang.Store (gas_addr(strlit "ev")32) (Var Local(strlit "nlen")))
(panLang.Return (panLang.Const(n2w 0)))).
End Qzfad.

Module Qzfae.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Qzfab Qz355 Qzf81 Qz1e Qz9d Qzf82 Qz9c Qzc4 Qz136 Qzaf Qz6f Qza1 Qz15 Qz489 Qz2c1 Qz2da Qzf83.
Import string.
Import mlstring.
Open Scope N_scope.

Import Ast.
Import asm.
Import Qzfad Qzb Qzd Qz99 Qz197 Qz12c Qz36b Qz190 Qz12b Qzda6 Qz3ab Qz554 Qzfaa Qzf0e Qzf.
Local Opaque evaluate.
Definition expand_quantity:=Var Local(strlit "expand_by"):exp 64.
Definition expansion_cond:=Cmp Lower (Var Local(strlit "cap"))(Var Local(strlit "nlen")):exp 64.
Definition clear_address:=Op Add [frame_slot 24;Var Local(strlit "len")]:exp 64.
Definition growth_arm:=match expand_body with Seq _ (Dec _ _ _ (Dec _ _ _ (Dec _ _ _ (Seq (If _ p _) _))))=>p|_=>panLang.Skip end.
Definition capacity_body:=Seq (If expansion_cond growth_arm panLang.Skip)(expansion_tail clear_address expand_quantity).
Definition expansion_decls:=Dec(strlit "len")One(frame_slot 32)(Dec(strlit "cap")One(frame_slot 40)
(Dec(strlit "nlen")One(Op Add [Var Local(strlit "len");expand_quantity])capacity_body)).
Example expansion_split:expand_body=Seq(If(Cmp Equal expand_quantity(panLang.Const(n2w 0)))(panLang.Return(panLang.Const(n2w 0)))panLang.Skip)expansion_decls.
Proof. reflexivity. Qed.
End Qzfae.

Module Qzfaf.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import asm.
Import panLang.
Import panSem panProps.
Import Qzb Qzc Qz16 Qz1e Qz25 Qz73 Qz71 Qz76 Qz77.
Open Scope N_scope.

Import Parameters SourceSemantics.
Import Qz1c Qz74 Qz8a.
Import Qz8b Qz8d.

Import string.
Import mlstring.
Import Qzf Qzd Qza.
Import Ast.

Import Qz17 Qz11 Qz12 Qz14 Qz13 Qz75 Qz16.
Import Qz8e Qz8f Qz1f.
Import Qz90 Qz22 Qz8a.
Import Qz10f Qz99.
Import Qz110.
Import backend_common.
Definition square_parts (w:word 64):word 64*word 64:=
let a:=(w && n2w 4294967295)%w in let b:=word_lsr w 32 in
let m:=word_add_carry (a*b)%w (b*a)%w (n2w 0) in
let lo:=word_add_carry (a*a)%w (word_lsl(fst m)32) (n2w 0) in
(fst lo,(b*b+(word_lsr(fst m)32+(word_lsl(snd m)32+(snd lo+n2w 0))))%w).
Lemma square_guest {F}(s t:state 64 F) w v:
has_word s(strlit "a")w ->has_word s(strlit "b")w ->
evaluate(function_body guestFn_mul64x64,s)=(Some(panSem.Return v),t) ->
v=panSem.RStruct[ValWord(fst(square_parts w));ValWord(snd(square_parts w))].
Proof.
intros A B E;unfold function_body in E;cbn[guestFn_mul64x64 body]in E;unfold has_word in A,B.
repeat lazymatch type of E with
| evaluate (Dec _ _ _ _,_)=_ =>
let D:=fresh "D" in let v':=fresh "v" in let u:=fresh "u" in
destruct (returned_decl _ _ _ _ _ _ _ E) as (v' & u & D & E' & _);clear E;rename E' into E;
mul_eval D A B;injection D as <-
| evaluate (Seq (Primitive _ _ _) _,_)=_ =>
let D:=fresh "D" in let vs:=fresh "vs" in let v':=fresh "v" in
destruct (return_after_primitive _ _ _ _ _ _ _ E) as (vs & v' & D & P & E');clear E;rename E' into E;
mul_eval D A B;injection D as <-;injection P as <-
end.
apply return_expr in E;mul_eval E A B;injection E as <-.
reflexivity.
Qed.

Lemma square_carry_bit (a b:word 64):snd(word_add_carry a b(n2w 0))=n2w 0 \/ snd(word_add_carry a b(n2w 0))=n2w 1.
Proof. unfold word_add_carry;cbn[snd];destruct(_ <=? _);auto. Qed.
Lemma square_high_bound (w:word 64):w2n w<=576460752303423487 ->snd(square_parts w)=n2w 0 ->w2n w<4294967296.
Proof.
intros Limit Zero;unfold square_parts in Zero;cbn[snd]in Zero.
set(b:=word_lsr w 32)in *;set(a:=(w && n2w 4294967295)%w)in *.
set(m:=word_add_carry (a*b)%w (b*a)%w (n2w 0))in *.
set(lo:=word_add_carry (a*a)%w (word_lsl(fst m)32)(n2w 0))in *.
assert(B:w2n b=w2n w/4294967296)by(unfold b;rewrite w2n_lsr;reflexivity).
assert(Hb:w2n b<=134217727)by(pose proof(N.div_mod(w2n w)4294967296 ltac:(discriminate));lia).
assert(Sq:w2n b*w2n b<=18014398241046529)by(exact(N.mul_le_mono _ _ _ _ Hb Hb)).
assert(Mid:w2n(word_lsr(fst m)32)<=4294967295).
{ rewrite w2n_lsr;change(2^32)with 4294967296;pose proof(w2n_lt(fst m))as H;change(dimword 64)with 18446744073709551616 in H;pose proof(N.div_mod(w2n(fst m))4294967296 ltac:(discriminate));lia. }
assert(Carry:w2n(word_lsl(snd m)32)<=4294967296)by(unfold m;destruct(square_carry_bit (a*b)%w (b*a)%w)as[->| ->];vm_compute;discriminate || reflexivity).
assert(Last:w2n(snd lo)<=1)by(unfold lo;destruct(square_carry_bit (a*a)%w (word_lsl(fst m)32))as[->| ->];vm_compute;discriminate || reflexivity).
apply(f_equal w2n)in Zero;change(w2n(n2w 0:word 64))with 0 in Zero.
unfold word_add,word_mul in Zero;rewrite !w2n_n2w in Zero;change(dimword 64)with 18446744073709551616 in Zero;change(w2n(n2w 0:word 64))with 0 in Zero.
repeat rewrite N.mod_small in Zero by lia.
assert(w2n b=0)by nia;pose proof(N.mod_lt(w2n w)4294967296 ltac:(discriminate));pose proof(N.div_mod(w2n w)4294967296 ltac:(discriminate));lia.
Qed.
End Qzfaf.

Module Qzfb0.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import asm.
Import panLang.
Import panSem panProps.
Import Qzb Qzc Qz16 Qz1e Qz25 Qz73 Qz71 Qz76 Qz77.
Open Scope N_scope.

Import Parameters SourceSemantics.
Import Qz1c Qz74 Qz8a.
Import Qz8b Qz8d.

Import string.
Import mlstring.
Import Qzf Qzd Qza.
Import Ast.

Import Qz17 Qz11 Qz12 Qz14 Qz13 Qz75 Qz16.
Import Qz8e Qz8f Qz1f.
Import Qz90 Qz22 Qz8a.
Import Qz10f Qz99.
Import Qz110.
Import backend_common.
Import Qzfaf Qz128 Qzb0 Qz197.
Definition gas_ceiling_word:word 64:=n2w 18446744073709551615.
Theorem nonsaturated_memory_size {F}(s t:state 64 F)x rv:
code s=guest_table ->has_word s(strlit "size")x ->
evaluate(function_body guestFn_memory_gas_cost,s)=(Some(panSem.Return rv),t) ->
rv<>ValWord gas_ceiling_word ->w2n x<137438953472.
Proof.
intros C X Run Finite.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Run)as(args & pc & ls & rt & val & z & u & Args & Look & WRun & Tail & _).
cbn[extra.OPT_MMAP eval]in Args;rewrite X in Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "words_of")=Some([(strlit "n",One)],(function_body guestFn_words_of,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite C,Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of WRun with evaluate(_,?en)=_=>destruct(words_length en z x val C eq_refl WRun)as(w & -> & Len & Max)end.
lazymatch type of Tail with evaluate(_,?st)=_=>set(mid:=st)in Tail end.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Tail)as(args & pc & ls & rt & val & z2 & u2 & Args2 & Look2 & Mul & End & _).
assert(W:has_word mid(strlit "w")w)by(apply Qz197.bind_same).
cbn[extra.OPT_MMAP eval]in Args2;rewrite W in Args2;injection Args2 as <-.
assert(Cm:code mid=guest_table)by(unfold mid;change(code z=guest_table);rewrite(evaluate_code_invariant _ _ _ _ WRun);exact C).
unfold lookup_code in Look2;rewrite Cm,mul64_lookup in Look2;destruct(_ && _)%bool in Look2;[injection Look2 as <- <- <-|discriminate Look2].
lazymatch type of Mul with evaluate(_,?en)=_=>pose proof(square_guest en z2 w val ltac:(unfold has_word;cbn[locals set_locals];change(FLOOKUP(FEMPTY |+ (strlit "a",ValWord w) |+ (strlit "b",ValWord w))(strlit "a")=Some(ValWord w));rewrite !FLOOKUP_UPDATE;reflexivity) eq_refl Mul)as -> end.
lazymatch type of End with evaluate(Seq(If ?g _ _) _,?st)=_=>set(last:=st)in End;assert(G:eval last g=Some(ValWord(if bool_decide(snd(square_parts w)=n2w 0)then n2w 0 else n2w 1))) end.
{ cbn[eval last set_var set_locals locals];rewrite FLOOKUP_UPDATE;change(Some(ValWord(if negb(bool_decide(snd(square_parts w)=n2w 0)) then n2w 1 else n2w 0))=Some(ValWord(if bool_decide(snd(square_parts w)=n2w 0)then n2w 0 else n2w 1):panSem.v 64));destruct(bool_decide(snd(square_parts w)=n2w 0));reflexivity. }
pose proof(guard_return _ _ _ _ _ _ _ G End)as Choice.
destruct(bool_decide(snd(square_parts w)=n2w 0))eqn:High.
- apply bool_decide_spec in High;pose proof(square_high_bound _ Max High);lia.
- change(Some(ValWord gas_ceiling_word)=Some rv)in Choice;injection Choice as <-;contradiction.
Qed.
End Qzfb0.

Module Qzfb1.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import asm.
Import panLang.
Import panSem panProps.
Import Qzb Qzc Qz16 Qz1e Qz25 Qz73 Qz71 Qz76 Qz77.
Open Scope N_scope.

Import Parameters SourceSemantics.
Import Qz1c Qz74 Qz8a.
Import Qz8b Qz8d.

Import string.
Import mlstring.
Import Qzf Qzd Qza.
Import Ast.

Import Qz17 Qz11 Qz12 Qz14 Qz13 Qz75 Qz16.
Import Qz8e Qz8f Qz1f.
Import Qz90 Qz22 Qz8a.
Import Qz10f Qz99.
Import Qz110.
Import backend_common.
Import Qzfaf Qz128 Qzb0 Qz197.
Import Qzfb0 Qz423.
Definition small_expansion (v:panSem.v 64):=exists fee delta:word 64,
v=panSem.RStruct[ValWord fee;ValWord delta] /\w2n delta<137438953472.

Lemma split_quote_guard {F}(s t:state 64 F)g e tail rv:
evaluate(Seq(If g(panLang.Return e)panLang.Skip)tail,s)=(Some(panSem.Return rv),t) ->
eval s e=Some rv \/(eval s g=Some(ValWord(n2w 0)) /\evaluate(tail,s)=(Some(panSem.Return rv),t)).
Proof.
intro Run;destruct(guarded_returns _ _ _ (panLang.Return e) _ _ eq_refl Run)as(w & G & Branch).
destruct(bool_decide(w=n2w 0))eqn:Z;[apply bool_decide_spec in Z;subst w;auto|left;exact(returned_expression _ _ _ _ Branch)].
Qed.
Lemma words_not_lower_skipped {F}(s:state 64 F) l r:
eval s(Cmp NotLower l r)=Some(ValWord(n2w 0)) ->
exists x y,eval s l=Some(ValWord x) /\eval s r=Some(ValWord y) /\w2n x<w2n y.
Proof.
cbn[eval];destruct(eval s l)as[[[x]| |]|],(eval s r)as[[[y]| |]|];try discriminate.
cbn[word_cmp];rewrite word_lo_w2n;destruct(w2n x <? w2n y)eqn:H;[intro;apply N.ltb_lt in H;exists x,y;auto|discriminate].
Qed.
Ltac quote_bind run code_at args lookup child next :=
let pc:=fresh "pc" in let ls:=fresh "ls" in let rt:=fresh "rt" in let val:=fresh "val" in
let z:=fresh "z" in let u:=fresh "u" in let vs:=fresh "vs" in
destruct(returned_bind_state _ _ _ _ _ _ _ _ run)as(vs & pc & ls & rt & val & z & u & args & lookup & child & next & _);
let G:=fresh "Guest" in assert(G:code z=guest_table)by(rewrite(evaluate_code_invariant _ _ _ _ child);exact code_at);
lazymatch type of next with evaluate(_,?st)=_=>let mid:=fresh "mid" in set(mid:=st)in next;
change(code mid=guest_table)in G end;clear run;rename next into run.
Ltac quote_zero run := apply split_quote_guard in run;destruct run as[run|[?guard run]];
[injection run as <-;eexists _,(n2w 0);split;[reflexivity|vm_compute;reflexivity]|].
Theorem quote_one_size {F}(s t:state 64 F)rv:
code s=guest_table ->evaluate(function_body guestFn_extend_memory_cost1,s)=(Some(panSem.Return rv),t) ->small_expansion rv.
Proof.
intros C Run;unfold function_body in Run;cbn[guestFn_extend_memory_cost1 body]in Run.
Ltac step_quote H:=lazymatch type of H with evaluate(DecCall _ _ _ _ _,?s)=_=>let G:=fresh "G" in assert(G:code s=guest_table)by assumption;
let A:=fresh in let L:=fresh in let B:=fresh in let T:=fresh in quote_bind H G A L B T end.
step_quote Run;quote_zero Run.
step_quote Run;step_quote Run;step_quote Run;quote_zero Run.
destruct(returned_decl _ _ _ _ _ _ _ Run)as(curval & curout & Read & Tail & _);clear Run;rename Tail into Run.
lazymatch type of Run with evaluate(_,?st)=_=>let en:=fresh in set(en:=st)in Run;assert(code en=guest_table)by assumption end.
step_quote Run;step_quote Run;quote_zero Run.
lazymatch goal with H:eval ?st(Cmp NotLower ?x ?y)=_ |- _=>destruct(words_not_lower_skipped st x y H)as(before & after & Bef & Aft & Lt)end.
lazymatch type of Run with evaluate(_,?st)=_=>assert(CostCode:code st=guest_table)by assumption end.
quote_bind Run CostCode Args Look Cost Tail.
cbn[extra.OPT_MMAP]in Args;rewrite Aft in Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "memory_gas_cost")=Some([(strlit "size",One)],(function_body guestFn_memory_gas_cost,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite CostCode,Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Run with evaluate(_,?st)=_=>assert(CostCode2:code st=guest_table)by assumption end.
quote_bind Run CostCode2 Args2 Look2 Cost2 Tail2.
quote_zero Run.
lazymatch type of Cost with evaluate(_,?en)=(Some(panSem.Return ?ca),_)=>assert(Finite:ca<>ValWord gas_ceiling_word)by(
intro Same;subst ca;match goal with H:eval ?st(Cmp Equal _ _)=Some(ValWord(n2w 0)) |- _=>unfold st in H;cbn[eval set_var set_locals locals]in H;rewrite !FLOOKUP_UPDATE in H;cbn in H;try discriminate H;
match type of H with context[FLOOKUP(locals ?mid)_]=>unfold mid in H;cbn[set_var set_locals locals]in H;rewrite FLOOKUP_UPDATE in H;discriminate H end end);
pose proof(nonsaturated_memory_size en _ after _ CostCode eq_refl Cost Finite)as Bound end.
apply returned_expression in Run.
lazymatch type of Run with eval ?st _=_=>set(last:=st)in Run end.
assert(Bindings:eval last(Var Local(strlit "after"))=Some(ValWord after) /\ eval last(Var Local(strlit "before"))=Some(ValWord before)).
{ unfold last,mid6,mid5;cbn[eval set_var set_locals locals];rewrite !FLOOKUP_UPDATE;cbn[eval]in Aft,Bef;split;assumption. }
destruct Bindings as[Af Be].
lazymatch type of Run with eval _ (panLang.RStruct[?fee;?delta])=_=>remember fee as fe in Run;cbn[eval extra.OPT_MMAP]in Run;
cbn[eval]in Af,Be;rewrite Af,Be in Run;destruct(eval last fe)as[[[f]| |]|]eqn:FE;try discriminate Run;
try (subst fe;cbn[eval extra.OPT_MMAP]in FE;repeat match type of FE with context[FLOOKUP ?m ?k]=>destruct(FLOOKUP m k)as[[[?]| |]|]end;discriminate FE) end.
injection Run as <-;exists f,(after-before)%w;split;[reflexivity|rewrite word_sub_w2n by(apply WORD_LS;lia);lia].
Qed.
End Qzfb1.

Module Qzfb2.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import asm.
Import panLang.
Import panSem panProps.
Import Qzb Qzc Qz16 Qz1e Qz25 Qz73 Qz71 Qz76 Qz77.
Open Scope N_scope.

Import Parameters SourceSemantics.
Import Qz1c Qz74 Qz8a.
Import Qz8b Qz8d.

Import string.
Import mlstring.
Import Qzf Qzd Qza.
Import Ast.

Import Qz17 Qz11 Qz12 Qz14 Qz13 Qz75 Qz16.
Import Qz8e Qz8f Qz1f.
Import Qz90 Qz22 Qz8a.
Import Qz10f Qz99.
Import Qz110.
Import backend_common.
Import Qzfaf Qz128 Qzb0 Qz197.
Import Qzfb0 Qz423.
Import Qzfb1 Qz2c1 Qz9c Qz9d.
Definition combined_expansion (v:panSem.v 64):=exists fee delta:word 64,
v=panSem.RStruct[ValWord fee;ValWord delta] /\w2n delta<274877906944.


Lemma bind_single_quote {F}(s t:state 64 F)k sh es p rv:
code s=guest_table ->evaluate(DecCall k sh(strlit "extend_memory_cost1")es p,s)=(Some(panSem.Return rv),t) ->
exists f d (mid last:state 64 F),w2n d<137438953472 /\code mid=guest_table /\locals mid=locals s |+ (k,panSem.RStruct[ValWord f;ValWord d]) /\evaluate(p,mid)=(Some(panSem.Return rv),last).
Proof.
intros C Run;destruct(returned_bind_state _ _ _ _ _ _ _ _ Run)as(vs & pc & ls & rt & val & z & u & Args & Look & Body & Tail & _).
assert(Fn:FLOOKUP guest_table(strlit "extend_memory_cost1")=Some([(strlit "start",Comb[One;One;One;One]);(strlit "size",Comb[One;One;One;One])],(function_body guestFn_extend_memory_cost1,Comb[One;One])))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite C,Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Body with evaluate(_,?en)=_=>assert(Ce:code en=guest_table)by exact C end.
destruct(quote_one_size _ _ _ Ce Body)as(f & d & -> & Bound).
lazymatch type of Tail with evaluate(_,?mid)=_=>exists f,d,mid,u end;repeat split;try assumption.
change(code z=guest_table);rewrite(evaluate_code_invariant _ _ _ _ Body);exact C.
Qed.
Theorem quote_two_size {F}(s t:state 64 F) rv:code s=guest_table ->
evaluate(function_body guestFn_extend_memory_cost2,s)=(Some(panSem.Return rv),t) ->combined_expansion rv.
Proof.
intros C Run;destruct(bind_single_quote _ _ _ _ _ _ _ C Run)as(a & x & m & u & X & Cm & Lm & Tail).
assert(A:FLOOKUP(locals m)(strlit "a")=Some(panSem.RStruct[ValWord a;ValWord x]))by(rewrite Lm,FLOOKUP_UPDATE;reflexivity).
apply split_quote_guard in Tail as[Early|(_ & Tail)].
{ change(FLOOKUP(locals m)(strlit "a")=Some rv)in Early;rewrite A in Early;injection Early as <-;exists a,x;split;[reflexivity|lia]. }
destruct(returned_decl _ _ _ _ _ _ _ Tail)as(saved & q & Read & B & _).
lazymatch type of B with evaluate(Seq ?store _,?en)=_=>set(entry:=en)in B;destruct(returning_sequence store _ _ _ _ eq_refl B)as(v & First & After)end.
assert(Cv:code v=guest_table)by(rewrite(evaluate_code_invariant _ _ _ _ First);exact Cm).
destruct(bind_single_quote _ _ _ _ _ _ _ Cv After)as(b & y & m2 & u2 & Y & Cm2 & Lm2 & Rest).
lazymatch type of Rest with evaluate(Seq ?store _,_)=_=>destruct(returning_sequence store _ _ _ _ eq_refl Rest)as(fin & Second & Last)end.
pose proof(proj1(store_keeps_bindings _ _ _ _ First))as Lv.
pose proof(proj1(store_keeps_bindings _ _ _ _ Second))as Lf.
assert(Pairs:FLOOKUP(locals fin)(strlit "a")=Some(panSem.RStruct[ValWord a;ValWord x]) /\FLOOKUP(locals fin)(strlit "b")=Some(panSem.RStruct[ValWord b;ValWord y])).
{ rewrite Lf,Lm2,Lv;unfold entry;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto. }
destruct Pairs as[Af Bf];apply split_quote_guard in Last as[Early|(_ & Last)].
{ change(FLOOKUP(locals fin)(strlit "b")=Some rv)in Early;rewrite Bf in Early;injection Early as <-;exists b,y;split;[reflexivity|lia]. }
apply returned_expression in Last;cbn[eval extra.OPT_MMAP]in Last;rewrite Af,Bf in Last.
change(Some(panSem.RStruct[ValWord(a+(b+n2w 0))%w;ValWord(x+(y+n2w 0))%w])=Some rv)in Last.
rewrite !(proj1 WORD_ADD_0) in Last;injection Last as <-;exists(a+b)%w,(x+y)%w;split;[reflexivity|].
unfold word_add;rewrite w2n_n2w,N.mod_small;[lia|change(dimword 64)with 18446744073709551616;lia].
Qed.
End Qzfb2.

Module Qzfb3.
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
Import Qz6f Qzeb Qzd Qzf Qz4cf Qz4d4 Qzc4 Qz11.
Open Scope N_scope.
Import Qzb Qz1e Qz12c Qz12b Qz190 Qz136 Qz352 Qz960 Qz4ff.
Import Qz423 Qz1ba Qz9d Qz9c Qzb4 Qz22 Qz8e.
Import Qz972 Qz277 Qz27c Qz99 Qzc7 Qz1d0 Qza8 Qz278.
Import Qz982 Qze06 Qz27b Qz1d1 Qz24e Qz2e3 Qza1 Qza2 Qz4fe Qz2ce Qz36b Qz1db Qz209 Qzb0 Qz250 Qz34d Qz311 Qze07 Qz1e2.
Import Qze08.
Import alignment.
Import Qze09 Qzdac Qzdab Qz1dd Qz2ef Qz1e3 Qzaf Qz769 Qzda6 Qz191 Qz26 Qz96 Qz2d2 Qz4ae Qz2d0 Qze06 Qz15 Qz377 Qz1d0.
Import SourceSemantics Parameters.
Import Qze0a Qze05.
Import Qz4f7 Qze0c Qzddc Qzdd4 Qz1a0 Qz4f8.
Import Qz258 Qz18e Qzf0c Qzecf Qzf0e Qzdff Qze0d Qzf14 Qzf64 Qzf65 Qzf33 Qzf11 Qzf1f Qzddd Qzf67 Qz257 ProtectedGlobal Qza12 Qza0c Qza0f Qze32.
Import Qzf74 Qzf38 Qzf73 Qzf77 Qz2d4.
Import Qzf78 Qzda3.
Import Qzf76 Qzf75 Qzf57.
Import Qzf7b.
Import Qza0 Qza1.
Import Qzf7f Qz986 Qz490.
Import Qzf7d Qzf69 Qz279 Qz1d1 Qz24e Qzf7a.
Import Qzf80 Qz2da Qzf81 Qzf83 Qz30f Qz489.
Import Qzf85 Qzf9d.
Import Qzf9e Qzfa9.
Import Qzfac Qzfaa.
Import Qzfae.

Import Qz509 Qz795 Qz248 Qzfb2 Qz423 Qz459.
Definition expansion_mark(p:prog 64):=match p with Seq(If(Cmp Equal(Var Local k)_) _ _) _=>bool_decide(k=strlit "expand_by")|_=>false end.
Definition quote_helpers:=Eval vm_compute in List.filter(fun f=>negb(bool_decide(f=strlit "extend_memory")))
(grow_preparation 15 (source_callees(setup_prefix 244)++source_callees(setup_prefix 250))).
Definition quote_helper:=member_name quote_helpers.
Lemma quote_helpers_closed:forallb(excluded_entry expansion_mark quote_helper)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma expansion_entry_unique {F}(s t:state 64 F):code s=guest_table ->reached expand_body s expand_body t ->s=t.
Proof.
intros C R;destruct(reach_first _ _ _ _ R)as[(_ & ->)|(p & st & Step & More)];[reflexivity|].
assert(Cst:code st=guest_table)by exact(child_code _ _ _ _ C Step).
rewrite expansion_split in Step;inversion Step;subst;exfalso;
lazymatch type of More with reached ?p ?v _ _=>assert(Safe:excludes_site expansion_mark quote_helper p=true)by(vm_compute;reflexivity);
pose proof(excluded_reach expansion_mark quote_helper quote_helpers_closed p v expand_body t Cst Safe More)as Bad;discriminate Bad end.
Qed.
Definition quote_key:=strlit "x".
Definition quote_arg:=RField 1(Var Local quote_key):exp 64.
Definition tracks_quote {F}(active:bool)(s:state 64 F):=active=true ->
exists fee d,FLOOKUP(locals s)quote_key=Some(panSem.RStruct[ValWord fee;ValWord d]) /\w2n d<274877906944.
Fixpoint quote_path(active:bool)(p:prog 64):bool:=
if excludes_site expansion_mark quote_helper p then true else negb(expansion_mark p) &&
match p with
|Seq a b=>framed quote_key a && quote_path active a && quote_path active b
|If _ a b=>quote_path active a &&quote_path active b
|Dec k _ _ b=>negb(bool_decide(k=quote_key)) &&quote_path active b
|DecCall k _ f _ b=>quote_helper f &&
(if bool_decide(k=quote_key) then bool_decide(f=strlit "extend_memory_cost2") &&quote_path true b else quote_path active b)
|panLang.Call(Some(None,None)) f [RField i(Var Local k)]=>active &&bool_decide(f=strlit "extend_memory") &&(i=?1) &&bool_decide(k=quote_key)
|_=>false end.
Example handler_quote_sites:quote_path false(setup_prefix 244)=true /\quote_path false(setup_prefix 250)=true.
Proof. vm_compute;split;reflexivity. Qed.
End Qzfb3.

Module Qzfb4.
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
Import Qz6f Qzeb Qzd Qzf Qz4cf Qz4d4 Qzc4 Qz11.
Open Scope N_scope.
Import Qzb Qz1e Qz12c Qz12b Qz190 Qz136 Qz352 Qz960 Qz4ff.
Import Qz423 Qz1ba Qz9d Qz9c Qzb4 Qz22 Qz8e.
Import Qz972 Qz277 Qz27c Qz99 Qzc7 Qz1d0 Qza8 Qz278.
Import Qz982 Qze06 Qz27b Qz1d1 Qz24e Qz2e3 Qza1 Qza2 Qz4fe Qz2ce Qz36b Qz1db Qz209 Qzb0 Qz250 Qz34d Qz311 Qze07 Qz1e2.
Import Qze08.
Import alignment.
Import Qze09 Qzdac Qzdab Qz1dd Qz2ef Qz1e3 Qzaf Qz769 Qzda6 Qz191 Qz26 Qz96 Qz2d2 Qz4ae Qz2d0 Qze06 Qz15 Qz377 Qz1d0.
Import SourceSemantics Parameters.
Import Qze0a Qze05.
Import Qz4f7 Qze0c Qzddc Qzdd4 Qz1a0 Qz4f8.
Import Qz258 Qz18e Qzf0c Qzecf Qzf0e Qzdff Qze0d Qzf14 Qzf64 Qzf65 Qzf33 Qzf11 Qzf1f Qzddd Qzf67 Qz257 ProtectedGlobal Qza12 Qza0c Qza0f Qze32.
Import Qzf74 Qzf38 Qzf73 Qzf77 Qz2d4.
Import Qzf78 Qzda3.
Import Qzf76 Qzf75 Qzf57.
Import Qzf7b.
Import Qza0 Qza1.
Import Qzf7f Qz986 Qz490.
Import Qzf7d Qzf69 Qz279 Qz1d1 Qz24e Qzf7a.
Import Qzf80 Qz2da Qzf81 Qzf83 Qz30f Qz489.
Import Qzf85 Qzf9d.
Import Qzf9e Qzfa9.
Import Qzfac Qzfaa.
Import Qzfae.

Import Qz509 Qz795 Qz248 Qz423 Qz459.
Import Qzfb3 Qzfb2 Qzf9c.
Definition bounded_request {F}(s:state 64 F):=exists d,has_word s(strlit "expand_by")d /\w2n d<274877906944.
Lemma track_from_lookup {F}active(s t:state 64 F):
FLOOKUP(locals t)quote_key=FLOOKUP(locals s)quote_key ->tracks_quote active s ->tracks_quote active t.
Proof. intros E H On;destruct(H On)as(f & d & Pair & Bound);exists f,d;split;[now rewrite E|exact Bound]. Qed.
Lemma quote_bind_track {F}(s u:state 64 F) args b ls rt rv:
code s=guest_table ->Qz1d0.entry_call s(strlit "extend_memory_cost2")args b ls rt ->
evaluate(b,set_locals ls(dec_clock s))=(Some(panSem.Return rv),u) ->
tracks_quote true(set_var quote_key rv(set_locals(locals s)u)).
Proof.
intros C (vs & _ & L & _) Run _.
assert(Fn:FLOOKUP guest_table(strlit "extend_memory_cost2")=Some([(strlit "s1",Comb[One;One;One;One]);(strlit "n1",Comb[One;One;One;One]);(strlit "s2",Comb[One;One;One;One]);(strlit "n2",Comb[One;One;One;One])],(function_body guestFn_extend_memory_cost2,Comb[One;One])))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite C,Fn in L;destruct(_ && _)%bool in L;[injection L as <- _ _|discriminate L].
destruct(quote_two_size (set_locals ls(dec_clock s)) u _ C Run)as(f & d & -> & Bound);exists f,d;split;[cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity|exact Bound].
Qed.
Lemma projected_request {F}(s t:state 64 F)b ls rt:code s=guest_table ->tracks_quote true s ->
Qz1d0.entry_call s(strlit "extend_memory")[quote_arg]b ls rt ->
reached b(set_locals ls(dec_clock s))expand_body t ->bounded_request t.
Proof.
intros C T (vs & Args & L & _) At;destruct(T eq_refl)as(f & d & P & Bound).
cbn[quote_arg extra.OPT_MMAP eval]in Args;rewrite P in Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "extend_memory")=Some([(strlit "expand_by",One)],(expand_body,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite C,Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of At with reached _ ?en _ _=>rewrite <-(expansion_entry_unique en t C At)end;exists d;split;[reflexivity|exact Bound].
Qed.
Local Opaque expansion_mark excludes_site expand_body.
Theorem quote_path_sound {F} p:forall active,quote_path active p=true ->forall(s t:state 64 F),
code s=guest_table ->tracks_quote active s ->reached p s expand_body t ->bounded_request t.
Proof.
induction p;intros active Check start0 t C Track At;
cbn[quote_path]in Check;
match type of Check with context[excludes_site _ _ ?p]=>destruct(excludes_site expansion_mark quote_helper p)eqn:Free end;
try solve[exfalso;pose proof(excluded_reach _ _ quote_helpers_closed _ _ _ _ C Free At)as Bad;assert(Mark:expansion_mark expand_body=true)by reflexivity;congruence;discriminate];
rewrite andb_true_iff in Check;destruct Check as[Unmarked Check];try discriminate Check;
apply Bool.negb_true_iff in Unmarked;
destruct(reach_first _ _ _ _ At)as[(Eq & _)|(q & u & Step & More)];
try solve[subst;assert(Mark:expansion_mark expand_body=true)by reflexivity;congruence];
assert(Cu:code u=guest_table)by exact(child_code _ _ _ _ C Step);
repeat rewrite andb_true_iff in Check.
- destruct Check as[Dif Ok];apply distinct_operand in Dif;inversion Step;subst;eapply IHp;[exact Ok|exact Cu| |exact More].
apply(track_from_lookup active start0);[cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence|exact Track].
- destruct Check as[[Frame L] R];inversion Step;subst.
+ eapply IHp1;eassumption.
+ eapply IHp2;[exact R|exact Cu| |exact More]. apply(track_from_lookup active start0);[eapply framed_sound;[exact Frame|eassumption|exact Logic.I]|exact Track].
- destruct Check as[L R];inversion Step;subst;match type of More with reached(if ?g then _ else _)_ _ _=>destruct g end;[eapply IHp1|eapply IHp2];eassumption.
- destruct o as[[dst handler]|];try discriminate Check;destruct dst,handler;try discriminate Check.
repeat match type of Check with context[match ?x with _=>_ end]=>destruct x end;try discriminate Check.
repeat rewrite andb_true_iff in Check;destruct Check as[[[On Fn] Id] K];apply bool_decide_spec in Fn,K;apply N.eqb_eq in Id;subst;inversion Step;subst;eapply(projected_request start0 t);[exact C|exact Track|eassumption|exact More].
- destruct Check as[Allowed Rest];inversion Step;subst.
+ match goal with E:Qz1d0.entry_call _ _ _ _ _ _ |- _=>pose proof(excluded_body _ _ quote_helpers_closed _ _ _ _ _ _ C E Allowed)as Clean end.
exfalso;pose proof(excluded_reach _ _ quote_helpers_closed _ _ _ _ Cu Clean More)as Bad;assert(Mark:expansion_mark expand_body=true)by reflexivity;congruence;discriminate.
+ destruct(bool_decide(_=quote_key))eqn:Key in Rest.
* apply bool_decide_spec in Key;subst;apply andb_true_iff in Rest as[Fn Ok];apply bool_decide_spec in Fn;subst;eapply IHp;[exact Ok|exact Cu| |exact More];eapply quote_bind_track;eassumption.
* eapply IHp;[exact Rest|exact Cu| |exact More]. apply(track_from_lookup active start0);[cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[E|E];[subst;discriminate Key|reflexivity]|exact Track].
Qed.

Corollary handler_request_bound {F}op(s t:state 64 F):(op=244 \/op=250) ->code s=guest_table ->
reached(setup_prefix op)s expand_body t ->bounded_request t.
Proof. intros[->| ->] C R;[eapply(quote_path_sound _ false(proj1 handler_quote_sites))|eapply(quote_path_sound _ false(proj2 handler_quote_sites))];[exact C|intros Bad;discriminate Bad|exact R|exact C|intros Bad;discriminate Bad|exact R]. Qed.
End Qzfb4.

Module Qzfb5.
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
Import Qz6f Qzeb Qzd Qzf Qz4cf Qz4d4 Qzc4 Qz11.
Open Scope N_scope.
Import Qzb Qz1e Qz12c Qz12b Qz190 Qz136 Qz352 Qz960 Qz4ff.
Import Qz423 Qz1ba Qz9d Qz9c Qzb4 Qz22 Qz8e.
Import Qz972 Qz277 Qz27c Qz99 Qzc7 Qz1d0 Qza8 Qz278.
Import Qz982 Qze06 Qz27b Qz1d1 Qz24e Qz2e3 Qza1 Qza2 Qz4fe Qz2ce Qz36b Qz1db Qz209 Qzb0 Qz250 Qz34d Qz311 Qze07 Qz1e2.
Import Qze08.
Import alignment.
Import Qze09 Qzdac Qzdab Qz1dd Qz2ef Qz1e3 Qzaf Qz769 Qzda6 Qz191 Qz26 Qz96 Qz2d2 Qz4ae Qz2d0 Qze06 Qz15 Qz377 Qz1d0.
Import SourceSemantics Parameters.
Import Qze0a Qze05.
Import Qz4f7 Qze0c Qzddc Qzdd4 Qz1a0 Qz4f8.
Import Qz258 Qz18e Qzf0c Qzecf Qzf0e Qzdff Qze0d Qzf14 Qzf64 Qzf65 Qzf33 Qzf11 Qzf1f Qzddd Qzf67 Qz257 ProtectedGlobal Qza12 Qza0c Qza0f Qze32.
Import Qzf74 Qzf38 Qzf73 Qzf77 Qz2d4.
Import Qzf78 Qzda3.
Import Qzf76 Qzf75 Qzf57.
Import Qzf7b.
Import Qza0 Qza1.
Import Qzf7f Qz986 Qz490.
Import Qzf7d Qzf69 Qz279 Qz1d1 Qz24e Qzf7a.
Import Qzf80 Qz2da Qzf81 Qzf83 Qz30f Qz489.
Import Qzf85 Qzf9d.
Import Qzf9e Qzfa9.
Import Qzfac Qzfaa.
Import Qzfae.

Import Qz509 Qz795 Qz248 Qz423 Qz459.
Import Qzfb3 Qzfb2 Qzf9c.
Import Qzfb4 Qzfb1.
Import alist.
Import Qzefa Qzef6 Qzf09 Qz958 Qz956 Qz1d0 Qz255 Qz96 Qzef9.
(* (a) Frame-field exclusion. Outside extend_memory and extend_memory_cost2 no store at a syntactic
   ev+k site touches the frame-memory fields [ev+24, ev+48) (EV_MEM, EV_MEM_LEN, EV_MEM_CAP): every
   such store's word range lies below ev+24 or at/above ev+48. Checked over the whole guest table,
   with soundness along every reach that does not enter the two expansion functions. *)
Definition fits_field(k:word 64)(n:N):bool:=(w2n k+8*n<=?24)||((48<=?w2n k)&&(w2n k+8*n<=?280)).
Definition dest_site(v:exp 64):bool:=match v with RField i(Var Local x)=>(i=?0)&&bool_decide(x=strlit "dest") |_=>false end.
Definition field_mark(p:prog 64):bool:=match p with
|panLang.Store dst v=>match ev_offset dst with Some k=>negb(if dest_site v then fits_field k 1 else
match full_bound v with Some n=>fits_field k n |None=>false end) |None=>false end
|StoreByte dst _=>match ev_offset dst with Some k=>negb((w2n k+8<=?24)||((48<=?w2n k)&&(w2n k+8<=?280))) |None=>false end
|_=>false end.
Definition dest_good(x:varname)(sh:shape):bool:=if bool_decide(x=strlit "dest") then match sh with Comb[One;One;One;One]=>true|_=>false end else true.












Local Opaque guest_table.






(* Address side: a word range [ev+k, ev+k+8n) with fits_field k n misses each frame-memory field cell. *)


Lemma one_flatten(x:v 64):shape_of x=One ->length(flatten x)=1%nat.
Proof. destruct x;cbn;intro H;try reflexivity;discriminate H. Qed.


(* (a) Every reached store at a syntactic ev+k site outside the two expansion functions misses the
   frame-memory field cells ev+24, ev+32, ev+40 (indeed every word of [ev+24, ev+48)). *)
End Qzfb5.

Module Qzfb6.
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
Import SourceSemantics Parameters.
Import Qzd Qzf Qzb Qz1e Qz96 Qz12c Qz327 Qz136 Qz18e Qz2d0 Qz955 Qz255 Qz956.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qzeff.
(* Frame-memory invariant along the frame stack. Every suspended parent's [ev+24]=mem, [ev+32]=len,
   [ev+40]=cap satisfy mem+cap <= m56 (the child_mem_mark saved at [rec+56]) and len <= cap. The
   parent's cells lie at or above ev+280 of the running frame, so they are protected cells and the
   predicate is kept by every step that keeps marked_cells. *)
Definition frame_fmi {F}(s:state 64 F)(ev fp:word 64):=exists mem len cap:word 64,
gas_cell s ev 24=panSem.Word mem /\gas_cell s ev 32=panSem.Word len /\gas_cell s ev 40=panSem.Word cap /\
w2n mem+w2n cap<=w2n fp /\w2n len<=w2n cap.
Inductive chain_fmi {F}(s:state 64 F)(base:word 64):word 64->word 64->Prop:=
| fmi_base ev:chain_fmi s base base ev
| fmi_link rec ev parent prev m56:w2n rec+104<=w2n ev ->frame_record ev ->w2n ev+280<=w2n prev ->
w2n prev+104<=w2n parent ->frame_record parent ->
gas_cell s rec 0=panSem.Word parent ->gas_cell s rec 8=panSem.Word prev ->gas_cell s rec 56=panSem.Word m56 ->
frame_fmi s parent m56 ->chain_fmi s base prev parent ->chain_fmi s base rec ev.


Lemma chain_fmi_keep {F}(s t:state 64 F) base rec ev:chain_fmi s base rec ev ->
(forall a,marked_cells rec ev a ->memory t a=memory s a) ->chain_fmi t base rec ev.
Proof.
intros Ch;induction Ch as[ev|rec ev parent prev m56 B R G1 G2 Rp P V M Fm Tail IH];intros Keep;[constructor|].
destruct(frame_record_room ev R)as(Hi & _);destruct(frame_record_room parent Rp)as(Hp & _).
assert(Cell:forall k,k<=16 \/(48<=k /\k<=56) ->gas_cell t rec k=gas_cell s rec k).
{ intros k Kk;unfold gas_cell;apply Keep;unfold marked_cells,stack_cells;rewrite(cell_offset rec ev k R B ltac:(lia));lia. }
assert(Par:forall k,k<=40 ->gas_cell t parent k=gas_cell s parent k).
{ intros k Kk;unfold gas_cell;apply Keep;left;right;rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;change scratchEnd with 2965299200 in Hp;lia);lia. }
apply(fmi_link t base rec ev parent prev m56 B R G1 G2 Rp);try(rewrite Cell by lia;assumption).
- destruct Fm as(mem & len & cap & M24 & M32 & M40 & L1 & L2);exists mem,len,cap;rewrite !Par by lia;repeat split;assumption.
- apply IH;intros a A;apply Keep;left;right.
destruct A as[[In|Far]|In];change scratchEnd with 2965299200 in *;lia.
Qed.
(* At a pop (rec<>base) the link supplies the parent's frame-memory invariant against the saved mark. *)
Lemma chain_fmi_pop {F}(s:state 64 F) base rec ev parent prev m56:chain_fmi s base rec ev ->rec<>base ->
gas_cell s rec 0=panSem.Word parent ->gas_cell s rec 8=panSem.Word prev ->gas_cell s rec 56=panSem.Word m56 ->
frame_fmi s parent m56 /\chain_fmi s base prev parent.
Proof.
intros Ch Nb P V M;destruct Ch as[|rec ev parent' prev' m56' _ _ _ _ _ P' V' M' Fm Tail];[congruence|].
rewrite P in P';rewrite V in V';rewrite M in M';injection P' as <-;injection V' as <-;injection M' as <-;exact(conj Fm Tail).
Qed.
(* At a push the parent's invariant against the current frame_mem_ptr, saved as the new record's m56,
   extends the chain. *)
End Qzfb6.

Module Qzfb7.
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
Import SourceSemantics Parameters.
Import Qzd Qzf Qzb Qz1e Qz96 Qz12c Qz327 Qz136 Qz18e Qz2d0 Qz955 Qz255 Qz956.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qzeff Qzfb6.
(* Push and pop transfers of the frame-memory invariant along the frame stack. top_fmi is the running
   frame's invariant against the current arena pointers; chain_fmi (ChainFmi) carries each suspended
   parent's invariant against the child_mem_mark saved in its child's record. The memory premises are
   exactly the cells that must survive start_child / finish_child. *)
Definition top_fmi {F}(s:state 64 F)(ev:word 64):=exists fp sp,
FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) /\FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) /\
frame_fmi s ev fp /\w2n fp<=w2n sp.
Definition field_cell(ev a:word 64):=a=(ev+n2w 24)%w \/a=(ev+n2w 32)%w \/a=(ev+n2w 40)%w.
Lemma frame_fmi_keep {F}(s t:state 64 F) ev fp fp':frame_fmi s ev fp ->(forall a,field_cell ev a ->memory t a=memory s a) ->
w2n fp<=w2n fp' ->frame_fmi t ev fp'.
Proof.
intros(mem & len & cap & M24 & M32 & M40 & L1 & L2)Keep Le;exists mem,len,cap;unfold gas_cell in *.
rewrite !Keep by(unfold field_cell;tauto);repeat split;try assumption;lia.
Qed.
(* A step that keeps the running frame's fields, does not lower frame_mem_ptr and keeps it below
   scratch_ptr keeps top_fmi (allocation-only steps, scratch pushes within scratch_order). *)


(* Pop (finish_child). The popped record rec links to (parent, prev) with saved marks m48 >= m56.
   If finish_child keeps the parent's field cells and the cells protected for (prev,parent), and leaves
   frame_mem_ptr = m56 and scratch_ptr = m48, the parent is the running frame with its invariant
   back and the rest of the chain intact. *)
Theorem pop_transfer {F}(s t:state 64 F) base rec ev parent prev kind m48 m56:
chain_fmi s base rec ev ->rec<>base ->
gas_cell s rec 0=panSem.Word parent ->gas_cell s rec 8=panSem.Word prev ->gas_cell s rec 16=panSem.Word kind ->
gas_cell s rec 48=panSem.Word m48 ->gas_cell s rec 56=panSem.Word m56 ->w2n m56<=w2n m48 ->
(forall a,field_cell parent a ->memory t a=memory s a) ->(forall a,marked_cells prev parent a ->memory t a=memory s a) ->
FLOOKUP(globals t)(strlit "frame_mem_ptr")=Some(ValWord m56) ->FLOOKUP(globals t)(strlit "scratch_ptr")=Some(ValWord m48) ->
top_fmi t parent /\chain_fmi t base prev parent.
Proof.
intros Ch Nb P V _ _ M Ord KeepF KeepM Fp Sp.
destruct(chain_fmi_pop s base rec ev parent prev m56 Ch Nb P V M)as(Fm & Tail).
split;[exists m56,m48;repeat split;try assumption;exact(frame_fmi_keep s t parent m56 m56 Fm KeepF(N.le_refl _))|].
exact(chain_fmi_keep s t base prev parent Tail KeepM).
Qed.
(* Pop from marked_chain directly: the link's saved marks satisfy m56 <= m48. *)


(* Push (start_child after frame_new). Before: ev runs with top_fmi at frame_mem_ptr = fp, which becomes
   child_mem_mark. After: the new record crec links (ev, rec) with [crec+56] = fp, the child frame
   satisfies frame_new's invariant, and the old frame's fields and protected cells survive. *)


(* frame_new's output cells give the child's frame_fmi against any frame_mem_ptr >= entry+1024. *)
End Qzfb7.

Module Qzfb8.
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
Import Qzd Qzf Qzb Qz99 Qzc4 Qzb0 Qz135 Qzc7 Qz1d6 Qz128 Qzd9 Qz166 Qz171 Qz12c Qzfa.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1d7.
Import Qz98 Qz8e.
Import Qz3eb Qz258 Qz1d8 Qz2d4 Qz1e Qz4f8 Qz789 Qz18e Qz2e6 Qz257 Qz37d Qza1.
Import Qz1d0 Qz1dd Qz255 Qz954 Qz9c5 Qzef5.
Import Qz1e3 Qz256 Qz136 Qz955 Qz956 Qz957 Qz958 Qzef9 Qzefa Qzefb Qzefc Qzefe Qz788 Qz869 Qz2d0 Qz468 Qz466 Qz30a Qz259 Qz46c Qz248 Qzeff Qzf00 Qzf03 Qzf04 Qz2d2.
Import Parameters.
Import alignment.
(* frame_open on a marked stack: the new record carries the link to the old top, and the old
   marked chain survives because frame_open writes only below the scratch pointer. *)
Lemma marked_push {F}(s t:state 64 F) base oev ocont rec0 ev0 kind msg fp sp len gas bank ret:
mapped s ->marked_placement s base oev ocont rec0 ev0 ->has_word s(strlit "kind")kind ->has_word s(strlit "msg")msg ->
FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) ->FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) ->
scratchStart<=w2n fp ->w2n fp<=w2n sp ->w2n sp<=w2n rec0 ->(w2n msg+176<=w2n fp \/w2n sp<=w2n msg) ->w2n msg+176<=dimword 64 ->
gas_cell s msg 120=panSem.Word len ->w2n len+63<dimword 64 ->gas_cell s msg 40=panSem.Word gas ->gas_cell s msg 48=panSem.Word bank ->
empty_word s ->evaluate(function_body guestFn_frame_open,s)=(Some(panSem.Return ret),t) ->
exists(child rec:word 64),ret=ValWord child /\w2n child+280<=w2n sp /\w2n rec+104<=w2n child /\frame_record child /\
FLOOKUP(globals t)(strlit "ev")=Some(ValWord child) /\FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord rec) /\
gas_cell t rec 0=panSem.Word ev0 /\gas_cell t rec 8=panSem.Word rec0 /\gas_cell t rec 16=panSem.Word kind /\
marked_chain t base rec0 ev0 /\gas_cell t base 0=panSem.Word oev /\gas_cell t base 8=panSem.Word ocont.
Proof.
intros M Placed K Msg Fp Sp Low Order Floor Place Room Len Fit Gas Bank Empty Run.
pose proof Placed as(Ev & Cc & Chain & O0 & O8).
pose proof(marked_framed s base rec0 ev0 Chain)as Fc.
destruct(framed_top s base rec0 ev0 Fc)as(B0 & R0);destruct(frame_record_room ev0 R0)as(Hi0 & _).
destruct(frame_open_push_effect s t ev0 rec0 kind msg fp sp len gas bank ret M Ev Cc K Msg Fp Sp Low Order ltac:(lia)
Place Room Len Fit Gas Bank Empty Run)as(child & rec & -> & Record & Gap & Below & Evt & Rt & L0 & L8 & L16 & Keep).
assert(Kept:forall a,marked_cells rec0 ev0 a ->memory t a=memory s a)by(intros a C;apply Keep;unfold marked_cells,stack_cells in C;lia).
assert(Base:forall k,k<=16 ->gas_cell t base k=gas_cell s base k).
{ intros k Kk;unfold gas_cell;apply Keep;destruct(framed_base_above s base rec0 ev0 Fc)as[<-|Far].
- rewrite(cell_offset rec0 ev0 k R0 B0 ltac:(lia));lia.
- rewrite(base_offset s base rec0 ev0 k Fc ltac:(lia));lia. }
exists child,rec;refine(conj eq_refl (conj Gap (conj Below (conj Record (conj Evt (conj Rt (conj L0 (conj L8 (conj L16 (conj _ (conj _ _))))))))))).
- exact(marked_keep s t base rec0 ev0 Chain Kept).
- rewrite Base by lia;exact O0.
- rewrite Base by lia;exact O8.
Qed.
Example frame_start_fragment:
frame_neutral(function_body guestFn_frame_start)=true /\decls_good size_good(function_body guestFn_frame_start)=true /\
excludes_site mark_store neutral(function_body guestFn_frame_start)=true /\excludes_site mark_store neutral child_prelude=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Import Qz4ae.
(* The prelude keeps frame_mem_ptr: none of its callees allocates or releases frame memory. *)
Definition fp_writers:list funname:=map strlit["frame_mem_alloc";"frame_mem_release";"mem_init"].
Definition fp_tainted:list funname:=map strlit
["mem_init"; "frame_mem_alloc"; "frame_mem_release"; "extend_memory"; "charge_with_memory"; "frame_new";
"op_keccak"; "op_mstore"; "op_mstore8"; "op_mload"; "op_mcopy"; "op_log"; "copy_from_buffer";
"op_calldatacopy"; "op_codecopy"; "op_extcodecopy"; "op_returndatacopy"; "op_return"; "op_revert";
"op_dispatch"; "frame_open"; "finish_child"; "run_frames"; "start_child"; "process_message";
"process_create_message"; "generic_create"; "op_create"; "op_create2"; "generic_call"; "op_call";
"op_callcode"; "op_delegatecall"; "op_staticcall"; "process_message_call";
"process_unchecked_system_transaction"; "process_checked_system_transaction"; "process_transaction";
"process_general_purpose_requests"; "execute_block"; "run_attempt"; "attempt_l1"; "attempt_l2"; "attempt_l3";
"attempt_l4"; "attempt_l5"; "attempt_l6"; "attempt_l7"; "verify_stateless_new_payload"; "main"].
Definition fp_allow(f:funname):bool:=neutral f && negb(existsb(fun g=>bool_decide(g=f))fp_tainted).
Example fp_closed:List.forallb(Qz257.entry_ok(strlit "frame_mem_ptr")fp_allow)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Example prelude_keeps_fp:keeps_key(strlit "frame_mem_ptr")fp_allow child_prelude=true.
Proof. vm_compute;reflexivity. Qed.
(* start_child on the marked stack. The marks it stores at +48/+56 are the parent's arena marks
   child_mark and child_mem_mark, bounded by the parent's record. *)
Import Qzf02 Qzf03.
(* Fragment-local residuals: a residual of the whole root gives one for each reached fragment. *)


Example frame_start_sp:excludes_site sp_unsafe neutral(function_body guestFn_frame_start)=true /\check_live false(function_body guestFn_frame_start)=true.
Proof. vm_compute;split;reflexivity. Qed.
Lemma frame_start_direct:directly_safe(function_body guestFn_frame_start).
Proof. intros k In;cbn [arena_fields List.map List.In] in In;destruct In as[<-|[<-|[<-|[]]]];vm_compute;reflexivity. Qed.
Theorem marked_start_child_R {F}(Rr:prog 64->state 64 F->Prop)(Cl:reach_closed Rr fs_ok) root(start s t:state 64 F) msg kind ret base oev ocont rec0 ev0 m48 m56:
code start=guest_table ->checked_writes root=true ->decls_good size_good root=true ->good_locals size_good start ->
empty_shaped start ->(forall p w,Rr p w ->reached root start p w) ->Rr(function_body guestFn_start_child)s ->
mapped s ->has_word s(strlit "cm")msg ->has_word s(strlit "kind")kind ->kind<>n2w 0 ->empty_word s ->
scalar_locals s resume_args ->has_word s(strlit "child_mark")m48 ->has_word s(strlit "child_mem_mark")m56 ->
w2n m56<=w2n m48 ->w2n m48<=w2n rec0 ->scratchStart<=w2n m56 ->
marked_placement s base oev ocont rec0 ev0 ->scratch_order(w2n rec0)(globals s) ->
(forall p w rec,Rr p w ->frame_neutral p=true ->excludes_site sp_unsafe neutral p=true ->check_live false p=true ->directly_safe p ->
FLOOKUP(globals w)(strlit "cur_cont")=Some(ValWord rec) ->scratch_order(w2n rec)(globals w) ->residual_marked p w) ->
FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord m56) ->FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord msg) ->
w2n m56<=w2n msg ->w2n msg+176<=w2n m48 ->
evaluate(function_body guestFn_start_child,s)=(Some(panSem.Return ret),t) ->
exists(child rec:word 64),w2n child+280<=w2n rec0 /\marked_placement t base oev ocont rec child /\scratch_order(w2n rec)(globals t).
Proof.
intros C0 Qr Dr Gs Es Sub R0 Map Cm Kind Nz Ew Sc M48 M56 L1 L2 L3 Placed Order ResF FpS SpS Lmv Lmc E;pose proof(proj1 Map) as C;pose proof(Sub _ _ R0)as R.
destruct start_child_fragments as(Fp & Dp & Xp & Lp & Fa & Da & Xa & La).
destruct frame_start_fragment as(Fs & Ds & Xs & Xmp).
assert(GlR:forall p w,reached root start p w ->good_locals size_good w)
by(intros p w P;exact(proj1(reached_good_locals size_good guest_sizes_good root start p w C0 Dr Gs P))).
assert(EsR:forall p w,reached root start p w ->empty_shaped w).
{ intros p w P;destruct Es as(x & Gx & Sx);destruct(reached_global_shape root start p w _ _ P Gx)as(y & Gy & Sy);exists y;split;[exact Gy|congruence]. }
destruct(returned_decl _ _ _ _ _ _ _ E) as(v & endst & [= <-] & Body & ->).
lazymatch type of Body with evaluate(_,?st)=_=>set (s0:=st) in Body end.
destruct(seq_return_after child_prelude _ s0 endst ret
(fun a b x Bad=>falls_through_sound child_prelude eq_refl a b _ Bad) Body) as(u & Prefix & Guard).
assert(Keep_u:forall key,List.In key(strlit "cm"::strlit "kind"::resume_args) ->FLOOKUP(locals u)key=FLOOKUP(locals s)key).
{ intros key In;cbn [resume_args List.map List.In] in In.
destruct In as[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]]];match goal with |-context[FLOOKUP(locals u)?key]=>rewrite(framed_sound key child_prelude eq_refl _ _ _ Prefix Logic.I) end;
unfold s0;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity. }
assert(U:has_word u(strlit "cm")msg /\has_word u(strlit "kind")kind).
{ split;unfold has_word;rewrite Keep_u by(cbn;auto);assumption. }
destruct(after_raise_guard _ _ _ _ _ _ _ Guard) as(G & Skip).
assert(Rs0:reached root start(Seq child_prelude(match function_body guestFn_start_child with Dec _ _ _(Seq _ q)=>q|_=>panLang.Skip end))s0)
by(eapply reached_child;[exact R|apply dec_run;reflexivity]).
assert(Rs0L:reached(function_body guestFn_start_child)s(Seq child_prelude(match function_body guestFn_start_child with Dec _ _ _(Seq _ q)=>q|_=>panLang.Skip end))s0)
by(eapply reached_child;[apply reached_root|apply dec_run;reflexivity]).
assert(Rp:reached root start child_prelude s0)by(eapply reached_child;[exact Rs0|apply seq_left_run]).
assert(RrS0:Rr(Seq child_prelude(match function_body guestFn_start_child with Dec _ _ _(Seq _ q)=>q|_=>panLang.Skip end))s0)
by(eapply Cl;[exact R0|apply dec_run;reflexivity|intros;discriminate|intros;discriminate]).
assert(RrP:Rr child_prelude s0)by(eapply Cl;[exact RrS0|apply seq_left_run|intros;discriminate|intros;discriminate]).
rewrite evaluate_eqn in Skip;cbn [evaluate_body] in Skip;rewrite fix_clock_evaluate,(evaluate_eqn panLang.Skip) in Skip.
destruct(call_then_return _ _ _ _ _ _ Skip) as(args & pc & ls & sh & value & opened & A & L & Call & Rest).
pose proof(returning_discard_normal _ _ _ _ _ _ _ _ _ _ _ _ Skip A L Call) as Normal.
assert(Ru:exists q,reached root start(Seq q after_open)u /\reached(function_body guestFn_start_child)s(Seq q after_open)u /\Rr(Seq q after_open)u /\evaluate(q,u)=(None,set_locals(locals u)opened)).
{ refine(ex_intro _ _(conj _(conj _(conj _ Normal)))).
- eapply reached_child;[|apply (seq_right_run panLang.Skip);rewrite evaluate_eqn;reflexivity].
eapply reached_child;[|lazymatch type of Guard with evaluate(Seq ?g ?q,_)=_ => exact(seq_right_run g q _ _ (raise_guard_passed g q _ _ _ eq_refl Guard)) end].
eapply reached_child;[exact Rs0|exact(seq_right_run _ _ _ _ Prefix)].
- eapply reached_child;[|apply (seq_right_run panLang.Skip);rewrite evaluate_eqn;reflexivity].
eapply reached_child;[|lazymatch type of Guard with evaluate(Seq ?g ?q,_)=_ => exact(seq_right_run g q _ _ (raise_guard_passed g q _ _ _ eq_refl Guard)) end].
eapply reached_child;[exact Rs0L|exact(seq_right_run _ _ _ _ Prefix)].
- eapply Cl;[|apply (seq_right_run panLang.Skip);rewrite evaluate_eqn;reflexivity|intros;discriminate|intros;discriminate].
eapply Cl;[|lazymatch type of Guard with evaluate(Seq ?g ?q,_)=_ => exact(seq_right_run g q _ _ (raise_guard_passed g q _ _ _ eq_refl Guard)) end|intros;discriminate|intros;discriminate].
eapply Cl;[exact RrS0|exact(seq_right_run _ _ _ _ Prefix)|intros;discriminate|intros;discriminate]. }
destruct Ru as(qo & Ru & RuL & RuR & Nq).
assert(Rentry:reached root start after_open(set_locals(locals u)opened))
by(eapply reached_child;[exact Ru|exact(seq_right_run _ _ _ _ Nq)]).
assert(RrE:Rr after_open(set_locals(locals u)opened))
by(eapply Cl;[exact RuR|exact(seq_right_run _ _ _ _ Nq)|intros;discriminate|intros;discriminate]).
cbn [eval extra.OPT_MMAP] in A;rewrite(proj1 U),(proj2 U) in A;injection A as <-.
assert(Mu:mapped u) by exact(mapped_preserved _ _ _ _ Prefix Map).
unfold lookup_code in L;rewrite(proj1 Mu),frame_open_lookup in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Call with evaluate(_,?st)=_=>set(frame:=st) in Call end.
(* prelude *)
assert(P0:marked_placement s0 base oev ocont rec0 ev0)by exact(placement_same_marked s s0 _ _ _ _ _ eq_refl eq_refl Placed).
assert(O0:scratch_order(w2n rec0)(globals s0))by(unfold s0;cbn [set_locals globals];exact Order).
assert(C1:code s0=guest_table)by(unfold s0;cbn [set_locals code];exact C).
destruct(marked_prog_placement child_prelude s0 s0 u child_prelude None base oev ocont rec0 ev0 C1(reached_checked root start _ _ C0 Qr Rp)(reached_root _ _)Fp Dp Xmp(GlR _ _ Rp)(EsR _ _ Rp)P0
(ResF child_prelude s0 rec0 RrP Fp Xp Lp prelude_direct(proj1(proj2 P0))O0)Prefix)as(Pu & _).
pose proof(cap_run child_prelude s0 u(w2n rec0)None C1 Xp Lp prelude_direct O0 Prefix I)as Su.
(* frame_open *)
assert(Om0:scratch_order(w2n msg)(globals s0))by(exists m56,msg;unfold s0;cbn [set_var set_locals globals];split;[exact FpS|split;[exact SpS|lia]]).
destruct(cap_run child_prelude s0 u(w2n msg)None C1 Xp Lp prelude_direct Om0 Prefix I)as(fp & sp & Fpu & Spu & Om).
assert(Efp:fp=m56).
{ assert(Fk:FLOOKUP(globals u)(strlit "frame_mem_ptr")=FLOOKUP(globals s0)(strlit "frame_mem_ptr"))
by exact(run_keeps_key(strlit "frame_mem_ptr")fp_allow fp_closed(child_prelude,s0)C1 prelude_keeps_fp _ _ Prefix).
rewrite Fpu in Fk;unfold s0 in Fk;cbn [set_var set_locals globals] in Fk;rewrite FpS in Fk;injection Fk as ->;reflexivity. }
assert(Low:scratchStart<=w2n fp)by(rewrite Efp;exact L3).
assert(Place:w2n msg+176<=w2n fp \/w2n sp<=w2n msg)by(right;lia).
assert(Room:w2n msg+176<=dimword 64)by(pose proof(w2n_lt m48);lia).
destruct(gas_cell u msg 120)as[len]eqn:Len;destruct(gas_cell u msg 40)as[gas]eqn:Gas;destruct(gas_cell u msg 48)as[bank]eqn:Bank.
destruct Su as(fp' & sp' & Fg & Sg & O');rewrite Fpu in Fg;injection Fg as <-;rewrite Spu in Sg;injection Sg as <-.
assert(K:has_word frame(strlit "kind")kind /\has_word frame(strlit "msg")msg) by(split;unfold has_word;change(FLOOKUP ((FEMPTY |+ (strlit "msg",ValWord msg)) |+ (strlit "kind",ValWord kind)) (strlit "kind")=Some(ValWord kind)) || change(FLOOKUP ((FEMPTY |+ (strlit "msg",ValWord msg)) |+ (strlit "kind",ValWord kind)) (strlit "msg")=Some(ValWord msg));rewrite !FLOOKUP_UPDATE;reflexivity).
pose proof Pu as(EvU & _).
pose proof(returned_frame_open_length frame opened ev0 msg fp sp len value(conj(proj1 Mu)(proj2 Mu))EvU(proj2 K)Fpu Spu ltac:(lia)Place Room Len Call)as Fit.
assert(Ewu:empty_word frame).
{ destruct Ew as(w & Gw);exists w.
change(FLOOKUP(globals u)(strlit "evm_empty")=Some(ValWord w)).
rewrite(run_keeps_key(strlit "evm_empty")empty_allow empty_closed(child_prelude,s0)C1 prelude_keeps_empty _ _ Prefix);exact Gw. }
destruct(marked_push frame opened base oev ocont rec0 ev0 kind msg fp sp len gas bank value(conj(proj1 Mu)(proj2 Mu))
(placement_same_marked u frame _ _ _ _ _ eq_refl eq_refl Pu)(proj1 K)(proj2 K)
Fpu Spu Low(proj1 O')(proj2 O')Place Room Len Fit Gas Bank Ewu Call)
as(child & rec & -> & Gap & Below & Record & Evt & Rt & N0 & N8 & N16 & Tail & B0 & B8).
destruct(frame_open_record_order frame opened _ (proj1 Mu) Call)as(_ & (rec' & Rc & So)).
rewrite Rt in Rc;injection Rc as <-.
(* resume stores and frame_start *)
set(entry:=set_locals(locals u)opened).
assert(Ce:code entry=guest_table).
{ change(code opened=guest_table);rewrite(evaluate_code_invariant _ _ _ _ Call);exact(proj1 Mu). }
assert(Me:mapped entry)by exact(mapped_preserved _ _ _ _ Call(conj(proj1 Mu)(proj2 Mu))).
assert(Scal:scalar_locals entry(strlit "csnap"::resume_args)).
{ intros k[<-|In].
- pose proof(shape_checked_sound (strlit "csnap") child_prelude eq_refl s0 u None Prefix Logic.I) as Shape.
unfold slot_shape,s0 in Shape;cbn [set_var set_locals locals] in Shape;rewrite FLOOKUP_UPDATE in Shape.
change(option_map (@shape_of 64)(FLOOKUP(locals u)(strlit "csnap"))=Some One) in Shape.
destruct(FLOOKUP(locals u)(strlit "csnap")) as[[[w]|fs|ty fs]|] eqn:W;try discriminate Shape;exists w;exact W.
- destruct(Sc k In)as(w & W);exists w;unfold has_word;change(FLOOKUP(locals u)k=Some(ValWord w));rewrite Keep_u by(right;right;exact In);exact W. }
destruct(resume_record_marks_R Rr Cl entry endst rec ret RrE Me Rt Scal Rest)
as(entry2 & final & out & At2r & Me2 & Ge2 & F48 & F56 & F0 & Upper & Body2 & End2).
pose proof(Sub _ _ At2r)as At2.
assert(Far:forall a,marked_cells rec0 ev0 a \/w2n rec0<=w2n a ->~Qzf02.resume_record_cells rec a).
{ intros a Where(off & Off & ->).
unfold marked_cells,stack_cells in Where;rewrite(cell_offset rec child off Record Below ltac:(lia))in Where.
destruct(framed_top opened base rec0 ev0(marked_framed opened base rec0 ev0 Tail))as(Bt & _).
lia. }
assert(Tail2:marked_chain entry2 base rec0 ev0).
{ apply(marked_keep opened entry2 base rec0 ev0 Tail);intros a Cell;exact(Upper a(Far a(or_introl Cell))). }
assert(BaseFar:forall k,k<=16 ->w2n rec0<=w2n(base+n2w k)%w).
{ intros k Kk;pose proof(marked_framed opened base rec0 ev0 Tail)as Fc.
rewrite(base_offset opened base rec0 ev0 k Fc ltac:(lia));destruct(framed_base_above opened base rec0 ev0 Fc)as[<-|Fr];[lia|].
destruct(framed_top opened base rec0 ev0 Fc);lia. }
assert(P2:marked_placement entry2 base oev ocont rec child).
{ split;[rewrite Ge2;exact Evt|split;[rewrite Ge2;exact Rt|split]].
- apply(marked_link entry2 base rec child ev0 rec0 kind m48 m56 Below Record).
+ rewrite F0 by auto;exact N0.
+ rewrite F0 by auto;exact N8.
+ rewrite F0 by auto;exact N16.
+ exact Nz.
+ apply F48;unfold has_word;change(FLOOKUP(locals u)(strlit "child_mark")=Some(ValWord m48));rewrite Keep_u by(cbn;tauto);exact M48.
+ apply F56;unfold has_word;change(FLOOKUP(locals u)(strlit "child_mem_mark")=Some(ValWord m56));rewrite Keep_u by(cbn;tauto);exact M56.
+ exact L1.
+ exact L2.
+ exact L3.
+ lia.
+ exact Tail2.
- split;unfold gas_cell;rewrite Upper by(apply Far;right;apply BaseFar;lia);[exact B0|exact B8]. }
destruct frame_start_sp as(XsF & LvF).
destruct(marked_prog_placement(function_body guestFn_frame_start)entry2 entry2 final(function_body guestFn_frame_start)_ base oev ocont rec child(proj1 Me2)
(reached_checked root start _ _ C0 Qr At2)(reached_root _ _)Fs Ds Xs(GlR _ _ At2)(EsR _ _ At2)P2
(ResF _ entry2 rec At2r Fs XsF LvF frame_start_direct ltac:(rewrite Ge2;exact Rt) ltac:(rewrite Ge2;exact So))Body2)as(Pf & _).
pose proof(cap_run after_open entry endst(w2n rec)_ Ce Xa La after_open_direct So Rest I)as Send.
injection End2 as Mend Gend.
exists child,rec;split;[lia|split;[|exact Send]].
exact(placement_same_marked endst(set_locals(res_var(locals endst)(strlit "csnap",FLOOKUP(locals s)(strlit "csnap")))endst)_ _ _ _ _ eq_refl eq_refl
(placement_same_marked final endst _ _ _ _ _ Mend Gend Pf)).
Qed.
End Qzfb8.

Module Qzfb9.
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
Import Qzd Qzf Qzb Qz99 Qzc4 Qzb0 Qz135 Qzc7 Qz1d6 Qz128 Qzd9 Qz166 Qz171 Qz12c Qzfa.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1d7.
Import Qz98 Qz8e.
Import Qz3eb Qz258 Qz1d8 Qz2d4 Qz1e Qz4f8 Qz789 Qz18e Qz2e6 Qz257 Qz37d Qza1.
Import Qz1d0 Qz1dd Qz255 Qz954 Qz9c5 Qzef5.
Import Qz1e3 Qz256 Qz136 Qz955 Qz956 Qz957 Qz958 Qzef9 Qzefa Qzefb Qzefc Qzefe Qz788 Qz869 Qz2d0 Qz468 Qz466 Qz30a Qz259 Qz46c Qz248 Qzeff Qzf00 Qzf03 Qzf04 Qz2d2 Qzfb8 Qzda6 Qz25d Qzd9 Qz953 ProtectedGlobal Qz327 Qzc7.
Import Parameters.
Import alignment.
Lemma returned_decl_shape {F} name sh e p (s t:state 64 F) value:
evaluate(Dec name sh e p,s)=(Some(panSem.Return value),t) ->
exists v u,eval s e=Some v /\sh=shape_of v /\evaluate(p,set_var name v s)=(Some(panSem.Return value),u) /\
t=set_locals(res_var(locals u)(name,FLOOKUP(locals s)name))u.
Proof.
rewrite evaluate_eqn;cbn [evaluate_body];destruct(eval s e)as[v|];[|discriminate].
destruct(bool_decide _)eqn:S;[apply bool_decide_spec in S|discriminate].
destruct(evaluate(p,_))as[r u]eqn:B;intros[= -> <-];exists v,u;auto.
Qed.
Lemma has_word_other {F}(s:state 64 F) x v k w:has_word s k w ->x<>k ->has_word(set_var x v s)k w.
Proof. unfold has_word;cbn [set_var set_locals locals];intros H N;rewrite FLOOKUP_UPDATE;destruct(decide(x=k));[contradiction|exact H]. Qed.
Lemma has_word_here {F}(s:state 64 F) x w:has_word(set_var x(ValWord w)s)x w.
Proof. unfold has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide(x=x));[reflexivity|contradiction]. Qed.
Lemma frame_release_lookup:FLOOKUP guest_table(strlit "frame_mem_release")=
Some([(strlit "m",One)],(function_body guestFn_frame_mem_release,One)).
Proof. vm_compute;reflexivity. Qed.
Lemma frame_release_result {F} pc ls rt(s t:state 64 F) m v:
lookup_code guest_table(strlit "frame_mem_release")[ValWord m]=Some(pc,(ls,rt)) ->
evaluate(pc,set_locals ls(dec_clock s))=(Some(panSem.Return v),t) ->
globals t=globals s |+ (strlit "frame_mem_ptr",ValWord m) /\memory t=memory s.
Proof.
unfold lookup_code;rewrite frame_release_lookup;destruct(_ && _)%bool;[intros[= <- <- <-]E|discriminate].
unfold function_body in E;cbn [guestFn_frame_mem_release body] in E.
rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite fix_clock_evaluate,(evaluate_eqn(Assign _ _ _))in E;cbn [evaluate_body] in E.
match type of E with context[eval ?entry ?ex]=>assert(V:eval entry ex=Some(ValWord m))by(change(FLOOKUP(FEMPTY |+ (strlit "m",ValWord m))(strlit "m")=Some(ValWord m));rewrite FLOOKUP_UPDATE;reflexivity);rewrite V in E end.
destruct(is_valid_value _ _ _ _);[|discriminate E].
rewrite evaluate_eqn in E;cbn [evaluate_body eval] in E;destruct(_<=?_);[injection E as <- <-;auto|discriminate E].
Qed.
Fixpoint strip_decs(n:nat)(p:prog 64):prog 64:=match n,p with S n,Dec _ _ _ b=>strip_decs n b | _,_=>p end.
Definition finish_core:=strip_decs 11(function_body guestFn_finish_child).
Definition fin_pre:=match finish_core with Seq a _=>a | _=>panLang.Skip end.
Definition fin_post:=match finish_core with Seq _(Seq _(Seq _(Seq d _)))=>d | _=>panLang.Skip end.
Definition fin_tail:=match finish_core with Seq _(Seq _(Seq _(Seq _(Seq _(Seq _ g)))))=>g | _=>panLang.Skip end.
Definition ld(k:N):exp 64:=panLang.Load One(increment(strlit "rec")(n2w k)).
Example finish_body_shape:function_body guestFn_finish_child=
Dec(strlit "rec")One(Var Global(strlit "cur_cont"))(Dec(strlit "child")One(Var Global(strlit "ev"))
(Dec(strlit "parent")One(ld 0)(Dec(strlit "kind")One(ld 16)(Dec(strlit "msg")One(ld 40)
(Dec(strlit "new_account_charged")One(ld 64)(Dec(strlit "child_mark")One(ld 48)(Dec(strlit "child_mem_mark")One(ld 56)
(Dec(strlit "out_start")One(ld 72)(Dec(strlit "out_size")One(ld 80)(Dec(strlit "contract_address")One(ld 88)
(Seq fin_pre(Seq finish_pop_ev(Seq finish_pop_cont(Seq fin_post
(Seq(panLang.Call(Some(None,None))(strlit "scratch_release")[Var Local(strlit "child_mark")])
(Seq(panLang.Call(Some(None,None))(strlit "frame_mem_release")[Var Local(strlit "child_mem_mark")])fin_tail)))))))))))))))).
Proof. vm_compute;reflexivity. Qed.
Example finish_fragments:
frame_neutral fin_pre=true /\decls_good size_good fin_pre=true /\excludes_site mark_store neutral fin_pre=true /\
no_return fin_pre=true /\keeps_local(strlit "rec")fin_pre=true /\keeps_local(strlit "parent")fin_pre=true /\
keeps_local(strlit "child_mark")fin_pre=true /\keeps_local(strlit "child_mem_mark")fin_pre=true /\
frame_neutral fin_post=true /\decls_good size_good fin_post=true /\excludes_site mark_store neutral fin_post=true /\
no_return fin_post=true /\keeps_local(strlit "child_mark")fin_post=true /\keeps_local(strlit "child_mem_mark")fin_post=true /\
frame_neutral fin_tail=true /\decls_good size_good fin_tail=true /\excludes_site mark_store neutral fin_tail=true /\
fin_tail=Seq(panLang.Call(Some(None,None))(strlit "pc_add")[panLang.Const(n2w 1)])(panLang.Return(panLang.Const(n2w 0))).
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Opaque fin_pre fin_post fin_tail finish_core strip_decs ld finish_pop_ev finish_pop_cont.
Ltac hw:=repeat first[exact(has_word_here _ _ _)|(apply has_word_other;[|discriminate])].
Lemma record_load {F}(w:state 64 F) rec k v c:has_word w(strlit "rec")rec ->eval w(ld k)=Some v ->gas_cell w rec k=panSem.Word c ->v=ValWord c.
Proof.
intros H E G;destruct(load_scalar_word _ _ _ _(increment_eval _ _ _(n2w k)H)E)as(x & -> & M).
change(gas_cell w rec k=panSem.Word x)in M;rewrite G in M;injection M as ->;reflexivity.
Qed.
(* finish_child pops the current child back to its parent and restores the parent's arena marks:
   scratch_release(child_mark) sets sp := m48 and frame_mem_release(child_mem_mark) sets
   fp := m56, the marks saved at +48/+56 of the popped record, so fp <= sp <= prev holds again. *)


Import Qzf02 Qzefe Qz468 Qz46c.
Example finish_sp:excludes_site sp_unsafe neutral fin_pre=true /\check_live false fin_pre=true /\
excludes_site sp_unsafe neutral fin_post=true /\check_live false fin_post=true /\
excludes_site sp_unsafe neutral fin_tail=true /\check_live false fin_tail=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma fin_pre_direct:directly_safe fin_pre.
Proof. intros k In;cbn [arena_fields List.map List.In] in In;destruct In as[<-|[<-|[<-|[]]]];vm_compute;reflexivity. Qed.
Lemma fin_post_direct:directly_safe fin_post.
Proof. intros k In;cbn [arena_fields List.map List.In] in In;destruct In as[<-|[<-|[<-|[]]]];vm_compute;reflexivity. Qed.
Lemma fin_tail_direct:directly_safe fin_tail.
Proof. intros k In;cbn [arena_fields List.map List.In] in In;destruct In as[<-|[<-|[<-|[]]]];vm_compute;reflexivity. Qed.
Local Lemma direct_decl_frame {F} name sh e p (s t:state 64 F) value:
evaluate(Dec name sh e p,s)=(Some(panSem.Return value),t) ->
exists v u,eval s e=Some v /\sh=shape_of v /\evaluate(p,set_var name v s)=(Some(panSem.Return value),u) /\
memory t=memory u /\ globals t=globals u.
Proof.
intros E;destruct(returned_decl_shape _ _ _ _ _ _ _ E)as(v & u & V & S & Run & ->).
exists v,u;exact(conj V(conj S(conj Run(conj eq_refl eq_refl)))).
Qed.

Theorem marked_finish_child_R {F}(Rr:prog 64->state 64 F->Prop)(Cl:reach_closed Rr fs_ok) root(start s t:state 64 F) base oev ocont rec ev ret:
code start=guest_table ->checked_writes root=true ->decls_good size_good root=true ->good_locals size_good start ->
empty_shaped start ->(forall p w,Rr p w ->reached root start p w) ->Rr(function_body guestFn_finish_child)s ->mapped s ->
marked_placement s base oev ocont rec ev ->rec<>base ->scratch_order(w2n rec)(globals s) ->
(forall p w rec,Rr p w ->frame_neutral p=true ->excludes_site sp_unsafe neutral p=true ->check_live false p=true ->directly_safe p ->
FLOOKUP(globals w)(strlit "cur_cont")=Some(ValWord rec) ->scratch_order(w2n rec)(globals w) ->residual_marked p w) ->
evaluate(function_body guestFn_finish_child,s)=(Some(panSem.Return ret),t) ->
exists prev parent,marked_placement t base oev ocont prev parent /\scratch_order(w2n prev)(globals t) /\w2n ev+280<=w2n prev.
Proof.
intros C0 Qr Dr Gs Es Sub R0 Map Placed NotBase Order ResF E;pose proof(proj1 Map)as C;pose proof(Sub _ _ R0)as R.
destruct finish_sp as(SXp & SLp & SXq & SLq & SXt & SLt).
destruct finish_fragments as(Fp & Dp & Xp & Np & Kr & Kp & Km & Kmm & Fq & Dq & Xq & Nq & Km' & Kmm' & Ft & Dt & Xt & Tail).
assert(GlR:forall p w,reached root start p w ->good_locals size_good w)
by(intros p w P;exact(proj1(reached_good_locals size_good guest_sizes_good root start p w C0 Dr Gs P))).
assert(EsR:forall p w,reached root start p w ->empty_shaped w).
{ intros p w P;destruct Es as(x & Gx & Sx);pose proof(reached_global_shape root start p w _ _ P Gx)as Hd1;destruct Hd1 as(y & Gy & Sy);exists y;split;[exact Gy|congruence]. }
pose proof Placed as(Ev & Cc & Chain & O0 & O8).
destruct Chain as[ev' B Rd K0|rec0 ev0 parent prev kind m48 m56 B Rd P0 Q8 K16 Nz M48 M56 L1 L2 L3 Gap TailC];[contradiction|].
rewrite finish_body_shape in E,R,R0.
pose proof(direct_decl_frame _ _ _ _ _ _ _ E)as Hd2;destruct Hd2 as(v1 & u1 & V1 & S1 & E1 & Dm1 & Dg1);clear E.
cbn [eval] in V1;rewrite Cc in V1;injection V1 as <-.
assert(V1:eval s(Var Global(strlit "cur_cont"))=Some(ValWord rec0))by exact Cc.
pose proof(direct_decl_frame _ _ _ _ _ _ _ E1)as Hd3;destruct Hd3 as(v2 & u2 & V2 & S2 & E2 & Dm2 & Dg2);clear E1.
pose proof(direct_decl_frame _ _ _ _ _ _ _ E2)as Hd4;destruct Hd4 as(v3 & u3 & V3 & S3 & E3 & Dm3 & Dg3);clear E2.
lazymatch type of V3 with eval ?st _=_=>pose proof(record_load st rec0 0 v3 parent ltac:(hw) V3 P0)as Eq3 end;subst v3.
pose proof(direct_decl_frame _ _ _ _ _ _ _ E3)as Hd5;destruct Hd5 as(v4 & u4 & V4 & S4 & E4 & Dm4 & Dg4);clear E3.
lazymatch type of V4 with eval ?st _=_=>pose proof(record_load st rec0 16 v4 kind ltac:(hw) V4 K16)as Eq4 end;subst v4.
pose proof(direct_decl_frame _ _ _ _ _ _ _ E4)as Hd6;destruct Hd6 as(v5 & u5 & V5 & S5 & E5 & Dm5 & Dg5);clear E4.
pose proof(direct_decl_frame _ _ _ _ _ _ _ E5)as Hd7;destruct Hd7 as(v6 & u6 & V6 & S6 & E6 & Dm6 & Dg6);clear E5.
pose proof(direct_decl_frame _ _ _ _ _ _ _ E6)as Hd8;destruct Hd8 as(v7 & u7 & V7 & S7 & E7 & Dm7 & Dg7);clear E6.
lazymatch type of V7 with eval ?st _=_=>pose proof(record_load st rec0 48 v7 m48 ltac:(hw) V7 M48)as Eq7 end;subst v7.
pose proof(direct_decl_frame _ _ _ _ _ _ _ E7)as Hd9;destruct Hd9 as(v8 & u8 & V8 & S8 & E8 & Dm8 & Dg8);clear E7.
lazymatch type of V8 with eval ?st _=_=>pose proof(record_load st rec0 56 v8 m56 ltac:(hw) V8 M56)as Eq8 end;subst v8.
pose proof(direct_decl_frame _ _ _ _ _ _ _ E8)as Hd10;destruct Hd10 as(v9 & u9 & V9 & S9 & E9 & Dm9 & Dg9);clear E8.
pose proof(direct_decl_frame _ _ _ _ _ _ _ E9)as Hd11;destruct Hd11 as(v10 & u10 & V10 & S10 & E10 & Dm10 & Dg10);clear E9.
pose proof(direct_decl_frame _ _ _ _ _ _ _ E10)as Hd12;destruct Hd12 as(v11 & u11 & V11 & S11 & E11 & Dm11 & Dg11);clear E10.
assert(Mend:memory t=memory u11)by exact((eq_trans Dm1 (eq_trans Dm2 (eq_trans Dm3 (eq_trans Dm4 (eq_trans Dm5 (eq_trans Dm6 (eq_trans Dm7 (eq_trans Dm8 (eq_trans Dm9 (eq_trans Dm10 Dm11))))))))))).
assert(Gend:globals t=globals u11)by exact((eq_trans Dg1 (eq_trans Dg2 (eq_trans Dg3 (eq_trans Dg4 (eq_trans Dg5 (eq_trans Dg6 (eq_trans Dg7 (eq_trans Dg8 (eq_trans Dg9 (eq_trans Dg10 Dg11))))))))))).
enough(Final:exists prev parent,marked_placement u11 base oev ocont prev parent /\scratch_order(w2n prev)(globals u11) /\w2n ev0+280<=w2n prev).
{ destruct Final as(pr & pa & Pl & Ord & Rest);exists pr,pa;rewrite Gend.
split;[exact(placement_same_marked _ _ _ _ _ _ _ Mend Gend Pl)|split;[exact Ord|]].
exact Rest. }
clear Mend Gend.
lazymatch type of E11 with evaluate(_,?st)=_=>set(w:=st)in E11 end.
assert(Rw:reached root start(Seq fin_pre(Seq finish_pop_ev(Seq finish_pop_cont(Seq fin_post
(Seq(panLang.Call(Some(None,None))(strlit "scratch_release")[Var Local(strlit "child_mark")])
(Seq(panLang.Call(Some(None,None))(strlit "frame_mem_release")[Var Local(strlit "child_mem_mark")])fin_tail))))))w).
{ unfold w;repeat(eapply reached_child;[|apply dec_run;eassumption]);exact R. }
assert(RrW:Rr(Seq fin_pre(Seq finish_pop_ev(Seq finish_pop_cont(Seq fin_post
(Seq(panLang.Call(Some(None,None))(strlit "scratch_release")[Var Local(strlit "child_mark")])
(Seq(panLang.Call(Some(None,None))(strlit "frame_mem_release")[Var Local(strlit "child_mem_mark")])fin_tail))))))w).
{ unfold w;repeat(eapply Cl;[|apply dec_run;eassumption|intros;discriminate|intros;discriminate]);exact R0. }
assert(ZOw:scratch_order(w2n rec0)(globals w))by exact Order.
assert(Cw:code w=guest_table)by exact C.
assert(Pw:marked_placement w base oev ocont rec0 ev0)by exact(placement_same_marked s w _ _ _ _ _ eq_refl eq_refl Placed).
assert(Wrec:has_word w(strlit "rec")rec0)by(unfold w;hw).
assert(Wpar:has_word w(strlit "parent")parent)by(unfold w;hw).
assert(Wcm:has_word w(strlit "child_mark")m48)by(unfold w;hw).
assert(Wcmm:has_word w(strlit "child_mem_mark")m56)by(unfold w;hw).
assert(Mw:memory w=memory s)by reflexivity.
clearbody w.
assert(Cell:forall k,k<=16 \/(48<=k /\k<=56) ->marked_cells rec0 ev0(rec0+n2w k)%w).
{ intros k Kk;unfold marked_cells,stack_cells;rewrite(cell_offset rec0 ev0 k Rd B ltac:(lia));lia. }
assert(NRpre:forall(a b:state 64 F)x,evaluate(fin_pre,a)<>(Some(panSem.Return x),b))by(intros a b x Bad;exact(no_return_sound(fin_pre,a)Np _ _ Bad x eq_refl)).
assert(NRev:forall(a b:state 64 F)x,evaluate(finish_pop_ev,a)<>(Some(panSem.Return x),b))by(intros a b x Bad;exact(no_return_sound(finish_pop_ev,a)eq_refl _ _ Bad x eq_refl)).
assert(NRcont:forall(a b:state 64 F)x,evaluate(finish_pop_cont,a)<>(Some(panSem.Return x),b))by(intros a b x Bad;exact(no_return_sound(finish_pop_cont,a)eq_refl _ _ Bad x eq_refl)).
assert(NRpost:forall(a b:state 64 F)x,evaluate(fin_post,a)<>(Some(panSem.Return x),b))by(intros a b x Bad;exact(no_return_sound(fin_post,a)Nq _ _ Bad x eq_refl)).
(* the pre-pop block *)
pose proof(seq_return_after fin_pre _ w _ _ NRpre E11)as Hd13;destruct Hd13 as(y1 & A1 & E12).
assert(Rpre:reached root start fin_pre w)by(eapply reached_child;[exact Rw|apply seq_left_run]).
assert(RrPre:Rr fin_pre w)by(eapply Cl;[exact RrW|apply seq_left_run|intros;discriminate|intros;discriminate]).
pose proof(marked_prog_placement fin_pre w w y1 fin_pre None base oev ocont rec0 ev0 Cw(reached_checked root start _ _ C0 Qr Rpre)(reached_root _ _)Fp Dp Xp(GlR _ _ Rpre)(EsR _ _ Rpre)Pw
(ResF fin_pre w rec0 RrPre Fp SXp SLp fin_pre_direct(proj1(proj2 Pw))ZOw)A1)as Hd14;destruct Hd14 as(P1 & Keep1).
assert(Lk:forall key,keeps_local key fin_pre=true ->FLOOKUP(locals y1)key=FLOOKUP(locals w)key)
by(intros key K;exact(keeps_local_sound key(fin_pre,w)K None y1 A1(or_introl eq_refl))).
assert(Hrec:has_word y1(strlit "rec")rec0)by(unfold has_word;rewrite(Lk _ Kr);exact Wrec).
assert(Hpar:has_word y1(strlit "parent")parent)by(unfold has_word;rewrite(Lk _ Kp);exact Wpar).
assert(Hcm:has_word y1(strlit "child_mark")m48)by(unfold has_word;rewrite(Lk _ Km);exact Wcm).
assert(Hcmm:has_word y1(strlit "child_mem_mark")m56)by(unfold has_word;rewrite(Lk _ Kmm);exact Wcmm).
assert(G0:gas_cell y1 rec0 0=panSem.Word parent)by(unfold gas_cell;rewrite Keep1 by(apply Cell;lia);rewrite Mw;exact P0).
assert(G16:gas_cell y1 rec0 16=panSem.Word kind)by(unfold gas_cell;rewrite Keep1 by(apply Cell;lia);rewrite Mw;exact K16).
assert(G48:gas_cell y1 rec0 48=panSem.Word m48)by(unfold gas_cell;rewrite Keep1 by(apply Cell;lia);rewrite Mw;exact M48).
assert(G56:gas_cell y1 rec0 56=panSem.Word m56)by(unfold gas_cell;rewrite Keep1 by(apply Cell;lia);rewrite Mw;exact M56).
(* the pop *)
pose proof(seq_return_after finish_pop_ev _ y1 _ _ NRev E12)as Hd15;destruct Hd15 as(y2 & A2 & E13).
pose proof(seq_return_after finish_pop_cont _ y2 _ _ NRcont E13)as Hd16;destruct Hd16 as(y3 & A3 & E14).
destruct(marked_finish_pop y1 y2 y3 base oev ocont rec0 ev0 parent kind P1 Hrec Hpar G0 G16 Nz A2 A3)
as(prev' & m48' & m56' & P3 & Gap' & G48' & G56' & L1' & L2' & L3' & Mem3).
rewrite G48 in G48';injection G48' as <-;rewrite G56 in G56';injection G56' as <-.
assert(Ry3:reached root start(Seq fin_post(Seq(panLang.Call(Some(None,None))(strlit "scratch_release")[Var Local(strlit "child_mark")])
(Seq(panLang.Call(Some(None,None))(strlit "frame_mem_release")[Var Local(strlit "child_mem_mark")])fin_tail)))y3).
{ eapply reached_child;[|exact(seq_right_run _ _ _ _ A3)].
eapply reached_child;[|exact(seq_right_run _ _ _ _ A2)].
eapply reached_child;[exact Rw|exact(seq_right_run _ _ _ _ A1)]. }
pose proof(global_assign_effect _ _ _ _ A2)as Hd17;destruct Hd17 as(e2 & _ & Y2);pose proof(global_assign_effect _ _ _ _ A3)as Hd18;destruct Hd18 as(e3 & _ & Y3).
assert(Ly3:locals y3=locals y1)by(rewrite Y3,Y2;reflexivity).
assert(ZO3:scratch_order(w2n prev')(globals y3)).
{ destruct(cap_run fin_pre w y1(w2n rec0)None Cw SXp SLp fin_pre_direct ZOw A1 I)as(zfp & zsp & ZF1 & ZS1 & ZLo).
exists zfp,zsp;rewrite Y3,Y2;cbn [set_global set_globals globals];rewrite !FLOOKUP_UPDATE.
repeat(destruct(decide _)as[Eq|_];[discriminate Eq|]);split;[exact ZF1|split;[exact ZS1|lia]]. }
assert(RrY3:Rr(Seq fin_post(Seq(panLang.Call(Some(None,None))(strlit "scratch_release")[Var Local(strlit "child_mark")])
(Seq(panLang.Call(Some(None,None))(strlit "frame_mem_release")[Var Local(strlit "child_mem_mark")])fin_tail)))y3).
{ eapply Cl;[|exact(seq_right_run _ _ _ _ A3)|intros;discriminate|intros;discriminate].
eapply Cl;[|exact(seq_right_run _ _ _ _ A2)|intros;discriminate|intros;discriminate].
eapply Cl;[exact RrW|exact(seq_right_run _ _ _ _ A1)|intros;discriminate|intros;discriminate]. }
(* the post-pop block *)
pose proof(seq_return_after fin_post _ y3 _ _ NRpost E14)as Hd19;destruct Hd19 as(y4 & A4 & E15).
assert(Rpost:reached root start fin_post y3)by(eapply reached_child;[exact Ry3|apply seq_left_run]).
assert(RrPost:Rr fin_post y3)by(eapply Cl;[exact RrY3|apply seq_left_run|intros;discriminate|intros;discriminate]).
pose proof(marked_prog_placement fin_post y3 y3 y4 fin_post None base oev ocont prev' parent(path_code _ _ C0 _ _ Rpost)(reached_checked root start _ _ C0 Qr Rpost)(reached_root _ _)Fq Dq Xq(GlR _ _ Rpost)(EsR _ _ Rpost)P3
(ResF fin_post y3 prev' RrPost Fq SXq SLq fin_post_direct(proj1(proj2 P3))ZO3)A4)as Hd20;destruct Hd20 as(P4 & _).
assert(Hcm4:has_word y4(strlit "child_mark")m48).
{ unfold has_word;rewrite(keeps_local_sound _(fin_post,y3)Km' None y4 A4(or_introl eq_refl));cbn [snd];rewrite Ly3;exact Hcm. }
assert(Hcmm4:has_word y4(strlit "child_mem_mark")m56).
{ unfold has_word;rewrite(keeps_local_sound _(fin_post,y3)Kmm' None y4 A4(or_introl eq_refl));cbn [snd];rewrite Ly3;exact Hcmm. }
assert(Ry4:reached root start(Seq(panLang.Call(Some(None,None))(strlit "scratch_release")[Var Local(strlit "child_mark")])
(Seq(panLang.Call(Some(None,None))(strlit "frame_mem_release")[Var Local(strlit "child_mem_mark")])fin_tail))y4)
by(eapply reached_child;[exact Ry3|exact(seq_right_run _ _ _ _ A4)]).
pose proof(path_code _ _ C0 _ _ Ry4)as Cy4.
(* scratch_release(child_mark): sp := m48 *)
pose proof E15 as E15'.
pose proof(call_then_return _ _ _ _ _ _ E15)as Hd21;destruct Hd21 as(vs1 & pc1 & ls1 & sh1 & val1 & z1 & Ar1 & Lr1 & Cr1 & E16).
pose proof(returning_discard_normal _ _ _ _ _ _ _ _ _ _ _ _ E15' Ar1 Lr1 Cr1)as N1.
cbn [extra.OPT_MMAP eval] in Ar1;unfold has_word in Hcm4;rewrite Hcm4 in Ar1;injection Ar1 as <-.
rewrite Cy4 in Lr1;pose proof(release_result pc1 ls1 sh1 y4 z1 m48 val1 Lr1 Cr1)as Hd22;destruct Hd22 as(Gz1 & Mz1).
remember(set_locals(locals y4)z1)as y5 eqn:Y5.
assert(Ry5:reached root start(Seq(panLang.Call(Some(None,None))(strlit "frame_mem_release")[Var Local(strlit "child_mem_mark")])fin_tail)y5)
by(eapply reached_child;[exact Ry4|exact(seq_right_run _ _ _ _ N1)]).
pose proof(path_code _ _ C0 _ _ Ry5)as Cy5.
(* frame_mem_release(child_mem_mark): fp := m56 *)
pose proof E16 as E16'.
pose proof(call_then_return _ _ _ _ _ _ E16)as Hd23;destruct Hd23 as(vs2 & pc2 & ls2 & sh2 & val2 & z2 & Ar2 & Lr2 & Cr2 & E17).
pose proof(returning_discard_normal _ _ _ _ _ _ _ _ _ _ _ _ E16' Ar2 Lr2 Cr2)as N2.
cbn [extra.OPT_MMAP eval] in Ar2;rewrite Y5 in Ar2;cbn [set_locals locals] in Ar2;unfold has_word in Hcmm4;rewrite Hcmm4 in Ar2;injection Ar2 as <-.
rewrite Cy5 in Lr2;pose proof(frame_release_result pc2 ls2 sh2 y5 z2 m56 val2 Lr2 Cr2)as Hd24;destruct Hd24 as(Gz2 & Mz2).
remember(set_locals(locals y5)z2)as y6 eqn:Y6.
assert(Ry6:reached root start fin_tail y6)by(eapply reached_child;[exact Ry5|exact(seq_right_run _ _ _ _ N2)]).
assert(RrY6:Rr fin_tail y6).
{ eapply Cl;[|exact(seq_right_run _ _ _ _ N2)|intros;discriminate|intros;discriminate].
eapply Cl;[|exact(seq_right_run _ _ _ _ N1)|intros;discriminate|intros;discriminate].
eapply Cl;[exact RrY3|exact(seq_right_run _ _ _ _ A4)|intros;discriminate|intros;discriminate]. }
assert(ZO6:scratch_order(w2n prev')(globals y6)).
{ exists m56,m48;rewrite Y6;cbn [set_locals globals dec_clock set_clock];rewrite Gz2,Y5;cbn [set_locals globals];rewrite !FLOOKUP_UPDATE.
destruct(decide _)as[_|D];[|contradiction D;reflexivity];destruct(decide _)as[Eq|_];[discriminate Eq|].
rewrite Gz1;cbn [set_locals globals dec_clock set_clock];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|D];[|contradiction D;reflexivity].
split;[reflexivity|split;[reflexivity|lia]]. }
assert(P6:marked_placement y6 base oev ocont prev' parent).
{ apply(marked_placement_keep y4 y6 base oev ocont prev' parent P4).
- intros a _;rewrite Y6;cbn [set_locals memory];rewrite Mz2,Y5;cbn [set_locals memory];rewrite Mz1;reflexivity.
- rewrite Y6;cbn [set_locals globals];rewrite Gz2,Y5;cbn [set_locals globals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[Eq|_];[discriminate Eq|];
rewrite Gz1;cbn [set_locals globals dec_clock set_clock];rewrite FLOOKUP_UPDATE;destruct(decide _)as[Eq|_];[discriminate Eq|reflexivity].
- rewrite Y6;cbn [set_locals globals];rewrite Gz2,Y5;cbn [set_locals globals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[Eq|_];[discriminate Eq|];
rewrite Gz1;cbn [set_locals globals dec_clock set_clock];rewrite FLOOKUP_UPDATE;destruct(decide _)as[Eq|_];[discriminate Eq|reflexivity]. }
(* pc_add and the return *)
pose proof(marked_prog_placement fin_tail y6 y6 _ fin_tail _ base oev ocont prev' parent(path_code _ _ C0 _ _ Ry6)(reached_checked root start _ _ C0 Qr Ry6)(reached_root _ _)Ft Dt Xt(GlR _ _ Ry6)(EsR _ _ Ry6)P6
(ResF fin_tail y6 prev' RrY6 Ft SXt SLt fin_tail_direct(proj1(proj2 P6))ZO6)E17)as Hd25;destruct Hd25 as(Pend & _).
rewrite Tail in E17.
pose proof(call_then_return _ _ _ _ _ _ E17)as Hd26;destruct Hd26 as(vs3 & pc3 & ls3 & sh3 & val3 & z3 & Ar3 & Lr3 & Cr3 & E18).
pose proof(path_code _ _ C0 _ _ Ry6)as Cy6;rewrite Cy6 in Lr3;cbn [extra.OPT_MMAP eval] in Ar3;injection Ar3 as <-.
assert(Keeps:forall key,key=strlit "scratch_ptr" \/key=strlit "frame_mem_ptr" ->FLOOKUP(globals z3)key=FLOOKUP(globals y6)key).
{ intros key[->| ->];refine(routine_keeps_global_sound _ 6 _ _ _ _ ls3 sh3 Lr3(set_locals ls3(dec_clock y6))z3 _ Cy6 Cr3);vm_compute;reflexivity. }
rewrite evaluate_eqn in E18;cbn [evaluate_body eval] in E18;destruct(_<=?_)in E18;[injection E18 as _ <-|discriminate E18].
exists prev',parent;split;[|split;[|exact Gap']].
- refine(placement_same_marked _ _ _ _ _ _ _ _ _ Pend);reflexivity.
- exists m56,m48;cbn [globals set_locals empty_locals].
rewrite !Keeps by auto;rewrite Y6;cbn [set_locals globals dec_clock set_clock];rewrite Gz2,Y5;cbn [set_locals globals];rewrite !FLOOKUP_UPDATE.
destruct(decide _)as[_|D];[|contradiction D;reflexivity];destruct(decide _)as[Eq|_];[discriminate Eq|].
rewrite Gz1;cbn [set_locals globals dec_clock set_clock];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|D];[|contradiction D;reflexivity].
split;[reflexivity|split;[reflexivity|lia]].
Qed.
End Qzfb9.

Module RunInv.
Import Base Classical.
Import words alignment.
Import string.
Import list.
Import extra.
Import finite_map alist.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzf Qz1d0 Qz255 Qz1dd Qz1de Qz256 Qz459.
Import Qzf09 Qz30f.
Open Scope N_scope.
(* A generic invariant along evaluation: a state predicate P that depends only on memory and globals
   is preserved by a run of p from a state reached outside family W, provided every leaf statement
   preserves it (a local contract at the reached node) and every call into W preserves it from the
   callee entry to the callee's final state (a family summary). Composite statements and non-family
   calls are handled by the induction. *)
Definition is_leaf(p:prog 64):bool:=match p with Dec _ _ _ _|Seq _ _|If _ _ _|While _ _|panLang.Call _ _ _|DecCall _ _ _ _ _=>false|_=>true end.
Section RunInv.
Context {F:Type}(W:funname->bool)(root:prog 64)(start:state 64 F)(P:state 64 F->Prop).
Hypothesis Code:code start=guest_table.
Hypothesis Pmg:forall s t,memory t=memory s ->globals t=globals s ->P s ->P t.
Hypothesis Leaf:forall q u r t,reached_av W root start q u ->is_leaf q=true ->P u ->evaluate(q,u)=(r,t) ->P t.
Hypothesis GlobalRet:forall o f args s name h,reached_av W root start(panLang.Call o f args)s ->o=Some(Some(Global,name),h) ->
forall(u t:state 64 F) val,memory t=memory u ->globals t=globals u |+ (name,val) ->P u ->P t.
Hypothesis Fam:forall p s f args b ls rt o z,reached_av W root start p s ->W f=true ->calls_here p f args ->
entry_call s f args b ls rt ->P s ->evaluate(b,set_locals ls(dec_clock s))=(o,z) ->P z.






End RunInv.
End RunInv.

Module Qzfbb.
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
Import Qz6f Qzeb Qzd Qzf Qz4cf Qz4d4 Qzc4 Qz11.
Open Scope N_scope.
Import Qzb Qz1e Qz12c Qz12b Qz190 Qz136 Qz352 Qz960 Qz4ff.
Import Qz423 Qz1ba Qz9d Qz9c Qzb4 Qz22 Qz8e.
Import Qz972 Qz277 Qz27c Qz99 Qzc7 Qz1d0 Qza8 Qz278.
Import Qz982 Qze06 Qz27b Qz1d1 Qz24e Qz2e3 Qza1 Qza2 Qz4fe Qz2ce Qz36b Qz1db Qz209 Qzb0 Qz250 Qz34d Qz311 Qze07 Qz1e2.
Import Qze08.
Import alignment.
Import Qze09 Qzdac Qzdab Qz1dd Qz2ef Qz1e3 Qzaf Qz769 Qzda6 Qz191 Qz26 Qz96 Qz2d2 Qz4ae Qz2d0 Qze06 Qz15 Qz377 Qz1d0.
Import SourceSemantics Parameters.
Import Qze0a Qze05.
Import Qz4f7 Qze0c Qzddc Qzdd4 Qz1a0 Qz4f8.
Import Qz258 Qz18e Qzf0c Qzecf Qzf0e Qzdff Qze0d Qzf14 Qzf64 Qzf65 Qzf33 Qzf11 Qzf1f Qzddd Qzf67 Qz257 ProtectedGlobal Qza12 Qza0c Qza0f Qze32.
Import Qzf74 Qzf38 Qzf73 Qzf77 Qz2d4.
Import Qzf78 Qzda3.
Import Qzf76 Qzf75 Qzf57.
Import Qzf7b.
Import Qza0 Qza1.
Import Qzf7f Qz986 Qz490.
Import Qzf7d Qzf69 Qz279 Qz1d1 Qz24e Qzf7a.
Import Qzf80 Qz2da Qzf81 Qzf83 Qz30f Qz489.
Import Qzf85 Qzf9d.
Import Qzf9e Qzfa9.
Import Qzfac Qzfaa.
Import Qzfae.

Import Qz509 Qz795 Qz248 Qz423 Qz459.
Import Qzfb3 Qzfb2 Qzf9c.
Import Qzfb4 Qzfb1.
(* The expansion caller bound at the shared charge_with_memory path and op_mcopy: every reached
   extend_memory entry has expand_by < 2^38 (the quote from extend_memory_cost1 or _cost2). *)
Definition cm_roots:=[strlit "charge_with_memory";strlit "op_mcopy";strlit "copy_from_buffer";strlit "op_call";strlit "op_callcode";strlit "op_create";strlit "op_create2";strlit "op_delegatecall";strlit "op_extcodecopy";strlit "op_keccak";strlit "op_log";strlit "op_return";strlit "op_returndatacopy";strlit "op_revert";strlit "op_staticcall"].
Definition cm_helpers:=Eval vm_compute in List.filter(fun f=>negb(bool_decide(f=strlit "extend_memory")))
(grow_preparation 15 (List.flat_map(fun f=>match FLOOKUP guest_table f with Some(_,(b,_))=>source_callees b|None=>[] end)cm_roots)).
Definition cm_helper:=member_name cm_helpers.
Lemma cm_helpers_closed:forallb(excluded_entry expansion_mark cm_helper)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Fixpoint quote_path2(active:bool)(p:prog 64):bool:=
if excludes_site expansion_mark cm_helper p then true else negb(expansion_mark p) &&
match p with
|Seq a b=>framed quote_key a && quote_path2 active a && quote_path2 active b
|If _ a b=>quote_path2 active a &&quote_path2 active b
|Dec k _ _ b=>negb(bool_decide(k=quote_key)) &&quote_path2 active b
|DecCall k _ f _ b=>cm_helper f &&
(if bool_decide(k=quote_key) then (bool_decide(f=strlit "extend_memory_cost2")||bool_decide(f=strlit "extend_memory_cost1")) &&quote_path2 true b else quote_path2 active b)
|panLang.Call(Some(None,None)) f [RField i(Var Local k)]=>active &&bool_decide(f=strlit "extend_memory") &&(i=?1) &&bool_decide(k=quote_key)
|_=>false end.
Example cm_quote_sites:forallb(fun f=>match FLOOKUP guest_table f with Some(_,(b,_))=>quote_path2 false b|None=>false end)cm_roots=true.
Proof. vm_compute;reflexivity. Qed.
Lemma quote_bind_track1 {F}(s u:state 64 F) args b ls rt rv:
code s=guest_table ->Qz1d0.entry_call s(strlit "extend_memory_cost1")args b ls rt ->
evaluate(b,set_locals ls(dec_clock s))=(Some(panSem.Return rv),u) ->
tracks_quote true(set_var quote_key rv(set_locals(locals s)u)).
Proof.
intros C (vs & _ & L & _) Run _.
assert(Fn:FLOOKUP guest_table(strlit "extend_memory_cost1")=Some([(strlit "start",Comb[One;One;One;One]);(strlit "size",Comb[One;One;One;One])],(function_body guestFn_extend_memory_cost1,Comb[One;One])))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite C,Fn in L;destruct(_ && _)%bool in L;[injection L as <- _ _|discriminate L].
destruct(quote_one_size (set_locals ls(dec_clock s)) u _ C Run)as(f & d & -> & Bound);exists f,d;split;[cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity|lia].
Qed.


Theorem quote_path2_sound {F} p:forall active,quote_path2 active p=true ->forall(s t:state 64 F),
code s=guest_table ->tracks_quote active s ->reached p s expand_body t ->bounded_request t.
Proof.
induction p;intros active Check start0 t C Track At;
cbn[quote_path2]in Check;
match type of Check with context[excludes_site _ _ ?p]=>destruct(excludes_site expansion_mark cm_helper p)eqn:Free end;
try solve[exfalso;pose proof(excluded_reach _ _ cm_helpers_closed _ _ _ _ C Free At)as Bad;assert(Mark:expansion_mark expand_body=true)by reflexivity;congruence;discriminate];
rewrite andb_true_iff in Check;destruct Check as[Unmarked Check];try discriminate Check;
apply Bool.negb_true_iff in Unmarked;
destruct(reach_first _ _ _ _ At)as[(Eq & _)|(q & u & Step & More)];
try solve[subst;assert(Mark:expansion_mark expand_body=true)by reflexivity;congruence];
assert(Cu:code u=guest_table)by exact(child_code _ _ _ _ C Step);
repeat rewrite andb_true_iff in Check.
- destruct Check as[Dif Ok];apply distinct_operand in Dif;inversion Step;subst;eapply IHp;[exact Ok|exact Cu| |exact More].
apply(track_from_lookup active start0);[cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence|exact Track].
- destruct Check as[[Frame L] R];inversion Step;subst.
+ eapply IHp1;eassumption.
+ eapply IHp2;[exact R|exact Cu| |exact More]. apply(track_from_lookup active start0);[eapply framed_sound;[exact Frame|eassumption|exact Logic.I]|exact Track].
- destruct Check as[L R];inversion Step;subst;match type of More with reached(if ?g then _ else _)_ _ _=>destruct g end;[eapply IHp1|eapply IHp2];eassumption.
- destruct o as[[dst handler]|];try discriminate Check;destruct dst,handler;try discriminate Check.
repeat match type of Check with context[match ?x with _=>_ end]=>destruct x end;try discriminate Check.
repeat rewrite andb_true_iff in Check;destruct Check as[[[On Fn] Id] K];apply bool_decide_spec in Fn,K;apply N.eqb_eq in Id;subst;inversion Step;subst;eapply(projected_request start0 t);[exact C|exact Track|eassumption|exact More].
- destruct Check as[Allowed Rest];inversion Step;subst.
+ match goal with E:Qz1d0.entry_call _ _ _ _ _ _ |- _=>pose proof(excluded_body _ _ cm_helpers_closed _ _ _ _ _ _ C E Allowed)as Clean end.
exfalso;pose proof(excluded_reach _ _ cm_helpers_closed _ _ _ _ Cu Clean More)as Bad;assert(Mark:expansion_mark expand_body=true)by reflexivity;congruence;discriminate.
+ destruct(bool_decide(_=quote_key))eqn:Key in Rest.
* apply bool_decide_spec in Key;subst;apply andb_true_iff in Rest as[Fn Ok];apply orb_true_iff in Fn;eapply IHp;[exact Ok|exact Cu| |exact More].
destruct Fn as[Fn|Fn];apply bool_decide_spec in Fn;subst;[eapply quote_bind_track|eapply quote_bind_track1];eassumption.
* eapply IHp;[exact Rest|exact Cu| |exact More]. apply(track_from_lookup active start0);[cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[E|E];[subst;discriminate Key|reflexivity]|exact Track].
Qed.
(* Every direct extend_memory caller: its expand_by is an extend_memory_cost1/_cost2 quote. *)
Corollary cm_request_bound {F} f ps b sh(s t:state 64 F):In f cm_roots ->FLOOKUP guest_table f=Some(ps,(b,sh)) ->code s=guest_table ->
reached b s expand_body t ->bounded_request t.
Proof.
intros In Fn C R;pose proof cm_quote_sites as Q;apply List.forallb_forall with(x:=f)in Q;[|exact In].
cbn beta in Q;rewrite Fn in Q.
eapply(quote_path2_sound _ false Q);[exact C|intros Bad;discriminate Bad|exact R].
Qed.
(* With the frame-memory invariant (len <= cap, mem+cap <= frame_mem_ptr <= scratch_ptr <= scratchEnd) the
   bounded request gives em_run_fmi's caller bound len+expand_by < 2^40. *)
Lemma fmi_caller_bound(mem len cap fp sp d:word 64):w2n mem+w2n cap<=w2n fp ->w2n fp<=w2n sp ->w2n sp<=scratchEnd ->
w2n len<=w2n cap ->w2n d<274877906944 ->w2n len+w2n d<1099511627776 /\w2n cap<1099511627776.
Proof. intros;change scratchEnd with 2965299200 in *;lia. Qed.
End Qzfbb.

Module Qzfbc.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import asm.
Import panLang.
Import panSem panProps.
Import Qzb Qzc Qz16 Qz1e Qz25 Qz73 Qz71 Qz76 Qz77.
Open Scope N_scope.

Import Parameters SourceSemantics.
Import Qz1c Qz74 Qz8a.
Import Qz8b Qz8d.

Import string.
Import mlstring.
Import Qzf Qzd Qza.
Import Ast.

Import Qz17 Qz11 Qz12 Qz14 Qz13 Qz75 Qz16.
Import Qz8e Qz8f Qz1f.
Import Qz90 Qz22 Qz8a.
Import Qz10f Qz99.
Import Qz110.
Import backend_common.
Import Qzfaf Qz128 Qzb0 Qz197.
Import Qzfb0 Qz423.
Import Qzfb1 Qz35e.
Local Opaque guest_table evaluate.
Definition rounding_decision:prog 64:=match function_body guestFn_extend_memory_cost1 with
|DecCall _ _ _ _ (Seq _ (DecCall _ _ _ _ (DecCall _ _ _ _ (DecCall _ _ _ _ (Seq _ (Dec _ _ _ (DecCall _ _ _ _ (DecCall _ _ _ _ p))))))))=>p
|_=>panLang.Skip end.
Lemma rounded_expansion_extent {F}(s t:state 64 F) before after fee delta:
code s=guest_table ->has_word s(strlit "before")before ->has_word s(strlit "after")after ->
evaluate(rounding_decision,s)=(Some(panSem.Return(panSem.RStruct[ValWord fee;ValWord delta])),t) ->
fee<>gas_ceiling_word -> w2n after<=w2n before+w2n delta.
Proof.
intros C B A Run Fin.
unfold rounding_decision,function_body in Run;cbn[guestFn_extend_memory_cost1 body]in Run.
assert(G:eval s(Cmp NotLower(Var Local(strlit "before"))(Var Local(strlit "after")))=Some(ValWord(if w2n before <? w2n after then n2w 0 else n2w 1))).
{ cbn[eval];rewrite B,A;cbn[ValWord word_cmp];rewrite word_lo_w2n;destruct(_ <? _);reflexivity. }
pose proof(guard_return _ _ _ _ _ _ _ G Run)as Tail;destruct(N.ltb_spec(w2n before)(w2n after))as[L|L];[|lia].
quote_bind Tail C Args Look Child Next.
lazymatch type of Tail with evaluate(_,?st)=_=>let H:=fresh in assert(H:code st=guest_table)by assumption;quote_bind Tail H Args2 Look2 Child2 Next2 end.
destruct(split_quote_guard _ _ _ _ _ _ Tail)as[Max|(_ & Last)].
{ injection Max as <- <-;contradiction. }
apply returned_expression in Last.
assert(Keep:has_word mid0(strlit "after")after /\has_word mid0(strlit "before")before).
{ unfold mid0,mid,has_word;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto. }
destruct Keep as[Af Be].
lazymatch type of Last with eval _ (panLang.RStruct[?cost;_])=_=>remember cost as fe in Last;cbn[eval extra.OPT_MMAP]in Last;
rewrite Af,Be in Last;destruct(eval mid0 fe)as[costval|]in Last;[|discriminate Last] end.
injection Last as _ Eq;subst delta;rewrite word_sub_w2n by(apply WORD_LS;lia);lia.
Qed.
End Qzfbc.

Module Qzfbd.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import asm.
Import panLang.
Import panSem panProps.
Import Qzb Qzc Qz16 Qz1e Qz25 Qz73 Qz71 Qz76 Qz77.
Open Scope N_scope.

Import Parameters SourceSemantics.
Import Qz1c Qz74 Qz8a.
Import Qz8b Qz8d.

Import string.
Import mlstring.
Import Qzf Qzd Qza.
Import Ast.

Import Qz17 Qz11 Qz12 Qz14 Qz13 Qz75 Qz16.
Import Qz8e Qz8f Qz1f.
Import Qz90 Qz22 Qz8a.
Import Qz10f Qz99.
Import Qz110.
Import backend_common.
Import Qzfaf Qz128 Qzb0 Qz197.
Import Qzfb0 Qz423.
Import Qza8 Qzfb1 Qz35e.
Local Opaque guest_table evaluate.
Lemma nonsaturated_add_extent {F}(s t:state 64 F)x y out:
has_word s(strlit "a")x ->has_word s(strlit "b")y ->
evaluate(function_body guestFn_add_sat,s)=(Some(panSem.Return out),t) ->out<>ValWord gas_ceiling_word ->
exists sum,out=ValWord sum /\w2n sum=w2n x+w2n y.
Proof.
intros X Y E Fin;destruct (returned_decl _ _ _ _ _ _ _ E) as (sum & u & Val & Run & _).
destruct (addition_inputs _ _ _ _ Val) as (a & b & V & U & ->).
change (FLOOKUP (locals s) (strlit "a")=Some(ValWord a)) in V;rewrite X in V;injection V as <-.
change (FLOOKUP(locals s)(strlit "b")=Some(ValWord b))in U;rewrite Y in U;injection U as <-.
set (st:=set_var (strlit "s") (ValWord(x+y)%w) s) in *.
assert (A:has_word st (strlit "a") x) by (unfold st,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact X).
assert (S:has_word st (strlit "s") (x+y)%w) by (unfold st,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert (G:eval st (Cmp Lower (Var Local (strlit "s")) (Var Local (strlit "a")))=
Some(ValWord(if w2n (x+y)%w <? w2n x then n2w 1 else n2w 0))) by
(cbn [eval];rewrite S,A;cbn [ValWord word_cmp];rewrite word_lo_w2n;reflexivity).
pose proof (guard_return _ _ _ _ _ _ _ G Run) as branch;destruct (N.ltb_spec (w2n(x+y)%w) (w2n x)).
- change (Some(ValWord(n2w 18446744073709551615))=Some out) in branch;injection branch as <-.
contradiction.
- change (evaluate(panLang.Return (Var Local (strlit "s")),st)=(Some(panSem.Return out),u)) in branch.
apply returned_expression in branch;change (FLOOKUP (locals st) (strlit "s")=Some out) in branch;rewrite S in branch;injection branch as <-;exists(x+y)%w;split;[reflexivity|].
unfold word_add in *;rewrite w2n_n2w in *;pose proof(w2n_lt x)as Xb;pose proof(w2n_lt y)as Yb.
destruct(N.lt_ge_cases(w2n x+w2n y)(dimword 64))as[Fit|Over];[now apply N.mod_small|].
assert(W:(w2n x+w2n y)mod dimword 64=w2n x+w2n y-dimword 64).
{ replace(w2n x+w2n y)with((w2n x+w2n y-dimword 64)+1*dimword 64)at 1 by lia.
rewrite N.mod_add by lia;apply N.mod_small;lia. }
lia.
Qed.
End Qzfbd.

Module Qzfbe.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import asm.
Import panLang.
Import panSem panProps.
Import Qzb Qzc Qz16 Qz1e Qz25 Qz73 Qz71 Qz76 Qz77.
Open Scope N_scope.

Import Parameters SourceSemantics.
Import Qz1c Qz74 Qz8a.
Import Qz8b Qz8d.

Import string.
Import mlstring.
Import Qzf Qzd Qza.
Import Ast.

Import Qz17 Qz11 Qz12 Qz14 Qz13 Qz75 Qz16.
Import Qz8e Qz8f Qz1f.
Import Qz90 Qz22 Qz8a.
Import Qz10f Qz99.
Import Qz110.
Import backend_common.
Import Qzfaf Qz128 Qzb0 Qz197.
Import Qzfb0 Qz423.
Import Qzfb1 Qz35e.
Local Opaque guest_table evaluate.
Import Qzfbc.
Import Qzfbd.
Lemma ceil32_result_multiple {F}(s t:state 64 F)x z:
code s=guest_table ->has_word s(strlit "v")x ->evaluate(function_body guestFn_ceil32,s)=(Some(panSem.Return(ValWord z)),t) ->
z<>gas_ceiling_word ->w2n z mod 32=0.
Proof.
intros C X Run Fin;destruct(returned_decl _ _ _ _ _ _ _ Run)as(rem & u & Read & Tail & _).
cbn[eval extra.OPT_MMAP]in Read;rewrite X in Read.
change(Some(ValWord(n2w(N.land(w2n x)(N.ones 5))))=Some rem)in Read;rewrite N.land_ones in Read;change(2^5)with 32 in Read;injection Read as <-.
lazymatch type of Tail with evaluate(_,?en)=_=>set(st:=en)in Tail end.
set(r:=w2n x mod 32);assert(R:r<32)by(apply N.mod_lt;discriminate).
assert(V:has_word st(strlit "v")x)by(unfold st,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact X).
assert(Rem:has_word st(strlit "r")(n2w r))by reflexivity.
lazymatch type of Tail with evaluate(Seq(If ?g _ _) _,_)=_=>assert(G:eval st g=Some(ValWord(if bool_decide(n2w r=n2w 0:>word 64)then n2w 1 else n2w 0)))by(cbn[eval];rewrite Rem;reflexivity) end.
pose proof(guard_return _ _ _ _ _ _ _ G Tail)as Path;destruct(bool_decide _)eqn:Z.
- change(FLOOKUP(locals st)(strlit "v")=Some(ValWord z))in Path;rewrite V in Path;injection Path as <-.
apply bool_decide_spec in Z;apply(f_equal w2n)in Z;rewrite w2n_n2w,N.mod_small in Z by(change(dimword 64)with 18446744073709551616;lia);exact Z.
- destruct(returned_bind_state _ _ _ _ _ _ _ _ Path)as(vs & pc & ls & sh & val & mid & last & Args & L & Body & End & _).
cbn[extra.OPT_MMAP eval]in Args;rewrite V,Rem in Args;injection Args as <-.
assert(D:FLOOKUP guest_table(strlit "add_sat")=Some([(strlit "a",One);(strlit "b",One)],(function_body guestFn_add_sat,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;change(code st)with(code s)in L;rewrite C,D in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
apply returned_expression in End;cbn[eval set_var set_locals locals]in End;rewrite FLOOKUP_UPDATE in End;injection End as ->.
lazymatch type of Body with evaluate(_,?en)=_=>destruct(nonsaturated_add_extent en mid x ((n2w 32)-(n2w r))%w (ValWord z) eq_refl eq_refl Body ltac:(intro Eq;injection Eq as Eq;contradiction))as(w & Eq & Exact)end.
injection Eq as <-;assert(Rw:w2n(n2w r:word 64)=r)by(rewrite w2n_n2w;apply N.mod_small;change(dimword 64)with 18446744073709551616;lia).
rewrite word_sub_w2n in Exact by(apply WORD_LS;rewrite Rw;change(r<=32);lia).
rewrite Rw in Exact;change(w2n(n2w 32:word 64))with 32 in Exact.
pose proof(N.div_mod (w2n x) 32 ltac:(discriminate))as Parts;fold r in Parts.
replace(w2n z)with((w2n x/32+1)*32)by lia;apply N.mod_mul;discriminate.
Qed.
End Qzfbe.

Module Qzfbf.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import asm.
Import panLang.
Import panSem panProps.
Import Qzb Qzc Qz16 Qz1e Qz25 Qz73 Qz71 Qz76 Qz77.
Open Scope N_scope.

Import Parameters SourceSemantics.
Import Qz1c Qz74 Qz8a.
Import Qz8b Qz8d.

Import string.
Import mlstring.
Import Qzf Qzd Qza.
Import Ast.

Import Qz17 Qz11 Qz12 Qz14 Qz13 Qz75 Qz16.
Import Qz8e Qz8f Qz1f.
Import Qz90 Qz22 Qz8a.
Import Qz10f Qz99.
Import Qz110.
Import backend_common.
Import Qzfaf Qz128 Qzb0 Qz197.
Import Qzfb0 Qz423.
Import Qzfbe Qzfb1.
Local Opaque guest_table evaluate.
Lemma called_ceil_multiple {F}(s mid:state 64 F)vs pc ls rt val:
code s=guest_table ->lookup_code(code s)(strlit "ceil32")vs=Some(pc,(ls,rt)) ->
evaluate(pc,set_locals ls(dec_clock s))=(Some(panSem.Return val),mid) ->
forall z,val=ValWord z ->z<>gas_ceiling_word ->w2n z mod 32=0.
Proof.
intros C L Body z -> Fin.
assert(D:FLOOKUP guest_table(strlit "ceil32")=Some([(strlit "v",One)],(function_body guestFn_ceil32,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite C,D in L;destruct(_ && _)%bool eqn:Test in L;[injection L as <- <- <-|discriminate L].
apply Bool.andb_true_iff in Test as[_ Types];apply bool_decide_spec in Types.
inversion Types as[|? arg ? rest Shape More];subst;inversion More;subst.
destruct arg as[[x]| |];try discriminate Shape.
lazymatch type of Body with evaluate(_,?en)=_=>exact(ceil32_result_multiple en mid x z C eq_refl Body Fin)end.
Qed.
Theorem aligned_single_expansion {F}(s t:state 64 F)rv:
code s=guest_table ->evaluate(function_body guestFn_extend_memory_cost1,s)=(Some(panSem.Return rv),t) ->exists fee delta:word 64,rv=panSem.RStruct[ValWord fee;ValWord delta] /\w2n delta mod 32=0.
Proof.
intros C Run;unfold function_body in Run;cbn[guestFn_extend_memory_cost1 body]in Run.
Ltac step_quote H:=lazymatch type of H with evaluate(DecCall _ _ _ _ _,?s)=_=>let G:=fresh "G" in assert(G:code s=guest_table)by assumption;
let A:=fresh in let L:=fresh in let B:=fresh in let T:=fresh in quote_bind H G A L B T end.
step_quote Run;quote_zero Run.
step_quote Run;step_quote Run;step_quote Run;quote_zero Run.
destruct(returned_decl _ _ _ _ _ _ _ Run)as(curval & curout & Read & Tail & _);clear Run;rename Tail into Run.
lazymatch type of Run with evaluate(_,?st)=_=>let en:=fresh in set(en:=st)in Run;assert(code en=guest_table)by assumption end.
lazymatch type of Run with evaluate(_,?st)=_=>assert(C1:code st=guest_table)by assumption end.
quote_bind Run C1 ArgsB LookB CallB TailB.
lazymatch type of Run with evaluate(_,?st)=_=>assert(C2:code st=guest_table)by assumption end.
quote_bind Run C2 ArgsA LookA CallA TailA;quote_zero Run.
lazymatch goal with H:eval ?st(Cmp NotLower ?x ?y)=_ |- _=>destruct(words_not_lower_skipped st x y H)as(before & after & Bef & Aft & Lt)end.
lazymatch type of Run with evaluate(_,?st)=_=>assert(CostCode:code st=guest_table)by assumption end.
quote_bind Run CostCode Args Look Cost Tail.
cbn[extra.OPT_MMAP]in Args;rewrite Aft in Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "memory_gas_cost")=Some([(strlit "size",One)],(function_body guestFn_memory_gas_cost,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite CostCode,Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Run with evaluate(_,?st)=_=>assert(CostCode2:code st=guest_table)by assumption end.
quote_bind Run CostCode2 Args2 Look2 Cost2 Tail2.
quote_zero Run.
lazymatch type of Cost with evaluate(_,?en)=(Some(panSem.Return ?ca),_)=>assert(Finite:ca<>ValWord gas_ceiling_word)by(
intro Same;subst ca;match goal with H:eval ?st(Cmp Equal _ _)=Some(ValWord(n2w 0)) |- _=>unfold st in H;cbn[eval set_var set_locals locals]in H;rewrite !FLOOKUP_UPDATE in H;cbn in H;try discriminate H;
match type of H with context[FLOOKUP(locals ?mid)_]=>unfold mid in H;cbn[set_var set_locals locals]in H;rewrite FLOOKUP_UPDATE in H;discriminate H end end);
pose proof(nonsaturated_memory_size en _ after _ CostCode eq_refl Cost Finite)as Bound end.
apply returned_expression in Run.
lazymatch type of Run with eval ?st _=_=>set(last:=st)in Run end.
assert(Bindings:eval last(Var Local(strlit "after"))=Some(ValWord after) /\ eval last(Var Local(strlit "before"))=Some(ValWord before)).
{ unfold last,mid6,mid5;cbn[eval set_var set_locals locals];rewrite !FLOOKUP_UPDATE;cbn[eval]in Aft,Bef;split;assumption. }
destruct Bindings as[Af Be].
lazymatch type of Run with eval _ (panLang.RStruct[?fee;?delta])=_=>remember fee as fe in Run;cbn[eval extra.OPT_MMAP]in Run;
cbn[eval]in Af,Be;rewrite Af,Be in Run;destruct(eval last fe)as[[[f]| |]|]eqn:FE;try discriminate Run;
try (subst fe;cbn[eval extra.OPT_MMAP]in FE;repeat match type of FE with context[FLOOKUP ?m ?k]=>destruct(FLOOKUP m k)as[[[?]| |]|]end;discriminate FE) end.
injection Run as <-;exists f,(after-before)%w;split;[reflexivity|].
assert(Nonsat:forall w:word 64,w2n w<=w2n after ->w<>gas_ceiling_word).
{ intros w Wle ->;change(18446744073709551615<=w2n after)in Wle;lia. }
assert(BA:w2n before mod 32=0).
{ eapply(called_ceil_multiple _ _ _ _ _ _ _ C1 LookB CallB before);[|apply Nonsat;lia].
cbn[eval]in Bef;unfold mid4,mid3 in Bef;cbn[set_var set_locals locals]in Bef;rewrite !FLOOKUP_UPDATE in Bef;injection Bef as BeforeEq;exact BeforeEq. }
assert(AA:w2n after mod 32=0).
{ eapply(called_ceil_multiple _ _ _ _ _ _ _ C2 LookA CallA after);[|apply Nonsat;lia].
cbn[eval]in Aft;unfold mid4 in Aft;cbn[set_var set_locals locals]in Aft;rewrite FLOOKUP_UPDATE in Aft;injection Aft as AfterEq;exact AfterEq. }
rewrite word_sub_w2n by(apply WORD_LS;lia).
pose proof(N.div_mod (w2n before)32 ltac:(discriminate));pose proof(N.div_mod (w2n after)32 ltac:(discriminate)).
replace(w2n after-w2n before)with((w2n after/32-w2n before/32)*32)by lia;apply N.mod_mul;discriminate.
Qed.
End Qzfbf.

Module Qzfc0.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import asm.
Import panLang.
Import panSem panProps.
Import Qzb Qzc Qz16 Qz1e Qz25 Qz73 Qz71 Qz76 Qz77.
Open Scope N_scope.

Import Parameters SourceSemantics.
Import Qz1c Qz74 Qz8a.
Import Qz8b Qz8d.

Import string.
Import mlstring.
Import Qzf Qzd Qza.
Import Ast.

Import Qz17 Qz11 Qz12 Qz14 Qz13 Qz75 Qz16.
Import Qz8e Qz8f Qz1f.
Import Qz90 Qz22 Qz8a.
Import Qz10f Qz99.
Import Qz110.
Import backend_common.
Import Qzfaf Qz128 Qzb0 Qz197.
Import Qzfb0 Qz423.
Import Qzfb1 Qz2c1 Qz9c Qz9d.
Import Qzfb2 Qzfbf.
(* Alignment of the quoted expansion: extend_memory_cost2's delta is the sum of two aligned cost1
   deltas (or one of them on an early return), so it is a multiple of 32. *)
Definition aligned_expansion (v:panSem.v 64):=exists fee delta:word 64,
v=panSem.RStruct[ValWord fee;ValWord delta] /\w2n delta<274877906944 /\w2n delta mod 32=0.
Lemma bind_aligned_quote {F}(s t:state 64 F)k sh es p rv:
code s=guest_table ->evaluate(DecCall k sh(strlit "extend_memory_cost1")es p,s)=(Some(panSem.Return rv),t) ->
exists f d (mid last:state 64 F),w2n d<137438953472 /\w2n d mod 32=0 /\code mid=guest_table /\locals mid=locals s |+ (k,panSem.RStruct[ValWord f;ValWord d]) /\evaluate(p,mid)=(Some(panSem.Return rv),last).
Proof.
intros C Run;destruct(returned_bind_state _ _ _ _ _ _ _ _ Run)as(vs & pc & ls & rt & val & z & u & Args & Look & Body & Tail & _).
assert(Fn:FLOOKUP guest_table(strlit "extend_memory_cost1")=Some([(strlit "start",Comb[One;One;One;One]);(strlit "size",Comb[One;One;One;One])],(function_body guestFn_extend_memory_cost1,Comb[One;One])))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite C,Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Body with evaluate(_,?en)=_=>assert(Ce:code en=guest_table)by exact C end.
destruct(quote_one_size _ _ _ Ce Body)as(f & d & -> & Bound).
destruct(aligned_single_expansion _ _ _ Ce Body)as(f' & d' & Eq & Ald);injection Eq as <- <-.
lazymatch type of Tail with evaluate(_,?mid)=_=>exists f,d,mid,u end;repeat split;try assumption.
change(code z=guest_table);rewrite(evaluate_code_invariant _ _ _ _ Body);exact C.
Qed.
Theorem aligned_two_expansion {F}(s t:state 64 F) rv:code s=guest_table ->
evaluate(function_body guestFn_extend_memory_cost2,s)=(Some(panSem.Return rv),t) ->aligned_expansion rv.
Proof.
intros C Run;destruct(bind_aligned_quote _ _ _ _ _ _ _ C Run)as(a & x & m & u & X & AX & Cm & Lm & Tail).
assert(A:FLOOKUP(locals m)(strlit "a")=Some(panSem.RStruct[ValWord a;ValWord x]))by(rewrite Lm,FLOOKUP_UPDATE;reflexivity).
apply split_quote_guard in Tail as[Early|(_ & Tail)].
{ change(FLOOKUP(locals m)(strlit "a")=Some rv)in Early;rewrite A in Early;injection Early as <-;exists a,x;split;[reflexivity|split;[lia|exact AX]]. }
destruct(returned_decl _ _ _ _ _ _ _ Tail)as(saved & q & Read & B & _).
lazymatch type of B with evaluate(Seq ?store _,?en)=_=>set(entry:=en)in B;destruct(returning_sequence store _ _ _ _ eq_refl B)as(v & First & After)end.
assert(Cv:code v=guest_table)by(rewrite(evaluate_code_invariant _ _ _ _ First);exact Cm).
destruct(bind_aligned_quote _ _ _ _ _ _ _ Cv After)as(b & y & m2 & u2 & Y & AY & Cm2 & Lm2 & Rest).
lazymatch type of Rest with evaluate(Seq ?store _,_)=_=>destruct(returning_sequence store _ _ _ _ eq_refl Rest)as(fin & Second & Last)end.
pose proof(proj1(store_keeps_bindings _ _ _ _ First))as Lv.
pose proof(proj1(store_keeps_bindings _ _ _ _ Second))as Lf.
assert(Pairs:FLOOKUP(locals fin)(strlit "a")=Some(panSem.RStruct[ValWord a;ValWord x]) /\FLOOKUP(locals fin)(strlit "b")=Some(panSem.RStruct[ValWord b;ValWord y])).
{ rewrite Lf,Lm2,Lv;unfold entry;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto. }
destruct Pairs as[Af Bf];apply split_quote_guard in Last as[Early|(_ & Last)].
{ change(FLOOKUP(locals fin)(strlit "b")=Some rv)in Early;rewrite Bf in Early;injection Early as <-;exists b,y;split;[reflexivity|split;[lia|exact AY]]. }
apply returned_expression in Last;cbn[eval extra.OPT_MMAP]in Last;rewrite Af,Bf in Last.
change(Some(panSem.RStruct[ValWord(a+(b+n2w 0))%w;ValWord(x+(y+n2w 0))%w])=Some rv)in Last.
rewrite !(proj1 WORD_ADD_0) in Last;injection Last as <-;exists(a+b)%w,(x+y)%w;split;[reflexivity|].
assert(W:w2n(x+y)%w=w2n x+w2n y)by(unfold word_add;rewrite w2n_n2w;apply N.mod_small;change(dimword 64)with 18446744073709551616;lia).
rewrite W;split;[lia|rewrite N.Div0.add_mod,AX,AY;reflexivity].
Qed.
End Qzfc0.

Module Qzfc1.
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
Import Qz6f Qzeb Qzd Qzf Qz4cf Qz4d4 Qzc4 Qz11.
Open Scope N_scope.
Import Qzb Qz1e Qz12c Qz12b Qz190 Qz136 Qz352 Qz960 Qz4ff.
Import Qz423 Qz1ba Qz9d Qz9c Qzb4 Qz22 Qz8e.
Import Qz972 Qz277 Qz27c Qz99 Qzc7 Qz1d0 Qza8 Qz278.
Import Qz982 Qze06 Qz27b Qz1d1 Qz24e Qz2e3 Qza1 Qza2 Qz4fe Qz2ce Qz36b Qz1db Qz209 Qzb0 Qz250 Qz34d Qz311 Qze07 Qz1e2.
Import Qze08.
Import alignment.
Import Qze09 Qzdac Qzdab Qz1dd Qz2ef Qz1e3 Qzaf Qz769 Qzda6 Qz191 Qz26 Qz96 Qz2d2 Qz4ae Qz2d0 Qze06 Qz15 Qz377 Qz1d0.
Import SourceSemantics Parameters.
Import Qze0a Qze05.
Import Qz4f7 Qze0c Qzddc Qzdd4 Qz1a0 Qz4f8.
Import Qz258 Qz18e Qzf0c Qzecf Qzf0e Qzdff Qze0d Qzf14 Qzf64 Qzf65 Qzf33 Qzf11 Qzf1f Qzddd Qzf67 Qz257 ProtectedGlobal Qza12 Qza0c Qza0f Qze32.
Import Qzf74 Qzf38 Qzf73 Qzf77 Qz2d4.
Import Qzf78 Qzda3.
Import Qzf76 Qzf75 Qzf57.
Import Qzf7b.
Import Qza0 Qza1.
Import Qzf7f Qz986 Qz490.
Import Qzf7d Qzf69 Qz279 Qz1d1 Qz24e Qzf7a.
Import Qzf80 Qz2da Qzf81 Qzf83 Qz30f Qz489.
Import Qzf85 Qzf9d.
Import Qzf9e Qzfa9.
Import Qzfac Qzfaa.
Import Qzfae.

Import Qz509 Qz795 Qz248 Qz423 Qz459.
Import Qzfb3 Qzfb2 Qzf9c.
Import Qzfb4 Qzfb1.
Import Qzfbb Qzfc0 Qzfbf.
(* Alignment at reached quote paths: every extend_memory entry reached from one of the 15 direct
   callers has expand_by < 2^38 and a multiple of 32 (the quote from extend_memory_cost1/_cost2). *)
Definition tracks_aligned {F}(active:bool)(s:state 64 F):=active=true ->
exists fee d,FLOOKUP(locals s)quote_key=Some(panSem.RStruct[ValWord fee;ValWord d]) /\w2n d<274877906944 /\w2n d mod 32=0.
Definition aligned_request {F}(s:state 64 F):=exists d,has_word s(strlit "expand_by")d /\w2n d<274877906944 /\w2n d mod 32=0.
Lemma aligned_lookup {F}active(s t:state 64 F):
FLOOKUP(locals t)quote_key=FLOOKUP(locals s)quote_key ->tracks_aligned active s ->tracks_aligned active t.
Proof. intros E H On;destruct(H On)as(f & d & Pair & Bound);exists f,d;rewrite E;exact(conj Pair Bound). Qed.
Lemma aligned_bind2 {F}(s u:state 64 F) args b ls rt rv:
code s=guest_table ->Qz1d0.entry_call s(strlit "extend_memory_cost2")args b ls rt ->
evaluate(b,set_locals ls(dec_clock s))=(Some(panSem.Return rv),u) ->
tracks_aligned true(set_var quote_key rv(set_locals(locals s)u)).
Proof.
intros C (vs & _ & L & _) Run _.
assert(Fn:FLOOKUP guest_table(strlit "extend_memory_cost2")=Some([(strlit "s1",Comb[One;One;One;One]);(strlit "n1",Comb[One;One;One;One]);(strlit "s2",Comb[One;One;One;One]);(strlit "n2",Comb[One;One;One;One])],(function_body guestFn_extend_memory_cost2,Comb[One;One])))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite C,Fn in L;destruct(_ && _)%bool in L;[injection L as <- _ _|discriminate L].
destruct(aligned_two_expansion(set_locals ls(dec_clock s))u _ C Run)as(f & d & -> & Bound & Al);exists f,d;
split;[cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity|exact(conj Bound Al)].
Qed.
Lemma aligned_bind1 {F}(s u:state 64 F) args b ls rt rv:
code s=guest_table ->Qz1d0.entry_call s(strlit "extend_memory_cost1")args b ls rt ->
evaluate(b,set_locals ls(dec_clock s))=(Some(panSem.Return rv),u) ->
tracks_aligned true(set_var quote_key rv(set_locals(locals s)u)).
Proof.
intros C (vs & _ & L & _) Run _.
assert(Fn:FLOOKUP guest_table(strlit "extend_memory_cost1")=Some([(strlit "start",Comb[One;One;One;One]);(strlit "size",Comb[One;One;One;One])],(function_body guestFn_extend_memory_cost1,Comb[One;One])))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite C,Fn in L;destruct(_ && _)%bool in L;[injection L as <- _ _|discriminate L].
destruct(quote_one_size(set_locals ls(dec_clock s))u _ C Run)as(f & d & -> & Bound).
destruct(aligned_single_expansion(set_locals ls(dec_clock s))u _ C Run)as(f' & d' & Eq & Al);injection Eq as <- <-.
exists f,d;split;[cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity|split;[lia|exact Al]].
Qed.
Lemma aligned_projected {F}(s t:state 64 F)b ls rt:code s=guest_table ->tracks_aligned true s ->
Qz1d0.entry_call s(strlit "extend_memory")[quote_arg]b ls rt ->
reached b(set_locals ls(dec_clock s))expand_body t ->aligned_request t.
Proof.
intros C T (vs & Args & L & _) At;destruct(T eq_refl)as(f & d & P & Bound & Al).
cbn[quote_arg extra.OPT_MMAP eval]in Args;rewrite P in Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "extend_memory")=Some([(strlit "expand_by",One)],(expand_body,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite C,Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of At with reached _ ?en _ _=>rewrite <-(expansion_entry_unique en t C At)end;exists d;split;[reflexivity|exact(conj Bound Al)].
Qed.
Local Opaque expansion_mark excludes_site expand_body.
Theorem aligned_path_sound {F} p:forall active,quote_path2 active p=true ->forall(s t:state 64 F),
code s=guest_table ->tracks_aligned active s ->reached p s expand_body t ->aligned_request t.
Proof.
induction p;intros active Check start0 t C Track At;
cbn[quote_path2]in Check;
match type of Check with context[excludes_site _ _ ?p]=>destruct(excludes_site expansion_mark cm_helper p)eqn:Free end;
try solve[exfalso;pose proof(excluded_reach _ _ cm_helpers_closed _ _ _ _ C Free At)as Bad;assert(Mark:expansion_mark expand_body=true)by reflexivity;congruence;discriminate];
rewrite andb_true_iff in Check;destruct Check as[Unmarked Check];try discriminate Check;
apply Bool.negb_true_iff in Unmarked;
destruct(reach_first _ _ _ _ At)as[(Eq & _)|(q & u & Step & More)];
try solve[subst;assert(Mark:expansion_mark expand_body=true)by reflexivity;congruence];
assert(Cu:code u=guest_table)by exact(child_code _ _ _ _ C Step);
repeat rewrite andb_true_iff in Check.
- destruct Check as[Dif Ok];apply distinct_operand in Dif;inversion Step;subst;eapply IHp;[exact Ok|exact Cu| |exact More].
apply(aligned_lookup active start0);[cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence|exact Track].
- destruct Check as[[Frame L] R];inversion Step;subst.
+ eapply IHp1;eassumption.
+ eapply IHp2;[exact R|exact Cu| |exact More]. apply(aligned_lookup active start0);[eapply framed_sound;[exact Frame|eassumption|exact Logic.I]|exact Track].
- destruct Check as[L R];inversion Step;subst;match type of More with reached(if ?g then _ else _)_ _ _=>destruct g end;[eapply IHp1|eapply IHp2];eassumption.
- destruct o as[[dst handler]|];try discriminate Check;destruct dst,handler;try discriminate Check.
repeat match type of Check with context[match ?x with _=>_ end]=>destruct x end;try discriminate Check.
repeat rewrite andb_true_iff in Check;destruct Check as[[[On Fn] Id] K];apply bool_decide_spec in Fn,K;apply N.eqb_eq in Id;subst;inversion Step;subst;eapply(aligned_projected start0 t);[exact C|exact Track|eassumption|exact More].
- destruct Check as[Allowed Rest];inversion Step;subst.
+ match goal with E:Qz1d0.entry_call _ _ _ _ _ _ |- _=>pose proof(excluded_body _ _ cm_helpers_closed _ _ _ _ _ _ C E Allowed)as Clean end.
exfalso;pose proof(excluded_reach _ _ cm_helpers_closed _ _ _ _ Cu Clean More)as Bad;assert(Mark:expansion_mark expand_body=true)by reflexivity;congruence;discriminate.
+ destruct(bool_decide(_=quote_key))eqn:Key in Rest.
* apply bool_decide_spec in Key;subst;apply andb_true_iff in Rest as[Fn Ok];apply orb_true_iff in Fn;eapply IHp;[exact Ok|exact Cu| |exact More].
destruct Fn as[Fn|Fn];apply bool_decide_spec in Fn;subst;[eapply aligned_bind2|eapply aligned_bind1];eassumption.
* eapply IHp;[exact Rest|exact Cu| |exact More]. apply(aligned_lookup active start0);[cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[E|E];[subst;discriminate Key|reflexivity]|exact Track].
Qed.
Corollary cm_aligned_request {F} f ps b sh(s t:state 64 F):In f cm_roots ->FLOOKUP guest_table f=Some(ps,(b,sh)) ->code s=guest_table ->
reached b s expand_body t ->aligned_request t.
Proof.
intros In Fn C R;pose proof cm_quote_sites as Q;apply List.forallb_forall with(x:=f)in Q;[|exact In].
cbn beta in Q;rewrite Fn in Q.
eapply(aligned_path_sound _ false Q);[exact C|intros Bad;discriminate Bad|exact R].
Qed.
End Qzfc1.

Module Qzfc2.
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
Import SourceSemantics Parameters.
Import Qzd Qzf Qzb Qz1e Qz96 Qz12c Qz327 Qz136 Qz18e Qz2d0 Qz955 Qz255 Qz956.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qzeff.
Import Qzfb6 Qzfb7.
(* Memory-length alignment along the frame stack: [ev+32] mod 32 = 0 for the running frame and every
   suspended parent. Companion to chain_fmi (same link geometry), with keep/pop/push transfers taking
   the same memory premises as pop_transfer/push_transfer. *)
Definition len_aligned {F}(s:state 64 F)(ev:word 64):=exists len:word 64,gas_cell s ev 32=panSem.Word len /\w2n len mod 32=0.
Inductive chain_aligned {F}(s:state 64 F)(base:word 64):word 64->word 64->Prop:=
| al_base ev:chain_aligned s base base ev
| al_link rec ev parent prev:w2n rec+104<=w2n ev ->frame_record ev ->w2n ev+280<=w2n prev ->
w2n prev+104<=w2n parent ->frame_record parent ->
gas_cell s rec 0=panSem.Word parent ->gas_cell s rec 8=panSem.Word prev ->
len_aligned s parent ->chain_aligned s base prev parent ->chain_aligned s base rec ev.
Lemma len_aligned_keep {F}(s t:state 64 F) ev:len_aligned s ev ->memory t(ev+n2w 32)%w=memory s(ev+n2w 32)%w ->len_aligned t ev.
Proof. intros(len & L & A)K;exists len;unfold gas_cell in *;rewrite K;exact(conj L A). Qed.
Lemma chain_aligned_keep {F}(s t:state 64 F) base rec ev:chain_aligned s base rec ev ->
(forall a,marked_cells rec ev a ->memory t a=memory s a) ->chain_aligned t base rec ev.
Proof.
intros Ch;induction Ch as[ev|rec ev parent prev B R G1 G2 Rp P V La Tail IH];intros Keep;[constructor|].
destruct(frame_record_room ev R)as(Hi & _);destruct(frame_record_room parent Rp)as(Hp & _).
assert(Cell:forall k,k<=16 ->gas_cell t rec k=gas_cell s rec k).
{ intros k Kk;unfold gas_cell;apply Keep;unfold marked_cells,stack_cells;rewrite(cell_offset rec ev k R B ltac:(lia));lia. }
apply(al_link t base rec ev parent prev B R G1 G2 Rp);try(rewrite Cell by lia;assumption).
- apply(len_aligned_keep s t parent La);apply Keep;left;right;
rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;change scratchEnd with 2965299200 in Hp;lia);lia.
- apply IH;intros a A;apply Keep;left;right;destruct A as[[In|Far]|In];change scratchEnd with 2965299200 in *;lia.
Qed.




(* Frame opening: frame_new sets [child+32] = 0. *)
Lemma fresh_len_aligned {F}(t:state 64 F) child:gas_cell t child 32=panSem.Word(n2w 0) ->len_aligned t child.
Proof. intro Z;exists(n2w 0);split;[exact Z|reflexivity]. Qed.
(* Expansion: [ev+32] = len + x with len and x aligned and no wrap. *)
End Qzfc2.

Module Qzfc3.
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
Import Qzd Qzf Qzb Qz99 Qzc4 Qzb0 Qz135 Qzc7 Qz1d6 Qz128 Qzd9 Qz166 Qz171 Qz12c Qzfa.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1d7.
Import Qz98 Qz8e Qz18e.
Import Qz1d8 Qz9d Qz9c Qz129 Qz13a Qza8 Qz1d9 Qz136 Qzb4.
Import Qz1da Qz133 Qz162.
Import MessageFields Qz9a Qz96 Qz8a.
Import alignment.
Import Qz25b Qz1c6.
Import Qz25c Qz25d.
Import Qz1e.
Import Qzaf Qz9b.
Import Parameters.
Import Qz25f.
Lemma frame_allocation_end {F}(s t:state 64 F)fp sp n rv:code s=guest_table ->
FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) ->FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) ->
w2n fp<=w2n sp ->w2n sp<=scratchEnd ->has_word s(strlit "n")n ->
evaluate(function_body guestFn_frame_mem_alloc,s)=(Some(panSem.Return rv),t) ->
rv=ValWord fp /\memory t=memory s /\globals t=globals s |+ (strlit "frame_mem_ptr",ValWord(heap_next fp n)) /\
w2n fp+w2n n<=w2n(heap_next fp n)<=w2n sp.
Proof.
intros C Fp Sp Order End Arg E.
destruct(returned_decl _ _ _ _ _ _ _ E) as (pv & u & P & First & ->).
change(FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some pv) in P;rewrite Fp in P;injection P as <-.
apply after_trap_guard in First;[|exact C];destruct First as (Test & Next).
destruct(cmp_lower_false _ _ _ Test) as (avail & req & Diff & Narg & Enough).
destruct(subtract_inputs _ _ _ _ Diff) as (lim & p & High & Plocal & ->).
change(FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord lim)) in High;rewrite Sp in High;injection High as <-.
cbn [eval set_var set_locals locals] in Plocal,Narg;rewrite FLOOKUP_UPDATE in Plocal,Narg;injection Plocal as <-.
change(FLOOKUP(locals s)(strlit "n")=Some(ValWord req)) in Narg;rewrite Arg in Narg;injection Narg as <-.
destruct(returned_decl _ _ _ _ _ _ _ Next) as (qv & v & Calc & Second & ->).
cbn [eval extra.OPT_MMAP set_var set_locals locals] in Calc;rewrite !FLOOKUP_UPDATE in Calc;cbn in Calc;rewrite Arg in Calc.
assert(Q:qv=ValWord(heap_next fp n)) by(unfold heap_next;rewrite align_bitwise_and;injection Calc as <-;reflexivity).
subst qv;apply after_trap_guard in Second;[|exact C];destruct Second as (Test2 & Done).
destruct(cmp_lower_false _ _ _ Test2) as (z & q & High2 & Qlocal & Cap).
change(FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord z)) in High2;rewrite Sp in High2;injection High2 as <-.
cbn [eval set_var set_locals locals] in Qlocal;rewrite FLOOKUP_UPDATE in Qlocal;injection Qlocal as <-.
apply(arena_pointer_finish _ _ _ fp (heap_next fp n) _) in Done;
try solve[unfold has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity].
destruct Done as(Rv & Mem & G);repeat split;try assumption;exact(rounded_frame_growth fp n sp Order End Enough).
Qed.
End Qzfc3.

Module Qzfc4.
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
Import Qzd Qzf Qzb Qz99 Qzc4 Qzb0 Qz135 Qzc7 Qz1d6 Qz128 Qzd9 Qz166 Qz171 Qz12c Qzfa.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1d7.
Import Qz98 Qz8e Qz18e.
Import Qz1d8 Qz9d Qz9c Qz129 Qz13a Qza8 Qz1d9 Qz136 Qzb4.
Import Qz1da Qz133 Qz162.
Import MessageFields Qz9a Qz96 Qz8a.
Import alignment.
Import Qz25b Qz1c6.
Import Qz25c Qz25d.
Import Qz2ca Qz2c7 Qz2c9.
Definition after_bitmap:=match after_header with DecCall _ _ _ _ (Seq _ tail)=>tail|_=>panLang.Skip end.
Import Qz1e.
Import Qz36e Qz2d0 Qz2cd.
Import Qz4d8 Qz4da.
Import Qz4db.
Import Qz4dc.
Theorem returned_buffer_fields_kept {F} (s t:state 64 F) e msg fp sp ret :
mapped s ->has_word s(strlit "e")e ->has_word s(strlit "msg")msg ->
FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) ->
FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) ->
w2n fp<=w2n sp ->w2n sp<=w2n e ->w2n e+280<=dimword 64 ->
evaluate(after_header,s)=(Some(panSem.Return ret),t) ->
scratch_below t fp sp /\forall i,i<80 ->gas_cell t e i=gas_cell s e i.
Proof.
intros Map De Sr Fp Sp Order Below Room E;pose proof(proj1 Map) as C.
destruct (returned_bind_state _ _ _ _ _ _ _ _ E) as (vs & pc & ls & sh & rv & z & last & Args & L & Call & Tail & ->).
change (extra.OPT_MMAP (eval s) [panLang.Load One (source_slot 112);panLang.Load One (source_slot 120)]=Some vs) in Args.
cbn [extra.OPT_MMAP] in Args;destruct (eval s (panLang.Load One (source_slot 112))) as [codeval|] in Args;try discriminate Args.
cbn [eval] in Args;unfold source_slot in Args;rewrite (increment_eval s _ _ (n2w 120) Sr) in Args;cbn [ValWord mem_load mem_load_f is_wf_shape] in Args.
destruct (classical_dec _) as [Accessible|] in Args;try discriminate Args;destruct(memory s (msg+n2w 120)%w)as[len]in Args;injection Args as <-.
assert (Fn:FLOOKUP guest_table (strlit "compute_jumpdests")=Some([(strlit "code",One);(strlit "n",One)],(function_body guestFn_compute_jumpdests,One))) by (vm_compute;reflexivity).
unfold lookup_code in L;rewrite C,Fn in L;destruct (_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Call with evaluate(_,?st)=_=>set (entry:=st) in Call end.
pose proof(returning_bitmap_length entry z len rv Map eq_refl Call)as Fit.
destruct (compute_jumpdest_footprint entry z len fp sp rv C ltac:(reflexivity) Fit Fp Sp Order Call)
as (bm & -> & Low & Size & Gl & Mem).
lazymatch type of Tail with evaluate(_,?st)=_=>set (next:=st) in Tail end.
assert (Ptrs:has_word next (strlit "e") e /\ has_word next (strlit "msg") msg /\ has_word next (strlit "jd") bm)
by (unfold next,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat split;auto).
destruct Ptrs as [En [Mn Jd]];destruct (return_after_store _ _ _ _ _ _ Tail) as (u & Put & End).
destruct (stored_word next u _ (local_arg "jd") _ bm (increment_eval next _ _ (n2w 80) En) Jd Put) as (_ & New & Other).
destruct (store_keeps_bindings _ _ _ _ Put) as (Lu & Gu).
assert(Ar:scratch_below u fp e).
{ exists bm;rewrite Gu;change(globals next) with (globals z);rewrite Gl,!FLOOKUP_UPDATE;repeat split;assumption || reflexivity || lia. }
assert(Eu:has_word u(strlit "e")e)by(unfold has_word;rewrite Lu;exact En).
assert(MapU:mapped u)by exact(mapped_preserved _ _ _ _ Put (mapped_preserved _ _ _ _ Call Map:mapped next)).
split.
- assert(Ceiling:scratch_below u fp sp)by(exists bm;rewrite Gu;change(globals next)with(globals z);rewrite Gl,!FLOOKUP_UPDATE;repeat split;assumption || reflexivity || lia).
exact(bitmap_tail_retains_ceiling u last fp sp ret MapU Ceiling End).
- intros i Bound;assert(Addr:w2n(e+n2w i)%w=w2n e+i)by(apply frame_slot_offset;lia).
unfold gas_cell;change(memory last (e+n2w i)%w=memory s(e+n2w i)%w).
rewrite(proj2(frame_constructor_tail_safe u last fp e _ ret MapU Ar Eu Room ltac:(rewrite Addr;lia) End)),Other.
+ change(memory z(e+n2w i)%w=memory s(e+n2w i)%w);apply Mem;right;lia.
+ intro Eq;apply(f_equal w2n)in Eq;rewrite Addr,frame_slot_offset in Eq by lia;lia.
Qed.
End Qzfc4.

Module Qzfc5.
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
Import Qz6f Qzeb Qzd Qzf Qz4cf Qz4d4 Qzc4 Qz11.
Open Scope N_scope.
Import Qzb Qz1e Qz12c Qz12b Qz190 Qz136 Qz352 Qz960 Qz4ff.
Import Qz423 Qz1ba Qz9d Qz9c Qzb4 Qz22 Qz8e.
Import Qz972 Qz277 Qz27c Qz99 Qzc7 Qz1d0 Qza8 Qz278.
Import Qz982 Qze06 Qz27b Qz1d1 Qz24e Qz2e3 Qza1 Qza2 Qz4fe Qz2ce Qz36b Qz1db Qz209 Qzb0 Qz250 Qz34d Qz311 Qze07 Qz1e2.
Import Qze08.
Import alignment.
Import Qze09 Qzdac Qzdab Qz1dd Qz2ef Qz1e3 Qzaf Qz769 Qzda6 Qz191 Qz26 Qz96 Qz2d2 Qz4ae Qz2d0 Qze06 Qz15 Qz377 Qz1d0.
Import SourceSemantics Parameters.
Import Qze0a Qze05.
Import Qz4f7 Qze0c Qzddc Qzdd4 Qz1a0 Qz4f8.
Import Qz258 Qz18e Qzf0c Qzecf Qzf0e Qzdff Qze0d Qzf14 Qzf64 Qzf65 Qzf33 Qzf11 Qzf1f Qzddd Qzf67 Qz257 ProtectedGlobal Qza12 Qza0c Qza0f Qze32.
Import Qzf74 Qzf38 Qzf73 Qzf77 Qz2d4.
Import Qzf78 Qzda3.
Import Qzf76 Qzf75 Qzf57.
Import Qzf7b.
Import Qza0 Qza1.
Import Qzf7f Qz986 Qz490.
Import Qzf7d Qzf69 Qz279 Qz1d1 Qz24e Qzf7a.
Import Qzf80 Qz2da Qzf81 Qzf83 Qz30f Qz489.
Import Qzf85 Qzf9d.
Import Qzf9e Qzfa9.
Import Qzfac Qzfaa.
Import Qzfae.

Import Qzfb4.
Definition placed_frame_buffer {F}(s:state 64 F)ev:=
let base:=w2n(load_table(memory s)ev 24) in let len:=w2n(load_table(memory s)ev 32) in
let cap:=w2n(load_table(memory s)ev 40) in exists fp,
FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) /\scratchStart<=base /\len<=cap /\base+cap<=w2n fp.
End Qzfc5.

Module Qzfc6.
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
Import Qzd Qzf Qzb Qz99 Qzc4 Qzb0 Qz135 Qzc7 Qz1d6 Qz128 Qzd9 Qz166 Qz171 Qz12c Qzfa.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1d7.
Import Qz98 Qz8e Qz18e.
Import Qz1d8 Qz9d Qz9c Qz129 Qz13a Qza8 Qz1d9 Qz136 Qzb4.
Import Qz1da Qz133 Qz162.
Import MessageFields Qz9a Qz96 Qz8a.
Import alignment.
Import Qz25b Qz1c6.
Import Qz25c Qz25d.
Import Qz1e.
Import Qz2c8.
Import Qz36d Qz4d8.
Import Qz769 Qzfc3 Qzfc4 Qz4dc Qz2d0 Qz2cd Qzfc5 Qz9b.
Import Parameters.
Theorem installed_buffer {F}(s t:state 64 F)e msg fm fp sp ret:
mapped s ->has_word s(strlit "e")e ->has_word s(strlit "msg")msg ->has_word s(strlit "mem_mark")fm ->
FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) ->FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) ->
scratchStart<=w2n fp ->w2n fp<=w2n sp ->w2n sp<=w2n e ->w2n e<=scratchEnd ->w2n e+280<=dimword 64 ->
gas_cell s e 32=panSem.Word(n2w 0) ->evaluate(frame_memory_binding,s)=(Some(panSem.Return ret),t) ->
gas_cell t e 24=panSem.Word fp /\gas_cell t e 32=panSem.Word(n2w 0) /\gas_cell t e 40=panSem.Word(n2w 1024) /\placed_frame_buffer t e.
Proof.
intros Mapping De Sr Mark Fp Sp Floor Ord Below Roof Bounds Zero E;pose proof(proj1 Mapping)as C.
destruct (returned_bind_state _ _ _ _ _ _ _ _ E) as (vs & pc & ls & sh & rv & z & last & A & L & Call & Body & Finish).
injection A as <-;unfold lookup_code in L;rewrite C in L.
assert (Fn:FLOOKUP guest_table (strlit "frame_mem_alloc")=Some([(strlit "n",One)],(function_body guestFn_frame_mem_alloc,One))) by (vm_compute;reflexivity).
rewrite Fn in L;destruct (_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
pose proof (evaluate_code_invariant _ _ _ _ E) as Ct;pose proof (proj1 (evaluate_invariants _ _ _ _ E)) as Dt.
lazymatch type of Call with evaluate(_,?en)=_=>destruct(frame_allocation_end en z fp sp(n2w 1024) rv C Fp Sp Ord ltac:(lia) eq_refl Call)as(-> & M & Gl & Fit & Top)end.
set(q:=heap_next fp(n2w 1024))in *;change(w2n fp+1024<=w2n q)in Fit.
lazymatch type of Body with evaluate(_,?st)=_=>set (entry:=st) in Body end.
assert (Bind:has_word entry (strlit "e") e /\ has_word entry (strlit "msg") msg /\ has_word entry (strlit "mem_mark") fm /\ has_word entry (strlit "mem") fp)
by (unfold entry,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat split;auto).
destruct Bind as (De0 & Sr0 & Mk & Mp).
destruct(return_after_store _ _ _ _ _ _ Body) as (v & Put & T1).
destruct(store_keeps_bindings _ _ _ _ Put) as [Lv Gv].
destruct(stored_word entry v _ (local_arg "mem_mark") _ fm (increment_eval _ _ _ (n2w 224) De0) Mk Put) as (_ & W224 & Ov).
assert (Dev:has_word v (strlit "e") e /\ has_word v (strlit "mem") fp) by (unfold has_word;rewrite Lv;auto).
destruct Dev as (Dev & Pv).
destruct(return_after_store _ _ _ _ _ _ T1)as(w & Put24 & T2).
destruct(store_keeps_bindings _ _ _ _ Put24)as[Lw Gw].
destruct(stored_word v w _ (local_arg "mem") _ fp (increment_eval v _ _ (n2w 24) Dev) Pv Put24)as(_ & W24 & Ow).
assert(Dew:has_word w(strlit "e")e)by(unfold has_word;now rewrite Lw).
destruct(return_after_store _ _ _ _ _ _ T2)as(y & Put40 & T3).
destruct(store_keeps_bindings _ _ _ _ Put40)as[Ly Gy].
destruct(stored_word w y _ (panLang.Const(n2w 1024)) _ (n2w 1024) (increment_eval w _ _ (n2w 40) Dew) eq_refl Put40)as(_ & W40 & Oy).
assert (Keys:has_word y (strlit "e") e /\ has_word y (strlit "msg") msg) by (unfold has_word;rewrite Ly,Lw,Lv;auto).
destruct Keys as [DeY SrY].
change(evaluate(copied_header,y)=(Some(panSem.Return ret),last)) in T3;rewrite actual_header_copies in T3.
destruct(message_copies_run header_offsets after_header y last e msg ret DeY SrY T3) as (u & Lu & Gu & Mu & Tail).
assert(Off:forall i,i<=232 ->w2n(e+n2w i)%w=w2n e+i) by(intros;apply frame_slot_offset;lia).
assert(DistinctSlots:forall a b,a<=232 ->b<=232 ->a<>b ->(e+n2w a)%w<>(e+n2w b)%w)
by(intros a b Ha Hb N Eq;apply(f_equal w2n) in Eq;rewrite !Off in Eq by lia;lia).
assert(K:forall i,i=24 \/i=32 \/i=40 ->gas_cell u e i=gas_cell y e i).
{ intros i I;unfold gas_cell;rewrite Mu;apply copies_keep_other;intros d j In;cbn[header_offsets List.In]in In;destruct In as[H|[H|[H|[H|[]]]]];injection H as <- <-;apply DistinctSlots;lia. }
assert(Map:mapped s ->mapped u).
{ intros [Code Dom];rewrite Finish in Ct,Dt;change(code last=code s) in Ct;change(memaddrs last=memaddrs s) in Dt.
pose proof(evaluate_code_invariant _ _ _ _ Tail) as Lc;pose proof(proj1(evaluate_invariants _ _ _ _ Tail)) as Ld;split;congruence. }
assert(Gu':globals u=globals s |+ (strlit "frame_mem_ptr",ValWord q))by(rewrite Gu,Gy,Gw,Gv;exact Gl).
assert(Fu:FLOOKUP(globals u)(strlit "frame_mem_ptr")=Some(ValWord q))by(rewrite Gu',FLOOKUP_UPDATE;reflexivity).
assert(Su:FLOOKUP(globals u)(strlit "scratch_ptr")=Some(ValWord sp))by(rewrite Gu',FLOOKUP_UPDATE;exact Sp).
assert(Eu:has_word u(strlit "e")e)by(unfold has_word;rewrite Lu;exact DeY).
assert(Msg:has_word u(strlit "msg")msg)by(unfold has_word;rewrite Lu;exact SrY).
destruct(returned_buffer_fields_kept u last e msg q sp ret (Map Mapping) Eu Msg Fu Su Top Below Bounds Tail)as[(lastsp & Final & _) Saved].
subst t;change(gas_cell last e 24=panSem.Word fp /\gas_cell last e 32=panSem.Word(n2w 0) /\gas_cell last e 40=panSem.Word(n2w 1024) /\placed_frame_buffer last e).
assert(B:gas_cell last e 24=panSem.Word fp)by(rewrite Saved,K by lia;unfold gas_cell;rewrite Oy by(apply DistinctSlots;lia);exact W24).
assert(L:gas_cell last e 32=panSem.Word(n2w 0))by(rewrite Saved,K by lia;unfold gas_cell;rewrite Oy,Ow,Ov by(apply DistinctSlots;lia);change(memory z(e+n2w 32)%w=panSem.Word(n2w 0));rewrite M;exact Zero).
assert(Cap:gas_cell last e 40=panSem.Word(n2w 1024))by(rewrite Saved,K by lia;exact W40).
split;[exact B|split;[exact L|split;[exact Cap|]]].
unfold placed_frame_buffer,load_table;unfold gas_cell in B,L,Cap;rewrite B,L,Cap;exists q;change(FLOOKUP(globals last)(strlit "frame_mem_ptr")=Some(ValWord q) /\scratchStart<=w2n fp /\0<=1024 /\w2n fp+1024<=w2n q);repeat split;try assumption;lia.
Qed.
End Qzfc6.

Module Qzfc7.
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
Import Qzd Qzf Qzb Qz99 Qzc4 Qzb0 Qz135 Qzc7 Qz1d6 Qz128 Qzd9 Qz166 Qz171 Qz12c Qzfa.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1d7.
Import Qz98 Qz8e Qz18e.
Import Qz1d8 Qz9d Qz9c Qz129 Qz13a Qza8 Qz1d9 Qz136 Qzb4.
Import Qz1da Qz133 Qz162.
Import MessageFields Qz9a Qz96 Qz8a.
Import alignment.
Import Qz25b Qz1c6.
Import Qz25c Qz25d.
Import Qz2c8 Qz2bb.
Import Qz1e.
Import Qz2ce Qz36d Qz36f Qz2d0.
Import Qz370.
Import Qz2bd Qz2bc Qz4d9 Qz4dc Qz4d8.
Import Qz4dd Qzfc6 Qzfc5.
Import Parameters.
Lemma fresh_frame_zero_words {F} (s z:state 64 F) base pc ls sh value:
code s=guest_table ->lookup_code(code s)(strlit "memzero")[ValWord base;ValWord(n2w 280)]=Some(pc,(ls,sh)) ->
aligned 3 base ->w2n base+280<=dimword 64 ->
evaluate(pc,set_locals ls(dec_clock s))=(Some(panSem.Return value),z) ->zero_words_before z base 35.
Proof.
intros C L A Room E;unfold lookup_code in L;rewrite C,memzero_lookup_region in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
refine(zeroed_word_range 280 _ z base value ltac:(vm_compute;reflexivity) eq_refl _ _ A Room E).
all:unfold has_word;change(locals(set_locals _ _)) with (FEMPTY |+ (strlit "dst",ValWord base) |+ (strlit "n",ValWord(n2w 280)));rewrite !FLOOKUP_UPDATE;reflexivity.
Qed.

Theorem initialized_frame_buffer {F}(s t:state 64 F)e msg sm fm fp top ret:
mapped s ->has_word s(strlit "e")e ->has_word s(strlit "msg")msg ->
has_word s(strlit "stack_mark")sm ->has_word s(strlit "mem_mark")fm ->
FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) ->FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord top) ->
scratchStart<=w2n fp ->w2n fp<=w2n top ->w2n top<=w2n e ->frame_record e ->
evaluate(frame_constructor_tail,s)=(Some(panSem.Return ret),t) ->
gas_cell t e 24=panSem.Word fp /\gas_cell t e 32=panSem.Word(n2w 0) /\gas_cell t e 40=panSem.Word(n2w 1024) /\placed_frame_buffer t e.
Proof.
intros Map De Sr Sm Fm Fp Sp Floor Ord Below (Lo & Roof & Align) E.
pose proof(proj1 Map)as C;assert(Bounds:w2n e+280<=dimword 64)by(change(w2n e+280<=2965299200)in Roof;change(dimword 64)with 18446744073709551616;lia).
destruct (call_then_return _ _ _ _ _ _ E) as (vs & pc & ls & sh & rv & z & A & L & Clear & Body).
cbn [extra.OPT_MMAP eval] in A;rewrite De in A;injection A as <-.
pose proof(fresh_frame_zero_words _ _ _ _ _ _ _ C L Align Bounds Clear)as Cleared.
pose proof(Cleared 4 ltac:(lia))as Fresh.
destruct (clear_word_call s z 280 e _ _ _ _ ltac:(vm_compute;reflexivity) eq_refl C L Align ltac:(lia) Clear) as (Gz & Clean).
pose proof (evaluate_code_invariant _ _ _ _ Clear) as Cz.
change (code z=code s) in Cz.
destruct (returned_bind_state _ _ _ _ _ _ _ _ Body) as (args & pc2 & ls2 & sh2 & ptr & v & endstate & A2 & L2 & Alloc & Stores & ->).
change (Some[ValWord(n2w 1024)]=Some args) in A2;injection A2 as <-.
unfold lookup_code in L2;change (code (set_locals (locals s) z)) with (code z) in L2;rewrite Cz,C,scratch_lookup_sized in L2.
destruct (_ && _)%bool in L2;[injection L2 as <- <- <-|discriminate L2].
pose proof (evaluate_code_invariant _ _ _ _ Alloc) as Cv.
apply (scratch_sized_return (n2w 1024) _ _ _) in Alloc;[|exact (eq_trans Cz C)|reflexivity].
destruct Alloc as (hi & low & Hi & Low & Avail & Cap & -> & Mem & Gl).
set (stack:=scratch_base (n2w 1024) hi) in *.
lazymatch type of Stores with evaluate(_,?st)=_=>set (entry:=st) in Stores end.
assert (Keys:has_word entry (strlit "e") e /\ has_word entry (strlit "msg") msg /\
has_word entry (strlit "mem_mark") fm /\ has_word entry (strlit "stack_mark") sm /\ has_word entry (strlit "stk") stack)
by (unfold entry,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat split;auto).
destruct Keys as (De0 & Sr0 & Fm0 & Sm0 & Stk).
destruct(return_after_store _ _ _ _ _ _ Stores) as (x & Put & T1).
destruct(store_keeps_bindings _ _ _ _ Put) as [Lx Gx].
destruct(stored_word entry x _ (local_arg "stack_mark") _ sm (increment_eval _ _ _ (n2w 208) De0) Sm0 Put) as (_ & W208 & Ox).
assert (Kx:has_word x (strlit "e") e /\ has_word x (strlit "stk") stack) by (unfold has_word;rewrite Lx;auto).
destruct Kx as [Ex Sx].
destruct(return_after_store _ _ _ _ _ _ T1) as (y & Put8 & T2).
destruct(store_keeps_bindings _ _ _ _ Put8) as (Ly & Gy).
destruct(stored_word x y _ (local_arg "stk") _ stack (increment_eval _ _ _ (n2w 8) Ex) Sx Put8) as (_ & W8 & Oy).
assert (Ey:has_word y (strlit "e") e) by (unfold has_word;rewrite Ly;exact Ex).
destruct(return_after_store _ _ _ _ _ _ T2) as (w & Put232 & Tail).
destruct(store_keeps_bindings _ _ _ _ Put232) as (Lw & Gw).
destruct(stored_word y w _ (panLang.Const(n2w 32)) _ (n2w 32) (increment_eval _ _ _ (n2w 232) Ey) eq_refl Put232) as (_ & W232 & Ow).
assert (Keys:has_word w (strlit "e") e /\ has_word w (strlit "msg") msg /\ has_word w (strlit "mem_mark") fm)
by (unfold has_word;rewrite Lw,Ly,Lx;auto).
destruct Keys as (Ew & Sw & Fw).

assert(Mw:mapped w)by exact(mapped_backward _ _ _ _ Tail (mapped_preserved _ _ _ _ E Map)).
change(FLOOKUP(globals z)(strlit "scratch_ptr")=Some(ValWord hi))in Hi;change(FLOOKUP(globals z)(strlit "frame_mem_ptr")=Some(ValWord low))in Low.
rewrite Gz,Sp in Hi;injection Hi as <-;rewrite Gz,Fp in Low;injection Low as <-.
specialize(Cap Ord);change(w2n stack+1024<=w2n top)in Cap.
assert(Gs:globals w=globals z |+ (strlit "scratch_ptr",ValWord stack))by(rewrite Gw,Gy,Gx;exact Gl).
assert(Fw':FLOOKUP(globals w)(strlit "frame_mem_ptr")=Some(ValWord fp))by(rewrite Gs,FLOOKUP_UPDATE,Gz;exact Fp).
assert(Sw':FLOOKUP(globals w)(strlit "scratch_ptr")=Some(ValWord stack))by(rewrite Gs,FLOOKUP_UPDATE;reflexivity).
assert(W32:gas_cell w e 32=panSem.Word(n2w 0)).
{ unfold gas_cell;rewrite Ow,Oy,Ox;[change(memory v(e+n2w 32)%w=panSem.Word(n2w 0));rewrite Mem;exact Fresh|..];intro Eq;apply WORD_EQ_ADD_LCANCEL in Eq;discriminate Eq. }
apply(installed_buffer w endstate e msg fm fp stack ret Mw Ew Sw Fw Fw' Sw' Floor Avail ltac:(lia) ltac:(lia) Bounds W32 Tail).
Qed.
End Qzfc7.

Module Qzfc8.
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
Import Qzd Qzf Qzb Qz99 Qzc4 Qzb0 Qz135 Qzc7 Qz1d6 Qz128 Qzd9 Qz166 Qz171 Qz12c Qzfa.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1d7.
Import Qz98 Qz8e Qz18e.
Import Qz1d8 Qz9d Qz9c Qz129 Qz13a Qza8 Qz1d9 Qz136 Qzb4.
Import Qz1da Qz133 Qz162.
Import MessageFields Qz9a Qz96 Qz8a.
Import alignment.
Import Qz25b Qz1c6.
Import Qz25c Qz25d.
Import Qz2c8 Qz2bb.
Import Qz1e.
Import Qz2ce Qz36d Qz36f Qz2d0.
Import Qz370.
Import Qz2bd Qz2bc Qz4d9 Qz4dc Qz4d8.
Import Qz4dd Qzfc6 Qzfc5.
Import Parameters.
Import Qzfc7.
Theorem frame_new_buffer {F}(s t:state 64 F) msg fp sp ret:
mapped s ->has_word s(strlit "msg")msg ->FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) ->
FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) ->scratchStart<=w2n fp ->w2n fp<=w2n sp ->w2n sp<=scratchEnd ->
evaluate(function_body guestFn_frame_new,s)=(Some(panSem.Return ret),t) ->
exists child,ret=ValWord child /\frame_record child /\w2n child+280<=w2n sp /\
gas_cell t child 24=panSem.Word fp /\gas_cell t child 32=panSem.Word(n2w 0) /\gas_cell t child 40=panSem.Word(n2w 1024) /\placed_frame_buffer t child.
Proof.
intros Map Msg Fp Sp Low Order Hi E;pose proof(proj1 Map)as C.
assert (SM:FLOOKUP guest_table (strlit "scratch_mark")=Some([],(panLang.Return(Var Global(strlit "scratch_ptr")),One))) by (vm_compute;reflexivity).
assert (FM:FLOOKUP guest_table (strlit "frame_mem_mark")=Some([],(panLang.Return(Var Global(strlit "frame_mem_ptr")),One))) by (vm_compute;reflexivity).
destruct (returned_bind_state _ _ _ _ _ _ _ _ E) as
(vs & pc & ls & sh & m & u & last & Args & Look & M & Tail & ->).
injection Args as <-;rewrite <-C in SM.
destruct (mark_binding_return _ _ _ _ _ _ _ _ _ SM Sp Look M) as (Gu & Cu & ->).
destruct (returned_bind_state _ _ _ _ _ _ _ _ Tail) as
(vs & pc' & ls' & sh' & m & v & last' & Args & Look' & M' & Tail' & ->).
injection Args as <-.

rewrite <-C,<-Cu in FM;rewrite <-Gu in Fp.
destruct (mark_binding_return _ _ _ _ _ _ _ _ _ FM Fp Look' M') as (Gv & Cv & ->).
destruct (returned_bind_state _ _ _ _ _ _ _ _ Tail') as
(vs & pc'' & ls'' & sh'' & e & z & last'' & Args & Look'' & Alloc & Rest & ->).
injection Args as <-.
unfold lookup_code in Look'';change (code (set_var _ _ _)) with (code v) in Look'';rewrite Cv,Cu,C,scratch_lookup_sized in Look''.
destruct (_ && _)%bool in Look'';[|discriminate Look''];injection Look'' as <- <- <-.
assert(Mz:mapped z)by exact(mapped_preserved _ _ _ _ Alloc (mapped_preserved _ _ _ _ M' (mapped_preserved _ _ _ _ M Map):mapped v)).
apply (scratch_sized_return (n2w 280) _ _ _) in Alloc;[|exact (eq_trans Cv (eq_trans Cu C))|reflexivity].
destruct Alloc as (p & low & S0 & F0 & Above & Room & -> & Mem & Globals).
cbn [set_var set_locals globals dec_clock set_clock] in S0,F0;rewrite Gv,Gu in S0;rewrite Gv in F0;rewrite Sp in S0;rewrite Fp in F0;injection S0 as <-;injection F0 as <-.
specialize (Room Order);change (w2n(scratch_base (n2w 280) sp)+280<=w2n sp) in Room.

set(child:=scratch_base(n2w 280)sp)in *.
assert(Fr:frame_record child).
{ split;[lia|split;[lia|unfold child,scratch_base;change(n2w 0-n2w 8:word 64)%w with((UINT_MAXw:word 64)<<3)%w;rewrite <-align_bitwise_and;apply aligned_align]]. }
lazymatch type of Rest with evaluate(_,?st)=_=>set(entry:=st)in Rest end.
assert(Keys:has_word entry(strlit "e")child /\has_word entry(strlit "msg")msg /\has_word entry(strlit "stack_mark")sp /\has_word entry(strlit "mem_mark")fp)
by(unfold entry,has_word;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat split;assumption || reflexivity).
destruct Keys as(De & Sr & Sm & Fm).
assert(Gf:FLOOKUP(globals entry)(strlit "frame_mem_ptr")=Some(ValWord fp))by(change(FLOOKUP(globals z)(strlit "frame_mem_ptr")=Some(ValWord fp));rewrite Globals,FLOOKUP_UPDATE;change(FLOOKUP(globals v)(strlit "frame_mem_ptr")=Some(ValWord fp));rewrite Gv;exact Fp).
assert(Gs:FLOOKUP(globals entry)(strlit "scratch_ptr")=Some(ValWord child))by(change(FLOOKUP(globals z)(strlit "scratch_ptr")=Some(ValWord child));rewrite Globals,FLOOKUP_UPDATE;reflexivity).
exists child;split;[eapply(returns_binding_sound _ _ frame_constructor_returns_allocation);[exact De|exact Rest]|split;[exact Fr|split;[exact Room|]]].
exact(initialized_frame_buffer entry last'' child msg sp fp fp child ret Mz De Sr Sm Fm Gf Gs Low Above ltac:(lia) Fr Rest).
Qed.
End Qzfc8.

Module Qzfc9.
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
Import Qzd Qzf Qzb Qz99 Qzc4 Qzb0 Qz135 Qzc7 Qz1d6 Qz128 Qzd9 Qz166 Qz171 Qz12c Qzfa.
Open Scope N_scope.
Import Qz1d7.
Import Qz98 Qz8e Qz18e.
Import Qz1d8 Qz9d Qz9c Qz129 Qz13a Qza8 Qz1d9 Qz136 Qzb4.
Import Qz1da Qz133 Qz162.
Import MessageFields Qz9a Qz96 Qz8a.
Import alignment.
Import Qz25b Qz1c6.
Import Qz25c Qz25d.
Import Qz1e.
Import Qzaf Qz9b.
Import Parameters.
Import Qz25f.
Import list.
Import alist.
Import Qzefd Qz9b Qz327 Qzc4 Qz459 Qz98 Qz99 Qz25d Qz248 Qz98b Qz954.
Import Qz1d0 Qz1e3 Qz30f Qz957 Qz257 Qz12c Qz8e Qz256 Qz1e2 Qz2e9 Qz255.
Open Scope N_scope.
Local Opaque evaluate guest_table.
(* Destination layout of extend_memory's memzero calls. With the frame-memory invariant at the
   call (the current frame's memory [mem,mem+cap) ends at or below frame_mem_ptr <= scratch_ptr,
   len <= cap) and no-overflow bounds, both memzero destinations end at or below scratch_ptr. *)
Section Reach.
Context {F:Type}.
Lemma rs_seq a b(s:state 64 F) p u:reached(Seq a b)s p u ->
(p=Seq a b /\u=s) \/reached a s p u \/exists s',evaluate(a,s)=(None,s') /\reached b s' p u.
Proof. intro R;destruct(reach_first _ _ _ _ R)as[(<- & <-)|(q & t & E & R')];[left;auto|right];inversion E;subst;[left;exact R'|right;eexists;split;eassumption]. Qed.
Lemma rs_dec x sh e b(s:state 64 F) p u:reached(Dec x sh e b)s p u ->
(p=Dec x sh e b /\u=s) \/exists v,eval s e=Some v /\reached b(set_var x v s)p u.
Proof. intro R;destruct(reach_first _ _ _ _ R)as[(<- & <-)|(q & t & E & R')];[left;auto|right];inversion E;subst;eexists;split;eassumption. Qed.
Lemma rs_if g a b(s:state 64 F) p u:reached(If g a b)s p u ->
(p=If g a b /\u=s) \/exists w,eval s g=Some(ValWord w) /\reached(if negb(bool_decide(w=n2w 0))then a else b)s p u.
Proof. intro R;destruct(reach_first _ _ _ _ R)as[(<- & <-)|(q & t & E & R')];[left;auto|right];inversion E;subst;eexists;split;eassumption. Qed.
Lemma rs_leaf q(s:state 64 F) p u:reached q s p u ->(forall q' u',~child_run q s q' u') ->p=q /\u=s.
Proof. intros R N;destruct(reach_first _ _ _ _ R)as[(<- & <-)|(q' & t & E & _)];[auto|destruct(N _ _ E)]. Qed.
Lemma rs_call d f args(s:state 64 F) p u:reached(panLang.Call(Some(d,None))f args)s p u ->
(p=panLang.Call(Some(d,None))f args /\u=s) \/exists body ls rt,Qz1d0.entry_call s f args body ls rt /\reached body(set_locals ls(dec_clock s))p u.
Proof. intro R;destruct(reach_first _ _ _ _ R)as[(<- & <-)|(q & t & E & R')];[left;auto|right];inversion E;subst;do 3 eexists;split;eassumption. Qed.
End Reach.
Lemma next_room(p n lim:word 64):w2n p<=w2n lim ->w2n n<=w2n(lim-p)%w ->w2n lim<4611686018427387904 ->
w2n p+w2n n<=w2n(heap_next p n).
Proof.
intros P Narg Lim;rewrite word_sub_w2n in Narg by(apply WORD_LS;assumption).
unfold heap_next;rewrite w2n_align.
unfold word_add;rewrite !w2n_n2w;change(w2n(n2w 7:word 64))with 7;change(dimword 64)with 18446744073709551616.
rewrite !N.mod_small by lia;change(2^3)with 8;pose proof(N.div_mod(w2n p+(w2n n+7))8 ltac:(discriminate));pose proof(N.mod_lt(w2n p+(w2n n+7))8 ltac:(discriminate));lia.
Qed.
Theorem frame_alloc_room {F}(s t:state 64 F) fp sp nv val:code s=guest_table ->
FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) ->FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) ->
has_word s(strlit "n")nv ->w2n fp<=w2n sp ->w2n sp<4611686018427387904 ->
evaluate(function_body guestFn_frame_mem_alloc,s)=(Some(panSem.Return val),t) ->
exists q,w2n fp+w2n nv<=w2n q /\w2n q<=w2n sp /\globals t=globals s |+ (strlit "frame_mem_ptr",ValWord q) /\memory t=memory s.
Proof.
intros C Fp Sp Nv Ord Small E.
destruct(returned_decl _ _ _ _ _ _ _ E) as (pv & u & P & First & ->).
change(FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some pv) in P;rewrite Fp in P;injection P as <-.
apply after_trap_guard in First;[|exact C];destruct First as (Test & Next).
destruct(cmp_lower_false _ _ _ Test) as (avail & n & Diff & Narg & Enough).
destruct(subtract_inputs _ _ _ _ Diff) as (lim & p & High & Plocal & ->).
change(FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord lim)) in High;rewrite Sp in High;injection High as <-.
cbn [eval set_var set_locals locals] in Plocal,Narg;rewrite FLOOKUP_UPDATE in Plocal,Narg;injection Plocal as <-.
change(FLOOKUP(locals s)(strlit "n")=Some(ValWord n)) in Narg.
unfold has_word in Nv;rewrite Nv in Narg;injection Narg as <-.
destruct(returned_decl _ _ _ _ _ _ _ Next) as (qv & v & Calc & Second & ->).
cbn [eval extra.OPT_MMAP set_var set_locals locals] in Calc;rewrite !FLOOKUP_UPDATE in Calc;cbn in Calc;rewrite Nv in Calc.
assert(Q:qv=ValWord(heap_next fp nv)) by(unfold heap_next;rewrite align_bitwise_and;injection Calc as <-;reflexivity).
subst qv;apply after_trap_guard in Second;[|exact C];destruct Second as (Test2 & Done).
destruct(cmp_lower_false _ _ _ Test2) as (z & q & High2 & Qlocal & Cap).
change(FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord z)) in High2;rewrite Sp in High2;injection High2 as <-.
cbn [eval set_var set_locals locals] in Qlocal;rewrite FLOOKUP_UPDATE in Qlocal;injection Qlocal as <-.
apply(arena_pointer_finish _ _ _ fp (heap_next fp nv) _) in Done;
try solve[unfold has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity].
destruct Done as (_ & Mt & G);exists(heap_next fp nv);split;[exact(next_room fp nv sp Ord Enough Small)|split;[exact Cap|split;[cbn [globals set_locals];exact G|exact Mt]]].
Qed.
(* The shape of extend_memory. *)
Definition lv(k:string):exp 64:=Var Local(strlit k).
Definition em_grow_tail:prog 64:=Seq(panLang.Call(Some(None,None))(strlit "frame_mem_alloc")[Op asm.Sub [lv "ncap";lv "cap"]])
(Seq(panLang.Call(Some(None,None))(strlit "memzero")[Op asm.Add [panLang.Load One(gas_addr(strlit "ev")24);lv "cap"];Op asm.Sub [lv "ncap";lv "cap"]])
(panLang.Store(gas_addr(strlit "ev")40)(lv "ncap"))).
Definition em_grow:prog 64:=Dec(strlit "ncap")One(Panop Mul [lv "cap";panLang.Const(n2w 2)])
(Seq(If(Cmp asm.Lower(lv "ncap")(lv "nlen"))(Assign Local(strlit "ncap")(Op asm.Add [lv "nlen";panLang.Const(n2w 1024)]))panLang.Skip)em_grow_tail).
Definition em_tail:prog 64:=Seq(panLang.Call(Some(None,None))(strlit "memzero")[Op asm.Add [panLang.Load One(gas_addr(strlit "ev")24);lv "len"];lv "expand_by"])
(Seq(panLang.Store(gas_addr(strlit "ev")32)(lv "nlen"))(panLang.Return(panLang.Const(n2w 0)))).
Definition em_shape:prog 64:=Seq(If(Cmp asm.Equal(lv "expand_by")(panLang.Const(n2w 0)))(panLang.Return(panLang.Const(n2w 0)))panLang.Skip)
(Dec(strlit "len")One(panLang.Load One(gas_addr(strlit "ev")32))(Dec(strlit "cap")One(panLang.Load One(gas_addr(strlit "ev")40))
(Dec(strlit "nlen")One(Op asm.Add [lv "len";lv "expand_by"])(Seq(If(Cmp asm.Lower(lv "cap")(lv "nlen"))em_grow panLang.Skip)em_tail)))).
Definition mz_call(p:prog 64):bool:=match p with panLang.Call _ f _|DecCall _ _ f _ _=>bool_decide(f=strlit "memzero")|_=>false end.
Definition mz_allow(f:funname):bool:=bool_decide(f=strlit "frame_mem_alloc") || bool_decide(f=strlit "memzero") || bool_decide(f=strlit "trap_with").
Example mz_table:forallb(excluded_entry mz_call mz_allow)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
(* No memzero call node is reached inside frame_mem_alloc or memzero. *)
Lemma mz_inside {F}(u:state 64 F) f args b ls rt q w a:code u=guest_table ->Qz1d0.entry_call u f args b ls rt ->mz_allow f=true ->
reached b(set_locals ls(dec_clock u))q w ->calls_here q(strlit "memzero")a ->False.
Proof.
intros C En Al R Here;pose proof(excluded_reach mz_call mz_allow mz_table _ _ q w(C:code(set_locals ls(dec_clock u))=guest_table)(excluded_body _ _ mz_table _ _ _ _ _ _ C En Al)R)as Off.
destruct q;cbn [calls_here] in Here;try contradiction;destruct Here as[-> _];cbn [mz_call] in Off;
rewrite(proj2(bool_decide_spec _)eq_refl)in Off;discriminate Off.
Qed.
Lemma ev_load {F}(s:state 64 F) ev k v c:FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->
eval s(panLang.Load One(gas_addr(strlit "ev")k))=Some v ->gas_cell s ev k=panSem.Word c ->v=ValWord c.
Proof.
intros G E Cell;destruct(load_scalar_word _ _ _ _(gas_address_eval s _ ev k G)E)as(x & -> & M).
change(gas_cell s ev k=panSem.Word x)in M;rewrite Cell in M;injection M as ->;reflexivity.
Qed.
Lemma has_w_other {F}(s:state 64 F) x v k w:has_word s k w ->x<>k ->has_word(set_var x v s)k w.
Proof. unfold has_word;cbn [set_var set_locals locals];intros H N;rewrite FLOOKUP_UPDATE;destruct(decide(x=k));[contradiction|exact H]. Qed.
Lemma has_w_here {F}(s:state 64 F) x w:has_word(set_var x(ValWord w)s)x w.
Proof. unfold has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide(x=x));[reflexivity|contradiction]. Qed.
Ltac hwt:=repeat first[exact(has_w_here _ _ _)|assumption|(apply has_w_other;[|discriminate])].
Lemma lv_eq {F}(s:state 64 F) k w v:has_word s(strlit k)w ->eval s(lv k)=Some(ValWord v) ->v=w.
Proof. unfold has_word,lv;cbn [eval];intros H E;rewrite H in E;injection E as ->;reflexivity. Qed.
Lemma add_inputs {F}(s:state 64 F) x y v:eval s(Op asm.Add [x;y])=Some v ->
exists a b,eval s x=Some(ValWord a) /\eval s y=Some(ValWord b) /\v=ValWord(a+b)%w.
Proof.
cbn [eval extra.OPT_MMAP];destruct(eval s x)as[[[a]|xs|nm xs]|],(eval s y)as[[[b]|ys|nm' ys]|];try discriminate.
intros[= <-];exists a,b;split;[reflexivity|split;[reflexivity|]].
change(ValWord(a+(b+n2w 0))%w=ValWord(a+b)%w);rewrite(proj1 WORD_ADD_0);reflexivity.
Qed.
Lemma mul_inputs {F}(s:state 64 F) x c v:eval s(Panop Mul [x;panLang.Const c])=Some v ->
exists a,eval s x=Some(ValWord a) /\v=ValWord(a*c)%w.
Proof. cbn [eval extra.OPT_MMAP];destruct(eval s x)as[[[a]|xs|nm xs]|];try discriminate;intros[= <-];exists a;split;reflexivity. Qed.
Lemma mmap_two {A B}(f:A->option B) x0 x1 y0 y1:extra.OPT_MMAP f[x0;x1]=Some[y0;y1] ->f x0=Some y0 /\f x1=Some y1.
Proof. cbn [extra.OPT_MMAP];destruct(f x0),(f x1);intro H;try discriminate H;injection H as -> ->;auto. Qed.
Lemma mmap_two_any {A B}(f:A->option B) x0 x1 vs:extra.OPT_MMAP f[x0;x1]=Some vs ->exists y0 y1,vs=[y0;y1] /\f x0=Some y0 /\f x1=Some y1.
Proof. cbn [extra.OPT_MMAP];destruct(f x0)as[y0|],(f x1)as[y1|];intro H;try discriminate H;injection H as <-;exists y0,y1;auto. Qed.
Lemma sub_inputs {F}(s:state 64 F) x y v:eval s(Op asm.Sub [x;y])=Some v ->
exists a b,eval s x=Some(ValWord a) /\eval s y=Some(ValWord b) /\v=ValWord(a-b)%w.
Proof.
intro E;destruct v as[[w]|vs|nm vs];try(cbn [eval extra.OPT_MMAP] in E;destruct(eval s x)as[[[a]| |]|],(eval s y)as[[[b]| |]|];discriminate E).
destruct(subtract_inputs _ _ _ _ E)as(a & b & A & B & ->);exists a,b;auto.
Qed.
Lemma wadd(a b:word 64):w2n a+w2n b<dimword 64 ->w2n(a+b)%w=w2n a+w2n b.
Proof. intro H;unfold word_add;rewrite w2n_n2w;apply N.mod_small;exact H. Qed.
Lemma if_assign_skip {F} g k ex(s t:state 64 F):evaluate(If g(Assign Local k ex)panLang.Skip,s)=(None,t) ->
exists w,eval s g=Some(ValWord w) /\((w=n2w 0 /\t=s) \/(w<>n2w 0 /\exists v,eval s ex=Some v /\t=set_var k v s)).
Proof.
rewrite evaluate_eqn;cbn[evaluate_body];destruct(eval s g)as[[[w]| |]|]eqn:G;try discriminate.
intro E;exists w;split;[reflexivity|].
destruct(bool_decide(w=n2w 0))eqn:Z;cbn [negb] in E;rewrite evaluate_eqn in E;cbn[evaluate_body] in E.
- left;split;[apply bool_decide_spec in Z;exact Z|congruence].
- right;split;[intro W;subst w;rewrite(proj2(bool_decide_spec _)eq_refl)in Z;discriminate Z|].
destruct(eval s ex)as[v|];[|discriminate E];destruct(is_valid_value _ _ _ _);[injection E as <-|discriminate E];exists v;auto.
Qed.
Lemma cmp_lower_w {F}(s:state 64 F) l r w:eval s(Cmp asm.Lower l r)=Some(ValWord w) ->
exists a b,eval s l=Some(ValWord a) /\eval s r=Some(ValWord b) /\(w<>n2w 0 ->w2n a<w2n b) /\(w=n2w 0 ->w2n b<=w2n a).
Proof.
cbn [eval];destruct(eval s l)as[[[a]|fs|m fs]|],(eval s r)as[[[b]|ys|m' ys]|];try discriminate.
cbn [word_cmp];rewrite word_lo_w2n;destruct(w2n a<?w2n b)eqn:O;intros[= <-];exists a,b;(split;[reflexivity|split;[reflexivity|]]).
- apply N.ltb_lt in O;split;[auto|intro Z;apply(f_equal w2n)in Z;vm_compute in Z;discriminate Z].
- apply N.ltb_ge in O;split;[intro N;contradiction N;reflexivity|auto].
Qed.
Lemma ev_after {F}(s:state 64 F) q:FLOOKUP(globals s |+ (strlit "frame_mem_ptr",ValWord q))(strlit "ev")=FLOOKUP(globals s)(strlit "ev").
Proof. rewrite FLOOKUP_UPDATE;destruct(decide _)as[E|_];[discriminate E|reflexivity]. Qed.
Lemma if_ret_skip {F} g c(s t:state 64 F):evaluate(If g(panLang.Return c)panLang.Skip,s)=(None,t) ->t=s.
Proof.
rewrite evaluate_eqn;cbn[evaluate_body];destruct(eval _ _)as[[[w]| |]|];try discriminate.
destruct(negb _);rewrite evaluate_eqn;cbn[evaluate_body];[destruct(eval s c);[destruct(_<=?_)|];discriminate|congruence].
Qed.
Lemma call_none {F} f args(s t:state 64 F):evaluate(panLang.Call(Some(None,None))f args,s)=(None,t) ->
exists b ls rt v z,Qz1d0.entry_call s f args b ls rt /\evaluate(b,set_locals ls(dec_clock s))=(Some(panSem.Return v),z) /\t=set_locals(locals s)z.
Proof.
intro E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A;[|discriminate E].
destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:L;[|discriminate E].
destruct(clock s=?0)eqn:Ck;[discriminate E|apply N.eqb_neq in Ck];rewrite fix_clock_evaluate in E.
destruct(evaluate(b,_))as[o z]eqn:Bb.
destruct o as[[| | | |v|tag exn|ev']|];try discriminate E.
destruct(negb _)in E;[discriminate E|];injection E as <-.
exists b,ls,rt,v,z;split;[exists vs;auto|split;[exact Bb|reflexivity]].
Qed.
Example memzero_checked:checked_writes(function_body guestFn_memzero)=true /\keeps_key(strlit "ev")neutral(function_body guestFn_memzero)=true.
Proof. vm_compute;split;reflexivity. Qed.
(* A memzero run of [dst,dst+size) keeps every word at or above dst+size, and keeps ev. *)
Lemma memzero_run_keeps {F}(u z:state 64 F) args b ls rt v dst size a:code u=guest_table ->
Qz1d0.entry_call u(strlit "memzero")args b ls rt ->evaluate(b,set_locals ls(dec_clock u))=(Some(panSem.Return v),z) ->
has_word(set_locals ls(dec_clock u))(strlit "dst")dst ->has_word(set_locals ls(dec_clock u))(strlit "n")(n2w size) ->size+32<dimword 64 ->
w2n dst+size<=w2n a ->memory z a=memory u a /\FLOOKUP(globals z)(strlit "ev")=FLOOKUP(globals u)(strlit "ev").
Proof.
intros C Entry Run D N Fit Le.
assert(Fn:FLOOKUP guest_table(strlit "memzero")=Some([(strlit "dst",One);(strlit "n",One)],(function_body guestFn_memzero,One)))by(vm_compute;reflexivity).
pose proof Entry as(vs & _ & Look & _).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ C Fn Look)as ->.
destruct memzero_checked as(Ck & Kev).
assert(Ce:code(set_locals ls(dec_clock u))=guest_table)by exact C.
pose proof(memzero_reached_writes _ dst size a D N Fit Le)as(T1 & T2).
assert(L:clocked_writes_separate(function_body guestFn_memzero)(set_locals ls(dec_clock u))a 0).
{ split;[intros e value s dst' v' R _;exact(T1 e value s dst' v' R)|intros e value s dst' R _;exact(T2 e value s dst' R)]. }
split.
- exact(clocked_run_cell _ _ _ _ Ce L(_,_)(reached_root _ _)Ck _ _ Run(N.le_0_l _)).
- destruct neutral_frame_globals as(Gev & _).
exact(run_keeps_key(strlit "ev")neutral Gev(_,_)Ce Kev _ _ Run).
Qed.
Theorem em_zero_dst_ordered {F}(e:state 64 F) ev mem len cap x fp sp:
code e=guest_table ->FLOOKUP(globals e)(strlit "ev")=Some(ValWord ev) ->has_word e(strlit "expand_by")x ->
gas_cell e ev 24=panSem.Word mem ->gas_cell e ev 32=panSem.Word len ->gas_cell e ev 40=panSem.Word cap ->
FLOOKUP(globals e)(strlit "frame_mem_ptr")=Some(ValWord fp) ->FLOOKUP(globals e)(strlit "scratch_ptr")=Some(ValWord sp) ->
w2n mem+w2n cap<=w2n fp ->w2n fp<=w2n sp ->w2n len<=w2n cap ->w2n sp<=w2n ev ->w2n ev<1099511627776 ->
w2n len+w2n x<1099511627776 ->w2n cap<1099511627776 ->
forall p u args,reached em_shape e p u ->calls_here p(strlit "memzero")args ->
forall d n,extra.OPT_MMAP(eval u)args=Some[ValWord d;ValWord n] ->w2n d+w2n n<=w2n sp.
Proof.
intros C Ev X M24 M32 M40 Fp Sp Lm Lf Lc Hev Bev Bl Bc p u args R Here d n A.
unfold em_shape in R.
destruct(rs_seq _ _ _ _ _ R)as[(-> & ->)|[R1|(e1 & E1 & R1)]];[cbn in Here;contradiction| |].
{ destruct(rs_if _ _ _ _ _ _ R1)as[(-> & ->)|(w & _ & R2)];[cbn in Here;contradiction|].
destruct(negb _);destruct(rs_leaf _ _ _ _ R2 ltac:(intros q' u' E';inversion E'))as(-> & ->);cbn in Here;contradiction. }
apply if_ret_skip in E1;subst e1.
destruct(rs_dec _ _ _ _ _ _ _ R1)as[(-> & ->)|(v1 & V1 & R2)];[cbn in Here;contradiction|].
pose proof(ev_load e ev 32 v1 len Ev V1 M32)as ->.
destruct(rs_dec _ _ _ _ _ _ _ R2)as[(-> & ->)|(v2 & V2 & R3)];[cbn in Here;contradiction|].
pose proof(ev_load _ ev 40 v2 cap Ev V2 M40)as ->.
destruct(rs_dec _ _ _ _ _ _ _ R3)as[(-> & ->)|(v3 & V3 & R4)];[cbn in Here;contradiction|].
destruct(add_inputs _ _ _ _ V3)as(a1 & b1 & A1 & B1 & ->).
pose proof(fun H=>lv_eq _ _ len a1 H A1)as L1;specialize(L1 ltac:(hwt));subst a1.
pose proof(fun H=>lv_eq _ _ x b1 H B1)as L2;specialize(L2 ltac:(hwt));subst b1.
set(e4:=set_var(strlit "nlen")(ValWord(len+x)%w)(set_var(strlit "cap")(ValWord cap)(set_var(strlit "len")(ValWord len)e)))in R4.
assert(Wnl:w2n(len+x)%w=w2n len+w2n x)by(apply wadd;change(dimword 64)with 18446744073709551616;lia).
assert(C4:code e4=guest_table)by exact C.
assert(W2:w2n(cap*n2w 2)%w=w2n cap*2).
{ unfold word_mul;rewrite w2n_n2w;change(w2n(n2w 2:word 64))with 2;apply N.mod_small;change(dimword 64)with 18446744073709551616;lia. }
set(e5:=set_var(strlit "ncap")(ValWord(cap*n2w 2)%w)e4).
assert(K6gen:forall e6,evaluate(If(Cmp asm.Lower(lv "ncap")(lv "nlen"))(Assign Local(strlit "ncap")(Op asm.Add [lv "nlen";panLang.Const(n2w 1024)]))panLang.Skip,e5)=(None,e6) ->
exists nc,has_word e6(strlit "ncap")nc /\has_word e6(strlit "cap")cap /\has_word e6(strlit "len")len /\
has_word e6(strlit "nlen")(len+x)%w /\has_word e6(strlit "expand_by")x /\globals e6=globals e /\memory e6=memory e /\code e6=guest_table /\
w2n len+w2n x<=w2n nc /\w2n nc<4398046511104).
{ intros e6 E6;destruct(if_assign_skip _ _ _ _ _ E6)as(w' & G' & [(-> & ->)|(Hw & v & Ve & ->)]).
- destruct(cmp_lower_w _ _ _ _ G')as(c3 & nl3 & Cv3 & Nv3 & _ & Ge).
pose proof(fun H=>lv_eq _ _ (cap*n2w 2)%w c3 H Cv3)as L6;specialize(L6 ltac:(hwt));subst c3.
pose proof(fun H=>lv_eq _ _ (len+x)%w nl3 H Nv3)as L7;specialize(L7 ltac:(hwt));subst nl3.
specialize(Ge eq_refl);rewrite Wnl,W2 in Ge.
exists(cap*n2w 2)%w;split;[hwt|split;[hwt|split;[hwt|split;[hwt|split;[hwt|split;[reflexivity|split;[reflexivity|split;[exact C|]]]]]]]].
rewrite W2;lia.
- destruct(add_inputs _ _ _ _ Ve)as(a4 & b4 & A4 & B4 & ->).
pose proof(fun H=>lv_eq _ _ (len+x)%w a4 H A4)as L8;specialize(L8 ltac:(hwt));subst a4.
cbn [eval] in B4;injection B4 as <-.
exists((len+x)+n2w 1024)%w;split;[hwt|split;[hwt|split;[hwt|split;[hwt|split;[hwt|split;[reflexivity|split;[reflexivity|split;[exact C|]]]]]]]].
rewrite wadd by(rewrite Wnl;change(w2n(n2w 1024:word 64))with 1024;change(dimword 64)with 18446744073709551616;lia).
rewrite Wnl;change(w2n(n2w 1024:word 64))with 1024;lia. }
assert(K7gen:forall(e6 e7:state 64 F) nc,has_word e6(strlit "ncap")nc ->has_word e6(strlit "cap")cap ->globals e6=globals e ->memory e6=memory e ->code e6=guest_table ->
w2n cap<=w2n nc ->evaluate(panLang.Call(Some(None,None))(strlit "frame_mem_alloc")[Op asm.Sub [lv "ncap";lv "cap"]],e6)=(None,e7) ->
exists q,w2n fp+(w2n nc-w2n cap)<=w2n q /\w2n q<=w2n sp /\globals e7=globals e |+ (strlit "frame_mem_ptr",ValWord q) /\
memory e7=memory e /\locals e7=locals e6 /\code e7=guest_table).
{ intros e6 e7 nc Hnc Hcap G6 M6 C6 Le E7.
destruct(call_none _ _ _ _ E7)as(b & ls & rt & v & z & En & Run & ->).
assert(Dl:FLOOKUP guest_table(strlit "frame_mem_alloc")=Some([(strlit "n",One)],(function_body guestFn_frame_mem_alloc,One)))by(vm_compute;reflexivity).
pose proof En as(vs & Ar & Look & _);rewrite C6 in Look.
destruct(unary_entry_value _ _ _ _ _ _ _ _ Dl Look)as(m & -> & Nm & ->).
cbn [extra.OPT_MMAP] in Ar;destruct(eval e6 _)as[vm|]eqn:Vm in Ar;[|discriminate Ar];injection Ar as ->.
destruct(subtract_inputs _ _ _ _ Vm)as(a5 & b5 & A5 & B5 & ->).
pose proof(lv_eq _ _ _ a5 Hnc A5)as ->;pose proof(lv_eq _ _ _ b5 Hcap B5)as ->.
assert(Fp6:FLOOKUP(globals(set_locals ls(dec_clock e6)))(strlit "frame_mem_ptr")=Some(ValWord fp))by(cbn [globals set_locals dec_clock set_clock];rewrite G6;exact Fp).
assert(Sp6:FLOOKUP(globals(set_locals ls(dec_clock e6)))(strlit "scratch_ptr")=Some(ValWord sp))by(cbn [globals set_locals dec_clock set_clock];rewrite G6;exact Sp).
destruct(frame_alloc_room(set_locals ls(dec_clock e6))z fp sp(nc-cap)%w v C6 Fp6 Sp6 Nm Lf ltac:(lia) Run)as(q & Room & Qs & Gz & Mz).
rewrite word_sub_w2n in Room by(apply WORD_LS;lia).
exists q;split;[exact Room|split;[exact Qs|split;[cbn [globals set_locals];rewrite Gz;cbn [globals set_locals dec_clock set_clock];rewrite G6;reflexivity|split;[cbn [memory set_locals];rewrite Mz;exact M6|split;[reflexivity|]]]]].
cbn [code set_locals];rewrite(evaluate_code_invariant _ _ _ _ Run);exact C6. }
(* Facts at the state after the growth branch, for the second memzero. *)
assert(K9:forall(e9:state 64 F),evaluate(If(Cmp asm.Lower(lv "cap")(lv "nlen"))em_grow panLang.Skip,e4)=(None,e9) ->
FLOOKUP(globals e9)(strlit "ev")=Some(ValWord ev) /\gas_cell e9 ev 24=panSem.Word mem /\has_word e9(strlit "len")len /\
has_word e9(strlit "expand_by")x /\code e9=guest_table /\w2n mem+(w2n len+w2n x)<=w2n sp).
{ intros e9 E9;rewrite evaluate_eqn in E9;cbn [evaluate_body] in E9.
destruct(eval e4 _)as[[[w]| |]|]eqn:G;try discriminate E9.
destruct(cmp_lower_w _ _ _ _ G)as(c1 & nl1 & Cv & Nv & Lt & Ge).
pose proof(fun H=>lv_eq _ _ cap c1 H Cv)as L3;specialize(L3 ltac:(hwt));subst c1.
pose proof(fun H=>lv_eq _ _ (len+x)%w nl1 H Nv)as L4;specialize(L4 ltac:(hwt));subst nl1.
rewrite Wnl in Lt,Ge.
destruct(bool_decide(w=n2w 0))eqn:Z;cbn [negb] in E9.
- rewrite evaluate_eqn in E9;cbn [evaluate_body] in E9;injection E9 as <-.
apply bool_decide_spec in Z;specialize(Ge Z).
split;[exact Ev|split;[exact M24|split;[hwt|split;[hwt|split;[exact C|lia]]]]].
- assert(Wn0:w<>n2w 0)by(intro W0;subst w;rewrite(proj2(bool_decide_spec _)eq_refl)in Z;discriminate Z).
specialize(Lt Wn0).
unfold em_grow in E9;rewrite evaluate_eqn in E9;cbn [evaluate_body] in E9.
destruct(eval e4(Panop Mul [lv "cap";panLang.Const(n2w 2)]))as[v5|]eqn:V5;[|discriminate E9].
destruct(mul_inputs _ _ _ _ V5)as(c2 & Cv2 & ->).
pose proof(fun H=>lv_eq _ _ cap c2 H Cv2)as L5;specialize(L5 ltac:(hwt));subst c2.
destruct(bool_decide _)in E9;[|discriminate E9].
destruct(evaluate(Seq _ em_grow_tail,_))as[o t]eqn:B in E9;injection E9 as Ho He9;subst o.
change(set_locals(locals e4 |+ (strlit "ncap",ValWord(cap*n2w 2)%w))e4)with e5 in B.
rewrite evaluate_eqn in B;cbn [evaluate_body] in B;rewrite fix_clock_evaluate in B.
destruct(evaluate(_,e5))as[o1 e6]eqn:Q1 in B;destruct o1 as[r1|];[discriminate B|].
destruct(K6gen e6 Q1)as(nc & Hnc & Hcap & Hlen & Hnl & Hx6 & G6 & M6 & C6 & Le6 & Bn6).
unfold em_grow_tail in B;rewrite evaluate_eqn in B;cbn [evaluate_body] in B;rewrite fix_clock_evaluate in B.
destruct(evaluate(_,e6))as[o2 e7]eqn:Q2 in B;destruct o2 as[r2|];[discriminate B|].
destruct(K7gen e6 e7 nc Hnc Hcap G6 M6 C6 ltac:(lia) Q2)as(q & Room & Qs & G7 & M7 & L7 & C7).
rewrite evaluate_eqn in B;cbn [evaluate_body] in B;rewrite fix_clock_evaluate in B.
destruct(evaluate(_,e7))as[o3 e8]eqn:Q3 in B;destruct o3 as[r3|];[discriminate B|].
destruct(call_none _ _ _ _ Q3)as(bz & lz & rz & vz & z & Ez & Rz & ->).
assert(Fz:FLOOKUP guest_table(strlit "memzero")=Some([(strlit "dst",One);(strlit "n",One)],(function_body guestFn_memzero,One)))by(vm_compute;reflexivity).
pose proof Ez as(vs & Az & Lz & _);pose proof Lz as Lz';unfold lookup_code in Lz;rewrite C7,Fz in Lz.
destruct(_ && _)%bool in Lz;[|discriminate Lz];injection Lz as <- <- _.
destruct(mmap_two_any _ _ _ _ Az)as(y0 & y1 & -> & D1 & D2).
destruct(add_inputs _ _ _ _ D1)as(a6 & b6 & A6 & B6 & ->).
assert(Ev7:FLOOKUP(globals e7)(strlit "ev")=Some(ValWord ev))by(rewrite G7,ev_after;exact Ev).
assert(M7c:gas_cell e7 ev 24=panSem.Word mem)by(unfold gas_cell;rewrite M7;exact M24).
pose proof(ev_load _ ev 24 _ mem Ev7 A6 M7c)as Ha;injection Ha as ->.
pose proof(lv_eq _ _ _ b6 ltac:(unfold has_word;rewrite L7;exact Hcap)B6)as ->.
destruct(sub_inputs _ _ _ _ D2)as(a7 & b7 & A7 & B7 & ->).
pose proof(lv_eq _ _ _ a7 ltac:(unfold has_word;rewrite L7;exact Hnc)A7)as ->.
pose proof(lv_eq _ _ _ b7 ltac:(unfold has_word;rewrite L7;exact Hcap)B7)as ->.
assert(Wmc:w2n(mem+cap)%w=w2n mem+w2n cap)by(apply wadd;change(dimword 64)with 18446744073709551616;lia).
assert(Wnc:w2n(nc-cap)%w=w2n nc-w2n cap)by(rewrite word_sub_w2n by(apply WORD_LS;lia);reflexivity).
assert(We24:w2n(ev+n2w 24)%w=w2n ev+24)by(rewrite wadd;change(w2n(n2w 24:word 64))with 24;[reflexivity|change(dimword 64)with 18446744073709551616;lia]).
destruct(memzero_run_keeps e7 z _ _ _ _ vz(mem+cap)%w(w2n(nc-cap)%w)(ev+n2w 24)%w C7 Ez Rz
ltac:(unfold has_word;cbn [set_locals locals ZIP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity)
ltac:(unfold has_word;cbn [set_locals locals ZIP List.map];rewrite n2w_w2n,FLOOKUP_FUPDATE_LIST;reflexivity)
ltac:(rewrite Wnc;change(dimword 64)with 18446744073709551616;lia)ltac:(rewrite Wmc,Wnc,We24;lia))as(Mz & Gz).
rewrite evaluate_eqn in B;cbn [evaluate_body] in B.
destruct(eval _(gas_addr(strlit "ev")40))as[[[dst]| |]|]eqn:Da in B;try discriminate B.
destruct(eval _(lv "ncap"))as[val|]eqn:Vv in B;[|discriminate B].
destruct(mem_stores _ _ _ _)as[mm|]eqn:Sm in B;[|discriminate B];injection B as <-.
assert(Ev8:FLOOKUP(globals(set_locals(locals e7)z))(strlit "ev")=Some(ValWord ev))by(cbn [globals set_locals];rewrite Gz;cbn [globals set_locals dec_clock set_clock];exact Ev7).
rewrite(gas_address_eval _ _ ev 40 Ev8)in Da;injection Da as <-.
unfold lv in Vv;cbn [eval locals set_locals] in Vv;rewrite L7 in Vv;unfold has_word in Hnc;rewrite Hnc in Vv;injection Vv as <-.
assert(Keep:mm(ev+n2w 24)%w=memory(set_locals(locals e7)z)(ev+n2w 24)%w).
{ refine(misses_words_sound _ _ _ _ _ _ _ Sm).
cbn [flatten ValWord misses_words];split;[|exact Logic.I].
intro Eq;apply(f_equal w2n)in Eq;rewrite We24,wadd in Eq;change(w2n(n2w 40:word 64))with 40 in *;[lia|change(dimword 64)with 18446744073709551616;lia]. }
subst e9;split;[|split;[|split;[|split;[|split]]]].
+ cbn [globals set_locals set_memory];exact Ev8.
+ unfold gas_cell;cbn [memory set_locals set_memory];rewrite Keep;cbn [memory set_locals];rewrite Mz;unfold gas_cell in M7c;exact M7c.
+ unfold has_word;cbn [locals set_locals set_memory];destruct(FLOOKUP(locals e)(strlit "ncap"));
[rewrite FLOOKUP_UPDATE|rewrite DOMSUB_FLOOKUP_THM];destruct(decide _)as[E0|_];try discriminate E0;rewrite L7;exact Hlen.
+ unfold has_word;cbn [locals set_locals set_memory];destruct(FLOOKUP(locals e)(strlit "ncap"));
[rewrite FLOOKUP_UPDATE|rewrite DOMSUB_FLOOKUP_THM];destruct(decide _)as[E0|_];try discriminate E0;rewrite L7;exact Hx6.
+ cbn [code set_locals set_memory];rewrite(evaluate_code_invariant _ _ _ _ Rz);exact C7.
+ lia. }
destruct(rs_seq _ _ _ _ _ R4)as[(-> & ->)|[R5|(e9 & E9 & R5)]];[cbn in Here;contradiction| |].
- destruct(rs_if _ _ _ _ _ _ R5)as[(-> & ->)|(w & G & R6)];[cbn in Here;contradiction|].
destruct(negb(bool_decide(w=n2w 0)))eqn:Tk;
[|destruct(rs_leaf _ _ _ _ R6 ltac:(intros q' u' E';inversion E'))as(-> & ->);cbn in Here;contradiction].
destruct(cmp_lower_w _ _ _ _ G)as(c1 & nl1 & Cv & Nv & Lt & _).
pose proof(fun H=>lv_eq _ _ cap c1 H Cv)as L3;specialize(L3 ltac:(hwt));subst c1.
pose proof(fun H=>lv_eq _ _ (len+x)%w nl1 H Nv)as L4;specialize(L4 ltac:(hwt));subst nl1.
assert(Wn0:w<>n2w 0)by(intro Z;subst w;rewrite(proj2(bool_decide_spec _)eq_refl)in Tk;discriminate Tk).
specialize(Lt Wn0);rewrite Wnl in Lt.
unfold em_grow in R6.
destruct(rs_dec _ _ _ _ _ _ _ R6)as[(-> & ->)|(v5 & V5 & R7)];[cbn in Here;contradiction|].
destruct(mul_inputs _ _ _ _ V5)as(c2 & Cv2 & ->).
pose proof(fun H=>lv_eq _ _ cap c2 H Cv2)as L5;specialize(L5 ltac:(hwt));subst c2.
fold e5 in R7.
destruct(rs_seq _ _ _ _ _ R7)as[(-> & ->)|[R8|(e6 & E6 & R8)]];[cbn in Here;contradiction| |].
{ destruct(rs_if _ _ _ _ _ _ R8)as[(-> & ->)|(w' & _ & R9)];[cbn in Here;contradiction|].
destruct(negb(bool_decide(w'=n2w 0)));destruct(rs_leaf _ _ _ _ R9 ltac:(intros q' u' E';inversion E'))as(-> & ->);cbn in Here;contradiction. }
destruct(K6gen e6 E6)as(nc & Hnc & Hcap & Hlen & Hnl & Hx6 & G6 & M6 & C6 & Le6 & Bn6).
unfold em_grow_tail in R8.
destruct(rs_seq _ _ _ _ _ R8)as[(-> & ->)|[R9|(e7 & E7 & R9)]];[cbn in Here;contradiction| |].
{ destruct(rs_call _ _ _ _ _ _ R9)as[(-> & ->)|(b & ls & rt & En & Rb)];[cbn in Here;destruct Here as[Ef _];discriminate Ef|].
exfalso;exact(mz_inside e6 _ _ _ _ _ _ _ _ C6 En ltac:(vm_compute;reflexivity) Rb Here). }
destruct(K7gen e6 e7 nc Hnc Hcap G6 M6 C6 ltac:(lia) E7)as(q & Room & Qs & G7 & M7 & L7 & C7).
destruct(rs_seq _ _ _ _ _ R9)as[(-> & ->)|[R10|(e8 & E8 & R10)]];[cbn in Here;contradiction| |].
+ destruct(rs_call _ _ _ _ _ _ R10)as[(-> & ->)|(b' & ls' & rt' & En' & Rb')].
* cbn [calls_here] in Here;destruct Here as[_ Ha];subst args;destruct(mmap_two _ _ _ _ _ A)as(D1 & D2).
destruct(add_inputs _ _ _ _ D1)as(a6 & b6 & A6 & B6 & Hd);injection Hd as ->.
assert(Ev7:FLOOKUP(globals e7)(strlit "ev")=Some(ValWord ev))by(rewrite G7,ev_after;exact Ev).
assert(M7c:gas_cell e7 ev 24=panSem.Word mem)by(unfold gas_cell;rewrite M7;exact M24).
pose proof(ev_load _ ev 24 _ mem Ev7 A6 M7c)as Ha;injection Ha as ->.
pose proof(lv_eq _ _ _ b6 ltac:(unfold has_word;rewrite L7;exact Hcap)B6)as ->.
destruct(subtract_inputs _ _ _ _ D2)as(a7 & b7 & A7 & B7 & ->).
pose proof(lv_eq _ _ _ a7 ltac:(unfold has_word;rewrite L7;exact Hnc)A7)as ->.
pose proof(lv_eq _ _ _ b7 ltac:(unfold has_word;rewrite L7;exact Hcap)B7)as ->.
rewrite word_sub_w2n by(apply WORD_LS;lia);rewrite wadd by(change(dimword 64)with 18446744073709551616;lia);lia.
* exfalso;exact(mz_inside e7 _ _ _ _ _ _ _ _ C7 En' ltac:(vm_compute;reflexivity) Rb' Here).
+ destruct(rs_leaf _ _ _ _ R10 ltac:(intros q' u' E';inversion E'))as(-> & ->);cbn in Here;contradiction.
- destruct(K9 e9 E9)as(Ev9 & M9 & Hl9 & Hx9 & C9 & Bd9).
unfold em_tail in R5.
destruct(rs_seq _ _ _ _ _ R5)as[(-> & ->)|[R6|(e10 & E10 & R6)]];[cbn in Here;contradiction| |].
+ destruct(rs_call _ _ _ _ _ _ R6)as[(-> & ->)|(b' & ls' & rt' & En' & Rb')].
* cbn [calls_here] in Here;destruct Here as[_ Ha];subst args;destruct(mmap_two _ _ _ _ _ A)as(D1 & D2).
destruct(add_inputs _ _ _ _ D1)as(a6 & b6 & A6 & B6 & Hd);injection Hd as ->.
pose proof(ev_load _ ev 24 _ mem Ev9 A6 M9)as Ha;injection Ha as ->.
pose proof(lv_eq _ _ _ b6 Hl9 B6)as ->.
pose proof(lv_eq _ _ _ n Hx9 D2)as ->.
rewrite wadd by(change(dimword 64)with 18446744073709551616;lia);lia.
* exfalso;exact(mz_inside e9 _ _ _ _ _ _ _ _ C9 En' ltac:(vm_compute;reflexivity) Rb' Here).
+ destruct(rs_seq _ _ _ _ _ R6)as[(-> & ->)|[R7|(e11 & _ & R7)]];[cbn in Here;contradiction| |];
destruct(rs_leaf _ _ _ _ R7 ltac:(intros q' u' E';inversion E'))as(-> & ->);cbn in Here;contradiction.
Qed.
End Qzfc9.

Module Qzfca.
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
Import Qzd Qzf Qzb Qz99 Qzc4 Qzb0 Qz135 Qzc7 Qz1d6 Qz128 Qzd9 Qz166 Qz171 Qz12c Qzfa.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1d7.
Import Qz98 Qz8e Qz18e.
Import Qz1d8 Qz9d Qz9c Qz129 Qz13a Qza8 Qz1d9 Qz136 Qzb4.
Import Qz1da Qz133 Qz162.
Import MessageFields Qz9a Qz96 Qz8a.
Import alignment.
Import Qz25b Qz1c6.
Import Qz25c Qz25d.
Import Qz2c8 Qz2bb.
Import Qz1e.
Import Qz2ce Qz36d Qz36f Qz2d0.
Import Qz370.
Import Qz2bd Qz2bc Qz4d9 Qz4dc Qz4d8.
Import Qz4dd Qzfc6 Qzfc5.
Import Parameters.
Open Scope N_scope.
Import Qzfc8 Qzfc7.
Import Qzed Qz382 Qz788 Qz2e9 Qz9a Qzaf Qz1e Qz2c8 Qz136.
Import Qzfc9.
Local Opaque evaluate guest_table.
(* frame_new establishes the frame-memory invariant for the new frame: [e+24]=fp (the entry
   frame_mem_ptr), [e+32]=0, [e+40]=1024 and fp+1024 <= frame_mem_ptr <= scratch_ptr at exit. *)
Definition fmp_floor K (gs:fmap mlstring(panSem.v 64)):=exists fp sp,
FLOOKUP gs(strlit "frame_mem_ptr")=Some(ValWord fp) /\FLOOKUP gs(strlit "scratch_ptr")=Some(ValWord sp) /\
K<=w2n fp /\w2n fp<=w2n sp /\w2n sp<4611686018427387904.
Lemma floor_unrelated K gs key v:safe_destination Global key=true ->fmp_floor K gs ->fmp_floor K(gs |+ (key,v)).
Proof.
intros H(fp & sp & Fp & Sp & Ord);apply bool_decide_spec in H;exists fp,sp;rewrite !FLOOKUP_UPDATE;
repeat destruct(decide _);intuition congruence.
Qed.
Lemma floor_allocators {F} K:@credit_env(fmp_floor K)F constructor_allocators.
Proof.
intros f H vs p ls sh L s t v Map(fp & sp & Fp & Sp & Kf & Ord & Small) Run;apply bool_decide_spec in H;destruct H as[H|H];subst f.
- destruct(unary_entry_value _ _ _ _ _ _ _ _ scratch_lookup_sized L)as(n & _ & Arg & ->).
destruct(scratch_sized_return n(set_locals ls s)t v(proj1 Map)Arg Run)as(old & low & S & Fp' & Low & Room & _ & _ & G).
cbn [globals set_locals] in S;cbn [globals set_locals] in Fp'.
rewrite Sp in S;injection S as <-;rewrite Fp in Fp';injection Fp' as <-;specialize(Room Ord).
exists fp,(scratch_base n sp);rewrite G,!FLOOKUP_UPDATE;cbn [globals set_locals];repeat split;try assumption;lia.
- assert(Fn:FLOOKUP guest_table(strlit "frame_mem_alloc")=Some([(strlit "n",One)],(function_body guestFn_frame_mem_alloc,One)))by(vm_compute;reflexivity).
destruct(unary_entry_value _ _ _ _ _ _ _ _ Fn L)as(n & _ & Arg & ->).
destruct(frame_alloc_room(set_locals ls s)t fp sp n v(proj1 Map)Fp Sp Arg Ord Small Run)as(q & Room & Qs & G & _).
exists q,sp;rewrite G,!FLOOKUP_UPDATE;cbn [globals set_locals];repeat split;try assumption;
repeat destruct(decide _);try congruence;lia.
Qed.
Lemma floor_routines {F} K:@credit_env(fmp_floor K)F constructor_routines.
Proof. exact(fold_property _ _(extend_credit_env _(floor_unrelated K)(F:=F))_ _(floor_allocators K)). Qed.
Example before_header_checked:arena_check constructor_routines before_header=true.
Proof. vm_compute;reflexivity. Qed.
Theorem before_header_floor {F} K:@credit_effect(fmp_floor K)F before_header.
Proof. exact(credit_check_sound _(floor_unrelated K)_(floor_routines K)_ before_header_checked). Qed.
Theorem binding_floor {F}(s t:state 64 F) fp sp ret:mapped s ->
FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) ->FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) ->
w2n fp<=w2n sp ->w2n sp<4611686018427387904 ->
evaluate(frame_memory_binding,s)=(Some(panSem.Return ret),t) ->fmp_floor(w2n fp+1024)(globals t).
Proof.
intros Map Fp Sp Ord Small E.
destruct(returned_bind_state _ _ _ _ _ _ _ _ E)as(vs & pc & ls & sh & rv & z & last & A & L & Call & Body & Finish).
injection A as <-;unfold lookup_code in L;rewrite(proj1 Map)in L.
assert(Fn:FLOOKUP guest_table(strlit "frame_mem_alloc")=Some([(strlit "n",One)],(function_body guestFn_frame_mem_alloc,One)))by(vm_compute;reflexivity).
rewrite Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
match type of Call with evaluate(_,?st)=_ =>assert(Mc:mapped st)by exact Map;assert(Hn:has_word st(strlit "n")(n2w 1024))by(unfold has_word;cbn;reflexivity) end.
destruct(frame_alloc_room _ z fp sp(n2w 1024)rv(proj1 Mc)Fp Sp Hn Ord Small Call)as(q & Room & Qs & G & _).
change(w2n(n2w 1024:word 64))with 1024 in Room.
assert(Mz:mapped z)by exact(mapped_preserved _ _ _ _ Call Mc).
assert(Fl:fmp_floor(w2n fp+1024)(globals(set_var(strlit "mem")rv(set_locals(locals s)z)))).
{ exists q,sp;cbn [globals set_var set_locals];rewrite G,!FLOOKUP_UPDATE;cbn [globals set_locals dec_clock set_clock];
repeat destruct(decide _);try congruence;repeat split;try assumption;lia. }
assert(Mv:mapped(set_var(strlit "mem")rv(set_locals(locals s)z)))by exact(conj(proj1 Mz)(proj2 Mz)).
pose proof(before_header_floor(w2n fp+1024)_ _ _ Mv Fl Body Logic.I)as Fu.
subst t;exact Fu.
Qed.
Theorem tail_floor {F}(s t:state 64 F)e fp top ret:
mapped s ->has_word s(strlit "e")e ->
FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) ->FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord top) ->
w2n fp<=w2n top ->w2n top<=w2n e ->frame_record e ->
evaluate(frame_constructor_tail,s)=(Some(panSem.Return ret),t) ->fmp_floor(w2n fp+1024)(globals t).
Proof.
intros Map De Fp Sp Ord Below (Lo & Roof & Align) E.
pose proof(proj1 Map)as C;assert(Bounds:w2n e+280<=dimword 64)by(change(w2n e+280<=2965299200)in Roof;change(dimword 64)with 18446744073709551616;lia).
destruct (call_then_return _ _ _ _ _ _ E) as (vs & pc & ls & sh & rv & z & A & L & Clear & Body).
cbn [extra.OPT_MMAP eval] in A;rewrite De in A;injection A as <-.
destruct (clear_word_call s z 280 e _ _ _ _ ltac:(vm_compute;reflexivity) eq_refl C L Align ltac:(lia) Clear) as (Gz & _).
pose proof (evaluate_code_invariant _ _ _ _ Clear) as Cz.
change (code z=code s) in Cz.
destruct (returned_bind_state _ _ _ _ _ _ _ _ Body) as (args & pc2 & ls2 & sh2 & ptr & v & endstate & A2 & L2 & Alloc & Stores & ->).
change (Some[ValWord(n2w 1024)]=Some args) in A2;injection A2 as <-.
unfold lookup_code in L2;change (code (set_locals (locals s) z)) with (code z) in L2;rewrite Cz,C,scratch_lookup_sized in L2.
destruct (_ && _)%bool in L2;[injection L2 as <- <- <-|discriminate L2].
apply (scratch_sized_return (n2w 1024) _ _ _) in Alloc;[|exact (eq_trans Cz C)|reflexivity].
destruct Alloc as (hi & low & Hi & Low & Avail & Cap & -> & Mem & Gl).
set (stack:=scratch_base (n2w 1024) hi) in *.
lazymatch type of Stores with evaluate(_,?st)=_=>set (entry:=st) in Stores end.
destruct(return_after_store _ _ _ _ _ _ Stores) as (x & Put & T1).
destruct(store_keeps_bindings _ _ _ _ Put) as [Lx Gx].
destruct(return_after_store _ _ _ _ _ _ T1) as (y & Put8 & T2).
destruct(store_keeps_bindings _ _ _ _ Put8) as (Ly & Gy).
destruct(return_after_store _ _ _ _ _ _ T2) as (w & Put232 & Tail).
destruct(store_keeps_bindings _ _ _ _ Put232) as (Lw & Gw).
assert(Mw:mapped w)by exact(mapped_backward _ _ _ _ Tail (mapped_preserved _ _ _ _ E Map)).
change(FLOOKUP(globals z)(strlit "scratch_ptr")=Some(ValWord hi))in Hi;change(FLOOKUP(globals z)(strlit "frame_mem_ptr")=Some(ValWord low))in Low.
rewrite Gz,Sp in Hi;injection Hi as <-;rewrite Gz,Fp in Low;injection Low as <-.
specialize(Cap Ord);change(w2n stack+1024<=w2n top)in Cap.
assert(Gs:globals w=globals z |+ (strlit "scratch_ptr",ValWord stack))by(rewrite Gw,Gy,Gx;exact Gl).
assert(Fw':FLOOKUP(globals w)(strlit "frame_mem_ptr")=Some(ValWord fp))by(rewrite Gs,FLOOKUP_UPDATE,Gz;exact Fp).
assert(Sw':FLOOKUP(globals w)(strlit "scratch_ptr")=Some(ValWord stack))by(rewrite Gs,FLOOKUP_UPDATE;reflexivity).
exact(binding_floor w endstate fp stack ret Mw Fw' Sw' Avail ltac:(change(w2n e+280<=2965299200)in Roof;lia) Tail).
Qed.
End Qzfca.

Module Qzfcb.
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
Import Qzd Qzf Qzb Qz99 Qzc4 Qzb0 Qz135 Qzc7 Qz1d6 Qz128 Qzd9 Qz166 Qz171 Qz12c Qzfa.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Parameters.
Import alignment.
Import Qzfca Qz4dd Qz4fa Qz2d2 Qz18e Qz2d1 Qz869 Qzfb8 Qzf36 Qz956 Qz136 Qz96 Qz1e Qz2d0 Qz2ce Qzd9f Qzef0 Qz9a Qz4cd Qzed Qz382 Qz788 Qz2e9 Qzaf Qz2c8.
(* stack_beside_rec: the live operand-stack block [base, base+32cap) of frame ev lies below cur_cont
   or above cur_cont+64 (so it misses rec's protected prefix). Proved at the constructor edge
   (frame_new/frame_open: rec+104 <= base) and the growth edges of stack_push (new block below
   scratch_ptr <= cur_cont). A companion to placed_stack, so existing callers are unchanged. *)
Definition stack_beside_rec {F}(s:state 64 F)(ev rec:word 64):=exists base cap,
gas_cell s ev 8=panSem.Word base /\gas_cell s ev 232=panSem.Word cap /\
(w2n base+32*w2n cap<=w2n rec \/w2n rec+64<=w2n base).








(* Growth edges: the reallocated block is below the scratch pointer at entry, which is <= cur_cont. *)
End Qzfcb.

Module Qzfcc.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import asm.
Import panLang.
Import panSem panProps.
Import Qzb Qzc Qz16 Qz1e Qz25 Qz73 Qz71 Qz76 Qz77.
Open Scope N_scope.

Import Parameters SourceSemantics.
Import Qz1c Qz74 Qz8a.
Import Qz8b Qz8d.

Import string.
Import mlstring.
Import Qzf Qzd Qza.
Import Ast.

Import Qz17 Qz11 Qz12 Qz14 Qz13 Qz75 Qz16.
Import Qz8e Qz8f Qz1f.
Import Qz90 Qz22 Qz8a.
Import Qz10f Qz99.
Import Qz110.
Import backend_common.
Import Qzfaf Qz128 Qzb0 Qz197.
Import Qzfb0 Qz423.
Import Qzfb1 Qz35e.
Local Opaque guest_table evaluate.
Import Qzfbc.
Lemma ceil32_aligned_result {F}(s t:state 64 F)x rv:
has_word s(strlit "v")x ->w2n x mod 32=0 ->
evaluate(function_body guestFn_ceil32,s)=(Some(panSem.Return rv),t) ->rv=ValWord x.
Proof.
intros X Al Run;destruct(returned_decl _ _ _ _ _ _ _ Run)as(rem & u & Read & Tail & _).
cbn[eval extra.OPT_MMAP]in Read;rewrite X in Read.
change(word_and(n2w 31:word 64)word_T)with(n2w 31:word 64)in Read.
change(Some(ValWord(n2w(N.land(w2n x)(N.ones 5))))=Some rem)in Read;rewrite N.land_ones in Read;change(2^5)with 32 in Read;rewrite Al in Read;injection Read as <-.
lazymatch type of Tail with evaluate(_,?en)=_=>set(st:=en)in Tail end.
assert(V:has_word st(strlit "v")x)by(unfold st,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact X).
assert(G:eval st(Cmp Equal(Var Local(strlit "r"))(panLang.Const(n2w 0)))=Some(ValWord(n2w 1)))by reflexivity.
pose proof(guard_return _ _ _ _ _ _ _ G Tail)as Early;change(FLOOKUP(locals st)(strlit "v")=Some rv)in Early;congruence.
Qed.
Lemma bound_ceil_local {F}(s t:state 64 F) key x name q rv:
code s=guest_table ->has_word s name x ->evaluate(DecCall key One(strlit "ceil32")[Var Local name]q,s)=(Some(panSem.Return rv),t) ->
exists z (u last:state 64 F),code u=guest_table /\locals u=locals s |+ (key,ValWord z) /\w2n x<=w2n z /\
(w2n x mod 32=0 ->z=x) /\evaluate(q,u)=(Some(panSem.Return rv),last).
Proof.
intros C X Run;destruct(returned_bind_state _ _ _ _ _ _ _ _ Run)as(vs & pc & ls & rt & out & mid & last & Args & L & Body & Tail & _).
cbn[extra.OPT_MMAP eval]in Args;rewrite X in Args;injection Args as <-.
assert(D:FLOOKUP guest_table(strlit "ceil32")=Some([(strlit "v",One)],(function_body guestFn_ceil32,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite C,D in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Body with evaluate(_,?en)=_=>destruct(ceil32_lower en mid x out C eq_refl Body)as(z & -> & Le);
assert(Aligned:w2n x mod 32=0 ->z=x)by(intro Al;pose proof(ceil32_aligned_result en mid x (ValWord z) eq_refl Al Body)as H;injection H as Eq;exact Eq)end.
lazymatch type of Tail with evaluate(_,?st)=_=>exists z,st,last end;split;[exact(eq_trans(evaluate_code_invariant _ _ _ _ Body)C)|auto 7].
Qed.
Definition rounding_calls:=DecCall(strlit "before") One(strlit "ceil32")[Var Local(strlit "cur")]
(DecCall(strlit "after") One(strlit "ceil32")[Var Local(strlit "endp")]rounding_decision).
Theorem quoted_endpoint_extent {F}(s t:state 64 F)cur endpoint fee delta:
code s=guest_table ->has_word s(strlit "cur")cur ->has_word s(strlit "endp")endpoint ->w2n cur mod 32=0 ->
evaluate(rounding_calls,s)=(Some(panSem.Return(panSem.RStruct[ValWord fee;ValWord delta])),t) ->
fee<>gas_ceiling_word ->w2n endpoint<=w2n cur+w2n delta.
Proof.
intros C Cur Ep Al Run Fin.
destruct(bound_ceil_local _ _ _ _ _ _ _ C Cur Run)as(before & u & last & Cu & Lu & _ & Same & Tail);specialize(Same Al);subst before.
assert(E:has_word u(strlit "endp")endpoint)by(unfold has_word;rewrite Lu,FLOOKUP_UPDATE;exact Ep).
destruct(bound_ceil_local _ _ _ _ _ _ _ Cu E Tail)as(after & v & z & Cv & Lv & Le & _ & Decision).
assert(B:has_word v(strlit "before")cur)by(unfold has_word;rewrite Lv,FLOOKUP_UPDATE;cbn;rewrite Lu,FLOOKUP_UPDATE;reflexivity).
assert(A:has_word v(strlit "after")after)by(unfold has_word;rewrite Lv,FLOOKUP_UPDATE;reflexivity).
pose proof(rounded_expansion_extent v z cur after fee delta Cv B A Decision Fin);lia.
Qed.
End Qzfcc.

Module Qzfcd.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import asm.
Import panLang.
Import panSem panProps.
Import Qzb Qzc Qz16 Qz1e Qz25 Qz73 Qz71 Qz76 Qz77.
Open Scope N_scope.

Import Parameters SourceSemantics.
Import Qz1c Qz74 Qz8a.
Import Qz8b Qz8d.

Import string.
Import mlstring.
Import Qzf Qzd Qza.
Import Ast.

Import Qz17 Qz11 Qz12 Qz14 Qz13 Qz75 Qz16.
Import Qz8e Qz8f Qz1f.
Import Qz90 Qz22 Qz8a.
Import Qz10f Qz99.
Import Qz110.
Import backend_common.
Import Qzfaf Qz128 Qzb0 Qz197.
Import Qzfb0 Qz423.
Import Qzfb1 Qz35e.
Local Opaque guest_table evaluate.
Import Qzfbd Qzfcc Qzfbc Qza1 Qz12c Qzd9f Qz136 Qz190 Qz36b Qz9c Qz12b.
Definition endpoint_pricing:prog 64:=match function_body guestFn_extend_memory_cost1 with
|DecCall _ _ _ _ (Seq _ (DecCall _ _ _ _ (DecCall _ _ _ _ p)))=>p|_=>panLang.Skip end.
Theorem priced_range_fits {F}(s t:state 64 F)ev cur off size fee delta:
mapped s ->frame_record ev ->active_child s ev ->gas_cell s ev 32=panSem.Word cur ->
w2n cur mod 32=0 ->has_word s(strlit "s")off ->has_word s(strlit "n")size ->
evaluate(endpoint_pricing,s)=(Some(panSem.Return(panSem.RStruct[ValWord fee;ValWord delta])),t) ->
fee<>gas_ceiling_word ->w2n off+w2n size<=w2n cur+w2n delta.
Proof.
intros M Fr Ev Len Al Off Size Run Fin.
unfold endpoint_pricing,function_body in Run;cbn[guestFn_extend_memory_cost1 body]in Run.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Run)as(vs & pc & ls & rt & out & mid & last & Args & L & Body & Tail & _).
cbn[extra.OPT_MMAP eval]in Args;rewrite Off,Size in Args;injection Args as <-.
assert(D:FLOOKUP guest_table(strlit "add_sat")=Some([(strlit "a",One);(strlit "b",One)],(function_body guestFn_add_sat,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),D in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Body with evaluate(_,?en)=_=>set(entry:=en)in Body end.
destruct(sat_lower entry mid off out eq_refl Body)as(endpoint & -> & Min).
pose proof(@read_only_sound F (fun _=>false) ltac:(intros f Bad;discriminate Bad)(function_body guestFn_add_sat) eq_refl entry mid _ (proj1 M) Body)as Data.
lazymatch type of Tail with evaluate(_,?st)=_=>set(u:=st)in Tail end.
assert(Ep:has_word u(strlit "endp")endpoint)by(unfold u,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(G:eval u(Cmp Equal(Var Local(strlit "endp"))(panLang.Const gas_ceiling_word))=Some(ValWord(if bool_decide(endpoint=gas_ceiling_word)then n2w 1 else n2w 0)))by(cbn[eval];rewrite Ep;reflexivity).
pose proof(guard_return _ _ _ _ _ _ _ G Tail)as Branch;destruct(bool_decide(endpoint=gas_ceiling_word))eqn:Z.
{ change(Some(panSem.RStruct[ValWord gas_ceiling_word;ValWord(n2w 0)])=Some(panSem.RStruct[ValWord fee;ValWord delta]))in Branch;injection Branch as <- <-;contradiction. }
assert(NZ:endpoint<>gas_ceiling_word)by(intro Eq;assert(B:bool_decide(endpoint=gas_ceiling_word)=true)by(now apply bool_decide_spec);congruence).
destruct(nonsaturated_add_extent entry mid off size (ValWord endpoint) eq_refl eq_refl Body ltac:(intros H;injection H as Eq;contradiction))as(sum & Eq & Exact);injection Eq as <-.
destruct(returned_decl _ _ _ _ _ _ _ Branch)as(value & z & Read & More & _).
assert(Mu:mapped u)by(exact(mapped_preserved _ entry mid _ Body M)).
assert(Eu:active_child u ev)by(unfold active_child;rewrite(f_equal snd Data:globals u=globals s);exact Ev).
assert(Cu:gas_cell u ev 32=panSem.Word cur)by(unfold gas_cell;rewrite(f_equal fst Data:memory u=memory s);exact Len).
change(eval u(frame_slot 32)=Some value)in Read;rewrite(frame_slot_read u ev 32 cur Eu (scalar_frame_access u ev 32 Mu Fr ltac:(lia)eq_refl) Cu)in Read;injection Read as <-.
lazymatch type of More with evaluate(_,?st)=_=>set(v:=st)in More end.
assert(Cv:has_word v(strlit "cur")cur)by(unfold v,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Ev':has_word v(strlit "endp")endpoint)by(unfold v,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Ep).
pose proof(quoted_endpoint_extent v z cur endpoint fee delta (proj1 Mu) Cv Ev' Al More Fin);lia.
Qed.
End Qzfcd.

Module Qzfce.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import asm.
Import panLang.
Import panSem panProps.
Import Qzb Qzc Qz16 Qz1e Qz25 Qz73 Qz71 Qz76 Qz77.
Open Scope N_scope.

Import Parameters SourceSemantics.
Import Qz1c Qz74 Qz8a.
Import Qz8b Qz8d.

Import string.
Import mlstring.
Import Qzf Qzd Qza.
Import Ast.

Import Qz17 Qz11 Qz12 Qz14 Qz13 Qz75 Qz16.
Import Qz8e Qz8f Qz1f.
Import Qz90 Qz22 Qz8a.
Import Qz10f Qz99.
Import Qz110.
Import backend_common.
Import Qzfaf Qz128 Qzb0 Qz197.
Import Qzfb0 Qz423.
Import Qzfb1 Qz35e.
Local Opaque guest_table evaluate.
Import Qz15e Qz15d Qza1 Qz133.
Definition saturated_operand (a b c d:word 64):word 64:=
if bool_decide(word_or b(word_or c(word_or d(n2w 0)))=n2w 0) then a else gas_ceiling_word.
Lemma sat_word_result {F}(s t:state 64 F)a b c d out:
FLOOKUP(locals s)(strlit "v")=Some(call_value a b c d) ->
evaluate(function_body guestFn_sat_word,s)=(Some(panSem.Return out),t) ->out=ValWord(saturated_operand a b c d).
Proof.
intros V E;unfold saturated_operand.
lazymatch type of E with evaluate(?p,_)=_=>let q:=eval cbv[function_body guestFn_sat_word body]in p in
lazymatch q with Seq(If ?g _ _) _=>assert(G:eval s g=Some(ValWord(if bool_decide(word_or b(word_or c(word_or d(n2w 0)))=n2w 0)then n2w 0 else n2w 1))) end end.
{ cbn[eval extra.OPT_MMAP];rewrite !V;change(Some(ValWord(if negb(bool_decide(word_or b(word_or c(word_or d(n2w 0)))=n2w 0))then (n2w 1:word 64) else n2w 0))=Some(ValWord(if bool_decide(word_or b(word_or c(word_or d(n2w 0)))=n2w 0)then n2w 0 else n2w 1)));destruct(bool_decide _);reflexivity. }
pose proof(guard_return _ _ _ _ _ _ _ G E)as T;destruct(bool_decide _).
- change(evaluate(panLang.Return(RField 0(Var Local(strlit "v"))),s)=(Some(panSem.Return out),t))in T.
apply returned_expression in T;cbn[eval]in T;rewrite V in T;injection T as <-;reflexivity.
- injection T as <-;reflexivity.
Qed.
Lemma quote_quad_binding {F}(s t:state 64 F) key name fn formal body q (arg:v 64) answer rv:
mapped s ->FLOOKUP(locals s)name=Some arg ->
FLOOKUP guest_table fn=Some([(formal,quad_shape)],(body,One)) ->read_only(fun _=>false)body=true ->
(forall en mid:state 64 F,forall out,FLOOKUP(locals en)formal=Some arg ->evaluate(body,en)=(Some(panSem.Return out),mid) ->out=ValWord answer) ->
evaluate(DecCall key One fn[Var Local name]q,s)=(Some(panSem.Return rv),t) ->
exists (u z:state 64 F),mapped u /\memory_globals u=memory_globals s /\locals u=locals s |+ (key,ValWord answer) /\evaluate(q,u)=(Some(panSem.Return rv),z).
Proof.
intros M Arg Lookup Pure Returns Run;pose proof(proj1 M)as C;destruct(returned_bind_state _ _ _ _ _ _ _ _ Run)as(vs & pc & ls & rt & out & mid & z & Args & L & Body & Tail & _).
cbn[extra.OPT_MMAP eval]in Args;rewrite Arg in Args;injection Args as <-.
unfold lookup_code in L;rewrite C,Lookup in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Body with evaluate(_,?entry)=_=>assert(A:FLOOKUP(locals entry)formal=Some arg)by(cbn[set_locals locals];change(FLOOKUP(FEMPTY |+ (formal,arg))formal=Some arg);rewrite FLOOKUP_UPDATE;destruct(decide _);congruence || reflexivity);
pose proof(Returns entry mid out A Body)as ->;
pose proof(@read_only_sound F (fun _=>false) ltac:(intros f Bad;discriminate Bad)body Pure entry mid _ C Body)as Data end.
lazymatch type of Tail with evaluate(_,?u)=_=>exists u,z end;split;[exact(mapped_preserved _ _ _ _ Body M)|auto 7].
Qed.
End Qzfce.

Module Qzfcf.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import asm.
Import panLang.
Import panSem panProps.
Import Qzb Qzc Qz16 Qz1e Qz25 Qz73 Qz71 Qz76 Qz77.
Open Scope N_scope.

Import Parameters SourceSemantics.
Import Qz1c Qz74 Qz8a.
Import Qz8b Qz8d.

Import string.
Import mlstring.
Import Qzf Qzd Qza.
Import Ast.

Import Qz17 Qz11 Qz12 Qz14 Qz13 Qz75 Qz16.
Import Qz8e Qz8f Qz1f.
Import Qz90 Qz22 Qz8a.
Import Qz10f Qz99.
Import Qz110.
Import backend_common.
Import Qzfaf Qz128 Qzb0 Qz197.
Import Qzfb0 Qz423.
Import Qzfb1 Qz35e.
Local Opaque guest_table evaluate.
Import Qzfbd Qzfcc Qzfbc Qza1 Qz12c Qzd9f Qz136 Qz190 Qz36b Qz9c Qz12b.
Import Qzfcd Qzfce Qz15e Qz133 Qz15d.
Local Opaque endpoint_pricing.
Lemma saturated_local {F}(s t:state 64 F) key name a b c d q rv:
mapped s ->FLOOKUP(locals s)name=Some(call_value a b c d) ->
evaluate(DecCall key One(strlit "sat_word")[Var Local name]q,s)=(Some(panSem.Return rv),t) ->
exists (u z:state 64 F),mapped u /\memory_globals u=memory_globals s /\
locals u=locals s |+ (key,ValWord(saturated_operand a b c d)) /\evaluate(q,u)=(Some(panSem.Return rv),z).
Proof.
intros M A;apply(quote_quad_binding s t key name (strlit "sat_word")(strlit "v")(function_body guestFn_sat_word)q (call_value a b c d) _ rv M A).
- vm_compute;reflexivity.
- reflexivity.
- intros en mid out;exact(sat_word_result en mid a b c d out).
Qed.
Theorem single_range_fits {F}(s t:state 64 F)ev cur a b c d h i j k fee delta:
mapped s ->frame_record ev ->active_child s ev ->gas_cell s ev 32=panSem.Word cur ->w2n cur mod 32=0 ->
FLOOKUP(locals s)(strlit "start")=Some(call_value a b c d) ->FLOOKUP(locals s)(strlit "size")=Some(call_value h i j k) ->
evaluate(function_body guestFn_extend_memory_cost1,s)=(Some(panSem.Return(panSem.RStruct[ValWord fee;ValWord delta])),t) ->
fee<>gas_ceiling_word ->saturated_operand h i j k=n2w 0 \/
w2n(saturated_operand a b c d)+w2n(saturated_operand h i j k)<=w2n cur+w2n delta.
Proof.
intros M Fr Ev Len Al Start Size E Fin.
destruct(decide(call_value h i j k=zero_value))as[Z|NZ].
{ injection Z as -> -> -> ->;left;reflexivity. }
right;unfold function_body in E;cbn[guestFn_extend_memory_cost1 body]in E.
lazymatch type of E with evaluate(DecCall _ _ _ _ ?q,_)=_=>destruct(quote_quad_binding s t (strlit "z")(strlit "size")(strlit "u256_is_zero")(strlit "a")(function_body guestFn_u256_is_zero)q (call_value h i j k)(n2w 0)_ M Size ltac:(vm_compute;reflexivity) eq_refl ltac:(intros en mid out A;exact(nonzero_test en mid h i j k out A NZ)) E)as(u & z & Mu & Du & Lu & Guard) end.
assert(Z:has_word u(strlit "z")(n2w 0))by(unfold has_word;rewrite Lu,FLOOKUP_UPDATE;reflexivity).
lazymatch type of Guard with evaluate(Seq(If ?g _ _) _,_)=_=>assert(G:eval u g=Some(ValWord(n2w 0)))by(cbn[eval];rewrite Z;reflexivity) end.
pose proof(guard_return _ _ _ _ _ _ _ G Guard)as Calls.
assert(St:FLOOKUP(locals u)(strlit "start")=Some(call_value a b c d))by(rewrite Lu,FLOOKUP_UPDATE;exact Start).
destruct(saturated_local _ _ _ _ _ _ _ _ _ _ Mu St Calls)as(v & last & Mv & Dv & Lv & Next).
assert(Sz:FLOOKUP(locals v)(strlit "size")=Some(call_value h i j k))by(rewrite Lv,FLOOKUP_UPDATE;cbn;rewrite Lu,FLOOKUP_UPDATE;exact Size).
destruct(saturated_local _ _ _ _ _ _ _ _ _ _ Mv Sz Next)as(w & final & Mw & Dw & Lw & Run).
pose proof(eq_trans Dw(eq_trans Dv Du))as Data.
apply(priced_range_fits w final ev cur _ _ fee delta Mw Fr);try assumption.
+ unfold active_child;rewrite(f_equal snd Data:globals w=globals s);exact Ev.
+ unfold gas_cell;rewrite(f_equal fst Data:memory w=memory s);exact Len.
+ unfold has_word;rewrite Lw,FLOOKUP_UPDATE;cbn;rewrite Lv,FLOOKUP_UPDATE;reflexivity.
+ unfold has_word;rewrite Lw,FLOOKUP_UPDATE;reflexivity.
Qed.
End Qzfcf.

Module Qzfd0.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import asm.
Import panLang.
Import panSem panProps.
Import Qzb Qzc Qz16 Qz1e Qz25 Qz73 Qz71 Qz76 Qz77.
Open Scope N_scope.

Import Parameters SourceSemantics.
Import Qz1c Qz74 Qz8a.
Import Qz8b Qz8d.

Import string.
Import mlstring.
Import Qzf Qzd Qza.
Import Ast.

Import Qz17 Qz11 Qz12 Qz14 Qz13 Qz75 Qz16.
Import Qz8e Qz8f Qz1f.
Import Qz90 Qz22 Qz8a.
Import Qz10f Qz99.
Import Qz110.
Import backend_common.
Import Qzfaf Qz128 Qzb0 Qz197.
Import Qzfb0 Qz35e Qz1d7.
Definition memory_price_words w:=3*w+w*w/512.
Definition memory_paid_words budget:=N.sqrt(768*768+512*(budget+1)-1)-768.
Example block_memory_words_checked:memory_paid_words 200000000=319232.
Proof. vm_compute;reflexivity. Qed.
Lemma memory_price_inverse w budget:memory_price_words w<=budget ->w<=memory_paid_words budget.
Proof.
unfold memory_price_words,memory_paid_words;intro H.
pose proof(N.div_mod (w*w)512 ltac:(discriminate))as D;pose proof(N.mod_lt(w*w)512 ltac:(discriminate))as R.
assert(Sq:(w+768)*(w+768)<=768*768+512*(budget+1)-1)by nia.
apply N.sqrt_le_mono in Sq;rewrite N.sqrt_square in Sq;lia.
Qed.
Lemma memory_square_low (w:word 64):w2n w<4294967296 ->w2n(fst(square_parts w))=w2n w*w2n w.
Proof.
intro Small;assert(A:(w && n2w 4294967295)%w=w).
{ unfold word_and;change(w2n(n2w 4294967295:word 64))with(N.ones 32);rewrite N.land_ones,N.mod_small,n2w_w2n;[reflexivity|exact Small]. }
assert(B:word_lsr w 32=n2w 0).
{ rewrite <-(n2w_w2n(word_lsr w 32)),w2n_lsr,N.div_small;[reflexivity|exact Small]. }
unfold square_parts;rewrite A,B, mul_zero_word.
assert(Z:(w*n2w 0)%w=n2w 0)by(unfold word_mul;rewrite N.mul_0_r;reflexivity).
rewrite Z;change (w2n(fst(word_add_carry(w*w)%w(n2w 0)(n2w 0)))=w2n w*w2n w).
unfold word_add_carry;cbn[fst];unfold word_mul;rewrite !w2n_n2w;change(w2n(n2w 0:word 64))with 0;rewrite !N.add_0_r;change(dimword 64)with 18446744073709551616;repeat rewrite N.mod_small by nia;reflexivity.
Qed.
Lemma memory_square_high_small (w:word 64):w2n w<4294967296 ->snd(square_parts w)=n2w 0.
Proof.
intro Small;assert(A:(w && n2w 4294967295)%w=w).
{ unfold word_and;change(w2n(n2w 4294967295:word 64))with(N.ones 32);rewrite N.land_ones,N.mod_small,n2w_w2n;[reflexivity|exact Small]. }
assert(B:word_lsr w 32=n2w 0).
{ rewrite <-(n2w_w2n(word_lsr w 32)),w2n_lsr,N.div_small;[reflexivity|exact Small]. }
unfold square_parts;rewrite A,B, mul_zero_word.
assert(Z:(w*n2w 0)%w=n2w 0)by(unfold word_mul;rewrite N.mul_0_r;reflexivity).
rewrite Z;change((n2w 0+(n2w 0+(n2w 0+(snd(word_add_carry(w*w)%w(n2w 0)(n2w 0))+n2w 0))))%w=n2w 0).
assert(No:snd(word_add_carry(w*w)%w(n2w 0)(n2w 0))=n2w 0).
{ unfold word_add_carry;cbn[snd];change(w2n(n2w 0:word 64))with 0;rewrite !N.add_0_r.
destruct(dimword 64<=?w2n(w*w)%w)eqn:Large;[apply N.leb_le in Large;pose proof(w2n_lt(w*w)%w);lia|reflexivity]. }
rewrite No;reflexivity.
Qed.
Import Qzfcc.
Lemma aligned_words_result {F}(s t:state 64 F)x out:
code s=guest_table ->has_word s(strlit "n")x ->w2n x mod 32=0 ->
evaluate(function_body guestFn_words_of,s)=(Some(panSem.Return out),t) ->out=ValWord(word_lsr x 5).
Proof.
intros C X Al Run;destruct(returned_bind_state _ _ _ _ _ _ _ _ Run)as(args & pc & ls & rt & val & mid & z & Args & L & Call & Ret & _).
cbn[extra.OPT_MMAP eval]in Args;rewrite X in Args;injection Args as <-.
assert(D:FLOOKUP guest_table(strlit "ceil32")=Some([(strlit "v",One)],(function_body guestFn_ceil32,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite C,D in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Call with evaluate(_,?en)=_=>pose proof(ceil32_aligned_result en mid x val eq_refl Al Call)as -> end.
apply returned_expression in Ret;cbn[eval set_var set_locals locals]in Ret;rewrite FLOOKUP_UPDATE in Ret;injection Ret as <-;reflexivity.
Qed.
Theorem nonsaturated_memory_price {F}(s t:state 64 F)x fee:
code s=guest_table ->has_word s(strlit "size")x ->
evaluate(function_body guestFn_memory_gas_cost,s)=(Some(panSem.Return (ValWord fee)),t) ->
(fee<>gas_ceiling_word \/ (w2n x mod 32=0 /\w2n x/32<4294967296)) ->exists n,w2n x<=32*n+31 /\w2n fee=memory_price_words n /\(w2n x mod 32=0 ->n=w2n x/32).
Proof.
intros C X Run Finite.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Run)as(args & pc & ls & rt & val & z & u & Args & Look & WRun & Tail & _).
cbn[extra.OPT_MMAP eval]in Args;rewrite X in Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "words_of")=Some([(strlit "n",One)],(function_body guestFn_words_of,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite C,Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of WRun with evaluate(_,?en)=_=>destruct(words_length en z x val C eq_refl WRun)as(w & -> & Len & Max)end.
lazymatch type of Tail with evaluate(_,?st)=_=>set(mid:=st)in Tail end.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Tail)as(args & pc & ls & rt & val & z2 & u2 & Args2 & Look2 & Mul & End & _).
assert(W:has_word mid(strlit "w")w)by(apply Qz197.bind_same).
cbn[extra.OPT_MMAP eval]in Args2;rewrite W in Args2;injection Args2 as <-.
assert(Cm:code mid=guest_table)by(unfold mid;change(code z=guest_table);rewrite(evaluate_code_invariant _ _ _ _ WRun);exact C).
unfold lookup_code in Look2;rewrite Cm,mul64_lookup in Look2;destruct(_ && _)%bool in Look2;[injection Look2 as <- <- <-|discriminate Look2].
lazymatch type of Mul with evaluate(_,?en)=_=>pose proof(square_guest en z2 w val ltac:(unfold has_word;cbn[locals set_locals];change(FLOOKUP(FEMPTY |+ (strlit "a",ValWord w) |+ (strlit "b",ValWord w))(strlit "a")=Some(ValWord w));rewrite !FLOOKUP_UPDATE;reflexivity) eq_refl Mul)as -> end.
lazymatch type of End with evaluate(Seq(If ?g _ _) _,?st)=_=>set(last:=st)in End;assert(G:eval last g=Some(ValWord(if bool_decide(snd(square_parts w)=n2w 0)then n2w 0 else n2w 1))) end.
{ cbn[eval last set_var set_locals locals];rewrite FLOOKUP_UPDATE;change(Some(ValWord(if negb(bool_decide(snd(square_parts w)=n2w 0)) then n2w 1 else n2w 0))=Some(ValWord(if bool_decide(snd(square_parts w)=n2w 0)then n2w 0 else n2w 1):panSem.v 64));destruct(bool_decide(snd(square_parts w)=n2w 0));reflexivity. }
pose proof(guard_return _ _ _ _ _ _ _ G End)as Choice.
destruct(bool_decide(snd(square_parts w)=n2w 0))eqn:High.
2:{ change(Some(ValWord gas_ceiling_word)=Some(ValWord fee))in Choice;injection Choice as <-;destruct Finite as[Bad|(Al & Small)];[contradiction|].
lazymatch type of WRun with evaluate(_,?en)=_=>pose proof(aligned_words_result en z x (ValWord w) C eq_refl Al WRun)as U;injection U as U end.
assert(HighZero:snd(square_parts w)=n2w 0)by(apply memory_square_high_small;rewrite U,w2n_lsr;exact Small).
assert(Yes:bool_decide(snd(square_parts w)=n2w 0)=true)by(now apply bool_decide_spec);congruence. }
apply bool_decide_spec in High;pose proof(square_high_bound _ Max High)as Small.
pose proof(memory_square_low _ Small)as Low.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Choice)as(vs & body & ls & sh & out & z3 & fin & AddArgs & L & Add & Ret & _).
assert(Wl:has_word last(strlit "w")w)by(unfold last,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact W).
assert(Sq:FLOOKUP(locals last)(strlit "sq")=Some(panSem.RStruct[ValWord(fst(square_parts w));ValWord(snd(square_parts w))]))by(unfold last;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
set(left:=(w*n2w 3)%w);set(right:=word_lsr(fst(square_parts w))9).
assert(Args3:vs=[ValWord left;ValWord right]).
{ cbn[extra.OPT_MMAP eval]in AddArgs;rewrite Wl,Sq in AddArgs;injection AddArgs as <-;reflexivity. }
subst vs;assert(Cz:code last=guest_table)by(unfold last;change(code z2=guest_table);rewrite(evaluate_code_invariant _ _ _ _ Mul);exact Cm).
assert(Fadd:FLOOKUP guest_table(strlit "add_sat")=Some([(strlit "a",One);(strlit "b",One)],(function_body guestFn_add_sat,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite Cz,Fadd in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
assert(A:w2n left=w2n w*3)by(unfold left,word_mul;rewrite w2n_n2w,N.mod_small;[reflexivity|change(w2n w*w2n(n2w 3:word 64)<18446744073709551616);change(w2n(n2w 3:word 64))with 3;lia]).
assert(B:w2n right=(w2n w*w2n w)/512)by(unfold right;rewrite w2n_lsr,Low;reflexivity).
assert(Fit:w2n left+w2n right<dimword 64).
{ rewrite A,B;change(dimword 64)with 18446744073709551616;assert(Lim:w2n w*w2n w<=18446744065119617025)by nia.
pose proof(N.div_le_mono _ _ 512 ltac:(discriminate) Lim)as U;change(18446744065119617025/512)with 36028797002186752 in U;lia. }
lazymatch type of Add with evaluate(_,?en)=_=>pose proof(add_sat_no_overflow en z3 left right out ltac:(unfold has_word;cbn[set_locals locals];change(FLOOKUP(FEMPTY |+ (strlit "a",ValWord left) |+ (strlit "b",ValWord right))(strlit "a")=Some(ValWord left));rewrite !FLOOKUP_UPDATE;reflexivity) eq_refl Fit Add)as -> end.
apply returned_expression in Ret;cbn [eval set_var set_locals locals]in Ret;rewrite FLOOKUP_UPDATE in Ret;injection Ret as <-.
exists(w2n w);split;[exact Len|split;[unfold word_add,memory_price_words;rewrite w2n_n2w,N.mod_small by exact Fit;lia|]].
intro Al;lazymatch type of WRun with evaluate(_,?en)=_=>pose proof(aligned_words_result en z x (ValWord w) C eq_refl Al WRun)as U;injection U as -> end;rewrite w2n_lsr;reflexivity.
Qed.
Corollary paid_memory_size {F}(s t:state 64 F)x fee budget:
code s=guest_table ->has_word s(strlit "size")x ->
evaluate(function_body guestFn_memory_gas_cost,s)=(Some(panSem.Return(ValWord fee)),t) ->
w2n fee<=budget ->budget<18446744073709551615 ->w2n x<=32*memory_paid_words budget+31.
Proof.
intros C X Run Paid Cap;assert(Finite:fee<>gas_ceiling_word)by(intro Eq;subst fee;change(w2n gas_ceiling_word)with 18446744073709551615 in Paid;lia).
destruct(nonsaturated_memory_price s t x fee C X Run (or_introl Finite))as(n & Len & Fee & _);rewrite Fee in Paid;pose proof(memory_price_inverse n budget Paid);lia.
Qed.
Corollary paid_aligned_memory {F}(s t:state 64 F)x fee:
code s=guest_table ->has_word s(strlit "size")x ->w2n x mod 32=0 ->
evaluate(function_body guestFn_memory_gas_cost,s)=(Some(panSem.Return(ValWord fee)),t) ->
w2n fee<=200000000 ->w2n x<=10215424.
Proof.
intros C X Al Run Paid;pose proof(paid_memory_size s t x fee 200000000 C X Run Paid ltac:(reflexivity))as H.
rewrite block_memory_words_checked in H;pose proof(N.div_mod(w2n x)32 ltac:(discriminate));lia.
Qed.
End Qzfd0.

Module Qzfd1.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import asm.
Import panLang.
Import panSem panProps.
Import Qzb Qzc Qz16 Qz1e Qz25 Qz73 Qz71 Qz76 Qz77.
Open Scope N_scope.

Import Parameters SourceSemantics.
Import Qz1c Qz74 Qz8a.
Import Qz8b Qz8d.

Import string.
Import mlstring.
Import Qzf Qzd Qza.
Import Ast.

Import Qz17 Qz11 Qz12 Qz14 Qz13 Qz75 Qz16.
Import Qz8e Qz8f Qz1f.
Import Qz90 Qz22 Qz8a.
Import Qz10f Qz99.
Import Qz110.
Import backend_common.
Import Qzfaf Qz128 Qzb0 Qz197.
Import Qzfb0 Qz423.
Import Qzfb1 Qz35e.
Local Opaque guest_table evaluate.
Import Qzfbc Qzfd0.
Lemma memory_cost_binding {F}(s t:state 64 F)key name x q rv:
code s=guest_table ->has_word s name x ->
evaluate(DecCall key One(strlit "memory_gas_cost")[Var Local name]q,s)=(Some(panSem.Return rv),t) ->
exists (en z:state 64 F) val (u last:state 64 F),code en=guest_table /\has_word en(strlit "size")x /\
evaluate(function_body guestFn_memory_gas_cost,en)=(Some(panSem.Return val),z) /\
code u=guest_table /\locals u=locals s |+ (key,val) /\evaluate(q,u)=(Some(panSem.Return rv),last).
Proof.
intros C X Run;destruct(returned_bind_state _ _ _ _ _ _ _ _ Run)as(vs & pc & ls & rt & val & z & endp & A & L & Body & Tail & _).
cbn[extra.OPT_MMAP eval]in A;rewrite X in A;injection A as <-.
assert(Fn:FLOOKUP guest_table(strlit "memory_gas_cost")=Some([(strlit "size",One)],(function_body guestFn_memory_gas_cost,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite C,Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Body with evaluate(_,?en)=_=>lazymatch type of Tail with evaluate(_,?u)=_=>exists en,z,val,u,endp end end.
repeat split;try assumption;exact(eq_trans(evaluate_code_invariant _ _ _ _ Body) C).
Qed.
Theorem paid_growth_quote {F}(s t:state 64 F)before after fee delta:
code s=guest_table ->has_word s(strlit "before")before ->has_word s(strlit "after")after ->
w2n before<w2n after ->evaluate(rounding_decision,s)=(Some(panSem.Return(panSem.RStruct[ValWord fee;ValWord delta])),t) ->
fee<>gas_ceiling_word ->
exists (pre post pz sz:state 64 F) cb ca,code pre=guest_table /\code post=guest_table /\
has_word pre(strlit "size")before /\has_word post(strlit "size")after /\
evaluate(function_body guestFn_memory_gas_cost,pre)=(Some(panSem.Return(ValWord cb)),pz) /\
evaluate(function_body guestFn_memory_gas_cost,post)=(Some(panSem.Return(ValWord ca)),sz) /\
fee=(ca-cb)%w /\delta=(after-before)%w /\ca<>gas_ceiling_word /\
(w2n cb+w2n fee<=200000000 ->w2n after mod 32=0 ->w2n after<=10215424).
Proof.
intros C B A Grow Run Fin.
unfold rounding_decision,function_body in Run;cbn[guestFn_extend_memory_cost1 body]in Run.
assert(G:eval s(Cmp NotLower(Var Local(strlit "before"))(Var Local(strlit "after")))=Some(ValWord(n2w 0))).
{ cbn[eval];rewrite B,A;cbn[ValWord word_cmp];rewrite word_lo_w2n;assert(T:(w2n before <? w2n after)=true)by(now apply N.ltb_lt);rewrite T;reflexivity. }
pose proof(guard_return _ _ _ _ _ _ _ G Run)as Tail.
destruct(memory_cost_binding _ _ _ _ _ _ _ C A Tail)as(post & sz & cv & u & zz & Cpost & Apost & After & Cu & Lu & More).
assert(Bu:has_word u(strlit "before")before)by(unfold has_word;rewrite Lu,FLOOKUP_UPDATE;exact B).
destruct(memory_cost_binding _ _ _ _ _ _ _ Cu Bu More)as(pre & pz & bv & v & endp & Cpre & Bpre & Before & Cv & Lv & Guard).
destruct(split_quote_guard _ _ _ _ _ _ Guard)as[Bad|(NotMax & Last)];[injection Bad as <- <-;contradiction|].
apply returned_expression in Last;cbn[eval extra.OPT_MMAP]in Last;rewrite Lv,!FLOOKUP_UPDATE in Last;cbn in Last;rewrite Lu,!FLOOKUP_UPDATE in Last.
unfold has_word in A,B;rewrite A,B in Last.
destruct cv as[[ca]| |],bv as[[cb]| |];try discriminate Last.
injection Last as <- <-.
assert(Finite:ca<>gas_ceiling_word).
{ intro Eq;subst ca;cbn[eval]in NotMax;rewrite Lv,FLOOKUP_UPDATE in NotMax;cbn in NotMax;rewrite Lu,FLOOKUP_UPDATE in NotMax;discriminate. }
exists pre,post,pz,sz,cb,ca;repeat first[assumption|split;[reflexivity|]|split;[assumption|]].
intros Paid Al;apply(paid_aligned_memory post sz after ca Cpost Apost Al After).
destruct(N.le_gt_cases(w2n cb)(w2n ca))as[Le|Gt];[rewrite word_sub_w2n in Paid by(now apply WORD_LS);lia|lia].
Qed.
End Qzfd1.

Module Qzfd2.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import asm.
Import panLang.
Import panSem panProps.
Import Qzb Qzc Qz16 Qz1e Qz25 Qz73 Qz71 Qz76 Qz77.
Open Scope N_scope.

Import Parameters SourceSemantics.
Import Qz1c Qz74 Qz8a.
Import Qz8b Qz8d.

Import string.
Import mlstring.
Import Qzf Qzd Qza.
Import Ast.

Import Qz17 Qz11 Qz12 Qz14 Qz13 Qz75 Qz16.
Import Qz8e Qz8f Qz1f.
Import Qz90 Qz22 Qz8a.
Import Qz10f Qz99.
Import Qz110.
Import backend_common.
Import Qzfaf Qz128 Qzb0 Qz197.
Import Qzfb0 Qz423.
Import Qzfb1 Qz35e.
Local Opaque guest_table evaluate.
Import Qzfbc Qzfd0.
Import Qzfd1.
Lemma memory_words_monotone x y:x<=y ->memory_price_words x<=memory_price_words y.
Proof. unfold memory_price_words;intro H;pose proof(N.div_le_mono (x*x)(y*y)512 ltac:(discriminate) (N.mul_le_mono _ _ _ _ H H));lia. Qed.
Definition memory_marginal (before fee delta:word 64):=
memory_price_words((w2n before+w2n delta)/32)=memory_price_words(w2n before/32)+w2n fee /\ w2n fee<72057594037927936.
Theorem rounded_memory_marginal {F}(s t:state 64 F)before after fee delta:
code s=guest_table ->has_word s(strlit "before")before ->has_word s(strlit "after")after ->
evaluate(rounding_decision,s)=(Some(panSem.Return(panSem.RStruct[ValWord fee;ValWord delta])),t) ->
w2n before mod 32=0 ->w2n delta mod 32=0 ->fee<>gas_ceiling_word ->memory_marginal before fee delta.
Proof.
intros C B A Run Al Align Fin;unfold memory_marginal.
destruct(N.lt_ge_cases(w2n before)(w2n after))as[Grow|Covered].
- destruct(paid_growth_quote s t before after fee delta C B A Grow Run Fin)
as(pre & post & pz & sz & cb & ca & Cp & Cs & Bp & Asz & OldRun & NewRun & Fee & Delta & FinC & _).
assert(High:w2n after<137438953472)by(apply(nonsaturated_memory_size post sz after (ValWord ca) Cs Asz NewRun);intro E;injection E as Bad;contradiction).
assert(Small:w2n before/32<4294967296)by(pose proof(N.div_mod(w2n before)32 ltac:(discriminate));lia).
destruct(nonsaturated_memory_price pre pz before cb Cp Bp OldRun (or_intror(conj Al Small)))as(n & _ & Price & N);rewrite(N Al)in Price.
assert(Size:w2n before+w2n delta=w2n after)by(rewrite Delta,word_sub_w2n by(apply WORD_LS;lia);lia).
assert(Ali:w2n after mod 32=0)by(rewrite <-Size;rewrite N.add_mod by discriminate;rewrite Al,Align;reflexivity).
destruct(nonsaturated_memory_price post sz after ca Cs Asz NewRun (or_introl FinC))as(m & _ & Cost & W);rewrite(W Ali)in Cost.
assert(Le:w2n cb<=w2n ca)by(rewrite Price,Cost;apply memory_words_monotone,N.div_le_mono;lia).
assert(D:w2n fee=w2n ca-w2n cb)by(rewrite Fee,word_sub_w2n by(now apply WORD_LS);reflexivity).
rewrite Size;split;[lia|].
assert(H:w2n after/32<=4294967295)by(pose proof(N.div_mod(w2n after)32 ltac:(discriminate));lia).
pose proof(memory_words_monotone _ _ H)as Max;change(memory_price_words 4294967295)with 36028809887088637 in Max;lia.
- unfold rounding_decision,function_body in Run;cbn[guestFn_extend_memory_cost1 body]in Run.
assert(G:eval s(Cmp NotLower(Var Local(strlit "before"))(Var Local(strlit "after")))=Some(ValWord(n2w 1))).
{ cbn[eval];rewrite B,A;cbn[ValWord word_cmp];rewrite word_lo_w2n;assert(T:(w2n before <? w2n after)=false)by(now apply N.ltb_ge);rewrite T;reflexivity. }
pose proof(guard_return _ _ _ _ _ _ _ G Run)as Early;injection Early as <- <-.
change(w2n(n2w 0:word 64))with 0;rewrite !N.add_0_r;split;reflexivity.
Qed.
End Qzfd2.

Module Qzfd3.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import asm.
Import panLang.
Import panSem panProps.
Import Qzb Qzc Qz16 Qz1e Qz25 Qz73 Qz71 Qz76 Qz77.
Open Scope N_scope.

Import Parameters SourceSemantics.
Import Qz1c Qz74 Qz8a.
Import Qz8b Qz8d.

Import string.
Import mlstring.
Import Qzf Qzd Qza.
Import Ast.

Import Qz17 Qz11 Qz12 Qz14 Qz13 Qz75 Qz16.
Import Qz8e Qz8f Qz1f.
Import Qz90 Qz22 Qz8a.
Import Qz10f Qz99.
Import Qz110.
Import backend_common.
Import Qzfaf Qz128 Qzb0 Qz197.
Import Qzfb0 Qz423.
Import Qzfb1 Qz35e.
Local Opaque guest_table evaluate.
Import Qzfbd Qzfbc Qza1 Qz12c Qzd9f Qz136 Qz190 Qz36b Qz9c Qz12b.
Import Qzfcd Qzfce Qz15e Qz133 Qz15d.

Import Qzfd1 Qzfd0 Qzfcc Qzfbf Qzfcf.
Import Qzfd2.
Lemma endpoint_memory_marginal {F}(s t:state 64 F)ev cur off size fee delta:
mapped s ->frame_record ev ->active_child s ev ->gas_cell s ev 32=panSem.Word cur ->
w2n cur mod 32=0 ->has_word s(strlit "s")off ->has_word s(strlit "n")size ->
evaluate(endpoint_pricing,s)=(Some(panSem.Return(panSem.RStruct[ValWord fee;ValWord delta])),t) ->
fee<>gas_ceiling_word ->w2n delta mod 32=0 ->memory_marginal cur fee delta.
Proof.
intros M Fr Ev Len Al Off Size Run Fin Align.
unfold endpoint_pricing,function_body in Run;cbn[guestFn_extend_memory_cost1 body]in Run.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Run)as(vs & pc & ls & rt & out & mid & last & Args & L & Body & Tail & _).
cbn[extra.OPT_MMAP eval]in Args;rewrite Off,Size in Args;injection Args as <-.
assert(D:FLOOKUP guest_table(strlit "add_sat")=Some([(strlit "a",One);(strlit "b",One)],(function_body guestFn_add_sat,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),D in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Body with evaluate(_,?en)=_=>set(entry:=en)in Body end.
destruct(sat_lower entry mid off out eq_refl Body)as(endpoint & -> & Min).
pose proof(@read_only_sound F (fun _=>false) ltac:(intros f Bad;discriminate Bad)(function_body guestFn_add_sat) eq_refl entry mid _ (proj1 M) Body)as Data.
lazymatch type of Tail with evaluate(_,?st)=_=>set(u:=st)in Tail end.
assert(Ep:has_word u(strlit "endp")endpoint)by(unfold u,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(G:eval u(Cmp Equal(Var Local(strlit "endp"))(panLang.Const gas_ceiling_word))=Some(ValWord(if bool_decide(endpoint=gas_ceiling_word)then n2w 1 else n2w 0)))by(cbn[eval];rewrite Ep;reflexivity).
pose proof(guard_return _ _ _ _ _ _ _ G Tail)as Branch;destruct(bool_decide(endpoint=gas_ceiling_word))eqn:Z.
{ change(Some(panSem.RStruct[ValWord gas_ceiling_word;ValWord(n2w 0)])=Some(panSem.RStruct[ValWord fee;ValWord delta]))in Branch;injection Branch as <- <-;contradiction. }
assert(NZ:endpoint<>gas_ceiling_word)by(intro Eq;assert(B:bool_decide(endpoint=gas_ceiling_word)=true)by(now apply bool_decide_spec);congruence).
destruct(nonsaturated_add_extent entry mid off size (ValWord endpoint) eq_refl eq_refl Body ltac:(intros H;injection H as Eq;contradiction))as(sum & Eq & Exact);injection Eq as <-.
destruct(returned_decl _ _ _ _ _ _ _ Branch)as(value & z & Read & More & _).
assert(Mu:mapped u)by(exact(mapped_preserved _ entry mid _ Body M)).
assert(Eu:active_child u ev)by(unfold active_child;rewrite(f_equal snd Data:globals u=globals s);exact Ev).
assert(Cu:gas_cell u ev 32=panSem.Word cur)by(unfold gas_cell;rewrite(f_equal fst Data:memory u=memory s);exact Len).
change(eval u(frame_slot 32)=Some value)in Read;rewrite(frame_slot_read u ev 32 cur Eu (scalar_frame_access u ev 32 Mu Fr ltac:(lia)eq_refl) Cu)in Read;injection Read as <-.
lazymatch type of More with evaluate(_,?st)=_=>set(v:=st)in More end.
assert(Cv:has_word v(strlit "cur")cur)by(unfold v,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Ev':has_word v(strlit "endp")endpoint)by(unfold v,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Ep).
destruct(bound_ceil_local v _ _ _ _ _ _ (proj1 Mu) Cv More)as(before & v1 & z1 & C1 & Loc1 & _ & Same & Next);specialize(Same Al);subst before.
assert(Ep1:has_word v1(strlit "endp")endpoint)by(unfold has_word;rewrite Loc1,FLOOKUP_UPDATE;exact Ev').
destruct(bound_ceil_local _ _ _ _ _ _ _ C1 Ep1 Next)as(after & v2 & z2 & C2 & Loc2 & _ & _ & Decision).
assert(Bo:has_word v2(strlit "before")cur)by(unfold has_word;rewrite Loc2,FLOOKUP_UPDATE;cbn;rewrite Loc1,FLOOKUP_UPDATE;reflexivity).
assert(Af:has_word v2(strlit "after")after)by(unfold has_word;rewrite Loc2,FLOOKUP_UPDATE;reflexivity).
exact(rounded_memory_marginal v2 z2 cur after fee delta C2 Bo Af Decision Al Align Fin).
Qed.
Theorem single_memory_marginal {F}(s t:state 64 F)ev cur a b c d h i j k fee delta:
mapped s ->frame_record ev ->active_child s ev ->gas_cell s ev 32=panSem.Word cur ->w2n cur mod 32=0 ->
FLOOKUP(locals s)(strlit "start")=Some(call_value a b c d) ->FLOOKUP(locals s)(strlit "size")=Some(call_value h i j k) ->
evaluate(function_body guestFn_extend_memory_cost1,s)=(Some(panSem.Return(panSem.RStruct[ValWord fee;ValWord delta])),t) ->
fee<>gas_ceiling_word ->memory_marginal cur fee delta.
Proof.
intros M Fr Ev Len Al Start Size E Fin.
destruct(aligned_single_expansion s t _ (proj1 M) E)as(f & d' & [= <- <-] & Align).
destruct(decide(call_value h i j k=zero_value))as[Z|NZ].
{ rewrite Z in Size;unfold function_body in E;cbn[guestFn_extend_memory_cost1 body]in E.
lazymatch type of E with evaluate(DecCall _ _ _ _ ?q,_)=_=>destruct(quote_quad_binding s t (strlit "z")(strlit "size")(strlit "u256_is_zero")(strlit "a")(function_body guestFn_u256_is_zero)q zero_value (n2w 1)_ M Size ltac:(vm_compute;reflexivity) eq_refl zero_value_test E)as(u & z & _ & _ & L & Guard)end.
assert(Zu:has_word u(strlit "z")(n2w 1))by(unfold has_word;rewrite L,FLOOKUP_UPDATE;reflexivity).
lazymatch type of Guard with evaluate(Seq(If ?g _ _) _,_)=_=>assert(G:eval u g=Some(ValWord(n2w 1)))by(cbn[eval];rewrite Zu;reflexivity)end.
pose proof(guard_return _ _ _ _ _ _ _ G Guard)as Early;injection Early as <- <-.
unfold memory_marginal;change(w2n(n2w 0:word 64))with 0;rewrite !N.add_0_r;split;reflexivity. }
unfold function_body in E;cbn[guestFn_extend_memory_cost1 body]in E.
lazymatch type of E with evaluate(DecCall _ _ _ _ ?q,_)=_=>destruct(quote_quad_binding s t (strlit "z")(strlit "size")(strlit "u256_is_zero")(strlit "a")(function_body guestFn_u256_is_zero)q (call_value h i j k)(n2w 0)_ M Size ltac:(vm_compute;reflexivity) eq_refl ltac:(intros en mid out A;exact(nonzero_test en mid h i j k out A NZ)) E)as(u & z & Mu & Du & Lu & Guard) end.
assert(Z:has_word u(strlit "z")(n2w 0))by(unfold has_word;rewrite Lu,FLOOKUP_UPDATE;reflexivity).
lazymatch type of Guard with evaluate(Seq(If ?g _ _) _,_)=_=>assert(G:eval u g=Some(ValWord(n2w 0)))by(cbn[eval];rewrite Z;reflexivity) end.
pose proof(guard_return _ _ _ _ _ _ _ G Guard)as Calls.
assert(St:FLOOKUP(locals u)(strlit "start")=Some(call_value a b c d))by(rewrite Lu,FLOOKUP_UPDATE;exact Start).
destruct(saturated_local _ _ _ _ _ _ _ _ _ _ Mu St Calls)as(v & last & Mv & Dv & Lv & Next).
assert(Sz:FLOOKUP(locals v)(strlit "size")=Some(call_value h i j k))by(rewrite Lv,FLOOKUP_UPDATE;cbn;rewrite Lu,FLOOKUP_UPDATE;exact Size).
destruct(saturated_local _ _ _ _ _ _ _ _ _ _ Mv Sz Next)as(w & final & Mw & Dw & Lw & Run).
pose proof(eq_trans Dw(eq_trans Dv Du))as Data.
apply(endpoint_memory_marginal w final ev cur (saturated_operand a b c d)(saturated_operand h i j k) fee delta Mw Fr);try assumption.
+ unfold active_child;rewrite(f_equal snd Data:globals w=globals s);exact Ev.
+ unfold gas_cell;rewrite(f_equal fst Data:memory w=memory s);exact Len.
+ unfold has_word;rewrite Lw,FLOOKUP_UPDATE;cbn;rewrite Lv,FLOOKUP_UPDATE;reflexivity.
+ unfold has_word;rewrite Lw,FLOOKUP_UPDATE;reflexivity.
Qed.
End Qzfd3.

Module Qzfd4.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import asm.
Import panLang.
Import panSem panProps.
Import Qzb Qzc Qz16 Qz1e Qz25 Qz73 Qz71 Qz76 Qz77.
Open Scope N_scope.

Import Parameters SourceSemantics.
Import Qz1c Qz74 Qz8a.
Import Qz8b Qz8d.

Import string.
Import mlstring.
Import Qzf Qzd Qza.
Import Ast.

Import Qz17 Qz11 Qz12 Qz14 Qz13 Qz75 Qz16.
Import Qz8e Qz8f Qz1f.
Import Qz90 Qz22 Qz8a.
Import Qz10f Qz99.
Import Qz110.
Import backend_common.
Import Qzfaf Qz128 Qzb0 Qz197.
Import Qzfb0 Qz423.
Import Qzfb1 Qz35e.
Local Opaque guest_table evaluate.
Import Qzfbd Qzfcc Qzfbc Qza1 Qz12c Qzd9f Qz136 Qz190 Qz36b Qz9c Qz12b.
Import Qzfcd Qzfce Qz15e Qz133 Qz15d.
Local Opaque endpoint_pricing.
Import Qzfcf Qzfbf Qz505.
Example single_quote_read_only:arithmetic_read_only (arithmetic_reader 5)(function_body guestFn_extend_memory_cost1)=true.
Proof. vm_compute;reflexivity. Qed.
Import Qzfd3 Qzfd2 Qz160.
Lemma bound_marginal_quote {F}(s t:state 64 F) key sh es q rv:
mapped s ->evaluate(DecCall key sh(strlit "extend_memory_cost1")es q,s)=(Some(panSem.Return rv),t) ->
exists f d (mid last:state 64 F),mapped mid /\memory_globals mid=memory_globals s /\
locals mid=locals s |+ (key,panSem.RStruct[ValWord f;ValWord d]) /\evaluate(q,mid)=(Some(panSem.Return rv),last) /\
w2n d<137438953472 /\w2n d mod 32=0 /\
forall ev cur,frame_record ev ->active_child s ev ->gas_cell s ev 32=panSem.Word cur ->w2n cur mod 32=0 ->
f<>gas_ceiling_word ->memory_marginal cur f d.
Proof.
intros M Run;destruct(returned_bind_state _ _ _ _ _ _ _ _ Run)as(vs & pc & ls & rt & val & z & u & Args & Look & Body & Tail & _).
assert(Fn:FLOOKUP guest_table(strlit "extend_memory_cost1")=Some([(strlit "start",quad_shape);(strlit "size",quad_shape)],(function_body guestFn_extend_memory_cost1,Comb[One;One])))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_ && _)%bool eqn:Well in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Body with evaluate(_,?en)=_=>set(entry:=en)in Body end.
destruct(quote_one_size entry z val (proj1 M) Body)as(f & d & -> & Bound).
destruct(aligned_single_expansion entry z _ (proj1 M) Body)as(f' & d' & Eq & Al);injection Eq as <- <-.
pose proof(arithmetic_read_only_sound _ (arithmetic_reader_sound 5) _ single_quote_read_only entry z _ (proj1 M) Body)as Data.
lazymatch type of Tail with evaluate(_,?mid)=_=>exists f,d,mid,u end.
split;[exact(mapped_preserved _ entry z _ Body M)|split;[exact Data|split;[reflexivity|split;[exact Tail|split;[exact Bound|split;[exact Al|]]]]]].
intros ev cur Fr Ev Cell A Fin.
apply Bool.andb_true_iff in Well as[_ Shapes];apply bool_decide_spec in Shapes.
repeat match goal with H:list.LIST_REL _ (_::_) _ |- _=>inversion H;clear H;subst end.
repeat match goal with H:list.LIST_REL _ [] _ |- _=>inversion H;clear H;subst end.
repeat match goal with H:snd(_,quad_shape)=shape_of ?v |- _=>let x:=fresh in let y:=fresh in let z':=fresh in let w:=fresh in
destruct(shape_is_quad v(eq_sym H))as(x & y & z' & w & ->);clear H end.
eapply(single_memory_marginal entry z ev cur);[exact M|exact Fr|exact Ev|exact Cell|exact A|reflexivity|reflexivity|exact Body|exact Fin].
Qed.
End Qzfd4.

Module Qzfd5.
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
Import Qzd Qzf Qzb Qz99 Qzc4 Qzb0 Qz135 Qzc7 Qz1d6 Qz128 Qzd9 Qz166 Qz171 Qz12c Qzfa.
Open Scope N_scope.
Import Qz1d7.
Import Qz98 Qz8e Qz18e.
Import Qz1d8 Qz9d Qz9c Qz129 Qz13a Qza8 Qz1d9 Qz136 Qzb4.
Import Qz1da Qz133 Qz162.
Import MessageFields Qz9a Qz96 Qz8a.
Import alignment.
Import Qz25b Qz1c6.
Import Qz25c Qz25d.
Import Qz1e.
Import Qzaf Qz9b.
Import Parameters.
Import Qz25f.
Import list.
Import alist.
Import Qzefd Qz9b Qz327 Qzc4 Qz459 Qz98 Qz99 Qz25d Qz248 Qz98b Qz954.
Import Qz1d0 Qz1e3 Qz30f Qz957 Qz257 Qz12c Qz8e Qz256 Qz1e2 Qz2e9 Qz255.
Open Scope N_scope.
Import combin.
Import Qzfc9 Qzc7 Qz953.
Local Opaque evaluate guest_table.
(* Preservation of the frame-memory invariant across extend_memory. *)
Lemma store_one(a:word 64) w dm m m':mem_stores a[w]dm m=Some m' ->m' a=w.
Proof.
cbn [mem_stores];unfold mem_store;destruct(classical_dec _);intro H;[|discriminate H].
injection H as <-;rewrite APPLY_UPDATE_THM;destruct(decide _)as[_|N];[reflexivity|contradiction N;reflexivity].
Qed.


Example mz_closed:forallb(Qz257.entry_ok(strlit "frame_mem_ptr")(fun _=>false))(functions guestAst)=true /\
forallb(Qz257.entry_ok(strlit "scratch_ptr")(fun _=>false))(functions guestAst)=true /\
keeps_key(strlit "frame_mem_ptr")(fun _=>false)(function_body guestFn_memzero)=true /\keeps_key(strlit "scratch_ptr")(fun _=>false)(function_body guestFn_memzero)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
(* The growth branch: the frame memory stays below frame_mem_ptr and covers nlen. *)
Theorem em_grow_eff {F}(s4 s9:state 64 F) ev mem cap nl len x fp sp:
code s4=guest_table ->FLOOKUP(globals s4)(strlit "ev")=Some(ValWord ev) ->
gas_cell s4 ev 24=panSem.Word mem ->gas_cell s4 ev 40=panSem.Word cap ->
FLOOKUP(globals s4)(strlit "frame_mem_ptr")=Some(ValWord fp) ->FLOOKUP(globals s4)(strlit "scratch_ptr")=Some(ValWord sp) ->
has_word s4(strlit "cap")cap ->has_word s4(strlit "len")len ->has_word s4(strlit "nlen")nl ->has_word s4(strlit "expand_by")x ->
w2n mem+w2n cap<=w2n fp ->w2n fp<=w2n sp ->w2n sp+64<=w2n ev ->w2n ev<1099511627776 ->w2n nl<1099511627776 ->w2n cap<1099511627776 ->
evaluate(If(Cmp asm.Lower(lv "cap")(lv "nlen"))em_grow panLang.Skip,s4)=(None,s9) ->
exists cap9 fp9,FLOOKUP(globals s9)(strlit "ev")=Some(ValWord ev) /\gas_cell s9 ev 24=panSem.Word mem /\gas_cell s9 ev 40=panSem.Word cap9 /\
FLOOKUP(globals s9)(strlit "frame_mem_ptr")=Some(ValWord fp9) /\FLOOKUP(globals s9)(strlit "scratch_ptr")=Some(ValWord sp) /\
has_word s9(strlit "len")len /\has_word s9(strlit "nlen")nl /\has_word s9(strlit "expand_by")x /\code s9=guest_table /\
w2n mem+w2n cap9<=w2n fp9 /\w2n fp9<=w2n sp /\w2n nl<=w2n cap9.
Proof.
intros C Ev M24 M40 Fp Sp Hcap0 Hlen0 Hnl0 Hx0 Lm Lf Hev Bev Bnl Bc E9.
rewrite evaluate_eqn in E9;cbn [evaluate_body] in E9.
destruct(eval s4 _)as[[[w]| |]|]eqn:G;try discriminate E9.
destruct(cmp_lower_w _ _ _ _ G)as(c1 & nl1 & Cv & Nv & Lt & Ge).
pose proof(lv_eq _ _ _ c1 Hcap0 Cv)as ->;pose proof(lv_eq _ _ _ nl1 Hnl0 Nv)as ->.
destruct(bool_decide(w=n2w 0))eqn:Z;cbn [negb] in E9.
{ rewrite evaluate_eqn in E9;cbn [evaluate_body] in E9;injection E9 as <-.
apply bool_decide_spec in Z;specialize(Ge Z).
exists cap,fp;repeat split;assumption. }
assert(Wn0:w<>n2w 0)by(intro W0;subst w;rewrite(proj2(bool_decide_spec _)eq_refl)in Z;discriminate Z).
specialize(Lt Wn0).
assert(W2:w2n(cap*n2w 2)%w=w2n cap*2).
{ unfold word_mul;rewrite w2n_n2w;change(w2n(n2w 2:word 64))with 2;apply N.mod_small;change(dimword 64)with 18446744073709551616;lia. }
unfold em_grow in E9;rewrite evaluate_eqn in E9;cbn [evaluate_body] in E9.
destruct(eval s4(Panop Mul [lv "cap";panLang.Const(n2w 2)]))as[v5|]eqn:V5;[|discriminate E9].
destruct(mul_inputs _ _ _ _ V5)as(c2 & Cv2 & ->).
pose proof(lv_eq _ _ _ c2 Hcap0 Cv2)as ->.
destruct(bool_decide _)in E9;[|discriminate E9].
destruct(evaluate(Seq _ em_grow_tail,_))as[o t]eqn:B in E9;injection E9 as Ho He9;subst o.
set(e5:=set_locals(locals s4 |+ (strlit "ncap",ValWord(cap*n2w 2)%w))s4)in B.
assert(H5:has_word e5(strlit "ncap")(cap*n2w 2)%w)by(exact(has_w_here s4(strlit "ncap")(cap*n2w 2)%w)).
assert(Hc5:has_word e5(strlit "cap")cap)by(apply(has_w_other s4(strlit "ncap")(ValWord(cap*n2w 2)%w));[exact Hcap0|discriminate]).
assert(Hl5:has_word e5(strlit "len")len)by(apply(has_w_other s4(strlit "ncap")(ValWord(cap*n2w 2)%w));[exact Hlen0|discriminate]).
assert(Hn5:has_word e5(strlit "nlen")nl)by(apply(has_w_other s4(strlit "ncap")(ValWord(cap*n2w 2)%w));[exact Hnl0|discriminate]).
assert(Hx5:has_word e5(strlit "expand_by")x)by(apply(has_w_other s4(strlit "ncap")(ValWord(cap*n2w 2)%w));[exact Hx0|discriminate]).
rewrite evaluate_eqn in B;cbn [evaluate_body] in B;rewrite fix_clock_evaluate in B.
destruct(evaluate(_,e5))as[o1 e6]eqn:Q1 in B;destruct o1 as[r1|];[discriminate B|].
(* the ncap adjustment *)
assert(K6:exists nc,has_word e6(strlit "ncap")nc /\has_word e6(strlit "cap")cap /\has_word e6(strlit "len")len /\
has_word e6(strlit "nlen")nl /\has_word e6(strlit "expand_by")x /\globals e6=globals s4 /\memory e6=memory s4 /\code e6=guest_table /\
w2n nl<=w2n nc /\w2n nc<4398046511104).
{ destruct(if_assign_skip _ _ _ _ _ Q1)as(w' & G' & [(-> & ->)|(Hw & v & Ve & ->)]).
- destruct(cmp_lower_w _ _ _ _ G')as(c3 & nl3 & Cv3 & Nv3 & _ & Ge').
pose proof(lv_eq _ _ _ c3 H5 Cv3)as ->;pose proof(lv_eq _ _ _ nl3 Hn5 Nv3)as ->.
specialize(Ge' eq_refl);rewrite W2 in Ge'.
exists(cap*n2w 2)%w;repeat split;try assumption;try reflexivity;rewrite W2;lia.
- destruct(add_inputs _ _ _ _ Ve)as(a4 & b4 & A4 & B4 & ->).
pose proof(lv_eq _ _ _ a4 Hn5 A4)as ->;cbn [eval] in B4;injection B4 as <-.
exists(nl+n2w 1024)%w;split;[exact(has_w_here _ _ _)|].
split;[apply has_w_other;[exact Hc5|discriminate]|split;[apply has_w_other;[exact Hl5|discriminate]|]].
split;[apply has_w_other;[exact Hn5|discriminate]|split;[apply has_w_other;[exact Hx5|discriminate]|]].
split;[reflexivity|split;[reflexivity|split;[exact C|]]].
rewrite wadd by(change(w2n(n2w 1024:word 64))with 1024;change(dimword 64)with 18446744073709551616;lia).
change(w2n(n2w 1024:word 64))with 1024;lia. }
destruct K6 as(nc & Hnc & Hcap & Hlen & Hnl & Hx6 & G6 & M6 & C6 & Le6 & Bn6).
unfold em_grow_tail in B;rewrite evaluate_eqn in B;cbn [evaluate_body] in B;rewrite fix_clock_evaluate in B.
destruct(evaluate(_,e6))as[o2 e7]eqn:Q2 in B;destruct o2 as[r2|];[discriminate B|].
(* frame_mem_alloc(ncap-cap) *)
destruct(call_none _ _ _ _ Q2)as(b & ls & rt & v & z & En & Run & ->).
assert(Dl:FLOOKUP guest_table(strlit "frame_mem_alloc")=Some([(strlit "n",One)],(function_body guestFn_frame_mem_alloc,One)))by(vm_compute;reflexivity).
pose proof En as(vs & Ar & Look & _);rewrite C6 in Look.
destruct(unary_entry_value _ _ _ _ _ _ _ _ Dl Look)as(m & -> & Nm & ->).
cbn [extra.OPT_MMAP] in Ar;destruct(eval e6 _)as[vm|]eqn:Vm in Ar;[|discriminate Ar];injection Ar as ->.
destruct(subtract_inputs _ _ _ _ Vm)as(a5 & b5 & A5 & B5 & ->).
pose proof(lv_eq _ _ _ a5 Hnc A5)as ->;pose proof(lv_eq _ _ _ b5 Hcap B5)as ->.
assert(Fp6:FLOOKUP(globals(set_locals ls(dec_clock e6)))(strlit "frame_mem_ptr")=Some(ValWord fp))by(cbn [globals set_locals dec_clock set_clock];rewrite G6;exact Fp).
assert(Sp6:FLOOKUP(globals(set_locals ls(dec_clock e6)))(strlit "scratch_ptr")=Some(ValWord sp))by(cbn [globals set_locals dec_clock set_clock];rewrite G6;exact Sp).
destruct(frame_alloc_room(set_locals ls(dec_clock e6))z fp sp(nc-cap)%w v C6 Fp6 Sp6 Nm Lf ltac:(lia) Run)as(q & Room & Qs & Gz & Mz).
assert(Wnc:w2n(nc-cap)%w=w2n nc-w2n cap)by(rewrite word_sub_w2n by(apply WORD_LS;lia);reflexivity).
rewrite Wnc in Room.
set(e7:=set_locals(locals e6)z) in B.
assert(G7:globals e7=globals s4 |+ (strlit "frame_mem_ptr",ValWord q))by(unfold e7;cbn [globals set_locals];rewrite Gz;cbn [globals set_locals dec_clock set_clock];rewrite G6;reflexivity).
assert(M7:memory e7=memory s4)by(unfold e7;cbn [memory set_locals];rewrite Mz;exact M6).
assert(L7:locals e7=locals e6)by reflexivity.
assert(C7:code e7=guest_table)by(unfold e7;cbn [code set_locals];rewrite(evaluate_code_invariant _ _ _ _ Run);exact C6).
clearbody e7.
(* memzero(mem+cap,ncap-cap) *)
rewrite evaluate_eqn in B;cbn [evaluate_body] in B;rewrite fix_clock_evaluate in B.
destruct(evaluate(_,e7))as[o3 e8]eqn:Q3 in B;destruct o3 as[r3|];[discriminate B|].
destruct(call_none _ _ _ _ Q3)as(bz & lz & rz & vz & z2 & Ez & Rz & ->).
assert(Fz:FLOOKUP guest_table(strlit "memzero")=Some([(strlit "dst",One);(strlit "n",One)],(function_body guestFn_memzero,One)))by(vm_compute;reflexivity).
pose proof Ez as(vs' & Az & Lz & _);unfold lookup_code in Lz;rewrite C7,Fz in Lz.
destruct(_ && _)%bool in Lz;[|discriminate Lz];injection Lz as <- <- _.
destruct(mmap_two_any _ _ _ _ Az)as(y0 & y1 & -> & D1 & D2).
destruct(add_inputs _ _ _ _ D1)as(a6 & b6 & A6 & B6 & ->).
assert(Ev7:FLOOKUP(globals e7)(strlit "ev")=Some(ValWord ev))by(rewrite G7,ev_after;exact Ev).
assert(M7c:gas_cell e7 ev 24=panSem.Word mem)by(unfold gas_cell;rewrite M7;exact M24).
pose proof(ev_load _ ev 24 _ mem Ev7 A6 M7c)as Ha;injection Ha as ->.
pose proof(lv_eq _ _ _ b6 ltac:(unfold has_word;rewrite L7;exact Hcap)B6)as ->.
destruct(sub_inputs _ _ _ _ D2)as(a7 & b7 & A7 & B7 & ->).
pose proof(lv_eq _ _ _ a7 ltac:(unfold has_word;rewrite L7;exact Hnc)A7)as ->.
pose proof(lv_eq _ _ _ b7 ltac:(unfold has_word;rewrite L7;exact Hcap)B7)as ->.
assert(Wmc:w2n(mem+cap)%w=w2n mem+w2n cap)by(apply wadd;change(dimword 64)with 18446744073709551616;lia).
assert(Wo:forall o,o<64 ->w2n(ev+n2w o)%w=w2n ev+o).
{ intros o Ho;rewrite wadd;rewrite w2n_n2w,N.mod_small;try reflexivity;change(dimword 64)with 18446744073709551616;lia. }
assert(Hd:has_word(set_locals(FEMPTY |++ ZIP(List.map fst [(strlit "dst",One);(strlit "n",One)],[ValWord(mem+cap)%w;ValWord(nc-cap)%w]))(dec_clock e7))(strlit "dst")(mem+cap)%w)
by(unfold has_word;cbn [set_locals locals ZIP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Hn:has_word(set_locals(FEMPTY |++ ZIP(List.map fst [(strlit "dst",One);(strlit "n",One)],[ValWord(mem+cap)%w;ValWord(nc-cap)%w]))(dec_clock e7))(strlit "n")(n2w(w2n(nc-cap)%w)))
by(unfold has_word;cbn [set_locals locals ZIP List.map];rewrite n2w_w2n,FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(memzero_run_keeps e7 z2 _ _ _ _ vz(mem+cap)%w(w2n(nc-cap)%w)(ev+n2w 24)%w C7 Ez Rz Hd Hn
ltac:(rewrite Wnc;change(dimword 64)with 18446744073709551616;lia)ltac:(rewrite Wmc,Wnc,Wo by lia;lia))as(Mz24 & Gzev).
destruct(memzero_run_keeps e7 z2 _ _ _ _ vz(mem+cap)%w(w2n(nc-cap)%w)(ev+n2w 40)%w C7 Ez Rz Hd Hn
ltac:(rewrite Wnc;change(dimword 64)with 18446744073709551616;lia)ltac:(rewrite Wmc,Wnc,Wo by lia;lia))as(Mz40 & _).
destruct mz_closed as(T1 & T2 & K1 & K2).
assert(Cze:code(set_locals(FEMPTY |++ ZIP(List.map fst [(strlit "dst",One);(strlit "n",One)],[ValWord(mem+cap)%w;ValWord(nc-cap)%w]))(dec_clock e7))=guest_table)by exact C7.
pose proof(run_keeps_key(strlit "frame_mem_ptr")(fun _=>false)T1(_,_)Cze K1 _ _ Rz)as Fz2.
pose proof(run_keeps_key(strlit "scratch_ptr")(fun _=>false)T2(_,_)Cze K2 _ _ Rz)as Sz2.
(* st ev+40,ncap *)
rewrite evaluate_eqn in B;cbn [evaluate_body] in B.
destruct(eval _(gas_addr(strlit "ev")40))as[[[dst]| |]|]eqn:Da in B;try discriminate B.
destruct(eval _(lv "ncap"))as[val|]eqn:Vv in B;[|discriminate B].
destruct(mem_stores _ _ _ _)as[mm|]eqn:Sm in B;[|discriminate B];injection B as <-.
assert(Ev8:FLOOKUP(globals(set_locals(locals e7)z2))(strlit "ev")=Some(ValWord ev))by(cbn [globals set_locals];rewrite Gzev;cbn [globals set_locals dec_clock set_clock];exact Ev7).
rewrite(gas_address_eval _ _ ev 40 Ev8)in Da;injection Da as <-.
unfold lv in Vv;cbn [eval locals set_locals] in Vv;rewrite L7 in Vv;unfold has_word in Hnc;rewrite Hnc in Vv;injection Vv as <-.
assert(Keep:mm(ev+n2w 24)%w=memory(set_locals(locals e7)z2)(ev+n2w 24)%w).
{ refine(misses_words_sound _ _ _ _ _ _ _ Sm).
cbn [flatten ValWord misses_words];split;[|exact Logic.I].
intro Eq;apply(f_equal w2n)in Eq;rewrite !Wo in Eq by lia;lia. }
pose proof(store_one _ _ _ _ _ Sm)as New.
subst s9;exists nc,q;split;[|split;[|split;[|split;[|split;[|split;[|split;[|split;[|split;[|split;[|split]]]]]]]]]].
- cbn [globals set_locals set_memory];exact Ev8.
- unfold gas_cell;cbn [memory set_locals set_memory];rewrite Keep;cbn [memory set_locals];rewrite Mz24;unfold gas_cell in M7c;exact M7c.
- unfold gas_cell;cbn [memory set_locals set_memory];exact New.
- cbn [globals set_locals set_memory];rewrite Fz2;change(FLOOKUP(globals e7)(strlit "frame_mem_ptr")=Some(ValWord q));rewrite G7,FLOOKUP_UPDATE;destruct(decide _)as[_|N];[reflexivity|contradiction N;reflexivity].
- cbn [globals set_locals set_memory];rewrite Sz2;change(FLOOKUP(globals e7)(strlit "scratch_ptr")=Some(ValWord sp));rewrite G7,FLOOKUP_UPDATE;destruct(decide _)as[E0|_];[discriminate E0|exact Sp].
- unfold has_word;cbn [locals set_locals set_memory];destruct(FLOOKUP(locals s4)(strlit "ncap"));
[rewrite FLOOKUP_UPDATE|rewrite DOMSUB_FLOOKUP_THM];destruct(decide _)as[E0|_];try discriminate E0;rewrite L7;exact Hlen.
- unfold has_word;cbn [locals set_locals set_memory];destruct(FLOOKUP(locals s4)(strlit "ncap"));
[rewrite FLOOKUP_UPDATE|rewrite DOMSUB_FLOOKUP_THM];destruct(decide _)as[E0|_];try discriminate E0;rewrite L7;exact Hnl.
- unfold has_word;cbn [locals set_locals set_memory];destruct(FLOOKUP(locals s4)(strlit "ncap"));
[rewrite FLOOKUP_UPDATE|rewrite DOMSUB_FLOOKUP_THM];destruct(decide _)as[E0|_];try discriminate E0;rewrite L7;exact Hx6.
- cbn [code set_locals set_memory];rewrite(evaluate_code_invariant _ _ _ _ Rz);exact C7.
- lia.
- exact Qs.
- lia.
Qed.
Lemma seq_cases2 {F} a b(s t:state 64 F) r:evaluate(Seq a b,s)=(r,t) ->
(exists r',r=Some r' /\evaluate(a,s)=(Some r',t)) \/exists u,evaluate(a,s)=(None,u) /\evaluate(b,u)=(r,t).
Proof.
rewrite evaluate_eqn;cbn [evaluate_body];rewrite fix_clock_evaluate;destruct(evaluate(a,s))as[[r'|]u]eqn:A;intros E.
- injection E as <- <-;left;exists r';auto.
- right;exists u;auto.
Qed.
Lemma ret_state {F} c(s t:state 64 F) r:evaluate(panLang.Return c,s)=(r,t) ->memory t=memory s /\globals t=globals s.
Proof. rewrite evaluate_eqn;cbn [evaluate_body];destruct(eval s c);[destruct(_<=?_)|];intro H;injection H as _ <-;split;reflexivity. Qed.
Lemma if_ret_some {F} g c(s t:state 64 F) r:evaluate(If g(panLang.Return c)panLang.Skip,s)=(Some r,t) ->memory t=memory s /\globals t=globals s.
Proof.
rewrite evaluate_eqn;cbn[evaluate_body];destruct(eval _ _)as[[[w]| |]|];try(intro H;injection H as _ <-;split;reflexivity).
destruct(negb _);[exact(ret_state c s t (Some r))|rewrite evaluate_eqn;cbn[evaluate_body];discriminate].
Qed.
Example em_no_return:no_return(If(Cmp asm.Lower(lv "cap")(lv "nlen"))em_grow panLang.Skip)=true /\
no_return(panLang.Call(Some(None,None))(strlit "memzero")[Op asm.Add [panLang.Load One(gas_addr(strlit "ev")24);lv "len"];lv "expand_by"])=true /\
no_return(panLang.Store(gas_addr(strlit "ev")32)(lv "nlen"))=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
(* A completed extend_memory run restores the frame-memory invariant with len' = nlen. *)
End Qzfd5.

Module Qzfd6.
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
Import Qzd Qzf Qzb Qz99 Qzc4 Qzb0 Qz135 Qzc7 Qz1d6 Qz128 Qzd9 Qz166 Qz171 Qz12c Qzfa.
Open Scope N_scope.
Import Qz1d7.
Import Qz98 Qz8e Qz18e.
Import Qz1d8 Qz9d Qz9c Qz129 Qz13a Qza8 Qz1d9 Qz136 Qzb4.
Import Qz1da Qz133 Qz162.
Import MessageFields Qz9a Qz96 Qz8a.
Import alignment.
Import Qz25b Qz1c6.
Import Qz25c Qz25d.
Import Qz1e.
Import Qzaf Qz9b.
Import Parameters.
Import Qz25f.
Import list.
Import alist.
Import Qzefd Qz9b Qz327 Qzc4 Qz459 Qz98 Qz99 Qz25d Qz248 Qz98b Qz954.
Import Qz1d0 Qz1e3 Qz30f Qz957 Qz257 Qz12c Qz8e Qz256 Qz1e2 Qz2e9 Qz255.
Open Scope N_scope.
Import combin.
Import Qzfc9 Qzc7 Qz953.
Local Opaque evaluate guest_table.
Import Qzfd5.
(* em_run_fmi with the exact new length: a completed extend_memory run leaves [ev+32] = len+expand_by. *)
Theorem em_run_len {F}(e t:state 64 F) ev mem len cap x fp sp v:
code e=guest_table ->FLOOKUP(globals e)(strlit "ev")=Some(ValWord ev) ->has_word e(strlit "expand_by")x ->
gas_cell e ev 24=panSem.Word mem ->gas_cell e ev 32=panSem.Word len ->gas_cell e ev 40=panSem.Word cap ->
FLOOKUP(globals e)(strlit "frame_mem_ptr")=Some(ValWord fp) ->FLOOKUP(globals e)(strlit "scratch_ptr")=Some(ValWord sp) ->
w2n mem+w2n cap<=w2n fp ->w2n fp<=w2n sp ->w2n len<=w2n cap ->w2n sp+64<=w2n ev ->w2n ev<1099511627776 ->
w2n len+w2n x<1099511627776 ->w2n cap<1099511627776 ->
evaluate(em_shape,e)=(Some(panSem.Return v),t) ->
exists len' cap' fp',gas_cell t ev 24=panSem.Word mem /\gas_cell t ev 32=panSem.Word len' /\gas_cell t ev 40=panSem.Word cap' /\
FLOOKUP(globals t)(strlit "frame_mem_ptr")=Some(ValWord fp') /\FLOOKUP(globals t)(strlit "scratch_ptr")=Some(ValWord sp) /\
FLOOKUP(globals t)(strlit "ev")=Some(ValWord ev) /\w2n mem+w2n cap'<=w2n fp' /\w2n fp'<=w2n sp /\w2n len'<=w2n cap' /\len'=(len+x)%w.
Proof.
intros C Ev X M24 M32 M40 Fp Sp Lm Lf Lc Hev Bev Bl Bc E.
destruct em_no_return as(NR1 & NR2 & NR3).
unfold em_shape in E;destruct(seq_cases2 _ _ _ _ _ E)as[(r' & Er & Eg)|(u0 & Eg & E1)].
{ destruct(if_ret_some _ _ _ _ _ Eg)as(Mt & Gt);exists len,cap,fp;unfold gas_cell in *;rewrite Mt,Gt.
assert(X0:x=n2w 0).
{ rewrite evaluate_eqn in Eg;cbn[evaluate_body]in Eg;unfold lv in Eg;cbn[eval]in Eg;unfold has_word in X;rewrite X in Eg.
cbn in Eg;destruct(bool_decide(x=n2w 0))eqn:B;[apply bool_decide_spec in B;exact B|].
rewrite evaluate_eqn in Eg;cbn[evaluate_body]in Eg;discriminate Eg. }
subst x;repeat split;try assumption;rewrite(proj1 WORD_ADD_0);reflexivity. }
apply if_ret_skip in Eg;subst u0.
destruct(returned_decl _ _ _ _ _ _ _ E1)as(v1 & u1 & V1 & E2 & ->).
pose proof(ev_load e ev 32 v1 len Ev V1 M32)as ->.
destruct(returned_decl _ _ _ _ _ _ _ E2)as(v2 & u2 & V2 & E3 & ->).
pose proof(ev_load _ ev 40 v2 cap Ev V2 M40)as ->.
destruct(returned_decl _ _ _ _ _ _ _ E3)as(v3 & u3 & V3 & E4 & ->).
destruct(add_inputs _ _ _ _ V3)as(a1 & b1 & A1 & B1 & ->).
pose proof(fun H=>lv_eq _ _ len a1 H A1)as L1;specialize(L1 ltac:(hwt));subst a1.
pose proof(fun H=>lv_eq _ _ x b1 H B1)as L2;specialize(L2 ltac:(hwt));subst b1.
assert(Wnl:w2n(len+x)%w=w2n len+w2n x)by(apply wadd;change(dimword 64)with 18446744073709551616;lia).
set(e4:=set_var(strlit "nlen")(ValWord(len+x)%w)(set_var(strlit "cap")(ValWord cap)(set_var(strlit "len")(ValWord len)e)))in E4.
destruct(seq_return_after _ _ _ _ _(fun a b w H=>no_return_sound(_,a)NR1 _ _ H w eq_refl)E4)as(s9 & E9 & E5).
assert(G4:globals e4=globals e)by reflexivity.
assert(Mm4:memory e4=memory e)by reflexivity.
assert(C4:code e4=guest_table)by exact C.
destruct(em_grow_eff e4 s9 ev mem cap(len+x)%w len x fp sp C4 ltac:(rewrite G4;exact Ev)ltac:(unfold gas_cell;rewrite Mm4;exact M24)
ltac:(unfold gas_cell;rewrite Mm4;exact M40)ltac:(rewrite G4;exact Fp)ltac:(rewrite G4;exact Sp)ltac:(unfold e4;hwt)ltac:(unfold e4;hwt)
ltac:(unfold e4;hwt)ltac:(unfold e4;hwt)Lm Lf Hev Bev ltac:(lia)Bc E9)
as(cap9 & fp9 & Ev9 & M924 & M940 & Fp9 & Sp9 & Hl9 & Hn9 & Hx9 & C9 & Lm9 & Lf9 & Lc9).
rewrite Wnl in Lc9.
unfold em_tail in E5.
destruct(seq_return_after _ _ _ _ _(fun a b w H=>no_return_sound(_,a)NR2 _ _ H w eq_refl)E5)as(s10 & Q3 & E6).
destruct(call_none _ _ _ _ Q3)as(bz & lz & rz & vz & z2 & Ez & Rz & ->).
assert(Fz:FLOOKUP guest_table(strlit "memzero")=Some([(strlit "dst",One);(strlit "n",One)],(function_body guestFn_memzero,One)))by(vm_compute;reflexivity).
pose proof Ez as(vs' & Az & Lz & _);unfold lookup_code in Lz;rewrite C9,Fz in Lz.
destruct(_ && _)%bool in Lz;[|discriminate Lz];injection Lz as <- <- _.
destruct(mmap_two_any _ _ _ _ Az)as(y0 & y1 & -> & D1 & D2).
destruct(add_inputs _ _ _ _ D1)as(a6 & b6 & A6 & B6 & ->).
pose proof(ev_load _ ev 24 _ mem Ev9 A6 M924)as Ha;injection Ha as ->.
pose proof(lv_eq _ _ _ b6 Hl9 B6)as ->.
assert(y1=ValWord x)as ->by(unfold lv in D2;cbn [eval] in D2;unfold has_word in Hx9;rewrite Hx9 in D2;injection D2 as <-;reflexivity).
assert(Wml:w2n(mem+len)%w=w2n mem+w2n len)by(apply wadd;change(dimword 64)with 18446744073709551616;lia).
assert(Wo:forall o,o<64 ->w2n(ev+n2w o)%w=w2n ev+o).
{ intros o Ho;rewrite wadd;rewrite w2n_n2w,N.mod_small;try reflexivity;change(dimword 64)with 18446744073709551616;lia. }
assert(Hd:has_word(set_locals(FEMPTY |++ ZIP(List.map fst [(strlit "dst",One);(strlit "n",One)],[ValWord(mem+len)%w;ValWord x]))(dec_clock s9))(strlit "dst")(mem+len)%w)
by(unfold has_word;cbn [set_locals locals ZIP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Hn:has_word(set_locals(FEMPTY |++ ZIP(List.map fst [(strlit "dst",One);(strlit "n",One)],[ValWord(mem+len)%w;ValWord x]))(dec_clock s9))(strlit "n")(n2w(w2n x)))
by(unfold has_word;cbn [set_locals locals ZIP List.map];rewrite n2w_w2n,FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Bx:w2n x+32<dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
destruct(memzero_run_keeps s9 z2 _ _ _ _ vz(mem+len)%w(w2n x)(ev+n2w 24)%w C9 Ez Rz Hd Hn Bx ltac:(rewrite Wml,Wo by lia;lia))as(Mz24 & Gzev).
destruct(memzero_run_keeps s9 z2 _ _ _ _ vz(mem+len)%w(w2n x)(ev+n2w 40)%w C9 Ez Rz Hd Hn Bx ltac:(rewrite Wml,Wo by lia;lia))as(Mz40 & _).
destruct mz_closed as(T1 & T2 & K1 & K2).
assert(Cze:code(set_locals(FEMPTY |++ ZIP(List.map fst [(strlit "dst",One);(strlit "n",One)],[ValWord(mem+len)%w;ValWord x]))(dec_clock s9))=guest_table)by exact C9.
pose proof(run_keeps_key(strlit "frame_mem_ptr")(fun _=>false)T1(_,_)Cze K1 _ _ Rz)as Fz2.
pose proof(run_keeps_key(strlit "scratch_ptr")(fun _=>false)T2(_,_)Cze K2 _ _ Rz)as Sz2.
set(s10:=set_locals(locals s9)z2)in E6.
assert(Ev10:FLOOKUP(globals s10)(strlit "ev")=Some(ValWord ev))by(unfold s10;cbn [globals set_locals];rewrite Gzev;exact Ev9).
destruct(seq_return_after _ _ _ _ _(fun a b w H=>no_return_sound(_,a)NR3 _ _ H w eq_refl)E6)as(s11 & B & E7).
rewrite evaluate_eqn in B;cbn [evaluate_body] in B.
destruct(eval _(gas_addr(strlit "ev")32))as[[[dst]| |]|]eqn:Da in B;try discriminate B.
destruct(eval _(lv "nlen"))as[val|]eqn:Vv in B;[|discriminate B].
destruct(mem_stores _ _ _ _)as[mm|]eqn:Sm in B;[|discriminate B];injection B as <-.
rewrite(gas_address_eval _ _ ev 32 Ev10)in Da;injection Da as <-.
unfold lv in Vv;cbn [eval locals set_locals] in Vv;unfold s10 in Vv;cbn [locals set_locals] in Vv;unfold has_word in Hn9;rewrite Hn9 in Vv;injection Vv as <-.
assert(Keep24:mm(ev+n2w 24)%w=memory s10(ev+n2w 24)%w).
{ refine(misses_words_sound _ _ _ _ _ _ _ Sm).
cbn [flatten ValWord misses_words];split;[|exact Logic.I].
intro Eq;apply(f_equal w2n)in Eq;rewrite !Wo in Eq by lia;lia. }
assert(Keep40:mm(ev+n2w 40)%w=memory s10(ev+n2w 40)%w).
{ refine(misses_words_sound _ _ _ _ _ _ _ Sm).
cbn [flatten ValWord misses_words];split;[|exact Logic.I].
intro Eq;apply(f_equal w2n)in Eq;rewrite !Wo in Eq by lia;lia. }
pose proof(store_one _ _ _ _ _ Sm)as New.
destruct(ret_state _ _ _ _ E7)as(Mt & Gt).
exists(len+x)%w,cap9,fp9;unfold gas_cell;cbn [memory globals set_locals];rewrite Mt,Gt;cbn [memory globals set_memory].
unfold gas_cell in M924,M940;unfold s10 in Keep24,Keep40,Ev10;cbn [memory globals set_locals] in Keep24,Keep40,Ev10.
rewrite Keep24,Keep40,Mz24,Mz40;unfold s10;cbn [globals set_locals];rewrite Fz2,Sz2,Gzev;cbn [globals set_locals dec_clock set_clock].
repeat split;try assumption;try lia;reflexivity.
Qed.
End Qzfd6.

Module Qzfd7.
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
Import Qzd Qzf Qzb Qz99 Qzc4 Qzb0 Qz135 Qzc7 Qz1d6 Qz128 Qzd9 Qz166 Qz171 Qz12c Qzfa.
Open Scope N_scope.
Import Qz1d7.
Import Qz98 Qz8e Qz18e.
Import Qz1d8 Qz9d Qz9c Qz129 Qz13a Qza8 Qz1d9 Qz136 Qzb4.
Import Qz1da Qz133 Qz162.
Import MessageFields Qz9a Qz96 Qz8a.
Import alignment.
Import Qz25b Qz1c6.
Import Qz25c Qz25d.
Import Qz1e.
Import Qzaf Qz9b.
Import Parameters.
Import Qz25f.
Import list.
Import alist.
Import Qzefd Qz9b Qz327 Qzc4 Qz459 Qz98 Qz99 Qz25d Qz248 Qz98b Qz954.
Import Qz1d0 Qz1e3 Qz30f Qz957 Qz257 Qz12c Qz8e Qz256 Qz1e2 Qz2e9 Qz255.
Import Qzfc9 Qzfaa.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Example expand_is:Qzfaa.expand_body=em_shape.
Proof. vm_compute;reflexivity. Qed.
(* The same bound for the guest's extend_memory body. *)
End Qzfd7.

Module Qzfd8.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import asm.
Import panLang.
Import panSem panProps.
Import Qzb Qzc Qz16 Qz1e Qz25 Qz73 Qz71 Qz76 Qz77.
Open Scope N_scope.

Import Parameters SourceSemantics.
Import Qz1c Qz74 Qz8a.
Import Qz8b Qz8d.

Import string.
Import mlstring.
Import Qzf Qzd Qza.
Import Ast.

Import Qz17 Qz11 Qz12 Qz14 Qz13 Qz75 Qz16.
Import Qz8e Qz8f Qz1f.
Import Qz90 Qz22 Qz8a.
Import Qz10f Qz99.
Import Qz110.
Import backend_common.
Import Qzfaf Qz128 Qzb0 Qz197.
Import Qzfb0 Qz423.
Import Qzfb1 Qz35e.
Local Opaque guest_table evaluate.
Import Qzfbd Qzfcc Qzfbc Qza1 Qz12c Qzd9f Qz136 Qz190 Qz36b Qz9c Qz12b.
Import Qzfcd Qzfce Qz15e Qz133 Qz15d.
Local Opaque endpoint_pricing.
Import Qzfcf Qzfbf Qz505.
Example single_quote_read_only:arithmetic_read_only (arithmetic_reader 5)(function_body guestFn_extend_memory_cost1)=true.
Proof. vm_compute;reflexivity. Qed.
Import Qzfd4.
(* Coverage after charge_with_memory: a completed charge leaves frame memory covering
   sat(start)+sat(size) (or size saturates to 0). Step 1: the cost1 call inside charge_with_memory. *)
Lemma bound_coverage_quote {F}(s t:state 64 F) q rv a b c d h i j k:
mapped s ->FLOOKUP(locals s)(strlit "start")=Some(call_value a b c d) ->FLOOKUP(locals s)(strlit "size")=Some(call_value h i j k) ->
evaluate(DecCall(strlit "x")(Comb[One;One])(strlit "extend_memory_cost1")[Var Local(strlit "start");Var Local(strlit "size")]q,s)=(Some(panSem.Return rv),t) ->
exists f dl(mid last:state 64 F),mapped mid /\memory_globals mid=memory_globals s /\
locals mid=locals s |+ (strlit "x",panSem.RStruct[ValWord f;ValWord dl]) /\evaluate(q,mid)=(Some(panSem.Return rv),last) /\memory t=memory last /\globals t=globals last /\
w2n dl<137438953472 /\w2n dl mod 32=0 /\
forall ev cur,frame_record ev ->active_child s ev ->gas_cell s ev 32=panSem.Word cur ->w2n cur mod 32=0 ->
f<>gas_ceiling_word ->saturated_operand h i j k=n2w 0 \/
w2n(saturated_operand a b c d)+w2n(saturated_operand h i j k)<=w2n cur+w2n dl.
Proof.
intros M Sa Sz Run;destruct(returned_bind_state _ _ _ _ _ _ _ _ Run)as(vs & pc & ls & rt & val & z & u & Args & Look & Body & Tail & Et).
cbn[extra.OPT_MMAP eval]in Args;rewrite Sa,Sz in Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "extend_memory_cost1")=Some([(strlit "start",quad_shape);(strlit "size",quad_shape)],(function_body guestFn_extend_memory_cost1,Comb[One;One])))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_ && _)%bool eqn:Well in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Body with evaluate(_,?en)=_=>set(entry:=en)in Body end.
destruct(quote_one_size entry z val (proj1 M) Body)as(f & dl & -> & Bound).
destruct(aligned_single_expansion entry z _ (proj1 M) Body)as(f' & d' & Eq & Al);injection Eq as <- <-.
pose proof(arithmetic_read_only_sound _ (arithmetic_reader_sound 5) _ single_quote_read_only entry z _ (proj1 M) Body)as Data.
lazymatch type of Tail with evaluate(_,?mid)=_=>exists f,dl,mid,u end.
split;[exact(mapped_preserved _ entry z _ Body M)|split;[exact Data|split;[reflexivity|split;[exact Tail|split;[rewrite Et;reflexivity|split;[rewrite Et;reflexivity|split;[exact Bound|split;[exact Al|]]]]]]]].
intros ev cur Fr Ev Cell A Fin.
eapply(single_range_fits entry z ev cur);[exact M|exact Fr|exact Ev|exact Cell|exact A|reflexivity|reflexivity|exact Body|exact Fin].
Qed.
Import Qzfd6 Qzfd7 Qzfc9 Qzfd5 Qz1e6 Qzc4 Qzfbd Qzd9 Qz956 Qz190 Qz36b Qz12b Qzfaa Qz96.
Local Opaque guest_table evaluate.
Example add_read_only:arithmetic_read_only(arithmetic_reader 5)(function_body guestFn_add_sat)=true.
Proof. vm_compute;reflexivity. Qed.
(* Step 2: the whole charge_with_memory. With a payable gas bound, a completed run cannot have
   quoted the saturated fee, so the expansion covers sat(start)+sat(size), and extend_memory
   leaves [ev+32] = cur + delta with the frame-memory invariant. *)
End Qzfd8.

Module Qzfd9.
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
Import Qz6f Qzeb Qzd Qzf Qz4cf Qz4d4 Qzc4 Qz11.
Open Scope N_scope.
Import Qzb Qz1e Qz12c Qz12b Qz190 Qz136 Qz352 Qz960 Qz4ff.
Import Qz423 Qz1ba Qz9d Qz9c Qzb4 Qz22 Qz8e.
Import Qz972 Qz277 Qz27c Qz99 Qzc7 Qz1d0 Qza8 Qz278.
Import Qz982 Qze06 Qz27b Qz1d1 Qz24e Qz2e3 Qza1 Qza2 Qz4fe Qz2ce Qz36b Qz1db Qz209 Qzb0 Qz250 Qz34d Qz311 Qze07 Qz1e2.
Import Qze08.
Import alignment.
Import Qze09 Qzdac Qzdab Qz1dd Qz2ef Qz1e3 Qzaf Qz769 Qzda6 Qz191 Qz26 Qz96 Qz2d2 Qz4ae Qz2d0 Qze06 Qz15 Qz377 Qz1d0.
Import SourceSemantics Parameters.
Import Qze0a Qze05.
Import Qz4f7 Qze0c Qzddc Qzdd4 Qz1a0 Qz4f8.
Import Qz258 Qz18e Qzf0c Qzecf Qzf0e Qzdff Qze0d Qzf14 Qzf64 Qzf65 Qzf33 Qzf11 Qzf1f Qzddd Qzf67 Qz257 ProtectedGlobal Qza12 Qza0c Qza0f Qze32.
Import Qzf74 Qzf38 Qzf73 Qzf77 Qz2d4.
Import Qzf78 Qzda3.
Import Qzf76 Qzf75 Qzf57.
Import Qzf7b.
Import Qza0 Qza1.
Import Qzf7f Qz986 Qz490.
Import Qzf7d Qzf69 Qz279 Qz1d1 Qz24e Qzf7a.
Import Qzf80 Qz2da Qzf81 Qzf83 Qz30f Qz489.
Import Qzf85 Qzf9d.
Import Qzf9e Qzfa9.
Import Qzfac Qzfaa.
Import Qzfae.

Import Qz509 Qz795 Qz248 Qz423 Qz459.
Import Qzfb3 Qzfb2 Qzf9c.
Import Qzfb4 Qzfb1.
Import alist.
Import Qzefa Qzef6 Qzf09 Qz958 Qz956 Qz1d0 Qz255 Qz96 Qzef9.
Import Qzfb5 Qz954 Qz957 Qzefc Qz257 Qz256 Qzfb7 Qzfb9 Qzfb8 Qz1d8.
Import alignment.
Import Qzeff.
(* Address contracts for raw writer sites, proving the marked and the current-record exclusions
   together. protected_cell rec ev = marked_cells rec ev (the residual_marked target) or the current
   frame record [ev, ev+280) (the residual_record target). *)
Definition protected_cell(rec ev a:word 64):=marked_cells rec ev a \/(w2n ev<=w2n a /\w2n a<w2n ev+280).


(* Reusable: a word range [dst, dst+8n) with no wrap misses every address outside it. *)
Lemma outside_misses(a dst:word 64) ws:w2n dst+8*N.of_nat(length ws)<dimword 64 ->
(w2n a<w2n dst \/w2n dst+8*N.of_nat(length ws)<=w2n a) ->misses_words a dst ws.
Proof.
revert dst;induction ws as[|w ws IH];intros dst Fit Out;[exact I|].
cbn [misses_words length]in *;split.
- intro Eq;subst a;lia.
- assert(Step:w2n(dst+byte.bytes_in_word)%w=w2n dst+8).
{ change(byte.bytes_in_word:word 64)with(n2w 8:word 64);apply frame_slot_offset;lia. }
apply IH;rewrite Step;lia.
Qed.
(* op_mstore8: st8 MEM_PTR(s) with MEM_PTR(s) = [ev+24]+s. Under the frame-memory invariant
   (mem+cap <= frame_mem_ptr <= scratch_ptr <= cur_cont) and s < len <= cap (after
   charge_with_memory's expansion), the byte lies below cur_cont, so its word misses every
   protected cell. *)


(* stack_push: st [ev+8]+sp*32, v with sp < cap, v at most 4 words. The live stack block
   [base, base+32cap) lies below ev and either below cur_cont or above the record's protected
   prefix [rec, rec+64) (the initial block from frame_new sits between rec+CK_SIZE and ev; grown
   blocks come from scratch below cur_cont). *)
End Qzfd9.

Module Qzfda.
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
Import Qz6f Qzeb Qzd Qzf Qz4cf Qz4d4 Qzc4 Qz11.
Open Scope N_scope.
Import Qzb Qz1e Qz12c Qz12b Qz190 Qz136 Qz352 Qz960 Qz4ff.
Import Qz423 Qz1ba Qz9d Qz9c Qzb4 Qz22 Qz8e.
Import Qz972 Qz277 Qz27c Qz99 Qzc7 Qz1d0 Qza8 Qz278.
Import Qz982 Qze06 Qz27b Qz1d1 Qz24e Qz2e3 Qza1 Qza2 Qz4fe Qz2ce Qz36b Qz1db Qz209 Qzb0 Qz250 Qz34d Qz311 Qze07 Qz1e2.
Import Qze08.
Import alignment.
Import Qze09 Qzdac Qzdab Qz1dd Qz2ef Qz1e3 Qzaf Qz769 Qzda6 Qz191 Qz26 Qz96 Qz2d2 Qz4ae Qz2d0 Qze06 Qz15 Qz377 Qz1d0.
Import SourceSemantics Parameters.
Import Qze0a Qze05.
Import Qz4f7 Qze0c Qzddc Qzdd4 Qz1a0 Qz4f8.
Import Qz258 Qz18e Qzf0c Qzecf Qzf0e Qzdff Qze0d Qzf14 Qzf64 Qzf65 Qzf33 Qzf11 Qzf1f Qzddd Qzf67 Qz257 ProtectedGlobal Qza12 Qza0c Qza0f Qze32.
Import Qzf74 Qzf38 Qzf73 Qzf77 Qz2d4.
Import Qzf78 Qzda3.
Import Qzf76 Qzf75 Qzf57.
Import Qzf7b.
Import Qza0 Qza1.
Import Qzf7f Qz986 Qz490.
Import Qzf7d Qzf69 Qz279 Qz1d1 Qz24e Qzf7a.
Import Qzf80 Qz2da Qzf81 Qzf83 Qz30f Qz489.
Import Qzf85 Qzf9d.
Import Qzf9e Qzfa9.
Import Qzfac Qzfaa.
Import Qzfae.

Import Qz509 Qz795 Qz248 Qz423 Qz459.
Import Qzfb3 Qzfb2 Qzf9c.
Import Qzfb4 Qzfb1.
Import alist.
Import Qzefa Qzef6 Qzf09 Qz958 Qz956 Qz1d0 Qz255 Qz96 Qzef9.
Import Qzfb5 Qz954 Qzefc Qz256 Qzfb7 Qzfb9 Qzfb8 Qz1d8.
Import Qzfd8 Qzfd9 Qzfce Qz1e8 Qz459 Qz15e Qz505 Qz248 Qz257 Qz957 Qzfc9 Qz190 Qz36b Qzd9f.
(* The op_mstore8 writer site: at the reached st8 MEM_PTR(s) the destination byte lies below
   cur_cont, so it misses every protected cell (marked + current record). *)
Definition ms_body:=function_body guestFn_op_mstore8.
Definition ms_t1:=match ms_body with DecCall _ _ _ _ q=>q|_=>panLang.Skip end.
Definition ms_t2:=match ms_t1 with DecCall _ _ _ _ q=>q|_=>panLang.Skip end.
Definition ms_t3:=match ms_t2 with Seq _ q=>q|_=>panLang.Skip end.
Definition ms_cwm:=match ms_t2 with Seq c _=>c|_=>panLang.Skip end.
Definition ms_t4:=match ms_t3 with DecCall _ _ _ _ q=>q|_=>panLang.Skip end.
Definition ms_store:=match ms_t4 with Seq a _=>a|_=>panLang.Skip end.
Definition ms_t5:=match ms_t4 with Seq _ b=>b|_=>panLang.Skip end.
Definition quad:shape:=Comb[One;One;One;One].
Example ms_shape:
ms_body=DecCall(strlit "start")quad(strlit "stack_pop")[]ms_t1 /\
ms_t1=DecCall(strlit "value")quad(strlit "stack_pop")[]ms_t2 /\
ms_t2=Seq ms_cwm ms_t3 /\
ms_cwm=panLang.Call(Some(None,None))(strlit "charge_with_memory")[panLang.Const(n2w 3);Var Local(strlit "start");panLang.RStruct[panLang.Const(n2w 1);panLang.Const(n2w 0);panLang.Const(n2w 0);panLang.Const(n2w 0)]] /\
ms_t3=DecCall(strlit "s")One(strlit "sat_word")[Var Local(strlit "start")]ms_t4 /\
ms_t4=Seq ms_store ms_t5 /\
ms_store=StoreByte(Op asm.Add[panLang.Load One(Op asm.Add[Var Global(strlit "ev");panLang.Const(n2w 24)]);Var Local(strlit "s")])
(Op asm.And[RField 0(Var Local(strlit "value"));panLang.Const(n2w 255)]) /\
ms_t5=Seq(panLang.Call(Some(None,None))(strlit "pc_add")[panLang.Const(n2w 1)])(panLang.Return(panLang.Const(n2w 0))).
Proof. vm_compute;repeat split;reflexivity. Qed.
Definition mem_ptr_mark(p:prog 64):bool:=match p with
|StoreByte(Op asm.Add[panLang.Load One(Op asm.Add[Var Global g;panLang.Const k]);Var Local _])_=>bool_decide(g=strlit "ev")&&(w2n k=?24)
|_=>false end.
Definition callees_of3(f:funname):list funname:=match FLOOKUP guest_table f with Some(_,(b,_))=>source_callees b|None=>[] end.
Fixpoint grow_ms(n:nat)(acc:list funname):list funname:=match n with O=>acc|S n=>
grow_ms n(acc++List.filter(fun it=>negb(existsb(fun g=>bool_decide(g=it))acc)&&existsb(fun g=>existsb(fun h=>bool_decide(h=g))acc)(callees_of3 it))(List.map fst(functions guestAst))) end.
Definition ms_reach:=Eval vm_compute in grow_ms 30[strlit "op_mstore8"].
Definition mr(f:funname):bool:=negb(existsb(fun g=>bool_decide(g=f))ms_reach).
Example mr_table:forallb(excluded_entry mem_ptr_mark mr)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Example mr_callees:mr(strlit "stack_pop")=true /\mr(strlit "charge_with_memory")=true /\mr(strlit "sat_word")=true /\mr(strlit "pc_add")=true /\
mem_ptr_mark ms_store=true.
Proof. vm_compute;repeat split;reflexivity. Qed.


Example sat_read_only:arithmetic_read_only(arithmetic_reader 5)(function_body guestFn_sat_word)=true.
Proof. vm_compute;reflexivity. Qed.
Local Opaque guest_table evaluate.
Lemma ms_no_callee {F}(s:state 64 F) f args body ls rt q u:code s=guest_table ->entry_call s f args body ls rt ->mr f=true ->
mem_ptr_mark q=true ->reached body(set_locals ls(dec_clock s))q u ->False.
Proof.
intros C E A Mq R;pose proof(excluded_body mem_ptr_mark mr mr_table s f args body ls rt C E A)as X.
pose proof(excluded_reach mem_ptr_mark mr mr_table body(set_locals ls(dec_clock s))q u C X R)as B.
congruence.
Qed.
Lemma ms_decall {F}(s:state 64 F) k sh f args q tg u:code s=guest_table ->mr f=true ->mem_ptr_mark tg=true ->
reached(DecCall k sh f args q)s tg u ->
exists val z body ls rt,entry_call s f args body ls rt /\evaluate(body,set_locals ls(dec_clock s))=(Some(panSem.Return val),z) /\
shape_of val=sh /\reached q(set_var k val(set_locals(locals s)z))tg u.
Proof.
intros C A Mq R;destruct(reach_first _ _ _ _ R)as[(Eq & _)|(p & st & Step & More)].
{ rewrite <-Eq in Mq;discriminate Mq. }
inversion Step;subst.
- exfalso;match goal with H:entry_call _ _ _ _ _ _ |- _=>exact(ms_no_callee _ _ _ _ _ _ _ _ C H A Mq More)end.
- do 5 eexists;split;[eassumption|split;[eassumption|split;[first[eassumption|reflexivity]|exact More]]].
Qed.
Lemma ms_seqcall {F}(s:state 64 F) f args q tg u:code s=guest_table ->mr f=true ->mem_ptr_mark tg=true ->
reached(Seq(panLang.Call(Some(None,None))f args)q)s tg u ->
exists t',evaluate(panLang.Call(Some(None,None))f args,s)=(None,t') /\reached q t' tg u.
Proof.
intros C A Mq R;destruct(reach_first _ _ _ _ R)as[(Eq & _)|(p & st & Step & More)].
{ rewrite <-Eq in Mq;discriminate Mq. }
inversion Step;subst.
- exfalso;destruct(reach_first _ _ _ _ More)as[(Eq & _)|(p' & st' & Step' & More')].
{ rewrite <-Eq in Mq;discriminate Mq. }
inversion Step';subst;match goal with H:entry_call _ _ _ _ _ _ |- _=>exact(ms_no_callee _ _ _ _ _ _ _ _ C H A Mq More')end.
- exists st;split;assumption.
Qed.
Import Qz160 Qz133.
Lemma entry_body {F}(s:state 64 F) f args b ls rt ps body sh:code s=guest_table ->entry_call s f args b ls rt ->
FLOOKUP guest_table f=Some(ps,(body,sh)) ->b=body.
Proof.
intros C(vs & _ & L & _) D;unfold lookup_code in L;rewrite C,D in L;destruct(_ && _)%bool in L;[injection L as <- _ _;reflexivity|discriminate L].
Qed.
End Qzfda.

Module Qzfdb.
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
Import Qz6f Qzeb Qzd Qzf Qz4cf Qz4d4 Qzc4 Qz11.
Open Scope N_scope.
Import Qzb Qz1e Qz12c Qz12b Qz190 Qz136 Qz352 Qz960 Qz4ff.
Import Qz423 Qz1ba Qz9d Qz9c Qzb4 Qz22 Qz8e.
Import Qz972 Qz277 Qz27c Qz99 Qzc7 Qz1d0 Qza8 Qz278.
Import Qz982 Qze06 Qz27b Qz1d1 Qz24e Qz2e3 Qza1 Qza2 Qz4fe Qz2ce Qz36b Qz1db Qz209 Qzb0 Qz250 Qz34d Qz311 Qze07 Qz1e2.
Import Qze08.
Import alignment.
Import Qze09 Qzdac Qzdab Qz1dd Qz2ef Qz1e3 Qzaf Qz769 Qzda6 Qz191 Qz26 Qz96 Qz2d2 Qz4ae Qz2d0 Qze06 Qz15 Qz377 Qz1d0.
Import SourceSemantics Parameters.
Import Qze0a Qze05.
Import Qz4f7 Qze0c Qzddc Qzdd4 Qz1a0 Qz4f8.
Import Qz258 Qz18e Qzf0c Qzecf Qzf0e Qzdff Qze0d Qzf14 Qzf64 Qzf65 Qzf33 Qzf11 Qzf1f Qzddd Qzf67 Qz257 ProtectedGlobal Qza12 Qza0c Qza0f Qze32.
Import Qzf74 Qzf38 Qzf73 Qzf77 Qz2d4.
Import Qzf78 Qzda3.
Import Qzf76 Qzf75 Qzf57.
Import Qzf7b.
Import Qza0 Qza1.
Import Qzf7f Qz986 Qz490.
Import Qzf7d Qzf69 Qz279 Qz1d1 Qz24e Qzf7a.
Import Qzf80 Qz2da Qzf81 Qzf83 Qz30f Qz489.
Import Qzf85 Qzf9d.
Import Qzf9e Qzfa9.
Import Qzfac Qzfaa.
Import Qzfae.

Import Qz509 Qz795 Qz248 Qz423 Qz459.
Import Qzfb3 Qzfb2 Qzf9c.
Import Qzfb4 Qzfb1.
Import alist.
Import Qzefa Qzef6 Qzf09 Qz958 Qz956 Qz1d0 Qz255 Qz96 Qzef9.
Import Qzfb5 Qz954 Qzefc Qz256 Qzfb7 Qzfb9 Qzfb8 Qz1d8.
Import Qzfd9 Qzfcb Qz4cf Qzf36 Qz4cd Qz459 Qzfc9 Qz190 Qz36b Qzd9f Qzeec Qzef0 Qz788 Qz257 Qz957.
(* The stack_push writer site: the reached slot store st [ev+8]+sp*32, v misses every protected cell. *)
Definition sp_body:=function_body guestFn_stack_push.
Definition sp_t1:=match sp_body with Dec _ _ _ q=>q|_=>panLang.Skip end.
Definition sp_t2:=match sp_t1 with Dec _ _ _ q=>q|_=>panLang.Skip end.


Definition sp_r1:=match sp_t2 with Seq _ r=>r|_=>panLang.Skip end.


Definition sp_r2:=match sp_r1 with Seq _ r=>r|_=>panLang.Skip end.
Definition sp_slot:=match sp_r2 with Seq a _=>a|_=>panLang.Skip end.








Definition callees_of4(f:funname):list funname:=match FLOOKUP guest_table f with Some(_,(b,_))=>source_callees b|None=>[] end.
Fixpoint grow_sp(n:nat)(acc:list funname):list funname:=match n with O=>acc|S n=>
grow_sp n(acc++List.filter(fun it=>negb(existsb(fun g=>bool_decide(g=it))acc)&&existsb(fun g=>existsb(fun h=>bool_decide(h=g))acc)(callees_of4 it))(List.map fst(functions guestAst))) end.










Local Opaque guest_table evaluate.


Lemma raise_some {F}(s t:state 64 F) x ex r:evaluate(Raise x ex,s)=(r,t) ->r<>None.
Proof. rewrite evaluate_eqn;cbn[evaluate_body];repeat match goal with |- context[match ?x with _=>_ end]=>destruct x end;intro E;injection E as <- _;discriminate. Qed.


Lemma if_raise_skip {F}(s t:state 64 F) g x ex:evaluate(If g(Raise x ex)panLang.Skip,s)=(None,t) ->t=s.
Proof.
intro E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s g)as[[[w]| |]|];try discriminate E.
destruct(negb _).
- destruct(evaluate(Raise x ex,s))as[rr u]eqn:Rz in E;pose proof(raise_some _ _ _ _ _ Rz)as Nz;injection E as -> _;contradiction.
- rewrite evaluate_eqn in E;cbn[evaluate_body]in E;injection E as <-;reflexivity.
Qed.
End Qzfdb.

Module Qzfdc.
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
Import Qz6f Qzeb Qzd Qzf Qz4cf Qz4d4 Qzc4 Qz11.
Open Scope N_scope.
Import Qzb Qz1e Qz12c Qz12b Qz190 Qz136 Qz352 Qz960 Qz4ff.
Import Qz423 Qz1ba Qz9d Qz9c Qzb4 Qz22 Qz8e.
Import Qz972 Qz277 Qz27c Qz99 Qzc7 Qz1d0 Qza8 Qz278.
Import Qz982 Qze06 Qz27b Qz1d1 Qz24e Qz2e3 Qza1 Qza2 Qz4fe Qz2ce Qz36b Qz1db Qz209 Qzb0 Qz250 Qz34d Qz311 Qze07 Qz1e2.
Import Qze08.
Import alignment.
Import Qze09 Qzdac Qzdab Qz1dd Qz2ef Qz1e3 Qzaf Qz769 Qzda6 Qz191 Qz26 Qz96 Qz2d2 Qz4ae Qz2d0 Qze06 Qz15 Qz377 Qz1d0.
Import SourceSemantics Parameters.
Import Qze0a Qze05.
Import Qz4f7 Qze0c Qzddc Qzdd4 Qz1a0 Qz4f8.
Import Qz258 Qz18e Qzf0c Qzecf Qzf0e Qzdff Qze0d Qzf14 Qzf64 Qzf65 Qzf33 Qzf11 Qzf1f Qzddd Qzf67 Qz257 ProtectedGlobal Qza12 Qza0c Qza0f Qze32.
Import Qzf74 Qzf38 Qzf73 Qzf77 Qz2d4.
Import Qzf78 Qzda3.
Import Qzf76 Qzf75 Qzf57.
Import Qzf7b.
Import Qza0 Qza1.
Import Qzf7f Qz986 Qz490.
Import Qzf7d Qzf69 Qz279 Qz1d1 Qz24e Qzf7a.
Import Qzf80 Qz2da Qzf81 Qzf83 Qz30f Qz489.
Import Qzf85 Qzf9d.
Import Qzf9e Qzfa9.
Import Qzfac Qzfaa.
Import Qzfae.

Import Qz509 Qz795 Qz248 Qz423 Qz459.
Import Qzfb3 Qzfb2 Qzf9c.
Import Qzfb4 Qzfb1.
Import alist.
Import Qzefa Qzef6 Qzf09 Qz958 Qz956 Qz1d0 Qz255 Qz96 Qzef9.
Import Qzfb5.
(* Stack-field companion to FrameFieldSites: outside stack_push (the writer of the stack fields) and
   set_retdata (whose EV_RETDATA_CAP store has a coarse syntactic size bound for its scalar parameter
   n; it never writes offsets 8 or 232), no ev+k store touches the operand-stack fields
   [ev+8, ev+16) (EV_STACK) or [ev+232, ev+240) (EV_STACK_CAP). The three-field interface of
   FrameFieldSites is unchanged. *)
Definition sfits(k:word 64)(n:N):bool:=(w2n k+8*n<=?8)||((16<=?w2n k)&&(w2n k+8*n<=?232))||((240<=?w2n k)&&(w2n k+8*n<=?280)).
Definition smark(p:prog 64):bool:=match p with
|panLang.Store dst v=>match ev_offset dst with Some k=>negb(if dest_site v then sfits k 1 else
match full_bound v with Some n=>sfits k n |None=>false end) |None=>false end
|StoreByte dst _=>match ev_offset dst with Some k=>negb(sfits k 1) |None=>false end
|_=>false end.










Local Opaque guest_table.
End Qzfdc.

Module Qzfdd.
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
Import Qz6f Qzeb Qzd Qzf Qz4cf Qz4d4 Qzc4 Qz11.
Open Scope N_scope.
Import Qzb Qz1e Qz12c Qz12b Qz190 Qz136 Qz352 Qz960 Qz4ff.
Import Qz423 Qz1ba Qz9d Qz9c Qzb4 Qz22 Qz8e.
Import Qz972 Qz277 Qz27c Qz99 Qzc7 Qz1d0 Qza8 Qz278.
Import Qz982 Qze06 Qz27b Qz1d1 Qz24e Qz2e3 Qza1 Qza2 Qz4fe Qz2ce Qz36b Qz1db Qz209 Qzb0 Qz250 Qz34d Qz311 Qze07 Qz1e2.
Import Qze08.
Import alignment.
Import Qze09 Qzdac Qzdab Qz1dd Qz2ef Qz1e3 Qzaf Qz769 Qzda6 Qz191 Qz26 Qz96 Qz2d2 Qz4ae Qz2d0 Qze06 Qz15 Qz377 Qz1d0.
Import SourceSemantics Parameters.
Import Qze0a Qze05.
Import Qz4f7 Qze0c Qzddc Qzdd4 Qz1a0 Qz4f8.
Import Qz258 Qz18e Qzf0c Qzecf Qzf0e Qzdff Qze0d Qzf14 Qzf64 Qzf65 Qzf33 Qzf11 Qzf1f Qzddd Qzf67 Qz257 ProtectedGlobal Qza12 Qza0c Qza0f Qze32.
Import Qzf74 Qzf38 Qzf73 Qzf77 Qz2d4.
Import Qzf78 Qzda3.
Import Qzf76 Qzf75 Qzf57.
Import Qzf7b.
Import Qza0 Qza1.
Import Qzf7f Qz986 Qz490.
Import Qzf7d Qzf69 Qz279 Qz1d1 Qz24e Qzf7a.
Import Qzf80 Qz2da Qzf81 Qzf83 Qz30f Qz489.
Import Qzf85 Qzf9d.
Import Qzf9e Qzfa9.
Import Qzfac Qzfaa.
Import Qzfae.

Import Qz509 Qz795 Qz248 Qz423 Qz459.
Import Qzfb3 Qzfb2 Qzf9c.
Import Qzfb4 Qzfb1.
Import alist.
Import Qzefa Qzef6 Qzf09 Qz958 Qz956 Qz1d0 Qz255 Qz96 Qzef9.
Import Qzfb5 Qz954 Qz957 Qzefc Qz257 Qz256 Qzfb7 Qzfb9 Qzfb8 Qz1d8.
(* FieldF for the frame fragments of start_child and finish_child. Under plain reach none of
   child_prelude, frame_start, fin_post, fin_tail can reach extend_memory/_cost2 (em_reach is the set
   of functions that can), and with calls restricted to the other functions no ev+k store overlaps
   [ev+24,ev+48). Such a fragment keeps the running frame's field cells, given the residual
   obligation for raw stores that are not ev+k sites (residual_field), as for residual_marked. *)
Definition callees_of(f:funname):list funname:=match FLOOKUP guest_table f with Some(_,(b,_))=>source_callees b|None=>[] end.
Fixpoint grow_em(n:nat)(acc:list funname):list funname:=match n with O=>acc|S n=>
grow_em n(acc++List.filter(fun it=>negb(existsb(fun g=>bool_decide(g=it))acc)&&existsb(fun g=>existsb(fun h=>bool_decide(h=g))acc)(callees_of it))(List.map fst(functions guestAst))) end.
Definition em_reach:=Eval vm_compute in grow_em 30[strlit "extend_memory";strlit "extend_memory_cost2"].
Definition nr(f:funname):bool:=negb(existsb(fun g=>bool_decide(g=f))em_reach).
End Qzfdd.

Module Qzfde.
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
Import Qz6f Qzeb Qzd Qzf Qz4cf Qz4d4 Qzc4 Qz11.
Open Scope N_scope.
Import Qzb Qz1e Qz12c Qz12b Qz190 Qz136 Qz352 Qz960 Qz4ff.
Import Qz423 Qz1ba Qz9d Qz9c Qzb4 Qz22 Qz8e.
Import Qz972 Qz277 Qz27c Qz99 Qzc7 Qz1d0 Qza8 Qz278.
Import Qz982 Qze06 Qz27b Qz1d1 Qz24e Qz2e3 Qza1 Qza2 Qz4fe Qz2ce Qz36b Qz1db Qz209 Qzb0 Qz250 Qz34d Qz311 Qze07 Qz1e2.
Import Qze08.
Import alignment.
Import Qze09 Qzdac Qzdab Qz1dd Qz2ef Qz1e3 Qzaf Qz769 Qzda6 Qz191 Qz26 Qz96 Qz2d2 Qz4ae Qz2d0 Qze06 Qz15 Qz377 Qz1d0.
Import SourceSemantics Parameters.
Import Qze0a Qze05.
Import Qz4f7 Qze0c Qzddc Qzdd4 Qz1a0 Qz4f8.
Import Qz258 Qz18e Qzf0c Qzecf Qzf0e Qzdff Qze0d Qzf14 Qzf64 Qzf65 Qzf33 Qzf11 Qzf1f Qzddd Qzf67 Qz257 ProtectedGlobal Qza12 Qza0c Qza0f Qze32.
Import Qzf74 Qzf38 Qzf73 Qzf77 Qz2d4.
Import Qzf78 Qzda3.
Import Qzf76 Qzf75 Qzf57.
Import Qzf7b.
Import Qza0 Qza1.
Import Qzf7f Qz986 Qz490.
Import Qzf7d Qzf69 Qz279 Qz1d1 Qz24e Qzf7a.
Import Qzf80 Qz2da Qzf81 Qzf83 Qz30f Qz489.
Import Qzf85 Qzf9d.
Import Qzf9e Qzfa9.
Import Qzfac Qzfaa.
Import Qzfae.

Import Qz509 Qz795 Qz248 Qz423 Qz459.
Import Qzfb3 Qzfb2 Qzf9c.
Import Qzfb4 Qzfb1.
Import alist.
Import Qzefa Qzef6 Qzf09 Qz958 Qz956 Qz1d0 Qz255 Qz96 Qzef9.
Import Qzfb5 Qz954 Qz957 Qzefc Qz257 Qz256 Qzfb7 Qzfb9 Qzfb8 Qz1d8.
Import Qzfdc Qzfdd Qz8e.
(* set_retdata's local scalar store: inside a set_retdata run every reached ev+k store misses the
   stack fields. In set_retdata's own frame the parameter n stays the word it was called with (no
   rebinding of n, sub-statements framed for n), so 'st ev+EV_RETDATA_CAP, n' writes one word at 216.
   Callee frames (alloc, memcpy, ...) never reach stack_push or set_retdata and are covered by the
   guest-wide stack-field mark. *)
Definition callees_of2(f:funname):list funname:=match FLOOKUP guest_table f with Some(_,(b,_))=>source_callees b|None=>[] end.
Fixpoint grow_st(n:nat)(acc:list funname):list funname:=match n with O=>acc|S n=>
grow_st n(acc++List.filter(fun it=>negb(existsb(fun g=>bool_decide(g=it))acc)&&existsb(fun g=>existsb(fun h=>bool_decide(h=g))acc)(callees_of2 it))(List.map fst(functions guestAst))) end.
Definition st_reach:=Eval vm_compute in grow_st 30[strlit "stack_push";strlit "set_retdata"].
Definition ns(f:funname):bool:=negb(existsb(fun g=>bool_decide(g=f))st_reach).


Definition n_key:=strlit "n".




Fixpoint keeps_n(p:prog 64):bool:=match p with
|Seq a b=>framed n_key a && keeps_n a && keeps_n b
|If _ a b=>keeps_n a && keeps_n b
|Dec k _ _ b|DecCall k _ _ _ b=>negb(bool_decide(k=n_key)) && keeps_n b
|While _ b=>framed n_key b && keeps_n b
|panLang.Call(Some(_,Some(_,(k,h))))_ _=>negb(bool_decide(k=n_key)) && keeps_n h
|_=>true end.
End Qzfde.

Module Qzfdf.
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
Import Qz6f Qzeb Qzd Qzf Qz4cf Qz4d4 Qzc4 Qz11.
Open Scope N_scope.
Import Qzb Qz1e Qz12c Qz12b Qz190 Qz136 Qz352 Qz960 Qz4ff.
Import Qz423 Qz1ba Qz9d Qz9c Qzb4 Qz22 Qz8e.
Import Qz972 Qz277 Qz27c Qz99 Qzc7 Qz1d0 Qza8 Qz278.
Import Qz982 Qze06 Qz27b Qz1d1 Qz24e Qz2e3 Qza1 Qza2 Qz4fe Qz2ce Qz36b Qz1db Qz209 Qzb0 Qz250 Qz34d Qz311 Qze07 Qz1e2.
Import Qze08.
Import alignment.
Import Qze09 Qzdac Qzdab Qz1dd Qz2ef Qz1e3 Qzaf Qz769 Qzda6 Qz191 Qz26 Qz96 Qz2d2 Qz4ae Qz2d0 Qze06 Qz15 Qz377 Qz1d0.
Import SourceSemantics Parameters.
Import Qze0a Qze05.
Import Qz4f7 Qze0c Qzddc Qzdd4 Qz1a0 Qz4f8.
Import Qz258 Qz18e Qzf0c Qzecf Qzf0e Qzdff Qze0d Qzf14 Qzf64 Qzf65 Qzf33 Qzf11 Qzf1f Qzddd Qzf67 Qz257 ProtectedGlobal Qza12 Qza0c Qza0f Qze32.
Import Qzf74 Qzf38 Qzf73 Qzf77 Qz2d4.
Import Qzf78 Qzda3.
Import Qzf76 Qzf75 Qzf57.
Import Qzf7b.
Import Qza0 Qza1.
Import Qzf7f Qz986 Qz490.
Import Qzf7d Qzf69 Qz279 Qz1d1 Qz24e Qzf7a.
Import Qzf80 Qz2da Qzf81 Qzf83 Qz30f Qz489.
Import Qzf85 Qzf9d.
Import Qzf9e Qzfa9.
Import Qzfac Qzfaa.
Import Qzfae.

Import Qz509 Qz795 Qz248 Qz423 Qz459.
Import Qzfb3 Qzfb2 Qzf9c.
Import Qzfb4 Qzfb1.
Import alist.
Import Qzefa Qzef6 Qz958 Qz956 Qz1d0 Qz255 Qz96 Qzef9.
Import Qzfb5 Qz954 Qz957 Qzefc Qz257 Qz256 Qzfb7 Qzfb9 Qzfb8 Qz1d8.
Import Qzfda Qzfdb Qzfd9 Qzf09 Qzfd8 Qzd9f Qzfde Qzfdc.
(* Writer sites in the wrapper-wide residual form: any reached store carrying a site's syntactic
   mark lies in that site's function, and with the function's entry invariant at every call the
   store misses every protected cell of the frame current at the store. *)
Section AvMark.
Context(mark:prog 64->bool)(W:funname->bool).
Hypothesis Tab:forallb(fun it=>W(fst it)||excludes_site mark(fun _=>true)(fst(snd(snd it))))(functions guestAst)=true.




Local Opaque guest_table.






End AvMark.


















(* set_retdata in residual form: a reached store either lies outside every set_retdata call, or it is
   inside one and, when it is an ev+k store, misses the stack fields of the frame current at it. *)
End Qzfdf.

Module Qzfe0.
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
Import Qz6f Qzeb Qzd Qzf Qz4cf Qz4d4 Qzc4 Qz11.
Open Scope N_scope.
Import Qzb Qz1e Qz12c Qz12b Qz190 Qz136 Qz352 Qz960 Qz4ff.
Import Qz423 Qz1ba Qz9d Qz9c Qzb4 Qz22 Qz8e.
Import Qz972 Qz277 Qz27c Qz99 Qzc7 Qz1d0 Qza8 Qz278.
Import Qz982 Qze06 Qz27b Qz1d1 Qz24e Qz2e3 Qza1 Qza2 Qz4fe Qz2ce Qz36b Qz1db Qz209 Qzb0 Qz250 Qz34d Qz311 Qze07 Qz1e2.
Import Qze08.
Import alignment.
Import Qze09 Qzdac Qzdab Qz1dd Qz2ef Qz1e3 Qzaf Qz769 Qzda6 Qz191 Qz26 Qz96 Qz2d2 Qz4ae Qz2d0 Qze06 Qz15 Qz377 Qz1d0.
Import SourceSemantics Parameters.
Import Qze0a Qze05.
Import Qz4f7 Qze0c Qzddc Qzdd4 Qz1a0 Qz4f8.
Import Qz258 Qz18e Qzf0c Qzecf Qzf0e Qzdff Qze0d Qzf14 Qzf64 Qzf65 Qzf33 Qzf11 Qzf1f Qzddd Qzf67 Qz257 ProtectedGlobal Qza12 Qza0c Qza0f Qze32.
Import Qzf74 Qzf38 Qzf73 Qzf77 Qz2d4.
Import Qzf78 Qzda3.
Import Qzf76 Qzf75 Qzf57.
Import Qzf7b.
Import Qza0 Qza1.
Import Qzf7f Qz986 Qz490.
Import Qzf7d Qzf69 Qz279 Qz1d1 Qz24e Qzf7a.
Import Qzf80 Qz2da Qzf81 Qzf83 Qz30f Qz489.
Import Qzf85 Qzf9d.
Import Qzf9e Qzfa9.
Import Qzfac Qzfaa.
Import Qzfae.

Import Qz509 Qz795 Qz248 Qz423 Qz459.
Import Qzfb3 Qzfb2 Qzf9c.
Import Qzfb4 Qzfb1.
Import alist.
Import Qzefa Qzef6 Qzf09 Qz958 Qz956 Qz1d0 Qz255 Qz96 Qzef9.
Import Qzfb5 Qz954 Qzefc Qz256 Qzfb9 Qzfb8 Qz1d8.
Import RunInv Qzfc1 Qzfc2 Qzfcb Qzfb7 Qzfdf Qz788 Qzfda Qzfdb Qzfd7 Qzfaa Qzd9f Qz257 Qz957 Qzef0.
(* The handler step for the memory companion. run_comp ev rec is the running frame's part:
   [ev+24/32/40] = mem/len/cap with mem+cap <= frame_mem_ptr, len <= cap, len mod 32 = 0, the
   operand stack placed beside cur_cont, and ev/cur_cont fixed. (frame_mem_ptr <= scratch_ptr <= rec is
   frame_inv's scratch_order, carried by disp_run.) It is preserved along a handler run via run_inv,
   with extend_memory and stack_push as summarized families. *)
Definition run_comp {F}(ev rec:word 64)(s:state 64 F):=
(exists mem len cap fp:word 64,gas_cell s ev 24=panSem.Word mem /\gas_cell s ev 32=panSem.Word len /\gas_cell s ev 40=panSem.Word cap /\
FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) /\w2n mem+w2n cap<=w2n fp /\w2n len<=w2n cap /\w2n len mod 32=0) /\
stack_beside_rec s ev rec /\FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) /\FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec).




Definition hw(f:funname):bool:=bool_decide(f=strlit "extend_memory")||bool_decide(f=strlit "stack_push").
(* The extend_memory family summary: an aligned request at an entry in scratch_order(rec) keeps run_comp. *)


Section HandlerStep.
Context {F:Type}(root:prog 64)(start:state 64 F)(ev rec:word 64).
Hypothesis Code:code start=guest_table.
Hypothesis LeafC:forall q u r t,reached_av hw root start q u ->is_leaf q=true ->run_comp ev rec u ->evaluate(q,u)=(r,t) ->run_comp ev rec t.
Hypothesis GlobalC:forall o f args s name h,reached_av hw root start(panLang.Call o f args)s ->o=Some(Some(Global,name),h) ->
forall(u t:state 64 F) val,memory t=memory u ->globals t=globals u |+ (name,val) ->run_comp ev rec u ->run_comp ev rec t.
Hypothesis EmC:forall p s args b ls rt o z,reached_av hw root start p s ->calls_here p(strlit "extend_memory")args ->
entry_call s(strlit "extend_memory")args b ls rt ->run_comp ev rec s ->evaluate(b,set_locals ls(dec_clock s))=(o,z) ->run_comp ev rec z.
Hypothesis SpC:forall p s args b ls rt o z,reached_av hw root start p s ->calls_here p(strlit "stack_push")args ->
entry_call s(strlit "stack_push")args b ls rt ->run_comp ev rec s ->evaluate(b,set_locals ls(dec_clock s))=(o,z) ->run_comp ev rec z.


End HandlerStep.
(* Entry-layout extraction for the writer sites from the running-frame companion and frame facts. *)
End Qzfe0.

Module Qzfe1.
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
Import Qz6f Qzeb Qzd Qzf Qz4cf Qz4d4 Qzc4 Qz11.
Open Scope N_scope.
Import Qzb Qz1e Qz12c Qz12b Qz190 Qz136 Qz352 Qz960 Qz4ff.
Import Qz423 Qz1ba Qz9d Qz9c Qzb4 Qz22 Qz8e.
Import Qz972 Qz277 Qz27c Qz99 Qzc7 Qz1d0 Qza8 Qz278.
Import Qz982 Qze06 Qz27b Qz1d1 Qz24e Qz2e3 Qza1 Qza2 Qz4fe Qz2ce Qz36b Qz1db Qz209 Qzb0 Qz250 Qz34d Qz311 Qze07 Qz1e2.
Import Qze08.
Import alignment.
Import Qze09 Qzdac Qzdab Qz1dd Qz2ef Qz1e3 Qzaf Qz769 Qzda6 Qz191 Qz26 Qz96 Qz2d2 Qz4ae Qz2d0 Qze06 Qz15 Qz377 Qz1d0.
Import SourceSemantics Parameters.
Import Qze0a Qze05.
Import Qz4f7 Qze0c Qzddc Qzdd4 Qz1a0 Qz4f8.
Import Qz258 Qz18e Qzf0c Qzecf Qzf0e Qzdff Qze0d Qzf14 Qzf64 Qzf65 Qzf33 Qzf11 Qzf1f Qzddd Qzf67 Qz257 ProtectedGlobal Qza12 Qza0c Qza0f Qze32.
Import Qzf74 Qzf38 Qzf73 Qzf77 Qz2d4.
Import Qzf78 Qzda3.
Import Qzf76 Qzf75 Qzf57.
Import Qzf7b.
Import Qza0 Qza1.
Import Qzf7f Qz986 Qz490.
Import Qzf7d Qzf69 Qz279 Qz1d1 Qz24e Qzf7a.
Import Qzf80 Qz2da Qzf81 Qzf83 Qz30f Qz489.
Import Qzf85 Qzf9d.
Import Qzf9e Qzfa9.
Import Qzfac Qzfaa.
Import Qzfae.

Import Qz509 Qz795 Qz248 Qz423 Qz459.
Import Qzfb3 Qzfb2 Qzf9c.
Import Qzfb4 Qzfb1.
Import alist.
Import Qzefa Qzef6 Qzf09 Qz958 Qz956 Qz1d0 Qz255 Qz96 Qzef9.
Import Qzfb5 Qz957 Qzefc Qz257 Qzfb7 Qzfb9 Qzfb8 Qz1d8.
Import RunInv Qzfe0 Qzfc9 Qz954 Qz256.
(* Leaf contract reduction for the memory companion: run_comp reads only the five cells ev+8,
   ev+24, ev+32, ev+40, ev+232 and the globals ev, cur_cont, frame_mem_ptr. A checked leaf that keeps
   those globals, and whose store (if any) misses those cells, keeps run_comp. *)
Definition comp_cell(ev a:word 64):Prop:=a=(ev+n2w 8)%w \/a=(ev+n2w 24)%w \/a=(ev+n2w 32)%w \/a=(ev+n2w 40)%w \/a=(ev+n2w 232)%w.
End Qzfe1.

Module Qzfe2.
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
Import Qz6f Qzeb Qzd Qzf Qz4cf Qz4d4 Qzc4 Qz11.
Open Scope N_scope.
Import Qzb Qz1e Qz12c Qz12b Qz190 Qz136 Qz352 Qz960 Qz4ff.
Import Qz423 Qz1ba Qz9d Qz9c Qzb4 Qz22 Qz8e.
Import Qz972 Qz277 Qz27c Qz99 Qzc7 Qz1d0 Qza8 Qz278.
Import Qz982 Qze06 Qz27b Qz1d1 Qz24e Qz2e3 Qza1 Qza2 Qz4fe Qz2ce Qz36b Qz1db Qz209 Qzb0 Qz250 Qz34d Qz311 Qze07 Qz1e2.
Import Qze08.
Import alignment.
Import Qze09 Qzdac Qzdab Qz1dd Qz2ef Qz1e3 Qzaf Qz769 Qzda6 Qz191 Qz26 Qz96 Qz2d2 Qz4ae Qz2d0 Qze06 Qz15 Qz377 Qz1d0.
Import SourceSemantics Parameters.
Import Qze0a Qze05.
Import Qz4f7 Qze0c Qzddc Qzdd4 Qz1a0 Qz4f8.
Import Qz258 Qz18e Qzf0c Qzecf Qzf0e Qzdff Qze0d Qzf14 Qzf64 Qzf65 Qzf33 Qzf11 Qzf1f Qzddd Qzf67 Qz257 ProtectedGlobal Qza12 Qza0c Qza0f Qze32.
Import Qzf74 Qzf38 Qzf73 Qzf77 Qz2d4.
Import Qzf78 Qzda3.
Import Qzf76 Qzf75 Qzf57.
Import Qzf7b.
Import Qza0 Qza1.
Import Qzf7f Qz986 Qz490.
Import Qzf7d Qzf69 Qz279 Qz1d1 Qz24e Qzf7a.
Import Qzf80 Qz2da Qzf81 Qzf83 Qz30f Qz489.
Import Qzf85 Qzf9d.
Import Qzf9e Qzfa9.
Import Qzfac Qzfaa.
Import Qzfae.

Import Qz509 Qz795 Qz248 Qz423 Qz459.
Import Qzfb3 Qzfb2 Qzf9c.
Import Qzfb4 Qzfb1.
Import alist.
Import Qzefa Qzef6 Qzf09 Qz958 Qz956 Qz1d0 Qz255 Qz96 Qzef9.
Import Qzfb5 Qz954 Qzefc Qz256 Qzfb7 Qzfb9 Qzfb8 Qz1d8.
Import Qzfe0 Qzfdb Qzfcb Qz4cf Qzf36 Qzf35 Qz4c9 Qzef0 Qzfd9 Qz99 Qz2c1 Qz171 Qzfc9 Qzfd5 Qz190 Qz36b Qzd9f Qz257 Qz957 Qz788 Qz953 Qzc7 Qz4cd.
(* The stack_push family summary for handler_comp: a normal stack_push return keeps run_comp. *)
Lemma store_keeps {F}(s t:state 64 F) a e r c:evaluate(panLang.Store a e,s)=(r,t) ->
(forall dst v,eval s a=Some(ValWord dst) ->eval s e=Some v ->misses_words c dst(flatten v)) ->
memory t c=memory s c /\globals t=globals s.
Proof.
intros Run Miss;rewrite evaluate_eqn in Run;cbn [evaluate_body] in Run.
destruct(eval s a)as[[[addr]| | ]|]eqn:A;try(injection Run as _ <-;split;reflexivity).
destruct(eval s e)as[v|]eqn:E;[|injection Run as _ <-;split;reflexivity].
destruct(mem_stores _ _ _ _)as[mem|]eqn:Put;injection Run as _ <-;[|split;reflexivity].
split;[exact(misses_words_sound c addr _ _ _ _(Miss addr v eq_refl eq_refl)Put)|reflexivity].
Qed.
Example push_tail_shape:push_tail=Seq sp_slot(Seq(panLang.Store(Op asm.Add[Var Global(strlit "ev");panLang.Const(n2w 16)])
(Op asm.Add[Var Local(strlit "sp");panLang.Const(n2w 1)]))(panLang.Return(panLang.Const(n2w 0)))) /\
falls_through sp_slot=true /\falls_through(panLang.Store(Op asm.Add[Var Global(strlit "ev");panLang.Const(n2w 16)])
(Op asm.Add[Var Local(strlit "sp");panLang.Const(n2w 1)]))=true /\no_return stack_growth_test=true /\after_growth=sp_r1.
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Opaque guest_table evaluate.






Lemma off_le(ev:word 64):frame_record ev ->forall o,o<280 ->w2n ev<=w2n(ev+n2w o)%w.
Proof. intros Fr o Ho;destruct(frame_record_room ev Fr)as(Hi & _);change scratchEnd with 2965299200 in Hi;rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia. Qed.
Lemma off_ne(ev:word 64):frame_record ev ->forall o o',o<280 ->o'<280 ->o<>o' ->(ev+n2w o)%w<>(ev+n2w o')%w.
Proof.
intros Fr o o' H1 H2 Ne Eq;destruct(frame_record_room ev Fr)as(Hi & _);change scratchEnd with 2965299200 in Hi.
apply(f_equal(@w2n 64))in Eq;rewrite !frame_slot_offset in Eq by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
End Qzfe2.

Module Qzfe3.
Import Base Classical.
Import words.
Import list.
Import extra.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzf Qz1d0 Qz1dd Qz256.
Open Scope N_scope.
Import Qzf Qz1d0 Qz1dd Qz256.
Open Scope N_scope.
Import Qz953 Qz957 Qz958.
Open Scope N_scope.
(* Fragments that never end in an EvmErr exception: no Raise EvmErr, and every callee is in a
   set of functions whose bodies satisfy the same check. *)
Import Qz959.
(* Functions whose whole call closure raises only EvmErr or the uncaught TrapErr: every exception
   they produce carries one of these two tags. Used to restrict the family summaries to the EvmErr outcome. *)
Definition trap_tag:mlstring:=strlit "TrapErr".
Fixpoint evm_only(allow:funname->bool)(p:prog 64):bool:=match p with
| Raise e _=>bool_decide(e=evm_tag)||bool_decide(e=trap_tag)
| Dec _ _ _ b|While _ b=>evm_only allow b
| DecCall _ _ f _ b=>allow f && evm_only allow b
| Seq a b|If _ a b=>evm_only allow a && evm_only allow b
| Call c f _=>allow f && match c with Some(_,Some(_,(_,b)))=>evm_only allow b | _=>true end
| _=>true end.
Fixpoint raises_other(p:prog 64):bool:=match p with
| Raise e _=>negb(bool_decide(e=evm_tag)||bool_decide(e=trap_tag))
| Dec _ _ _ b|While _ b|DecCall _ _ _ _ b=>raises_other b
| Seq a b|If _ a b=>raises_other a || raises_other b
| Call(Some(_,Some(_,(_,b)))) _ _=>raises_other b
| _=>false end.
Definition other_risky:list funname:=map strlit
["rlp_fail"; "rlp_read_length"; "rlp_item"; "rlp_decode_fully"; "rlp_item_header"; "_rlp_validate_items_body";
"rlp_validate_items"; "rlp_item_total"; "rlp_list_count"; "rlp_item_total_unchecked"; "rlp_list_to_slices";
"rlp_bytes_to_word"; "rlp_check_uint_bytes"; "ssz_fail"; "precheck_host_ssz_header"; "decode_host_input";
"ssz_check_offsets"; "ssz_split_var_list"; "ssz_fixed_list_count"; "decode_payload"; "decode_requests";
"decode_bytes_list"; "decode_stateless_input"; "hdr_uint_field"; "hdr_word_field"; "hdr_u256_field";
"hdr_bytes_field"; "hdr_raw_field"; "decode_header"; "validate_headers"; "calculate_base_fee_per_gas";
"validate_header"; "mpt_fail"; "compact_to_nibbles"; "_resolve_step"; "_decode_step";
"_decode_witness_node_body"; "_decode_witness_node_mpt"; "_decode_witness_node"; "decode_witness_to_mpt";
"trie_walk"; "trie_lookup"; "mpt_from_witness"; "mpt_get"; "_split_extension"; "_mpt_insert_node";
"_collapse_branch"; "_delete_ext_finish"; "_mpt_delete_node_body"; "_mpt_delete_node"; "mpt_set";
"_node_rlp_finish"; "_node_rlp_fill"; "node_rlp"; "node_ref_len"; "node_hash_cached"; "node_write_ref";
"node_hash"; "mpt_root"; "build_mpt_indexed"; "decode_account_from_leaf"; "tx_scalar_item"; "tx_scalar_u256";
"tx_scalar_word"; "tx_bytes_item"; "tx_fixed_bytes"; "tx_to_item"; "tx_list_item"; "decode_access_list";
"decode_blob_hashes"; "decode_authorizations"; "decode_transaction_rlp"; "decode_transaction"; "tx_chain_id";
"signature_recovery_parameters"; "recover_transaction_public_key"; "recover_sender";
"recover_sender_with_chain_id"; "validate_transaction"; "state_init"; "ws_account_leaf";
"ws_get_account_optional"; "ws_storage_root_of"; "ws_storage_trie"; "ws_get_storage"; "ws_get_code";
"ws_account_has_storage"; "get_pre_state_account_optional"; "get_pre_state_account"; "get_account_optional";
"get_account"; "get_code"; "get_storage"; "get_storage_original"; "account_exists"; "account_has_storage";
"account_deployable"; "account_exists_and_is_empty"; "is_account_alive"; "set_storage";
"clear_account_preserving_balance"; "move_ether"; "create_ether"; "set_account_balance"; "increment_nonce";
"set_code"; "get_pre_tx_account"; "get_pre_tx_storage"; "idx_start_account"; "idx_start_storage";
"update_builder_from_tx"; "incorporate_tx_into_block"; "validate_block_access_list_gas_limit"; "op_sload";
"op_sstore"; "op_balance"; "ext_code_of"; "op_extcodesize"; "op_extcodecopy"; "op_extcodehash";
"op_selfbalance"; "op_blockhash"; "op_selfdestruct"; "calculate_delegation_cost";
"validate_authorization_checks"; "set_delegation"; "prepare_dispatch"; "op_dispatch"; "frame_prologue";
"frame_start"; "finish_child"; "run_frames"; "start_child"; "depth0_prepare"; "process_message";
"create_finish"; "process_create_message"; "generic_create"; "op_create"; "op_create2"; "generic_call";
"op_call"; "op_callcode"; "op_delegatecall"; "op_staticcall"; "process_message_call"; "run_precompile";
"extract_deposit_data"; "cache_get_root"; "compute_state_root"; "payload_header"; "is_valid_versioned_hashes";
"process_unchecked_system_transaction"; "process_checked_system_transaction"; "check_transaction";
"process_transaction"; "process_withdrawals"; "process_general_purpose_requests"; "execute_block";
"run_attempt"; "attempt_l1"; "attempt_l2"; "attempt_l3"; "attempt_l4"; "attempt_l5"; "attempt_l6";
"attempt_l7"; "verify_stateless_new_payload"; "main"].
Definition evm_only_fn(f:funname):bool:=negb(existsb(fun g=>bool_decide(g=f))other_risky).




Local Opaque evaluate guest_table.




(* A family body evaluated from its entry raises, if at all, EvmErr or TrapErr. *)
End Qzfe3.

Module RunInvCont.
Import Base Classical.
Import words alignment.
Import string.
Import list.
Import extra.
Import finite_map alist.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzf Qz1d0 Qz255 Qz1dd Qz1de Qz256 Qz459.
Import Qzfe3 Qzf09 Qz30f RunInv Qz959.
Open Scope N_scope.
(* A generic invariant along evaluation: a state predicate P that depends only on memory and globals
   is preserved by a run of p from a state reached outside family W, provided every leaf statement
   preserves it (a local contract at the reached node) and every call into W preserves it from the
   callee entry to the callee's final state (a family summary). Composite statements and non-family
   calls are handled by the induction. *)
(* Continuing results: everything but Error, TimeOut, FinalFFI and the never-caught TrapErr. *)
Definition cont_r {a}(r:option(result a)):=r=None \/r=Some Break \/r=Some Continue \/(exists v,r=Some(panSem.Return v)) \/(exists tag v,r=Some(Exception tag v) /\tag<>trap_tag).
Definition fam_ok {a}(r:option(result a)):=(exists v,r=Some(panSem.Return v)) \/(exists tag v,r=Some(Exception tag v) /\tag<>trap_tag).


Ltac ncont C:=let H:=fresh in let v:=fresh in destruct C as[H|[H|[H|[(v & H)|(tg & v & H & _)]]]];discriminate H.








Section RunInvCont.
Context {F:Type}(W:funname->bool)(root:prog 64)(start:state 64 F)(P:state 64 F->Prop).
Hypothesis Code:code start=guest_table.
Hypothesis Pmg:forall s t,memory t=memory s ->globals t=globals s ->P s ->P t.
Hypothesis Leaf:forall q u r t,reached_av W root start q u ->is_leaf q=true ->P u ->evaluate(q,u)=(r,t) ->cont_r r ->P t.
Hypothesis HTag:forall o f args s dst label key h,reached_av W root start(panLang.Call o f args)s ->o=Some(dst,Some(label,(key,h))) ->label<>trap_tag.
Hypothesis GlobalRet:forall o f args s name h,reached_av W root start(panLang.Call o f args)s ->o=Some(Some(Global,name),h) ->
forall(u t:state 64 F) val,memory t=memory u ->globals t=globals u |+ (name,val) ->P u ->P t.
Hypothesis Fam:forall p s f args b ls rt o z,reached_av W root start p s ->W f=true ->calls_here p f args ->
entry_call s f args b ls rt ->P s ->evaluate(b,set_locals ls(dec_clock s))=(o,z) ->fam_ok o ->P z.


End RunInvCont.
End RunInvCont.

Module Qzfe5.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import asm.
Import panLang.
Import panSem panProps.
Import Qzb Qzc Qz16 Qz1e Qz25 Qz73 Qz71 Qz76 Qz77.
Open Scope N_scope.

Import Parameters SourceSemantics.
Import Qz1c Qz74 Qz8a.
Import Qz8b Qz8d.

Import string.
Import mlstring.
Import Qzf Qzd Qza.
Import Ast.

Import Qz17 Qz11 Qz12 Qz14 Qz13 Qz75 Qz16.
Import Qz8e Qz8f Qz1f.
Import Qz90 Qz22 Qz8a.
Import Qz10f Qz99.
Import Qz110.
Import backend_common.
Import Qzfaf Qz128 Qzb0 Qz197.
Import Qzfb0 Qz423.
Import Qzfb1 Qz2c1 Qz9c Qz9d.
Import Qzfb2 Qzfbf.
Import Qz12c Qzfc0 Qzfd5 Qzfc9 Qz505 Qza1 Qzef6 Qz255 Qzc4.
Local Opaque evaluate guest_table.
(* extend_memory_cost2 quotes a two-region expansion by temporarily raising the frame's memory length
   [ev+32] between its two cost1 quotes and restoring it before every return. A normal return
   therefore leaves memory and globals exactly as at entry. *)
Lemma store_cell {F}(s t:state 64 F) ae ve a:evaluate(panLang.Store ae ve,s)=(None,t) ->eval s ae=Some(ValWord a) ->
(forall v,eval s ve=Some v ->exists w,v=ValWord w) ->
globals t=globals s /\locals t=locals s /\code t=code s /\exists w,eval s ve=Some(ValWord w) /\memory t a=Word w /\forall b,b<>a ->memory t b=memory s b.
Proof.
intros E A V;rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite A in E.
destruct(eval s ve)as[v|]eqn:Ve in E;[|discriminate E];destruct(V v Ve)as(w & ->);cbn[ValWord] in E.
destruct(mem_stores _ _ _ _)as[mm|]eqn:Sm in E;[|discriminate E];injection E as <-.
cbn[globals locals code memory set_memory];split;[reflexivity|split;[reflexivity|split;[reflexivity|exists w;split;[exact Ve|split]]]].
- exact(store_one _ _ _ _ _ Sm).
- intros b N;refine(misses_words_sound _ _ _ _ _ _ _ Sm);cbn[flatten ValWord misses_words];split;[exact N|exact Logic.I].
Qed.
Lemma ret_guard {F}(s t:state 64 F) g e1 e2 rv:evaluate(Seq(If g(panLang.Return e1)panLang.Skip)(panLang.Return e2),s)=(Some(panSem.Return rv),t) ->
memory t=memory s /\globals t=globals s.
Proof. intro R;destruct(guarded_returns s t g(panLang.Return e1)(panLang.Return e2)rv eq_refl R)as(w & _ & B);destruct(bool_decide _)in B;exact(ret_state _ _ _ _ B). Qed.
Theorem cost2_keep {F}(e t:state 64 F) ev len rv:code e=guest_table ->FLOOKUP(globals e)(strlit "ev")=Some(ValWord ev) ->
gas_cell e ev 32=panSem.Word len ->
evaluate(function_body guestFn_extend_memory_cost2,e)=(Some(panSem.Return rv),t) ->memory t=memory e /\globals t=globals e.
Proof.
intros C Ev Cell Run.
assert(Rd:@read_env F(arithmetic_reader 8))by exact(arithmetic_reader_sound 8).
assert(R1:arithmetic_reader 8(strlit "extend_memory_cost1")=true)by(vm_compute;reflexivity).
destruct(returned_bind_state _ _ _ _ _ _ _ _ Run)as(vs & pc & ls & rt & val & z & u & Args & Look & Body & Tail & ->).
rewrite C in Look.
pose proof(Rd _ R1 vs pc ls rt Look _ _ _(C:code(set_locals ls(dec_clock e))=guest_table)Body)as MG1;unfold memory_globals in MG1;injection MG1 as M1 G1.
enough(K:memory u=memory e /\globals u=globals e)by(unfold leave_local;cbn[memory globals set_locals];exact K).
lazymatch type of Tail with evaluate(_,?st)=_=>set(m1:=st)in Tail end.
assert(Mm1:memory m1=memory e)by(unfold m1;cbn[memory globals set_var set_locals];rewrite M1;reflexivity).
assert(Gm1:globals m1=globals e)by(unfold m1;cbn[memory globals set_var set_locals];rewrite G1;reflexivity).
assert(Cm1:code m1=guest_table)by(unfold m1;cbn[code set_var set_locals];rewrite(evaluate_code_invariant _ _ _ _ Body);exact C).
clearbody m1.
lazymatch type of Tail with evaluate(Seq(If ?g ?ea panLang.Skip)?lb,?st)=(_,?tt)=>destruct(guarded_returns st tt g ea lb rv eq_refl Tail)as(w & _ & B)end.
destruct(bool_decide _)in B;[|destruct(ret_state _ _ _ _ B)as(Mu & Gu);rewrite Mu,Gu;exact(conj Mm1 Gm1)].
destruct(returned_decl _ _ _ _ _ _ _ B)as(sv & u2 & Read & B2 & ->).
cbn[memory globals set_locals].
assert(Ev1:FLOOKUP(globals m1)(strlit "ev")=Some(ValWord ev))by(rewrite Gm1;exact Ev).
pose proof(ev_load m1 ev 32 sv len Ev1 Read ltac:(unfold gas_cell;rewrite Mm1;exact Cell))as ->.
lazymatch type of B2 with evaluate(_,?st)=_=>set(en:=st)in B2 end.
assert(Ven:FLOOKUP(locals en)(strlit "saved")=Some(ValWord len))by(unfold en;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Gen:globals en=globals e)by(unfold en;cbn[globals set_var set_locals];exact Gm1).
assert(Men:memory en=memory e)by(unfold en;cbn[memory set_var set_locals];exact Mm1).
assert(Cen:code en=guest_table)by(unfold en;cbn[code set_var set_locals];exact Cm1).
clearbody en.
lazymatch type of B2 with evaluate(Seq ?st _,_)=_=>destruct(returning_sequence st _ _ _ _ eq_refl B2)as(v1 & First & After)end.
destruct(store_cell _ _ _ _ _ First(gas_address_eval en(strlit "ev")ev 32 ltac:(rewrite Gen;exact Ev))
(fun v H=>scalar_eval en(Op asm.Add [Var Local(strlit "saved");RField 1(Var Local(strlit "a"))])v eq_refl H))as(Gv1 & Lv1 & Cv1 & w1 & _ & _ & Mv1).
destruct(returned_bind_state _ _ _ _ _ _ _ _ After)as(vs2 & pc2 & ls2 & rt2 & val2 & z2 & u3 & Args2 & Look2 & Body2 & Tail2 & ->).
rewrite Cv1,Cen in Look2.
assert(Cv1':code v1=guest_table)by(rewrite Cv1;exact Cen).
pose proof(Rd _ R1 vs2 pc2 ls2 rt2 Look2 _ _ _(Cv1':code(set_locals ls2(dec_clock v1))=guest_table)Body2)as MG2;unfold memory_globals in MG2;injection MG2 as M2 G2.
cbn[memory globals set_locals].
lazymatch type of Tail2 with evaluate(_,?st)=_=>set(m2:=st)in Tail2 end.
assert(Mm2:memory m2=memory v1)by(unfold m2;cbn[memory set_var set_locals];rewrite M2;reflexivity).
assert(Gm2:globals m2=globals e)by(unfold m2;cbn[globals set_var set_locals];rewrite G2;cbn[globals set_locals dec_clock set_clock];rewrite Gv1;exact Gen).
assert(Vm2:eval m2(Var Local(strlit "saved"))=Some(ValWord len)).
{ unfold m2;cbn[eval set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[E0|_];[discriminate E0|rewrite Lv1;exact Ven]. }
clearbody m2.
lazymatch type of Tail2 with evaluate(Seq ?st _,_)=_=>destruct(returning_sequence st _ _ _ _ eq_refl Tail2)as(v2 & Second & Last)end.
destruct(store_cell _ _ _ _ _ Second(gas_address_eval m2(strlit "ev")ev 32 ltac:(rewrite Gm2;exact Ev))
(fun v H=>ltac:(rewrite Vm2 in H;injection H as <-;exists len;reflexivity)))as(Gv2 & _ & _ & w2 & Vw2 & At2 & Mv2).
rewrite Vm2 in Vw2;injection Vw2 as <-.
destruct(ret_guard _ _ _ _ _ _ Last)as(Mu3 & Gu3).
unfold leave_local;cbn[memory globals set_locals];rewrite Mu3,Gu3,Gv2,Gm2;split;[|reflexivity].
apply functional_extensionality;intro b.
destruct(decide(b=(ev+n2w 32)%w))as[->|N].
- rewrite At2;unfold gas_cell in Cell;rewrite Cell;reflexivity.
- rewrite(Mv2 b N),Mm2,(Mv1 b N),Men;reflexivity.
Qed.
Import Qz1d0 Qzfe0 RunInvCont Qzfe3 Qz959.
Example cost2_tags:evm_quiet_fn(strlit "extend_memory_cost2")=true /\evm_only_fn(strlit "extend_memory_cost2")=true.
Proof. split;vm_compute;reflexivity. Qed.
(* The extend_memory_cost2 family summary under the continuing contract. *)
End Qzfe5.

Module HandlerCont.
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
Import Qz6f Qzeb Qzd Qzf Qz4cf Qz4d4 Qzc4 Qz11.
Open Scope N_scope.
Import Qzb Qz1e Qz12c Qz12b Qz190 Qz136 Qz352 Qz960 Qz4ff.
Import Qz423 Qz1ba Qz9d Qz9c Qzb4 Qz22 Qz8e.
Import Qz972 Qz277 Qz27c Qz99 Qzc7 Qz1d0 Qza8 Qz278.
Import Qz982 Qze06 Qz27b Qz1d1 Qz24e Qz2e3 Qza1 Qza2 Qz4fe Qz2ce Qz36b Qz1db Qz209 Qzb0 Qz250 Qz34d Qz311 Qze07 Qz1e2.
Import Qze08.
Import alignment.
Import Qze09 Qzdac Qzdab Qz1dd Qz2ef Qz1e3 Qzaf Qz769 Qzda6 Qz191 Qz26 Qz96 Qz2d2 Qz4ae Qz2d0 Qze06 Qz15 Qz377 Qz1d0.
Import SourceSemantics Parameters.
Import Qze0a Qze05.
Import Qz4f7 Qze0c Qzddc Qzdd4 Qz1a0 Qz4f8.
Import Qz258 Qz18e Qzf0c Qzecf Qzf0e Qzdff Qze0d Qzf14 Qzf64 Qzf65 Qzf33 Qzf11 Qzf1f Qzddd Qzf67 Qz257 ProtectedGlobal Qza12 Qza0c Qza0f Qze32.
Import Qzf74 Qzf38 Qzf73 Qzf77 Qz2d4.
Import Qzf78 Qzda3.
Import Qzf76 Qzf75 Qzf57.
Import Qzf7b.
Import Qza0 Qza1.
Import Qzf7f Qz986 Qz490.
Import Qzf7d Qzf69 Qz279 Qz1d1 Qz24e Qzf7a.
Import Qzf80 Qz2da Qzf81 Qzf83 Qz30f Qz489.
Import Qzf85 Qzf9d.
Import Qzf9e Qzfa9.
Import Qzfac Qzfaa.
Import Qzfae.

Import Qz509 Qz795 Qz248 Qz423 Qz459.
Import Qzfb3 Qzfb2 Qzf9c.
Import Qzfb4 Qzfb1.
Import alist.
Import Qzefa Qzef6 Qzf09 Qz958 Qz956 Qz1d0 Qz255 Qz96 Qzef9.
Import Qzfb5 Qz954 Qz957 Qzefc Qz257 Qz256 Qzfb7 Qzfb9 Qzfb8 Qz1d8.
Import Qz248 RunInv RunInvCont Qzfe3 Qz959 Qzfe0 Qzfe2 Qz4d4 Qzef0 Qzeec Qz788.
(* The handler step under the continuing-result contract of DispatchFrames: run_comp is carried
   through a handler run whose result continues (anything but Error, TimeOut, FFI and the never-caught
   TrapErr). The stack_push family summary covers both continuing outcomes: a normal return
   (sp_family) and the EvmErr overflow exception (caught_stack_push leaves memory and globals). *)
Definition trap_handler(p:prog 64):bool:=match p with panLang.Call(Some(_,Some(label,_)))_ _=>bool_decide(label=trap_tag) |_=>false end.






(* The stack_push family summary at a call site, from the frame layout at the caller. *)


Section HandlerCont.
Context {F:Type}(root:prog 64)(start:state 64 F)(ev rec:word 64).
Hypothesis Code:code start=guest_table.
Hypothesis HX:excludes_site trap_handler(fun _=>true)root=true.
Hypothesis LeafC:forall q u r t,reached_av hw root start q u ->is_leaf q=true ->run_comp ev rec u ->evaluate(q,u)=(r,t) ->cont_r r ->run_comp ev rec t.
Hypothesis GlobalC:forall o f args s name h,reached_av hw root start(panLang.Call o f args)s ->o=Some(Some(Global,name),h) ->
forall(u t:state 64 F) val,memory t=memory u ->globals t=globals u |+ (name,val) ->run_comp ev rec u ->run_comp ev rec t.
Hypothesis EmC:forall p s args b ls rt o z,reached_av hw root start p s ->calls_here p(strlit "extend_memory")args ->
entry_call s(strlit "extend_memory")args b ls rt ->run_comp ev rec s ->evaluate(b,set_locals ls(dec_clock s))=(o,z) ->fam_ok o ->run_comp ev rec z.
Hypothesis SpC:forall p s args b ls rt o z,reached_av hw root start p s ->calls_here p(strlit "stack_push")args ->
entry_call s(strlit "stack_push")args b ls rt ->run_comp ev rec s ->evaluate(b,set_locals ls(dec_clock s))=(o,z) ->fam_ok o ->run_comp ev rec z.


End HandlerCont.
End HandlerCont.

Module HandlerFam3.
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
Import Qz6f Qzeb Qzd Qzf Qz4cf Qz4d4 Qzc4 Qz11.
Open Scope N_scope.
Import Qzb Qz1e Qz12c Qz12b Qz190 Qz136 Qz352 Qz960 Qz4ff.
Import Qz423 Qz1ba Qz9d Qz9c Qzb4 Qz22 Qz8e.
Import Qz972 Qz277 Qz27c Qz99 Qzc7 Qz1d0 Qza8 Qz278.
Import Qz982 Qze06 Qz27b Qz1d1 Qz24e Qz2e3 Qza1 Qza2 Qz4fe Qz2ce Qz36b Qz1db Qz209 Qzb0 Qz250 Qz34d Qz311 Qze07 Qz1e2.
Import Qze08.
Import alignment.
Import Qze09 Qzdac Qzdab Qz1dd Qz2ef Qz1e3 Qzaf Qz769 Qzda6 Qz191 Qz26 Qz96 Qz2d2 Qz4ae Qz2d0 Qze06 Qz15 Qz377 Qz1d0.
Import SourceSemantics Parameters.
Import Qze0a Qze05.
Import Qz4f7 Qze0c Qzddc Qzdd4 Qz1a0 Qz4f8.
Import Qz258 Qz18e Qzf0c Qzecf Qzf0e Qzdff Qze0d Qzf14 Qzf64 Qzf65 Qzf33 Qzf11 Qzf1f Qzddd Qzf67 Qz257 ProtectedGlobal Qza12 Qza0c Qza0f Qze32.
Import Qzf74 Qzf38 Qzf73 Qzf77 Qz2d4.
Import Qzf78 Qzda3.
Import Qzf76 Qzf75 Qzf57.
Import Qzf7b.
Import Qza0 Qza1.
Import Qzf7f Qz986 Qz490.
Import Qzf7d Qzf69 Qz279 Qz1d1 Qz24e Qzf7a.
Import Qzf80 Qz2da Qzf81 Qzf83 Qz30f Qz489.
Import Qzf85 Qzf9d.
Import Qzf9e Qzfa9.
Import Qzfac Qzfaa.
Import Qzfae.

Import Qz509 Qz795 Qz248 Qz423 Qz459.
Import Qzfb3 Qzfb2 Qzf9c.
Import Qzfb4 Qzfb1.
Import alist.
Import Qzefa Qzef6 Qzf09 Qz958 Qz956 Qz1d0 Qz255 Qz96 Qzef9.
Import Qzfb5 Qz954 Qz957 Qzefc Qz257 Qz256 Qzfb7 Qzfb9 Qzfb8 Qz1d8.
Import Qz248 RunInv RunInvCont Qzfe3 Qzfe0 HandlerCont Qzfe5 Qzef0 Qz788 Qzfc1.
(* The handler step over the three writer families of the frame-memory companion: extend_memory,
   stack_push and extend_memory_cost2 (whose transient [ev+32] write is restored before it returns).
   What remains: the caller-side layouts at extend_memory and stack_push calls, the leaf contract and
   the global-return contract at nodes reached without entering these families. *)
Definition hw3(f:funname):bool:=hw f||bool_decide(f=strlit "extend_memory_cost2").
Section HandlerFam3.
Context {F:Type}(root:prog 64)(start:state 64 F)(ev rec:word 64).
Hypothesis Code:code start=guest_table.
Hypothesis HX:excludes_site trap_handler(fun _=>true)root=true.
Hypothesis Fr:frame_record ev.
Hypothesis Brec:w2n rec+104<=w2n ev.
Hypothesis LeafC:forall q u r t,reached_av hw3 root start q u ->is_leaf q=true ->run_comp ev rec u ->evaluate(q,u)=(r,t) ->cont_r r ->run_comp ev rec t.
Hypothesis GlobalC:forall o f args s name h,reached_av hw3 root start(panLang.Call o f args)s ->o=Some(Some(Global,name),h) ->
forall(u t:state 64 F) val,memory t=memory u ->globals t=globals u |+ (name,val) ->run_comp ev rec u ->run_comp ev rec t.
Hypothesis SiteEm:forall p s args b ls rt,reached_av hw3 root start p s ->calls_here p(strlit "extend_memory")args ->
entry_call s(strlit "extend_memory")args b ls rt ->run_comp ev rec s ->
aligned_request(set_locals ls(dec_clock s)) /\scratch_order(w2n rec)(globals s).
Hypothesis SiteSp:forall p s args b ls rt,reached_av hw3 root start p s ->calls_here p(strlit "stack_push")args ->
entry_call s(strlit "stack_push")args b ls rt ->run_comp ev rec s ->
mapped s /\placed_stack s ev /\scratch_order(w2n rec)(globals s).


End HandlerFam3.
End HandlerFam3.

Module Qzfe8.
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
Import Qz6f Qzeb Qzd Qzf Qz4cf Qz4d4 Qzc4 Qz11.
Open Scope N_scope.
Import Qzb Qz1e Qz12c Qz12b Qz190 Qz136 Qz352 Qz960 Qz4ff.
Import Qz423 Qz1ba Qz9d Qz9c Qzb4 Qz22 Qz8e.
Import Qz972 Qz277 Qz27c Qz99 Qzc7 Qz1d0 Qza8 Qz278.
Import Qz982 Qze06 Qz27b Qz1d1 Qz24e Qz2e3 Qza1 Qza2 Qz4fe Qz2ce Qz36b Qz1db Qz209 Qzb0 Qz250 Qz34d Qz311 Qze07 Qz1e2.
Import Qze08.
Import alignment.
Import Qze09 Qzdac Qzdab Qz1dd Qz2ef Qz1e3 Qzaf Qz769 Qzda6 Qz191 Qz26 Qz96 Qz2d2 Qz4ae Qz2d0 Qze06 Qz15 Qz377 Qz1d0.
Import SourceSemantics Parameters.
Import Qze0a Qze05.
Import Qz4f7 Qze0c Qzddc Qzdd4 Qz1a0 Qz4f8.
Import Qz258 Qz18e Qzf0c Qzecf Qzf0e Qzdff Qze0d Qzf14 Qzf64 Qzf65 Qzf33 Qzf11 Qzf1f Qzddd Qzf67 Qz257 ProtectedGlobal Qza12 Qza0c Qza0f Qze32.
Import Qzf74 Qzf38 Qzf73 Qzf77 Qz2d4.
Import Qzf78 Qzda3.
Import Qzf76 Qzf75 Qzf57.
Import Qzf7b.
Import Qza0 Qza1.
Import Qzf7f Qz986 Qz490.
Import Qzf7d Qzf69 Qz279 Qz1d1 Qz24e Qzf7a.
Import Qzf80 Qz2da Qzf81 Qzf83 Qz30f Qz489.
Import Qzf85 Qzf9d.
Import Qzf9e Qzfa9.
Import Qzfac Qzfaa.
Import Qzfae.

Import Qz509 Qz795 Qz248 Qz423 Qz459.
Import Qzfb3 Qzfb2 Qzf9c.
Import Qzfb4 Qzfb1.
Import alist.
Import Qzefa Qzef6 Qzf09 Qz958 Qz956 Qz1d0 Qz255 Qz96 Qzef9.
Import Qzfb5 Qz954 Qz957 Qzefc Qz257 Qz256 Qzfb7 Qzfb9 Qzfb8 Qz1d8.
Import Qzfdd Qzfdc Qzfde Qzfdf RunInv RunInvCont Qzfe0 HandlerFam3 Qzfe1.
(* The leaf and global-return contracts of the handler step, at nodes reached from a handler root
   without entering extend_memory, stack_push or extend_memory_cost2. ev+k stores are classified
   syntactically (frame fields, stack fields), set_retdata's stores by its entry invariant, leaves
   keep the protected globals ev, cur_cont, frame_mem_ptr, and raw (non ev+k) stores are a
   residual obligation. *)
Definition pkey(k:mlstring):bool:=bool_decide(k=strlit "ev")||bool_decide(k=strlit "cur_cont")||bool_decide(k=strlit "frame_mem_ptr").
Definition ege_all(p:prog 64):bool:=keeps_key(strlit "ev")(fun _=>false)p && keeps_key(strlit "cur_cont")(fun _=>false)p &&
keeps_key(strlit "frame_mem_ptr")(fun _=>false)p.
Definition gmark(p:prog 64):bool:=(is_leaf p && negb(ege_all p && checked_writes p))||
match p with panLang.Call(Some(Some(Global,k),_))_ _=>pkey k |_=>false end.
Definition lmark(p:prog 64):bool:=field_mark p||smark p||gmark p.


Definition w4(f:funname):bool:=hw3 f||bool_decide(f=strlit "set_retdata").
Fixpoint callees_l(p:prog 64):list funname:=match p with panLang.Call o f _=>f::(match o with Some(_,Some(_,(_,h)))=>callees_l h|_=>[] end)
| panLang.DecCall _ _ f _ b=>f::callees_l b
| panLang.Seq a b|panLang.If _ a b=>callees_l a++callees_l b | panLang.While _ a|panLang.Dec _ _ _ a=>callees_l a | _=>[] end.
Definition memb(f:funname)(l:list funname):=existsb(fun g=>bool_decide(g=f))l.
Definition bad0:=Eval vm_compute in map fst(filter(fun it=>negb(w4(fst it)||excludes_site lmark(fun _=>true)(fst(snd(snd it)))))(functions guestAst)).
Definition up(d:list funname):list funname:=map fst(filter(fun it=>memb(fst it)d||(negb(w4(fst it))&&existsb(fun g=>memb g d)(callees_l(fst(snd(snd it))))))(functions guestAst)).
Definition dset:=Eval vm_compute in Nat.iter 40 up bad0.
Definition lallow(f:funname):bool:=negb(memb f dset).












(* Av-exclusion with an allowed-callee set. *)
Section AvMarkA.
Context(mark:prog 64->bool)(allow W:funname->bool).
Hypothesis Tab:forallb(fun it=>W(fst it)||negb(allow(fst it))||excludes_site mark allow(fst(snd(snd it))))(functions guestAst)=true.
Lemma avma_list(fs:list(funname*(list(varname*shape)*(prog 64*shape)))) f ps body sh:
forallb(fun it=>W(fst it)||negb(allow(fst it))||excludes_site mark allow(fst(snd(snd it))))fs=true ->
FLOOKUP(FUPDATE_LIST FEMPTY fs)f=Some(ps,(body,sh)) ->W f=false ->allow f=true ->excludes_site mark allow body=true.
Proof.
intros T G E A;rewrite FLOOKUP_FUPDATE_LIST in G;destruct(ALOOKUP _ _)as[v|]eqn:H;[|discriminate G];injection G as ->.
apply ALOOKUP_In in H;apply List.in_rev in H;rewrite forallb_forall in T;specialize(T _ H).
cbn [fst snd] in T;rewrite E,A in T;exact T.
Qed.
Lemma avma_body f ps body sh:FLOOKUP guest_table f=Some(ps,(body,sh)) ->W f=false ->allow f=true ->excludes_site mark allow body=true.
Proof. exact(avma_list(functions guestAst)f ps body sh Tab). Qed.
Local Opaque guest_table.
Lemma avma_entry {F}(s:state 64 F) f args b ls rt:code s=guest_table ->entry_call s f args b ls rt ->W f=false ->allow f=true ->excludes_site mark allow b=true.
Proof.
intros C(vs & _ & L & _)E A;unfold lookup_code in L;rewrite C in L.
destruct(FLOOKUP guest_table f)as[[ps[body sh]]|]eqn:D;[|discriminate L].
destruct(_ && _)%bool in L;[injection L as <- _ _|discriminate L].
exact(avma_body f ps body sh D E A).
Qed.
Lemma avma_step {F} p(s:state 64 F) q u:code s=guest_table ->child_run p s q u ->~enters_family W p s q u ->
excludes_site mark allow p=true ->excludes_site mark allow q=true.
Proof.
intros C Step NE;destruct Step;cbn [excludes_site];intros Q;repeat rewrite andb_true_iff in Q;
try solve[tauto|destruct(negb _);tauto].
- destruct(W f)eqn:Ef.
+ destruct kind as[[dst[[tag[k h]]|]]|];
try(exfalso;apply NE;exists f,args,ls,rt;split;[exact Ef|split;[split;reflexivity|split;[exact H|split;[reflexivity|exact Logic.I]]]]).
destruct(classic(body=h))as[->|Ne];[repeat rewrite andb_true_iff in Q;tauto|].
exfalso;apply NE;exists f,args,ls,rt;split;[exact Ef|split;[split;reflexivity|split;[exact H|split;[reflexivity|exact Ne]]]].
+ assert(Af:allow f=true)by(destruct kind as[[dst[[tag[k h]]|]]|];repeat rewrite andb_true_iff in Q;tauto).
exact(avma_entry s f args body ls rt C H Ef Af).
- destruct(W f)eqn:Ef.
+ destruct(classic(body=q))as[->|Ne];[tauto|].
exfalso;apply NE;exists f,args,ls,rt;split;[exact Ef|split;[split;reflexivity|split;[exact H|split;[reflexivity|exact Ne]]]].
+ exact(avma_entry s f args body ls rt C H Ef ltac:(tauto)).
Qed.
Theorem avma_reach {F} root(start:state 64 F) q u:code start=guest_table ->excludes_site mark allow root=true ->
reached_av W root start q u ->mark q=false.
Proof.
intros C Root R;assert(Q:excludes_site mark allow q=true).
{ induction R;[exact Root|eapply avma_step;[exact(path_code _ _ C _ _(av_reached _ _ _ _ _ R))|exact H|exact H0|exact IHR]]. }
destruct q;cbn [excludes_site] in Q;apply andb_true_iff in Q as[Q _];apply Bool.negb_true_iff;exact Q.
Qed.
End AvMarkA.
(* Splitting an av-reach by a further family W': either it also avoids W', or it lies inside a W'
   call made at a node reached avoiding W. *)






Section LeafSitesSec.
Context {F:Type}(root:prog 64)(start:state 64 F)(ev rec:word 64).
Hypothesis Code:code start=guest_table.
Hypothesis Root:excludes_site lmark lallow root=true.
Hypothesis Dr:decls_good size_good root=true.
Hypothesis Dd:decls_good dest_good root=true.
Hypothesis Gs:good_locals size_good start.
Hypothesis Gd:good_locals dest_good start.
Hypothesis Es:empty_shaped start.
Hypothesis Fr:frame_record ev.
Hypothesis ResRaw:forall de dv u dst v,reached_av hw3 root start(panLang.Store de dv)u ->ev_offset de=None ->run_comp ev rec u ->
eval u de=Some(ValWord dst) ->eval u dv=Some v ->forall a,comp_cell ev a ->misses_words a dst(flatten v).
Hypothesis ResByte:forall de dv u dst,reached_av hw3 root start(StoreByte de dv)u ->run_comp ev rec u ->
eval u de=Some(ValWord dst) ->forall a,comp_cell ev a ->a<>byte_align dst.
(* What the syntactic classification gives at a node reached avoiding the three families. *)






End LeafSitesSec.
End Qzfe8.

Module Qzfe9.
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
Import Qzd Qzf Qzb Qz99 Qzc4 Qzb0 Qz135 Qzc7 Qz1d6 Qz128 Qzd9 Qz166 Qz171 Qz12c Qzfa.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1d7.
Import Qz98 Qz8e.
Import Qz3eb Qz258 Qz1d8 Qz2d4 Qz1e Qz4f8 Qz789 Qz18e Qz2e6 Qz257 Qz37d Qza1.
Import Qz1d0 Qz1dd Qz255 Qz954 Qz9c5 Qzef5.
Import Qz1e3 Qz256 Qz136 Qz955 Qz956 Qz957 Qz958 Qzef9 Qzefa Qzefb Qzefc Qzefe Qz788 Qz869 Qz2d0 Qz468 Qz466 Qz30a Qz259 Qz46c Qz248 Qzeff Qzf00 Qzf03 Qzf04 Qz2d2 Qzfb8 Qz959 Qzf06 Qz491.
Import Parameters.
Import alignment.
(* start_child ending in EvmErr: the exception comes from the prelude or the depth guard, before
   frame_open (EvmErr-free) and after_open (quiet), so the frame stack is unchanged. *)
Definition sc_guard_cond:exp 64:=panLang.Cmp Lower(panLang.Const(n2w 1024))(panLang.Load One(increment(strlit "cm")(n2w 128))).
Definition sc_open:prog 64:=panLang.Call(Some(None,None))(strlit "frame_open")[Var Local(strlit "cm");Var Local(strlit "kind")].
Example start_child_exn_shape:function_body guestFn_start_child=
Dec(strlit "csnap")One(panLang.Const(n2w 0))(Seq child_prelude(Seq(If sc_guard_cond(Raise evm_tag(panLang.Const(n2w 7)))panLang.Skip)
(Seq panLang.Skip(Seq sc_open after_open)))).
Proof. vm_compute;reflexivity. Qed.
Lemma seq_cases {F} a b(s t:state 64 F) r:evaluate(Seq a b,s)=(r,t) ->
(exists r',r=Some r' /\evaluate(a,s)=(Some r',t)) \/exists u,evaluate(a,s)=(None,u) /\evaluate(b,u)=(r,t).
Proof.
rewrite evaluate_eqn;cbn [evaluate_body];rewrite fix_clock_evaluate;destruct(evaluate(a,s))as[[r'|]u]eqn:A;intros E.
- injection E as <- <-;left;exists r';auto.
- right;exists u;auto.
Qed.
Lemma guard_effect {F} g eid x(u t:state 64 F) r:evaluate(If g(Raise eid x)panLang.Skip,u)=(r,t) ->memory t=memory u /\globals t=globals u.
Proof.
rewrite evaluate_eqn;cbn [evaluate_body];repeat match goal with |-context[match ?y with _=>_ end]=>destruct y end;
try(rewrite evaluate_eqn;cbn [evaluate_body]);repeat match goal with |-context[match ?y with _=>_ end]=>destruct y end;
intros E;injection E as _ <-;split;reflexivity.
Qed.
Import Qzf02 Qzefe Qz468 Qz46c.


Theorem marked_start_child_evm_R {F}(Rr:prog 64->state 64 F->Prop)(Cl:reach_closed Rr fs_ok) root(start s t:state 64 F) x base oev ocont rec0 ev0:
code start=guest_table ->checked_writes root=true ->decls_good size_good root=true ->good_locals size_good start ->
empty_shaped start ->(forall p w,Rr p w ->reached root start p w) ->Rr(function_body guestFn_start_child)s ->mapped s ->
marked_placement s base oev ocont rec0 ev0 ->scratch_order(w2n rec0)(globals s) ->
(forall p w rec,Rr p w ->frame_neutral p=true ->excludes_site sp_unsafe neutral p=true ->check_live false p=true ->directly_safe p ->
FLOOKUP(globals w)(strlit "cur_cont")=Some(ValWord rec) ->scratch_order(w2n rec)(globals w) ->residual_marked p w) ->
evaluate(function_body guestFn_start_child,s)=(Some(Exception evm_tag x),t) ->
marked_placement t base oev ocont rec0 ev0 /\scratch_order(w2n rec0)(globals t).
Proof.
intros C0 Qr Dr Gs Es Sub R0 Map Placed Order ResF E;pose proof(proj1 Map)as C;pose proof(Sub _ _ R0)as R.
destruct start_child_fragments as(Fp & Dp & Xp & Lp & _).
destruct frame_start_fragment as(_ & _ & _ & Xmp).
assert(GlR:forall p w,reached root start p w ->good_locals size_good w)
by(intros p w P;exact(proj1(reached_good_locals size_good guest_sizes_good root start p w C0 Dr Gs P))).
assert(EsR:forall p w,reached root start p w ->empty_shaped w).
{ intros p w P;destruct Es as(y & Gy & Sy);destruct(reached_global_shape root start p w _ _ P Gy)as(z & Gz & Sz);exists z;split;[exact Gz|congruence]. }
rewrite start_child_exn_shape in E,R,R0.
rewrite evaluate_eqn in E;cbn [evaluate_body eval] in E.
destruct(bool_decide _)eqn:S;[apply bool_decide_spec in S|discriminate E].
destruct(evaluate(_,set_locals _ s))as[o u]eqn:B;injection E as -> <-.
set(s0:=set_locals(locals s |+ (strlit "csnap",ValWord(n2w 0)))s)in B.
assert(Rs0:reached root start(Seq child_prelude(Seq(If sc_guard_cond(Raise evm_tag(panLang.Const(n2w 7)))panLang.Skip)
(Seq panLang.Skip(Seq sc_open after_open))))s0)by(eapply reached_child;[exact R|exact(dec_run(strlit "csnap")One(panLang.Const(n2w 0))_ s(ValWord(n2w 0))eq_refl S)]).
assert(Rp:reached root start child_prelude s0)by(eapply reached_child;[exact Rs0|apply seq_left_run]).
assert(RrS0:Rr(Seq child_prelude(Seq(If sc_guard_cond(Raise evm_tag(panLang.Const(n2w 7)))panLang.Skip)
(Seq panLang.Skip(Seq sc_open after_open))))s0)by(eapply Cl;[exact R0|exact(dec_run(strlit "csnap")One(panLang.Const(n2w 0))_ s(ValWord(n2w 0))eq_refl S)|intros;discriminate|intros;discriminate]).
assert(RrP:Rr child_prelude s0)by(eapply Cl;[exact RrS0|apply seq_left_run|intros;discriminate|intros;discriminate]).
assert(P0:marked_placement s0 base oev ocont rec0 ev0)by exact(placement_same_marked s s0 _ _ _ _ _ eq_refl eq_refl Placed).
assert(C1:code s0=guest_table)by exact C.
assert(Inv:forall u r,evaluate(child_prelude,s0)=(r,u) ->heap_resumes r ->
marked_placement u base oev ocont rec0 ev0 /\scratch_order(w2n rec0)(globals u)).
{ intros u1 r A Hr;split;[exact(proj1(marked_prog_placement child_prelude s0 s0 u1 child_prelude r base oev ocont rec0 ev0 C1(reached_checked root start _ _ C0 Qr Rp)(reached_root _ _)Fp Dp Xmp(GlR _ _ Rp)(EsR _ _ Rp)P0(ResF child_prelude s0 rec0 RrP Fp Xp Lp prelude_direct(proj1(proj2 P0))Order)A))|].
exact(cap_run child_prelude s0 u1(w2n rec0)r C1 Xp Lp prelude_direct Order A Hr). }
assert(Fin:marked_placement u base oev ocont rec0 ev0 /\scratch_order(w2n rec0)(globals u)).
{ destruct(seq_cases _ _ _ _ _ B)as[(r' & Er & A)|(u1 & A & B2)].
- injection Er as <-;exact(Inv u _ A I).
- destruct(Inv u1 None A I)as(P1 & O1).
destruct(seq_cases _ _ _ _ _ B2)as[(r' & _ & G)|(u2 & G & B3)].
+ destruct(guard_effect _ _ _ _ _ _ G)as(Mg & Gg).
split;[exact(placement_same_marked u1 u _ _ _ _ _ Mg Gg P1)|unfold scratch_order in *;rewrite Gg;exact O1].
+ exfalso;destruct(guard_effect _ _ _ _ _ _ G)as(Mg & Gg).
assert(Cu2:code u2=guest_table)by(rewrite(evaluate_code_invariant _ _ _ _ G),(evaluate_code_invariant _ _ _ _ A);exact C1).
destruct(seq_cases _ _ _ _ _ B3)as[(r' & _ & Sk)|(u3 & Sk & B4)].
* rewrite evaluate_eqn in Sk;discriminate Sk.
* rewrite evaluate_eqn in Sk;injection Sk as <-.
destruct(seq_cases _ _ _ _ _ B4)as[(r' & Eq & Op)|(u4 & Op & Af)].
-- injection Eq as <-.
exact(evm_free_sound(sc_open,u2)Cu2 ltac:(vm_compute;reflexivity)_ _ Op x eq_refl).
-- assert(Cu4:code u4=guest_table)by(rewrite(evaluate_code_invariant _ _ _ _ Op);exact Cu2).
exact(after_open_quiet u4 u x Cu4 Af). }
destruct Fin as(Pu & Ou);split;[refine(placement_same_marked u _ _ _ _ _ _ _ _ Pu);reflexivity|exact Ou].
Qed.
End Qzfe9.

Module Qzfea.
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
Import Qzd Qzf Qzb Qz99 Qzc4 Qzb0 Qz135 Qzc7 Qz1d6 Qz128 Qzd9 Qz166 Qz171 Qz12c Qzfa.
Open Scope N_scope.
Import Qz1d7.
Import Qz98 Qz8e.
Import Qz3eb Qz258 Qz1d8 Qz2d4 Qz1e Qz4f8 Qz789 Qz18e Qz2e6 Qz257 Qz37d Qza1.
Import Qz1d0 Qz1dd Qz255 Qz954 Qz9c5 Qzef5.
Import Qz1e3 Qz256 Qz136 Qz955 Qz956 Qz957 Qz958 Qzef9 Qzefa Qzefb Qzefc Qzefe Qz788 Qz869 Qz2d0 Qz468 Qz466 Qz30a Qz259 Qz46c Qz248 Qzeff Qzf00 Qzf03 Qzf04 Qz2d2 Qzfb8 Qz959 Qzf06 Qz491 Qzfe9 Qz30f.
Import Parameters.
Import alignment.
Import LowCells Qz255 Qzf08 Qz79f Qz248.
Import list.
Import alist.
Open Scope N_scope.
(* Writer families. A run's stores split into those reached without entering a family call,
   and those inside the run of a reached family call. A family summary (all stores of the call
   miss a given address under a region premise at the call site) then discharges the second
   kind, so residual_low and residual_marked reduce to the stores outside family calls plus
   the region premises at the family call sites. *)
Import Qzf09 Qzefe Qz468 Qz469 Qz788 Qz46c Qz248 Qz957 Qz1e3 Qzf00 Qzeff Qz956.
Import Qzefc Qz257.
Open Scope N_scope.
(* scratch_order cap at every reached observer site of a lexically releasing, neutral-only
   root, for observers that never occur inside arena writers. Generalizes cap_reached_order
   (scratch_mark observers) to any observer. *)
Theorem obs_reached_order {F} root(en s:state 64 F) cap(obs:prog 64->bool) p:
forallb(excluded_entry obs arena_family)(functions guestAst)=true ->code en=guest_table ->
excludes_site sp_unsafe neutral root=true ->check_live false root=true ->directly_safe root ->
scratch_order cap(globals en) ->reached root en p s ->obs p=true ->scratch_order cap(globals s).
Proof.
intros Tab C Ex Lv Sf Init Path Mark.
assert(Prior:before_cap_marks root en cap 0).
{ intros st sh tail Visit _;exact(cap_reached_order root en st cap _ C Ex Lv Sf Init Visit ltac:(cbn [cap_observer];apply bool_decide_spec;reflexivity)). }
assert(Track:(directly_safe p /\scratch_order cap(globals s)) \/excludes_site obs arena_family p=true).
{ clear Mark;induction Path.
- left;split;[exact Sf|exact Init].
- pose proof(path_code _ _ C _ _ Path)as Cs.
destruct IHPath as[(Safe & Range)|Closed].
+ destruct(arena_child_class _ _ _ _ H Cs Safe)as[Child|Writer].
* left;split;[exact Child|exact(cap_child_order root en C Ex Lv cap 0 Prior _ _ _ _ Path Safe Range H(N.le_0_l _))].
* right;destruct Writer as(f & args & ls & sh & In & _ & Enter & _).
exact(excluded_body obs arena_family Tab _ _ _ _ _ _ Cs Enter(arena_writer_allowed f In)).
+ right;exact(exclusion_step obs arena_family Tab _ _ _ _ Cs H Closed). }
destruct Track as[(_ & V)|X];[exact V|].
pose proof(excluded_reach _ _ Tab p s p s(path_code _ _ C _ _ Path)X(reached_root _ _));congruence.
Qed.
(* The marked residual of a neutral callee whose reach may enter family calls: the family
   summaries are needed only under scratch_order at the family call, which is transported
   from the caller's scratch_order along the callee run. *)
Theorem callee_family_marked {F} W(p:prog 64)(st:state 64 F) f args pc ls rt rec:
code st=guest_table ->(forall g,W g=true ->neutral g=true) ->forallb(excluded_entry(w_call W)arena_family)(functions guestAst)=true ->
neutral f=true ->calls_here p f args ->entry_call st f args pc ls rt ->
excludes_site sp_unsafe neutral p=true ->check_live false p=true ->directly_safe p ->
FLOOKUP(globals st)(strlit "cur_cont")=Some(ValWord rec) ->scratch_order(w2n rec)(globals st) ->
residual_marked_av W pc(set_locals ls(dec_clock st)) ->
(forall p' s' g args' q ls' rt',reached_av W pc(set_locals ls(dec_clock st))p' s' ->W g=true ->calls_here p' g args' ->
entry_call s' g args' q ls' rt' ->forall ev c,FLOOKUP(globals s')(strlit "ev")=Some(ValWord ev) ->
FLOOKUP(globals s')(strlit "cur_cont")=Some(ValWord rec) ->frame_record ev ->w2n rec+104<=w2n ev ->
scratch_order(w2n rec)(globals s') ->marked_cells rec ev c ->table_writes_separate q(set_locals ls'(dec_clock s'))c) ->
residual_marked pc(set_locals ls(dec_clock st)).
Proof.
intros C Wn Tab N Here Entry Xc Lc Sf Cc O ResAv Sum.
assert(Ce:code(set_locals ls(dec_clock st))=guest_table)by exact C.
assert(Edge:child_run p st pc(set_locals ls(dec_clock st))).
{ destruct p;cbn [calls_here] in Here;try contradiction;destruct Here as[-> ->];
first[exact(called_run _ _ _ _ _ _ _ Entry)|exact(bound_run _ _ _ _ _ _ _ _ _ Entry)]. }
apply(family_residual_marked W pc _ Ce Wn ResAv).
intros p' s' g args' q ls' rt' Ap Wg Here' Entry' rec' ev c Ev Cc' Fr B Mc.
pose proof(av_reached W _ _ _ _ Ap)as R'.
destruct(neutral_reached_globals st f args pc ls rt _ s' C N Entry R')as(_ & Gc).
rewrite Gc,Cc in Cc';injection Cc' as <-.
assert(Path:reached p st p' s')by exact(reached_trans _ _ _ _ _ _(reached_child _ _ _ _ _ _(reached_root _ _)Edge)R').
assert(Mark:w_call W p'=true).
{ destruct p';cbn [calls_here] in Here';try contradiction;destruct Here' as[-> _];exact Wg. }
pose proof(obs_reached_order p st s'(w2n rec)(w_call W)p' Tab C Xc Lc Sf O Path Mark)as O'.
exact(Sum p' s' g args' q ls' rt' Ap Wg Here' Entry' ev c Ev(eq_trans Gc Cc)Fr B O' Mc).
Qed.
(* Option (b) interface: family summaries needed only under the frame guard and scratch_order
   of the current frame at the family call. *)
Definition marked_sum {F} W root(start:state 64 F):=forall p s g args q ls rt,reached_av W root start p s ->W g=true ->
calls_here p g args ->entry_call s g args q ls rt ->forall rec ev c,FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->
FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->frame_record ev ->w2n rec+104<=w2n ev ->
scratch_order(w2n rec)(globals s) ->marked_cells rec ev c ->table_writes_separate q(set_locals ls(dec_clock s))c.
Section Points.
Context {F:Type}(W:funname->bool)(root:prog 64)(start:state 64 F).
Hypothesis C0:code start=guest_table.
Hypothesis Wn:forall g,W g=true ->neutral g=true.
Hypothesis Tab:forallb(excluded_entry(w_call W)arena_family)(functions guestAst)=true.
Hypothesis ResA:residual_marked_av W root start.
Hypothesis Sum:marked_sum W root start.
(* A frame-neutral, lexically releasing fragment reached outside family calls. *)
Theorem fragment_marked p s rec:reached_av W root start p s ->frame_neutral p=true ->
excludes_site sp_unsafe neutral p=true ->check_live false p=true ->directly_safe p ->
FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->scratch_order(w2n rec)(globals s) ->residual_marked p s.
Proof.
intros Ap Fn Xs Lv Sf Cc O.
pose proof(path_code _ _ C0 _ _(av_reached _ _ _ _ _ Ap))as Cs.
destruct neutral_frame_globals as(_ & Gcc);unfold frame_neutral in Fn;apply Bool.andb_true_iff in Fn as(_ & Kcc).
apply(family_residual_marked W p s Cs Wn(residual_marked_av_at W root start p s ResA Ap)).
intros p' s' g args' q ls' rt' Ap' Wg Here' Entry' rec' ev c Ev Cc' Fr B Mc.
pose proof(av_reached _ _ _ _ _ Ap')as R'.
assert(Cs':FLOOKUP(globals s')(strlit "cur_cont")=Some(ValWord rec)).
{ rewrite(proj2(reached_keeps_key(strlit "cur_cont")neutral Gcc p s p' s' Cs Kcc R'));exact Cc. }
rewrite Cs' in Cc';injection Cc' as <-.
assert(Mark:w_call W p'=true)by(destruct p';cbn [calls_here] in Here';try contradiction;destruct Here' as[-> _];exact Wg).
exact(Sum p' s' g args' q ls' rt'(av_trans W root start p s p' s' Ap Ap')Wg Here' Entry' rec ev c Ev Cs' Fr B
(obs_reached_order p s s'(w2n rec)(w_call W)p' Tab Cs Xs Lv Sf O R' Mark)Mc).
Qed.
(* A neutral callee outside the family, called from a reached-outside-family node. *)


(* A family call made directly from a reached-outside-family node: the summary itself. *)
Theorem w_call_marked p st f args pc ls rt rec:reached_av W root start p st ->W f=true ->
calls_here p f args ->entry_call st f args pc ls rt ->
FLOOKUP(globals st)(strlit "cur_cont")=Some(ValWord rec) ->scratch_order(w2n rec)(globals st) ->
residual_marked pc(set_locals ls(dec_clock st)).
Proof.
intros Ap Wf Here Entry Cc O.
pose proof(path_code _ _ C0 _ _(av_reached _ _ _ _ _ Ap))as Cs.
pose proof(Wn f Wf)as N.
assert(S:forall rec' ev c,FLOOKUP(globals st)(strlit "cur_cont")=Some(ValWord rec') ->FLOOKUP(globals st)(strlit "ev")=Some(ValWord ev) ->
frame_record ev ->w2n rec'+104<=w2n ev ->marked_cells rec' ev c ->table_writes_separate pc(set_locals ls(dec_clock st))c).
{ intros rec' ev c Cc' Ev Fr B Mc;rewrite Cc in Cc';injection Cc' as <-.
exact(Sum p st f args pc ls rt Ap Wf Here Entry rec ev c Ev Cc Fr B O Mc). }
split.
- intros dst_e val_e u dst v rec' ev R _ _ Ev Cc' Fr B D V a Ma.
destruct(neutral_reached_globals st f args pc ls rt _ u Cs N Entry R)as(Ge & Gc);rewrite Gc in Cc';rewrite Ge in Ev.
exact(proj1(S rec' ev a Cc' Ev Fr B Ma)_ _ _ _ _ R D V).
- intros dst_e val_e u dst rec' ev R Ev Cc' Fr B D a Ma.
destruct(neutral_reached_globals st f args pc ls rt _ u Cs N Entry R)as(Ge & Gc);rewrite Gc in Cc';rewrite Ge in Ev.
exact(proj2(S rec' ev a Cc' Ev Fr B Ma)_ _ _ _ R D).
Qed.
End Points.
End Qzfea.

Module SiteEm.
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
Import Qz6f Qzeb Qzd Qzf Qz4cf Qz4d4 Qzc4 Qz11.
Open Scope N_scope.
Import Qzb Qz1e Qz12c Qz12b Qz190 Qz136 Qz352 Qz960 Qz4ff.
Import Qz423 Qz1ba Qz9d Qz9c Qzb4 Qz22 Qz8e.
Import Qz972 Qz277 Qz27c Qz99 Qzc7 Qz1d0 Qza8 Qz278.
Import Qz982 Qze06 Qz27b Qz1d1 Qz24e Qz2e3 Qza1 Qza2 Qz4fe Qz2ce Qz36b Qz1db Qz209 Qzb0 Qz250 Qz34d Qz311 Qze07 Qz1e2.
Import Qze08.
Import alignment.
Import Qze09 Qzdac Qzdab Qz1dd Qz2ef Qz1e3 Qzaf Qz769 Qzda6 Qz191 Qz26 Qz96 Qz2d2 Qz4ae Qz2d0 Qze06 Qz15 Qz377 Qz1d0.
Import SourceSemantics Parameters.
Import Qze0a Qze05.
Import Qz4f7 Qze0c Qzddc Qzdd4 Qz1a0 Qz4f8.
Import Qz258 Qz18e Qzf0c Qzecf Qzf0e Qzdff Qze0d Qzf14 Qzf64 Qzf65 Qzf33 Qzf11 Qzf1f Qzddd Qzf67 Qz257 ProtectedGlobal Qza12 Qza0c Qza0f Qze32.
Import Qzf74 Qzf38 Qzf73 Qzf77 Qz2d4.
Import Qzf78 Qzda3.
Import Qzf76 Qzf75 Qzf57.
Import Qzf7b.
Import Qza0 Qza1.
Import Qzf7f Qz986 Qz490.
Import Qzf7d Qzf69 Qz279 Qz1d1 Qz24e Qzf7a.
Import Qzf80 Qz2da Qzf81 Qzf83 Qz30f Qz489.
Import Qzf85 Qzf9d.
Import Qzf9e Qzfa9.
Import Qzfac Qzfaa.
Import Qzfae.

Import Qz509 Qz795 Qz248 Qz423 Qz459.
Import Qzfb3 Qzfb2 Qzf9c.
Import Qzfb4 Qzfb1.
Import alist.
Import Qzefa Qzef6 Qzf09 Qz958 Qz956 Qz1d0 Qz255 Qz96 Qzef9.
Import Qzfb5 Qz954 Qzefc Qz257 Qz256 Qzfb7 Qzfb9 Qzfb8 Qz1d8.
Import Qzfbb Qzfc1 Qzfe8 Qzfea Qz788 Qz469 Qz468 Qz46c Qzefe Qz957.
(* Caller-side layout at the writer-family calls of a handler run. An extend_memory entry reached
   from any root is inside a call to one of the direct extend_memory callers (cm_roots), whose quote
   paths make the request aligned; scratch_order(cap) holds at every family call site reached from a
   neutral root. *)
Definition em_allow(f:funname):bool:=negb(bool_decide(f=strlit "extend_memory")).
Definition cm_w2(f:funname):bool:=memb f cm_roots.
Example em_mark_table:forallb(fun it=>cm_w2(fst it)||negb(em_allow(fst it))||excludes_site expansion_mark em_allow(fst(snd(snd it))))(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma memb_in f l:memb f l=true ->In f l.
Proof. induction l as[|g l IH];cbn;[discriminate|intros H;apply orb_true_iff in H as[H|H];[apply bool_decide_spec in H;left;exact H|right;exact(IH H)]]. Qed.
Theorem em_site_aligned {F} root(start e:state 64 F):code start=guest_table ->excludes_site expansion_mark em_allow root=true ->
reached root start expand_body e ->aligned_request e.
Proof.
intros C X R;destruct(family_split cm_w2 root start _ _ R)as[A|(body & e0 & Fc & In)].
- exfalso;pose proof(avma_reach expansion_mark em_allow cm_w2 em_mark_table root start _ _ C X A)as M.
assert(Mk:expansion_mark expand_body=true)by reflexivity;congruence.
- destruct Fc as(p & s & f & args & ls & rt & Ap & Wf & Here & Entry & ->).
pose proof(path_code _ _ C _ _(av_reached _ _ _ _ _ Ap))as Cs.
pose proof Entry as(vs & _ & L & _);unfold lookup_code in L;rewrite Cs in L.
destruct(FLOOKUP guest_table f)as[[ps[b sh]]|]eqn:Fn;[|discriminate L].
destruct(_ && _)%bool in L;[injection L as <- _ _|discriminate L].
exact(cm_aligned_request f ps b sh _ e(memb_in f cm_roots Wf)Fn(Cs:code(set_locals ls(dec_clock s))=guest_table)In).
Qed.
End SiteEm.

Module Qzfec.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzd Qzf Qzb Qz2da Qz258 Qz256 Qzfa Qz9f4 Qzd9e Qz3c6 Qz136 Qz96 Qz12c Qzd9f Qzda2 Qz275 Qz2c4 Qz200 Qz206 Qz1d0 Qza0.
Open Scope N_scope.
Import Parameters.
Import Qzd80 Qzd8c Qzdfe Qz1e Qz257 ProtectedGlobal Qz255 Qz1a0 Qz9b Qz1e3.
Import Qze74 Qz361.
Import Qzc4 Qzee8 Qz4d0 Qz4c7 Qz12c Qz96.
Import Qzee9 Qzeeb Qze14 Qz1e2 Qz489 Qz30f Qze0d Qze13 Qz483 Qz2ef Qz160 Qz133 Qz1dd.
Import Qzeec Qz2e8 Qz2d0 Qz200 Qzee7 Qzeb Qz6f Qz487 Qza1.
Import Qzef3 Qzef0.
Import Qz505 Qzf0a Qzf09 PlacedSites Qzfe0 Qzfe1 Qzfe2 Qz4d4 Qz1e8 Qz4d6 Qzef4 Qze04 Qz2da Qz256 Qz258 Qzef2 Qzeed Qzf36 Qz788 Qzb4 Qz190 Qz36b RunInvCont Qzfe3 Qz959 Qzfe5 SiteEm Qzfd7 Qzfd6 Qzfbb Qzfc1 Qzfaa Qzfc9 Qzfd5 Qz248 Qzfb3.
Local Opaque guest_table guestAst evaluate dispatcher.
(* The boundary invariant for the reached-site effect argument over the companion: operand-stack
   placement, the frame-memory companion and the scratch order, preserved by every stack effect. *)
Definition pcomp {F}(ev rec:word 64)(x:state 64 F):=placed_at ev x /\run_comp ev rec x /\scratch_order(w2n rec)(globals x).


















Definition bnd2(f:funname):bool:=stack_effect f||bool_decide(f=strlit "extend_memory")||bool_decide(f=strlit "extend_memory_cost2").
Lemma site_child {F} site f args(x:state 64 F) p ls rt:calls_here site f args ->entry_call x f args p ls rt ->
child_run site x p(set_locals ls(dec_clock x)).
Proof.
intros Here Enter;destruct site;cbn[calls_here]in Here;try contradiction;destruct Here as[-> ->];
first[exact(called_run _ _ _ _ _ _ _ Enter)|exact(bound_run _ _ _ _ _ _ _ _ _ Enter)].
Qed.
Section CompWriters.
Context {F:Type}(root:prog 64)(start:state 64 F)(ev rec:word 64).
Hypothesis M:mapped start.
Hypothesis Fr:frame_record ev.
Hypothesis Brec:w2n rec+104<=w2n ev.
Hypothesis X:excludes_site expansion_mark em_allow root=true.


End CompWriters.
(* The companion boundary invariant at every node reached from a root passing the effect check with
   boundary bnd2, without entering a bnd2 function or a reader. *)
End Qzfec.

Module Qzfed.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzd Qzf Qzb Qz2da Qz258 Qz256 Qzfa Qz9f4 Qzd9e Qz3c6 Qz136 Qz96 Qz12c Qzd9f Qzda2 Qz275 Qz2c4 Qz200 Qz206 Qz1d0 Qza0.
Open Scope N_scope.
Import Parameters.
Import Qzd80 Qzd8c Qzdfe Qz1e Qz257 ProtectedGlobal Qz255 Qz1a0 Qz9b Qz1e3.
Import Qze74 Qz361.
Import Qzc4 Qzee8 Qz4d0 Qz4c7 Qz12c Qz96.
Import Qzee9 Qzeeb Qze14 Qz1e2 Qz489 Qz30f Qze0d Qze13 Qz483 Qz2ef Qz160 Qz133 Qz1dd.
Import Qzeec Qz2e8 Qz2d0 Qz200 Qzee7 Qzeb Qz6f Qz487 Qza1.
Import Qzef3 Qzef0.
Import Qz505 Qzf0a Qzf09 PlacedSites Qzfe0 Qzfe1 Qzfe2 Qz4d4 Qz1e8 Qz4d6 Qzef4 Qze04 Qz2da Qz256 Qz258 Qzef2 Qzeed Qzf36 Qz788 Qzb4 Qz190 Qz36b Qzfec RunInvCont Qzfe3 Qz959 Qzfe5 Qzfd7 Qzfd6 Qzfbb Qzfc1 Qzfaa Qzfc9 Qzfd5 Qz248 Qzfb3.
Import Qzfe8 SiteEm.
Local Opaque guest_table guestAst evaluate dispatcher.
(* Shared heap writers on the effect boundary: a helper whose closure keeps the protected globals
   (ev, cur_cont, frame_mem_ptr, scratch_ptr) keeps the companion boundary invariant as soon as its
   stores miss the protected frame cells (a footprint premise at each call). *)


Definition hk_names:=map strlit["alloc";"memcpy";"u256_to_be32";"heap_release";"to_address_masked";"warm_after_charge";"keccak256";"buffer_read";
"stack_swap_positions";"warm_storage_key";"is_warm_storage_key";"charge_state_gas";"htab_set";"st_be64";"st_be32";"u256_div";"u256_sdiv";
"u256_mod";"u256_smod";"u256_addmod";"u256_mulmod";"log_append";"get_transient_storage";"set_transient_storage";"track_ancestor_access";
"calculate_blob_gas_price";"warm_address";"emit_transfer_log";"get_code";"acct_empty";"set_retdata";"credit_state_gas_refund";"acct_copy";
"modify_state_commit";"rlp_encode_bytes";"rlp_encode_word";"rlp_encode_list_header";"compute_contract_address";"compute_create2_contract_address"].
Definition hk(f:funname):bool:=memb f hk_names.


Definition hcell(ev a:word 64):Prop:=comp_cell ev a \/a=(ev+n2w 16)%w.






Section HeapWriters.
Context {F:Type}(root:prog 64)(start:state 64 F)(ev rec:word 64).
Hypothesis M:mapped start.
Hypothesis Fr:frame_record ev.
Hypothesis Brec:w2n rec+104<=w2n ev.
Hypothesis X:excludes_site expansion_mark em_allow root=true.
Hypothesis HeapRes:forall site f args(x:state 64 F) p ls rt,hk f=true ->calls_here site f args ->reached root start site x ->
pcomp ev rec x ->entry_call x f args p ls rt ->forall a,hcell ev a ->table_writes_separate p(set_locals ls(dec_clock x))a.




End HeapWriters.
End Qzfed.

Module Qzfee.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzd Qzf Qzb Qz2da Qz258 Qz256 Qzfa Qz9f4 Qzd9e Qz3c6 Qz136 Qz96 Qz12c Qzd9f Qzda2 Qz275 Qz2c4 Qz200 Qz206 Qz1d0 Qza0.
Open Scope N_scope.
Import Parameters.
Import Qzd80 Qzd8c Qzdfe Qz1e Qz257 ProtectedGlobal Qz255 Qz1a0 Qz9b Qz1e3.
Import Qze74 Qz361.
Import Qzc4 Qzee8 Qz4d0 Qz4c7 Qz12c Qz96.
Import Qzee9 Qzeeb Qze14 Qz1e2 Qz489 Qz30f Qze0d Qze13 Qz483 Qz2ef Qz160 Qz133 Qz1dd.
Import Qzeec Qz2e8 Qz2d0 Qz200 Qzee7 Qzeb Qz6f Qz487 Qza1.
Import Qzef3 Qzef0.
Import Qz505 Qzf0a Qzf09 PlacedSites Qzfe0 Qzfe1 Qzfe2 Qz4d4 Qz1e8 Qz4d6 Qzef4 Qze04 Qz2da Qz256 Qz258 Qzef2 Qzeed Qzf36 Qz788 Qzb4 Qz190 Qz36b Qzfec RunInvCont Qzfe3 Qz959 Qzfe5 Qzfd7 Qzfd6 Qzfbb Qzfc1 Qzfaa Qzfc9 Qzfd5 Qz248 Qzfb3.
Import Qzfe8 SiteEm Qzfed.
Local Opaque guest_table guestAst evaluate dispatcher.
(* The boundary invariant without the scratch pointer: operand-stack cells and frame_mem_ptr, the
   memory companion and the active frame. The scratch order is not carried across boundary calls
   (account readers move scratch_ptr through framed scratch use); it is re-established at each
   boundary call site from the reached scratch order, which restores the full placement there. *)
Definition stack_core {F}(x:state 64 F)(ev:word 64):=exists base sp cap fp,
gas_cell x ev 8=panSem.Word base /\gas_cell x ev 16=panSem.Word sp /\gas_cell x ev 232=panSem.Word cap /\
w2n sp<=w2n cap /\0<w2n cap<=1024 /\scratchStart<=w2n base /\w2n base+32*w2n cap<=w2n ev /\
FLOOKUP(globals x)(strlit "frame_mem_ptr")=Some(ValWord fp) /\scratchStart<=w2n fp.
Definition pcore {F}(ev rec:word 64)(x:state 64 F):=active_child x ev /\run_comp ev rec x /\stack_core x ev.










Definition acc_names:=map strlit["get_account";"get_storage";"ext_code_of";"is_account_alive";"account_deployable";"increment_nonce";
"calculate_delegation_cost";"get_account_optional";"get_storage_original";"set_storage";"move_ether";"account_has_storage"].




Definition hk4(f:funname):bool:=hk f||memb f acc_names.




Definition bnd4(f:funname):bool:=bnd2 f||hk4 f.
Section CoreWriters.
Context {F:Type}(root:prog 64)(start:state 64 F)(ev rec:word 64).
Hypothesis M:mapped start.
Hypothesis Fr:frame_record ev.
Hypothesis Brec:w2n rec+104<=w2n ev.
Hypothesis X:excludes_site expansion_mark em_allow root=true.
Hypothesis SO:forall site f args(x:state 64 F),bnd4 f=true ->calls_here site f args ->reached root start site x ->scratch_order(w2n rec)(globals x).
Hypothesis HeapRes4:forall site f args(x:state 64 F) p ls rt,hk4 f=true ->calls_here site f args ->reached root start site x ->
pcore ev rec x ->entry_call x f args p ls rt ->forall a,hcell ev a ->table_writes_separate p(set_locals ls(dec_clock x))a.




End CoreWriters.
End Qzfee.

Module Qzfef.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzd Qzf Qzb Qz2da Qz258 Qz256 Qzfa Qz9f4 Qzd9e Qz3c6 Qz136 Qz96 Qz12c Qzd9f Qzda2 Qz275 Qz2c4 Qz200 Qz206 Qz1d0 Qza0.
Open Scope N_scope.
Import Parameters.
Import Qzd80 Qzd8c Qzdfe Qz1e Qz257 ProtectedGlobal Qz255 Qz1a0 Qz9b Qz1e3.
Import Qze74 Qz361.
Import Qzc4 Qz1e8 Qz4d6 Qzee8 Qz4d0 Qz4c7 Qz12c Qz96.
Import Qzee9 Qzeeb Qze14 Qz1e2 Qz489 Qz30f Qze0d Qze13 Qz483 Qz2ef Qz160 Qz133 Qz1dd.
Import Qzeec Qzeed Qz2e8 Qz2d0 Qz200 Qzee7 Qzeb Qz6f Qz487 Qza1.
Import Qzef3 Qzef4 Qzef0 Qzef2.
Import Qz505 Qzf0a Qzf09.
Import PlacedSites HandlerFam3 Qzfe8 SiteEm Qze04 Qz2da Qz248.
Local Opaque guest_table guestAst evaluate dispatcher.
(* A stack_push call reached from a handler root without entering the companion families is also
   reached without entering a stack effect or an arithmetic reader: no stack_push call lies inside a
   stack-effect closure (vm) or inside a reader (readers never call stack_push). So the operand-stack
   placement of placed_at_sites holds there. *)












Definition ROj(j:nat)(p:prog 64):bool:=arithmetic_read_only(arithmetic_reader j)p.
Lemma reader_entry {F}(i:nat) f(s:state 64 F) args body ls rt:code s=guest_table ->entry_call s f args body ls rt ->
arithmetic_reader(S i)f=true ->ROj i body=true.
Proof.
intros C(vs & _ & L & _)Q;cbn[arithmetic_reader]in Q.
destruct(FLOOKUP guest_table f)as[[args0[b rt0]]|]eqn:D in Q;[|discriminate Q].
unfold lookup_code in L;rewrite C,D in L;destruct(_ && _)%bool in L;[injection L as <- _ _|discriminate L];exact Q.
Qed.






(* SiteSp's stack part at a handler stack_push call. *)
End Qzfef.

Module Qzff0.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzd Qzf Qzb Qz2da Qz258 Qz256 Qzfa Qz9f4 Qzd9e Qz3c6 Qz136 Qz96 Qz12c Qzd9f Qzda2 Qz275 Qz2c4 Qz200 Qz206 Qz1d0 Qza0.
Open Scope N_scope.
Import Parameters.
Import Qze04 Qzd80 Qzd8c Qzdfe Qz1e Qz257 ProtectedGlobal Qz255 Qz1a0 Qz9b Qz1e3.
Import Qza1 Qza2 Qz489 Qz488 Qz487 Qz483 Qze0d Qze13 Qz30f Qz2ef Qz1dd.
Import Qzeea Qz1e2 Qzfa.
Import Qzeeb Qze14 Qz785 Qz5cd Qzbf Qz505 Qzf09 Qzf0a.
(* The reached-site effect argument with an extra class of leaves (e.g. store leaves) whose
   preservation of the invariant at reached nodes is supplied by the caller. *)
Definition checked2(SLp:prog 64->bool)(allow:funname->bool):=invariant_check(fun q=>RO q||SLp q)(writes_or_reads allow).
Fixpoint effect_function2(SLp:prog 64->bool)(boundary:funname->bool)(fuel:nat)(f:funname):bool:=
if boundary f then true else match fuel with O=>false|S n=>
match FLOOKUP guest_table f with Some(_,(body,_))=>checked2 SLp(effect_function2 SLp boundary n)body|None=>false end end.
Local Opaque arithmetic_reader guest_table guestAst evaluate.
Section effect_sites2.
Context {F:Type}(root:prog 64)(start:state 64 F)(P:state 64 F->Prop).
Variable transfer:forall x y,memory_globals y=memory_globals x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y.
Variable boundary:funname->bool.
Hypothesis writers:forall site f args,boundary f=true ->calls_here site f args ->preserves_invocation root start P site f args.
Hypothesis M:mapped start.
Variable SLp:prog 64->bool.
Hypothesis SLP:forall p,SLp p=true ->preserves_phrase root start P p.
Hypothesis SLnc:forall p(s:state 64 F) q u,SLp p=true ->~child_run p s q u.
Lemma lift_leaf2 p:RO p||SLp p=true ->preserves_phrase root start(Lift start P)p.
Proof using Type*.
intros Lf x r t At L E Flow;apply orb_true_iff in Lf as[Ro|Sl].
- apply(lift_same start P x t);[exact(arithmetic_read_only_sound _(arithmetic_reader_sound 5)p Ro x t r(path_code _ _(proj1 M)_ _ At)E)|exact L].
- pose proof(path_mapped _ _ _ _ M At)as Mx.
assert(Px:P x)by(apply(lift_get start P transfer);[rewrite(proj2 Mx),(proj2 M);reflexivity|exact(reached_byte_order _ _ _ _ At)|exact L]).
pose proof(SLP p Sl x r t At Px E Flow)as Pt.
exists t;split;[exact Pt|];pose proof(mapped_preserved _ _ _ _ E Mx)as Mt.
split;[rewrite(proj2 Mt),(proj2 M);reflexivity|split;[rewrite(proj1(proj2(proj2(evaluate_invariants _ _ _ _ E))));exact(reached_byte_order _ _ _ _ At)|reflexivity]].
Qed.
Lemma inv2 n:forall site f args,writes_or_reads(effect_function2 SLp boundary n)f=true ->calls_here site f args ->
preserves_invocation root start(Lift start P)site f args.
Proof using Type*.
induction n as[|m IH];intros site f args Allowed Here x b ls rt r t At L Enter E Flow;pose proof(path_mapped _ _ _ _ M At)as Mx;
apply orb_true_iff in Allowed as[Read|Write].
1,3:destruct Enter as(vs & A & Look & _);rewrite(proj1 Mx)in Look;
apply(lift_same start P x t);[exact(arithmetic_reader_sound 5 f Read vs b ls rt Look(set_locals ls(dec_clock x))t r(proj1 Mx)E)|exact L].
all:destruct(boundary f)eqn:Bf.
1,3:assert(Px:P x)by(apply(lift_get start P transfer);[rewrite(proj2 Mx),(proj2 M);reflexivity|exact(reached_byte_order _ _ _ _ At)|exact L]);
pose proof(writers site f args Bf Here x b ls rt r t At Px Enter E Flow)as Pt;
exists t;split;[exact Pt|];pose proof(mapped_preserved _ _ _ _ E(Mx:mapped(set_locals ls(dec_clock x))))as Mt;
split;[rewrite(proj2 Mt),(proj2 M);reflexivity|split;[rewrite(proj1(proj2(proj2(evaluate_invariants _ _ _ _ E))));exact(reached_byte_order _ _ _ _ At)|reflexivity]].
- cbn[effect_function2]in Write;rewrite Bf in Write;discriminate Write.
- cbn[effect_function2]in Write;rewrite Bf in Write.
destruct(FLOOKUP guest_table f)as[[params[body sh]]|]eqn:Fn in Write;[|discriminate Write].
pose proof Enter as(vs & _ & Lk & _);pose proof(mapped_body _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Lk)as ->.
assert(Inside:reached root start body(set_locals ls(dec_clock x))).
{ eapply reached_child;[exact At|];destruct site;cbn[calls_here]in Here;try contradiction;destruct Here as[-> ->];
first[exact(called_run _ _ _ _ _ _ _ Enter)|exact(bound_run _ _ _ _ _ _ _ _ _ Enter)]. }
refine(invariant_check_sound root start(Lift start P)(lift_same start P)_ _ lift_leaf2 IH body Write _ r t Inside(lift_same start P x _ eq_refl L)E _).
destruct r as[[| | | |v|tag ex|evt]|];exact Flow || contradiction.
Qed.
Lemma lift_phrase2 n p:checked2 SLp(effect_function2 SLp boundary n)p=true ->preserves_phrase root start(Lift start P)p.
Proof using Type*. intro Check;exact(invariant_check_sound root start(Lift start P)(lift_same start P)_ _ lift_leaf2(inv2 n)p Check). Qed.
Definition ck2(n:nat)(q:prog 64):=checked2 SLp(effect_function2 SLp boundary n)q=true \/RO q=true.
Lemma ck_step2 n p(s:state 64 F) q u:checked2 SLp(effect_function2 SLp boundary n)p=true ->RO p=false ->SLp p=false ->child_run p s q u ->
~enters_family(eff_B boundary)p s q u ->reached root start p s ->Lift start P s ->(exists m,ck2 m q) /\Lift start P u.
Proof using Type*.
intros Ck Ro Sl Edge NE At L;pose proof Ck as Ck0.
pose proof(path_mapped _ _ _ _ M At)as Ms.
unfold checked2 in Ck;destruct Edge;cbn[invariant_check]in Ck;rewrite Ro,Sl in Ck;cbn[orb]in Ck;repeat rewrite andb_true_iff in Ck.
- split;[exists n;left;exact Ck|exact(lift_same start P _ _ eq_refl L)].
- split;[exists n;left;tauto|exact L].
- split;[exists n;left;tauto|].
lazymatch type of H with evaluate(?a,_)=_=>exact(lift_phrase2 n a(proj1 Ck)s None u(reached_child _ _ _ _ _ _ At(seq_left_run _ _ _))L H Logic.I)end.
- split;[exists n;left;destruct(negb _);tauto|exact L].
- destruct kind as[[dst[h|]]|];cbv beta iota in Ck;(lazymatch type of Ck with false=true=>discriminate Ck |_=>idtac end);apply andb_true_iff in Ck as(_ & Wo).
unfold writes_or_reads in Wo;apply orb_true_iff in Wo as[Rd|Wr].
{ exfalso;apply NE;apply(no_enter_call boundary(Some(dst,None))f args s body ls rt);[unfold eff_B;rewrite Rd;apply orb_true_r|exact H|exact Logic.I]. }
destruct(boundary f)eqn:Bf.
{ exfalso;apply NE;apply(no_enter_call boundary(Some(dst,None))f args s body ls rt);[unfold eff_B;rewrite Bf;reflexivity|exact H|exact Logic.I]. }
destruct n as[|m];cbn[effect_function2]in Wr;rewrite Bf in Wr;cbv beta iota in Wr;[discriminate Wr|].
destruct(FLOOKUP guest_table f)as[[ps[bd sh]]|]eqn:Fn in Wr;[|discriminate Wr].
pose proof H as(vs & _ & Lk & _);pose proof(mapped_body _ _ _ _ _ _ _ _ _(proj1 Ms)Fn Lk)as ->.
split;[exists m;left;exact Wr|exact(lift_same start P _ _ eq_refl L)].
- destruct(classic(body=q))as[->|N];[split;[exists n;left;tauto|exact(lift_same start P _ _ eq_refl L)]|].
destruct Ck as(Wo & _);unfold writes_or_reads in Wo;apply orb_true_iff in Wo as[Rd|Wr].
{ exfalso;apply NE;apply(no_enter_bound boundary key sh f args q s body ls rt);[unfold eff_B;rewrite Rd;apply orb_true_r|exact H|exact N]. }
destruct(boundary f)eqn:Bf.
{ exfalso;apply NE;apply(no_enter_bound boundary key sh f args q s body ls rt);[unfold eff_B;rewrite Bf;reflexivity|exact H|exact N]. }
destruct n as[|m];cbn[effect_function2]in Wr;rewrite Bf in Wr;cbv beta iota in Wr;[discriminate Wr|].
destruct(FLOOKUP guest_table f)as[[ps[bd sh']]|]eqn:Fn in Wr;[|discriminate Wr].
pose proof H as(vs & _ & Lk & _);pose proof(mapped_body _ _ _ _ _ _ _ _ _(proj1 Ms)Fn Lk)as ->.
split;[exists m;left;exact Wr|exact(lift_same start P _ _ eq_refl L)].
- split;[exists n;left;tauto|exact(lift_same start P _ _ eq_refl L)].
- split;[exists n;left;exact Ck0|].
pose proof(byte_flow_sound p(proj1 Ck)_ _ _ H2)as Ord.
destruct H3 as[-> | ->];[|contradiction Ord].
exact(lift_phrase2 n p(proj2 Ck)(dec_clock s)None u(reached_child _ _ _ _ _ _ At(while_body_run _ _ _ _ H H0 H1))(lift_same start P _ _ eq_refl L)H2 Logic.I).
- discriminate Ck.
- split;[exists n;left;tauto|].
exact(lift_same start P u _ eq_refl(inv2 n(DecCall key sh f args q)f args(proj1 Ck)(conj eq_refl eq_refl)s body ls rt _ u At L H H0 Logic.I)).
Qed.
Theorem effect_sites2 q(x:state 64 F):(exists n,ck2 n root) ->P start ->reached_av(eff_B boundary)root start q x ->
Lift start P x /\exists n,ck2 n q.
Proof using Type*.
intros Ck0 Ps R;induction R as[|p s q u R IH Edge NE].
- split;[exact(lift_start start P Ps)|exact Ck0].
- destruct IH as(L & n & Ck).
pose proof(av_reached _ _ _ _ _ R)as At;pose proof(path_code _ _(proj1 M)_ _ At)as C.
destruct(RO p)eqn:Ro.
+ destruct(ro_step root start P transfer boundary writers M p s q u Ro Edge NE C L)as(Rq & Lu);split;[exact Lu|exists n;right;exact Rq].
+ destruct Ck as[Ck|Ck];[|congruence].
destruct(SLp p)eqn:Sl;[exfalso;exact(SLnc p s q u Sl Edge)|].
destruct(ck_step2 n p s q u Ck Ro Sl Edge NE At L)as(Cq & Lu);split;[exact Lu|exact Cq].
Qed.
Corollary effect_sites2_P q(x:state 64 F):(exists n,ck2 n root) ->P start ->reached_av(eff_B boundary)root start q x ->P x.
Proof using Type*.
intros Ck0 Ps R;pose proof(av_reached _ _ _ _ _ R)as At;pose proof(path_mapped _ _ _ _ M At)as Mx.
apply(lift_get start P transfer);[rewrite(proj2 Mx),(proj2 M);reflexivity|exact(reached_byte_order _ _ _ _ At)|exact(proj1(effect_sites2 q x Ck0 Ps R))].
Qed.
End effect_sites2.
End Qzff0.

Module CoreSites2.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzd Qzf Qzb Qz2da Qz258 Qz256 Qzfa Qz9f4 Qzd9e Qz3c6 Qz136 Qz96 Qz12c Qzd9f Qzda2 Qz275 Qz2c4 Qz200 Qz206 Qz1d0 Qza0.
Open Scope N_scope.
Import Parameters.
Import Qzd80 Qzd8c Qzdfe Qz1e ProtectedGlobal Qz255 Qz1a0 Qz9b Qz1e3.
Import Qze74 Qz361.
Import Qzc4 Qzee8 Qz4d0 Qz4c7 Qz12c Qz96.
Import Qzee9 Qzeeb Qze14 Qz1e2 Qz489 Qz30f Qze0d Qze13 Qz483 Qz2ef Qz160 Qz133 Qz1dd.
Import Qzeec Qz2e8 Qz2d0 Qz200 Qzee7 Qzeb Qz6f Qz487 Qza1.
Import Qzef3 Qzef0.
Import Qz505 Qzfe0 Qzfe2 Qz4d4 Qz1e8 Qz4d6 Qzef4 Qze04 Qz2da Qz256 Qz258 Qzef2 Qzeed Qzf36 Qz788 Qzb4 Qz190 Qz36b Qzfec RunInvCont Qzfe3 Qz959 Qzfe5 Qzfd7 Qzfd6 Qzfbb Qzfc1 Qzfaa Qzfd5 Qzfb3.
Import Qzfe8 SiteEm Qzfed Qzfee Qzfea Qz469 Qz468 Qz46c Qzefe Qz248 Qz957 Qzfef PlacedSites Qzf0a Qz958 HandlerFam3 Qzf09 Qzff0 Qzfc9 Qz257 Qzfe1.
Import alignment.
Local Opaque guest_table guestAst evaluate dispatcher.
(* Direct-store handler roots: the effect check accepts store leaves and assignments to
   non-protected globals, whose preservation of pcore reduces to the store footprint at the reached
   store (StoreRes, the raw-store residual over the whole reach). *)
Definition SL(p:prog 64):bool:=match p with panLang.Store _ _|StoreByte _ _=>true |Assign Global k _=>negb(pkey k) |_=>false end.






Section CoreSites2.
Context {F:Type}(root:prog 64)(start:state 64 F)(ev rec:word 64).
Hypothesis M:mapped start.
Hypothesis StoreRes:forall de dv(s:state 64 F) dst v,reached root start(panLang.Store de dv)s ->pcore ev rec s ->
eval s de=Some(ValWord dst) ->eval s dv=Some v ->forall a,hcell ev a ->misses_words a dst(flatten v).
Hypothesis ByteRes:forall de dv(s:state 64 F) dst,reached root start(StoreByte de dv)s ->pcore ev rec s ->
eval s de=Some(ValWord dst) ->forall a,hcell ev a ->a<>byte_align dst.


Hypothesis Fr:frame_record ev.
Hypothesis Brec:w2n rec+104<=w2n ev.
Hypothesis X:excludes_site expansion_mark em_allow root=true.
Hypothesis SO:forall site f args(x:state 64 F),bnd4 f=true ->calls_here site f args ->reached root start site x ->scratch_order(w2n rec)(globals x).
Hypothesis HeapRes4:forall site f args(x:state 64 F) p ls rt,hk4 f=true ->calls_here site f args ->reached root start site x ->
pcore ev rec x ->entry_call x f args p ls rt ->forall a,hcell ev a ->table_writes_separate p(set_locals ls(dec_clock x))a.


End CoreSites2.
End CoreSites2.

Module CoreSites3.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzd Qzf Qzb Qz2da Qz258 Qz256 Qzfa Qz9f4 Qzd9e Qz3c6 Qz136 Qz96 Qz12c Qzd9f Qzda2 Qz275 Qz2c4 Qz200 Qz206 Qz1d0 Qza0.
Open Scope N_scope.
Import Parameters.
Import Qzd80 Qzd8c Qzdfe Qz1e ProtectedGlobal Qz255 Qz1a0 Qz9b Qz1e3.
Import Qze74 Qz361.
Import Qzc4 Qzee8 Qz4d0 Qz4c7 Qz12c Qz96.
Import Qzee9 Qzeeb Qze14 Qz1e2 Qz489 Qz30f Qze0d Qze13 Qz483 Qz2ef Qz160 Qz133 Qz1dd.
Import Qzeec Qz2e8 Qz2d0 Qz200 Qzee7 Qzeb Qz6f Qz487 Qza1.
Import Qzef3 Qzef0.
Import Qz505 Qzfe0 Qzfe2 Qz4d4 Qz1e8 Qz4d6 Qzef4 Qze04 Qz2da Qz256 Qz258 Qzef2 Qzeed Qzf36 Qz788 Qzb4 Qz190 Qz36b Qzfec RunInvCont Qzfe3 Qz959 Qzfe5 Qzfd7 Qzfd6 Qzfbb Qzfc1 Qzfaa Qzfd5 Qzfb3.
Import Qzfe8 SiteEm Qzfed Qzfee Qzfea Qz469 Qz468 Qz46c Qzefe Qz248 Qz957 Qzfef PlacedSites Qzf0a Qz958 HandlerFam3 Qzf09 Qzff0 Qzfc9 Qz257 Qzfe1 CoreSites2 Qzfb5 Qzfdc Qzef6 Qzefa Qzef9 Qz956.
Import alignment.
Import lemmas.
Local Opaque guest_table guestAst evaluate dispatcher.
(* Direct-store handler roots with the ev+k stores checked syntactically: an ev+k store is a leaf only
   when its word range misses the protected cells ev+8..ev+48 and ev+232; raw stores (no syntactic
   ev offset) and byte stores keep their disjointness as explicit residuals. *)








Lemma hcell_offsets(ev a:word 64):hcell ev a ->exists j,a=(ev+n2w j)%w /\(j=8 \/j=16 \/j=24 \/j=32 \/j=40 \/j=232).
Proof.
intros[[->|[->|[->|[-> | ->]]]]| ->];[exists 8|exists 24|exists 32|exists 40|exists 232|exists 16];split;try reflexivity;tauto.
Qed.
Lemma hwords_miss(ev:word 64) j k ws:frame_record ev ->(j=8 \/j=16 \/j=24 \/j=32 \/j=40 \/j=232) ->
(k+8*N.of_nat(length ws)<=8 \/(48<=k /\k+8*N.of_nat(length ws)<=232) \/(240<=k /\k+8*N.of_nat(length ws)<=280)) ->
misses_words(ev+n2w j)%w(ev+n2w k)%w ws.
Proof.
intros R J;destruct(frame_record_room ev R)as(Hi & Lo);change scratchEnd with 2965299200 in Hi.
revert k;induction ws as[|w ws IH];intros k Fit;[exact I|].
cbn [misses_words length]in *;split.
- intro Eq;apply(f_equal w2n)in Eq;rewrite !frame_slot_offset in Eq by(change(dimword 64)with 18446744073709551616;lia);lia.
- assert(Step:(ev+n2w k+byte.bytes_in_word)%w=(ev+n2w(k+8))%w).
{ change(byte.bytes_in_word:word 64)with(n2w 8:word 64);rewrite <-WORD_ADD_ASSOC,word_add_n2w;reflexivity. }
rewrite Step;apply IH;lia.
Qed.


Section CoreSites3.
Context {F:Type}(root:prog 64)(start:state 64 F)(ev rec:word 64).
Hypothesis M:mapped start.
Hypothesis Dr:decls_good size_good root=true.
Hypothesis Dd:decls_good dest_good root=true.
Hypothesis Gs:good_locals size_good start.
Hypothesis Gd:good_locals dest_good start.
Hypothesis Es:empty_shaped start.
Hypothesis Fr:frame_record ev.
Hypothesis RawRes:forall de dv(s:state 64 F) dst v,reached root start(panLang.Store de dv)s ->ev_offset de=None ->pcore ev rec s ->
eval s de=Some(ValWord dst) ->eval s dv=Some v ->forall a,hcell ev a ->misses_words a dst(flatten v).
Hypothesis ByteRes:forall de dv(s:state 64 F) dst,reached root start(StoreByte de dv)s ->pcore ev rec s ->
eval s de=Some(ValWord dst) ->forall a,hcell ev a ->a<>byte_align dst.


Hypothesis Brec:w2n rec+104<=w2n ev.
Hypothesis X:excludes_site expansion_mark em_allow root=true.
Hypothesis SO:forall site f args(x:state 64 F),bnd4 f=true ->calls_here site f args ->reached root start site x ->scratch_order(w2n rec)(globals x).
Hypothesis HeapRes4:forall site f args(x:state 64 F) p ls rt,hk4 f=true ->calls_here site f args ->reached root start site x ->
pcore ev rec x ->entry_call x f args p ls rt ->forall a,hcell ev a ->table_writes_separate p(set_locals ls(dec_clock x))a.


End CoreSites3.
End CoreSites3.

Module Qzff3.
Import Base Classical.
Import finite_map alist.
Import list.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qzf Qzd Qz1dd Qz1d0 Qz15 Qz248 Qz9af Qz7b0 Qz342.
Import words.
Import Qz7d2 Qz7b4 Qz5d5.
Import Qz348 Qz2be Qz9b0 Qz342.
Definition message_alloc_head (p:prog 64):=match p with
| Seq Skip (DecCall k _ f [Const n] _) => bool_decide(k=strlit "out") && bool_decide(f=strlit "alloc") && bool_decide(n=n2w 96)
| _ => false end.
Definition before_block_output:=outside_names(map strlit
["process_message_call";"process_checked_system_transaction";"process_general_purpose_requests";
"process_transaction";"process_unchecked_system_transaction";"process_withdrawals"]).
Example block_output_dominates_messages:
forallb(cut_entry alloc_output_mark message_alloc_head before_block_output)(functions guestAst)=true /\
before_cut alloc_output_mark message_alloc_head before_block_output Qz15.entry_call=true /\
before_cut alloc_output_mark message_alloc_head before_block_output message_wrapper=false /\
guest_sites alloc_output_mark Qz15.entry_call=[output_init] /\
forallb(excluded_entry message_alloc_head Qz5d5.writer_family)(functions guestAst)=true /\
output_tail_floor_check output_tail=true /\message_alloc_head message_wrapper=true.
Proof. vm_compute;repeat split;reflexivity. Qed.

Import Parameters.
Import Qz7cd Qz7ca Qz33b Qz25e Qzc96 Qzaf Qz9b Qz1e Qz257 Qz5d4 Qz5d6 Qz1db Qz248 Qz30f Qza14 Qz2ef Qz509 Qz30c Qz459.
Open Scope N_scope.
Definition outside_block_callers:=outside_names(map strlit
["main";"attempt_l1";"attempt_l2";"attempt_l3";"attempt_l4";"attempt_l5";"attempt_l6";"attempt_l7";
"verify_stateless_new_payload";"run_attempt";"execute_block"]).
Example block_output_name_checked:
forallb(Qz257.entry_ok (strlit "bo") outside_block_callers)(functions guestAst)=true /\
keeps_key(strlit "bo")outside_block_callers output_tail=true /\
excludes_site message_alloc_head Qz5d5.writer_family allocate_output=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Definition clear_family f:=bool_decide(f=strlit "memzero") || bool_decide(f=strlit "trap_with").
Example clear_excludes_message:
forallb(excluded_entry message_alloc_head clear_family)(functions guestAst)=true /\
excludes_site message_alloc_head clear_family clear_output=true.
Proof. vm_compute;split;reflexivity. Qed.

Theorem block_record_at_observer {F} mark site (start en:state 64 F) lower :
(forallb(cut_entry alloc_output_mark mark before_block_output)(functions guestAst)=true /\
before_cut alloc_output_mark mark before_block_output Qz15.entry_call=true /\
before_cut alloc_output_mark mark before_block_output site=false /\
forallb(excluded_entry mark Qz5d5.writer_family)(functions guestAst)=true /\
excludes_site mark Qz5d5.writer_family allocate_output=true /\
forallb(excluded_entry mark clear_family)(functions guestAst)=true /\excludes_site mark clear_family clear_output=true /\
mark output_init=false /\mark(Seq clear_output output_tail)=false /\mark site=true) ->
mapped start -> base_addr start=n2w sourceBase ->
unpaired_releases_from Qz15.entry_call start lower ->
saved_pair_words Qz15.entry_call start lower ->
reached Qz15.entry_call start site en -> lower<=clock en ->
exists bo hp,FLOOKUP(globals en)(strlit "bo")=Some(ValWord bo) /\
FLOOKUP(globals en)(strlit "heap_ptr")=Some(ValWord hp) /\ w2n bo+88<=w2n hp<=w2n heap_limit.
Proof.
intros(Closed & Root & Bad & Writers & Xa & T & Ex & NoInit & NoClear & Mark) M Base Prior Saved Visit Time.
destruct block_output_dominates_messages as(_ & _ & _ & Only & _ & Checked & _).
destruct(reached_cut _ _ _ Closed _ _ _ _ (proj1 M) Root Bad Visit)as(q & s & K & At & Path).
pose proof(reached_selected _ _ _ _ _ (proj1 M) At K)as Member.
rewrite Only in Member;destruct Member as[<-|[]].
assert(Ms:mapped s)by(exact(path_mapped _ _ _ _ M At)).
assert(A:guest_arenas s).
{ eapply(paired_source_arena alloc_output_mark start s output_init lower);try eassumption;try reflexivity;
try solve[intros;reflexivity|vm_compute;reflexivity|pose proof(path_clock_bound _ _ _ _ Path);lia]. }
destruct A as(bo & fp & sp & Ps & Os).
destruct block_output_name_checked as(Gtable & Gtail & _).
change(reached(Seq allocate_output(Seq clear_output output_tail))s site en)in Path.
change(mark(Seq allocate_output(Seq clear_output output_tail))=false)in NoInit.
destruct(reach_first _ _ _ _ Path)as[(E & _)|(p & a & Edge & R)];[subst site;congruence|];inversion Edge;subst.
{ pose proof(excluded_reach _ _ Writers _ _ _ _ (proj1 Ms) Xa R)as X;congruence. }
destruct(reach_first _ _ _ _ R)as[(E & _)|(p & t & Edge2 & Tail)];[subst site;congruence|];inversion Edge2;subst.
{ pose proof(excluded_reach _ _ T _ _ _ _ (child_code _ _ _ _ (proj1 Ms) Edge) Ex Tail)as X;congruence. }
match goal with Run:evaluate(allocate_output,_)=(None,_) |- _ =>
destruct(allocated_block_frontier _ _ _ _ _ Ms Ps Os Run)as(B & Pa & Oa & Space) end.
match goal with Run:evaluate(clear_output,_)=(None,_) |- _ =>
pose proof(clearing_block_globals _ _ bo (child_code _ _ _ _ (proj1 Ms) Edge) B
(proj1(proj2(proj2(proj2(proj2(proj2 Os)))))) ltac:(pose proof(w2n_lt(heap_next bo (n2w 88)));lia) Run)as G end.
pose proof(child_code _ _ _ _ (child_code _ _ _ _ (proj1 Ms) Edge) Edge2)as Ct.
assert(Floor:pointer_property(above_floor(w2n bo+88))t).
{ exists(heap_next bo(n2w 88));split;[rewrite G;exact(proj1 Pa)|exact(conj Space (proj1(proj2 Oa)))]. }
destruct(observed_output_floor _ _ _ _ _ _ Writers Ct Checked Floor Tail Mark)as(hp & Heap & Lo).
exists bo,hp;split;[|exact(conj Heap Lo)].
rewrite(proj2(reached_keeps_key _ _ Gtable _ _ _ _ Ct Gtail Tail)),G;exact B.
Qed.

Theorem block_record_before_message {F} (start en:state 64 F) lower :
mapped start -> base_addr start=n2w sourceBase ->
unpaired_releases_from Qz15.entry_call start lower ->
saved_pair_words Qz15.entry_call start lower ->
reached Qz15.entry_call start message_wrapper en -> lower<=clock en ->
exists bo hp,FLOOKUP(globals en)(strlit "bo")=Some(ValWord bo) /\
FLOOKUP(globals en)(strlit "heap_ptr")=Some(ValWord hp) /\ w2n bo+88<=w2n hp<=w2n heap_limit.
Proof.
apply(block_record_at_observer message_alloc_head message_wrapper start en lower).
destruct block_output_dominates_messages as(A & B & D & _ & F0 & _ & Hit).
destruct clear_excludes_message as(G & H);destruct block_output_name_checked as(_ & _ & X).
repeat split;assumption || reflexivity.
Qed.
End Qzff3.

Module Qzff4.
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
Import Qzd Qzf Qz1d0 Qz1dd Qz30f Qz341 Qz9af Qz46a Qz248 Qz310 Qz858 Qzd24 Qzaff Qz9f8 Qz1a0 Qz15 Qz96 Qz1e3 Qz1e Qz34b Qz348 Qzb Qzd5 Qz3c6 Qz7d6.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation deploy:=(function_body guestFn_account_deployable).
Import Qz9b Qzd25 Qz377 Qzd28 Qz98a Qz7ca Qz7ad Qz98c Qz993 Qz7d9 Qz85d.
Definition decoder_header(p:prog 64):=match p with
|Dec _ _ _ (Dec _ _ _ (Seq (Call (Some(_,Some(_,(_,Call _ f [Const n])))) g _) _))=>
bool_decide(f=strlit "mpt_fail") && bool_decide(n=n2w 20) && bool_decide(g=strlit "rlp_decode_fully")
|_=>false end.
Definition decoder_name f:=bool_decide(f=strlit "decode_account_from_leaf").
Example checked_decoder_header:
forallb(declaration_origin decoder_header decoder_name)(functions guestAst)=true /\
forallb(excluded_entry(disallowed_parent decoder_header(fun _=>false))(fun _=>true))(functions guestAst)=true /\decoder_header decoder_body=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
End Qzff4.

Module Qzff5.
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
Import Qzd Qzf Qz1a0 Qz9b Qz428 Qz2c1 Qz1e.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz8a3 Qz258 Qz11.
Import list.
Import Qz8a4 Qz1d0 Qz257 Qz45d Qz248 Qz5d7 Qz5d5 Qz30a Qz30b Qz309 Qz432 Qz306 Qz1ee Qz30f Qz1e2 ProtectedGlobal Qz255 Qz1d1 Qzc7.
Import extra.
Import Parameters.
Import Qz8a5 Qz45c Qz45a Qzed Qzaf Qz45b Qz459 Qz15 Qz11 Qz14 Qz1e2.
Import Qz8a6 Qz9f8 Qz7ce Qz348 Qz7d2 Qz5d4 Qz5d6 Qz1dd.
Import Qzaff Qz45e Qz633 Qz5ef Qz1e3.
Theorem wrapper_sponge_region {F}(start wrapper:state 64 F)base:
mapped start ->base_addr start=n2w sourceBase ->reached Qz15.entry_call start message_wrapper wrapper ->
heap_ptr_at wrapper base ->
w2n sponge_frontier<=w2n base /\forall p st,reached message_wrapper wrapper p st ->
keccak_scratch_layout st sponge_state_address sponge_pad_address sponge_frontier.
Proof.
intros M Base Path Hp.
destruct(reach_first _ _ _ _ Path) as[(Bad & _)|(q & t & Edge & Tail)];[discriminate Bad|].
inversion Edge;subst.
match goal with E:Qz1d0.entry_call _ _ _ _ _ _ |- _=>destruct E as(vs & Args & Look & Fuel) end.
cbn [extra.OPT_MMAP] in Args;injection Args as <-.
unfold lookup_code in Look;rewrite(proj1 M),entry_declaration in Look.
destruct(_ && _)%bool in Look;[|discriminate Look]. injection Look as PC LS RT;subst.
set(entry:=set_locals FEMPTY(dec_clock start)).
change(reached(Seq first_initializer(Seq sha_start(Seq sponge_start(Seq mpt_ssz_start(Seq mpt_start after_mpt_startup)))))entry message_wrapper wrapper) in Tail.
assert(M0:mapped entry) by exact M.
destruct(before_wrapper_site first_initializer _ entry wrapper (proj1 M0) eq_refl eq_refl Tail) as(a & Mem & T1).
pose proof(mapped_preserved _ _ _ _ Mem M0) as Ma;pose proof(first_initializer_arenas entry a M0 Base Mem) as Aa.
destruct(before_wrapper_site sha_start _ a wrapper (proj1 Ma) eq_refl eq_refl T1) as(b & Sha & T2).
pose proof(mapped_preserved _ _ _ _ Sha Ma) as Mb.
destruct(before_wrapper_site sponge_start _ b wrapper (proj1 Mb) eq_refl eq_refl T2) as(c & Sponge & T3).
pose proof(mapped_preserved _ _ _ _ Sponge Mb)as Mc.
destruct permanent_sponge_checks as(Closed & Early & Marks & Pure).
assert(Floor:allocated_through(w2n sponge_frontier)(globals wrapper)).
{ refine(runtime_heap_floor after_sponge_startup c (w2n sponge_frontier)(proj1 Mc) _ message_entry_observer
(proj2(proj2(proj2(proj2 nibble_key_checked)))) Marks Pure
(post_sponge_cursor entry a b c M0 Base Mem Sha Sponge) message_wrapper wrapper T3 eq_refl).
intros q y args Visit Here;pose proof(excluded_reach _ _ Closed _ _ _ _ (proj1 Mc) Early Visit)as Ex.
destruct q;cbn [calls_here]in Here;try contradiction;destruct Here as[-> _];discriminate Ex. }
destruct Floor as(q & Q & Low & High);unfold heap_ptr_at in Hp;rewrite Hp in Q;injection Q as <-.
split;[exact Low|intros p st Visit].
exact(fixed_runtime_scratch_layout entry a b c M0 Base Mem Sha Sponge p st (reached_trans _ _ _ _ _ _ T3 Visit)).
Qed.
End Qzff5.

Module Qzff6.
Import Base Classical.
Import words alignment.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import Qzd Qzf Qz1d0 Qz1dd Qz30f Qz248 Qz310 Qz862 Qzd24 Qz9b Qz85d Qzff5 Qzd23 Qz11 Qz647 Qz422 Qz424 Qz428 Qz45e Qz1a0 Qz15 Qz96 Qz341 Qz1e3 Qz1e Qz348 Qzb Qz3c6 Qz7d6 Qz342 Qz34e.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation deploy:=(function_body guestFn_account_deployable).
Definition sponge_header(p:prog 64):=match p with
|Dec k One (Var Global g) (Seq _ _) =>bool_decide(k=strlit "stp") && bool_decide(g=strlit "keccak_st")
|_=>false end.
Definition sponge_name f:=bool_decide(f=strlit "keccak256").
Example sponge_entry_checks:
forallb(declaration_origin sponge_header sponge_name)(functions guestAst)=true /\
forallb(excluded_entry(disallowed_parent sponge_header(fun _=>false))(fun _=>true))(functions guestAst)=true /\sponge_header hash_body=true.
Proof. vm_compute;repeat split;reflexivity. Qed.




Local Opaque hash_tail.
End Qzff6.

Module Qzff7.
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
Import Qzd Qzf Qz1d0 Qz1dd Qz30f Qz341 Qz9af Qz46a Qz248 Qz310 Qz858 Qzd24 Qzaff Qz9f8 Qz1a0 Qz15 Qz96 Qz1e3 Qz1e Qz34b Qz348 Qzb Qzd5 Qz3c6 Qz7d6.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation deploy:=(function_body guestFn_account_deployable).
Local Abbreviation nib:=(function_body guestFn_key_to_nibbles).
Definition nib_header(p:prog 64):=match p with
|Dec i One _ (Seq (While _ (Dec k One _ _)) (Seq (While _ _) _)) =>
bool_decide(i=strlit "i") && bool_decide(k=strlit "b0")
|_=>false end.
Definition nib_name f:=bool_decide(f=strlit "key_to_nibbles").
Example deploy_nibble_origin:
forallb(declaration_origin nib_header nib_name)(functions guestAst)=true /\
forallb(excluded_entry(disallowed_parent nib_header(fun _=>false))(fun _=>true))(functions guestAst)=true /\nib_header nib=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
End Qzff7.

Module Qzff8.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qz9b Qzb0 Qzf Qzb.
Open Scope N_scope.
Import panLang.
Import Qz381 Qzff Qz99 Qz9a Qz2e9 Qz382 Qzed Qz1e.
Import Qzd.
Import Qz383 Qz8a Qz100 Qz159 Qzf2.
Import Qz384 Qz385 Qz1d0 Qz3b6 Qzf5 Qz2ff Qz2f3 Qzf3 Qz2f4 Qz21f Qz6f Qzf6.
Local Opaque evaluate.
Import Qz343 Qzc7 Qz250.
Import Ast.
Import Qz128 Qz137 Qz3de.
Import lemmas.
Import Qz8e.
Import alist.
Import panProps.
Import Qzb1 Qz3ab Qz3b2 Qz9d Qzb2 Qzc.
Import asm.
Import Qz3df Qzc4 Qz9c Qz136 Qzd5.
Import Qz3e0 Qz3e1.
Import Qz163 Qz22 Qz11 Qzf2 Qz76 Qz2c0 Qz3d6 Qza1 Qz32d.
Import Qzb4 Qz96.
Import Qz112 Qz3e4 Qzf0 Qz3e3.
Import Parameters.
Import Qz3e5 Qz3e7 Qz3e6 Qz3e8 Qz3e9.
Import Qz3ea.
Local Opaque guest_table.
Import Qz3eb Qz3ec Qz3ed.
Import Qz3ee.
Local Opaque guest_table.
Import Qz3ef Qz3f0 Qz3aa Qz258.
Import Qz3f1 Qz3f4 Qzcb.
Import Qz3f6 Qz3f5 Qz3f7 Qz3f8 Qz1d1 Qz332 Qz32c Qzaf.
Import Qz3f9 Qz452 Qz455 Qz456.
Import Qz457 Qz458 Qz41f Qz44f.
Import Qz248 Qz459 Qz45e Qz45d Qz428 Qz45c Qz45a Qz15 Qz462 Qz26 Qz45f.
Import Qz306 Qz307 Qz308.
Import Qz463 Qz30f Qz30c Qz309 Qz30a.
Import Qz465 Qz464 Qz5ec Qz348.
Import Qzf Qz1d0 Qz255 Qz1dd Qz256 ProtectedGlobal.
Import string.
Open Scope N_scope.


Import Qz257 Qz309.
Import Parameters.
Import Qz30a Qz30b Qz30c Qz30d Qz30e.
Import Qz30f Qz306 Qz307 Qz308 Qz248.
Import Qz1e3 Qz1a0 Qz9b Qz5ce Qz5ed Qz5da Qz5d8 Qz5cf Qz5cc.
Import alignment.
Import Qz5ef Qz45e Qz45d Qz462.
Import Qz5f0 Qz1e2 Qz428 Qz5d7.
Import Qz633 Qz9e1.
Import Qz9e2 Qz2be Qzff3 Qz9b0 Qz342 Qz7d2 Qz7b4 Qz5d5 Qz432 Qz7cd Qz7ca Qz33b Qz25e Qzc96 Qzaf Qz9b Qz1e Qz257 Qz5d4 Qz5d6 Qz1db Qz248 Qz30f Qza14 Qz2ef Qz509 Qz30c Qz459.
Local Opaque guestAst guest_table message_wrapper.
(* The block output record is allocated above the permanent sponge, so every observer of the
   block record sees sponge_frontier<=bo as well as bo+88<=heap_ptr. *)
Example output_record_floor_checks:
forallb(excluded_entry alloc_output_mark early_calls)(functions guestAst)=true /\
forallb(excluded_entry alloc_output_mark Qz5d5.writer_family)(functions guestAst)=true.
Proof. vm_compute;split;reflexivity. Qed.
Lemma before_output_record {F} a b (s dest:state 64 F) p:
code s=guest_table ->alloc_output_mark(Seq a b)=false ->excludes_site alloc_output_mark early_calls a=true ->alloc_output_mark p=true ->
reached(Seq a b)s p dest ->exists u,evaluate(a,s)=(None,u) /\reached b u p dest.
Proof.
intros C Off Early Mark Visit;destruct(reach_first _ _ _ _ Visit)as[(<- & <-)|(q & t & Edge & Tail)];[congruence|].
inversion Edge;subst;[pose proof(excluded_reach _ _ (proj1 output_record_floor_checks) _ _ _ _ C Early Tail);congruence|eauto].
Qed.
Theorem output_record_permanent_floor {F}(s u:state 64 F) p:mapped s ->base_addr s=n2w sourceBase ->
alloc_output_mark p=true ->reached Qz15.entry_call s p u ->allocated_through(w2n sponge_frontier)(globals u).
Proof.
intros M Base Mark Path;destruct(reach_first _ _ _ _ Path) as [(<- & <-)|(q & t & Edge & Tail)];[discriminate|].
inversion Edge;subst.
match goal with E:Qz1d0.entry_call _ _ _ _ _ _ |- _=>destruct E as (vs & Args & L & _);
unfold lookup_code in L;rewrite(proj1 M),entry_declaration in L;destruct(_ && _)%bool in L;[injection L as <- _ _|discriminate] end.
lazymatch type of Tail with reached _ ?x _ _=>change(reached(function_body guestFn_main)x p u) in Tail end.
rewrite main_scratch_prefix in Tail.
lazymatch type of Tail with reached _ ?x _ _=>set(entry:=x) in Tail end.
assert(C:code entry=guest_table) by exact(proj1 M).
destruct(before_output_record first_initializer _ entry u p C eq_refl eq_refl Mark Tail) as (a & Mem & T1).
pose proof(evaluate_code_invariant _ _ _ _ Mem) as Ca;rewrite C in Ca.
destruct(before_output_record sha_start _ a u p Ca eq_refl eq_refl Mark T1) as (b & Sha & T2).
pose proof(evaluate_code_invariant _ _ _ _ Sha) as Cb;rewrite Ca in Cb.
destruct(before_output_record sponge_start _ b u p Cb eq_refl eq_refl Mark T2) as (c & Sponge & T3).
pose proof(post_sponge_cursor entry a b c M Base Mem Sha Sponge) as Floor.
pose proof(evaluate_code_invariant _ _ _ _ Sponge) as Cc;rewrite Cb in Cc.
destruct permanent_sponge_checks as(Closed & Early & Marks & Pure).
refine(runtime_heap_floor after_sponge_startup c (w2n sponge_frontier) Cc _ alloc_output_mark (proj2 output_record_floor_checks) Marks Pure Floor p u T3 Mark).
intros q y args Visit Here;pose proof(excluded_reach _ _ Closed _ _ _ _ Cc Early Visit) as Ex.
destruct q;cbn [calls_here] in Here;try contradiction;destruct Here as[-> _];discriminate Ex.
Qed.
Theorem block_record_above_sponge {F} mark site (start en:state 64 F) lower :
(forallb(cut_entry alloc_output_mark mark before_block_output)(functions guestAst)=true /\
before_cut alloc_output_mark mark before_block_output Qz15.entry_call=true /\
before_cut alloc_output_mark mark before_block_output site=false /\
forallb(excluded_entry mark Qz5d5.writer_family)(functions guestAst)=true /\
excludes_site mark Qz5d5.writer_family allocate_output=true /\
forallb(excluded_entry mark clear_family)(functions guestAst)=true /\excludes_site mark clear_family clear_output=true /\
mark output_init=false /\mark(Seq clear_output output_tail)=false /\mark site=true) ->
mapped start -> base_addr start=n2w sourceBase ->
unpaired_releases_from Qz15.entry_call start lower ->
saved_pair_words Qz15.entry_call start lower ->
reached Qz15.entry_call start site en -> lower<=clock en ->
exists bo hp,FLOOKUP(globals en)(strlit "bo")=Some(ValWord bo) /\
FLOOKUP(globals en)(strlit "heap_ptr")=Some(ValWord hp) /\ w2n sponge_frontier<=w2n bo /\w2n bo+88<=w2n hp<=w2n heap_limit.
Proof.
intros(Closed & Root & Bad & Writers & Xa & T & Ex & NoInit & NoClear & Mark) M Base Prior Saved Visit Time.
destruct block_output_dominates_messages as(_ & _ & _ & Only & _ & Checked & _).
destruct(reached_cut _ _ _ Closed _ _ _ _ (proj1 M) Root Bad Visit)as(q & s & K & At & Path).
pose proof(reached_selected _ _ _ _ _ (proj1 M) At K)as Member.
rewrite Only in Member;destruct Member as[<-|[]].
assert(Ms:mapped s)by(exact(path_mapped _ _ _ _ M At)).
assert(A:guest_arenas s).
{ eapply(paired_source_arena alloc_output_mark start s output_init lower);try eassumption;try reflexivity;
try solve[intros;reflexivity|vm_compute;reflexivity|pose proof(path_clock_bound _ _ _ _ Path);lia]. }
destruct A as(bo & fp & sp & Ps & Os).
assert(Low:w2n sponge_frontier<=w2n bo).
{ destruct(output_record_permanent_floor start s output_init M Base eq_refl At)as(h & H & L & _).
rewrite(proj1 Ps)in H;injection H as <-;exact L. }
destruct block_output_name_checked as(Gtable & Gtail & _).
change(reached(Seq allocate_output(Seq clear_output output_tail))s site en)in Path.
change(mark(Seq allocate_output(Seq clear_output output_tail))=false)in NoInit.
destruct(reach_first _ _ _ _ Path)as[(E & _)|(p & a & Edge & R)];[subst site;congruence|];inversion Edge;subst.
{ pose proof(excluded_reach _ _ Writers _ _ _ _ (proj1 Ms) Xa R)as X;congruence. }
destruct(reach_first _ _ _ _ R)as[(E & _)|(p & t & Edge2 & Tail)];[subst site;congruence|];inversion Edge2;subst.
{ pose proof(excluded_reach _ _ T _ _ _ _ (child_code _ _ _ _ (proj1 Ms) Edge) Ex Tail)as X;congruence. }
match goal with Run:evaluate(allocate_output,_)=(None,_) |- _ =>
destruct(allocated_block_frontier _ _ _ _ _ Ms Ps Os Run)as(B & Pa & Oa & Space) end.
match goal with Run:evaluate(clear_output,_)=(None,_) |- _ =>
pose proof(clearing_block_globals _ _ bo (child_code _ _ _ _ (proj1 Ms) Edge) B
(proj1(proj2(proj2(proj2(proj2(proj2 Os)))))) ltac:(pose proof(w2n_lt(heap_next bo (n2w 88)));lia) Run)as G end.
pose proof(child_code _ _ _ _ (child_code _ _ _ _ (proj1 Ms) Edge) Edge2)as Ct.
assert(Floor:pointer_property(above_floor(w2n bo+88))t).
{ exists(heap_next bo(n2w 88));split;[rewrite G;exact(proj1 Pa)|exact(conj Space (proj1(proj2 Oa)))]. }
destruct(observed_output_floor _ _ _ _ _ _ Writers Ct Checked Floor Tail Mark)as(hp & Heap & Lo).
exists bo,hp;split;[|split;[exact Heap|split;[exact Low|exact Lo]]].
rewrite(proj2(reached_keeps_key _ _ Gtable _ _ _ _ Ct Gtail Tail)),G;exact B.
Qed.
End Qzff8.

Module Qzff9.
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
Import Qzd Qzf Qz1a0 Qz9b Qz428 Qz2c1 Qz1e.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz8a3 Qz258 Qz11.
Import list.
Import Qz8a4 Qz1d0 Qz257 Qz45d Qz248 Qz5d7 Qz5d5 Qz30a Qz30b Qz309 Qz432 Qz306 Qz1ee Qz30f Qz1e2 ProtectedGlobal Qz255 Qz1d1 Qzc7.
Import extra.
Import Parameters.
Import Qz8a5 Qz45c Qz45a Qz45b Qz15 Qz11 Qz14 Qz1e2.
Import Qz8a6 Qz9f8 Qz7ce Qz348 Qz1dd.
Import Qzaff Qz9f7 Qz9af Qz9b0 Qz342 Qzff8 Qz7d2 Qz84f Qzff3 Qz5d4 Qz5d6 Qz7cd Qz7ca Qz33b Qz25e Qz7b4 Qz45e Qzaf Qz2be Qzc96 Qz9b Qz1e Qz1db Qza14 Qz2ef Qz509 Qz30c Qz459 Qzed Qz1e3.
Local Opaque guestAst.
(* The nibble buffer and the attempt storage key are both allocated before the block output
   record: at the block record allocation the heap pointer is above buf+64 and key+64, and both
   globals stay fixed for the rest of the block. *)
Example output_workspace_checks:
List.forallb(excluded_entry alloc_output_mark before_database_calls)(functions guestAst)=true /\
keeps_key nibble_key after_mpt_calls output_init=true /\keeps_key sk_key after_init_name output_init=true /\
forallb(cut_entry tail_marker alloc_output_mark safe_before_init)(functions guestAst)=true /\
before_cut tail_marker alloc_output_mark safe_before_init Qz15.entry_call=true /\
before_cut tail_marker alloc_output_mark safe_before_init output_init=false.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma before_output_site {F} a b(s u:state 64 F):code s=guest_table ->
alloc_output_mark(Seq a b)=false ->excludes_site alloc_output_mark before_database_calls a=true ->
reached(Seq a b)s output_init u ->exists t,evaluate(a,s)=(None,t) /\reached b t output_init u.
Proof.
intros C Off Clean Path;assert(Mark:alloc_output_mark output_init=true)by reflexivity.
destruct(reach_first _ _ _ _ Path)as[(Eq & _)|(q & st & Edge & Rest)];[congruence|].
inversion Edge;subst;[pose proof(excluded_reach _ _ (proj1 output_workspace_checks) _ _ _ _ C Clean Rest);congruence|eauto].
Qed.
Theorem output_nibble_workspace {F}(start u:state 64 F) base:
mapped start ->base_addr start=n2w sourceBase ->
reached Qz15.entry_call start output_init u ->heap_ptr_at u base ->
exists buf,w2n buf+64<=w2n base /\forall p st,reached output_init u p st ->
FLOOKUP(globals st)nibble_key=Some(ValWord buf).
Proof.
intros M Base Path Hp.
destruct(reach_first _ _ _ _ Path) as[(Bad & _)|(q & t & Edge & Tail)];[discriminate Bad|].
inversion Edge;subst.
match goal with E:Qz1d0.entry_call _ _ _ _ _ _ |- _=>destruct E as(vs & Args & Look & Fuel) end.
cbn [extra.OPT_MMAP] in Args;injection Args as <-.
unfold lookup_code in Look;rewrite(proj1 M),entry_declaration in Look.
destruct(_ && _)%bool in Look;[|discriminate Look]. injection Look as PC LS RT;subst.
set(entry:=set_locals FEMPTY(dec_clock start)).
change(reached(Seq first_initializer(Seq sha_start(Seq sponge_start(Seq mpt_ssz_start(Seq mpt_start after_mpt_startup)))))entry output_init u) in Tail.
assert(M0:mapped entry) by exact M.
destruct(before_output_site first_initializer _ entry u (proj1 M0) eq_refl eq_refl Tail) as(a & Mem & T1).
pose proof(mapped_preserved _ _ _ _ Mem M0) as Ma;pose proof(first_initializer_arenas entry a M0 Base Mem) as Aa.
destruct(before_output_site sha_start _ a u (proj1 Ma) eq_refl eq_refl T1) as(b & Sha & T2).
pose proof(mapped_preserved _ _ _ _ Sha Ma) as Mb.
destruct(before_output_site sponge_start _ b u (proj1 Mb) eq_refl eq_refl T2) as(c & Sponge & T3).
pose proof(mapped_preserved _ _ _ _ Sponge Mb) as Mc.
destruct(before_output_site mpt_ssz_start _ c u (proj1 Mc) eq_refl eq_refl T3) as(d & SSZ & T4).
pose proof(mapped_preserved _ _ _ _ SSZ Mc) as Md.
destruct(before_output_site mpt_start _ d u (proj1 Md) eq_refl eq_refl T4) as(e & Mpt & T5).
assert(Arenas:forall ph (x y:state 64 F),arena_check checkpoint_env ph=true ->mapped x ->guest_arenas x ->evaluate(ph,x)=(None,y) ->guest_arenas y).
{ intros ph x y Q Map A Run;exact(arena_check_sound _ checkpoint_env_sound ph Q x y None Map A Run Logic.I). }
pose proof(Arenas sha_start a b ltac:(vm_compute;reflexivity) Ma Aa Sha) as Ab.
pose proof(Arenas sponge_start b c ltac:(vm_compute;reflexivity) Mb Ab Sponge) as Ac.
destruct(Arenas mpt_ssz_start c d ltac:(vm_compute;reflexivity) Mc Ac SSZ) as(hp & fp & sp & (Ptr & _) & _ & Hi & _).
pose proof(eq_trans(evaluate_code_invariant _ _ _ _ Mpt)(proj1 Md))as Ce.
assert(Init:exists buf,FLOOKUP(globals e)nibble_key=Some(ValWord buf) /\allocated_through(w2n buf+64)(globals e)).
{ destruct(ordinary_call_exit _ _ _ _ _ Mpt Logic.I)as(vs & pc & ls & sh & val & z & Args & Look & Eval & _ & ->).
assert(Fn:FLOOKUP guest_table(strlit "mpt_init")=Some([],(function_body guestFn_mpt_init,One)))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 Md) Fn Look)as ->.
exact(initializer_nibble_range (set_locals ls(dec_clock d)) z hp val (proj1 Md) Ptr Hi Eval). }
destruct Init as(buf & Word & Floor).
destruct nibble_key_checked as(Closed & After & _ & _ & _).
destruct mpt_scratch_checks as(_ & _ & Ex & Pure & Marks & Writes).
assert(End:pointer_property(above_floor(w2n buf+64))u).
{ refine(runtime_heap_floor after_mpt_startup e (w2n buf+64) Ce _ alloc_output_mark (proj2 output_record_floor_checks) Marks Writes Floor output_init u T5 eq_refl).
intros q y args Visit Here;pose proof(excluded_reach _ _ Ex _ _ _ _ Ce Pure Visit)as No.
destruct q;cbn [calls_here]in Here;try contradiction;destruct Here as[-> _];discriminate No. }
destruct End as(q & Q & Fit);unfold heap_ptr_at in Hp;rewrite Hp in Q;injection Q as <-.
exists buf;split;[lia|intros p st Visit].
rewrite(proj2(reached_keeps_key _ _ Closed _ _ _ _ (path_code _ _ (proj1 M) _ _ Path) (proj1(proj2 output_workspace_checks)) Visit)).
rewrite(proj2(reached_keeps_key _ _ Closed _ _ _ _ Ce After T5));exact Word.
Qed.
Theorem output_storage_key {F}(start u:state 64 F) base:
mapped start ->base_addr start=n2w sourceBase ->
reached Qz15.entry_call start output_init u ->heap_ptr_at u base ->
exists key,w2n key+64<=w2n base /\forall p st,reached output_init u p st ->
FLOOKUP(globals st)sk_key=Some(ValWord key).
Proof.
intros M Base Path Hp;destruct output_workspace_checks as(_ & _ & Keep & Closed & Init & Bad).
destruct(reached_cut _ _ _ Closed _ _ _ _ (proj1 M) Init Bad Path)as(q & st & K & Reach & Sub).
pose proof(reached_selected tail_marker _ _ _ _ (proj1 M) Reach K)as Member.
rewrite unique_initialized_tail in Member;destruct Member as[<-|[]].
destruct(initialized_tail_storage_key start st M Base Reach)as(key & Buf & Floor).
destruct initialized_tail_checked as(_ & Checked & _ & _ & Stable & Table & _).
pose proof(path_code _ _ (proj1 M) _ _ Reach)as C.
destruct(observed_output_floor alloc_output_mark _ st u output_init (w2n key+64) (proj2 output_record_floor_checks) C Checked Floor Sub eq_refl)
as(hp & Heap & Lo & _).
unfold heap_ptr_at in Hp;rewrite Hp in Heap;injection Heap as <-.
exists key;split;[exact Lo|intros p s Visit].
rewrite(proj2(reached_keeps_key _ _ Table _ _ _ _ (path_code _ _ (proj1 M) _ _ Path) Keep Visit)).
rewrite(proj2(reached_keeps_key _ _ Table _ _ _ _ C Stable Sub));exact Buf.
Qed.
End Qzff9.

Module Qzffa.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qza0 Qz1d0 Qzd Qzf Qz1dd Qz7f7 Qz7f8 Qzc0 Qzb Qz1e Qz2ef Qz96 Qz8e Qz30f.
Open Scope N_scope.
(* A word below a local buffer `out` survives a body that only stores at out+c (c<=88), never
   rebinds out, and calls functions whose actual reached runs keep the word. *)
Section OutFrame.
Context {F:Type}(root:prog 64)(start:state 64 F)(a o:word 64)(w:word_lab 64).
Hypothesis M:mapped start.
Hypothesis Below:w2n a+8<=w2n o.
Hypothesis Fit:w2n o+96<=dimword 64.
Variable allow:funname->list(exp 64)->bool.
Hypothesis Calls:forall p st f args pc ls sh v u,reached root start p st ->calls_here p f args ->allow f args=true ->
has_word st(strlit "out")o ->Qz1d0.entry_call st f args pc ls sh ->
evaluate(pc,set_locals ls(dec_clock st))=(Some(panSem.Return v),u) ->memory st a=w ->memory u a=w.
Definition out_name:=strlit "out".
Fixpoint out_checked(p:prog 64):bool:=match p with
|Skip|panLang.Return _=>true
|Assign Local k _=>negb(bool_decide(k=out_name))
|Seq p q|If _ p q=>out_checked p && out_checked q
|Dec k _ _ b=>negb(bool_decide(k=out_name)) && out_checked b
|DecCall k _ f args b=>negb(bool_decide(k=out_name)) && allow f args && out_checked b
|Call None f args|Call(Some(None,None))f args=>allow f args
|Call(Some(Some(Local,k),None))f args=>negb(bool_decide(k=out_name)) && allow f args
|panLang.Store(Op asm.Add [Var Local k;Const c])_=>bool_decide(k=out_name) && (w2n c<=?88)
|_=>false end.
Lemma name_apart(k:mlstring):negb(bool_decide(k=out_name))=true ->k<>out_name.
Proof. intros K E;apply negb_true_iff in K;rewrite(proj2(bool_decide_spec(k=out_name)) E)in K;discriminate K. Qed.
Definition out_live(s:state 64 F):=has_word s out_name o /\memory s a=w.
Ltac triv:=match goal with H:(_,_)=(_,_)|-_=>injection H as <- <- end;split;[cbn [memory empty_locals set_locals set_clock];assumption|intros Hn;first[assumption|discriminate Hn]].




End OutFrame.
End Qzffa.

Module Qzffb.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzf Qzd Qz1d0 Qz1dd Qz3c6 Qz7f7 Qz7f8 Qz505 Qza2 Qza0 Qz95.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Definition writes_global (p:prog 64):=match p with Assign Global _ _=>true|_=>false end.
Lemma global_assignment_frame {F} root (start:state 64 F) frame p:writes_global p=true ->
normal_frame root start (fun s=>holds frame(memory s))p.
Proof.
destruct p;try discriminate 1;destruct v;try discriminate 1;intros _ s t r At E Good Live.
rewrite evaluate_eqn in E;cbn [evaluate_body]in E;destruct(eval s e);[destruct(is_valid_value _ _ _ _)|];injection E as <- <-;exact Live.
Qed.
Section Effects.
Variable writer:funname->bool.
Fixpoint frame_call (fuel:nat)(f:funname):bool:=
writer f || bool_decide(f=strlit "trap_with") || arithmetic_reader 8 f ||
match fuel with O=>false|S d=>match FLOOKUP guest_table f with
|Some(_, (b,_))=>checked_frame_control writes_global(frame_call d)b|None=>false end end.
Lemma frame_call_sound {F} root (start:state 64 F) frame:
code start=guest_table ->let P:=fun u:state 64 F=>holds frame(memory u)in
returning_frame_calls root start P writer ->forall depth,returning_frame_calls root start P(frame_call depth).
Proof.
intros C P Writers depth;induction depth as[|d IH];intros f vs b ls rt Q L s t v At Run Before.
all:cbn [frame_call]in Q;repeat rewrite Bool.orb_true_iff in Q;destruct Q as[[[W|Trap]|Pure]|Sub].
all:try solve[apply bool_decide_spec in Trap;subst f;unfold lookup_code in L;rewrite trap_lookup in L;
destruct(_ && _)%bool in L;[injection L as <- _ _|discriminate L];exfalso;exact(trap_excludes_return s t v Run)].
all:try exact(Writers f vs b ls rt W L s t v At Run Before).
all:try solve[pose proof(arithmetic_reader_sound 8 f Pure vs b ls rt L s t _ (path_code _ _ C _ _ At) Run)as Eq;
injection Eq as Mem _;change(holds frame(memory t));rewrite Mem;exact Before].
- discriminate Sub.
- destruct(FLOOKUP guest_table f)as[[args [body sh]]|]eqn:Look in Sub;[|discriminate Sub].
unfold lookup_code in L;rewrite Look in L;destruct(_ && _)%bool in L;[injection L as <- _ _|discriminate L].
exact(checked_normal_frame_control root start P C writes_global (frame_call d) IH
(global_assignment_frame root start frame) body Sub s t _ At Run Logic.I Before).
Qed.
End Effects.
Lemma checked_returning_heap_frame {F} root (start:state 64 F) frame writer depth body:
code start=guest_table ->returning_frame_calls root start (fun s=>holds frame(memory s)) writer ->
checked_frame_control writes_global(frame_call writer depth)body=true ->
forall s t rv,reached root start body s ->evaluate(body,s)=(Some(panSem.Return rv),t) ->
holds frame(memory s) ->holds frame(memory t).
Proof.
intros C Leaves Q s t rv At Run Live.
exact(checked_normal_frame_control root start (fun s=>holds frame(memory s)) C writes_global
_ (frame_call_sound writer root start frame C Leaves depth) (global_assignment_frame root start frame)
body Q s t _ At Run Logic.I Live).
Qed.
End Qzffb.

Module Qzffc.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzf Qzd Qz1d0 Qz1dd Qzb.
Open Scope N_scope.
Import Qz305.
Import Qz8e.
Import Qz306.
Import asm.
Import Qz314 Qz1ee.
Import Qz315 Qz309.
Import Qz316 Qz15.
Import Qz336 Qz337 Qz338.
Import Qz339 Qz30f Qz313.
Import Qz33b Qz1d6 Qz82 Qz8a Qz12c.
Definition tx_mark_key:=strlit "tx_frame_mark".
Definition output_scratch:=panLang.Load One(Op Add[Var Local(strlit "out");panLang.Const(n2w 80)]):exp 64.
Definition tx_capture k sh e:=match sh with One=>bool_decide(k=tx_mark_key) && operand_eq e output_scratch|_=>false end.
Definition tx_guard (e:exp 64):=match e with Cmp NotEqual(Var Local k)(panLang.Const w)=>bool_decide(k=tx_mark_key) && bool_decide(w=n2w 0)|_=>false end.
Lemma tx_guard_eq e:tx_guard e=true ->e=nonzero_guard tx_mark_key.
Proof.
unfold tx_guard;repeat match goal with |- context[match ?x with _=>_ end]=>destruct x;try discriminate end.
intro H;apply andb_true_iff in H as (A & B);apply bool_decide_spec in A,B;subst;reflexivity.
Qed.
Inductive tx_phase:=unseen|captured|guarded.
Definition capture_phase k sh e:=if tx_capture k sh e then captured else unseen.
Definition guard_phase phase e:=match phase with captured=>if tx_guard e then guarded else unseen|_=>unseen end.
Definition tx_checked_call phase f (args:list(exp 64)):=match args with [Var Local k]=>
if bool_decide(f=strlit "scratch_release" /\k=tx_mark_key) then match phase with guarded=>true|_=>false end else true|_=>true end.
Fixpoint tx_checked phase(p:prog 64):=match p with
|Dec k sh e q=>tx_checked(capture_phase k sh e)q
|If g a b=>tx_checked(guard_phase phase g)a &&tx_checked unseen b
|Seq a b=>tx_checked phase a &&tx_checked unseen b
|While _ q=>tx_checked unseen q
|DecCall _ _ f args q=>tx_checked_call phase f args &&tx_checked unseen q
|panLang.Call(Some(_,Some(_,(_,q)))) f args=>tx_checked_call phase f args &&tx_checked unseen q
|panLang.Call _ f args=>tx_checked_call phase f args
|_=>true end.
Definition tx_entry (d:funname*(list(varname*shape)*(prog 64*shape))):=tx_checked unseen(fst(snd(snd d))).
Example all_tx_releases_guarded:forallb tx_entry(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Local Opaque guestAst.
Lemma tx_check_callee {F} (s:state 64 F) f args b ls sh:code s=guest_table ->
Qz1d0.entry_call s f args b ls sh ->tx_checked unseen b=true.
Proof.
intros C (vs & A & L & T);unfold lookup_code in L;rewrite C in L.
destruct(FLOOKUP guest_table f) as [[ps [q rt]]|] eqn:D;[|discriminate L];destruct(_ && _)%bool in L;[injection L as <- _ _|discriminate L].
change(FLOOKUP(FUPDATE_LIST FEMPTY(functions guestAst)) f=Some(ps,(q,rt))) in D.
rewrite FLOOKUP_FUPDATE_LIST in D;destruct(ALOOKUP _ _) as [value|] eqn:Found;[|discriminate D].
injection D as ->;apply ALOOKUP_In in Found;apply List.in_rev in Found;pose proof all_tx_releases_guarded as Check.
apply forallb_forall with(x:=(f,(ps,(q,rt)))) in Check;[exact Check|exact Found].
Qed.
Local Opaque guest_table evaluate.
Definition tx_observation {F} phase(s:state 64 F):=match phase with unseen=>True|_=>
exists out w,has_word s(strlit "out")out /\has_word s tx_mark_key w /\gas_cell s out 80=panSem.Word w /\(phase=guarded ->w<>n2w 0) end.
Lemma captured_observation {F} k sh e (s:state 64 F) v:
eval s e=Some v ->sh=shape_of v ->tx_observation(capture_phase k sh e)(set_var k v s).
Proof.
intros V Sh;unfold capture_phase;destruct(tx_capture k sh e) eqn:Q;[|exact I].
destruct sh;try discriminate Q;apply andb_true_iff in Q as (Key & ReadExpr);apply bool_decide_spec in Key;apply operand_identical in ReadExpr;subst k e.
destruct(shaped_one v(eq_sym Sh)) as (w & ->);destruct(frame_operand_cell _ _ _ _ V) as (out & O & Cell).
exists out,w;unfold has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat split;try assumption;discriminate.
Qed.
Lemma tx_true_guard {F} phase g (s:state 64 F) w:eval s g=Some(ValWord w) ->negb(bool_decide(w=n2w 0))=true ->
tx_observation phase s ->tx_observation(guard_phase phase g)s.
Proof.
destruct phase;try exact(fun _ _ _=>I);intros G On (out & mark & O & M & Cell & _).
unfold guard_phase;destruct(tx_guard g) eqn:Q;[|exact I]. apply tx_guard_eq in Q;subst g.
exists out,mark;split;[exact O|split;[exact M|split;[exact Cell|intros _ Z;subst mark]]].
cbn [nonzero_guard eval] in G;rewrite M in G;injection G as <-;discriminate On.
Qed.
Theorem tx_release_phase {F} (start s:state 64 F) p:code start=guest_table ->reached Qz15.entry_call start p s ->
exists phase,tx_checked phase p=true /\tx_observation phase s.
Proof.
intros C Site;induction Site.
- exists unseen;split;reflexivity.
- destruct IHSite as (phase & Check & Ob);pose proof(path_code _ _ C _ _ Site) as Code;destruct H;cbn [tx_checked] in Check.
+ exists(capture_phase x sh e);split;[exact Check|eapply captured_observation;eassumption].
+ exists phase;apply andb_true_iff in Check;tauto.
+ exists unseen;apply andb_true_iff in Check;split;[tauto|exact I].
+ apply andb_true_iff in Check as (A & B);destruct(negb _) eqn:On.
* exists(guard_phase phase g);split;[exact A|exact(tx_true_guard _ _ _ _ H On Ob)].
* exists unseen;exact(conj B I).
+ exists unseen;split;[exact(tx_check_callee s _ _ _ _ _ Code H)|exact I].
+ exists unseen;split;[exact(tx_check_callee s _ _ _ _ _ Code H)|exact I].
+ exists unseen;split;[exact Check|exact I].
+ exists unseen;split;[exact Check|exact I].
+ exists unseen;apply andb_true_iff in Check;split;[tauto|exact I].
+ exists unseen;apply andb_true_iff in Check;split;[tauto|exact I].
Qed.
Theorem guarded_transaction_words {F} (start s:state 64 F) scratch frame:
code start=guest_table ->reached Qz15.entry_call start(release_call(strlit "scratch_release")(scratch_operand transaction_pair))s ->
pair_words transaction_pair s scratch frame ->scratch<>n2w 0 /\exists out,has_word s(strlit "out")out /\gas_cell s out 80=panSem.Word scratch /\gas_cell s out 88=panSem.Word frame.
Proof.
intros C Site (M & out & O & Fm);destruct(tx_release_phase start s _ C Site) as (phase & Q & Ob).
destruct phase;try discriminate Q;destruct Ob as (p & mark & P & K & Cell & NZ).
unfold has_word in M,O,P,K;change(FLOOKUP(locals s)tx_mark_key=Some(ValWord scratch)) in M;rewrite M in K;injection K as <-.
rewrite O in P;injection P as <-;split;[exact(NZ eq_refl)|exists out;auto].
Qed.
End Qzffc.

Module Qzffd.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzf Qzd Qz1d0 Qz1dd Qzb.
Open Scope N_scope.
Import Qz305.
Import Qz8e.
Import Qz306.
Import asm.
Import Qz314 Qz1ee.
Import Qz315 Qz309.
Import Qz316 Qz15.
Import Qz336 Qz337 Qz338.
Import Qz339 Qz30f Qz313.
Import Qz33b Qz1d6 Qz82 Qz8a Qz12c.
Import Qz7b0 Qz34e Qz310 Qz342 Qzffc Qz7ad.
Definition tx_restore_site(p:prog 64):=match p with panLang.Call _ f [Var Local k]=>bool_decide(f=strlit "scratch_release" /\k=tx_mark_key)|_=>false end.
Definition tx_parent mark:=List.hd panLang.Skip(guest_sites(immediate_mark mark) Qz15.entry_call).
Definition tx_pair_body:=tx_parent tx_restore_site.
Definition tx_guard_body:=tx_parent(immediate_mark tx_restore_site).
Definition tx_next_body:=tx_parent(immediate_mark(immediate_mark tx_restore_site)).
Definition tx_capture_body:=tx_parent(immediate_mark(immediate_mark(immediate_mark tx_restore_site))).
Definition tx_merge_body:=tx_parent(immediate_mark(immediate_mark(immediate_mark(immediate_mark tx_restore_site)))).
Import Qz348 Qz341 Qz1e2 Qz9ed.
Example transaction_restore_ancestry:
sole_parent tx_restore_site tx_pair_body /\sole_parent(immediate_mark tx_restore_site)tx_guard_body /\
sole_parent(immediate_mark(immediate_mark tx_restore_site))tx_next_body /\
sole_parent(immediate_mark(immediate_mark(immediate_mark tx_restore_site)))tx_capture_body /\
sole_parent(immediate_mark(immediate_mark(immediate_mark(immediate_mark tx_restore_site))))tx_merge_body.
Proof. vm_compute;repeat split;reflexivity. Qed.
Example transaction_restore_shapes:
tx_pair_body=Seq(scratch_restore transaction_pair)(frame_restore transaction_pair) /\
tx_guard_body=If(nonzero_guard tx_mark_key)tx_pair_body panLang.Skip /\
tx_next_body=Seq tx_guard_body (panLang.Return(panLang.Const(n2w 0))) /\
tx_capture_body=Dec tx_mark_key One Qzffc.output_scratch tx_next_body /\
tx_merge_body=Seq system_incorporate_call tx_capture_body.
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Opaque evaluate guest_table tx_pair_body tx_guard_body tx_next_body tx_capture_body tx_merge_body.
Theorem transaction_restore_after_incorporation {F}(start s:state 64 F):
code start=guest_table ->reached Qz15.entry_call start(scratch_restore transaction_pair)s ->
exists before capture mark,reached Qz15.entry_call start tx_merge_body before /\
evaluate(system_incorporate_call,before)=(None,capture) /\
eval capture Qzffc.output_scratch=Some mark /\s=set_var tx_mark_key mark capture.
Proof.
intros C At;destruct transaction_restore_ancestry as(A & B & D & E & G).
destruct(recover_sole_parent _ _ _ _ _ A C At eq_refl)as(a & Ra & Ea).
destruct(recover_sole_parent _ _ _ _ _ B C Ra eq_refl)as(b & Rb & Eb).
destruct(recover_sole_parent _ _ _ _ _ D C Rb eq_refl)as(c & Rc & Ec).
destruct(recover_sole_parent _ _ _ _ _ E C Rc eq_refl)as(d & Rd & Ed).
destruct(recover_sole_parent _ _ _ _ _ G C Rd eq_refl)as(g & Rg & Eg).
destruct transaction_restore_shapes as(Pair & Guard & Tail & Capture & Merge).
rewrite Pair in Ea;destruct(seq_child_cases _ _ _ _ _ Ea)as[(_ & ->)|(Bad & _)];[|discriminate Bad].
rewrite Guard in Eb;pose proof(branch_child_same_state _ _ _ _ _ _ Eb)as Same;subst a.
rewrite Tail in Ec;destruct(seq_child_cases _ _ _ _ _ Ec)as[(_ & ->)|(Bad & _)];[|rewrite Guard in Bad;discriminate Bad].
rewrite Capture in Ed;destruct(declaration_child_value _ _ _ _ _ _ Ed)as(v & Read & ->).
rewrite Merge in Eg;destruct(seq_child_cases _ _ _ _ _ Eg)as[(Bad & _)|(_ & Call)];[rewrite Capture in Bad;discriminate Bad|].
exists g,d,v;auto.
Qed.
End Qzffd.

Module Qzffe.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzf Qzd Qz1d0 Qz1dd Qzb.
Open Scope N_scope.
Import Qz305.
Import Qz8e.
Import Qz306.
Import asm.
Import Qz314 Qz1ee.
Import Qz315 Qz309.
Import Qz316 Qz15.
Import Qz336 Qz337 Qz338.
Import Qz339 Qz30f Qz313.
Import Qz33b Qz1d6 Qz82 Qz8a Qz12c.
Import Qz7b0 Qz34e Qz310 Qz342 Qzffc Qz7ad.
Import Qz348 Qz7b5 Qzffd Qz350 Qz1db Qz248 Qz33f Qz7b4 Qz7b3 Qz209.
Definition outside_transaction_entry(f:mlstring):=negb(existsb(fun k=>bool_decide(f=k))(map strlit ["process_transaction";"process_checked_system_transaction";"process_general_purpose_requests";"execute_block";"main";"verify_stateless_new_payload";"run_attempt";"attempt_l1";"attempt_l2";"attempt_l3";"attempt_l4";"attempt_l5";"attempt_l6";"attempt_l7"])).
Definition tx_merge_marker(p:prog 64):=match p with Seq(panLang.Call _ f [])(Dec key _ _ _)=>bool_decide(f=strlit "incorporate_tx_into_block" /\key=tx_mark_key)|_=>false end.
Example system_out_excludes_transaction:
forallb(excluded_entry tx_merge_marker outside_transaction_entry)(functions guestAst)=true /\
excludes_site tx_merge_marker outside_transaction_entry system_out_tail=true /\
tx_merge_marker tx_merge_body=true /\system_route=DecCall(strlit "out")One(strlit "process_message_call")[Var Local(strlit "m")]system_out_tail.
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Opaque guest_sites guestAst guest_table system_route message_continuation tx_merge_body system_out_tail.
Definition bound_tail(p:prog 64):=match p with DecCall _ _ _ _ q=>q|_=>panLang.Skip end.
Lemma system_binding_tail:bound_tail system_route=system_out_tail.
Proof. exact(f_equal bound_tail (proj2(proj2(proj2 system_out_excludes_transaction)))). Qed.
End Qzffe.

Module Qzfff.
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
Import Qzf Qzd Qzb Qz8a Qzb0 Qz1e Qza1 Qza2 Qz8e Qz3c6 Qz9b Qz2e9 Qz9c Qz96 Qz19b Qz3cf Qz7b2 Qzc0 Qz197 Qz9d Qz1a0.

Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz1d0 Qz1dd Qz209 Qz7d2 Qz7d8 Qz7b0 Qz7d6 Qz7ca Qz7ad Qz15.
Import Qzffd Qz7da Qz7d9 Qz7b1 Qz7b3.
Import Qz12c Qz950 Qz87a Qzffc Qz8e Qz339 Qz33b Qz25e.
Import alignment.
Import Qz248 Qzffe Qz1db Qzb2e Qz1d1 Qz2e3 Qz24e Qz505 Qza1 Qz489 Qz78e Qz785 Qz30f Qz487 Qz256 Qz255.
Definition receipt_prefix:=before_mark tx_merge_marker message_continuation.
Example receipt_spine_checked:checked_spine tx_merge_marker outside_transaction_entry message_continuation=true.
Proof. vm_compute;reflexivity. Qed.
Definition receipt_pure_names:=map strlit ["min";"max";"fee_mul";"u256_sub";"htab_item"].
Definition receipt_reader f:=existsb(fun k=>bool_decide(f=k))receipt_pure_names.

Example receipt_readers_checked:forallb(arithmetic_reader 6)receipt_pure_names=true.
Proof. vm_compute;reflexivity. Qed.
Lemma receipt_read_env {F}:@read_env F receipt_reader.
Proof.
intros f R;apply(arithmetic_reader_sound 6);unfold receipt_reader in R;apply existsb_exists in R as(k & In & E).
apply bool_decide_spec in E;subst k;pose proof receipt_readers_checked as C;apply forallb_forall with(x:=f)in C;assumption.
Qed.
Definition receipt_division f:=bool_decide(f=strlit "udiv_small5").
Definition division_routines f:=existsb(fun k=>bool_decide(f=k))(map strlit ["udiv_small5";"udiv";"udivmod";"trap_with"]).
Definition memory_store_site(p:prog 64):=match p with Store _ _|StoreByte _ _=>true|_=>false end.
Example division_has_no_guest_stores:forallb(excluded_entry memory_store_site division_routines)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Definition receipt_store(p:prog 64):=match p with Store _ _=>true|_=>false end.
Definition receipt_leaf(p:prog 64):=receipt_store p || arithmetic_read_only receipt_reader p.
Definition receipt_writers:=map strlit ["create_ether";"lst_new";"encode_receipt";"lst_push";"clear_account_preserving_balance"].
Definition receipt_mutator f:=existsb(fun k=>bool_decide(f=k))receipt_writers.
Definition receipt_callee f:=receipt_reader f ||(receipt_division f ||receipt_mutator f).
Example receipt_writes_checked:invariant_check receipt_leaf receipt_callee receipt_prefix=true.
Proof. vm_compute;reflexivity. Qed.


Theorem receipt_prefix_frame_from_sites {F}(s t:state 64 F) frame:code s=guest_table ->
(forall p,List.In p(invariant_sites receipt_leaf receipt_prefix) ->receipt_store p=true ->
preserves_phrase receipt_prefix s (fun st=>holds frame(memory st))p) ->
(forall p f args,List.In p(invariant_sites receipt_leaf receipt_prefix) ->receipt_mutator f=true ->calls_here p f args ->
preserves_invocation receipt_prefix s (fun st=>holds frame(memory st))p f args) ->evaluate(receipt_prefix,s)=(None,t) ->holds frame(memory s) ->holds frame(memory t).
Proof.
intros C Stores Calls Run Initial;set(P:=fun st:state 64 F=>holds frame(memory st)).
assert(Safe:preserves_phrase receipt_prefix s P receipt_prefix).
{ refine(checked_sites_sound receipt_prefix s P _ receipt_leaf receipt_callee receipt_prefix receipt_writes_checked _ _).
- intros x y Eq;unfold P;rewrite(f_equal fst Eq:memory y=memory x);auto.
- intros p In Leaf u r v At Live E Flow.
unfold receipt_leaf in Leaf;destruct(receipt_store p)eqn:Store in Leaf.
+ exact(Stores p In Store u r v At Live E Flow).
+ change(arithmetic_read_only receipt_reader p=true)in Leaf.
pose proof(arithmetic_read_only_sound _ receipt_read_env p Leaf u v r (path_code _ _ C _ _ At) E)as Data.
unfold P;rewrite(f_equal fst Data:memory v=memory u);exact Live.
- intros p f args In Allow Here;unfold receipt_callee in Allow;destruct(receipt_reader f)eqn:R in Allow.
+ intros u b ls rt r v At Live (vs & A & L & Tick) E Good.
pose proof(path_code _ _ C _ _ At)as Cu;rewrite Cu in L.
pose proof(receipt_read_env f R vs b ls rt L (set_locals ls(dec_clock u)) v r Cu E)as Data.
unfold P;rewrite(f_equal fst Data:memory v=memory u);exact Live.
+ destruct(receipt_division f)eqn:Div in Allow;[|exact(Calls p f args In Allow Here)].
unfold receipt_division in Div;apply bool_decide_spec in Div;subst f.
intros u b ls rt r v At Live Enter E Good;pose proof(path_code _ _ C _ _ At)as Cu.
pose proof(excluded_body memory_store_site division_routines division_has_no_guest_stores u _ _ _ _ _ Cu Enter eq_refl)as Ex.
set(entry:=set_locals ls(dec_clock u))in *;apply(holds_local frame (memory entry)(memory v));[|exact Live].
intros addr Owned;refine(run_memory_cell b entry addr Cu _ (b,entry)(reached_root _ _)(checked_callee u _ _ _ _ _ Cu Enter) r v E).
split;intros;exfalso;match goal with H:reached b entry ?q ?st |- _=>pose proof(excluded_reach _ _ division_has_no_guest_stores b entry q st Cu Ex H)as Bad;discriminate Bad end. }
exact(Safe s None t (reached_root _ _) Initial Run Logic.I).
Qed.
End Qzfff.
