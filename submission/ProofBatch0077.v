From Candidate Require Import ProofBatch0000 ProofBatch0021 ProofBatch0004 ProofBatch0046 ProofBatch0054 ProofBatch0028 ProofBatch0007 ProofBatch0002 ProofBatch0006 ProofBatch0018 ProofBatch0013 ProofBatch0014 ProofBatch0003 ProofBatch0053 ProofBatch0023 ProofBatch0011 ProofBatch0055 ProofBatch0056 ProofBatch0022 ProofBatch0036 ProofBatch0034 ProofBatch0035 ProofBatch0024 ProofBatch0008 ProofBatch0012 ProofBatch0057 ProofBatch0037 ProofBatch0041 ProofBatch0005 ProofBatch0009 ProofBatch0066 ProofBatch0001 ProofBatch0010 ProofBatch0062 ProofBatch0076 ProofBatch0045 ProofBatch0040 ProofBatch0039 ProofBatch0038 ProofBatch0029 ProofBatch0044 ProofBatch0052 ProofBatch0048 ProofBatch0047 ProofBatch0049 ProofBatch0061 ProofBatch0026 ProofBatch0058 ProofBatch0051 ProofBatch0043 ProofBatch0067 ProofBatch0063 ProofBatch0025 ProofBatch0073 ProofBatch0068 ProofBatch0033 ProofBatch0069 ProofBatch0071 ProofBatch0032 ProofBatch0042 ProofBatch0050 ProofBatch0020 ProofBatch0072 ProofBatch0064 ProofBatch0070 ProofBatch0059 ProofBatch0031 ProofBatch0030 ProofBatch0027 ProofBatch0060 ProofBatch0019 ProofBatch0074.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.pancake Require panLang.
From Galette.cakeml.pancake.semantics Require panSem panProps pan_commonProps.
From InitE.Guest Require Ast HostMemory.
From InitE.InitE Require Parameters SourceSemantics.
From Galette.cakeml.compiler.encoders.asm Require asm.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.HOL.src.list.src Require list.
From Galette.HOL.src.list.src.list Require extra.
From Galette.cakeml.semantics.ffi Require ffi.
From Stdlib.Sorting Require Permutation.
From Galette.HOL.src.coretypes Require option.
From Stdlib Require ZArith.

Module Qz1900.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz3 Qz5 Qz1 Qz2bf Qz2a5 Qz2b8 Qz90 Qz9df Qzd89 Qz39b Qze5 Qz46 Qzdb Qzd8a Qzd8d Qz251 Qz2a3 Qz1bf Qz1c5 Qz7e Qz50.
Open Scope N_scope.
Import Parameters.
Import Qzdef Qzd6b Qzd77 Qzde9 Qz17 Qz2f5 ProtectedGlobal Qz2b7 Qz162 Qz4b Qz1a3.
Import Qze5f Qz2d9.
Import Qz7f Qz1a8 Qz4fa Qzed3 Qz4f4 Qz4eb Qzdb Qz46.
Import Qzed4 Qzed6 Qzdff Qz1a2 Qz461 Qz31f Qzdf8 Qzdfe Qz45b Qz2ff Qz106 Qze2 Qz19d.
Import Qzed7 Qzed8 Qz2df Qz2b2 Qz1bf Qzed2 Qz10 Qzc Qz45f Qz51.
Import Qzede Qzedf Qzedb Qzedd.
Local Opaque guest_table guestAst evaluate dispatcher.
Import Qzf00.
Import Qzf02 Qz50d Qz509 Qz718 Qz50b Qz1ad Qza4 Qzf03 Qz64 Qz50e.
Import Qz7 Qz126 Qz710 Qz711 Qz71a.
Import Qz2f5 Qzef9 Qz13d4 Qz13c4 Qz13d5 Qzf05 Qzf08 Qz250 Qz1c2.
Lemma suspended_immediate_body {F}(s t:state 64 F)ev rec parent hp nbytes r:
mapped s ->frame_record ev ->frame_record parent ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->w2n ev+280<=w2n parent ->
FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=w2n heap_limit ->has_word s(strlit "nbytes")nbytes ->w2n nbytes<=32 ->
suspended_stack_state s ev rec parent ->evaluate(function_body guestFn_op_push,s)=(r,t) ->finish_or_error r ->suspended_stack_state t ev rec parent.
Proof.
intros M Fr Fp Low Gap Above Hp Hi Arg Size (Stack & Bank & Packet) Run Good;rewrite(immediate_charge_selected s nbytes Arg)in Run.
change(evaluate(Seq(push_charge nbytes)immediate_suffix,s)=(r,t))in Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(push_charge nbytes,s))as[[ex|]u]eqn:E in Run.
- injection Run as <- <-;exact(suspended_phrase_flow (push_charge nbytes) s u ev rec parent 1 _ (push_charge_checked nbytes) M Fr Fp Gap Above Stack Bank Packet E Good).
- pose proof(suspended_phrase_flow (push_charge nbytes) s u ev rec parent 1 _ (push_charge_checked nbytes) M Fr Fp Gap Above Stack Bank Packet E Logic.I)as Lu.
assert(A:has_word u(strlit "nbytes")nbytes)by(unfold has_word;rewrite(discard_call_locals s u _ _ E);exact Arg).
assert(Ptr:FLOOKUP(globals u)(strlit "heap_ptr")=FLOOKUP(globals s)(strlit "heap_ptr")).
{ refine(run_keeps_key _ (fun f=>bool_decide(f=strlit "charge_gas")) _ (push_charge nbytes,s)(proj1 M) _ _ _ E);vm_compute;reflexivity. }
exact(suspended_immediate_suffix u t ev rec parent hp nbytes r (mapped_preserved _ _ _ _ E M) Fr Fp Low Gap Above (eq_trans Ptr Hp) Hi A Size Lu Run Good).
Qed.
Theorem suspended_immediate_dispatch {F} b (s t:state 64 F)ev rec parent hp r:
95<=b<=127 ->has_word s(strlit "op")(n2w b) ->mapped s ->frame_record ev ->frame_record parent ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->w2n ev+280<=w2n parent ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=w2n heap_limit ->
suspended_stack_state s ev rec parent ->evaluate(dispatcher,s)=(r,t) ->finish_or_error r ->
suspended_stack_state t ev rec parent.
Proof.
intros Range O M Fr Fp Low Gap Above Hp Hi Live Run Good;pose proof(push_byte_route b Range)as L.
unfold routed_leaf in L;destruct(dispatch_route _ _)as[[cost [leaf|]]|]eqn:R;try discriminate L;injection L as ->.
destruct(dispatch_route_sound _ _ _ R s O)as(_ & Path & _);rewrite Path in Run.
set(en:=set_locals(push_locals(n2w(b-95)))(dec_clock s)).
assert(A:has_word en(strlit "nbytes")(n2w(b-95)))by(unfold has_word,en,push_locals;cbn[locals set_locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Size:w2n(n2w(b-95):word 64)<=32)by(rewrite w2n_n2w,N.mod_small;[lia|change(b-95<18446744073709551616);lia]).
assert(Exit:exists result u,evaluate(function_body guestFn_op_push,en)=(result,u) /\finish_or_error result /\memory_globals t=memory_globals u).
{ destruct r as[[| | | |v|tag ex|evt]|];try contradiction.
- destruct(push_leaf_returns b s t v Range (proj1 M) O Run)as(value & u & Body & End);exists(Some(panSem.Return value)),u;auto.
- change(tag=strlit "EvmErr")in Good;subst tag;destruct(push_leaf_exception b s t ex Range (proj1 M) O Run)as(u & Body & End);exists(Some(Exception(strlit "EvmErr")ex)),u;exact(conj Body(conj eq_refl End)). }
destruct Exit as(result & u & Body & G & End).
apply(stack_state_data u t ev rec parent End);exact(suspended_immediate_body en u ev rec parent hp _ result M Fr Fp Low Gap Above Hp Hi A Size Live Body G).
Qed.
Theorem suspended_placed_byte_frame {F}(s t:state 64 F)ev rec parent hp b:
placed_byte_check b=true ->eval s frame_opcode_fetch=Some(ValWord(n2w b)) ->mapped s ->frame_record ev ->frame_record parent ->
scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->w2n ev+280<=w2n parent ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=w2n heap_limit ->suspended_stack_state s ev rec parent ->
evaluate(frame_dispatch_call,s)=(None,t) ->suspended_stack_state t ev rec parent.
Proof.
intros Test Fetch M Fr Fp Low Gap Above Hp Hi Live Call;apply Bool.orb_true_iff in Test as[Imm|Static].
2:{ exact(suspended_stack_frame_call s t ev rec parent _ 3 Static Fetch M Fr Fp Gap Above Live Call). }
apply Bool.andb_true_iff in Imm as(A & B);apply N.leb_le in A,B.
set(en:=dispatch_entry s (n2w b)).
assert(Transfer:forall z r,evaluate(dispatcher,en)=(r,z) ->finish_or_error r ->suspended_stack_state z ev rec parent).
{ intros z r Run Good;exact(suspended_immediate_dispatch b en z ev rec parent hp r (conj A B) eq_refl M Fr Fp Low Gap Above Hp Hi Live Run Good). }
destruct(source_work_total statement_steps frame_dispatch_call s)as(k & W).
destruct(frame_call_execution s t (n2w b) k (proj1 M) Fetch Call W)as(z & j & J & [(rv & Run & -> & _)|(exn & h & Run & Handler & H & _)]).
- exact(Transfer z _ Run Logic.I).
- pose proof(Transfer z _ Run eq_refl)as Lz;pose proof(mapped_preserved _ en _ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in * end.
destruct(caught_handler_body caught t exn (proj1 Mz) eq_refl Handler)as(err & ls & u & v & _ & Arg & Body & End).
set(entry:=set_locals ls(dec_clock caught))in *;apply(stack_state_data u t ev rec parent (f_equal (@memory_globals _)End)).
exact(suspended_exception entry u ev rec parent err v Mz Fr Fp Gap Above Lz Arg Body).
Qed.
End Qz1900.

Module Qz1901.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz3 Qz5 Qz1 Qz2bf Qz2a5 Qz2b8 Qz90 Qz9df Qzd89 Qz39b Qze5 Qz46 Qzdb Qzd8a Qzd8d Qz251 Qz2a3 Qz1bf Qz1c5 Qz7e Qz50.
Open Scope N_scope.
Import Parameters.
Import Qzdef Qzd6b Qzd77 Qzde9 Qz17 Qz2f5 ProtectedGlobal Qz2b7 Qz162 Qz4b Qz1a3.
Import Qze5f Qz2d9.
Import Qz7f Qz1a8 Qz4fa Qzed3 Qz4f4 Qz4eb Qzdb Qz46.
Import Qzed4 Qzed6 Qzdff Qz1a2 Qz461 Qz31f Qzdf8 Qzdfe Qz45b Qz2ff Qz106 Qze2 Qz19d.
Import Qzed7 Qzed8 Qz2df Qz2b2 Qz1bf Qzed2 Qz10 Qzc Qz45f Qz51.
Import Qzede Qzedf Qzedb Qzedd.
Local Opaque guest_table guestAst evaluate dispatcher.
Import Qzf00.
Import Qzf02 Qz50d Qz509 Qz718 Qz50b Qz1ad Qzf03 Qz64 Qz50e.
Import Qz4eb Qz4f0 Qzd8 Qze4 Qz4ed Qzedb Qz4d Qz3c Qza4.
Import asm.
Import lemmas.
Import Qzf04 Qz9c6 Qz49 Qz159.
Import Qz484 Qz481 Qzed7 Qzf05 Qz7 Qz152 Qz2e4.
Import asm.
Import lemmas.
Import Qzf28 Qz11aa Qz11a8 Qz11ac Qzf07 Qz11ab.
Import Qz13d4 Qz13c4 Qz18ff Qz1900 Qz250 Qz1c2 Qzf08 Qzf2b.
Import Qz18fe.
Definition static_guard_bytes:list N:=[85;93;240;245;255].
Definition guarded_leaf (f:mlstring):prog 64:=Seq(panLang.Call(Some(None,None))f[])(panLang.Return(panLang.Const(n2w 0))).
Lemma static_guard_routes b:List.In b static_guard_bytes ->exists f tail,
Qzf07.routed_leaf b=Some(guarded_leaf f) /\
lookup_code guest_table f ([]:list(panSem.v 64))=Some(Seq static_check tail,(FEMPTY,One)).
Proof.
intros[<-|[<-|[<-|[<-|[<-|[]]]]]].
all:lazymatch goal with
| |- context[Qzf07.routed_leaf 85]=>exists(strlit "op_sstore")
| |- context[Qzf07.routed_leaf 93]=>exists(strlit "op_tstore")
| |- context[Qzf07.routed_leaf 240]=>exists(strlit "op_create")
| |- context[Qzf07.routed_leaf 245]=>exists(strlit "op_create2")
| |- context[Qzf07.routed_leaf 255]=>exists(strlit "op_selfdestruct")end.
all:eexists;split;[vm_compute;reflexivity|apply nullary_lookup;vm_compute;reflexivity].
Qed.
Theorem static_write_dispatch {F} b(s t:state 64 F)ev msg flag r:
List.In b static_guard_bytes ->has_word s(strlit "op")(n2w b) ->code s=guest_table ->
static_message s ev msg flag ->evaluate(dispatcher,s)=(r,t) ->finish_or_error r ->
r=Some(Exception(strlit "EvmErr")(ValWord(n2w 8))) /\state_frame t=state_frame s.
Proof.
intros Byte Op Code Static Run Good;destruct(static_guard_routes b Byte)as(fn & tail & L & Fn).
unfold Qzf07.routed_leaf in L;destruct(dispatch_route _ _)as[[cost [leaf|]]|]eqn:R;try discriminate L;injection L as ->.
destruct(dispatch_route_sound _ _ _ R s Op)as(_ & Path & _);rewrite Path in Run.
unfold guarded_leaf in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate,(evaluate_eqn(panLang.Call _ _ _))in Run.
cbn[evaluate_body extra.OPT_MMAP]in Run;rewrite Code,Fn in Run;destruct(clock s=?0);[injection Run as <- <-;contradiction|];rewrite fix_clock_evaluate in Run.
set(en:=set_locals FEMPTY(dec_clock s))in *.
destruct(evaluate(Seq static_check tail,en))as[[o|]u]eqn:Body;[destruct o|];try solve[injection Run as <- <-;contradiction].
- destruct(static_prefix_exit en u ev msg flag tail _ Code Static Body Logic.I)as[Bad _];discriminate.
- injection Run as <- <-;destruct(static_prefix_exit en u ev msg flag tail _ Code Static Body Good)as[Tag Eq];split;[exact Tag|exact Eq].
Qed.
End Qz1901.

Module Qz1902.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz3 Qz5 Qz1 Qz2bf Qz2a5 Qz2b8 Qz90 Qz9df Qzd89 Qz39b Qze5 Qz46 Qzdb Qzd8a Qzd8d Qz251 Qz2a3 Qz1bf Qz1c5 Qz7e Qz50.
Open Scope N_scope.
Import Parameters.
Import Qzdef Qzd6b Qzd77 Qzde9 Qz17 Qz2f5 ProtectedGlobal Qz2b7 Qz162 Qz4b Qz1a3.
Import asm.
Import panLang.
Import Qz7f Qz4d Qz25f Qz2c0 Qz1c6 Qz1c1 Qz2c3 Qz46 Qz4c Qz44c Qzc Qz10 Qz2c4 Qz1c2 Qz250.
Import lemmas.
Import Qz159 Qz1a5 Qz3e Qz60 Qz3c Qz11.
Import Qzedc Qz18fe.
Local Opaque guest_table evaluate dispatcher.

Lemma rejecting_plain_call f args tail params b sh:
FLOOKUP guest_table f=Some(params,(b,sh)) ->rejects_empty_stack b ->
rejects_empty_stack(Seq(Call(Some(None,None))f args)tail).
Proof.
intros Fn Body F st C Empty.
rewrite evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate,(evaluate_eqn(Call _ _ _));cbn[evaluate_body].
destruct(extra.OPT_MMAP _ _);[|split;exact I || reflexivity];unfold lookup_code;rewrite C,Fn.
destruct(_ && _)%bool;[|split;exact I || reflexivity];destruct(clock st=?0);[split;exact I || reflexivity|];rewrite fix_clock_evaluate.
lazymatch goal with |-context[evaluate(b,?st)]=>set(en:=st)end.
pose proof(Body F en C Empty)as Out.
destruct(evaluate(b,en))as[[r|]z];[destruct r|];destruct Out as(No & Same);try contradiction No;split;exact I || exact Same.
Qed.

Lemma rejecting_local k sh e tail:rejects_empty_stack tail ->rejects_empty_stack(Dec k sh e tail).
Proof.
intros Body F st C Empty;rewrite evaluate_eqn;cbn[evaluate_body].
destruct(eval st e);[destruct(bool_decide _)|];try solve[split;exact I || reflexivity].
lazymatch goal with |-context[evaluate(tail,?en)]=>pose proof(Body F en C Empty)as Out;
destruct(evaluate(tail,en))as[r z]end;exact Out.
Qed.

Definition static_reader(f:mlstring):bool:=bool_decide(f=strlit "require_not_static").
Lemma guard_call_frame {F}(s t:state 64 F)r:code s=guest_table ->evaluate(static_check,s)=(r,t) ->
state_frame t=state_frame s /\forall v,r<>Some(panSem.Return v).
Proof.
intros C Run;split.
- eapply(@read_only_observation F _ (fun x:state 64 F=>x)static_reader _ static_check ltac:(vm_compute;reflexivity) s t r C Run).
Unshelve.
intros f H;unfold static_reader in H;apply bool_decide_spec in H;subst f;intros vs p ls sh L.
assert(Fn:FLOOKUP guest_table(strlit "require_not_static")=Some([],(function_body guestFn_require_not_static,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
exact(@read_only_observation F _ (fun x:state 64 F=>x)(fun _=>false)
ltac:(intros f H;discriminate H) (function_body guestFn_require_not_static) eq_refl).
- intros v ->;unfold static_check in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body extra.OPT_MMAP]in Run.
destruct(lookup_code _ _ _)as[[b[ls sh]]|]in Run;[|discriminate Run];destruct(clock s=?0)in Run;[discriminate Run|].
rewrite fix_clock_evaluate in Run;destruct(evaluate(b,_))as[[res|]u]in Run;[destruct res|];try discriminate Run.
destruct(bool_decide _)in Run;discriminate Run.
Qed.

Lemma rejecting_static_prefix tail:rejects_empty_stack tail ->rejects_empty_stack(Seq static_check tail).
Proof.
intros Body F s C Zero;rewrite evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate.
destruct(evaluate(static_check,s))as[r u]eqn:Guard.
destruct(guard_call_frame s u r C Guard)as(Same & Bad).
destruct r as[r|].
- destruct r;split;first[exact I|exact Same|exact(False_rect _ (Bad _ eq_refl))].
- assert(Cu:code u=guest_table)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Guard)C).
assert(Zu:eval u(gas_load(strlit "ev")16)=Some(ValWord(n2w 0)))by(change(eval(state_frame u)(gas_load(strlit "ev")16)=Some(ValWord(n2w 0)));now rewrite Same).
pose proof(Body F u Cu Zu)as Out;destruct(evaluate(tail,u))as[v z];exact(conj(proj1 Out)(eq_trans(proj2 Out)Same)).
Qed.

Fixpoint rejection_check (fuel:nat)(p:prog 64):bool:=
if starts_stack_pop p then true else match fuel with O=>false|S d=>
match p with
| Dec _ _ _ tail=>rejection_check d tail
| Seq(Call(Some(None,None)) f args)tail=>
if bool_decide(f=strlit "require_not_static") && (match args with []=>true|_=>false end) then rejection_check d tail
else match FLOOKUP guest_table f with Some(_,(b,_))=>rejection_check d b|None=>false end
| _=>false end end.

Local Opaque starts_stack_pop rejects_empty_stack.
Lemma rejection_check_sound fuel p:rejection_check fuel p=true ->rejects_empty_stack p.
Proof.
revert p;induction fuel as[|d IH];intro p.
- change((if starts_stack_pop p then true else false)=true ->rejects_empty_stack p).
destruct(starts_stack_pop p)eqn:First;[intros _;exact(starts_pop_rejects p First)|discriminate].
- cbn[rejection_check];destruct(starts_stack_pop p)eqn:First;[intros _;exact(starts_pop_rejects p First)|].
destruct p;try solve[intro Bad;change(false=true)in Bad;discriminate Bad].
all:try solve[intro C;apply rejecting_local;exact(IH _ C)].
destruct p1;try discriminate.
match goal with k:option(option _ * option _) |- _=>destruct k as[[[a|][h|]]|]end;try discriminate.
destruct(bool_decide _ && _)%bool eqn:G.
+ apply andb_true_iff in G as(Name & Args);apply bool_decide_spec in Name;subst.
destruct l;[intro C;apply rejecting_static_prefix;now apply IH|discriminate Args].
+ destruct(FLOOKUP guest_table _)as[[ps[b sh]]|]eqn:Fn;[intro C;exact(rejecting_plain_call _ _ _ _ _ _ Fn(IH b C))|discriminate].
Qed.

Definition rejecting_opcode (op:word 64):=match dispatch_route op dispatcher with
|Some(_,Some leaf)=>rejection_check 4 leaf|_=>false end.
Lemma rejecting_dispatch {F}(s t:state 64 F)op r:
rejecting_opcode op=true ->has_word s(strlit "op")op ->code s=guest_table ->
eval s(gas_load(strlit "ev")16)=Some(ValWord(n2w 0)) ->evaluate(dispatcher,s)=(r,t) ->
state_frame t=state_frame s.
Proof.
intros Check Arg C Zero Run;unfold rejecting_opcode in Check;destruct(dispatch_route op dispatcher)as[[d[p|]]|]eqn:R;try discriminate Check.
destruct(dispatch_route_sound _ _ _ R s Arg)as(_ & Eq & _);rewrite Eq in Run.
pose proof(rejection_check_sound 4 p Check F s C Zero)as Out;rewrite Run in Out;exact(proj2 Out).
Qed.
End Qz1902.

Module Qz1903.
Import Qzd62.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz3 Qz5 Qz1 Qz2bf Qz2a5 Qz2b8 Qz90 Qz9df Qzd89 Qz39b Qze5 Qz46 Qzdb Qzd8a Qzd8d Qz251 Qz2a3 Qz1bf Qz1c5 Qz7e Qz50.
Open Scope N_scope.
Import Parameters.
Import Qzdef Qzd6b Qzd77 Qzde9 Qz17 Qz2f5 ProtectedGlobal Qz2b7 Qz162 Qz4b Qz1a3.
Import Qze5f Qz2d9.
Import Qz7f Qz1a8 Qz4fa Qzed3 Qz4f4 Qz4eb Qzdb Qz46.
Import Qzed4 Qzed6 Qzdff Qz1a2 Qz461 Qz31f Qzdf8 Qzdfe Qz45b Qz2ff Qz106 Qze2 Qz19d.
Import Qzed7 Qzed8 Qz2df Qz2b2 Qz1bf Qzed2 Qz10 Qzc Qz45f Qz51.
Import Qzede Qzedf Qzedb Qzedd.
Local Opaque guest_table guestAst evaluate dispatcher.
Import Qzf00 Qz50e.
Import Qzf1e Qzf1f Qzf22 Qzef9.
Import Qz466 Qz464 Qz9fd Qzf23 Qzf2e.
Import Qz11f8 Qz11f7 Qz11da.
Section Regions.
Context {F:Type}(root:prog 64)(start:state 64 F)(ev rec bs pl rows n bo arr tx log:word 64)(builder:builder_region)(msg fence first:word 64).
Let P:=fun x:state 64 F=>indexed_stack_state x ev rec bs pl rows n bo arr tx log builder msg fence first.
Lemma indexed_stack_writer:
mapped start ->frame_record ev ->
forall site f args,stack_effect f=true ->calls_here site f args ->preserves_invocation root start P site f args.
Proof.
intros M Fr.
intros site f args Check Here x p ls rt o z Visit ((Ex & Cur & Empty & St) & Gx) Enter Body Good;pose proof(path_mapped _ _ _ _ M Visit)as Mx.
pose proof Enter as(vs & _ & L & _);rewrite(proj1 Mx)in L.
assert(KeysZ:forall k,List.In k (map strlit ["ev";"cur_cont";"evm_empty"]) ->FLOOKUP(globals z)k=FLOOKUP(globals x)k).
{ intros k In;pose proof((proj1(forallb_forall _ _))effect_handler_keys k In)as Ks.
exact(preserves_key_sound k 7 f ((proj1(forallb_forall _ _))Ks f(effect_member f Check)) vs p ls rt L (set_locals ls(dec_clock x)) z o (proj1 Mx) Body). }
split.
{ split;[unfold active_child;rewrite KeysZ by(cbn;auto);exact Ex|split;[rewrite KeysZ by(cbn;auto);exact Cur|split]].
- destruct Empty as(w & W);exists w;rewrite KeysZ by(cbn;auto);exact W.
- unfold stack_effect in Check;repeat rewrite orb_true_iff in Check;destruct Check as[[Slot|Pop]|Push].
+ exact(slot_helper_placed x z f args p ls rt ev o Slot Mx Ex St Enter Body).
+ apply bool_decide_spec in Pop;subst f.
assert(D:FLOOKUP guest_table(strlit "stack_pop")=Some([],(function_body guestFn_stack_pop,Comb[One;One;One;One])))by(vm_compute;reflexivity).
pose proof Enter as(vv & _ & Look & _);pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 Mx) D Look)as ->.
exact(stack_pop_placed (set_locals ls(dec_clock x)) z ev o Mx Fr Ex St Body Good).
+ apply bool_decide_spec in Push;subst f;destruct(stack_push_entry_width x args p ls rt (proj1 Mx) Enter)as(-> & Width);exact(stack_push_placed (set_locals ls(dec_clock x)) z ev o Mx Fr Ex St Width Body Good). }
unfold stack_effect in Check;repeat rewrite orb_true_iff in Check;destruct Check as[[Slot|Pop]|Push].
+ exact(slot_helper_lookup_handles x z f args p ls rt ev o bs pl rows n bo arr tx log builder msg fence first Slot Mx Ex Fr Gx Enter Body).
+ apply bool_decide_spec in Pop;subst f.
assert(D:FLOOKUP guest_table(strlit "stack_pop")=Some([],(function_body guestFn_stack_pop,Comb[One;One;One;One])))by(vm_compute;reflexivity).
pose proof Enter as(vv & _ & Look & _);pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 Mx) D Look)as ->.
exact(pop_lookup_handles (set_locals ls(dec_clock x)) z ev o bs pl rows n bo arr tx log builder msg fence first Mx Ex Fr (lookup_handles_data x (set_locals ls(dec_clock x)) bs pl rows n bo arr tx log builder msg fence first Gx eq_refl eq_refl eq_refl) Body Good).
+ apply bool_decide_spec in Push;subst f;destruct(stack_push_entry_width x args p ls rt (proj1 Mx) Enter)as(-> & Width).
exact(push_lookup_handles (set_locals ls(dec_clock x)) z ev o bs pl rows n bo arr tx log builder msg fence first Mx Fr Ex St Width (lookup_handles_data x (set_locals ls(dec_clock x)) bs pl rows n bo arr tx log builder msg fence first Gx eq_refl eq_refl eq_refl) Body Good).
Qed.
Lemma checked_indexed_regions (leaf:prog 64->bool) fuel:
mapped start ->frame_record ev ->
(forall p,leaf p=true ->preserves_phrase root start P p) ->
forall p,invariant_check (fun q=>leaf q ||checked_effects(effect_function stack_effect fuel)q)
(writes_or_reads(effect_function stack_effect fuel)) p=true ->preserves_phrase root start P p.
Proof.
intros M Fr Special p Check.
assert(T:forall x y,memory_globals y=memory_globals x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y)by(exact(fun x y=>indexed_stack_same_data x y ev rec bs pl rows n bo arr tx log builder msg fence first)).
refine(framed_invariant_check root start P T _ _ _ _ M p Check).
- intros q H;apply orb_true_iff in H as[Chosen|Old];[exact(Special q Chosen)|].
intros x r t At L Run Flow;exact(indexed_stack_phrase_flow q x t ev rec fuel r bs pl rows n bo arr tx log builder msg fence first Old (path_mapped _ _ _ _ M At) Fr L Run Flow).
- intros site f args H Here;apply orb_true_iff in H as[Read|Write].
+ intros x body ls rt r z At L Enter E Flow;pose proof(path_mapped _ _ _ _ M At)as Mx.
destruct Enter as(vs & A & Look & _);rewrite(proj1 Mx)in Look;pose proof(arithmetic_reader_sound 5 f Read vs body ls rt Look (set_locals ls(dec_clock x)) z r (proj1 Mx) E)as Eq.
exact(T x z Eq (proj1(evaluate_invariants _ _ _ _ E))(proj1(proj2(proj2(evaluate_invariants _ _ _ _ E)))) L).
+ exact(checked_function_invocation root start P T stack_effect (indexed_stack_writer M Fr) M fuel site f args Write Here).
Qed.
End Regions.
End Qz1903.

Module Qz1904.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz3 Qz5 Qz1 Qz2bf Qz2a5 Qz2b8 Qz90 Qz9df Qzd89 Qz39b Qze5 Qz46 Qzdb Qzd8a Qzd8d Qz251 Qz2a3 Qz1bf Qz1c5 Qz7e Qz50.
Open Scope N_scope.
Import Parameters.
Import Qzdef Qzd6b Qzd77 Qzde9 Qz17 Qz2f5 ProtectedGlobal Qz2b7 Qz162 Qz4b Qz1a3.
Import Qze5f Qz2d9.
Import Qz7f Qz1a8 Qz4fa Qzed3 Qz4f4 Qz4eb Qzdb Qz46.
Import Qzed4 Qzed6 Qzdff Qz1a2 Qz461 Qz31f Qzdf8 Qzdfe Qz45b Qz2ff Qz106 Qze2 Qz19d.
Import Qzed7 Qzed8 Qz2df Qz2b2 Qz1bf Qzed2 Qz10 Qzc Qz45f Qz51.
Import Qzede Qzedf Qzedb Qzedd.
Local Opaque guest_table guestAst evaluate dispatcher.
Import Qzf00 Qz50e.
Import Qzf1e Qzf1f Qzf22 Qzef9.
Import Qz466 Qz464 Qz9fd Qzf23 Qzf2e.
Import Qz11f8 Qz11f7 Qz11da.
Import Qz94d Qz1a5 Qz2cd Qz94b Qzedb Qz1903.
Import Qz484 Qz481 Qzf69 Qz11f6 Qz1be Qz11d3.
Lemma operand_indexed_invocation {F} (site:prog 64)(s:state 64 F)ev rec bs pl rows n bo arr tx log builder msg fence first f args cost:
operand_binding_price f=Some cost ->mapped s ->frame_record ev ->calls_here site f args ->
forall p ls rt r z,indexed_stack_state s ev rec bs pl rows n bo arr tx log builder msg fence first ->
Qz7e.entry_call s f args p ls rt ->evaluate(p,set_locals ls(dec_clock s))=(r,z) ->finish_or_error r ->
indexed_stack_state z ev rec bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros Price M Fr Here p ls rt r z Live Entry Body Good.
unfold operand_binding_price in Price;destruct(bool_decide(f=strlit "stack_pop"))eqn:Pop.
- apply bool_decide_spec in Pop;subst f;exact(indexed_stack_writer site s ev rec bs pl rows n bo arr tx log builder msg fence first M Fr site (strlit "stack_pop") args eq_refl Here s p ls rt r z (reached_root _ _) Live Entry Body Good).
- destruct(bool_decide(f=strlit "to_address_masked"))eqn:Mask;[apply bool_decide_spec in Mask;subst f|discriminate].
pose proof Entry as(vs & Args & Look & _);rewrite(proj1 M)in Look.
destruct r as[[| | | |v|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Good;subst;exfalso;exact(evm_safe_callee_sound 4 (strlit "to_address_masked") ltac:(vm_compute;reflexivity) vs p ls rt Look (set_locals ls(dec_clock s)) z ex (proj1 M) Body). }
assert(Fn:FLOOKUP guest_table(strlit "to_address_masked")=Some([(strlit "v",Comb[One;One;One;One])],(function_body guestFn_to_address_masked,One)))by(vm_compute;reflexivity).
destruct Live as((Ev & Cur & Empty & St) & Ix).
set(cont:=set_var (strlit "masked") v(set_locals(locals s)z)).
assert(At:binding_reaches s cont (strlit "masked")(strlit "to_address_masked")args)by(exists vs,p,ls,rt,v,z;rewrite(proj1 M);auto).
pose proof(operand_binding_lookup_handles s cont (strlit "masked")(strlit "to_address_masked")args ev 0 bs pl rows n bo arr tx log builder msg fence first eq_refl M Fr Ev At Ix)as Iz.
assert(Roof:w2n ev+280<=dimword 64)by(destruct Fr as(_ & Hi & _);change(w2n ev+280<=2965299200)in Hi;change(dimword 64)with 18446744073709551616;lia).
assert(L0:lookup_code (code s)(strlit "to_address_masked")vs=Some(p,(ls,rt)))by(now rewrite(proj1 M)).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 M) Fn L0)as ->.
destruct(to_address_masked_writes (set_locals ls(dec_clock s)) z ev v (proj1 M) Ev ltac:(lia) Body)as(Gl & Mem).
assert(Header:forall i,i<=232 ->gas_cell z ev i=gas_cell s ev i)by(intros;unfold gas_cell;apply Mem;left;rewrite frame_slot_offset by lia;lia).
split;[|exact(lookup_handles_data cont z bs pl rows n bo arr tx log builder msg fence first Iz eq_refl eq_refl eq_refl)].
split;[unfold active_child;rewrite Gl;exact Ev|split;[rewrite Gl;exact Cur|split;[unfold empty_word;rewrite Gl;exact Empty|]]].
destruct St as(base & sp & cap & fp & top & P & H & C & Rest);exists base,sp,cap,fp,top;rewrite !Header by lia;rewrite Gl;auto.
Qed.
End Qz1904.

Module Qz1905.
Import Qzd62.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz3 Qz5 Qz1 Qz2bf Qz2a5 Qz2b8 Qz90 Qz9df Qzd89 Qz39b Qze5 Qz46 Qzdb Qzd8a Qzd8d Qz251 Qz2a3 Qz1bf Qz1c5 Qz7e Qz50.
Open Scope N_scope.
Import Parameters.
Import Qzdef Qzd6b Qzd77 Qzde9 Qz17 Qz2f5 ProtectedGlobal Qz2b7 Qz162 Qz4b Qz1a3.
Import Qze5f Qz2d9.
Import Qz7f Qz1a8 Qz4fa Qzed3 Qz4f4 Qz4eb Qzdb Qz46.
Import Qzed4 Qzed6 Qzdff Qz1a2 Qz461 Qz31f Qzdf8 Qzdfe Qz45b Qz2ff Qz106 Qze2 Qz19d.
Import Qzed7 Qzed8 Qz2df Qz2b2 Qz1bf Qzed2 Qz10 Qzc Qz45f Qz51.
Import Qzede Qzedf Qzedb Qzedd.
Local Opaque guest_table guestAst evaluate dispatcher.
Import Qzf00 Qz50e.
Import Qzf1e Qzf1f Qzf22 Qzef9.
Import Qz466 Qz9fd Qzf23 Qzf2e.
Import Qz11f8 Qz11f7 Qz11da.
Import Qz94d Qz1a5 Qz2cd Qz94b Qzedb Qz1903.
Import Qz1904.
Import Qz464 Qzf02.
Fixpoint leading_pops (p:prog 64):N :=
match p with DecCall _ _ f _ q=>match operand_binding_price f with Some cost=>cost+leading_pops q|None=>0 end
|Seq a q=>if arithmetic_read_only(arithmetic_reader 3)a then leading_pops q else 0
|Dec _ _ _ q=>leading_pops q
| _=>0 end.
Lemma placed_height_bounds {F}(s:state 64 F)ev:placed_stack s ev ->stack_in_bounds s ev.
Proof. intros(base & h & cap & fp & top & _ & H & C & Le & Sz & _);unfold stack_in_bounds,cell_nat;rewrite H,C;cbn;lia. Qed.
Section Prefix.
Context {F:Type}(ev rec bs pl rows n bo arr tx log:word 64)(builder:builder_region)(msg fence first:word 64).
Local Definition P (s:state 64 F):=indexed_stack_state s ev rec bs pl rows n bo arr tx log builder msg fence first.
Lemma short_pop_prefix p:forall (s t:state 64 F)r,mapped s ->frame_record ev ->P s ->cell_nat s ev 16<leading_pops p ->
evaluate(p,s)=(r,t) ->finish_or_error r ->P t.
Proof.
induction p;intros st t r M Fr Live Short E Flow;try solve[change(cell_nat st ev 16<0)in Short;lia].
{ lazymatch type of E with evaluate(Dec _ _ ?expr ?q,_)=_ =>
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;destruct(eval st expr)as[v|]eqn:Read in E;[|injection E as <- <-;contradiction];
destruct(bool_decide _)in E;[|injection E as <- <-;contradiction];
lazymatch type of E with context[evaluate(q,?entry)]=>set(en:=entry)in E end;
destruct(evaluate(q,en))as[o last]eqn:Tail in E;injection E as <- <-;
pose proof(IHp en last o M Fr (indexed_stack_transfer st en ev rec bs pl rows n bo arr tx log builder msg fence first eq_refl Live) Short Tail Flow)as Out;
match goal with |- P ?dst=>exact(indexed_stack_transfer last dst ev rec bs pl rows n bo arr tx log builder msg fence first eq_refl Out) end end. }
{ lazymatch type of E with evaluate(Seq ?a ?b,_)=_=>
cbn[leading_pops]in Short;destruct(arithmetic_read_only(arithmetic_reader 3)a)eqn:R in Short;[|lia];
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E;
destruct(evaluate(a,st))as[o u]eqn:A in E;
pose proof(arithmetic_read_only_sound _ (arithmetic_reader_sound 3) a R st u o (proj1 M) A)as Same;
pose proof(mapped_preserved _ _ _ _ A M)as Mu;
pose proof(indexed_stack_same_data st u ev rec bs pl rows n bo arr tx log builder msg fence first Same ltac:(now rewrite(proj2 Mu),(proj2 M)) (evaluated_byte_order _ _ _ _ A) Live)as Lu;
assert(H:cell_nat u ev 16=cell_nat st ev 16)by(unfold cell_nat,gas_cell;now rewrite (f_equal fst Same:memory u=memory st));
destruct o;[injection E as <- <-;exact Lu|apply(IHp2 u t r Mu Fr Lu ltac:(lia) E Flow)] end. }
cbn[leading_pops]in Short;destruct(operand_binding_price m0)as[cost|]eqn:Price in Short;[|lia].
set(site:=DecCall m s m0 l p).
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;destruct(extra.OPT_MMAP _ _)as[vs|]eqn:Args in E;[|injection E as <- <-;contradiction].
destruct(lookup_code _ _ _)as[[body0[ls rt]]|]eqn:L;[|injection E as <- <-;contradiction].
destruct(clock st=?0)eqn:Clock in E;[injection E as <- <-;contradiction|apply N.eqb_neq in Clock];rewrite fix_clock_evaluate in E.
destruct(evaluate(body0,set_locals ls(dec_clock st)))as[o u]eqn:Body.
assert(Entry:Qz7e.entry_call st m0 l body0 ls rt)by(exists vs;auto).
assert(Kept:finish_or_error o ->P u).
{ exact(operand_indexed_invocation site st ev rec bs pl rows n bo arr tx log builder msg fence first m0 l cost Price M Fr (conj eq_refl eq_refl) body0 ls rt o u Live Entry Body). }
destruct o as[[| | | |v|tag ex|evt]|];try solve[injection E as <- <-;contradiction].
- destruct(_ && _)%bool in E;[|injection E as <- <-;contradiction].
set(cont:=set_var m v(set_locals(locals st)u)).
assert(At:binding_reaches st cont m m0 l)by(exists vs,body0,ls,rt,v,u;auto).
destruct(operand_binding_height st cont m m0 l ev cost Price M Fr (proj1(proj1 Live)) (placed_height_bounds st ev (proj2(proj2(proj2(proj1 Live))))) At)as(_ & _ & Height & _).
change(evaluate(p,cont))with(evaluate(p,set_var m v(set_locals(locals st)u)))in E;fold cont in E.
destruct(evaluate(p,cont))as[o last]eqn:Tail in E;injection E as <- <-.
assert(Next:P cont)by(exact(indexed_stack_transfer u cont ev rec bs pl rows n bo arr tx log builder msg fence first eq_refl (Kept Logic.I))).
pose proof(IHp cont last o (mapped_preserved _ _ _ _ Body M) Fr Next ltac:(lia) Tail Flow)as Last.
match goal with |- P ?dst=>exact(indexed_stack_transfer last dst ev rec bs pl rows n bo arr tx log builder msg fence first eq_refl Last)end.
- injection E as <- <-;match goal with |- P ?dst=>exact(indexed_stack_transfer u dst ev rec bs pl rows n bo arr tx log builder msg fence first eq_refl (Kept Flow))end.
Qed.
End Prefix.
End Qz1905.

Module Qz1906.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz3 Qz5 Qz1 Qz2bf Qz2a5 Qz2b8 Qz90 Qz9df Qzd89 Qz39b Qze5 Qz46 Qzdb Qzd8a Qzd8d Qz251 Qz2a3 Qz1bf Qz1c5 Qz7e Qz50.
Open Scope N_scope.
Import Parameters.
Import Qzdef Qzd6b Qzd77 Qzde9 Qz17 Qz2f5 ProtectedGlobal Qz2b7 Qz162 Qz4b Qz1a3.
Import Qze5f Qz2d9.
Import Qz7f Qz1a8 Qz4fa Qzed3 Qz4f4 Qz4eb Qzdb Qz46.
Import Qzed4 Qzed6 Qzdff Qz1a2 Qz461 Qz31f Qzdf8 Qzdfe Qz45b Qz2ff Qz106 Qze2 Qz19d.
Import Qzed7 Qzed8 Qz2df Qz2b2 Qz1bf Qzed2 Qz10 Qzc Qz45f Qz51.
Import Qzede Qzedf Qzedb Qzedd.
Local Opaque guest_table guestAst evaluate dispatcher.
Import Qzf00.
Import Qzf02 Qz50d Qz509 Qz718 Qz50b Qz1ad Qzf03 Qz64 Qz50e.
Import Qz4eb Qz4f0 Qzd8 Qze4 Qz4ed Qzedb Qz4d Qz3c Qza4.
Import asm.
Import lemmas.
Import Qzf23 Qzf1e Qzf04.
Import Qz11f8 Qz11f6.
Lemma indexed_pc_store {F}(s t:state 64 F)ev rec a e r bs pl rows n bo arr tx log builder msg fence first:
frame_record ev ->eval s a=Some(ValWord(ev+n2w 0)%w) ->(forall v,eval s e=Some v ->exists w,v=ValWord w) ->
indexed_stack_state s ev rec bs pl rows n bo arr tx log builder msg fence first ->evaluate(panLang.Store a e,s)=(r,t) ->
indexed_stack_state t ev rec bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros Fr A Width ((V & C & B & Stack) & G) E;pose proof(proj1 Fr)as Low;pose proof(proj1(proj2 Fr))as Top;change(w2n ev+280<=2965299200)in Top.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros;rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);reflexivity).
destruct(bounded_store_effect a e s t r (ev+n2w 0)%w 8 A ltac:(rewrite Off by lia;change(dimword 64)with 18446744073709551616;lia) ltac:(intros v Read;destruct(Width v Read)as(w & ->);cbn;lia) E)as(Gl & Keep).
split.
{ split;[unfold active_child;now rewrite Gl|split;[now rewrite Gl|split;[unfold empty_word in *;now rewrite Gl|]]].
destruct Stack as(base & h & cap & fp & top & Fields);exists base,h,cap,fp,top;unfold gas_cell in *;rewrite Gl,!Keep;try exact Fields.
all:right;rewrite !Off by lia;lia. }
pose proof(evaluate_invariants _ _ _ _ E)as(Dom & _ & Byte & _).
apply(lookup_handles_heap_words s t bs pl rows n bo arr tx log builder msg fence first G);try assumption.
- intros;now rewrite Gl.
- intros;apply Keep;left;rewrite Off by lia;lia.
Qed.
End Qz1906.

Module Qz1907.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz3 Qz5 Qz1 Qz2bf Qz2a5 Qz2b8 Qz90 Qz9df Qzd89 Qz39b Qze5 Qz46 Qzdb Qzd8a Qzd8d Qz251 Qz2a3 Qz1bf Qz1c5 Qz7e Qz50.
Open Scope N_scope.
Import Parameters.
Import Qzdef Qzd6b Qzd77 Qzde9 Qz17 Qz2f5 ProtectedGlobal Qz2b7 Qz162 Qz4b Qz1a3.
Import Qze5f Qz2d9.
Import Qz7f Qz1a8 Qz4fa Qzed3 Qz4f4 Qz4eb Qzdb Qz46.
Import Qzed4 Qzed6 Qzdff Qz1a2 Qz461 Qz31f Qzdf8 Qzdfe Qz45b Qz2ff Qz106 Qze2 Qz19d.
Import Qzed7 Qzed8 Qz2df Qz2b2 Qz1bf Qzed2 Qz10 Qzc Qz45f Qz51.
Import Qzede Qzedf Qzedb Qzedd.
Local Opaque guest_table guestAst evaluate dispatcher.
Import Qzf00.
Import Qzf02 Qz50d Qz509 Qz718 Qz50b Qz1ad Qzf03 Qz64 Qz50e.
Import Qz4eb Qz4f0 Qzd8 Qze4 Qz4ed Qzedb Qz4d Qz3c Qza4.
Import asm.
Import lemmas.
Import Qzf23 Qzf1e Qzf04.
Import Qzf2c Qzf2d Qzf2f Qz466 Qz4c5 Qz4bf Qz2f4 Qz4c4 Qz2bf.
Definition jump_body (conditional:bool):prog 64:=function_body(if conditional then guestFn_op_jumpi else guestFn_op_jump).
Definition jump_dest_write(p:prog 64):bool:=match p with panLang.Store addr (RField 0 (Var Local k))=>
match frame_offset addr with Some w=>bool_decide(w=n2w 0) && bool_decide(k=strlit "dest")|_=>false end|_=>false end.
Definition jump_dest_helpers:=member_name(map strlit ["stack_pop";"charge_gas";"is_valid_jumpdest";"pc_add";"u256_is_zero"]).
Example jump_helpers_exclude_dest:forallb(excluded_entry jump_dest_write jump_dest_helpers)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Example jump_scoped_dest conditional:projection_store_scope jump_dest_write jump_dest_helpers FEMPTY(jump_body conditional)=true.
Proof. destruct conditional;vm_compute;reflexivity. Qed.
Example jump_checked_dest conditional:invariant_check (fun q=>jump_dest_write q ||checked_effects(effect_function stack_effect 2)q)(writes_or_reads(effect_function stack_effect 2))(jump_body conditional)=true.
Proof. destruct conditional;vm_compute;reflexivity. Qed.
Lemma jump_mark_shape p:jump_dest_write p=true ->p=panLang.Store(gas_addr(strlit "ev")0)(RField 0(Var Local(strlit "dest"))).
Proof.
destruct p;cbn[jump_dest_write];try discriminate.
lazymatch goal with |-context[match ?e with _=>_ end]=>destruct e end;try discriminate.
repeat first[match goal with |-context[match ?v with _=>_ end]=>destruct v eqn:? end|discriminate];intro H;apply andb_true_iff in H as(W & D);apply bool_decide_spec in W,D;subst.
match goal with A:frame_offset _=Some _ |- _=>unfold frame_offset in A;
repeat first[discriminate A|match type of A with context[if bool_decide ?Q then _ else _]=>destruct(bool_decide Q)eqn:K in A;[apply bool_decide_spec in K;subst|discriminate A]end|match type of A with context[match ?x with _=>_ end]=>destruct x end];injection A as ->;reflexivity end.
Qed.
Import Qz11f8 Qz1906 Qz1903.
Theorem jump_body_indexed {F} conditional(s t:state 64 F)ev rec r bs pl rows n bo arr tx log builder msg fence first:
mapped s ->frame_record ev ->indexed_stack_state s ev rec bs pl rows n bo arr tx log builder msg fence first ->
evaluate(jump_body conditional,s)=(r,t) ->launch_flow r ->indexed_stack_state t ev rec bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros M Fr L Run Flow.
refine(checked_indexed_regions _ s ev rec bs pl rows n bo arr tx log builder msg fence first jump_dest_write 2 M Fr _ _ (jump_checked_dest conditional) s r t(reached_root _ _) L Run Flow).
intros q Ch x res y At Live E Good;pose proof(jump_mark_shape q Ch)as ->.
pose proof(proj1(proj1 Live))as Ev.
refine(indexed_pc_store x y ev rec _ _ res bs pl rows n bo arr tx log builder msg fence first Fr (gas_address_eval x _ ev 0 Ev) _ Live E).
exact(scoped_projection_stores jump_dest_write jump_dest_helpers jump_helpers_exclude_dest (jump_body conditional) FEMPTY (jump_scoped_dest conditional) s x _ _ (proj1 M) ltac:(intros k sh Bad;discriminate Bad) At Ch).
Qed.
End Qz1907.

Module Qz1908.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz7e Qz1d Qz17 Qz993 Qz6af Qz6b0 Qz681 Qz52c Qz162 Qz4b Qz50 Qz183 Qz1 Qz67b Qz67d Qz46 Qzdb.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz655 Qz5c5 Qz525 Qz67a Qz5ce Qz64b Qz649 Qz5c4.
Import Qz17c Qz161 Qz972 Qz973 Qz4c Qz5c9 Qz5cd Qz5c7 Qz186 Qz562.
Import lemmas.
Import Qz684 Qz2a0 Qz3a7 Qz63 Qz163 Qz5c7.
Import panLang.
Import Qz994 Qz67d Qz66d Qz2f5 Qz974.
Import Parameters.
Import alignment.
Import Qz4d2 Qz4be Qz9b6 Qz9b7 Qz9b8 Qz4d1 Qz889.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import Qz9c3 Qz67b Qz67a.
Import Qz159 Qz1a2 Qzcfd Qzae8 Qz464 Qz51 Qz19d Qz2ff Qz17e Qzae6 Qz4d0 Qz196 Qza12.
Local Abbreviation getcode:=(function_body guestFn_get_code).
Import Qzcfe Qz9f2 Qza4.
Import Qzd0a Qzd04.
Import Qze6d Qzb06.
Import Qze6e.
Import Qzde7 Qzdf9 Qze6f Qzd6a Qz9ec.
Import Qze70 Qzd63.
Import Qz113c Qz351 Qz4ca.
Import Qzf17 Qzf73 Qzded Qz161.
Import Qz9fd Qzd66 Qze51.
Import Qz9f7 Qzf80 Qze1d Qzd6b.
Import Qz1153 Qz1154.
Import Qz1155.
Import Qze58 Qzefa Qzf76 Qzf81 Qzf78 Qze55.
Import Qz1158 Qz6b5.
Import Qz1159.
Import Qzd82 Qzefd Qzc30 Qzd64.
Import Qz115a Qz115b.
Import Qzd6c Qz11d3 Qz1192 Qz11a3 Qz843.
Import Qz11d4 Qze9d.
Import Qz11f5 Qzf1e Qzdea Qze5f.
Lemma lookup_handles_below_heap {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp:
heap_ptr_at s hp ->heap_ptr_at t hp ->lookup_handles s bs pl rows n bo arr tx log builder msg fence first ->
(forall k,List.In k table_global_keys ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->
memaddrs t=memaddrs s ->be t=be s ->(forall addr,w2n addr+8<=w2n hp ->memory t addr=memory s addr) ->
lookup_handles t bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros Pin P ((Rt & Cache & Idx) & Handles) Keys D B Keep.
pose proof Rt as(h & _ & _ & _ & H & Al & Lim & _ & _ & _ & Top & End & _).
unfold heap_ptr_at in H;rewrite Pin in H;injection H as <-.
split;[split;[apply(runtime_message_frame s t bs pl rows n bo arr tx log builder msg fence first hp hp Rt Pin P Al (conj(N.le_refl _)Lim));try assumption;apply Keys;cbn;auto|eapply(bounded_message_indexes s t bs pl rows n bo arr tx log builder msg fence first hp hp);try eassumption;[apply N.le_refl|intros;now apply Keep]]|].
assert(Slots:forall j,j+8<=176 ->load_table(memory t)msg j=load_table(memory s)msg j).
{ intros j Off;unfold load_table;rewrite Keep;[reflexivity|rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia]. }
unfold ordered_message_handles in *;rewrite !Slots by lia;exact Handles.
Qed.
End Qz1908.

Module Qz1909.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz3 Qz5 Qz1 Qz2bf Qz2a5 Qz2b8 Qz90 Qz9df Qzd89 Qz39b Qze5 Qz46 Qzdb Qzd8a Qzd8d Qz251 Qz2a3 Qz1bf Qz1c5 Qz7e Qz50.
Open Scope N_scope.
Import Parameters.
Import Qzdef Qzd6b Qzd77 Qzde9 Qz17 Qz2f5 ProtectedGlobal Qz2b7 Qz162 Qz4b Qz1a3.
Import Qze5f Qz2d9.
Import Qz7f Qz1a8 Qz4fa Qzed3 Qz4f4 Qz4eb Qzdb Qz46.
Import Qzed4 Qzed6 Qzdff Qz1a2 Qz461 Qz31f Qzdf8 Qzdfe Qz45b Qz2ff Qz106 Qze2 Qz19d.
Import Qzed7 Qzed8 Qz2df Qz2b2 Qz1bf Qzed2 Qz10 Qzc Qz45f Qz51.
Import Qzede Qzedf Qzedb Qzedd.
Local Opaque guest_table guestAst evaluate dispatcher.
Import Qzf00.
Import Qzf02 Qz50d Qz509 Qz718 Qz50b Qz1ad Qza4 Qzf03 Qz64 Qz50e.


Import Qzf23 Qzf1e Qzdea Qzf1b Qzd6c Qzefc Qzf0a.
Import Qzf31.
Example calldata_end_checked:checked_effects(effect_function stack_effect 2)calldata_push_end=true.
Proof. vm_compute;reflexivity. Qed.
Import Qz11f8 Qz1908 Qz11d3.
Theorem calldata_suffix_indexed {F}(s t:state 64 F)ev rec r bs pl rows n bo arr tx log builder msg fence first:
mapped s ->frame_record ev ->
indexed_stack_state s ev rec bs pl rows n bo arr tx log builder msg fence first ->evaluate(calldata_suffix,s)=(r,t) ->finish_or_error r ->
indexed_stack_state t ev rec bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros M Fr Live Run Good;pose proof Live as((V & C & B & Stack) & Ix).
pose proof Ix as((G & _ ) & _).
pose proof G as(hp & old & fresh & warm & Hp & Al & Hi & _).
assert(Buf:exists (x last:state 64 F),be x=be s /\mapped x /\memory x=memory s /\globals x=globals s |+ (strlit "heap_ptr",ValWord(heap_next hp(n2w 32))) /\
has_word x(strlit "mark")hp /\has_word x(strlit "tmp")hp /\
w2n hp+32<=w2n heap_limit /\evaluate(calldata_buffer,x)=(r,last) /\memory_globals t=memory_globals last).
{ destruct r as[[| | | |v|tag ex|evt]|];try contradiction;[exact(calldata_buffer_allocated_order s t hp v M Hp Hi Run)|change(tag=strlit "EvmErr")in Good;subst tag;exact(calldata_alloc_exception_order s t hp ex M Hp Hi Run)]. }
destruct Buf as(x & last & Bx & Mx & Mem & Gx & Mk & Tmp & Fit & Buf & End).
assert(Tail:exists u z,be u=be x /\mapped u /\globals u=globals x |+ (strlit "heap_ptr",ValWord hp) /\unchanged_around_bytes x u(w2n hp)32 /\evaluate(calldata_push_end,u)=(r,z) /\memory_globals last=memory_globals z).
{ destruct r as[[| | | |v|tag ex|evt]|];try contradiction;[exact(calldata_buffer_return_order x last hp hp v Mx Tmp Mk ltac:(pose proof(w2n_lt heap_limit);lia) Buf)|change(tag=strlit "EvmErr")in Good;subst tag;exact(calldata_buffer_exception_order x last hp hp ex Mx Tmp Mk ltac:(pose proof(w2n_lt heap_limit);lia) Buf)]. }
destruct Tail as(u & z & Bu & Mu & Gu & Outside & Tail & Last).
assert(Gl:globals u=globals s)by(rewrite Gu,Gx,FUPDATE_EQ;apply fmap_eq_flookup;intro key;rewrite FLOOKUP_UPDATE;destruct(decide _)as[E|];[subst key;symmetry;exact Hp|reflexivity]).
assert(Upper:forall i,i<=232 ->gas_cell u ev i=gas_cell s ev i).
{ intros i I;unfold gas_cell;rewrite Outside;[rewrite Mem;reflexivity|right].
destruct Fr as(Low & Top & _);change(w2n ev+280<=2965299200)in Top;rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);change(w2n heap_limit)with scratchStart in Fit;lia. }
assert(Lu:indexed_stack_state u ev rec bs pl rows n bo arr tx log builder msg fence first).
{ split.
{ split;[unfold active_child;now rewrite Gl|split;[now rewrite Gl|split;[unfold empty_word in *;now rewrite Gl|]]].
destruct Stack as(base & h & cap & fp & top & Facts);exists base,h,cap,fp,top;rewrite !Upper by lia;rewrite Gl;exact Facts. }
apply(lookup_handles_below_heap s u bs pl rows n bo arr tx log builder msg fence first hp Hp);[unfold heap_ptr_at;now rewrite Gl|exact Ix|intros;now rewrite Gl|now rewrite(proj2 Mu),(proj2 M)|congruence|intros addr Bound;rewrite Outside by(left;exact Bound);now rewrite Mem]. }
pose proof(indexed_stack_phrase_flow calldata_push_end u z ev rec 2 r bs pl rows n bo arr tx log builder msg fence first calldata_end_checked Mu Fr Lu Tail ltac:(destruct r as[[| | | |v|tag ex|evt]|];exact Good || contradiction))as Lz.
apply(indexed_stack_same_data z t ev rec bs pl rows n bo arr tx log builder msg fence first (eq_trans End Last));[rewrite(proj2(mapped_preserved _ _ _ _ Run M)),(proj2(mapped_preserved _ _ _ _ Tail Mu));reflexivity|rewrite(evaluated_byte_order _ _ _ _ Run),(evaluated_byte_order _ _ _ _ Tail);congruence|exact Lz].
Qed.
End Qz1909.

Module Qz190a.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz3 Qz5 Qz1 Qz2bf Qz2a5 Qz2b8 Qz90 Qz9df Qzd89 Qz39b Qze5 Qz46 Qzdb Qzd8a Qzd8d Qz251 Qz2a3 Qz1bf Qz1c5 Qz7e Qz50.
Open Scope N_scope.
Import Parameters.
Import Qzdef Qzd6b Qzd77 Qzde9 Qz17 Qz2f5 ProtectedGlobal Qz2b7 Qz162 Qz4b Qz1a3.
Import Qze5f Qz2d9.
Import Qz7f Qz1a8 Qz4fa Qzed3 Qz4f4 Qz4eb Qzdb Qz46.
Import Qzed4 Qzed6 Qzdff Qz1a2 Qz461 Qz31f Qzdf8 Qzdfe Qz45b Qz2ff Qz106 Qze2 Qz19d.
Import Qzed7 Qzed8 Qz2df Qz2b2 Qz1bf Qzed2 Qz10 Qzc Qz45f Qz51.
Import Qzede Qzedf Qzedb Qzedd.
Local Opaque guest_table guestAst evaluate dispatcher.
Import Qzf00.
Import Qzf02 Qz50d Qz509 Qz718 Qz50b Qz1ad Qza4 Qzf03 Qz64 Qz50e.


Import Qzf23 Qzf1e Qzdea Qzf1b Qzd6c Qzefc Qzf0a.
Import Qzf31.
Import Qz1b Qzf32 Qzf2f Qzf33 Qz4ef Qz466 Qz25a.
Local Definition chosen_calldata (p:prog 64):bool:=if classical_dec(p=calldata_suffix) then true else false.
Local Definition data_leaf p:=chosen_calldata p ||checked_effects(effect_function stack_effect 2)p.
Local Definition data_call:=writes_or_reads(effect_function stack_effect 2).
Lemma calldata_load_checked:invariant_check data_leaf data_call (function_body guestFn_op_calldataload)=true.
Proof.
cbn[function_body guestFn_op_calldataload body];apply checked_binding_node;[vm_compute;reflexivity|apply checked_sequence_node].
- apply checked_leaf_node;unfold data_leaf;apply Bool.orb_true_iff;right;vm_compute;reflexivity.
- apply checked_declaration_node,checked_binding_node;[vm_compute;reflexivity|].
change(invariant_check data_leaf data_call calldata_suffix=true);apply checked_leaf_node;unfold data_leaf,chosen_calldata;destruct(classical_dec _);[reflexivity|contradiction].
Qed.
Lemma calldata_suffix_exits {F}(s t:state 64 F):evaluate(calldata_suffix,s)<>(None,t).
Proof.
intro E;unfold calldata_suffix in E;cbn[function_body guestFn_op_calldataload body]in E.
destruct(bind_done_state _ _ _ _ _ s t E)as(vs & p & ls & rt & v & u & z & _ & _ & _ & E1 & _).
destruct(bind_done_state _ _ _ _ _ _ _ E1)as(vs2 & p2 & ls2 & rt2 & v2 & u2 & z2 & _ & _ & _ & E2 & _).
destruct(seq_done _ _ _ _ E2)as(mid & _ & E3).
destruct(bind_done_state _ _ _ _ _ _ _ E3)as(vs3 & p3 & ls3 & rt3 & v3 & u3 & z3 & _ & _ & _ & E4 & _).
lazymatch type of E4 with evaluate(?p,?u)=_=>exact(no_fallthrough p eq_refl u z3 E4)end.
Qed.
Import Qz11f8 Qz1909 Qz1903.
Theorem calldata_load_indexed {F}(s t:state 64 F)ev rec r bs pl rows n bo arr tx log builder msg fence first:
mapped s ->frame_record ev ->indexed_stack_state s ev rec bs pl rows n bo arr tx log builder msg fence first ->
evaluate(function_body guestFn_op_calldataload,s)=(r,t) ->launch_flow r ->indexed_stack_state t ev rec bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros M Fr L Run Flow;set(prog:=function_body guestFn_op_calldataload)in *.
refine(checked_indexed_regions prog s ev rec bs pl rows n bo arr tx log builder msg fence first chosen_calldata 2 M Fr _ prog calldata_load_checked s r t (reached_root _ _) L Run Flow).
intros q Ch x res y At Live E Good;unfold chosen_calldata in Ch;destruct(classical_dec _)as[->|];[|discriminate].
destruct res as[o|];[|exfalso;exact(calldata_suffix_exits x y E)].
apply(calldata_suffix_indexed x y ev rec (Some o) bs pl rows n bo arr tx log builder msg fence first (path_mapped _ _ _ _ M At) Fr Live E);destruct o;exact Good || contradiction.
Qed.
End Qz190a.

Module Qz190b.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz3 Qz5 Qz1 Qz2bf Qz2a5 Qz2b8 Qz90 Qz9df Qzd89 Qz39b Qze5 Qz46 Qzdb Qzd8a Qzd8d Qz251 Qz2a3 Qz1bf Qz1c5 Qz7e Qz50.
Open Scope N_scope.
Import Parameters.
Import Qzdef Qzd6b Qzd77 Qzde9 Qz17 Qz2f5 ProtectedGlobal Qz2b7 Qz162 Qz4b Qz1a3.
Import Qze5f Qz2d9.
Import Qz7f Qz1a8 Qz4fa Qzed3 Qz4f4 Qz4eb Qzdb Qz46.
Import Qzed4 Qzed6 Qzdff Qz1a2 Qz461 Qz31f Qzdf8 Qzdfe Qz45b Qz2ff Qz106 Qze2 Qz19d.
Import Qzed7 Qzed8 Qz2df Qz2b2 Qz1bf Qzed2 Qz10 Qzc Qz45f Qz51.
Import Qzede Qzedf Qzedb Qzedd.
Local Opaque guest_table guestAst evaluate dispatcher.
Import Qzef8.
Import Qzf1e Qzf24 Qzf23 Qzef9.
Import Qz126 Qzf25 Qz125 Qz4e9.
Import Qzf30 Qzf34 Qzf35 Qzf36 Qzf2b.
Import Qzf37 Qz1907 Qz190a Qz1400 Qz1204 Qz1203 Qz11f8.
Theorem indexed_load_jump_byte_frame {F}(s t:state 64 F)ev rec b bs pl rows n bo arr tx log builder msg fence first:
load_jump_byte_check b=true ->eval s frame_opcode_fetch=Some(ValWord(n2w b)) ->mapped s ->frame_record ev ->
scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->indexed_stack_state s ev rec bs pl rows n bo arr tx log builder msg fence first ->
evaluate(frame_dispatch_call,s)=(None,t) ->indexed_stack_state t ev rec bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros C Fetch M Fr Low Gap Live Call;apply orb_true_iff in C as[New|Old];[|exact(indexed_byte_frame s t ev rec b bs pl rows n bo arr tx log builder msg fence first Old Fetch M Fr Low Gap Live Call)].
apply(indexed_handler_frame_call s t ev rec (n2w b) bs pl rows n bo arr tx log builder msg fence first Fetch M Fr Low Gap Live);[|exact Call].
intros z r Run Flow;set(en:=dispatch_entry s(n2w b))in *.
pose proof(indexed_stack_transfer s en ev rec bs pl rows n bo arr tx log builder msg fence first eq_refl Live)as Le.
unfold load_or_jump in New;repeat rewrite orb_true_iff in New;destruct New as[[E|E]|E];apply N.eqb_eq in E;subst b.
- apply(nullary_indexed_dispatch en z (n2w 53)(strlit "op_calldataload")(function_body guestFn_op_calldataload) ev rec r bs pl rows n bo arr tx log builder msg fence first);try exact Run;try exact Flow;try exact M;try exact Le.
+ vm_compute;eexists;reflexivity.
+ unfold lookup_code; match goal with |- context[FLOOKUP guest_table ?f] => match goal with |- _=Some(?p,_) => assert(H:FLOOKUP guest_table f=Some([],(p,One))) by (vm_compute;reflexivity);rewrite H end end.
match goal with |- context[bool_decide ?P]=>assert(B:bool_decide P=true) by (apply bool_decide_spec;repeat constructor);rewrite B end;reflexivity.
+ reflexivity.
+ intros u result Body Good;set(entry:=set_locals FEMPTY(dec_clock en))in *;apply(calldata_load_indexed entry u ev rec result bs pl rows n bo arr tx log builder msg fence first M Fr (indexed_stack_transfer en entry ev rec bs pl rows n bo arr tx log builder msg fence first eq_refl Le) Body);destruct result as[[| | | |v|tag ex|evt]|];exact Good || contradiction.
- apply(nullary_indexed_dispatch en z (n2w 86)(strlit "op_jump")(jump_body false) ev rec r bs pl rows n bo arr tx log builder msg fence first);try exact Run;try exact Flow;try exact M;try exact Le.
+ vm_compute;eexists;reflexivity.
+ unfold lookup_code; match goal with |- context[FLOOKUP guest_table ?f] => match goal with |- _=Some(?p,_) => assert(H:FLOOKUP guest_table f=Some([],(p,One))) by (vm_compute;reflexivity);rewrite H end end.
match goal with |- context[bool_decide ?P]=>assert(B:bool_decide P=true) by (apply bool_decide_spec;repeat constructor);rewrite B end;reflexivity.
+ reflexivity.
+ intros u result Body Good;set(entry:=set_locals FEMPTY(dec_clock en))in *;apply(jump_body_indexed false entry u ev rec result bs pl rows n bo arr tx log builder msg fence first M Fr (indexed_stack_transfer en entry ev rec bs pl rows n bo arr tx log builder msg fence first eq_refl Le) Body);destruct result as[[| | | |v|tag ex|evt]|];exact Good || contradiction.
- apply(nullary_indexed_dispatch en z (n2w 87)(strlit "op_jumpi")(jump_body true) ev rec r bs pl rows n bo arr tx log builder msg fence first);try exact Run;try exact Flow;try exact M;try exact Le.
+ vm_compute;eexists;reflexivity.
+ unfold lookup_code; match goal with |- context[FLOOKUP guest_table ?f] => match goal with |- _=Some(?p,_) => assert(H:FLOOKUP guest_table f=Some([],(p,One))) by (vm_compute;reflexivity);rewrite H end end.
match goal with |- context[bool_decide ?P]=>assert(B:bool_decide P=true) by (apply bool_decide_spec;repeat constructor);rewrite B end;reflexivity.
+ reflexivity.
+ intros u result Body Good;set(entry:=set_locals FEMPTY(dec_clock en))in *;apply(jump_body_indexed true entry u ev rec result bs pl rows n bo arr tx log builder msg fence first M Fr (indexed_stack_transfer en entry ev rec bs pl rows n bo arr tx log builder msg fence first eq_refl Le) Body);destruct result as[[| | | |v|tag ex|evt]|];exact Good || contradiction.
Qed.
End Qz190b.

Module Qz190c.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz3 Qz5 Qz1 Qz2bf Qz2a5 Qz2b8 Qz90 Qz9df Qzd89 Qz39b Qze5 Qz46 Qzdb Qzd8a Qzd8d Qz251 Qz2a3 Qz1bf Qz1c5 Qz7e Qz50.
Open Scope N_scope.
Import Parameters.
Import Qzdef Qzd6b Qzd77 Qzde9 Qz17 Qz2f5 ProtectedGlobal Qz2b7 Qz162 Qz4b Qz1a3.
Import Qze5f Qz2d9.
Import Qz7f Qz1a8 Qz4fa Qzed3 Qz4f4 Qz4eb Qzdb Qz46.
Import Qzed4 Qzed6 Qzdff Qz1a2 Qz461 Qz31f Qzdf8 Qzdfe Qz45b Qz2ff Qz106 Qze2 Qz19d.
Import Qzed7 Qzed8 Qz2df Qz2b2 Qz1bf Qzed2 Qz10 Qzc Qz45f Qz51.
Import Qzede Qzedf Qzedb Qzedd.
Local Opaque guest_table guestAst evaluate dispatcher.
Import Qzef8.
Import Qzf1e Qzf24 Qzf23 Qzef9.
Import Qz126 Qzf25 Qz125 Qz4e9.
Import Qzf30 Qzf34 Qzf35 Qzf36 Qzf2b.
Import Qzf37 Qz1907 Qz190a Qz1400 Qz1204 Qz1203 Qz11f8.
Import Qz190b Qz13f1 Qz13f7.
Import Qz1905 Qz2cd.
Definition operand_handler (p:prog 64):option (mlstring*list(exp 64)):=
match p with Seq(panLang.Call(Some(None,None)) f args)(panLang.Return(panLang.Const w))=>if bool_decide(w=n2w 0)then Some(f,args) else None|_=>None end.
Lemma operand_handler_sound p f args:operand_handler p=Some(f,args) ->p=Seq(panLang.Call(Some(None,None))f args)(panLang.Return(panLang.Const(n2w 0))).
Proof.
destruct p;cbn[operand_handler];try discriminate;destruct p1;try discriminate.
repeat first[discriminate|match goal with |-context[if bool_decide ?Q then _ else _]=>destruct(bool_decide Q)eqn:Z;[apply bool_decide_spec in Z;subst;intros[= <- <-];reflexivity|discriminate] end|match goal with |-context[match ?x with _=>_ end]=>destruct x end].
Qed.
Definition forwarded_count (p:prog 64):N:=
match operand_handler p with Some(f,_)=>match FLOOKUP guest_table f with Some(_, (b,_))=>leading_pops b|_=>0 end|_=>0 end.
Lemma forwarded_short {F}(en z:state 64 F)p ev rec r bs pl rows n bo arr tx log builder msg fence first:
cell_nat en ev 16<forwarded_count p ->mapped en ->frame_record ev ->indexed_stack_state en ev rec bs pl rows n bo arr tx log builder msg fence first ->
evaluate(p,en)=(r,z) ->finish_or_error r ->indexed_stack_state z ev rec bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros Short M Fr Live Run Good;unfold forwarded_count in Short;destruct(operand_handler p)as[[f args]|]eqn:Shape;[apply operand_handler_sound in Shape;subst p|lia].
destruct(FLOOKUP guest_table f)as[[params[p sh]]|]eqn:Fn;[|lia].

rewrite(evaluate_eqn(Seq _ _))in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate,(evaluate_eqn(panLang.Call _ _ _))in Run;cbn[evaluate_body]in Run.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:Args in Run;[|injection Run as <- <-;contradiction].
destruct(lookup_code _ _ _)as[[pc[ls rt]]|]eqn:Look in Run;[|injection Run as <- <-;contradiction].
assert(Code:code en=guest_table)by exact(proj1 M);pose proof(mapped_body _ _ _ _ _ _ _ _ _ Code Fn Look)as ->.
destruct(clock en=?0)in Run;[injection Run as <- <-;contradiction|];rewrite fix_clock_evaluate in Run.
set(entry:=set_locals ls(dec_clock en))in *.
destruct(evaluate(p,entry))as[[o|]u]eqn:Body in Run.
2:{ injection Run as <- <-;contradiction. }
assert(Kept:finish_or_error(Some o) ->indexed_stack_state u ev rec bs pl rows n bo arr tx log builder msg fence first)by(exact(short_pop_prefix ev rec bs pl rows n bo arr tx log builder msg fence first p entry u _ M Fr (indexed_stack_transfer en entry ev rec bs pl rows n bo arr tx log builder msg fence first eq_refl Live) Short Body)).
destruct o;try solve[injection Run as <- <-;contradiction].
- destruct(negb _)in Run;[injection Run as <- <-;contradiction|];rewrite evaluate_eqn in Run;cbn[evaluate_body eval]in Run;destruct(_<=?_)in Run;injection Run as <- <-;[|contradiction];eapply(indexed_stack_transfer u);[reflexivity|exact(Kept Logic.I)].
- injection Run as <- <-;eapply(indexed_stack_transfer u);[reflexivity|exact(Kept Good)].
Qed.
Fixpoint nested_operand_count (p:prog 64):N:=match p with Dec _ _ _ q=>nested_operand_count q|_=>forwarded_count p end.
Lemma forwarded_handler_short {F}p:forall(en z:state 64 F) ev rec r bs pl rows n bo arr tx log builder msg fence first,
cell_nat en ev 16<nested_operand_count p ->mapped en ->frame_record ev ->indexed_stack_state en ev rec bs pl rows n bo arr tx log builder msg fence first ->
evaluate(p,en)=(r,z) ->finish_or_error r ->indexed_stack_state z ev rec bs pl rows n bo arr tx log builder msg fence first.
Proof.
induction p;intros en z ev rec r bs pl rows n bo arr tx log builder msg fence first Short M Fr Live Run Good;
try solve[eapply forwarded_short;[exact Short|exact M|exact Fr|exact Live|exact Run|exact Good]].
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;destruct(eval en e)as[v|]in Run;[|injection Run as <- <-;contradiction];destruct(bool_decide _)in Run;[|injection Run as <- <-;contradiction].
lazymatch type of Run with context[evaluate(p,?st)]=>set(entry:=st)in Run end.
destruct(evaluate(p,entry))as[o u]eqn:Tail in Run;injection Run as <- <-.
pose proof(IHp entry u ev rec o bs pl rows n bo arr tx log builder msg fence first Short M Fr (indexed_stack_transfer en entry ev rec bs pl rows n bo arr tx log builder msg fence first eq_refl Live) Tail Good)as Out.
eapply(indexed_stack_transfer u);[reflexivity|exact Out].
Qed.
Definition opcode_pop_prefix (op:word 64):N:=
match dispatch_route op dispatcher with Some(_,Some leaf)=>
match operand_handler leaf with Some(f,_)=>match FLOOKUP guest_table f with
|Some(_,(p,_))=>N.max(leading_pops p)(nested_operand_count p)|_=>0 end|_=>0 end|_=>0 end.
Theorem short_pop_frame {F}(s t:state 64 F)ev rec op bs pl rows n bo arr tx log builder msg fence first:
cell_nat s ev 16<opcode_pop_prefix op ->eval s frame_opcode_fetch=Some(ValWord op) ->mapped s ->frame_record ev ->
scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->indexed_stack_state s ev rec bs pl rows n bo arr tx log builder msg fence first ->
evaluate(frame_dispatch_call,s)=(None,t) ->indexed_stack_state t ev rec bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros Short Fetch M Fr Low Gap Live Call;unfold opcode_pop_prefix in Short.
destruct(dispatch_route op dispatcher)as[[cost[leaf|]]|]eqn:Route;try lia.
destruct(operand_handler leaf)as[[f args]|]eqn:Name;[apply operand_handler_sound in Name;subst leaf|lia].
destruct(FLOOKUP guest_table f)as[[params[p sh]]|]eqn:Fn;[|lia].
apply(indexed_handler_frame_call s t ev rec op bs pl rows n bo arr tx log builder msg fence first Fetch M Fr Low Gap Live);[|exact Call].
intros z r Run Good;set(en:=dispatch_entry s op)in *.
destruct(dispatch_route_sound _ _ _ Route en eq_refl)as(_ & Path & _);rewrite Path in Run.
rewrite(evaluate_eqn(Seq _ _))in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate,(evaluate_eqn(panLang.Call _ _ _))in Run;cbn[evaluate_body]in Run.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:Args in Run;[|injection Run as <- <-;contradiction].
destruct(lookup_code _ _ _)as[[pc[ls rt]]|]eqn:Look in Run;[|injection Run as <- <-;contradiction].
assert(Code:code en=guest_table)by exact(proj1 M);pose proof(mapped_body _ _ _ _ _ _ _ _ _ Code Fn Look)as ->.
destruct(clock en=?0)in Run;[injection Run as <- <-;contradiction|];rewrite fix_clock_evaluate in Run.
set(entry:=set_locals ls(dec_clock en))in *.
destruct(evaluate(p,entry))as[[o|]u]eqn:Body in Run.
2:{ injection Run as <- <-;contradiction. }
assert(Kept:finish_or_error(Some o) ->indexed_stack_state u ev rec bs pl rows n bo arr tx log builder msg fence first).
{ destruct(N.lt_ge_cases (cell_nat s ev 16)(leading_pops p))as[Direct|Rest].
- exact(short_pop_prefix ev rec bs pl rows n bo arr tx log builder msg fence first p entry u _ M Fr (indexed_stack_transfer s entry ev rec bs pl rows n bo arr tx log builder msg fence first eq_refl Live) Direct Body).
- assert(Forward:cell_nat s ev 16<nested_operand_count p)by lia;exact(forwarded_handler_short p entry u ev rec _ bs pl rows n bo arr tx log builder msg fence first Forward M Fr (indexed_stack_transfer s entry ev rec bs pl rows n bo arr tx log builder msg fence first eq_refl Live) Body). }
destruct o;try solve[injection Run as <- <-;contradiction].
- destruct(negb _)in Run;[injection Run as <- <-;contradiction|];rewrite evaluate_eqn in Run;cbn[evaluate_body eval]in Run;destruct(_<=?_)in Run;injection Run as <- <-;[|contradiction];eapply(indexed_stack_transfer u);[reflexivity|exact(Kept Logic.I)].
- injection Run as <- <-;eapply(indexed_stack_transfer u);[reflexivity|exact(Kept Good)].
Qed.
End Qz190c.

Module Qz190d.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1905 Qz190c Qzef9 Qz94d Qz1a5 Qz2cd Qz17 Qz1d Qz50 Qz464 Qz51 Qz7e Qz19d Qz3 Qz5 Qz1a3 Qz46 Qze5 Qz45b Qz90 Qz125 Qz1bf Qz1a2 Qzed7 Qzedb Qz94b Qz31f Qz1 Qzdb.
Open Scope N_scope.
Local Opaque evaluate guest_table dispatcher.
Section Prefix.
Context {F:Type}(ev rec:word 64)(P:state 64 F->Prop).
Hypothesis Stack:forall s,P s ->startup_stack s ev rec.
Hypothesis Data:forall s t,memory_globals t=memory_globals s ->P s ->P t.
Hypothesis Calls:forall site s f args cost,operand_binding_price f=Some cost ->mapped s ->frame_record ev ->calls_here site f args ->
forall p ls rt r z,P s ->Qz7e.entry_call s f args p ls rt ->
evaluate(p,set_locals ls(dec_clock s))=(r,z) ->finish_or_error r ->P z.
Local Lemma Same(s t:state 64 F):state_frame t=state_frame s ->P s ->P t.
Proof. intros E;exact(Data s t(f_equal (@memory_globals F)E)). Qed.
Lemma operand_prefix_preserves p:forall (s t:state 64 F)r,mapped s ->frame_record ev ->P s ->cell_nat s ev 16<leading_pops p ->
evaluate(p,s)=(r,t) ->finish_or_error r ->P t.
Proof.
induction p;intros st t r M Fr Live Short E Flow;try solve[change(cell_nat st ev 16<0)in Short;lia].
{ lazymatch type of E with evaluate(Dec _ _ ?expr ?q,_)=_ =>
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;destruct(eval st expr)as[v|]eqn:Read in E;[|injection E as <- <-;contradiction];
destruct(bool_decide _)in E;[|injection E as <- <-;contradiction];
lazymatch type of E with context[evaluate(q,?entry)]=>set(en:=entry)in E end;
destruct(evaluate(q,en))as[o last]eqn:Tail in E;injection E as <- <-;
pose proof(IHp en last o M Fr (Same st en eq_refl Live) Short Tail Flow)as Out;
match goal with |- P ?dst=>exact(Same last dst eq_refl Out) end end. }
{ lazymatch type of E with evaluate(Seq ?a ?b,_)=_=>
cbn[leading_pops]in Short;destruct(arithmetic_read_only(arithmetic_reader 3)a)eqn:R in Short;[|lia];
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E;
destruct(evaluate(a,st))as[o u]eqn:A in E;
pose proof(arithmetic_read_only_sound _ (arithmetic_reader_sound 3) a R st u o (proj1 M) A)as Eq;
pose proof(mapped_preserved _ _ _ _ A M)as Mu;
pose proof(Data st u Eq Live)as Lu;
assert(H:cell_nat u ev 16=cell_nat st ev 16)by(unfold cell_nat,gas_cell;now rewrite (f_equal fst Eq:memory u=memory st));
destruct o;[injection E as <- <-;exact Lu|apply(IHp2 u t r Mu Fr Lu ltac:(lia) E Flow)] end. }
cbn[leading_pops]in Short;destruct(operand_binding_price m0)as[cost|]eqn:Price in Short;[|lia].
set(site:=DecCall m s m0 l p).
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;destruct(extra.OPT_MMAP _ _)as[vs|]eqn:Args in E;[|injection E as <- <-;contradiction].
destruct(lookup_code _ _ _)as[[body0[ls rt]]|]eqn:L;[|injection E as <- <-;contradiction].
destruct(clock st=?0)eqn:Clock in E;[injection E as <- <-;contradiction|apply N.eqb_neq in Clock];rewrite fix_clock_evaluate in E.
destruct(evaluate(body0,set_locals ls(dec_clock st)))as[o u]eqn:Body.
assert(Entry:Qz7e.entry_call st m0 l body0 ls rt)by(exists vs;auto).
assert(Kept:finish_or_error o ->P u).
{ exact(Calls site st m0 l cost Price M Fr (conj eq_refl eq_refl) body0 ls rt o u Live Entry Body). }
destruct o as[[| | | |v|tag ex|evt]|];try solve[injection E as <- <-;contradiction].
- destruct(_ && _)%bool in E;[|injection E as <- <-;contradiction].
set(cont:=set_var m v(set_locals(locals st)u)).
assert(At:binding_reaches st cont m m0 l)by(exists vs,body0,ls,rt,v,u;auto).
destruct(operand_binding_height st cont m m0 l ev cost Price M Fr (proj1(Stack st Live)) (placed_height_bounds st ev (proj2(proj2(proj2(Stack st Live))))) At)as(_ & _ & Height & _).
change(evaluate(p,cont))with(evaluate(p,set_var m v(set_locals(locals st)u)))in E;fold cont in E.
destruct(evaluate(p,cont))as[o last]eqn:Tail in E;injection E as <- <-.
assert(Next:P cont)by(exact(Same u cont eq_refl (Kept Logic.I))).
pose proof(IHp cont last o (mapped_preserved _ _ _ _ Body M) Fr Next ltac:(lia) Tail Flow)as Last.
match goal with |- P ?dst=>exact(Same last dst eq_refl Last)end.
- injection E as <- <-;match goal with |- P ?dst=>exact(Same u dst eq_refl (Kept Flow))end.
Qed.
Lemma forwarded_operand_call (en z:state 64 F)p r:
cell_nat en ev 16<forwarded_count p ->mapped en ->frame_record ev ->P en ->
evaluate(p,en)=(r,z) ->finish_or_error r ->P z.
Proof.
intros Short M Fr Live Run Good;unfold forwarded_count in Short;destruct(operand_handler p)as[[f args]|]eqn:Shape;[apply operand_handler_sound in Shape;subst p|lia].
destruct(FLOOKUP guest_table f)as[[params[p sh]]|]eqn:Fn;[|lia].

rewrite(evaluate_eqn(Seq _ _))in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate,(evaluate_eqn(panLang.Call _ _ _))in Run;cbn[evaluate_body]in Run.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:Args in Run;[|injection Run as <- <-;contradiction].
destruct(lookup_code _ _ _)as[[pc[ls rt]]|]eqn:Look in Run;[|injection Run as <- <-;contradiction].
assert(Code:code en=guest_table)by exact(proj1 M);pose proof(mapped_body _ _ _ _ _ _ _ _ _ Code Fn Look)as ->.
destruct(clock en=?0)in Run;[injection Run as <- <-;contradiction|];rewrite fix_clock_evaluate in Run.
set(entry:=set_locals ls(dec_clock en))in *.
destruct(evaluate(p,entry))as[[o|]u]eqn:Body in Run.
2:{ injection Run as <- <-;contradiction. }
assert(Kept:finish_or_error(Some o) ->P u)by(exact(operand_prefix_preserves p entry u _ M Fr (Same en entry eq_refl Live) Short Body)).
destruct o;try solve[injection Run as <- <-;contradiction].
- destruct(negb _)in Run;[injection Run as <- <-;contradiction|];rewrite evaluate_eqn in Run;cbn[evaluate_body eval]in Run;destruct(_<=?_)in Run;injection Run as <- <-;[|contradiction];eapply(Same u);[reflexivity|exact(Kept Logic.I)].
- injection Run as <- <-;eapply(Same u);[reflexivity|exact(Kept Good)].
Qed.
Lemma forwarded_operand_prefix p:forall(en z:state 64 F) r,
cell_nat en ev 16<nested_operand_count p ->mapped en ->frame_record ev ->P en ->
evaluate(p,en)=(r,z) ->finish_or_error r ->P z.
Proof.
induction p;intros en z r Short M Fr Live Run Good;
try solve[eapply forwarded_operand_call;[exact Short|exact M|exact Fr|exact Live|exact Run|exact Good]].
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;destruct(eval en e)as[v|]in Run;[|injection Run as <- <-;contradiction];destruct(bool_decide _)in Run;[|injection Run as <- <-;contradiction].
lazymatch type of Run with context[evaluate(p,?st)]=>set(entry:=st)in Run end.
destruct(evaluate(p,entry))as[o u]eqn:Tail in Run;injection Run as <- <-.
pose proof(IHp entry u o Short M Fr (Same en entry eq_refl Live) Tail Good)as Out.
eapply(Same u);[reflexivity|exact Out].
Qed.
Theorem short_operand_dispatch(s t:state 64 F)op r:
cell_nat s ev 16<opcode_pop_prefix op ->has_word s(strlit "op")op ->mapped s ->frame_record ev ->P s ->
evaluate(dispatcher,s)=(r,t) ->finish_or_error r ->P t.
Proof.
intros Short Op M Fr Live Run Good;unfold opcode_pop_prefix in Short.
destruct(dispatch_route op dispatcher)as[[cost[leaf|]]|]eqn:Route;try lia.
destruct(operand_handler leaf)as[[f args]|]eqn:Name;[apply operand_handler_sound in Name;subst leaf|lia].
destruct(FLOOKUP guest_table f)as[[params[p sh]]|]eqn:Fn;[|lia].
destruct(dispatch_route_sound _ _ _ Route s Op)as(_ & Path & _);rewrite Path in Run.
rewrite(evaluate_eqn(Seq _ _))in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate,(evaluate_eqn(panLang.Call _ _ _))in Run;cbn[evaluate_body]in Run.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:Args in Run;[|injection Run as <- <-;contradiction].
destruct(lookup_code _ _ _)as[[pc[ls rt]]|]eqn:Look in Run;[|injection Run as <- <-;contradiction].
assert(Code:code s=guest_table)by exact(proj1 M);pose proof(mapped_body _ _ _ _ _ _ _ _ _ Code Fn Look)as ->.
destruct(clock s=?0)in Run;[injection Run as <- <-;contradiction|];rewrite fix_clock_evaluate in Run.
set(entry:=set_locals ls(dec_clock s))in *.
destruct(evaluate(p,entry))as[[o|]u]eqn:Body in Run.
2:{ injection Run as <- <-;contradiction. }
assert(Kept:finish_or_error(Some o) ->P u).
{ destruct(N.lt_ge_cases (cell_nat s ev 16)(leading_pops p))as[Direct|Rest].
- exact(operand_prefix_preserves p entry u _ M Fr (Same s entry eq_refl Live) Direct Body).
- assert(Forward:cell_nat s ev 16<nested_operand_count p)by lia;exact(forwarded_operand_prefix p entry u _ Forward M Fr (Same s entry eq_refl Live) Body). }
destruct o;try solve[injection Run as <- <-;contradiction].
- destruct(negb _)in Run;[injection Run as <- <-;contradiction|];rewrite evaluate_eqn in Run;cbn[evaluate_body eval]in Run;destruct(_<=?_)in Run;injection Run as <- <-;[|contradiction];eapply(Same u);[reflexivity|exact(Kept Logic.I)].
- injection Run as <- <-;eapply(Same u);[reflexivity|exact(Kept Good)].
Qed.
End Prefix.
End Qz190d.

Module Qz190e.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz3 Qz5 Qz1 Qz2bf Qz2a5 Qz2b8 Qz90 Qz9df Qzd89 Qz39b Qze5 Qz46 Qzdb Qzd8a Qzd8d Qz251 Qz2a3 Qz1bf Qz1c5 Qz7e Qz50.
Open Scope N_scope.
Import Parameters.
Import Qzdef Qzd6b Qzd77 Qzde9 Qz17 Qz2f5 ProtectedGlobal Qz2b7 Qz162 Qz4b Qz1a3.
Import Qze5f Qz2d9.
Import Qz7f Qz1a8 Qz4fa Qzed3 Qz4f4 Qz4eb Qzdb Qz46.
Import Qzed4 Qzed6 Qzdff Qz1a2 Qz461 Qz31f Qzdf8 Qzdfe Qz45b Qz2ff Qz106 Qze2 Qz19d.
Import Qzed7 Qzed8 Qz2df Qz2b2 Qz1bf Qzed2 Qz10 Qzc Qz45f Qz51.
Import Qzede Qzedf Qzedb Qzedd.
Local Opaque guest_table guestAst evaluate dispatcher.
Import Qzf00 Qz50e.
Import Qzf1e Qzf1f Qzf22 Qzef9.
Import Qz466 Qz464 Qz9fd Qzf23 Qzf2e.
Import Qz11f8 Qz11f7 Qz11da.
Import Qz94d Qz1a5 Qz2cd Qz94b Qzedb Qz1903.
Import Qz484 Qz481 Qzf69 Qz11f6 Qz1be Qz11d3.
Import Qz190d Qz13e9 Qz13fb Qz13fd Qz13e8 Qz190c Qzdef.
Lemma operand_catalog_invocation {F}(origin:state 64 F)(site:prog 64)(s:state 64 F)ev rec f args cost:
operand_binding_price f=Some cost ->mapped s ->frame_record ev ->calls_here site f args ->
forall p ls rt r z,swap_catalog_state origin s ev rec ->
Qz7e.entry_call s f args p ls rt ->evaluate(p,set_locals ls(dec_clock s))=(r,z) ->finish_or_error r ->
swap_catalog_state origin z ev rec.
Proof.
intros Price M Fr Here p ls rt r z Live Entry Body Good.
unfold operand_binding_price in Price;destruct(bool_decide(f=strlit "stack_pop"))eqn:Pop.
- apply bool_decide_spec in Pop;subst f;exact(stack_call_catalog_observation site s origin ev rec M Fr site (strlit "stack_pop") args eq_refl Here s p ls rt r z (reached_root _ _) Live Entry Body Good).
- destruct(bool_decide(f=strlit "to_address_masked"))eqn:Mask;[apply bool_decide_spec in Mask;subst f|discriminate].
pose proof Entry as(vs & Args & Look & _);rewrite(proj1 M)in Look.
destruct r as[[| | | |v|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Good;subst;exfalso;exact(evm_safe_callee_sound 4 (strlit "to_address_masked") ltac:(vm_compute;reflexivity) vs p ls rt Look (set_locals ls(dec_clock s)) z ex (proj1 M) Body). }
assert(Fn:FLOOKUP guest_table(strlit "to_address_masked")=Some([(strlit "v",Comb[One;One;One;One])],(function_body guestFn_to_address_masked,One)))by(vm_compute;reflexivity).
destruct Live as((Ev & Cur & Empty & St) & Keys & Words).
assert(Roof:w2n ev+280<=dimword 64)by(destruct Fr as(_ & Hi & _);change(w2n ev+280<=2965299200)in Hi;change(dimword 64)with 18446744073709551616;lia).
assert(L0:lookup_code (code s)(strlit "to_address_masked")vs=Some(p,(ls,rt)))by(now rewrite(proj1 M)).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 M) Fn L0)as ->.
destruct(to_address_masked_writes (set_locals ls(dec_clock s)) z ev v (proj1 M) Ev ltac:(lia) Body)as(Gl & Mem).
assert(Header:forall i,i<=232 ->gas_cell z ev i=gas_cell s ev i)by(intros;unfold gas_cell;apply Mem;left;rewrite frame_slot_offset by lia;lia).
split.
2:{ split;[intros k In;rewrite Gl;exact(Keys k In)|intros a Low;rewrite Mem;[exact(Words a Low)|left;pose proof(proj1 Fr);lia]]. }
split;[unfold active_child;rewrite Gl;exact Ev|split;[rewrite Gl;exact Cur|split;[unfold empty_word;rewrite Gl;exact Empty|]]].
destruct St as(base & sp & cap & fp & top & P & H & C & Rest);exists base,sp,cap,fp,top;rewrite !Header by lia;rewrite Gl;auto.
Qed.

Definition short_stack_at {F}(s:state 64 F)(op:word 8):=
exists ev,active_child s ev /\cell_nat s ev 16<opcode_pop_prefix(w2w op).
Theorem short_stack_frame_catalog {F}(s t:state 64 F)ev rec(op:word 8):
short_stack_at s op ->eval s frame_opcode_fetch=Some(ValWord(w2w op)) ->mapped s ->frame_record ev ->
scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->startup_stack s ev rec ->
evaluate(frame_dispatch_call,s)=(None,t) ->
startup_stack t ev rec /\(forall k,List.In k catalog_opcode_keys ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) /\
forall a,w2n a+8<=scratchStart ->memory t a=memory s a.
Proof.
intros(other & Active & Short) Fetch M Fr Low Gap St.
unfold active_child in Active;rewrite(proj1 St)in Active;injection Active as <-.
apply(dispatch_frame_from_catalog s t ev rec _ Fetch M Fr Low Gap St).
intros z r Run Good;set(en:=dispatch_entry s(w2w op))in *.
refine(short_operand_dispatch ev rec (fun x=>swap_catalog_state s x ev rec) (fun x H=>proj1 H)
(fun x y=>swap_catalog_data s x y ev rec) _ en z (w2w op) r Short eq_refl M Fr
(conj St(conj(fun _ _=>eq_refl)(fun _ _=>eq_refl))) Run Good).
intros site x;exact(operand_catalog_invocation s site x ev rec).
Qed.
End Qz190e.

Module Qz190f.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz3 Qz5 Qz1 Qz2bf Qz2a5 Qz2b8 Qz90 Qz9df Qzd89 Qz39b Qze5 Qz46 Qzdb Qzd8a Qzd8d Qz251 Qz2a3 Qz1bf Qz1c5 Qz7e Qz50.
Open Scope N_scope.
Import Parameters.
Import Qzdef Qzd6b Qzd77 Qzde9 Qz17 Qz2f5 ProtectedGlobal Qz2b7 Qz162 Qz4b Qz1a3.
Import Qze5f Qz2d9.
Import Qz7f Qz1a8 Qz4fa Qzed3 Qz4f4 Qz4eb Qzdb Qz46.
Import Qzed4 Qzed6 Qzdff Qz1a2 Qz461 Qz31f Qzdf8 Qzdfe Qz45b Qz2ff Qz106 Qze2 Qz19d.
Import Qzed7 Qzed8 Qz2df Qz2b2 Qz1bf Qzed2 Qz10 Qzc Qz45f Qz51.
Import Qzede Qzedf Qzedb Qzedd.
Local Opaque guest_table guestAst evaluate dispatcher.
Import Qzef8.
Import Qzf1e Qzf24 Qzf23 Qzef9.
Import Qz126 Qzf25 Qz125 Qz4e9.
Import Qzf30 Qzf34 Qzf35 Qzf36 Qzf2b.
Import Qzf37 Qz1907 Qz190a Qz1400 Qz1204 Qz1203 Qz11f8.
Import Qz190b Qz13f1 Qz13f7.
Definition extended_indexed_byte b:=((b=?231)||(b=?232))||load_or_jump b.
Theorem extended_indexed_frame {F}(s t:state 64 F)ev rec b bs pl rows n bo arr tx log builder msg fence first:
extended_indexed_byte b=true ->eval s frame_opcode_fetch=Some(ValWord(n2w b)) ->mapped s ->frame_record ev ->
scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->indexed_stack_state s ev rec bs pl rows n bo arr tx log builder msg fence first ->
evaluate(frame_dispatch_call,s)=(None,t) ->indexed_stack_state t ev rec bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros C Fetch M Fr Low Gap Live Call;apply orb_true_iff in C as[New|Old];[|apply(indexed_load_jump_byte_frame s t ev rec b bs pl rows n bo arr tx log builder msg fence first ltac:(unfold load_jump_byte_check;now rewrite Old) Fetch M Fr Low Gap Live Call)].
apply(indexed_handler_frame_call s t ev rec (n2w b) bs pl rows n bo arr tx log builder msg fence first Fetch M Fr Low Gap Live);[|exact Call].
intros z r Run Flow;set(en:=dispatch_entry s(n2w b))in *.
pose proof(indexed_stack_transfer s en ev rec bs pl rows n bo arr tx log builder msg fence first eq_refl Live)as Le.
apply orb_true_iff in New as[Sw|Ex];[apply N.eqb_eq in Sw|apply N.eqb_eq in Ex];subst b.
- apply(nullary_indexed_dispatch en z (n2w 231)(strlit "op_swapn")(function_body guestFn_op_swapn) ev rec r bs pl rows n bo arr tx log builder msg fence first);try exact Run;try exact Flow;try exact M;try exact Le.
+ vm_compute;eexists;reflexivity.
+ unfold lookup_code; match goal with |- context[FLOOKUP guest_table ?f] => match goal with |- _=Some(?p,_) => assert(H:FLOOKUP guest_table f=Some([],(p,One))) by (vm_compute;reflexivity);rewrite H end end.
match goal with |- context[bool_decide ?P]=>assert(B:bool_decide P=true) by (apply bool_decide_spec;repeat constructor);rewrite B end;reflexivity.
+ reflexivity.
+ intros u result Body Good;set(entry:=set_locals FEMPTY(dec_clock en))in *;apply(op_swapn_indexed entry u ev rec result bs pl rows n bo arr tx log builder msg fence first M Fr (indexed_stack_transfer en entry ev rec bs pl rows n bo arr tx log builder msg fence first eq_refl Le) Body);destruct result as[[| | | |v|tag ex|evt]|];exact Good || contradiction.
- apply(nullary_indexed_dispatch en z (n2w 232)(strlit "op_exchange")(function_body guestFn_op_exchange) ev rec r bs pl rows n bo arr tx log builder msg fence first);try exact Run;try exact Flow;try exact M;try exact Le.
+ vm_compute;eexists;reflexivity.
+ unfold lookup_code; match goal with |- context[FLOOKUP guest_table ?f] => match goal with |- _=Some(?p,_) => assert(H:FLOOKUP guest_table f=Some([],(p,One))) by (vm_compute;reflexivity);rewrite H end end.
match goal with |- context[bool_decide ?P]=>assert(B:bool_decide P=true) by (apply bool_decide_spec;repeat constructor);rewrite B end;reflexivity.
+ reflexivity.
+ intros u result Body Good;set(entry:=set_locals FEMPTY(dec_clock en))in *;apply(op_exchange_indexed entry u ev rec result bs pl rows n bo arr tx log builder msg fence first M Fr (indexed_stack_transfer en entry ev rec bs pl rows n bo arr tx log builder msg fence first eq_refl Le) Body);destruct result as[[| | | |v|tag ex|evt]|];exact Good || contradiction.
Qed.
End Qz190f.

Module Qz1910.
Import Base.
Import words.
Import Qz190c Qz190f Qzf2b Qz90.
Open Scope N_scope.
(* The list only selects which proof to compute. Check all 256 bytes. *)
Definition check_operands:list nat:=
[4;5;6;7;8;9;32;49;55;57;59;60;62;63;64;71;74;81;82;83;84;85;92;93;94;
160;161;162;163;164;231;232;240;241;242;243;244;245;250;253;255]%nat.
Definition empty_operand_alternative (b:N):bool:=
if List.existsb (Nat.eqb (N.to_nat b)) check_operands then
(0 <? opcode_pop_prefix(n2w b)) || extended_indexed_byte b || (b=?71) || (b=?74)
else extended_indexed_byte b || swap_byte_check b.
Example empty_operand_alphabet:forallb(fun i=>empty_operand_alternative(N.of_nat i))opcode_bytes=true.
Proof. vm_compute;reflexivity. Qed.
Theorem empty_residual_byte (b:word 8):opcode_pop_prefix(w2w b)=0 ->extended_indexed_byte(w2n b)=false ->
swap_byte_check(w2n b)=false ->w2n b=71 \/ w2n b=74.
Proof.
intros P E S;pose proof empty_operand_alphabet as All.
apply forallb_forall with(x:=N.to_nat(w2n b))in All.
- rewrite N2Nat.id in All;unfold empty_operand_alternative in All;change(opcode_pop_prefix(n2w(w2n b))=0)in P;rewrite P,E,S in All.
destruct(List.existsb _ _) in All;[|discriminate All].
cbn in All;apply orb_true_iff in All as[A|B];[left|right];now apply N.eqb_eq.
- unfold opcode_bytes;apply in_seq;pose proof(w2n_lt b)as B;change(w2n b<256)in B;lia.
Qed.
End Qz1910.

Module Qz1911.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1d Qz3 Qz5 Qz17 Qze5 Qz46 Qz2b2 Qzdb Qz9e0 Qz9df Qz9e1 Qzd8a Qz322 Qz2a3 Qz7e Qz19d Qz1a3 Qz9d3 Qz1c6 Qz1c5 Qz2c4 Qzc Qz10 Qzf Qz4ab Qz2e4 Qzd8c Qz94f Qz50 Qz2a0 Qz8c Qz1a2 Qz1.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qzd6b.
Import Qzf00 Qz1bf Qzedd Qzed6 Qze5 Qz46 Qz2ff Qz45a Qz1c2 Qz1c5 Qz457 Qz3c Qzf01 Qz51 Qz90 Qzed7.
Import Parameters.
Import Qzef9 Qz13e8 Qz18f9 Qz18fa Qz4b Qz162 Qzdff.
Import Qz13fd Qz13ff Qz18fd Qz1402.
Definition driver_stack_placed {F}(s:state 64 F):=exists ev rec,frame_record ev /\scratchStart<=w2n rec /\w2n rec+104<=w2n ev /\startup_stack s ev rec.
Definition priced_stack_opcode (op:word 8):=opcode_effect_check stack_effect 3(w2w op)=true \/95<=w2n op<=127 \/144<=w2n op<=159 \/w2n op=53 \/ (exists conditional,w2n op=jump_byte conditional) \/exists exchange,w2n op=extended_swap_byte exchange.
Import Qzedc Qz7f Qz13fb Qz18fe Qz1901 Qz1902.
Definition early_dispatch_exit {F}(s:state 64 F)(op:word 8):=
(rejecting_opcode(w2w op)=true /\eval s(gas_load(strlit "ev")16)=Some(ValWord(n2w 0))) \/
(List.In (w2n op) static_guard_bytes /\exists owner msg flag,static_message s owner msg flag).
Import Qz190e.
Definition priced_stack_at {F}(s:state 64 F)(op:word 8):=priced_stack_opcode op \/early_dispatch_exit s op \/short_stack_at s op.

Import Qz1910 Qz190f Qz190c Qzf2b Qzf08 Qzf37 Qz2cd.
Theorem unpriced_operands {F}(s:state 64 F)(op:word 8)ev:
~priced_stack_at s op ->active_child s ev ->
opcode_pop_prefix(w2w op)<=cell_nat s ev 16 /\
(cell_nat s ev 16=0 ->List.In(w2n op)[71;74]).
Proof.
intros No Ev.
assert(Enough:opcode_pop_prefix(w2w op)<=cell_nat s ev 16).
{ apply N.nlt_ge;intro Short;apply No;right;right;exists ev;auto. }
split;[exact Enough|intro Zero].
assert(P:opcode_pop_prefix(w2w op)=0)by lia.
destruct(extended_indexed_byte(w2n op))eqn:E.
- unfold extended_indexed_byte,load_or_jump in E.
repeat rewrite orb_true_iff in E;repeat rewrite N.eqb_eq in E.
exfalso;apply No;left;unfold priced_stack_opcode.
destruct E as[[A|A]|[[A|A]|A]].
+ right;right;right;right;right;exists false;exact A.
+ right;right;right;right;right;exists true;exact A.
+ right;right;right;left;exact A.
+ right;right;right;right;left;exists false;exact A.
+ right;right;right;right;left;exists true;exact A.
- destruct(swap_byte_check(w2n op))eqn:S.
+ exfalso;apply No;left;unfold swap_byte_check,placed_byte_check in S.
repeat rewrite orb_true_iff in S;repeat rewrite andb_true_iff in S;repeat rewrite N.leb_le in S.
destruct S as[Swap|[Push|Static]];unfold priced_stack_opcode;tauto.
+ destruct(empty_residual_byte op P E S)as[A|A];cbn;auto.
Qed.

Lemma early_exit_frame_catalog {F}(s t:state 64 F)ev rec (op:word 8):
early_dispatch_exit s op ->eval s frame_opcode_fetch=Some(ValWord(w2w op)) ->mapped s ->frame_record ev ->
scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->startup_stack s ev rec ->
evaluate(frame_dispatch_call,s)=(None,t) ->
startup_stack t ev rec /\(forall k,List.In k catalog_opcode_keys ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) /\
forall a,w2n a+8<=scratchStart ->memory t a=memory s a.
Proof.
intros Check Fetch M Fr Low Gap St.
apply(dispatch_frame_from_catalog s t ev rec (w2w op) Fetch M Fr Low Gap St).
intros z r Run Good.
assert(Same:state_frame z=state_frame s).
{ destruct Check as[(Pop & Zero)|(Byte & owner & msg & flag & Static)].
- exact(rejecting_dispatch (dispatch_entry s(w2w op)) z (w2w op) r Pop eq_refl (proj1 M) Zero Run).
- exact(proj2(static_write_dispatch (w2n op)(dispatch_entry s(w2w op)) z owner msg flag r Byte eq_refl (proj1 M) Static Run Good)). }
apply(swap_catalog_data s s z ev rec);[exact(f_equal (@memory_globals F) Same)|].
exact(conj St(conj(fun _ _=>eq_refl)(fun _ _=>eq_refl))).
Qed.

Theorem priced_dispatch_footprint {F}(a out:state 64 F)ev rec hp(op:word 8):
priced_stack_at a op ->eval a frame_opcode_fetch=Some(ValWord(w2w op)) ->mapped a ->frame_record ev ->
scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->startup_stack a ev rec ->heap_ptr_at a hp ->w2n hp<=w2n heap_limit ->
evaluate(frame_dispatch_call,a)=(None,out) ->
startup_stack out ev rec /\(forall k,List.In k catalog_opcode_keys ->FLOOKUP(globals out)k=FLOOKUP(globals a)k) /\
forall p,w2n p+8<=w2n hp ->memory out p=memory a p.
Proof.
intros Test Fetch Ma Fr Low Gap St H Max Body.
destruct Test as[[Static|[Range|[Range|[Data|[(conditional & Byte)|(exchange & Byte)]]]]]|[Early|Short]].
- destruct(stack_dispatch_catalog_footprint a out ev rec (w2w op) 3 Static Fetch Ma Fr Low Gap St Body)as(S & K & W).
split;[exact S|split;[exact K|intros p Fit;apply W;change(w2n heap_limit)with scratchStart in Max;lia]].
- exact(push_frame_catalog_footprint a out ev rec hp (w2n op) Range Fetch Ma Fr Low Gap St H Max Body).
- destruct(swap_byte_catalog a out ev rec (w2n op) Range Fetch Ma
Fr Low Gap St Body)as(S & K & W).
split;[exact S|split;[exact K|intros p Fit;apply W;change(w2n heap_limit)with scratchStart in Max;lia]].
- change(eval a frame_opcode_fetch=Some(ValWord(n2w(w2n op))))in Fetch;rewrite Data in Fetch.
exact(calldata_frame_catalog a out ev rec hp Fetch Ma Fr Low Gap St H Max Body).
- change(eval a frame_opcode_fetch=Some(ValWord(n2w(w2n op))))in Fetch;rewrite Byte in Fetch.
destruct(jump_frame_catalog conditional a out ev rec Fetch Ma
Fr Low Gap St Body)as(S & K & W).
split;[exact S|split;[exact K|intros p Fit;apply W;change(w2n heap_limit)with scratchStart in Max;lia]].
- change(eval a frame_opcode_fetch=Some(ValWord(n2w(w2n op))))in Fetch;rewrite Byte in Fetch.
destruct(extended_swap_frame exchange a out ev rec Fetch Ma Fr Low Gap St Body)as(S & K & W).
split;[exact S|split;[exact K|intros p Fit;apply W;change(w2n heap_limit)with scratchStart in Max;lia]].
- destruct(early_exit_frame_catalog a out ev rec op Early Fetch Ma
Fr Low Gap St Body)as(S & K & W).
split;[exact S|split;[exact K|intros p Fit;apply W;change(w2n heap_limit)with scratchStart in Max;lia]].
- destruct(short_stack_frame_catalog a out ev rec op Short Fetch Ma Fr Low Gap St Body)as(S & K & W).
split;[exact S|split;[exact K|intros p Fit;apply W;change(w2n heap_limit)with scratchStart in Max;lia]].
Qed.

Theorem placed_catalog_driver_return {F}(s t:state 64 F)rv lower (G:state 64 F->Prop):
let L:=fun u=>G u /\driver_stack_placed u in
mapped s ->L s ->(forall x y,state_frame y=state_frame x ->G x ->G y) ->
(forall x,G x ->exists hp,heap_ptr_at x hp /\w2n hp<=w2n heap_limit) ->
(forall x y hp,reached driver s frame_dispatch_call x ->evaluate(frame_dispatch_call,x)=(None,y) ->heap_ptr_at x hp ->
(forall k,List.In k catalog_opcode_keys ->FLOOKUP(globals y)k=FLOOKUP(globals x)k) ->
(forall a,w2n a+8<=w2n hp ->memory y a=memory x a) ->G x ->G y) ->
(forall a b,reached driver s frame_finish_select a ->has_word a(strlit "done")(n2w 1) ->evaluate(frame_finish_select,a)=(None,b) ->
lower<=clock b ->L a ->G b /\(has_word b(strlit "go")(n2w 0) \/L b)) ->
(forall a b (op:word 8),reached driver s frame_dispatch_call a ->eval a frame_opcode_fetch=Some(ValWord(w2w op)) ->
~priced_stack_at a op ->evaluate(frame_dispatch_call,a)=(None,b) ->lower<=clock b ->L a ->L b) ->
evaluate(driver,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->G t.
Proof.
intros L M Start Gf Heap Transfer Finish Other Run Limit.
assert(Lf:forall x y:state 64 F,state_frame y=state_frame x ->L x ->L y).
{ intros x y E (R & ev & rec & Fr & Low & Gap & Stack);split;[exact(Gf x y E R)|exists ev,rec;split;[exact Fr|split;[exact Low|split;[exact Gap|change(startup_stack(state_frame y)ev rec);now rewrite E]]]]. }
apply(driver_continuing_invariant L G s t rv lower Lf Gf Start (proj1 Start));[|exact Run|exact Limit].
intros x y j At Iter Work Time Before.
destruct(iteration_launch_results driver s x y (path_code _ _ (proj1 M) _ _ At) At Iter)as[(mid & fin & Site & _ & Done & Frame & End & ->)|(pc & out & Site & Body & ->)].
- destruct(Finish _ _ Site Done End Time (Lf _ _ Frame Before))as(R & [Stop|Next]);split;try solve[eapply(Gf fin);[reflexivity|exact R]].
+ intro On;destruct(frame_loop_enter _ On)as(w & Guard & Pos & _).
pose proof(leave_word x fin (strlit "done")(strlit "go")(n2w 0) ltac:(discriminate) Stop)as Go.
cbn[frame_guard eval]in Guard;rewrite Go in Guard;injection Guard as <-;contradiction Pos;reflexivity.
+ intros _;eapply(Lf fin);[reflexivity|exact Next].
- set(a:=frame_call_state(before_selection x)pc)in *.
pose proof(Lf x a eq_refl Before)as La;destruct(frame_fetch_byte a out Body)as(op & Fetch).
assert(Next:L out).
{ destruct(classic(priced_stack_at a op))as[Test|No];[|exact(Other a out op Site Fetch No Body Time La)].
destruct La as(Ga & ev & rec & Fr & Low & Gap & St). destruct(Heap a Ga)as(hp & H & Max).
assert(Lift:startup_stack out ev rec /\(forall k,List.In k catalog_opcode_keys ->FLOOKUP(globals out)k=FLOOKUP(globals a)k) /\forall p,w2n p+8<=w2n hp ->memory out p=memory a p).
{ exact(priced_dispatch_footprint a out ev rec hp op Test Fetch (path_mapped _ _ _ _ M Site) Fr Low Gap St H Max Body). }
destruct Lift as(S & K & W);split;[exact(Transfer a out hp Site Body H K W Ga)|exists ev,rec;auto]. }
split;[eapply(Gf out);[reflexivity|exact(proj1 Next)]|intros _;eapply(Lf out);[reflexivity|exact Next]].
Qed.
End Qz1911.

Module Qz1912.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1d Qz3 Qz5 Qz17 Qze5 Qz46 Qz2b2 Qzdb Qz9e0 Qz9df Qz9e1 Qzd8a Qz322 Qz2a3 Qz7e Qz19d Qz1a3 Qz9d3 Qz1c6 Qz1c5 Qz2c4 Qzc Qz10 Qzf Qz4ab Qz2e4 Qzd8c Qz94f Qz50 Qz2a0 Qz8c Qz1a2 Qz1.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qzd6b.
Import Qzf00 Qz1bf Qzedd Qzed6 Qze5 Qz46 Qz2ff Qz45a Qz1c2 Qz1c5 Qz457 Qz3c Qzf01 Qz51 Qz90 Qzed7.
Import Parameters.
Import Qz456 Qz455 Qzf3f Qzf3a Qz1a3 Qz454 Qz25f Qz1b Qz44c Qz251 Qz453 Qz2c3 Qzf40 Qz7f.
Import Qz1775 Qzf41 Qz2f5.
Import Qz321 Qz49 Qz34d Qz45b Qz458 Qzfc.
Import Qz18a4 Qz18a9 Qzf0b Qzde9 Qz162 Qz4b Qz9ff.
Section RegisteredFinish.
Context {F:Type}(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop)(watch:word 64->Prop).
Local Abbreviation reg s:=(@registered_heap F s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes).
Definition registered_frame_step(s t:state 64 F):=reg s ->reg t /\forall a,watch a ->memory t a=memory s a.
Lemma root_finish_registered(s t:state 64 F):mapped s ->owns packet bytes ->w2n msg+176<=w2n packet ->
evaluate(root_finish,s)=(None,t) ->registered_frame_step s t.
Proof.
intros M Owned Room Run Reg;pose proof(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
assert(Keys:forall k,keeps_key k(fun _=>false)root_finish=true ->FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros k Q;refine(run_keeps_key k (fun _=>false) _ (root_finish,s)(proj1 M) Q _ _ Run).
apply forallb_forall;intros item _;reflexivity. }
pose proof(root_restore_memory _ _ Run)as Mem;split;[|intros;now rewrite Mem].
pose proof(proj1 Reg)as(hp & os & fs & warm & Ptr & Al & Max & _).
assert(Heap:table_heap_frame s t hp hp).
{ constructor;[exact Ptr|unfold heap_ptr_at;rewrite Keys by reflexivity;exact Ptr|exact Al|exact(conj(N.le_refl _)Max)|
apply Keys;reflexivity|apply Keys;reflexivity|exact Dom|exact Byte|intros;now rewrite Mem]. }
apply(registered_table_heap_frame s t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp hp M Reg Owned Room Heap);apply Keys;reflexivity.
Qed.
Definition finish_frame_sites(s:state 64 F)lower:=
(forall ep,evaluate(Qz455.epilogue_call,s)=(None,ep) ->
eval s(gas_load(strlit "ev")160)<>Some(ValWord(n2w 0)) ->
~(exists w,eval s(gas_load(strlit "cur_cont")24)=Some(ValWord w) /\FLOOKUP(globals s)(strlit "journal_n")=Some(ValWord w)) ->
lower<=clock ep ->registered_frame_step s ep) /\
(forall en res z,reached frame_finish_select s Qz34d.finish_body en ->finish_or_error res ->
evaluate(Qz34d.finish_body,en)=(res,z) ->lower<=clock z ->registered_frame_step en z) /\
(forall h last exn,reached frame_finish_select s child_catch h ->FLOOKUP(locals h)(strlit "err2")=Some exn ->
evaluate(child_catch,h)=(None,last) ->lower<=clock last ->registered_frame_step h last).
Theorem registered_finish_select(s t:state 64 F)lower:
mapped s ->owns packet bytes ->w2n msg+176<=w2n packet ->has_word s(strlit "done")(n2w 1) ->
evaluate(frame_finish_select,s)=(None,t) ->lower<=clock t ->finish_frame_sites s lower ->registered_frame_step s t.
Proof.
intros M Owned Room Done Exec Cut (Rollback & Finish & Catch) Init.
set(G:=fun u:state 64 F=>reg u /\forall a,watch a ->memory u a=memory s a).
assert(L:G s)by(split;[exact Init|reflexivity]).
assert(Transfer:forall x y,state_frame y=state_frame x ->G x ->G y).
{ intros x y E (R & W);split;[exact(registered_message_frame x y _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ E R)|].
intros a A;exact(eq_trans(f_equal(fun z=>memory z a)E)(W a A)). }
assert(Pass:forall x y,registered_frame_step x y ->G x ->G y).
{ intros x y Step (R & W);destruct(Step R)as(End & Move);split;[exact End|intros a A;exact(eq_trans(Move a A)(W a A))]. }
assert(Time:forall p x r z,reached frame_finish_select s p x ->evaluate(p,x)=(r,z) ->lower<=clock z).
{ intros p x r z Site E;pose proof(reached_return_time _ _ _ _ Site)as H;rewrite Exec,E in H;cbn[snd]in H;lia. }
change(G t);pose proof Exec as Run;pose proof(proj1 M)as C.
assert(On:eval s finish_condition=Some(ValWord(n2w 1)))by(cbn[finish_condition frame_finish_select frame_iteration function_body guestFn_run_frames body eval];rewrite Done;reflexivity).
assert(At:reached frame_finish_select s finish_when_done s).
{ apply(reached_child _ _ _ _ _ _ (reached_root _ _));change(child_run(If finish_condition finish_when_done panLang.Skip)s finish_when_done s);
exact(branch_run _ _ _ _ _ On). }
change(evaluate(If finish_condition finish_when_done panLang.Skip,s)=(None,t))in Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite On in Run;change(negb(bool_decide(n2w 1=n2w 0:>word 64)))with true in Run;cbn iota in Run.
rewrite choose_child_shape in Run,At.
destruct(seq_done _ _ _ _ Run)as(x & Skip & Rest);rewrite evaluate_eqn in Skip;injection Skip as <-.
destruct(seq_done _ _ _ _ Rest)as(ep & Epi & Choice).
assert(E:G ep).
{ destruct(classic(eval s(gas_load(strlit "ev")160)=Some(ValWord(n2w 0))))as[Clean|Dirty].
- exact(Transfer s ep (clean_epilogue_state s ep C Clean Epi) L).
- destruct(classic(exists w,eval s(gas_load(strlit "cur_cont")24)=Some(ValWord w) /\FLOOKUP(globals s)(strlit "journal_n")=Some(ValWord w)))as[(w & Snap & Count)|Changes].
+ exact(Transfer s ep (matched_epilogue_state s ep w C Snap Count Epi) L).
+ apply(Pass s ep);[apply(Rollback ep Epi Dirty Changes);pose proof(evaluate_clock _ _ _ _ Choice);lia|exact L]. }
assert(Path:reached frame_finish_select s choose_child ep).
{ eapply reached_child;[eapply reached_child;[exact At|apply seq_right_run;rewrite evaluate_eqn;reflexivity]|apply seq_right_run;exact Epi]. }
unfold choose_child in Choice;rewrite evaluate_eqn in Choice;cbn[evaluate_body]in Choice.
destruct(eval ep kind_test)as[[[w]| |]|]eqn:Kind;try discriminate Choice.
pose proof(branch_run kind_test root_finish child_arm ep w Kind)as B.
destruct(negb _)eqn:Side.
- exact(Pass ep t(root_finish_registered ep t (path_mapped _ _ _ _ M Path) Owned Room Choice) E).
- pose proof(reached_child _ _ _ _ _ _ Path B)as Arm.
destruct(step_decl_path _ _ _ _ _ _ _ _ Arm Choice)as(v & u & [= <-] & Invoke & Body & ->).
destruct(normal_finish_invocation _ _ _ _ (path_code _ _ C _ _ Invoke) Invoke Body)as(en & Here & Entry & [(rv & z & Ret & Exit)|(exn & z & Throw & h & last & Caught & H & Err & Hand & End)]).
+ apply(Transfer z (leave_local ep u(strlit "err2")) Exit).
exact(Pass en z(Finish en (Some(panSem.Return rv)) z Here Logic.I Ret (Time _ _ _ _ Here Ret))(Transfer ep en Entry E)).
+ apply(Transfer last (leave_local ep u(strlit "err2")) End).
apply(Pass h last(Catch h last exn Caught Err Hand (Time _ _ _ _ Caught Hand)));apply(Transfer z h H).
exact(Pass en z(Finish en (Some(Exception(strlit "EvmErr")exn)) z Here eq_refl Throw (Time _ _ _ _ Here Throw))(Transfer ep en Entry E)).
Qed.
End RegisteredFinish.
End Qz1912.

Module Qz1913.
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
Import Qz9ec Qz14f7 Qzd5c Qzd46 Qzdb Qz436.
Open Scope N_scope.

Import alignment.
Import Qz154e Qzd6a Qz14f2 Qz151c Qz1444 Qzefa Qz9fd Qzc2d Qzc30 Qz14f4 Qz1443 Qzd63 Qz889 Qz14f3 Qz14e3 Qzd5f Qzd64 Qz1433 Qz1441 Qz67b Qzcda Qz162.
Import Qzd6c Qz1552 Qzd6b.
Import Qz6b0 Qzdeb Qzdec Qzdee Qz1494 Qz9f7 Qz1 Qz1a3 Qz17 Qz5 Qz3 Qz19d Qz7e Qz183 Qzdb Qz39b Qz6af.
Import Qz13e7 Qz14e8 Qz14e7 Qzdea Qzf0b Qzd57 Qzdd9 Qz14be Qz6b5 Qzd66 Qz6b3 Qzd60 Qz1550 Qz14e9.
Import Qzd62.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qzd6b Qzdb Qz3 Qz1 Qzd5c Qz46 Qzd57 Qzdd9 Qz11fa Qz17 Qz2ff Qzd63 Qzf17 Qz50 Qz7e Qzddf Qzd6c Qz5 Qz67b Qz162 Qz4b.

Open Scope N_scope.

Import Qzdea Qzc30 Qz6b5 Qzd66 Qz6b3 Qz889 Qz9f7 Qzf0b.
Import Qz1553 Qz14f1 Qz154f.
Import Qz1757.
Import Qz170c Qz11fa Qz1758 Qz1656 Qz14e8 Qz14e7 Qzd60.
Import Qz14e9.
Theorem cold_catalog_grows_located {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first owns packet bytes hp top old fresh warm:
mapped s ->runtime_registered_packet s bs pl rows n bo arr tx log buf cell dir floor packet bytes ->
owned_rollback_layout s bs tx msg fence first hp old fresh warm owns ->
(forall a,lookup_layout_cell bs tx msg(old++fresh)a ->memory t a=memory s a) ->
heap_ptr_at t top ->w2n hp<=w2n top ->
FLOOKUP(globals t)(strlit "bal_accounts")=FLOOKUP(globals s)(strlit "bal_accounts") ->
FLOOKUP(globals t)(builder_index_name false)=FLOOKUP(globals s)(builder_index_name false) ->memaddrs t=memaddrs s ->be t=be s ->
(forall parts records zones,catalog_directory s hp dir parts records zones ->
catalog_address_floor dir records zones floor ->forall b len,directory_read_piece s hp dir parts records zones b len ->forall a,contained_word b len a ->memory t a=memory s a) ->
(forall ix,FLOOKUP(globals s)(builder_index_name false)=Some(ValWord(table_address ix)) ->instance_ready s hp ix ->w2n arr+128<=w2n(table_address ix) ->
forall b len,instance_segments ix b len ->forall a,contained_word b len a ->memory t a=memory s a) ->
runtime_registered_packet t bs pl rows n bo arr tx log buf cell dir floor packet bytes.
Proof.
intros M (h & parts & records & zones & os & fs & index & H & Dir & B & T & Group & Strong & Sep & Name & Width & Start & Ready & Apart & Scratch & Safe & Floor & Bound & Regions & Registered & IndexAway)
(Ptr & Al & Max & BL & TL & MF & Fst & Limit & BG & TG & Block & Tx & Warm & Gr & ND & Bounds) Cold Stop Grow Accounts Key Dom Byte Pieces Ix.
unfold heap_ptr_at in H,Ptr;rewrite Ptr in H;injection H as <-.
assert(Full:forall r,List.In r(old++fresh) ->reusable_instance_ready s hp r).
{ intros r I;exact(proj1(proj1 Gr r(in_or_app _ _ _ (or_introl I)))). }
assert(EqB:os=old).
{ apply(reusable_bound_rows_agree s hp hp bs _ _ _ B Block);intros r I;[exact(proj1(proj1 Group r(in_or_app _ _ _ (or_introl I))))|apply Full;apply in_or_app;auto]. }
assert(EqT:fs=fresh).
{ apply(reusable_bound_rows_agree s hp hp tx _ _ _ T Tx);intros r I;[exact(proj1(proj1 Group r(in_or_app _ _ _ (or_intror I))))|apply Full;apply in_or_app;auto]. }
subst os fs.
assert(RowWords:forall r,List.In r(old++fresh) ->forall b len a,instance_segments r b len ->contained_word b len a ->memory t a=memory s a).
{ intros r I b len a S C;apply Cold;right;right;right;exists r,b,len;auto. }
pose proof(catalog_directory_piece_frame s t hp top dir parts parts records zones Dir M Dom Byte Stop Grow (or_introl eq_refl)Accounts(Pieces _ _ _ Dir Floor))as Dt.
exists top,parts,records,zones,old,fresh,index;split;[exact Stop|split;[exact Dt|]].
split.
- apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros a C;apply Cold;now left]|exact B].
intros spec I;apply in_app_or in I as[I|[<-|[]]];[exact(planned_offsets _ _ block_rows_checked _ I)|reflexivity].
- split.
+ apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros a C;apply Cold;right;now left]|exact T].
intros spec I;unfold tx_rows in I;cbn[List.In]in I;repeat destruct I as[<-|I];try contradiction;reflexivity || (vm_compute;discriminate).
+ split;[exact(runtime_group_data_frame s t hp top _ _ Group Grow Dom Byte (fun r b len a I=>RowWords r I b len a))|split].
* intros r I Case;refine(joint_ready_frame s t hp top r _ Grow Dom Byte (fun b len a S=>RowWords r I b len a S)).
apply(Strong r I);destruct Case as[Old|(i & Off & Slot)];[now left|right;exists i;split;[exact Off|]].
unfold gas_cell in *;rewrite <-Slot;symmetry;apply Cold;right;left.
unfold contained_word;assert(i+8<=72)by(cbn in Off;lia).
rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
* split;[exact Sep|split;[now rewrite Key|split;[exact Width|split;[exact Start|split]]]].
-- exact(joint_ready_frame s t hp top index Ready Grow Dom Byte (fun b len a S=>Ix index Name Ready Start b len S a)).
-- exact(conj Apart(conj Scratch(conj Safe(conj Floor(conj (N.le_trans _ _ _ Bound Grow)(conj Regions(conj Registered IndexAway))))))).
Qed.
Theorem cold_catalog_grows {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first owns packet bytes hp top old fresh warm:
mapped s ->runtime_registered_packet s bs pl rows n bo arr tx log buf cell dir floor packet bytes ->
owned_rollback_layout s bs tx msg fence first hp old fresh warm owns ->
(forall a,lookup_layout_cell bs tx msg(old++fresh)a ->memory t a=memory s a) ->
heap_ptr_at t top ->w2n hp<=w2n top ->
FLOOKUP(globals t)(strlit "bal_accounts")=FLOOKUP(globals s)(strlit "bal_accounts") ->
FLOOKUP(globals t)(builder_index_name false)=FLOOKUP(globals s)(builder_index_name false) ->memaddrs t=memaddrs s ->be t=be s ->
(forall parts records zones,catalog_directory s hp dir parts records zones ->
forall b len,directory_read_piece s hp dir parts records zones b len ->forall a,contained_word b len a ->memory t a=memory s a) ->
(forall ix,FLOOKUP(globals s)(builder_index_name false)=Some(ValWord(table_address ix)) ->instance_ready s hp ix ->
forall b len,instance_segments ix b len ->forall a,contained_word b len a ->memory t a=memory s a) ->
runtime_registered_packet t bs pl rows n bo arr tx log buf cell dir floor packet bytes.
Proof.
intros M Cat L Keep Stop Grow Accounts Key Dom Byte Pieces Ix.
exact(cold_catalog_grows_located s t bs pl rows n bo arr tx log buf cell dir floor msg fence first owns packet bytes hp top old fresh warm
M Cat L Keep Stop Grow Accounts Key Dom Byte (fun ps rs zs D _=>Pieces ps rs zs D) (fun ix N R _=>Ix ix N R)).
Qed.
Theorem cold_rollback_catalog {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first owns packet bytes hp old fresh warm:
mapped s ->runtime_registered_packet s bs pl rows n bo arr tx log buf cell dir floor packet bytes ->
owned_rollback_layout s bs tx msg fence first hp old fresh warm owns ->
(forall a,lookup_layout_cell bs tx msg(old++fresh)a ->memory t a=memory s a) ->
(forall key,FLOOKUP(globals t)key=FLOOKUP(globals s)key) ->memaddrs t=memaddrs s ->be t=be s ->
(forall parts records zones,catalog_directory s hp dir parts records zones ->
forall b len,directory_read_piece s hp dir parts records zones b len ->forall a,contained_word b len a ->memory t a=memory s a) ->
(forall ix,FLOOKUP(globals s)(builder_index_name false)=Some(ValWord(table_address ix)) ->instance_ready s hp ix ->
forall b len,instance_segments ix b len ->forall a,contained_word b len a ->memory t a=memory s a) ->
runtime_registered_packet t bs pl rows n bo arr tx log buf cell dir floor packet bytes.
Proof.
intros M Catalog Layout Cold Keys Dom Byte Pieces Ix.
refine(cold_catalog_grows s t bs pl rows n bo arr tx log buf cell dir floor msg fence first owns packet bytes hp hp old fresh warm
M Catalog Layout Cold _ (N.le_refl _) (Keys _) (Keys _) Dom Byte Pieces Ix).
unfold heap_ptr_at;rewrite Keys;exact(proj1 Layout).
Qed.
End Qz1913.

Module Qz1914.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Parameters.
Import Qz1913 Qz18a4 Qz1758 Qz170c Qzd6c Qzdea Qzf0b Qz14be Qzd5f Qz14e7 Qz162 Qzc2d Qz9fd Qz18bb Qz13e7 Qz4b Qz17 Qz11fa Qz39b Qz67b Qzc30 Qzd66 Qzd63 Qz6b5 Qz889 Qzd6b Qzdb Qze5 Qzd5c Qz5.
Open Scope N_scope.

Section Footprint.
Context {F:Type}(s:state 64 F)(bs tx msg fence first dir hp:word 64)(owns:word 64->N->Prop).
Local Abbreviation bound os fs warm:=
(List.Forall2(represents_block_row s bs)(block_rows++[account_index_table])os /\
List.Forall2(represents_block_row s tx)tx_rows fs /\List.Forall2(represents_block_row s msg)message_access_rows warm).
Definition registered_read_cell (a:word 64):=
(exists os fs warm,bound os fs warm /\w2n bs+80<=w2n hp /\w2n tx+72<=w2n hp /\w2n msg+176<=w2n hp /\reusable_instance_group s hp owns((os++fs)++warm) /\
lookup_layout_cell bs tx msg((os++fs)++warm)a) \/
(exists parts records zones b len,catalog_directory s hp dir parts records zones /\
directory_read_piece s hp dir parts records zones b len /\contained_word b len a) \/
(exists ix b len,FLOOKUP(globals s)(builder_index_name false)=Some(ValWord(table_address ix)) /\
instance_ready s hp ix /\instance_segments ix b len /\contained_word b len a).

Lemma registered_read_below a:registered_read_cell a ->w2n a+8<=w2n hp.
Proof.
intros[(os & fs & ws & _ & B & T & H & Group & Cell)|[(ps & rs & zs & b & len & D & P & C)|(ix & b & len & Name & R & S & C)]].
- destruct Cell as[C|[C|[C|(r & b & len & In & S & C)]]];unfold contained_word in C;try lia.
destruct(proj1 Group r In)as((Low & _ & Str & Ready) & _).
pose proof(reusable_table_contents_segments _ _ _ _ _ _ Ready Low Str b len S);lia.
- pose proof(directory_piece_bounds _ _ _ _ _ _ D b len P);unfold contained_word in C;lia.
- pose proof(instance_span s hp ix b len R S);unfold contained_word in C;lia.
Qed.

Theorem registered_read_frame (t:state 64 F) pl rows n bo arr log buf ws floor packet bytes top:
mapped s ->registered_heap s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes ->
heap_ptr_at s hp ->heap_ptr_at t top ->aligned 3 top ->w2n hp<=w2n top<=w2n heap_limit ->
(forall key,List.In key[strlit "bs";strlit "ts";strlit "bal_accounts";builder_index_name false] ->
FLOOKUP(globals t)key=FLOOKUP(globals s)key) ->memaddrs t=memaddrs s ->be t=be s ->
(forall a,registered_read_cell a ->memory t a=memory s a) ->
registered_heap t bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes.
Proof.
intros M (Group & Catalog) Ptr Stop Al Grow Keys Dom Byte Keep.
pose proof Group as(h & os & fs & warm & L).
assert(H:heap_ptr_at s h)by exact(proj1 L).
unfold heap_ptr_at in Ptr,H;rewrite Ptr in H;injection H as <-.
change(owned_rollback_layout s bs tx msg fence first hp os fs warm owns)in L.
pose proof L as(H & Ah & Hi & BsFit & TxFit & Floor & Top & First & Bs & Ts & Block & Tx & Warm & Gr & Unique & Bounds).
assert(W:forall os fs warm,bound os fs warm ->reusable_instance_group s hp owns((os++fs)++warm) ->forall a,lookup_layout_cell bs tx msg((os++fs)++warm)a ->memory t a=memory s a).
{ intros os0 fs0 warm0 Bound G a C;apply Keep;left;exists os0,fs0,warm0;split;[exact Bound|];repeat (split;[lia|]);exact(conj G C). }
split.
- destruct(runtime_group_snapshot s bs tx msg fence first hp owns Group H)as(os' & fs' & w' & B & T & A & Gr' & Recover).
exact(Recover t top Stop Al Grow (Keys _ (or_introl eq_refl)) (Keys _ (or_intror(or_introl eq_refl))) Dom Byte (W _ _ _ (conj B(conj T A)) Gr')).
- refine(cold_catalog_grows s t bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes hp top os fs warm
M Catalog L _ Stop (proj1 Grow) (Keys (strlit "bal_accounts") ltac:(cbn;tauto)) (Keys (builder_index_name false) ltac:(cbn;tauto)) Dom Byte _ _).
+ intros a [B|[T|[Msg|(r & b & len & In & S & C)]]];apply(W _ _ _ (conj Block(conj Tx Warm)) Gr);unfold lookup_layout_cell;try tauto.
right;right;right;exists r,b,len;repeat split;try assumption;try apply C;apply in_or_app;auto.
+ intros ps rs zs D b len P a C;apply Keep;right;left;exists ps,rs,zs,b,len;auto.
+ intros ix Name Ready b len S a C;apply Keep;right;right;exists ix,b,len;auto.
Qed.
End Footprint.
End Qz1914.

Module Qz1915.
Import Qz6b3 Qz6b5.
Import alignment.
Import Qzd63 Qz6af Qz9ec.
Import Qz9ff.
Import Qza15.
Import Qz60f Qzb33 Qz46 Qzb34 Qzb1e.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz7e Qz19d Qz191 Qz5f9 Qz2f5 Qz5da Qz5fa Qz5f8 Qz634 Qz630 Qz5f5 Qz3a5 Qz4b8 Qz1 Qz40a Qz5d9 Qz5db ProtectedGlobal Qz6b7 Qz5f6 Qz2f4.
Open Scope N_scope.

Import Parameters.
Import Qz99a Qz99b Qz99c Qz46c Qz5f2 Qz9b3 Qz8c Qz1a2 Qz7 Qz51 Qz7f Qz17.
Import Qz1a3 Qz516 Qz46b Qz9b4 Qz9bf Qz9c8 Qz4da Qz4d9 Qz4bf Qz4be Qz1d Qz19b Qz162 Qz4b Qz31f Qz316.
Import SourceSemantics.
Import Qz2ff Qz22 Qz43a Qz9cc Qz6b5 Qz6af Qz6b1 Qz6b0 Qz183 Qz655 Qz46 Qz431 Qz1d Qz973.
Import Qz9b5 Qz9c3 Qz681.
Local Opaque guestAst guest_table.
Import Qz9c4.
Import lemmas.
Import Qz437 Qzdb Qz1 Qz63 Qz7f Qz46 Qz9e6 Qz9e5.
Import Qz9ed Qz9e4 Qz46b Qz99b Qz9e2 Qz46c Qz792 Qza00 Qz384 Qz9a8 Qz431 Qz2ff Qz1a2 Qz194 Qz51.
Import Qza09 Qza0a Qza0b Qza02.
Import Qzb18 Qzb19.
Import Qzb35 Qzb1a.
Import Qzb36 Qzb37 Qzb51 Qzb93 Qzbd0 Qzb52 Qzb90 Qzb8f Qz7fa Qza14 Qz436.
Import Qzbd1 Qzbd4.
Import Qz31c Qzc6d Qzc76 Qzc77.
Import Qzc78 Qzca2 Qzca3 Qzc98 Qz2a0.
Import Qzca4 Qzcaa Qzca8 Qzcab Qz5ea Qz8c.
Import Qzcce Qzccf Qzc9a Qzc86 Qzc83 Qz248 Qz2c8 Qz511 Qz516 Qzc6c Qz5f Qz2f5.
Import Qzcd0 Qz1c7 Qza01.
Import Qzcd3 Qzcd2 Qz29d Qzcd6 Qzcdb.
Import Qzcdc Qzd24 Qzd25 Qzd26 Qzd27 Qzd28.
Import Qzd4a Qzd48 Qzd46 Qzd4b.
Import Qzd5c Qzd5d Qzce4 Qzce6 Qzce5 Qz50.
Import Qzc2f.
Import Qzd5e Qzc30 Qz9fd Qzced Qzcda Qzd5f Qzd54 Qzd57.
Import Qzc2d Qz889 Qzd60 Qz5c4 Qz9f7.
Import Qz67b Qzd66 Qz6b3 Qzd6c Qzd6b Qzdea Qzdf9 Qz9ec Qza4 Qz9f2.
Lemma message_prefix_region bs pl rows n bo arr tx log builder msg_fence first:
message_table_regions bs pl rows n bo arr tx log builder msg_fence first (n2w 88)(w2n bs+80-88).
Proof. left;left;do 5 right;auto. Qed.
Lemma table_segment_above_prefix {F}(s:state 64 F)hp r (bs:word 64) base len:
reusable_instance_ready s hp r ->instance_segments r base len ->
segment_apart(n2w 88)(w2n bs+80-88)base len ->w2n bs<=w2n base.
Proof.
intros(Base & Width & Wide & Rep) Seg Sep.
destruct(reusable_table_contents_segments s hp _ _ _ _ Rep Base Wide base len Seg)as(Low & Pos & _).
unfold segment_apart in Sep;change(w2n(n2w 88:word 64))with 88 in Sep;lia.
Qed.
Lemma runtime_below_block_frame {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first:

runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->

globals t=globals s ->memaddrs t=memaddrs s ->be t=be s ->(forall addr,w2n bs<=w2n addr ->memory t addr=memory s addr) ->
runtime_message_tables t bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros (hp & old & fresh & warm & Ptr & Al & Limit & BsFit & TxFit & Floor & Top & First & Bs & Ts & Block & Tx & Warm & Gr & Unique & Bounds) Gl Dom Byte W.
exists hp,old,fresh,warm;split;[unfold heap_ptr_at;now rewrite Gl|].
split;[exact Al|split;[exact Limit|split;[exact BsFit|split;[exact TxFit|split;[exact Floor|split;[exact Top|split;[exact First|]]]]]]].
split;[rewrite Gl;exact Bs|split;[rewrite Gl;exact Ts|]].
split.
- apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x [L E];apply W;lia]|exact Block].
intros row I;apply in_app_or in I as[I|[<-|[]]];[exact(planned_offsets _ _ block_rows_checked _ I)|reflexivity].
- split.
+ apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x [L E];apply W;lia]|exact Tx].
intros row I;unfold tx_rows in I;cbn[List.In]in I;repeat destruct I as[<-|I];try contradiction;reflexivity || (vm_compute;discriminate).
+ split.
* apply(transfer_table_bindings s t msg _ _ 176 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x [L E];apply W;lia]|exact Warm].
intros row [<-|[<-|[]]];vm_compute;discriminate.
* split;[|exact(conj Unique Bounds)].
apply(runtime_group_data_frame s t hp hp _ _ Gr (N.le_refl _) Dom Byte).
intros r b len a R Seg [L E];destruct(proj1 Gr r R)as(Ready & Away).
specialize(Away _ _ b len (message_prefix_region bs pl rows n bo arr tx log builder fence first) Seg).
pose proof(table_segment_above_prefix s hp r bs b len Ready Seg Away);apply W;lia.
Qed.
End Qz1915.

Module Qz1916.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qz1913 Qz1914 Qz18a4 Qz1915 Qz1758 Qzd60 Qz11fa Qz170c Qz9f7 Qz39b Qz14f4 Qz14e9 Qz14be Qz1757 Qz14e8 Qz17 Qz4b Qz9e1 Qz18a9 Qzf0b Qz6b5 Qz162 Qzd63 Qz50 Qze5 Qzc30.
Import Qz14e7 Qzc2d Qzdea Qz13e7 Qzd6c Qz67b.
Open Scope N_scope.
Theorem registered_heap_above {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first owns packet bytes lo:
mapped s ->registered_heap s bs pl rows n bo arr tx log buf cell dir floor msg fence first owns packet bytes ->
owns(n2w 88)(w2n bs+80-88) ->lo<=w2n bs ->lo<=floor ->lo<=w2n arr+128 ->
(forall k,List.In k [strlit "heap_ptr";strlit "bs";strlit "ts";strlit "bal_accounts";builder_index_name false] ->
FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->memaddrs t=memaddrs s ->be t=be s ->
(forall a,lo<=w2n a ->w2n a+8<=w2n heap_limit ->memory t a=memory s a) ->
registered_heap t bs pl rows n bo arr tx log buf cell dir floor msg fence first owns packet bytes.
Proof.
intros M (G & Cat) Prefix Low Floor Arr Keys Dom Byte Words.
destruct G as(hp & old & fresh & warm & L).
change(owned_rollback_layout s bs tx msg fence first hp old fresh warm owns)in L.
pose proof L as(H & Al & Max & BL & TL & MF & Fst & Limit & BG & TG & Block & Tx & Warm & Gr & ND & Bounds).
assert(Stop:heap_ptr_at t hp)by(unfold heap_ptr_at;rewrite Keys by(now left);exact H).
assert(RowWords:forall items,reusable_instance_group s hp owns items ->
forall a,lookup_layout_cell bs tx msg items a ->memory t a=memory s a).
{ intros items Group a [C|[C|[C|(r & b & len & R & Seg & C)]]];unfold contained_word in C;try solve[apply Words;lia].
destruct(proj1 Group r R)as(Ready & Apart).
pose proof(table_segment_above_prefix s hp r bs b len Ready Seg (Apart _ _ b len Prefix Seg)).
destruct Ready as(Base & _ & Str & Live).
pose proof(reusable_table_contents_segments s hp _ _ _ _ Live Base Str b len Seg).
apply Words;lia. }
split.
- assert(G:runtime_tables_owning s bs tx msg fence first owns)by(exists hp,old,fresh,warm;exact L).
destruct(runtime_group_snapshot s bs tx msg fence first hp owns G H)as(os & fs & ws & _ & _ & _ & Group & Recover).
exact(Recover t hp Stop Al (conj(N.le_refl _)Max) (Keys (strlit "bs") ltac:(cbn;tauto)) (Keys (strlit "ts") ltac:(cbn;tauto)) Dom Byte (RowWords _ Group)).
- refine(cold_catalog_grows_located s t bs pl rows n bo arr tx log buf cell dir floor msg fence first owns packet bytes hp hp old fresh warm
M Cat L _ Stop (N.le_refl _) (Keys (strlit "bal_accounts") ltac:(cbn;tauto)) (Keys (builder_index_name false) ltac:(cbn;tauto)) Dom Byte _ _).
+ intros a [C|[C|[C|(r & b & len & In & S & C)]]];apply(RowWords _ Gr);[now left|right;now left|right;right;now left|].
right;right;right;exists r,b,len;split;[apply in_or_app;now left|auto].
+ intros ps rs zs D Floors b len Piece a C.
pose proof(directory_piece_bounds _ _ _ _ _ _ D b len Piece);destruct D as(_ & _ & _ & _ & _ & Lists).
pose proof(catalog_read_piece_floor s hp dir ps rs zs floor Lists Floors b len Piece).
apply Words;unfold contained_word in C;lia.
+ intros ix Name Ready Start b len Seg a C.
pose proof(instance_span s hp ix b len Ready Seg).
apply Words;unfold contained_word in C;lia.
Qed.
End Qz1916.

Module Qz1917.
Import Base.
Import words.
Import string.
Import mlstring.
Import Qzed7 Qzed6.
Open Scope N_scope.
Definition blob_effect f:=stack_effect f ||bool_decide(f=strlit "calculate_blob_gas_price").
Example blob_opcode_checked:opcode_effect_check blob_effect 3(n2w 74)=true.
Proof. vm_compute;reflexivity. Qed.
End Qz1917.

Module Qz1918.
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
Import Qz3 Qz5 Qz1a3 Qz7e Qz480 Qz45.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz481 Qz482 Qz483.
Fixpoint primitive_evm_error_free (allow:mlstring->bool)(p:prog 64):bool:=
match p with
|Seq a b|If _ a b=>primitive_evm_error_free allow a && primitive_evm_error_free allow b
|Dec _ _ _ q|While _ q=>primitive_evm_error_free allow q
|panLang.Call None f _|panLang.Call (Some(_,None)) f _=>allow f
|panLang.Call _ _ _=>false
|DecCall _ _ f _ q=>allow f && primitive_evm_error_free allow q
|Raise tag _=>negb(bool_decide(tag=strlit "EvmErr"))
|panLang.Primitive _ _ _|panLang.Break|panLang.Continue|ShMemStore _ _ _|panLang.ExtCall _ _ _ _ _=>true
|_=>nonthrowing_loop_code p end.
Lemma primitive_evm_error_free_sound {F} allow: (forall f,allow f=true ->@callee_avoids F f) ->
forall p,primitive_evm_error_free allow p=true ->@avoids_evm_error F p.
Proof.
intros Env p;induction p;intro B;cbn [primitive_evm_error_free] in B.
all:try solve[intros s t err C;exact(nonthrowing_loop_sound (_,s) B _ err t)].
all:try solve[intros s t err C E;rewrite evaluate_eqn in E;discriminate E].
all:try solve[intros s t err C E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;destruct(extra.OPT_MMAP _ _)in E;[destruct(pan_primop _ _)in E;[destruct(is_valid_value _ _ _)in E|]|];discriminate E].
all:try solve[apply avoids_dec;auto|apply avoids_loop;auto|apply avoids_shared_store|apply avoids_external_call].
all:try solve[apply Bool.andb_true_iff in B as[L R];apply avoids_seq;auto].
all:try solve[apply Bool.andb_true_iff in B as[L R];apply avoids_branch;auto].
all:try solve[apply avoids_foreign_raise;intro E;subst;discriminate B].
all:try solve[apply Bool.andb_true_iff in B as[L R];apply avoids_bound;auto].
destruct o as[[dst [[tag[key h]]|]]|];[discriminate B|apply avoids_plain_call;auto|apply avoids_tail_call;auto].
Qed.
Fixpoint primitive_evm_safe_callee (fuel:nat)(name:mlstring):bool:=
match fuel with O=>false|S k=>match FLOOKUP guest_table name with
|Some(_, (p,_))=>primitive_evm_error_free(primitive_evm_safe_callee k)p|None=>false end end.
Lemma primitive_evm_safe_callee_sound {F} fuel name:primitive_evm_safe_callee fuel name=true ->@callee_avoids F name.
Proof.
revert name;induction fuel as[|k IH];intros name H;[discriminate H|].
cbn [primitive_evm_safe_callee] in H;intros args p ls rt L;unfold lookup_code in L.
destruct(FLOOKUP guest_table name) as[[ps[b sh]]|] eqn:Fn;[|discriminate H];destruct(_ && _)%bool in L;[injection L as <- _ <-|discriminate L].
exact(primitive_evm_error_free_sound _ (fun f=>IH f) b H).
Qed.

Import Qz16a0.
Example blob_cannot_raise_evm:primitive_evm_error_free(primitive_evm_safe_callee 11)blob_price_body=true.
Proof. vm_compute;reflexivity. Qed.
Lemma blob_price_avoids_error {F}:@avoids_evm_error F blob_price_body.
Proof. exact(primitive_evm_error_free_sound _ (primitive_evm_safe_callee_sound 11) _ blob_cannot_raise_evm). Qed.
End Qz1918.

Module Qz1919.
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
Open Scope N_scope.
Import Parameters.
Import Qz1a2 Qz1 Qz7e Qz3 Qz5 Qz3c Qz17 Qz50 Qz45e Qz472 Qzee0 Qza8 Qz90 Qz1bf Qz1c5 Qz473 Qz458 Qz1a3 Qz9df Qz1c2.
Local Opaque evaluate guest_table.
Lemma call_handler_return {F} root (start s z:state 64 F) op ret:
op=244 \/op=250 -> code s=guest_table ->has_word s(strlit "op")(n2w op) ->
reached root start dispatcher s -> evaluate(dispatcher,s)=(Some(panSem.Return ret),z) ->
exists en t value,reached root start(function_body(opcode_decl op))en /\
state_frame en=state_frame s /\evaluate(function_body(opcode_decl op),en)=(Some(panSem.Return value),t) /\state_frame z=state_frame t.
Proof.
intros Op C O At Run.
assert(Route:exists n,dispatch_route(n2w op)dispatcher=Some(n,Some(handler_leaf(activation_name op)))).
{ destruct Op as[->| ->];eexists;reflexivity. }
destruct Route as(n & R).
pose proof(reached_dispatch_route _ _ _ _ _ _ _ R O At)as Leaf.
destruct(dispatch_route_sound _ _ _ R s O)as(_ & Same & _);rewrite Same in Run.
destruct(call_then_return _ _ _ _ _ _ Run)as(vs & p & ls & sh & val & t & [= <-] & L & Body & Post).
assert(Fn:FLOOKUP guest_table(activation_name op)=Some([], (function_body(opcode_decl op),One))).
{ destruct Op as[->| ->];vm_compute;reflexivity. }
assert(Tick:clock s<>0).
{ pose proof(returning_discard_normal _ _ _ _ _ _ _ _ _ _ _ _ Run eq_refl L Body) as Normal.
intro Z;rewrite evaluate_eqn in Normal;cbn [evaluate_body extra.OPT_MMAP] in Normal;rewrite L,Z in Normal;discriminate Normal. }
pose proof(mapped_body _ _ _ _ _ _ _ _ _ C Fn L)as ->.
assert(Entry:Qz7e.entry_call s(activation_name op)[](function_body(opcode_decl op))ls sh)by(exists [];auto).
exists(set_locals ls(dec_clock s)),t,val;split.
- eapply reached_child;[eapply reached_child;[exact Leaf|apply seq_left_run]|apply(called_run _ _ _ _ _ _ _ Entry)].
- split;[reflexivity|split;[exact Body|rewrite evaluate_eqn in Post;cbn[evaluate_body eval]in Post;injection Post as _ <-;reflexivity]].
Qed.

Lemma normal_call_has_clock {F} kind f args (s t:state 64 F) :
evaluate(panLang.Call kind f args,s)=(None,t) ->clock s<>0.
Proof.
intros E Z. rewrite evaluate_eqn in E. cbn [evaluate_body]in E.
destruct(extra.OPT_MMAP(eval s)args)as[vs|]in E;[|discriminate E].
destruct(lookup_code(code s)f vs)as[[p [ls sh]]|]in E;[|discriminate E].
rewrite Z in E;discriminate E.
Qed.
Lemma reached_dispatch_entry {F} root(start s t:state 64 F) op:
code s=guest_table ->reached root start frame_dispatch_call s ->eval s frame_opcode_fetch=Some(ValWord op) ->
evaluate(frame_dispatch_call,s)=(None,t) ->reached root start dispatcher(dispatch_entry s op).
Proof.
intros C At Fetch E.
assert(Fn:FLOOKUP guest_table(strlit "op_dispatch")=Some([(strlit "op",One)],(dispatcher,One)))by(vm_compute;reflexivity).
assert(L:lookup_code(code s)(strlit "op_dispatch")[ValWord op]=Some(dispatcher,((FEMPTY |+ (strlit "op",ValWord op)),One))).
{ unfold lookup_code;rewrite C,Fn;match goal with |-context[bool_decide ?P]=>assert(B:bool_decide P=true)by(apply bool_decide_spec;repeat constructor);rewrite B end;reflexivity. }
assert(Tick:clock s<>0).
{ exact(normal_call_has_clock _ _ _ s t E). }
assert(Enter:Qz7e.entry_call s(strlit "op_dispatch")[frame_opcode_fetch] dispatcher(FEMPTY |+ (strlit "op",ValWord op))One).
{ exists [ValWord op];split;[cbn[extra.OPT_MMAP];rewrite Fetch;reflexivity|exact(conj L Tick)]. }
eapply reached_child;[exact At|apply(called_run _ _ _ _ _ _ _ Enter)].
Qed.
End Qz1919.

Module Qz191a.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import Qz16a0 Qz12f8 Qz5ea Qz5eb Qz891 Qzd2f Qz17 Qz1d Qz5 Qz3 Qz22 Qz437 Qz7e Qz162 Qz4b.
Import Parameters.
Import Qz13fd Qz13e9 Qz13fb Qzdff Qzed6 Qzed7 Qz13e8 Qz1917 Qzede Qzedb Qzef9 Qz2a5 Qz1918 Qz1919 Qzdb Qze5 Qz46 Qz2e4 Qz461 Qz2ff Qz1a3 Qz50 Qz51 Qz7f Qzc Qz1a2 Qz1 Qz2f5 ProtectedGlobal Qzd8a Qz1bf Qz1c5 Qz19d Qz45b Qz90 Qz9fd Qz1c2 Qz3e Qz4bf Qz2c8 Qz31f.
Open Scope N_scope.
Local Opaque evaluate guest_table dispatcher.
Definition blob_words_above {F}(initial:state 64 F)lo:=forall en t rv,
reached Qz1d.entry_call initial blob_price_body en ->
evaluate(blob_price_body,en)=(Some(panSem.Return rv),t) ->
forall a,lo<=w2n a ->memory t a=memory en a.
Example blob_catalog_keys:forallb(fun k=>call_global_check k(preserves_key k 10)blob_price_body)
(catalog_leaf_keys++[strlit "scratch_ptr";strlit "frame_mem_ptr"])=true.
Proof. vm_compute;reflexivity. Qed.

Theorem blob_interval_dispatch {F}(initial s t:state 64 F) ev rec lo:
mapped initial ->reached Qz1d.entry_call initial frame_dispatch_call s ->blob_words_above initial lo ->lo<=scratchStart ->
eval s frame_opcode_fetch=Some(ValWord(n2w 74)) ->frame_record ev ->scratchStart<=w2n rec ->
w2n rec+104<=w2n ev ->startup_stack s ev rec ->evaluate(frame_dispatch_call,s)=(None,t) ->
startup_stack t ev rec /\(forall k,List.In k catalog_opcode_keys ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) /\
forall a,lo<=w2n a ->w2n a+8<=scratchStart ->memory t a=memory s a.
Proof.
intros M Site Words Low Fetch Fr Rec Gap St Call.
pose proof(path_mapped _ _ _ _ M Site)as Ms.
apply(dispatch_frame_interval s t ev rec _ lo Fetch Ms Fr Rec Gap St);[|exact Call].
pose proof(reached_dispatch_entry _ initial s t (n2w 74)(proj1 Ms) Site Fetch Call)as At.
set(P:=fun x=>catalog_interval s x ev rec lo).
intros z r Run Good.
refine(checked_opcode_effects Qz1d.entry_call initial P
(fun x y D _ _=>catalog_interval_data s x y ev rec lo D) blob_effect _ M 3 (n2w 74)
(dispatch_entry s(n2w 74)) z r blob_opcode_checked eq_refl At (conj St(conj(fun _ _=>eq_refl)(fun _ _ _=>eq_refl))) Run Good).
intros site f args Check Here x p ls rt o u Visit (Sx & Kx & Wx) Enter Body Flow.
apply orb_true_iff in Check as[Basic|Price].
- destruct(stack_call_catalog_observation Qz1d.entry_call initial x ev rec M Fr site f args Basic Here x p ls rt o u Visit
(conj Sx(conj(fun _ _=>eq_refl)(fun _ _=>eq_refl))) Enter Body Flow)as(Su & Ku & Wu).
exact(conj Su(conj(fun k I=>eq_trans(Ku k I)(Kx k I))(fun a A B=>eq_trans(Wu a B)(Wx a A B)))).
- apply bool_decide_spec in Price;subst f.
pose proof(path_mapped _ _ _ _ M Visit)as Mx.
pose proof Enter as(vs & _ & Look & _).
assert(Fn:FLOOKUP guest_table(strlit "calculate_blob_gas_price")=Some([(strlit "excess_blob_gas",One)],(blob_price_body,Comb[One;One;One;One])))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 Mx) Fn Look)as ->.
set(en:=set_locals ls(dec_clock x))in *.
assert(Inside:reached Qz1d.entry_call initial blob_price_body en).
{ eapply reached_child;[exact Visit|];destruct site;cbn[calls_here]in Here;try contradiction;destruct Here as[-> ->];
first[exact(called_run _ _ _ _ _ _ _ Enter)|exact(bound_run _ _ _ _ _ _ _ _ _ Enter)]. }
destruct o as[[| | | |v|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Flow;subst tag;exfalso;exact(blob_price_avoids_error en u ex(proj1 Mx) Body). }
pose proof(Words en u v Inside Body)as W.
assert(Key:forall k,List.In k(catalog_leaf_keys++[strlit "scratch_ptr";strlit "frame_mem_ptr"]) ->
FLOOKUP(globals u)k=FLOOKUP(globals x)k).
{ intros k I;pose proof(proj1(forallb_forall _ _) blob_catalog_keys k I)as Checked.
exact(full_globals_sound k _ (preserves_key_sound k 10) _ Checked en u _ (proj1 Mx) Body). }
assert(Field:forall off,off<=232 ->gas_cell u ev off=gas_cell x ev off).
{ intros off H;apply W;destruct Fr as(R & Fit & _);change(w2n ev+280<=2965299200)in Fit.
rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia. }
destruct Sx as(Ex & Cx & Empty & base & h & cap & fp & sp & B & H & Cap & Rest).
split.
+ split;[unfold active_child in *;rewrite Key by(cbn;tauto);exact Ex|split;[rewrite Key by(cbn;tauto);exact Cx|split]].
* destruct Empty as(w & E);exists w;rewrite Key by(cbn;tauto);exact E.
* exists base,h,cap,fp,sp;rewrite !Field by lia;rewrite !Key by(cbn;tauto);auto.
+ split;[intros k I;rewrite Key by(apply in_or_app;auto);exact(Kx k I)|].
intros a A Bnd;exact(eq_trans(W a A)(Wx a A Bnd)).
Qed.
End Qz191a.

Module Qz191b.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import Qz1911 Qz18a4 Qz1912 Qz1bf Qz1c5 Qze5 Qz17 Qzef9 Qz13e8 Qz18f9 Qz18fa Qz13fd Qz13ff Qz18fd Qz4b Qz162 Qzde9 Qz1a3 Qz31f Qzd6b Qzdb Qz50.
Open Scope N_scope.

Theorem registered_catalog_data_words {F}(a out:state 64 F)hp
bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes
(owns:word 64->N->Prop)(watch:word 64->Prop):
mapped a ->heap_ptr_at a hp ->owns packet bytes ->w2n msg+176<=w2n packet ->
(forall x,watch x ->w2n x+8<=w2n packet) ->memaddrs out=memaddrs a ->be out=be a ->
(forall k,List.In k catalog_opcode_keys ->FLOOKUP(globals out)k=FLOOKUP(globals a)k) ->
(forall p,w2n p+8<=w2n hp ->memory out p=memory a p) ->
registered_frame_step bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns watch a out.
Proof.
intros M H Owned Room Before Dom Byte Keys Words Reg.
pose proof(proj1 Reg)as(h & os & fs & warm & Ptr & Al & Max & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Fits).
pose proof(eq_trans(eq_sym H)Ptr)as Eq;injection Eq as <-.
assert(Frame:table_heap_frame a out hp hp).
{ constructor;[exact H|unfold heap_ptr_at;rewrite Keys by(cbn;tauto);exact H|exact Al|exact(conj(N.le_refl _)Max)|
apply Keys;cbn;tauto|apply Keys;cbn;tauto|exact Dom|exact Byte|exact Words]. }
split.
- refine(registered_table_heap_frame a out _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp hp M Reg Owned Room Frame _ _);apply Keys;cbn;tauto.
- intros x W;destruct(Fits _ _ Owned)as(_ & _ & Limit);pose proof(Before x W);apply Words;lia.
Qed.

Theorem registered_catalog_dispatch_words {F}(a out:state 64 F)hp
bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes
(owns:word 64->N->Prop)(watch:word 64->Prop):
mapped a ->heap_ptr_at a hp ->owns packet bytes ->w2n msg+176<=w2n packet ->
(forall x,watch x ->w2n x+8<=w2n packet) ->evaluate(frame_dispatch_call,a)=(None,out) ->
(forall k,List.In k catalog_opcode_keys ->FLOOKUP(globals out)k=FLOOKUP(globals a)k) ->
(forall p,w2n p+8<=w2n hp ->memory out p=memory a p) ->
registered_frame_step bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns watch a out.
Proof.
intros M H Owned Room Before Body Keys Words.
destruct(evaluate_invariants _ _ _ _ Body)as(Dom & _ & Byte & _).
eapply registered_catalog_data_words;eassumption.
Qed.
End Qz191b.

Module RegisteredStackPhrase.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import Qz1911 Qz18a4 Qz1912 Qz1bf Qz1c5 Qze5 Qz17 Qzef9 Qz13e8 Qz18f9 Qz18fa Qz13fd Qz13ff Qz18fd Qz4b Qz162 Qzde9 Qz1a3 Qz31f Qzd6b Qzdb Qz50.
Import Qz1916 Qz191a Qz1d Qz7e Qz2ff Qzf0b Qz18a9 Qzd6c Qz13e7.
Open Scope N_scope.
Import Qz191b Qz13e9 Qzed6 Qzdff Qzed7 Qz46 Qz45f Qz51.
Section RegisteredStackPhrase.
Context {F:Type}(origin:state 64 F)(ev rec bs pl rows n bo arr tx log buf ws dir:word 64)
(floor:N)(msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop)(watch:word 64->Prop).
Local Abbreviation reg s:=(registered_heap s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes).
Definition registered_stack_observation(s:state 64 F):=reg s /\ startup_stack s ev rec /\
forall x,watch x ->memory s x=memory origin x.
Lemma registered_stack_frame s t:state_frame t=state_frame s ->
registered_stack_observation s ->registered_stack_observation t.
Proof.
intros Frame (R & St & W);split;[exact(registered_message_frame s t bs pl rows n bo arr tx log buf ws dir floor packet bytes msg fence first owns Frame R)|split].
- apply(startup_stack_data s t ev rec);[exact(f_equal (@memory_globals F) Frame)|exact St].
- intros x X;exact(eq_trans(f_equal(fun z=>memory z x)Frame)(W x X)).
Qed.
Theorem registered_stack_phrase stmt s t o fuel:
checked_effects(effect_function stack_effect fuel)stmt=true ->mapped s ->frame_record ev ->
owns packet bytes ->w2n msg+176<=w2n packet ->(forall a,watch a ->w2n a+8<=w2n packet) ->
registered_stack_observation s ->evaluate(stmt,s)=(o,t) ->launch_flow o ->registered_stack_observation t.
Proof.
intros Check M Fr Owned Room Before (R & St & W) Run Flow.
destruct(stack_phrase_catalog_footprint stmt s t ev rec fuel o Check M Fr St Run Flow)as(St1 & Keys & Low).
pose proof(proj1 R)as(hp & os & fs & warm & Ptr & Al & Max & _).
change(w2n hp<=scratchStart)in Max.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
destruct(registered_catalog_data_words s t hp bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns watch
M Ptr Owned Room Before Dom Byte (fun k I=>Keys k(in_or_app _ _ _(or_intror I)))
(fun p B=>Low p(N.le_trans _ _ _ B Max)) R)as(R1 & W1).
split;[exact R1|split;[exact St1|intros a A;exact(eq_trans(W1 a A)(W a A))]].
Qed.
End RegisteredStackPhrase.
End RegisteredStackPhrase.

Module Qz191d.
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
Import Qz15d1 Qz15cc Qz6af Qzc30 Qzc2d Qz9f7 Qz9fd Qzd6c Qzdea Qz9fa Qz684 Qz183 Qz4b Qz3 Qz1 Qz17 Qz5 Qz63c Qz6ac Qz50 Qz6b0 Qz31f Qz889 Qz7e Qz67b Qz46 Qz162 Qz19d Qz1a3.
Import Qz15d2 Qz15d3 Qz15ce Qz5f7 Qz654.
Import Qz15d5 Qz15d6 Qz15c2.
Import Qz686 Qz15c3 Qz15b9.
Import Qz15c4 Qz68d Qz100d Qz12dd Qz15d7.
Import Permutation.
Import Qz15d9 Qz15c Qz157.
Import Qz15da Qz15cf Qz9fa Qz186.
Import lemmas.
Import Qz52c Qz683 Qz52b Qz15c Qz161.
Import Qzddf Qzdd9 Qzd57 Qzda5 Qzd5c Qzdb Qz39b.

Import Qz15db.
Import Qze0f Qze1d Qz15e5 Qz696 Qz68e.
Open Scope N_scope.
Import Qz15e6.

(* Every registered storage table pointer lies at or above lo. *)
Definition pointer_floor(lo:N)(prior:list table_instance):=forall p,registered_storage_table prior p ->lo<=w2n p.

Lemma pointer_floor_nil lo:pointer_floor lo [].
Proof. intros p(src & I & _);destruct I. Qed.




Lemma pointer_floor_cons lo prior fresh:
pointer_floor lo prior ->lo<=w2n(table_address fresh) ->pointer_floor lo(fresh::prior).
Proof.
intros Fl Lo p(src & I & A & B);destruct I as[<-|I];[rewrite <-A;exact Lo|exact(Fl p(ex_intro _ src(conj I(conj A B))))].
Qed.

(* The storage write result shape: same sources, or a fresh table at the new heap pointer, with the heap pointer nondecreasing. *)
End Qz191d.

Module Qz191e.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1242 Qz1647 Qz5dc Qz43b Qz2f4 Qz78e Qzc77 Qz40a Qz1677 Qz3a5 Qz2b7.
Import Parameters.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import panSem.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import Qz3 Qz5 Qz1 Qz2bf Qz2a5 Qz2b8 Qz90 Qz9df Qzd89 Qz39b Qz101b Qze5.
Import Qz46 Qzdb Qzd8a Qzd8d Qz251 Qz2a3 Qz1bf Qz1c5 Qz7e Qz50 Qzdef Qzd6b.
Import Qzd77 Qzde9 Qz17 Qz2f5 ProtectedGlobal Qz162 Qz4b Qz1a3 Qze5f Qzed2 Qz2df Qz2b2.
Import Qz2d9 Qzc Qz10 Qz7f Qz1a8 Qz4fa Qz45b Qzed3 Qz4f4 Qz4eb.
Import Qzed4 Qzed6 Qzdff Qz1a2 Qz461 Qz31f Qzdf8 Qzdfe Qz2ff Qz106 Qze2 Qz19d.
Import Qzed7 Qzed8 Qz45f Qz51 Qzede Qzedf Qzedb Qzedd Qz464 Qzef5 Qzef4 PlacedSites.
Import Qzfc4 Qzfc5 Qzfc6 Qz4f8 Qzf21 Qz4ac Qz64 Qz152 Qz2e4 Qzfd0 RunInvCont Qzfc7.
Import Qz944 Qzfc9 SiteEm Qzfbb Qzfba Qzfa6 Qzfac Qzf95 Qzfb8.
Import Qzfb9 Qzf9e Qzfcc Qzfd1 Qzfd2 Qzfce Qz441 Qz440 Qz444 Qzee9 Qz942 Qzfd3.
Import Qz943 HandlerFam3 Qzfd4 CoreSites2 Qzfa0 Qzfc0 Qzee1 Qzee5 Qzee4 Qz941 CoreSites3.
Import Qz100a Qz1a4 Qza4 Qz1be Qz100b Qz5f Qz63 Qz2f9 Qz100c Qz93e Qz4bf Qz100d.
Import Qzfb2 Qzfb1 Qz11f Qzfa8 Qz1a6 Qzf9c Qze4 Qzf9b Qz100e Qz1016 Qz1017 Qz1018.
Import Qz101a Qz3fe Qz3fc Qz3fa Qz7 Qzfbc Qz1015 Qz49 Qz2a0 Qz101c Qz8d9 Qz123d.
Import Qz123e Qz123f Qz1240 Qz1241 Qz1037 Qz5f5 Qz14b3 Qz5d9 Qz5da Qz316 Qz1d Qz5db.
Import Qz31a Qz5dd Qz1673 Qz166d Qz166e Qz1671 Qze75 Qz4d1 Qz1006 Qz1674 Qz6ba.
Import Qz975 Qz6ca Qz972 Qz973 Qz79b Qz123 Qzfd7 Qz29d Qz9dc Qzfd8.
Import Qzd0e Qzfda Qzfdb Qz977 Qz6c5 Qz159 Qz9de Qzd0f Qz5fa Qz436.
Import Qz46b Qz22 Qz31c Qz320 Qz99a Qz97e Qz431 Qz442 Qz6c0 Qz2f0 Qz400 Qz655.
Import Qz654 Qz5f7 Qz5ed Qz4b8 Qz4cb Qz5f8 Qz631 Qz3a4 Qz9e3 Qzd13 Qz5f9.
Import Qzfdd Qz60f Qz5d6 Qz4c1 Qz63b Qz630 Qz9b3 Qz632 Qz349 Qz5f2.
Import Qz633 Qz659 Qz3ac Qz46c Qz46a Qzd6c Qz638 Qz954 Qz6b8 Qz5f3 Qz634 Qz652.
Import Qzfed Qzfec Qzfee Qz19e Qz8c Qz5d2 Qz6a2 Qzd10 Qzaea Qzfd9.
Import Qzfeb Qzfde Qz196 Qzd7 Qza8 Qz126 Qz131 Qz197 Qz48 Qz3e Qz150 Qz3c3.
Import Qz198 Qz2b9 Qz4ab Qz4ad Qz2cb Qz352 Qz93f Qz9b0 Qzee0 Qz940 Qzee6.
Import Qzee7 Qz6d1 Qz43e Qz2f6 Qzeea Qzeeb Qzeee Qzeef Qz2b4 Qzfa3 Qzd91 Qz2a8.
Import Qz337 Qzfa4 Qzfcd Qzfef Qzff5 Qzff6 LowCells Qzff7 Qzff8 Qzffb Qzffc Qzdc8.
Import Qz843 Qzffd Qzffe Qzfff Qz4d6 Qz1000 Qz1004 Qz437 Qz4da.
Import Qz4d9 Qz1675 Qz1676 Qz1001 Qz1003 Qzd86 Qz4d5 Qz1002 Qz1672 Qz1670 Qz996.
Import Qzcda Qzd63 Qzd6a Qzd64 Qzd62 Qz9ec Qz1502 Qz684 Qzc2c Qz1569 Qz9ff Qza12.
Import Qz1568 Qz1134 Qz9b7 Qz1521 Qz14f3 Qz14d5 Qzced Qz99b Qz6b7 Qzcef Qz147d Qzd56.
Import Qz1567 Qz1557 Qzae9 Qz1471 Qz1566 Qz154e Qz1543 Qz1545 Qz14e9 Qz14e7 Qz14be Qz151c.
Import Qz14f2 Qzde3 Qz993 Qzde5 Qzcfa Qz146f Qz1544 Qze63 Qzd66 Qz67b Qzd82 Qz889.
Import Qz6b5 Qz6b0 Qzc30 Qzea7 Qzf31 Qz1560 Qz9fd Qz183 Qz66d Qz159b Qza15 Qzb33.
Import Qzb34 Qzb1e Qz191 Qz5f6 Qz99c Qz516 Qz9b4 Qz9bf Qz9c8 Qz4be Qz19b Qz43a.
Import Qz9cc Qz6af Qz6b1 Qz9b5 Qz9c3 Qz681 Qz9c4 Qz9e6 Qz9e5 Qz9ed Qz9e4.
Import Qz9e2 Qz792 Qza00 Qz384 Qz9a8 Qz194 Qza01 Qza09 Qza0a Qza0b Qza14 Qza02.
Import Qzb18 Qzb19 Qzb35 Qzb1a Qzb36 Qzb37 Qzb51 Qzb93 Qzbd0 Qzb52 Qzb90 Qzb8f.
Import Qz7fa Qzbd1 Qzbd4 Qzc6d Qzc76 Qzc78 Qzca2 Qzca3 Qzc98 Qzc6c Qzca4 Qzcaa.
Import Qzca8 Qzcab Qz5ea Qzcce Qzccf Qzc9a Qzc86 Qzc83 Qz248 Qz2c8 Qz511 Qzcd0.
Import Qz1c7 Qzcd3 Qzcd2 Qzcd6 Qzcdb Qzcdc Qzd24 Qzd25 Qzd26 Qzd27 Qzd28 Qzd4a.
Import Qzd48 Qzd46 Qzd4b Qzd5c Qzd5d Qzce4 Qzce6 Qzce5 Qzc2f Qzd5e Qzd5f Qzd54.
Import Qzd57 Qzc2d Qzd60 Qz5c4 Qz9f7 Qz66e Qz9fc Qzd65 Qzd75 Qz6b3 Qzde6 Qz43d.
Import Qz319 Qz1ad Qzd0d Qzd19 Qzd18 Qzde7 Qzea5 Qz891 Qzea6 Qz60 Qz159c Qz156a.
Import Qz159d Qze61.
Import Qz1688.
Import panProps.
Import finite_map alist.
Import extra.
Import words alignment.
Import Qzff1 Qz167b Qz167e Qz167d Qz1689 Qz168a.
Import Qz168b Qz167f Qz1243 Qz168d Qz1690 Qz168e Qz1691.
Import Qzc97 Qz1694 Qz1680 Qz1681 Qz1682 Qz1683.
Import Qzeed Qz1679 Qz1678 Qz167a Qz4b7 Qz1684 Qz71 Qz72 Qzeba Qz62f Qz167c.
Import Qz94 Qz4a Qz356 Qz357 Qz3c Qz95 Qz105 Qz77 Qz358 Qz359.
Import Qz38b Qz7a Qz30f Qz303 Qz78 Qz304 Qz1d9 Qz7b Qz387 Qz249 Qze6.
Import Qz3b6 Qz37f Qz386 Qz4d Qz61 Qz2 Qz3b7 Qz4c Qz3b8 Qz3b9.
Import Qz1b Qz31 Qz29f Qz3bb Qz3ae Qz33d Qzca Qz3bc Qz75 Qz3bd Qz3bf.
Import Qz3be Qz3c0 Qz3c1 Qz3c2 Qz3c4 Qz3c5 Qz3c6 Qz3c7 Qz3c8 Qz37e Qz3c9 Qz3cc.
Import Qz9a Qz3ce Qz3cd Qz3cf Qz3d0 Qz342 Qz33c Qz3d1 Qz42a Qz42d Qz42e.
Import Qz42f Qz430 Qz3f7 Qz427 Qz435 Qz434 Qz432 Qz317 Qz318 Qz346 Qz327 Qz323.
Import Qz2f7 Qz443 Qz447 Qz43c Qz1c6 Qz611 Qz5ef Qz612 Qz62e Qz448.
Import Qzef1 Qz474 Qz354 Qzff0 Qzdf2 Qzff3 Qzff4 Qz1685 Qz1686 Qz9d3 Qz1005 Qz1687.
Import Qz44e Qz322 Qz34e Qz34f Qz469 Qz2c9 Qz195 Qz4d0 Qz4ba Qz2cd Qz4d2.
Import Qza6 Qz4d4 Qz4bb Qz2c7 Qz199 Qz70 Qz399 Qz3a8 Qz3a7 Qz4db Qz4dc Qz9ba.
Import Qz9be Qz9c0 Qz9bc Qz9b6 Qz9c1 Qz743 Qz315 Qz65a Qz321 Qzd87 Qzdcf.
Import Qz1695 Qz169b.
Import Qz168f Qzb30 Qzb2d Qz1692 Qz1693 Qz1698 Qz169a Qz1699 Qz4 Qz1697 Qz1244.
Import Qz5eb Qz1ce Qz8 Qz3af Qz401.
Import Qz169d Qz169c.
Import Parameters SourceSemantics.
Import option.
Import Qz13a6 Qz1245 Qz1246 Qz1247 Qzcb4 Qzcb2 Qz2fd Qzcb5 Qzcb0 Qzcb1 Qz1a0 Qz19f.
Import Qz1c8 Qz3b2 Qz40 Qz3f Qzcad Qz52 Qz13 Qzcb3 Qz0 Qz32 Qz91 Qz7c.
Import Qz2fe Qz4e8 Qzcae Qzcaf Qz35 Qz36.
Import Qz12f8 Qza20 Qza21 Qz9cc Qz5ea Qz1244 Qz99a Qz5eb Qz169c Qz169e.
Import Qz890 Qz15d Qz63a Qz63c Qz63d Qz650 Qz651 Qz64b Qz5c5 Qz161.
Import Qz186 Qz17c Qz653 Qz525 Qz5e0 Qz5c6 Qz562 Qz656 Qz657 Qz5d0 Qz658 Qz52c.
Import Qz5ce Qz65e Qz65d Qz65f Qz664 Qz665 Qz67d Qz67a Qz67e.
Import Qz15c Qz67f Qz157 Qz538 Qz15a Qz53e Qz577 Qz59c Qz560 Qz54c Qz598 Qz535.
Import Qz680 Qz69c Qz69a Qz68e Qz696 Qz69d Qz5d1 Qz685 Qz69e Qz682 Qz6ae.
Import Qz6ad Qz6b2 Qz6b4 Qz9c9 Qz9ca Qz9cb Qz9b2 Qz9cd Qza1f.
Import Qz169f Qz16a1 Qzca8.
Import Qzca7 Qzcea Qzce9 Qz16a0.
Import Qz16ac Qz16ab.
Import Qz16aa Qz31b Qz31d Qz31e Qz45 Qz16a8 LinRel Qz16a7 Qz16a2 Qz16a3 Qz16a4 LinDom.
Import Qz385 Qzd0 Qz16a9.
Import Qz16ad Qz16b1 Qz16c4 Qz16c3 Qz1698.
Import ZArith.
Import Qz124f Qz13a5 Qz16ae Qz16af Qz16b0 Qz16b5 Qz16b4 Qz16b9 Qz16bb Qz1250 Qz16b3 Qz16b7.
Import Qz945 Qz50b Qz5e5 Qz976 Qz16bf Qz16be RmdEffect ShaEffect.
Import Qz16c5.

Import Qz16d9 Qzccb Qz169c Qz169f Qz16a1 Qzca8 Qz1680.
Import Qz3ff Qz16c6 Qz16c9 Qzbe7 Qzca5 Qz16cb Qz5e2 Qz16cd Qz1012 Qz16ce Qzfdc.
Import Qz10b9 Qz16cf Qz16d0 Qz16d3 Qzcb7 Qzccc Qz16d4 Qz16d5 Qzcca Qz16d6 Qz16d7.
Import Qz16d8 Qzcb6 Qz13ac Qz13a9 Qz13aa Qz13ab Qz13a8 Qzcbe Qz16da.
Import Qz16db Qz16dc Qz16dd Qz16de Qz16df Qz16e0 Qz16e1 Qz16e3 Qz16e4 Qz16e5.
Import Qz1245 Qz1242 Qz1240 Qz1018 Qz93e Qz100d Qz101c Qzff5.
Import Qz186 Qz184 Qz9f8 Qz15e Qz181 Qz17c Qz162 Qz183 Qz17f Qz170 Qz157 Qz15c Qzdb.
Import Qz5f7 Qz5ed Qz2a5 Qz2f4 Qz2b8 Qz942.
Import Classical.
Local Abbreviation sys_body:=(function_body guestFn_process_unchecked_system_transaction).

(* Read-only calls of the setter prefix: htab_find_leaf, memeq, htab_first_diff. *)
Import Qz16ef Qz16e9.
Import Qz5 Qz17 Qz100d Qz7e Qz31f Qz1 Qzd6c Qzdd7 Qzdd9 Qzdd6 Qzd57 Qz4b Qz63 Qz3fa Qza4 Qz7 Qz93 Qz17e Qz196 Qz464 Qz51 Qz16f0 Qzddf Qz1684 Qz1686 Qz100e Qz16db Qz101c Qz93e Qz16ea Qz46 Qz45.
Import alignment.

Import Qz11fa Qz400 Qz401 Qz3fc Qz39b Qz3fa Qz436.
Import Qz16f4 Qz1a8 Qz1a6 Qz1016 Qz1015 Qz8c Qz7f Qz1a4 Qza4 Qz464.
Import Qz16ef Qz16ee Qz6b5 Qz16f3.
Import Qz16f8 Qz1704 Qz16ff Qz16f5 Qz16f7 Qzf0a Qz843 Qzd6b Qze5 Qz941 Qz2f4 Qz3a5 Qz16f2 Qz16f1 Qz5 Qz16f6 Qzded Qz889 Qz6b0 Qzd62 Qzdfe Qz6b7 Qzd57.
Open Scope N_scope.
Import Qz1705 Qz170d Qzf1d Qz170e Qz170f Qz16f3 Qz8c Qzefc Qzf80 Qzf11 Qza4 Qz16ea Qzf16.
Import Qz1710 Qz16f8 Qz16f7 Qz16f6 Qz16e4 Qz1247 Qz16e9 Qzd62 Qzded.
Import Qz1711 Qz15f3 Qz15f2 Qz100d Qz3c Qz1626 Qz465 Qz161c Qz161a Qz1621 Qz2ff Qz161f Qz1614.
Import Qz16f0 Qz50.
Import Qz9fd Qzd6b Qzd68 Qzd64 Qzd63 Qzdea.
Import Qzf0b Qzefa Qze1d.
Import Qz1714.
Import Qz15d4 Qz684 Qz6ae Qzd6c.
Import Qzddf Qz15fb Qz15fc Qz1605 Qzd59 Qz99a Qz2f5 Qz15b9 Qz1604 Qz15c4 Qz17 Qz2a0 Qz15db.
Import Qz1717.
Import Qzf78 Qzf7a Qz1227 Qzf76.
Import Qz1719.

Import Qzc30 Qz183 Qze55 Qze58.
Import Qz171d.
Import Qz1718 Qz15fe Qze20.


Import Qz1721 Qz171f Qzd66.
Import Qz1722.
Import Qz1723 Qz171c Qz161d.
Import Qz1612 Qz1623.
Import Qz1727 Qz1728.
Import Qz171a Qz171e Qz679.
Import Qz172a Qzdd9 Qz164f.
Import Qz172b Qz172d Qz1418 Qz51.
Import Qz1720 Qzdee Qze15 Qzdeb Qz39b.
Import Qz172e Qz1729 Qz1725 Qz15e6.
Import Qz6b1 Qz6b0 Qz681 Qz889 Qz6b2.
Import Qz1730 Qz1715 Qz1716 Qz1713 Qz11fa.
Import Qz172f Qz1640 Qz1622 Qz1639 Qz1684 Qz16f1 Qz1712 Qz260.
Import Qz1732 Qz1731 Qz1724 Qz171b Qz1615 Qz15f0 Qz1618 Qz15f1 Qz1617 Qz67b Qzdd7 Qz46 Qzde9.
Local Opaque guest_table guestAst evaluate.
(* The rollback facts that the frame_epilogue restore needs, as a frame invariant of run_frames. *)

Import Qz1733 Qz191d.

(* rollback_live with the registered storage tables fixed as a parameter. *)
Definition rollback_live_p {F}(x:state 64 F) bs pl rows n bo arr tx floor log kbuf address builder msg fence first prior:=
exists rn L,FLOOKUP(globals x)journal_key=Some(ValWord rn) /\w2n rn<=journal_capacity /\
full_journal_directory x tx floor log kbuf address prior(w2n rn) /\
journal_targets x log(w2n rn)(known_journal_table x tx address prior) /\
runtime_message_tables x bs pl rows n bo arr tx log builder msg fence first /\owner_hist x tx log /\
inner_extended x bs pl rows n bo arr tx log builder msg fence first L /\
(forall p,registered_storage_table prior p ->exists q,List.In q L /\table_address q=p).

Lemma rollback_live_p_live {F}(x:state 64 F) bs pl rows n bo arr tx floor log kbuf address builder msg fence first prior:
rollback_live_p x bs pl rows n bo arr tx floor log kbuf address builder msg fence first prior ->rollback_live x bs pl rows n bo arr tx floor log kbuf address builder msg fence first.
Proof. intros(rn & L & R);exists rn,prior,L;exact R. Qed.

Lemma rollback_live_some_p {F}(x:state 64 F) bs pl rows n bo arr tx floor log kbuf address builder msg fence first:
rollback_live x bs pl rows n bo arr tx floor log kbuf address builder msg fence first ->exists prior,rollback_live_p x bs pl rows n bo arr tx floor log kbuf address builder msg fence first prior.
Proof. intros(rn & prior & L & R);exists prior,rn,L;exact R. Qed.

(* The strengthened driver invariant: the rollback invariant for some registered tables, all at or above lo. *)
Definition floored_live {F}(x:state 64 F) bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo:=
exists prior,rollback_live_p x bs pl rows n bo arr tx floor log kbuf address builder msg fence first prior /\pointer_floor lo prior.

Lemma floored_live_live {F}(x:state 64 F) bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo:
floored_live x bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo ->rollback_live x bs pl rows n bo arr tx floor log kbuf address builder msg fence first.
Proof. intros(prior & R & _);exact(rollback_live_p_live x bs pl rows n bo arr tx floor log kbuf address builder msg fence first prior R). Qed.

Lemma rollback_live_p_frame {F}(x y:state 64 F) bs pl rows n bo arr tx floor log kbuf address builder msg fence first prior:
state_frame y=state_frame x ->rollback_live_p x bs pl rows n bo arr tx floor log kbuf address builder msg fence first prior ->
rollback_live_p y bs pl rows n bo arr tx floor log kbuf address builder msg fence first prior.
Proof.
intros Fr(rn & L & N & Cap & D & T & R & O & E & Cv).
exists rn,L;refine(conj _(conj Cap(conj _(conj _(conj _(conj _(conj _ Cv))))))).
- rewrite<-N;exact(f_equal(fun z=>FLOOKUP(globals z)journal_key)Fr).
- exact(full_directory_frame x y _ _ _ _ _ _ _ Fr D).
- change(journal_targets(state_frame y)log(w2n rn)(known_journal_table(state_frame y)tx address prior));rewrite Fr;exact T.
- exact(rt_frame x y _ _ _ _ _ _ _ _ _ _ _ _ R Fr).
- exact(hist_frame x y _ _ Fr O).
- exact(ext_frame x y _ _ _ _ _ _ _ _ _ _ _ _ L Fr E).
Qed.

Theorem rollback_live_p_heap {F}(x y:state 64 F) hp stop bs pl rows n bo arr tx floor log kbuf address builder msg fence first prior:
rollback_live_p x bs pl rows n bo arr tx floor log kbuf address builder msg fence first prior ->table_heap_frame x y hp stop ->
FLOOKUP(globals y)journal_key=FLOOKUP(globals x)journal_key ->
FLOOKUP(globals y)(strlit "journal")=FLOOKUP(globals x)(strlit "journal") ->
FLOOKUP(globals y)(strlit "journal_cap")=FLOOKUP(globals x)(strlit "journal_cap") ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
rollback_live_p y bs pl rows n bo arr tx floor log kbuf address builder msg fence first prior.
Proof.
intros(rn & L & N & Cap & D & T & R & O & E & Cv)[H Pt Al Span Bs Ts Dom Byt Keep]Kj Kl Kc Before After.
pose proof R as(hq & old & fresh & warm & Hq & _ & _ & _ & TxF & FM & MF & FH & _).
pose proof(heap_fold x hp hq H Hq)as Eh;subst hq.
assert(TxHp:w2n tx+72<=w2n hp)by lia.
destruct(below_hp_frame x y bs pl rows n bo arr tx log builder msg fence first L hp stop R E H Pt Al Span Bs Ts Dom Byt Keep)as(Ry & Ey).
assert(Ny:FLOOKUP(globals y)journal_key=Some(ValWord rn))by(rewrite Kj;exact N).
pose proof(owner_hist_below x y bs pl rows n bo arr tx log builder msg fence first hp stop rn R O H Pt(proj1 Span)N Ny Cap Before After Dom Byt Keep)as Oy.
exists rn,L;refine(conj Ny(conj Cap(conj _(conj _(conj Ry(conj Oy(conj Ey Cv))))))).
- destruct D as(h0 & outer & rws & Reg & Grow & Id & Dir & Ptr & Keys & Inner).
pose proof Dir as(_ & _ & _ & _ & H0 & _ & _ & _ & Sd & _).
pose proof(heap_fold x hp h0 H H0)as E0;subst h0.
destruct Sd as(Tro & _ & Rws & _).
exists stop,outer,rws;split;[exact Reg|split;[destruct Span;lia|split;[exact Id|split;[|split;[|split]]]]].
+ apply(transaction_storage_directory_frame x y tx hp stop log kbuf outer rws Dir TxHp Pt Al Span);[|exact Dom|exact Byt|].
* intros k Ik;destruct Ik as[<-|[<-|[<-|[]]]];[exact Ts|exact Kl|exact Kc].
* intros b n0 a Rg Cw;apply Keep;unfold contained_word in Cw;destruct Rg as[(-> & ->)|[Seg|(r & Ir & Seg)]].
-- lia.
-- pose proof(row_segments_below x hp outer b n0 Tro Seg);lia.
-- pose proof(row_segments_below x hp r b n0(proj1(Rws r Ir))Seg);lia.
+ intros i I C0 C16.
rewrite(journal_cell_keep x y log tx hp i 0 ltac:(lia) After ltac:(lia) ltac:(lia) Keep)in C0.
rewrite(journal_cell_keep x y log tx hp i 16 ltac:(lia) After ltac:(lia) ltac:(lia) Keep)in C16.
destruct(Ptr i I C0 C16)as(ptr & P24 & Rp);exists ptr;split;[|exact Rp].
rewrite(journal_cell_keep x y log tx hp i 24 ltac:(lia) After ltac:(lia) ltac:(lia) Keep);exact P24.
+ exact(rjk_heap x y log tx hp stop _ outer Keys Cap After ltac:(lia)(proj1 Span)Keep).
+ intros r Ir;destruct(Inner r Ir)as(Lo & Rk);split;[exact Lo|exact(rjk_heap x y log tx hp stop _ r Rk Cap After ltac:(lia)(proj1 Span)Keep)].
- intros i I;destruct(T i I)as(tab & key & o & W0 & W8 & W24 & Kn).
exists tab,key,o;rewrite(journal_cell_keep x y log tx hp i 0 ltac:(lia) After ltac:(lia) ltac:(lia) Keep),(journal_cell_keep x y log tx hp i 8 ltac:(lia) After ltac:(lia) ltac:(lia) Keep),(journal_cell_keep x y log tx hp i 24 ltac:(lia) After ltac:(lia) ltac:(lia) Keep).
refine(conj W0(conj W8(conj W24 _))).
destruct Kn as[(off & Io & Ma & Gc)|Kn];[left|right;exact Kn].
exists off;split;[exact Io|split;[rewrite Dom;exact Ma|]].
assert(Off:off<=64)by(destruct Io as[<-|[<-|[<-|[]]]];lia).
unfold gas_cell in *;rewrite Keep;[exact Gc|rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia].
Qed.

Lemma floored_live_frame {F}(x y:state 64 F) bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo:
state_frame y=state_frame x ->floored_live x bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo ->floored_live y bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo.
Proof. intros Fr(prior & R & Fl);exists prior;exact(conj(rollback_live_p_frame x y bs pl rows n bo arr tx floor log kbuf address builder msg fence first prior Fr R)Fl). Qed.
End Qz191e.

Module Qz191f.
Import Qz45b.
Import Qz90 Qz125 Qz46.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import Qz1911 Qz18a4 Qz1912 Qz1bf Qz1c5 Qze5 Qz17 Qzef9 Qz13e8 Qz18f9 Qz18fa Qz13fd Qz13ff Qz18fd Qz4b Qz162 Qzde9 Qz1a3 Qz31f Qzd6b Qzdb Qz50.
Import Qz1916 Qz191a Qz1d Qz7e Qz2ff Qzf0b Qz18a9 Qzd6c Qz13e7.
Open Scope N_scope.
Import Qz191b Qz13e9 Qzed6 Qzdff Qzed7 Qz46 Qz45f Qz51.
Import RegisteredStackPhrase Qzc Qz10 Qzef8 Qz2df Qzf25 Qz4eb Qz1bf Qz1c1 Qz482.
Import Qz2f5.
Import Ast.
Import Qz5 Qz3.
Import Qz2d9.
Local Opaque evaluate guest_table dispatcher guestAst.
Import Qz1733 Qz1727 Qz17b6 Qzd57 Qz260 Qzdff Qzed8 Qzd62 Qze5f.
Section RollbackDispatch.
Context {F:Type}(bs pl rows n bo arr tx:word 64)(floor:word 64)(log kbuf address:word 64)
(builder:builder_region)(msg fence first:word 64).
Local Abbreviation P := (fun x:state 64 F=>rollback_live x bs pl rows n bo arr tx floor log kbuf address builder msg fence first).
Hypothesis Before:w2n bs+80<=w2n log.
Hypothesis After:w2n log+journal_bytes<=w2n tx.




End RollbackDispatch.
End Qz191f.

Module Qz1920.
Import Qz45b.
Import Qz90 Qz125 Qz46.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import Qz1911 Qz18a4 Qz1912 Qz1bf Qz1c5 Qze5 Qz17 Qzef9 Qz13e8 Qz18f9 Qz18fa Qz13fd Qz13ff Qz18fd Qz4b Qz162 Qzde9 Qz1a3 Qz31f Qzd6b Qzdb Qz50.
Import Qz1916 Qz191a Qz1d Qz7e Qz2ff Qzf0b Qz18a9 Qzd6c Qz13e7.
Open Scope N_scope.
Import Qz191b Qz13e9 Qzed6 Qzdff Qzed7 Qz46 Qz45f Qz51.
Import RegisteredStackPhrase Qzc Qz10 Qzef8 Qz2df Qzf25 Qz4eb Qz1bf Qz1c1 Qz482.
Import Qz2f5.
Import Ast.
Import Qz5 Qz3.
Import Qz2d9.
Local Opaque evaluate guest_table dispatcher guestAst.
Import Qz1733 Qz1727 Qz17b6 Qzd57 Qz260 Qzdff Qzed8 Qzd62 Qze5f.
Import asm.
Import panLang.
Import Qz1242 Qz1647 Qz5dc Qz43b Qz2f4 Qz78e Qzc77 Qz40a Qz1677 Qz3a5 Qz2b7.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import panSem.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import Qz3 Qz5 Qz1 Qz2bf Qz2a5 Qz2b8 Qz90 Qz9df Qzd89 Qz39b Qz101b Qze5.
Import Qz46 Qzdb Qzd8a Qzd8d Qz251 Qz2a3 Qz1bf Qz1c5 Qz7e Qz50 Qzdef Qzd6b.
Import Qzd77 Qzde9 Qz17 Qz2f5 ProtectedGlobal Qz162 Qz4b Qz1a3 Qze5f Qzed2 Qz2df Qz2b2.
Import Qz2d9 Qzc Qz10 Qz7f Qz1a8 Qz4fa Qz45b Qzed3 Qz4f4 Qz4eb.
Import Qzed4 Qzed6 Qzdff Qz1a2 Qz461 Qz31f Qzdf8 Qzdfe Qz2ff Qz106 Qze2 Qz19d.
Import Qzed7 Qzed8 Qz45f Qz51 Qzede Qzedf Qzedb Qzedd Qz464 Qzef5 Qzef4 PlacedSites.
Import Qzfc4 Qzfc5 Qzfc6 Qz4f8 Qzf21 Qz4ac Qz64 Qz152 Qz2e4 Qzfd0 RunInvCont Qzfc7.
Import Qz944 Qzfc9 SiteEm Qzfbb Qzfba Qzfa6 Qzfac Qzf95 Qzfb8.
Import Qzfb9 Qzf9e Qzfcc Qzfd1 Qzfd2 Qzfce Qz441 Qz440 Qz444 Qzee9 Qz942 Qzfd3.
Import Qz943 HandlerFam3 Qzfd4 CoreSites2 Qzfa0 Qzfc0 Qzee1 Qzee5 Qzee4 Qz941 CoreSites3.
Import Qz100a Qz1a4 Qza4 Qz1be Qz100b Qz5f Qz63 Qz2f9 Qz100c Qz93e Qz4bf Qz100d.
Import Qzfb2 Qzfb1 Qz11f Qzfa8 Qz1a6 Qzf9c Qze4 Qzf9b Qz100e Qz1016 Qz1017 Qz1018.
Import Qz101a Qz3fe Qz3fc Qz3fa Qz7 Qzfbc Qz1015 Qz49 Qz2a0 Qz101c Qz8d9 Qz123d.
Import Qz123e Qz123f Qz1240 Qz1241 Qz1037 Qz5f5 Qz14b3 Qz5d9 Qz5da Qz316 Qz1d Qz5db.
Import Qz31a Qz5dd Qz1673 Qz166d Qz166e Qz1671 Qze75 Qz4d1 Qz1006 Qz1674 Qz6ba.
Import Qz975 Qz6ca Qz972 Qz973 Qz79b Qz123 Qzfd7 Qz29d Qz9dc Qzfd8.
Import Qzd0e Qzfda Qzfdb Qz977 Qz6c5 Qz159 Qz9de Qzd0f Qz5fa Qz436.
Import Qz46b Qz22 Qz31c Qz320 Qz99a Qz97e Qz431 Qz442 Qz6c0 Qz2f0 Qz400 Qz655.
Import Qz654 Qz5f7 Qz5ed Qz4b8 Qz4cb Qz5f8 Qz631 Qz3a4 Qz9e3 Qzd13 Qz5f9.
Import Qzfdd Qz60f Qz5d6 Qz4c1 Qz63b Qz630 Qz9b3 Qz632 Qz349 Qz5f2.
Import Qz633 Qz659 Qz3ac Qz46c Qz46a Qzd6c Qz638 Qz954 Qz6b8 Qz5f3 Qz634 Qz652.
Import Qzfed Qzfec Qzfee Qz19e Qz8c Qz5d2 Qz6a2 Qzd10 Qzaea Qzfd9.
Import Qzfeb Qzfde Qz196 Qzd7 Qza8 Qz126 Qz131 Qz197 Qz48 Qz3e Qz150 Qz3c3.
Import Qz198 Qz2b9 Qz4ab Qz4ad Qz2cb Qz352 Qz93f Qz9b0 Qzee0 Qz940 Qzee6.
Import Qzee7 Qz6d1 Qz43e Qz2f6 Qzeea Qzeeb Qzeee Qzeef Qz2b4 Qzfa3 Qzd91 Qz2a8.
Import Qz337 Qzfa4 Qzfcd Qzfef Qzff5 Qzff6 LowCells Qzff7 Qzff8 Qzffb Qzffc Qzdc8.
Import Qz843 Qzffd Qzffe Qzfff Qz4d6 Qz1000 Qz1004 Qz437 Qz4da.
Import Qz4d9 Qz1675 Qz1676 Qz1001 Qz1003 Qzd86 Qz4d5 Qz1002 Qz1672 Qz1670 Qz996.
Import Qzcda Qzd63 Qzd6a Qzd64 Qzd62 Qz9ec Qz1502 Qz684 Qzc2c Qz1569 Qz9ff Qza12.
Import Qz1568 Qz1134 Qz9b7 Qz1521 Qz14f3 Qz14d5 Qzced Qz99b Qz6b7 Qzcef Qz147d Qzd56.
Import Qz1567 Qz1557 Qzae9 Qz1471 Qz1566 Qz154e Qz1543 Qz1545 Qz14e9 Qz14e7 Qz14be Qz151c.
Import Qz14f2 Qzde3 Qz993 Qzde5 Qzcfa Qz146f Qz1544 Qze63 Qzd66 Qz67b Qzd82 Qz889.
Import Qz6b5 Qz6b0 Qzc30 Qzea7 Qzf31 Qz1560 Qz9fd Qz183 Qz66d Qz159b Qza15 Qzb33.
Import Qzb34 Qzb1e Qz191 Qz5f6 Qz99c Qz516 Qz9b4 Qz9bf Qz9c8 Qz4be Qz19b Qz43a.
Import Qz9cc Qz6af Qz6b1 Qz9b5 Qz9c3 Qz681 Qz9c4 Qz9e6 Qz9e5 Qz9ed Qz9e4.
Import Qz9e2 Qz792 Qza00 Qz384 Qz9a8 Qz194 Qza01 Qza09 Qza0a Qza0b Qza14 Qza02.
Import Qzb18 Qzb19 Qzb35 Qzb1a Qzb36 Qzb37 Qzb51 Qzb93 Qzbd0 Qzb52 Qzb90 Qzb8f.
Import Qz7fa Qzbd1 Qzbd4 Qzc6d Qzc76 Qzc78 Qzca2 Qzca3 Qzc98 Qzc6c Qzca4 Qzcaa.
Import Qzca8 Qzcab Qz5ea Qzcce Qzccf Qzc9a Qzc86 Qzc83 Qz248 Qz2c8 Qz511 Qzcd0.
Import Qz1c7 Qzcd3 Qzcd2 Qzcd6 Qzcdb Qzcdc Qzd24 Qzd25 Qzd26 Qzd27 Qzd28 Qzd4a.
Import Qzd48 Qzd46 Qzd4b Qzd5c Qzd5d Qzce4 Qzce6 Qzce5 Qzc2f Qzd5e Qzd5f Qzd54.
Import Qzd57 Qzc2d Qzd60 Qz5c4 Qz9f7 Qz66e Qz9fc Qzd65 Qzd75 Qz6b3 Qzde6 Qz43d.
Import Qz319 Qz1ad Qzd0d Qzd19 Qzd18 Qzde7 Qzea5 Qz891 Qzea6 Qz60 Qz159c Qz156a.
Import Qz159d Qze61.
Import Qz1688.
Import panProps.
Import finite_map alist.
Import extra.
Import words alignment.
Import Qzff1 Qz167b Qz167e Qz167d Qz1689 Qz168a.
Import Qz168b Qz167f Qz1243 Qz168d Qz1690 Qz168e Qz1691.
Import Qzc97 Qz1694 Qz1680 Qz1681 Qz1682 Qz1683.
Import Qzeed Qz1679 Qz1678 Qz167a Qz4b7 Qz1684 Qz71 Qz72 Qzeba Qz62f Qz167c.
Import Qz94 Qz4a Qz356 Qz357 Qz3c Qz95 Qz105 Qz77 Qz358 Qz359.
Import Qz38b Qz7a Qz30f Qz303 Qz78 Qz304 Qz1d9 Qz7b Qz387 Qz249 Qze6.
Import Qz3b6 Qz37f Qz386 Qz4d Qz61 Qz2 Qz3b7 Qz4c Qz3b8 Qz3b9.
Import Qz1b Qz31 Qz29f Qz3bb Qz3ae Qz33d Qzca Qz3bc Qz75 Qz3bd Qz3bf.
Import Qz3be Qz3c0 Qz3c1 Qz3c2 Qz3c4 Qz3c5 Qz3c6 Qz3c7 Qz3c8 Qz37e Qz3c9 Qz3cc.
Import Qz9a Qz3ce Qz3cd Qz3cf Qz3d0 Qz342 Qz33c Qz3d1 Qz42a Qz42d Qz42e.
Import Qz42f Qz430 Qz3f7 Qz427 Qz435 Qz434 Qz432 Qz317 Qz318 Qz346 Qz327 Qz323.
Import Qz2f7 Qz443 Qz447 Qz43c Qz1c6 Qz611 Qz5ef Qz612 Qz62e Qz448.
Import Qzef1 Qz474 Qz354 Qzff0 Qzdf2 Qzff3 Qzff4 Qz1685 Qz1686 Qz9d3 Qz1005 Qz1687.
Import Qz44e Qz322 Qz34e Qz34f Qz469 Qz2c9 Qz195 Qz4d0 Qz4ba Qz2cd Qz4d2.
Import Qza6 Qz4d4 Qz4bb Qz2c7 Qz199 Qz70 Qz399 Qz3a8 Qz3a7 Qz4db Qz4dc Qz9ba.
Import Qz9be Qz9c0 Qz9bc Qz9b6 Qz9c1 Qz743 Qz315 Qz65a Qz321 Qzd87 Qzdcf.
Import Qz1695 Qz169b.
Import Qz168f Qzb30 Qzb2d Qz1692 Qz1693 Qz1698 Qz169a Qz1699 Qz4 Qz1697 Qz1244.
Import Qz5eb Qz1ce Qz8 Qz3af Qz401.
Import Qz169d Qz169c.
Import Parameters SourceSemantics.
Import option.
Import Qz13a6 Qz1245 Qz1246 Qz1247 Qzcb4 Qzcb2 Qz2fd Qzcb5 Qzcb0 Qzcb1 Qz1a0 Qz19f.
Import Qz1c8 Qz3b2 Qz40 Qz3f Qzcad Qz52 Qz13 Qzcb3 Qz0 Qz32 Qz91 Qz7c.
Import Qz2fe Qz4e8 Qzcae Qzcaf Qz35 Qz36.
Import Qz12f8 Qza20 Qza21 Qz9cc Qz5ea Qz1244 Qz99a Qz5eb Qz169c Qz169e.
Import Qz890 Qz15d Qz63a Qz63c Qz63d Qz650 Qz651 Qz64b Qz5c5 Qz161.
Import Qz186 Qz17c Qz653 Qz525 Qz5e0 Qz5c6 Qz562 Qz656 Qz657 Qz5d0 Qz658 Qz52c.
Import Qz5ce Qz65e Qz65d Qz65f Qz664 Qz665 Qz67d Qz67a Qz67e.
Import Qz15c Qz67f Qz157 Qz538 Qz15a Qz53e Qz577 Qz59c Qz560 Qz54c Qz598 Qz535.
Import Qz680 Qz69c Qz69a Qz68e Qz696 Qz69d Qz5d1 Qz685 Qz69e Qz682 Qz6ae.
Import Qz6ad Qz6b2 Qz6b4 Qz9c9 Qz9ca Qz9cb Qz9b2 Qz9cd Qza1f.
Import Qz169f Qz16a1 Qzca8.
Import Qzca7 Qzcea Qzce9 Qz16a0.
Import Qz16ac Qz16ab.
Import Qz16aa Qz31b Qz31d Qz31e Qz45 Qz16a8 LinRel Qz16a7 Qz16a2 Qz16a3 Qz16a4 LinDom.
Import Qz385 Qzd0 Qz16a9.
Import Qz16ad Qz16b1 Qz16c4 Qz16c3 Qz1698.
Import ZArith.
Import Qz124f Qz13a5 Qz16ae Qz16af Qz16b0 Qz16b5 Qz16b4 Qz16b9 Qz16bb Qz1250 Qz16b3 Qz16b7.
Import Qz945 Qz50b Qz5e5 Qz976 Qz16bf Qz16be RmdEffect ShaEffect.
Import Qz16c5.
Import Qz16d9 Qzccb Qz169c Qz169f Qz16a1 Qzca8 Qz1680.
Import Qz3ff Qz16c6 Qz16c9 Qzbe7 Qzca5 Qz16cb Qz5e2 Qz16cd Qz1012 Qz16ce Qzfdc.
Import Qz10b9 Qz16cf Qz16d0 Qz16d3 Qzcb7 Qzccc Qz16d4 Qz16d5 Qzcca Qz16d6 Qz16d7.
Import Qz16d8 Qzcb6 Qz13ac Qz13a9 Qz13aa Qz13ab Qz13a8 Qzcbe Qz16da.
Import Qz16db Qz16dc Qz16dd Qz16de Qz16df Qz16e0 Qz16e1 Qz16e3 Qz16e4 Qz16e5.
Import Qz1245 Qz1242 Qz1240 Qz1018 Qz93e Qz100d Qz101c Qzff5.
Import Qz186 Qz184 Qz9f8 Qz15e Qz181 Qz17c Qz162 Qz183 Qz17f Qz170 Qz157 Qz15c Qzdb.
Import Qz5f7 Qz5ed Qz2a5 Qz2f4 Qz2b8 Qz942.
Import Classical.

Import Qz7e Qz31f Qz1 Qzdd6 Qz4b Qz63 Qz7 Qz93 Qz17e Qz196 Qz1686 Qz100e Qz16db Qz101c Qz93e Qz45.

Import Qz400 Qz401 Qz3fc Qz3fa Qz436.
Import Qz16f4 Qz1a8 Qz1a6 Qz1016 Qz1015 Qz7f Qz1a4 Qz464.
Import Qz16ef Qz16ee Qz6b5.
Import Qz1704 Qz16ff Qz16f5 Qzf0a Qz843 Qze5 Qz941 Qz2f4 Qz3a5 Qz16f2 Qz5 Qzdfe Qz6b7 Qzd57.
Import Qz1705 Qz170d Qzf1d Qz170e Qz170f Qz16f3 Qz8c Qzefc Qzf80 Qzf11 Qza4 Qz16ea Qzf16.
Import Qz1710 Qz16f8 Qz16f7 Qz16f6 Qz16e4 Qz1247 Qz16e9 Qzd62 Qzded.
Import Qz1711 Qz15f3 Qz15f2 Qz100d Qz3c Qz465 Qz161c Qz161a Qz1621 Qz2ff Qz161f Qz1614.
Import Qz16f0 Qz50.
Import Qz9fd Qzd6b Qzd68 Qzd64 Qzd63 Qzdea.
Import Qzf0b Qzefa Qze1d.
Import Qz1714.
Import Qz15d4 Qz684 Qz6ae Qzd6c.
Import Qzddf Qz15fb Qz15fc Qz1605 Qzd59 Qz99a Qz2f5 Qz15b9 Qz1604 Qz15c4 Qz17 Qz2a0 Qz15db.
Import Qz1717.
Import Qzf78 Qzf7a Qz1227 Qzf76.
Import Qz1719.

Import Qzc30 Qz183 Qze55 Qze58.
Import Qz171d.
Import Qz1718 Qz15fe Qze20.


Import Qz1721 Qz171f Qzd66.
Import Qz1722.
Import Qz1723 Qz171c Qz161d.
Import Qz1612 Qz1623.
Import Qz1728.
Import Qz171a Qz171e Qz679.
Import Qz172a Qzdd9 Qz164f.
Import Qz172b Qz172d Qz1418 Qz51.
Import Qz1720 Qzdee Qze15 Qzdeb Qz39b.
Import Qz172e.
Import Qz6b1 Qz6b0 Qz681 Qz889 Qz6b2.
Import Qz1730 Qz1715 Qz1716 Qz1713 Qz11fa.
Import Qz1684 Qz16f1 Qz1712 Qz260.
Import Qz1729 Qz1727 Qz1725 Qz172f Qz1735 Qz1734 Qz1626 Qz1622 Qz1639 Qz1640 Qz15e6 Qz455.
Import Qz1732 Qz1731 Qz1724 Qz171b Qz1615 Qz15f0 Qz1618 Qz15f1 Qz1617 Qz67b Qzdd7 Qz46 Qzde9.
Import Qz1733.
Import Qz191e Qz191f Qz17b6 Qz191d.

Theorem floored_live_heap {F}(x y:state 64 F) hp stop bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo:
floored_live x bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo ->table_heap_frame x y hp stop ->
FLOOKUP(globals y)journal_key=FLOOKUP(globals x)journal_key ->
FLOOKUP(globals y)(strlit "journal")=FLOOKUP(globals x)(strlit "journal") ->
FLOOKUP(globals y)(strlit "journal_cap")=FLOOKUP(globals x)(strlit "journal_cap") ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
floored_live y bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo.
Proof.
intros(prior & R & Fl) Hf Kj Kl Kc Bf Af;exists prior;
exact(conj(rollback_live_p_heap x y hp stop bs pl rows n bo arr tx floor log kbuf address builder msg fence first prior R Hf Kj Kl Kc Bf Af)Fl).
Qed.

Section FlooredDispatch.
Context {F:Type}(bs pl rows n bo arr tx:word 64)(floor:word 64)(log kbuf address:word 64)
(builder:builder_region)(msg fence first:word 64)(lo:N).
Local Abbreviation P := (fun x:state 64 F=>floored_live x bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo).
Hypothesis Before:w2n bs+80<=w2n log.
Hypothesis After:w2n log+journal_bytes<=w2n tx.
Lemma floored_dispatch_words (s t:state 64 F) stmt r:
P s ->evaluate(stmt,s)=(r,t) ->
(forall k,List.In k table_global_keys ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->
(forall k,List.In k [journal_key;strlit "journal";strlit "journal_cap"] ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->
(forall a,w2n a+8<=scratchStart ->memory t a=memory s a) ->P t.
Proof.
intros Live Run Keys Journal Words.
pose proof Live as(prior & (rn & L & _ & _ & _ & _ & (hp & old & fresh & warm & H & Al & Max & _) & _) & _).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
apply(floored_live_heap s t hp hp bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo Live);
[|apply Journal;cbn;tauto|apply Journal;cbn;tauto|apply Journal;cbn;tauto|exact Before|exact After].
constructor;[exact H|unfold heap_ptr_at;rewrite Keys by(cbn;tauto);exact H|exact Al|exact(conj(N.le_refl _)Max)|
apply Keys;cbn;tauto|apply Keys;cbn;tauto|exact Dom|exact Byte|].
intros a End;apply Words;exact(N.le_trans _ _ _ End Max).
Qed.
Theorem floored_dispatch_call (s t:state 64 F)(op:word 64) ev rec:
eval s frame_opcode_fetch=Some(ValWord op) ->mapped s ->frame_record ev ->
scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->
(forall z r,evaluate(dispatcher,dispatch_entry s op)=(r,z) ->finish_or_error r ->P z /\startup_stack z ev rec) ->
evaluate(frame_dispatch_call,s)=(None,t) ->P t.
Proof.
intros Fetch M Fr Low Gap Transfer Call;set(en:=dispatch_entry s op)in *.
destruct(source_work_total statement_steps frame_dispatch_call s)as(k & W).
destruct(frame_call_execution s t op k (proj1 M) Fetch Call W)as(z & j & J & [(rv & Run & -> & _)|(exn & h & Run & Handler & H & _)]).
- destruct(Transfer z _ Run Logic.I)as(L & _).
exact(floored_live_frame z (set_locals(locals s)z) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ eq_refl L).
- destruct(Transfer z _ Run eq_refl)as(L & Ez & Cz & Bz & Sz).
pose proof(mapped_preserved _ en _ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in * end.
destruct(caught_handler_body caught t exn (proj1 Mz) eq_refl Handler)as(err & ls & u & v & _ & Arg & Body & End).
set(entry:=set_locals ls(dec_clock caught))in *.
destruct(exception_catalog_footprint entry u ev rec err v Mz Bz Ez Fr Cz Low Gap Arg Body)as(Keys & Words).
apply(floored_live_frame u t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ End).
apply(floored_dispatch_words entry u exception_fn _ (floored_live_frame z entry _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ eq_refl L) Body).
+ intros key In;apply Keys;apply in_or_app;now left.
+ intros key In;set(allow:=fun f=>bool_decide(f=strlit "refill_frame_state_gas") || bool_decide(f=strlit "frame_halt")).
refine(run_keeps_key key allow _ (exception_fn,entry)(proj1 Mz) _ _ _ Body);
destruct In as[<-|[<-|[<-|[]]]];vm_compute;reflexivity.
+ intros a E;apply Words;lia.
Qed.
End FlooredDispatch.

Theorem restore_head_live_p {F}(e w:state 64 F) tx floor log kbuf address prior rn bs pl rows n bo arr builder msg fence first L:
mapped e ->88<=w2n tx ->w2n tx+72<=w2n address ->88<=w2n log ->w2n rn<=journal_capacity ->
FLOOKUP(globals e)journal_key=Some(ValWord rn) ->full_journal_directory e tx floor log kbuf address prior(w2n rn) ->
journal_targets e log(w2n rn)(known_journal_table e tx address prior) ->
message_table_regions bs pl rows n bo arr tx log builder fence first log journal_bytes ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
runtime_message_tables e bs pl rows n bo arr tx log builder msg fence first ->owner_hist e tx log ->
inner_extended e bs pl rows n bo arr tx log builder msg fence first L ->
(forall p,registered_storage_table prior p ->exists q,List.In q L /\table_address q=p) ->
witer Qz260.journal_guard journal_body e w ->
rollback_live_p w bs pl rows n bo arr tx floor log kbuf address builder msg fence first prior.
Proof.
intros M Tx Ord Low Cap N Seed Hist Regs Before After Re OH Ext Cover Wi.
destruct(restore_heads_all e tx floor log kbuf address prior rn bs pl rows n bo arr builder msg fence first M Tx Ord Low Cap N Seed Hist Regs Before After
(conj Re(conj OH(dir_ext_from_ext e bs pl rows n bo arr tx log builder msg fence first kbuf address prior L Ext Cover)))w Wi)
as((At & Dw & count & Le & Count & Keep & Dfull) & (Rw & Ow & Xw)).
assert(Fit:w2n log+journal_bytes<=dimword 64)by(pose proof(w2n_lt tx);lia).
pose proof Dfull as(hp & outer & rws & Reg & _ & Id & Dir & _).
pose proof Dir as(_ & _ & _ & _ & H & _).
exists count,(List.filter(fun r=>bool_decide(table_bytes r=32))rws).
assert(Cc:w2n count<=journal_capacity)by lia.
refine(conj Count(conj Cc(conj Dfull(conj _(conj Rw(conj Ow(conj(Xw hp outer rws H Id Reg Dir)_))))))).
- intros i I;destruct(Hist i ltac:(lia))as(tab & key & o & W0 & W8 & W24 & Kn).
destruct(journal_slot_range log i ltac:(lia)Fit)as(Ps & Es).
assert(Jc:forall off,off+8<=32 ->gas_cell w(journal_slot log i)off=gas_cell e(journal_slot log i)off).
{ intros off O;unfold gas_cell;apply Keep;right;unfold contained_word;rewrite frame_slot_offset by lia;lia. }
exists tab,key,o;rewrite!Jc by lia;refine(conj W0(conj W8(conj W24 _))).
destruct Kn as[(off & Io & Ma & Gc)|Kn];[left|right;exact Kn].
assert(Off:off<=64)by(destruct Io as[<-|[<-|[<-|[]]]];lia).
exists off;split;[exact Io|split;[rewrite Dw;exact Ma|]].
unfold gas_cell in *;rewrite Keep;[exact Gc|left;unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt address);lia);lia].
- intros p Rp;apply Reg in Rp;destruct Rp as(src & Is & Ad & B32).
exists src;split;[apply filter_In;split;[exact Is|apply bool_decide_spec;exact B32]|exact Ad].
Qed.

(* epilogue_live for the floored invariant: the restore keeps the registered tables. *)
Theorem epilogue_floored {F}(mid ep:state 64 F) bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo:
mapped mid ->floored_live mid bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo ->
88<=w2n tx ->w2n tx+72<=w2n address ->88<=w2n log ->
message_table_regions bs pl rows n bo arr tx log builder fence first log journal_bytes ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
evaluate(epilogue_call,mid)=(None,ep) ->floored_live ep bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo.
Proof.
intros M Live Tx Ord Low Regs Before After Run.
destruct(epilogue_exit mid ep(proj1 M)Run)as[Fr|(e & w & sw & Fe & _ & _ & W & _ & Fw)].
- exact(floored_live_frame mid ep _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Fr Live).
- apply(floored_live_frame w ep _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Fw).
destruct Live as(prior & Rm & Fl);exists prior;split;[|exact Fl].
destruct(rollback_live_p_frame mid e _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Fe Rm)as(rn & L & N & Cap & D & T & R & O & E & Cv).
assert(Me:mapped e)by(split;[rewrite<-(proj1 M);exact(f_equal(@code 64 F)Fe)|rewrite<-(proj2 M);exact(f_equal(@memaddrs 64 F)Fe)]).
exact(restore_head_live_p e w tx floor log kbuf address prior rn bs pl rows n bo arr builder msg fence first L
Me Tx Ord Low Cap N D T Regs Before After R O E Cv W).
Qed.
End Qz1920.

Module Qz1921.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz15be Qzd65 Qz9fd Qz9f7 Qz67b Qz14e8 Qz14e7 Qz14f1 Qz14be Qz14ef Qz1514 Qz14d5 Qz1430 Qz1429 Qz15bf Qz2f5 Qz17 Qz1d Qz5 Qz3 Qz7e Qz19d Qz1 Qz162 Qz4b Qz2ff Qz1a3.
Open Scope N_scope.
Local Abbreviation body:=(function_body guestFn_htab_set).

Import Qz15c0 Qz15c3 Qzd6c.
Import Qz15c1 Qz66d Qz1427.
Import Qzdea Qz9fa Qz9f7 Qz680 Qz186.
Lemma catalog_relocated_reusable {F}(s t:state 64 F)hp top tab segments records zones r q:
catalog_directory s hp tab segments records zones ->catalog_separates_table segments records zones r ->
reusable_instance_ready t top q ->table_address q=table_address r ->(q=r \/w2n hp<=w2n(array_keys(table_arrays_at q))) ->
catalog_separates_table(external_regions segments hp top) records zones q.
Proof.
intros Dir Sep (Base & W & Wide & Live) Addr Origin.
pose proof Dir as(P & Name & Floor & Bounds & I & [Lists Rows Cov Apart Pairs Limit]).
assert(Ext:forall b n,segments b n ->external_regions segments hp top b n)by(intros b n S;unfold external_regions;destruct(decide _);[left|];exact S).
assert(Old:forall p n,instance_segments r p n ->covers_list_region(external_regions segments hp top)p n /\outside_catalog records zones p n).
{ intros p n R;destruct(Sep p n R)as((b & len & S & L & H) & A);split;[exists b,len;auto|exact A]. }
intros b len Seg;destruct Origin as[->|Low];[exact(Old b len Seg)|].
pose proof(reusable_table_contents_segments _ _ _ _ _ _ Live Base Wide b len Seg)as(Lb & Min & End).
assert(Header:b=table_address q /\ len=88 \/w2n hp<=w2n b).
{ destruct Live as(_ & _ & _ & _ & _ & pos & nx & live & slots & Lay & _).
destruct Lay as((F0 & N0 & O0) & K0 & K1 & _).
destruct Seg as[(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]];[left;auto|right;lia|right;lia|right;lia]. }
destruct Header as[(-> & ->)|Fresh];[rewrite Addr;exact(Old _ _ (or_introl(conj eq_refl eq_refl)))|].
split.
- exists hp,(w2n top-w2n hp);split;[unfold external_regions;destruct(decide _)as[Y|N];[right;auto|exfalso;lia]|lia].
- split.
+ intros ad A;destruct(Rows ad A)as(b' & n & S & L & U);specialize(Bounds b' n S);left;lia.
+ intros ad k p n A Z;pose proof(Limit ad k p n A Z);left;lia.
Qed.
End Qz1921.

Module Qz1922.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz15be Qzd65 Qz9fd Qz9f7 Qz67b Qz14e8 Qz14e7 Qz14f1 Qz14be Qz14ef Qz1514 Qz14d5 Qz1430 Qz1429 Qz15bf Qz2f5 Qz17 Qz1d Qz5 Qz3 Qz7e Qz19d Qz1 Qz162 Qz4b Qz2ff Qz1a3.
Open Scope N_scope.
Local Abbreviation body:=(function_body guestFn_htab_set).

Import Qz15c0 Qz15c3 Qzd6c.
Import Qz15c1 Qz66d Qz1427.
Import Qz1921 Qz189d Qze1d.
Theorem linked_insert_preserves_directory {F}(s t:state 64 F)hp owns dst rows key value directory segments records zones rv:
mapped s ->has_word s(strlit "t")(table_address dst) ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->
(forall x,query_words key(table_bytes dst)x ->exists b n,other_segments owns rows b n /\contained_word b n x) ->
w2n key+table_bytes dst<=dimword 64 ->(forall q,List.In q rows ->table_address dst<>table_address q) ->
(forall b len,owns b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n hp) ->
catalog_directory s hp directory segments records zones ->aligned 3 hp ->w2n hp<=w2n heap_limit ->
truncate_row s hp dst ->reusable_instance_group s hp owns(dst::rows) ->
(forall r,List.In r(dst::rows) ->catalog_separates_table segments records zones r) ->
evaluate(body,s)=(Some(panSem.Return rv),t) ->
exists top arrays,
let more:=external_regions segments hp top in
heap_ptr_at t top /\aligned 3 top /\w2n hp<=w2n top<=w2n heap_limit /\
catalog_directory t top directory more records zones /\directory_growth hp segments records zones more records zones /\
truncate_row t top (replace_arrays dst arrays) /\reusable_instance_group t top owns(replace_arrays dst arrays::rows) /\
(forall r,List.In r(replace_arrays dst arrays::rows) ->catalog_separates_table more records zones r) /\
(forall b len a,directory_read_piece s hp directory segments records zones b len ->contained_word b len a ->memory t a=memory s a) /\
(forall b len a,other_segments owns rows b len ->contained_word b len a ->memory t a=memory s a).
Proof.
intros Ms T K V Query Width ND Bounds Dir Align Limit Strong G Sep Run.
set(extra:=directory_read_piece s hp directory segments records zones).
set(protected:=fun b len=>owns b len \/extra b len).
assert(WithDirectory:reusable_instance_group s hp protected(dst::rows)).
{ split;[|exact(proj2 G)].
intros r In;destruct(proj1 G r In)as(Ready & Apart).
split;[exact Ready|intros b len p bytes [O|Piece] Region].
- exact(Apart b len p bytes O Region).
- destruct(Sep r In p bytes Region)as(Covered & AwayRecords & Lists).
exact(catalog_pieces_apart s hp directory segments records zones p bytes
(proj2(proj2(proj2(proj2(proj2 Dir))))) Covered AwayRecords Lists b len Piece). }
assert(Fit:forall b len,protected b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n hp).
{ intros b len [Main|Piece];[exact(Bounds b len Main)|exact(directory_piece_bounds s hp directory segments records zones Dir b len Piece)]. }
assert(Q:forall x,query_words key(table_bytes dst)x ->exists b n,other_segments protected rows b n /\contained_word b n x).
{ intros x X;destruct(Query x X)as(b & n & [O|Peer] & W);exists b,n;split;[left;left;exact O|exact W|right;exact Peer|exact W]. }
destruct(insert_linked_row_with_reusable_peers s t hp protected dst rows key value rv Strong WithDirectory ND Fit Q Width (proj1 Dir) Align Limit Ms T K V Run)as(top & arrays & Ptr & A & Span & Origin & NewStrong & Final & Keep).
set(more:=external_regions segments hp top).
assert(Shape:more=segments \/(more=with_builder_region segments hp top /\w2n hp+24<=w2n top)).
{ unfold more,external_regions;destruct(decide _);auto. }
exists top,arrays;fold more;split;[exact Ptr|split;[exact A|split;[exact Span|split]]].
- destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & Byte & _).
apply(catalog_directory_piece_frame s t hp top directory segments more records zones Dir Ms D Byte Ptr (proj1 Span)
Shape).
+ exact(run_keeps_key _ _ (proj1 accounts_key_preserved)(body,s)(proj1 Ms) eq_refl _ _ Run).
+ intros b len Piece addr Word;exact(Keep b len addr (or_introl(or_intror Piece))Word).
- split;[|split;[exact NewStrong|split;[|split]]].
+ split;[|split;[auto|intros b len R;left;exact R]].
intros b len R;destruct Shape as[->|(-> & _)];[exact R|left;exact R].
+ split;[|exact(proj2 Final)].
intros r In;destruct(proj1 Final r In)as(Ready & Apart).
exact(conj Ready(fun b len p bytes O R=>Apart b len p bytes (or_introl O)R)).
+ intros r [<-|In].
* exact(catalog_relocated_reusable s t hp top directory segments records zones dst (replace_arrays dst arrays) Dir
(Sep dst (or_introl eq_refl))(proj1 NewStrong) eq_refl Origin).
* intros b len Seg;destruct(Sep r (or_intror In)b len Seg)as((p & size & Range & L & H) & Outside).
split;[exists p,size;split;[destruct Shape as[->| (-> & _)];[exact Range|left;exact Range]|auto]|exact Outside].
+ split;[intros b len a Piece Cell;exact(Keep b len a (or_introl(or_intror Piece))Cell)|].
intros b len a [O|PeerRow] Cell.
* exact(Keep b len a (or_introl(or_introl O))Cell).
* exact(Keep b len a (or_intror PeerRow)Cell).
Qed.
End Qz1922.

Module Qz1923.
Import Base Classical.
Import words alignment.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qz9fd Qzd6c Qzd78 Qz9f7 Qz14ec Qz9fc Qz1444 Qzdea Qz66d Qz66e Qz67b Qz162 Qz7e Qzdb Qz4b Qz183 Qz1a3 Qz50 Qz17 Qz1d Qz5 Qz3 Qz1 Qz39b.
Open Scope N_scope.
Import Qz15fe Qze1d Qze20 Qzefd Qz15ee Qz171a Qz67c Qz67d Qz5c4 Qz9fa Qzf76 Qz679.
Import Qz189d.
Import finite_map.
Import panLang.
Import Qz15be Qzd65 Qz9fd Qz9f7 Qz67b Qz14e8 Qz14e7 Qz14f1 Qz14be Qz14ef Qz1514 Qz14d5 Qz1430 Qz1429 Qz15bf Qz2f5 Qz17 Qz1d Qz5 Qz3 Qz7e Qz19d Qz1 Qz162 Qz4b Qz2ff Qz1a3.
Import Qz15c0 Qz15c3 Qzd6c.
Import Qz15c1 Qz66d Qz1427.
Import Qz1921 Qz189d Qze1d.
Import Qz1922.

(* insert_linked_row_with_reusable_peers taking the resident query directly (no owned-query/fit premises). *)
Theorem insert_linked_row_resident {F}(s t:state 64 F)hp owns r rows key value ret:
truncate_row s hp r ->reusable_instance_group s hp owns(r::rows) ->(forall q,List.In q rows ->table_address r<>table_address q) ->
(forall b n,owns b n ->88<=w2n b /\24<=n /\w2n b+n<=w2n hp) ->
resident_table_query(table_address r)hp(array_keys(table_arrays_at r))(array_nodes(table_arrays_at r))(array_order(table_arrays_at r))
(array_capacity(table_arrays_at r))(table_stride r)key(table_bytes r) ->heap_ptr_at s hp ->aligned 3 hp ->w2n hp<=w2n heap_limit ->
mapped s ->has_word s(strlit "t")(table_address r) ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
exists stop new,heap_ptr_at t stop /\aligned 3 stop /\w2n hp<=w2n stop<=w2n heap_limit /\
(replace_arrays r new=r \/w2n hp<=w2n(array_keys new)) /\truncate_row t stop(replace_arrays r new) /\reusable_instance_group t stop owns(replace_arrays r new::rows) /\
forall b n a,other_segments owns rows b n ->contained_word b n a ->memory t a=memory s a.
Proof.
intros Row(Items & Pairs) Different Bounds Q H Ah Hi M T K V Run.
destruct(Items r(or_introl eq_refl))as(_ & Sep).
assert(Full:apart_from(other_segments owns rows)r).
{ intros b n c k [O|(q & In & S)] C;[exact(Sep _ _ _ _ O C)|exact(Pairs r q(or_introl eq_refl)(or_intror In)(Different q In) _ _ _ _ S C)]. }
assert(Safe:forall b n,other_segments owns rows b n ->88<=w2n b /\24<=n /\w2n b+n<=w2n hp).
{ intros b n [O|(q & In & Seg)];[exact(Bounds _ _ O)|].
destruct(Items q(or_intror In))as((B & W & Str & R) & _);exact(reusable_table_contents_segments _ _ _ _ _ _ R B Str b n Seg). }
pose proof Row as((Base & Width & Wide & Rep) & Shape).
pose proof Rep as(_ & _ & _ & _ & _ & pos & nx & live & slots & Lay & _).
set(a0:=table_arrays_at r).
assert(Frame:forall b n x,other_segments owns rows b n ->contained_word b n x ->memory t x=memory s x).
{ intros b n x O C;destruct(Safe b n O)as(L & Sz & End).
exact(reusable_set_segment s t hp r key value ret(proj1 Row) H Hi M T K V Run b n x L Sz End
(proj1(apart_as_segments _ _)Full b n O) C). }
destruct(setter_layout_globals s t hp ret M H Ah Hi Run)as(_ & stop & P & Al & Span).
assert(Result:exists a, (replace_arrays r a=r \/w2n hp<=w2n(array_keys a)) /\
truncate_row t stop(replace_arrays r a) /\apart_from(other_segments owns rows)(replace_arrays r a)).
{ destruct(resident_query_truncate_result s t hp r key value ret Row H Ah Hi Q M T K V Run)
as[Same|(ns & ord & top & Ptr & _ & Grown)].
- exists(table_arrays_at r);destruct r;split;[left;reflexivity|split;[exact(raise_row_bound _ _ _ _ Same(proj1 Span))|exact Full]].
- unfold heap_ptr_at in Ptr,P;rewrite P in Ptr;injection Ptr as <-.
exists(table_arrays_at(relocated_row r hp ns ord));split;[right;reflexivity|split;[exact Grown|]].
exact(apart_relocated t _ r hp stop ns ord Full (fun b n O=>proj2(proj2(Safe b n O))) Grown). }
destruct Result as(a & Origin & Strong & Apart).
set(fresh:=replace_arrays r a)in *.
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
exists stop,a;split;[exact P|split;[exact Al|split;[exact Span|split;[exact Origin|split;[exact Strong|split;[|exact Frame]]]]]].
split.
- intros q [<-|In].
+ split;[exact(proj1 Strong)|intros b n c k O C;exact(Apart b n c k(or_introl O) C)].
+ destruct(Items q(or_intror In))as((Bq & Wq & Sq & Rq) & Oq);split;[|exact Oq].
split;[exact Bq|split;[exact Wq|split;[exact Sq|]]].
apply(reusable_contents_frame s t hp stop _ _ _ (table_lanes q) _ Rq (proj1 Span) Wq eq_refl D B).
intros b n cell Seg Cell;apply(Frame b n cell);[right;exists q;auto|exact Cell].
- intros p q [<-|Ip][<-|Iq] Ne;[contradiction| | |].
+ intros b n c k Seg Cell;apply(Apart b n c k);[right;exists q;auto|exact Cell].
+ apply apart_instances;intros b n c k Seg Cell;apply(Apart b n c k);[right;exists p;auto|exact Cell].
+ exact(Pairs p q(or_intror Ip)(or_intror Iq) Ne).
Qed.

Local Abbreviation body:=(function_body guestFn_htab_set).
(* linked_insert_preserves_directory with the resident query premise; also exports the relocation origin. *)
Theorem linked_insert_preserves_directory_resident {F}(s t:state 64 F)hp owns dst rows key value directory segments records zones rv:
mapped s ->has_word s(strlit "t")(table_address dst) ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->
resident_table_query(table_address dst)hp(array_keys(table_arrays_at dst))(array_nodes(table_arrays_at dst))(array_order(table_arrays_at dst))
(array_capacity(table_arrays_at dst))(table_stride dst)key(table_bytes dst) ->(forall q,List.In q rows ->table_address dst<>table_address q) ->
(forall b len,owns b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n hp) ->
catalog_directory s hp directory segments records zones ->aligned 3 hp ->w2n hp<=w2n heap_limit ->
truncate_row s hp dst ->reusable_instance_group s hp owns(dst::rows) ->
(forall r,List.In r(dst::rows) ->catalog_separates_table segments records zones r) ->
evaluate(body,s)=(Some(panSem.Return rv),t) ->
exists top arrays,
let more:=external_regions segments hp top in
heap_ptr_at t top /\aligned 3 top /\w2n hp<=w2n top<=w2n heap_limit /\
(replace_arrays dst arrays=dst \/w2n hp<=w2n(array_keys arrays)) /\
catalog_directory t top directory more records zones /\directory_growth hp segments records zones more records zones /\
truncate_row t top (replace_arrays dst arrays) /\reusable_instance_group t top owns(replace_arrays dst arrays::rows) /\
(forall r,List.In r(replace_arrays dst arrays::rows) ->catalog_separates_table more records zones r) /\
(forall b len a,directory_read_piece s hp directory segments records zones b len ->contained_word b len a ->memory t a=memory s a) /\
(forall b len a,other_segments owns rows b len ->contained_word b len a ->memory t a=memory s a).
Proof.
intros Ms T K V Rq ND Bounds Dir Align Limit Strong G Sep Run.
set(extra:=directory_read_piece s hp directory segments records zones).
set(protected:=fun b len=>owns b len \/extra b len).
assert(WithDirectory:reusable_instance_group s hp protected(dst::rows)).
{ split;[|exact(proj2 G)].
intros r In;destruct(proj1 G r In)as(Ready & Apart).
split;[exact Ready|intros b len p bytes [O|Piece] Region].
- exact(Apart b len p bytes O Region).
- destruct(Sep r In p bytes Region)as(Covered & AwayRecords & Lists).
exact(catalog_pieces_apart s hp directory segments records zones p bytes
(proj2(proj2(proj2(proj2(proj2 Dir))))) Covered AwayRecords Lists b len Piece). }
assert(Fit:forall b len,protected b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n hp).
{ intros b len [Main|Piece];[exact(Bounds b len Main)|exact(directory_piece_bounds s hp directory segments records zones Dir b len Piece)]. }
destruct(insert_linked_row_resident s t hp protected dst rows key value rv Strong WithDirectory ND Fit Rq(proj1 Dir)Align Limit Ms T K V Run)as(top & arrays & Ptr & A & Span & Origin & NewStrong & Final & Keep).
set(more:=external_regions segments hp top).
assert(Shape:more=segments \/(more=with_builder_region segments hp top /\w2n hp+24<=w2n top)).
{ unfold more,external_regions;destruct(decide _);auto. }
exists top,arrays;fold more;split;[exact Ptr|split;[exact A|split;[exact Span|split;[exact Origin|split]]]].
- destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & Byte & _).
apply(catalog_directory_piece_frame s t hp top directory segments more records zones Dir Ms D Byte Ptr (proj1 Span)
Shape).
+ exact(run_keeps_key _ _ (proj1 accounts_key_preserved)(body,s)(proj1 Ms) eq_refl _ _ Run).
+ intros b len Piece addr Word;exact(Keep b len addr (or_introl(or_intror Piece))Word).
- split;[|split;[exact NewStrong|split;[|split]]].
+ split;[|split;[auto|intros b len R;left;exact R]].
intros b len R;destruct Shape as[->|(-> & _)];[exact R|left;exact R].
+ split;[|exact(proj2 Final)].
intros r In;destruct(proj1 Final r In)as(Ready & Apart).
exact(conj Ready(fun b len p bytes O R=>Apart b len p bytes (or_introl O)R)).
+ intros r [<-|In].
* exact(catalog_relocated_reusable s t hp top directory segments records zones dst (replace_arrays dst arrays) Dir
(Sep dst (or_introl eq_refl))(proj1 NewStrong) eq_refl Origin).
* intros b len Seg;destruct(Sep r (or_intror In)b len Seg)as((p & size & Range & L & H) & Outside).
split;[exists p,size;split;[destruct Shape as[->| (-> & _)];[exact Range|left;exact Range]|auto]|exact Outside].
+ split;[intros b len a Piece Cell;exact(Keep b len a (or_introl(or_intror Piece))Cell)|].
intros b len a [O|PeerRow] Cell.
* exact(Keep b len a (or_introl(or_introl O))Cell).
* exact(Keep b len a (or_intror PeerRow)Cell).
Qed.
End Qz1923.

Module Qz1924.
Import Qz2a5 Qz4b.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Qzd65 Qz9fd Qz67b Qz162 Qzdb Qz17 Qz1 Qz3.
Open Scope N_scope.
Import alignment.
Local Abbreviation union_body := (function_body guestFn_htab_union_into).

Import Qz15c4 Qzd6c Qzefa.
Local Abbreviation setter := (function_body guestFn_htab_set).
Import Qze1d.
Import Qz1617 Qz1923.
Import Qz260 Qzd57 Qzdd7 Qzdec Qze15 Qzdeb Qzdee Qz50 Qzd78.
(* Carry additional rows by address. Their arrays may move during replay. *)
Definition tracked_group {F}(x:state 64 F)log b len (extra:word 64->Prop):=
exists hp items count,heap_ptr_at x hp /\aligned 3 hp /\w2n hp<=w2n heap_limit /\
FLOOKUP(globals x)journal_key=Some(ValWord count) /\
reusable_instance_group x hp (fun c k=>(c=b /\k=len) \/ (c=log /\k=journal_bytes)) items /\
List.NoDup(map table_address items) /\
(forall i tab,w2n i<w2n count ->gas_cell x(journal_slot log i)0=Word tab ->List.In tab(map table_address items)) /\
(forall t,extra t ->List.In t(map table_address items)).
Definition journal_group {F}(x:state 64 F)log b len:=tracked_group x log b len (fun _=>False).

Lemma group_data {F}(x y:state 64 F) hp owns items:
memory y=memory x ->memaddrs y=memaddrs x ->be y=be x ->
reusable_instance_group x hp owns items ->reusable_instance_group y hp owns items.
Proof.
intros Mem Dom Byte (Rows & Pairs);split;[|exact Pairs].
intros r I;destruct(Rows r I)as((Base & Width & Wide & Rep) & Apart);split;[|exact Apart].
split;[exact Base|split;[exact Width|split;[exact Wide|]]].
apply(reusable_contents_frame x y hp hp _ _ _ (table_lanes r)_ Rep(N.le_refl _)Width eq_refl Dom Byte).
intros;now rewrite Mem.
Qed.

Lemma group_frame {F}(x y:state 64 F) log b len extra:
state_frame y=state_frame x ->tracked_group x log b len extra ->tracked_group y log b len extra.
Proof.
intros Same(h & items & count & P & A & L & N & Gr & ND & C & Covered).
assert(Mem:memory y=memory x)by exact(f_equal(@memory 64 F)Same).
exists h,items,count;unfold heap_ptr_at;rewrite(f_equal(@globals 64 F)Same:globals y=globals x).
refine(conj P(conj A(conj L(conj N(conj _ (conj ND _)))))).
- exact(group_data x y h _ items Mem(f_equal(@memaddrs 64 F)Same)(f_equal(@be 64 F)Same)Gr).
- split;[unfold gas_cell;rewrite Mem;exact C|exact Covered].
Qed.

Lemma group_write {F}(s t:state 64 F) hp owns items tab key rv r:
mapped s ->heap_ptr_at s hp ->aligned 3 hp ->w2n hp<=w2n heap_limit ->
reusable_instance_group s hp owns items ->List.NoDup(map table_address items) ->
(forall b n,owns b n ->88<=w2n b /\24<=n /\w2n b+n<=w2n hp) ->
List.In tab(map table_address items) ->table_address r=tab ->truncate_row s hp r ->journal_key_region hp r key ->
has_word s(strlit "t")tab ->has_word s(strlit "key")key ->
(evaluate(function_body guestFn_htab_del,s)=(Some(panSem.Return rv),t) \/
(exists value,has_word s(strlit "value")value /\evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return rv),t))) ->
exists stop items',heap_ptr_at t stop /\aligned 3 stop /\w2n stop<=w2n heap_limit /\
reusable_instance_group t stop owns items' /\map table_address items'=map table_address items /\
(forall b n a,owns b n ->contained_word b n a ->memory t a=memory s a) /\
FLOOKUP(globals t)journal_key=FLOOKUP(globals s)journal_key.
Proof.
intros M H Al Lim Gr ND Bounds I Addr Row J T K Run.
apply in_map_iff in I as(q & Eq & I).
assert(q=r)by(apply(reusable_address_unique s hp hp q r(proj1(proj1 Gr q I))(proj1 Row));congruence).
subst q;apply in_split in I as(pre & post & ->);rewrite <-Addr in T.
destruct Run as[Del|(v & V & SetRun)].
- destruct(evaluate_invariants _ _ _ _ Del)as(D & _ & B & _).
pose proof(runtime_delete_writes s t r hp rv(proj1 Row)(proj1 M)T Del)as Writes.
destruct(runtime_mutated_member s t hp owns pre r post Gr ND D B Writes
(proj1(linked_member_delete s t hp r rv(proj1 Row)(proj2 Row)(proj1 M)T Del)))as(G & W).
exists hp,(pre++r::post).
assert(Ptr:heap_ptr_at t hp)by(unfold heap_ptr_at;rewrite(delete_global_read s t(strlit "heap_ptr")rv ltac:(cbn;auto)(proj1 M)Del);exact H).
refine(conj Ptr(conj Al(conj Lim(conj G(conj eq_refl(conj W _)))))).
exact(full_globals_sound journal_key _ (preserves_key_sound journal_key 10)(function_body guestFn_htab_del)
ltac:(vm_compute;reflexivity) s t _ (proj1 M) Del).
- assert(Ne:forall q,List.In q(pre++post) ->table_address r<>table_address q).
{ intros q I E;rewrite map_app in ND;cbn[map]in ND.
apply(List.NoDup_remove_2 (map table_address pre)(map table_address post)(table_address r) ND);rewrite <-map_app,E;apply in_map;exact I. }
pose proof(reusable_rows_by_membership s hp owns _ (r::pre++post)
(fun a=>proj2(middle_members pre post r a)) Gr)as Group.
destruct(insert_linked_row_resident s t hp owns r (pre++post) key v rv Row Group Ne Bounds (journal_region_query hp r key J) H Al Lim M T K V SetRun)
as(top & arrays & P & At & Span & Origin & Ready & Members & Keep).
exists top,(pre++replace_arrays r arrays::post).
refine(conj P(conj At(conj (proj2 Span)(conj _ (conj _ (conj _ _)))))).
+ exact(reusable_rows_by_membership t top owns _ _ (fun a=>proj1(middle_members pre post (replace_arrays r arrays)a)) Members).
+ rewrite !map_app;reflexivity.
+ intros b n a O A;exact(Keep b n a(or_introl O)A).
+ exact(full_globals_sound journal_key _ (preserves_key_sound journal_key 10)(function_body guestFn_htab_set)
ltac:(vm_compute;reflexivity) s t _ (proj1 M) SetRun).
Qed.

Import Qz46.
Lemma journal_group_step {F}(w en fin:state 64 F)log b len extra tab count hp r key rv:
tracked_group w log b len extra ->88<=w2n b ->24<=len ->w2n b+len<=w2n hp ->
88<=w2n log ->w2n log+journal_bytes<=w2n hp ->
FLOOKUP(globals w)journal_key=Some(ValWord count) ->w2n count<=journal_capacity ->
w2n(count-n2w 1)%w<w2n count ->gas_cell w(journal_slot log(count-n2w 1)%w)0=Word tab ->
state_frame en=state_frame(set_global journal_key(ValWord(count-n2w 1)%w)(dec_clock w)) ->
mapped en ->heap_ptr_at en hp ->table_address r=tab ->truncate_row en hp r ->journal_key_region hp r key ->
has_word en(strlit "t")tab ->has_word en(strlit "key")key ->
(evaluate(function_body guestFn_htab_del,en)=(Some(panSem.Return rv),fin) \/
(exists value,has_word en(strlit "value")value /\evaluate(function_body guestFn_htab_set,en)=(Some(panSem.Return rv),fin))) ->
tracked_group fin log b len extra /\forall a,contained_word b len a ->memory fin a=memory w a.
Proof.
intros(h & items & c & P & Al & Lim & N & Gr & ND & C & Covered) Lo Size Fit Lg End Count Cap Lt Tab Frame M H Addr Row J T K Run.
rewrite Count in N;injection N as <-.
assert(Mem:memory en=memory w)by exact(f_equal(@memory 64 F)Frame).
assert(Gl:globals en=globals w |+(journal_key,ValWord(count-n2w 1)%w))by exact(f_equal(@globals 64 F)Frame).
assert(E:heap_ptr_at en h)by(unfold heap_ptr_at;rewrite Gl,FLOOKUP_UPDATE;exact P).
unfold heap_ptr_at in E,H;rewrite H in E;injection E as <-.
assert(Ge:=group_data w en hp _ items Mem(f_equal(@memaddrs 64 F)Frame)(f_equal(@be 64 F)Frame)Gr).
destruct(group_write en fin hp _ items tab key rv r M H Al Lim Ge ND
ltac:(intros base bytes [[-> ->]|[-> ->]];[auto|split;[exact Lg|split;[vm_compute;discriminate|exact End]]])
(C _ _ Lt Tab)Addr Row J T K Run)as(top & items' & Ptr & A & Max & G & Eq & W & Name).
split.
- exists top,items',(count-n2w 1)%w.
refine(conj Ptr(conj A(conj Max(conj _ (conj G(conj _ _)))))).
+ rewrite Name,Gl,FLOOKUP_UPDATE;reflexivity.
+ now rewrite Eq.
+ split;[|now rewrite Eq].
intros i dst I Slot;rewrite Eq;apply(C i dst ltac:(lia)).
destruct(journal_slot_range log i ltac:(lia)ltac:(pose proof(w2n_lt hp);lia))as(B & U).
unfold gas_cell in *;rewrite(W log journal_bytes _ (or_intror(conj eq_refl eq_refl)))in Slot.
* now rewrite Mem in Slot.
* unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
- intros a Q;rewrite(W b len a(or_introl(conj eq_refl eq_refl))Q);now rewrite Mem.
Qed.

Definition group_pass {F}(x y:state 64 F)log:=
forall b len extra,88<=w2n b ->24<=len ->(forall hp,heap_ptr_at x hp ->w2n b+len<=w2n hp) ->
tracked_group x log b len extra ->tracked_group y log b len extra /\forall a,contained_word b len a ->memory y a=memory x a.

Lemma pass_frame {F}(x y:state 64 F)log:state_frame y=state_frame x ->group_pass x y log.
Proof.
intros E b len extra _ _ _ G;split;[exact(group_frame x y log b len extra E G)|].
intros a _;exact(f_equal(fun z:state 64 F=>memory z a)E).
Qed.

Lemma pass_end {F}(x y z:state 64 F)log:state_frame z=state_frame y ->group_pass x y log ->group_pass x z log.
Proof.
intros E P b len extra L N Fit G;destruct(P b len extra L N Fit G)as(Gr & W).
split;[exact(group_frame y z log b len extra E Gr)|].
intros a A;rewrite(f_equal(@memory 64 F)E:memory z=memory y);exact(W a A).
Qed.
End Qz1924.

Module Qz1925.
Import Qz45b.
Import Qz90 Qz125 Qz46.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import Qz1911 Qz18a4 Qz1912 Qz1bf Qz1c5 Qze5 Qz17 Qzef9 Qz13e8 Qz18f9 Qz18fa Qz13fd Qz13ff Qz18fd Qz4b Qz162 Qzde9 Qz1a3 Qz31f Qzd6b Qzdb Qz50.
Import Qz1916 Qz191a Qz1d Qz7e Qz2ff Qzf0b Qz18a9 Qzd6c Qz13e7.
Open Scope N_scope.
Import Qz191b Qz13e9 Qzed6 Qzdff Qzed7 Qz46 Qz45f Qz51.
Import RegisteredStackPhrase Qzc Qz10 Qzef8 Qz2df Qzf25 Qz4eb Qz1bf Qz1c1 Qz482.
Import Qz2f5.
Import Ast.
Import Qz5 Qz3.
Import Qz2d9.
Local Opaque evaluate guest_table dispatcher guestAst.
Import Qz1733 Qz1727 Qz17b6 Qzd57 Qz260 Qzdff Qzed8 Qzd62 Qze5f.
Import Qz191f Qzedd Qz2a5 Qz461 Qz1c1 Qz251 Qzdb Qz1 Qz19d.
Definition rollback_counter_keys:=[journal_key;strlit "journal";strlit "journal_cap"].

Import Qz1402.
Definition counter_route (op:word 64):bool:=
match dispatch_route op dispatcher with
|Some(_,Some p)=>forallb(fun key=>call_global_check key(preserves_key key 8)p)rollback_counter_keys
|_=>false
end.
Lemma dispatch_counter_frame {F}(s t:state 64 F) op:
mapped s ->eval s frame_opcode_fetch=Some(ValWord op) ->counter_route op=true ->
evaluate(frame_dispatch_call,s)=(None,t) ->
forall key,List.In key rollback_counter_keys ->FLOOKUP(globals t)key=FLOOKUP(globals s)key.
Proof.
intros M Fetch Check Call key In.
unfold counter_route in Check;destruct(dispatch_route op dispatcher)as[[d[p|]]|]eqn:R in Check;try discriminate Check.
assert(Keep:forall z r,evaluate(dispatcher,dispatch_entry s op)=(r,z) ->FLOOKUP(globals z)key=FLOOKUP(globals s)key).
{ intros z r Exec.
destruct(dispatch_route_sound _ _ _ R (dispatch_entry s op) eq_refl)as(_ & Same & _);rewrite Same in Exec.
exact(full_globals_sound key _ (preserves_key_sound key 8) p (proj1(forallb_forall _ _)Check key In) (dispatch_entry s op) z r (proj1 M) Exec). }
destruct(source_work_total statement_steps frame_dispatch_call s)as(k & W).
destruct(frame_call_execution s t op k (proj1 M) Fetch Call W)as(z & j & J & [(rv & Run & -> & _)|(exn & h & Run & Handler & H & _)]).
- exact(Keep z _ Run).
- pose proof(mapped_preserved _ (dispatch_entry s op) _ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in * end.
destruct(caught_handler_body caught t exn (proj1 Mz) eq_refl Handler)as(err & ls & u & v & _ & Arg & Body & End).
set(entry:=set_locals ls(dec_clock caught))in *.
change(FLOOKUP(globals(state_frame t))key=FLOOKUP(globals s)key);rewrite End.
refine(eq_trans _ (Keep z _ Run)).
exact(full_globals_sound key _ (preserves_key_sound key 6) exception_fn
ltac:(destruct In as[<-|[<-|[<-|[]]]];vm_compute;reflexivity) entry u _ (proj1 Mz) Body).
Qed.

Lemma counter_route_tail b:144<=b<=159 \/b=53 \/b=86 \/b=87 \/b=231 \/b=232 ->counter_route(n2w b)=true.
Proof.
intros [Range|[->|[->|[->|[->| ->]]]]];[|vm_compute;reflexivity|vm_compute;reflexivity|vm_compute;reflexivity|vm_compute;reflexivity|vm_compute;reflexivity].
assert(In:List.In b [144;145;146;147;148;149;150;151;152;153;154;155;156;157;158;159])by(cbn;lia).
refine(proj1(forallb_forall (fun n=>counter_route(n2w n)) _) _ b In);vm_compute;reflexivity.
Qed.
End Qz1925.

Module Qz1926.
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
Import Parameters.

Import Parameters SourceSemantics.
Import SourceSemantics.
Import Base.
Import list.
Import finite_map alist.
Import words alignment.
Import panSem.
Import alist.
Import panProps.
Import HostMemory.
Import SourceSemantics Parameters.
Import Qz5 Qz3 Qz1 Qz195 Qz15f Qz46 Qz4d Qz49 Qz2a0 Qz8c Qz4c Qz885.
Import Qza4 Qz60 Qz13da Qz131 Qz6f Qz1b Qz13db Qzdb Qz7f Qz29f Qz29e Qz384.
Import Qz2f5 Qz162 Qz4b Qz39b Qz67b Qz13de Qz10a8 Qz141b Qz10a9 Qz14ce Qz15e7 Qz15ea.
Import Qz15eb Qz15ec Qz15ed Qz9fd Qze1d Qz696 Qzf11 Qz15e5 Qz15ee Qz15ef Qzdeb Qzdee.
Import Qze55 Qz68d Qz9fa Qz680 Qz9f7 Qz159 Qz157 Qz68e Qze0f Qz15a Qz53e Qz183.
Import Qz186 Qz17c Qz17 Qz141a Qzfe4 Qzfe6 Qz15e8 Qz13e1 Qz14c9 Qz14ad Qz6af Qz681.
Import Qz67a Qz67d Qz5c4 Qz69a Qz69e Qz5c5 Qz5bb Qz161 Qz15e9 Qz141f Qz66d Qz7e.
Import Qz19d Qz5f5 Qz1d Qz50 Qz638 Qz64b Qz649 Qz1523 Qz15f0.
Import Qz63 Qzca Qzfb8 Qz687 Qz689 Qz68b Qz15f5 Qz15f6 Qz15f7 Qzefd.
Import Qz657 Qz356 Qz40a Qze20 Qz15f9 Qzc Qz10 Qz160 Qz17b Qz170.
Import Qz7d Qz107 Qz153 Qz15d Qz3c Qz15b Qz64 Qze5 Qz17e Qz93 Qz15e Qza5.
Import Qz17f Qz180 Qz181 Qz17d Qz182 Qz15c Qz184 Qz185 Qz518 Qz519 Qz7 Qz18.
Import Qz51a Qz546 Qz544 Qz538 Qz547 Qz54d Qz553 Qz54c Qz560 Qz561 Qz545.
Import Qz91 Qzd2 Qz14f Qz562 Qz5b8 Qz529 Qz51c Qz53f Qz543 Qz548 Qz535 Qz563.
Import Qz564 Qz565 Qz566 Qz567 Qz576 Qz56b Qz56d Qz577 Qz56f Qz570.
Import Qz5a9 Qz59c Qz598 Qz59f Qz5ad Qz583 Qz599 Qz58e Qz589 Qze22 Qze23.
Import Qz5ae Qz526 Qz568 Qz5b1 Qz5b7 Qz5b6 Qze2f Qze21 Qze30 Qze07 Qze32.
Import Qz5b9 Qze33 Qz52a Qz52b Qz569 Qze31 Qze34 Qze06.
Import Qz517 Qz16f Qz154 Qz520 Qz51e Qz16e Qz163 Qz524 Qz523 Qz16d Qz525.
Import Qz52c Qz16c Qz533 Qz9fb Qz9f8 Qz9f9 Qz9fe Qzd6c Qze04 Qzded Qzd6b.
Import Qzc30 Qzd7b Qze05 Qze09 Qz328 Qze25 Qzda9 Qze26 Qze2d Qze2e Qze35.
Import Qz5ba Qz5bd Qze36 Qze1f Qze37 Qze38.
Import Qz58a Qz586 Qz179 Qz2b Qz554 Qz187 Qz24 Qze39 Qze14 Qze3a Qz66e Qz679.
Import Qz15f8 Qz15e4 Qz5a1 Qz176 Qz189 Qz5a7 Qz5a8 Qz53b.
Import Qze3c Qz15e3 Qze3b Qz15e0 Qze10 Qze17 Qze0a Qze18 Qze19 Qze1a Qze15.
Import Qze1e Qze3d Qzdea Qz15de Qz15df Qz1648 Qz6b0 Qz51 Qz52 Qz3e Qz2f9.
Import Qz3a7 Qz5f7 Qz70 Qz1c8 Qz634 Qz63a Qz60f Qz5f2 Qz63c Qz63b Qz5f6.
Import Qz1a3 Qz63d Qz650 Qz651 Qz652 Qz654 Qz653 Qz655 Qz5e0 Qz5c6 Qz656.
Import Qz5d0 Qz658 Qz5ce Qz65e Qz65d Qz65f Qz664 Qz665 Qz67e.
Import Qz67f Qz69c Qz69d Qz684 Qz5d1 Qz685 Qz682 Qz6ae Qz1649 Qz164a Qz683.
Import Qz699 Qz666 Qz67c Qz164b Qz172 Qzd8 Qz95b Qza18 Qz10a5 Qz13dc Qz13dd Qz141c.
Import Qz630 Qzc2c Qz1420 Qz9ff Qz194 Qz1421 Qz141d Qz141e Qz1422 Qz1424 Qz635.
Import Qz963 Qz2ae Qz2a6 Qz123 Qz659 Qz65a Qz2f4 Qz65b Qz31f Qz320 Qz65c Qz660.
Import Qz4be Qz46c Qz164c Qz164d Qz2ff Qz1425 Qz1426 Qz13e5 Qz1427.
Import Qz2b7 Qz2b8 ProtectedGlobal Qz31 Qz13df Qz1a2 Qz4d0 Qz130 Qz661 Qz686.
Import Qz662 Qz688 Qz5ed Qz68a Qz43 Qz68c Qz196 Qz164e Qz3a3 Qz19b Qz3a4.
Import Qz2f7 Qze6 Qz4cc Qz4cd Qz3a5 Qz4ce Qz321 Qz191 Qz2a3 Qz4cf Qz2b2 Qz4b9.
Import Qz45 Qz48 Qz164f Qz1650 Qz9dc Qz146a Qz1651 Qz4eb Qz1652 Qz1653 Qz98f Qz69b.
Import Qz990 Qzcd7 Qz6b1 Qz889.
Import Qz3a8 Qz5f Qz6b5 Qza6 Qzcd8 Qzcd9 Qzcda Qz5c3 Qzd5f Qz1436.
Import Qz143f Qzd66 Qzc2d Qz1227 Qz13e7 Qzd63 Qz1441 Qzd78 Qzd65 Qz14ed Qz1519 Qz13e2.
Import Qza8 Qzef3 Qz13e3 Qz459 Qz13e4 Qz47b Qz1457 Qz13e6 Qz431 Qz14a2 Qz14fd.
Import Qz1517 Qz1518 Qz14a3 Qz145b Qz1458 Qz1445 Qz1456 Qz1453 Qzdd5 Qz145c Qz1446 Qzf80.
Import Qzcf7 Qze58 Qze57 Qz94 Qz4a Qz72 Qz357 Qz95 Qz105 Qz77.
Import Qz358 Qz359 Qz38b Qz7a Qz30f Qz303 Qz78 Qz304 Qz1d9 Qz7b Qz387.
Import Qz249 Qzd7 Qz3b6 Qz37f Qz386 Qz61 Qz2 Qz3b7 Qz3b8 Qz3b9.
Import Qz3bb Qz3ae Qz33d Qz3bc Qz75 Qz3bd Qz3bf Qz3be Qz3c0 Qz3c1 Qz3c2.
Import Qz3c3 Qz3c4 Qz3c5 Qz3c6 Qz3c7 Qz3c8 Qz37e Qz2a5 Qz3c9 Qz3cc Qz9a Qz3ce.
Import Qz3cd Qz3cf Qz3d0 Qz342 Qz33c Qz3d1 Qz42a Qz42d Qz42e Qz42f Qz430.
Import Qz3f7 Qz427 Qz436 Qz435 Qz400 Qz434 Qz432 Qz43a Qz22 Qz437 Qz316 Qz317.
Import Qz318 Qz43b Qz31c Qz319 Qz31a Qz43c Qz43d Qz4cb Qz31b Qz31d Qz31e Qz5d5.
Import Qz5db Qz5d9 Qz5dc Qz5d6 Qz5dd Qz5f9 Qz5f8 Qz5fa Qz4b8 Qz631 Qz5f3 Qz632.
Import Qz633 Qz349 Qz5da Qz1c7 Qz3d Qz5a Qz12 Qz6c Qz71 Qz8b Qz5e Qz97.
Import Qz67 Qz9b Qz89 Qz5c Qz3a Qz44 Qz9c Qz9d Qza0 Qz66 Qz65 Qza1.
Import Qza2 Qz58 Qz5b Qz1f Qza3 Qz7bb Qz993 Qz972 Qz973 Qz5c9 Qz5cd Qz5c7.
Import Qz994 Qz974 Qz4d2 Qz9b6 Qz9b7 Qz9b8 Qz4d1 Qz9c3 Qz9c4.
Import Qz9ed Qz9ef Qz9f0 Qz9ee Qz9f1 Qz9f2 Qz9f3 Qz9f5 Qz9f6 Qz4c1 Qzefa.
Import Qz1444 Qz1654 Qzdfd Qza15 Qzb33 Qzb34 Qzb1e Qz6b7 Qz99a Qz99b Qz99c Qz9b3.
Import Qz516 Qz46b Qz9b4 Qz9bf Qz9c8 Qz4da Qz4d9 Qz4bf Qz9cc Qz9b5 Qz9e6.
Import Qz9e5 Qz9e4 Qz9e2 Qz792 Qza00 Qz9a8 Qza01 Qza09 Qza0a Qza0b Qza14 Qza02.
Import Qzb18 Qzb19 Qzb35 Qzb1a Qzb36 Qzb37 Qzb51 Qzb93 Qzbd0 Qzb52 Qzb90 Qzb8f.
Import Qz7fa Qzbd1 Qzbd4 Qzc6d Qzc76 Qzc77 Qzc78 Qzca2 Qzca3 Qzc98 Qzc6c Qzca4.
Import Qzcaa Qzca8 Qzcab Qz5ea Qzcce Qzccf Qzc9a Qzc86 Qzc83 Qz248 Qz2c8 Qz511.
Import Qzcd0 Qzcd3 Qzcd2 Qz29d Qzcd6 Qzcdb Qzcdc Qzd24 Qzd25 Qzd26 Qzd27 Qzd28.
Import Qzd4a Qzd48 Qzd46 Qzd4b Qzd5c Qzd5d Qzce4 Qzce6 Qzce5 Qz9ec Qzc2f Qzd5e.
Import Qzced Qzd54 Qzd57 Qzd60 Qz9fc Qzd64 Qzd6a Qzd75 Qz6b3 Qzd82 Qzde6 Qz1ad.
Import Qzd0d Qzd19 Qz9e3 Qzd18 Qzde7 Qzd77 Qz1455 Qz1454 Qz13d7 Qzcfa Qz145a.
Import Qz144c Qz144b Qz1450 Qz1451 Qz13d8 Qz1452 Qzfdf Qz0 Qz2f0 Qz97e.
Import Qze44 Qze48 Qz98d Qze49 Qze4c Qze50 Qze4d Qz992 Qz995.
Import Qz155 Qz14e Qz156 Qz169 Qz158 Qzf Qz16a Qz16b Qz52d Qz537.
Import Qz831 Qz83b Qz83a Qz838 Qz83c Qz83d Qz83e Qz840.
Import Qz534 Qz83f Qz530 Qz844 Qz843 Qz845 Qz846 Qz84c Qzd79 Qz849.
Import Qz842 Qzd7a Qzd7c Qzd7d Qzd7e Qz847 Qz84a Qzd80 Qzd7f Qzd81 Qze0b Qze0d.
Import Qze0e Qzda5 Qzd9f Qzd98 Qzd9b Qze11 Qz832 Qze12 Qze13 Qze1c Qzfd7 Qz62f.
Import Qz34b Qzc81 Qz441 Qz10bf Qzc7e Qzc7d Qz10c0 Qzcd1 Qz10db Qz10dc Qz1655.
Import Qz1656 Qz1657 Qz1659 Qz165b Qzc31 Qz1658 Qz165c Qz9a9 Qz6ad Qz315 Qz323.
Import Qz324 Qz325 Qz326 Qz346 Qz347 Qz348 Qz2e Qz34c Qz34d Qz12fe Qz12f9 Qzc99.
Import Qzdf8 Qz9ae Qzc95 Qzc62 Qzea6 Qz12ff Qz165e Qz1660 Qz165f Qz1661 Qz1662 Qz1663.
Import Qz1665 Qz1664 Qz1469 Qz1666 Qz1667 Qz1668 Qz1669.
Import Qzd61 Qzd62 Qz166a.
Import Qz166b Qz45a Qz1551 Qz1c5 Qz1bf Qz1c2 Qz1c6.
Import Qz166c Qz996.
Import Qz14a5 Qz151c Qz1544 Qz1545 Qz1435 Qzd76 Qz942 Qz1467 Qz1490 Qz149c Qz78e Qzcef.
Import Qzb06 Qz1460 Qz149d Qz149e Qz1499 Qz1440 Qz14a0 Qz14a1 Qz14a4 Qz151a.
Import Qz150d Qz14e8 Qz14e7 Qz14be Qz1430 Qz1429 Qz14d5 Qz14ef Qz151b Qz14f2 Qz14f1 Qz1514.
Import Qz14f0 Qz14ee Qz14e3 Qz1431.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

(* bal_idx_stor's twin of separated_builder_index: a ready instance at the global, apart from the
   protected block/transaction segments and the key buffer, and covered by the catalog segments. *)
Definition separated_storage_index {F}(s:state 64 F)bs pl rows n bo arr tx log region buf segments records zones:=
forall hp old fresh,heap_ptr_at s hp ->List.Forall2(represents_block_row s bs)(block_rows++[account_index_table])old ->
List.Forall2(represents_block_row s tx)tx_rows fresh ->instance_group s hp(plus_tx_record(withdrawal_block_regions bs pl rows n log bo arr region tx)tx)(old++fresh) ->
exists r,FLOOKUP(globals s)(builder_index_name true)=Some(ValWord(table_address r)) /\table_bytes r=60 /\w2n arr+128<=w2n(table_address r) /\
instance_ready s hp r /\apart_from(builder_protected_segments bs tx(old++fresh))r /\apart_from(fun b len=>b=buf /\len=64)r /\
catalog_separates_table segments records zones r.

Lemma separated_storage_index_same_frame {F}(s t:state 64 F)bs pl rows n bo arr tx log builder buf segments records zones:
state_frame t=state_frame s ->
separated_storage_index s bs pl rows n bo arr tx log builder buf segments records zones ->
separated_storage_index t bs pl rows n bo arr tx log builder buf segments records zones.
Proof.
intros Frame Index.
change(separated_storage_index(state_frame t)bs pl rows n bo arr tx log builder buf segments records zones).
rewrite Frame;exact Index.
Qed.
End Qz1926.

Module Qz1927.
Import Qzd62.
Import Qz9ff.
Import Qza15.
Import Qz60f Qzb33 Qz46 Qzb34 Qzb1e.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz7e Qz19d Qz191 Qz5f9 Qz2f5 Qz5da Qz5fa Qz5f8 Qz634 Qz630 Qz5f5 Qz3a5 Qz4b8 Qz1 Qz40a Qz5d9 Qz5db ProtectedGlobal Qz6b7 Qz5f6 Qz2f4.
Open Scope N_scope.

Import Parameters.
Import Qz99a Qz99b Qz99c Qz46c Qz5f2 Qz9b3 Qz8c Qz1a2 Qz7 Qz51 Qz7f Qz17.
Import Qz1a3 Qz516 Qz46b Qz9b4 Qz9bf Qz9c8 Qz4da Qz4d9 Qz4bf Qz4be Qz1d Qz19b Qz162 Qz4b Qz31f Qz316.
Import SourceSemantics.
Import Qz2ff Qz22 Qz43a Qz9cc Qz6b5 Qz6af Qz6b1 Qz6b0 Qz183 Qz655 Qz46 Qz431 Qz1d Qz973.
Import Qz9b5 Qz9c3 Qz681.
Local Opaque guestAst guest_table.
Import Qz9c4.
Import lemmas.
Import Qz437 Qzdb Qz1 Qz63 Qz7f Qz46 Qz9e6 Qz9e5.
Import Qz9ed Qz9e4 Qz46b Qz99b Qz9e2 Qz46c Qz792 Qza00 Qz384 Qz9a8 Qz431 Qz2ff Qz1a2 Qz194 Qz51.
Import Qza09 Qza0a Qza0b Qza02.
Import Qzb18 Qzb19.
Import Qzb35 Qzb1a.
Import Qzb36 Qzb37 Qzb51 Qzb93 Qzbd0 Qzb52 Qzb90 Qzb8f Qz7fa Qza14 Qz436.
Import Qzbd1 Qzbd4.
Import Qz31c Qzc6d Qzc76 Qzc77.
Import Qzc78 Qzca2 Qzca3 Qzc98 Qz2a0.
Import Qzca4 Qzcaa Qzca8 Qzcab Qz5ea Qz8c.
Import Qzcce Qzccf Qzc9a Qzc86 Qzc83 Qz248 Qz2c8 Qz511 Qz516 Qzc6c Qz5f Qz2f5.
Import Qzcd0 Qz1c7 Qza01.
Import Qzcd3 Qzcd2 Qz29d Qzcd6 Qzcdb.
Import Qzcdc Qzd24 Qzd25 Qzd26 Qzd27 Qzd28.
Import Qzd4a Qzd48 Qzd46 Qzd4b.
Import Qzd5c Qzd5d Qzce4 Qzce6 Qzce5 Qz50.
Import Qz9ec Qzc2f.
Import Qzd5e Qzc30 Qz9fd Qzced Qzcda Qzd5f Qzd54 Qzd57.
Import Qzc2d Qz889 Qzd60 Qz5c4.
Import Qz9f7 Qz66e Qz9fc Qz66d Qz67b.
Import alignment.
Import Qzd64 Qzd63 Qzd65 Qz993.
Import Qzd66 Qzd6a Qzd75 Qz6b3.
Import Qzd76.
Import Qz14a5 Qz14ee Qz1444 Qz14a4 Qz13e7.

Import Qz151c Qz14f1 Qz1430.
Import Qz151f Qz1926 Qz1654.


(* Storage twins of CatalogIndexPeerSet (bal_idx_stor in place of bal_idx_accts). *)
Theorem catalog_index_owned_set_origin_storage {F}(s t:state 64 F) bs pl rows n bo arr tx log builder (in_block:bool) row tab key value ret buf segments next records zones (external:word 64->N->Prop):
let owns:=plus_tx_record(withdrawal_block_regions bs pl rows n log bo arr builder tx)tx in
active_block_transaction_tables s bs pl rows n bo arr tx log builder ->List.In row (if in_block then block_rows++[account_index_table] else tx_rows) ->
gas_cell s (if in_block then bs else tx)(record_offset row)=Word tab ->mapped s ->has_word s(strlit "t")tab ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->
w2n key+record_key_size row<=dimword 64 ->
(forall hp old fresh,List.Forall2(represents_block_row s bs)(block_rows++[account_index_table])old ->
List.Forall2(represents_block_row s tx)tx_rows fresh ->instance_group s hp owns(old++fresh) ->
forall a,query_words key(record_key_size row)a ->exists b len,(owns b len \/external b len \/exists q,List.In q(old++fresh) /\table_address q<>tab /\instance_segments q b len) /\contained_word b len a) ->
(forall hp,heap_ptr_at s hp ->forall b len,external b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n hp) ->
(forall hp old fresh,heap_ptr_at s hp ->List.Forall2(represents_block_row s bs)(block_rows++[account_index_table])old ->
List.Forall2(represents_block_row s tx)tx_rows fresh ->instance_group s hp owns(old++fresh) ->
forall item,List.In item(old++fresh) ->apart_from external item) ->
separated_storage_index s bs pl rows n bo arr tx log builder buf segments records zones ->
(forall b len,segments b len ->next b len) ->
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
separated_storage_index t bs pl rows n bo arr tx log builder buf next records zones /\
(exists hp top r,heap_ptr_at s hp /\heap_ptr_at t top /\
FLOOKUP(globals s)(builder_index_name true)=Some(ValWord(table_address r)) /\
FLOOKUP(globals t)(builder_index_name true)=FLOOKUP(globals s)(builder_index_name true) /\
instance_ready s hp r /\instance_ready t top r).
Proof.
intros owns G Member Slot M T K V Fit Query BoundsExternal ApartExternal Index Ext Run.
destruct G as(hp & old & fresh & H & Al & Limit & BsFit & TxFit & Bs & Ts & B & Y & ND & Gr & Bounds).
destruct(Index hp old fresh H B Y Gr)as(r & Name & Width & Order & Ready & Apart & Scratch & SeparatedRanges).
set(extra:=fun b len=>instance_segments r b len \/external b len).
assert(Extra:forall h,heap_ptr_at s h ->forall b len,extra b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n h).
{ intros h P b len [Segment|Other];[|exact(BoundsExternal h P b len Other)].
unfold heap_ptr_at in P;rewrite H in P;injection P as <-.
destruct Ready as(L & _ & Wide & Content);exact(table_contents_segments s hp _ _ _ _ Content L Wide b len Segment). }
assert(Sep:forall h xs ys,heap_ptr_at s h ->List.Forall2(represents_block_row s bs)(block_rows++[account_index_table])xs ->
List.Forall2(represents_block_row s tx)tx_rows ys ->instance_group s h owns(xs++ys) ->
forall item,List.In item(xs++ys) ->apart_from extra item).
{ intros h xs ys P B' Y' Gr' item In b len c k [Segment|Other] Field.
2:{ exact(ApartExternal h xs ys P B' Y' Gr' item In b len c k Other Field). }
destruct(record_groups_agree s hp h bs tx _ _ old fresh xs ys _ _ B Y Gr B' Y' Gr')as(<- & <-).
pose proof(Apart c k b len (or_intror(or_intror(ex_intro _ item(conj In Field)))) Segment)as Separate'.
unfold segment_apart in *;tauto. }
assert(Orig:active_block_transaction_tables s bs pl rows n bo arr tx log builder)by(exists hp,old,fresh;tauto).
assert(QueryWithIndex:forall h xs ys,List.Forall2(represents_block_row s bs)(block_rows++[account_index_table])xs ->
List.Forall2(represents_block_row s tx)tx_rows ys ->instance_group s h owns(xs++ys) ->
forall a,query_words key(record_key_size row)a ->exists b len,(owns b len \/extra b len \/
exists q,List.In q(xs++ys) /\table_address q<>tab /\instance_segments q b len) /\contained_word b len a).
{ intros h xs ys X Z All a Q;destruct(Query h xs ys X Z All a Q)as(b & len & R & W).
exists b,len;split;[unfold extra;tauto|exact W]. }
destruct(framed_owned_record_set_origin s t bs pl rows n bo arr tx log builder in_block row tab key value ret extra
Orig Member Slot M T K V Fit QueryWithIndex Extra Sep Run)as(top & os & fs & P & Align & Hi & Bo & Tf & Full & Grow & Keep & _).
assert(SameName:FLOOKUP(globals t)(builder_index_name true)=FLOOKUP(globals s)(builder_index_name true))
by(exact(run_keeps_key _ _ (proj1 storage_allocation_keeps_index) (function_body guestFn_htab_set,s)(proj1 M) eq_refl _ _ Run)).
assert(ReadyAtExit:instance_ready t top r).
{ pose proof Ready as(L & W & Wide & Content);split;[exact L|split;[exact W|split;[exact Wide|]]].
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Endian & _).
apply(table_contents_frame s t hp top _ _ _ (table_lanes r) _ Content (Grow hp H) W eq_refl Dom Endian).
intros b len x Seg Cell;exact(Keep b len x (or_intror(or_introl Seg)) Cell). }
split;[|exists hp,top,r;exact(conj H(conj P(conj Name(conj SameName(conj Ready ReadyAtExit)))))].
intros h xs ys P' B' T' Gr';unfold heap_ptr_at in P';rewrite P in P';injection P' as <-.
destruct(record_groups_agree t top top bs tx _ _ os fs xs ys _ _ Bo Tf Full B' T' Gr')as(<- & <-).
exists r;split.
- now rewrite SameName.
- split;[exact Width|split;[exact Order|split]].
+ exact ReadyAtExit.
+ split;[|split;[exact Scratch|]].
* intros b len c k Own Seg;destruct Own as[Pfx|[Tx|(q & In & Sq)]].
-- exact(Apart b len c k (or_introl Pfx) Seg).
-- exact(Apart b len c k (or_intror(or_introl Tx)) Seg).
-- destruct(proj2(proj1 Full q In)c k b len (or_intror(or_introl Seg)) Sq);unfold segment_apart;auto.
* intros b len Piece;destruct(SeparatedRanges b len Piece)as((p & size & Owned & L & U) & Away).
split;[exists p,size;auto|exact Away].
Qed.
End Qz1927.

Module Qz1928.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Qz1435 Qzd65 Qz9fd Qzc2d Qz9f7 Qz67b Qz183 Qz162 Qz46 Qzd64 Qzd63 Qz889 Qzc30 Qz6b3 Qzd66 Qz6b0 Qz6b5 Qzd76 Qzd6a Qzdb Qz17 Qz1d Qz7e Qz19d Qz1a3 Qz50 Qz2ff Qz1 Qz4b Qz3 Qz5 Qz2f5 Qz942 Qz992.
Import Qz149f.
Open Scope N_scope.
Local Abbreviation union_body := (function_body guestFn_htab_union_into).
Import alignment.
Import Qzde7 Qzd60.
Import Qz1436 Qz13e2 ProtectedGlobal Qz70 Qz1499 Qz143f Qz39b.
Import Qz14a5 Qz150d Qz13e7.
Import Qzdf9 Qz9ec Qz9f2 Qza4 Qze6f.
Import Qz151c Qz50.
Import Qz151d Qz1926 Qz1654.


(* Storage twins of CatalogIndexStorageKey (bal_idx_stor in place of bal_idx_accts). *)
Theorem separated_storage_key_index_frame_storage {F}(s t:state 64 F)bs pl rows n bo arr tx log builder keybuf segments records zones:
let buf:=block_key_address bs in
w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->w2n buf+64<=w2n arr+128 ->
active_block_transaction_tables s bs pl rows n bo arr tx log builder ->
separated_storage_index s bs pl rows n bo arr tx log builder keybuf segments records zones ->
globals t=globals s ->memaddrs t=memaddrs s ->be t=be s ->unchanged_around_bytes s t(w2n buf)52 ->
separated_storage_index t bs pl rows n bo arr tx log builder keybuf segments records zones.
Proof.
intros buf Low Hi Early Group Index Globals D Byte Around.
destruct Group as(hp & old & fresh & H & A & Max & BL & TL & _ & _ & B & T & _ & Gr & Bounds).
destruct(Index hp old fresh H B T Gr)as(r & Name & Width & Order & Ready & Apart & Scratch & Catalog).
pose proof(Qzdf9.active_key_region bs pl rows n bo arr tx log builder)as Region.
intros h xs ys Ph B' T' Gr';unfold heap_ptr_at in Ph;rewrite Globals,H in Ph;injection Ph as <-.
assert(Keep:forall x,active_record_cells bs tx(old++fresh)x ->memory t x=memory s x).
{ intros a [Bound|[Bound|(q & b & len & R & Seg & Cell)]];apply Around.
- unfold contained_word in Bound;lia.
- unfold contained_word in Bound;lia.
- pose proof(proj2(proj1 Gr q R) _ _ _ _ Region Seg);unfold segment_apart,buf in *;unfold contained_word in Cell;lia. }
destruct(sparse_frame_row_lists s t bs tx hp hp _ old fresh xs ys ltac:(lia) TL (N.le_refl _) B T Gr D Byte Keep B' T' Gr')as(<- & <-).
exists r;split;[now rewrite Globals|split;[exact Width|split;[exact Order|split;[|exact(conj Apart(conj Scratch Catalog))]]]].
pose proof Ready as(L & W & Wide & Content);split;[exact L|split;[exact W|split;[exact Wide|]]].
refine(table_contents_frame s t hp hp _ _ _ (table_lanes r) _ Content (N.le_refl _) W eq_refl D Byte _).
intros b len x Seg Cell;apply Around;pose proof(instance_span s hp r b len Ready Seg);unfold contained_word in Cell;right;lia.
Qed.
End Qz1928.

Module Qz1929.
Import Qzd62.
Import Qz9ff.
Import Qza15.
Import Qz60f Qzb33 Qz46 Qzb34 Qzb1e.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz7e Qz19d Qz191 Qz5f9 Qz2f5 Qz5da Qz5fa Qz5f8 Qz634 Qz630 Qz5f5 Qz3a5 Qz4b8 Qz1 Qz40a Qz5d9 Qz5db ProtectedGlobal Qz6b7 Qz5f6 Qz2f4.
Open Scope N_scope.

Import Parameters.
Import Qz99a Qz99b Qz99c Qz46c Qz5f2 Qz9b3 Qz8c Qz1a2 Qz7 Qz51 Qz7f Qz17.
Import Qz1a3 Qz516 Qz46b Qz9b4 Qz9bf Qz9c8 Qz4da Qz4d9 Qz4bf Qz4be Qz1d Qz19b Qz162 Qz4b Qz31f Qz316.
Import SourceSemantics.
Import Qz2ff Qz22 Qz43a Qz9cc Qz6b5 Qz6af Qz6b1 Qz6b0 Qz183 Qz655 Qz46 Qz431 Qz1d Qz973.
Import Qz9b5 Qz9c3 Qz681.
Local Opaque guestAst guest_table.
Import Qz9c4.
Import lemmas.
Import Qz437 Qzdb Qz1 Qz63 Qz7f Qz46 Qz9e6 Qz9e5.
Import Qz9ed Qz9e4 Qz46b Qz99b Qz9e2 Qz46c Qz792 Qza00 Qz384 Qz9a8 Qz431 Qz2ff Qz1a2 Qz194 Qz51.
Import Qza09 Qza0a Qza0b Qza02.
Import Qzb18 Qzb19.
Import Qzb35 Qzb1a.
Import Qzb36 Qzb37 Qzb51 Qzb93 Qzbd0 Qzb52 Qzb90 Qzb8f Qz7fa Qza14 Qz436.
Import Qzbd1 Qzbd4.
Import Qz31c Qzc6d Qzc76 Qzc77.
Import Qzc78 Qzca2 Qzca3 Qzc98 Qz2a0.
Import Qzca4 Qzcaa Qzca8 Qzcab Qz5ea Qz8c.
Import Qzcce Qzccf Qzc9a Qzc86 Qzc83 Qz248 Qz2c8 Qz511 Qz516 Qzc6c Qz5f Qz2f5.
Import Qzcd0 Qz1c7 Qza01.
Import Qzcd3 Qzcd2 Qz29d Qzcd6 Qzcdb.
Import Qzcdc Qzd24 Qzd25 Qzd26 Qzd27 Qzd28.
Import Qzd4a Qzd48 Qzd46 Qzd4b.
Import Qzd5c Qzd5d Qzce4 Qzce6 Qzce5 Qz50.
Import Qz9ec Qzc2f.
Import Qzd5e Qzc30 Qz9fd Qzced Qzcda Qzd5f Qzd54 Qzd57.
Import Qzc2d Qz889 Qzd60 Qz5c4.
Import Qz9f7 Qz66e Qz9fc Qz66d Qz67b.
Import alignment.
Import Qzd64 Qzd63 Qzd65 Qz993.
Import Qzd66 Qzd6a Qzd75 Qz6b3.
Import Qzd82.
Import Qzde6 Qz43d Qz31f Qz31a Qz319 Qz1ad Qzc77 Qzd0d Qzd19 Qz9e3 Qz9b7 Qzd18.
Import alignment.
Import Qz14a5 Qz1444 Qz13e7 Qz1441.
Import Qz151c.
Import Qz1545 Qz1926 Qz1654 Qz1544.

Example witness_preserves_storage_index:forallb(Qz2f5.entry_ok (builder_index_name true) ws_member)(functions guestAst)=true /\keeps_key (builder_index_name true) ws_member after_block_read=true.
Proof. vm_compute;split;reflexivity. Qed.

(* Storage twins of CatalogIndexWitness (bal_idx_stor in place of bal_idx_accts). *)
Lemma separated_index_older_frame_storage {F}(en last:state 64 F)bs pl rows n bo arr tx log builder hp next buf segments records zones:
active_block_transaction_tables en bs pl rows n bo arr tx log builder ->heap_ptr_at en hp ->
heap_ptr_at last next ->aligned 3 next ->w2n hp<=w2n next<=w2n heap_limit ->
FLOOKUP(globals last)(strlit "bs")=FLOOKUP(globals en)(strlit "bs") ->
FLOOKUP(globals last)(strlit "ts")=FLOOKUP(globals en)(strlit "ts") ->
memaddrs last=memaddrs en ->be last=be en ->
(forall x,w2n bs<=w2n x ->w2n x+8<=w2n hp ->memory last x=memory en x) ->
FLOOKUP(globals last)(builder_index_name true)=FLOOKUP(globals en)(builder_index_name true) ->
separated_storage_index en bs pl rows n bo arr tx log builder buf segments records zones ->
separated_storage_index last bs pl rows n bo arr tx log builder buf segments records zones.
Proof.
intros (h & old & fresh & Ptr & Al & Hi & BsFit & TxFit & Bs & Ts & Block & Tx & Unique & Gr & Bounds) Hp H Align Span G T Dom Byte Old Name Index.
unfold heap_ptr_at in Ptr;rewrite Hp in Ptr;injection Ptr as <-.
set(owns:=plus_tx_record(withdrawal_block_regions bs pl rows n log bo arr builder tx)tx).
assert(Bo:List.Forall2(represents_block_row last bs)(block_rows++[account_index_table])old).
{ apply(transfer_table_bindings en last bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x [L E];apply Old;lia]|exact Block].
intros r InR;apply in_app_or in InR as[I|[<-|[]]];[exact(planned_offsets _ _ block_rows_checked _ I)|reflexivity]. }
assert(Tf:List.Forall2(represents_block_row last tx)tx_rows fresh).
{ apply(transfer_table_bindings en last tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x [L E];apply Old;lia]|exact Tx].
intros r InR;unfold tx_rows in InR;cbn[List.In]in InR;repeat destruct InR as[<-|InR];try contradiction;reflexivity || (vm_compute;discriminate). }
assert(Full:instance_group last next owns(old++fresh)).
{ apply(group_data_frame en last hp next _ _ Gr (proj1 Span) Dom Byte).
intros r b len a R Sg [L E];destruct(proj1 Gr r R)as(Ready & Apart).
destruct(instance_span en hp r b len Ready Sg)as(Lo & End).
assert(ApartPrefix:segment_apart(n2w 88)(w2n bs+80-88)b len).
{ apply Apart;[left;unfold withdrawal_block_regions;right;right;right;right;right;auto|exact Sg]. }
unfold segment_apart in ApartPrefix;change(w2n(n2w 88:word 64))with 88 in ApartPrefix;destruct ApartPrefix;apply Old;try lia.
destruct Ready as(BaseR & _);unfold sourceBase in BaseR;lia. }
intros h xs ys P B' T' Gr';unfold heap_ptr_at in P;rewrite H in P;injection P as <-.
destruct(record_groups_agree last next next bs tx _ _ old fresh xs ys _ _ Bo Tf Full B' T' Gr')as(<- & <-).
destruct(Index hp old fresh Hp Block Tx Gr)as(r & Global & Width & Order & Ready & Apart & Scratch & Catalog).
exists r;split;[now rewrite Name|split;[exact Width|split;[exact Order|split;[|exact(conj Apart(conj Scratch Catalog))]]]].
pose proof Ready as(L & W & Wide & Content);split;[exact L|split;[exact W|split;[exact Wide|]]].
refine(table_contents_frame en last hp next _ _ _ (table_lanes r) _ Content (proj1 Span) W eq_refl Dom Byte _).
intros b len x Seg [Cell End];pose proof(instance_span en hp r b len Ready Seg).
pose proof(Apart (n2w 88)(w2n bs+80-88)b len (or_introl(conj eq_refl eq_refl)) Seg)as Away.
unfold segment_apart in Away;change(w2n(n2w 88:word 64))with 88 in Away;unfold sourceBase in L;apply Old;lia.
Qed.
End Qz1929.

Module Qz192a.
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
Import Parameters.

Import words alignment.
Import panSem.
Import alist.
Import panProps.
Import SourceSemantics.
Import HostMemory.
Import list.
Import finite_map alist.
Import Parameters SourceSemantics.
Import Base.
Import Qz5 Qz3 Qz1 Qz3c Qz63 Qz17 Qz51 Qz52 Qz3e Qz39b Qz4b Qz2f9.
Import Qz4c Qz46 Qz15d Qz3a7 Qz5f7 Qz70 Qz159 Qz4d Qz162 Qz7e Qz19d Qz1c8.
Import Qz634 Qz63a Qz5f5 Qz638 Qz60f Qz5f2 Qz1d Qz63c Qz63b Qz5f6 Qz1a3.
Import Qz63d Qz650 Qz651 Qz64b Qz5c5 Qz5c4 Qz161 Qz186 Qz17c Qz652 Qz654.
Import Qz653 Qz50 Qz655 Qz525 Qz5e0 Qz40a Qz5c6 Qz562 Qz656 Qz657 Qz356 Qz5d0.
Import Qz658 Qz52c Qz5ce Qz65e Qz65d Qz65f Qz664 Qz665 Qz67d.
Import Qz67b Qz67a Qz66d Qz67e Qzdb Qz15c Qz183 Qz67f Qz157 Qz538 Qz15a Qz53e.
Import Qz577 Qz59c Qz560 Qz54c Qz598 Qz535 Qz680 Qz98f Qz69b Qz679 Qz67c Qz990.
Import Qz69e Qz681 Qzcd7 Qz6b0.
Import Qz6b1 Qz889 Qz6af Qz3a8 Qz5f Qz5d1 Qz6b5 Qz2a0 Qz49 Qza6 Qzcd8.
Import Qzcd9 Qz2f5 Qz6ae Qzcda Qz5c3 Qzd5f Qz1436 Qz143f Qzd66 Qzc30 Qz9fd.
Import Qzc2d Qz9f7 Qz1227 Qzd6c Qz13e7 Qzd63 Qz1441 Qz9fa Qzd78 Qzd65 Qz14ed Qz1519.
Import Qz195 Qz15f Qz8c Qz885 Qza4 Qz60 Qz13da Qz131 Qz6f Qz1b Qz13db Qz154.
Import Qz31 Qz13de Qz13df Qz7f Qz172 Qz95b Qz10a8 Qz684 Qz13e1 Qzc2c Qz1a2 Qz13e2.
Import Qza8 Qz2b8 Qzef3 Qz13e3 Qz459 Qz2ff Qz13e4 Qz13e5 Qz47b Qz1457 Qz13e6.
Import Qz2f4 Qz431 Qz14a2 Qz31f Qz320 Qz14fd Qz1517 Qz65c Qz1518 Qz14a3 Qz145b Qz1458.
Import Qz1445 Qz1456 Qze1d Qz1453 Qz68d Qzdd5 Qz191 Qz145c Qz1446 Qzefd Qzf80 Qzcf7.
Import Qze58 Qze20 Qze55 Qze57 Qzdea ProtectedGlobal Qz94 Qz4a Qz72 Qz357.
Import Qz95 Qz105 Qz77 Qz358 Qz359 Qz38b Qz7a Qz30f Qz303 Qz78 Qz304 Qz1d9.
Import Qzc Qz7b Qz387 Qz249 Qzd7 Qze6 Qz3b6 Qz37f Qz386 Qz61.
Import Qz2 Qz3b7 Qze5 Qz3b8 Qz3b9 Qz123 Qz7 Qz29f Qz3bb Qz3ae Qz33d.
Import Qz64 Qzca Qz3bc Qz75 Qz3bd Qz3bf Qz3be Qz3c0 Qz3c1 Qz3c2 Qz3c3.
Import Qz3c4 Qz3c5 Qz3c6 Qz3c7 Qz3c8 Qz37e Qz2a5 Qz3c9 Qz3cc Qz9a Qz3ce Qz3cd.
Import Qz3cf Qz3d0 Qz342 Qz33c Qz3d1 Qz42a Qz42d Qz42e Qz42f Qz430 Qz3f7.
Import Qz427 Qz436 Qz435 Qz400 Qz434 Qz432 Qz43a Qz22 Qz437 Qz316 Qz317 Qz318.
Import Qz43b Qz31c Qz319 Qz31a Qz43c Qz43d Qz4cb Qz3a5 Qz2b7 Qz31b Qz31d Qz31e.
Import Qz19b Qz5d5 Qz5db Qz5d9 Qz5dc Qz5d6 Qz5dd Qz5f9 Qz5f8 Qz5fa Qz4b8 Qz630.
Import Qz631 Qz5f3 Qz632 Qz633 Qz349 Qz5da Qz1c7 Qz3d Qz5a Qz12 Qz10 Qzd8.
Import Qza18 Qz14f Qz10a5 Qz13dc Qz13dd Qzfe6 Qz141a Qz10a9 Qz141b Qzfe4 Qz141c Qz141d.
Import Qz141e Qz1421 Qz1422 Qz1425 Qz6c Qz71 Qz8b Qz5e Qz97 Qz67.
Import Qz43 Qz9b Qz89 Qz5c Qz3a Qz44 Qz9c Qz9d Qza0 Qz66 Qz65 Qza1.
Import Qza2 Qz58 Qz5b Qz1f Qza3 Qz7bb Qz659 Qz65a Qz65b Qz660 Qz4be Qz46c.
Import Qz685 Qz661 Qz686 Qz662 Qz687 Qz688 Qz153 Qz689 Qz5ed Qz586 Qz68a Qz15b.
Import Qz5a8 Qz68b Qz68c Qz196 Qz993 Qz649 Qz972 Qz973 Qz5c9 Qz5cd Qz5c7.
Import Qz163 Qz994 Qz974 Qz4d2 Qz9b6 Qz9b7 Qz9b8 Qz4d1 Qz9c3.
Import Qz9c4 Qz9ed Qz9ef Qz9f0 Qz9ee Qz66e Qz9f1 Qz9f2 Qz9f3 Qz9f5 Qz9f6 Qz4c1.
Import Qzefa Qz1444.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation setter:=(function_body guestFn_htab_set).

(* The live bal_idx_stor table: a ready instance at the global's address with 60-byte keys, apart
   from the protected regions and from the 64-byte key buffer. *)
Import Qz1654.
Definition placed_index_live {F}(ref:table_instance)(h0 buf:word 64)(owns:word 64->N->Prop)(s:state 64 F):=
exists hp ix,heap_ptr_at s hp /\aligned 3 hp /\w2n h0<=w2n hp<=w2n heap_limit /\
FLOOKUP(globals s)(builder_index_name true)=Some(ValWord(table_address ix)) /\table_bytes ix=60 /\instance_ready s hp ix /\apart_from(with_builder_buffer owns buf)ix /\table_address ix=table_address ref /\(ix=ref \/w2n h0<=w2n(array_keys(table_arrays_at ix))).
Lemma placed_index_frame {F} ref h0 buf owns (s t:state 64 F):
state_frame t=state_frame s ->placed_index_live ref h0 buf owns s ->placed_index_live ref h0 buf owns t.
Proof.
intros E (hp & ix & H & A & Rg & G & W & R & Sep & Addr & Orig).
exists hp,ix;split;[change(heap_ptr_at(state_frame t)hp);now rewrite E|split;[exact A|split;[exact Rg|]]].
split;[change(FLOOKUP(globals(state_frame t))(builder_index_name true)=Some(ValWord(table_address ix)));now rewrite E|split;[exact W|split;[change(instance_ready(state_frame t)hp ix);now rewrite E|auto]]].
Qed.
Section Alloc.
Context {F:Type}(initial:state 64 F)(root:prog 64)(start:state 64 F)(h0 buf:word 64)(owns:word 64->N->Prop).
Hypothesis M:mapped initial.
Hypothesis Base:base_addr initial=n2w sourceBase.
Hypothesis Root:reached Qz1d.entry_call initial root start.
Hypothesis Owned:forall b len,owns b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n h0.
Hypothesis Away:forall b len,owns b len ->segment_apart b len buf 64.
Hypothesis BufLow:88<=w2n buf.
Hypothesis BufHigh:w2n buf+64<=w2n h0.
Hypothesis BufAl:aligned 3 buf.
Hypothesis Low:sourceBase<=w2n h0.
Context(ref:table_instance).
Lemma placed_index_allocation:forall s t rv,reached root start (index_record_alloc true)s ->has_word s(strlit "kb")buf ->
placed_index_live ref h0 buf owns s ->evaluate(index_record_alloc true,s)=(Some(panSem.Return rv),t) ->
placed_index_live ref h0 buf owns t /\owns_kept owns s t.
Proof.
intros s t rv At K Live Run.
pose proof(reached_trans _ _ _ _ _ _ Root At)as RootA.
pose proof(path_mapped _ _ _ _ M RootA)as Ms;pose proof(proj1 Ms)as C.
destruct Live as(hp & r & H & A & (Lo & Max) & Name & Width & Ready & Apart & Addr & Prior).
destruct(builder_index_allocation_returned_setter true s t rv C Run)as(en & z & ret & Site & SetRun & End).
destruct(builder_fill_setter_source true s en C Site)as(tab & key & val & Table & T & Kk & V).
rewrite(proj2(reached_keeps_key _ _(proj1 storage_allocation_keeps_index)_ _ _ _ C(proj2 storage_allocation_keeps_index)Site)),Name in Table;injection Table as <-.
pose proof(builder_allocation_setter_key true s en buf C K Site)as Arg.
destruct(observed_output_floor table_set_entry_observer(index_record_alloc true)s en setter(w2n hp)
setter_floor_checked C ltac:(vm_compute;reflexivity)(ex_intro _ hp(conj H(conj(N.le_refl _)Max)))Site eq_refl)as(h & Ptr & Grow & Limit).
assert(SB:sourceBase<=w2n hp)by lia.
destruct(storage_setter_heap_range initial s en M Base RootA(ex_intro _ hp(conj H(conj SB(conj Max A))))Site)
as(h' & P & _ & _ & Al).
rewrite Ptr in P;injection P as <-.
assert(Live:instance_ready en h r).
{ destruct Ready as(L & W & Wide & Content);split;[exact L|split;[exact W|split;[exact Wide|]]].
refine(table_contents_frame s en hp h _ _ _(table_lanes r)_ Content Grow W eq_refl(reached_domain _ _ _ _ Site)(reached_byte_order _ _ _ _ Site)_).
intros b len a Seg Cell;destruct(table_contents_segments s hp _ _ _ _ Content L Wide b len Seg)as(_ & _ & B).
pose proof(Apart buf 64 b len(or_intror(conj eq_refl eq_refl))Seg)as Ap2.
apply(builder_allocation_setter_older_words true s en hp buf Ms H Max K ltac:(pose proof(w2n_lt h0);lia) Site a);unfold contained_word in Cell;unfold segment_apart in Ap2;lia. }
assert(Bounds:forall b len,with_builder_buffer owns buf b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n h).
{ intros b len[O|(-> & ->)];[specialize(Owned b len O)|];lia. }
destruct(returning_builder_index_set_bounded_width en z h r buf val ret owns(path_mapped _ _ _ _ Ms Site)Ptr Al Limit ltac:(lia)Live Apart
Bounds BufAl ltac:(pose proof(w2n_lt h0);lia) T Arg V SetRun)
as(top & arrays & Hp & Ag & Span & New & Away2 & Rel & Words).
assert(Glob:FLOOKUP(globals t)(builder_index_name true)=FLOOKUP(globals s)(builder_index_name true)).
{ exact(run_keeps_key _ _(proj1 storage_allocation_keeps_index)(index_record_alloc true,s)C(proj2 storage_allocation_keeps_index)_ _ Run). }
split.
- exists top,(replace_arrays r arrays);split;[change(heap_ptr_at(state_frame t)top);rewrite End;exact Hp|split;[exact Ag|split;[lia|]]].
split;[rewrite Glob;exact Name|split;[exact Width|split;[|split;[exact Away2|split;[exact Addr|destruct Rel as[Eq|GrowA];[now rewrite Eq|right;cbn;lia]]]]]].
change(instance_ready(state_frame t)top(replace_arrays r arrays));rewrite End;exact New.
- intros b len x O Cell;change(memory(state_frame t)x=memory s x);rewrite End.
change(memory z x=memory s x);rewrite(Words b len x(or_introl O)Cell).
pose proof(Away b len O)as Ap2;specialize(Owned b len O).
apply(builder_allocation_setter_older_words true s en hp buf Ms H Max K ltac:(pose proof(w2n_lt h0);lia) Site x);unfold contained_word in Cell;unfold segment_apart in Ap2;lia.
Qed.

End Alloc.
End Qz192a.

Module Qz192b.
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
Import Parameters.

Import words alignment.
Import panSem.
Import alist.
Import panProps.
Import SourceSemantics.
Import HostMemory.
Import list.
Import finite_map alist.
Import Parameters SourceSemantics.
Import Base.
Import Qz5 Qz3 Qz1 Qz3c Qz63 Qz17 Qz51 Qz52 Qz3e Qz39b Qz4b Qz2f9.
Import Qz4c Qz46 Qz15d Qz3a7 Qz5f7 Qz70 Qz159 Qz4d Qz162 Qz7e Qz19d Qz1c8.
Import Qz634 Qz63a Qz5f5 Qz638 Qz60f Qz5f2 Qz1d Qz63c Qz63b Qz5f6 Qz1a3.
Import Qz63d Qz650 Qz651 Qz64b Qz5c5 Qz5c4 Qz161 Qz186 Qz17c Qz652 Qz654.
Import Qz653 Qz50 Qz655 Qz525 Qz5e0 Qz40a Qz5c6 Qz562 Qz656 Qz657 Qz356 Qz5d0.
Import Qz658 Qz52c Qz5ce Qz65e Qz65d Qz65f Qz664 Qz665 Qz67d.
Import Qz67b Qz67a Qz66d Qz67e Qzdb Qz15c Qz183 Qz67f Qz157 Qz538 Qz15a Qz53e.
Import Qz577 Qz59c Qz560 Qz54c Qz598 Qz535 Qz680 Qz98f Qz69b Qz679 Qz67c Qz990.
Import Qz69e Qz681 Qzcd7 Qz6b0.
Import Qz6b1 Qz889 Qz6af Qz3a8 Qz5f Qz5d1 Qz6b5 Qz2a0 Qz49 Qza6 Qzcd8.
Import Qzcd9 Qz2f5 Qz6ae Qzcda Qz5c3 Qzd5f Qz1436 Qz143f Qzd66 Qzc30 Qz9fd.
Import Qzc2d Qz9f7 Qz1227 Qzd6c Qz13e7 Qzd63 Qz1441 Qz9fa Qzd78 Qzd65 Qz14ed Qz1519.
Import Qz195 Qz15f Qz8c Qz885 Qza4 Qz60 Qz13da Qz131 Qz6f Qz1b Qz13db Qz154.
Import Qz31 Qz13de Qz13df Qz7f Qz172 Qz95b Qz10a8 Qz684 Qz13e1 Qzc2c Qz1a2 Qz13e2.
Import Qza8 Qz2b8 Qzef3 Qz13e3 Qz459 Qz2ff Qz13e4 Qz13e5 Qz47b Qz1457 Qz13e6.
Import Qz2f4 Qz431 Qz14a2 Qz31f Qz320 Qz14fd Qz1517 Qz65c Qz1518 Qz14a3 Qz145b Qz1458.
Import Qz1445 Qz1456 Qze1d Qz1453 Qz68d Qzdd5 Qz191 Qz145c Qz1446 Qzefd Qzf80 Qzcf7.
Import Qze58 Qze20 Qze55 Qze57 Qzdea ProtectedGlobal Qz94 Qz4a Qz72 Qz357.
Import Qz95 Qz105 Qz77 Qz358 Qz359 Qz38b Qz7a Qz30f Qz303 Qz78 Qz304 Qz1d9.
Import Qzc Qz7b Qz387 Qz249 Qzd7 Qze6 Qz3b6 Qz37f Qz386 Qz61.
Import Qz2 Qz3b7 Qze5 Qz3b8 Qz3b9 Qz123 Qz7 Qz29f Qz3bb Qz3ae Qz33d.
Import Qz64 Qzca Qz3bc Qz75 Qz3bd Qz3bf Qz3be Qz3c0 Qz3c1 Qz3c2 Qz3c3.
Import Qz3c4 Qz3c5 Qz3c6 Qz3c7 Qz3c8 Qz37e Qz2a5 Qz3c9 Qz3cc Qz9a Qz3ce Qz3cd.
Import Qz3cf Qz3d0 Qz342 Qz33c Qz3d1 Qz42a Qz42d Qz42e Qz42f Qz430 Qz3f7.
Import Qz427 Qz436 Qz435 Qz400 Qz434 Qz432 Qz43a Qz22 Qz437 Qz316 Qz317 Qz318.
Import Qz43b Qz31c Qz319 Qz31a Qz43c Qz43d Qz4cb Qz3a5 Qz2b7 Qz31b Qz31d Qz31e.
Import Qz19b Qz5d5 Qz5db Qz5d9 Qz5dc Qz5d6 Qz5dd Qz5f9 Qz5f8 Qz5fa Qz4b8 Qz630.
Import Qz631 Qz5f3 Qz632 Qz633 Qz349 Qz5da Qz1c7 Qz3d Qz5a Qz12 Qz10 Qzd8.
Import Qza18 Qz14f Qz10a5 Qz13dc Qz13dd Qzfe6 Qz141a Qz10a9 Qz141b Qzfe4 Qz141c Qz141d.
Import Qz141e Qz1421 Qz1422 Qz1425 Qz6c Qz71 Qz8b Qz5e Qz97 Qz67.
Import Qz43 Qz9b Qz89 Qz5c Qz3a Qz44 Qz9c Qz9d Qza0 Qz66 Qz65 Qza1.
Import Qza2 Qz58 Qz5b Qz1f Qza3 Qz7bb Qz659 Qz65a Qz65b Qz660 Qz4be Qz46c.
Import Qz685 Qz661 Qz686 Qz662 Qz687 Qz688 Qz153 Qz689 Qz5ed Qz586 Qz68a Qz15b.
Import Qz5a8 Qz68b Qz68c Qz196 Qz993 Qz649 Qz972 Qz973 Qz5c9 Qz5cd Qz5c7.
Import Qz163 Qz994 Qz974 Qz4d2 Qz9b6 Qz9b7 Qz9b8 Qz4d1 Qz9c3.
Import Qz9c4 Qz9ed Qz9ef Qz9f0 Qz9ee Qz66e Qz9f1 Qz9f2 Qz9f3 Qz9f5 Qz9f6 Qz4c1.
Import Qzefa Qz1444.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation setter:=(function_body guestFn_htab_set).

Import Qz1654.
Import Qz192a.
Import Qzdea Qz9f7 Qz186 Qz162.

(* companion predicate on the two concrete builder indices: mutually apart *)
Definition index_pair_apart(ai si:table_instance):=apart_from(instance_segments ai)si /\apart_from(instance_segments si)ai.




Lemma ready_below {F}(s:state 64 F)hp r:instance_ready s hp r ->forall c k,instance_segments r c k ->w2n c+k<=w2n hp.
Proof. intros(B & _ & Wide & C)c k S;destruct(table_contents_segments s hp _ _ _ _ C B Wide c k S)as(_ & _ & Hi);exact Hi. Qed.

(* each segment of a ready table is its header or starts at or above its keys array *)
Lemma ready_arrays_above {F}(s:state 64 F)hp r:
instance_ready s hp r ->forall c k,instance_segments r c k ->
(c=table_address r /\k=88) \/w2n(array_keys(table_arrays_at r))<=w2n c.
Proof.
intros(_ & _ & _ & C);destruct C as(_ & _ & _ & _ & _ & Shape).
assert(Lay:exists pos cap',insertion_table_layout s(table_address r)(array_keys(table_arrays_at r))(array_nodes(table_arrays_at r))
(array_order(table_arrays_at r))pos(table_bytes r)(table_stride r)cap' /\cap'=array_capacity(table_arrays_at r)).
{ destruct Shape as[(Lay & _ & _)|(pos & next & ((Lay & _) & _) & _)];[exists(n2w 0)|exists pos];eexists;split;[exact Lay|reflexivity|exact Lay|reflexivity]. }
destruct Lay as(pos & cap' & ((Hd & NE & OE) & K88 & KN & _) & ->).
intros c k S;destruct S as[(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]];[left;auto|right;lia|right;lia|right;lia].
Qed.

(* relocation of one index above an entry heap h0, the other ready below h0, keeps the pair apart *)



Import Qz681 Qz17c Qz5bb Qz5c5 Qz183.

Lemma slot_value_eq {F}(s:state 64 F)tab off v v':leaf_table_slot s tab off v ->leaf_table_slot s tab off v' ->v=v'.
Proof. intros(_ & A)(_ & B);rewrite A in B;injection B as ->;reflexivity. Qed.

Lemma small_n2w_inj(x y:N):x<dimword 64 ->y<dimword 64 ->(n2w x:word 64)=n2w y ->x=y.
Proof. intros Hx Hy E;apply(f_equal w2n)in E;rewrite !w2n_n2w,!N.mod_small in E by assumption;exact E. Qed.

(* a ready instance at an empty owned table's address lies inside [tab, stop) *)
Lemma owned_table_span {F}(s:state 64 F)stop tab size stride segs hp r:
empty_owned_table s stop tab size stride segs ->instance_ready s hp r ->table_address r=tab ->
forall c k,instance_segments r c k ->w2n tab<=w2n c /\w2n c+k<=w2n stop.
Proof.
intros(ks & ns & ord & half & L & Hd & _ & _ & _ & _ & _ & End & _)(B & W & Wide & C)Addr.
destruct C as(_ & _ & _ & _ & EndR & Shape).
assert(LH:exists pos next,insertion_table_layout s(table_address r)(array_keys(table_arrays_at r))(array_nodes(table_arrays_at r))
(array_order(table_arrays_at r))pos(table_bytes r)(table_stride r)(array_capacity(table_arrays_at r)) /\
node_header s(table_address r)(n2w 0)next(array_capacity(table_arrays_at r))(table_stride r)).
{ destruct Shape as[(Lay & Hr & _)|(pos & next & ((Lay & Hr) & _) & _)];[exists(n2w 0),(n2w 1)|exists pos,next];exact(conj Lay Hr). }
destruct LH as(pos & next & Lr & Hr).
rewrite Addr in Lr,Hr.
pose proof L as((H88 & NO & OL) & K88 & KN & _ & _ & _ & S8 & S32 & S40 & _ & S48).
pose proof Lr as((H88' & NO' & OL') & K88' & KN' & _ & _ & _ & S8' & S32' & S40' & _ & S48').
pose proof(slot_value_eq s tab 32 _ _ S32 S32')as Ek.
pose proof(slot_value_eq s tab 40 _ _ S40 S40')as En.
pose proof(slot_value_eq s tab 48 _ _ S48 S48')as Eo.
destruct(Hd 80(n2w(2*half))(or_intror(or_intror(or_introl eq_refl))))as(_ & C80).
destruct(Hr 80(n2w(array_capacity(table_arrays_at r)))(or_intror(or_intror(or_introl eq_refl))))as(_ & C80').
rewrite C80 in C80';injection C80' as Ec0.
pose proof(w2n_lt heap_limit);pose proof(w2n_lt stop).
assert(Ec:2*half=array_capacity(table_arrays_at r)).
{ change((2*half)mod dimword 64=array_capacity(table_arrays_at r)mod dimword 64)in Ec0.
rewrite !N.mod_small in Ec0 by lia;exact Ec0. }
pose proof(slot_value_eq s tab 8 _ _ S8 S8')as Es0.
pose proof(w2n_lt ns);pose proof(w2n_lt(array_nodes(table_arrays_at r))).
assert(Sb1:stride<=w2n ns)by nia.
assert(Sb2:table_stride r<=w2n(array_nodes(table_arrays_at r)))by nia.
assert(Es:stride=table_stride r)by(apply small_n2w_inj;[lia|lia|exact Es0]).
intros c k S;destruct S as[(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]];rewrite ?Addr,<-?Ek,<-?En,<-?Eo,<-?Ec,<-?Es;lia.
Qed.

Import Qzcda Qz13e7.
Example index_names:builder_index_name false=strlit "bal_idx_accts" /\builder_index_name true=strlit "bal_idx_stor".
Proof. vm_compute;split;reflexivity. Qed.

(* base: at bal_init the account index and the storage index are allocated in consecutive intervals *)
Theorem init_pair_apart {F}(s:state 64 F)lo buf ai si ha hs:
initialized_builder_tables s lo buf builder_rows ->
FLOOKUP(globals s)(builder_index_name false)=Some(ValWord(table_address ai)) ->instance_ready s ha ai ->
FLOOKUP(globals s)(builder_index_name true)=Some(ValWord(table_address si)) ->instance_ready s hs si ->
index_pair_apart ai si.
Proof.
intros Init Ga Ra Gs Rs.
destruct index_names as(Na & Ns);rewrite Na in Ga;rewrite Ns in Gs.
cbn[initialized_builder_tables builder_rows builder_name builder_size builder_stride]in Init.
destruct Init as(stop1 & _ & _ & _ & stop2 & G2 & _ & E2 & stop3 & G3 & _ & E3 & _).
rewrite G2 in Ga;injection Ga as Aa.
rewrite G3 in Gs;injection Gs as As.
pose proof(owned_table_span s stop2 _ _ _ _ ha ai E2 Ra(eq_sym Aa))as SpA.
pose proof(owned_table_span s stop3 _ _ _ _ hs si E3 Rs(eq_sym As))as SpS.
split.
- intros b n c k Sb Sc;destruct(SpA b n Sb)as(_ & HiA);destruct(SpS c k Sc)as(LoS & _);unfold segment_apart;lia.
- intros b n c k Sb Sc;destruct(SpS b n Sb)as(LoS & _);destruct(SpA c k Sc)as(_ & HiA);unfold segment_apart;lia.
Qed.
End Qz192b.

Module Qz192c.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Qzd62.
Import Qz1435 Qzd65 Qz9fd Qzc2d Qz9f7 Qz67b Qz183 Qz162 Qz46 Qzd64 Qzd63 Qz889 Qzc30 Qz6b3 Qzd66 Qz6b0 Qz6b5 Qzd76 Qzd6a Qzdb Qz17 Qz1d Qz7e Qz19d Qz1a3 Qz50 Qz2ff Qz1 Qz4b Qz3 Qz5 Qz2f5 Qz942 Qz992.
Open Scope N_scope.
Local Abbreviation union_body := (function_body guestFn_htab_union_into).
Import alignment.
Import Qzde7 Qzd60.
Import Parameters.
Import Qz1436 Qz143f Qz1467 Qz5f7 Qz1490 Qz149c Qz39b Qz316 Qz5dd Qz2f5 Qz1ad Qz43d Qz31f Qz319 Qzc77 Qz31a Qz5f Qz1d Qz31c Qz436 Qz78e Qz5f6 Qzcef Qzb06 Qz2f4 Qz99a Qz5f9 Qz1460 Qz149d Qz51.
Import Qz149e Qz13e6 Qz13e7 Qz1458 Qz1499 Qz1440 Qz1227 Qzd6c Qz1457 Qz13e3.
Local Abbreviation setter:=(function_body guestFn_htab_set).
Import Qz1441 Qz14a0 Qz63d Qz634.
Import Qz14a1 Qz14a3 Qzdea Qzd78 Qzdf8 Qz1c8 Qz67b Qz2f5.
Import Qz14a4 Qz1517 Qz1518 Qz1519 Qzd5f Qz43b Qz5d5 Qz654.
Import Qz151a Qz14a5 Qz150d.
Import Qz14e8 Qz14e7 Qz14be Qz1430 Qz1429 Qz14d5 Qz14ef Qz151b Qz14f2 Qz14f1 Qz1514.
Import Qz14f0.
Import Qz151c Qz1926 Qz1654.
Import Qz192b Qz1656 Qzefa Qz1444 Qzcda Qz13e7.

(* Mutual apartness of the two builder indices, stated on the live globals. Ready instances are
   determined by their address, so this pins the pair at every heap pointer. *)
Definition builder_indices_apart {F}(s:state 64 F):=
forall ai si ha hs,FLOOKUP(globals s)(builder_index_name false)=Some(ValWord(table_address ai)) ->instance_ready s ha ai ->
FLOOKUP(globals s)(builder_index_name true)=Some(ValWord(table_address si)) ->instance_ready s hs si ->index_pair_apart ai si.

Lemma init_indices_apart {F}(s:state 64 F)lo buf:
initialized_builder_tables s lo buf builder_rows ->builder_indices_apart s.
Proof. intros Init ai si ha hs;exact(init_pair_apart s lo buf ai si ha hs Init). Qed.






(* An index allocation keeps a ready peer table that is apart from the allocated index and from
   the key buffer. *)



(* The account index allocation keeps the storage index separated and the pair apart. *)



(* The storage index allocation keeps the account index separated and the pair apart. *)
End Qz192c.

Module Qz192d.
Import Qzd62.
Import Qz9ff.
Import Qza15.
Import Qz60f Qzb33 Qz46 Qzb34 Qzb1e.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz7e Qz19d Qz191 Qz5f9 Qz2f5 Qz5da Qz5fa Qz5f8 Qz634 Qz630 Qz5f5 Qz3a5 Qz4b8 Qz1 Qz40a Qz5d9 Qz5db ProtectedGlobal Qz6b7 Qz5f6 Qz2f4.
Open Scope N_scope.

Import Parameters.
Import Qz99a Qz99b Qz99c Qz46c Qz5f2 Qz9b3 Qz8c Qz1a2 Qz7 Qz51 Qz7f Qz17.
Import Qz1a3 Qz516 Qz46b Qz9b4 Qz9bf Qz9c8 Qz4da Qz4d9 Qz4bf Qz4be Qz1d Qz19b Qz162 Qz4b Qz31f Qz316.
Import SourceSemantics.
Import Qz2ff Qz22 Qz43a Qz9cc Qz6b5 Qz6af Qz6b1 Qz6b0 Qz183 Qz655 Qz46 Qz431 Qz1d Qz973.
Import Qz9b5 Qz9c3 Qz681.
Local Opaque guestAst guest_table.
Import Qz9c4.
Import lemmas.
Import Qz437 Qzdb Qz1 Qz63 Qz7f Qz46 Qz9e6 Qz9e5.
Import Qz9ed Qz9e4 Qz46b Qz99b Qz9e2 Qz46c Qz792 Qza00 Qz384 Qz9a8 Qz431 Qz2ff Qz1a2 Qz194 Qz51.
Import Qza09 Qza0a Qza0b Qza02.
Import Qzb18 Qzb19.
Import Qzb35 Qzb1a.
Import Qzb36 Qzb37 Qzb51 Qzb93 Qzbd0 Qzb52 Qzb90 Qzb8f Qz7fa Qza14 Qz436.
Import Qzbd1 Qzbd4.
Import Qz31c Qzc6d Qzc76 Qzc77.
Import Qzc78 Qzca2 Qzca3 Qzc98 Qz2a0.
Import Qzca4 Qzcaa Qzca8 Qzcab Qz5ea Qz8c.
Import Qzcce Qzccf Qzc9a Qzc86 Qzc83 Qz248 Qz2c8 Qz511 Qz516 Qzc6c Qz5f Qz2f5.
Import Qzcd0 Qz1c7 Qza01.
Import Qzcd3 Qzcd2 Qz29d Qzcd6 Qzcdb.
Import Qzcdc Qzd24 Qzd25 Qzd26 Qzd27 Qzd28.
Import Qzd4a Qzd48 Qzd46 Qzd4b.
Import Qzd5c Qzd5d Qzce4 Qzce6 Qzce5 Qz50.
Import Qz9ec Qzc2f.
Import Qzd5e Qzc30 Qz9fd Qzced Qzcda Qzd5f Qzd54 Qzd57.
Import Qzc2d Qz889 Qzd60 Qz5c4.
Import Qz9f7 Qz66e Qz9fc Qz66d Qz67b.
Import alignment.
Import Qzd64 Qzd63 Qzd65 Qz993.
Import Qzd66 Qzd6a Qzd75 Qz6b3.
Import Qzd76.
Import Qz14a5 Qz14ee Qz1444 Qz14a4 Qz13e7.

Import Qz151c Qz14f1 Qz1430.


Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Qzd62.
Import Qz1435 Qzd65 Qz9fd Qzc2d Qz9f7 Qz67b Qz183 Qz162 Qz46 Qzd64 Qzd63 Qz889 Qzc30 Qz6b3 Qzd66 Qz6b0 Qz6b5 Qzd76 Qzd6a Qzdb Qz17 Qz1d Qz7e Qz19d Qz1a3 Qz50 Qz2ff Qz1 Qz4b Qz3 Qz5 Qz2f5 Qz942 Qz992.
Import Qz149f.
Open Scope N_scope.
Local Abbreviation union_body := (function_body guestFn_htab_union_into).
Import alignment.
Import Qzde7 Qzd60.
Import Qz1436 Qz13e2 ProtectedGlobal Qz70 Qz1499 Qz143f Qz39b.
Import Qz14a5 Qz150d Qz13e7.
Import Qz151c Qz50.

Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Qz1435 Qzd65 Qz9fd Qzc2d Qz9f7 Qz67b Qz183 Qz162 Qz46 Qzd64 Qzd63 Qz889 Qzc30 Qz6b3 Qzd66 Qz6b0 Qz6b5 Qzd76 Qzd6a Qzdb Qz17 Qz1d Qz7e Qz19d Qz1a3 Qz50 Qz2ff Qz1 Qz4b Qz3 Qz5 Qz2f5 Qz942 Qz992.
Import Qz149f.
Open Scope N_scope.
Import alignment.
Import Qzde7 Qzd60.
Import Qz1436 Qz13e2 ProtectedGlobal Qz70 Qz1499 Qz143f Qz39b.
Import Qz14a5 Qz150d Qz13e7.
Import Qzdf9 Qz9ec Qz9f2 Qza4 Qze6f.
Import Qz151c Qz50.

Import Qzd62.
Import Qz9ff.
Import Qza15.
Import Qz60f Qzb33 Qz46 Qzb34 Qzb1e.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz7e Qz19d Qz191 Qz5f9 Qz2f5 Qz5da Qz5fa Qz5f8 Qz634 Qz630 Qz5f5 Qz3a5 Qz4b8 Qz1 Qz40a Qz5d9 Qz5db ProtectedGlobal Qz6b7 Qz5f6 Qz2f4.
Open Scope N_scope.

Import Parameters.
Import Qz99a Qz99b Qz99c Qz46c Qz5f2 Qz9b3 Qz8c Qz1a2 Qz7 Qz51 Qz7f Qz17.
Import Qz1a3 Qz516 Qz46b Qz9b4 Qz9bf Qz9c8 Qz4da Qz4d9 Qz4bf Qz4be Qz1d Qz19b Qz162 Qz4b Qz31f Qz316.
Import SourceSemantics.
Import Qz2ff Qz22 Qz43a Qz9cc Qz6b5 Qz6af Qz6b1 Qz6b0 Qz183 Qz655 Qz46 Qz431 Qz1d Qz973.
Import Qz9b5 Qz9c3 Qz681.
Local Opaque guestAst guest_table.
Import Qz9c4.
Import lemmas.
Import Qz437 Qzdb Qz1 Qz63 Qz7f Qz46 Qz9e6 Qz9e5.
Import Qz9ed Qz9e4 Qz46b Qz99b Qz9e2 Qz46c Qz792 Qza00 Qz384 Qz9a8 Qz431 Qz2ff Qz1a2 Qz194 Qz51.
Import Qza09 Qza0a Qza0b Qza02.
Import Qzb18 Qzb19.
Import Qzb35 Qzb1a.
Import Qzb36 Qzb37 Qzb51 Qzb93 Qzbd0 Qzb52 Qzb90 Qzb8f Qz7fa Qza14 Qz436.
Import Qzbd1 Qzbd4.
Import Qz31c Qzc6d Qzc76 Qzc77.
Import Qzc78 Qzca2 Qzca3 Qzc98 Qz2a0.
Import Qzca4 Qzcaa Qzca8 Qzcab Qz5ea Qz8c.
Import Qzcce Qzccf Qzc9a Qzc86 Qzc83 Qz248 Qz2c8 Qz511 Qz516 Qzc6c Qz5f Qz2f5.
Import Qzcd0 Qz1c7 Qza01.
Import Qzcd3 Qzcd2 Qz29d Qzcd6 Qzcdb.
Import Qzcdc Qzd24 Qzd25 Qzd26 Qzd27 Qzd28.
Import Qzd4a Qzd48 Qzd46 Qzd4b.
Import Qzd5c Qzd5d Qzce4 Qzce6 Qzce5 Qz50.
Import Qz9ec Qzc2f.
Import Qzd5e Qzc30 Qz9fd Qzced Qzcda Qzd5f Qzd54 Qzd57.
Import Qzc2d Qz889 Qzd60 Qz5c4.
Import Qz9f7 Qz66e Qz9fc Qz66d Qz67b.
Import alignment.
Import Qzd64 Qzd63 Qzd65 Qz993.
Import Qzd66 Qzd6a Qzd75 Qz6b3.
Import Qzd82.
Import Qzdf9 Qz9ec.
Import alignment.
Import Qz14e3 Qz14be Qz14d5 Qz14f1 Qz14f2 Qz1444 Qz1515.
Import Qz151c Qz151e Qz151f.


Import Qzd62.
Import Qz9ff.
Import Qza15.
Import Qz60f Qzb33 Qz46 Qzb34 Qzb1e.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz7e Qz19d Qz191 Qz5f9 Qz2f5 Qz5da Qz5fa Qz5f8 Qz634 Qz630 Qz5f5 Qz3a5 Qz4b8 Qz1 Qz40a Qz5d9 Qz5db ProtectedGlobal Qz6b7 Qz5f6 Qz2f4.
Open Scope N_scope.

Import Parameters.
Import Qz99a Qz99b Qz99c Qz46c Qz5f2 Qz9b3 Qz8c Qz1a2 Qz7 Qz51 Qz7f Qz17.
Import Qz1a3 Qz516 Qz46b Qz9b4 Qz9bf Qz9c8 Qz4da Qz4d9 Qz4bf Qz4be Qz1d Qz19b Qz162 Qz4b Qz31f Qz316.
Import SourceSemantics.
Import Qz2ff Qz22 Qz43a Qz9cc Qz6b5 Qz6af Qz6b1 Qz6b0 Qz183 Qz655 Qz46 Qz431 Qz1d Qz973.
Import Qz9b5 Qz9c3 Qz681.
Local Opaque guestAst guest_table.
Import Qz9c4.
Import lemmas.
Import Qz437 Qzdb Qz1 Qz63 Qz7f Qz46 Qz9e6 Qz9e5.
Import Qz9ed Qz9e4 Qz46b Qz99b Qz9e2 Qz46c Qz792 Qza00 Qz384 Qz9a8 Qz431 Qz2ff Qz1a2 Qz194 Qz51.
Import Qza09 Qza0a Qza0b Qza02.
Import Qzb18 Qzb19.
Import Qzb35 Qzb1a.
Import Qzb36 Qzb37 Qzb51 Qzb93 Qzbd0 Qzb52 Qzb90 Qzb8f Qz7fa Qza14 Qz436.
Import Qzbd1 Qzbd4.
Import Qz31c Qzc6d Qzc76 Qzc77.
Import Qzc78 Qzca2 Qzca3 Qzc98 Qz2a0.
Import Qzca4 Qzcaa Qzca8 Qzcab Qz5ea Qz8c.
Import Qzcce Qzccf Qzc9a Qzc86 Qzc83 Qz248 Qz2c8 Qz511 Qz516 Qzc6c Qz5f Qz2f5.
Import Qzcd0 Qz1c7 Qza01.
Import Qzcd3 Qzcd2 Qz29d Qzcd6 Qzcdb.
Import Qzcdc Qzd24 Qzd25 Qzd26 Qzd27 Qzd28.
Import Qzd4a Qzd48 Qzd46 Qzd4b.
Import Qzd5c Qzd5d Qzce4 Qzce6 Qzce5 Qz50.
Import Qz9ec Qzc2f.
Import Qzd5e Qzc30 Qz9fd Qzced Qzcda Qzd5f Qzd54 Qzd57.
Import Qzc2d Qz889 Qzd60 Qz5c4.
Import Qz9f7 Qz66e Qz9fc Qz66d Qz67b.
Import alignment.
Import Qzd64 Qzd63 Qzd65 Qz993.
Import Qzd66 Qzd6a Qzd75 Qz6b3.
Import Qzd82.
Import Qzde6 Qz43d Qz31f Qz31a Qz319 Qz1ad Qzc77 Qzd0d Qzd19 Qz9e3 Qz9b7 Qzd18.
Import alignment.
Import Qz14a5 Qz13e7 Qz1441.



Import Qz1926 Qz1654 Qz151c Qz151d Qz151f Qz1520 Qz1545 Qz1927 Qz1928 Qz1929 Qz1544.

Import Qz192c Qz192b Qz1656 Qzefa Qz1444 Qzc2d Qz151e Qz13e2 Qza4.

(* Both builder indices separated against the same catalog witnesses, and mutually apart. *)
Definition separated_index_pair {F}(s:state 64 F)bs pl rows n bo arr tx log builder buf segments records zones:=
separated_builder_index s bs pl rows n bo arr tx log builder buf segments records zones /\
separated_storage_index s bs pl rows n bo arr tx log builder buf segments records zones /\
builder_indices_apart s.

(* The live instances at s behind a pair invariant. *)
Lemma pair_live {F}(s:state 64 F)bs pl rows n bo arr tx log builder buf segments records zones:
active_block_transaction_tables s bs pl rows n bo arr tx log builder ->
separated_index_pair s bs pl rows n bo arr tx log builder buf segments records zones ->
exists hp ai si,heap_ptr_at s hp /\
FLOOKUP(globals s)(builder_index_name false)=Some(ValWord(table_address ai)) /\instance_ready s hp ai /\
FLOOKUP(globals s)(builder_index_name true)=Some(ValWord(table_address si)) /\instance_ready s hp si /\
(forall b len,instance_segments ai b len ->w2n bs+80<=w2n b /\w2n b+len<=w2n hp) /\
(forall b len,instance_segments si b len ->w2n bs+80<=w2n b /\w2n b+len<=w2n hp) /\
apart_from(fun b len=>b=buf /\len=64)ai /\apart_from(fun b len=>b=buf /\len=64)si /\
w2n arr+128<=w2n(table_address ai) /\w2n arr+128<=w2n(table_address si).
Proof.
intros(hp & old & fresh & H & A & Max & BL & TL & _ & _ & B & T & _ & Gr & Bounds)(Ia & Is & _).
destruct(Ia hp old fresh H B T Gr)as(ai & Na & Wa & Oa & Ra & Pa & Ka & _).
destruct(Is hp old fresh H B T Gr)as(si & Ns & Ws & Os & Rs & Ps & Ks & _).
assert(Span:forall r,instance_ready s hp r ->apart_from(builder_protected_segments bs tx(old++fresh))r ->
forall b len,instance_segments r b len ->w2n bs+80<=w2n b /\w2n b+len<=w2n hp).
{ intros r R P b len Seg;pose proof(instance_span s hp r b len R Seg)as(L & E).
pose proof R as(Lo & _).
pose proof(P(n2w 88)(w2n bs+80-88)b len(or_introl(conj eq_refl eq_refl))Seg)as X;unfold segment_apart in X.
change(w2n(n2w 88:word 64))with 88 in X;unfold sourceBase in Lo;lia. }
exists hp,ai,si;split;[exact H|split;[exact Na|split;[exact Ra|split;[exact Ns|split;[exact Rs|]]]]].
split;[exact(Span ai Ra Pa)|split;[exact(Span si Rs Ps)|exact(conj Ka(conj Ks(conj Oa Os)))]].
Qed.

(* The pair apartness survives any step that keeps both live instances ready (at any heap) and both globals. *)
Lemma apart_kept {F}(s t:state 64 F)ai si ha hs ha' hs':
builder_indices_apart s ->
FLOOKUP(globals s)(builder_index_name false)=Some(ValWord(table_address ai)) ->instance_ready s ha ai ->
FLOOKUP(globals s)(builder_index_name true)=Some(ValWord(table_address si)) ->instance_ready s hs si ->
FLOOKUP(globals t)(builder_index_name false)=FLOOKUP(globals s)(builder_index_name false) ->
FLOOKUP(globals t)(builder_index_name true)=FLOOKUP(globals s)(builder_index_name true) ->
instance_ready t ha' ai ->instance_ready t hs' si ->builder_indices_apart t.
Proof.
intros Ap Ga Ra Gs Rs Ka Ks Ra' Rs' ai' si' ha2 hs2 Ga' Ra2 Gs' Rs2.
rewrite Ka,Ga in Ga';rewrite Ks,Gs in Gs';unfold ValWord in Ga',Gs'.
assert(Ea:table_address ai'=table_address ai)by congruence.
assert(Es:table_address si'=table_address si)by congruence.
rewrite(reusable_address_unique t ha2 ha' ai' ai(fresh_instance_is_reusable _ _ _ Ra2)(fresh_instance_is_reusable _ _ _ Ra')Ea).
rewrite(reusable_address_unique t hs2 hs' si' si(fresh_instance_is_reusable _ _ _ Rs2)(fresh_instance_is_reusable _ _ _ Rs')Es).
exact(Ap ai si ha hs Ga Ra Gs Rs).
Qed.

Lemma apart_same_frame {F}(s t:state 64 F):state_frame t=state_frame s ->builder_indices_apart s ->builder_indices_apart t.
Proof.
intros E Ap ai si ha hs Ga Ra Gs Rs.
change(FLOOKUP(globals(state_frame t))(builder_index_name false)=Some(ValWord(table_address ai)))in Ga.
change(FLOOKUP(globals(state_frame t))(builder_index_name true)=Some(ValWord(table_address si)))in Gs.
change(instance_ready(state_frame t)ha ai)in Ra;change(instance_ready(state_frame t)hs si)in Rs.
rewrite E in Ga,Gs,Ra,Rs;exact(Ap ai si ha hs Ga Ra Gs Rs).
Qed.

(* A memory frame on both live instances' segments keeps them ready. *)
Lemma live_kept {F}(s t:state 64 F)hp r:
instance_ready s hp r ->memaddrs t=memaddrs s ->be t=be s ->
(forall b len a,instance_segments r b len ->contained_word b len a ->memory t a=memory s a) ->instance_ready t hp r.
Proof. intros R D B K;exact(joint_ready_frame s t hp hp r R(N.le_refl _)D B K). Qed.
Lemma separated_builder_index_same_frame_pair {F}(s t:state 64 F)bs pl rows n bo arr tx log builder buf segments records zones:
state_frame t=state_frame s ->
separated_index_pair s bs pl rows n bo arr tx log builder buf segments records zones ->
separated_index_pair t bs pl rows n bo arr tx log builder buf segments records zones.
Proof.
intros E(Ia & Is & Ap);split;[exact(separated_builder_index_same_frame s t bs pl rows n bo arr tx log builder buf segments records zones E Ia)|].
split;[exact(separated_storage_index_same_frame s t bs pl rows n bo arr tx log builder buf segments records zones E Is)|exact(apart_same_frame s t E Ap)].
Qed.
Theorem separated_storage_key_index_frame_pair {F}(s t:state 64 F)bs pl rows n bo arr tx log builder keybuf segments records zones:
let buf:=block_key_address bs in
w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->w2n buf+64<=w2n arr+128 ->
active_block_transaction_tables s bs pl rows n bo arr tx log builder ->
separated_index_pair s bs pl rows n bo arr tx log builder keybuf segments records zones ->
globals t=globals s ->memaddrs t=memaddrs s ->be t=be s ->unchanged_around_bytes s t(w2n buf)52 ->
separated_index_pair t bs pl rows n bo arr tx log builder keybuf segments records zones.
Proof.
intros buf0 Low Hi Early Group(Ia & Is & Ap)Globals D Byte Around.
split;[exact(separated_storage_key_index_frame s t bs pl rows n bo arr tx log builder keybuf segments records zones Low Hi Early Group Ia Globals D Byte Around)|].
split;[exact(separated_storage_key_index_frame_storage s t bs pl rows n bo arr tx log builder keybuf segments records zones Low Hi Early Group Is Globals D Byte Around)|].
destruct(pair_live s bs pl rows n bo arr tx log builder keybuf segments records zones Group(conj Ia(conj Is Ap)))
as(hp & ai & si & H & Ga & Ra & Gs & Rs & Sa & Ss & _ & _ & Oa & Os).
assert(K:forall r,w2n arr+128<=w2n(table_address r) ->instance_ready s hp r ->forall b len a,instance_segments r b len ->contained_word b len a ->memory t a=memory s a).
{ intros r O R b len a Seg Cell;apply Around;pose proof(instance_span s hp r b len R Seg);unfold contained_word in Cell;right;unfold buf0 in *;lia. }
exact(apart_kept s t ai si hp hp hp hp Ap Ga Ra Gs Rs ltac:(now rewrite Globals) ltac:(now rewrite Globals)
(live_kept s t hp ai Ra D Byte(K ai Oa Ra))(live_kept s t hp si Rs D Byte(K si Os Rs))).
Qed.
Lemma separated_index_older_frame_pair {F}(en last:state 64 F)bs pl rows n bo arr tx log builder hp next buf segments records zones:
active_block_transaction_tables en bs pl rows n bo arr tx log builder ->heap_ptr_at en hp ->
heap_ptr_at last next ->aligned 3 next ->w2n hp<=w2n next<=w2n heap_limit ->
FLOOKUP(globals last)(strlit "bs")=FLOOKUP(globals en)(strlit "bs") ->
FLOOKUP(globals last)(strlit "ts")=FLOOKUP(globals en)(strlit "ts") ->
memaddrs last=memaddrs en ->be last=be en ->
(forall x,w2n bs<=w2n x ->w2n x+8<=w2n hp ->memory last x=memory en x) ->
FLOOKUP(globals last)(builder_index_name false)=FLOOKUP(globals en)(builder_index_name false) ->
FLOOKUP(globals last)(builder_index_name true)=FLOOKUP(globals en)(builder_index_name true) ->
separated_index_pair en bs pl rows n bo arr tx log builder buf segments records zones ->
separated_index_pair last bs pl rows n bo arr tx log builder buf segments records zones.
Proof.
intros G H0 H1 A R Bs Ts D B Mem Ka Ks(Ia & Is & Ap).
split;[exact(separated_index_older_frame en last bs pl rows n bo arr tx log builder hp next buf segments records zones G H0 H1 A R Bs Ts D B Mem Ka Ia)|].
split;[exact(separated_index_older_frame_storage en last bs pl rows n bo arr tx log builder hp next buf segments records zones G H0 H1 A R Bs Ts D B Mem Ks Is)|].
destruct(pair_live en bs pl rows n bo arr tx log builder buf segments records zones G(conj Ia(conj Is Ap)))
as(h & ai & si & H & Ga & Ra & Gs & Rs & Sa & Ss & _).
unfold heap_ptr_at in H,H0;rewrite H0 in H;injection H as <-.
assert(K:forall r,(forall b len,instance_segments r b len ->w2n bs+80<=w2n b /\w2n b+len<=w2n hp) ->
forall b len a,instance_segments r b len ->contained_word b len a ->memory last a=memory en a).
{ intros r S b len a Seg Cell;apply Mem;destruct(S b len Seg);unfold contained_word in Cell;lia. }
exact(apart_kept en last ai si hp hp hp hp Ap Ga Ra Gs Rs Ka Ks
(live_kept en last hp ai Ra D B(K ai Sa))(live_kept en last hp si Rs D B(K si Ss))).
Qed.


Theorem catalog_index_owned_set_origin_pair {F}(s t:state 64 F) bs pl rows n bo arr tx log builder (in_block:bool) row tab key value ret buf segments next records zones (external:word 64->N->Prop):
let owns:=plus_tx_record(withdrawal_block_regions bs pl rows n log bo arr builder tx)tx in
active_block_transaction_tables s bs pl rows n bo arr tx log builder ->List.In row (if in_block then block_rows++[account_index_table] else tx_rows) ->
gas_cell s (if in_block then bs else tx)(record_offset row)=Word tab ->mapped s ->has_word s(strlit "t")tab ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->
w2n key+record_key_size row<=dimword 64 ->
(forall hp old fresh,List.Forall2(represents_block_row s bs)(block_rows++[account_index_table])old ->
List.Forall2(represents_block_row s tx)tx_rows fresh ->instance_group s hp owns(old++fresh) ->
forall a,query_words key(record_key_size row)a ->exists b len,(owns b len \/external b len \/exists q,List.In q(old++fresh) /\table_address q<>tab /\instance_segments q b len) /\contained_word b len a) ->
(forall hp,heap_ptr_at s hp ->forall b len,external b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n hp) ->
(forall hp old fresh,heap_ptr_at s hp ->List.Forall2(represents_block_row s bs)(block_rows++[account_index_table])old ->
List.Forall2(represents_block_row s tx)tx_rows fresh ->instance_group s hp owns(old++fresh) ->
forall item,List.In item(old++fresh) ->apart_from external item) ->
separated_index_pair s bs pl rows n bo arr tx log builder buf segments records zones ->
(forall b len,segments b len ->next b len) ->
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
separated_index_pair t bs pl rows n bo arr tx log builder buf next records zones /\
(exists hp top r,heap_ptr_at s hp /\heap_ptr_at t top /\
FLOOKUP(globals s)(builder_index_name false)=Some(ValWord(table_address r)) /\
FLOOKUP(globals t)(builder_index_name false)=FLOOKUP(globals s)(builder_index_name false) /\
instance_ready s hp r /\instance_ready t top r) /\
(exists hp top r,heap_ptr_at s hp /\heap_ptr_at t top /\
FLOOKUP(globals s)(builder_index_name true)=Some(ValWord(table_address r)) /\
FLOOKUP(globals t)(builder_index_name true)=FLOOKUP(globals s)(builder_index_name true) /\
instance_ready s hp r /\instance_ready t top r).
Proof.
intros owns G Member Slot M T K V Fit Query BoundsExternal ApartExternal(Ia & Is & Ap) Ext Run.
destruct(catalog_index_owned_set_origin s t bs pl rows n bo arr tx log builder in_block row tab key value ret buf
segments next records zones external G Member Slot M T K V Fit Query BoundsExternal ApartExternal Ia Ext Run)
as(A & (h1 & t1 & ai & H1 & T1 & Ga & Ka & Ra & Ra')).
destruct(catalog_index_owned_set_origin_storage s t bs pl rows n bo arr tx log builder in_block row tab key value ret buf
segments next records zones external G Member Slot M T K V Fit Query BoundsExternal ApartExternal Is Ext Run)
as(S & (h2 & t2 & si & H2 & T2 & Gs & Ks & Rs & Rs')).
split;[split;[exact A|split;[exact S|exact(apart_kept s t ai si h1 h2 t1 t2 Ap Ga Ra Gs Rs Ka Ks Ra' Rs')]]|].
split;[exists h1,t1,ai;tauto|exists h2,t2,si;tauto].
Qed.
Theorem catalog_index_owned_set_pair {F}(s t:state 64 F) bs pl rows n bo arr tx log builder (in_block:bool) row tab key value ret buf segments next records zones (external:word 64->N->Prop):
let owns:=plus_tx_record(withdrawal_block_regions bs pl rows n log bo arr builder tx)tx in
active_block_transaction_tables s bs pl rows n bo arr tx log builder ->List.In row (if in_block then block_rows++[account_index_table] else tx_rows) ->
gas_cell s (if in_block then bs else tx)(record_offset row)=Word tab ->mapped s ->has_word s(strlit "t")tab ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->
w2n key+record_key_size row<=dimword 64 ->
(forall hp old fresh,List.Forall2(represents_block_row s bs)(block_rows++[account_index_table])old ->
List.Forall2(represents_block_row s tx)tx_rows fresh ->instance_group s hp owns(old++fresh) ->
forall a,query_words key(record_key_size row)a ->exists b len,(owns b len \/external b len \/exists q,List.In q(old++fresh) /\table_address q<>tab /\instance_segments q b len) /\contained_word b len a) ->
(forall hp,heap_ptr_at s hp ->forall b len,external b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n hp) ->
(forall hp old fresh,heap_ptr_at s hp ->List.Forall2(represents_block_row s bs)(block_rows++[account_index_table])old ->
List.Forall2(represents_block_row s tx)tx_rows fresh ->instance_group s hp owns(old++fresh) ->
forall item,List.In item(old++fresh) ->apart_from external item) ->
separated_index_pair s bs pl rows n bo arr tx log builder buf segments records zones ->
(forall b len,segments b len ->next b len) ->
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
separated_index_pair t bs pl rows n bo arr tx log builder buf next records zones.
Proof.
intros;eapply proj1;eapply(@catalog_index_owned_set_origin_pair F);try eassumption.
Qed.
Theorem catalog_index_peer_set_pair {F}(s t:state 64 F) bs pl rows n bo arr tx log builder (in_block:bool) row tab key value ret buf segments next records zones:
let owns:=plus_tx_record(withdrawal_block_regions bs pl rows n log bo arr builder tx)tx in
active_block_transaction_tables s bs pl rows n bo arr tx log builder ->List.In row (if in_block then block_rows++[account_index_table] else tx_rows) ->
gas_cell s (if in_block then bs else tx)(record_offset row)=Word tab ->mapped s ->has_word s(strlit "t")tab ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->
w2n key+record_key_size row<=dimword 64 ->
(forall hp old fresh,List.Forall2(represents_block_row s bs)(block_rows++[account_index_table])old ->
List.Forall2(represents_block_row s tx)tx_rows fresh ->instance_group s hp owns(old++fresh) ->
forall a,query_words key(record_key_size row)a ->exists b len,(owns b len \/exists q,List.In q(old++fresh) /\table_address q<>tab /\instance_segments q b len) /\contained_word b len a) ->
separated_index_pair s bs pl rows n bo arr tx log builder buf segments records zones ->
(forall b len,segments b len ->next b len) ->
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
separated_index_pair t bs pl rows n bo arr tx log builder buf next records zones.
Proof.
intros owns G Member Slot M T K V Fit Query Index Ext Run.
eapply(catalog_index_owned_set_pair s t bs pl rows n bo arr tx log builder in_block row tab key value ret buf segments next records zones
(fun _ _=>False) G Member Slot M T K V Fit);[|intros;contradiction|intros ? ? ? ? ? ? ? ? ? ? ? ? Bad;contradiction|exact Index|exact Ext|exact Run].
intros hp old fresh B Y Gr a Q;destruct(Query hp old fresh B Y Gr a Q)as(b & len & R & W).
exists b,len;split;[tauto|exact W].
Qed.
End Qz192d.

Module Qz192e.
Import Base Classical.
Import words.
Import finite_map.
Import panSem.
Import Qz154f Qz14e7 Qz14be Qz9fd Qz67b Qz9f7 Qz13e7 Qzefa Qz1444.

Open Scope N_scope.

Import Qz1550.

(* catalog_reads_before with the same bound for the live storage index. *)
Definition catalog_reads_before_pair {F}(s:state 64 F)hp directory segments records zones ceiling:=
catalog_reads_before s hp directory segments records zones ceiling /\
(forall item,FLOOKUP(globals s)(builder_index_name true)=Some(ValWord(table_address item)) ->
instance_ready s hp item ->forall b len,instance_segments item b len ->w2n b+len<=ceiling).

Lemma catalog_reads_before_frontier_pair {F}(s:state 64 F)hp directory segments records zones ceiling:
catalog_directory s hp directory segments records zones ->w2n hp<=ceiling ->
catalog_reads_before_pair s hp directory segments records zones ceiling.
Proof.
intros Dir Bound;split;[exact(catalog_reads_before_frontier s hp directory segments records zones ceiling Dir Bound)|].
intros item _ (Floor & Width & Stride & Contents) b len Piece.
pose proof(table_contents_segments _ _ _ _ _ _ Contents Floor Stride b len Piece)as(_ & _ & End);lia.
Qed.

Lemma catalog_reads_before_frame_pair {F}(s t:state 64 F)hp top directory segments more records zones ceiling index sindex:
catalog_directory s hp directory segments records zones ->
catalog_reads_before_pair s hp directory segments records zones ceiling ->
(forall b len,directory_read_piece s hp directory segments records zones b len ->
forall a,contained_word b len a ->memory t a=memory s a) ->
FLOOKUP(globals s)(builder_index_name false)=Some(ValWord(table_address index)) ->
FLOOKUP(globals t)(builder_index_name false)=FLOOKUP(globals s)(builder_index_name false) ->
instance_ready s hp index ->instance_ready t top index ->
FLOOKUP(globals s)(builder_index_name true)=Some(ValWord(table_address sindex)) ->
FLOOKUP(globals t)(builder_index_name true)=FLOOKUP(globals s)(builder_index_name true) ->
instance_ready s hp sindex ->instance_ready t top sindex ->
catalog_reads_before_pair t top directory more records zones ceiling.
Proof.
intros Dir (Reads & SReads) Keep Global Same Old New SGlobal SSame SOld SNew;split.
- exact(catalog_reads_before_frame s t hp top directory segments more records zones ceiling index Dir Reads Keep Global Same Old New).
- intros item Name Ready b len Piece.
assert(At:table_address item=table_address sindex).
{ rewrite SSame,SGlobal in Name;now injection Name. }
pose proof(reusable_address_unique t top top item sindex
(fresh_instance_is_reusable t top item Ready)(fresh_instance_is_reusable t top sindex SNew)At)as ->.
exact(SReads sindex SGlobal SOld b len Piece).
Qed.
End Qz192e.

Module Qz192f.
Import Qzd62.
Import Qz9ff.
Import Qza15.
Import Qz60f Qzb33 Qz46 Qzb34 Qzb1e.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz7e Qz19d Qz191 Qz5f9 Qz2f5 Qz5da Qz5fa Qz5f8 Qz634 Qz630 Qz5f5 Qz3a5 Qz4b8 Qz1 Qz40a Qz5d9 Qz5db ProtectedGlobal Qz6b7 Qz5f6 Qz2f4.
Open Scope N_scope.

Import Parameters.
Import Qz99a Qz99b Qz99c Qz46c Qz5f2 Qz9b3 Qz8c Qz1a2 Qz7 Qz51 Qz7f Qz17.
Import Qz1a3 Qz516 Qz46b Qz9b4 Qz9bf Qz9c8 Qz4da Qz4d9 Qz4bf Qz4be Qz1d Qz19b Qz162 Qz4b Qz31f Qz316.
Import SourceSemantics.
Import Qz2ff Qz22 Qz43a Qz9cc Qz6b5 Qz6af Qz6b1 Qz6b0 Qz183 Qz655 Qz46 Qz431 Qz1d Qz973.
Import Qz9b5 Qz9c3 Qz681.
Local Opaque guestAst guest_table.
Import Qz9c4.
Import lemmas.
Import Qz437 Qzdb Qz1 Qz63 Qz7f Qz46 Qz9e6 Qz9e5.
Import Qz9ed Qz9e4 Qz46b Qz99b Qz9e2 Qz46c Qz792 Qza00 Qz384 Qz9a8 Qz431 Qz2ff Qz1a2 Qz194 Qz51.
Import Qza09 Qza0a Qza0b Qza02.
Import Qzb18 Qzb19.
Import Qzb35 Qzb1a.
Import Qzb36 Qzb37 Qzb51 Qzb93 Qzbd0 Qzb52 Qzb90 Qzb8f Qz7fa Qza14 Qz436.
Import Qzbd1 Qzbd4.
Import Qz31c Qzc6d Qzc76 Qzc77.
Import Qzc78 Qzca2 Qzca3 Qzc98 Qz2a0.
Import Qzca4 Qzcaa Qzca8 Qzcab Qz5ea Qz8c.
Import Qzcce Qzccf Qzc9a Qzc86 Qzc83 Qz248 Qz2c8 Qz511 Qz516 Qzc6c Qz5f Qz2f5.
Import Qzcd0 Qz1c7 Qza01.
Import Qzcd3 Qzcd2 Qz29d Qzcd6 Qzcdb.
Import Qzcdc Qzd24 Qzd25 Qzd26 Qzd27 Qzd28.
Import Qzd4a Qzd48 Qzd46 Qzd4b.
Import Qzd5c Qzd5d Qzce4 Qzce6 Qzce5 Qz50.
Import Qz9ec Qzc2f.
Import Qzd5e Qzc30 Qz9fd Qzced Qzcda Qzd5f Qzd54 Qzd57.
Import Qzc2d Qz889 Qzd60 Qz5c4.
Import Qz9f7 Qz66e Qz9fc Qz66d Qz67b.
Import alignment.
Import Qzd64 Qzd63 Qzd65 Qz993.
Import Qzd66 Qzd6a Qzd75 Qz6b3.
Import Qzd82.
Import Qzdf9 Qz9ec.
Import alignment.
Import Qz14e3 Qz14be Qz14d5 Qz14f1 Qz14f2 Qz1444 Qz1515.
Import Qz151c Qz151e Qz151f.
Import Qz1520 Qz1926 Qz192d Qz192e.

(* Pair (account + storage index) version of CatalogIndexCodeMark. *)

Theorem catalog_index_code_mark_pair {F}(s t:state 64 F) bs pl rows n bo arr tx log builder keybuf segments next records zones:
mapped s ->active_block_transaction_tables s bs pl rows n bo arr tx log builder ->
separated_index_pair s bs pl rows n bo arr tx log builder keybuf segments records zones ->
(forall b len,segments b len ->next b len) ->
let addr:=block_key_address bs in w2n addr+64<=dimword 64 ->has_word s(strlit "k")addr ->evaluate(mark_read_call 40 "k",s)=(None,t) ->
separated_index_pair t bs pl rows n bo arr tx log builder keybuf next records zones.
Proof.
intros M G Index Ext addr FitKey Addr Run.
pose proof G as(hp & old & fresh & _ & _ & _ & BsFit & TxFit & Bs & Ts & Block & Tx & _ & Gr & Bounds).
set(row:=Build_record_table 40 52 56 8).
assert(Member:List.In row tx_rows)by(unfold row,tx_rows;cbn[List.In];tauto).
destruct(row_binding_member s tx tx_rows fresh row Tx Member)as(pre & item & post & _ & (Slot & _)).
destruct(returning_mark_read s t 40 "k" tx (table_address item)addr (proj1 M) Ts Slot Addr Run)
as(en & fin & rv & T & K & V & Entry & Body & Exit).
assert(Ge:active_block_transaction_tables en bs pl rows n bo arr tx log builder)
by(change(active_block_transaction_tables(state_frame en)bs pl rows n bo arr tx log builder);rewrite Entry;exact G).
assert(Se:gas_cell en tx(record_offset row)=Word(table_address item))
by(change(gas_cell(state_frame en)tx(record_offset row)=Word(table_address item));rewrite Entry;exact(proj2 Slot)).
assert(Me:mapped en)by(change(mapped(state_frame en));rewrite Entry;exact M).
assert(Fit:w2n bs+80<=dimword 64)by(pose proof(w2n_lt tx);lia).
assert(Covered:forall a,query_words addr(record_key_size row)a ->exists b len,plus_tx_record(withdrawal_block_regions bs pl rows n log bo arr builder tx)tx b len /\contained_word b len a).
{ intros cell(j & J & ->);change(j<52)in J;exists addr,64;split;[apply active_key_region|].
unfold contained_word;rewrite(query_cell_address addr 52 j ltac:(lia) J).
assert(A:aligned 3 addr)by(apply aligned_align);apply aligned_w2n in A;change(w2n addr mod 8=0)in A.
pose proof(N.div_mod(w2n addr)8 ltac:(discriminate));lia. }
assert(Ie:separated_index_pair en bs pl rows n bo arr tx log builder keybuf segments records zones)
by(exact(separated_builder_index_same_frame_pair s en bs pl rows n bo arr tx log builder keybuf segments records zones Entry Index)).
refine(separated_builder_index_same_frame_pair fin t bs pl rows n bo arr tx log builder keybuf next records zones Exit _).
refine(catalog_index_peer_set_pair en fin bs pl rows n bo arr tx log builder false row (table_address item) addr (n2w 1) rv keybuf segments next records zones
Ge Member Se Me T K V ltac:(change(w2n addr+52<=dimword 64);lia) _ Ie Ext Body).
intros h xs ys B Y Group a Q;destruct(Covered a Q)as(b & len & R & C);exists b,len;auto.
Qed.
End Qz192f.

Module Qz1930.
Import Qzd62.
Import Qz9ff.
Import Qza15.
Import Qz60f Qzb33 Qz46 Qzb34 Qzb1e.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz7e Qz19d Qz191 Qz5f9 Qz2f5 Qz5da Qz5fa Qz5f8 Qz634 Qz630 Qz5f5 Qz3a5 Qz4b8 Qz1 Qz40a Qz5d9 Qz5db ProtectedGlobal Qz6b7 Qz5f6 Qz2f4.
Open Scope N_scope.

Import Parameters.
Import Qz99a Qz99b Qz99c Qz46c Qz5f2 Qz9b3 Qz8c Qz1a2 Qz7 Qz51 Qz7f Qz17.
Import Qz1a3 Qz516 Qz46b Qz9b4 Qz9bf Qz9c8 Qz4da Qz4d9 Qz4bf Qz4be Qz1d Qz19b Qz162 Qz4b Qz31f Qz316.
Import SourceSemantics.
Import Qz2ff Qz22 Qz43a Qz9cc Qz6b5 Qz6af Qz6b1 Qz6b0 Qz183 Qz655 Qz46 Qz431 Qz1d Qz973.
Import Qz9b5 Qz9c3 Qz681.
Local Opaque guestAst guest_table.
Import Qz9c4.
Import lemmas.
Import Qz437 Qzdb Qz1 Qz63 Qz7f Qz46 Qz9e6 Qz9e5.
Import Qz9ed Qz9e4 Qz46b Qz99b Qz9e2 Qz46c Qz792 Qza00 Qz384 Qz9a8 Qz431 Qz2ff Qz1a2 Qz194 Qz51.
Import Qza09 Qza0a Qza0b Qza02.
Import Qzb18 Qzb19.
Import Qzb35 Qzb1a.
Import Qzb36 Qzb37 Qzb51 Qzb93 Qzbd0 Qzb52 Qzb90 Qzb8f Qz7fa Qza14 Qz436.
Import Qzbd1 Qzbd4.
Import Qz31c Qzc6d Qzc76 Qzc77.
Import Qzc78 Qzca2 Qzca3 Qzc98 Qz2a0.
Import Qzca4 Qzcaa Qzca8 Qzcab Qz5ea Qz8c.
Import Qzcce Qzccf Qzc9a Qzc86 Qzc83 Qz248 Qz2c8 Qz511 Qz516 Qzc6c Qz5f Qz2f5.
Import Qzcd0 Qz1c7 Qza01.
Import Qzcd3 Qzcd2 Qz29d Qzcd6 Qzcdb.
Import Qzcdc Qzd24 Qzd25 Qzd26 Qzd27 Qzd28.
Import Qzd4a Qzd48 Qzd46 Qzd4b.
Import Qzd5c Qzd5d Qzce4 Qzce6 Qzce5 Qz50.
Import Qz9ec Qzc2f.
Import Qzd5e Qzc30 Qz9fd Qzced Qzcda Qzd5f Qzd54 Qzd57.
Import Qzc2d Qz889 Qzd60 Qz5c4.
Import Qz9f7 Qz66e Qz9fc Qz66d Qz67b.
Import alignment.
Import Qzd64 Qzd63 Qzd65 Qz993.
Import Qzd66 Qzd6a Qzd75 Qz6b3.
Import Qzd82.
Import Qzde6 Qz43d Qz31f Qz31a Qz319 Qz1ad Qzc77 Qzd0d Qzd19 Qz9e3 Qz9b7 Qzd18.
Import alignment.
Import Qz14a5 Qz1444 Qz13e7 Qz1441.
Import Qz151c Qz1544.
Import Qz1929 Qz1545 Qz1926 Qz192d Qz192e Qz192f.

(* Pair (account + storage index) version of CatalogIndexWitness. *)

Theorem catalog_index_witness_return_pair input ctxt s0 k en last lower bs pl rows n bo arr tx log builder nib rv buf segments records zones:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start after_block_read en ->FLOOKUP(globals en)nibble_key=Some(ValWord nib) ->w2n nib+64<=w2n bs ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
active_block_transaction_tables en bs pl rows n bo arr tx log builder ->separated_index_pair en bs pl rows n bo arr tx log builder buf segments records zones ->w2n sponge_frontier<=w2n bs ->
evaluate(after_block_read,en)=(Some(panSem.Return rv),last) ->lower<=clock last ->
separated_index_pair last bs pl rows n bo arr tx log builder buf segments records zones.
Proof.
intros D start At Nib Nlo U P G Index Floor Run Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(declaration_base _ _ _ D)as Base;pose proof(path_code _ _ (proj1 M) _ _ At)as C.
pose proof G as(hp & old & fresh & Hp & Al & Hi & BsFit & TxFit & Bs & Ts & Block & Tx & Unique & Gr & Bounds).

assert(Old:forall x,w2n bs<=w2n x ->w2n x+8<=w2n hp ->memory last x=memory en x).
{ intros x L H;apply(witness_word_kept en last x rv C);[|exact Run].
apply(initialized_witness_word input ctxt s0 k en last hp nib x lower rv D At Hp Hi H Nib);try assumption;lia. }
destruct(returning_marked_heap_floor after_block_read en last(w2n hp)rv C eq_refl eq_refl eq_refl(ex_intro _ hp(conj Hp(conj(N.le_refl _)Hi)))Run)as(next & H & Span).
assert(Range:heap_in_range en).
{ exists hp;split;[exact Hp|unfold valid_heap_mark;change(w2n hp<=scratchStart)in Hi;assert(sourceBase<=w2n sponge_frontier)by(vm_compute;discriminate);split;[lia|exact(conj Hi Al)]]. }
destruct(heap_run_post Qz1d.entry_call start 0 (proj1 M) Base(source_release_marks start M Base)(after_block_read,en)At eq_refl _ _ Run Logic.I (N.le_0_l _)Range)as(other & Ptr & _ & _ & Align).
unfold heap_ptr_at in H;rewrite H in Ptr;injection Ptr as <-.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
assert(Gl:withdrawal_global_frame en last).
{ intros g In;pose proof witness_withdrawal_globals as All;rewrite forallb_forall in All;specialize(All g In);apply andb_true_iff in All as(OK & Check);exact(run_keeps_key _ _ OK (_,en) C Check _ _ Run). }
apply(separated_index_older_frame_pair en last bs pl rows n bo arr tx log builder hp next buf segments records zones G Hp H Align Span);try assumption.
- apply Gl;unfold withdrawal_globals;cbn[List.map List.In];tauto.
- apply Gl;unfold withdrawal_globals;cbn[List.map List.In];tauto.
- exact(run_keeps_key _ _ (proj1 witness_preserves_index)(after_block_read,en) C (proj2 witness_preserves_index) _ _ Run).
- exact(run_keeps_key _ _ (proj1 witness_preserves_storage_index)(after_block_read,en) C (proj2 witness_preserves_storage_index) _ _ Run).
Qed.
End Qz1930.

Module Qz1931.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Qz1435 Qzd65 Qz9fd Qzc2d Qz9f7 Qz67b Qz183 Qz162 Qz46 Qzd64 Qzd63 Qz889 Qzc30 Qz6b3 Qzd66 Qz6b0 Qz6b5 Qzd76 Qzd6a Qzdb Qz17 Qz1d Qz7e Qz19d Qz1a3 Qz50 Qz2ff Qz1 Qz4b Qz3 Qz5 Qz2f5 Qz942 Qz992.
Import Qz149f.
Open Scope N_scope.
Local Abbreviation union_body := (function_body guestFn_htab_union_into).
Import Qz66d Qzd75 Qzd82 Qz993 Qzd74.
Local Abbreviation setter:=(function_body guestFn_htab_set).
Import Qz14eb Qzdfa Qz994 Qz143f.
Import SourceSemantics.
Import Qz14f8 Qze63 Qz1440 Qz14fa Qzcfa Qz9b7 Qzd0d Qzd19 Qz60f Qz436 Qz9e3 Qz22 Qz9ff.
Local Abbreviation index_body:=(function_body guestFn_idx_start_account).
Import Qz437 Qz14fb Qz14fc Qz13e6 Qz1458 Qz9b7.
Import Qz14a0 Qz148e Qz1503 Qz1501 Qz1504 Qz890 Qzaea Qz13e5 Qz5f7 Qz5f5 Qz5f6 Qz9dc Qzd74 Qz60f Qz2f5 Qzb06 Qz51 Qz99a.
Import Qz150b Qz148f Qz146a.
Import Qz146b Qz1512 Qz14a5 Qzd62 Qz1509 Qz65a Qz14ff Qz14fe Qz14fd Qz146d Qz1437 Qz1500.
Import alignment.

Import Qz1521 Qz153d Qz1548 Qz14f0 Qz154d Qz154c Qzefa Qz1444 Qz151e Qz9ec Qz14e3 Qz14be Qz14f2 Qz14d5 Qz14f3 Qz14e9 Qz151c Qz50.

Import Qz154e Qz1926 Qz192d Qz192e Qz192f Qz1930.

(* Pair (account + storage index) version of CatalogAccountScan. *)

Definition withdrawal_scan_catalog_pair {F}(s:state 64 F)bs pl rows n bo arr tx log buf cell directory floor:=
let builder:=BuilderKeyBuffer buf in
exists hp segments records zones,
catalog_directory s hp directory segments records zones /\
catalog_table_snapshot s hp bs pl rows n bo arr tx log builder segments records zones /\
separated_index_pair s bs pl rows n bo arr tx log builder buf segments records zones /\
catalog_address_floor directory records zones floor /\floor<=w2n hp /\
withdrawal_scan_regions segments records zones bs tx buf cell.

Lemma withdrawal_scan_catalog_frame_pair {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell directory floor:
state_frame t=state_frame s ->withdrawal_scan_catalog_pair s bs pl rows n bo arr tx log buf cell directory floor ->
withdrawal_scan_catalog_pair t bs pl rows n bo arr tx log buf cell directory floor.
Proof.
intros Frame(hp & segments & records & zones & Dir & Snap & Ix & Floor & Bound & Regions).
exists hp,segments,records,zones;split.
- exact(catalog_directory_same_frame s t hp directory segments records zones Frame Dir).
- split.
+ change(catalog_table_snapshot(state_frame t)hp bs pl rows n bo arr tx log (BuilderKeyBuffer buf)segments records zones).
rewrite Frame;exact Snap.
+ split;[|exact(conj Floor(conj Bound Regions))].
exact(separated_builder_index_same_frame_pair s t bs pl rows n bo arr tx log (BuilderKeyBuffer buf)buf segments records zones Frame Ix).
Qed.
End Qz1931.

Module Qz1932.
Import Base Classical.
Import words.
Import panSem.
Import Qz1550 Qz154e Qz14f2 Qz14e9 Qz14be Qz151c Qzd62 Qz162 Qz50 Qz14e3 Qz151e.

Open Scope N_scope.

Import Qz1551 Qz1926 Qz192d Qz192e Qz192f Qz1930 Qz1931.

(* Pair (account + storage index) version of WithdrawalCatalogReadBound. *)

Definition withdrawal_catalog_before_pair {F}(s:state 64 F)bs pl rows n bo arr tx log buf cell directory floor ceiling:=
let builder:=BuilderKeyBuffer buf in
exists hp segments records zones,
catalog_directory s hp directory segments records zones /\
catalog_table_snapshot s hp bs pl rows n bo arr tx log builder segments records zones /\
separated_index_pair s bs pl rows n bo arr tx log builder buf segments records zones /\
catalog_address_floor directory records zones floor /\floor<=w2n hp /\
withdrawal_scan_regions segments records zones bs tx buf cell /\
catalog_reads_before_pair s hp directory segments records zones ceiling.

Lemma withdrawal_catalog_before_forget_pair {F}(s:state 64 F)bs pl rows n bo arr tx log buf cell directory floor ceiling:
withdrawal_catalog_before_pair s bs pl rows n bo arr tx log buf cell directory floor ceiling ->
withdrawal_scan_catalog_pair s bs pl rows n bo arr tx log buf cell directory floor.
Proof.
intros(hp & segments & records & zones & Dir & Snap & Ix & Floor & Bound & Regions & _).
exists hp,segments,records,zones;exact(conj Dir(conj Snap(conj Ix(conj Floor(conj Bound Regions))))).
Qed.
Lemma withdrawal_catalog_before_seed_pair {F}(s:state 64 F)hp bs pl rows n bo arr tx log buf cell directory floor ceiling:
withdrawal_scan_catalog_pair s bs pl rows n bo arr tx log buf cell directory floor ->
heap_ptr_at s hp ->w2n hp<=ceiling ->
withdrawal_catalog_before_pair s bs pl rows n bo arr tx log buf cell directory floor ceiling.
Proof.
intros(h & segments & records & zones & Dir & Snap & Ix & Floor & Bound & Regions) Hp End.
pose proof(proj1 Dir)as H;unfold heap_ptr_at in H,Hp;rewrite Hp in H;injection H as <-.
exists hp,segments,records,zones.
exact(conj Dir(conj Snap(conj Ix(conj Floor(conj Bound(conj Regions
(catalog_reads_before_frontier_pair s hp directory segments records zones ceiling Dir End))))))).
Qed.
Lemma withdrawal_catalog_before_same_frame_pair {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell directory floor ceiling:
state_frame t=state_frame s ->
withdrawal_catalog_before_pair s bs pl rows n bo arr tx log buf cell directory floor ceiling ->
withdrawal_catalog_before_pair t bs pl rows n bo arr tx log buf cell directory floor ceiling.
Proof.
intros Same (hp & segments & records & zones & Dir & Snap & Ix & Floor & Bound & Regions & Reads).
exists hp,segments,records,zones;split.
- exact(catalog_directory_same_frame s t hp directory segments records zones Same Dir).
- split.
+ change(catalog_table_snapshot(state_frame t)hp bs pl rows n bo arr tx log (BuilderKeyBuffer buf)segments records zones).
now rewrite Same.
+ split.
* exact(separated_builder_index_same_frame_pair s t bs pl rows n bo arr tx log (BuilderKeyBuffer buf)buf segments records zones Same Ix).
* split;[exact Floor|split;[exact Bound|split;[exact Regions|]]].
change(catalog_reads_before_pair(state_frame t)hp directory segments records zones ceiling).
now rewrite Same.
Qed.
End Qz1932.

Module Qz1933.
Import Qz9ff.
Import Qza15.
Import Qz60f Qzb33 Qz46 Qzb34 Qzb1e.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz7e Qz19d Qz191 Qz5f9 Qz2f5 Qz5da Qz5fa Qz5f8 Qz634 Qz630 Qz5f5 Qz3a5 Qz4b8 Qz1 Qz40a Qz5d9 Qz5db ProtectedGlobal Qz6b7 Qz5f6 Qz2f4.
Open Scope N_scope.

Import Parameters.
Import Qz99a Qz99b Qz99c Qz46c Qz5f2 Qz9b3 Qz8c Qz1a2 Qz7 Qz51 Qz7f Qz17.
Import Qz1a3 Qz516 Qz46b Qz9b4 Qz9bf Qz9c8 Qz4da Qz4d9 Qz4bf Qz4be Qz1d Qz19b Qz162 Qz4b Qz31f Qz316.
Import SourceSemantics.
Import Qz2ff Qz22 Qz43a Qz9cc Qz6b5 Qz6af Qz6b1 Qz6b0 Qz183 Qz655 Qz46 Qz431 Qz1d Qz973.
Import Qz9b5 Qz9c3 Qz681.
Local Opaque guestAst guest_table.
Import Qz9c4.
Import lemmas.
Import Qz437 Qzdb Qz1 Qz63 Qz7f Qz46 Qz9e6 Qz9e5.
Import Qz9ed Qz9e4 Qz46b Qz99b Qz9e2 Qz46c Qz792 Qza00 Qz384 Qz9a8 Qz431 Qz2ff Qz1a2 Qz194 Qz51.
Import Qza09 Qza0a Qza0b Qza02.
Import Qzb18 Qzb19.
Import Qzb35 Qzb1a.
Import Qzb36 Qzb37 Qzb51 Qzb93 Qzbd0 Qzb52 Qzb90 Qzb8f Qz7fa Qza14 Qz436.
Import Qzbd1 Qzbd4.
Import Qz31c Qzc6d Qzc76 Qzc77.
Import Qzc78 Qzca2 Qzca3 Qzc98 Qz2a0.
Import Qzca4 Qzcaa Qzca8 Qzcab Qz5ea Qz8c.
Import Qzcce Qzccf Qzc9a Qzc86 Qzc83 Qz248 Qz2c8 Qz511 Qz516 Qzc6c Qz5f Qz2f5.
Import Qzcd0 Qz1c7 Qza01.
Import Qzcd3 Qzcd2 Qz29d Qzcd6 Qzcdb.
Import Qzcdc Qzd24 Qzd25 Qzd26 Qzd27 Qzd28.
Import Qzd4a Qzd48 Qzd46 Qzd4b.
Import Qzd5c Qzd5d Qzce4 Qzce6 Qzce5 Qz50.
Import Qz9ec Qzc2f.
Import Qzd5e Qzc30 Qz9fd Qzced Qzcda Qzd5f Qzd54 Qzd57.
Import Qzc2d Qz889 Qzd60 Qz5c4.
Import Qz9f7 Qz66e Qz9fc Qz66d Qz67b.
Import alignment.
Import Qzd62.
Import Qzd64 Qzd63 Qzd65 Qz993.
Import Qzd66 Qzd6a Qzd75 Qz6b3.
Import Qzd76.
Import Qz14ee Qz14e8 Qz14e7 Qz14e3 Qz14be Qz14d5 Qz14ef Qz1431 Qz1427 Qz13e5 Qz2f5 Qz1429 Qz1430.
Import Qz14f1 Qz1514 Qz14f2.
Import Qz1515 Qz154e Qz151f Qz151c Qz1550 Qz1551 Qz14f3 Qz14e9 Qz1444 Qz9ec.

Import Qz1560 Qz1926 Qz192d Qz192e Qz192f Qz1930 Qz1931 Qz1932.

(* Pair (account + storage index) version of WithdrawalCatalogRecordSet. *)

Theorem withdrawal_catalog_owned_record_set_before_pair {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell directory floor
(in_block:bool) row tab key value ret (external:word 64->N->Prop) ceiling:
let builder:=BuilderKeyBuffer buf in
let owns:=plus_tx_record(withdrawal_block_regions bs pl rows n log bo arr builder tx)tx in
active_block_transaction_tables s bs pl rows n bo arr tx log builder ->
withdrawal_catalog_before_pair s bs pl rows n bo arr tx log buf cell directory floor ceiling ->
w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(block_key_address bs)+52<=w2n tx ->
List.In row (if in_block then block_rows++[account_index_table] else tx_rows) ->
gas_cell s (if in_block then bs else tx)(record_offset row)=Word tab ->
mapped s ->has_word s(strlit "t")tab ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->
w2n key+record_key_size row<=dimword 64 ->
(forall h old fresh,List.Forall2(represents_block_row s bs)(block_rows++[account_index_table])old ->List.Forall2(represents_block_row s tx)tx_rows fresh ->instance_group s h owns(old++fresh) ->
forall a,query_words key(record_key_size row)a ->exists b len,(owns b len \/external b len \/exists q,List.In q(old++fresh) /\table_address q<>tab /\instance_segments q b len) /\contained_word b len a) ->
(forall hp,heap_ptr_at s hp ->forall b len,external b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n hp) ->
(forall h old fresh,heap_ptr_at s h ->List.Forall2(represents_block_row s bs)(block_rows++[account_index_table])old ->
List.Forall2(represents_block_row s tx)tx_rows fresh ->instance_group s h owns(old++fresh) ->
forall item,List.In item(old++fresh) ->apart_from external item) ->
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
withdrawal_catalog_before_pair t bs pl rows n bo arr tx log buf cell directory floor ceiling /\
(forall b len a,external b len ->contained_word b len a ->memory t a=memory s a).
Proof.
intros builder owns Group (hp & parts & records & zones & Dir & Snap & Index & Floor & Bound & Regions & Reads)
Cell Buf Code Member Slot M T K V Fit Query ExtBounds ExtApart Run.
pose proof Group as(h & old & fresh & Ptr & _ & _ & BsFit & TxFit & _).
unfold heap_ptr_at in Ptr;rewrite (proj1 Dir) in Ptr;injection Ptr as <-.
destruct Snap as(os & fs & B & Y & Gr & Sep).
destruct(catalog_owned_record_set_snapshot s t hp directory parts records zones bs pl rows n bo arr tx log builder in_block row tab key value ret external Dir Group Member Slot
M T K V Fit Query (ExtBounds hp (proj1 Dir)) ExtApart
ltac:(intros xs ys B' Y' Gr';destruct(record_groups_agree s hp hp bs tx _ _ os fs xs ys _ _ B Y Gr B' Y' Gr')as(<- & <-);exact Sep) Run)
as(top & more & Grow & Progress & Final & Tables & Retains & Keep & DirKeep).
destruct(catalog_index_owned_set_origin_pair s t bs pl rows n bo arr tx log builder in_block row tab key value ret buf
parts more records zones external Group Member Slot M T K V Fit Query ExtBounds ExtApart Index (proj1 Progress) Run)
as(Index' & (h & dest & index & OldHp & NewHp & Name & Same & Old & New) & (h2 & dest2 & sindex & OldHp2 & NewHp2 & SName & SSame & SOld & SNew)).
unfold heap_ptr_at in OldHp,NewHp;rewrite(proj1 Dir)in OldHp;injection OldHp as <-.
rewrite(proj1 Final)in NewHp;injection NewHp as <-.
unfold heap_ptr_at in OldHp2,NewHp2;rewrite(proj1 Dir)in OldHp2;injection OldHp2 as <-.
rewrite(proj1 Final)in NewHp2;injection NewHp2 as <-.
split;[|exact Keep].
exists top,more,records,zones;split;[exact Final|split;[exact Tables|split;[exact Index'|]]].
split;[exact(catalog_address_floor_after_growth hp directory parts records zones more records zones floor Floor Bound Progress)|split;[lia|split]].
- exact(withdrawal_scan_regions_grow hp parts records zones more records zones bs tx buf cell Progress
ltac:(lia) TxFit ltac:(lia) ltac:(lia) ltac:(lia) Regions).
- apply(catalog_reads_before_frame_pair s t hp top directory parts more records zones ceiling index sindex
Dir Reads (fun b len D a C=>DirKeep b len a D C) Name Same Old New SName SSame SOld SNew).
Qed.
Theorem withdrawal_catalog_owned_record_set_pair {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell directory floor
(in_block:bool) row tab key value ret (external:word 64->N->Prop):
let builder:=BuilderKeyBuffer buf in
let owns:=plus_tx_record(withdrawal_block_regions bs pl rows n log bo arr builder tx)tx in
active_block_transaction_tables s bs pl rows n bo arr tx log builder ->
withdrawal_scan_catalog_pair s bs pl rows n bo arr tx log buf cell directory floor ->
w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(block_key_address bs)+52<=w2n tx ->
List.In row (if in_block then block_rows++[account_index_table] else tx_rows) ->
gas_cell s (if in_block then bs else tx)(record_offset row)=Word tab ->
mapped s ->has_word s(strlit "t")tab ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->
w2n key+record_key_size row<=dimword 64 ->
(forall h old fresh,List.Forall2(represents_block_row s bs)(block_rows++[account_index_table])old ->List.Forall2(represents_block_row s tx)tx_rows fresh ->instance_group s h owns(old++fresh) ->
forall a,query_words key(record_key_size row)a ->exists b len,(owns b len \/external b len \/exists q,List.In q(old++fresh) /\table_address q<>tab /\instance_segments q b len) /\contained_word b len a) ->
(forall hp,heap_ptr_at s hp ->forall b len,external b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n hp) ->
(forall h old fresh,heap_ptr_at s h ->List.Forall2(represents_block_row s bs)(block_rows++[account_index_table])old ->
List.Forall2(represents_block_row s tx)tx_rows fresh ->instance_group s h owns(old++fresh) ->
forall item,List.In item(old++fresh) ->apart_from external item) ->
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
withdrawal_scan_catalog_pair t bs pl rows n bo arr tx log buf cell directory floor /\
(forall b len a,external b len ->contained_word b len a ->memory t a=memory s a).
Proof.
intros builder owns Group Catalog Cell Buf Code Member Slot M T K V Fit Query ExtBounds ExtApart Run.
pose proof Group as(h & old & fresh & Ptr & _).
pose proof(withdrawal_catalog_before_seed_pair s h bs pl rows n bo arr tx log buf cell directory floor
(w2n h) Catalog Ptr (N.le_refl _))as Before.
destruct(withdrawal_catalog_owned_record_set_before_pair s t bs pl rows n bo arr tx log buf cell directory floor
in_block row tab key value ret external (w2n h) Group Before Cell Buf Code Member Slot M T K V Fit
Query ExtBounds ExtApart Run)as(Updated & Keep).
exact(conj(withdrawal_catalog_before_forget_pair t bs pl rows n bo arr tx log buf cell directory floor _ Updated)Keep).
Qed.
Theorem withdrawal_catalog_record_set_pair {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell directory floor
(in_block:bool) row tab key value ret:
let builder:=BuilderKeyBuffer buf in
let owns:=plus_tx_record(withdrawal_block_regions bs pl rows n log bo arr builder tx)tx in
active_block_transaction_tables s bs pl rows n bo arr tx log builder ->
withdrawal_scan_catalog_pair s bs pl rows n bo arr tx log buf cell directory floor ->
w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(block_key_address bs)+52<=w2n tx ->
List.In row (if in_block then block_rows++[account_index_table] else tx_rows) ->
gas_cell s (if in_block then bs else tx)(record_offset row)=Word tab ->
mapped s ->has_word s(strlit "t")tab ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->
w2n key+record_key_size row<=dimword 64 ->
(forall h old fresh,List.Forall2(represents_block_row s bs)(block_rows++[account_index_table])old ->List.Forall2(represents_block_row s tx)tx_rows fresh ->instance_group s h owns(old++fresh) ->
forall a,query_words key(record_key_size row)a ->exists b len,(owns b len \/exists q,List.In q(old++fresh) /\table_address q<>tab /\instance_segments q b len) /\contained_word b len a) ->
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
withdrawal_scan_catalog_pair t bs pl rows n bo arr tx log buf cell directory floor.
Proof.
intros builder owns Group Catalog Cell Buf Code Member Slot M T K V Fit Query Run.
assert(ExtQuery:forall h os fs,List.Forall2(represents_block_row s bs)(block_rows++[account_index_table])os ->
List.Forall2(represents_block_row s tx)tx_rows fs ->instance_group s h owns(os++fs) ->
forall a,query_words key(record_key_size row)a ->exists b len,(owns b len \/False \/
exists q,List.In q(os++fs) /\table_address q<>tab /\instance_segments q b len) /\contained_word b len a).
{ intros h os fs X Y All a Q;destruct(Query h os fs X Y All a Q)as(b & len & R & W).
exists b,len;split;[tauto|exact W]. }
exact(proj1(withdrawal_catalog_owned_record_set_pair s t bs pl rows n bo arr tx log buf cell directory floor
in_block row tab key value ret (fun _ _=>False) Group Catalog Cell Buf Code Member Slot M T K V Fit ExtQuery
ltac:(intros;contradiction) ltac:(intros h os fs H X Y Gr i I b l c k FalsePiece;contradiction) Run)).
Qed.
End Qz1933.

Module Qz1934.
Import Qzd62.
Import Qz9ff.
Import Qza15.
Import Qz60f Qzb33 Qz46 Qzb34 Qzb1e.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz7e Qz19d Qz191 Qz5f9 Qz2f5 Qz5da Qz5fa Qz5f8 Qz634 Qz630 Qz5f5 Qz3a5 Qz4b8 Qz1 Qz40a Qz5d9 Qz5db ProtectedGlobal Qz6b7 Qz5f6 Qz2f4.
Import Parameters.
Import Qz99a Qz99b Qz99c Qz46c Qz5f2 Qz9b3 Qz8c Qz1a2 Qz7 Qz51 Qz7f Qz17.
Import Qz1a3 Qz516 Qz46b Qz9b4 Qz9bf Qz9c8 Qz4da Qz4d9 Qz4bf Qz4be Qz1d Qz19b Qz162 Qz4b Qz31f Qz316.
Import SourceSemantics.
Import Qz2ff Qz22 Qz43a Qz9cc Qz6b5 Qz6af Qz6b1 Qz6b0 Qz183 Qz655 Qz46 Qz431 Qz1d Qz973.
Import Qz9b5 Qz9c3 Qz681.
Import Qz9c4.
Import lemmas.
Import Qz437 Qzdb Qz1 Qz63 Qz7f Qz46 Qz9e6 Qz9e5.
Import Qz9ed Qz9e4 Qz46b Qz99b Qz9e2 Qz46c Qz792 Qza00 Qz384 Qz9a8 Qz431 Qz2ff Qz1a2 Qz194 Qz51.
Import Qza09 Qza0a Qza0b Qza02.
Import Qzb18 Qzb19.
Import Qzb35 Qzb1a.
Import Qzb36 Qzb37 Qzb51 Qzb93 Qzbd0 Qzb52 Qzb90 Qzb8f Qz7fa Qza14 Qz436.
Import Qzbd1 Qzbd4.
Import Qz31c Qzc6d Qzc76 Qzc77.
Import Qzc78 Qzca2 Qzca3 Qzc98 Qz2a0.
Import Qzca4 Qzcaa Qzca8 Qzcab Qz5ea Qz8c.
Import Qzcce Qzccf Qzc9a Qzc86 Qzc83 Qz248 Qz2c8 Qz511 Qz516 Qzc6c Qz5f Qz2f5.
Import Qzcd0 Qz1c7 Qza01.
Import Qzcd3 Qzcd2 Qz29d Qzcd6 Qzcdb.
Import Qzcdc Qzd24 Qzd25 Qzd26 Qzd27 Qzd28.
Import Qzd4a Qzd48 Qzd46 Qzd4b.
Import Qzd5c Qzd5d Qzce4 Qzce6 Qzce5 Qz50.
Import Qz9ec Qzc2f.
Import Qzd5e Qzc30 Qz9fd Qzced Qzcda Qzd5f Qzd54 Qzd57.
Import Qzc2d Qz889 Qzd60 Qz5c4.
Import Qz9f7 Qz66e Qz9fc Qz66d Qz67b.
Import alignment.
Import Qzd64 Qzd63 Qzd65 Qz993.
Import Qzd66 Qzd75 Qz6b3.
Import Qzd76.
Import Qzd82.
Import Qz176a Qzd6a Qzc30 Qz889.
Open Scope N_scope.
(* P5 head seed: the mark tables (ts+8, ts+40) differ from the six other transaction tables. *)
Lemma tx_slot_tables_apart {F}(s:state 64 F)bs pl rows n bo arr tx log builder w j a b:
active_block_transaction_tables s bs pl rows n bo arr tx log builder ->
List.In w[8;40] ->List.In j[16;32;48;64;24;56] ->gas_cell s tx w=Word a ->gas_cell s tx j=Word b ->a<>b.
Proof.
intros(hp & old & fresh & _ & _ & _ & _ & _ & _ & _ & _ & Tx & Unique & _)Iw Ij Ga Gb Eq;subst b.
rewrite map_app in Unique;apply List.NoDup_app_remove_l in Unique.
unfold tx_rows in Tx.
inversion Tx as[|? y1 ? ys1 R1 T1];subst;clear Tx.
inversion T1 as[|? y2 ? ys2 R2 T2];subst;clear T1.
inversion T2 as[|? y3 ? ys3 R3 T3];subst;clear T2.
inversion T3 as[|? y4 ? ys4 R4 T4];subst;clear T3.
inversion T4 as[|? y5 ? ys5 R5 T5];subst;clear T4.
inversion T5 as[|? y6 ? ys6 R6 T6];subst;clear T5.
inversion T6 as[|? y7 ? ys7 R7 T7];subst;clear T6.
inversion T7 as[|? y8 ? ys8 R8 T8];subst;clear T7.
inversion T8;subst;clear T8.
destruct R1 as((_ & G1) & _);destruct R2 as((_ & G2) & _);destruct R3 as((_ & G3) & _);destruct R4 as((_ & G4) & _);
destruct R5 as((_ & G5) & _);destruct R6 as((_ & G6) & _);destruct R7 as((_ & G7) & _);destruct R8 as((_ & G8) & _).
cbn[record_offset]in G1,G2,G3,G4,G5,G6,G7,G8.
cbn[map]in Unique.
repeat match goal with H:List.NoDup(_::_)|-_ =>apply List.NoDup_cons_iff in H as[? H] end.
cbn[List.In]in Iw,Ij.
destruct Iw as[<-|[<-|[]]];destruct Ij as[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]];
match goal with Ha:gas_cell s tx ?w=Word a,Hb:gas_cell s tx ?j=Word a |- _ =>
repeat match goal with G:gas_cell s tx w=Word(table_address ?y) |- _ =>rewrite G in Ha;injection Ha as Ha;clear G end;
repeat match goal with G:gas_cell s tx j=Word(table_address ?y) |- _ =>rewrite G in Hb;injection Hb as Hb;clear G end end;
subst a;cbn[List.In]in *;intuition congruence.
Qed.
End Qz1934.

Module Qz1935.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qz154e Qz1560 Qzde3 Qz993 Qzd6a Qzd82 Qz889 Qz6b5 Qz6b0 Qzd63 Qzd62 Qz9ec Qzc30 Qz50 Qz8c Qz17 Qz1d Qz5 Qz3 Qz7e Qz19d Qzdb Qz9fd Qzd66 Qzd64 Qz183 Qz1 Qz66d Qz67b.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import Qz1566 Qz1926 Qz192d Qz192e Qz192f Qz1930 Qz1931 Qz1932 Qz1933.

(* Pair (account + storage index) version of CatalogReadMark. *)

Import Qz176a Qz1934 Qz67b Qzd6a Qzc30.
(* P5 head seed: the 88-byte headers of the journal targets and the destruction and creation tables. *)
Definition journal_header {F}(s:state 64 F)(tx a:word 64):=
exists j tab,List.In j[16;32;48;64;24;56] /\gas_cell s tx j=Word tab /\contained_word tab 88 a.
Definition txh_or_older {F}(bs tx:word 64)(x y:state 64 F):=
forall a,(88<=w2n a /\w2n a+8<=w2n bs) \/contained_word tx 72 a \/journal_header x tx a ->memory y a=memory x a.
Lemma nodup_app_disjoint {A}(l1 l2:list A)x:List.NoDup(l1++l2) ->List.In x l1 ->List.In x l2 ->False.
Proof.
induction l1 as[|y ys IH];intros Nd I1 I2;[destruct I1|].
cbn in Nd;apply List.NoDup_cons_iff in Nd as(Ny & Nd).
destruct I1 as[<-|I1];[apply Ny;apply List.in_or_app;right;exact I2|exact(IH Nd I1 I2)].
Qed.
Lemma journal_row j:List.In j[16;32;48;64;24;56] ->exists r,List.In r tx_rows /\record_offset r=j.
Proof.
intros[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]];
[exists(Build_record_table 16 20 24 32)|exists(Build_record_table 32 20 24 8)|exists(Build_record_table 48 32 32 8)|exists(Build_record_table 64 52 56 8)|
exists(Build_record_table 24 52 56 32)|exists(Build_record_table 56 20 24 8)];
(split;[unfold tx_rows;cbn[List.In];tauto|reflexivity]).
Qed.
Lemma block_tx_tables_apart {F}(s:state 64 F)bs pl rows n bo arr tx log builder j a b:
active_block_transaction_tables s bs pl rows n bo arr tx log builder ->
List.In j[16;32;48;64;24;56] ->gas_cell s bs 72=Word a ->gas_cell s tx j=Word b ->a<>b.
Proof.
intros(hp & old & fresh & _ & _ & _ & _ & _ & _ & _ & Bl & Tx & Unique & _)Ij Ga Gb Eq;subst b.
destruct(row_binding_member s bs _ old account_index_table Bl ltac:(apply List.in_or_app;right;left;reflexivity))as(xs & q & ys & Eq1 & ((_ & Gq) & _)).
destruct(journal_row j Ij)as(r & Ir & Or).
destruct(row_binding_member s tx tx_rows fresh r Tx Ir)as(xs' & q' & ys' & Eq2 & ((_ & Gq') & _)).
change(gas_cell s bs 72=Word(table_address q))in Gq.
change(gas_cell s tx(record_offset r)=Word(table_address q'))in Gq';rewrite Or in Gq'.
rewrite Ga in Gq;rewrite Gb in Gq';injection Gq as Hq;injection Gq' as Hq'.
rewrite map_app in Unique;apply(nodup_app_disjoint _ _ a Unique).
- rewrite Hq,Eq1;apply in_map;apply List.in_elt.
- rewrite Hq',Eq2;apply in_map;apply List.in_elt.
Qed.
Theorem catalog_read_mark_headers {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell directory floor
(block:bool) addr:
let builder:=BuilderKeyBuffer buf in
mapped s ->active_block_transaction_tables s bs pl rows n bo arr tx log builder ->
withdrawal_scan_catalog_pair s bs pl rows n bo arr tx log buf cell directory floor ->
w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(block_key_address bs)+52<=w2n tx ->
sourceBase<=w2n addr ->w2n addr+20<=w2n bs ->has_word s(strlit "addr")addr ->
evaluate(catalog_read_mark block,s)=(None,t) ->
active_block_transaction_tables t bs pl rows n bo arr tx log builder /\
withdrawal_scan_catalog_pair t bs pl rows n bo arr tx log buf cell directory floor /\
(forall b len a,plus_tx_record(withdrawal_block_regions bs pl rows n log bo arr builder tx)tx b len ->contained_word b len a ->memory t a=memory s a) /\
(forall a,journal_header s tx a ->memory t a=memory s a).
Proof.
intros builder M Group Catalog Cell Buf Key Lo Near Addr Run.
set(row:=if block then account_index_table else Build_record_table 8 20 24 32).
set(base:=if block then bs else tx).
set(kind:=if block then BlockRead else TransactionRead).
set(specs:=if block then block_rows++[account_index_table] else tx_rows).
pose proof Group as(hp & old & fresh & Ptr & A & Limit & BsEnd & TxEnd & Bs & Ts & Bl & Tr & _).
assert(Width:record_key_size row=20)by(destruct block;reflexivity).
assert(Member:List.In row specs)by(destruct block;[apply in_or_app;right;left;reflexivity|left;reflexivity]).
assert(Selected:exists r,leaf_table_slot s base(record_offset row)(table_address r)).
{ destruct block;cbn[base specs]in *.
- destruct(row_binding_member s bs _ _ row Bl Member)as(xs & r & ys & _ & S & _);exists r;exact S.
- destruct(row_binding_member s tx _ _ row Tr Member)as(xs & r & ys & _ & S & _);exists r;exact S. }
destruct Selected as(r & Slot).
assert(Dest:eval s(writer_field kind)=Some(ValWord(table_address r))).
{ destruct block;cbn[kind base row]in *.
- exact(withdrawal_field_value s "bs" bs 72 (table_address r) Bs Slot).
- exact(withdrawal_field_value s "ts" tx 8 (table_address r) Ts Slot). }
change(evaluate(withdrawal_write_call kind (Var Local(strlit "addr"))(Const(n2w 1)),s)=(None,t))in Run.
destruct(ordinary_call_exit _ _ _ _ _ Run Logic.I)as(vs & pc & ls & sh & v & last & Args & Look & Eval & _ & ->).
change(extra.OPT_MMAP(eval s)[writer_field kind;Var Local(strlit "addr");Const(n2w 1)]=Some vs)in Args.
cbn[extra.OPT_MMAP eval]in Args;unfold has_word in Addr;rewrite Dest,Addr in Args;injection Args as <-.
unfold lookup_code in Look;rewrite(proj1 M),(withdrawal_writer_lookup kind)in Look.
destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
assert(Eq:writer_body kind=function_body guestFn_htab_set)by(destruct block;reflexivity);rewrite Eq in Eval.
lazymatch type of Eval with evaluate(_,?st)=_=>set(en:=st)in * end.
assert(Same:state_frame en=state_frame s)by(reflexivity).
assert(Ge:active_block_transaction_tables en bs pl rows n bo arr tx log builder)by(exact Group).
pose proof(withdrawal_scan_catalog_frame_pair s en bs pl rows n bo arr tx log buf cell directory floor Same Catalog)as Ce.
assert(De:gas_cell en base(record_offset row)=Word(table_address r))by(exact(proj2 Slot)).
assert(Fit:w2n addr+record_key_size row<=dimword 64)by(rewrite Width;pose proof(w2n_lt bs);lia).
set(owns:=plus_tx_record(withdrawal_block_regions bs pl rows n log bo arr builder tx)tx).
assert(Query:forall a,query_words addr(record_key_size row)a ->exists b len,owns b len /\contained_word b len a).
{ intros a In;rewrite Width in In.
refine(preblock_query_covered bs pl rows n log bo arr builder tx addr 20 ltac:(unfold sourceBase in Lo;lia)
Near ltac:(pose proof(w2n_lt hp);lia) a In). }
assert(Tab:has_word en(strlit "t")(table_address r))by(destruct block;reflexivity).
assert(K:has_word en(strlit "key")addr)by(destruct block;reflexivity).
assert(V:has_word en(strlit "value")(n2w 1))by(destruct block;reflexivity).
destruct(active_record_set_with_peer_headers en last bs pl rows n bo arr tx log builder block row _ addr(n2w 1)v Ge Member De M Tab K V Fit Query Eval)as(Tables & Peer & Keep).
split;[exact Tables|split].
- apply(withdrawal_scan_catalog_frame_pair last (set_locals(locals s)last)bs pl rows n bo arr tx log buf cell directory floor eq_refl).
refine(withdrawal_catalog_record_set_pair en last bs pl rows n bo arr tx log buf cell directory floor block row _ addr(n2w 1)v
Ge Ce Cell Buf Key Member De M Tab K V Fit _ Eval).
intros h xs ys B T G a Inside;destruct(Query a Inside)as(b & len & R & W);exists b,len;exact(conj(or_introl R)W).
- split;[exact Keep|].
intros a(j & tab & Ij & Gj & Cj).
destruct(journal_row j Ij)as(r' & Ir & Or).
apply(Peer r' tab a Ir);[rewrite Or;exact Gj| |exact Cj].
intro SameTab;subst tab.
destruct block;cbn[row base]in De.
+ exact(block_tx_tables_apart s bs pl rows n bo arr tx log builder j _ _ Group Ij De Gj eq_refl).
+ exact(tx_slot_tables_apart s bs pl rows n bo arr tx log builder 8 j _ _ Group ltac:(left;reflexivity) Ij De Gj eq_refl).
Qed.
Theorem catalog_address_read_mark_txh {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell directory floor
(block:bool) addr:
let builder:=BuilderKeyBuffer buf in
mapped s ->active_block_transaction_tables s bs pl rows n bo arr tx log builder ->
withdrawal_scan_catalog_pair s bs pl rows n bo arr tx log buf cell directory floor ->
w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(block_key_address bs)+52<=w2n tx ->
sourceBase<=w2n addr ->w2n addr+20<=w2n bs ->has_word s(strlit "addr")addr ->
evaluate(catalog_read_mark block,s)=(None,t) ->
active_block_transaction_tables t bs pl rows n bo arr tx log builder /\
withdrawal_scan_catalog_pair t bs pl rows n bo arr tx log buf cell directory floor /\
txh_or_older bs tx s t.
Proof.
intros builder M Group Catalog Cell Buf Key Lo Near Addr Run.
destruct(catalog_read_mark_headers s t bs pl rows n bo arr tx log buf cell directory floor block addr
M Group Catalog Cell Buf Key Lo Near Addr Run)as(Tables & Final & Keep & Hd).
split;[exact Tables|split;[exact Final|]].
intros a[(Low & Early)|[In|H]];[| |exact(Hd a H)].
- apply(Keep(n2w 88)(w2n bs+80-88)a).
+ left;unfold withdrawal_block_regions;right;right;right;right;right;split;reflexivity.
+ unfold contained_word;change(w2n(n2w 88:word 64))with 88;lia.
- exact(Keep tx 72 a(or_intror(conj eq_refl eq_refl))In).
Qed.
End Qz1935.

Module Qz1936.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qz154e Qz1560 Qzde3 Qz993 Qzd6a Qzd82 Qz889 Qz6b5 Qz6b0 Qzd63 Qzd62 Qz9ec Qzc30 Qz50 Qz8c Qz17 Qz1d Qz5 Qz3 Qz7e Qz19d Qzdb Qz9fd Qzd66 Qzd64 Qz183 Qz1 Qz66d Qz67b.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import Qz1566 Qz1926 Qz192d Qz192e Qz192f Qz1930 Qz1931 Qz1932 Qz1933.

(* Pair (account + storage index) version of CatalogReadMark. *)

Import Qz1935 Qz9f7 Qz9fd Qz162 Qz680.
(* P5 head seed: layout of the journal-target headers under the active tables. *)
Lemma journal_header_layout {F}(s:state 64 F)bs pl rows n bo arr tx log builder j tab:
active_block_transaction_tables s bs pl rows n bo arr tx log builder ->List.In j[16;32;48;64;24;56] ->gas_cell s tx j=Word tab ->
exists hp,heap_ptr_at s hp /\88<=w2n tab /\w2n tab+88<=w2n hp /\
forall b len,plus_tx_record(withdrawal_block_regions bs pl rows n log bo arr builder tx)tx b len ->segment_apart b len tab 88.
Proof.
intros G Ij Gj.
pose proof G as(hp & old & fresh & H & _ & _ & _ & _ & _ & _ & _ & Tx & _ & Gr & _).
destruct(journal_row j Ij)as(r & Ir & Or).
destruct(row_binding_member s tx tx_rows fresh r Tx Ir)as(xs & q & ys & Eq & ((_ & Gq) & _)).
change(gas_cell s tx(record_offset r)=Word(table_address q))in Gq;rewrite Or,Gj in Gq;injection Gq as Tq.
assert(Iq:List.In q(old++fresh))by(apply List.in_or_app;right;rewrite Eq;apply List.in_elt).
destruct(proj1 Gr q Iq)as((Base & Width & Str & Rep) & Apart).
assert(Seg:instance_segments q(table_address q)88)by(left;split;reflexivity).
destruct(table_contents_segments s hp _ _ _ _ Rep Base Str _ _ Seg)as(Lo & _ & Hi).
exists hp;rewrite Tq;refine(conj H(conj Lo(conj Hi _))).
intros b len O;exact(Apart b len _ _ O Seg).
Qed.
End Qz1936.

Module Qz1937.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qz154e Qz1560 Qzde3 Qz993 Qzd6a Qzd82 Qz889 Qz6b5 Qz6b0 Qzd63 Qzd62 Qz9ec Qzc30 Qz50 Qz8c Qz17 Qz1d Qz5 Qz3 Qz7e Qz19d Qzdb Qz9fd Qzd66 Qzd64 Qz183 Qz1 Qz66d Qz67b.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import Qz1566 Qz1926 Qz192d Qz192e Qz192f Qz1930 Qz1931 Qz1932 Qz1933.

(* Pair (account + storage index) version of CatalogReadMark. *)

Import Qz1935 Qz1936 Qz9f7 Qz9fd Qz162 Qz680 Qzd77 Qzd6b Qze5 Qz46 Qz16df Qz4b Qzc30 Qz889.
Import Parameters.
(* P5 head seed: journal-target headers against the message tables and the child frame. *)
Lemma header_msg_layout {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first owns a:
(forall b len,message_table_regions bs pl rows n bo arr tx log builder fence first b len ->owns b len) ->
message_tables_owning s bs tx msg fence first owns ->journal_header s tx a ->
w2n a+8<=scratchStart /\(forall off,off+8<=176 ->a<>(msg+n2w off)%w).
Proof.
intros Cover(hp & old & fresh & warm & H & _ & Lim & _ & TF & FM & MF & FH & _ & Ts & _ & Tx & _ & Group & _ & Bounds)(j & tb & Ij & Gj & Ca).
destruct(journal_row j Ij)as(r & Ir & Or).
destruct(row_binding_member s tx tx_rows fresh r Tx Ir)as(xs & q & ys & Eq & ((_ & Gq) & _)).
change(gas_cell s tx(record_offset r)=Word(table_address q))in Gq;rewrite Or,Gj in Gq;injection Gq as Tq.
assert(Iq:List.In q((old++fresh)++warm))by(apply List.in_or_app;left;apply List.in_or_app;right;rewrite Eq;apply List.in_elt).
destruct(proj1 Group q Iq)as((Base & Width & Str & Rep) & Apart).
assert(Seg:instance_segments q(table_address q)88)by(left;split;reflexivity).
destruct(table_contents_segments s hp _ _ _ _ Rep Base Str _ _ Seg)as(Lo & _ & Hi).
assert(Mreg:owns fence(w2n first-w2n fence))by(apply Cover;right;auto).
pose proof(Apart _ _ _ _ Mreg Seg)as Sep;unfold segment_apart in Sep.
pose proof limit_scratch;rewrite<-Tq in *;destruct Ca as[C1 C2].
split;[lia|].
intros off Off Eq';apply(f_equal w2n)in Eq';rewrite frame_slot_offset in Eq' by(pose proof(w2n_lt hp);lia);lia.
Qed.
Lemma header_child_apart {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first owns a child:
(forall b len,message_table_regions bs pl rows n bo arr tx log builder fence first b len ->owns b len) ->
message_tables_owning s bs tx msg fence first owns ->journal_header s tx a ->frame_record child ->
forall off,off<=280 ->a<>(child+n2w off)%w.
Proof.
intros Cover O Ha(Lo & Hi & _)off Off Eq.
destruct(header_msg_layout s bs pl rows n bo arr tx log builder msg fence first owns a Cover O Ha)as(Sc & _).
apply(f_equal w2n)in Eq;change scratchEnd with 2965299200 in Hi.
rewrite frame_slot_offset in Eq by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
End Qz1937.

Module Qz1938.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qz154e Qzd6a Qzd62 Qz1545 Qz14e8 Qz14e7 Qz151b Qz14d5 Qzde7 Qzd66 Qzd64 Qzd63 Qzc2d Qz9fd Qz67b Qz9f7 Qz14e9 Qz14be Qz13e7 Qz151c Qz17 Qz1d Qz5 Qz3 Qz7e Qz19d Qz2ff Qz1a3 Qz162 Qz4b Qz9c4 Qz1 Qz1550 Qz1551.
Open Scope N_scope.

Import Qz1557 Qz1926 Qz192d Qz192e Qz192f Qz1930 Qz1931 Qz1932 Qz1933.

(* Pair (account + storage index) version of ActiveCatalogAllocation. *)

Theorem active_catalog_older_frame_before_pair {F}(s t:state 64 F)hp top bs pl rows n bo arr tx log buf cell directory floor ceiling:
let builder:=BuilderKeyBuffer buf in
mapped s ->active_block_transaction_tables s bs pl rows n bo arr tx log builder ->
withdrawal_catalog_before_pair s bs pl rows n bo arr tx log buf cell directory floor ceiling ->
heap_ptr_at s hp ->heap_ptr_at t top ->aligned 3 top ->w2n hp<=w2n top<=w2n heap_limit ->
memaddrs t=memaddrs s ->be t=be s ->older_words s t hp ->
(forall k,List.In k [strlit "bs";strlit "ts";strlit "bal_accounts";builder_index_name false;builder_index_name true] ->
FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->
active_block_transaction_tables t bs pl rows n bo arr tx log builder /\
withdrawal_catalog_before_pair t bs pl rows n bo arr tx log buf cell directory floor ceiling.
Proof.
intros builder M Group (h & parts & records & zones & Dir & Snap & Ix & Floor & Bound & Regions & Reads)
OldHp NewHp Align Span Dom Byte Words Names.
pose proof(proj1 Dir)as H;unfold heap_ptr_at in H,OldHp;rewrite OldHp in H;injection H as <-.
pose proof Group as(h & old & fresh & Ptr & _ & _ & BsEnd & TxEnd & _ & _ & _ & _ & _ & Gr & Range).
unfold heap_ptr_at in Ptr;rewrite OldHp in Ptr;injection Ptr as <-.
assert(Region:plus_tx_record(withdrawal_block_regions bs pl rows n log bo arr builder tx)tx bs 80)
by(left;left;auto).
pose proof(proj1(Range bs 80 Region))as BsLow.
assert(TxLow:88<=w2n tx).
{ exact(proj1(Range tx 72 ltac:(right;auto))). }
assert(HighWords:forall a,w2n bs<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a)
by(intros a L R;apply Words;lia).
assert(B:FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs"))
by(apply Names;left;reflexivity).
assert(T:FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts"))
by(apply Names;right;left;reflexivity).
assert(DirectoryKeep:forall b len,directory_read_piece s hp directory parts records zones b len ->
forall a,contained_word b len a ->memory t a=memory s a).
{ intros b len Part a (Lo & End).
destruct(directory_piece_bounds s hp directory parts records zones Dir b len Part)as(Begin & _ & Max).
apply Words;lia. }
assert(IndexName:FLOOKUP(globals t)(builder_index_name false)=FLOOKUP(globals s)(builder_index_name false))
by(apply Names;right;right;right;left;reflexivity).
assert(IndexNameS:FLOOKUP(globals t)(builder_index_name true)=FLOOKUP(globals s)(builder_index_name true))
by(apply Names;right;right;right;right;left;reflexivity).
split.
- exact(active_table_frame s t bs pl rows n bo arr tx log builder hp top Group OldHp NewHp Align Span B T Dom Byte HighWords).
- exists top,parts,records,zones;split.
+ refine(catalog_directory_piece_frame s t hp top directory parts parts records zones Dir M Dom Byte NewHp
(proj1 Span)(or_introl eq_refl) _ _).
* apply Names;right;right;left;reflexivity.
* exact DirectoryKeep.
+ split.
* refine(proj1(catalog_snapshot_after_growth s t hp top bs pl rows n bo arr tx log builder parts records zones parts records zones
Snap (directory_growth_refl _ _ _ _) (proj1 Span) ltac:(pose proof(w2n_lt hp);lia) ltac:(pose proof(w2n_lt hp);lia) Dom Byte _ _ _)).
-- split;[exact Dom|intros a (L & R);apply Words;lia].
-- split;[exact Dom|intros a (L & R);apply Words;lia].
-- intros xs ys X Y All r b len a Mem Seg (Lo & End).
destruct(proj1(proj1 All r Mem))as(Base & Width & Wide & Live).
destruct(table_contents_segments _ _ _ _ _ _ Live Base Wide b len Seg)as(Begin & _ & Max).
apply Words;lia.
* split.
-- exact(separated_index_older_frame_pair s t bs pl rows n bo arr tx log builder hp top buf parts records zones
Group OldHp NewHp Align Span B T Dom Byte HighWords IndexName IndexNameS Ix).
-- split;[exact Floor|split;[lia|split;[exact Regions|]]].
destruct Snap as(os & fs & Block & Tx & Full & _).
destruct(proj1 Ix hp os fs OldHp Block Tx Full)as(index & Global & _ & _ & Ready & _).
destruct(proj1(proj2 Ix) hp os fs OldHp Block Tx Full)as(sindex & SGlobal & _ & _ & SReady & _).
refine(catalog_reads_before_frame_pair s t hp top directory parts parts records zones ceiling index sindex
Dir Reads DirectoryKeep Global IndexName Ready _ SGlobal IndexNameS SReady _).
{ pose proof Ready as(Base & Width & Wide & Content).
split;[exact Base|split;[exact Width|split;[exact Wide|]]].
apply(table_contents_frame s t hp top _ _ _ (table_lanes index) _ Content
(proj1 Span) Width eq_refl Dom Byte).
intros b len a Seg (Lo & End).
destruct(table_contents_segments _ _ _ _ _ _ Content Base Wide b len Seg)as(Begin & _ & Max).
apply Words;lia. }
{ pose proof SReady as(Base & Width & Wide & Content).
split;[exact Base|split;[exact Width|split;[exact Wide|]]].
apply(table_contents_frame s t hp top _ _ _ (table_lanes sindex) _ Content
(proj1 Span) Width eq_refl Dom Byte).
intros b len a Seg (Lo & End).
destruct(table_contents_segments _ _ _ _ _ _ Content Base Wide b len Seg)as(Begin & _ & Max).
apply Words;lia. }
Qed.
Theorem active_catalog_older_frame_pair {F}(s t:state 64 F)hp top bs pl rows n bo arr tx log buf cell directory floor:
let builder:=BuilderKeyBuffer buf in
mapped s ->active_block_transaction_tables s bs pl rows n bo arr tx log builder ->
withdrawal_scan_catalog_pair s bs pl rows n bo arr tx log buf cell directory floor ->
heap_ptr_at s hp ->heap_ptr_at t top ->aligned 3 top ->w2n hp<=w2n top<=w2n heap_limit ->
memaddrs t=memaddrs s ->be t=be s ->older_words s t hp ->
(forall k,List.In k [strlit "bs";strlit "ts";strlit "bal_accounts";builder_index_name false;builder_index_name true] ->
FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->
active_block_transaction_tables t bs pl rows n bo arr tx log builder /\
withdrawal_scan_catalog_pair t bs pl rows n bo arr tx log buf cell directory floor.
Proof.
intros builder M Group Catalog OldHp NewHp Align Span Dom Byte Words Names.
pose proof(withdrawal_catalog_before_seed_pair s hp bs pl rows n bo arr tx log buf cell directory floor
(w2n hp) Catalog OldHp (N.le_refl _))as Before.
destruct(active_catalog_older_frame_before_pair s t hp top bs pl rows n bo arr tx log buf cell directory floor
(w2n hp) M Group Before OldHp NewHp Align Span Dom Byte Words Names)as(Updated & Bound).
exact(conj Updated(withdrawal_catalog_before_forget_pair t bs pl rows n bo arr tx log buf cell directory floor _ Bound)).
Qed.
Import Qz510 Qz684 Qz43d Qz319 Qz31f Qz1ad Qzae9 Qz1556 Qz1471 Qz50 Qz436 Qz2f5 Qzde9.
Example empty_storage_global:
forallb(fun k=>forallb(Qz2f5.entry_ok k empty_account_family)(functions guestAst) &&
keeps_key k empty_account_family empty_sender_call)[builder_index_name true]=true.
Proof. vm_compute;reflexivity. Qed.
Theorem returning_empty_account_catalog_pair {F}(start s t:state 64 F)bs pl rows n bo arr tx log buf cell directory floor:
let builder:=BuilderKeyBuffer buf in
mapped start ->base_addr start=n2w sourceBase ->reached Qz1d.entry_call start empty_sender_call s ->
active_block_transaction_tables s bs pl rows n bo arr tx log builder ->
withdrawal_scan_catalog_pair s bs pl rows n bo arr tx log buf cell directory floor ->
w2n sponge_frontier<=w2n bs ->evaluate(empty_sender_call,s)=(None,t) ->
active_block_transaction_tables t bs pl rows n bo arr tx log builder /\
withdrawal_scan_catalog_pair t bs pl rows n bo arr tx log buf cell directory floor.
Proof.
intros builder M B At Group Catalog Front Run.
pose proof Group as(hp & old & fresh & Ptr & A & Limit & BsEnd & TxEnd & _).
destruct(returning_empty_account_heap_frame start s t hp M B At Ptr A Limit ltac:(lia) Run)
as(top & [Old New Align Span _ _ Domain Byte Keep] & Names).
assert(NamesS:forall k,List.In k [strlit "bs";strlit "ts";strlit "bal_accounts";builder_index_name false;builder_index_name true] ->FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros k In;assert(In2:List.In k([strlit "bs";strlit "ts";strlit "bal_accounts";builder_index_name false]++[builder_index_name true]))by exact In.
destruct(List.in_app_or _ _ k In2)as[I|[<-|[]]];[exact(Names k I)|].
pose proof empty_storage_global as Keys;cbn[forallb]in Keys;rewrite Bool.andb_true_r in Keys;apply andb_true_iff in Keys as(OK & Key).
exact(run_keeps_key _ _ OK (empty_sender_call,s)(proj1(path_mapped _ _ _ _ M At))Key _ _ Run). }
exact(active_catalog_older_frame_pair s t hp top bs pl rows n bo arr tx log buf cell directory floor
(path_mapped _ _ _ _ M At) Group Catalog Old New Align Span Domain Byte (fun a _ H=>Keep a H) NamesS).
Qed.
End Qz1938.

Module Qz1939.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1566 Qz154e Qz1543 Qz1545 Qz14e9 Qz14e7 Qz14be Qzd62 Qzd6a Qz151c Qz14f2 Qz9ec Qzde3 Qz993 Qzde5 Qzcfa Qz9b7 Qz9ff Qz50 Qz684 Qza12 Qz7 Qz146f Qz29d Qz22 Qz436 Qz9e3 Qz1544 Qze63 Qz60f Qz2a0 Qz5 Qz3 Qz19d Qz7e Qz1 Qz17 Qz1d Qz2ff Qz1a3.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation opt:=(function_body guestFn_get_account_optional).

Import Qz1567 Qz1926 Qz192d Qz192e Qz192f Qz1930 Qz1931 Qz1932 Qz1933 Qz1938.

(* Pair (account + storage index) version of CatalogOptionalActive. *)

Section ActiveAccountLookup.
Context (bs pl rows count bo arr tx log buf cell directory:word64)(floor:N).
Hypothesis CellFit:w2n cell+8<=w2n bs.
Hypothesis BufFit:w2n buf+64<=w2n tx.
Hypothesis KeyFit:w2n(block_key_address bs)+52<=w2n tx.
Local Abbreviation builder := (BuilderKeyBuffer buf).
Local Definition active_catalog_pair {F}(s:state 64 F):=
active_block_transaction_tables s bs pl rows count bo arr tx log builder /\
withdrawal_scan_catalog_pair s bs pl rows count bo arr tx log buf cell directory floor.
Lemma active_catalog_at_frame_pair {F}(s t:state 64 F):state_frame t=state_frame s ->active_catalog_pair s ->active_catalog_pair t.
Proof.
intros Frame (Group & Catalog);split.
- change(active_block_transaction_tables(state_frame t)bs pl rows count bo arr tx log builder);rewrite Frame;exact Group.
- exact(withdrawal_scan_catalog_frame_pair s t bs pl rows count bo arr tx log buf cell directory floor Frame Catalog).
Qed.
Local Abbreviation AtFrame := active_catalog_at_frame_pair.




End ActiveAccountLookup.
End Qz1939.

Module Qz193a.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1567 Qz1557 Qzae9 Qzc2c Qz1471 Qz437 Qz60 Qz1566 Qz154e Qz1543 Qz1545 Qzde9 Qz14e9 Qz14e7 Qz14be Qzd62 Qzd6a Qz151c Qz14f2 Qz9ec Qzde3 Qz993 Qzde5 Qz9b7 Qz9ff Qz50 Qz684 Qza12 Qz146f Qz29d Qz22 Qz436 Qz9e3 Qz1544 Qze63 Qz60f Qz2a0 Qz5 Qz3 Qz19d Qz7e Qz1 Qz17 Qz1d Qz2ff Qz1a3.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import Qz1568 Qz1926 Qz192d Qz192e Qz192f Qz1930 Qz1931 Qz1932 Qz1933 Qz1938 Qz1939.

(* Pair (account + storage index) version of CatalogAccountActive. *)

Section ActiveAccountLookup.
Context (bs pl rows count bo arr tx log buf cell directory:word64)(floor:N).
Hypothesis CellFit:w2n cell+8<=w2n bs.
Hypothesis BufFit:w2n buf+64<=w2n tx.
Hypothesis KeyFit:w2n(block_key_address bs)+52<=w2n tx.
Local Abbreviation builder := (BuilderKeyBuffer buf).
Local Definition active_catalog_pair {F}(s:state 64 F):=
active_block_transaction_tables s bs pl rows count bo arr tx log builder /\
withdrawal_scan_catalog_pair s bs pl rows count bo arr tx log buf cell directory floor.
Local Abbreviation AtFrame := (active_catalog_at_frame_pair bs pl rows count bo arr tx log buf cell directory floor).


End ActiveAccountLookup.
End Qz193a.

Module Qz193b.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1568 Qz1134 Qz1521 Qz14f3 Qz14d5 Qzced Qz99a Qz99b Qz6b7 Qz2f5 Qzcef Qz147d Qzd56 Qz1569 Qz46b Qz1567 Qz1557 Qzae9 Qzc2c Qz1471 Qz437 Qz1566 Qz154e Qz1543 Qz1545 Qz14e9 Qz14e7 Qz14be Qzd62 Qzd6a Qz151c Qz14f2 Qz9ec Qzde3 Qz993 Qzde5 Qz9b7 Qz9ff Qz50 Qz684 Qza12 Qz146f Qz29d Qz22 Qz436 Qz9e3 Qz1544 Qze63 Qz60f Qz2a0 Qz5 Qz3 Qz19d Qz7e Qz1 Qz17 Qz1d Qz2ff Qz1a3.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.


Import Qz156a Qz1926 Qz192d Qz192e Qz192f Qz1930 Qz1931 Qz1932 Qz1933 Qz1938 Qz1939 Qz193a.

(* Pair (account + storage index) version of CatalogExternalCode. *)

Section ExternalCode.
Context (bs pl rows count bo arr tx log buf cell directory:word64)(floor:N).
Hypothesis CellFit:w2n cell+8<=w2n bs.
Hypothesis BufFit:w2n buf+64<=w2n tx.
Hypothesis KeyEarly:w2n(block_key_address bs)+64<=w2n arr+128.
Hypothesis ArrEnd:w2n arr+128<=w2n tx.
Local Abbreviation builder := (BuilderKeyBuffer buf).
Local Definition active_catalog_pair {F}(s:state 64 F):=
active_block_transaction_tables s bs pl rows count bo arr tx log builder /\
withdrawal_scan_catalog_pair s bs pl rows count bo arr tx log buf cell directory floor.
Local Abbreviation AtFrame := (active_catalog_at_frame_pair bs pl rows count bo arr tx log buf cell directory floor).
Local Abbreviation code_body := (function_body guestFn_get_code).




End ExternalCode.
End Qz193b.

Module Qz193c.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Qz1436 Qz143f Qzd66 Qz6af Qz889 Qzc30 Qz9fd Qzc2d Qz9f7 Qz46 Qz67b Qz1227 Qz6b0.
Open Scope N_scope.
Import Parameters.
Import Qzd62.
Import Qzd5f Qzcda Qzd6c Qz13e7 Qzd63 Qz1441 Qz9fa Qzd78 Qz5c4.
Import Qz1442.
Theorem initialized_builder_index_pair {F}(s:state 64 F)lo buf hp:
sourceBase<=w2n lo ->w2n buf+64<=w2n hp ->initialized_builder_tables s lo buf builder_rows ->
exists account storage (cut:word 64),
FLOOKUP(globals s)(builder_index_name false)=Some(ValWord(table_address account)) /\
FLOOKUP(globals s)(builder_index_name true)=Some(ValWord(table_address storage)) /\
table_bytes account=28 /\table_bytes storage=60 /\instance_ready s hp account /\instance_ready s hp storage /\
(forall b n,instance_segments account b n ->w2n lo<=w2n b /\w2n b+n<=w2n cut) /\
(forall b n,instance_segments storage b n ->w2n cut<=w2n b /\w2n b+n<=w2n buf).
Proof.
intros Low Fit (acct & _ & A & _ & stor & NameA & B & Ea & stop & NameS & C & Es & End).
change(w2n stop<=w2n buf)in End.
destruct(empty_row_instance s acct stor (Build_record_table 0 28 32 32) ltac:(lia)
ltac:(split;[change(table_key_width 28);unfold table_key_width;tauto|split;[vm_compute;discriminate|reflexivity]]) Ea)
as(ra & AddrA & SizeA & _ & ReadyA).
destruct(empty_row_instance s stor stop (Build_record_table 0 60 64 32) ltac:(lia)
ltac:(split;[change(table_key_width 60);unfold table_key_width;tauto|split;[vm_compute;discriminate|reflexivity]]) Es)
as(rs & AddrS & SizeS & _ & ReadyS).
assert(Lift:forall r h,instance_ready s h r ->w2n h<=w2n hp ->instance_ready s hp r).
{ intros r h (Base & Width & Wide & Content) Below;split;[exact Base|split;[exact Width|split;[exact Wide|]]].
refine(table_contents_frame s s h hp _ _ _ (table_lanes r) _ Content Below Width eq_refl eq_refl eq_refl _);reflexivity. }
exists ra,rs,stor;split;[rewrite AddrA;exact NameA|split;[rewrite AddrS;exact NameS|]].
split;[exact SizeA|split;[exact SizeS|split;[apply(Lift _ _ ReadyA);lia|split;[apply(Lift _ _ ReadyS);lia|]]]].
split;intros b n Seg.
- destruct(instance_span s stor ra b n ReadyA Seg)as(L & H);rewrite AddrA in L;lia.
- destruct(instance_span s stop rs b n ReadyS Seg)as(L & H);rewrite AddrS in L;lia.
Qed.
End Qz193c.

Module Qz193d.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Qzd62.
Import Qz1435 Qzd65 Qz9fd Qzc2d Qz9f7 Qz67b Qz183 Qz162 Qz46 Qzd64 Qzd63 Qz889 Qzc30 Qz6b3 Qzd66 Qz6b0 Qz6b5 Qzd76 Qzd6a Qzdb Qz17 Qz1d Qz7e Qz19d Qz1a3 Qz50 Qz2ff Qz1 Qz4b Qz3 Qz5 Qz2f5 Qz942 Qz992.
Open Scope N_scope.
Local Abbreviation union_body := (function_body guestFn_htab_union_into).
Import alignment.
Import Qzde7 Qzd60.
Import Parameters.
Import Qz1436 Qz143f Qz1467 Qz5f7 Qz1490 Qz149c Qz39b Qz316 Qz5dd Qz2f5 Qz1ad Qz43d Qz31f Qz319 Qzc77 Qz31a Qz5f Qz1d Qz31c Qz436 Qz78e Qz5f6 Qzcef Qzb06 Qz2f4 Qz99a Qz5f9 Qz1460 Qz149d Qz51.
Import Qz149e Qz13e6 Qz13e7 Qz1458 Qz1499 Qz1440 Qz1227 Qzd6c Qz1457 Qz13e3.
Local Abbreviation setter:=(function_body guestFn_htab_set).
Import Qz1441 Qz14a0 Qz63d Qz634.
Import Qz14a1 Qz14a3 Qzdea Qzd78 Qzdf8 Qz1c8 Qz67b Qz2f5.
Import Qz14a4 Qz1517 Qz1518 Qz1519 Qzd5f Qz43b Qz5d5 Qz654.
Import Qz151a Qz14a5 Qz150d.
Import Qz14e8 Qz14e7 Qz14be Qz1430 Qz1429 Qz14d5 Qz14ef Qz151b Qz14f2 Qz14f1 Qz1514.
Import Qz14f0.
Import Qz151c Qz1926 Qz1654.
Import Qz192b Qz1656 Qzefa Qz1444 Qz13e7.


Import Qz192c Qzd63 Qzcda Qz193c Qzd62 Qz1443.

(* Storage twin of initialized_builder_index_row: right after bal_init, while the block group still
   protects the whole builder arena [builder, hp), the bal_idx_stor instance is apart from the block
   prefix, the would-be transaction record at hp, every group member and the key buffer. *)
Theorem initialized_storage_index_row {F}(s:state 64 F)bs pl rows n log bo arr builder hp buf members:
sourceBase<=w2n bs ->w2n bs+80<=w2n builder ->w2n buf+64<=w2n hp ->
initialized_builder_tables s builder buf builder_rows ->
instance_group s hp(withdrawal_block_regions bs pl rows n log bo arr (BuilderArena builder) hp)members ->
exists r,FLOOKUP(globals s)(builder_index_name true)=Some(ValWord(table_address r)) /\
table_bytes r=60 /\w2n builder<=w2n(table_address r) /\instance_ready s hp r /\apart_from(builder_protected_segments bs hp members)r /\
apart_from(fun b len=>b=buf /\len=64)r.
Proof.
intros Low Before Fit Tables Group.
destruct(initialized_builder_index_pair s builder buf hp ltac:(unfold sourceBase in *;lia) Fit Tables)
as(ac & st & cut & Na & Ns & Wa & Ws & Ra & Rs & Sa & Ss).
assert(Order:w2n cut<=w2n buf).
{ pose proof Rs as(_ & _ & _ & C).
destruct(table_contents_segments s hp _ _ _ _ C(proj1 Rs)(proj1(proj2(proj2 Rs)))(table_address st)88)as(_ & _ & _).
- left;split;reflexivity.
- destruct(Ss(table_address st)88 ltac:(left;split;reflexivity));lia. }
assert(Floor:forall b len,instance_segments st b len ->w2n builder<=w2n b /\w2n b+len<=w2n buf).
{ intros b len Seg;destruct(Ss b len Seg);destruct(Sa(table_address ac)88 ltac:(left;split;reflexivity));lia. }
assert(Slab:withdrawal_block_regions bs pl rows n log bo arr (BuilderArena builder)hp builder(w2n hp-w2n builder))
by(unfold withdrawal_block_regions;cbn[builder_end builder_base];tauto).
exists st;split;[exact Ns|split;[exact Ws|split;[destruct(Floor(table_address st)88 ltac:(left;split;reflexivity));lia|split;[exact Rs|split]]]].
- intros b len c k Own Seg;destruct(Floor c k Seg)as(L & H).
destruct Own as[(-> & ->)|[(-> & ->)|(peer & In & PeerSeg)]].
+ left;change(w2n(n2w 88:word 64))with 88;unfold sourceBase in Low;lia.
+ right;lia.
+ destruct(proj1 Group peer In)as(_ & Away).
pose proof(Away _ _ _ _ Slab PeerSeg);unfold segment_apart in *;lia.
- intros b len c k (-> & ->) Seg;right;specialize(Floor c k Seg);lia.
Qed.

(* Storage-index companion of indexed_block_tables (same block-level shape: the transaction
   record slot is the current heap). *)
Definition indexed_storage_block {F}(s:state 64 F)bs(arr:word 64):=
exists hp buf r,heap_ptr_at s hp /\FLOOKUP(globals s)(strlit "bal_key_buf")=Some(ValWord buf) /\
FLOOKUP(globals s)(builder_index_name true)=Some(ValWord(table_address r)) /\table_bytes r=60 /\w2n arr+128<=w2n(table_address r) /\
instance_ready s hp r /\apart_from(fun b len=>b=buf /\len=64)r /\
forall items,List.Forall2(represents_block_row s bs)(block_rows++[account_index_table])items ->(forall q,List.In q items ->instance_ready s hp q) ->
apart_from(builder_protected_segments bs hp items)r.

Theorem prepared_indexed_storage {F}(s:state 64 F)bs pl rows n bo arr:
sourceBase<=w2n bs ->w2n bs+80<=w2n arr ->
prepared_block_tables s bs pl rows n bo arr ->indexed_storage_block s bs arr /\builder_indices_apart s.
Proof.
intros Low Before(hp & log & builder & buf & items & H & J & Buf & Tables & Start & Fit & Bl & Gr & ND & Bounds).
destruct(initialized_storage_index_row s bs pl rows n log bo arr builder hp buf items Low ltac:(lia) Fit Tables Gr)
as(r & Index & Width & Order & Ready & Apart & Scratch).
split;[|exact(init_indices_apart s builder buf Tables)].
exists hp,buf,r;split;[exact H|split;[exact Buf|split;[exact Index|split;[exact Width|split;[lia|split;[exact Ready|split;[exact Scratch|]]]]]]].
intros xs Bx Rx;rewrite <-(bound_instance_list_unique s hp hp bs _ items xs Bl Bx(fun q In=>proj1(proj1 Gr q In))Rx);exact Apart.
Qed.

(* Storage twin of active_builder_index. *)



(* separated_storage_index is active_storage_index plus the catalog conjunct for the live index. *)
End Qz193d.

Module Qz193e.
Import Qz9ff.
Import Qza15.
Import Qz60f Qzb33 Qz46 Qzb34 Qzb1e.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz7e Qz19d Qz191 Qz5f9 Qz2f5 Qz5da Qz5fa Qz5f8 Qz634 Qz630 Qz5f5 Qz3a5 Qz4b8 Qz1 Qz40a Qz5d9 Qz5db ProtectedGlobal Qz6b7 Qz5f6 Qz2f4.
Open Scope N_scope.

Import Parameters.
Import Qz99a Qz99b Qz99c Qz46c Qz5f2 Qz9b3 Qz8c Qz1a2 Qz7 Qz51 Qz7f Qz17.
Import Qz1a3 Qz516 Qz46b Qz9b4 Qz9bf Qz9c8 Qz4da Qz4d9 Qz4bf Qz4be Qz1d Qz19b Qz162 Qz4b Qz31f Qz316.
Import SourceSemantics.
Import Qz2ff Qz22 Qz43a Qz9cc Qz6b5 Qz6af Qz6b1 Qz6b0 Qz183 Qz655 Qz46 Qz431 Qz1d Qz973.
Import Qz9b5 Qz9c3 Qz681.
Local Opaque guestAst guest_table.
Import Qz9c4.
Import lemmas.
Import Qz437 Qzdb Qz1 Qz63 Qz7f Qz46 Qz9e6 Qz9e5.
Import Qz9ed Qz9e4 Qz46b Qz99b Qz9e2 Qz46c Qz792 Qza00 Qz384 Qz9a8 Qz431 Qz2ff Qz1a2 Qz194 Qz51.
Import Qza09 Qza0a Qza0b Qza02.
Import Qzb18 Qzb19.
Import Qzb35 Qzb1a.
Import Qzb36 Qzb37 Qzb51 Qzb93 Qzbd0 Qzb52 Qzb90 Qzb8f Qz7fa Qza14 Qz436.
Import Qzbd1 Qzbd4.
Import Qz31c Qzc6d Qzc76 Qzc77.
Import Qzc78 Qzca2 Qzca3 Qzc98 Qz2a0.
Import Qzca4 Qzcaa Qzca8 Qzcab Qz5ea Qz8c.
Import Qzcce Qzccf Qzc9a Qzc86 Qzc83 Qz248 Qz2c8 Qz511 Qz516 Qzc6c Qz5f Qz2f5.
Import Qzcd0 Qz1c7 Qza01.
Import Qzcd3 Qzcd2 Qz29d Qzcd6 Qzcdb.
Import Qzcdc Qzd24 Qzd25 Qzd26 Qzd27 Qzd28.
Import Qzd4a Qzd48 Qzd46 Qzd4b.
Import Qzd5c Qzd5d Qzce4 Qzce6 Qzce5 Qz50.
Import Qz9ec Qzc2f.
Import Qzd5e Qzc30 Qz9fd Qzced Qzcda Qzd5f Qzd54 Qzd57.
Import Qzc2d Qz889 Qzd60 Qz5c4.
Import Qzd62.
Import Qzd63 Qzd64 Qzcff Qz9b5 Qz9f7 Qz6b3.
Import alignment.
Import Qzd61.
Import Qzd69 Qzd6a.
Import Qzd5f Qzcda.
Import Qz67b Qz942 Qz1443 Qz1444 Qz14a4 Qz1441 Qz1433 Qzdf8 Qz13e7.
Import Qz14a5 Qz193d Qz192c.

Example fresh_keeps_storage_global:
forallb(Qz2f5.entry_ok (builder_index_name true) fresh_index_routines)(functions guestAst)=true /\
keeps_key (builder_index_name true) fresh_index_routines Qz996.fresh_tx_call=true.
Proof. vm_compute;split;reflexivity. Qed.

(* Storage twin of fresh_call_indexed_tables: the block-level storage-index separation at the
   fresh_tx call becomes active_storage_index for the new transaction. *)
End Qz193e.

Module Qz193f.
Import Qz9ff.
Import Qza15.
Import Qz60f Qzb33 Qz46 Qzb34 Qzb1e.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz7e Qz19d Qz191 Qz5f9 Qz2f5 Qz5da Qz5fa Qz5f8 Qz634 Qz630 Qz5f5 Qz3a5 Qz4b8 Qz1 Qz40a Qz5d9 Qz5db ProtectedGlobal Qz6b7 Qz5f6 Qz2f4.
Open Scope N_scope.

Import Parameters.
Import Qz99a Qz99b Qz99c Qz46c Qz5f2 Qz9b3 Qz8c Qz1a2 Qz7 Qz51 Qz7f Qz17.
Import Qz1a3 Qz516 Qz46b Qz9b4 Qz9bf Qz9c8 Qz4da Qz4d9 Qz4bf Qz4be Qz1d Qz19b Qz162 Qz4b Qz31f Qz316.
Import SourceSemantics.
Import Qz2ff Qz22 Qz43a Qz9cc Qz6b5 Qz6af Qz6b1 Qz6b0 Qz183 Qz655 Qz46 Qz431 Qz1d Qz973.
Import Qz9b5 Qz9c3 Qz681.
Local Opaque guestAst guest_table.
Import Qz9c4.
Import lemmas.
Import Qz437 Qzdb Qz1 Qz63 Qz7f Qz46 Qz9e6 Qz9e5.
Import Qz9ed Qz9e4 Qz46b Qz99b Qz9e2 Qz46c Qz792 Qza00 Qz384 Qz9a8 Qz431 Qz2ff Qz1a2 Qz194 Qz51.
Import Qza09 Qza0a Qza0b Qza02.
Import Qzb18 Qzb19.
Import Qzb35 Qzb1a.
Import Qzb36 Qzb37 Qzb51 Qzb93 Qzbd0 Qzb52 Qzb90 Qzb8f Qz7fa Qza14 Qz436.
Import Qzbd1 Qzbd4.
Import Qz31c Qzc6d Qzc76 Qzc77.
Import Qzc78 Qzca2 Qzca3 Qzc98 Qz2a0.
Import Qzca4 Qzcaa Qzca8 Qzcab Qz5ea Qz8c.
Import Qzcce Qzccf Qzc9a Qzc86 Qzc83 Qz248 Qz2c8 Qz511 Qz516 Qzc6c Qz5f Qz2f5.
Import Qzcd0 Qz1c7 Qza01.
Import Qzcd3 Qzcd2 Qz29d Qzcd6 Qzcdb.
Import Qzcdc Qzd24 Qzd25 Qzd26 Qzd27 Qzd28.
Import Qzd4a Qzd48 Qzd46 Qzd4b.
Import Qzd5c Qzd5d Qzce4 Qzce6 Qzce5 Qz50.
Import Qz9ec Qzc2f.
Import Qzd5e Qzc30 Qz9fd Qzced Qzcda Qzd5f Qzd54 Qzd57.
Import Qzc2d Qz889 Qzd60 Qz5c4.
Import Qzd62.
Import Qzd63 Qzd64 Qzcff Qz9b5 Qz9f7 Qz6b3.
Import alignment.
Import Qzd61.
Import Qzd69 Qzd6a.
Import Qzd5f Qzcda.
Import Qz67b Qz942 Qz1443 Qz1444 Qz14a4 Qz1441 Qz1433 Qzdf8 Qz13e7.
Import Qz14a5 Qz14be Qz14f2 Qz151c Qz14f1 Qz151b Qz14f3 Qz14e9 Qz14d5 Qz14ef Qz1430 Qz1429 Qz14e5.
Import Qz14aa Qzc2d Qz9f7 Qz1926 Qz1564 Qz14f4 Qz193d Qz193e Qz192c Qz192b Qz193c Qz154e.

(* Storage-index twin of block_catalog_views' second component. *)
Definition block_storage_view {F}(s:state 64 F)hp segments records zones:=
forall r,FLOOKUP(globals s)(builder_index_name true)=Some(ValWord(table_address r)) ->
instance_ready s hp r ->catalog_separates_table segments records zones r.

(* withdrawal_scan_catalog with the storage index separated against the same catalog witnesses. *)
Definition withdrawal_scan_catalog_storage {F}(s:state 64 F)bs pl rows n bo arr tx log buf cell directory floor:=
let builder:=BuilderKeyBuffer buf in
exists hp segments records zones,
(catalog_directory s hp directory segments records zones /\
catalog_table_snapshot s hp bs pl rows n bo arr tx log builder segments records zones /\
separated_builder_index s bs pl rows n bo arr tx log builder buf segments records zones /\
catalog_address_floor directory records zones floor /\floor<=w2n hp /\
withdrawal_scan_regions segments records zones bs tx buf cell) /\
separated_storage_index s bs pl rows n bo arr tx log builder buf segments records zones.



Theorem prepared_block_catalog_storage {F}(s:state 64 F)bs pl rows n bo arr:
sourceBase<=w2n bs ->w2n bs+80<=w2n(block_key_address bs) ->w2n(block_key_address bs)+64<=w2n arr ->
prepared_block_tables s bs pl rows n bo arr ->
exists hp directory last buf,
let parts:=directory_segments directory last hp in
block_storage_view s hp parts(fun _=>False)(fun _ _ _ _=>False) /\
catalog_directory s hp directory parts (fun _=>False)(fun _ _ _ _=>False) /\
catalog_address_floor directory (fun _=>False)(fun _ _ _ _=>False)(w2n arr+128) /\
w2n arr+128<=w2n hp /\
FLOOKUP(globals s)(strlit "bal_key_buf")=Some(ValWord buf) /\
block_catalog_views s hp bs parts (fun _=>False)(fun _ _ _ _=>False) /\
catalog_protected_region parts (fun _=>False)(fun _ _ _ _=>False)bs 80 /\
catalog_protected_region parts (fun _=>False)(fun _ _ _ _=>False)buf 64 /\
catalog_protected_region parts (fun _=>False)(fun _ _ _ _=>False)(block_key_address bs)52 /\
forall cell,w2n sponge_frontier<=w2n cell ->w2n cell+8<=w2n bs ->
catalog_protected_region parts (fun _=>False)(fun _ _ _ _=>False)cell 8.
Proof.
intros Low Before KeyEnd (hp & log & directory & buf & items & H & Journal & Buf & Built & Place & Fit & Rows & Group & Unique & Bounds).
destruct(initialized_empty_account_directory s directory buf hp Built ltac:(lia))as(last & Name & Index & Gap & After & Empty).
set(parts:=directory_segments directory last hp).
assert(Located:88<=w2n directory /\w2n arr+128<=w2n hp)by(unfold sourceBase in Low;lia).
assert(Protected:forall b len,parts b len ->catalog_protected_region parts(fun _=>False)(fun _ _ _ _=>False)b len).
{ intros b len Seg;split;[exists b,len;split;[exact Seg|lia]|split;intros;contradiction]. }
exists hp,directory,last,buf;fold parts.
split.
{ destruct(initialized_builder_index_pair s directory buf hp ltac:(unfold sourceBase in *;lia) Fit Built)
as(ac & st & cut & Na & Ns & Wa & Ws & Ra & Rs & Sa & Ss).
assert(LastAc:last=table_address ac).
{ destruct index_names as(Nf & _);rewrite Nf,Index in Na;unfold ValWord in Na;congruence. }
assert(Cut:w2n last+88<=w2n cut)by(destruct(Sa(table_address ac)88 ltac:(left;split;reflexivity));rewrite LastAc;lia).
assert(StAddr:w2n cut<=w2n(table_address st))by(destruct(Ss(table_address st)88 ltac:(left;split;reflexivity));lia).
intros r Global Ready b len Segment;apply Protected.
assert(E0:table_address r=table_address st)by(rewrite Ns in Global;unfold ValWord in Global;congruence).
pose proof(instance_segment_after_header s hp r Ready b len Segment)as Earlier.
pose proof(table_contents_segments _ _ _ _ _ _ (proj2(proj2(proj2 Ready)))(proj1 Ready)(proj1(proj2(proj2 Ready))) b len Segment)as(Front & Width & End).
rewrite E0 in Earlier;unfold parts,directory_segments;repeat split;try lia;right;lia. }
split.
- split;[exact H|split;[exact Name|split;[exact(proj1 Located)|split]]].
+ intros b len (L & S & E & _);auto.
+ split;[left;exact Empty|constructor;intros;contradiction].
- split;[split;[exact Place|split;intros;contradiction]|].
split;[exact(proj2 Located)|split;[exact Buf|split]].
+ split.
* intros old B R;destruct(bound_instance_list_unique s hp hp bs _ items old Rows B
(fun r In=>proj1(proj1 Group r In)) R).
intros r Member b len Segment;apply Protected.
pose proof(proj1 Group r Member)as(Ready & Apart).
pose proof(table_contents_segments _ _ _ _ _ _ (proj2(proj2(proj2 Ready)))(proj1 Ready)(proj1(proj2(proj2 Ready))) b len Segment)as(Front & Width & End).
assert(S:withdrawal_block_regions bs pl rows n log bo arr directory hp directory(w2n hp-w2n directory)).
{ unfold withdrawal_block_regions;right;right;right;right;left;split;reflexivity. }
pose proof(Apart directory(w2n hp-w2n directory)b len S Segment)as A.
unfold parts,directory_segments,segment_apart in *;destruct A;repeat split;try lia.
* intros r Global Ready b len Segment;apply Protected.
assert(Addr:table_address r=last).
{ change(FLOOKUP(globals s)(strlit "bal_idx_accts")=Some(ValWord(table_address r)))in Global.
rewrite Index in Global;injection Global;auto. }
pose proof(instance_segment_after_header s hp r Ready b len Segment)as Earlier.
pose proof(table_contents_segments _ _ _ _ _ _ (proj2(proj2(proj2 Ready)))(proj1 Ready)(proj1(proj2(proj2 Ready))) b len Segment)as(Front & Width & End).
rewrite Addr in Earlier.
exact(conj Front(conj Width(conj End(or_intror Earlier)))).
+ split.
* apply Protected;unfold parts,directory_segments,sourceBase in *;repeat split;lia.
* split.
-- apply Protected;unfold parts,directory_segments;repeat split;lia.
-- split.
++ apply Protected;unfold parts,directory_segments;unfold sourceBase in Low;repeat split;lia.
++ intros cell Floor Earlier;split;[|split;intros;contradiction].
exists(n2w 88:word 64),(w2n bs+80-88);change(w2n(n2w 88:word 64))with 88.
change(w2n sponge_frontier)with 2701132496 in Floor.
unfold parts,directory_segments,sourceBase in *;change(w2n(n2w 88:word 64))with 88;repeat split;lia.
Qed.

(* Storage twin of fresh_call_catalog_indexed_tables: the first call. *)
Theorem fresh_call_catalog_indexed_storage {F}(start s t:state 64 F)lower bs pl rows n bo arr hp0 directory parts records zones keybuf cell floor:
mapped start ->base_addr start=n2w sourceBase ->reached Qz1d.entry_call start Qz996.fresh_tx_call s ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->lower<=clock s ->
evaluate(Qz996.fresh_tx_call,s)=(None,t) ->sourceBase<=w2n bs ->
FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) ->indexed_block_tables s bs pl rows n bo arr ->
catalog_directory s hp0 directory parts records zones ->
block_catalog_views s hp0 bs parts records zones ->
indexed_storage_block s bs arr ->block_storage_view s hp0 parts records zones ->
catalog_address_floor directory records zones floor ->floor<=w2n hp0 ->
FLOOKUP(globals s)(strlit "bal_key_buf")=Some(ValWord keybuf) ->
w2n cell+8<=w2n bs ->w2n(block_key_address bs)+64<=w2n arr+128 ->
catalog_protected_region parts records zones bs 80 ->
catalog_protected_region parts records zones cell 8 ->
catalog_protected_region parts records zones keybuf 64 ->
catalog_protected_region parts records zones (block_key_address bs)52 ->
exists tx log,heap_ptr_at s tx /\FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) /\aligned 3 keybuf /\w2n arr+128<=w2n keybuf /\w2n keybuf+64<=w2n tx /\
active_block_transaction_tables t bs pl rows n bo arr tx log (BuilderKeyBuffer keybuf) /\
withdrawal_scan_catalog_storage t bs pl rows n bo arr tx log keybuf cell directory floor.
Proof.
intros M Base At Prior Saved Cut Run B0 GlobalBs (hp & log & buf & old & r & H & J & Buf & Align & Arr & Fit & Bl & Gr & ND & Bounds & Index & Width & Order & Ready & Apart & Scratch)
Dir LayoutFloor Storage SView HeapFloor FloorBound BufName Near SkEnd BRegion CellRegion BufRegion CodeRegion.
unfold heap_ptr_at in H;rewrite (proj1 Dir) in H;injection H as SameHeap;subst hp0;pose proof(proj1 Dir)as H.
rewrite Buf in BufName;injection BufName as <-.
destruct(fresh_call_block_frame start s t lower M Base At Prior Saved Cut Run)as(tx & Ptr & T & Bg & Dom & Byte & Cells).
unfold heap_ptr_at in Ptr;rewrite H in Ptr;injection Ptr as <-.
destruct(fresh_record_geometry start s t M Base At Run)as(tx & stop & Lo & Next & T' & Q & Al & Span & Tables).
rewrite T in T';injection T' as <-.
assert(BsFit:w2n bs+80<=w2n hp)by(exact(proj2(proj2(Bounds bs 80(or_introl(conj eq_refl eq_refl)))))).
destruct(record_instances t hp stop tx_rows (heap_next hp(n2w 72)) ltac:(lia) tx_row_compatible Tables)as(fresh & Slots & Layout).
pose proof(block_bindings_older s t bs hp old ltac:(unfold sourceBase in B0;lia) BsFit Dom Cells Bl)as B.
pose proof(extend_by_transaction s t hp stop _ old fresh Gr (fun b len O=>proj2(proj2(Bounds b len O))) ltac:(lia) ltac:(lia) Dom Byte Cells Layout)as Group.

destruct(fresh_catalog_directory start s t lower hp directory parts records zones M Base At Prior Saved Cut Run Dir)
as(last & _ & _ & _ & FinalDir).
pose proof(proj1 FinalDir)as Last;unfold heap_ptr_at in Last,Q;rewrite Q in Last;injection Last as <-.
set(more:=with_builder_region parts hp stop).
assert(Progress:directory_growth hp parts records zones more records zones).
{ split;[intros b len R;left;exact R|split;[auto|intros b len R;left;exact R]]. }
assert(After:forall b len,w2n hp<=w2n b ->w2n b+len<=w2n stop ->catalog_protected_region more records zones b len).
{ intros b len Min Max;pose proof Dir as(_ & _ & _ & Bound & _ & Cat).
split;[exists hp,(w2n stop-w2n hp);split;[right;auto|lia]|split].
- intros ad A;destruct(catalog_records _ _ _ _ _ Cat ad A)as(p & cap & P & L & R);specialize(Bound p cap P);left;lia.
- intros ad k p cap A R;pose proof(catalog_limit _ _ _ _ _ Cat ad k p cap A R);left;lia. }
assert(Active:active_block_transaction_tables t bs pl rows n bo arr hp log (BuilderKeyBuffer buf)).
{exists stop,old,fresh;split;[exact Q|split;[exact Al|split;[lia|split;[exact BsFit|split;[lia|split;[now rewrite Bg|split;[exact T|split;[exact B|split;[exact Slots|]]]]]]]]].
split;[exact(transaction_addresses_distinct s t hp stop _ old fresh Gr ND ltac:(lia) Layout)|split;[exact Group|]].
intros b len [O|(-> & ->)];[specialize(Bounds b len O)|];lia. }
exists hp,log;split;[exact H|split;[exact J|split;[exact Align|split;[exact Arr|split;[exact Fit|split;[exact Active|]]]]]].
destruct Storage as(hs & bufs & st & Hs & Bufs & SIndex & SWidth & SOrder & SReady & SScratch & SApartAll).
unfold heap_ptr_at in Hs;rewrite H in Hs;injection Hs as <-.
rewrite Buf in Bufs;injection Bufs as <-.
pose proof(SApartAll old Bl(fun q In=>proj1(proj1 Gr q In)))as SApart.
exists stop,more,records,zones;split.
2:{ intros h xs ys Heap Bx Ty G;unfold heap_ptr_at in Heap;rewrite Q in Heap;injection Heap as <-.
assert(X:old=xs)by(refine(bound_instance_list_unique t stop stop bs _ old xs B Bx _ _);
intros q In;first[exact(proj1(proj1 Group q (in_or_app _ _ _ (or_introl In))))|exact(proj1(proj1 G q (in_or_app _ _ _ (or_introl In))))]).
assert(Y:fresh=ys)by(refine(bound_instance_list_unique t stop stop hp _ fresh ys Slots Ty _ _);
intros q In;first[exact(proj1(proj1 Group q (in_or_app _ _ _ (or_intror In))))|exact(proj1(proj1 G q (in_or_app _ _ _ (or_intror In))))]).
subst xs ys;exists st;split.
+ rewrite(run_keeps_key _ _ (proj1 fresh_keeps_storage_global) (_,s)(path_code _ _ (proj1 M) _ _ At)(proj2 fresh_keeps_storage_global) _ _ Run);exact SIndex.
+ split;[exact SWidth|split;[exact SOrder|split]].
* destruct SReady as(L & W & Wide & Content);split;[exact L|split;[exact W|split;[exact Wide|]]].
refine(table_contents_frame s t hp stop _ _ _ (table_lanes st) _ Content ltac:(lia) W eq_refl Dom Byte _).
intros b len a Seg Cell;destruct(table_contents_segments s hp _ _ _ _ Content L Wide b len Seg)as(Lb & _ & End).
unfold contained_word in Cell;apply Cells;lia.
* split.
2:{ exact(conj SScratch(catalog_table_after_growth s hp st parts records zones more records zones SReady (SView st SIndex SReady) Progress)). }
intros b len c k Own Seg.
destruct Own as[Pfx|[Tx|(q & In & Sq)]].
-- exact(SApart b len c k (or_introl Pfx) Seg).
-- exact(SApart b len c k (or_intror(or_introl Tx)) Seg).
-- apply in_app_or in In as[O|N];[exact(SApart b len c k (or_intror(or_intror(ex_intro _ q(conj O Sq)))) Seg)|].
destruct(ordered_instance_range t stop fresh _ q Layout N)as(hq & Start & _ & Rq).
pose proof(instance_span t hq q b len Rq Sq);pose proof(instance_span s hp st c k SReady Seg);right;lia. }
split;[exact FinalDir|split].
- exists old,fresh;split;[exact B|split;[exact Slots|split;[exact Group|]]].
intros q In;apply in_app_or in In as[Earlier|New].
+ exact(catalog_table_after_growth s hp q parts records zones more records zones (proj1(proj1 Gr q Earlier))
(proj1 LayoutFloor old Bl (fun r In=>proj1(proj1 Gr r In)) q Earlier) Progress).
+ intros b len Seg.
destruct(ordered_instance_range t stop fresh _ q Layout New)as(hq & Start & _ & Rq).
pose proof(instance_segment_after_header t hq q Rq b len Seg)as Low.
pose proof(instance_span t stop q b len (proj1(proj1 Group q (in_or_app _ _ _ (or_intror New))))Seg)as(_ & End).
apply After;lia.
- split.
2:{ split;[exact HeapFloor|split;[lia|]].
split;[exact(catalog_protected_region_after_growth hp parts records zones more records zones bs 80 BRegion BsFit Progress)|].
split;[apply After;lia|].
split;[exact(catalog_protected_region_after_growth hp parts records zones more records zones cell 8 CellRegion ltac:(lia) Progress)|].
split;[exact(catalog_protected_region_after_growth hp parts records zones more records zones buf 64 BufRegion Fit Progress)|].
exact(catalog_protected_region_after_growth hp parts records zones more records zones (block_key_address bs)52 CodeRegion ltac:(lia) Progress). }
intros h xs ys Heap Bx Ty G;unfold heap_ptr_at in Heap;rewrite Q in Heap;injection Heap as <-.
assert(X:old=xs)by(refine(bound_instance_list_unique t stop stop bs _ old xs B Bx _ _);
intros q In;first[exact(proj1(proj1 Group q (in_or_app _ _ _ (or_introl In))))|exact(proj1(proj1 G q (in_or_app _ _ _ (or_introl In))))]).
assert(Y:fresh=ys)by(refine(bound_instance_list_unique t stop stop hp _ fresh ys Slots Ty _ _);
intros q In;first[exact(proj1(proj1 Group q (in_or_app _ _ _ (or_intror In))))|exact(proj1(proj1 G q (in_or_app _ _ _ (or_intror In))))]).
subst xs ys;exists r;split.
+ rewrite(run_keeps_key _ _ (proj1 fresh_keeps_index_global) (_,s)(path_code _ _ (proj1 M) _ _ At)(proj2 fresh_keeps_index_global) _ _ Run);exact Index.
+ split;[exact Width|split;[exact Order|split]].
* destruct Ready as(L & W & Wide & Content);split;[exact L|split;[exact W|split;[exact Wide|]]].
refine(table_contents_frame s t hp stop _ _ _ (table_lanes r) _ Content ltac:(lia) W eq_refl Dom Byte _).
intros b len a Seg Cell;destruct(table_contents_segments s hp _ _ _ _ Content L Wide b len Seg)as(Lb & _ & End).
unfold contained_word in Cell;apply Cells;lia.
* split.
2:{ exact(conj Scratch(catalog_table_after_growth s hp r parts records zones more records zones Ready (proj2 LayoutFloor r Index Ready) Progress)). }
intros b len c k Own Seg.
destruct Own as[Pfx|[Tx|(q & In & Sq)]].
-- exact(Apart b len c k (or_introl Pfx) Seg).
-- exact(Apart b len c k (or_intror(or_introl Tx)) Seg).
-- apply in_app_or in In as[O|N];[exact(Apart b len c k (or_intror(or_intror(ex_intro _ q(conj O Sq)))) Seg)|].
destruct(ordered_instance_range t stop fresh _ q Layout N)as(hq & Start & _ & Rq).
pose proof(instance_span t hq q b len Rq Sq);pose proof(instance_span s hp r c k Ready Seg);right;lia.
Qed.
End Qz193f.

Module Qz1940.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qz67b.
Import Qz9ec.
Import Qz14f7 Qz1564 Qz154e Qz996 Qzd6a Qzd62 Qz1a2 Qz1d Qz5 Qz3 Qz7e Qz19d Qz17 Qz2ff Qz1a3 Qz60f Qz9ff Qz60 Qz162 Qz2a0.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qz14be Qz13e7 Qz14e8 Qz14e7 Qz14e9 Qz14f4 Qz14f5 Qz1443 Qzd5c Qzc88 Qzc93 Qz3a6 Qz7e Qz162 Qz46 Qz437 Qz31c Qz60f Qz50 Qz9c4 Qz4d Qz436 Qz17 Qz1d Qz5 Qz3 Qz19d Qz2ff Qz62f Qz4b Qz5f Qz942 Qz2f5 Qz6b7 Qzd24 Qz40a Qzd01 Qz9f2 Qzcf6.
Open Scope N_scope.

Import Qz14f7 Qz14be.
Import Qz14f3 Qzd5c Qz1443 Qz14e9 Qz14f4 Qz9fd Qz14a5 Qzcff Qz193e Qz192c Qzc2d Qz1565 Qz1926 Qz192d Qz1931 Qz193f Qz193d.

(* prior_withdrawal_catalog with the storage-index seed and its catalog view on the same witnesses
   (appended last, so the original projections are unchanged). *)
Definition prior_withdrawal_catalog_pair {F}(s:state 64 F)bo arr pl rows n bs cell:=
block_payload_words s pl rows n bs /\(exists idx,journal_output_state s bo arr idx) /\indexed_block_tables s bs pl rows n bo arr /\
exists hp directory parts records zones keybuf floor,
catalog_directory s hp directory parts records zones /\
block_catalog_views s hp bs parts records zones /\
catalog_address_floor directory records zones floor /\w2n arr+128<=floor<=w2n hp /\
FLOOKUP(globals s)(strlit "bal_key_buf")=Some(ValWord keybuf) /\
w2n(block_key_address bs)+64<=w2n arr+128 /\
catalog_protected_region parts records zones bs 80 /\
catalog_protected_region parts records zones cell 8 /\
catalog_protected_region parts records zones keybuf 64 /\
catalog_protected_region parts records zones (block_key_address bs)52 /\
indexed_storage_block s bs arr /\block_storage_view s hp parts records zones /\builder_indices_apart s.

Lemma prior_withdrawal_catalog_pair_base {F}(s:state 64 F)bo arr pl rows n bs cell:
prior_withdrawal_catalog_pair s bo arr pl rows n bs cell ->prior_withdrawal_catalog s bo arr pl rows n bs cell.
Proof.
intros(A & B & C & hp & directory & parts & records & zones & keybuf & floor & D1 & D2 & D3 & D4 & D5 & D6 & D7 & D8 & D9 & D10 & _).
split;[exact A|split;[exact B|split;[exact C|]]].
exists hp,directory,parts,records,zones,keybuf,floor;tauto.
Qed.

Lemma scan_storage_pair {F}(s:state 64 F)bs pl rows n bo arr tx log buf cell directory floor:
withdrawal_scan_catalog_storage s bs pl rows n bo arr tx log buf cell directory floor ->builder_indices_apart s ->
withdrawal_scan_catalog_pair s bs pl rows n bo arr tx log buf cell directory floor.
Proof.
intros(hp & segments & records & zones & (Dir & Snap & Ix & Floor & Bound & Regions) & St) Ap.
exists hp,segments,records,zones;exact(conj Dir(conj Snap(conj(conj Ix(conj St Ap))(conj Floor(conj Bound Regions))))).
Qed.

(* fresh_tx keeps both live builder indices (its writes are above the old heap), hence their apartness. *)
Lemma fresh_keeps_apart {F}(start s t:state 64 F)lower bs pl rows n bo arr:
mapped start ->base_addr start=n2w sourceBase ->reached Qz1d.entry_call start Qz996.fresh_tx_call s ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->lower<=clock s ->
evaluate(Qz996.fresh_tx_call,s)=(None,t) ->
indexed_block_tables s bs pl rows n bo arr ->indexed_storage_block s bs arr ->builder_indices_apart s ->builder_indices_apart t.
Proof.
intros M B At U P Cut Run (hp & log & buf & old & ai & H & _ & _ & _ & _ & _ & _ & _ & _ & _ & Ga & _ & _ & Ra & _)
(hs & bufs & si & Hs & _ & Gs & _ & _ & Rs & _) Ap.
unfold heap_ptr_at in H,Hs;rewrite H in Hs;injection Hs as <-.
destruct(fresh_call_block_frame start s t lower M B At U P Cut Run)as(base & Hb & _ & (_ & Dom & Byte & Older)).
unfold heap_ptr_at in Hb;rewrite H in Hb;injection Hb as <-.
pose proof(path_code _ _ (proj1 M) _ _ At)as Code.
assert(Kept:forall r,instance_ready s hp r ->forall b len a,instance_segments r b len ->contained_word b len a ->memory t a=memory s a).
{ intros r R b len a Seg Cell;pose proof(instance_span s hp r b len R Seg)as(L & E);pose proof R as(Lo & _).
apply Older;unfold contained_word in Cell;unfold sourceBase in Lo;lia. }
exact(apart_kept s t ai si hp hp hp hp Ap Ga Ra Gs Rs
(run_keeps_key _ _ (proj1 fresh_keeps_index_global)(_,s) Code(proj2 fresh_keeps_index_global) _ _ Run)(run_keeps_key _ _ (proj1 fresh_keeps_storage_global)(_,s) Code(proj2 fresh_keeps_storage_global) _ _ Run)
(live_kept s t hp ai Ra Dom Byte(Kept ai Ra))(live_kept s t hp si Rs Dom Byte(Kept si Rs))).
Qed.

Theorem returning_transaction_catalog_after_fresh_with_journal_pair {F}(start s t:state 64 F)system lower bo arr pl rows n bs cell rv:
mapped start ->base_addr start=n2w sourceBase ->unpaired_releases_from Qz1d.entry_call start lower ->
saved_pair_words Qz1d.entry_call start lower ->lower<=clock t ->
reached Qz1d.entry_call start(transaction_with_catalog system)s ->
evaluate(transaction_with_catalog system,s)=(Some(panSem.Return rv),t) ->
prior_withdrawal_catalog_pair s bo arr pl rows n bs cell ->w2n cell+8<=w2n bs ->
exists mid tx log keybuf directory floor,
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) /\
reached(transaction_with_catalog system)s(transaction_after_fresh system)mid /\
evaluate(Qz996.fresh_tx_call,s)=(None,mid) /\
evaluate(transaction_after_fresh system,mid)=(Some(panSem.Return rv),t) /\
lower<=clock mid /\
prior_withdrawal_catalog mid bo arr pl rows n bs cell /\
w2n arr+128<=floor /\
w2n arr+128<=w2n keybuf /\aligned 3 keybuf /\w2n keybuf+64<=w2n tx /\
active_block_transaction_tables mid bs pl rows n bo arr tx log(BuilderKeyBuffer keybuf) /\
withdrawal_scan_catalog_pair mid bs pl rows n bo arr tx log keybuf cell directory floor /\
FLOOKUP(globals s)(strlit "bal_key_buf")=Some(ValWord keybuf).
Proof.
intros M B U P Cut At Run C CellOrder.
rewrite checked_transaction_fresh_prefix in At,Run|-*.
destruct(returning_sequence Qz996.fresh_tx_call (transaction_after_fresh system)s t rv eq_refl Run)as(mid & Fresh & Rest).
assert(Site:reached Qz1d.entry_call start Qz996.fresh_tx_call s)
by(eapply reached_child;[exact At|apply seq_left_run]).
assert(Clock:lower<=clock mid)by(pose proof(evaluate_clock _ _ _ _ Rest);lia).
assert(Before:lower<=clock s)by(pose proof(evaluate_clock _ _ _ _ Fresh);lia).
pose proof(fresh_call_prior_withdrawal_catalog start s mid lower bo arr pl rows n bs cell M B U P Clock Site Fresh(prior_withdrawal_catalog_pair_base s bo arr pl rows n bs cell C))as Kept.
destruct C as((Bs & _ & _ & Rlo & Rend & _)&_&Ix&hp & directory & parts & records & zones & keybuf & floor &
Dir & Views & Address & Bound & Buf & KeyEnd & Block & Cell & Buffer & Key & SIx & SView & Apart).
destruct(fresh_call_catalog_indexed_storage start s mid lower bs pl rows n bo arr hp directory parts records zones keybuf cell floor
M B Site U P Before Fresh ltac:(lia) Bs Ix Dir Views SIx SView Address (proj2 Bound) Buf CellOrder KeyEnd Block Cell Buffer Key)
as(tx & log & _ & JournalName & Align & KeyLow & KeyFit & Group & Active).
exists mid,tx,log,keybuf,directory,floor;split;[exact JournalName|];split;[eapply reached_child;[apply reached_root|apply seq_right_run;exact Fresh]|].
exact(conj Fresh(conj Rest(conj Clock(conj Kept(conj(proj1 Bound)(conj KeyLow(conj Align(conj KeyFit(conj Group(conj(scan_storage_pair _ _ _ _ _ _ _ _ _ _ _ _ _ Active(fresh_keeps_apart start s mid lower bs pl rows n bo arr M B Site U P Before Fresh Ix SIx Apart))Buf)))))))))).
Qed.
End Qz1940.

Module Qz1941.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1566 Qz154e Qz1543 Qz1545 Qz14e9 Qz14e7 Qz14be Qzd62 Qzd6a Qz151c Qz14f2 Qz9ec Qzde3 Qz993 Qzde5 Qzcfa Qz9b7 Qz9ff Qz50 Qz684 Qza12 Qz7 Qz146f Qz29d Qz22 Qz436 Qz9e3 Qz1544 Qze63 Qz60f Qz2a0 Qz5 Qz3 Qz19d Qz7e Qz1 Qz17 Qz1d Qz2ff Qz1a3.
Open Scope N_scope.

Local Opaque evaluate guest_table guestAst.
Local Abbreviation opt:=(function_body guestFn_get_account_optional).

Import Qz1567 Qz1926 Qz192d Qz192e Qz192f Qz1930 Qz1931 Qz1932 Qz1933 Qz1938.

(* Pair (account + storage index) version of CatalogOptionalActive. *)

Section ActiveAccountLookup.
Context (bs pl rows count bo arr tx log buf cell directory:word64)(floor:N).
Hypothesis CellFit:w2n cell+8<=w2n bs.
Hypothesis BufFit:w2n buf+64<=w2n tx.
Hypothesis KeyFit:w2n(block_key_address bs)+52<=w2n tx.
Local Abbreviation builder := (BuilderKeyBuffer buf).
Local Definition active_catalog_pair {F}(s:state 64 F):=
active_block_transaction_tables s bs pl rows count bo arr tx log builder /\
withdrawal_scan_catalog_pair s bs pl rows count bo arr tx log buf cell directory floor.
Lemma active_catalog_at_frame_pair {F}(s t:state 64 F):state_frame t=state_frame s ->active_catalog_pair s ->active_catalog_pair t.
Proof.
intros Frame (Group & Catalog);split.
- change(active_block_transaction_tables(state_frame t)bs pl rows count bo arr tx log builder);rewrite Frame;exact Group.
- exact(withdrawal_scan_catalog_frame_pair s t bs pl rows count bo arr tx log buf cell directory floor Frame Catalog).
Qed.
Local Abbreviation AtFrame := active_catalog_at_frame_pair.
(* P5 (A): the optional account lookup with the observe hook widened to the tx record. *)




End ActiveAccountLookup.
End Qz1941.

Module Qz1942.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1567 Qz1557 Qzae9 Qzc2c Qz1471 Qz437 Qz60 Qz1566 Qz154e Qz1543 Qz1545 Qzde9 Qz14e9 Qz14e7 Qz14be Qzd62 Qzd6a Qz151c Qz14f2 Qz9ec Qzde3 Qz993 Qzde5 Qz9b7 Qz9ff Qz50 Qz684 Qza12 Qz146f Qz29d Qz22 Qz436 Qz9e3 Qz1544 Qze63 Qz60f Qz2a0 Qz5 Qz3 Qz19d Qz7e Qz1 Qz17 Qz1d Qz2ff Qz1a3.
Open Scope N_scope.
Import Qz1941.
Local Opaque evaluate guest_table guestAst.

Import Qz1568 Qz1926 Qz192d Qz192e Qz192f Qz1930 Qz1931 Qz1932 Qz1933 Qz1938 Qz1939.

(* Pair (account + storage index) version of CatalogAccountActive. *)

Section ActiveAccountLookup.
Context (bs pl rows count bo arr tx log buf cell directory:word64)(floor:N).
Hypothesis CellFit:w2n cell+8<=w2n bs.
Hypothesis BufFit:w2n buf+64<=w2n tx.
Hypothesis KeyFit:w2n(block_key_address bs)+52<=w2n tx.
Local Abbreviation builder := (BuilderKeyBuffer buf).
Local Definition active_catalog_pair {F}(s:state 64 F):=
active_block_transaction_tables s bs pl rows count bo arr tx log builder /\
withdrawal_scan_catalog_pair s bs pl rows count bo arr tx log buf cell directory floor.
Local Abbreviation AtFrame := (active_catalog_at_frame_pair bs pl rows count bo arr tx log buf cell directory floor).
(* P5 (A): get_account with the observe hook widened to the tx record. *)


End ActiveAccountLookup.
End Qz1942.

Module Qz1943.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1568 Qz1134 Qz1521 Qz14f3 Qz14d5 Qzced Qz99a Qz99b Qz6b7 Qz2f5 Qzcef Qz147d Qzd56 Qz1569 Qz46b Qz1567 Qz1557 Qzae9 Qzc2c Qz1471 Qz437 Qz1566 Qz154e Qz1543 Qz1545 Qz14e9 Qz14e7 Qz14be Qzd62 Qzd6a Qz151c Qz14f2 Qz9ec Qzde3 Qz993 Qzde5 Qz9b7 Qz9ff Qz50 Qz684 Qza12 Qz146f Qz29d Qz22 Qz436 Qz9e3 Qz1544 Qze63 Qz60f Qz2a0 Qz5 Qz3 Qz19d Qz7e Qz1 Qz17 Qz1d Qz2ff Qz1a3.
Open Scope N_scope.
Import Qz1942.
Local Opaque evaluate guest_table guestAst.


Import Qz156a Qz1926 Qz192d Qz192e Qz192f Qz1930 Qz1931 Qz1932 Qz1933 Qz1938 Qz1939 Qz193a.

(* Pair (account + storage index) version of CatalogExternalCode. *)

Section ExternalCode.
Context (bs pl rows count bo arr tx log buf cell directory:word64)(floor:N).
Hypothesis CellFit:w2n cell+8<=w2n bs.
Hypothesis BufFit:w2n buf+64<=w2n tx.
Hypothesis KeyEarly:w2n(block_key_address bs)+64<=w2n arr+128.
Hypothesis ArrEnd:w2n arr+128<=w2n tx.
Local Abbreviation builder := (BuilderKeyBuffer buf).
Local Definition active_catalog_pair {F}(s:state 64 F):=
active_block_transaction_tables s bs pl rows count bo arr tx log builder /\
withdrawal_scan_catalog_pair s bs pl rows count bo arr tx log buf cell directory floor.
Local Abbreviation AtFrame := (active_catalog_at_frame_pair bs pl rows count bo arr tx log buf cell directory floor).
Local Abbreviation code_body := (function_body guestFn_get_code).
(* P5 (A): ext_code_of with the observe hook widened to the tx record. *)




End ExternalCode.
End Qz1943.

Module Qz1944.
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
Import Qz1565 Qz156a Qz1567 Qz14f7 Qz154e Qzd6a Qzd62 Qz1113 Qzd05 Qz9b6 Qz996 Qze61 Qzc2c Qz156b Qz156c Qz7 Qz436 Qz29d Qz1d Qz5 Qz3 Qz7e Qz19d Qz17 Qz2ff Qz1a3 Qz2a0 Qz60f Qz1 Qz9ec Qz50 Qz22 Qz437 Qz147d Qzdfe Qz99a Qz9b7.
Import Qz156d.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation body := (function_body guestFn_process_unchecked_system_transaction).
Local Abbreviation ext_body := (function_body guestFn_ext_code_of).
Local Abbreviation ext_site := (DecCall(strlit "code")(Comb[One;One])(strlit "ext_code_of")
[Var Local(strlit "target")]system_ext_tail).

Import Qz156e Qz1926 Qz192d Qz192e Qz192f Qz1930 Qz1931 Qz1932 Qz1933 Qz1938 Qz1939 Qz193a Qz193b Qz1940.

(* Pair (account + storage index) version of SystemCatalogAfterExternalCode. *)

Import Qz1943 Qz146f Qz67b Qz996 Qzcec Qzd0d Qzd19.
(* P5 (A): reusable tx-record keeps for the witness read and for ext_code_of under an active catalog. *)
Theorem witness_keeps_tx input ctxt s0 k out u fin lower bs pl rows n bo arr tx log builder res:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start output_init out ->reached output_init out after_block_read u ->
active_block_transaction_tables u bs pl rows n bo arr tx log builder ->w2n sponge_frontier<=w2n bs ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
evaluate(after_block_read,u)=(Some(panSem.Return res),fin) ->lower<=clock fin ->
forall a,contained_word tx 72 a ->memory fin a=memory u a.
Proof.
intros D start Out WOut Tables Front U P Witness WTime a0 In.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof Tables as(hp & os & fs & Hp & _ & High & BsFit & TxFit & BsG & _).
destruct(output_nibble_order input ctxt s0 k out _ u D Out WOut)as(bs' & nib0 & Bs' & Nib0 & Nfit).
rewrite BsG in Bs';injection Bs' as <-.
pose proof(reached_trans _ _ _ _ _ _ Out WOut)as WRoot.
destruct In as[InL InH].
apply(witness_word_kept u fin a0 res(path_code _ _(proj1 M)_ _ WRoot));[|exact Witness].
exact(initialized_witness_word input ctxt s0 k u fin hp nib0 a0 lower res D WRoot Hp High ltac:(lia) Nib0 ltac:(lia) ltac:(lia) U P Witness WTime).
Qed.
End Qz1944.

Module Qz1945.
Import Qzd62.
Import Qz9ff.
Import Qza15.
Import Qz60f Qzb33 Qz46 Qzb34 Qzb1e.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz7e Qz19d Qz191 Qz5f9 Qz2f5 Qz5da Qz5fa Qz5f8 Qz634 Qz630 Qz5f5 Qz3a5 Qz4b8 Qz1 Qz40a Qz5d9 Qz5db ProtectedGlobal Qz6b7 Qz5f6 Qz2f4.
Open Scope N_scope.

Import Parameters.
Import Qz99a Qz99b Qz99c Qz46c Qz5f2 Qz9b3 Qz8c Qz1a2 Qz7 Qz51 Qz7f Qz17.
Import Qz1a3 Qz516 Qz46b Qz9b4 Qz9bf Qz9c8 Qz4da Qz4d9 Qz4bf Qz4be Qz1d Qz19b Qz162 Qz4b Qz31f Qz316.
Import SourceSemantics.
Import Qz2ff Qz22 Qz43a Qz9cc Qz6b5 Qz6af Qz6b1 Qz6b0 Qz183 Qz655 Qz46 Qz431 Qz1d Qz973.
Import Qz9b5 Qz9c3 Qz681.
Local Opaque guestAst guest_table.
Import Qz9c4.
Import lemmas.
Import Qz437 Qzdb Qz1 Qz63 Qz7f Qz46 Qz9e6 Qz9e5.
Import Qz9ed Qz9e4 Qz46b Qz99b Qz9e2 Qz46c Qz792 Qza00 Qz384 Qz9a8 Qz431 Qz2ff Qz1a2 Qz194 Qz51.
Import Qza09 Qza0a Qza0b Qza02.
Import Qzb18 Qzb19.
Import Qzb35 Qzb1a.
Import Qzb36 Qzb37 Qzb51 Qzb93 Qzbd0 Qzb52 Qzb90 Qzb8f Qz7fa Qza14 Qz436.
Import Qzbd1 Qzbd4.
Import Qz31c Qzc6d Qzc76 Qzc77.
Import Qzc78 Qzca2 Qzca3 Qzc98 Qz2a0.
Import Qzca4 Qzcaa Qzca8 Qzcab Qz5ea Qz8c.
Import Qzcce Qzccf Qzc9a Qzc86 Qzc83 Qz248 Qz2c8 Qz511 Qz516 Qzc6c Qz5f Qz2f5.
Import Qzcd0 Qz1c7 Qza01.
Import Qzcd3 Qzcd2 Qz29d Qzcd6 Qzcdb.
Import Qzcdc Qzd24 Qzd25 Qzd26 Qzd27 Qzd28.
Import Qzd4a Qzd48 Qzd46 Qzd4b.
Import Qzd5c Qzd5d Qzce4 Qzce6 Qzce5 Qz50.
Import Qz9ec Qzc2f.
Import Qzd5e Qzc30 Qz9fd Qzced Qzcda Qzd5f Qzd54 Qzd57.
Import Qzc2d Qz889 Qzd60 Qz5c4.
Import Qz9f7 Qz66e Qz9fc Qz66d Qz67b.
Import alignment.
Import Qzd64 Qzd63 Qzd65 Qz993.
Import Qzd66 Qzd6a Qzd75 Qz6b3.
Import Qzd82.
Import Qzdf9 Qz9ec.
Import alignment.
Import Qze6f Qz176a Qz1934 Qz1935 Qz993 Qz66d Qzdf9 Qz67b.
(* P5 head seed: the ts+40 code-key mark keeps the journal-target headers. *)
Theorem mark_active_code_key_headers {F}(s t:state 64 F) bs pl rows n bo arr tx log builder:
mapped s ->active_block_transaction_tables s bs pl rows n bo arr tx log builder ->
let addr:=block_key_address bs in w2n addr+64<=dimword 64 ->has_word s(strlit "k")addr ->evaluate(mark_read_call 40 "k",s)=(None,t) ->
active_block_transaction_tables t bs pl rows n bo arr tx log builder /\
(forall b len a,plus_tx_record(withdrawal_block_regions bs pl rows n log bo arr builder tx)tx b len ->contained_word b len a ->memory t a=memory s a) /\
(forall a,journal_header s tx a ->memory t a=memory s a).
Proof.
intros M G addr FitKey Addr Run;pose proof G as(hp & old & fresh & H & Al & End & BsFit & TxFit & Bs & Ts & Block & Tx & Unique & Gr & Bounds).
set(row:=Build_record_table 40 52 56 8).
assert(Member:List.In row tx_rows)by(unfold row,tx_rows;cbn[List.In];tauto).
destruct(row_binding_member s tx tx_rows fresh row Tx Member)as(pre & item & post & _ & (Slot & _)).
destruct(returning_mark_read s t 40 "k" tx (table_address item)addr (proj1 M) Ts Slot Addr Run)
as(en & fin & rv & T & K & V & Entry & Body & Exit).
assert(Ge:active_block_transaction_tables en bs pl rows n bo arr tx log builder)
by(change(active_block_transaction_tables(state_frame en)bs pl rows n bo arr tx log builder);rewrite Entry;exact G).
assert(Se:gas_cell en tx(record_offset row)=Word(table_address item))
by(change(gas_cell(state_frame en)tx(record_offset row)=Word(table_address item));rewrite Entry;exact(proj2 Slot)).
assert(Me:mapped en)by(change(mapped(state_frame en));rewrite Entry;exact M).
assert(Fit:w2n bs+80<=dimword 64)by(pose proof(w2n_lt tx);lia).
assert(Covered:forall a,query_words addr(record_key_size row)a ->exists b len,plus_tx_record(withdrawal_block_regions bs pl rows n log bo arr builder tx)tx b len /\contained_word b len a).
{ intros cell(j & J & ->);change(j<52)in J;exists addr,64;split;[apply active_key_region|].
unfold contained_word;rewrite(query_cell_address addr 52 j ltac:(lia) J).
assert(A:aligned 3 addr)by(apply aligned_align);apply aligned_w2n in A;change(w2n addr mod 8=0)in A.
pose proof(N.div_mod(w2n addr)8 ltac:(discriminate));lia. }
destruct(active_record_set_with_peer_headers en fin bs pl rows n bo arr tx log builder false row (table_address item) addr (n2w 1) rv Ge Member Se Me T K V
ltac:(change(w2n addr+52<=dimword 64);lia) Covered Body)as(Done & Peer & Words).
split;[change(active_block_transaction_tables(state_frame t)bs pl rows n bo arr tx log builder);rewrite Exit;exact Done|].
split;[intros b len a O C;change(memory(state_frame t)a=memory(state_frame s)a);rewrite Exit,<-Entry;exact(Words b len a O C)|].
intros x(j & tab & Ij & Gj & Cx);change(memory(state_frame t)x=memory(state_frame s)x);rewrite Exit,<-Entry.
destruct(journal_row j Ij)as(r' & Ir & Or).
apply(Peer r' tab x Ir);[change(gas_cell(state_frame en)tx(record_offset r')=Word tab);rewrite Entry,Or;exact Gj| |exact Cx].
intro SameTab;subst tab.
exact(tx_slot_tables_apart s bs pl rows n bo arr tx log builder 40 j _ _ G ltac:(right;left;reflexivity) Ij(proj2 Slot)Gj eq_refl).
Qed.
End Qz1945.

Module Qz1946.
Import Qzd62.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz7e Qz1d Qz17 Qz993 Qz6af Qz6b0 Qz681 Qz52c Qz162 Qz4b Qz50 Qz183 Qz1 Qz67b Qz67d Qz46 Qzdb.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz655 Qz5c5 Qz525 Qz67a Qz5ce Qz64b Qz649 Qz5c4.
Import Qz17c Qz161 Qz972 Qz973 Qz4c Qz5c9 Qz5cd Qz5c7 Qz186 Qz562.
Import lemmas.
Import Qz684 Qz2a0 Qz3a7 Qz63 Qz163 Qz5c7.
Import panLang.
Import Qz994 Qz67d Qz66d Qz2f5 Qz974.
Import Parameters.
Import alignment.
Import Qz4d2 Qz4be Qz9b6 Qz9b7 Qz9b8 Qz4d1 Qz889.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import Qz9c3 Qz67b Qz67a.
Import Qz159 Qz1a2 Qzcfd Qzae8 Qz464 Qz51 Qz19d Qz2ff Qz17e Qzae6 Qz4d0 Qz196 Qza12.
Local Abbreviation getcode:=(function_body guestFn_get_code).
Import Qzcfe Qz9f2 Qza4.
Import Qzd0a Qzd04.
Import Qze6d Qzb06.
Import Qze6e.
Import Qzde7 Qze6f Qzd6a Qz9ec.
Import Qz14a5 Qz150c Qz150e Qz1510 Qze70.
Import Qz14ef Qz14e3 Qz14be Qz14d5 Qz1425 Qz1430 Qzc2c.
Import Qz1513 Qz1516 Qz14f2.
Import Qz151d Qz151c Qz1520.
Import Qz14f0 Qzd64 Qzd63.
Import Qz1521 Qz1926 Qz192d Qz192e Qz192f Qz1930 Qz1931 Qz1932 Qz1933.

(* Pair (account + storage index) version of CatalogIndexedGetCode. *)

Import Qz1935 Qz1936 Qz1945 Qzdf9 Qz46.
(* P5 head seed: get_code keeps the journal-target headers. *)
Theorem catalog_indexed_get_code_headers {F}(s t:state 64 F)hp tab segments records zones bs pl rows n bo arr tx log builder keybuf rv:
let buf:=block_key_address bs in mapped s ->catalog_directory s hp tab segments records zones ->
active_block_transaction_tables s bs pl rows n bo arr tx log builder ->
separated_index_pair s bs pl rows n bo arr tx log builder keybuf segments records zones ->
catalog_table_snapshot s hp bs pl rows n bo arr tx log builder segments records zones ->
FLOOKUP(globals s)(strlit "sk_buf")=Some(ValWord buf) ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->w2n buf+64<=w2n arr+128 ->
covers_list_region segments buf 52 ->outside_catalog records zones buf 52 ->
evaluate(getcode,s)=(Some(panSem.Return rv),t) ->
exists top more,w2n hp<=w2n top /\directory_growth hp segments records zones more records zones /\catalog_directory t top tab more records zones /\
catalog_table_snapshot t top bs pl rows n bo arr tx log builder more records zones /\active_block_transaction_tables t bs pl rows n bo arr tx log builder /\
separated_index_pair t bs pl rows n bo arr tx log builder keybuf more records zones /\retains_account_write s t bs pl rows n bo arr tx log builder /\
(forall a,88<=w2n a ->w2n a+8<=w2n bs ->memory t a=memory s a) /\
(forall a,contained_word tx 72 a ->memory t a=memory s a) /\
(forall a,journal_header s tx a ->memory t a=memory s a).
Proof.
intros buf M Dir G Index Snapshot Sk Lo End Early Covered Away Run.
pose proof Dir as(P & _);pose proof G as(h & old & fresh & H & Al & High & BsFit & TxFit & Rest);unfold heap_ptr_at in H;rewrite P in H;injection H as <-.
refine(catalog_get_code s t hp tab segments records zones buf rv
(fun x stop more=>catalog_table_snapshot x stop bs pl rows n bo arr tx log builder more records zones /\
active_block_transaction_tables x bs pl rows n bo arr tx log builder /\
separated_index_pair x bs pl rows n bo arr tx log builder keybuf more records zones /\retains_account_write s x bs pl rows n bo arr tx log builder /\
(forall a,88<=w2n a ->w2n a+8<=w2n bs ->memory x a=memory s a) /\
(forall a,contained_word tx 72 a ->memory x a=memory s a) /\
(forall a,journal_header s tx a ->memory x a=memory s a))
M Dir Sk ltac:(pose proof(w2n_lt tx);lia) Covered Away (conj Snapshot(conj G(conj Index(conj(fun _ H=>H)(conj(fun _ _ _=>eq_refl)(conj(fun _ _=>eq_refl)(fun _ _=>eq_refl))))))) _ _ Run).
- intros x y stop more Grow Data Dom Byte (Snap & Gr & Ix & Retained & Earlier & TxKept & HdKept).
assert(Keep:unchanged_around_bytes x y(w2n buf)52)
by(intros a _;rewrite(f_equal fst Data:memory y=memory x);reflexivity).
assert(Gl:globals y=globals x)by(exact(f_equal snd Data)).
destruct(catalog_snapshot_frame_with_write x y stop bs pl rows n bo arr tx log builder more records zones Snap Lo End ltac:(lia) Dom Byte Keep)
as(Tables & Retains).
split;[exact Tables|].
split.
+ exact(active_storage_key_frame x y bs pl rows n bo arr tx log builder Gr Lo End Gl Dom Byte Keep).
+ split.
* exact(separated_storage_key_index_frame_pair x y bs pl rows n bo arr tx log builder keybuf more records zones Lo End Early Gr Ix Gl Dom Byte Keep).
* split.
-- intros r Present;exact(Retains r (Retained r Present)).
-- split;[intros a L E;rewrite(f_equal fst Data:memory y=memory x);exact(Earlier a L E)|].
split;[intros a In;rewrite(f_equal fst Data:memory y=memory x);exact(TxKept a In)|].
intros a In;rewrite(f_equal fst Data:memory y=memory x);exact(HdKept a In).
- intros u mid At Key D Gl Dom Byte W Mark.
pose proof(path_mapped _ _ _ _ M At)as Me.
pose proof(active_storage_key_frame s u bs pl rows n bo arr tx log builder G Lo End Gl Dom Byte W)as Gu.
pose proof(separated_storage_key_index_frame_pair s u bs pl rows n bo arr tx log builder keybuf segments records zones Lo End Early G Index Gl Dom Byte W)as Iu.
assert(Fit:w2n buf+64<=dimword 64)by(pose proof(w2n_lt tx);lia).
destruct(catalog_snapshot_frame_with_write s u hp bs pl rows n bo arr tx log builder segments records zones Snapshot Lo End TxFit Dom Byte W)
as(TablesU & Retained).
destruct(catalog_code_mark u mid hp tab segments records zones bs pl rows n bo arr tx log builder Me D Gu
TablesU Fit Key Mark)
as(top & more & Grow & Progress & Final & Tables & Retains).
exists top,more;split;[exact Grow|split;[exact Progress|split;[exact Final|split;[exact Tables|split]]]].
+ exact(proj1(mark_active_code_key u mid bs pl rows n bo arr tx log builder Me Gu Fit Key Mark)).
+ split.
* exact(catalog_index_code_mark_pair u mid bs pl rows n bo arr tx log builder keybuf segments more records zones Me Gu Iu (proj1 Progress) Fit Key Mark).
* split.
-- intros r Present;exact(Retains r (Retained r Present)).
-- split.
++ intros a L E.
destruct(mark_active_code_key u mid bs pl rows n bo arr tx log builder Me Gu Fit Key Mark)as(_ & Words).
assert(Prefix:plus_tx_record(withdrawal_block_regions bs pl rows n log bo arr builder tx)tx
(n2w 88)(w2n bs+80-88))by(left;unfold withdrawal_block_regions;right;right;right;right;right;auto).
rewrite(Words _ _ a Prefix);[apply W;left;lia|].
unfold contained_word;change(w2n(n2w 88:word 64))with 88;lia.
++ split.
** intros a In.
destruct(mark_active_code_key u mid bs pl rows n bo arr tx log builder Me Gu Fit Key Mark)as(_ & Words).
rewrite(Words tx 72 a(or_intror(conj eq_refl eq_refl))In).
apply W;right;destruct In;lia.
** intros a(j & tb & Ij & Gj & Ca).
destruct(journal_header_layout s bs pl rows n bo arr tx log builder j tb G Ij Gj)as(hp1 & _ & Lo1 & Hi1 & Ap1).
pose proof(Ap1 _ _(active_key_region bs pl rows n bo arr tx log builder))as Sep.
destruct(mark_active_code_key_headers u mid bs pl rows n bo arr tx log builder Me Gu Fit Key Mark)as(_ & _ & Hd).
assert(Ij':j<=64)by(cbn[List.In]in Ij;lia).
assert(Gju:gas_cell u tx j=Word tb).
{ unfold gas_cell in *;rewrite W;[exact Gj|right;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia]. }
rewrite(Hd a(ex_intro _ j(ex_intro _ tb(conj Ij(conj Gju Ca))))).
apply W;unfold buf in *;destruct Ca,Sep;[right|left];lia.
Qed.
End Qz1946.

Module Qz1947.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1566 Qz154e Qz1543 Qz1545 Qz14e9 Qz14e7 Qz14be Qzd62 Qzd6a Qz151c Qz14f2 Qz9ec Qzde3 Qz993 Qzde5 Qzcfa Qz9b7 Qz9ff Qz50 Qz684 Qza12 Qz7 Qz146f Qz29d Qz22 Qz436 Qz9e3 Qz1544 Qze63 Qz60f Qz2a0 Qz5 Qz3 Qz19d Qz7e Qz1 Qz17 Qz1d Qz2ff Qz1a3.
Open Scope N_scope.

Import Qz1935 Qz1941.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation opt:=(function_body guestFn_get_account_optional).

Import Qz1567 Qz1926 Qz192d Qz192e Qz192f Qz1930 Qz1931 Qz1932 Qz1933 Qz1938.

(* Pair (account + storage index) version of CatalogOptionalActive. *)

Section ActiveAccountLookup.
Context (bs pl rows count bo arr tx log buf cell directory:word64)(floor:N).
Hypothesis CellFit:w2n cell+8<=w2n bs.
Hypothesis BufFit:w2n buf+64<=w2n tx.
Hypothesis KeyFit:w2n(block_key_address bs)+52<=w2n tx.
Local Abbreviation builder := (BuilderKeyBuffer buf).
Local Definition active_catalog_pair {F}(s:state 64 F):=
active_block_transaction_tables s bs pl rows count bo arr tx log builder /\
withdrawal_scan_catalog_pair s bs pl rows count bo arr tx log buf cell directory floor.
Lemma active_catalog_at_frame_pair {F}(s t:state 64 F):state_frame t=state_frame s ->active_catalog_pair s ->active_catalog_pair t.
Proof.
intros Frame (Group & Catalog);split.
- change(active_block_transaction_tables(state_frame t)bs pl rows count bo arr tx log builder);rewrite Frame;exact Group.
- exact(withdrawal_scan_catalog_frame_pair s t bs pl rows count bo arr tx log buf cell directory floor Frame Catalog).
Qed.
Local Abbreviation AtFrame := active_catalog_at_frame_pair.
(* P5 head seed: the optional account lookup with the observe hook widened by the journal-target headers. *)
Theorem active_catalog_optional_account_observe_txh {F}(s t:state 64 F) addr rv (observe:state 64 F->Prop):
(forall x y,txh_or_older bs tx x y ->observe x ->observe y) ->
mapped s ->active_catalog_pair s ->observe s ->sourceBase<=w2n addr ->w2n addr+20<=w2n bs ->has_word s(strlit "addr")addr ->
(forall en last v,reached opt s after_block_read en ->active_catalog_pair en ->observe en ->
evaluate(after_block_read,en)=(Some(panSem.Return v),last) ->clock t<=clock last ->active_catalog_pair last /\observe last) ->
evaluate(opt,s)=(Some(panSem.Return rv),t) ->active_catalog_pair t /\observe t.
Proof.
intros Preserve M W Seen Lo Hi A Witness Run.
assert(Frames:forall x y,state_frame y=state_frame x ->observe x ->observe y).
{ intros x y Same;apply Preserve;intros a _;exact(f_equal(fun z=>memory z a)Same). }
assert(Marks:forall x y block,mapped x ->active_catalog_pair x ->observe x ->has_word x(strlit "addr")addr ->
evaluate(catalog_read_mark block,x)=(None,y) ->active_catalog_pair y /\observe y).
{ intros x y block Map (Tables & Catalog) SeenX Addr Mark.
destruct(catalog_address_read_mark_txh x y bs pl rows count bo arr tx log buf cell directory floor block addr
Map Tables Catalog CellFit BufFit KeyFit Lo Hi Addr Mark)as(New & Final & Keep).
exact(conj(conj New Final)(Preserve x y Keep SeenX)). }
destruct(returning_sequence(mark_read_call 8 "addr") _ s t rv eq_refl Run)as(u & Mark & Tail).
destruct(Marks s u false M W Seen A Mark)as(U & SeenU).
assert(Au:has_word u(strlit "addr")addr)by(unfold has_word;rewrite(discard_call_locals _ _ _ _ Mark);exact A).
assert(Here:reached opt s (after_account_mark opt)u)by(eapply reached_child;[constructor 1|apply seq_right_run;exact Mark]).
pose proof(mapped_preserved _ _ _ _ Mark M)as Mu.
destruct(optional_tail_reached_or_mark _ _ _ _ addr rv Here(proj1 Mu)Au Tail)as[Frame|(m & z & fin & v & Frame & Key & Again & Block & Rest & Final)].
- exact(conj(AtFrame u t Frame U)(Frames u t Frame SeenU)).
- assert(Mm:mapped m)by(change(mapped(state_frame m));rewrite Frame;exact Mu).
destruct(Marks m z false Mm (AtFrame u m Frame U)(Frames u m Frame SeenU)Key Again)as(Zt & SeenZ).
assert(Az:has_word z(strlit "addr")addr)by(unfold has_word;rewrite(discard_call_locals _ _ _ _ Again);exact Key).
pose proof(mapped_preserved _ _ _ _ Again Mm)as Mz.
destruct(block_lookup_frame_reached_read _ _ _ _ addr v Block(proj1 Mz)Az Rest)
as[Same|(en & f & before & last & r & Site & Entry & Ae & Record & Exit & Ab & Visit & End & Last)].
+ pose proof(eq_trans Final Same)as Result.
exact(conj(AtFrame z t Result Zt)(Frames z t Result SeenZ)).
+ assert(Me:mapped en)by(change(mapped(state_frame en));rewrite Entry;exact Mz).
destruct(returning_sequence(catalog_read_mark true)_ en f r eq_refl Record)as(u' & Mark' & Returned).
destruct(Marks en u' true Me (AtFrame z en Entry Zt)(Frames z en Entry SeenZ)Ae Mark')as(Ut & SeenU').
pose proof(eq_trans Exit(direct_return_frame _ _ _ _ Returned))as Before.
pose proof(reached_return_time _ _ _ _ Visit)as Time;rewrite Run,End in Time.
destruct(Witness before last v Visit (AtFrame u' before Before Ut)(Frames u' before Before SeenU') End Time)as(Done & SeenLast).
pose proof(eq_trans Final Last)as Result.
exact(conj(AtFrame last t Result Done)(Frames last t Result SeenLast)).
Qed.
Theorem output_active_catalog_optional_observe_txh input ctxt s0 k out s t addr lower rv (observe:state 64 HostMemory.HostMemory->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start output_init out ->reached output_init out opt s ->
active_catalog_pair s ->w2n bs<=floor ->w2n sponge_frontier<=w2n bs ->
sourceBase<=w2n addr ->w2n addr+20<=w2n bs ->has_word s(strlit "addr")addr ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
(forall x y,txh_or_older bs tx x y ->observe x ->observe y) ->
observe s ->
(forall en last v,reached opt s after_block_read en ->active_catalog_pair en ->lower<=clock last ->
evaluate(after_block_read,en)=(Some(panSem.Return v),last) ->observe en ->observe last) ->
evaluate(opt,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->active_catalog_pair t /\observe t.
Proof.
intros D start Out Site St CatalogFloor Front Lo Hi A U P Preserve Seen Witness Run Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
apply(active_catalog_optional_account_observe_txh s t addr rv observe Preserve
(path_mapped _ _ _ _ M (reached_trans _ _ _ _ _ _ Out Site)) St Seen Lo Hi A);[|exact Run].
intros en last v Here (Group & Catalog) SeenEn End Ct.
pose proof(reached_trans _ _ _ _ _ _ Out(reached_trans _ _ _ _ _ _ Site Here))as Visit.
destruct(output_nibble_order input ctxt s0 k out _ en D Out(reached_trans _ _ _ _ _ _ Site Here))as(owner & nib & B & Nib & Above).
pose proof Group as(h & old & fresh & H & Al & Size & _ & _ & Bs & _);rewrite Bs in B;injection B as <-.
assert(Ct':lower<=clock last)by(lia).
split;[|exact(Witness en last v Here (conj Group Catalog) Ct' End SeenEn)].
split.
- exact(withdrawal_group_witness_return input ctxt s0 k en last lower bs pl rows count bo arr tx log builder
nib v D Visit Nib Above U P Group Front End Ct').
- destruct Catalog as(h0 & parts & records & zones & Dir & Snap & Index & Floor & Bound & Regions).
assert(Geo:forall b len,directory_read_piece en h0 directory parts records zones b len ->w2n nib+64<=w2n b /\w2n sponge_frontier<=w2n b).
{ intros b len Piece.
pose proof(catalog_read_piece_floor en h0 directory parts records zones floor
(proj2(proj2(proj2(proj2(proj2 Dir))))) Floor b len Piece);lia. }
destruct(catalog_account_witness input ctxt s0 k en last lower h0 directory parts records zones bs pl rows count bo arr tx log builder
nib v D Visit Nib Above U P Group Front Dir Snap Geo End Ct')as(top & Grow & Final & Snapshot & _).
exists top,parts,records,zones;split;[exact Final|split;[exact Snapshot|split;[|exact(conj Floor(conj(ltac:(lia):floor<=w2n top)Regions))]]].
exact(catalog_index_witness_return_pair input ctxt s0 k en last lower bs pl rows count bo arr tx log builder
nib v buf parts records zones D Visit Nib Above U P Group Index Front End Ct').
Qed.
End ActiveAccountLookup.
End Qz1947.

Module Qz1948.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1567 Qz1557 Qzae9 Qzc2c Qz1471 Qz437 Qz60 Qz1566 Qz154e Qz1543 Qz1545 Qzde9 Qz14e9 Qz14e7 Qz14be Qzd62 Qzd6a Qz151c Qz14f2 Qz9ec Qzde3 Qz993 Qzde5 Qz9b7 Qz9ff Qz50 Qz684 Qza12 Qz146f Qz29d Qz22 Qz436 Qz9e3 Qz1544 Qze63 Qz60f Qz2a0 Qz5 Qz3 Qz19d Qz7e Qz1 Qz17 Qz1d Qz2ff Qz1a3.
Open Scope N_scope.
Import Qz1941.
Import Qz1935 Qz1936 Qz1947 Qz1942 Qz162.
Local Opaque evaluate guest_table guestAst.

Import Qz1568 Qz1926 Qz192d Qz192e Qz192f Qz1930 Qz1931 Qz1932 Qz1933 Qz1938 Qz1939.

(* Pair (account + storage index) version of CatalogAccountActive. *)

Section ActiveAccountLookup.
Context (bs pl rows count bo arr tx log buf cell directory:word64)(floor:N).
Hypothesis CellFit:w2n cell+8<=w2n bs.
Hypothesis BufFit:w2n buf+64<=w2n tx.
Hypothesis KeyFit:w2n(block_key_address bs)+52<=w2n tx.
Local Abbreviation builder := (BuilderKeyBuffer buf).
Local Definition active_catalog_pair {F}(s:state 64 F):=
active_block_transaction_tables s bs pl rows count bo arr tx log builder /\
withdrawal_scan_catalog_pair s bs pl rows count bo arr tx log buf cell directory floor.
Local Abbreviation AtFrame := (active_catalog_at_frame_pair bs pl rows count bo arr tx log buf cell directory floor).
(* P5 head seed: get_account with the observe hook widened by the journal-target headers. *)
Theorem output_active_catalog_account_observe_txh input ctxt s0 k out s t addr lower rv (observe:state 64 HostMemory.HostMemory->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start output_init out ->reached output_init out (function_body guestFn_get_account)s ->
active_catalog_pair s ->w2n bs<=floor ->w2n sponge_frontier<=w2n bs ->
sourceBase<=w2n addr ->w2n addr+20<=w2n bs ->has_word s(strlit "addr")addr ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
(forall x y,txh_or_older bs tx x y ->observe x ->observe y) ->
observe s ->
(forall en last v,reached (function_body guestFn_get_account) s after_block_read en ->active_catalog_pair en ->lower<=clock last ->
evaluate(after_block_read,en)=(Some(panSem.Return v),last) ->observe en ->observe last) ->
evaluate(function_body guestFn_get_account,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->active_catalog_pair t /\observe t.
Proof.
intros D start Out Site W CatalogFloor Front Lo Hi A U P Preserve Seen Witness Run Time.
assert(Frames:forall x y,state_frame y=state_frame x ->observe x ->observe y).
{ intros x y Same;apply Preserve;intros a _;exact(f_equal(fun z=>memory z a)Same). }
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M (reached_trans _ _ _ _ _ _ Out Site))as Ms.
rewrite get_account_shape in Run,Site,Witness.
destruct(binding_returns_with_clock _ _ _ _ _ _ _ _ _ _ (reached_root _ s) Run)as(vs & pc & ls & rt & v & z & fin & Args & L & Here & Get & Next & Rest & Exit & Cl).
change(extra.OPT_MMAP(eval s)[Var Local(strlit "addr")]=Some vs)in Args;cbn[extra.OPT_MMAP eval]in Args;unfold has_word in A;rewrite A in Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "get_account_optional")=Some([(strlit "addr",One)],(function_body guestFn_get_account_optional,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Ms),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Get with evaluate(_,?st)=_=>set(en:=st)in * end.
lazymatch type of Rest with evaluate(_,?st)=_=>set(b:=st)in * end.
pose proof(reached_trans _ _ _ _ _ _ Site Here)as FullHere.
pose proof(reached_trans _ _ _ _ _ _ Site Next)as FullNext.
assert(TimeZ:lower<=clock z).
{ pose proof(evaluate_clock _ _ _ _ Rest)as Le;change(clock fin<=clock z)in Le;lia. }
destruct(output_active_catalog_optional_observe_txh bs pl rows count bo arr tx log buf cell directory floor CellFit BufFit KeyFit
input ctxt s0 k out en z addr lower v observe D Out FullHere (AtFrame s en eq_refl W) CatalogFloor Front Lo Hi eq_refl U P
Preserve (Frames s en eq_refl Seen) (fun u last r At=>Witness u last r(reached_trans _ _ _ _ _ _ Here At)) Get TimeZ)as(Z & SeenZ).
pose proof(AtFrame z b eq_refl Z)as B.
pose proof(Frames z b eq_refl SeenZ)as SeenB.
destruct(returning_sequence (If empty_sender_test empty_sender_call Skip) _ b fin rv eq_refl Rest)as(mid & Test & End).
pose proof(eq_trans Exit(direct_return_frame _ _ _ _ End))as Result.
destruct(if_or_skip _ _ _ _ Test)as[(flag & G & Nonzero & Call)| ->];[|exact(conj(AtFrame b t Result B)(Frames b t Result SeenB))].
assert(E:reached output_init out empty_sender_call b).
{ eapply reached_child;[eapply reached_child;[exact FullNext|apply seq_left_run]|].
pose proof(branch_run _ empty_sender_call Skip b _ G)as Edge;destruct(bool_decide(flag=n2w 0))eqn:V;[apply bool_decide_spec in V;contradiction|exact Edge]. }
pose proof(reached_trans _ _ _ _ _ _ Out E)as Root.
pose proof(declaration_base _ _ _ D)as Base.
split.
- apply(AtFrame mid t Result).
exact(returning_empty_account_catalog_pair start b mid bs pl rows count bo arr tx log buf cell directory floor M Base Root
(proj1 B)(proj2 B)Front Call).
- apply(Frames mid t Result).
pose proof(proj1 B)as(hp & os & fs & Ptr & Align & High & BsFit & TxFit & _).
destruct(returning_empty_account_heap_frame start b mid hp M Base Root Ptr Align High ltac:(lia) Call)as(top & Fr & _).
destruct Fr as[Hp Stop Al Span Block Tx Domain Byte Keep].
apply(Preserve b mid);[|exact SeenB].
intros a[(Low & Early)|[(Lo2 & Hi2)|(j & tb & Ij & Gj & Ca)]];[exact(Keep a ltac:(lia))|exact(Keep a ltac:(lia))|].
destruct(journal_header_layout b bs pl rows count bo arr tx log builder j tb(proj1 B)Ij Gj)as(hp' & Hp' & _ & Hi' & _).
unfold Qz162.heap_ptr_at in Ptr,Hp';rewrite Ptr in Hp';injection Hp' as <-.
apply Keep;destruct Ca;lia.
Qed.
End ActiveAccountLookup.
End Qz1948.

Module Qz1949.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1568 Qz1134 Qz1521 Qz14f3 Qz14d5 Qzced Qz99a Qz99b Qz6b7 Qz2f5 Qzcef Qz147d Qzd56 Qz1569 Qz46b Qz1567 Qz1557 Qzae9 Qzc2c Qz1471 Qz437 Qz1566 Qz154e Qz1543 Qz1545 Qz14e9 Qz14e7 Qz14be Qzd62 Qzd6a Qz151c Qz14f2 Qz9ec Qzde3 Qz993 Qzde5 Qz9b7 Qz9ff Qz50 Qz684 Qza12 Qz146f Qz29d Qz22 Qz436 Qz9e3 Qz1544 Qze63 Qz60f Qz2a0 Qz5 Qz3 Qz19d Qz7e Qz1 Qz17 Qz1d Qz2ff Qz1a3.
Open Scope N_scope.
Import Qz1942.
Import Qz1935 Qz1946 Qz1948 Qz1943.
Local Opaque evaluate guest_table guestAst.


Import Qz156a Qz1926 Qz192d Qz192e Qz192f Qz1930 Qz1931 Qz1932 Qz1933 Qz1938 Qz1939 Qz193a.

(* Pair (account + storage index) version of CatalogExternalCode. *)

Section ExternalCode.
Context (bs pl rows count bo arr tx log buf cell directory:word64)(floor:N).
Hypothesis CellFit:w2n cell+8<=w2n bs.
Hypothesis BufFit:w2n buf+64<=w2n tx.
Hypothesis KeyEarly:w2n(block_key_address bs)+64<=w2n arr+128.
Hypothesis ArrEnd:w2n arr+128<=w2n tx.
Local Abbreviation builder := (BuilderKeyBuffer buf).
Local Definition active_catalog_pair {F}(s:state 64 F):=
active_block_transaction_tables s bs pl rows count bo arr tx log builder /\
withdrawal_scan_catalog_pair s bs pl rows count bo arr tx log buf cell directory floor.
Local Abbreviation AtFrame := (active_catalog_at_frame_pair bs pl rows count bo arr tx log buf cell directory floor).
Local Abbreviation code_body := (function_body guestFn_get_code).
(* P5 head seed: ext_code_of with the observe hook widened by the journal-target headers. *)
Theorem output_active_catalog_get_code_txh input ctxt s0 k out s t rv:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start output_init out ->reached output_init out code_body s ->
active_catalog_pair s ->evaluate(code_body,s)=(Some(panSem.Return rv),t) ->active_catalog_pair t /\
txh_or_older bs tx s t.
Proof.
intros D start Out Site (Group & Catalog) Run.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M (reached_trans _ _ _ _ _ _ Out Site))as Ms.
destruct(output_storage_key_binding input ctxt s0 k out _ s D Out Site)as(owner & Bs & Sk).
pose proof Group as(h & old & fresh & Ptr & A & Max & BsEnd & TxEnd & B & _).
rewrite B in Bs;injection Bs as <-.
pose proof(initialized_output_storage_order input ctxt s0 k out _ s _ _ D Out Site B Sk)as KeyLow.
destruct Catalog as(hp & parts & records & zones & Dir & Snap & Ix & Floor & Bound & Regions).
pose proof Regions as(_ & _ & _ & _ & Code).
destruct(catalog_indexed_get_code_headers s t hp directory parts records zones bs pl rows count bo arr tx log builder buf rv
Ms Dir Group Ix Snap Sk ltac:(lia) ltac:(lia) KeyEarly (proj1 Code)(proj2 Code)Run)
as(top & more & Grow & Growth & Final & New & Group' & Index' & _ & _ & TxK & HdK).
split.
2:{ intros a[(Low & Early)|[In|H]];[|exact(TxK a In)|exact(HdK a H)];exact(active_code_operand s t bs pl rows count bo arr tx log builder rv a Ms Group
Sk ltac:(lia) ltac:(lia) Run Low Early). }
split;[exact Group'|].
exists top,more,records,zones;split;[exact Final|split;[exact New|split;[exact Index'|split;[exact Floor|split;[lia|]]]]].
assert(Protect:forall b n,catalog_protected_region parts records zones b n ->catalog_protected_region more records zones b n).
{ intros b n ((p & size & Cover & L & R) & Separated);split;[exists p,size;split;[exact(proj1 Growth p size Cover)|lia]|exact Separated]. }
unfold withdrawal_scan_regions in *;destruct Regions as(A1 & A2 & A3 & A4 & A5).
exact(conj(Protect _ _ A1)(conj(Protect _ _ A2)(conj(Protect _ _ A3)(conj(Protect _ _ A4)(Protect _ _ A5))))).
Qed.
Theorem output_active_catalog_ext_code_observe_txh input ctxt s0 k out s t addr lower rv (observe:state 64 HostMemory.HostMemory->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start output_init out ->reached output_init out (function_body guestFn_ext_code_of)s ->
active_catalog_pair s ->w2n bs<=floor ->w2n sponge_frontier<=w2n bs ->
sourceBase<=w2n addr ->w2n addr+20<=w2n bs ->has_word s(strlit "addr")addr ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
(forall x y,txh_or_older bs tx x y ->observe x ->observe y) ->
observe s ->
(forall en last v,reached (function_body guestFn_ext_code_of) s after_block_read en ->active_catalog_pair en ->lower<=clock last ->
evaluate(after_block_read,en)=(Some(panSem.Return v),last) ->observe en ->observe last) ->
evaluate(function_body guestFn_ext_code_of,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->active_catalog_pair t /\observe t.
Proof.
intros D start Out Site C Bound Front Lo Near Addr U P Preserve Seen Witness Run Time.
assert(Frames:forall x y,state_frame y=state_frame x ->observe x ->observe y).
{ intros x y Same;apply Preserve;intros a _;exact(f_equal(fun z=>memory z a)Same). }
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M Out)as Mo.
pose proof(path_mapped _ _ _ _ Mo Site)as Ms.
destruct(binding_returns_with_clock _ _ _ _ _ _ _ _ _ _ (reached_root _ s) Run)
as(vs & pc & ls & rt & a & mid & last & Args & Look & Account & Get & Next & Rest & Exit & Cl).
assert(Fn:FLOOKUP guest_table(strlit "get_account")=Some([(strlit "addr",One)],(function_body guestFn_get_account,One)))by(vm_compute;reflexivity).
change(extra.OPT_MMAP(eval s)[Var Local(strlit "addr")]=Some vs)in Args;cbn[extra.OPT_MMAP eval]in Args;unfold has_word in Addr;rewrite Addr in Args;injection Args as <-.
unfold lookup_code in Look;rewrite(proj1 Ms),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Get with evaluate(_,?st)=_=>set(account_entry:=st)in * end.
lazymatch type of Rest with evaluate(_,?st)=_=>set(b:=st)in * end.
assert(TimeMid:lower<=clock mid).
{ pose proof(evaluate_clock _ _ _ _ Rest)as Le;change(clock last<=clock mid)in Le;lia. }
destruct(output_active_catalog_account_observe_txh bs pl rows count bo arr tx log buf cell directory floor CellFit BufFit ltac:(lia)
input ctxt s0 k out account_entry mid addr lower a observe D Out (reached_trans _ _ _ _ _ _ Site Account)
(AtFrame s account_entry eq_refl C) Bound Front Lo Near eq_refl U P Preserve (Frames s account_entry eq_refl Seen)
(fun en last v At=>Witness en last v(reached_trans _ _ _ _ _ _ Account At)) Get TimeMid)as(Mid & SeenMid).
destruct(binding_returns_with_clock _ _ _ _ _ _ _ _ _ _ Next Rest)
as(args & body & ls' & sh & v & post & last' & A & L & CodeSite & CodeRun & After & Ret & Exit' & _).
assert(Def:FLOOKUP guest_table(strlit "get_code")=Some([(strlit "code_hash",One);(strlit "addr",One)],(code_body,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(path_mapped _ _ _ _ Ms Next)as Mb.
unfold lookup_code in L;rewrite(proj1 Mb),Def in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of CodeRun with evaluate(_,?st)=_=>set(code_entry:=st)in * end.
destruct(output_active_catalog_get_code_txh input ctxt s0 k out code_entry post v D Out
(reached_trans _ _ _ _ _ _ Site CodeSite) (AtFrame mid code_entry eq_refl Mid) CodeRun)as(Done & Words).
pose proof(Preserve code_entry post Words(Frames mid code_entry eq_refl SeenMid))as SeenPost.
pose proof(eq_trans Exit(eq_trans Exit'(direct_return_frame _ _ _ _ Ret)))as Final.
exact(conj(AtFrame post t Final Done)(Frames post t Final SeenPost)).
Qed.
End ExternalCode.
End Qz1949.

Module Qz194a.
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
Import Qz1565 Qz156a Qz1567 Qz14f7 Qz154e Qzd6a Qzd62 Qz1113 Qzd05 Qz9b6 Qz996 Qze61 Qzc2c Qz156b Qz156c Qz7 Qz436 Qz29d Qz1d Qz5 Qz3 Qz7e Qz19d Qz17 Qz2ff Qz1a3 Qz2a0 Qz60f Qz1 Qz9ec Qz50 Qz22 Qz437 Qz147d Qzdfe Qz99a Qz9b7.
Import Qz156d.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation body := (function_body guestFn_process_unchecked_system_transaction).
Local Abbreviation ext_body := (function_body guestFn_ext_code_of).
Local Abbreviation ext_site := (DecCall(strlit "code")(Comb[One;One])(strlit "ext_code_of")
[Var Local(strlit "target")]system_ext_tail).

Import Qz156e Qz1926 Qz192d Qz192e Qz192f Qz1930 Qz1931 Qz1932 Qz1933 Qz1938 Qz1939 Qz193a Qz193b Qz1940.

(* Pair (account + storage index) version of SystemCatalogAfterExternalCode. *)

Import Qz1943 Qz146f Qz67b Qz996 Qzcec Qzd0d Qzd19.
Import Qz1944 Qz1949 Qz1935 Qz1936 Qz46 Qz162 Qzd63 Qzd64 Qzdb.
(* P5 head seed: the witness read and ext_code_of keep the journal-target headers. *)
Lemma header_above_block {F}(s:state 64 F)bs pl rows n bo arr tx log builder a:
active_block_transaction_tables s bs pl rows n bo arr tx log builder ->journal_header s tx a ->
exists hp,heap_ptr_at s hp /\w2n bs+80<=w2n a /\w2n a+8<=w2n hp.
Proof.
intros G(j & tb & Ij & Gj & Ca).
destruct(journal_header_layout s bs pl rows n bo arr tx log builder j tb G Ij Gj)as(hp & H & Lo & Hi & Ap).
assert(Pre:plus_tx_record(withdrawal_block_regions bs pl rows n log bo arr builder tx)tx(n2w 88)(w2n bs+80-88))
by(left;unfold withdrawal_block_regions;right;right;right;right;right;split;reflexivity).
pose proof(Ap _ _ Pre)as Sep;unfold segment_apart in Sep;change(w2n(n2w 88:word 64))with 88 in Sep.
exists hp;destruct Ca;split;[exact H|lia].
Qed.
Theorem witness_keeps_headers input ctxt s0 k out u fin lower bs pl rows n bo arr tx log builder res:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start output_init out ->reached output_init out after_block_read u ->
active_block_transaction_tables u bs pl rows n bo arr tx log builder ->w2n sponge_frontier<=w2n bs ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
evaluate(after_block_read,u)=(Some(panSem.Return res),fin) ->lower<=clock fin ->
forall a,journal_header u tx a ->memory fin a=memory u a.
Proof.
intros D start Out WOut Tables Front U P Witness WTime a0 Ha.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
destruct(header_above_block u bs pl rows n bo arr tx log builder a0 Tables Ha)as(hp & Hp & Lo & Hi).
pose proof Tables as(hp' & os & fs & Hp' & _ & High & _ & _ & BsG & _).
unfold heap_ptr_at in Hp,Hp';rewrite Hp in Hp';injection Hp' as <-.
destruct(output_nibble_order input ctxt s0 k out _ u D Out WOut)as(bs' & nib0 & Bs' & Nib0 & Nfit).
rewrite BsG in Bs';injection Bs' as <-.
pose proof(reached_trans _ _ _ _ _ _ Out WOut)as WRoot.
apply(witness_word_kept u fin a0 res(path_code _ _(proj1 M)_ _ WRoot));[|exact Witness].
exact(initialized_witness_word input ctxt s0 k u fin hp nib0 a0 lower res D WRoot Hp High Hi Nib0 ltac:(lia) ltac:(lia) U P Witness WTime).
Qed.
Lemma header_slot_kept {F}(x s:state 64 F)tx a:
w2n tx+72<dimword 64 ->(forall b,contained_word tx 72 b ->memory x b=memory s b) ->journal_header s tx a ->journal_header x tx a.
Proof.
intros Fit K(j & tb & Ij & Gj & Ca);exists j,tb;split;[exact Ij|split;[|exact Ca]].
assert(Ij':j<=64)by(cbn[List.In]in Ij;lia).
unfold gas_cell in *;rewrite K;[exact Gj|unfold contained_word;rewrite frame_slot_offset by lia;lia].
Qed.
Theorem ext_code_keeps_txh input ctxt s0 k out s t addr lower rv bs pl rows count bo arr tx log buf cell directory floor:
w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(block_key_address bs)+64<=w2n arr+128 ->w2n arr+128<=w2n tx ->
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start output_init out ->reached output_init out ext_body s ->
active_block_transaction_tables s bs pl rows count bo arr tx log(BuilderKeyBuffer buf) ->
withdrawal_scan_catalog_pair s bs pl rows count bo arr tx log buf cell directory floor ->
w2n bs<=floor ->w2n sponge_frontier<=w2n bs ->
sourceBase<=w2n addr ->w2n addr+20<=w2n bs ->has_word s(strlit "addr")addr ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
evaluate(ext_body,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->
(active_block_transaction_tables t bs pl rows count bo arr tx log(BuilderKeyBuffer buf) /\
withdrawal_scan_catalog_pair t bs pl rows count bo arr tx log buf cell directory floor) /\
forall a,contained_word tx 72 a \/journal_header s tx a ->memory t a=memory s a.
Proof.
intros CellFit BufFit KeyEarly ArrEnd D start Out Site Tables Catalog Floor Front Lo Hi Addr U P Run Time.
pose proof Tables as(hs & os & fs & Hs & _ & HighS & _ & TxS & _).
assert(Fit:w2n tx+72<dimword 64)by(pose proof(w2n_lt hs);lia).
refine(output_active_catalog_ext_code_observe_txh bs pl rows count bo arr tx log buf cell directory floor CellFit BufFit KeyEarly ArrEnd
input ctxt s0 k out s t addr lower rv(fun x=>forall a,contained_word tx 72 a \/journal_header s tx a ->memory x a=memory s a)D Out Site(conj Tables Catalog)
Floor Front Lo Hi Addr U P _(fun _ _=>eq_refl)_ Run Time).
- intros x y Keep Seen a[In|Ha].
+ exact(eq_trans(Keep a(or_intror(or_introl In)))(Seen a(or_introl In))).
+ exact(eq_trans(Keep a(or_intror(or_intror(header_slot_kept x s tx a Fit(fun b B=>Seen b(or_introl B))Ha))))(Seen a(or_intror Ha))).
- intros en last v Here(TablesEn & _)WTime Witness Seen a[In|Ha].
+ rewrite <-(Seen a(or_introl In));exact(witness_keeps_tx input ctxt s0 k out en last lower bs pl rows count bo arr tx log(BuilderKeyBuffer buf)v D Out
(reached_trans _ _ _ _ _ _ Site Here)TablesEn Front U P Witness WTime a In).
+ rewrite <-(Seen a(or_intror Ha));exact(witness_keeps_headers input ctxt s0 k out en last lower bs pl rows count bo arr tx log(BuilderKeyBuffer buf)v D Out
(reached_trans _ _ _ _ _ _ Site Here)TablesEn Front U P Witness WTime a(header_slot_kept en s tx a Fit(fun b B=>Seen b(or_introl B))Ha)).
Qed.
End Qz194a.

Module Qz194b.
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
Import Qz1565 Qz156a Qz1567 Qz14f7 Qz154e Qzd6a Qzd62 Qz1113 Qzd05 Qz9b6 Qz996 Qze61 Qzc2c Qz156b Qz156c Qz7 Qz436 Qz29d Qz1d Qz5 Qz3 Qz7e Qz19d Qz17 Qz2ff Qz1a3 Qz2a0 Qz60f Qz1 Qz9ec Qz50 Qz22 Qz437 Qz147d Qzdfe Qz99a Qz9b7.
Import Qz156d.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation body := (function_body guestFn_process_unchecked_system_transaction).
Local Abbreviation ext_body := (function_body guestFn_ext_code_of).
Local Abbreviation ext_site := (DecCall(strlit "code")(Comb[One;One])(strlit "ext_code_of")
[Var Local(strlit "target")]system_ext_tail).

Import Qz156e Qz1926 Qz192d Qz192e Qz192f Qz1930 Qz1931 Qz1932 Qz1933 Qz1938 Qz1939 Qz193a Qz193b Qz1940.

(* Pair (account + storage index) version of SystemCatalogAfterExternalCode. *)

Import Qz1943 Qz146f Qz996 Qzcec Qzd0d Qzd19.
Import Qz194a Qz1935 Qz67b Qz50.
(* P5 head seed: composable keeps of the tx record plus the journal-target headers named at the start. *)
Definition txh_keep {F}(x y:state 64 F)(tx:word 64):=
forall a,contained_word tx 72 a \/ journal_header x tx a ->memory y a=memory x a.
Lemma txh_trans {F}(x y z:state 64 F)tx:
w2n tx+72<dimword 64 ->txh_keep x y tx ->txh_keep y z tx ->txh_keep x z tx.
Proof.
intros Fit K1 K2 a H;rewrite K2;[apply K1;exact H|].
destruct H as[In|Ha];[left;exact In|right;exact(header_slot_kept y x tx a Fit(fun b B=>K1 b(or_introl B))Ha)].
Qed.
Lemma txh_frame {F}(x y:state 64 F)tx:state_frame y=state_frame x ->txh_keep x y tx.
Proof. intros E a _;change(memory(state_frame y)a=memory x a);now rewrite E. Qed.
Lemma txh_mem {F}(x y:state 64 F)tx:memory y=memory x ->txh_keep x y tx.
Proof. intros E a _;now rewrite E. Qed.
Lemma txh_refl {F}(x:state 64 F)tx:txh_keep x x tx.
Proof. intros a _;reflexivity. Qed.
End Qz194b.

Module Qz194c.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1242 Qz1647 Qz5dc Qz43b Qz2f4 Qz78e Qzc77 Qz40a Qz1677 Qz3a5 Qz2b7.
Import Parameters.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import panSem.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import Qz3 Qz5 Qz1 Qz2bf Qz2a5 Qz2b8 Qz90 Qz9df Qzd89 Qz39b Qz101b Qze5.
Import Qz46 Qzdb Qzd8a Qzd8d Qz251 Qz2a3 Qz1bf Qz1c5 Qz7e Qz50 Qzdef Qzd6b.
Import Qzd77 Qzde9 Qz17 Qz2f5 ProtectedGlobal Qz162 Qz4b Qz1a3 Qze5f Qzed2 Qz2df Qz2b2.
Import Qz2d9 Qzc Qz10 Qz7f Qz1a8 Qz4fa Qz45b Qzed3 Qz4f4 Qz4eb.
Import Qzed4 Qzed6 Qzdff Qz1a2 Qz461 Qz31f Qzdf8 Qzdfe Qz2ff Qz106 Qze2 Qz19d.
Import Qzed7 Qzed8 Qz45f Qz51 Qzede Qzedf Qzedb Qzedd Qz464 Qzef5 Qzef4 PlacedSites.
Import Qzfc4 Qzfc5 Qzfc6 Qz4f8 Qzf21 Qz4ac Qz64 Qz152 Qz2e4 Qzfd0 RunInvCont Qzfc7.
Import Qz944 Qzfc9 SiteEm Qzfbb Qzfba Qzfa6 Qzfac Qzf95 Qzfb8.
Import Qzfb9 Qzf9e Qzfcc Qzfd1 Qzfd2 Qzfce Qz441 Qz440 Qz444 Qzee9 Qz942 Qzfd3.
Import Qz943 HandlerFam3 Qzfd4 CoreSites2 Qzfa0 Qzfc0 Qzee1 Qzee5 Qzee4 Qz941 CoreSites3.
Import Qz100a Qz1a4 Qza4 Qz1be Qz100b Qz5f Qz63 Qz2f9 Qz100c Qz93e Qz4bf Qz100d.
Import Qzfb2 Qzfb1 Qz11f Qzfa8 Qz1a6 Qzf9c Qze4 Qzf9b Qz100e Qz1016 Qz1017 Qz1018.
Import Qz101a Qz3fe Qz3fc Qz3fa Qz7 Qzfbc Qz1015 Qz49 Qz2a0 Qz101c Qz8d9 Qz123d.
Import Qz123e Qz123f Qz1240 Qz1241 Qz1037 Qz5f5 Qz14b3 Qz5d9 Qz5da Qz316 Qz1d Qz5db.
Import Qz31a Qz5dd Qz1673 Qz166d Qz166e Qz1671 Qze75 Qz4d1 Qz1006 Qz1674 Qz6ba.
Import Qz975 Qz6ca Qz972 Qz973 Qz79b Qz123 Qzfd7 Qz29d Qz9dc Qzfd8.
Import Qzd0e Qzfda Qzfdb Qz977 Qz6c5 Qz159 Qz9de Qzd0f Qz5fa Qz436.
Import Qz46b Qz22 Qz31c Qz320 Qz99a Qz97e Qz431 Qz442 Qz6c0 Qz2f0 Qz400 Qz655.
Import Qz654 Qz5f7 Qz5ed Qz4b8 Qz4cb Qz5f8 Qz631 Qz3a4 Qz9e3 Qzd13 Qz5f9.
Import Qzfdd Qz60f Qz5d6 Qz4c1 Qz63b Qz630 Qz9b3 Qz632 Qz349 Qz5f2.
Import Qz633 Qz659 Qz3ac Qz46c Qz46a Qzd6c Qz638 Qz954 Qz6b8 Qz5f3 Qz634 Qz652.
Import Qzfed Qzfec Qzfee Qz19e Qz8c Qz5d2 Qz6a2 Qzd10 Qzaea Qzfd9.
Import Qzfeb Qzfde Qz196 Qzd7 Qza8 Qz126 Qz131 Qz197 Qz48 Qz3e Qz150 Qz3c3.
Import Qz198 Qz2b9 Qz4ab Qz4ad Qz2cb Qz352 Qz93f Qz9b0 Qzee0 Qz940 Qzee6.
Import Qzee7 Qz6d1 Qz43e Qz2f6 Qzeea Qzeeb Qzeee Qzeef Qz2b4 Qzfa3 Qzd91 Qz2a8.
Import Qz337 Qzfa4 Qzfcd Qzfef Qzff5 Qzff6 LowCells Qzff7 Qzff8 Qzffb Qzffc Qzdc8.
Import Qz843 Qzffd Qzffe Qzfff Qz4d6 Qz1000 Qz1004 Qz437 Qz4da.
Import Qz4d9 Qz1675 Qz1676 Qz1001 Qz1003 Qzd86 Qz4d5 Qz1002 Qz1672 Qz1670 Qz996.
Import Qzcda Qzd63 Qzd6a Qzd64 Qzd62 Qz9ec Qz1502 Qz684 Qzc2c Qz1569 Qz9ff Qza12.
Import Qz1568 Qz1134 Qz9b7 Qz1521 Qz14f3 Qz14d5 Qzced Qz99b Qz6b7 Qzcef Qz147d Qzd56.
Import Qz1567 Qz1557 Qzae9 Qz1471 Qz1566 Qz154e Qz1543 Qz1545 Qz14e9 Qz14e7 Qz14be Qz151c.
Import Qz14f2 Qzde3 Qz993 Qzde5 Qzcfa Qz146f Qz1544 Qze63 Qzd66 Qz67b Qzd82 Qz889.
Import Qz6b5 Qz6b0 Qzc30 Qzea7 Qzf31 Qz1560 Qz9fd Qz183 Qz66d Qz159b Qza15 Qzb33.
Import Qzb34 Qzb1e Qz191 Qz5f6 Qz99c Qz516 Qz9b4 Qz9bf Qz9c8 Qz4be Qz19b Qz43a.
Import Qz9cc Qz6af Qz6b1 Qz9b5 Qz9c3 Qz681 Qz9c4 Qz9e6 Qz9e5 Qz9ed Qz9e4.
Import Qz9e2 Qz792 Qza00 Qz384 Qz9a8 Qz194 Qza01 Qza09 Qza0a Qza0b Qza14 Qza02.
Import Qzb18 Qzb19 Qzb35 Qzb1a Qzb36 Qzb37 Qzb51 Qzb93 Qzbd0 Qzb52 Qzb90 Qzb8f.
Import Qz7fa Qzbd1 Qzbd4 Qzc6d Qzc76 Qzc78 Qzca2 Qzca3 Qzc98 Qzc6c Qzca4 Qzcaa.
Import Qzca8 Qzcab Qz5ea Qzcce Qzccf Qzc9a Qzc86 Qzc83 Qz248 Qz2c8 Qz511 Qzcd0.
Import Qz1c7 Qzcd3 Qzcd2 Qzcd6 Qzcdb Qzcdc Qzd24 Qzd25 Qzd26 Qzd27 Qzd28 Qzd4a.
Import Qzd48 Qzd46 Qzd4b Qzd5c Qzd5d Qzce4 Qzce6 Qzce5 Qzc2f Qzd5e Qzd5f Qzd54.
Import Qzd57 Qzc2d Qzd60 Qz5c4 Qz9f7 Qz66e Qz9fc Qzd65 Qzd75 Qz6b3 Qzde6 Qz43d.
Import Qz319 Qz1ad Qzd0d Qzd19 Qzd18 Qzde7 Qzea5 Qz891 Qzea6 Qz60 Qz159c Qz156a.
Import Qz159d Qze61.
Import Qz1688.
Import panProps.
Import finite_map alist.
Import extra.
Import words alignment.
Import Qzff1 Qz167b Qz167e Qz167d Qz1689 Qz168a.
Import Qz168b Qz167f Qz1243 Qz168d Qz1690 Qz168e Qz1691.
Import Qzc97 Qz1694 Qz1680 Qz1681 Qz1682 Qz1683.
Import Qzeed Qz1679 Qz1678 Qz167a Qz4b7 Qz1684 Qz71 Qz72 Qzeba Qz62f Qz167c.
Import Qz94 Qz4a Qz356 Qz357 Qz3c Qz95 Qz105 Qz77 Qz358 Qz359.
Import Qz38b Qz7a Qz30f Qz303 Qz78 Qz304 Qz1d9 Qz7b Qz387 Qz249 Qze6.
Import Qz3b6 Qz37f Qz386 Qz4d Qz61 Qz2 Qz3b7 Qz4c Qz3b8 Qz3b9.
Import Qz1b Qz31 Qz29f Qz3bb Qz3ae Qz33d Qzca Qz3bc Qz75 Qz3bd Qz3bf.
Import Qz3be Qz3c0 Qz3c1 Qz3c2 Qz3c4 Qz3c5 Qz3c6 Qz3c7 Qz3c8 Qz37e Qz3c9 Qz3cc.
Import Qz9a Qz3ce Qz3cd Qz3cf Qz3d0 Qz342 Qz33c Qz3d1 Qz42a Qz42d Qz42e.
Import Qz42f Qz430 Qz3f7 Qz427 Qz435 Qz434 Qz432 Qz317 Qz318 Qz346 Qz327 Qz323.
Import Qz2f7 Qz443 Qz447 Qz43c Qz1c6 Qz611 Qz5ef Qz612 Qz62e Qz448.
Import Qzef1 Qz474 Qz354 Qzff0 Qzdf2 Qzff3 Qzff4 Qz1685 Qz1686 Qz9d3 Qz1005 Qz1687.
Import Qz44e Qz322 Qz34e Qz34f Qz469 Qz2c9 Qz195 Qz4d0 Qz4ba Qz2cd Qz4d2.
Import Qza6 Qz4d4 Qz4bb Qz2c7 Qz199 Qz70 Qz399 Qz3a8 Qz3a7 Qz4db Qz4dc Qz9ba.
Import Qz9be Qz9c0 Qz9bc Qz9b6 Qz9c1 Qz743 Qz315 Qz65a Qz321 Qzd87 Qzdcf.
Import Qz1695 Qz169b.
Import Qz168f Qzb30 Qzb2d Qz1692 Qz1693 Qz1698 Qz169a Qz1699 Qz4 Qz1697 Qz1244.
Import Qz5eb Qz1ce Qz8 Qz3af Qz401.
Import Qz169d Qz169c.
Import Parameters SourceSemantics.
Import option.
Import Qz13a6 Qz1245 Qz1246 Qz1247 Qzcb4 Qzcb2 Qz2fd Qzcb5 Qzcb0 Qzcb1 Qz1a0 Qz19f.
Import Qz1c8 Qz3b2 Qz40 Qz3f Qzcad Qz52 Qz13 Qzcb3 Qz0 Qz32 Qz91 Qz7c.
Import Qz2fe Qz4e8 Qzcae Qzcaf Qz35 Qz36.
Import Qz12f8 Qza20 Qza21 Qz9cc Qz5ea Qz1244 Qz99a Qz5eb Qz169c Qz169e.
Import Qz890 Qz15d Qz63a Qz63c Qz63d Qz650 Qz651 Qz64b Qz5c5 Qz161.
Import Qz186 Qz17c Qz653 Qz525 Qz5e0 Qz5c6 Qz562 Qz656 Qz657 Qz5d0 Qz658 Qz52c.
Import Qz5ce Qz65e Qz65d Qz65f Qz664 Qz665 Qz67d Qz67a Qz67e.
Import Qz15c Qz67f Qz157 Qz538 Qz15a Qz53e Qz577 Qz59c Qz560 Qz54c Qz598 Qz535.
Import Qz680 Qz69c Qz69a Qz68e Qz696 Qz69d Qz5d1 Qz685 Qz69e Qz682 Qz6ae.
Import Qz6ad Qz6b2 Qz6b4 Qz9c9 Qz9ca Qz9cb Qz9b2 Qz9cd Qza1f.
Import Qz169f Qz16a1 Qzca8.
Import Qzca7 Qzcea Qzce9 Qz16a0.
Import Qz16ac Qz16ab.
Import Qz16aa Qz31b Qz31d Qz31e Qz45 Qz16a8 LinRel Qz16a7 Qz16a2 Qz16a3 Qz16a4 LinDom.
Import Qz385 Qzd0 Qz16a9.
Import Qz16ad Qz16b1 Qz16c4 Qz16c3 Qz1698.
Import ZArith.
Import Qz124f Qz13a5 Qz16ae Qz16af Qz16b0 Qz16b5 Qz16b4 Qz16b9 Qz16bb Qz1250 Qz16b3 Qz16b7.
Import Qz945 Qz50b Qz5e5 Qz976 Qz16bf Qz16be RmdEffect ShaEffect.
Import Qz16c5.

Import Qz16d9 Qzccb Qz169c Qz169f Qz16a1 Qzca8 Qz1680.
Import Qz3ff Qz16c6 Qz16c9 Qzbe7 Qzca5 Qz16cb Qz5e2 Qz16cd Qz1012 Qz16ce Qzfdc.
Import Qz10b9 Qz16cf Qz16d0 Qz16d3 Qzcb7 Qzccc Qz16d4 Qz16d5 Qzcca Qz16d6 Qz16d7.
Import Qz16d8 Qzcb6 Qz13ac Qz13a9 Qz13aa Qz13ab Qz13a8 Qzcbe Qz16da.
Import Qz16db Qz16dc Qz16dd Qz16de Qz16df Qz16e0 Qz16e1 Qz16e3 Qz16e4 Qz16e5.
Import Qz1245 Qz1242 Qz1240 Qz1018 Qz93e Qz100d Qz101c Qzff5.
Import Qz186 Qz184 Qz9f8 Qz15e Qz181 Qz17c Qz162 Qz183 Qz17f Qz170 Qz157 Qz15c Qzdb.
Import Qz5f7 Qz5ed Qz2a5 Qz2f4 Qz2b8 Qz942.
Import Classical.
Local Abbreviation sys_body:=(function_body guestFn_process_unchecked_system_transaction).

(* Read-only calls of the setter prefix: htab_find_leaf, memeq, htab_first_diff. *)
Import Qz16ef Qz16e9.
Import Qz5 Qz17 Qz100d Qz7e Qz31f Qz1 Qzd6c Qzdd7 Qzdd9 Qzdd6 Qzd57 Qz4b Qz63 Qz3fa Qza4 Qz7 Qz93 Qz17e Qz196 Qz464 Qz51 Qz16f0 Qzddf Qz1684 Qz1686 Qz100e Qz16db Qz101c Qz93e Qz16ea Qz46 Qz45.
Import alignment.

Import Qz11fa Qz400 Qz401 Qz3fc Qz39b Qz3fa Qz436.
Import Qz16f4 Qz1a8 Qz1a6 Qz1016 Qz1015 Qz8c Qz7f Qz1a4 Qza4 Qz464.
Import Qz16ef Qz16ee Qz6b5 Qz16f3.
Import Qz16f8 Qz1704 Qz16ff Qz16f5 Qz16f7 Qzf0a Qz843 Qzd6b Qze5 Qz941 Qz2f4 Qz3a5 Qz16f2 Qz16f1 Qz5 Qz16f6 Qzded Qz889 Qz6b0 Qzd62 Qzdfe Qz6b7 Qzd57.
Open Scope N_scope.
Import Qz1705 Qz170d Qzf1d Qz170e Qz170f Qz16f3 Qz8c Qzefc Qzf80 Qzf11 Qza4 Qz16ea Qzf16.
Import Qz1710 Qz16f8 Qz16f7 Qz16f6 Qz16e4 Qz1247 Qz16e9 Qzd62 Qzded.
Import Qz1711 Qz15f3 Qz15f2 Qz100d Qz3c Qz1626 Qz465 Qz161c Qz161a Qz1621 Qz2ff Qz161f Qz1614.
Import Qz16f0 Qz50.
Import Qz9fd Qzd6b Qzd68 Qzd64 Qzd63.
Import Qzf0b Qzefa Qze1d.
Import Qz1714.
Import Qz15d4 Qz684 Qz6ae Qzd6c.
Import Qzddf Qz15fb Qz15fc Qz1605 Qzd59 Qz99a Qz2f5 Qz15b9 Qz1604 Qz15c4 Qz17 Qz2a0 Qz15db.
Import Qz1717.
Import Qzf78 Qzf7a Qz1227 Qzf76.
Import Qz1719.
Import Qz171b.
Import Qzc30 Qz183 Qze55 Qze58.
Import Qz171d.
Import Qz1718 Qz15fe Qze20.


Import Qz1721 Qz171f Qzd66.
Import Qz1722.
Import Qz1723 Qz171c Qz161d.
Import Qz1612 Qz1623.
Import Qz1727 Qz1728.
Import Qz171a Qz171e Qz679.
Import Qzdd9 Qz164f.
Import Qz172b Qz172d Qz1418 Qz51.
Import Qz1720 Qzdee Qze15 Qzdeb Qz39b.
Import Qz172e Qz1729 Qz1725 Qz1724 Qz15e6.
Import Qz6b1 Qz6b0 Qz681 Qz889 Qz6b2.
Import Qz1730 Qz1715 Qz1716 Qz1713.
Import Qz172f Qz1640 Qz1622 Qz1639 Qz1684 Qz16f1 Qz1712 Qz260.
Import Qz177c Qz177b Qz1731 Qz1733 Qz172a Qz1615 Qz15f0 Qz1618 Qz15f1 Qz1617 Qz67b Qzdd7 Qz46 Qzde9 Qz11fa Qzdea.
Import Qz177d Qz177f Qz17bf Qz17c0 Qz17c2 Qzc31.
Local Opaque guest_table guestAst evaluate.
(* rollback_live with its witnesses explicit: the same rn, prior, L and runtime layout can be shared with further facts. *)
Definition rollback_live_w {F}(s:state 64 F) bs pl rows n bo arr tx floor log kbuf address builder msg fence first rn prior L hp old fresh warm:=
FLOOKUP(globals s)journal_key=Some(ValWord rn) /\w2n rn<=journal_capacity /\
full_journal_directory s tx floor log kbuf address prior(w2n rn) /\
journal_targets s log(w2n rn)(known_journal_table s tx address prior) /\
runtime_lookup_layout s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm /\owner_hist s tx log /\
inner_extended s bs pl rows n bo arr tx log builder msg fence first L /\
(forall p,registered_storage_table prior p ->exists q,List.In q L /\table_address q=p).




(* The witness regions: fixed records and the segments of the witness's runtime group. *)
Definition witness_regions(bs tx log fence first:word 64)(G:list table_instance)(b:word 64)(len:N):=
(b=bs /\len=80) \/(b=tx /\len=72) \/(b=fence /\len=w2n first-w2n fence) \/(b=log /\len=journal_bytes) \/exists q,List.In q G /\instance_segments q b len.
(* rollback_live together with the witness storage cache, separated from the regions of the SAME witness. *)




(* rt_group_keep with the rebuilt layout explicit. *)
Theorem rt_group_keep_w {F}(en fin:state 64 F) bs pl rows n bo arr tx log builder msg fence first hp old fresh warm inners stop:
let owns:=message_table_regions bs pl rows n bo arr tx log builder fence first in
let items:=(old++fresh)++warm in
runtime_lookup_layout en bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ->
reusable_instance_group en hp owns(inners++items) ->(forall q m,List.In q inners ->List.In m items ->table_address q<>table_address m) ->
heap_ptr_at fin stop ->aligned 3 stop ->w2n hp<=w2n stop<=w2n heap_limit ->
FLOOKUP(globals fin)(strlit "bs")=FLOOKUP(globals en)(strlit "bs") ->FLOOKUP(globals fin)(strlit "ts")=FLOOKUP(globals en)(strlit "ts") ->
memaddrs fin=memaddrs en ->be fin=be en ->
(forall b len x,((b=bs /\len=80) \/(b=tx /\len=72) \/(b=fence /\len=w2n first-w2n fence) \/
exists q,List.In q(inners++items) /\instance_segments q b len) ->contained_word b len x ->memory fin x=memory en x) ->
runtime_lookup_layout fin bs pl rows n bo arr tx log builder msg fence first stop old fresh warm /\
inner_extended fin bs pl rows n bo arr tx log builder msg fence first inners.
Proof.
intros owns items Layen Gen Ne Pst Alt Span Gbs Gts Dfin Bfin Keep.
pose proof Layen as(_ & _ & _ & _ & _ & FM & MF & _ & _ & _ & Bl & Tl & Wl & _ & ND & Bnd).
assert(Gall:reusable_instance_group fin stop owns(inners++items)).
{ apply(runtime_group_data_frame en fin hp stop owns(inners++items)Gen(proj1 Span)Dfin Bfin).
intros q b n0 x I Seg Cell;exact(Keep b n0 x(or_intror(or_intror(or_intror(ex_intro _ q(conj I Seg)))))Cell). }
assert(Rec:forall x,contained_word bs 80 x \/contained_word tx 72 x \/contained_word msg 176 x ->memory fin x=memory en x).
{ intros x[Cx|[Cx|Cx]].
- exact(Keep bs 80 x(or_introl(conj eq_refl eq_refl))Cx).
- exact(Keep tx 72 x(or_intror(or_introl(conj eq_refl eq_refl)))Cx).
- apply(Keep fence(w2n first-w2n fence)x(or_intror(or_intror(or_introl(conj eq_refl eq_refl)))));unfold contained_word in *;lia. }
pose proof Layen as(H & _ & _ & BsTx & TxF & FM2 & MF2 & FH & _).
assert(Bo:List.Forall2(represents_block_row fin bs)(block_rows++[account_index_table])old).
{ apply(transfer_table_bindings en fin bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dfin|intros x V;apply Rec;left;exact V]|exact Bl].
intros row I;apply in_app_or in I as[I|[<-|[]]];[exact(planned_offsets _ _ block_rows_checked _ I)|reflexivity]. }
assert(To:List.Forall2(represents_block_row fin tx)tx_rows fresh).
{ apply(transfer_table_bindings en fin tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dfin|intros x V;apply Rec;right;left;exact V]|exact Tl].
intros row I;unfold tx_rows in I;cbn[List.In]in I;repeat destruct I as[<-|I];try contradiction;reflexivity || (vm_compute;discriminate). }
assert(Wo:List.Forall2(represents_block_row fin msg)message_access_rows warm).
{ apply(transfer_table_bindings en fin msg _ _ 176 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dfin|intros x V;apply Rec;right;right;exact V]|exact Wl].
intros row [<-|[<-|[]]];vm_compute;discriminate. }
assert(Layf:runtime_lookup_layout fin bs pl rows n bo arr tx log builder msg fence first stop old fresh warm).
{ apply(layout_rebuild2 en fin bs pl rows n bo arr tx log builder msg fence first hp stop old fresh warm _ _ _ Layen Pst Alt Span Gbs Gts Bo To Wo).
- apply(group_sub fin stop owns(inners++items));[|exact Gall].
intros x I;apply in_or_app;right;exact I.
- exact ND. }
split;[exact Layf|].
intros hq o2 f2 w2 Lay2.
pose proof Lay2 as(Hq & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bo2 & To2 & Wo2 & Gr2 & _).
pose proof(heap_fold fin stop hq Pst Hq)as Eq;subst hq.
assert(RdA:forall x,List.In x((old++fresh)++warm) ->reusable_instance_ready fin stop x).
{ intros x I;exact(proj1(proj1 Gall x(in_or_app _ _ _(or_intror I)))). }
assert(RdB:forall x,List.In x((o2++f2)++w2) ->reusable_instance_ready fin stop x)by(intros x I;exact(proj1(proj1 Gr2 x I))).
assert(Eo:o2=old)by(apply(rows_unique fin bs _ stop stop o2 _ Bo2 Bo);intros x I;[apply RdB|apply RdA];apply in_or_app;left;apply in_or_app;left;exact I).
assert(Ef:f2=fresh)by(apply(rows_unique fin tx _ stop stop f2 _ To2 To);intros x I;[apply RdB|apply RdA];apply in_or_app;left;apply in_or_app;right;exact I).
assert(Ew:w2=warm)by(apply(rows_unique fin msg _ stop stop w2 _ Wo2 Wo);intros x I;[apply RdB|apply RdA];apply in_or_app;right;exact I).
subst o2 f2 w2.
split;[exact Gall|exact Ne].
Qed.
Section AFootW.
Context {F:Type}(s t:state 64 F)(bs pl rows n bo arr tx floor log kbuf address:word 64)(builder:Qzd62.builder_region)(msg fence first hp stop:word 64)(prior L:list table_instance).
Hypothesis H:heap_ptr_at s hp.
Hypothesis Pt:heap_ptr_at t stop.
Hypothesis Al:aligned 3 stop.
Hypothesis Span:w2n hp<=w2n stop<=w2n heap_limit.
Hypothesis Dom:memaddrs t=memaddrs s.
Hypothesis Byt:be t=be s.
Hypothesis Keep:forall a,contained_word bs 80 a \/contained_word tx 72 a \/contained_word msg 176 a \/contained_word log journal_bytes a ->memory t a=memory s a.
Hypothesis KeepO:forall off r b len a,List.In off[16;48;64] ->gas_cell s tx off=Word(table_address r) ->truncate_row s hp r ->
instance_segments r b len ->contained_word b len a ->memory t a=memory s a.
Hypothesis KeepD:forall outer rws r b len a,(forall ptr,registered_storage_table rws ptr <->registered_storage_table prior ptr) ->
table_address outer=address ->transaction_storage_directory s tx hp log kbuf outer rws ->(r=outer \/List.In r rws) ->
instance_segments r b len ->contained_word b len a ->memory t a=memory s a.
Lemma jcell_afootW(i:word 64) off:w2n i<journal_capacity ->w2n log+journal_bytes<=dimword 64 ->off+8<=32 ->
gas_cell t(journal_slot log i)off=gas_cell s(journal_slot log i)off.
Proof.
intros I Fit O;destruct(journal_slot_range log i I Fit)as(Ps & Es);unfold gas_cell;apply Keep;right;right;right.
unfold contained_word;rewrite frame_slot_offset by lia;lia.
Qed.
Lemma txcell_afootW off:w2n tx+72<dimword 64 ->off+8<=72 ->gas_cell t tx off=gas_cell s tx off.
Proof. intros Fit O;unfold gas_cell;apply Keep;right;left;unfold contained_word;rewrite frame_slot_offset by lia;lia. Qed.
Lemma rjk_afootW c r:retained_journal_keys s log c hp r ->c<=journal_capacity ->w2n log+journal_bytes<=dimword 64 ->
retained_journal_keys t log c stop r.
Proof.
intros K Cap Fit i I C0;rewrite(jcell_afootW i 0 ltac:(lia)Fit ltac:(lia))in C0.
destruct(K i I C0)as(key & K8 & st & A1 & A2 & B1 & B2 & Sep).
exists key;split;[rewrite(jcell_afootW i 8 ltac:(lia)Fit ltac:(lia));exact K8|].
exists st;refine(conj A1(conj A2(conj B1(conj _ Sep))));lia.
Qed.
(* rollback_live survives any step that keeps its footprint, the journal and table globals, and only grows the heap. *)
Theorem rollback_live_assemble_w rn o2 f2 w2:
FLOOKUP(globals s)journal_key=Some(ValWord rn) ->w2n rn<=journal_capacity ->
full_journal_directory s tx floor log kbuf address prior(w2n rn) ->
journal_targets s log(w2n rn)(known_journal_table s tx address prior) ->
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->owner_hist s tx log ->
(forall p,registered_storage_table prior p ->exists q,List.In q L /\table_address q=p) ->
runtime_lookup_layout t bs pl rows n bo arr tx log builder msg fence first stop o2 f2 w2 ->
inner_extended t bs pl rows n bo arr tx log builder msg fence first L ->
FLOOKUP(globals t)journal_key=FLOOKUP(globals s)journal_key ->
FLOOKUP(globals t)(strlit "journal")=FLOOKUP(globals s)(strlit "journal") ->
FLOOKUP(globals t)(strlit "journal_cap")=FLOOKUP(globals s)(strlit "journal_cap") ->
FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
rollback_live_w t bs pl rows n bo arr tx floor log kbuf address builder msg fence first rn prior L stop o2 f2 w2.
Proof.
intros N Cap D T R O Cv Ry Ey Kj Kl Kc Gbs Gts Before After.
pose proof R as(hq & old & fresh & warm & Hq & _ & _ & _ & TxF & FM & MF & FH & _).
pose proof(heap_fold s hp hq H Hq)as Eh;subst hq.
assert(TxHp:w2n tx+72<=w2n hp)by lia.
assert(Fit:w2n log+journal_bytes<=dimword 64)by(pose proof(w2n_lt hp);lia).
assert(TxFit:w2n tx+72<dimword 64)by(pose proof(w2n_lt hp);lia).
assert(Ny:FLOOKUP(globals t)journal_key=Some(ValWord rn))by(rewrite Kj;exact N).
assert(Oy:owner_hist t tx log).
{ apply(owner_hist_keep_c s t tx log hp rn stop rn H N(N.le_refl _)O Pt(proj1 Span)Ny Dom Byt).
- intros off r0 Io Gc T0 b len x Seg Cell;exact(KeepO off r0 b len x Io Gc T0 Seg Cell).
- intros o0 Oo;exact(txcell_afootW o0 TxFit Oo).
- intros i o0 I Oo;apply jcell_afootW;[lia|exact Fit|destruct Oo as[-> | ->];lia]. }
refine(conj Ny(conj Cap(conj _(conj _(conj Ry(conj Oy(conj Ey Cv))))))).
- destruct D as(h0 & outer & rws & Reg & Grow & Id & Dir & Ptr & Keys & Inner).
pose proof Dir as(_ & _ & _ & _ & H0 & _ & _ & _ & Sd & _).
pose proof(heap_fold s hp h0 H H0)as E0;subst h0.
destruct Sd as(Tro & _ & Rws & _).
exists stop,outer,rws;split;[exact Reg|split;[destruct Span;lia|split;[exact Id|split;[|split;[|split]]]]].
+ apply(transaction_storage_directory_frame s t tx hp stop log kbuf outer rws Dir TxHp Pt Al Span);[|exact Dom|exact Byt|].
* intros k Ik;destruct Ik as[<-|[<-|[<-|[]]]];[exact Gts|exact Kl|exact Kc].
* intros b n0 a Rg Cw;destruct Rg as[(-> & ->)|[Seg|(r & Ir & Seg)]].
-- apply Keep;right;left;exact Cw.
-- exact(KeepD outer rws outer b n0 a Reg Id Dir(or_introl eq_refl)Seg Cw).
-- exact(KeepD outer rws r b n0 a Reg Id Dir(or_intror Ir)Seg Cw).
+ intros i I C0 C16.
rewrite(jcell_afootW i 0 ltac:(lia)Fit ltac:(lia))in C0;rewrite(jcell_afootW i 16 ltac:(lia)Fit ltac:(lia))in C16.
destruct(Ptr i I C0 C16)as(ptr & P24 & Rp);exists ptr;split;[|exact Rp].
rewrite(jcell_afootW i 24 ltac:(lia)Fit ltac:(lia));exact P24.
+ exact(rjk_afootW _ outer Keys Cap Fit).
+ intros r Ir;destruct(Inner r Ir)as(Lo & Rk);split;[exact Lo|exact(rjk_afootW _ r Rk Cap Fit)].
- intros i I;destruct(T i I)as(tab & key & o & W0 & W8 & W24 & Kn).
exists tab,key,o;rewrite(jcell_afootW i 0 ltac:(lia)Fit ltac:(lia)),(jcell_afootW i 8 ltac:(lia)Fit ltac:(lia)),(jcell_afootW i 24 ltac:(lia)Fit ltac:(lia)).
refine(conj W0(conj W8(conj W24 _))).
destruct Kn as[(off & Io & Ma & Gc)|Kn];[left|right;exact Kn].
exists off;split;[exact Io|split;[rewrite Dom;exact Ma|]].
assert(Off:off<=64)by(destruct Io as[<-|[<-|[<-|[]]]];lia).
rewrite(txcell_afootW off TxFit ltac:(lia));exact Gc.
Qed.
End AFootW.
End Qz194c.

Module Qz194d.
Import Base.
Import words.
Import finite_map.
Import panSem.
Import Qz194c Qz1730 Qz1715 Qz1640 Qz11fa Qzd6c Qzd5c Qzd63 Qzd64 Qzd68 Qzd6b Qz9fd Qz260 Qzd57 Qz1622 Qzebd Qz161 Qzdb Qz7f.
Import ListNotations.
Open Scope N_scope.

Theorem rollback_empty_directory_entry {F}(s:state 64 F)bs pl rows count bo arr tx floor log kbuf address builder msg fence first hp old fresh warm:
runtime_lookup_layout s bs pl rows count bo arr tx log builder msg fence first hp old fresh warm ->
FLOOKUP(globals s)journal_key=Some(ValWord(n2w 0)) ->
full_journal_directory s tx floor log kbuf address [] 0 ->
(forall off,List.In off[16;48;64] ->exists tab,gas_cell s tx off=Word tab /\root_known_empty s tab) ->
rollback_live_w s bs pl rows count bo arr tx floor log kbuf address builder msg fence first (n2w 0) [] [] hp old fresh warm.
Proof.
intros Lay Count Directory Empty.
assert(Own:message_table_regions bs pl rows count bo arr tx log builder fence first log journal_bytes).
{ unfold message_table_regions,add_interval,plus_tx_record,withdrawal_block_regions,journal_output_regions;left;left;right;right;right;left;right;split;reflexivity. }
assert(History:=owner_hist_init s bs pl rows count bo arr tx log builder msg fence first (ex_intro _ hp(ex_intro _ old(ex_intro _ fresh(ex_intro _ warm Lay)))) Own Count Empty).
unfold rollback_live_w;change(w2n(n2w 0:word 64))with 0.
refine(conj Count(conj (N.le_0_l _)(conj Directory(conj (journal_targets_empty _ _ _)(conj Lay(conj History _)))))).
split.
- intros h os fs ws L;split;[|intros r m Bad;contradiction].
destruct L as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Group & _);exact Group.
- intros p(q & Bad & _);contradiction.
Qed.
End Qz194d.

Module Qz194e.
Import Base.
Import words.
Import finite_map.
Import panSem.
Import Qz194c Qz1730 Qz1715 Qz1640 Qz11fa Qzd6c Qzd5c Qzd63 Qzd64 Qzd68 Qzd6b Qz9fd Qz260 Qzd57 Qz1622 Qzebd Qz161 Qzdb Qz7f.
Import ListNotations.
Open Scope N_scope.

Import string.
Import mlstring.
Import Parameters.
Import Qz194d Qz160f Qz6b0 Qzd66 Qz889 Qz6b5 Qz183 Qz9f7 Qz39b Qze1d Qzc30 Qz1618 Qz15e6 Qz1614 Qz1612 Qz4b.

Theorem rollback_empty_message_entry {F}(s:state 64 F)bs pl rows count bo arr tx floor log kbuf address builder msg fence first:
active_message_tables s bs pl rows count bo arr tx log builder msg fence first ->
sourceBase<=w2n bs ->w2n floor<=w2n first ->w2n log+journal_bytes<=w2n address ->
FLOOKUP(globals s)journal_key=Some(ValWord(n2w 0)) ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->
FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) ->
gas_cell s tx 32=Word address ->leaf_table_slot s address 24(n2w 0) ->
(forall off,List.In off[16;48;64] ->exists tab,gas_cell s tx off=Word tab /\root_known_empty s tab) ->
exists hp old fresh warm,rollback_live_w s bs pl rows count bo arr tx floor log kbuf address builder msg fence first (n2w 0) [] [] hp old fresh warm.
Proof.
intros Active Base Floor Address Count Journal Cap Addr Zero Owners.
destruct Active as(hp & old & fresh & warm & Ptr & Al & Lim & Bs & Tx & Fence & Msg & Bound & BsName & Ts & Bl & Tr & Wa & Group & ND & Bounds).
destruct(row_binding_member s tx _ _ (Build_record_table 32 20 24 8) Tr ltac:(cbn[tx_rows List.In];tauto))as(xs & outer & ys & Eq & Slot & Width & Stride).
assert(I:List.In outer((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;right;rewrite Eq;apply in_elt).
change(leaf_table_slot s tx 32(table_address outer))in Slot.
assert(address=table_address outer)by(rewrite (proj2 Slot)in Addr;now injection Addr);subst address.
destruct(empty_storage_registry s hp outer (proj1(proj1 Group outer I)) Zero)as(Row & Empty & Terminal).
assert(Dir:transaction_storage_directory s tx hp log kbuf outer []).
{ refine(conj Ts(conj Slot(conj _ (conj Al(conj Ptr(conj Lim(conj Journal(conj Cap(conj _ Terminal)))))))));[lia|].
refine(conj Row(conj Address(conj _ _)));[intros r []|intros r q []]. }
exists hp,old,fresh,warm;refine(rollback_empty_directory_entry s bs pl rows count bo arr tx floor log kbuf (table_address outer) builder msg fence first hp old fresh warm _ Count _ Owners).
- exact(conj Ptr(conj Al(conj Lim(conj Bs(conj Tx(conj Fence(conj Msg(conj Bound(conj BsName(conj Ts(conj Bl(conj Tr(conj Wa(conj(seed_runtime_group s hp _ _ Group)(conj ND Bounds))))))))))))))).
- exists hp,outer,[];refine(conj(fun _=>iff_refl _)(conj _ (conj eq_refl(conj Dir(conj _ (conj _ _))))));[lia|intros i Lt;lia|apply retained_keys_empty|intros r []].
Qed.
End Qz194e.

Module Qz194f.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qz154e Qz1560 Qzde3 Qz993 Qzd6a Qzd82 Qz889 Qz6b5 Qz6b0 Qzd63 Qzd62 Qz9ec Qzc30 Qz50 Qz8c Qz17 Qz1d Qz5 Qz3 Qz7e Qz19d Qzdb Qz9fd Qzd66 Qzd64 Qz183 Qz1 Qz66d Qz67b.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import Qz1566 Qz1926 Qz192d Qz192e Qz192f Qz1930 Qz1931 Qz1932 Qz1933.

(* Pair (account + storage index) version of CatalogReadMark. *)

Import Qz1935 Qz1936 Qz9f7 Qz9fd Qz162 Qz680 Qzd77 Qzd6b Qze5 Qz46 Qz16df Qz4b Qzc30 Qz889.
Import Parameters.
(* P5 head seed: journal-target headers against the message tables and the child frame. *)
Import Qz1937 Qz194b Qz1935 Qz194a Qz1936 Qz1760 Qz194e Qz194c Qz1733 Qz161 Qz183 Qzd57 Qzebd Qz46 Qz67b Qzd6b.
Definition launch_journal_fields {F}(x:state 64 F)(log:word 64):=
FLOOKUP(globals x)journal_key=Some(ValWord(n2w 0)) /\FLOOKUP(globals x)(strlit "journal")=Some(ValWord log) /\
FLOOKUP(globals x)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)).
(* P5 head seed: the empty-journal facts needed by rollback_empty_message_entry, carried as one predicate. *)
Definition launch_rollback_seed {F}(x:state 64 F)(tx log address:word 64):=
launch_journal_fields x log /\w2n tx+72<=w2n address /\w2n log+journal_bytes<=w2n tx /\w2n address+88<=scratchStart /\
gas_cell x tx 32=Word address /\leaf_table_slot x address 24(n2w 0) /\
forall off,List.In off[16;48;64] ->exists tab,gas_cell x tx off=Word tab /\root_known_empty x tab /\w2n tab+88<=scratchStart.
Lemma seed_from_after {F}(m after x:state 64 F) bs pl rows n bo arr tx log builder msg fence first owns address:
(forall b len,message_table_regions bs pl rows n bo arr tx log builder fence first b len ->owns b len) ->
message_tables_owning after bs tx msg fence first owns ->active_block_transaction_tables after bs pl rows n bo arr tx log builder ->
empty_rollback_fields after tx log address ->txh_keep m after tx ->txh_keep m x tx ->
memaddrs x=memaddrs after ->launch_journal_fields x log ->
launch_rollback_seed x tx log address.
Proof.
intros Cover Own G(AF & LF & _ & _ & _ & Slot & (Dm & Leaf) & Roots) Ka Kx Dom LJ.
assert(Fit:w2n tx+72<dimword 64)by(pose proof(w2n_lt address);lia).
assert(K:forall a,contained_word tx 72 a \/journal_header after tx a ->memory x a=memory after a).
{ intros a H.
assert(H':contained_word tx 72 a \/journal_header m tx a)
by(destruct H as[In|Ha];[left;exact In|right;exact(header_slot_kept m after tx a Fit(fun b B=>eq_sym(Ka b(or_introl B)))Ha)]).
rewrite(Kx a H'),(Ka a H');reflexivity. }
assert(Hdr:forall j tab off,List.In j[16;32;48;64;24;56] ->gas_cell after tx j=Word tab ->off+8<=88 ->
w2n tab+88<=scratchStart /\gas_cell x tab off=gas_cell after tab off).
{ intros j tab off Ij Gj Off.
destruct(journal_header_layout after bs pl rows n bo arr tx log builder j tab G Ij Gj)as(hp & _ & Lo & Hi & _).
assert(Lim:w2n tab+88<dimword 64)by(pose proof(w2n_lt hp);lia).
assert(C:forall o,o+8<=88 ->contained_word tab 88(tab+n2w o)%w)by(intros o O;unfold contained_word;rewrite frame_slot_offset by lia;lia).
split.
- destruct(header_msg_layout after bs pl rows n bo arr tx log builder msg fence first owns(tab+n2w 80)%w Cover Own
(ex_intro _ j(ex_intro _ tab(conj Ij(conj Gj(C 80 ltac:(lia)))))))as(S & _).
rewrite frame_slot_offset in S by lia;lia.
- unfold gas_cell;apply K;right;exists j,tab;exact(conj Ij(conj Gj(C off Off))). }
assert(TxC:forall off,off<=64 ->gas_cell x tx off=gas_cell after tx off).
{ intros off O;unfold gas_cell;apply K;left;unfold contained_word;rewrite frame_slot_offset by lia;lia. }
destruct(Hdr 32 address 24 ltac:(cbn;tauto) Slot ltac:(lia))as(AS & A24).
refine(conj LJ(conj AF(conj LF(conj AS(conj _(conj _ _)))))).
- rewrite TxC by lia;exact Slot.
- split;[rewrite Dom;exact Dm|rewrite A24;exact Leaf].
- intros off Io;destruct(Roots off ltac:(cbn in Io|-*;tauto))as(p & Gp & Rp).
assert(Ij:List.In off[16;32;48;64;24;56])by(cbn in Io|-*;tauto).
destruct(Hdr off p 56 Ij Gp ltac:(lia))as(PS & P56).
exists p;split;[rewrite TxC by(cbn in Io;lia);exact Gp|split;[unfold root_known_empty in *;rewrite P56;exact Rp|exact PS]].
Qed.
Lemma seed_low {F}(x y:state 64 F) tx log address:
launch_rollback_seed x tx log address ->
(forall k,List.In k[journal_key;strlit "journal";strlit "journal_cap"] ->FLOOKUP(globals y)k=FLOOKUP(globals x)k) ->
memaddrs y=memaddrs x ->(forall a,w2n a+8<=scratchStart ->memory y a=memory x a) ->
launch_rollback_seed y tx log address.
Proof.
intros((Z & J & C) & AF & LF & AS & Slot & (Dm & Leaf) & Roots) Ks Dom Low.
assert(Lim:w2n address+88<dimword 64)by(change scratchStart with 2952790016 in AS;change(dimword 64)with 18446744073709551616;lia).
assert(TxC:forall off,off<=64 ->gas_cell y tx off=gas_cell x tx off).
{ intros off O;unfold gas_cell;apply Low;rewrite frame_slot_offset by lia;change scratchStart with 2952790016 in AS|-*;lia. }
refine(conj _(conj AF(conj LF(conj AS(conj _(conj _ _)))))).
- unfold launch_journal_fields;rewrite(Ks journal_key),(Ks(strlit "journal")),(Ks(strlit "journal_cap"))by(cbn;tauto);exact(conj Z(conj J C)).
- rewrite TxC by lia;exact Slot.
- split;[rewrite Dom;exact Dm|unfold gas_cell in *;rewrite Low;[exact Leaf|rewrite frame_slot_offset by lia;lia]].
- intros off Io;destruct(Roots off Io)as(p & Gp & Rp & PS);exists p.
assert(PL:w2n p+88<dimword 64)by(change scratchStart with 2952790016 in PS;change(dimword 64)with 18446744073709551616;lia).
split;[rewrite TxC by(cbn in Io;lia);exact Gp|split;[unfold root_known_empty,gas_cell in *;rewrite Low;[exact Rp|rewrite frame_slot_offset by lia;lia]|exact PS]].
Qed.
End Qz194f.

Module Qz1950.
Import Qz45b.
Import Qz90 Qz125 Qz46.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import Qz1911 Qz18a4 Qz1912 Qz1bf Qz1c5 Qze5 Qz17 Qzef9 Qz13e8 Qz18f9 Qz18fa Qz13fd Qz13ff Qz18fd Qz4b Qz162 Qzde9 Qz1a3 Qz31f Qzd6b Qzdb Qz50.
Import Qz1916 Qz191a Qz1d Qz7e Qz2ff Qzf0b Qz18a9 Qzd6c Qz13e7.
Open Scope N_scope.
Import Qz191b Qz13e9 Qzed6 Qzdff Qzed7 Qz46 Qz45f Qz51.
Import RegisteredStackPhrase Qzc Qz10 Qzef8 Qz2df Qzf25 Qz4eb Qz1bf Qz1c1 Qz482.
Import Qz2f5.
Import Ast.
Import Qz5 Qz3.
Import Qz2d9.
Local Opaque evaluate guest_table dispatcher guestAst.
Import Qz1733 Qz1727 Qz17b6 Qzd57 Qz260 Qzdff Qzed8 Qzd62 Qze5f.
Import Qz191f Qzedd Qz2a5 Qz461 Qz1c1 Qz251 Qzdb Qz1 Qz19d.
Definition rollback_counter_keys:=[journal_key;strlit "journal";strlit "journal_cap"].
Example stack_helpers_keep_rollback_counters:
forallb(fun k=>forallb(preserves_key k 7)effect_helpers)rollback_counter_keys=true.
Proof. vm_compute;reflexivity. Qed.
Lemma opcode_rollback_keys {F}(s t:state 64 F)op fuel r:
mapped s ->has_word s(strlit "op")op ->opcode_effect_check stack_effect fuel op=true ->
evaluate(dispatcher,s)=(r,t) ->finish_or_error r ->
forall key,List.In key rollback_counter_keys ->FLOOKUP(globals t)key=FLOOKUP(globals s)key.
Proof.
intros M Arg Check Run Flow key In.
set(P:=fun x:state 64 F=>FLOOKUP(globals x)key=FLOOKUP(globals s)key).
refine(checked_opcode_effects dispatcher s P _ stack_effect _ M fuel op s t r Check Arg (reached_root _ _) eq_refl Run Flow).
- intros x y Eq _ _ H;unfold P;rewrite(f_equal snd Eq:globals y=globals x);exact H.
- intros site f args Checked Here x p ls rt o z At P0 (vs & _ & L & _) Call End;pose proof(path_code _ _ (proj1 M) _ _ At)as C;rewrite C in L.
pose proof((proj1(forallb_forall _ _))stack_helpers_keep_rollback_counters key In)as Keys.
pose proof((proj1(forallb_forall _ _))Keys f (effect_member f Checked))as K.
exact(eq_trans(preserves_key_sound key 7 f K vs p ls rt L (set_locals ls(dec_clock x)) z o C Call) P0).
Qed.
End Qz1950.

Module Qz1951.
Import Qz45b.
Import Qz90 Qz125 Qz46.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import Qz1911 Qz18a4 Qz1912 Qz1bf Qz1c5 Qze5 Qz17 Qzef9 Qz13e8 Qz18f9 Qz18fa Qz13fd Qz13ff Qz18fd Qz4b Qz162 Qzde9 Qz1a3 Qz31f Qzd6b Qzdb Qz50.
Import Qz1916 Qz191a Qz1d Qz7e Qz2ff Qzf0b Qz18a9 Qzd6c Qz13e7.
Open Scope N_scope.
Import Qz191b Qz13e9 Qzed6 Qzdff Qzed7 Qz46 Qz45f Qz51.
Import RegisteredStackPhrase Qzc Qz10 Qzef8 Qz2df Qzf25 Qz4eb Qz1bf Qz1c1 Qz482.
Import Qz2f5.
Import Ast.
Import Qz5 Qz3.
Import Qz2d9.
Local Opaque evaluate guest_table dispatcher guestAst.
Import Qz1733 Qz1727 Qz17b6 Qzd57 Qz260 Qzdff Qzed8 Qzd62 Qze5f.
Import Qz191f Qzedd Qz2a5 Qz461 Qz1c1 Qz251 Qzdb Qz1 Qz19d.
Import Qz1950 Qz13f9 Qz710 ProtectedGlobal.
Example push_rollback_keys_checked:
forallb(fun k=>preserves_key k 8(strlit "op_push"))rollback_counter_keys=true.
Proof. vm_compute;reflexivity. Qed.
End Qz1951.

Module Qz1952.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1242 Qz1647 Qz5dc Qz43b Qz2f4 Qz78e Qzc77 Qz40a Qz1677 Qz3a5 Qz2b7.
Import Parameters.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import panSem.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import Qz3 Qz5 Qz1 Qz2bf Qz2a5 Qz2b8 Qz90 Qz9df Qzd89 Qz39b Qz101b Qze5.
Import Qz46 Qzdb Qzd8a Qzd8d Qz251 Qz2a3 Qz1bf Qz1c5 Qz7e Qz50 Qzdef Qzd6b.
Import Qzd77 Qzde9 Qz17 Qz2f5 ProtectedGlobal Qz162 Qz4b Qz1a3 Qze5f Qzed2 Qz2df Qz2b2.
Import Qz2d9 Qzc Qz10 Qz7f Qz1a8 Qz4fa Qz45b Qzed3 Qz4f4 Qz4eb.
Import Qzed4 Qzed6 Qzdff Qz1a2 Qz461 Qz31f Qzdf8 Qzdfe Qz2ff Qz106 Qze2 Qz19d.
Import Qzed7 Qzed8 Qz45f Qz51 Qzede Qzedf Qzedb Qzedd Qz464 Qzef5 Qzef4 PlacedSites.
Import Qzfc4 Qzfc5 Qzfc6 Qz4f8 Qzf21 Qz4ac Qz64 Qz152 Qz2e4 Qzfd0 RunInvCont Qzfc7.
Import Qz944 Qzfc9 SiteEm Qzfbb Qzfba Qzfa6 Qzfac Qzf95 Qzfb8.
Import Qzfb9 Qzf9e Qzfcc Qzfd1 Qzfd2 Qzfce Qz441 Qz440 Qz444 Qzee9 Qz942 Qzfd3.
Import Qz943 HandlerFam3 Qzfd4 CoreSites2 Qzfa0 Qzfc0 Qzee1 Qzee5 Qzee4 Qz941 CoreSites3.
Import Qz100a Qz1a4 Qza4 Qz1be Qz100b Qz5f Qz63 Qz2f9 Qz100c Qz93e Qz4bf Qz100d.
Import Qzfb2 Qzfb1 Qz11f Qzfa8 Qz1a6 Qzf9c Qze4 Qzf9b Qz100e Qz1016 Qz1017 Qz1018.
Import Qz101a Qz3fe Qz3fc Qz3fa Qz7 Qzfbc Qz1015 Qz49 Qz2a0 Qz101c Qz8d9 Qz123d.
Import Qz123e Qz123f Qz1240 Qz1241 Qz1037 Qz5f5 Qz14b3 Qz5d9 Qz5da Qz316 Qz1d Qz5db.
Import Qz31a Qz5dd Qz1673 Qz166d Qz166e Qz1671 Qze75 Qz4d1 Qz1006 Qz1674 Qz6ba.
Import Qz975 Qz6ca Qz972 Qz973 Qz79b Qz123 Qzfd7 Qz29d Qz9dc Qzfd8.
Import Qzd0e Qzfda Qzfdb Qz977 Qz6c5 Qz159 Qz9de Qzd0f Qz5fa Qz436.
Import Qz46b Qz22 Qz31c Qz320 Qz99a Qz97e Qz431 Qz442 Qz6c0 Qz2f0 Qz400 Qz655.
Import Qz654 Qz5f7 Qz5ed Qz4b8 Qz4cb Qz5f8 Qz631 Qz3a4 Qz9e3 Qzd13 Qz5f9.
Import Qzfdd Qz60f Qz5d6 Qz4c1 Qz63b Qz630 Qz9b3 Qz632 Qz349 Qz5f2.
Import Qz633 Qz659 Qz3ac Qz46c Qz46a Qzd6c Qz638 Qz954 Qz6b8 Qz5f3 Qz634 Qz652.
Import Qzfed Qzfec Qzfee Qz19e Qz8c Qz5d2 Qz6a2 Qzd10 Qzaea Qzfd9.
Import Qzfeb Qzfde Qz196 Qzd7 Qza8 Qz126 Qz131 Qz197 Qz48 Qz3e Qz150 Qz3c3.
Import Qz198 Qz2b9 Qz4ab Qz4ad Qz2cb Qz352 Qz93f Qz9b0 Qzee0 Qz940 Qzee6.
Import Qzee7 Qz6d1 Qz43e Qz2f6 Qzeea Qzeeb Qzeee Qzeef Qz2b4 Qzfa3 Qzd91 Qz2a8.
Import Qz337 Qzfa4 Qzfcd Qzfef Qzff5 Qzff6 LowCells Qzff7 Qzff8 Qzffb Qzffc Qzdc8.
Import Qz843 Qzffd Qzffe Qzfff Qz4d6 Qz1000 Qz1004 Qz437 Qz4da.
Import Qz4d9 Qz1675 Qz1676 Qz1001 Qz1003 Qzd86 Qz4d5 Qz1002 Qz1672 Qz1670 Qz996.
Import Qzcda Qzd63 Qzd6a Qzd64 Qzd62 Qz9ec Qz1502 Qz684 Qzc2c Qz1569 Qz9ff Qza12.
Import Qz1568 Qz1134 Qz9b7 Qz1521 Qz14f3 Qz14d5 Qzced Qz99b Qz6b7 Qzcef Qz147d Qzd56.
Import Qz1567 Qz1557 Qzae9 Qz1471 Qz1566 Qz154e Qz1543 Qz1545 Qz14e9 Qz14e7 Qz14be Qz151c.
Import Qz14f2 Qzde3 Qz993 Qzde5 Qzcfa Qz146f Qz1544 Qze63 Qzd66 Qz67b Qzd82 Qz889.
Import Qz6b5 Qz6b0 Qzc30 Qzea7 Qzf31 Qz1560 Qz9fd Qz183 Qz66d Qz159b Qza15 Qzb33.
Import Qzb34 Qzb1e Qz191 Qz5f6 Qz99c Qz516 Qz9b4 Qz9bf Qz9c8 Qz4be Qz19b Qz43a.
Import Qz9cc Qz6af Qz6b1 Qz9b5 Qz9c3 Qz681 Qz9c4 Qz9e6 Qz9e5 Qz9ed Qz9e4.
Import Qz9e2 Qz792 Qza00 Qz384 Qz9a8 Qz194 Qza01 Qza09 Qza0a Qza0b Qza14 Qza02.
Import Qzb18 Qzb19 Qzb35 Qzb1a Qzb36 Qzb37 Qzb51 Qzb93 Qzbd0 Qzb52 Qzb90 Qzb8f.
Import Qz7fa Qzbd1 Qzbd4 Qzc6d Qzc76 Qzc78 Qzca2 Qzca3 Qzc98 Qzc6c Qzca4 Qzcaa.
Import Qzca8 Qzcab Qz5ea Qzcce Qzccf Qzc9a Qzc86 Qzc83 Qz248 Qz2c8 Qz511 Qzcd0.
Import Qz1c7 Qzcd3 Qzcd2 Qzcd6 Qzcdb Qzcdc Qzd24 Qzd25 Qzd26 Qzd27 Qzd28 Qzd4a.
Import Qzd48 Qzd46 Qzd4b Qzd5c Qzd5d Qzce4 Qzce6 Qzce5 Qzc2f Qzd5e Qzd5f Qzd54.
Import Qzd57 Qzc2d Qzd60 Qz5c4 Qz9f7 Qz66e Qz9fc Qzd65 Qzd75 Qz6b3 Qzde6 Qz43d.
Import Qz319 Qz1ad Qzd0d Qzd19 Qzd18 Qzde7 Qzea5 Qz891 Qzea6 Qz60 Qz159c Qz156a.
Import Qz159d Qze61.
Import Qz1688.
Import panProps.
Import finite_map alist.
Import extra.
Import words alignment.
Import Qzff1 Qz167b Qz167e Qz167d Qz1689 Qz168a.
Import Qz168b Qz167f Qz1243 Qz168d Qz1690 Qz168e Qz1691.
Import Qzc97 Qz1694 Qz1680 Qz1681 Qz1682 Qz1683.
Import Qzeed Qz1679 Qz1678 Qz167a Qz4b7 Qz1684 Qz71 Qz72 Qzeba Qz62f Qz167c.
Import Qz94 Qz4a Qz356 Qz357 Qz3c Qz95 Qz105 Qz77 Qz358 Qz359.
Import Qz38b Qz7a Qz30f Qz303 Qz78 Qz304 Qz1d9 Qz7b Qz387 Qz249 Qze6.
Import Qz3b6 Qz37f Qz386 Qz4d Qz61 Qz2 Qz3b7 Qz4c Qz3b8 Qz3b9.
Import Qz1b Qz31 Qz29f Qz3bb Qz3ae Qz33d Qzca Qz3bc Qz75 Qz3bd Qz3bf.
Import Qz3be Qz3c0 Qz3c1 Qz3c2 Qz3c4 Qz3c5 Qz3c6 Qz3c7 Qz3c8 Qz37e Qz3c9 Qz3cc.
Import Qz9a Qz3ce Qz3cd Qz3cf Qz3d0 Qz342 Qz33c Qz3d1 Qz42a Qz42d Qz42e.
Import Qz42f Qz430 Qz3f7 Qz427 Qz435 Qz434 Qz432 Qz317 Qz318 Qz346 Qz327 Qz323.
Import Qz2f7 Qz443 Qz447 Qz43c Qz1c6 Qz611 Qz5ef Qz612 Qz62e Qz448.
Import Qzef1 Qz474 Qz354 Qzff0 Qzdf2 Qzff3 Qzff4 Qz1685 Qz1686 Qz9d3 Qz1005 Qz1687.
Import Qz44e Qz322 Qz34e Qz34f Qz469 Qz2c9 Qz195 Qz4d0 Qz4ba Qz2cd Qz4d2.
Import Qza6 Qz4d4 Qz4bb Qz2c7 Qz199 Qz70 Qz399 Qz3a8 Qz3a7 Qz4db Qz4dc Qz9ba.
Import Qz9be Qz9c0 Qz9bc Qz9b6 Qz9c1 Qz743 Qz315 Qz65a Qz321 Qzd87 Qzdcf.
Import Qz1695 Qz169b.
Import Qz168f Qzb30 Qzb2d Qz1692 Qz1693 Qz1698 Qz169a Qz1699 Qz4 Qz1697 Qz1244.
Import Qz5eb Qz1ce Qz8 Qz3af Qz401.
Import Qz169d Qz169c.
Import Parameters SourceSemantics.
Import option.
Import Qz13a6 Qz1245 Qz1246 Qz1247 Qzcb4 Qzcb2 Qz2fd Qzcb5 Qzcb0 Qzcb1 Qz1a0 Qz19f.
Import Qz1c8 Qz3b2 Qz40 Qz3f Qzcad Qz52 Qz13 Qzcb3 Qz0 Qz32 Qz91 Qz7c.
Import Qz2fe Qz4e8 Qzcae Qzcaf Qz35 Qz36.
Import Qz12f8 Qza20 Qza21 Qz9cc Qz5ea Qz1244 Qz99a Qz5eb Qz169c Qz169e.
Import Qz890 Qz15d Qz63a Qz63c Qz63d Qz650 Qz651 Qz64b Qz5c5 Qz161.
Import Qz186 Qz17c Qz653 Qz525 Qz5e0 Qz5c6 Qz562 Qz656 Qz657 Qz5d0 Qz658 Qz52c.
Import Qz5ce Qz65e Qz65d Qz65f Qz664 Qz665 Qz67d Qz67a Qz67e.
Import Qz15c Qz67f Qz157 Qz538 Qz15a Qz53e Qz577 Qz59c Qz560 Qz54c Qz598 Qz535.
Import Qz680 Qz69c Qz69a Qz68e Qz696 Qz69d Qz5d1 Qz685 Qz69e Qz682 Qz6ae.
Import Qz6ad Qz6b2 Qz6b4 Qz9c9 Qz9ca Qz9cb Qz9b2 Qz9cd Qza1f.
Import Qz169f Qz16a1 Qzca8.
Import Qzca7 Qzcea Qzce9 Qz16a0.
Import Qz16ac Qz16ab.
Import Qz16aa Qz31b Qz31d Qz31e Qz45 Qz16a8 LinRel Qz16a7 Qz16a2 Qz16a3 Qz16a4 LinDom.
Import Qz385 Qzd0 Qz16a9.
Import Qz16ad Qz16b1 Qz16c4 Qz16c3 Qz1698.
Import ZArith.
Import Qz124f Qz13a5 Qz16ae Qz16af Qz16b0 Qz16b5 Qz16b4 Qz16b9 Qz16bb Qz1250 Qz16b3 Qz16b7.
Import Qz945 Qz50b Qz5e5 Qz976 Qz16bf Qz16be RmdEffect ShaEffect.
Import Qz16c5.

Import Qz16d9 Qzccb Qz169c Qz169f Qz16a1 Qzca8 Qz1680.
Import Qz3ff Qz16c6 Qz16c9 Qzbe7 Qzca5 Qz16cb Qz5e2 Qz16cd Qz1012 Qz16ce Qzfdc.
Import Qz10b9 Qz16cf Qz16d0 Qz16d3 Qzcb7 Qzccc Qz16d4 Qz16d5 Qzcca Qz16d6 Qz16d7.
Import Qz16d8 Qzcb6 Qz13ac Qz13a9 Qz13aa Qz13ab Qz13a8 Qzcbe Qz16da.
Import Qz16db Qz16dc Qz16dd Qz16de Qz16df Qz16e0 Qz16e1 Qz16e3 Qz16e4 Qz16e5.
Import Qz1245 Qz1242 Qz1240 Qz1018 Qz93e Qz100d Qz101c Qzff5.
Import Qz186 Qz184 Qz9f8 Qz15e Qz181 Qz17c Qz162 Qz183 Qz17f Qz170 Qz157 Qz15c Qzdb.
Import Qz5f7 Qz5ed Qz2a5 Qz2f4 Qz2b8 Qz942.
Import Classical.
Local Abbreviation sys_body:=(function_body guestFn_process_unchecked_system_transaction).

(* Read-only calls of the setter prefix: htab_find_leaf, memeq, htab_first_diff. *)
Import Qz16ef Qz16e9.
Import Qz5 Qz17 Qz100d Qz7e Qz31f Qz1 Qzd6c Qzdd7 Qzdd9 Qzdd6 Qzd57 Qz4b Qz63 Qz3fa Qza4 Qz7 Qz93 Qz17e Qz196 Qz464 Qz51 Qz16f0 Qzddf Qz1684 Qz1686 Qz100e Qz16db Qz101c Qz93e Qz16ea Qz46 Qz45.
Import alignment.

Import Qz11fa Qz400 Qz401 Qz3fc Qz39b Qz3fa Qz436.
Import Qz16f4 Qz1a8 Qz1a6 Qz1016 Qz1015 Qz8c Qz7f Qz1a4 Qza4 Qz464.
Import Qz16ef Qz16ee Qz6b5 Qz16f3.
Import Qz16f8 Qz1704 Qz16ff Qz16f5 Qz16f7 Qzf0a Qz843 Qzd6b Qze5 Qz941 Qz2f4 Qz3a5 Qz16f2 Qz16f1 Qz5 Qz16f6 Qzded Qz889 Qz6b0 Qzd62 Qzdfe Qz6b7 Qzd57.
Open Scope N_scope.
Import Qz1705 Qz170d Qzf1d Qz170e Qz170f Qz16f3 Qz8c Qzefc Qzf80 Qzf11 Qza4 Qz16ea Qzf16.
Import Qz1710 Qz16f8 Qz16f7 Qz16f6 Qz16e4 Qz1247 Qz16e9 Qz46 Qzd62 Qzded.
Import Qz1711 Qz15f3 Qz15f2 Qz100d Qz3c Qz1626 Qz465 Qz161c Qz161a Qz1621 Qz15f0 Qz2ff Qz161f Qz1614.
Import Qz16f0 Qz50.
Import Qz9fd Qzd6b Qzd68 Qzd64 Qzd63 Qzdea.
Import Qzf0b Qzefa Qze1d.
Import Qz1714.
Import Qz15d4 Qz684 Qz6ae Qzd6c.
Import Qzddf Qz15fb Qz15fc Qz1605 Qzd59 Qz99a Qz2f5 Qz15b9 Qz1604 Qz15c4 Qz17 Qz2a0 Qz15db.
Import Qz1717.
Import Qzf78 Qzf7a Qz1227 Qzf76 Qz67b.
Import Qz1719 Qz1618.
Import Qz171b.
Import Qzc30 Qz183 Qze55 Qze58.
Import Qz171d.
Import Qz1718 Qz15fe Qz1617 Qze20.


Import Qz1721 Qz171f Qzd66.
Import Qz1722.
Import Qz1723 Qz171c Qz161d.
Import Qz1615 Qz1612 Qz1623.
Import Qz1727 Qz1728.
Import Qz171a Qz171e Qz679.
Import Qz172a Qzdd9 Qz164f.
Import Qz172b Qz172d Qz1418 Qzdd7 Qz51.
Import Qz1720 Qzdee Qze15 Qzdeb Qz39b.
Import Qz172e Qz1729 Qz1725 Qz1724 Qz15e6.
Import Qz6b1 Qz6b0 Qz681 Qz889 Qz6b2.
Import Qz1730 Qz1715 Qz1716 Qz1713 Qz11fa.
Import Qz172f Qz1640 Qz1622 Qz1639 Qz1731 Qz1684 Qz16f1 Qz1712 Qz260.
Import Qz1733 Qz17ba Qz17b8 Qz454 Qz461 Qz45b Qz45f.
Local Opaque guest_table guestAst evaluate.
Section ChildArm.
Context {F:Type}(bs pl rows n bo arr tx floor log kbuf address:word 64)(builder:Qzd62.builder_region)(msg fence first:word 64).
Let P:=fun x:state 64 F=>rollback_live x bs pl rows n bo arr tx floor log kbuf address builder msg fence first.


(* The child arm keeps rollback_live, given the finish_child callee and placement premises in its activations. *)


End ChildArm.
End Qz1952.

Module Qz1953.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import panLang.
Import Ast.
Import Qz7e Qz19d Qz50 Qz3 Qz5 Qze6 Qz8c Qz1a2 Qz38f Qz6d2 Qz2a0 Qz131 Qz1 Qz17 Qz4d Qz4c Qz46 Qz1a3 Qzd8a Qzd89 Qzdce Qz9e1 Qz9e0 Qz9df.
Open Scope N_scope.
Import Parameters.
Import Qz3c Qz6f Qz2a3 Qz1c6 Qz1c5 Qz1c2 Qz2c4 Qzf Qz1c1 Qz1bf Qz45a Qz458 Qzf43 Qz457.
Local Opaque guest_table guestAst evaluate.
Section RollbackDriver.
Context {F:Type}(J:state 64 F->Prop).
Hypothesis Jf:forall x y:state 64 F,state_frame y=state_frame x ->J x ->J y.
(* A frame-invariant J holds along every run_frames prefix, given its finish-select and dispatch steps. *)


(* At each finish selection of a prefix iteration (the state where frame_epilogue is launched), J holds. *)


End RollbackDriver.

Lemma driver_shape:driver=Dec(strlit "go")One(Const(n2w 1))(Seq frame_loop(Return(Const(n2w 0)))).
Proof. vm_compute;reflexivity. Qed.
Lemma enters_of {F}(u:state 64 F) w:eval u frame_guard=Some(ValWord w) ->w<>n2w 0 ->clock u<>0 ->enters_loop frame_guard u=true.
Proof.
intros G N C;unfold enters_loop;rewrite G;cbn.
apply andb_true_iff;split;apply negb_true_iff;[destruct(bool_decide(w=n2w 0))eqn:B;[apply bool_decide_spec in B;contradiction|reflexivity]|apply N.eqb_neq;exact C].
Qed.
(* Every site reached in run_frames is the driver head, the loop at a prefix state, or inside a prefix iteration. *)
Theorem driver_site_split {F}(s:state 64 F) p a:reached driver s p a ->
(p=driver /\a=s) \/(p=Seq frame_loop(Return(Const(n2w 0))) /\a=initial_frames s) \/p=Return(Const(n2w 0)) \/
(p=frame_loop /\driver_prefix s a) \/
exists x,driver_prefix s x /\enters_loop frame_guard x=true /\reached frame_iteration(dec_clock x)p a.
Proof.
induction 1 as[|p0 a0 q u R IH C].
- left;split;reflexivity.
- destruct IH as[(-> & ->)|[(-> & ->)|[->|[(-> & Px)|(x & Px & On & Rx)]]]].
+ rewrite driver_shape in C;inversion C;subst.
match goal with H:eval _(Const _)=Some _ |-_=>cbn in H;injection H as <- end.
right;left;split;reflexivity.
+ inversion C;subst.
* right;right;right;left;split;[reflexivity|constructor].
* right;right;left;reflexivity.
+ inversion C.
+ change(child_run(While frame_guard frame_iteration)a0 q u)in C;inversion C;subst.
* right;right;right;right;exists a0;split;[exact Px|split;[eapply enters_of;eassumption|apply reached_root]].
* right;right;right;left;split;[reflexivity|].
match goal with O:_=None \/_=Some panSem.Continue |-_=>destruct O as[E0|E0];subst end;
[|exfalso;match goal with H:evaluate(_,_)=(Some panSem.Continue,_) |-_=>exact(frame_iteration_flow _ _ _ H) end].
eapply prefix_next;[exact Px|eapply enters_of;eassumption|eassumption].
+ right;right;right;right;exists x;split;[exact Px|split;[exact On|eapply reached_child;eassumption]].
Qed.
End Qz1953.

Module Qz1954.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import panLang.
Import Ast.
Import Qz7e Qz19d Qz50 Qz3 Qz5 Qze6 Qz8c Qz1a2 Qz38f Qz6d2 Qz2a0 Qz131 Qz1 Qz17 Qz4d Qz4c Qz46 Qz1a3 Qzd8a Qzd89 Qzdce Qz9e1 Qz9e0 Qz9df.
Open Scope N_scope.
Import Parameters.
Import Qz1b Qz1c5 Qz453 Qz454 Qz456 Qz455 Qz44c Qz25f Qz1953.
Local Opaque guest_table guestAst evaluate.
(* A finish selection with done=1 runs frame_epilogue from mid, then either the root arm (which clears go) or the child arm. *)
Theorem finish_branches {F}(mid fin:state 64 F):has_word mid(strlit "done")(n2w 1) ->evaluate(frame_finish_select,mid)=(None,fin) ->
exists ep,reached frame_finish_select mid epilogue_call mid /\evaluate(epilogue_call,mid)=(None,ep) /\
(has_word fin(strlit "go")(n2w 0) \/
(eval ep kind_test=Some(ValWord(n2w 0)) /\reached frame_finish_select mid child_arm ep /\evaluate(child_arm,ep)=(None,fin))).
Proof.
intros Done Finish.
change(evaluate(If finish_condition finish_when_done panLang.Skip,mid)=(None,fin))in Finish.
rewrite evaluate_eqn in Finish;cbn[evaluate_body]in Finish.
assert(On:eval mid finish_condition=Some(ValWord(n2w 1)))by(cbn[finish_condition frame_finish_select frame_iteration function_body guestFn_run_frames body eval];rewrite Done;reflexivity).
rewrite On in Finish;change(negb(bool_decide(n2w 1=n2w 0:>word 64)))with true in Finish;cbn iota in Finish;rewrite choose_child_shape in Finish.
destruct(seq_done _ _ _ _ Finish)as(z & Skip & Rest);rewrite evaluate_eqn in Skip;injection Skip as <-.
destruct(seq_done _ _ _ _ Rest)as(ep & Epi & Branch).
assert(Phase:reached frame_finish_select mid finish_when_done mid).
{ change(reached(If finish_condition finish_when_done panLang.Skip)mid finish_when_done mid).
eapply reached_child;[apply reached_root|exact(branch_run finish_condition finish_when_done panLang.Skip mid (n2w 1) On)]. }
rewrite choose_child_shape in Phase.
assert(Sq:reached frame_finish_select mid(Seq epilogue_call choose_child)mid)by(eapply reached_child;[exact Phase|apply seq_right_run;rewrite evaluate_eqn;reflexivity]).
exists ep;split;[eapply reached_child;[exact Sq|apply seq_left_run]|split;[exact Epi|]].
assert(Ch:reached frame_finish_select mid choose_child ep)by(eapply reached_child;[exact Sq|apply seq_right_run;exact Epi]).
unfold choose_child in Branch,Ch;rewrite evaluate_eqn in Branch;cbn[evaluate_body]in Branch.
destruct(eval ep kind_test)as[[[w]| |]|]eqn:K;try discriminate Branch.
destruct(negb(bool_decide(w=n2w 0)))eqn:B.
- left;exact(root_finish_clears_go ep fin Branch).
- right;assert(W:w=n2w 0)by(destruct(bool_decide(w=n2w 0))eqn:B2;[apply bool_decide_spec in B2;exact B2|discriminate B]);subst w.
split;[reflexivity|split;[|exact Branch]].
eapply reached_child;[exact Ch|];pose proof(branch_run kind_test root_finish child_arm ep(n2w 0)K)as Br;rewrite B in Br;exact Br.
Qed.
End Qz1954.

Module Qz1955.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1242 Qz1647 Qz5dc Qz43b Qz2f4 Qz78e Qzc77 Qz40a Qz1677 Qz3a5 Qz2b7.
Import Parameters.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import panSem.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import Qz3 Qz5 Qz1 Qz2bf Qz2a5 Qz2b8 Qz90 Qz9df Qzd89 Qz39b Qz101b Qze5.
Import Qz46 Qzdb Qzd8a Qzd8d Qz251 Qz2a3 Qz1bf Qz1c5 Qz7e Qz50 Qzdef Qzd6b.
Import Qzd77 Qzde9 Qz17 Qz2f5 ProtectedGlobal Qz162 Qz4b Qz1a3 Qze5f Qzed2 Qz2df Qz2b2.
Import Qz2d9 Qzc Qz10 Qz7f Qz1a8 Qz4fa Qz45b Qzed3 Qz4f4 Qz4eb.
Import Qzed4 Qzed6 Qzdff Qz1a2 Qz461 Qz31f Qzdf8 Qzdfe Qz2ff Qz106 Qze2 Qz19d.
Import Qzed7 Qzed8 Qz45f Qz51 Qzede Qzedf Qzedb Qzedd Qz464 Qzef5 Qzef4 PlacedSites.
Import Qzfc4 Qzfc5 Qzfc6 Qz4f8 Qzf21 Qz4ac Qz64 Qz152 Qz2e4 Qzfd0 RunInvCont Qzfc7.
Import Qz944 Qzfc9 SiteEm Qzfbb Qzfba Qzfa6 Qzfac Qzf95 Qzfb8.
Import Qzfb9 Qzf9e Qzfcc Qzfd1 Qzfd2 Qzfce Qz441 Qz440 Qz444 Qzee9 Qz942 Qzfd3.
Import Qz943 HandlerFam3 Qzfd4 CoreSites2 Qzfa0 Qzfc0 Qzee1 Qzee5 Qzee4 Qz941 CoreSites3.
Import Qz100a Qz1a4 Qza4 Qz1be Qz100b Qz5f Qz63 Qz2f9 Qz100c Qz93e Qz4bf Qz100d.
Import Qzfb2 Qzfb1 Qz11f Qzfa8 Qz1a6 Qzf9c Qze4 Qzf9b Qz100e Qz1016 Qz1017 Qz1018.
Import Qz101a Qz3fe Qz3fc Qz3fa Qz7 Qzfbc Qz1015 Qz49 Qz2a0 Qz101c Qz8d9 Qz123d.
Import Qz123e Qz123f Qz1240 Qz1241 Qz1037 Qz5f5 Qz14b3 Qz5d9 Qz5da Qz316 Qz1d Qz5db.
Import Qz31a Qz5dd Qz1673 Qz166d Qz166e Qz1671 Qze75 Qz4d1 Qz1006 Qz1674 Qz6ba.
Import Qz975 Qz6ca Qz972 Qz973 Qz79b Qz123 Qzfd7 Qz29d Qz9dc Qzfd8.
Import Qzd0e Qzfda Qzfdb Qz977 Qz6c5 Qz159 Qz9de Qzd0f Qz5fa Qz436.
Import Qz46b Qz22 Qz31c Qz320 Qz99a Qz97e Qz431 Qz442 Qz6c0 Qz2f0 Qz400 Qz655.
Import Qz654 Qz5f7 Qz5ed Qz4b8 Qz4cb Qz5f8 Qz631 Qz3a4 Qz9e3 Qzd13 Qz5f9.
Import Qzfdd Qz60f Qz5d6 Qz4c1 Qz63b Qz630 Qz9b3 Qz632 Qz349 Qz5f2.
Import Qz633 Qz659 Qz3ac Qz46c Qz46a Qzd6c Qz638 Qz954 Qz6b8 Qz5f3 Qz634 Qz652.
Import Qzfed Qzfec Qzfee Qz19e Qz8c Qz5d2 Qz6a2 Qzd10 Qzaea Qzfd9.
Import Qzfeb Qzfde Qz196 Qzd7 Qza8 Qz126 Qz131 Qz197 Qz48 Qz3e Qz150 Qz3c3.
Import Qz198 Qz2b9 Qz4ab Qz4ad Qz2cb Qz352 Qz93f Qz9b0 Qzee0 Qz940 Qzee6.
Import Qzee7 Qz6d1 Qz43e Qz2f6 Qzeea Qzeeb Qzeee Qzeef Qz2b4 Qzfa3 Qzd91 Qz2a8.
Import Qz337 Qzfa4 Qzfcd Qzfef Qzff5 Qzff6 LowCells Qzff7 Qzff8 Qzffb Qzffc Qzdc8.
Import Qz843 Qzffd Qzffe Qzfff Qz4d6 Qz1000 Qz1004 Qz437 Qz4da.
Import Qz4d9 Qz1675 Qz1676 Qz1001 Qz1003 Qzd86 Qz4d5 Qz1002 Qz1672 Qz1670 Qz996.
Import Qzcda Qzd63 Qzd6a Qzd64 Qzd62 Qz9ec Qz1502 Qz684 Qzc2c Qz1569 Qz9ff Qza12.
Import Qz1568 Qz1134 Qz9b7 Qz1521 Qz14f3 Qz14d5 Qzced Qz99b Qz6b7 Qzcef Qz147d Qzd56.
Import Qz1567 Qz1557 Qzae9 Qz1471 Qz1566 Qz154e Qz1543 Qz1545 Qz14e9 Qz14e7 Qz14be Qz151c.
Import Qz14f2 Qzde3 Qz993 Qzde5 Qzcfa Qz146f Qz1544 Qze63 Qzd66 Qz67b Qzd82 Qz889.
Import Qz6b5 Qz6b0 Qzc30 Qzea7 Qzf31 Qz1560 Qz9fd Qz183 Qz66d Qz159b Qza15 Qzb33.
Import Qzb34 Qzb1e Qz191 Qz5f6 Qz99c Qz516 Qz9b4 Qz9bf Qz9c8 Qz4be Qz19b Qz43a.
Import Qz9cc Qz6af Qz6b1 Qz9b5 Qz9c3 Qz681 Qz9c4 Qz9e6 Qz9e5 Qz9ed Qz9e4.
Import Qz9e2 Qz792 Qza00 Qz384 Qz9a8 Qz194 Qza01 Qza09 Qza0a Qza0b Qza14 Qza02.
Import Qzb18 Qzb19 Qzb35 Qzb1a Qzb36 Qzb37 Qzb51 Qzb93 Qzbd0 Qzb52 Qzb90 Qzb8f.
Import Qz7fa Qzbd1 Qzbd4 Qzc6d Qzc76 Qzc78 Qzca2 Qzca3 Qzc98 Qzc6c Qzca4 Qzcaa.
Import Qzca8 Qzcab Qz5ea Qzcce Qzccf Qzc9a Qzc86 Qzc83 Qz248 Qz2c8 Qz511 Qzcd0.
Import Qz1c7 Qzcd3 Qzcd2 Qzcd6 Qzcdb Qzcdc Qzd24 Qzd25 Qzd26 Qzd27 Qzd28 Qzd4a.
Import Qzd48 Qzd46 Qzd4b Qzd5c Qzd5d Qzce4 Qzce6 Qzce5 Qzc2f Qzd5e Qzd5f Qzd54.
Import Qzd57 Qzc2d Qzd60 Qz5c4 Qz9f7 Qz66e Qz9fc Qzd65 Qzd75 Qz6b3 Qzde6 Qz43d.
Import Qz319 Qz1ad Qzd0d Qzd19 Qzd18 Qzde7 Qzea5 Qz891 Qzea6 Qz60 Qz159c Qz156a.
Import Qz159d Qze61.
Import Qz1688.
Import panProps.
Import finite_map alist.
Import extra.
Import words alignment.
Import Qzff1 Qz167b Qz167e Qz167d Qz1689 Qz168a.
Import Qz168b Qz167f Qz1243 Qz168d Qz1690 Qz168e Qz1691.
Import Qzc97 Qz1694 Qz1680 Qz1681 Qz1682 Qz1683.
Import Qzeed Qz1679 Qz1678 Qz167a Qz4b7 Qz1684 Qz71 Qz72 Qzeba Qz62f Qz167c.
Import Qz94 Qz4a Qz356 Qz357 Qz3c Qz95 Qz105 Qz77 Qz358 Qz359.
Import Qz38b Qz7a Qz30f Qz303 Qz78 Qz304 Qz1d9 Qz7b Qz387 Qz249 Qze6.
Import Qz3b6 Qz37f Qz386 Qz4d Qz61 Qz2 Qz3b7 Qz4c Qz3b8 Qz3b9.
Import Qz1b Qz31 Qz29f Qz3bb Qz3ae Qz33d Qzca Qz3bc Qz75 Qz3bd Qz3bf.
Import Qz3be Qz3c0 Qz3c1 Qz3c2 Qz3c4 Qz3c5 Qz3c6 Qz3c7 Qz3c8 Qz37e Qz3c9 Qz3cc.
Import Qz9a Qz3ce Qz3cd Qz3cf Qz3d0 Qz342 Qz33c Qz3d1 Qz42a Qz42d Qz42e.
Import Qz42f Qz430 Qz3f7 Qz427 Qz435 Qz434 Qz432 Qz317 Qz318 Qz346 Qz327 Qz323.
Import Qz2f7 Qz443 Qz447 Qz43c Qz1c6 Qz611 Qz5ef Qz612 Qz62e Qz448.
Import Qzef1 Qz474 Qz354 Qzff0 Qzdf2 Qzff3 Qzff4 Qz1685 Qz1686 Qz9d3 Qz1005 Qz1687.
Import Qz44e Qz322 Qz34e Qz34f Qz469 Qz2c9 Qz195 Qz4d0 Qz4ba Qz2cd Qz4d2.
Import Qza6 Qz4d4 Qz4bb Qz2c7 Qz199 Qz70 Qz399 Qz3a8 Qz3a7 Qz4db Qz4dc Qz9ba.
Import Qz9be Qz9c0 Qz9bc Qz9b6 Qz9c1 Qz743 Qz315 Qz65a Qz321 Qzd87 Qzdcf.
Import Qz1695 Qz169b.
Import Qz168f Qzb30 Qzb2d Qz1692 Qz1693 Qz1698 Qz169a Qz1699 Qz4 Qz1697 Qz1244.
Import Qz5eb Qz1ce Qz8 Qz3af Qz401.
Import Qz169d Qz169c.
Import Parameters SourceSemantics.
Import option.
Import Qz13a6 Qz1245 Qz1246 Qz1247 Qzcb4 Qzcb2 Qz2fd Qzcb5 Qzcb0 Qzcb1 Qz1a0 Qz19f.
Import Qz1c8 Qz3b2 Qz40 Qz3f Qzcad Qz52 Qz13 Qzcb3 Qz0 Qz32 Qz91 Qz7c.
Import Qz2fe Qz4e8 Qzcae Qzcaf Qz35 Qz36.
Import Qz12f8 Qza20 Qza21 Qz9cc Qz5ea Qz1244 Qz99a Qz5eb Qz169c Qz169e.
Import Qz890 Qz15d Qz63a Qz63c Qz63d Qz650 Qz651 Qz64b Qz5c5 Qz161.
Import Qz186 Qz17c Qz653 Qz525 Qz5e0 Qz5c6 Qz562 Qz656 Qz657 Qz5d0 Qz658 Qz52c.
Import Qz5ce Qz65e Qz65d Qz65f Qz664 Qz665 Qz67d Qz67a Qz67e.
Import Qz15c Qz67f Qz157 Qz538 Qz15a Qz53e Qz577 Qz59c Qz560 Qz54c Qz598 Qz535.
Import Qz680 Qz69c Qz69a Qz68e Qz696 Qz69d Qz5d1 Qz685 Qz69e Qz682 Qz6ae.
Import Qz6ad Qz6b2 Qz6b4 Qz9c9 Qz9ca Qz9cb Qz9b2 Qz9cd Qza1f.
Import Qz169f Qz16a1 Qzca8.
Import Qzca7 Qzcea Qzce9 Qz16a0.
Import Qz16ac Qz16ab.
Import Qz16aa Qz31b Qz31d Qz31e Qz45 Qz16a8 LinRel Qz16a7 Qz16a2 Qz16a3 Qz16a4 LinDom.
Import Qz385 Qzd0 Qz16a9.
Import Qz16ad Qz16b1 Qz16c4 Qz16c3 Qz1698.
Import ZArith.
Import Qz124f Qz13a5 Qz16ae Qz16af Qz16b0 Qz16b5 Qz16b4 Qz16b9 Qz16bb Qz1250 Qz16b3 Qz16b7.
Import Qz945 Qz50b Qz5e5 Qz976 Qz16bf Qz16be RmdEffect ShaEffect.
Import Qz16c5.

Import Qz16d9 Qzccb Qz169c Qz169f Qz16a1 Qzca8 Qz1680.
Import Qz3ff Qz16c6 Qz16c9 Qzbe7 Qzca5 Qz16cb Qz5e2 Qz16cd Qz1012 Qz16ce Qzfdc.
Import Qz10b9 Qz16cf Qz16d0 Qz16d3 Qzcb7 Qzccc Qz16d4 Qz16d5 Qzcca Qz16d6 Qz16d7.
Import Qz16d8 Qzcb6 Qz13ac Qz13a9 Qz13aa Qz13ab Qz13a8 Qzcbe Qz16da.
Import Qz16db Qz16dc Qz16dd Qz16de Qz16df Qz16e0 Qz16e1 Qz16e3 Qz16e4 Qz16e5.
Import Qz1245 Qz1242 Qz1240 Qz1018 Qz93e Qz100d Qz101c Qzff5.
Import Qz186 Qz184 Qz9f8 Qz15e Qz181 Qz17c Qz162 Qz183 Qz17f Qz170 Qz157 Qz15c Qzdb.
Import Qz5f7 Qz5ed Qz2a5 Qz2f4 Qz2b8 Qz942.
Import Classical.
Local Abbreviation sys_body:=(function_body guestFn_process_unchecked_system_transaction).

(* Read-only calls of the setter prefix: htab_find_leaf, memeq, htab_first_diff. *)
Import Qz16ef Qz16e9.
Import Qz5 Qz17 Qz100d Qz7e Qz31f Qz1 Qzd6c Qzdd7 Qzdd9 Qzdd6 Qzd57 Qz4b Qz63 Qz3fa Qza4 Qz7 Qz93 Qz17e Qz196 Qz464 Qz51 Qz16f0 Qzddf Qz1684 Qz1686 Qz100e Qz16db Qz101c Qz93e Qz16ea Qz46 Qz45.
Import alignment.

Import Qz11fa Qz400 Qz401 Qz3fc Qz39b Qz3fa Qz436.
Import Qz16f4 Qz1a8 Qz1a6 Qz1016 Qz1015 Qz8c Qz7f Qz1a4 Qza4 Qz464.
Import Qz16ef Qz16ee Qz6b5 Qz16f3.
Import Qz16f8 Qz1704 Qz16ff Qz16f5 Qz16f7 Qzf0a Qz843 Qzd6b Qze5 Qz941 Qz2f4 Qz3a5 Qz16f2 Qz16f1 Qz5 Qz16f6 Qzded Qz889 Qz6b0 Qzd62 Qzdfe Qz6b7 Qzd57.
Open Scope N_scope.
Import Qz1705 Qz170d Qzf1d Qz170e Qz170f Qz16f3 Qz8c Qzefc Qzf80 Qzf11 Qza4 Qz16ea Qzf16.
Import Qz1710 Qz16f8 Qz16f7 Qz16f6 Qz16e4 Qz1247 Qz16e9 Qz46 Qzd62 Qzded.
Import Qz1711 Qz15f3 Qz15f2 Qz100d Qz3c Qz1626 Qz465 Qz161c Qz161a Qz1621 Qz15f0 Qz2ff Qz161f Qz1614.
Import Qz16f0 Qz50.
Import Qz9fd Qzd6b Qzd68 Qzd64 Qzd63 Qzdea.
Import Qzf0b Qzefa Qze1d.
Import Qz1714.
Import Qz15d4 Qz684 Qz6ae Qzd6c.
Import Qzddf Qz15fb Qz15fc Qz1605 Qzd59 Qz99a Qz2f5 Qz15b9 Qz1604 Qz15c4 Qz17 Qz2a0 Qz15db.
Import Qz1717.
Import Qzf78 Qzf7a Qz1227 Qzf76 Qz67b.
Import Qz1719 Qz1618.
Import Qz171b.
Import Qzc30 Qz183 Qze55 Qze58.
Import Qz171d.
Import Qz1718 Qz15fe Qz1617 Qze20.


Import Qz1721 Qz171f Qzd66.
Import Qz1722.
Import Qz1723 Qz171c Qz161d.
Import Qz1615 Qz1612 Qz1623.
Import Qz1727 Qz1728.
Import Qz171a Qz171e Qz679.
Import Qz172a Qzdd9 Qz164f.
Import Qz172b Qz172d Qz1418 Qzdd7 Qz51.
Import Qz1720 Qzdee Qze15 Qzdeb Qz39b.
Import Qz172e Qz1729 Qz1725 Qz1724 Qz15e6.
Import Qz6b1 Qz6b0 Qz681 Qz889 Qz6b2.
Import Qz1730 Qz1715 Qz1716 Qz1713 Qz11fa.
Import Qz172f Qz1640 Qz1622 Qz1639 Qz1731 Qz1684 Qz16f1 Qz1712 Qz260.
Import Qz1733 Qz17b6 Qz1952 Qz1954 Qz1953 Qz1732 Qz1c5 Qz1c1 Qz1bf Qz2a3 Qzf43 Qz1c6 Qzf Qz454 Qz455.
Local Opaque guest_table guestAst evaluate.
Section DriverRollback.
Context {F:Type}(bs pl rows n bo arr tx floor log kbuf address:word 64)(builder:Qzd62.builder_region)(msg fence first:word 64).
Let P:=fun x:state 64 F=>rollback_live x bs pl rows n bo arr tx floor log kbuf address builder msg fence first.
Hypothesis Tx:88<=w2n tx.
Hypothesis Ord:w2n tx+72<=w2n address.
Hypothesis Low:88<=w2n log.
Hypothesis Regs:message_table_regions bs pl rows n bo arr tx log builder fence first log journal_bytes.
Hypothesis Before:w2n bs+80<=w2n log.
Hypothesis After:w2n log+journal_bytes<=w2n tx.
(* The finish-selection step: the root arm stops the loop, the child arm keeps rollback_live. *)


(* Driver-level result: with rollback_live at the run_frames entry, the dispatch steps preserving it, and the child
   premises, rollback_live holds at every finish selection, so every frame_epilogue restore meets the caller obligation. *)


End DriverRollback.
End Qz1955.

Module Qz1956.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz3 Qz5 Qz1 Qz2bf Qz2a5 Qz2b8 Qz90 Qz9df Qzd89 Qz39b Qze5 Qz46 Qzdb Qzd8a Qzd8d Qz251 Qz2a3 Qz1bf Qz1c5 Qz7e Qz50.
Open Scope N_scope.
Import Parameters.
Import Qzdef Qzd6b Qzd77 Qzde9 Qz17 Qz2f5 ProtectedGlobal Qz2b7 Qz162 Qz4b Qz1a3.
Import Qze5f Qz2d9.
Import Qz7f Qz1a8 Qz4fa Qzed3 Qz4f4 Qz4eb Qzdb Qz46.
Import Qzed4 Qzed6 Qzdff Qz1a2 Qz461 Qz31f Qzdf8 Qzdfe Qz45b Qz2ff Qz106 Qze2 Qz19d.
Import Qzed7 Qzed8 Qz2df Qz2b2 Qz1bf Qzed2 Qz10 Qzc Qz45f Qz51.
Import Qzedd Qz1775.
Import Qze5 Qz1209 Qz454.
Definition exception_packet_frame {F}(s:state 64 F):=exists ev rec,empty_word s /\active_child s ev /\
FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) /\frame_record ev /\scratchStart<=w2n rec /\w2n rec+104<=w2n ev.
End Qz1956.

Module Qz1957.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import Qz18b7 Qz175c Qz18b4 Qzf0b Qz13e7 Qz162 Qz46 Qz158b Qz1589 Qzf3c Qzf3d Qzf3b Qzf3e Qze01 Qz38f Qzd8a Qz60f Qze5 Qz2a5 ProtectedGlobal Qz2f5 Qz659 Qz1 Qz2a0 Qz1d Qz17 Qz2ff Qz5 Qz3 Qz19d Qz7e Qz51 Qz50 Qz1a3.
Open Scope N_scope.
Local Opaque evaluate.

Definition registered_handler_keys:=[strlit "heap_ptr";strlit "bs";strlit "ts";strlit "bal_accounts";builder_index_name false].
Example registered_handler_keys_checked:forallb(fun k=>call_global_check k(preserves_key k 4)cleanup_stores)registered_handler_keys=true.
Proof. vm_compute;reflexivity. Qed.

Theorem matched_handler_registered_scan {F}(start h t:state 64 F) lower child msg rv bs pl rows n bo arr tx log buf cell dir floor packet bytes fence first owns:
mapped start ->base_addr start=n2w sourceBase ->unpaired_releases_from Qz1d.entry_call start(lower+1) ->
saved_pair_words Qz1d.entry_call start(lower+1) ->
reached Qz1d.entry_call start prep_handler h ->lower<=clock h ->
frame_record child ->active_child h child ->has_word h(strlit "msg")msg ->snapshot_matches h ->
evaluate(prep_handler,h)=(Some(panSem.Return rv),t) ->
owns fence (w2n first-w2n fence) ->
registered_scan_tables h bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns ->
index_message_separation h msg ->
(registered_scan_tables t bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns /\index_message_separation t msg) /\
forall a,w2n a+8<=w2n msg ->memory t a=memory h a.
Proof.
intros M B U P At Time Fr Ev Msg Snap Run Region Heat Ix.
destruct(matched_handler_footprint start h t lower child msg rv registered_handler_keys registered_handler_keys_checked
M B U P At Time Fr Ev Msg Snap Run)as(Keys & Words).
pose proof(proj1 Heat)as(hp & old & fresh & warm & Ptr & Al & High & _ & _ & _ & MsgEnd & End & _).
assert(Top:heap_ptr_at t hp)by(unfold heap_ptr_at;rewrite Keys by(now left);exact Ptr).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
split.
- refine(registered_scan_handler_field h t bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns hp hp
(path_mapped _ _ _ _ M At) Heat Ix Region Ptr Top Al (conj(N.le_refl _)High) (fun k I=>Keys k (or_intror I)) Dom Byte _).
intros a Older;apply Words;change(w2n hp<=scratchStart)in High;lia.
- intros a Older;apply Words;[change(w2n hp<=scratchStart)in High;lia|].
intros E;apply(f_equal w2n)in E;rewrite frame_slot_offset in E by(pose proof(w2n_lt hp);lia);lia.
Qed.
End Qz1957.

Module Qz1958.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz3 Qz5 Qz1 Qz2bf Qz2a5 Qz2b8 Qz90 Qz9df Qzd89 Qz39b Qze5 Qz46 Qzdb Qzd8a Qzd8d Qz251 Qz2a3 Qz1bf Qz1c5 Qz7e Qz50.
Open Scope N_scope.
Import Parameters.
Import Qzdef Qzd6b Qzd77 Qzde9 Qz17 Qz2f5 ProtectedGlobal Qz2b7 Qz162 Qz4b Qz1a3.
Import Qze5f Qzed2 Qz2df Qz2b2 Qz2d9 Qzc Qz10.
Import Qz7f Qz1a8 Qz4fa Qzed3 Qz4f4 Qz4eb Qzdb Qz46.
Import Qzed4 Qzed6 Qzdff Qz1a2 Qz461 Qz31f Qzdf8 Qzdfe Qz45b Qz2ff Qz106 Qze2 Qz19d.
Import Qz1775.
Import Qzed7 Qz1777.
Import Qz1957 Qzeda Qzed9 Qz4f8.
Definition scratch_frame {F}(s t:state 64 F) :=
(forall k,List.In k registered_handler_keys ->FLOOKUP(globals t) k=FLOOKUP(globals s) k) /\
(forall a,w2n a+8<=scratchStart ->memory t a=memory s a).



Example push_registered_keys:forallb(fun k=>globals_check k(routine_keeps_global k 6)(function_body guestFn_stack_push))registered_handler_keys=true.
Proof. vm_compute;reflexivity. Qed.





Theorem push_scratch_frame {F}(s t:state 64 F)ev base sp cap fp top r:
mapped s ->frame_record ev ->active_child s ev ->gas_cell s ev 8=panSem.Word base ->gas_cell s ev 16=panSem.Word sp ->gas_cell s ev 232=panSem.Word cap ->
w2n sp<=w2n cap ->0<w2n cap<=1024 ->scratchStart<=w2n base ->w2n base+32*w2n cap<dimword 64 ->
FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord top) ->FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) ->
scratchStart<=w2n fp ->w2n fp<=w2n top ->
(forall v,FLOOKUP(locals s)(strlit "v")=Some v ->N.of_nat(List.length(flatten v))<=4) ->

evaluate(function_body guestFn_stack_push,s)=(r,t) ->finish_or_error r ->scratch_frame s t.
Proof.
intros M Fr Ev Base Sp Cap Size Limit Low Fit High Bottom Floor Ordered Width Run Flow.
destruct r as[[| | | |rv|tag exn|evt]|];try contradiction Flow.
- destruct(N.lt_ge_cases(w2n sp)(w2n cap))as[Room|Full].
+ split.
* intros k In;exact(globals_check_sound k _ (routine_keeps_global_sound k 6) _ ((proj1(forallb_forall _ _))push_registered_keys k In) s t _ (proj1 M) Run).
* intros a Before;apply(returning_stack_push_frame s t ev base cap sp rv M Fr Ev Base Sp Cap Room (proj2 Limit) ltac:(lia) Width Run a).
-- left;lia.
-- exact(scratch_frame_slot_disjoint ev 16 a Fr ltac:(lia) ltac:(lia)).
+ destruct(N.lt_ge_cases(w2n cap)1024)as[Grow|Max].
* pose proof(returning_grown_push_heap s t ev sp cap fp top rv M Fr Ev Sp Cap High Bottom Floor Ordered ltac:(lia) ltac:(lia) Width Run)as Keep.
split;[|exact Keep].
intros k In;exact(globals_check_sound k _ (routine_keeps_global_sound k 6) _ ((proj1(forallb_forall _ _))push_registered_keys k In) s t _ (proj1 M) Run).
* destruct(full_stack_exit s t ev sp cap _ M Fr Ev Sp Cap Max Full Run)as([Bad|Bad] & _);discriminate Bad.
- change(tag=strlit "EvmErr")in Flow;subst tag.
destruct(caught_stack_push s t ev sp cap exn M Fr Ev Sp Cap Size (proj2 Limit) Run)as(_ & _ & Eq).
split;intros;[now rewrite(f_equal snd Eq:globals t=globals s)|now rewrite(f_equal fst Eq:memory t=memory s)].
Qed.
End Qz1958.

Module Qz1959.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import list.
Import Parameters.
Import Qz2f9 Qzd8a Qz7e Qz19d Qz5 Qz3 Qz1958 Qz1957 Qze5 Qz46 Qz2bf Qz17 ProtectedGlobal Qz2f5 Qz944 Qz945 Qz12c7 Qz464 Qz51 Qz12dd Qz65a Qz659 Qz1242 Qz13ac Qzee1 Qz16b2 Qz942 Qz352 Qz100d Qz31f Qz1a3 Qz461 Qz2b7 Qz123d Qz45b Qzdb Qz347.
Open Scope N_scope.
Definition finish_frame_helpers:=List.map strlit["pc_add";"credit_state_gas_refund";"frame_halt";"refill_frame_state_gas";"incorporate_child_on_error"].
Definition frame_write(p:prog 64):bool:=match p with
|panLang.Store e _=>match ev_offset e with Some _=>true|None=>false end
|_=>false end.
Local Example helpers_checked:forallb(fun f=>
evm_quiet_fn f && leaves_active f && ev_stores_fit(params f)(ep_bodyof f) &&
checked_frame_control frame_write (arithmetic_reader 5)(ep_bodyof f) &&
forallb(fun k=>globals_check k(routine_keeps_global k 3)(ep_bodyof f))registered_handler_keys)finish_frame_helpers=true.
Proof. vm_compute;reflexivity. Qed.
Local Opaque evaluate guest_table.
Theorem finish_helper_frame {F}(x z:state 64 F) f args body ls rt r ev:
member_name finish_frame_helpers f=true ->mapped x ->active_child x ev ->frame_record ev ->
Qz7e.entry_call x f args body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(r,z) ->
finish_or_error r ->scratch_frame (set_locals ls(dec_clock x)) z.
Proof.
intros Pick M Ev Record Enter Run Flow.
apply existsb_exists in Pick as(g & In & Same);apply bool_decide_spec in Same;subst g.
pose proof(proj1(forallb_forall _ _)helpers_checked f In)as Static.
repeat rewrite andb_true_iff in Static.
destruct Static as((((Quiet & Active) & Fits) & Checked) & Keys).
pose proof(ep_entry_body x f args body ls rt (proj1 M) Enter)as Name;rewrite <-Name in Fits,Checked,Keys.
destruct(quiet_call_finishes_as_return x z f args body ls rt r (proj1 M) Quiet Enter Run Flow)as(rv & ->).
set(en:=set_locals ls(dec_clock x))in *.
split.
- intros k InK;exact(globals_check_sound k _ (routine_keeps_global_sound k 3)body (proj1(forallb_forall _ _)Keys k InK)en z _ (proj1 M) Run).
- intros a Low;set(P:=fun u:state 64 F=>memory u a=memory en a).
refine(checked_lexical_frame_control body en P (proj1 M) frame_write (arithmetic_reader 5) _ _ body Checked en z _ (lr0 _ _) Run Logic.I eq_refl).
+ intros q u name actual p locals sh At Here Read (vs & Args & Look & Tick) t v Body Word.
pose proof(lreach_code body en q u (proj1 M) At)as Cu;rewrite Cu in Look.
pose proof(arithmetic_reader_sound 5 name Read vs p locals sh Look (set_locals locals(dec_clock u))t _ Cu Body)as Data.
exact(eq_trans(f_equal(fun d=>fst d a)Data)Word).
+ intros q Good u t o At E End Word;destruct q;cbn[frame_write]in Good;try discriminate Good.
destruct(ev_offset e)as[k|]eqn:Off in Good;[|discriminate Good].
destruct(store_step _ _ _ _ _ E)as[(_ & ->)|(_ & dst & val & mem & Dst & Val & Write & ->)];[exact Word|].
refine(eq_trans _ Word);refine(misses_words_sound _ _ _ _ _ _ _ Write).
pose proof(proj1 active_writer_table)as Closed.
pose proof(allowed_callee _ _ Closed _ _ _ _ _ _ (proj1 M) Enter Active)as Keep.
pose proof(proj2(reached_keeps_key _ _ Closed body en _ _ (proj1 M) Keep (lreach_reached _ _ _ _ At)))as G.
rewrite(ev_offset_eval u e k ev dst Off (eq_trans G Ev) Dst).
apply(frame_words_miss ev a (w2n k)(flatten val) Record).
* rewrite <-LENGTH_length;exact(lexical_ev_store_fits body en u(params f)e e0 k val Fits (Qz13ac.entry_sok x f args body ls rt (proj1 M) Enter) At Off Val).
* left;destruct Record;lia.
Qed.

Definition finish_release f:=bool_decide(f=strlit "scratch_release") ||bool_decide(f=strlit "frame_mem_release").
Theorem finish_release_frame {F}(x z:state 64 F) f args body ls rt r:
finish_release f=true ->mapped x ->Qz7e.entry_call x f args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(r,z) ->finish_or_error r ->scratch_frame (set_locals ls(dec_clock x)) z.
Proof.
intros R M Enter Run Flow.
assert(Release:exists key,release_entry f key /\~List.In key registered_handler_keys /\evm_quiet_fn f=true).
{ apply orb_true_iff in R as[R|R];apply bool_decide_spec in R;subst f.
- exists(strlit "scratch_ptr");split;[exact scratch_release_decl|split;[cbn;intuition discriminate|reflexivity]].
- exists(strlit "frame_mem_ptr");split;[exact frame_release_decl|split;[cbn;intuition discriminate|reflexivity]]. }
destruct Release as(key & Decl & Away & Quiet).
destruct(quiet_call_finishes_as_return x z f args body ls rt r (proj1 M) Quiet Enter Run Flow)as(rv & ->).
destruct Enter as(vs & Args & Look & Tick);rewrite(proj1 M)in Look.
destruct(unary_entry_value _ _ _ _ _ _ _ _ Decl Look)as(mark & -> & Arg & ->).
destruct(release_body_effect key (set_locals ls(dec_clock x))z mark rv Arg Run)as(G & W).
split;[|intros;now rewrite W]. intros k Member;rewrite G,FLOOKUP_UPDATE.
destruct(decide(key=k))as[->|];[contradiction|reflexivity].
Qed.
End Qz1959.

Module Qz195a.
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
Import Qz2ca Qz2c2 Qz2bf Qz2c9 Qz2bb.
Open Scope N_scope.
Import Qz2cb Qz125 Qz124 Qz7f Qzdb Qz5 Qz3 Qz1 Qz1c2 Qz90 Qzc Qz3c.
Import Qz2cc Qz2ca Qz1c5 Qz251 Qz2c9.
Import Qz150 Qz2b5 Qz152.
Import Qz64 Qz2cd Qz2cf.
Import Qz2d0.
Import Qz1c6 Qz2d1 Qz2d2 Qz2d3 Qz2c0 Qz7e Qz2c1.
Import Qz2a5 ProtectedGlobal Qz1c1 Qz2d5 Qz2d8 Qz2d4.
Import Qz2d9 Qz2da Qz2db Qz2ce.
Import Qz2e3 Qz2e4 Qz17 Qz2de Qz2a6 Qz2b2 Qz46.
Import Qz2e5 Qz2ef Qz2ed Qz2ee Qz2df Qz1bf Qz51 Qz50 Qz2f0.
Import Qze5 Qz4c.
Local Opaque guestAst guest_table evaluate.
Import Qz94f Qzd8e Qzaf0 ProtectedGlobal Qz2f5 Qzecc Qzecf Qz1 Qz2ff Qz4b Qz162 Qzde8 Qzd6b Qz7f Qz17.
Import Parameters.

Import Qzed0 Qz1775 Qzde9 Qz145e.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz3 Qz5 Qz1 Qz2bf Qz2a5 Qz2b8 Qz90 Qz9df Qzd89 Qz39b Qze5 Qz46 Qzdb Qzd8a Qzd8d Qz251 Qz2a3 Qz1bf Qz1c5 Qz7e Qz50.
Open Scope N_scope.
Import Parameters.
Import Qzdef Qzd6b Qzd77 Qzde9 Qz17 Qz2f5 ProtectedGlobal Qz2b7 Qz162 Qz4b Qz1a3.
Import Qze5f Qz2d9.
Import Qz7f Qz1a8 Qz4fa Qzed3 Qz4f4 Qz4eb Qzdb Qz46.
Import Qzed4 Qzed6 Qzdff Qz1a2 Qz461 Qz31f Qzdf8 Qzdfe Qz45b Qz2ff Qz106 Qze2 Qz19d.
Import Qzed7 Qzed8 Qz2df Qz2b2 Qz1bf Qzed2 Qz10 Qzc Qz45f Qz51.
Import Qzedd Qz1775.
Import Qz1958 Qz1957 Qz155e Qz1912 Qz18a4 Qzf0b.
Lemma exception_scratch_frame {F}(s t:state 64 F) child rec err ret:
mapped s ->empty_word s ->active_child s child ->
FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->frame_record child ->
scratchStart<=w2n rec ->w2n rec+104<=w2n child ->has_word s(strlit "err")err ->
evaluate(exception_fn,s)=(Some(panSem.Return ret),t) ->scratch_frame s t.
Proof.
intros M Empty Ev Cur Fr Floor Gap Q Run.
destruct(exception_frame_keys s t child rec err ret startup_catalog_keys handler_catalog_keys M Empty Ev Cur Fr Gap Q Run)as(Keys & Keep).
split;[intros k In;apply Keys;cbn in *;tauto|].
intros a Bound;apply Keep;destruct Fr as(Bottom & Top & _);change(w2n child+280<=2965299200)in Top;split.
- intros i I Eq;assert(i<=192)by(destruct I as[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]];lia).
subst a;rewrite frame_slot_offset in Bound by(change(dimword 64)with 18446744073709551616;lia);lia.
- intro Eq;subst a;rewrite frame_slot_offset in Bound by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.



Lemma scratch_registered_step {F}(p:prog 64)(s t:state 64 F)r
bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes (owns:word 64->N->Prop) (watch:word 64->Prop):
mapped s ->owns packet bytes ->w2n msg+176<=w2n packet ->
(forall a,watch a ->w2n a+8<=w2n packet) ->scratch_frame s t ->evaluate(p,s)=(r,t) ->
registered_frame_step bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns watch s t.
Proof.
intros M Owned Room Before (Keys & Words) Run Reg.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
pose proof(proj1 Reg)as(hp & os & fs & warm & Ptr & Al & Max & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Fits).
change(w2n hp<=scratchStart)in Max.
assert(Frame:table_heap_frame s t hp hp).
{ constructor;[exact Ptr|unfold heap_ptr_at;rewrite Keys by(cbn;tauto);exact Ptr|exact Al|exact(conj(N.le_refl _)Max)|
apply Keys;cbn;tauto|apply Keys;cbn;tauto|exact Dom|exact Byte|intros a Bound;apply Words;lia]. }
split.
- refine(registered_table_heap_frame s t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp hp M Reg Owned Room Frame _ _);apply Keys;cbn;tauto.
- intros a W;destruct(Fits _ _ Owned)as(_ & _ & Hi);pose proof(Before a W);apply Words;lia.
Qed.
End Qz195a.

Module Qz195b.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import list.
Import Parameters.
Import Qz2f9 Qzd8a Qz7e Qz19d Qz5 Qz3 Qz1958 Qz1957 Qze5 Qz46 Qz2bf Qz17 ProtectedGlobal Qz2f5 Qz944 Qz945 Qz12c7 Qz464 Qz51 Qz12dd Qz65a Qz659 Qz1242 Qz13ac Qzee1 Qz16b2 Qz942 Qz352 Qz100d Qz31f Qz1a3 Qz461 Qz2b7 Qz123d Qz45b Qzdb Qz347.
Open Scope N_scope.
Import Qz2b2 Qz1959 Qzed7 Qz2d9 Qz195a Qz1956 Qz100a Qz2b8 Qz19d.
Inductive finish_action:=finish_free |finish_local |finish_stack |finish_copy |finish_exception |finish_other.
Definition classify_finish f:=
if finish_release f then finish_free else if member_name finish_frame_helpers f then finish_local
else if bool_decide(f=strlit "stack_push") then finish_stack else if bool_decide(f=strlit "memcpy") then finish_copy
else if bool_decide(f=strlit "frame_exception") then finish_exception else finish_other.
Definition finish_copy_layout {F}(x:state 64 F) args:=forall d src n,
extra.OPT_MMAP(eval x)args=Some[ValWord d;ValWord src;ValWord n] ->
w2n n+32<dimword 64 /\w2n d+w2n n<=dimword 64 /\scratchStart<=w2n d.
Definition finish_exception_layout {F}(x:state 64 F):=exists ev rec,active_child x ev /\
FLOOKUP(globals x)(strlit "cur_cont")=Some(ValWord rec) /\frame_record ev /\scratchStart<=w2n rec /\w2n rec+104<=w2n ev.
Lemma finish_exception_packet {F}(x:state 64 F):empty_word x ->finish_exception_layout x ->exception_packet_frame x.
Proof. intros E(ev & rec & Fields);exists ev,rec;exact(conj E Fields). Qed.
Definition finish_layout {F}(x:state 64 F) f args:=match classify_finish f with
|finish_free=>True
|finish_local=>exists ev,active_child x ev /\frame_record ev
|finish_stack=>exists ev,active_child x ev /\frame_record ev /\writable_stack x ev
|finish_copy=>finish_copy_layout x args
|finish_exception=>finish_exception_layout x
|finish_other=>False end.
Local Example copy_keys:forallb(fun k=>globals_check k(routine_keeps_global k 6)(function_body guestFn_memcpy))registered_handler_keys=true.
Proof. vm_compute;reflexivity. Qed.
Local Opaque evaluate guest_table.
Theorem laid_out_finish_frame {F}(x z:state 64 F) f args body ls rt r:
mapped x ->empty_word x ->Qz7e.entry_call x f args body ls rt ->finish_layout x f args ->
evaluate(body,set_locals ls(dec_clock x))=(r,z) ->finish_or_error r ->scratch_frame (set_locals ls(dec_clock x)) z.
Proof.
intros M Empty Enter;unfold finish_layout,classify_finish;destruct(finish_release f)eqn:Rel.
{ intros _;exact(finish_release_frame x z f args body ls rt r Rel M Enter). }
destruct(member_name finish_frame_helpers f)eqn:Helper.
{ intros(ev & Ev & Fr);exact(finish_helper_frame x z f args body ls rt r ev Helper M Ev Fr Enter). }
destruct(bool_decide(f=strlit "stack_push"))eqn:Push.
{ apply bool_decide_spec in Push;subst f;intros(ev & Ev & Fr & base & sp & cap & fp & top & B & S & C & Size & Limit & Low & Fit & Hi & Lo & Floor & Order).
destruct(stack_push_entry_width x args body ls rt (proj1 M) Enter)as(-> & Width).
exact(push_scratch_frame (set_locals ls(dec_clock x)) z ev base sp cap fp top r M Fr Ev B S C Size Limit Low Fit Hi Lo Floor Order Width). }
destruct(bool_decide(f=strlit "memcpy"))eqn:Copy.
{ apply bool_decide_spec in Copy;subst f;intros L Run Good.
pose proof Enter as(vs & Args & Look & Tick);rewrite(proj1 M) in Look.
assert(Same:body=function_body guestFn_memcpy).
{ unfold lookup_code in Look;rewrite memcpy_table in Look;destruct(_ && _)%bool in Look;[now injection Look|discriminate Look]. }
subst body;split.
- intros k In;exact(globals_check_sound k _ (routine_keeps_global_sound k 6)_ (proj1(forallb_forall _ _)copy_keys k In) (set_locals ls(dec_clock x)) z r (proj1 M) Run).
- intros a Low;assert(Avoid:memcpy_avoids x args a).
{ intros d src n Actual;destruct(L d src n Actual)as(N & Bound & D);exact(conj N(conj Bound(or_introl(N.le_trans _ _ _ Low D)))). }
exact(run_memory_cell _ (set_locals ls(dec_clock x)) a (proj1 M)(memcpy_summary x args _ ls rt a (proj1 M) Enter Avoid)
(function_body guestFn_memcpy,set_locals ls(dec_clock x)) (reached_root _ _)(Qz2b8.checked_callee _ _ _ _ _ _ (proj1 M) Enter)r z Run). }
destruct(bool_decide(f=strlit "frame_exception"))eqn:Ex;[|contradiction].
apply bool_decide_spec in Ex;subst f;intros(ev & rec & Ev & Cur & Fr & Low & Gap) Run Flow.
assert(Quiet:evm_quiet_fn(strlit "frame_exception")=true)by(vm_compute;reflexivity).
destruct(quiet_call_finishes_as_return x z _ args body ls rt r (proj1 M) Quiet Enter Run Flow)as(rv & ->).
destruct Enter as(vs & Args & Look & Tick);rewrite(proj1 M)in Look.
assert(D:FLOOKUP guest_table(strlit "frame_exception")=Some([(strlit "err",One)],(exception_fn,One)))by(vm_compute;reflexivity).
destruct(unary_entry_value _ _ _ _ _ _ _ _ D Look)as(err & _ & Arg & ->).
exact(exception_scratch_frame (set_locals ls(dec_clock x)) z ev rec err rv M Empty Ev Cur Fr Low Gap Arg Run).
Qed.
End Qz195b.

Module Qz195c.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import list.
Import Parameters.
Import Qz2f9 Qzd8a Qz7e Qz19d Qz5 Qz3 Qz1958 Qz1957 Qze5 Qz46 Qz2bf Qz17 ProtectedGlobal Qz2f5 Qz944 Qz945 Qz12c7 Qz464 Qz51 Qz12dd Qz65a Qz659 Qz1242 Qz13ac Qzee1 Qz16b2 Qz942 Qz352 Qz100d Qz31f Qz1a3 Qz461 Qz2b7 Qz123d Qz45b Qzdb Qz347.
Open Scope N_scope.
Import Qz2b2 Qz1959 Qzed7 Qz2d9 Qz195a Qz1956 Qz2b8 Qz19d.

Import Qz1 Qz3d2 Qz613 Qz100a Qz195b Qz45b.
Local Opaque evaluate guest_table guestAst.
Definition finish_copy_above {F}(x:state 64 F) args:=forall d src n,
extra.OPT_MMAP(eval x)args=Some[ValWord d;ValWord src;ValWord n] ->scratchStart<=w2n d.

Lemma finish_copy_extent {F}(x z:state 64 F) args body ls rt r:
mapped x ->Qz7e.entry_call x(strlit "memcpy")args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(r,z) ->finish_or_error r ->
finish_copy_above x args ->finish_copy_layout x args.
Proof.
intros M En Run Good Above d src n Read.
destruct(quiet_call_finishes_as_return x z (strlit "memcpy") args body ls rt r (proj1 M) ltac:(vm_compute;reflexivity) En Run Good)as(v & ->).
destruct En as(vs & Args & Look & _).
pose proof(Above d src n Read)as High;rewrite Read in Args;injection Args as <-.
unfold lookup_code in Look;rewrite(proj1 M),memcpy_table in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate].
lazymatch type of Run with evaluate(_,?st)=_=>set(en:=st)in * end.
assert(D:has_word en(strlit "dst")d)by(unfold en,has_word;cbn[set_locals locals list.ZIP list.MAP List.map];try rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Nn:has_word en(strlit "n")n)by(unfold en,has_word;cbn[set_locals locals list.ZIP list.MAP List.map];try rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
pose proof(memcpy_unsigned_limit en z d n v M D Nn Run)as Len.
assert(Fit:copy_frontier d<dimword 64)by(unfold copy_frontier;apply N.max_lub_lt;[apply w2n_lt|vm_compute;reflexivity]).
pose proof(completed_memcpy_length en z d n v M D Nn Fit Run)as Range.
change(w2n n<=33806089704+31)in Len;split;[change(dimword 64)with 18446744073709551616;lia|split;lia].
Qed.

Lemma classified_copy_name f:classify_finish f=finish_copy ->f=strlit "memcpy".
Proof.
unfold classify_finish;destruct(finish_release f);[discriminate|];destruct(member_name finish_frame_helpers f);[discriminate|].
destruct(bool_decide(f=strlit "stack_push"));[discriminate|];destruct(bool_decide(f=strlit "memcpy"))eqn:Eq.
- intros;now apply bool_decide_spec in Eq.
- destruct(bool_decide(f=strlit "frame_exception"));discriminate.
Qed.
End Qz195c.

Module Qz195d.
Import Base Classical.
Import words.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Qz466 Qz461 Qz465 Qz387 Qz7e Qz19d Qz31f Qz45f Qz51 Qz5 Qz100d Qz6f Qz45b Qz460.


Open Scope N_scope.
Import Qz1233 Qz17 Qz2ff Qz1a3 Qzdf8.
Local Opaque evaluate guest_table.


Section Lexical.
Context {F:Type}(root:prog 64)(start:state 64 F)(P:state 64 F->Prop).
Variable same:forall x y,memory_globals y=memory_globals x ->P x ->P y.
Variables (leaf:prog 64->bool)(callee:funname->bool).
Hypothesis leaves:forall p,leaf p=true ->ProofBatch0063.Qz1233.preserves_lexical_phrase root start P p.
Hypothesis calls:forall p f args,callee f=true ->calls_here p f args ->preserves_lexical_invocation root start P p f args.
Theorem lexical_phrase_check p:invariant_check leaf callee p=true ->ProofBatch0063.Qz1233.preserves_lexical_phrase root start P p.
Proof.
induction p;cbn[invariant_check];lazymatch goal with |-context[if leaf ?q then _ else _]=>destruct(leaf q)eqn:Hit;[intro;exact(leaves q Hit)|] end;try discriminate.
- intros Safe st r t At Own Run Flow;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
destruct(eval st e)as[v|]eqn:Ev in Run;[|injection Run as <- <-;contradiction].
destruct(bool_decide _)eqn:Shape in Run;[apply bool_decide_spec in Shape|injection Run as <- <-;contradiction].
lazymatch type of Run with context[evaluate(p,?st)]=>set(en:=st)in Run end.
destruct(evaluate(p,en))as[o u]eqn:Body in Run;injection Run as <- <-.
apply(same u);[reflexivity|].
exact(IHp Safe en o u(lrs _ _ _ _ _ _ At(l_dec _ _ _ _ _ _ Ev Shape))(same st en eq_refl Own)Body Flow).
- rewrite andb_true_iff;intros(A & B)s r t At Own Run Flow.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
pose proof(lrs _ _ _ _ _ _ At(l_seql p1 p2 s))as Left.
destruct(evaluate(p1,s))as[[x|]u]eqn:L in Run.
+ injection Run as <- <-;exact(IHp1 A s _ u Left Own L Flow).
+ exact(IHp2 B u r t(lrs _ _ _ _ _ _ At(l_seqr p1 p2 s u L))(IHp1 A s None u Left Own L Logic.I)Run Flow).
- rewrite andb_true_iff;intros(A & B)s r t At Own Run Flow.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
destruct(eval s e)as[[[w]| |]|]eqn:V in Run;try solve[injection Run as <- <-;contradiction].
pose proof(lrs _ _ _ _ _ _ At(l_branch e p1 p2 s w V))as On.
destruct(negb _)in Run,On;[exact(IHp1 A s r t On Own Run Flow)|exact(IHp2 B s r t On Own Run Flow)].
- rewrite andb_true_iff;intros(K & B);apply ProofBatch0063.Qz1233.preserves_lexical_while;[exact same|exact K|auto].
- lazymatch goal with |- (match ?kind with _=>_ end)=true -> _ =>
destruct kind as[[dst[handler|]]|] end.
+ intro Check;discriminate Check.
+ rewrite andb_true_iff;intros(L & K).
apply ProofBatch0063.Qz1233.preserves_lexical_plain;[exact same|exact L|apply calls;[exact K|split;reflexivity]].
+ intro Check;discriminate Check.
- rewrite andb_true_iff;intros(K & Q);apply ProofBatch0063.Qz1233.preserves_lexical_bound;[exact same|apply calls;[exact K|split;reflexivity]|auto].
Qed.

End Lexical.

Theorem mapped_lexical_check {F} root(start:state 64 F)(P:state 64 F->Prop) leaf allow:
mapped start ->
(forall x y,mapped x ->memory_globals y=memory_globals x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y) ->
(forall q,leaf q=true ->ProofBatch0063.Qz1233.preserves_lexical_phrase root start P q) ->
(forall q f xs,allow f=true ->calls_here q f xs ->preserves_lexical_invocation root start P q f xs) ->
invariant_check leaf allow root=true ->forall r t,P start ->evaluate(root,start)=(r,t) ->launch_flow r ->P t.
Proof.
intros M Move Leaves Calls Check.
set(Lift:=fun x:state 64 F=>exists u,mapped u /\be u=be start /\P u /\memory_globals x=memory_globals u).
assert(Same:forall x y:state 64 F,memory_globals y=memory_globals x ->Lift x ->Lift y).
{ intros x y Eq(u & Mu & B & Pu & E);exists u;repeat split;try apply Mu;auto;congruence. }
assert(Get:forall x:state 64 F,mapped x ->be x=be start ->Lift x ->P x).
{ intros x Mx Bx(u & Mu & B & Pu & E);apply(Move u x Mu E);[rewrite(proj2 Mx),(proj2 Mu);reflexivity|congruence|exact Pu]. }
assert(Pack:forall x:state 64 F,mapped x ->be x=be start ->P x ->Lift x)by(intros;exists x;auto).
assert(Plan:ProofBatch0063.Qz1233.preserves_lexical_phrase root start Lift root).
{ refine(lexical_phrase_check root start Lift Same leaf allow _ _ root Check).
- intros q Q x r t At Live E Flow;pose proof(lreach_reached _ _ _ _ At)as R.
pose proof(path_mapped _ _ _ _ M R)as Mx;pose proof(reached_byte_order _ _ _ _ R)as B.
apply(Pack t (mapped_preserved q x t r E Mx) (eq_trans(proj1(proj2(proj2(evaluate_invariants _ _ _ _ E))))B)).
exact(Leaves q Q x r t At (Get x Mx B Live) E Flow).
- intros q f xs Ok Here x body ls rt r t At Live En E Flow;pose proof(lreach_reached _ _ _ _ At)as R.
pose proof(path_mapped _ _ _ _ M R)as Mx;pose proof(reached_byte_order _ _ _ _ R)as B.
apply(Pack t (mapped_preserved _ _ _ _ E (Mx:mapped(set_locals ls(dec_clock x)))) (eq_trans(proj1(proj2(proj2(evaluate_invariants _ _ _ _ E))))B)).
exact(Calls q f xs Ok Here x body ls rt r t At (Get x Mx B Live) En E Flow). }
intros r t Init E Flow.
exact(Get t (mapped_preserved _ _ _ _ E M)(proj1(proj2(proj2(evaluate_invariants _ _ _ _ E))))
(Plan start r t (lr0 _ _) (Pack start M eq_refl Init) E Flow)).
Qed.

Lemma join_lexical_paths {F} root(start:state 64 F) p u q v:
lreach root start p u ->lreach p u q v ->lreach root start q v.
Proof. intros Pre Post;induction Post;[exact Pre|eapply lrs;eassumption]. Qed.
End Qz195d.

Module Qz195e.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzee1 Qz7f Qz2ff Qz31f Qz5 Qz3 Qzdff Qze00 Qz17b8 Qz454 Qz461 Qz466 Qz464 Qz51 Qz50 Qz45b Qz45f Qz1a3 Qz1d Qz17 Qz7e.
Open Scope N_scope.
Import Qz17b9 Qz1233 Qz195d Qz100d Qzdf8 Qz2ff Qz1a3 Qz19d.
Local Opaque evaluate guest_table guestAst arithmetic_reader arithmetic_read_only.
Section Effects.
Context {F:Type}(root:prog 64)(start:state 64 F)(P:state 64 F->Prop).
Hypothesis M:mapped start.
Hypothesis transfer:forall x y,memory_globals y=memory_globals x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y.
Hypothesis framed:forall x y,state_frame y=state_frame x ->P x ->P y.
Local Lemma lexical_handled_call f args tag key h:tag=strlit "EvmErr" ->
preserves_lexical_invocation root start P(panLang.Call(Some(None,Some(tag,(key,h))))f args)f args ->
ProofBatch0063.Qz1233.preserves_lexical_phrase root start P h ->ProofBatch0063.Qz1233.preserves_lexical_phrase root start P(panLang.Call(Some(None,Some(tag,(key,h))))f args).
Proof.
intros Tg Fn Hp s r t At Live E Flow;rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
destruct(extra.OPT_MMAP _ _) as [vs|] eqn:A in E;[|injection E as <- <-;contradiction].
destruct(lookup_code _ _ _) as [[b [ls rt]]|] eqn:L in E;[|injection E as <- <-;contradiction].
destruct(clock s=?0) eqn:Tick in E;[injection E as <- <-;contradiction|apply N.eqb_neq in Tick];rewrite fix_clock_evaluate in E.
assert(Enter:Qz7e.entry_call s f args b ls rt) by(exists vs;auto).
destruct(evaluate(b,_)) as [[res|] u] eqn:B in E;[destruct res as [| | | |v|tag' exn|evt]|];try solve[injection E as <- <-;contradiction].
- destruct(negb _) in E;[injection E as <- <-;contradiction|].
pose proof(Fn _ _ _ _ _ _ At Live Enter B I) as Before;injection E as <- <-;match goal with |-P ?z=>exact(framed u z eq_refl Before) end.
- destruct(bool_decide(tag'=tag))eqn:Tq in E.
+ apply bool_decide_spec in Tq;subst tag'.
destruct(FLOOKUP(eshapes s)tag)as[sh|]eqn:Sh in E;[|injection E as <- <-;contradiction].
match type of E with context[if ?c then _ else _]=>destruct c eqn:V in E end;[|injection E as <- <-;contradiction].
apply andb_true_iff in V as(V1 & V2);apply bool_decide_spec in V1.
pose proof(Fn _ _ _ _ _ _ At Live Enter B Tg)as Before.
refine(Hp _ _ _ _ _ E Flow).
* eapply lrs;[exact At|exact(l_handler None tag key h f args s b ls rt exn u sh Enter B Sh V1 V2)].
* match goal with |-P ?z=>exact(framed u z eq_refl Before) end.
+ injection E as <- <-;cbn in Flow.
pose proof(Fn _ _ _ _ _ _ At Live Enter B Flow)as Before.
match goal with |-P ?z=>exact(framed u z eq_refl Before) end.
Qed.

Hypothesis global:forall k e,k=strlit "ev" \/k=strlit "cur_cont" ->ProofBatch0063.Qz1233.preserves_lexical_phrase root start P(Assign Global k e).
Hypothesis store:forall de dv,return_store(panLang.Store de dv)=true ->ProofBatch0063.Qz1233.preserves_lexical_phrase root start P(panLang.Store de dv).
Hypothesis calls:forall site f args,finish_allow f=true ->calls_here site f args ->preserves_lexical_invocation root start P site f args.
Local Lemma checked_finish_phrase leaf q:
(forall p,leaf p=true ->ProofBatch0063.Qz1233.preserves_lexical_phrase root start P p) ->
invariant_check leaf(writes_or_reads finish_allow)q=true ->ProofBatch0063.Qz1233.preserves_lexical_phrase root start P q.
Proof.
intros Leaves Check s r z Route Live E Flow.
pose proof(path_mapped _ _ _ _ M (lreach_reached _ _ _ _ Route))as Ms.
refine(mapped_lexical_check q s P leaf (writes_or_reads finish_allow) Ms (fun x y _=>transfer x y) _ _ Check r z Live E Flow).
- intros p H x o t At;apply(Leaves p H x o t(join_lexical_paths _ _ _ _ _ _ Route At)).
- intros site f args Ok Here x body ls rt o t At Own En R Fin.
pose proof(join_lexical_paths _ _ _ _ _ _ Route At)as Path.
apply orb_true_iff in Ok as[Read|Write];[|exact(calls site f args Write Here x body ls rt o t Path Own En R Fin)].
pose proof(proj1(path_mapped _ _ _ _ M (lreach_reached _ _ _ _ Path)))as C.
destruct En as(vs & _ & Lookup & _);rewrite C in Lookup.
destruct(evaluate_invariants _ _ _ _ R)as(D & _ & B & _).
exact(transfer x t(arithmetic_reader_sound 5 f Read vs body ls rt Lookup (set_locals ls(dec_clock x))t o C R) D B Own).
Qed.
Local Lemma lexical_read p:base_leaf p=true ->ProofBatch0063.Qz1233.preserves_lexical_phrase root start P p.
Proof.
intros Read x r z At L E _;destruct(evaluate_invariants _ _ _ _ E)as(D & _ & B & _).
apply(transfer x z);[|exact D|exact B|exact L].
exact(arithmetic_read_only_sound _(arithmetic_reader_sound 5)p Read x z r(proj1(path_mapped _ _ _ _ M(lreach_reached _ _ _ _ At)))E).
Qed.
Theorem lexical_finish_effects:ProofBatch0063.Qz1233.preserves_lexical_phrase root start P(function_body guestFn_finish_child).
Proof.
refine(checked_finish_phrase (finish_test return_handler) _ _ return_finish_checked).
intros p Test;destruct(finish_test_cases return_handler p Test)as[B|[(k & e & -> & K)|[(e & ->)|(tag & key & h & f & args & -> & Tg & -> & H)]]].
- exact(lexical_read p B).
- exact(global k e K).
- intros x r z At L E Flow;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
repeat match type of E with context[match ?c with _=>_ end]=>destruct c end;injection E as _ <-;
match goal with |-P ?z=>exact(framed x z eq_refl L) end.
- subst tag;apply lexical_handled_call;[reflexivity|apply calls;[reflexivity|cbn;split;reflexivity]|].
refine(checked_finish_phrase return_handler h _ H).
intros q Pass;apply orb_true_iff in Pass as[B|S];[exact(lexical_read q B)|].
destruct q;cbn[return_store]in S;try discriminate S;now apply store.
Qed.
End Effects.
End Qz195e.

Module Qz195f.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qz1733 Qz17b7 Qz17ba Qz17bb Qz17b9 Qz195b Qz1959 Qz191f Qz461 Qz45f Qz45b Qzd8a Qz2b2 Qz1 Qz5 Qz3 Qz7e Qz19d Qz2ff Qz17 Qz13e8 Qze5f Qz2f5 Qzd57 Qz260 Qzdb Qz1bf ProtectedGlobal Qz1958 Qz1957 Qz12c7 Qz31f Qzd6b Qzd62 Qz2bf Qzed4 Qzee1 Qz123d Qz2f0 Qz464 Qz162 Qz4b Qz183 Qz50 Qze5.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Definition journal_binding_keys:=[journal_key;strlit "journal";strlit "journal_cap"].
Local Definition binding_check f:=forallb(fun k=>globals_check k(routine_keeps_global k 6)(ep_bodyof f))journal_binding_keys.
Local Example nonjournal_finish:forallb(fun f=>match classify_finish f with
|finish_other=>true|_=>binding_check f end)finish_names=true.
Proof. vm_compute;reflexivity. Qed.

Import Qz195e Qz1233 Qz100d Qz431.
Section Finish.
Context {F:Type}(root:prog 64)(start:state 64 F)(bs pl rows n bo arr tx floor log kbuf address:word 64)
(builder:builder_region)(msg fence first:word 64).
Let P:=fun x:state 64 F=>rollback_live x bs pl rows n bo arr tx floor log kbuf address builder msg fence first.





End Finish.
End Qz195f.

Module Qz1960.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1709 Qz1 Qz17 Qz1d Qz3 Qz5 Qz2f5 Qz2a5 Qz1958 Qz1957.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Lemma matched_access_frame {F}(call z:state 64 F) child rv:
mapped call ->has_word call(strlit "child")child ->
snapshot_covers(memory call)child 168 264 ->snapshot_covers(memory call)child 176 272 ->
evaluate(function_body guestFn_rollback_child_access,call)=(Some(panSem.Return rv),z) ->scratch_frame call z.
Proof.
intros M Child Ac St Run;destruct(unchanged_child_rollback call z child rv M Child Ac St Run)as(_ & Words).
split;[|intros;apply Words]. intros k Member.
refine(full_globals_sound k _ (preserves_key_sound k 12) (function_body guestFn_rollback_child_access) _ call z _ (proj1 M) Run).
destruct Member as[<-|[<-|[<-|[<-|[<-|[]]]]]];vm_compute;reflexivity.
Qed.
End Qz1960.

Module Qz1961.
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
Import Qz3 Qz5 Qz1 Qz49 Qz7f Qzdb Qzd9 Qz172 Qz8c Qzda Qz7 Qza8 Qz4d Qz4c Qz17 Qz107.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Local Abbreviation union_body:=(function_body guestFn_htab_union_into).
Lemma empty_union_state {F}(s t:state 64 F) src rv:
has_word s(strlit "src")src ->gas_cell s src 24=panSem.Word(n2w 0) ->
evaluate(union_body,s)=(Some(panSem.Return rv),t) ->memory t=memory s /\ globals t=globals s.
Proof.
intros Src Count E.
destruct(returned_decl _ _ _ _ _ _ _ E)as(cap & z & Read & Body & ->).
pose proof(list_field_value s _ src 24 _ _ Src Count Read)as ->.
destruct(returned_decl _ _ _ _ _ _ _ Body)as(i & last & [= <-] & Run & ->).
lazymatch type of Run with evaluate(Seq (While ?g ?b) _,?en)=_=>set(entry:=en)in Run;
assert(G:eval entry g=Some(ValWord(n2w 0)))by(unfold entry;cbn[eval set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity) end.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite G in Run;cbn iota in Run.
apply return_zero_state in Run;subst last;split;reflexivity.
Qed.
Lemma empty_return_table_state {F}(s t:state 64 F) ev child src rv:
code s=guest_table ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->has_word s(strlit "child")child ->
gas_cell s child 136=panSem.Word src ->gas_cell s src 24=panSem.Word(n2w 0) ->
(child+n2w 136)%w<>(ev+n2w 96)%w ->(src+n2w 24)%w<>(ev+n2w 96)%w ->
evaluate(log_loop_tail,s)=(Some(panSem.Return rv),t) ->
globals t=globals s /\ (forall a,a<>(ev+n2w 96)%w ->memory t a=memory s a).
Proof.
intros C Ev Ch Src Count Apart Header Run.
destruct(return_after_store _ _ _ _ _ _ Run)as(u & Store & Tail).
pose proof(sum_store_frame _ _ _ _ _ _ (gas_address_eval s _ ev 96 Ev) Store)as Keep.
destruct(store_keeps_bindings _ _ _ _ Store)as(L & Gl).
assert(Cu:code u=guest_table)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Store) C).
assert(K:has_word u(strlit "child")child)by(unfold has_word;rewrite L;exact Ch).
assert(S:gas_cell u child 136=panSem.Word src)by(unfold gas_cell;rewrite Keep by exact Apart;exact Src).
assert(N:gas_cell u src 24=panSem.Word(n2w 0))by(unfold gas_cell;rewrite Keep by exact Header;exact Count).
destruct(call_then_return _ _ _ _ _ _ Tail)as(args & b & ls & sh & out & z & Args & Look & Call & End).
change(extra.OPT_MMAP(eval u)[frame_slot 136;child_gas_load 136]=Some args)in Args.
cbn[extra.OPT_MMAP]in Args;destruct(eval u(frame_slot 136))as[dst|]eqn:D;[|discriminate].
destruct(eval u(child_gas_load 136))as[srcv|]eqn:R;[|discriminate].
injection Args as <-;pose proof(list_field_value u _ child 136 src srcv K S R)as ->.
assert(Fn:FLOOKUP guest_table(strlit "htab_union_into")=Some([(strlit "dst",One);(strlit "src",One)],(union_body,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite Cu,Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?entry)=_=>assert(B:has_word entry(strlit "src")src)by(unfold has_word;reflexivity);
pose proof(empty_union_state entry z src out B N Call)as[Same Keys] end.
apply return_zero_state in End;subst t;split;[change(globals z=globals s);rewrite Keys;exact Gl|];intros a Ne;change(memory z a=memory s a);rewrite Same;apply Keep,Ne.
Qed.
Theorem empty_collections_state {F}(s t:state 64 F) ev child logs src rv:
code s=guest_table ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->has_word s(strlit "child")child ->
gas_cell s child 88=panSem.Word logs ->gas_cell s logs 8=panSem.Word(n2w 0) ->
gas_cell s child 136=panSem.Word src ->gas_cell s src 24=panSem.Word(n2w 0) ->
(child+n2w 136)%w<>(ev+n2w 96)%w ->(src+n2w 24)%w<>(ev+n2w 96)%w ->
evaluate(after_repayment,s)=(Some(panSem.Return rv),t) ->globals t=globals s /\ (forall a,a<>(ev+n2w 96)%w ->memory t a=memory s a).
Proof.
intros Code Ev Child Logs Empty Src Count Apart Header Run.
destruct(returned_decl _ _ _ _ _ _ _ Run)as(cl & last & Read & Body & ->).
pose proof(list_field_value s _ child 88 _ _ Child Logs Read)as ->.
destruct(returned_decl _ _ _ _ _ _ _ Body)as(n & z & N & B & ->).
set(one:=set_var(strlit "cl")(ValWord logs)s)in *.
assert(Cl:has_word one(strlit "cl")logs)by(unfold one,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
pose proof(list_field_value one _ logs 8 _ _ Cl Empty N)as ->.
destruct(returned_decl _ _ _ _ _ _ _ B)as(ptr & v & P & More & ->).
destruct(returned_decl _ _ _ _ _ _ _ More)as(i & w & [= <-] & Tail & ->).
lazymatch type of Tail with evaluate(_,?en)=_=>set(entry:=en)in Tail end.
assert(G:eval entry log_loop_guard=Some(ValWord(n2w 0))).
{ change(eval entry(Cmp Less (Var Local(strlit "i"))(Var Local(strlit "n")))=Some(ValWord(n2w 0))).
unfold entry,one;cbn[eval set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity. }
change(evaluate(Seq log_while log_loop_tail,entry)=(Some(panSem.Return rv),w))in Tail.
rewrite evaluate_eqn in Tail;cbn[evaluate_body]in Tail;rewrite fix_clock_evaluate in Tail.
rewrite evaluate_eqn in Tail;cbn[log_while evaluate_body]in Tail;rewrite G in Tail;cbn iota in Tail.
assert(Ch:has_word entry(strlit "child")child)by(unfold entry,one,has_word;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Child).
exact(empty_return_table_state entry w ev child src rv Code Ev Ch Src Count Apart Header Tail).
Qed.
End Qz1961.

Module Qz1962.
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
Import Qz3 Qz5 Qz1 Qza Qz19 Qz17 Qz25 Qz26 Qz1b Qz7 Qz9 Qz4 Qz18.
Import asm.
Import panLang.
Open Scope N_scope.

Import Qz73 Qz32 Qz1f Qz20 Qz23 Qz34 Qz30 Qz72.

Import Qz8d Qz7b Qzd6 Qzcf Qzce Qzc Qz10 Qz7d.
Import Qz49 Qz63 Qz58 Qz7f Qz4c.
Import Qz4d Qz64.
Import Qzd8.
Local Opaque evaluate.
Import Qzd9.


Import Qzda.

Import Qzdb.

Import Qz152 Qz2cd Qz2d4 Qz4c.
Import Qz476 Qz478 Qz7e Qz1a3.
Import Qz2b2 Qze5 Qza8 Qz3e Qz51 Qz52 ProtectedGlobal Qz39b Qza5 Qz479 Qz131.
Definition refund_prefix_state {F}(p tail:prog 64):=forall(s t:state 64 F) parent child ret,
code s=guest_table ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord parent) ->has_word s(strlit "child")child ->
w2n parent+280<=dimword 64 ->evaluate(p,s)=(Some(panSem.Return ret),t) ->
exists (u last:state 64 F),evaluate(tail,u)=(Some(panSem.Return ret),last) /\memory t=memory last /\code u=guest_table /\
FLOOKUP(globals u)(strlit "ev")=Some(ValWord parent) /\has_word u(strlit "child")child /\
globals t=globals last /\ globals u=globals s /\ (forall a,outside_refund parent a ->memory u a=memory s a).
Lemma adjust_prefix_state {F} i op q tail:List.In i [64;72;184;192] ->@refund_prefix_state F q tail ->
@refund_prefix_state F (Seq(adjust_slot i op)q)tail.
Proof.
intros I Next s t parent child ret C Ev Ch Room Run.
destruct(return_after_store _ _ _ _ _ _ Run)as(u & Put & Rest).
destruct(store_keeps_bindings _ _ _ _ Put)as(L & G).
assert(Eu:FLOOKUP(globals u)(strlit "ev")=Some(ValWord parent))by(rewrite G;exact Ev).
assert(K:has_word u(strlit "child")child)by(unfold has_word;rewrite L;exact Ch).
destruct(Next u t parent child ret (eq_trans(evaluate_code_invariant _ _ _ _ Put) C) Eu K Room Rest)
as(z & last & T & Mem & Cz & Ez & Chz & Gz & Gs & Kept).
exists z,last;split;[exact T|split;[exact Mem|split;[exact Cz|split;[exact Ez|split;[exact Chz|]]]]].
split;[exact Gz|split;[now rewrite Gs,G|]].
intros a Sep;rewrite Kept by exact Sep.
destruct(stored_value _ _ _ _ Put)as(v & V);destruct(op_returns_word _ _ _ _ V)as(w & ->).
destruct(stored_word _ _ _ _ _ _ (gas_address_eval s _ parent i Ev) V Put)as(_ & _ & Other).
apply Other,Sep,I.
Qed.
Lemma refund_stores_state {F} tail:@refund_prefix_state F (repay_stores tail)tail.
Proof.
do 3(apply adjust_prefix_state;[cbn;auto|]).
intros s t parent child ret C Ev Ch _ Run;exists s,t;auto 8.
Qed.
Lemma refund_region_state {F} tail:@refund_prefix_state F (repay_region tail)tail.
Proof.
intros s t parent child ret C Ev Ch Room Run.
destruct(returned_decl _ _ _ _ _ _ _ Run)as(v & last & _ & Body & ->).
set(entry:=set_var repay_key v s)in *.
set(test:=If (Cmp Lower (frame_slot 192) repay_value)(Assign Local repay_key(frame_slot 192))panLang.Skip).
change(evaluate(Seq test (repay_stores tail),entry)=(Some(panSem.Return ret),last))in Body.
rewrite evaluate_eqn in Body;cbn [evaluate_body]in Body;rewrite fix_clock_evaluate in Body.
destruct(evaluate(test,entry))as[[ex|]u]eqn:Test.
{ injection Body as -> ->;exfalso;exact(falls_through_sound test eq_refl entry _ _ Test). }
pose proof(read_only_sound _ (@no_reads_sound F) test eq_refl entry u _ C Test)as MG.
assert(Mu:memory u=memory s)by exact(f_equal fst MG).
assert(Eu:FLOOKUP(globals u)(strlit "ev")=Some(ValWord parent))by(rewrite(f_equal snd MG : globals u=globals entry);exact Ev).
assert(ChU:has_word u(strlit "child")child).
{ unfold has_word;rewrite(framed_sound (strlit "child") test eq_refl _ _ _ Test Logic.I);unfold entry;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Ch. }
destruct(refund_stores_state tail u last parent child ret (eq_trans(evaluate_code_invariant _ _ _ _ Test) C) Eu ChU Room Body)
as(z & fin & End & Mlast & Cz & Ez & K & Gz & Gs & Keep).
exists z,fin;split;[exact End|split;[exact Mlast|split;[exact Cz|split;[exact Ez|split;[exact K|]]]]].
split;[exact Gz|split;[rewrite Gs;exact(f_equal snd MG)|]].
intros a Sep;rewrite Keep,Mu by exact Sep;reflexivity.
Qed.
End Qz1962.

Module Qz1963.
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
Import Qz3 Qz5 Qz1 Qza Qz19 Qz17 Qz25 Qz26 Qz1b Qz7 Qz9 Qz4 Qz18.
Import asm.
Import panLang.
Open Scope N_scope.

Import Qz73 Qz32 Qz1f Qz20 Qz23 Qz34 Qz30 Qz72.

Import Qz8d Qz7b Qzd6 Qzcf Qzce Qzc Qz10 Qz7d.
Import Qz49 Qz63 Qz58 Qz7f Qz4c.
Import Qz4d Qz64.
Import Qzd8.
Local Opaque evaluate.
Import Qzd9.


Import Qzda.

Import Qzdb.

Import Qz152 Qz2cd Qz2d4 Qz4c.
Import Qz476 Qz478 Qz7e Qz1a3.
Import Qze5 Qz46 Qza8 Qz39b Qz969 Qz479.
Import Qz1961 Qz1962.
Lemma below_refund parent a:w2n parent+280<=dimword 64 ->w2n a<w2n parent ->outside_refund parent a.
Proof. intros P Low i [<-|[<-|[<-|[<-|[]]]]] Eq;subst a;rewrite frame_slot_offset in Low by lia;lia. Qed.
Lemma collection_below_parent child field handle count parent:field<280 ->w2n handle+count<w2n child ->
w2n child+280<=w2n parent ->w2n parent+280<=dimword 64 ->
disjoint_cells(cells(empty_collection child field handle count))(fun a=>~outside_refund parent a).
Proof.
intros Fd H Kid P a [A|A] Alias;apply Alias,below_refund;[exact P| |exact P|].
- change(a=(child+n2w field)%w)in A;subst;rewrite frame_slot_offset by lia;lia.
- change(a=(handle+n2w count)%w)in A;subst;rewrite frame_slot_offset by lia;lia.
Qed.
Theorem empty_child_success_state {F}(s t:state 64 F) parent child logs tab ret:
code s=guest_table ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord parent) ->
has_word s(strlit "child")child ->w2n parent+280<=dimword 64 ->w2n child+280<=w2n parent ->
w2n logs+24<=w2n child ->w2n tab+88<=w2n child ->
holds(empty_collection child 88 logs 8)(memory s) ->holds(empty_collection child 136 tab 24)(memory s) ->
evaluate(function_body guestFn_incorporate_child_on_success,s)=(Some(panSem.Return ret),t) ->
globals t=globals s /\ (forall a,outside_refund parent a ->a<>(parent+n2w 96)%w ->memory t a=memory s a).
Proof.
intros Code Ev Child Room Gap Lr Tr Logs Table Run.
assert(Sep:separate_child parent child).
{ intros i j I J Eq;apply(f_equal w2n)in Eq;destruct I as[<-|[<-|[<-|[]]]];destruct J as[<-|[<-|[<-|[]]]];rewrite !frame_slot_offset in Eq by lia;lia. }
rewrite success_merge_site in Run;destruct(merge_call_cut _ _ _ _ _ Code Child Run)as(en & post & mid & value & Merge & Gen & Men & Kid & Gmid & Mmid & Lmid & Tail & First).
assert(G:FLOOKUP(globals en)(strlit "ev")=Some(ValWord parent))by(rewrite Gen;exact Ev).
destruct(child_return_cells _ _ _ _ _ G Kid Sep Merge)as(Gl & _ & Outside).
assert(Parent:FLOOKUP(globals mid)(strlit "ev")=Some(ValWord parent))by(rewrite Gmid,Gl;exact G).
assert(Ch:has_word mid(strlit "child")child)by(unfold has_word;rewrite Lmid;exact Child).
destruct(return_after_store _ _ _ _ _ _ Tail)as(w & Add & Repay).
destruct(merge_slot_effect _ _ _ _ 192 Parent Ch Add)as(ps & cs & _ & _ & _ & Other).
destruct(store_keeps_bindings _ _ _ _ Add)as(Lw & Gw).
assert(Ew:FLOOKUP(globals w)(strlit "ev")=Some(ValWord parent))by(rewrite Gw;exact Parent).
assert(Kw:has_word w(strlit "child")child)by(unfold has_word;rewrite Lw;exact Ch).
assert(Cmid:code mid=guest_table)by exact(eq_trans(evaluate_code_invariant _ _ _ _ First) Code).
destruct(refund_region_state after_repayment w t parent child ret (eq_trans(evaluate_code_invariant _ _ _ _ Add) Cmid) Ew Kw Room Repay)
as(u & last & Finish & End & Cu & Eu & Ku & LastG & EntryG & Keep).
assert(Prefix:forall a,outside_refund parent a ->memory u a=memory s a).
{ intros a Out;rewrite Keep,Other,Mmid,Outside,Men;try reflexivity;try exact Out.
- intros i In;apply Out;destruct In as[<-|[<-|[<-|[]]]];cbn;auto.
- apply Out;cbn;auto. }
assert(W:writes_within(fun a=>~outside_refund parent a)(memory s)(memory u)).
{ intros a Clear;apply Prefix;destruct(classical_dec(outside_refund parent a));tauto. }
destruct(heap_frame _ _ _ _ W (collection_below_parent child 88 logs 8 parent ltac:(lia) ltac:(lia) Gap Room) Logs)as(_ & Ptr & Len).
destruct(heap_frame _ _ _ _ W (collection_below_parent child 136 tab 24 parent ltac:(lia) ltac:(lia) Gap Room) Table)as(_ & Src & Count).
destruct(empty_collections_state u last parent child logs tab ret Cu Eu Ku Ptr Len Src Count)as[Gs Last];try exact Finish;
try (intro Eq;apply(f_equal w2n)in Eq;rewrite !frame_slot_offset in Eq by lia;lia).
split;[now rewrite LastG,Gs,EntryG,Gw,Gmid,Gl,Gen|].
intros a Out Miss;rewrite End,Last,Prefix by assumption;reflexivity.
Qed.
End Qz1963.

Module Qz1964.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1709 Qz1 Qz17 Qz1d Qz3 Qz5 Qz2f5 Qz2a5 Qz1958 Qz1957.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1963 Qz479 Qzed4 Qzd8a Qze5 Qz969 Qz39b Qz46 Qzdb.
Definition empty_merge_input {F}(call:state 64 F)(parent:word 64):=
exists child,has_word call(strlit "child")child /\w2n child+280<=w2n parent /\
exists logs tab,w2n logs+24<=w2n child /\w2n tab+88<=w2n child /\
holds(empty_collection child 88 logs 8)(memory call) /\holds(empty_collection child 136 tab 24)(memory call).
Lemma empty_registered_merge {F}(call z:state 64 F) parent rv:
mapped call ->active_child call parent ->frame_record parent ->empty_merge_input call parent ->
evaluate(function_body guestFn_incorporate_child_on_success,call)=(Some(panSem.Return rv),z) ->scratch_frame call z /\gas_cell z parent 216=gas_cell call parent 216.
Proof.
intros M Parent Fr (child & Ch & Gap & logs & tab & LogFit & TabFit & Logs & Table) Run.
pose proof(proj1(proj2 Fr))as Roof;change(w2n parent+280<=2965299200)in Roof.
destruct(empty_child_success_state call z parent child logs tab rv (proj1 M) Parent Ch
ltac:(change(dimword 64)with 18446744073709551616;lia) Gap LogFit TabFit Logs Table Run)as(G & W).
split.
2:{ apply W;[intros i I|];intro E;apply(f_equal w2n)in E;rewrite !frame_slot_offset in E by(change(dimword 64)with 18446744073709551616;cbn in *;lia);cbn in *;lia. }
split;[intros;now rewrite G|intros a Low;apply W].
- intros i I;apply(scratch_frame_slot_disjoint parent i a Fr);[cbn in I;lia|lia].
- apply(scratch_frame_slot_disjoint parent 96 a Fr);lia.
Qed.
End Qz1964.

Module Qz1965.
Import Base.
Import words.
Import panSem.
Import Qze5 Qz46 Qz2da.
Open Scope N_scope.
Import Qz64.
Definition operand_stack_field(child a:word 64):=exists i,List.In i [8;16;232] /\a=(child+n2w i)%w.
Lemma operand_stack_field_offset child rec a:frame_record child ->w2n rec+104<=w2n child ->
operand_stack_field child a ->handler_outside child rec a /\w2n child<=w2n a.
Proof.
intros (_ & Fit & _) Gap (i & I & ->);change(w2n child+280<=2965299200)in Fit.
assert(L:i<=232)by(destruct I as[<-|[<-|[<-|[]]]];lia).
assert(Val:w2n(child+n2w i)%w=w2n child+i)by(rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);reflexivity).
split;[split|lia].
- intros j Mask Eq.
assert(J:j<=192)by(destruct Mask as[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]];lia).
apply(proj1(offset_equal child i j ltac:(change(dimword 64)with 18446744073709551616;lia) ltac:(change(dimword 64)with 18446744073709551616;lia)))in Eq.
destruct I as[<-|[<-|[<-|[]]]],Mask as[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]];discriminate Eq || reflexivity.
- intro E;apply(f_equal w2n)in E;rewrite Val,frame_slot_offset in E by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
End Qz1965.

Module Qz1966.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import list.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qz5f6 Qz146a Qz1469 Qz165f Qz1661 Qz1664 Qz9f7 Qz9fd Qz662 Qz663 Qz183 Qz157 Qz15c Qz153 Qzdb Qz50 Qz196 Qz665 Qz1434 Qz67e Qz67b Qz66e Qz1 Qz1d Qz17 Qz5 Qz3 Qz19d Qz7e Qz1a3.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import Qz1232 Qz1665 Qz15c2 Qzd6c Qz15ce Qz9fa.

Lemma reusable_storage_item {F}(s t:state 64 F) hp item index key value:
let r:=table_arrays_at item in let tab:=table_address item in
reusable_instance_ready s hp item ->has_word s(strlit "t")tab ->has_word s(strlit "ordinal")index ->
evaluate(function_body guestFn_htab_item,s)=
(Some(panSem.Return(panSem.RStruct [ValWord(n2w 1);ValWord key;ValWord value])),t) ->
exists count leaf,leaf_table_slot s tab 24 count /\w2n index<w2n count /\
memory s(order_slot(array_order r)index)=Word leaf /\
key=(array_keys r+leaf*n2w(Qz9fd.table_stride item))%w /\
memory s(node_field_word(array_nodes r)leaf(n2w 8))=Word value /\
owned_query(table_bytes item)(instance_segments item)key.
Proof.
intros r tab Ready T I Run.
pose proof Ready as Ready0.
destruct Ready as(_ & _ & _ & _ & _ & _ & _ & _ & count & next & live & slots & Lay & _ & _ & _ & _ & _ & Shape).
destruct Lay as(_ & _ & _ & _ & _ & _ & Stride & Keys & Nodes & Count & Order).
destruct(item_return_cases _ _ _ _ _ _ T I Count Run)as[Bad|(Below & Tail)];[discriminate Bad|].
destruct Shape as[(-> & _)|(_ & root & tag & Tree & _)].
- change(w2n index<0)in Below;lia.
- destruct Tree as(_ & _ & _ & _ & _ & _ & _ & _ & Rows).
destruct(Rows index Below)as(leaf & Selected & Live).
destruct(storage_item_returns_live_row _ _ _ _ _ _ _ _ _ _ _ T I Count Keys Stride Order Selected Nodes Run)
as[Bad|(_ & Values)];[discriminate Bad|].
injection Values as Key Value.
exists count,leaf;repeat first[split;[assumption|]|assumption|exact(eq_sym Value)].
split;[exact(eq_sym Value)|].
apply(indexed_row_key_owned s hp item key Ready0).
exists index,count,(array_keys r),(n2w(Qz9fd.table_stride item)),(array_order r),leaf.
repeat first[split;[assumption|]|assumption].
Qed.
End Qz1966.

Module Qz1967.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qz1660 Qz165f Qz1661 Qz1662 Qz1663 Qz1665 Qz1664 Qz146a Qz1469 Qz9fd Qz9f7 Qz183 Qz15c Qz157 Qz67e Qz50 Qz1 Qz1d Qz17 Qz5 Qz3 Qz19d Qz7e Qz1a3.
Open Scope N_scope.

Import Qz1666 Qz1966 Qz15c2 Qzd6c Qz1232 Qz665.
Import Qzefa.
Import Qz1667.
Import Qz4b Qz162 Qz15ec Qz2ff Qz67b Qz1656 Qz1651 Qz164a Qz164f Qz1653.
Import Qzeb7 Qz6b5 Qz11fa Qzf0b Qz889 Qzc30 Qzd6b.
Definition covers_runtime_lookup {F}(en:state 64 F)bs tx msg owns (X:word 64->N->Prop):=
forall hp old fresh warm,heap_ptr_at en hp ->List.Forall2(represents_block_row en bs)(block_rows++[account_index_table])old ->
List.Forall2(represents_block_row en tx)tx_rows fresh ->List.Forall2(represents_block_row en msg)message_access_rows warm ->
reusable_instance_group en hp owns((old++fresh)++warm) ->forall a,lookup_layout_cell bs tx msg ((old++fresh)++warm) a ->
exists b n,X b n /\contained_word b n a.
End Qz1967.

Module Qz1968.
Import Qzd6b.
Import Qz1553.
Import Base Classical.
Import words.
Import panSem.
Import Qzd6c Qzdea Qzf0b Qz889 Qz162 Qzc30 Qzd66 Qzefa Qz9fd Qz183 Qz1 Qz6af Qz67b Qz1444 Qzd63 Qz1967 Qz11fa Qz1758 Qzd60 Qz6b3 Qz6b5 Qz6b1.
Open Scope N_scope.
Definition all_runtime_rows {F}(en:state 64 F)bs tx msg owns (P:list table_instance->Prop):=
forall hp old fresh warm,heap_ptr_at en hp ->
List.Forall2(represents_block_row en bs)(block_rows++[account_index_table])old ->
List.Forall2(represents_block_row en tx)tx_rows fresh ->
List.Forall2(represents_block_row en msg)message_access_rows warm ->
reusable_instance_group en hp owns((old++fresh)++warm) ->P((old++fresh)++warm).
Theorem runtime_row_property_return {F}(s t:state 64 F)bs tx msg fence first hp (stop:word 64) owns X:
runtime_tables_owning s bs tx msg fence first owns ->heap_ptr_at s hp ->w2n hp<=w2n stop ->
memaddrs t=memaddrs s ->be t=be s ->all_runtime_rows s bs tx msg owns X ->
(forall os fs ws,List.Forall2(represents_block_row s bs)(block_rows++[account_index_table])os ->
List.Forall2(represents_block_row s tx)tx_rows fs ->List.Forall2(represents_block_row s msg)message_access_rows ws ->
reusable_instance_group s hp owns((os++fs)++ws) ->
forall a,lookup_layout_cell bs tx msg((os++fs)++ws)a ->memory t a=memory s a) ->
all_runtime_rows t bs tx msg owns X.
Proof.
intros (h & old & fresh & warm & Ptr & A & Max & BL & TL & MF & Fst & Limit & Bs & Ts & Block & Tx & Warm & Gr & ND & Bounds) H Grow Dom Byte Cov Frame.
unfold heap_ptr_at in H,Ptr;rewrite H in Ptr;injection Ptr as <-.
pose proof(Frame old fresh warm Block Tx Warm Gr)as Keep.
assert(Final:reusable_instance_group t stop owns((old++fresh)++warm)).
{ apply(runtime_group_data_frame s t hp stop _ _ Gr Grow Dom Byte);intros r b len a I Seg W;apply Keep;right;right;right;exists r,b,len;auto. }
assert(Bt:List.Forall2(represents_block_row t bs)(block_rows++[account_index_table])old).
{ apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x V;apply Keep;left;exact V]|exact Block].
intros row I;apply in_app_or in I as[I|[<-|[]]];[exact(planned_offsets _ _ block_rows_checked _ I)|reflexivity]. }
assert(Tt:List.Forall2(represents_block_row t tx)tx_rows fresh).
{ apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x V;apply Keep;right;left;exact V]|exact Tx].
intros row I;unfold tx_rows in I;cbn[List.In]in I;repeat destruct I as[<-|I];try contradiction;reflexivity || (vm_compute;discriminate). }
assert(Wt:List.Forall2(represents_block_row t msg)message_access_rows warm).
{ apply(transfer_table_bindings s t msg _ _ 176 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x V;apply Keep;right;right;left;exact V]|exact Warm].
intros row [<-|[<-|[]]];vm_compute;discriminate. }
intros h os fs ws P B T W G.
assert(SameOld:old=os).
{ apply(reusable_bound_rows_agree t stop h bs _ _ _ Bt B);intros r I;[refine(proj1(proj1 Final r _))|refine(proj1(proj1 G r _))];apply in_or_app;left;apply in_or_app;auto. }
assert(SameFresh:fresh=fs).
{ apply(reusable_bound_rows_agree t stop h tx _ _ _ Tt T);intros r I;[refine(proj1(proj1 Final r _))|refine(proj1(proj1 G r _))];apply in_or_app;left;apply in_or_app;auto. }
assert(SameWarm:warm=ws).
{ apply(reusable_bound_rows_agree t stop h msg _ _ _ Wt W);intros r I;[refine(proj1(proj1 Final r _))|refine(proj1(proj1 G r _))];apply in_or_app;auto. }
subst os fs ws;exact(Cov hp old fresh warm H Block Tx Warm Gr).
Qed.

Theorem lookup_coverage_return {F}(s t:state 64 F)bs tx msg fence first hp (stop:word 64) owns X:
runtime_tables_owning s bs tx msg fence first owns ->heap_ptr_at s hp ->w2n hp<=w2n stop ->
memaddrs t=memaddrs s ->be t=be s ->covers_runtime_lookup s bs tx msg owns X ->
(forall os fs ws,List.Forall2(represents_block_row s bs)(block_rows++[account_index_table])os ->
List.Forall2(represents_block_row s tx)tx_rows fs ->List.Forall2(represents_block_row s msg)message_access_rows ws ->
reusable_instance_group s hp owns((os++fs)++ws) ->
forall a,lookup_layout_cell bs tx msg((os++fs)++ws)a ->memory t a=memory s a) ->
covers_runtime_lookup t bs tx msg owns X.
Proof.
apply(runtime_row_property_return s t bs tx msg fence first hp stop owns
(fun group=>forall a,lookup_layout_cell bs tx msg group a ->exists b n,X b n /\contained_word b n a)).
Qed.
End Qz1968.

Module Qz1969.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1d Qz3 Qz5 Qz17 Qze5 Qz46 Qz2b2 Qzdb Qz9e0 Qz9df Qz9e1 Qzd8a Qz322 Qz2a3 Qz7e Qz19d Qz1a3 Qz9d3 Qz1c6 Qz1c5 Qz2c4 Qzc Qz10 Qzf Qz4ab Qz2e4 Qzd8c Qz94f Qz50 Qz2a0 Qz8c Qz1a2 Qz1.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qzd6b.
Import Qzf00 Qz1bf Qzedd Qzed6 Qze5 Qz46 Qz2ff Qz45a Qz1c2 Qz1c5 Qz457 Qz3c Qzf01 Qz51 Qz90 Qzed7.
Import Parameters.
Import Qz456 Qz455 Qzf3f Qzf3a Qz1a3 Qz454 Qz25f Qz1b Qz44c Qz251 Qz453 Qz2c3 Qzf40 Qz7f.
Import Qz1775 Qzf41 Qz2f5.
Import Qz321 Qz49 Qz34d Qz45b Qz458 Qzfc.
Import Qz18a4 Qz18a9 Qzf0b Qzde9 Qz162 Qz4b Qz9ff.
Import Qz195b Qz1959 Qz2bf Qz2b7 Qzee1 Qz123d Qz12c7 Qz17b9 Qz1912 Qz195a Qz1958 Qz1957 Qz2ff Qz31f Qz461 Qz45f Qz1965 Qzdf8.
Import Qz95d Qz11f4 Qz11f3 Qz1210 Qz13ac Qz1242 Qz196 Qz945 Qz2b2 Qzed4 Qz944.
Import alignment.
Import Qz18a2 Qz1757 Qz1553 Qz1758 Qz11fa Qzdea Qzd6c Qzefa Qz9f7 Qz18bb Qz11f2 Qz9fd Qzd5f Qz14f3 Qz13e7 Qz18c Qz11 Qz1550 Qz67b Qzdfd Qz14f2 Qz4b Qz14e7.
Import Qz1968 Qzc30 Qzd66 Qz6b5 Qz889.
Section ReturnArea.
Context {F:Type}(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop)(watch:word 64->Prop).
Local Abbreviation step:=(registered_frame_step bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns watch).
Definition return_area(s:state 64 F)(dst:word 64)(size:N):=
w2n packet<=w2n dst /\(forall hp,heap_ptr_at s hp ->w2n dst+size<=w2n hp) /\
rows_avoid_buffer s bs tx msg owns dst size /\
return_buffer_catalog s bs pl rows n bo arr tx log buf ws dir floor packet bytes dst size.
Theorem reused_area_result(s t:state 64 F) ev dst cap len rv:
mapped s ->w2n msg+176<=w2n packet ->(forall a,watch a ->w2n a+8<=w2n packet) ->
active_child s ev ->frame_record ev ->has_word s(strlit "n")len ->
eval s(gas_load(strlit "ev")216)=Some(ValWord cap) ->eval s(gas_load(strlit "ev")144)=Some(ValWord dst) ->
len<>n2w 0 ->w2n len<=w2n cap ->return_area s dst(w2n cap) ->
evaluate(function_body guestFn_set_retdata,s)=(Some(panSem.Return rv),t) ->registered_heap s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes ->
(gas_cell t ev 144=gas_cell s ev 144 /\gas_cell t ev 216=gas_cell s ev 216 /\return_area t dst(w2n cap)) /\(registered_heap t bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes /\
forall a,watch a ->memory t a=memory s a).
Proof.
intros M Room Before Ev Fr Arg Cap Dst NZ Fits (After & Bounds & Separated & Catalog) Run (Tables & Original).
pose proof Tables as(hp & os & fs & ws0 & Ptr & Al & Max & BsEnd & TxEnd & Fence & Msg & FF & _).
pose proof(Bounds hp Ptr)as Fit.
pose proof(returned_retdata_body_length s t len rv M Arg Run)as Len.
assert(Small:w2n len+32<dimword 64)by(change(w2n len<=33806089704+31)in Len;change(dimword 64)with 18446744073709551616;lia).
destruct(source_work_total statement_steps(function_body guestFn_set_retdata)s)as(k & Work).
destruct(reused_retdata_body s t ev dst cap len rv k (proj1 M) Ev Arg Cap Dst NZ Fits Small ltac:(pose proof(w2n_lt hp);lia) Run Work)
as(_ & Keys & _ & Keep).
assert(Top:heap_ptr_at t hp)by(unfold heap_ptr_at;rewrite Keys;exact Ptr).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
assert(Outside:forall a,w2n a+8<=w2n hp ->(w2n a+8<=w2n dst \/w2n dst+w2n cap<=w2n a) ->memory t a=memory s a).
{ intros a Low Sep;apply Keep;[destruct Sep;[left|right];lia|apply(scratch_frame_slot_disjoint ev 152 a Fr);[lia|change(w2n hp<=scratchStart)in Max;lia]]. }
destruct(runtime_group_snapshot s bs tx msg fence first hp owns Tables Ptr)as(old & fresh & warm & Block & Tx & Warm & Gr & Recover).
assert(KeepLookup:forall os fs warm,
List.Forall2(represents_block_row s bs)(block_rows++[account_index_table])os ->
List.Forall2(represents_block_row s tx)tx_rows fs ->
List.Forall2(represents_block_row s msg)message_access_rows warm ->
reusable_instance_group s hp owns((os++fs)++warm) ->
forall a,lookup_layout_cell bs tx msg((os++fs)++warm)a ->memory t a=memory s a).
{ intros o f w B0 T0 W0 G0.
intros a [B|[T|[MsgCell|(r & b & n0 & I & Seg & Cell)]]];apply Outside;unfold contained_word in *;try lia;try(left;lia).
+ destruct(proj1(proj1 G0 r I))as(Base & Width & Wide & Live).
destruct(reusable_table_contents_segments s hp _ _ _ _ Live Base Wide b n0 Seg)as(_ & _ & End);lia.
+ pose proof(Separated hp o f w Ptr B0 T0 W0 G0 r I b n0 Seg)as Far;unfold segment_apart in Far;destruct Far;[right|left];lia. }
assert(C:return_buffer_catalog t bs pl rows n bo arr tx log buf ws dir floor packet bytes dst(w2n cap)).
{ refine(area_edits_keep_buffer s t bs pl rows n bo arr tx log buf ws dir floor hp hp msg fence first owns packet bytes dst(w2n cap)
_ M Catalog Ptr Top (N.le_refl _) Tables Separated ltac:(lia) _ (Keys _)(Keys _) Dom Byte Outside).
intros h parts records zones idx D Name Ready (Saved & Written & IX) Apart;exact(conj Saved(conj Written(IX idx Name Ready Apart))). }
assert(Cells:forall i,List.In i [144;216] ->gas_cell t ev i=gas_cell s ev i).
{ pose proof Fr as(Floor & Roof & _);change(w2n heap_limit<=w2n ev)in Floor;change(w2n ev+280<=2965299200)in Roof.
assert(S:2965299200<dimword 64)by(vm_compute;reflexivity).
intros i I;apply Keep;[right|intro Eq;apply(f_equal w2n)in Eq];destruct I as[<-|[<-|[]]];rewrite ?frame_slot_offset in * by lia;lia. }
split.
- split;[apply Cells;cbn;tauto|split;[apply Cells;cbn;tauto|]].
split;[exact After|split].
+ intros h H;unfold heap_ptr_at in Top,H;rewrite Top in H;injection H as <-;exact Fit.
+ split;[|exact C].
exact(runtime_row_property_return s t bs tx msg fence first hp hp owns
(fun group=>forall r,List.In r group ->forall b len,instance_segments r b len ->segment_apart dst(w2n cap)b len)
Tables Ptr (N.le_refl _) Dom Byte Separated KeepLookup).
- split;[split|].
+ apply(Recover t hp Top Al(conj(N.le_refl _)Max)(Keys _)(Keys _)Dom Byte);exact(KeepLookup old fresh warm Block Tx Warm Gr).
+ destruct C as(h & parts & records & zones & o & f & ix & End & D & B & T & Group & Strong & Sep & Name & Width & Start & Ready & Apart & Scratch & Safe & Floor & Bound & Regions & (Registered & _) & IX).
exists h,parts,records,zones,o,f,ix;do 17(split;[assumption|]);exact(conj Registered IX).
+ intros a W;apply Outside;pose proof(Before a W);[lia|left;lia].
Qed.
Theorem reused_area_step(s t:state 64 F) ev dst cap len rv:
mapped s ->w2n msg+176<=w2n packet ->(forall a,watch a ->w2n a+8<=w2n packet) ->
active_child s ev ->frame_record ev ->has_word s(strlit "n")len ->
eval s(gas_load(strlit "ev")216)=Some(ValWord cap) ->eval s(gas_load(strlit "ev")144)=Some(ValWord dst) ->
len<>n2w 0 ->w2n len<=w2n cap ->return_area s dst(w2n cap) ->
evaluate(function_body guestFn_set_retdata,s)=(Some(panSem.Return rv),t) ->step s t.
Proof.
intros M Room Before Ev Fr Arg Cap Dst NZ Fits Area Run Reg.
exact(proj2(reused_area_result s t ev dst cap len rv M Room Before Ev Fr Arg Cap Dst NZ Fits Area Run Reg)).
Qed.
End ReturnArea.
End Qz1969.

Module Qz196a.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1d Qz3 Qz5 Qz17 Qze5 Qz46 Qz2b2 Qzdb Qz9e0 Qz9df Qz9e1 Qzd8a Qz322 Qz2a3 Qz7e Qz19d Qz1a3 Qz9d3 Qz1c6 Qz1c5 Qz2c4 Qzc Qz10 Qzf Qz4ab Qz2e4 Qzd8c Qz94f Qz50 Qz2a0 Qz8c Qz1a2 Qz1.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qzd6b.
Import Qzf00 Qz1bf Qzedd Qzed6 Qze5 Qz46 Qz2ff Qz45a Qz1c2 Qz1c5 Qz457 Qz3c Qzf01 Qz51 Qz90 Qzed7.
Import Parameters.
Import Qz456 Qz455 Qzf3f Qzf3a Qz1a3 Qz454 Qz25f Qz1b Qz44c Qz251 Qz453 Qz2c3 Qzf40 Qz7f.
Import Qz1775 Qzf41 Qz2f5.
Import Qz321 Qz49 Qz34d Qz45b Qz458 Qzfc.
Import Qz18a4 Qz18a9 Qzf0b Qzde9 Qz162 Qz4b Qz9ff.
Import Qz195b Qz1959 Qz2bf Qz2b7 Qzee1 Qz123d Qz12c7 Qz17b9 Qz1912 Qz195a Qz1958 Qz1957 Qz2ff Qz31f Qz461 Qz45f Qz1965 Qzdf8.
Import Qz95d Qz11f4 Qz11f3 Qz1210 Qz13ac Qz1242 Qz196 Qz945 Qz2b2 Qzed4 Qz944.
Import alignment.
Import Qz18a2 Qz1757 Qz1553 Qz1758 Qz11fa Qzd6c Qzefa Qz9f7 Qz18bb Qz11f2 Qz9fd Qzd5f Qz14f3 Qz13e7 Qz18c Qz11 Qz1550 Qz67b Qzdfd Qz14f2 Qz4b Qz14e7.
Import Qz1969 Qz1968 Qz1967 Qz154f Qz14e8 Qz14d5 Qz1656 Qzc2d Qz1444 Qz14be Qzdea.

Theorem fresh_registered_return_area {F}(s t:state 64 F)bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns hp top size:
mapped s ->registered_heap s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes ->
owns packet bytes ->table_heap_frame s t hp top ->w2n hp+size<=w2n top ->
FLOOKUP(globals t)(strlit "bal_accounts")=FLOOKUP(globals s)(strlit "bal_accounts") ->
FLOOKUP(globals t)(builder_index_name false)=FLOOKUP(globals s)(builder_index_name false) ->
return_area bs pl rows n bo arr tx log buf ws dir floor msg packet bytes owns t hp size.
Proof.
intros M (Tables & Catalog) Owned [H Top Al Grow BG TG Dom Byte Older] End Accounts Index.
pose proof Tables as(h & os & fs & ws0 & Ptr & A & Max & BsEnd & TxEnd & Fence & Msg & FF & _ & _ & _ & _ & _ & _ & _ & Fits).
pose proof(eq_trans(eq_sym H)Ptr)as Eq;injection Eq as <-.
split;[pose proof(proj2(proj2(Fits _ _ Owned)));lia|split].
- intros h Hh;unfold heap_ptr_at in Top,Hh;rewrite Top in Hh;injection Hh as <-;exact End.
- split.
+ refine(runtime_row_property_return s t bs tx msg fence first hp top owns
(fun group=>forall r,List.In r group ->forall b len,instance_segments r b len ->segment_apart hp size b len)
Tables H (proj1 Grow) Dom Byte _ _).
* intros h os' fs' warm Hh B T W Gr r I b len Seg.
pose proof(eq_trans(eq_sym H)Hh)as EqH;injection EqH as <-.
destruct(proj1(proj1 Gr r I))as(Base & Width & Wide & Live).
right;exact(proj2(proj2(reusable_table_contents_segments s hp _ _ _ _ Live Base Wide b len Seg))).
* intros o f w B T W Gr a Cell;apply Older.
destruct Cell as[Block|[Tx|[Message|(r & b & len & I & Seg & C)]]];unfold contained_word in *;try lia.
destruct(proj1(proj1 Gr r I))as(Base & Width & Wide & Live).
destruct(reusable_table_contents_segments s hp _ _ _ _ Live Base Wide b len Seg)as(_ & _ & Limit);lia.
+ pose proof Catalog as(h & parts0 & records0 & zones0 & o & f & ix & Hh & D0 & _ & _ & _ & _ & _ & Name & _ & _ & Ready & _).
pose proof(eq_trans(eq_sym H)Hh)as EqH;injection EqH as <-.
assert(Rt:instance_ready t top ix).
{ refine(joint_ready_frame s t hp top ix Ready (proj1 Grow) Dom Byte _).
intros b len a Seg In;apply Older;pose proof(instance_span s hp ix b len Ready Seg);unfold contained_word in *;lia. }
refine(transport_growing_packet_catalog s t bs pl rows n bo arr tx log buf ws dir floor packet bytes _ _ Catalog Dom Byte Index _).
intros h parts records zones old fresh Dir Regions Bind Group Separated Registered.
pose proof(eq_trans(eq_sym H)(proj1 Dir))as EqH;injection EqH as <-.
assert(Pieces:forall b n0,directory_read_piece s hp dir parts records zones b n0 ->forall a,contained_word b n0 a ->memory t a=memory s a).
{ intros b n0 Piece a In;apply Older;pose proof(directory_piece_bounds s hp dir parts records zones Dir b n0 Piece);unfold contained_word in *;lia. }
exists top,parts,records,zones;split;[exact(proj1 Grow)|split;[apply directory_growth_refl|split]].
* exact(catalog_directory_piece_frame s t hp top dir parts parts records zones Dir M Dom Byte Top (proj1 Grow)(or_introl eq_refl)Accounts Pieces).
* split.
-- intros b n0 a ((q & length & Known & Lower & Upper) & Far) In.
apply Older;pose proof(proj1(proj2(proj2(proj2 Dir))) q length Known);unfold contained_word in *;lia.
-- split;[exact Registered|split].
++ intros b len Piece;left;exact(proj2(proj2(directory_piece_bounds s hp dir parts records zones Dir b len
(directory_read_piece_origin s t hp top dir parts parts records zones Dir Pieces b len Piece)))).
++ intros r Named R _ b len Seg;rewrite Index,Name in Named;unfold ValWord in Named.
assert(EqR:r=ix)by(apply(reusable_address_unique t top top r ix(fresh_instance_is_reusable _ _ _ R)(fresh_instance_is_reusable _ _ _ Rt));congruence).
subst r;left;exact(proj2(instance_span s hp ix b len Ready Seg)).
Qed.
End Qz196a.

Module Qz196b.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1242 Qz1647 Qz5dc Qz43b Qz2f4 Qz78e Qzc77 Qz40a Qz1677 Qz3a5 Qz2b7.
Import Parameters.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import panSem.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import Qz3 Qz5 Qz1 Qz2bf Qz2a5 Qz2b8 Qz90 Qz9df Qzd89 Qz39b Qz101b Qze5.
Import Qz46 Qzdb Qzd8a Qzd8d Qz251 Qz2a3 Qz1bf Qz1c5 Qz7e Qz50 Qzdef Qzd6b.
Import Qzd77 Qzde9 Qz17 Qz2f5 ProtectedGlobal Qz162 Qz4b Qz1a3 Qze5f Qzed2 Qz2df Qz2b2.
Import Qz2d9 Qzc Qz10 Qz7f Qz1a8 Qz4fa Qz45b Qzed3 Qz4f4 Qz4eb.
Import Qzed4 Qzed6 Qzdff Qz1a2 Qz461 Qz31f Qzdf8 Qzdfe Qz2ff Qz106 Qze2 Qz19d.
Import Qzed7 Qzed8 Qz45f Qz51 Qzede Qzedf Qzedb Qzedd Qz464 Qzef5 Qzef4 PlacedSites.
Import Qzfc4 Qzfc5 Qzfc6 Qz4f8 Qzf21 Qz4ac Qz64 Qz152 Qz2e4 Qzfd0 RunInvCont Qzfc7.
Import Qz944 Qzfc9 SiteEm Qzfbb Qzfba Qzfa6 Qzfac Qzf95 Qzfb8.
Import Qzfb9 Qzf9e Qzfcc Qzfd1 Qzfd2 Qzfce Qz441 Qz440 Qz444 Qzee9 Qz942 Qzfd3.
Import Qz943 HandlerFam3 Qzfd4 CoreSites2 Qzfa0 Qzfc0 Qzee1 Qzee5 Qzee4 Qz941 CoreSites3.
Import Qz100a Qz1a4 Qza4 Qz1be Qz100b Qz5f Qz63 Qz2f9 Qz100c Qz93e Qz4bf Qz100d.
Import Qzfb2 Qzfb1 Qz11f Qzfa8 Qz1a6 Qzf9c Qze4 Qzf9b Qz100e Qz1016 Qz1017 Qz1018.
Import Qz101a Qz3fe Qz3fc Qz3fa Qz7 Qzfbc Qz1015 Qz49 Qz2a0 Qz101c Qz8d9 Qz123d.
Import Qz123e Qz123f Qz1240 Qz1241 Qz1037 Qz5f5 Qz14b3 Qz5d9 Qz5da Qz316 Qz1d Qz5db.
Import Qz31a Qz5dd Qz1673 Qz166d Qz166e Qz1671 Qze75 Qz4d1 Qz1006 Qz1674 Qz6ba.
Import Qz975 Qz6ca Qz972 Qz973 Qz79b Qz123 Qzfd7 Qz29d Qz9dc Qzfd8.
Import Qzd0e Qzfda Qzfdb Qz977 Qz6c5 Qz159 Qz9de Qzd0f Qz5fa Qz436.
Import Qz46b Qz22 Qz31c Qz320 Qz99a Qz97e Qz431 Qz442 Qz6c0 Qz2f0 Qz400 Qz655.
Import Qz654 Qz5f7 Qz5ed Qz4b8 Qz4cb Qz5f8 Qz631 Qz3a4 Qz9e3 Qzd13 Qz5f9.
Import Qzfdd Qz60f Qz5d6 Qz4c1 Qz63b Qz630 Qz9b3 Qz632 Qz349 Qz5f2.
Import Qz633 Qz659 Qz3ac Qz46c Qz46a Qzd6c Qz638 Qz954 Qz6b8 Qz5f3 Qz634 Qz652.
Import Qzfed Qzfec Qzfee Qz19e Qz8c Qz5d2 Qz6a2 Qzd10 Qzaea Qzfd9.
Import Qzfeb Qzfde Qz196 Qzd7 Qza8 Qz126 Qz131 Qz197 Qz48 Qz3e Qz150 Qz3c3.
Import Qz198 Qz2b9 Qz4ab Qz4ad Qz2cb Qz352 Qz93f Qz9b0 Qzee0 Qz940 Qzee6.
Import Qzee7 Qz6d1 Qz43e Qz2f6 Qzeea Qzeeb Qzeee Qzeef Qz2b4 Qzfa3 Qzd91 Qz2a8.
Import Qz337 Qzfa4 Qzfcd Qzfef Qzff5 Qzff6 LowCells Qzff7 Qzff8 Qzffb Qzffc Qzdc8.
Import Qz843 Qzffd Qzffe Qzfff Qz4d6 Qz1000 Qz1004 Qz437 Qz4da.
Import Qz4d9 Qz1675 Qz1676 Qz1001 Qz1003 Qzd86 Qz4d5 Qz1002 Qz1672 Qz1670 Qz996.
Import Qzcda Qzd63 Qzd6a Qzd64 Qzd62 Qz9ec Qz1502 Qz684 Qzc2c Qz1569 Qz9ff Qza12.
Import Qz1568 Qz1134 Qz9b7 Qz1521 Qz14f3 Qz14d5 Qzced Qz99b Qz6b7 Qzcef Qz147d Qzd56.
Import Qz1567 Qz1557 Qzae9 Qz1471 Qz1566 Qz154e Qz1543 Qz1545 Qz14e9 Qz14e7 Qz14be Qz151c.
Import Qz14f2 Qzde3 Qz993 Qzde5 Qzcfa Qz146f Qz1544 Qze63 Qzd66 Qz67b Qzd82 Qz889.
Import Qz6b5 Qz6b0 Qzc30 Qzea7 Qzf31 Qz1560 Qz9fd Qz183 Qz66d Qz159b Qza15 Qzb33.
Import Qzb34 Qzb1e Qz191 Qz5f6 Qz99c Qz516 Qz9b4 Qz9bf Qz9c8 Qz4be Qz19b Qz43a.
Import Qz9cc Qz6af Qz6b1 Qz9b5 Qz9c3 Qz681 Qz9c4 Qz9e6 Qz9e5 Qz9ed Qz9e4.
Import Qz9e2 Qz792 Qza00 Qz384 Qz9a8 Qz194 Qza01 Qza09 Qza0a Qza0b Qza14 Qza02.
Import Qzb18 Qzb19 Qzb35 Qzb1a Qzb36 Qzb37 Qzb51 Qzb93 Qzbd0 Qzb52 Qzb90 Qzb8f.
Import Qz7fa Qzbd1 Qzbd4 Qzc6d Qzc76 Qzc78 Qzca2 Qzca3 Qzc98 Qzc6c Qzca4 Qzcaa.
Import Qzca8 Qzcab Qz5ea Qzcce Qzccf Qzc9a Qzc86 Qzc83 Qz248 Qz2c8 Qz511 Qzcd0.
Import Qz1c7 Qzcd3 Qzcd2 Qzcd6 Qzcdb Qzcdc Qzd24 Qzd25 Qzd26 Qzd27 Qzd28 Qzd4a.
Import Qzd48 Qzd46 Qzd4b Qzd5c Qzd5d Qzce4 Qzce6 Qzce5 Qzc2f Qzd5e Qzd5f Qzd54.
Import Qzd57 Qzc2d Qzd60 Qz5c4 Qz9f7 Qz66e Qz9fc Qzd65 Qzd75 Qz6b3 Qzde6 Qz43d.
Import Qz319 Qz1ad Qzd0d Qzd19 Qzd18 Qzde7 Qzea5 Qz891 Qzea6 Qz60 Qz159c Qz156a.
Import Qz159d Qze61.
Import Qz1688.
Import panProps.
Import finite_map alist.
Import extra.
Import words alignment.
Import Qzff1 Qz167b Qz167e Qz167d Qz1689 Qz168a.
Import Qz168b Qz167f Qz1243 Qz168d Qz1690 Qz168e Qz1691.
Import Qzc97 Qz1694 Qz1680 Qz1681 Qz1682 Qz1683.
Import Qzeed Qz1679 Qz1678 Qz167a Qz4b7 Qz1684 Qz71 Qz72 Qzeba Qz62f Qz167c.
Import Qz94 Qz4a Qz356 Qz357 Qz3c Qz95 Qz105 Qz77 Qz358 Qz359.
Import Qz38b Qz7a Qz30f Qz303 Qz78 Qz304 Qz1d9 Qz7b Qz387 Qz249 Qze6.
Import Qz3b6 Qz37f Qz386 Qz4d Qz61 Qz2 Qz3b7 Qz4c Qz3b8 Qz3b9.
Import Qz1b Qz31 Qz29f Qz3bb Qz3ae Qz33d Qzca Qz3bc Qz75 Qz3bd Qz3bf.
Import Qz3be Qz3c0 Qz3c1 Qz3c2 Qz3c4 Qz3c5 Qz3c6 Qz3c7 Qz3c8 Qz37e Qz3c9 Qz3cc.
Import Qz9a Qz3ce Qz3cd Qz3cf Qz3d0 Qz342 Qz33c Qz3d1 Qz42a Qz42d Qz42e.
Import Qz42f Qz430 Qz3f7 Qz427 Qz435 Qz434 Qz432 Qz317 Qz318 Qz346 Qz327 Qz323.
Import Qz2f7 Qz443 Qz447 Qz43c Qz1c6 Qz611 Qz5ef Qz612 Qz62e Qz448.
Import Qzef1 Qz474 Qz354 Qzff0 Qzdf2 Qzff3 Qzff4 Qz1685 Qz1686 Qz9d3 Qz1005 Qz1687.
Import Qz44e Qz322 Qz34e Qz34f Qz469 Qz2c9 Qz195 Qz4d0 Qz4ba Qz2cd Qz4d2.
Import Qza6 Qz4d4 Qz4bb Qz2c7 Qz199 Qz70 Qz399 Qz3a8 Qz3a7 Qz4db Qz4dc Qz9ba.
Import Qz9be Qz9c0 Qz9bc Qz9b6 Qz9c1 Qz743 Qz315 Qz65a Qz321 Qzd87 Qzdcf.
Import Qz1695 Qz169b.
Import Qz168f Qzb30 Qzb2d Qz1692 Qz1693 Qz1698 Qz169a Qz1699 Qz4 Qz1697 Qz1244.
Import Qz5eb Qz1ce Qz8 Qz3af Qz401.
Import Qz169d Qz169c.
Import Parameters SourceSemantics.
Import option.
Import Qz13a6 Qz1245 Qz1246 Qz1247 Qzcb4 Qzcb2 Qz2fd Qzcb5 Qzcb0 Qzcb1 Qz1a0 Qz19f.
Import Qz1c8 Qz3b2 Qz40 Qz3f Qzcad Qz52 Qz13 Qzcb3 Qz0 Qz32 Qz91 Qz7c.
Import Qz2fe Qz4e8 Qzcae Qzcaf Qz35 Qz36.
Import Qz12f8 Qza20 Qza21 Qz9cc Qz5ea Qz1244 Qz99a Qz5eb Qz169c Qz169e.
Import Qz890 Qz15d Qz63a Qz63c Qz63d Qz650 Qz651 Qz64b Qz5c5 Qz161.
Import Qz186 Qz17c Qz653 Qz525 Qz5e0 Qz5c6 Qz562 Qz656 Qz657 Qz5d0 Qz658 Qz52c.
Import Qz5ce Qz65e Qz65d Qz65f Qz664 Qz665 Qz67d Qz67a Qz67e.
Import Qz15c Qz67f Qz157 Qz538 Qz15a Qz53e Qz577 Qz59c Qz560 Qz54c Qz598 Qz535.
Import Qz680 Qz69c Qz69a Qz68e Qz696 Qz69d Qz5d1 Qz685 Qz69e Qz682 Qz6ae.
Import Qz6ad Qz6b2 Qz6b4 Qz9c9 Qz9ca Qz9cb Qz9b2 Qz9cd Qza1f.
Import Qz169f Qz16a1 Qzca8.
Import Qzca7 Qzcea Qzce9 Qz16a0.
Import Qz16ac Qz16ab.
Import Qz16aa Qz31b Qz31d Qz31e Qz45 Qz16a8 LinRel Qz16a7 Qz16a2 Qz16a3 Qz16a4 LinDom.
Import Qz385 Qzd0 Qz16a9.
Import Qz16ad Qz16b1 Qz16c4 Qz16c3 Qz1698.
Import ZArith.
Import Qz124f Qz13a5 Qz16ae Qz16af Qz16b0 Qz16b5 Qz16b4 Qz16b9 Qz16bb Qz1250 Qz16b3 Qz16b7.
Import Qz945 Qz50b Qz5e5 Qz976 Qz16bf Qz16be RmdEffect ShaEffect.
Import Qz16c5.

Import Qz16d9 Qzccb Qz169c Qz169f Qz16a1 Qzca8 Qz1680.
Import Qz3ff Qz16c6 Qz16c9 Qzbe7 Qzca5 Qz16cb Qz5e2 Qz16cd Qz1012 Qz16ce Qzfdc.
Import Qz10b9 Qz16cf Qz16d0 Qz16d3 Qzcb7 Qzccc Qz16d4 Qz16d5 Qzcca Qz16d6 Qz16d7.
Import Qz16d8 Qzcb6 Qz13ac Qz13a9 Qz13aa Qz13ab Qz13a8 Qzcbe Qz16da.
Import Qz16db Qz16dc Qz16dd Qz16de Qz16df Qz16e0 Qz16e1 Qz16e3 Qz16e4 Qz16e5.
Import Qz1245 Qz1242 Qz1240 Qz1018 Qz93e Qz100d Qz101c Qzff5.
Import Qz186 Qz184 Qz9f8 Qz15e Qz181 Qz17c Qz162 Qz183 Qz17f Qz170 Qz157 Qz15c Qzdb.
Import Qz5f7 Qz5ed Qz2a5 Qz2f4 Qz2b8 Qz942.
Import Classical.
Local Abbreviation sys_body:=(function_body guestFn_process_unchecked_system_transaction).

(* Read-only calls of the setter prefix: htab_find_leaf, memeq, htab_first_diff. *)
Import Qz16ef Qz16e9.
Import Qz5 Qz17 Qz100d Qz7e Qz31f Qz1 Qzd6c Qzdd7 Qzdd9 Qzdd6 Qzd57 Qz4b Qz63 Qz3fa Qza4 Qz7 Qz93 Qz17e Qz196 Qz464 Qz51 Qz16f0 Qzddf Qz1684 Qz1686 Qz100e Qz16db Qz101c Qz93e Qz16ea Qz46 Qz45.
Import alignment.

Import Qz11fa Qz400 Qz401 Qz3fc Qz39b Qz3fa Qz436.
Import Qz16f4 Qz1a8 Qz1a6 Qz1016 Qz1015 Qz8c Qz7f Qz1a4 Qza4 Qz464.
Import Qz16ef Qz16ee Qz6b5 Qz16f3.
Import Qz16f8 Qz1704 Qz16ff Qz16f5 Qz16f7 Qzf0a Qz843 Qzd6b Qze5 Qz941 Qz2f4 Qz3a5 Qz16f2 Qz16f1 Qz5 Qz16f6 Qzded Qz889 Qz6b0 Qzd62 Qzdfe Qz6b7 Qzd57.
Open Scope N_scope.
Import Qz1705 Qz170d Qzf1d Qz170e Qz170f Qz16f3 Qzefc Qzf80 Qzf11 Qza4 Qz16ea Qzf16.
Import Qz1710 Qz16f8 Qz16f7 Qz16f6 Qz16e4 Qz1247 Qz16e9 Qz46 Qzd62 Qzded.
Import Qz1711 Qz15f3 Qz15f2 Qz100d Qz3c Qz1626 Qz465 Qz161c Qz161a Qz1621 Qz15f0 Qz2ff Qz161f Qz1614.
Import Qz16f0 Qz50.
Import Qz9fd Qzd6b Qzd68 Qzd64 Qzd63 Qzdea.
Import Qzf0b Qzefa Qze1d.
Import Qz1714.
Import Qz15d4 Qz684 Qz6ae Qzd6c.
Import Qzddf Qz15fb Qz15fc Qz1605 Qzd59 Qz99a Qz15b9 Qz1604 Qz15c4 Qz2a0 Qz15db.
Import Qz1717.
Import Qzf78 Qzf7a Qz1227 Qzf76 Qz67b.
Import Qz1719 Qz1618.
Import Qz171b.
Import Qzc30 Qz183 Qze55 Qze58.
Import Qz171d.
Import Qz1718 Qz15fe Qz1617 Qze20.


Import Qz1721 Qz171f Qzd66.
Import Qz1722.
Import Qz1723 Qz171c Qz161d.
Import Qz1615 Qz1612 Qz1623.
Import Qz1727 Qz1728.
Import Qz171a Qz171e Qz679.
Import Qz172a Qzdd9 Qz164f.
Import Qz172b Qz172d Qz1418 Qzdd7 Qz51.
Import Qz1720 Qzdee Qze15 Qzdeb.
Import Qz172e Qz1729 Qz1725 Qz1724 Qz15e6.
Import Qz6b1 Qz6b0 Qz681 Qz889 Qz6b2.
Import Qz1730 Qz1715 Qz1716 Qz1713 Qz11fa.
Import Qz172f Qz1640 Qz1622 Qz1639 Qz1731 Qz1684 Qz16f1 Qz1712.
Import Qz1733 Qz177c Qz177b Qz39b Qzdbc Qz153 Qzd9 Qzd7e Qz843 Qz2f5 Qz8c Qz123d Qz17 Qz260 Qzd57.
Local Opaque guest_table guestAst evaluate.
Program Definition keep_frame(c:footprint)(m0:word_heap):heap_assertion:={|cells:=c;holds:=fun m=>forall a,c a ->m a=m0 a|}.
Next Obligation. rewrite H by exact H1;exact(H0 a H1). Qed.
Example child_access_shape:function_body guestFn_rollback_child_access=Seq(trunc_call 168 264)(Seq(trunc_call 176 272)(panLang.Return(Const(n2w 0)))).
Proof. vm_compute;reflexivity. Qed.
Definition access_allow f:=existsb(fun g=>bool_decide(f=g))(List.map strlit["htab_truncate";"htab_del";"htab_find_leaf";"memeq"]).
Example access_keys:forallb(fun k=>forallb(Qz2f5.entry_ok k access_allow)(functions guestAst) &&
Qz2f5.keeps_key k access_allow(function_body guestFn_rollback_child_access))
[journal_key;strlit "journal";strlit "journal_cap";strlit "ts";strlit "bs";strlit "heap_ptr"]=true.
Proof. vm_compute;reflexivity. Qed.
(* rollback_child_access keeps rollback_live, given the actual placement of the two child tables it truncates:
   each is a journal region whose cells are apart from the witness footprint of the entry state. *)


Import Qz17bc Qz1612 Qz1614 Qz11fa.


(* set_retdata with the smaller witness footprint: the buffer need only miss the rows rollback_live relies on. *)
End Qz196b.

Module Qz196c.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qz195f Qz1733 Qz191f Qzd57 Qzd62 Qze5 Qz1958 Qz1957 Qzd8a Qz17 Qz2f5 Qz2a5 Qz1709 Qz1960 Qz1964 Qz1963 Qz95d Qz2b2 Qzed4 Qz12c7 Qz3 Qz5 Qz123d Qz45b Qz1bf Qz260 Qzd6b Qz1 Qz39b Qze5f Qz2f0 Qz46 Qzdb.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import alignment.
Import Qz7f Qz1d Qz11f4 Qz11f3 Qz1210 Qzde9 Qz162 Qz4b Qz196a Qz50.

Import Qz177c Qz17bc Qz196b Qz11f2 Qzc Qz10.
Section Reuse.
Context {F:Type}(bs pl rows n bo arr tx floor log kbuf address:word 64)(builder:builder_region)(msg fence first:word 64).
Let P:=fun x:state 64 F=>rollback_live x bs pl rows n bo arr tx floor log kbuf address builder msg fence first.


End Reuse.
End Qz196c.

Module Qz196d.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qz195f Qz1733 Qz191f Qzd57 Qzd62 Qze5 Qz1958 Qz1957 Qzd8a Qz17 Qz2f5 Qz2a5 Qz1709 Qz1960 Qz1964 Qz1963 Qz95d Qz2b2 Qzed4 Qz12c7 Qz3 Qz5 Qz123d Qz45b Qz1bf Qz260 Qzd6b Qz1 Qz39b Qze5f Qz2f0 Qz46 Qzdb.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Section Footprints.
Context {F:Type}(bs pl rows n bo arr tx floor log kbuf address:word 64)(builder:builder_region)(msg fence first:word 64).
Let P:=fun x:state 64 F=>rollback_live x bs pl rows n bo arr tx floor log kbuf address builder msg fence first.
Hypothesis Before:w2n bs+80<=w2n log.
Hypothesis After:w2n log+journal_bytes<=w2n tx.









End Footprints.
End Qz196d.

Module Qz196e.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qz195f Qz1733 Qz191f Qzd57 Qzd62 Qze5 Qz1958 Qz1957 Qzd8a Qz17 Qz2f5 Qz2a5 Qz1709 Qz1960 Qz1964 Qz1963 Qz95d Qz2b2 Qzed4 Qz12c7 Qz3 Qz5 Qz123d Qz45b Qz1bf Qz260 Qzd6b Qz1 Qz39b Qze5f Qz2f0 Qz46 Qzdb.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import alignment.
Import Qz7f Qz1d Qz11f4 Qz11f3 Qz1210 Qzde9 Qz162 Qz4b Qz196a Qz50.
Section Footprints.
Context {F:Type}(bs pl rows n bo arr tx floor log kbuf address:word 64)(builder:builder_region)(msg fence first:word 64).
Let P:=fun x:state 64 F=>rollback_live x bs pl rows n bo arr tx floor log kbuf address builder msg fence first.
Hypothesis Before:w2n bs+80<=w2n log.
Hypothesis After:w2n log+journal_bytes<=w2n tx.



End Footprints.
End Qz196e.

Module Qz196f.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qz1733 Qz17b7 Qz17ba Qz17bb Qz17b9 Qz195b Qz1959 Qz191f Qz461 Qz45f Qz45b Qzd8a Qz2b2 Qz1 Qz5 Qz3 Qz7e Qz19d Qz2ff Qz17 Qz13e8 Qze5f Qz2f5 Qzd57 Qz260 Qzdb Qz1bf ProtectedGlobal Qz1958 Qz1957 Qz12c7 Qz31f Qzd6b Qzd62 Qz2bf Qzed4 Qzee1 Qz123d Qz2f0 Qz464 Qz162 Qz4b Qz183 Qz50 Qze5.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import Qz195c Qz196c Qz196b Qz177c Qz39b Qz153 Qzd7e Qzdbc Qz843 Qz195f Qz196d Qz196e Qz1709 Qz1964 Qz7f.
Inductive handled_child_return {F}(s:state 64 F):prog 64 ->option(result 64) ->Prop:=
| matched_access_case child rv:has_word s(strlit "child")child ->
snapshot_covers(memory s)child 168 264 ->snapshot_covers(memory s)child 176 272 ->
handled_child_return s (function_body guestFn_rollback_child_access)(Some(panSem.Return rv))
| empty_merge_case ev rv:active_child s ev ->frame_record ev ->empty_merge_input s ev ->
handled_child_return s (function_body guestFn_incorporate_child_on_success)(Some(panSem.Return rv))
| clear_retdata_case ev rv:active_child s ev ->frame_record ev ->has_word s(strlit "n")(n2w 0) ->
handled_child_return s (function_body guestFn_set_retdata)(Some(panSem.Return rv))
| grow_retdata_case ev len cap rv:active_child s ev ->frame_record ev ->has_word s(strlit "n")len ->
eval s(gas_load(strlit "ev")216)=Some(ValWord cap) ->w2n cap<w2n len ->
handled_child_return s (function_body guestFn_set_retdata)(Some(panSem.Return rv)).

Import Qz100d.
Section Finish.
Context {F:Type}(root:prog 64)(start:state 64 F)(bs pl rows n bo arr tx floor log kbuf address:word 64)
(builder:builder_region)(msg fence first:word 64).
Let P:=fun x:state 64 F=>rollback_live x bs pl rows n bo arr tx floor log kbuf address builder msg fence first.

Let footprint (s:state 64 F):=wit_footprint s bs pl rows n bo arr tx log builder msg fence first kbuf.
Inductive placed_child_return(s:state 64 F):prog 64 ->option(result 64) ->Prop:=
| simple_child_case p r:handled_child_return s p r ->placed_child_return s p r
| reuse_retdata_case ev len cap dst rv:active_child s ev ->frame_record ev ->has_word s(strlit "n")len ->
eval s(gas_load(strlit "ev")216)=Some(ValWord cap) ->eval s(gas_load(strlit "ev")144)=Some(ValWord dst) ->
len<>n2w 0 ->w2n len<=w2n cap ->w2n dst+w2n len<=dimword 64 ->
(forall a,footprint s a ->w2n a+8<=w2n dst \/w2n dst+w2n len<=w2n a) ->
placed_child_return s (function_body guestFn_set_retdata)(Some(panSem.Return rv))
| truncate_child_case child rv:has_word s(strlit "child")child ->
(exists bytes nodes order cap,let tab:=load_table(memory s)child 168 in @journal_region F tab bytes nodes order cap(memory s) /\
disjoint_cells(footprint s)(journal_cell tab nodes order cap)) ->
(forall u,evaluate(trunc_call 168 264,s)=(None,u) ->exists bytes nodes order cap,let tab:=load_table(memory u)child 176 in
@journal_region F tab bytes nodes order cap(memory u) /\disjoint_cells(footprint s)(journal_cell tab nodes order cap)) ->
placed_child_return s (function_body guestFn_rollback_child_access)(Some(panSem.Return rv)).






End Finish.
End Qz196f.

Module Qz1970.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qz1733 Qz17ba Qz1952 Qz17b8 Qz454 Qz455 Qz12c7 Qz45f Qz1a3 Qz50 Qz17 Qz3 Qz5 Qz7e Qz461 Qz31f Qz19d Qzd6b Qzd62 Qzd57 Qz1954 Qz1732 Qz17b6 Qz1956 Qz196f Qz195f Qz195b Qz2f0 Qz2b2 Qz1c5 Qz2ff Qz1 Qzdb Qz1c1.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Section ChildArm.
Context {F:Type}(bs pl rows n bo arr tx floor log kbuf address:word 64)(builder:Qzd62.builder_region)(msg fence first:word 64).
Let P:=fun x:state 64 F=>rollback_live x bs pl rows n bo arr tx floor log kbuf address builder msg fence first.









End ChildArm.
End Qz1970.

Module Qz1971.
Import Qz45b.
Import Qz90 Qz125 Qz46.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import Qz1911 Qz18a4 Qz1912 Qz1bf Qz1c5 Qze5 Qz17 Qzef9 Qz13e8 Qz18f9 Qz18fa Qz13fd Qz13ff Qz18fd Qz4b Qz162 Qzde9 Qz1a3 Qz31f Qzd6b Qzdb Qz50.
Import Qz1916 Qz191a Qz1d Qz7e Qz2ff Qzf0b Qz18a9 Qzd6c Qz13e7.
Open Scope N_scope.
Import Qz191b Qz13e9 Qzed6 Qzdff Qzed7 Qz46 Qz45f Qz51.
Import RegisteredStackPhrase Qzc Qz10 Qzef8 Qz2df Qzf25 Qz4eb Qz1bf Qz1c1 Qz482.
Import Qz2f5.
Import Ast.
Import Qz5 Qz3.
Import Qz2d9.
Local Opaque evaluate guest_table dispatcher guestAst.
Import Qz1727 Qz17b6 Qzd57 Qz260 Qzdff Qzed8 Qzd62 Qze5f.
Import Qz191f Qzedd Qz2a5 Qz461 Qz1c1 Qz251 Qzdb Qz1 Qz19d.
Import Qz1950 Qz13f9 Qz710 ProtectedGlobal.
Import Qz1951 Qz1955 Qz1953 Qz1733 Qz1952 Qz1954 Qz454 Qz455 Qz1732 Qzf43 Qz1c6 Qzf Qz1c2 Qz2a3 Qz1c5 Qz126.
Definition rollback_priced_dispatch {F}(s:state 64 F):Prop:=exists op ev rec,
eval s frame_opcode_fetch=Some(ValWord op) /\frame_record ev /\scratchStart<=w2n rec /\w2n rec+104<=w2n ev /\startup_stack s ev rec /\
((exists fuel,opcode_effect_check stack_effect fuel op=true) \/95<=w2n op<=127).
Import Qz1970 Qz2b2 Qz2f0.
Section DriverRollback.
Context {F:Type}(bs pl rows n bo arr tx floor log kbuf address:word 64)(builder:Qzd62.builder_region)(msg fence first:word 64).
Let P:=fun x:state 64 F=>rollback_live x bs pl rows n bo arr tx floor log kbuf address builder msg fence first.
Hypothesis Tx:88<=w2n tx.
Hypothesis Ord:w2n tx+72<=w2n address.
Hypothesis Low:88<=w2n log.
Hypothesis Regs:message_table_regions bs pl rows n bo arr tx log builder fence first log journal_bytes.
Hypothesis Before:w2n bs+80<=w2n log.
Hypothesis After:w2n log+journal_bytes<=w2n tx.


End DriverRollback.
End Qz1971.

Module Qz1972.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import panLang.
Import Ast.
Import Qz7e Qz19d Qz50 Qz3 Qz5 Qze6 Qz8c Qz1a2 Qz38f Qz6d2 Qz2a0 Qz131 Qz1 Qz17 Qz4d Qz4c Qz46 Qz1a3 Qzd8a Qzd89 Qzdce Qz9e1 Qz9e0 Qz9df.
Open Scope N_scope.
Import Parameters.
Import Qz1b Qz1c5 Qz453 Qz454 Qz456 Qz455 Qz44c Qz25f Qz1953.
Local Opaque guest_table guestAst evaluate.
(* A finish selection with done=1 runs frame_epilogue from mid, then either the root arm (which clears go) or the child arm. *)

Import Qz1954.

(* finish_branches keeping the root finish run in the stop branch. *)
Theorem finish_branches_root {F}(mid fin:state 64 F):has_word mid(strlit "done")(n2w 1) ->evaluate(frame_finish_select,mid)=(None,fin) ->
exists ep,reached frame_finish_select mid epilogue_call mid /\evaluate(epilogue_call,mid)=(None,ep) /\
((has_word fin(strlit "go")(n2w 0) /\evaluate(root_finish,ep)=(None,fin)) \/
(eval ep kind_test=Some(ValWord(n2w 0)) /\reached frame_finish_select mid child_arm ep /\evaluate(child_arm,ep)=(None,fin))).
Proof.
intros Done Finish.
change(evaluate(If finish_condition finish_when_done panLang.Skip,mid)=(None,fin))in Finish.
rewrite evaluate_eqn in Finish;cbn[evaluate_body]in Finish.
assert(On:eval mid finish_condition=Some(ValWord(n2w 1)))by(cbn[finish_condition frame_finish_select frame_iteration function_body guestFn_run_frames body eval];rewrite Done;reflexivity).
rewrite On in Finish;change(negb(bool_decide(n2w 1=n2w 0:>word 64)))with true in Finish;cbn iota in Finish;rewrite choose_child_shape in Finish.
destruct(seq_done _ _ _ _ Finish)as(z & Skip & Rest);rewrite evaluate_eqn in Skip;injection Skip as <-.
destruct(seq_done _ _ _ _ Rest)as(ep & Epi & Branch).
assert(Phase:reached frame_finish_select mid finish_when_done mid).
{ change(reached(If finish_condition finish_when_done panLang.Skip)mid finish_when_done mid).
eapply reached_child;[apply reached_root|exact(branch_run finish_condition finish_when_done panLang.Skip mid (n2w 1) On)]. }
rewrite choose_child_shape in Phase.
assert(Sq:reached frame_finish_select mid(Seq epilogue_call choose_child)mid)by(eapply reached_child;[exact Phase|apply seq_right_run;rewrite evaluate_eqn;reflexivity]).
exists ep;split;[eapply reached_child;[exact Sq|apply seq_left_run]|split;[exact Epi|]].
assert(Ch:reached frame_finish_select mid choose_child ep)by(eapply reached_child;[exact Sq|apply seq_right_run;exact Epi]).
unfold choose_child in Branch,Ch;rewrite evaluate_eqn in Branch;cbn[evaluate_body]in Branch.
destruct(eval ep kind_test)as[[[w]| |]|]eqn:K;try discriminate Branch.
destruct(negb(bool_decide(w=n2w 0)))eqn:B.
- left;exact(conj(root_finish_clears_go ep fin Branch)Branch).
- right;assert(W:w=n2w 0)by(destruct(bool_decide(w=n2w 0))eqn:B2;[apply bool_decide_spec in B2;exact B2|discriminate B]);subst w.
split;[reflexivity|split;[|exact Branch]].
eapply reached_child;[exact Ch|];pose proof(branch_run kind_test root_finish child_arm ep(n2w 0)K)as Br;rewrite B in Br;exact Br.
Qed.
End Qz1972.

Module Qz1973.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qz1733 Qz17ba Qz1952 Qz17b8 Qz454 Qz455 Qz12c7 Qz45f Qz1a3 Qz50 Qz17 Qz3 Qz5 Qz7e Qz461 Qz31f Qz19d Qzd6b Qzd62 Qzd57 Qz1954 Qz1732 Qz17b6 Qz1956 Qz196f Qz195f Qz195b Qz2f0 Qz2b2 Qz1c5 Qz2ff Qz1 Qzdb Qz1c1.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import Qz1970 Qz1972 Qz1954.
Import Qz25f.


Section ChildArmRoot.
Context {F:Type}(bs pl rows n bo arr tx floor log kbuf address:word 64)(builder:Qzd62.builder_region)(msg fence first:word 64).
Let P:=fun x:state 64 F=>rollback_live x bs pl rows n bo arr tx floor log kbuf address builder msg fence first.

(* reached_finish_step keeping, in the stop branch, the live epilogue state and the root finish run. *)



End ChildArmRoot.
End Qz1973.

Module Qz1974.
Import Qz45b.
Import Qz90 Qz125 Qz46.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import Qz1911 Qz18a4 Qz1912 Qz1bf Qz1c5 Qze5 Qz17 Qzef9 Qz13e8 Qz18f9 Qz18fa Qz13fd Qz13ff Qz18fd Qz4b Qz162 Qzde9 Qz1a3 Qz31f Qzd6b Qzdb Qz50.
Import Qz1916 Qz191a Qz1d Qz7e Qz2ff Qzf0b Qz18a9 Qzd6c Qz13e7.
Open Scope N_scope.
Import Qz191b Qz13e9 Qzed6 Qzdff Qzed7 Qz46 Qz45f Qz51.
Import RegisteredStackPhrase Qzc Qz10 Qzef8 Qz2df Qzf25 Qz4eb Qz1bf Qz1c1 Qz482.
Import Qz2f5.
Import Ast.
Import Qz5 Qz3.
Import Qz2d9.
Local Opaque evaluate guest_table dispatcher guestAst.
Import Qz1733 Qz1727 Qz17b6 Qzd57 Qz260 Qzdff Qzed8 Qzd62 Qze5f.
Import Qz191f Qzedd Qz2a5 Qz461 Qz1c1 Qz251 Qzdb Qz1 Qz19d.
Definition rollback_counter_keys:=[journal_key;strlit "journal";strlit "journal_cap"].
Example stack_helpers_keep_rollback_counters:
forallb(fun k=>forallb(preserves_key k 7)effect_helpers)rollback_counter_keys=true.
Proof. vm_compute;reflexivity. Qed.
Import Qz13f9 Qz710 ProtectedGlobal.
Import Qz1950 Qz1951 Qz191e Qz1920.

(* The priced stack-effect and PUSH dispatches keep the floored rollback invariant. *)
Theorem floored_stack_opcode {F}(s t:state 64 F)bs pl rows n bo arr tx floor log kbuf address builder msg fence first ev rec op fuel lo:
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
floored_live s bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo ->
opcode_effect_check stack_effect fuel op=true ->eval s frame_opcode_fetch=Some(ValWord op) ->
mapped s ->frame_record ev ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->startup_stack s ev rec ->
evaluate(frame_dispatch_call,s)=(None,t) ->
floored_live t bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo.
Proof.
intros Before After Live Static Fetch M Fr Low Sep Stack Run.
apply(floored_dispatch_call bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo
Before After s t op ev rec Fetch M Fr Low Sep);[|exact Run].
set(en:=dispatch_entry s op).
intros z r Exec Good.
pose proof(opcode_rollback_keys en z op fuel r M eq_refl Static Exec Good)as Keys.
unfold opcode_effect_check in Static;destruct(dispatch_route op dispatcher)as[[d[p|]]|]eqn:R in Static;try discriminate Static.
destruct(dispatch_route_sound _ _ _ R en eq_refl)as(_ & Same & _);rewrite Same in Exec.
assert(Flow:launch_flow r)by(destruct r as[[| | | |v|tag ex|evt]|];exact Good || contradiction).
destruct(stack_phrase_catalog_footprint p en z ev rec fuel r Static M Fr (startup_stack_data s en ev rec eq_refl Stack)Exec Flow)
as(S & K & W);split;[|exact S].
apply(floored_dispatch_words bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo
Before After en z p r (floored_live_frame s en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Live) Exec);
[|exact Keys|exact W].
intros key I;apply K;apply in_or_app;right;apply in_or_app;now left.
Qed.

Theorem floored_push_opcode {F}(s t:state 64 F)bs pl rows n bo arr tx floor log kbuf address builder msg fence first ev rec b lo:
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
floored_live s bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo ->
95<=b<=127 ->eval s frame_opcode_fetch=Some(ValWord(n2w b)) ->
mapped s ->frame_record ev ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->startup_stack s ev rec ->
evaluate(frame_dispatch_call,s)=(None,t) ->
floored_live t bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo.
Proof.
intros Before After Live Range Fetch M Fr Low Sep Stack Run.
pose proof Live as(prior & (rn & L & _ & _ & _ & _ & (hp & old & fresh & warm & H & Al & Max & _) & _) & _).
apply(floored_dispatch_call bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo
Before After s t _ ev rec Fetch M Fr Low Sep);[|exact Run].
set(en:=dispatch_entry s (n2w b)).
intros z r Exec Good.
destruct(push_dispatch_catalog b en z ev rec hp r Range eq_refl M Fr
(startup_stack_data s en ev rec eq_refl Stack) H Max Exec Good)as(S & Keys & Words).
split;[|exact S].
pose proof(push_byte_route b Range)as Leaf.
unfold routed_leaf in Leaf;destruct(dispatch_route _ _)as[[d[p|]]|]eqn:R;try discriminate Leaf;injection Leaf as ->.
destruct(dispatch_route_sound _ _ _ R en eq_refl)as(_ & Same & _).
assert(J:forall key,List.In key rollback_counter_keys ->FLOOKUP(globals z)key=FLOOKUP(globals s)key).
{ intros key In;pose proof((proj1(forallb_forall _ _))push_rollback_keys_checked key In)as Q.
rewrite Same in Exec;refine(full_globals_sound key (preserves_key key 8)(preserves_key_sound key 8)
(Qz710.push_leaf b) _ en z r (proj1 M) Exec).
cbn[Qz710.push_leaf call_global_check];rewrite Q;reflexivity. }
apply(floored_live_heap s z hp hp bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo Live);
[|apply J;cbn;tauto|apply J;cbn;tauto|apply J;cbn;tauto|exact Before|exact After].
destruct(evaluate_invariants _ _ _ _ Exec)as(Dom & _ & Byte & _).
constructor;[exact H|unfold heap_ptr_at;rewrite Keys by(cbn;tauto);exact H|exact Al|exact(conj(N.le_refl _)Max)|
apply Keys;cbn;tauto|apply Keys;cbn;tauto|exact Dom|exact Byte|exact Words].
Qed.
End Qz1974.

Module Qz1975.
Import Qz45b.
Import Qz90 Qz125 Qz46.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import Qz1911 Qz18a4 Qz1912 Qz1bf Qz1c5 Qze5 Qz17 Qzef9 Qz13e8 Qz18f9 Qz18fa Qz13fd Qz13ff Qz18fd Qz4b Qz162 Qzde9 Qz1a3 Qz31f Qzd6b Qzdb Qz50.
Import Qz1916 Qz191a Qz1d Qz7e Qz2ff Qzf0b Qz18a9 Qzd6c Qz13e7.
Open Scope N_scope.
Import Qz191b Qz13e9 Qzed6 Qzdff Qzed7 Qz46 Qz45f Qz51.
Import RegisteredStackPhrase Qzc Qz10 Qzef8 Qz2df Qzf25 Qz4eb Qz1bf Qz1c1 Qz482.
Import Qz2f5.
Import Ast.
Import Qz5 Qz3.
Import Qz2d9.
Local Opaque evaluate guest_table dispatcher guestAst.
Import Qz1727 Qz17b6 Qzd57 Qz260 Qzdff Qzed8 Qzd62 Qze5f.
Import Qz191f Qzedd Qz2a5 Qz461 Qz1c1 Qz251 Qzdb Qz1 Qz19d.
Import Qz1950 Qz13f9 Qz710 ProtectedGlobal.
Import Qz1951 Qz1955 Qz1953 Qz1733 Qz1952 Qz1954 Qz454 Qz455 Qz1732 Qzf43 Qz1c6 Qzf Qz1c2 Qz2a3 Qz1c5 Qz126.
Import panLang.
Import Qz1d Qz3 Qz5 Qz17 Qz2b2 Qzdb Qz9e0 Qz9df Qz9e1 Qzd8a Qz322 Qz2a3 Qz7e Qz19d Qz1a3 Qz9d3 Qz1c6 Qz2c4 Qzc Qz10 Qzf Qz4ab Qz2e4 Qzd8c Qz94f Qz50 Qz2a0 Qz8c Qz1a2 Qz1.
Import Qzd6b.
Import Qzf00 Qz1bf Qzedd Qzed6 Qze5 Qz46 Qz2ff Qz45a Qz1c2 Qz1c5 Qz457 Qz3c Qzf01 Qz51 Qz90 Qzed7.
Import Qzef9 Qz13e8 Qz18f9 Qz18fa Qz4b Qz162 Qzdff.
Import Qz13fd Qz13ff Qz18fd Qz1402.
Import Qzedc Qz7f Qz13fb Qz18fe Qz1901 Qz1902.
Import Qz190e.
Import Qz1910 Qz190f Qz190c Qzf2b Qzf08 Qzf37 Qz2cd.
Import finite_map alist.
Import extra.
Import Qz5 Qz3 Qz7e Qz19d Qz1.
Import Qz315.
Import Qz3e.
Import Qz316.
Import asm.
Import Qz324 Qz1ad.
Import Qz325 Qz319.
Import Qz326 Qz1d.
Import Qz346 Qz347 Qz348.
Import Qz349 Qz31f Qz323.
Import Qz34b Qz2e Qzdb.
Import Qz34c Qz196 Qz1a2.
Import Qz34d Qz7f.
Import Qz2f4.
Import Qz1c1 Qz34e Qz1c5 Qz1c2 Qz251 Qz1c6 Qz451 Qz431 Qz1a3.
Import Qz10 Qz1c4 Qz452 Qz50 Qz1bf Qzc Qz2c9 Qz51.
Import Qz453.
Import Qz2b7 Qz19e Qz454 Qz44e Qz31c Qz352 Qz2f5 Qz8c.
Import Qz44c Qz1b Qz60 Qz159 Qz455 Qz3c Qz2c3.
Import Qz1971 Qz1973 Qz25f Qzf01 Qz1911 Qz456.
Import Qz1970 Qz1972 Qz1954.

Section DriverRollbackReturn.
Context {F:Type}(bs pl rows n bo arr tx floor log kbuf address:word 64)(builder:Qzd62.builder_region)(msg fence first:word 64).
Let P:=fun x:state 64 F=>rollback_live x bs pl rows n bo arr tx floor log kbuf address builder msg fence first.
Hypothesis Tx:88<=w2n tx.
Hypothesis Ord:w2n tx+72<=w2n address.
Hypothesis Low:88<=w2n log.
Hypothesis Regs:message_table_regions bs pl rows n bo arr tx log builder fence first log journal_bytes.
Hypothesis Before:w2n bs+80<=w2n log.
Hypothesis After:w2n log+journal_bytes<=w2n tx.

(* The driver return: the rollback invariant at the returned state, or a live epilogue whose root finish reaches the returned frame. *)


End DriverRollbackReturn.
End Qz1975.

Module FlooredDriverReturn.
Import Qz45b.
Import Qz90 Qz125 Qz46.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import Qz1911 Qz18a4 Qz1912 Qz1bf Qz1c5 Qze5 Qz17 Qzef9 Qz13e8 Qz18f9 Qz18fa Qz13fd Qz13ff Qz18fd Qz4b Qz162 Qzde9 Qz1a3 Qz31f Qzd6b Qzdb Qz50.
Import Qz1916 Qz191a Qz1d Qz7e Qz2ff Qzf0b Qz18a9 Qzd6c Qz13e7.
Open Scope N_scope.
Import Qz191b Qz13e9 Qzed6 Qzdff Qzed7 Qz46 Qz45f Qz51.
Import RegisteredStackPhrase Qzc Qz10 Qzef8 Qz2df Qzf25 Qz4eb Qz1bf Qz1c1 Qz482.
Import Qz2f5.
Import Ast.
Import Qz5 Qz3.
Import Qz2d9.
Local Opaque evaluate guest_table dispatcher guestAst.
Import Qz1727 Qz17b6 Qzd57 Qz260 Qzdff Qzed8 Qzd62 Qze5f.
Import Qz191f Qzedd Qz2a5 Qz461 Qz1c1 Qz251 Qzdb Qz1 Qz19d.
Import Qz1950 Qz13f9 Qz710 ProtectedGlobal.
Import Qz1951 Qz1955 Qz1953 Qz1733 Qz1952 Qz1954 Qz454 Qz455 Qz1732 Qzf43 Qz1c6 Qzf Qz1c2 Qz2a3 Qz1c5 Qz126.
Import panLang.
Import Qz1d Qz3 Qz5 Qz17 Qz2b2 Qzdb Qz9e0 Qz9df Qz9e1 Qzd8a Qz322 Qz2a3 Qz7e Qz19d Qz1a3 Qz9d3 Qz1c6 Qz2c4 Qzc Qz10 Qzf Qz4ab Qz2e4 Qzd8c Qz94f Qz50 Qz2a0 Qz8c Qz1a2 Qz1.
Import Qzd6b.
Import Qzf00 Qz1bf Qzedd Qzed6 Qze5 Qz46 Qz2ff Qz45a Qz1c2 Qz1c5 Qz457 Qz3c Qzf01 Qz51 Qz90 Qzed7.
Import Qzef9 Qz13e8 Qz18f9 Qz18fa Qz4b Qz162 Qzdff.
Import Qz13fd Qz13ff Qz18fd Qz1402.
Import Qzedc Qz7f Qz13fb Qz18fe Qz1901 Qz1902.
Import Qz190e.
Import Qz1910 Qz190f Qz190c Qzf2b Qzf08 Qzf37 Qz2cd.
Import finite_map alist.
Import extra.
Import Qz5 Qz3 Qz7e Qz19d Qz1.
Import Qz315.
Import Qz3e.
Import Qz316.
Import asm.
Import Qz324 Qz1ad.
Import Qz325 Qz319.
Import Qz326 Qz1d.
Import Qz346 Qz347 Qz348.
Import Qz349 Qz31f Qz323.
Import Qz34b Qz2e Qzdb.
Import Qz34c Qz196 Qz1a2.
Import Qz34d Qz7f.

Import Qz1c1 Qz34e Qz1c5 Qz1c2 Qz251 Qz1c6 Qz451 Qz431 Qz1a3.
Import Qz10 Qz1c4 Qz452 Qz50 Qz1bf Qzc Qz2c9 Qz51.
Import Qz453.
Import Qz19e Qz454 Qz44e Qz31c Qz352 Qz2f5 Qz8c.
Import Qz44c Qz1b Qz60 Qz159 Qz455 Qz3c Qz2c3.
Import Qz1971 Qz1973 Qz25f Qzf01 Qz1911 Qz456.
Import Qz1970 Qz1972 Qz1954.
Import Qz1950 Qz1951 Qz191e Qz1920.
Import Qz1242 Qz1647 Qz5dc Qz43b Qz2f4 Qz78e Qzc77 Qz40a Qz1677 Qz3a5 Qz2b7.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import panSem.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import Qz3 Qz5 Qz1 Qz2bf Qz2a5 Qz2b8 Qz90 Qz9df Qzd89 Qz39b Qz101b Qze5.
Import Qz46 Qzdb Qzd8a Qzd8d Qz251 Qz2a3 Qz1bf Qz1c5 Qz7e Qz50 Qzdef Qzd6b.
Import Qzd77 Qzde9 Qz17 Qz2f5 ProtectedGlobal Qz162 Qz4b Qz1a3 Qze5f Qzed2 Qz2df Qz2b2.
Import Qz2d9 Qzc Qz10 Qz7f Qz1a8 Qz4fa Qz45b Qzed3 Qz4f4 Qz4eb.
Import Qzed4 Qzed6 Qzdff Qz1a2 Qz461 Qz31f Qzdf8 Qzdfe Qz2ff Qz106 Qze2 Qz19d.
Import Qzed7 Qzed8 Qz45f Qz51 Qzede Qzedf Qzedb Qzedd Qz464 Qzef5 Qzef4 PlacedSites.
Import Qzfc4 Qzfc5 Qzfc6 Qz4f8 Qzf21 Qz4ac Qz64 Qz152 Qz2e4 Qzfd0 RunInvCont Qzfc7.
Import Qz944 Qzfc9 SiteEm Qzfbb Qzfba Qzfa6 Qzfac Qzf95 Qzfb8.
Import Qzfb9 Qzf9e Qzfcc Qzfd1 Qzfd2 Qzfce Qz441 Qz440 Qz444 Qzee9 Qz942 Qzfd3.
Import Qz943 HandlerFam3 Qzfd4 CoreSites2 Qzfa0 Qzfc0 Qzee1 Qzee5 Qzee4 Qz941 CoreSites3.
Import Qz100a Qz1a4 Qza4 Qz1be Qz100b Qz5f Qz63 Qz2f9 Qz100c Qz93e Qz4bf Qz100d.
Import Qzfb2 Qzfb1 Qz11f Qzfa8 Qz1a6 Qzf9c Qze4 Qzf9b Qz100e Qz1016 Qz1017 Qz1018.
Import Qz101a Qz3fe Qz3fc Qz3fa Qz7 Qzfbc Qz1015 Qz49 Qz2a0 Qz101c Qz8d9 Qz123d.
Import Qz123e Qz123f Qz1240 Qz1241 Qz1037 Qz5f5 Qz14b3 Qz5d9 Qz5da Qz316 Qz1d Qz5db.
Import Qz31a Qz5dd Qz1673 Qz166d Qz166e Qz1671 Qze75 Qz4d1 Qz1006 Qz1674 Qz6ba.
Import Qz975 Qz6ca Qz972 Qz973 Qz79b Qz123 Qzfd7 Qz29d Qz9dc Qzfd8.
Import Qzd0e Qzfda Qzfdb Qz977 Qz6c5 Qz159 Qz9de Qzd0f Qz5fa Qz436.
Import Qz46b Qz22 Qz31c Qz320 Qz99a Qz97e Qz431 Qz442 Qz6c0 Qz2f0 Qz400 Qz655.
Import Qz654 Qz5f7 Qz5ed Qz4b8 Qz4cb Qz5f8 Qz631 Qz3a4 Qz9e3 Qzd13 Qz5f9.
Import Qzfdd Qz60f Qz5d6 Qz4c1 Qz63b Qz630 Qz9b3 Qz632 Qz349 Qz5f2.
Import Qz633 Qz659 Qz3ac Qz46c Qz46a Qzd6c Qz638 Qz954 Qz6b8 Qz5f3 Qz634 Qz652.
Import Qzfed Qzfec Qzfee Qz19e Qz8c Qz5d2 Qz6a2 Qzd10 Qzaea Qzfd9.
Import Qzfeb Qzfde Qz196 Qzd7 Qza8 Qz126 Qz131 Qz197 Qz48 Qz3e Qz150 Qz3c3.
Import Qz198 Qz2b9 Qz4ab Qz4ad Qz2cb Qz352 Qz93f Qz9b0 Qzee0 Qz940 Qzee6.
Import Qzee7 Qz6d1 Qz43e Qz2f6 Qzeea Qzeeb Qzeee Qzeef Qz2b4 Qzfa3 Qzd91 Qz2a8.
Import Qz337 Qzfa4 Qzfcd Qzfef Qzff5 Qzff6 LowCells Qzff7 Qzff8 Qzffb Qzffc Qzdc8.
Import Qz843 Qzffd Qzffe Qzfff Qz4d6 Qz1000 Qz1004 Qz437 Qz4da.
Import Qz4d9 Qz1675 Qz1676 Qz1001 Qz1003 Qzd86 Qz4d5 Qz1002 Qz1672 Qz1670 Qz996.
Import Qzcda Qzd63 Qzd6a Qzd64 Qzd62 Qz9ec Qz1502 Qz684 Qzc2c Qz1569 Qz9ff Qza12.
Import Qz1568 Qz1134 Qz9b7 Qz1521 Qz14f3 Qz14d5 Qzced Qz99b Qz6b7 Qzcef Qz147d Qzd56.
Import Qz1567 Qz1557 Qzae9 Qz1471 Qz1566 Qz154e Qz1543 Qz1545 Qz14e9 Qz14e7 Qz14be Qz151c.
Import Qz14f2 Qzde3 Qz993 Qzde5 Qzcfa Qz146f Qz1544 Qze63 Qzd66 Qz67b Qzd82 Qz889.
Import Qz6b5 Qz6b0 Qzc30 Qzea7 Qzf31 Qz1560 Qz9fd Qz183 Qz66d Qz159b Qza15 Qzb33.
Import Qzb34 Qzb1e Qz191 Qz5f6 Qz99c Qz516 Qz9b4 Qz9bf Qz9c8 Qz4be Qz19b Qz43a.
Import Qz9cc Qz6af Qz6b1 Qz9b5 Qz9c3 Qz681 Qz9c4 Qz9e6 Qz9e5 Qz9ed Qz9e4.
Import Qz9e2 Qz792 Qza00 Qz384 Qz9a8 Qz194 Qza01 Qza09 Qza0a Qza0b Qza14 Qza02.
Import Qzb18 Qzb19 Qzb35 Qzb1a Qzb36 Qzb37 Qzb51 Qzb93 Qzbd0 Qzb52 Qzb90 Qzb8f.
Import Qz7fa Qzbd1 Qzbd4 Qzc6d Qzc76 Qzc78 Qzca2 Qzca3 Qzc98 Qzc6c Qzca4 Qzcaa.
Import Qzca8 Qzcab Qz5ea Qzcce Qzccf Qzc9a Qzc86 Qzc83 Qz248 Qz2c8 Qz511 Qzcd0.
Import Qz1c7 Qzcd3 Qzcd2 Qzcd6 Qzcdb Qzcdc Qzd24 Qzd25 Qzd26 Qzd27 Qzd28 Qzd4a.
Import Qzd48 Qzd46 Qzd4b Qzd5c Qzd5d Qzce4 Qzce6 Qzce5 Qzc2f Qzd5e Qzd5f Qzd54.
Import Qzd57 Qzc2d Qzd60 Qz5c4 Qz9f7 Qz66e Qz9fc Qzd65 Qzd75 Qz6b3 Qzde6 Qz43d.
Import Qz319 Qz1ad Qzd0d Qzd19 Qzd18 Qzde7 Qzea5 Qz891 Qzea6 Qz60 Qz159c Qz156a.
Import Qz159d Qze61.
Import Qz1688.
Import panProps.
Import words alignment.
Import Qzff1 Qz167b Qz167e Qz167d Qz1689 Qz168a.
Import Qz168b Qz167f Qz1243 Qz168d Qz1690 Qz168e Qz1691.
Import Qzc97 Qz1694 Qz1680 Qz1681 Qz1682 Qz1683.
Import Qzeed Qz1679 Qz1678 Qz167a Qz4b7 Qz1684 Qz71 Qz72 Qzeba Qz62f Qz167c.
Import Qz94 Qz4a Qz356 Qz357 Qz3c Qz95 Qz105 Qz77 Qz358 Qz359.
Import Qz38b Qz7a Qz30f Qz303 Qz78 Qz304 Qz1d9 Qz7b Qz387 Qz249 Qze6.
Import Qz3b6 Qz37f Qz386 Qz4d Qz61 Qz2 Qz3b7 Qz4c Qz3b8 Qz3b9.
Import Qz1b Qz31 Qz29f Qz3bb Qz3ae Qz33d Qzca Qz3bc Qz75 Qz3bd Qz3bf.
Import Qz3be Qz3c0 Qz3c1 Qz3c2 Qz3c4 Qz3c5 Qz3c6 Qz3c7 Qz3c8 Qz37e Qz3c9 Qz3cc.
Import Qz9a Qz3ce Qz3cd Qz3cf Qz3d0 Qz342 Qz33c Qz3d1 Qz42a Qz42d Qz42e.
Import Qz42f Qz430 Qz3f7 Qz427 Qz435 Qz434 Qz432 Qz317 Qz318 Qz346 Qz327 Qz323.
Import Qz2f7 Qz443 Qz447 Qz43c Qz1c6 Qz611 Qz5ef Qz612 Qz62e Qz448.
Import Qzef1 Qz474 Qz354 Qzff0 Qzdf2 Qzff3 Qzff4 Qz1685 Qz1686 Qz9d3 Qz1005 Qz1687.
Import Qz44e Qz322 Qz34e Qz34f Qz469 Qz2c9 Qz195 Qz4d0 Qz4ba Qz2cd Qz4d2.
Import Qza6 Qz4d4 Qz4bb Qz2c7 Qz199 Qz70 Qz399 Qz3a8 Qz3a7 Qz4db Qz4dc Qz9ba.
Import Qz9be Qz9c0 Qz9bc Qz9b6 Qz9c1 Qz743 Qz315 Qz65a Qz321 Qzd87 Qzdcf.
Import Qz1695 Qz169b.
Import Qz168f Qzb30 Qzb2d Qz1692 Qz1693 Qz1698 Qz169a Qz1699 Qz4 Qz1697 Qz1244.
Import Qz5eb Qz1ce Qz8 Qz3af Qz401.
Import Qz169d Qz169c.
Import Parameters SourceSemantics.
Import option.
Import Qz13a6 Qz1245 Qz1246 Qz1247 Qzcb4 Qzcb2 Qz2fd Qzcb5 Qzcb0 Qzcb1 Qz1a0 Qz19f.
Import Qz1c8 Qz3b2 Qz40 Qz3f Qzcad Qz52 Qz13 Qzcb3 Qz0 Qz32 Qz91 Qz7c.
Import Qz2fe Qz4e8 Qzcae Qzcaf Qz35 Qz36.
Import Qz12f8 Qza20 Qza21 Qz9cc Qz5ea Qz1244 Qz99a Qz5eb Qz169c Qz169e.
Import Qz890 Qz15d Qz63a Qz63c Qz63d Qz650 Qz651 Qz64b Qz5c5 Qz161.
Import Qz186 Qz17c Qz653 Qz525 Qz5e0 Qz5c6 Qz562 Qz656 Qz657 Qz5d0 Qz658 Qz52c.
Import Qz5ce Qz65e Qz65d Qz65f Qz664 Qz665 Qz67d Qz67a Qz67e.
Import Qz15c Qz67f Qz157 Qz538 Qz15a Qz53e Qz577 Qz59c Qz560 Qz54c Qz598 Qz535.
Import Qz680 Qz69c Qz69a Qz68e Qz696 Qz69d Qz5d1 Qz685 Qz69e Qz682 Qz6ae.
Import Qz6ad Qz6b2 Qz6b4 Qz9c9 Qz9ca Qz9cb Qz9b2 Qz9cd Qza1f.
Import Qz169f Qz16a1 Qzca8.
Import Qzca7 Qzcea Qzce9 Qz16a0.
Import Qz16ac Qz16ab.
Import Qz16aa Qz31b Qz31d Qz31e Qz45 Qz16a8 LinRel Qz16a7 Qz16a2 Qz16a3 Qz16a4 LinDom.
Import Qz385 Qzd0 Qz16a9.
Import Qz16ad Qz16b1 Qz16c4 Qz16c3 Qz1698.
Import ZArith.
Import Qz124f Qz13a5 Qz16ae Qz16af Qz16b0 Qz16b5 Qz16b4 Qz16b9 Qz16bb Qz1250 Qz16b3 Qz16b7.
Import Qz945 Qz50b Qz5e5 Qz976 Qz16bf Qz16be RmdEffect ShaEffect.
Import Qz16c5.
Import Qz16d9 Qzccb Qz169c Qz169f Qz16a1 Qzca8 Qz1680.
Import Qz3ff Qz16c6 Qz16c9 Qzbe7 Qzca5 Qz16cb Qz5e2 Qz16cd Qz1012 Qz16ce Qzfdc.
Import Qz10b9 Qz16cf Qz16d0 Qz16d3 Qzcb7 Qzccc Qz16d4 Qz16d5 Qzcca Qz16d6 Qz16d7.
Import Qz16d8 Qzcb6 Qz13ac Qz13a9 Qz13aa Qz13ab Qz13a8 Qzcbe Qz16da.
Import Qz16db Qz16dc Qz16dd Qz16de Qz16df Qz16e0 Qz16e1 Qz16e3 Qz16e4 Qz16e5.
Import Qz1245 Qz1242 Qz1240 Qz1018 Qz93e Qz100d Qz101c Qzff5.
Import Qz186 Qz184 Qz9f8 Qz15e Qz181 Qz17c Qz162 Qz183 Qz17f Qz170 Qz157 Qz15c Qzdb.
Import Qz5f7 Qz5ed Qz2a5 Qz2f4 Qz2b8 Qz942.
Import Classical.

Import Qz7e Qz31f Qz1 Qzdd6 Qz4b Qz63 Qz7 Qz93 Qz17e Qz196 Qz1686 Qz100e Qz16db Qz101c Qz93e Qz45.

Import Qz400 Qz401 Qz3fc Qz3fa Qz436.
Import Qz16f4 Qz1a8 Qz1a6 Qz1016 Qz1015 Qz7f Qz1a4 Qz464.
Import Qz16ef Qz16ee Qz6b5.
Import Qz1704 Qz16ff Qz16f5 Qzf0a Qz843 Qze5 Qz941 Qz2f4 Qz3a5 Qz16f2 Qz5 Qzdfe Qz6b7 Qzd57.
Import Qz1705 Qz170d Qzf1d Qz170e Qz170f Qz16f3 Qz8c Qzefc Qzf80 Qzf11 Qza4 Qz16ea Qzf16.
Import Qz1710 Qz16f8 Qz16f7 Qz16f6 Qz16e4 Qz1247 Qz16e9 Qzd62 Qzded.
Import Qz1711 Qz15f3 Qz15f2 Qz100d Qz3c Qz465 Qz161c Qz161a Qz1621 Qz2ff Qz161f Qz1614.
Import Qz16f0 Qz50.
Import Qz9fd Qzd6b Qzd68 Qzd64 Qzd63 Qzdea.
Import Qzf0b Qzefa Qze1d.
Import Qz1714.
Import Qz15d4 Qz684 Qz6ae Qzd6c.
Import Qzddf Qz15fb Qz15fc Qz1605 Qzd59 Qz99a Qz2f5 Qz15b9 Qz1604 Qz15c4 Qz17 Qz2a0 Qz15db.
Import Qz1717.
Import Qzf78 Qzf7a Qz1227 Qzf76.
Import Qz1719.

Import Qzc30 Qz183 Qze55 Qze58.
Import Qz171d.
Import Qz1718 Qz15fe Qze20.


Import Qz1721 Qz171f Qzd66.
Import Qz1722.
Import Qz1723 Qz171c Qz161d.
Import Qz1612 Qz1623.
Import Qz1728.
Import Qz171a Qz171e Qz679.
Import Qz172a Qzdd9 Qz164f.
Import Qz172b Qz172d Qz1418 Qz51.
Import Qz1720 Qzdee Qze15 Qzdeb Qz39b.
Import Qz172e.
Import Qz6b1 Qz6b0 Qz681 Qz889 Qz6b2.
Import Qz1730 Qz1715 Qz1716 Qz1713 Qz11fa.
Import Qz1684 Qz16f1 Qz1712 Qz260.
Import Qz1729 Qz1727 Qz1725 Qz172f Qz1735 Qz1734 Qz1626 Qz1622 Qz1639 Qz1640 Qz15e6 Qz455.
Import Qz1732 Qz1731 Qz1724 Qz171b Qz1615 Qz15f0 Qz1618 Qz15f1 Qz1617 Qz67b Qzdd7 Qz46 Qzde9.
Import Qz1733.
Import Qz191f Qz17b6 Qz191d.
Import Qz191e Qz1920 Qz1974 Qz1975 Qz1972.

Section FlooredDriverReturn.
Context {F:Type}(bs pl rows n bo arr tx floor log kbuf address:word 64)(builder:Qzd62.builder_region)(msg fence first:word 64)(lo:N).
Let P:=fun x:state 64 F=>floored_live x bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo.
Hypothesis Tx:88<=w2n tx.
Hypothesis Ord:w2n tx+72<=w2n address.
Hypothesis Low:88<=w2n log.
Hypothesis Regs:message_table_regions bs pl rows n bo arr tx log builder fence first log journal_bytes.
Hypothesis Before:w2n bs+80<=w2n log.
Hypothesis After:w2n log+journal_bytes<=w2n tx.

(* The finish step for the floored invariant, with the completed child arm as a premise. *)
Theorem floored_finish_step root(start a b:state 64 F):
mapped start ->reached root start frame_finish_select a ->has_word a(strlit "done")(n2w 1) ->
evaluate(frame_finish_select,a)=(None,b) ->P a ->
(forall ep fin,evaluate(epilogue_call,a)=(None,ep) ->reached frame_finish_select a child_arm ep ->
P ep ->evaluate(child_arm,ep)=(None,fin) ->P fin) ->
(exists ep,mapped ep /\P ep /\evaluate(root_finish,ep)=(None,b)) \/P b.
Proof.
intros Ms Site Done Run Live Child.
pose proof(path_mapped _ _ _ _ Ms Site)as M.
destruct(finish_branches_root a b Done Run)as(ep & _ & Epi & Br).
pose proof(epilogue_floored a ep bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo M Live Tx Ord Low Regs Before After Epi)as L.
destruct Br as[(Stop & RootRun)|(_ & ArmSite & Arm)];[left;exists ep;exact(conj(mapped_preserved _ _ _ _ Epi M)(conj L RootRun))|right;exact(Child ep b Epi ArmSite L Arm)].
Qed.

(* The floored rollback invariant across the whole driver; the non-priced dispatches and the completed child arm stay as explicit residuals. *)
Theorem floored_driver_return(s t:state 64 F)rv lower:mapped s ->P s ->
(forall a b,reached driver s frame_dispatch_call a ->evaluate(frame_dispatch_call,a)=(None,b) ->
~rollback_priced_dispatch a ->P a ->P b) ->
(forall a ep fin,reached driver s frame_finish_select a ->has_word a(strlit "done")(n2w 1) ->evaluate(epilogue_call,a)=(None,ep) ->
reached frame_finish_select a child_arm ep ->P ep ->evaluate(child_arm,ep)=(None,fin) ->P fin) ->
evaluate(driver,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->
P t \/exists ep fin,mapped ep /\P ep /\evaluate(root_finish,ep)=(None,fin) /\state_frame t=state_frame fin.
Proof.
intros M Head Other Child Run Limit.
set(G:=fun y:state 64 F=>P y \/exists ep fin,mapped ep /\P ep /\evaluate(root_finish,ep)=(None,fin) /\state_frame y=state_frame fin).
assert(Lf:forall x y:state 64 F,state_frame y=state_frame x ->P x ->P y)
by(intros x y E;exact(floored_live_frame x y _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ E)).
assert(Gf:forall x y:state 64 F,state_frame y=state_frame x ->G x ->G y).
{ intros x y E [Px|(ep & fin & Me & Pe & Rr & Fr)];[left;exact(Lf x y E Px)|right;exists ep,fin;split;[exact Me|split;[exact Pe|split;[exact Rr|rewrite E;exact Fr]]]]. }
apply(driver_continuing_invariant P G s t rv lower Lf Gf Head(or_introl Head));[|exact Run|exact Limit].
intros x y j At Iter Work Time Bef.
destruct(iteration_launch_results driver s x y(path_code _ _ (proj1 M) _ _ At)At Iter)as[(mid & fin & Site & _ & Done & Frame & End & ->)|(pc & out & Site & Body & ->)].
- destruct(floored_finish_step driver s mid fin M Site Done End(Lf _ _ Frame Bef)(fun ep fin'=>Child mid ep fin' Site Done))
as[(ep & Me & Pe & Rr)|Pf].
+ split;[right;exists ep,fin;split;[exact Me|split;[exact Pe|split;[exact Rr|reflexivity]]]|].
intro On;destruct(frame_loop_enter _ On)as(w & Guard & Pos & _).
pose proof(leave_word x fin(strlit "done")(strlit "go")(n2w 0) ltac:(discriminate)(root_finish_clears_go ep fin Rr))as Go.
cbn[frame_guard eval]in Guard;rewrite Go in Guard;injection Guard as <-;contradiction Pos;reflexivity.
+ split;[left;eapply(Lf fin);[reflexivity|exact Pf]|intros _;eapply(Lf fin);[reflexivity|exact Pf]].
- set(a:=frame_call_state(before_selection x)pc)in *.
pose proof(Lf x a eq_refl Bef)as La.
assert(Next:P out).
{ destruct(classic(rollback_priced_dispatch a))as[Priced|Miss];[|exact(Other a out Site Body Miss La)].
destruct Priced as(op & ev & rec & Fetch & Fr & Small & EndR & Stack & [(fuel & Check)|Range]).
+ exact(floored_stack_opcode a out bs pl rows n bo arr tx floor log kbuf address builder msg fence first ev rec op fuel lo
Before After La Check Fetch (path_mapped _ _ _ _ M Site) Fr Small EndR Stack Body).
+ rewrite <-(n2w_w2n op)in Fetch.
exact(floored_push_opcode a out bs pl rows n bo arr tx floor log kbuf address builder msg fence first ev rec (w2n op) lo
Before After La Range Fetch (path_mapped _ _ _ _ M Site) Fr Small EndR Stack Body). }
split;[left;eapply(Lf out);[reflexivity|exact Next]|intros _;eapply(Lf out);[reflexivity|exact Next]].
Qed.
End FlooredDriverReturn.
End FlooredDriverReturn.

Module Qz1977.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import panSem.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import panProps.
Import finite_map alist.
Import extra.
Import words alignment.
Import Parameters SourceSemantics.
Import option.
Import Classical.
Open Scope N_scope.
Import Qz51 Qz50 Qz3 Qz5 Qz9f7 Qzc31 Qz9fd Qz183 Qz67b Qz46 Qz2f5 Qz2f4 Qz1247 Qz12c7 Qz2ef Qzed0 Qz2df Qzd8c Qz2da Qz2ed Qz2d9 Qz4ab Qz2b2 Qzd8e Qzf66 Qz17 Qz2ff Qz8c Qz25b Qz22 Qz322 Qz2a3 Qze5 Qzdb Qz162 Qz1d Qz7e Qz1a3.
Import Qz174b Qz17cb Qz1733 Qzde9 Qzebd Qzd6c Qz4b Qzd57.
Local Opaque guest_table guestAst evaluate.
(* P5 head seed: the quiet system frame_start keeps the journal globals and the block/transaction pointers,
   so the rollback invariant at a launch carries to the first driver head. *)
Definition start_key_check(key:mlstring):bool:=
forallb(Qz2f5.entry_ok key exc_allow)(functions guestAst) &&Qz2f5.keeps_key key exc_allow exception_fn.
Example start_key_checks:start_key_check journal_key=true /\start_key_check(strlit "journal")=true /\
start_key_check(strlit "journal_cap")=true /\start_key_check(strlit "bs")=true /\start_key_check(strlit "ts")=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem quiet_frame_start_key {F}(s t:state 64 F) child rec ret key:
mapped s ->empty_word s ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord child) ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->
scratchStart<=w2n rec ->w2n rec+104<=w2n child ->handler_frame_cells child ->quiet_system_message s child ->start_key_check key=true ->
evaluate(function_body guestFn_frame_start,s)=(Some(panSem.Return ret),t) ->
FLOOKUP(globals t)key=FLOOKUP(globals s)key.
Proof.
intros M Empty Ev Cur Rs Ord Cells Q Ck Run.
unfold start_key_check in Ck;apply andb_true_iff in Ck as[Cl Ck].
destruct(frame_start_path _ _ _(proj1 M)Run)as(en & z & before & last & Entry & C & Path & Tail & End).
assert(Before:FLOOKUP(globals before)key=FLOOKUP(globals s)key /\FLOOKUP(globals before)(strlit "cur_cont")=Some(ValWord rec)).
{ destruct Path as[(v & Body & Eq)|(v & handler & Body & Err & Eq & Hcode & Catch)].
- pose proof(eq_trans Eq(quiet_prologue_data s en z child(Some(panSem.Return v))M Ev Q Entry ltac:(discriminate)Body))as D.
rewrite(f_equal snd D:globals before=globals s);split;[reflexivity|exact Cur].
- destruct(caught_handler_body handler before v Hcode Err Catch)as(err & ls & u & rv & _ & Loc & Hand & Res).
set(st:=set_locals ls(dec_clock handler))in Hand.
assert(Hst:state_frame st=state_frame z)by exact Eq.
assert(Men:mapped en)by(change(mapped(state_frame en));rewrite Entry;exact M).
assert(Mst:mapped st)by(change(mapped(state_frame st));rewrite Hst;exact(mapped_preserved _ _ _ _ Body Men)).
pose proof(quiet_prologue_data s en z child(Some(panSem.Exception(strlit "EvmErr")v))M Ev Q Entry ltac:(discriminate)Body)as Same.
pose proof(eq_trans(f_equal(@memory_globals F)Hst)Same)as Data.
assert(Gst:globals st=globals s)by exact(f_equal snd Data).
pose proof(f_equal(@memory_globals F)Res)as R.
assert(KG:forall k,Qz2f5.keeps_key k exc_allow exception_fn=true ->forallb(Qz2f5.entry_ok k exc_allow)(functions guestAst)=true ->
FLOOKUP(globals before)k=FLOOKUP(globals s)k).
{ intros k Ck0 Cl0;pose proof(run_keeps_key _ _ Cl0(_,st)(proj1 Mst)Ck0 _ _ Hand)as Kc;cbn[snd]in Kc.
rewrite(f_equal snd R:globals before=globals u),Kc;change(FLOOKUP(globals st)k=FLOOKUP(globals s)k);rewrite Gst;reflexivity. }
split;[exact(KG _ Ck Cl)|].
pose proof exc_cur_cont as Ck2;apply andb_true_iff in Ck2 as[Cl2 Ck2];rewrite(KG _ Ck2 Cl2);exact Cur. }
destruct Before as(Kb & Cb).
destruct(startup_tail_writes before last rec ret Cb Tail)as(Gl & _).
rewrite(f_equal snd End:globals t=globals last),Gl;exact Kb.
Qed.
Theorem launch_start_key {F}(x y:state 64 F) child rec key:
mapped x ->FLOOKUP(globals x)(strlit "ev")=Some(ValWord child) ->FLOOKUP(globals x)(strlit "cur_cont")=Some(ValWord rec) ->
scratchStart<=w2n rec ->w2n rec+104<=w2n child ->handler_frame_cells child ->empty_word x ->quiet_system_message x child ->
start_key_check key=true ->evaluate(start_call,x)=(None,y) ->FLOOKUP(globals y)key=FLOOKUP(globals x)key.
Proof.
intros Mx Ev Cur Rs Ord Cells Empty Q Ck Call.
destruct(ordinary_call_exit _ _ _ _ _ Call Logic.I)as(vs & p & ls & sh & ret & z & [= <-] & L & Body & _ & Ey).
rewrite(proj1 Mx),frame_start_lookup in L;injection L as <- <- <-.
set(en:=set_locals FEMPTY(dec_clock x))in *.
assert(Men:mapped en)by exact Mx.
assert(Same:memory_globals y=memory_globals z)by(rewrite Ey;reflexivity).
rewrite(f_equal snd Same:globals y=globals z).
exact(quiet_frame_start_key en z child rec ret key Men Empty Ev Cur Rs Ord Cells Q Ck Body).
Qed.
End Qz1977.

Module Qz1978.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qz154e Qz1560 Qzde3 Qz993 Qzd6a Qzd82 Qz6b5 Qz6b0 Qzd63 Qzd62 Qz9ec Qz50 Qz8c Qz17 Qz1d Qz5 Qz3 Qz7e Qz19d Qzdb Qzd66 Qzd64 Qz1 Qz66d.
Import Qz1566 Qz1926 Qz192d Qz192e Qz192f Qz1930 Qz1931 Qz1932 Qz1933.
Import Qz9f7 Qz9fd Qz162 Qz680 Qzd77 Qze5 Qz16df Qz4b Qzc30 Qz889.
Import Qz1937 Qz194b Qz1935 Qz194a Qz1936 Qz1760 Qz194e Qz194c Qz1733 Qz161 Qz183 Qzd57 Qzebd Qz46 Qz67b Qzd6b.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import asm.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import panSem.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import panProps.
Import finite_map alist.
Import extra.
Import words alignment.
Import Parameters SourceSemantics.
Import option.
Import Classical.
Import Qz51 Qz50 Qz3 Qz5 Qz9f7 Qzc31 Qz9fd Qz183 Qz67b Qz46 Qz2f5 Qz2f4 Qz1247 Qz12c7 Qz2ef Qzed0 Qz2df Qzd8c Qz2da Qz2ed Qz2d9 Qz4ab Qz2b2 Qzd8e Qzf66 Qz17 Qz2ff Qz8c Qz25b Qz22 Qz322 Qz2a3 Qze5 Qzdb Qz162 Qz1d Qz7e Qz1a3.
Import Qz174b Qz17cb Qz1733 Qzde9 Qzebd Qzd6c Qz4b Qzd57.
Local Opaque guest_table guestAst evaluate.
Import Qz194c Qz1730 Qz1715 Qz1640 Qz11fa Qzd68 Qz260 Qz1622 Qzebd.
Import Qz194d Qz160f Qze1d Qz1618 Qz15e6 Qz1614 Qz1612.
Import Qz174b Qz13b2 Qz869 Qz865.
Import Qzc31 Qz12c7 Qz2ef Qzed0 Qzd8c Qz2da Qz2ed Qzd8e Qzf66 Qz25b.
Import Qz1242 Qz1647 Qz5dc Qz43b Qz2f4 Qz78e Qzc77 Qz40a Qz1677 Qz3a5 Qz2b7.
Import Qz3 Qz5 Qz1 Qz2bf Qz2a5 Qz2b8 Qz90 Qz9df Qzd89 Qz39b Qz101b Qze5.
Import Qz46 Qzdb Qzd8a Qzd8d Qz251 Qz2a3 Qz1bf Qz1c5 Qz7e Qz50 Qzdef Qzd6b.
Import Qzd77 Qzde9 Qz17 Qz2f5 ProtectedGlobal Qz162 Qz4b Qz1a3 Qze5f Qzed2 Qz2df Qz2b2.
Import Qz2d9 Qzc Qz10 Qz7f Qz1a8 Qz4fa Qz45b Qzed3 Qz4f4 Qz4eb.
Import Qzed4 Qzed6 Qzdff Qz1a2 Qz461 Qz31f Qzdf8 Qzdfe Qz2ff Qz106 Qze2 Qz19d.
Import Qzed7 Qzed8 Qz45f Qz51 Qzede Qzedf Qzedb Qzedd Qz464 Qzef5 Qzef4 PlacedSites.
Import Qzfc4 Qzfc5 Qzfc6 Qz4f8 Qzf21 Qz4ac Qz64 Qz152 Qz2e4 Qzfd0 RunInvCont Qzfc7.
Import Qz944 Qzfc9 SiteEm Qzfbb Qzfba Qzfa6 Qzfac Qzf95 Qzfb8.
Import Qzfb9 Qzf9e Qzfcc Qzfd1 Qzfd2 Qzfce Qz441 Qz440 Qz444 Qzee9 Qz942 Qzfd3.
Import Qz943 HandlerFam3 Qzfd4 CoreSites2 Qzfa0 Qzfc0 Qzee1 Qzee5 Qzee4 Qz941 CoreSites3.
Import Qz100a Qz1a4 Qza4 Qz1be Qz100b Qz5f Qz63 Qz2f9 Qz100c Qz93e Qz4bf Qz100d.
Import Qzfb2 Qzfb1 Qz11f Qzfa8 Qz1a6 Qzf9c Qze4 Qzf9b Qz100e Qz1016 Qz1017 Qz1018.
Import Qz101a Qz3fe Qz3fc Qz3fa Qz7 Qzfbc Qz1015 Qz49 Qz2a0 Qz101c Qz8d9 Qz123d.
Import Qz123e Qz123f Qz1240 Qz1241 Qz1037 Qz5f5 Qz14b3 Qz5d9 Qz5da Qz316 Qz1d Qz5db.
Import Qz31a Qz5dd Qz1673 Qz166d Qz166e Qz1671 Qze75 Qz4d1 Qz1006 Qz1674 Qz6ba.
Import Qz975 Qz6ca Qz972 Qz973 Qz79b Qz123 Qzfd7 Qz29d Qz9dc Qzfd8.
Import Qzd0e Qzfda Qzfdb Qz977 Qz6c5 Qz159 Qz9de Qzd0f Qz5fa Qz436.
Import Qz46b Qz22 Qz31c Qz320 Qz97e Qz431 Qz442 Qz6c0 Qz2f0 Qz400 Qz655.
Import Qz654 Qz5f7 Qz5ed Qz4b8 Qz4cb Qz5f8 Qz631 Qz3a4 Qz9e3 Qzd13 Qz5f9.
Import Qzfdd Qz60f Qz5d6 Qz4c1 Qz63b Qz630 Qz9b3 Qz632 Qz349 Qz5f2.
Import Qz633 Qz659 Qz3ac Qz46c Qz46a Qzd6c Qz638 Qz954 Qz6b8 Qz5f3 Qz634 Qz652.
Import Qzfed Qzfec Qzfee Qz19e Qz8c Qz5d2 Qz6a2 Qzd10 Qzaea Qzfd9.
Import Qzfeb Qzfde Qz196 Qzd7 Qza8 Qz126 Qz131 Qz197 Qz48 Qz3e Qz150 Qz3c3.
Import Qz198 Qz2b9 Qz4ab Qz4ad Qz2cb Qz352 Qz93f Qz9b0 Qzee0 Qz940 Qzee6.
Import Qzee7 Qz6d1 Qz43e Qz2f6 Qzeea Qzeeb Qzeee Qzeef Qz2b4 Qzfa3 Qzd91 Qz2a8.
Import Qz337 Qzfa4 Qzfcd Qzfef Qzff5 Qzff6 LowCells Qzff7 Qzff8 Qzffb Qzffc Qzdc8.
Import Qz843 Qzffd Qzffe Qzfff Qz4d6 Qz1000 Qz1004 Qz437 Qz4da.
Import Qz4d9 Qz1675 Qz1676 Qz1001 Qz1003 Qzd86 Qz4d5 Qz1002 Qz1672 Qz1670 Qz996.
Import Qzcda Qzd63 Qzd6a Qzd64 Qzd62 Qz9ec Qz1502 Qz684 Qzc2c Qz1569 Qz9ff Qza12.
Import Qz1568 Qz1134 Qz9b7 Qz1521 Qz14f3 Qz14d5 Qzced Qz99b Qz6b7 Qzcef Qz147d Qzd56.
Import Qz1567 Qz1557 Qzae9 Qz1471 Qz1566 Qz154e Qz1543 Qz1545 Qz14e9 Qz14e7 Qz14be Qz151c.
Import Qz14f2 Qzde3 Qz993 Qzde5 Qzcfa Qz146f Qz1544 Qze63 Qzd66 Qz67b Qzd82 Qz889.
Import Qz6b5 Qz6b0 Qzc30 Qzea7 Qzf31 Qz1560 Qz9fd Qz183 Qz66d Qz159b Qza15 Qzb33.
Import Qzb34 Qzb1e Qz191 Qz5f6 Qz99c Qz516 Qz9b4 Qz9bf Qz9c8 Qz4be Qz19b Qz43a.
Import Qz6af Qz6b1 Qz9b5 Qz9c3 Qz681 Qz9c4 Qz9e6 Qz9e5 Qz9ed Qz9e4.
Import Qz9e2 Qz792 Qza00 Qz384 Qz9a8 Qz194 Qza01 Qza09 Qza0a Qza0b Qza14 Qza02.
Import Qzb18 Qzb19 Qzb35 Qzb1a Qzb36 Qzb37 Qzb51 Qzb93 Qzbd0 Qzb52 Qzb90 Qzb8f.
Import Qz7fa Qzbd1 Qzbd4 Qzc6d Qzc76 Qzc78 Qzca2 Qzca3 Qzc98 Qzc6c Qzca4 Qzcaa.
Import Qzcab Qzcce Qzccf Qzc9a Qzc86 Qzc83 Qz248 Qz2c8 Qz511 Qzcd0.
Import Qz1c7 Qzcd3 Qzcd2 Qzcd6 Qzcdb Qzcdc Qzd24 Qzd25 Qzd26 Qzd27 Qzd28 Qzd4a.
Import Qzd48 Qzd46 Qzd4b Qzd5c Qzd5d Qzce4 Qzce6 Qzce5 Qzc2f Qzd5e Qzd5f Qzd54.
Import Qzd57 Qzc2d Qzd60 Qz5c4 Qz9f7 Qz66e Qz9fc Qzd65 Qzd75 Qz6b3 Qzde6 Qz43d.
Import Qz319 Qz1ad Qzd0d Qzd19 Qzd18 Qzde7 Qzea5 Qz891 Qzea6 Qz60 Qz159c Qz156a.
Import Qz159d Qze61.
Import Qz1688.
Import Qzff1 Qz167b Qz167e Qz167d Qz1689 Qz168a.
Import Qz168b Qz167f Qz1243 Qz168d Qz1690 Qz168e Qz1691.
Import Qzc97 Qz1694 Qz1680 Qz1681 Qz1682 Qz1683.
Import Qzeed Qz1679 Qz1678 Qz167a Qz4b7 Qz1684 Qz71 Qz72 Qzeba Qz62f Qz167c.
Import Qz94 Qz4a Qz356 Qz357 Qz3c Qz95 Qz105 Qz77 Qz358 Qz359.
Import Qz38b Qz7a Qz30f Qz303 Qz78 Qz304 Qz1d9 Qz7b Qz387 Qz249 Qze6.
Import Qz3b6 Qz37f Qz386 Qz4d Qz61 Qz2 Qz3b7 Qz4c Qz3b8 Qz3b9.
Import Qz1b Qz31 Qz29f Qz3bb Qz3ae Qz33d Qzca Qz3bc Qz75 Qz3bd Qz3bf.
Import Qz3be Qz3c0 Qz3c1 Qz3c2 Qz3c4 Qz3c5 Qz3c6 Qz3c7 Qz3c8 Qz37e Qz3c9 Qz3cc.
Import Qz9a Qz3ce Qz3cd Qz3cf Qz3d0 Qz342 Qz33c Qz3d1 Qz42a Qz42d Qz42e.
Import Qz42f Qz430 Qz3f7 Qz427 Qz435 Qz434 Qz432 Qz317 Qz318 Qz346 Qz327 Qz323.
Import Qz2f7 Qz443 Qz447 Qz43c Qz1c6 Qz611 Qz5ef Qz612 Qz62e Qz448.
Import Qzef1 Qz474 Qz354 Qzff0 Qzdf2 Qzff3 Qzff4 Qz1685 Qz1686 Qz9d3 Qz1005 Qz1687.
Import Qz44e Qz322 Qz34e Qz34f Qz469 Qz2c9 Qz195 Qz4d0 Qz4ba Qz2cd Qz4d2.
Import Qza6 Qz4d4 Qz4bb Qz2c7 Qz199 Qz70 Qz399 Qz3a8 Qz3a7 Qz4db Qz4dc Qz9ba.
Import Qz9be Qz9c0 Qz9bc Qz9b6 Qz9c1 Qz743 Qz315 Qz65a Qz321 Qzd87 Qzdcf.
Import Qz1695 Qz169b.
Import Qz168f Qzb30 Qzb2d Qz1692 Qz1693 Qz169a Qz1699 Qz4 Qz1697.
Import Qz1ce Qz8 Qz3af Qz401.
Import Qz169d.
Import Qz13a6 Qz1245 Qz1246 Qz1247 Qzcb4 Qzcb2 Qz2fd Qzcb5 Qzcb0 Qzcb1 Qz1a0 Qz19f.
Import Qz1c8 Qz3b2 Qz40 Qz3f Qzcad Qz52 Qz13 Qzcb3 Qz0 Qz32 Qz91 Qz7c.
Import Qz2fe Qz4e8 Qzcae Qzcaf Qz35 Qz36.
Import Qz12f8 Qza20 Qza21 Qz9cc Qz5ea Qz1244 Qz99a Qz5eb Qz169c Qz169e.
Import Qz890 Qz15d Qz63a Qz63c Qz63d Qz650 Qz651 Qz64b Qz5c5 Qz161.
Import Qz186 Qz17c Qz653 Qz525 Qz5e0 Qz5c6 Qz562 Qz656 Qz657 Qz5d0 Qz658 Qz52c.
Import Qz5ce Qz65e Qz65d Qz65f Qz664 Qz665 Qz67d Qz67a Qz67e.
Import Qz15c Qz67f Qz157 Qz538 Qz15a Qz53e Qz577 Qz59c Qz560 Qz54c Qz598 Qz535.
Import Qz680 Qz69c Qz69a Qz68e Qz696 Qz69d Qz5d1 Qz685 Qz69e Qz682 Qz6ae.
Import Qz6ad Qz6b2 Qz6b4 Qz9c9 Qz9ca Qz9cb Qz9b2 Qz9cd Qza1f.
Import Qz169f Qz16a1 Qzca8.
Import Qzca7 Qzcea Qzce9 Qz16a0.
Import Qz16ac Qz16ab.
Import Qz16aa Qz31b Qz31d Qz31e Qz45 Qz16a8 LinRel Qz16a7 Qz16a2 Qz16a3 Qz16a4 LinDom.
Import Qz385 Qzd0 Qz16a9.
Import Qz16ad Qz16b1 Qz16c4 Qz16c3 Qz1698.
Import ZArith.
Import Qz124f Qz13a5 Qz16ae Qz16af Qz16b0 Qz16b5 Qz16b4 Qz16b9 Qz16bb Qz1250 Qz16b3 Qz16b7.
Import Qz945 Qz50b Qz5e5 Qz976 Qz16bf Qz16be RmdEffect ShaEffect.
Import Qz16c5.
Import Qz16d9 Qzccb Qz169c Qz169f Qz16a1 Qzca8 Qz1680.
Import Qz3ff Qz16c6 Qz16c9 Qzbe7 Qzca5 Qz16cb Qz5e2 Qz16cd Qz1012 Qz16ce Qzfdc.
Import Qz10b9 Qz16cf Qz16d0 Qz16d3 Qzcb7 Qzccc Qz16d4 Qz16d5 Qzcca Qz16d6 Qz16d7.
Import Qz16d8 Qzcb6 Qz13ac Qz13a9 Qz13aa Qz13ab Qz13a8 Qzcbe Qz16da.
Import Qz16dc Qz16dd Qz16de Qz16df Qz16e0 Qz16e1 Qz16e3 Qz16e5.
Import Qz1245 Qz1242 Qz1240 Qz1018 Qzff5.
Import Qz186 Qz184 Qz9f8 Qz15e Qz181 Qz17c Qz162 Qz17f Qz170 Qz157 Qz15c Qzdb.
Import Qz5f7 Qz5ed Qz2a5 Qz2b8 Qz942.

Import Qz7e Qz31f Qz1 Qzdd6 Qz4b Qz63 Qz7 Qz93 Qz17e Qz196 Qz1686 Qz100e Qz16db Qz101c Qz93e Qz45.

Import Qz400 Qz401 Qz3fc Qz3fa Qz436.
Import Qz16f4 Qz1a8 Qz1a6 Qz1016 Qz1015 Qz7f Qz1a4 Qz464.
Import Qz16ef Qz16ee Qz6b5.
Import Qz1704 Qz16ff Qz16f5 Qzf0a Qz843 Qze5 Qz941 Qz2f4 Qz3a5 Qz16f2 Qz5 Qzdfe Qz6b7 Qzd57.
Import Qz1705 Qz170d Qzf1d Qz170e Qz170f Qz16f3 Qz8c Qzefc Qzf80 Qzf11 Qza4 Qz16ea Qzf16.
Import Qz1710 Qz16f8 Qz16f7 Qz16f6 Qz16e4 Qz1247 Qz16e9 Qzd62 Qzded.
Import Qz1711 Qz15f3 Qz15f2 Qz100d Qz3c Qz1626 Qz465 Qz161c Qz161a Qz1621 Qz2ff Qz161f Qz1614.
Import Qz16f0 Qz50.
Import Qz9fd Qzd6b Qzd68 Qzd64 Qzd63.
Import Qzf0b Qzefa Qze1d.
Import Qz1714.
Import Qz15d4 Qz684 Qz6ae Qzd6c.
Import Qzddf Qz15fb Qz15fc Qz1605 Qzd59 Qz99a Qz2f5 Qz15b9 Qz1604 Qz15c4 Qz17 Qz2a0 Qz15db.
Import Qz1717.
Import Qzf78 Qzf7a Qz1227 Qzf76.
Import Qz1719.
Import Qz171b.
Import Qzc30 Qz183 Qze55 Qze58.
Import Qz171d.
Import Qz1718 Qz15fe Qze20.


Import Qz1721 Qz171f Qzd66.
Import Qz1722.
Import Qz1723 Qz171c Qz161d.
Import Qz1612 Qz1623.
Import Qz1727 Qz1728.
Import Qz171a Qz171e Qz679.
Import Qzdd9 Qz164f.
Import Qz172b Qz172d Qz1418 Qz51.
Import Qz1720 Qzdee Qze15 Qzdeb Qz39b.
Import Qz172e Qz1729 Qz1725 Qz1724 Qz15e6.
Import Qz6b1 Qz6b0 Qz681 Qz889 Qz6b2.
Import Qz1730 Qz1715 Qz1716 Qz1713.
Import Qz172f Qz1640 Qz1622 Qz1639 Qz1684 Qz16f1 Qz1712 Qz260.
Import Qz177c Qz177b Qz1731 Qz1733 Qz172a Qz1615 Qz15f0 Qz1618 Qz15f1 Qz1617 Qz67b Qzdd7 Qz46 Qzde9 Qz11fa Qzdea.
Import Qz177d Qz177f Qz17bf Qz17c0 Qz17c2 Qzc31.
Import Qz194f Qz1977 Qz194e Qz17cb Qz174b Qz194c.

(* seed_rollback_live keeping the rollback_live_w witness with no registered storage tables. *)
Lemma seed_rollback_live_w {F}(x:state 64 F) bs pl rows count bo arr tx floor log kbuf address builder msg fence first:
active_message_tables x bs pl rows count bo arr tx log builder msg fence first ->sourceBase<=w2n bs ->w2n floor<=w2n first ->
launch_rollback_seed x tx log address ->
exists hp old fresh warm,rollback_live_w x bs pl rows count bo arr tx floor log kbuf address builder msg fence first(n2w 0)[][]hp old fresh warm.
Proof.
intros G Sb Fl((Z & J & C) & AF & LF & _ & Slot & Leaf & Roots).
exact(rollback_empty_message_entry x bs pl rows count bo arr tx floor log kbuf address builder msg fence first G Sb Fl ltac:(lia) Z J C Slot Leaf
(fun off Io=>match Roots off Io with ex_intro _ p(conj Gp(conj Rp _))=>ex_intro _ p(conj Gp Rp) end)).
Qed.

(* The launch rollback seed carried across the quiet start call to the first driver head. *)
Lemma launch_seed_head {F}(x y head:state 64 F) child rec tx log address:
mapped x ->FLOOKUP(globals x)(strlit "ev")=Some(ValWord child) ->FLOOKUP(globals x)(strlit "cur_cont")=Some(ValWord rec) ->
scratchStart<=w2n rec ->w2n rec+104<=w2n child ->handler_frame_cells child ->empty_word x ->quiet_system_message x child ->
evaluate(start_call,x)=(None,y) ->state_frame head=state_frame y ->
launch_rollback_seed x tx log address ->launch_rollback_seed head tx log address.
Proof.
intros Mx Ev Cur Rs Ord Cells Empty Q Call Fr Seed.
destruct start_key_checks as(Cj & Cl & Cc & _ & _).
pose proof(launch_start_low x y child rec Mx Ev Cur Rs Ord Cells Empty(or_introl Q)Call)as(Lm & _ & _ & Dom & _).
assert(Sy:launch_rollback_seed y tx log address).
{ apply(seed_low x y tx log address Seed);[|exact Dom|exact Lm].
intros key Ik;cbn[List.In]in Ik;destruct Ik as[<-|[<-|[<-|[]]]].
- exact(launch_start_key x y child rec _ Mx Ev Cur Rs Ord Cells Empty Q Cj Call).
- exact(launch_start_key x y child rec _ Mx Ev Cur Rs Ord Cells Empty Q Cl Call).
- exact(launch_start_key x y child rec _ Mx Ev Cur Rs Ord Cells Empty Q Cc Call). }
apply(seed_low y head tx log address Sy).
- intros key _;exact(f_equal(fun g=>FLOOKUP g key)(f_equal (@globals 64 F) Fr)).
- exact(f_equal (@memaddrs 64 F) Fr).
- intros a _;exact(f_equal(fun m=>m a)(f_equal (@memory 64 F) Fr)).
Qed.
End Qz1978.

Module Qz1979.
Import Qz454.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1d Qz3 Qz5 Qz17 Qze5 Qz46 Qz2b2 Qzdb Qz9e0 Qz9df Qz9e1 Qzd8a Qz322 Qz2a3 Qz7e Qz19d Qz1a3 Qz9d3 Qz1c6 Qz1c5 Qz2c4 Qzc Qz10 Qzf Qz4ab Qz2e4 Qzd8c Qz94f Qz50 Qz2a0 Qz8c Qz1a2 Qz1.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qzd6b.
Import Qzf00 Qz1bf Qzedd Qzed6 Qze5 Qz46 Qz2ff Qz45a Qz1c2 Qz1c5 Qz457 Qz3c Qzf01 Qz51 Qz90 Qzed7.
Import Parameters.
Import Qzef9 Qz13e8 Qz18f9 Qz18fa Qz4b Qz162 Qzdff.
Import Qz13fd Qz13ff Qz18fd Qz1402.
Import Qz1911.
Import Qz191e Qz194f FlooredDriverReturn Qz1974 Qz1971 Qz25f Qz455 Qz456 Qzd57 Qz191d Qz1978 Qz194c Qzd77 Qze9c Qzd62.
Section BeaconLive.
Context {F:Type}(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Definition beacon_live(x:state 64 F):=floored_live x bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo.
Definition beacon_returned(x:state 64 F):=beacon_live x \/
exists ep fin,mapped ep /\beacon_live ep /\evaluate(root_finish,ep)=(None,fin) /\state_frame x=state_frame fin.

Lemma beacon_live_frame(x y:state 64 F):state_frame y=state_frame x ->beacon_live x ->beacon_live y.
Proof. exact(floored_live_frame x y _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _). Qed.
Lemma beacon_returned_frame(x y:state 64 F):state_frame y=state_frame x ->beacon_returned x ->beacon_returned y.
Proof.
intros E [L|(ep & fin & M & P & Run & Same)];[left;exact(beacon_live_frame x y E L)|].
right;exists ep,fin;exact(conj M(conj P(conj Run(eq_trans E Same)))).
Qed.
Lemma beacon_live_init(head:state 64 F) owns:
message_tables_owning head bs tx msg fence first owns ->
(forall b len,message_table_regions bs pl rows n bo arr tx log builder fence first b len ->owns b len) ->
sourceBase<=w2n bs ->launch_rollback_seed head tx log address ->beacon_live head.
Proof.
intros T Cover Low Seed.
pose proof(narrow_message_tables head bs tx msg fence first owns _ Cover T)as Tables.
destruct(seed_rollback_live_w head bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first Tables Low (N.le_refl _) Seed)
as(hp & os & fs & ws & J & Cap & Dir & Targets & Layout & Owners & Ext & Reg).
exists nil;split;[|apply pointer_floor_nil].
exists(n2w 0),nil;split;[exact J|split;[exact Cap|split;[exact Dir|split;[exact Targets|split;[exists hp,os,fs,ws;exact Layout|exact(conj Owners(conj Ext Reg))]]]]].
Qed.
Hypothesis Low:sourceBase<=w2n bs.
Hypothesis Before:w2n bs+80<=w2n log.
Hypothesis After:w2n log+journal_bytes<=w2n tx.
Hypothesis Addr:w2n tx+72<=w2n address.
Lemma beacon_live_dispatch(a out:state 64 F):
mapped a ->evaluate(frame_dispatch_call,a)=(None,out) ->beacon_live a ->
(~rollback_priced_dispatch a ->beacon_live out) ->beacon_live out.
Proof.
intros M Body La Other.
destruct(classic(rollback_priced_dispatch a))as[Priced|Miss];[|exact(Other Miss)].
destruct Priced as(op & ev & rec & Fetch & Fr & Small & EndR & Stack & [(fuel & Check)|Range]).
- exact(floored_stack_opcode a out bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first ev rec op fuel lo
Before After La Check Fetch M Fr Small EndR Stack Body).
- rewrite <-(n2w_w2n op)in Fetch.
exact(floored_push_opcode a out bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first ev rec (w2n op) lo
Before After La Range Fetch M Fr Small EndR Stack Body).
Qed.


End BeaconLive.
End Qz1979.

Module Qz197a.
Import Qz45b.
Import Qz90 Qz125 Qz46.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import Qz1911 Qz18a4 Qz1912 Qz1bf Qz1c5 Qze5 Qz17 Qzef9 Qz13e8 Qz18f9 Qz18fa Qz13fd Qz13ff Qz18fd Qz4b Qz162 Qzde9 Qz1a3 Qz31f Qzd6b Qzdb Qz50.
Import Qz1916 Qz191a Qz1d Qz7e Qz2ff Qzf0b Qz18a9 Qzd6c Qz13e7.
Open Scope N_scope.
Import Qz191b Qz13e9 Qzed6 Qzdff Qzed7 Qz46 Qz45f Qz51.
Import RegisteredStackPhrase Qzc Qz10 Qzef8 Qz2df Qzf25 Qz4eb Qz1bf Qz1c1 Qz482.
Import Qz2f5.
Import Ast.
Import Qz5 Qz3.
Import Qz2d9.
Local Opaque evaluate guest_table dispatcher guestAst.
Import Qz1733 Qz1727 Qz17b6 Qzd57 Qz260 Qzdff Qzed8 Qzd62 Qze5f.
Import Qz191f Qzedd Qz2a5 Qz461 Qz1c1 Qz251 Qzdb Qz1 Qz19d.

Import Qz1925 Qz1979 Qz1920 Qz191e Qz1402 Qz1971.
Theorem beacon_priced_live {F}(s t:state 64 F)bs pl rows n bo arr tx log buf address msg fence first lo owns (op:word 8):
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
mapped s ->eval s frame_opcode_fetch=Some(ValWord(w2w op)) ->evaluate(frame_dispatch_call,s)=(None,t) ->
runtime_tables_owning s bs tx msg fence first owns ->driver_stack_placed s ->
beacon_live bs pl rows n bo arr tx log buf address msg fence first lo s ->
(~rollback_priced_dispatch s -> ~priced_stack_opcode op ->
beacon_live bs pl rows n bo arr tx log buf address msg fence first lo t) ->
beacon_live bs pl rows n bo arr tx log buf address msg fence first lo t.
Proof.
intros Before After M Fetch Call (hp & os & fs & ws & H & A & Max & _) (ev & rec & Fr & Small & Gap & Stack) Live Other.
apply(beacon_live_dispatch bs pl rows n bo arr tx log buf address msg fence first lo Before After s t M Call Live).
intro Miss;destruct(classic(priced_stack_opcode op))as[Price|No];[|exact(Other Miss No)].
assert(Check:counter_route(w2w op)=true).
{ destruct Price as[Static|[Range|Tail]].
- exfalso;apply Miss;exists(w2w op),ev,rec;exact(conj Fetch(conj Fr(conj Small(conj Gap(conj Stack(or_introl(ex_intro _ 3%nat Static))))))).
- exfalso;apply Miss;exists(w2w op),ev,rec;split;[exact Fetch|split;[exact Fr|split;[exact Small|split;[exact Gap|split;[exact Stack|]]]]].
right;change(95<=w2n(n2w(w2n op):word 64)<=127);rewrite w2n_n2w;rewrite N.mod_small by(change(dimword 64)with 18446744073709551616;lia);exact Range.
- change(counter_route(n2w(w2n op))=true);apply counter_route_tail.
destruct Tail as[Swap|[Data|[([|] & E)|([|] & E)]]];unfold jump_byte,extended_swap_byte in *;lia. }
destruct(priced_dispatch_footprint s t ev rec hp op (or_introl Price) Fetch M Fr Small Gap Stack H Max Call)as(_ & Keys & Words).
destruct(evaluate_invariants _ _ _ _ Call)as(D & _ & B & _).
pose proof(dispatch_counter_frame s t (w2w op) M Fetch Check Call)as J.
apply(floored_live_heap s t hp hp bs pl rows n bo arr tx first log(n2w 0)address (BuilderKeyBuffer buf) msg fence first lo Live);
[|apply J;cbn;tauto|apply J;cbn;tauto|apply J;cbn;tauto|exact Before|exact After].
constructor;[exact H|unfold heap_ptr_at;rewrite Keys by(cbn;tauto);exact H|exact A|exact(conj(N.le_refl _)Max)|
apply Keys;cbn;tauto|apply Keys;cbn;tauto|exact D|exact B|exact Words].
Qed.
End Qz197a.

Module Qz197b.
Import Qzd8a.
Import Qz45b.
Import Qz90 Qz125 Qz46.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import Qz1911 Qz18a4 Qz1912 Qz1bf Qz1c5 Qze5 Qz17 Qzef9 Qz13e8 Qz18f9 Qz18fa Qz13fd Qz13ff Qz18fd Qz4b Qz162 Qzde9 Qz1a3 Qz31f Qzd6b Qzdb Qz50.
Import Qz1916 Qz191a Qz1d Qz7e Qz2ff Qzf0b Qz18a9 Qzd6c Qz13e7.
Open Scope N_scope.
Import Qz191b Qz13e9 Qzed6 Qzdff Qzed7 Qz46 Qz45f Qz51.
Import RegisteredStackPhrase Qzc Qz10 Qzef8 Qz2df Qzf25 Qz4eb Qz1bf Qz1c1 Qz482.
Import Qz2f5.
Import Ast.
Import Qz5 Qz3.
Import Qz2d9.
Local Opaque evaluate guest_table dispatcher guestAst.
Import Qz1733 Qz1727 Qz17b6 Qzd57 Qz260 Qzdff Qzed8 Qzd62 Qze5f.
Import Qz191f Qzedd Qz2a5 Qz461 Qz1c1 Qz251 Qzdb Qz1 Qz19d.

Import Qz1925 Qz1979 Qz1920 Qz191e Qz1402 Qz1971.

Import Qz190e Qz190d Qz94d Qz13fb Qz1901 Qz1902 Qzedc Qz7f Qz197a.

(* A short operand prefix can only pop words or mask an address. *)
Lemma operand_counter_check f cost:
operand_binding_price f=Some cost ->
forallb(fun k=>preserves_key k 7 f)Qz1925.rollback_counter_keys=true.
Proof.
unfold operand_binding_price;destruct(bool_decide(f=strlit "stack_pop"))eqn:Pop.
- apply bool_decide_spec in Pop;subst;vm_compute;reflexivity.
- destruct(bool_decide(f=strlit "to_address_masked"))eqn:Mask;[apply bool_decide_spec in Mask;subst;vm_compute;reflexivity|discriminate].
Qed.

Theorem beacon_reject_live {F}(s t:state 64 F)bs pl rows n bo arr tx log buf address msg fence first lo owns (op:word 8):
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
mapped s ->eval s frame_opcode_fetch=Some(ValWord(w2w op)) ->evaluate(frame_dispatch_call,s)=(None,t) ->
runtime_tables_owning s bs tx msg fence first owns ->driver_stack_placed s ->
beacon_live bs pl rows n bo arr tx log buf address msg fence first lo s ->
(~rollback_priced_dispatch s -> ~priced_stack_at s op ->
beacon_live bs pl rows n bo arr tx log buf address msg fence first lo t) ->
beacon_live bs pl rows n bo arr tx log buf address msg fence first lo t.
Proof.
intros Before After M Fetch Call T Stack Live Other.
apply(beacon_priced_live s t bs pl rows n bo arr tx log buf address msg fence first lo owns op Before After M Fetch Call T Stack Live).
intros Miss No;destruct(classic(priced_stack_at s op))as[[Bad|Test]|Open];[contradiction| |exact(Other Miss Open)].
destruct Stack as(ev & rec & Fr & Low & Gap & St).
apply(floored_dispatch_call bs pl rows n bo arr tx first log(n2w 0)address (BuilderKeyBuffer buf) msg fence first lo
Before After s t (w2w op) ev rec Fetch M Fr Low Gap);[|exact Call].
intros z r Run Good.
destruct Test as[Check|(other & Active & Short)].
- assert(Same:state_frame z=state_frame s).
{ destruct Check as[(Pop & Zero)|(Byte & owner & message & flag & Static)].
- exact(rejecting_dispatch (dispatch_entry s(w2w op)) z (w2w op) r Pop eq_refl (proj1 M) Zero Run).
- exact(proj2(static_write_dispatch (w2n op)(dispatch_entry s(w2w op)) z owner message flag r Byte eq_refl (proj1 M) Static Run Good)). }
split;[exact(beacon_live_frame bs pl rows n bo arr tx log buf address msg fence first lo s z Same Live)|].
change(startup_stack(state_frame z)ev rec);now rewrite Same.
- unfold active_child in Active;rewrite(proj1 St)in Active;injection Active as <-.
set(en:=dispatch_entry s(w2w op))in *.
set(Q:=fun x:state 64 F=>swap_catalog_state s x ev rec /\
forall k,List.In k Qz1925.rollback_counter_keys ->FLOOKUP(globals x)k=FLOOKUP(globals s)k).
assert(Out:Q z).
{ refine(short_operand_dispatch ev rec Q (fun x H=>proj1(proj1 H)) _ _ en z (w2w op) r Short eq_refl M Fr
(conj(conj St(conj(fun _ _=>eq_refl)(fun _ _=>eq_refl)))(fun _ _=>eq_refl)) Run Good).
- intros x y E (C & K);split;[exact(swap_catalog_data s x y ev rec E C)|].
intros k In;rewrite(f_equal snd E:globals y=globals x);exact(K k In).
- intros site x f args cost Price Mx Frame Here p ls rt res y (C & K) Entry Body End;split.
+ exact(operand_catalog_invocation s site x ev rec f args cost Price Mx Frame Here p ls rt res y C Entry Body End).
+ intros k In;destruct Entry as(vs & _ & L & _);rewrite(proj1 Mx)in L.
exact(eq_trans(preserves_key_sound k 7 f(proj1(forallb_forall _ _)(operand_counter_check f cost Price)k In)
vs p ls rt L(set_locals ls(dec_clock x)) y res(proj1 Mx)Body)(K k In)). }
destruct Out as((Stack & Keys & Words) & Journal);split;[|exact Stack].
apply(floored_dispatch_words bs pl rows n bo arr tx first log(n2w 0)address (BuilderKeyBuffer buf) msg fence first lo
Before After en z dispatcher r (beacon_live_frame bs pl rows n bo arr tx log buf address msg fence first lo s en eq_refl Live) Run);
[|exact Journal|exact Words].
intros key I;apply Keys;apply in_or_app;right;apply in_or_app;now left.
Qed.
End Qz197b.

Module Qz197c.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1d Qz3 Qz5 Qz17 Qze5 Qz46 Qz2b2 Qzdb Qz9e0 Qz9df Qz9e1 Qzd8a Qz322 Qz2a3 Qz7e Qz19d Qz1a3 Qz9d3 Qz1c6 Qz1c5 Qz2c4 Qzc Qz10 Qzf Qz4ab Qz2e4 Qzd8c Qz94f Qz50 Qz2a0 Qz8c Qz1a2 Qz1.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qzd6b.
Import Qzf00 Qz1bf Qzedd Qzed6 Qze5 Qz46 Qz2ff Qz45a Qz1c2 Qz1c5 Qz457 Qz3c Qzf01 Qz51 Qz90 Qzed7.
Import Parameters.
Import Qzef9 Qz13e8 Qz18f9 Qz18fa Qz4b Qz162 Qzdff.
Import Qz13fd Qz13ff Qz18fd Qz1402.
Import Qz1911.
Import Qzf43.
Definition finish_origin {F}(s a b:state 64 F):=exists pre,
driver_prefix s pre /\enters_loop frame_guard pre=true /\state_frame a=state_frame(dec_clock pre) /\
clock b<=clock pre /\ clock a<=clock pre.

Theorem prefix_continuing_invariant {F}(Live Result:state 64 F->Prop)(s t:state 64 F)rv lower:
(forall x y:state 64 F,state_frame y=state_frame x ->Live x ->Live y) ->
(forall x y:state 64 F,state_frame y=state_frame x ->Result x ->Result y) ->
Live s ->Result s ->
(forall x y j,(exists pre,driver_prefix s pre /\enters_loop frame_guard pre=true /\x=dec_clock pre) ->reached driver s frame_iteration x ->evaluate(frame_iteration,x)=(None,y) ->
source_work statement_steps frame_iteration x=Some j ->lower<=clock y ->Live x ->
Result y /\(enters_loop frame_guard y=true ->Live y)) ->
evaluate(driver,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->Result t.
Proof.
intros Lf Rf L0 R0 Step Run Time;destruct(source_work_total statement_steps driver s)as(k & W).
destruct(run_frames_trace s t rv k Run W)as(fin & j & Trace & End & _);apply(Rf fin t End).
assert(Keep:forall u z n,frame_trace u z n ->driver_prefix s u ->reached driver s frame_loop u ->Result u ->(enters_loop frame_guard u=true ->Live u) ->Result z).
{ intros u z n Tr;induction Tr as[x Off|x y z j' rest On Iter Cost Tail IH];intros Prefix At Before More;[exact Before|].
destruct(frame_loop_enter x On)as(w & Guard & NZ & Cl).
pose proof(reached_child _ _ _ _ _ _ At (while_body_run _ _ _ w Guard NZ Cl))as Inside.
pose proof(inner_exit_after_outer _ _ _ _ Inside)as Clock;rewrite Run,Iter in Clock;cbn[snd]in Clock.
destruct(Step (dec_clock x)y j' (ex_intro _ x(conj Prefix(conj On eq_refl))) Inside Iter Cost ltac:(lia) (Lf x (dec_clock x) eq_refl (More On)))as(R & L).
apply IH;[exact(prefix_next _ _ _ Prefix On Iter)|eapply reached_child;[exact At|apply(while_next_run _ _ _ w None y Guard NZ Cl Iter (or_introl eq_refl))]|exact R|exact L]. }
apply(Keep _ _ _ Trace (prefix_entry s) (reaches_frame_loop s));[exact(Rf s (initial_frames s) eq_refl R0)|intros _;exact(Lf s (initial_frames s) eq_refl L0)].
Qed.

(* G survives every iteration. P tracks the running frame and R accepts
   either a running frame or the root epilogue's terminal state. *)
Theorem synchronized_driver_return {F}(s t:state 64 F)rv lower (G P R:state 64 F->Prop):
let L:=fun u=>(G u /\driver_stack_placed u) /\P u in
(forall x y,state_frame y=state_frame x ->P x ->P y) ->
(forall x y,state_frame y=state_frame x ->R x ->R y) ->(forall x,P x ->R x) ->
mapped s ->L s ->(forall x y,state_frame y=state_frame x ->G x ->G y) ->
(forall x,G x ->exists hp,heap_ptr_at x hp /\w2n hp<=w2n heap_limit) ->
(forall x y hp,reached driver s frame_dispatch_call x ->evaluate(frame_dispatch_call,x)=(None,y) ->heap_ptr_at x hp ->
(forall k,List.In k catalog_opcode_keys ->FLOOKUP(globals y)k=FLOOKUP(globals x)k) ->
(forall a,w2n a+8<=w2n hp ->memory y a=memory x a) ->G x ->G y) ->
(forall a b,reached driver s frame_finish_select a ->has_word a(strlit "done")(n2w 1) ->evaluate(frame_finish_select,a)=(None,b) ->
lower<=clock b ->finish_origin s a b ->L a ->(G b /\R b) /\(has_word b(strlit "go")(n2w 0) \/L b)) ->
(forall a b (op:word 8),reached driver s frame_dispatch_call a ->eval a frame_opcode_fetch=Some(ValWord(w2w op)) ->
~priced_stack_at a op ->evaluate(frame_dispatch_call,a)=(None,b) ->lower<=clock b ->L a ->L b) ->
(forall a b (op:word 8),reached driver s frame_dispatch_call a ->eval a frame_opcode_fetch=Some(ValWord(w2w op)) ->
priced_stack_at a op ->evaluate(frame_dispatch_call,a)=(None,b) ->lower<=clock b ->L a ->P b) ->
evaluate(driver,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->G t /\R t.
Proof.
intros L Pf Rf PR M Start Gf Heap Transfer Finish Other Priced Run Limit.
assert(EndFrame:forall x y,state_frame y=state_frame x ->G x /\R x ->G y /\R y)
by(intros x y E (A & B);exact(conj(Gf x y E A)(Rf x y E B))).
assert(Lf:forall x y:state 64 F,state_frame y=state_frame x ->L x ->L y).
{ intros x y E ((A & ev & rec & Fr & Low & Gap & Stack) & B);split;[|exact(Pf x y E B)];split;[exact(Gf x y E A)|exists ev,rec;split;[exact Fr|split;[exact Low|split;[exact Gap|change(startup_stack(state_frame y)ev rec);now rewrite E]]]]. }
apply(prefix_continuing_invariant L (fun x=>G x /\R x) s t rv lower Lf EndFrame Start (conj(proj1(proj1 Start))(PR s(proj2 Start))));[|exact Run|exact Limit].
intros x y j (pre & Prefix & On0 & ->) At Iter Work Time Before.
pose proof(evaluate_clock _ _ _ _ Iter)as ClockBound;change(clock y<=clock pre-1)in ClockBound.
destruct(iteration_launch_results driver s (dec_clock pre) y (path_code _ _ (proj1 M) _ _ At) At Iter)as[(mid & fin & Site & Select & Done & Frame & End & ->)|(pc & out & Site & Body & ->)].
- assert(MidClock:clock mid<=clock pre).
{ pose proof(evaluate_clock _ _ _ _ Select)as C;change(clock mid<=clock pre-1)in C;lia. }
destruct(Finish _ _ Site Done End Time (ex_intro _ pre(conj Prefix(conj On0(conj Frame (conj (N.le_trans _ _ _ ClockBound (N.le_sub_l _ _)) MidClock))))) (Lf _ _ Frame Before))as(Z & [Stop|Next]);split;try solve[eapply(EndFrame fin);[reflexivity|exact Z]].
+ intro On;destruct(frame_loop_enter _ On)as(w & Guard & Pos & _).
pose proof(leave_word (dec_clock pre) fin (strlit "done")(strlit "go")(n2w 0) ltac:(discriminate) Stop)as Go.
cbn[frame_guard eval]in Guard;rewrite Go in Guard;injection Guard as <-;contradiction Pos;reflexivity.
+ intros _;eapply(Lf fin);[reflexivity|exact Next].
- set(a:=frame_call_state(before_selection (dec_clock pre))pc)in *.
pose proof(Lf (dec_clock pre) a eq_refl Before)as La;destruct(frame_fetch_byte a out Body)as(op & Fetch).
assert(Next:L out).
{ destruct(classic(priced_stack_at a op))as[Test|No];[|exact(Other a out op Site Fetch No Body Time La)].
split;[|exact(Priced a out op Site Fetch Test Body Time La)]. destruct La as((Ga & ev & rec & Fr & Low & Gap & St) & _). destruct(Heap a Ga)as(hp & H & Max).
assert(Lift:startup_stack out ev rec /\(forall k,List.In k catalog_opcode_keys ->FLOOKUP(globals out)k=FLOOKUP(globals a)k) /\forall p,w2n p+8<=w2n hp ->memory out p=memory a p).
{ exact(priced_dispatch_footprint a out ev rec hp op Test Fetch (path_mapped _ _ _ _ M Site) Fr Low Gap St H Max Body). }
destruct Lift as(S & K & W);split;[exact(Transfer a out hp Site Body H K W Ga)|exists ev,rec;auto]. }
split;[eapply(EndFrame out);[reflexivity|exact(conj(proj1(proj1 Next))(PR out(proj2 Next)))]|intros _;eapply(Lf out);[reflexivity|exact Next]].
Qed.
End Qz197c.

Module Qz197d.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.

Import panSem panProps.
Import Ast.
Import Qz455 Qzf3f Qz456 Qz1c2 Qz44c Qz453 Qz454 Qz2c3 Qzf3a Qz7f Qz25f Qz1b Qz1c5 Qz1 Qzdb Qz155d Qzd77 Qzde9 Qzd6b Qzd62 Qz13e7 Qzeb7 Qz1551 Qz162 Qz2a5 ProtectedGlobal Qz2f5 Qz50 Qz5 Qz3 Qz7e Qz19d Qz17 Qz1d.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Lemma framed_root_finish_evaluation {F}(mid fin:state 64 F):
has_word mid(strlit "done")(n2w 1) ->
(forall ep,evaluate(Qz455.epilogue_call,mid)=(None,ep) ->state_frame ep=state_frame mid) ->
eval mid kind_test=Some(ValWord(n2w 1)) ->evaluate(frame_finish_select,mid)=(None,fin) ->
exists ep,state_frame ep=state_frame mid /\evaluate(root_finish,ep)=(None,fin).
Proof.
intros Done Preserve Kind Finish.
change(evaluate(If finish_condition finish_when_done panLang.Skip,mid)=(None,fin))in Finish.
rewrite evaluate_eqn in Finish;cbn[evaluate_body]in Finish.
assert(On:eval mid finish_condition=Some(ValWord(n2w 1))).
{ change(eval mid(Cmp asm.NotEqual(Var Local(strlit "done"))(Const(n2w 0)))=Some(ValWord(n2w 1))).
cbn[eval];rewrite Done;reflexivity. }
rewrite On in Finish;change(negb(bool_decide(n2w 1=n2w 0:>word 64)))with true in Finish;cbn iota in Finish;rewrite choose_child_shape in Finish.
destruct(seq_done _ _ _ _ Finish)as(z & Skip & Rest);rewrite evaluate_eqn in Skip;injection Skip as <-.
destruct(seq_done _ _ _ _ Rest)as(ep & Epi & Branch).
pose proof(Preserve ep Epi)as Same.
assert(Ke:eval ep kind_test=Some(ValWord(n2w 1)))
by(change(eval(state_frame ep)kind_test=Some(ValWord(n2w 1)));rewrite Same;exact Kind).
unfold choose_child in Branch;rewrite evaluate_eqn in Branch;cbn[evaluate_body]in Branch;rewrite Ke in Branch.
exists ep;exact(conj Same Branch).
Qed.
End Qz197d.

Module Qz197e.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qzde9 Qzde8 Qzd77 Qzd6b Qzeb7 Qz1557 Qzd6a Qzd62 Qz13e7 Qz1551 Qz17.
Open Scope N_scope.

Import Qz155d Qz1926 Qz192d Qz192e Qz192f Qz1930 Qz1931 Qz1932 Qz1933 Qz1938 Qz1939 Qz193a Qz193b Qz1940.

(* Pair (account + storage index) version of OwnedCatalogHeapFrame. *)

Theorem owned_catalog_heap_frame_before_pair {F}(s t:state 64 F) hp top bs pl rows n bo arr tx log buf cell directory floor
msg fence first ceiling owns:
(forall b len,message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->
mapped s ->message_tables_owning s bs tx msg fence first owns ->
withdrawal_catalog_before_pair s bs pl rows n bo arr tx log buf cell directory floor ceiling ->
table_heap_frame s t hp top ->
FLOOKUP(globals t)(strlit "bal_accounts")=FLOOKUP(globals s)(strlit "bal_accounts") ->
FLOOKUP(globals t)(builder_index_name false)=FLOOKUP(globals s)(builder_index_name false) ->
FLOOKUP(globals t)(builder_index_name true)=FLOOKUP(globals s)(builder_index_name true) ->
message_tables_owning t bs tx msg fence first owns /\
withdrawal_catalog_before_pair t bs pl rows n bo arr tx log buf cell directory floor ceiling.
Proof.
intros Cover M Tables Catalog [Old Top Align Span Bs Ts Dom Byte Keep] Accounts Index IndexS.
split.
- exact(owned_message_tables_frame s t bs tx msg fence first owns hp top Tables Old Top Align Span Bs Ts Dom Byte Keep).
- pose proof(message_group_block_rows s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first owns Cover Tables)as Group.
refine(proj2(active_catalog_older_frame_before_pair s t hp top bs pl rows n bo arr tx log buf cell directory floor
ceiling M Group Catalog Old Top Align Span Dom Byte (fun a _=>Keep a) _)).
intros k [<-|[<-|[<-|[<-|[<-|[]]]]]];assumption.
Qed.
End Qz197e.

Module Qz197f.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import Qz1560 Qzd6a Qz154e Qz1551 Qzd6b Qzd77 Qzded Qzeb7 Qz9fd Qzd60 Qz1444 Qzd66 Qzd64 Qzd63 Qz889 Qzc30 Qz6b5 Qz6b0 Qzd62 Qz9ec Qzdb Qz1 Qz5 Qz3 Qz7e Qz19d Qz17 Qz1d Qz162 Qz66d Qz67b.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import Qz1561 Qz1926 Qz192d Qz192e Qz192f Qz1930 Qz1931 Qz1932 Qz1933 Qz1938 Qz1939 Qz193a Qz193b Qz1940 Qz197e.

(* Pair (account + storage index) version of OwnedCatalogMessageRecordSet. *)

Theorem owned_catalog_message_record_set_before_pair {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell directory floor
msg fence first (owns:word 64->N->Prop) (block:bool) row tab key value ret ceiling:
let builder:=BuilderKeyBuffer buf in
let base:=message_table_regions bs pl rows n bo arr tx log builder fence first in
(forall b len,base b len ->owns b len) ->
message_tables_owning s bs tx msg fence first owns ->
withdrawal_catalog_before_pair s bs pl rows n bo arr tx log buf cell directory floor ceiling ->
w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(block_key_address bs)+52<=w2n tx ->
List.In row(if block then block_rows++[account_index_table] else tx_rows) ->
gas_cell s(if block then bs else tx)(record_offset row)=Word tab ->
mapped s ->has_word s(strlit "t")tab ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->
w2n key+record_key_size row<=dimword 64 ->
(forall a,query_words key(record_key_size row)a ->exists b len,owns b len /\contained_word b len a) ->
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
message_tables_owning t bs tx msg fence first owns /\
withdrawal_catalog_before_pair t bs pl rows n bo arr tx log buf cell directory floor ceiling /\
(forall b len a,owns b len ->contained_word b len a ->memory t a=memory s a).
Proof.
intros builder base Cover Warm Catalog Cell Buf Key Member Slot M T K V Fit Query Run.
pose proof(message_group_block_rows s bs pl rows n bo arr tx log builder msg fence first owns Cover Warm)as Active.
pose proof Warm as(hp & old & fresh & warm & Ptr & A & Hi & Bf & Tf & Mf & Top & Hf & B & X & Block & Tx & W & Group & ND & Bounds).
assert(Extent:forall h,heap_ptr_at s h ->forall b len,owns b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n h).
{ intros h P;unfold heap_ptr_at in Ptr,P;rewrite Ptr in P;injection P as <-;exact Bounds. }
set(regular:=plus_tx_record(withdrawal_block_regions bs pl rows n log bo arr builder tx)tx).
assert(Ready:instance_group s hp owns(old++fresh))
by(eapply same_table_members;[|exact Group];intros item I;apply in_or_app;now left).
assert(Apart:forall h os fs,heap_ptr_at s h ->List.Forall2(represents_block_row s bs)(block_rows++[account_index_table])os ->
List.Forall2(represents_block_row s tx)tx_rows fs ->instance_group s h regular(os++fs) ->
forall item,List.In item(os++fs) ->apart_from owns item).
{ intros h os fs P Bl Tr All item I.
destruct(record_groups_agree s hp h bs tx _ _ old fresh os fs owns regular Block Tx Ready Bl Tr All)as(<- & <-).
exact(proj2(proj1 Ready item I)). }
assert(Record:owns bs 80)by(apply Cover;left;left;left;auto).
assert(Trans:owns tx 72)by(apply Cover;left;right;auto).
assert(Message:owns fence(w2n first-w2n fence))by(apply Cover;right;auto).
assert(Updated:message_tables_owning t bs tx msg fence first owns /\
forall b len a,owns b len ->contained_word b len a ->memory t a=memory s a).
{ destruct block.
- exact(owned_message_record_set s t bs tx msg fence first owns block_fields row tab key value ret
Record Trans Message Warm Member Slot M T K V Fit Query Run).
- exact(owned_message_record_set s t bs tx msg fence first owns transaction_fields row tab key value ret
Record Trans Message Warm Member Slot M T K V Fit Query Run). }
destruct(Updated)as(Tables & Words).
split;[exact Tables|].
exact(withdrawal_catalog_owned_record_set_before_pair s t bs pl rows n bo arr tx log buf cell directory floor
block row tab key value ret owns ceiling Active Catalog Cell Buf Key Member Slot M T K V Fit
ltac:(intros h os fs Bl Tr G a Q;destruct(Query a Q)as(b & len & R & Wd);exists b,len;exact(conj(or_intror(or_introl R))Wd))
Extent Apart Run).
Qed.
End Qz197f.
