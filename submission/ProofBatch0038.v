From Candidate Require Import ProofBatch0000 ProofBatch0003 ProofBatch0007 ProofBatch0008 ProofBatch0001 ProofBatch0010 ProofBatch0004 ProofBatch0012 ProofBatch0011 ProofBatch0013 ProofBatch0037 ProofBatch0014 ProofBatch0006 ProofBatch0005 ProofBatch0009 ProofBatch0028 ProofBatch0033 ProofBatch0018 ProofBatch0024 ProofBatch0022 ProofBatch0025 ProofBatch0015 ProofBatch0026 ProofBatch0023 ProofBatch0036 ProofBatch0030 ProofBatch0016 ProofBatch0029 ProofBatch0034 ProofBatch0035 ProofBatch0031 ProofBatch0032 ProofBatch0027 ProofBatch0021 ProofBatch0019.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words byte alignment.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.compiler.encoders.asm Require asm.
From Galette.cakeml.pancake Require panLang.
From Galette.cakeml.pancake.semantics Require panSem panProps.
From InitE.Guest Require Ast HostMemory.
From InitE.InitE Require Parameters SourceSemantics.
From Galette.cakeml.pancake.proofs Require pan_globalsProof.
From Galette.HOL.src.list.src.list Require extra.
From Galette.HOL.src.list.src Require list.
From Galette.HOL.src.coretypes Require option.
From Galette.cakeml.semantics Require ast.
From Galette.cakeml.compiler.backend.proofs Require stack_removeProof.

Module Qz580.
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
Import Qz11 Qz75 Qzf6 Qz116 Qz1e Qz25 Qz6f Qzeb Qzd Qzb Qz104 Qz145 Qz8a Qzf Qz74 Qz9d Qz119.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1f Qz198 Qz199 Qz7f Qz195 Qz197 Qz7a Qz196 Qz70 Qz175 Qzfc Qza.

Import Qz1b1 Qz57d Qz559.
Lemma routed_insert_step {F} (s t:state 64 F) nodes i d b l h key r :
has_word s(strlit "key")key ->
has_word s (strlit "nodes") nodes -> has_word s (strlit "n") i -> has_word s (strlit "d") d ->
valid_field s nodes i 24 b -> (w2n b<w2n d -> valid_field s nodes i 8 l /\ valid_field s nodes i 16 h) ->
evaluate(insert_body,s)=(r,t) -> repeats_loop r=true ->
w2n b<w2n d /\
exists bit:bool,key_bit s key b=Some bit /\ t=set_var(strlit "n")(ValWord(if bit then h else l))(set_var(strlit "p")(ValWord i)s).
Proof.
intros Key B I D (V & Dom) Links E Repeats.
pose proof(node_read s nodes i 24 _ b B I V Dom) as Read.
let literal:=eval cbv [insert_body insert_loop insert_path site function_body guestFn_htab_set panLang.body] in insert_body in change insert_body with literal in E.
rewrite evaluate_eqn in E;cbn [evaluate_body] in E;unfold node_field_address in Read;rewrite Read in E.
destruct (bool_decide _) in E;[|injection E as <- <-;discriminate Repeats].
lazymatch type of E with context[evaluate(Seq ?p ?q,?st)]=>set (inner:=st) in *;destruct (evaluate(Seq p q,inner)) as [out z] eqn:Body in E end.
injection E as -> <-;rewrite evaluate_eqn in Body;cbn [evaluate_body] in Body;rewrite fix_clock_evaluate,(evaluate_eqn (If _ _ _)) in Body;cbn [evaluate_body] in Body.
assert (Bi:has_word inner (strlit "b") b) by apply bind_same.
assert (Di:has_word inner (strlit "d") d) by (apply bind_other;[discriminate|exact D]).
fold before_diff_test in Body;rewrite (before_diff_eval _ _ _ Bi Di) in Body.
destruct (N.ltb_spec (w2n b) (w2n d)) as [Lower|Stop].
all:cbn [ValWord] in Body.
2:{ change (negb(bool_decide((n2w 1:word 64)=n2w 0))) with true in Body;rewrite (evaluate_eqn panLang.Break) in Body;injection Body as <- <-;discriminate Repeats. }
split;[exact Lower|];destruct (Links Lower) as [(Vl & Dl)(Vh & Dh)].
change (negb(bool_decide((n2w 0:word 64)=n2w 0))) with false in Body.
rewrite (evaluate_eqn panLang.Skip) in Body;cbn [evaluate_body] in Body.
rewrite evaluate_eqn in Body;cbn [evaluate_body] in Body;rewrite ?fix_clock_evaluate,(evaluate_eqn (Assign _ _ _)) in Body;cbn [evaluate_body eval] in Body.
assert (Ii:has_word inner (strlit "n") i) by (apply bind_other;[discriminate|exact I]).
rewrite Ii in Body;destruct (is_valid_value _ _ _ _) in Body;[|injection Body as <- <-;discriminate Repeats].
set (child:=set_var (strlit "p") (ValWord i) inner).
change (set_kvar Local (strlit "p") (ValWord i) inner) with child in Body.
assert (N:has_word child (strlit "nodes") nodes) by (apply bind_other;[discriminate|apply bind_other;[discriminate|exact B]]).
assert (J:has_word child (strlit "n") i) by (apply bind_other;[discriminate|exact Ii]).
rewrite (evaluate_eqn (If _ _ _)) in Body;cbn [evaluate_body] in Body.
lazymatch type of Body with context[eval ?st ?g]=>change g with key_go_left in Body end.
assert(CKey:has_word child (strlit "key")key) by(apply bind_other;[discriminate|apply bind_other;[discriminate|exact Key]]).
assert(Cb:has_word child(strlit "b")b) by(apply bind_other;[discriminate|exact Bi]).
rewrite(key_go_left_eval child key b CKey Cb) in Body;change(key_bit child key b) with (key_bit s key b) in Body.
destruct(key_bit s key b) as [[|]|] eqn:Bit.
- exists true;split;[reflexivity|];pose proof(take_child _ _ child z _ r (node_read child nodes i 16 _ h N J Vh Dh) Body Repeats) as ->;apply restore_after_two;discriminate.
- exists false;split;[reflexivity|];pose proof(take_child _ _ child z _ r (node_read child nodes i 8 _ l N J Vl Dl) Body Repeats) as ->;apply restore_after_two;discriminate.
- injection Body as <- <-;discriminate Repeats.
Qed.
End Qz580.

Module Qz581.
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
Import Qz11 Qz75 Qzf6 Qz116 Qz1e Qz25 Qz6f Qzeb Qzd Qzb Qz104 Qz145 Qz8a Qzf Qz74 Qz9d Qz119.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1f Qz198 Qz199 Qz7f Qz195 Qz197 Qz7a Qz196 Qz70 Qz175 Qzfc Qza.
Import Qz1b1 Qz171.

Import Qz54d.
Import Qz567.
Import Qz57f Qz580 Qz52e Qz559.
Theorem insertion_keeps_lookup_suffix {F} (s t:state 64 F) nodes key i leaf bits live tag d:
ordered_nodes s nodes bits live tag ->(forall v,live v ->v<>n2w 0) ->live i ->
has_word s(strlit "nodes")nodes ->has_word s(strlit "key")key ->has_word s(strlit "n")i ->has_word s(strlit "d")d ->
w2n d<=w2n bits ->
lookup_path(lookup_next s nodes key tag)(fun j=>j=n2w 0 \/tag j=bits)i leaf ->
evaluate(insert_loop,s)=(None,t) ->
exists atnode,has_word t(strlit "n")atnode /\live atnode /\w2n d<=w2n(tag atnode) /\
lookup_path(lookup_next s nodes key tag)(fun j=>j=n2w 0 \/tag j=bits)atnode leaf.
Proof.
remember(clock s) as fuel;revert s i Heqfuel;induction fuel as [fuel IH] using(well_founded_induction N.lt_wf_0).
intros s i -> Tree NZ Live B Key I D Cut Path Run.
rewrite insert_shape,evaluate_eqn in Run;cbn [evaluate_body] in Run;rewrite fix_clock_evaluate in Run.
cbn [cursor_guard eval] in Run;rewrite I in Run;cbn [ValWord word_cmp] in Run;destruct(bool_decide(i=n2w 0)) eqn:Zero;
[apply bool_decide_spec in Zero;contradiction(NZ i Live)|].
change(negb(bool_decide((n2w 1:word 64)=n2w 0))) with true in Run;destruct(clock s=?0) eqn:Z in Run;[discriminate Run|apply N.eqb_neq in Z].
destruct(evaluate(insert_body,dec_clock s)) as [rr u] eqn:E in Run.
destruct(Tree i Live) as (Tag & Width & Children).
assert(Move:repeats_loop rr=true ->evaluate(insert_loop,u)=(None,t) ->
exists atnode,has_word t(strlit "n")atnode /\live atnode /\w2n d<=w2n(tag atnode) /\
lookup_path(lookup_next s nodes key tag)(fun j=>j=n2w 0 \/tag j=bits)atnode leaf).
{ intros Rep Tail;destruct(decide(tag i=bits)) as [End|More].
- exfalso;destruct(insertion_child_step (dec_clock s) u nodes i d (tag i) i i rr B I D Tag ltac:(rewrite End;lia) E Rep) as (Lt & _);rewrite End in Lt;lia.
- destruct(Children More) as (l & h & L & H & VL & VH & _).
destruct(routed_insert_step (dec_clock s) u nodes i d (tag i) l h key rr Key B I D Tag ltac:(auto) E Rep) as (_ & bit & Bit & State).
set(c:=if bit then h else l);assert(VC:live c) by(unfold c;destruct bit;assumption).
assert(Edge:lookup_next s nodes key tag i=Some c).
{ unfold lookup_next;change(key_bit (dec_clock s) key (tag i)) with (key_bit s key (tag i)) in Bit;rewrite Bit.
unfold c,node_word;destruct bit;cbn [option_map];[rewrite(proj1 H)|rewrite(proj1 L)];reflexivity. }
assert(Suffix:lookup_path(lookup_next s nodes key tag)(fun j=>j=n2w 0 \/tag j=bits)c leaf).
{ inversion Path as [idx Stop|idx child last Internal Selected Rest];subst.
- destruct Stop as [Stop|Stop];[exact(False_ind _ (NZ _ Live Stop))|contradiction].
- rewrite Edge in Selected;injection Selected as <-;exact Rest. }
pose proof(evaluate_clock _ _ _ _ E) as Cl;cbn [clock dec_clock set_clock] in Cl.
assert(Step:clock u<clock s) by lia;subst u.
exact(IH _ Step _ c eq_refl Tree NZ VC ltac:(repeat(apply bind_other;[discriminate|]);exact B)
ltac:(repeat(apply bind_other;[discriminate|]);exact Key)(bind_same _ _ _)
ltac:(repeat(apply bind_other;[discriminate|]);exact D) Cut Suffix Tail). }
destruct rr as [[]|];try discriminate Run;try solve[apply Move;[reflexivity|exact Run]].
injection Run as <-;exists i;split;[unfold has_word;rewrite(insert_break_binding _ _ (strlit "n") ltac:(discriminate) E);exact I|split;[exact Live|split;[exact(break_at_split (dec_clock s) u nodes i d (tag i) B I D Tag E)|exact Path]]].
Qed.
End Qz581.

Module Qz582.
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
Import Qz11 Qz75 Qzf6 Qz116 Qz1e Qz25 Qz6f Qzeb Qzd Qzb Qz104 Qz145 Qz8a Qzf Qz74 Qz9d Qz119.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1f Qz198 Qz199 Qz7f Qz195 Qz197 Qz7a Qz196 Qz70 Qz175 Qzfc Qza.
Import Qz1b1 Qz171.

Import Qz54d.
Import Qz567.
Import Qz57f Qz580 Qz52e Qz559.
Import Qz581.
Inductive child_path (field:word 64->N->word 64) (tag:word 64->word 64)(bits:word 64):word 64->word 64->Prop:=
| below_self i:child_path field tag bits i i
| below_child i (side:bool) c leaf:tag i<>bits ->field i(if side then 16 else 8)=c ->
child_path field tag bits c leaf ->child_path field tag bits i leaf.
Definition below {F} (s:state 64 F) nodes:=child_path(node_word s nodes).
Lemma routed_below {F} (s:state 64 F) nodes key tag bits i leaf:
lookup_path(lookup_next s nodes key tag)(fun j=>j=n2w 0 \/tag j=bits)i leaf ->below s nodes tag bits i leaf.
Proof.
intro Path;induction Path as [i Stop|i c leaf Internal Selected Path IH];[apply below_self|].
unfold lookup_next in Selected;destruct(key_bit s key(tag i)) as [side|];[|discriminate Selected].
injection Selected as <-;eapply below_child;[intro E;apply Internal;right;exact E|reflexivity|exact IH].
Qed.
Definition partitioned_keys {F} (s:state 64 F) nodes (live:word 64->Prop)(tag stored:word 64->word 64) bits:=
forall i (side:bool) leaf,live i ->tag i<>bits ->tag leaf=bits ->
below s nodes tag bits (node_word s nodes i(if side then 16 else 8)) leaf ->
key_bit s (stored leaf)(tag i)=Some side.
Theorem strict_insert_cut {F} (s t:state 64 F) nodes key i leaf bits live tag stored d:
ordered_nodes s nodes bits live tag ->(forall v,live v ->v<>n2w 0) ->live i ->
has_word s(strlit "nodes")nodes ->has_word s(strlit "key")key ->has_word s(strlit "n")i ->has_word s(strlit "d")d ->
w2n d<w2n bits ->tag leaf=bits ->partitioned_keys s nodes live tag stored bits ->
key_bit s key d<>key_bit s(stored leaf)d ->
lookup_path(lookup_next s nodes key tag)(fun j=>j=n2w 0 \/tag j=bits)i leaf ->
evaluate(insert_loop,s)=(None,t) ->
exists cut,has_word t(strlit "n")cut /\live cut /\ w2n d<w2n(tag cut) /\below s nodes tag bits cut leaf.
Proof.
intros O NZ Live B Key I D Width Leaf Partition Diff Path Run.
destruct(insertion_keeps_lookup_suffix s t nodes key i leaf bits live tag d O NZ Live B Key I D ltac:(lia) Path Run)
as (cut & C & V & Bound & Suffix).
exists cut;split;[exact C|split;[exact V|split;[|eapply routed_below;exact Suffix]]].
destruct(N.eq_dec (w2n d)(w2n(tag cut))) as [Eq|];[|lia].
assert(EqW:d=tag cut) by(rewrite <-(n2w_w2n d),<-(n2w_w2n(tag cut)),Eq;reflexivity).
assert(Internal:tag cut<>bits) by(intro E;rewrite E in Eq;lia).
exfalso;apply Diff;rewrite EqW.
inversion Suffix as [idx Stop|idx c last NStop Selected Rest];subst.
- destruct Stop as [Z|End];[contradiction(NZ _ V Z)|contradiction].
- unfold lookup_next in Selected;destruct(key_bit s key(tag cut)) as [side|] eqn:Q;[|discriminate Selected].
injection Selected as <-;symmetry;eapply Partition;[exact V|exact Internal|reflexivity|eapply routed_below;exact Rest].
Qed.
End Qz582.

Module Qz583.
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
Import Qz11 Qz75 Qzf6 Qz116 Qz1e Qz25 Qz6f Qzeb Qzd Qzb Qz104 Qz145 Qz8a Qzf Qz74 Qz9d Qz119.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1f Qz198 Qz199 Qz7f Qz195 Qz197 Qz7a Qz196 Qz70 Qz175 Qzfc Qza.
Import Qz1b1 Qz171.

Import Qz568 Qz54d Qz1c1 Qz1b3 Qz99 Qzc7 Qza0.
Import Qz569 Qz582 Qz559 Qz57f.
Theorem insertion_setup_strict {F} (s t:state 64 F) tail nodes root bits live tag d key stored leaf ret :
(forall i,live i ->i<>n2w 0) -> ordered_nodes s nodes bits live tag -> live root -> has_word s (strlit "d") d -> w2n d<w2n bits ->
has_word s(strlit "key")key ->tag leaf=bits ->partitioned_keys s nodes live tag stored bits ->
key_bit s key d<>key_bit s(stored leaf)d ->lookup_path(lookup_next s nodes key tag)(fun j=>j=n2w 0 \/tag j=bits)root leaf ->
eval s (table_slot 40)=Some(ValWord nodes) -> eval s (table_slot 56)=Some(ValWord root) ->
evaluate(insertion_setup tail,s)=(Some(panSem.Return ret),t) ->
exists u fin,(exists i p,has_word u(strlit "n")i /\live i /\has_word u(strlit "p")p /\
insertion_parent live tag (recorded_edge s nodes) root d p i /\w2n d<w2n(tag i) /\below s nodes tag bits i leaf) /\ state_frame u=state_frame s /\
(forall key,walk_preserves key insert_loop=true -> key<>strlit "nodes" -> key<>strlit "n" -> key<>strlit "p" ->
FLOOKUP(locals u) key=FLOOKUP(locals s) key) /\
evaluate(tail,u)=(Some(panSem.Return ret),fin) /\ state_frame fin=state_frame t.
Proof.
intros NZ O Live D Cut Key Leaf Partition Dist Path Nodes Root Run.
destruct(returned_decl _ _ _ _ _ _ _ Run) as (v & last & Read & Body & ->).
change (eval s (table_slot 40)=Some v) in Read;rewrite Nodes in Read;injection Read as <-.
destruct(returned_decl _ _ _ _ _ _ _ Body) as (zero & next & [= <-] & More & ->).
destruct(returned_decl _ _ _ _ _ _ _ More) as (i & fin & Read & E & ->).
assert (Eq:eval (set_var (strlit "p") (ValWord(n2w 0)) (set_var (strlit "nodes") (ValWord nodes) s)) (table_slot 56)=eval s (table_slot 56)) by
(unfold table_slot;cbn [eval extra.OPT_MMAP set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
rewrite Eq,Root in Read;injection Read as <-.
set (entry:=walk_entry s nodes root) in *.
destruct(seq_return_after _ _ _ _ _ (@insert_walk_no_return F) E) as (u & Loop & Tail).
exists u,fin;split.
- assert(Ns:has_word entry(strlit "nodes")nodes) by(apply bind_other;[discriminate|apply bind_other;[discriminate|apply bind_same]]).
assert(De:has_word entry(strlit "d")d) by(repeat(apply bind_other;[discriminate|]);exact D).
assert(Ke:has_word entry(strlit "key")key) by(repeat(apply bind_other;[discriminate|]);exact Key).
destruct(bracketed_insert_walk entry u nodes root d bits live tag (recorded_edge s nodes) NZ O
ltac:(intros par i _ _ Edge;exact Edge) Ns De ltac:(lia)
ltac:(exists root,(n2w 0);split;[apply bind_same|split;[exact Live|split;[apply bind_other;[discriminate|apply bind_same]|left;auto]]]) Loop)
as (i & p & I & Li & P & Parent & Bound).
destruct(strict_insert_cut entry u nodes key root leaf bits live tag stored d O NZ Live Ns Ke (bind_same _ _ _) De Cut Leaf Partition Dist Path Loop)
as (j & J & Lj & Strict & Below).
unfold has_word in I,J;rewrite I in J;injection J as <-;exists i,p;auto 8.
- pose proof(proj1(walk_preserves_sound (strlit "t") insert_loop eq_refl entry u _ Loop) I) as Obs.
split;[exact(f_equal fst Obs)|split;[|split;[exact Tail|reflexivity]]].
intros name Safe Ns N P;pose proof(proj1(walk_preserves_sound name insert_loop Safe entry u _ Loop) I) as Keep.
pose proof (f_equal snd Keep) as K;change (FLOOKUP(locals u) name=FLOOKUP(locals entry) name) in K.
rewrite K;unfold entry,walk_entry;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat destruct(decide _);congruence.
Qed.
End Qz583.

Module Qz584.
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
Import Qz11 Qz75 Qzf6 Qz116 Qz1e Qz25 Qz6f Qzeb Qzd Qzb Qz104 Qz145 Qz8a Qzf Qz74 Qz9d Qz119.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1f Qz198 Qz199 Qz7f Qz195 Qz197 Qz7a Qz196 Qz70 Qz175 Qzfc Qza.
Import Qz1b1 Qz171.

Import Qz54d Qz1c1 Qz1b3 Qz99 Qza0 Qzc7.
Lemma insertion_terminal_stop {F} (s t:state 64 F) nodes idx d tag p:
has_word s(strlit "nodes")nodes ->has_word s(strlit "n")idx ->has_word s(strlit "p")p ->has_word s(strlit "d")d ->
valid_field s nodes idx 24 tag ->w2n d<=w2n tag ->evaluate(insert_loop,s)=(None,t) ->
has_word t(strlit "n")idx /\has_word t(strlit "p")p.
Proof.
intros B I P D Tag Cut Run;rewrite insert_shape,evaluate_eqn in Run;cbn [evaluate_body] in Run;rewrite fix_clock_evaluate in Run.
destruct(eval s(cursor_guard(strlit "n"))) as [[[w]| | ]|] in Run;try discriminate Run;
destruct(negb _) in Run;[|injection Run as <-;auto].
destruct(clock s=?0) in Run;[discriminate Run|];destruct(evaluate(insert_body,dec_clock s)) as [res u] eqn:E in Run.
assert(No:repeats_loop res=true ->False).
{ intro Rep;destruct(insertion_child_step (dec_clock s) u nodes idx d tag idx idx res B I D Tag ltac:(lia) E Rep) as (Below & _);lia. }
destruct res as [[]|];try discriminate Run;try solve[exfalso;apply No;reflexivity].
injection Run as <-;unfold has_word;split;
[rewrite(insert_break_binding _ _ (strlit "n") ltac:(discriminate) E);exact I|rewrite(insert_break_binding _ _ (strlit "p") ltac:(discriminate) E);exact P].
Qed.
Theorem terminal_setup_call {F} (s t:state 64 F) tail nodes root tag d ret:
valid_field s nodes root 24 tag ->has_word s(strlit "d")d ->w2n d<=w2n tag ->
eval s(table_slot 40)=Some(ValWord nodes) ->eval s(table_slot 56)=Some(ValWord root) ->
evaluate(insertion_setup tail,s)=(Some(panSem.Return ret),t) ->
exists u fin,has_word u(strlit "n")root /\has_word u(strlit "p")(n2w 0) /\state_frame u=state_frame s /\
(forall key,walk_preserves key insert_loop=true ->key<>strlit "nodes" ->key<>strlit "n" ->key<>strlit "p" ->
FLOOKUP(locals u)key=FLOOKUP(locals s)key) /\evaluate(tail,u)=(Some(panSem.Return ret),fin) /\state_frame fin=state_frame t.
Proof.
intros Tag D Cut Nodes Root Run.
destruct(returned_decl _ _ _ _ _ _ _ Run) as (v & last & Read & Body & ->).
change (eval s (table_slot 40)=Some v) in Read;rewrite Nodes in Read;injection Read as <-.
destruct(returned_decl _ _ _ _ _ _ _ Body) as (zero & next & [= <-] & More & ->).
destruct(returned_decl _ _ _ _ _ _ _ More) as (i & fin & Read & E & ->).
assert (Eq:eval (set_var (strlit "p") (ValWord(n2w 0)) (set_var (strlit "nodes") (ValWord nodes) s)) (table_slot 56)=eval s (table_slot 56)) by
(unfold table_slot;cbn [eval extra.OPT_MMAP set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
rewrite Eq,Root in Read;injection Read as <-.
set (entry:=walk_entry s nodes root) in *.
destruct(seq_return_after _ _ _ _ _ (@insert_walk_no_return F) E) as (u & Loop & Tail).
destruct(insertion_terminal_stop entry u nodes root d tag (n2w 0) ltac:(apply bind_other;[discriminate|apply bind_other;[discriminate|apply bind_same]]) (bind_same _ _ _)
ltac:(apply bind_other;[discriminate|apply bind_same]) ltac:(repeat(apply bind_other;[discriminate|]);exact D) Tag Cut Loop) as (N & P).
exists u,fin;split;[exact N|split;[exact P|]].
pose proof(proj1(walk_preserves_sound (strlit "t") insert_loop eq_refl entry u _ Loop) I) as Obs.
split;[exact(f_equal fst Obs)|split;[|split;[exact Tail|reflexivity]]].
intros key Safe Ns ND PD;pose proof(proj1(walk_preserves_sound key insert_loop Safe entry u _ Loop) I) as Keep.
pose proof (f_equal snd Keep) as K;change (FLOOKUP(locals u) key=FLOOKUP(locals entry) key) in K.
rewrite K;unfold entry,walk_entry;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat destruct(decide _);congruence.
Qed.
End Qz584.

Module Qz585.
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
Import Qz11 Qz75 Qzf6 Qz116 Qz1e Qz25 Qz6f Qzeb Qzd Qzb Qz104 Qz145 Qz8a Qzf Qz74 Qz9d Qz119.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1f Qz1b0 Qz10 Qz70 Qz99 Qzc.
Import Qz542 Qz1b2.
Import Qz543 Qz545.
Import Qz547 Qz548 Qz197 Qz8e.
Import Qz549 Qza0 Qz544 Qz54a.
Lemma skipped_byte_equal {F} (s t:state 64 F) a b i:
has_word s(strlit "a")a ->has_word s(strlit "b")b ->has_word s(strlit "i")(n2w i) ->
evaluate(diff_body,s)=(None,t) ->loaded_byte s(a+n2w i)%w=loaded_byte s(b+n2w i)%w.
Proof.
intros A B I Body;pose proof Body as Run;rewrite diff_structure in Run.
destruct(normal_decl _ _ _ _ _ _ Run) as (v & fin & Read & _).
destruct(diff_loaded_pair s a b i v A B I Read) as (x & y & X & Y & ->).
rewrite X,Y;destruct(decide(x=y)) as [->|D];[reflexivity|exfalso].
exact(different_byte_exits s t _ (byte_xor_range x y D) Read Body).
Qed.
Lemma frame_loaded_byte {F} (s t:state 64 F) addr:state_frame s=state_frame t ->loaded_byte s addr=loaded_byte t addr.
Proof. intro Fr;unfold loaded_byte;f_equal;[exact(f_equal (@memory 64 F) Fr)|exact(f_equal (@memaddrs 64 F) Fr)|exact(f_equal (@be 64 F) Fr)]. Qed.
Definition first_key_split {F} (s:state 64 F) a b size (v:panSem.v 64):=
exists i j x y,i<size /\ j<8 /\ loaded_byte s(a+n2w i)%w=Some x /\loaded_byte s(b+n2w i)%w=Some y /\
v=ValWord(n2w(i*8+j)) /\ byte_hit(w2n x)j<>byte_hit(w2n y)j /\
(forall k,k<j ->byte_hit(w2n x)k=byte_hit(w2n y)k) /\
(forall k,k<i ->loaded_byte s(a+n2w k)%w=loaded_byte s(b+n2w k)%w).
Lemma scan_first_split {F} (base s t:state 64 F) a b i size ret:
code s=guest_table ->state_frame s=state_frame base ->has_word s(strlit "a")a ->has_word s(strlit "b")b ->
i<=size ->size<dimword 64 ->cursor s(strlit "i")(strlit "key_len") i size ->
(forall k,k<i ->loaded_byte base(a+n2w k)%w=loaded_byte base(b+n2w k)%w) ->
evaluate(While diff_guard diff_body,s)=(Some(panSem.Return ret),t) ->first_key_split base a b size ret.
Proof.
remember(clock s) as fuel;revert s Heqfuel i;induction fuel as [fuel IH] using(well_founded_induction N.lt_wf_0).
intros s -> i Code Frame A B Bound Fit (I & L) Prefix Run.
assert(G:eval s diff_guard=Some(ValWord(if i<?size then n2w 1 else n2w 0))).
{ cbn [diff_guard local_arg eval];rewrite I,L;cbn [ValWord word_cmp];rewrite word_lo_w2n,!w2n_n2w,!N.mod_small by lia;reflexivity. }
rewrite evaluate_eqn in Run;cbn [evaluate_body] in Run;rewrite G in Run;destruct(N.ltb_spec i size) as [Go|Stop];[|discriminate Run].
cbn [ValWord] in Run;change(negb(bool_decide((n2w 1:word 64)=n2w 0))) with true in Run.
destruct(clock s=?0) eqn:Z;[discriminate Run|apply N.eqb_neq in Z];rewrite fix_clock_evaluate in Run.
pose proof(diff_effect (F:=F) (strlit "i") (fun w=>(w+n2w 1)%w) ltac:(discriminate) ltac:(discriminate) eq_refl
(acts_checked (strlit "i") advance_byte 1 eq_refl) (dec_clock s) _ I) as Inc.
destruct(evaluate(diff_body,dec_clock s)) as [[rr|] u] eqn:Body;[destruct rr|];try discriminate Run;try contradiction.
- injection Run as -> _;destruct(returning_byte_split (dec_clock s) u a b i ret A B I Body) as (x & y & j & X & Y & J & V & D & Earlier).
exists i,j,x,y;assert(Eq:forall addr,loaded_byte s addr=loaded_byte base addr) by
(intro addr;unfold loaded_byte;f_equal;[exact(f_equal (@memory 64 F) Frame)|exact(f_equal (@memaddrs 64 F) Frame)|exact(f_equal (@be 64 F) Frame)]).
change(loaded_byte s(a+n2w i)%w=Some x) in X;change(loaded_byte s(b+n2w i)%w=Some y) in Y;rewrite Eq in X,Y;repeat split;assumption.
- pose proof(@read_only_observation F _ (fun y=>y) (fun _=>false) ltac:(intros f Bad;discriminate Bad) diff_body eq_refl (dec_clock s) u _ Code Body) as Fu.
pose proof(evaluate_clock _ _ _ _ Body) as Cl;cbn [clock dec_clock set_clock] in Cl;rewrite word_add_n2w in Inc.
assert(Extended:forall k,k<i+1 ->loaded_byte base(a+n2w k)%w=loaded_byte base(b+n2w k)%w).
{ intros k K;destruct(N.eq_dec k i) as [->|];[|apply Prefix;lia].
rewrite <-!(frame_loaded_byte (dec_clock s) base _ Frame);exact(skipped_byte_equal (dec_clock s) u a b i A B I Body). }
apply(IH (clock u) ltac:(lia) u eq_refl (i+1) (eq_trans(evaluate_code_invariant _ _ _ _ Body) Code) (eq_trans Fu Frame));
try lia;try exact Extended;try exact Run;unfold cursor,has_word in *;try split;try exact Inc;
first[rewrite(framed_sound (strlit "a") diff_body eq_refl _ _ _ Body Logic.I);exact A
|rewrite(framed_sound (strlit "b") diff_body eq_refl _ _ _ Body Logic.I);exact B
|rewrite(framed_sound (strlit "key_len") diff_body eq_refl _ _ _ Body Logic.I);exact L].
Qed.
Theorem different_first_key_split {F} (s t:state 64 F) a b hit size ret:
code s=guest_table ->has_word s(strlit "a")a ->has_word s(strlit "b")b ->hit<size ->byte_witness s a b hit ->
has_word s (strlit "key_len") (n2w size) -> size*8<dimword 64 ->
evaluate(function_body guestFn_htab_first_diff,s)=(Some(panSem.Return ret),t) ->
first_key_split s a b size ret.
Proof.
intros Code A B Hit Witness L Fit E;destruct (returned_decl _ _ _ _ _ _ _ E) as (zero & u & [= <-] & Body & _).
set (entry:=set_var (strlit "i") (ValWord(n2w 0)) s) in *.
assert (Cur:cursor entry (strlit "i") (strlit "key_len") 0 size) by
(unfold cursor,entry,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto).
change (evaluate(Seq(While diff_guard diff_body) (panLang.Return(Panop Mul[Var Local(strlit "key_len");Const(n2w 8)])),entry)=(Some(panSem.Return ret),u)) in Body.
rewrite evaluate_eqn in Body;cbn [evaluate_body] in Body;rewrite fix_clock_evaluate in Body.
destruct (evaluate(While diff_guard diff_body,entry)) as [[o|] v] eqn:Loop.
- injection Body as -> _;eapply(scan_first_split s entry v a b 0 size _ Code eq_refl);[apply bind_other;[discriminate|exact A]|apply bind_other;[discriminate|exact B]|lia|lia|exact Cur|intros;lia|exact Loop].
- exfalso;eapply(different_byte_loop s entry v a b 0 hit size Code eq_refl Witness);[apply bind_other;[discriminate|exact A]|apply bind_other;[discriminate|exact B]|apply N.le_0_l|exact Hit|lia|exact Cur|exact Loop].
Qed.
End Qz585.

Module Qz586.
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
Import Qz1a0 Qz19b Qz96 Qz9b Qz9c Qz9d Qz99 Qzc7 Qzc4 Qz8a Qzf Qzd Qz19d Qz199 Qzb4 Qz197 Qz22 Qz136 Qz1b8 Qzfe Qzd5.
Import Qz19c Qzd6 Qz1b5 Qz1b6 Qz1b9.
Import Qz1ba.
Import Qz1bb Qz1b7.
Import Qz195 Qz19a.
Import Qz1bd Qz1bc.
Import Qz1be Qz1bf.
Import Qz1c0 Qz511 Qz512.
Import Qz11 Qz1f.
Import Qz513.
Import Qz51f.
Import Qz54d Qz1c1 Qz198.

Import Qz550.
Import Qz1c2 Qz1b2 Qz1b0 Qz1b3 Qz81 Qz192 Qz75 Qza0 Qz8e.
Import Qz558 Qz551 Qz54a Qz556.
Import Qz542 Qz544 Qz545.
Import Qz585 Qz559.
Lemma prefix_split_continuation {F} (s t:state 64 F) tail a b size ret:
mapped s ->has_word s(strlit "key")b ->eval s existing_key_address=Some(ValWord a) ->
has_word s(strlit "klen")(n2w size) ->size*8<dimword 64 ->different_keys s a b size ->
evaluate(first_difference_call tail,s)=(Some(panSem.Return ret),t) ->
exists d fuel fin,w2n d<size*8 /\ key_bit s a d<>key_bit s b d /\
(exists side:bool,key_bit s b d=Some side /\key_bit s a d=Some(negb side)) /\
(forall q,w2n q<w2n d ->key_bit s a q=key_bit s b q) /\
evaluate(tail,set_clock fuel(set_var(strlit "d")(ValWord d)s))=(Some(panSem.Return ret),fin) /\
state_frame t=state_frame fin.
Proof.
intros M B A Len Fit D Run;destruct(returned_bind_state _ _ _ _ _ _ _ _ Run) as (vs & pc & ls & sh & val & z & fin & Args & Look & Call & Tail & ->).
cbn [extra.OPT_MMAP] in Args;change(eval s(Var Local(strlit "key"))=Some(ValWord b)) in B;
change(eval s(Var Local(strlit "klen"))=Some(ValWord(n2w size))) in Len;rewrite B,A,Len in Args;injection Args as <-.
unfold lookup_code in Look;rewrite(proj1 M),(proj1 database_declarations) in Look;
destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st) in * end.
destruct D as (j & x & y & Small & X & Y & Diff).
destruct(different_first_key_split entry z b a j size val (proj1 M) eq_refl eq_refl Small
(mismatching_loaded_bytes entry b a j y x Y X ltac:(congruence)) eq_refl Fit Call)
as (i & k & u & w & Inside & K & U & W & -> & Dist & Earlier & Bytes).
set(d:=n2w(i*8+k):word 64) in *.
assert(Whole:w2n d=i*8+k) by(unfold d;rewrite w2n_n2w,N.mod_small;[reflexivity|lia]).
assert(Bit:key_bit s a d<>key_bit s b d).
{ unfold key_bit;rewrite Whole;replace ((i*8+k)/8) with i by (apply N.div_unique with k;lia).
replace ((i*8+k) mod 8) with k by(apply N.mod_unique with i;lia).
change(loaded_byte s(b+n2w i)%w=Some u) in U;change(loaded_byte s(a+n2w i)%w=Some w) in W;
rewrite U,W;cbn;congruence. }
assert(Sides:exists side:bool,key_bit s b d=Some side /\key_bit s a d=Some(negb side)).
{ exists(byte_hit(w2n u)k);unfold key_bit;rewrite Whole;replace ((i*8+k)/8) with i by(apply N.div_unique with k;lia);
replace ((i*8+k) mod 8) with k by(apply N.mod_unique with i;lia).
change(loaded_byte s(b+n2w i)%w=Some u) in U;change(loaded_byte s(a+n2w i)%w=Some w) in W;rewrite U,W;cbn [option_map].
destruct(byte_hit(w2n u)k),(byte_hit(w2n w)k);intuition congruence. }
assert(Prefix:forall q,w2n q<w2n d ->key_bit s a q=key_bit s b q).
{ intros q Low;rewrite Whole in Low;pose proof(N.div_mod (w2n q) 8 ltac:(discriminate)) as Decomp;
pose proof(N.mod_lt(w2n q)8 ltac:(discriminate)) as SmallBit.
unfold key_bit;destruct(N.eq_dec (w2n q/8) i) as [EqI|Ne].
- rewrite EqI;change(loaded_byte s(b+n2w i)%w=Some u) in U;change(loaded_byte s(a+n2w i)%w=Some w) in W;
rewrite W,U;cbn [option_map];f_equal;symmetry;apply Earlier;lia.
- specialize(Bytes (w2n q/8) ltac:(lia));change(loaded_byte s(b+n2w(w2n q/8))%w=loaded_byte s(a+n2w(w2n q/8))%w) in Bytes;rewrite Bytes;reflexivity. }
pose proof(@read_only_observation F _ (fun w=>w) (fun _=>false) ltac:(intros f Bad;discriminate Bad)
(function_body guestFn_htab_first_diff) eq_refl entry z _ (proj1 M) Call) as Frame.
lazymatch type of Tail with evaluate(_,?st)=_=>set(cont:=st) in Tail end.
assert(Eq:cont=set_clock(clock cont)(set_var(strlit "d")(ValWord d)s)) by(apply recover_clock;[reflexivity|exact Frame]).
exists d,(clock cont),fin;rewrite <-Eq;split;[lia|auto 8].
Qed.
End Qz586.

Module Qz587.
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
Import Qz1a0 Qz19b Qz96 Qz9b Qz9c Qz9d Qz99 Qzc7 Qzc4 Qz8a Qzf Qzd Qz19d Qz199 Qzb4 Qz197 Qz22 Qz136 Qz1b8 Qzfe Qzd5.
Import Qz19c Qzd6 Qz1b5 Qz1b6 Qz1b9.
Import Qz1ba.
Import Qz1bb Qz1b7.
Import Qz195 Qz19a.
Import Qz1bd Qz1bc.
Import Qz1be Qz1bf.
Import Qz1c0 Qz511 Qz512.
Import Qz11 Qz1f.
Import Qz513.
Import Qz51f.
Import Qz198.

Import Qz550.
Import Qz1c2 Qz1b2 Qz1b0 Qz81 Qz192 Qz75 Qza0 Qz8e.
Import Qz558 Qz551 Qz54a Qz556.
Import Qz542 Qz544 Qz545.
Import Qz583 Qz582 Qz57f Qz559 Qz569 Qz568 Qz1b3 Qz1c1 Qz54d.
Import Qz586.
Definition shared_key_prefix {F} (s:state 64 F) nodes live tag stored bits:=
forall i x y,live i ->tag x=bits ->tag y=bits ->
below s nodes tag bits i x ->below s nodes tag bits i y ->
forall q,w2n q<w2n(tag i) ->key_bit s(stored x)q=key_bit s(stored y)q.
End Qz587.

Module Qz588.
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
Import Qzd Qzb Qz9d Qz99 Qzf Qzb1 Qzd5 Qz13a Qz20 Qzc Qz22 Qz96 Qzc7.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz54c Qz54b Qz13b Qz8e.
Definition source_address k:exp 64:=Op Add ([Var Local(strlit "src");Var Local(strlit "i")]++
if k=?0 then [] else [Const(n2w k)]).
Lemma source_address_eval {F} (s:state 64 F) dst x k :
has_word s (strlit "src") dst -> has_word s (strlit "i") (n2w x) ->
eval s (source_address k)=Some(ValWord(dst+n2w(x+k))%w).
Proof.
intros D X;unfold source_address;destruct (N.eqb_spec k 0) as [->|Nz];cbn [eval extra.OPT_MMAP app];rewrite D,X.
- change (Some(ValWord(dst+(n2w x+n2w 0))%w)=Some(ValWord(dst+n2w(x+0))%w));rewrite (proj1 WORD_ADD_0),N.add_0_r;reflexivity.
- change (Some(ValWord(dst+(n2w x+(n2w k+n2w 0)))%w)=Some(ValWord(dst+n2w(x+k))%w));rewrite (proj1 WORD_ADD_0),word_add_n2w;reflexivity.
Qed.
Fixpoint byte_copy_block (remaining:nat)(offset step:N):prog 64:=
match remaining with
|O=>Assign Local(strlit "i")(increment(strlit "i")(n2w step))
|S n=>Seq(StoreByte(copy_address offset)(LoadByte(source_address offset)))(byte_copy_block n (offset+1) step)
end.
Lemma run_byte_block {F} count k step (initial s t:state 64 F) dst src i size:
w2n dst+size<=dimword 64 ->w2n src+size<=dimword 64 ->(w2n dst+size<=w2n src \/w2n src+size<=w2n dst) ->
i+k+N.of_nat count<=size ->Qz54c.copy_prefix initial s dst src (i+k) ->
has_word s(strlit "dst")dst ->has_word s(strlit "src")src ->has_word s(strlit "i")(n2w i) ->
evaluate(byte_copy_block count k step,s)=(None,t) ->
Qz54c.copy_prefix initial t dst src (i+k+N.of_nat count).
Proof.
revert s k;induction count as [|count IH];intros s k D S Sep Bound Prefix DB SB I Run.
- cbn [byte_copy_block] in Run;destruct(assignment_state _ _ _ _ Run) as (val & Eq & ->);rewrite N.add_0_r;exact Prefix.
- cbn [byte_copy_block] in Run;destruct(seq_done _ _ _ _ Run) as (u & Store & Tail).
assert(Next:Qz54c.copy_prefix initial u dst src ((i+k)+1)).
{ eapply(advance_copy_prefix initial s u dst src size (i+k));[exact D|exact S|exact Sep|lia|exact Prefix|
exact(copy_address_eval _ _ _ _ DB I)|exact(source_address_eval _ _ _ _ SB I)|exact Store]. }
assert(Loc:forall key val,has_word s key val ->has_word u key val).
{ intros key val Value;pose proof Store as St;rewrite evaluate_eqn in St;cbn [evaluate_body] in St;
destruct(eval s (copy_address k)) as [[[addr]| | ]|];try discriminate St;
destruct(eval s (LoadByte(source_address k))) as [[[w]| | ]|];try discriminate St;
destruct(mem_store_byte _ _ _ _ _);[|discriminate St];injection St as <-;exact Value. }
replace(i+k+N.of_nat (Datatypes.S count)) with (i+(k+1)+N.of_nat count) by lia.
apply(IH u (k+1) D S Sep ltac:(lia));[replace(i+(k+1)) with (i+k+1) by lia;exact Next|apply Loc;exact DB|apply Loc;exact SB|apply Loc;exact I|exact Tail].
Qed.
End Qz588.

Module Qz589.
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
Import Qzd Qzb Qz9d Qz99 Qzf Qzb1 Qzd5 Qz13a Qz20 Qzc Qz22 Qz96 Qzc7.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz54c Qz54b Qz13b Qz8e.
Import Qz588.
Lemma byte_loop_contents {F} (initial s t:state 64 F) dst src size i full count d:
d=N.of_nat count ->0<d ->(full=false ->d=1) ->size+d<dimword 64 ->
w2n dst+size<=dimword 64 ->w2n src+size<=dimword 64 ->(w2n dst+size<=w2n src \/w2n src+size<=w2n dst) ->
let p:=byte_copy_block count 0 d in
store_body p=true ->counter_effect(strlit "i")p=Some d ->counter_effect(strlit "n")p=Some 0 ->
counter_effect(strlit "dst")p=Some 0 ->counter_effect(strlit "src")p=Some 0 ->
i<=size ->cursor s(strlit "i")(strlit "n")i size ->has_word s(strlit "dst")dst ->has_word s(strlit "src")src ->
Qz54c.copy_prefix initial s dst src i ->
evaluate(While(chunk_guard(strlit "i")(strlit "n")d full)p,s)=(None,t) ->
exists j,j<=size /\size<j+d /\cursor t(strlit "i")(strlit "n")j size /\has_word t(strlit "dst")dst /\
has_word t(strlit "src")src /\Qz54c.copy_prefix initial t dst src j.
Proof.
intros Size Pos Unit Fit D S Sep p Ordinary Step Len Out Inp.
remember(size-i) as remaining;revert i Heqremaining s;induction remaining as [rem IH] using(well_founded_induction N.lt_wf_0).
intros i -> s Bound Cur DB SB Prefix Run;rewrite evaluate_eqn in Run;cbn [evaluate_body] in Run.
rewrite(chunk_guard_eval _ _ _ _ full i size Cur Bound Fit Unit) in Run.
destruct(N.leb_spec(i+d)size) as [Go|Stop].
2:{ injection Run as <-;exists i;auto 8 with arith. }
destruct(clock s=?0);[discriminate Run|];rewrite fix_clock_evaluate in Run.
destruct(evaluate(p,dec_clock s)) as [[r|] u] eqn:Body.
{ pose proof(stores_finish p (dec_clock s) Ordinary) as R;rewrite Body in R;destruct r;contradiction || discriminate Run. }
destruct Cur as (I & N);pose proof(run_byte_block count 0 d initial (dec_clock s) u dst src i size D S Sep ltac:(lia)
ltac:(rewrite N.add_0_r;exact Prefix) DB SB I Body) as New;rewrite N.add_0_r,<-Size in New.
pose proof(counter_effect_sound _ _ _ Step (dec_clock s) _ I) as I';rewrite Body in I';cbn [effect_post] in I';rewrite word_add_n2w in I'.
assert(Keep:forall key w,counter_effect key p=Some 0 ->has_word s key w ->has_word u key w).
{ intros k w C V;pose proof(counter_effect_sound _ _ _ C (dec_clock s) _ V) as Q;rewrite Body in Q;cbn [effect_post] in Q;rewrite(proj1 WORD_ADD_0) in Q;exact Q. }
exact(IH (size-(i+d)) ltac:(lia) (i+d) eq_refl u Go (conj I' (Keep _ _ Len N))(Keep _ _ Out DB)(Keep _ _ Inp SB) New Run).
Qed.
End Qz589.

Module Qz58a.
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
Import Qzd Qzb Qz9d Qz99 Qzf Qzb1 Qzd5 Qz13a Qz20 Qzc Qz22 Qz96 Qzc7.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz54c Qz54b Qz13b Qz8e.
Import Qz588.
Import Qz589.
Definition memcpy_bytes:=match function_body guestFn_memcpy with Dec _ _ _ (Seq _ rest)=>rest|_=>panLang.Skip end.
Theorem returning_byte_copy {F} (initial s t:state 64 F) dst src size i ret:
size+8<dimword 64 ->w2n dst+size<=dimword 64 ->w2n src+size<=dimword 64 ->
(w2n dst+size<=w2n src \/w2n src+size<=w2n dst) ->
i<=size ->cursor s(strlit "i")(strlit "n")i size ->has_word s(strlit "dst")dst ->has_word s(strlit "src")src ->
Qz54c.copy_prefix initial s dst src i ->evaluate(memcpy_bytes,s)=(Some(panSem.Return ret),t) ->
Qz54c.copy_prefix initial t dst src size.
Proof.
intros Fit D S Sep Bound Cur DB SB Prefix Run.
set(loop:=fun n d full=>While(chunk_guard(strlit "i")(strlit "n")d full)(byte_copy_block n 0 d)).
change(evaluate(Seq(loop 8%nat 8 true)(Seq(loop 1%nat 1 false)(panLang.Return(panLang.Const(n2w 0)))),s)=(Some(panSem.Return ret),t)) in Run.
destruct(seq_return_after _ _ _ _ _ (copy_loop_no_return _ (byte_copy_block 8 0 8) eq_refl) Run) as (u & Eight & More).
destruct(seq_return_after _ _ _ _ _ (copy_loop_no_return _ (byte_copy_block 1 0 1) eq_refl) More) as (v & One & End).
destruct(byte_loop_contents initial s u dst src size i true 8 8 eq_refl ltac:(lia) ltac:(discriminate) Fit D S Sep
eq_refl eq_refl eq_refl eq_refl eq_refl Bound Cur DB SB Prefix Eight) as (j & J & Rest & C & DU & SU & P).
destruct(byte_loop_contents initial u v dst src size j false 1 1 eq_refl ltac:(lia) ltac:(auto) ltac:(lia) D S Sep
eq_refl eq_refl eq_refl eq_refl eq_refl J C DU SU P One) as (k & K & Last & _ & _ & _ & Copy).
assert(k=size) by lia;subst k;rewrite(return_zero_state _ _ _ End);exact Copy.
Qed.
End Qz58a.

Module Qz58b.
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
Import Qzd Qzb Qz9d Qz99 Qzf Qzb1 Qzd5 Qz13a Qz20 Qzc Qz22 Qz96 Qzc7.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz54c Qz54b Qz13b Qz8e.
Import Qz588.
Import Qz589.
Import Qz58a Qz197 Qz545 Qz559.
Definition both_aligned (dst src:word 64):=word_and(word_or dst src)(n2w 7)=n2w 0.
Definition memcpy_alignment:=match function_body guestFn_memcpy with Dec _ _ _ (Seq(If g _ _)_)=>g|_=>panLang.Const(n2w 0) end.
Lemma memcpy_alignment_eval {F} (s:state 64 F) dst src:has_word s(strlit "dst")dst ->has_word s(strlit "src")src ->
eval s memcpy_alignment=Some(ValWord(if bool_decide(both_aligned dst src) then (n2w 1:word 64) else n2w 0)).
Proof.
intros D S;let literal:=eval cbv [memcpy_alignment function_body guestFn_memcpy panLang.body] in memcpy_alignment in change memcpy_alignment with literal.
cbn [eval extra.OPT_MMAP];rewrite D,S;unfold both_aligned.
change(Some(ValWord(if bool_decide(word_and(word_or dst(word_or src(n2w 0)))(word_and(n2w 7)word_T)=n2w 0) then (n2w 1:word 64) else n2w 0))=Some(ValWord(if bool_decide(word_and(word_or dst src)(n2w 7)=n2w 0) then (n2w 1:word 64) else n2w 0))).
change(word_and(n2w 7:word 64)word_T) with (n2w 7:word 64).
assert(Eq:word_or src(n2w 0)=src) by(unfold word_or;change(w2n(n2w 0:word 64)) with 0;rewrite N.lor_0_r,n2w_w2n;reflexivity).
rewrite Eq;reflexivity.
Qed.
Theorem unaligned_memcpy_contents {F} (s t:state 64 F) dst src size ret:
~both_aligned dst src ->size+8<dimword 64 ->w2n dst+size<=dimword 64 ->w2n src+size<=dimword 64 ->
(w2n dst+size<=w2n src \/w2n src+size<=w2n dst) ->
has_word s(strlit "dst")dst ->has_word s(strlit "src")src ->has_word s(strlit "n")(n2w size) ->
evaluate(function_body guestFn_memcpy,s)=(Some(panSem.Return ret),t) ->
Qz54c.copy_prefix s t dst src size.
Proof.
intros Mis Fit D S Sep DB SB Len Run;destruct(returned_decl _ _ _ _ _ _ _ Run) as (zero & last & [= <-] & R & ->).
set(entry:=set_var(strlit "i")(ValWord(n2w 0))s) in *.
change(evaluate(Seq(If memcpy_alignment (match function_body guestFn_memcpy with Dec _ _ _ (Seq(If _ p _)_)=>p|_=>panLang.Skip end)panLang.Skip)memcpy_bytes,entry)=(Some(panSem.Return ret),last)) in R.
assert(DE:has_word entry(strlit "dst")dst) by(apply bind_other;[discriminate|exact DB]).
assert(SE:has_word entry(strlit "src")src) by(apply bind_other;[discriminate|exact SB]).
rewrite evaluate_eqn in R;cbn [evaluate_body] in R;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _)) in R;cbn [evaluate_body] in R;
rewrite(memcpy_alignment_eval _ _ _ DE SE) in R.
assert(Z:bool_decide(both_aligned dst src)=false) by(unfold bool_decide;destruct(decide _);congruence).
rewrite Z in R;change(evaluate(memcpy_bytes,entry)=(Some(panSem.Return ret),last)) in R.
assert(C:cursor entry(strlit "i")(strlit "n")0 size) by(split;[apply bind_same|apply bind_other;[discriminate|exact Len]]).
exact(returning_byte_copy s entry last dst src size 0 ret Fit D S Sep (N.le_0_l _)
C DE SE (copy_prefix_empty s dst src) R).
Qed.
End Qz58b.

Module Qz58c.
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
Import Qz11 Qz75 Qzf6 Qz116 Qz1e Qz25 Qz6f Qzeb Qzd Qzb Qz104 Qz145 Qz8a Qzf Qz74 Qz9d Qz119.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1f Qz1b0 Qz10 Qz70 Qz99 Qzc.
Import Qz542 Qz1b2.
Import Qz543 Qz545.
Import Qz547 Qz548 Qz197 Qz8e.
Import Qz549 Qza0 Qz544 Qz54a.
Import byte alignment.
Import Qz551 Qz9c Qz54c.
Lemma word_copy_lanes {F} (s t:state 64 F) de se dst src:
aligned 3 dst ->aligned 3 src ->eval s de=Some(ValWord dst) ->eval s se=Some(ValWord src) ->
evaluate(Store de(panLang.Load One se),s)=(None,t) ->
(forall j,j<8 ->loaded_byte t(byte_offset dst j)=loaded_byte s(byte_offset src j)) /\
(forall a,byte_align a<>dst ->loaded_byte t a=loaded_byte s a).
Proof.
intros AD AS D S Run;destruct(memory s src) as [w] eqn:Cell.
assert(R:eval s(panLang.Load One se)=if classical_dec(pred_set.IN src(memaddrs s)) then Some(ValWord w) else None).
{ cbn [eval];rewrite S;cbn [ValWord mem_load mem_load_f is_wf_shape];destruct(classical_dec _);[rewrite Cell|];reflexivity. }
destruct(classical_dec(pred_set.IN src(memaddrs s))) as [Dom|Bad].
2:{ rewrite evaluate_eqn in Run;cbn [evaluate_body] in Run;rewrite D,R in Run;discriminate Run. }
destruct(stored_word _ _ _ _ _ _ D R Run) as (Dest & Hit & Miss).
destruct(evaluate_invariants _ _ _ _ Run) as (DM & _ & End & _).
split.
- intros j J;unfold byte_offset;rewrite(aligned_byte_read t dst w j AD ltac:(rewrite DM;exact Dest) Hit J),(aligned_byte_read s src w j AS Dom Cell J),End;reflexivity.
- intros a Away;unfold loaded_byte,mem_load_byte;rewrite Miss by exact Away;rewrite DM,End;reflexivity.
Qed.
End Qz58c.

Module Qz58d.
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
Import Qz11 Qz75 Qzf6 Qz116 Qz1e Qz25 Qz6f Qzeb Qzd Qzb Qz104 Qz145 Qz8a Qzf Qz74 Qz9d Qz119.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1f Qz1b0 Qz10 Qz70 Qz99 Qzc.
Import Qz542 Qz1b2.
Import Qz543 Qz545.
Import Qz547 Qz548 Qz197 Qz8e.
Import Qz549 Qza0 Qz544 Qz54a.
Import byte alignment.
Import Qz551 Qz9c Qz54c.
Import Qz58c.
Lemma offset_add base i j:byte_offset (byte_offset base i)j=byte_offset base(i+j).
Proof. unfold byte_offset;rewrite <-WORD_ADD_ASSOC,word_add_n2w;reflexivity. Qed.
Lemma aligned_cell_index a base i: w2n base+i+8<=dimword 64 ->
byte_align a=byte_offset base i ->exists j,j<8 /\a=byte_offset base(i+j).
Proof.
intros Fit E;apply(f_equal w2n) in E;unfold byte_align in E;rewrite w2n_align,byte_offset_value in E by lia.
change(w2n a/8*8=w2n base+i) in E.
exists(w2n a mod 8);pose proof(N.mod_lt(w2n a)8 ltac:(discriminate)) as J;split;[exact J|].
apply word_eq_w2n;rewrite byte_offset_value by lia;pose proof(N.div_mod(w2n a)8 ltac:(discriminate));lia.
Qed.
Theorem advance_word_prefix {F} (initial s t:state 64 F) dst src size i de se:
w2n dst+size<=dimword 64 ->w2n src+size<=dimword 64 ->
(w2n dst+size<=w2n src \/w2n src+size<=w2n dst) ->i+8<=size ->copy_prefix initial s dst src i ->
aligned 3(byte_offset dst i) ->aligned 3(byte_offset src i) ->
eval s de=Some(ValWord(byte_offset dst i)) ->eval s se=Some(ValWord(byte_offset src i)) ->
evaluate(Store de(panLang.Load One se),s)=(None,t) ->copy_prefix initial t dst src(i+8).
Proof.
intros D S Sep Room (Old & Else) AD AS DE SE Run.
destruct(word_copy_lanes _ _ _ _ _ _ AD AS DE SE Run) as (Lanes & Outside).
assert(Cell:forall a,byte_align a=byte_offset dst i ->exists j,j<8 /\a=byte_offset dst(i+j))
by(intros;apply aligned_cell_index;lia || assumption).
split.
- intros j J;destruct(N.lt_ge_cases j i) as [Before|After].
+ rewrite Outside;[apply Old;exact Before|intro E;destruct(Cell _ E) as (k & K & Eq);apply(f_equal w2n) in Eq;rewrite !byte_offset_value in Eq by lia;lia].
+ assert(J':j=i+(j-i)) by lia;pose proof(Lanes(j-i)ltac:(lia)) as Lane;rewrite !offset_add,<-J' in Lane.
rewrite Lane;apply Else;intros k K Eq;apply(f_equal w2n) in Eq;rewrite !byte_offset_value in Eq by lia;lia.
- intros a Away;rewrite Outside;[apply Else;intros k K;apply Away;lia|intro E;destruct(Cell _ E) as (k & K & Eq);apply(Away(i+k)ltac:(lia));exact Eq].
Qed.
End Qz58d.

Module Qz58e.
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
Import Qzd Qzb Qz9d Qz99 Qzf Qzb1 Qzd5 Qz13a Qz20 Qzc Qz22 Qz96 Qzc7.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz54c Qz54b Qz13b Qz8e.
Import alignment.
Import Qz58d Qz588 Qz521.
Lemma aligned_offset base j:aligned 3 base ->j mod 8=0 ->w2n base+j<dimword 64 ->aligned 3(byte_offset base j).
Proof. intros A J Fit;apply aligned_iff in A;apply aligned_iff;change(w2n base mod 8=0) in A;
change(w2n(byte_offset base j) mod 8=0);rewrite byte_offset_value by exact Fit;rewrite N.Div0.add_mod,A,J;reflexivity. Qed.
Fixpoint word_copy_block (remaining:nat)(offset step:N):prog 64:=
match remaining with
|O=>Assign Local(strlit "i")(increment(strlit "i")(n2w step))
|S n=>Seq(Store(copy_address offset)(panLang.Load One(source_address offset)))(word_copy_block n (offset+8) step)
end.
Lemma run_word_block {F} count k step (initial s t:state 64 F) dst src i size:
w2n dst+size<=dimword 64 ->w2n src+size<=dimword 64 ->(w2n dst+size<=w2n src \/w2n src+size<=w2n dst) ->
aligned 3 dst ->aligned 3 src ->(i+k) mod 8=0 ->i+k+8*N.of_nat count<=size ->Qz54c.copy_prefix initial s dst src (i+k) ->
has_word s(strlit "dst")dst ->has_word s(strlit "src")src ->has_word s(strlit "i")(n2w i) ->
evaluate(word_copy_block count k step,s)=(None,t) ->
Qz54c.copy_prefix initial t dst src (i+k+8*N.of_nat count).
Proof.
revert s k;induction count as [|count IH];intros s k D S Sep AD AS Off Bound Prefix DB SB I Run.
- cbn [word_copy_block] in Run;destruct(assignment_state _ _ _ _ Run) as (val & Eq & ->);change(Qz54c.copy_prefix initial s dst src(i+k+0));rewrite N.add_0_r;exact Prefix.
- cbn [word_copy_block] in Run;destruct(seq_done _ _ _ _ Run) as (u & Store & Tail).
assert(Next:Qz54c.copy_prefix initial u dst src ((i+k)+8)).
{ eapply(advance_word_prefix initial s u dst src size (i+k));[exact D|exact S|exact Sep|lia|exact Prefix|apply aligned_offset;assumption || lia|apply aligned_offset;assumption || lia|
exact(copy_address_eval _ _ _ _ DB I)|exact(source_address_eval _ _ _ _ SB I)|exact Store]. }
assert(Loc:forall key val,has_word s key val ->has_word u key val).
{ intros key val Value;unfold has_word;rewrite(proj1(store_keeps_bindings _ _ _ _ Store));exact Value. }
replace(i+k+8*N.of_nat (Datatypes.S count)) with (i+(k+8)+8*N.of_nat count) by lia.
apply(IH u (k+8) D S Sep AD AS ltac:(lia) ltac:(lia));[replace(i+(k+8)) with (i+k+8) by lia;exact Next|apply Loc;exact DB|apply Loc;exact SB|apply Loc;exact I|exact Tail].
Qed.
End Qz58e.

Module Qz58f.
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
Import Qzd Qzb Qz9d Qz99 Qzf Qzb1 Qzd5 Qz13a Qz20 Qzc Qz22 Qz96 Qzc7.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz54c Qz54b Qz13b Qz8e.
Import Qz58e.
Import alignment.
Lemma word_loop_contents {F} (initial s t:state 64 F) dst src size i count d:
d=8*N.of_nat count ->0<d ->aligned 3 dst ->aligned 3 src ->size+d<dimword 64 ->
w2n dst+size<=dimword 64 ->w2n src+size<=dimword 64 ->(w2n dst+size<=w2n src \/w2n src+size<=w2n dst) ->
let p:=word_copy_block count 0 d in
store_body p=true ->counter_effect(strlit "i")p=Some d ->counter_effect(strlit "n")p=Some 0 ->
counter_effect(strlit "dst")p=Some 0 ->counter_effect(strlit "src")p=Some 0 ->
i mod 8=0 ->i<=size ->cursor s(strlit "i")(strlit "n")i size ->has_word s(strlit "dst")dst ->has_word s(strlit "src")src ->
Qz54c.copy_prefix initial s dst src i ->
evaluate(While(chunk_guard(strlit "i")(strlit "n")d true)p,s)=(None,t) ->
exists j,j mod 8=0 /\j<=size /\size<j+d /\cursor t(strlit "i")(strlit "n")j size /\has_word t(strlit "dst")dst /\
has_word t(strlit "src")src /\Qz54c.copy_prefix initial t dst src j.
Proof.
intros Size Pos AD AS Fit D S Sep p Ordinary Step Len Out Inp.
remember(size-i) as remaining;revert i Heqremaining s;induction remaining as [rem IH] using(well_founded_induction N.lt_wf_0).
intros i -> s Off Bound Cur DB SB Prefix Run;rewrite evaluate_eqn in Run;cbn [evaluate_body] in Run.
rewrite(chunk_guard_eval _ _ _ _ true i size Cur Bound Fit ltac:(discriminate)) in Run.
destruct(N.leb_spec(i+d)size) as [Go|Stop].
2:{ injection Run as <-;exists i;split;[exact Off|auto 8 with arith]. }
destruct(clock s=?0);[discriminate Run|];rewrite fix_clock_evaluate in Run.
destruct(evaluate(p,dec_clock s)) as [[r|] u] eqn:Body.
{ pose proof(stores_finish p (dec_clock s) Ordinary) as R;rewrite Body in R;destruct r;contradiction || discriminate Run. }
destruct Cur as (I & N);pose proof(run_word_block count 0 d initial (dec_clock s) u dst src i size D S Sep AD AS ltac:(rewrite N.add_0_r;exact Off) ltac:(lia)
ltac:(rewrite N.add_0_r;exact Prefix) DB SB I Body) as New;rewrite N.add_0_r,<-Size in New.
pose proof(counter_effect_sound _ _ _ Step (dec_clock s) _ I) as I';rewrite Body in I';cbn [effect_post] in I';rewrite word_add_n2w in I'.
assert(Keep:forall key w,counter_effect key p=Some 0 ->has_word s key w ->has_word u key w).
{ intros k w C V;pose proof(counter_effect_sound _ _ _ C (dec_clock s) _ V) as Q;rewrite Body in Q;cbn [effect_post] in Q;rewrite(proj1 WORD_ADD_0) in Q;exact Q. }
exact(IH (size-(i+d)) ltac:(lia) (i+d) eq_refl u ltac:(lia) Go (conj I' (Keep _ _ Len N))(Keep _ _ Out DB)(Keep _ _ Inp SB) New Run).
Qed.
End Qz58f.

Module Qz590.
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
Import Qzd Qzb Qz9d Qz99 Qzf Qzb1 Qzd5 Qz13a Qz20 Qzc Qz22 Qz96 Qzc7.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz54c Qz54b Qz13b Qz8e.
Import Qz588.
Import Qz589.
Import Qz58a Qz197 Qz545 Qz559.
Import alignment.
Import Qz58b Qz58f Qz58e Qz15e.
Lemma aligned_copy_operands dst src:both_aligned dst src ->aligned 3 dst /\aligned 3 src.
Proof.
unfold both_aligned;rewrite WORD_RIGHT_AND_OVER_OR;intro H;destruct(word_or_zero _ _ H) as (L & R).
assert(A:forall x:word 64,word_and x(n2w 7)=n2w 0 ->aligned 3 x).
{ intros x E;apply aligned_iff;change(w2n x mod 8=0);unfold word_and in E;
change(w2n(n2w 7:word 64)) with (N.ones 3) in E;rewrite N.land_ones in E;apply(f_equal w2n) in E;rewrite w2n_n2w in E;
change((w2n x mod 8) mod dimword 64=0) in E;rewrite N.mod_small in E;[exact E|pose proof(N.mod_lt(w2n x)8 ltac:(discriminate));change(dimword 64) with 18446744073709551616;lia]. }
split;auto.
Qed.
Theorem memcpy_contents {F} (s t:state 64 F) dst src size ret:
size+32<dimword 64 ->w2n dst+size<=dimword 64 ->w2n src+size<=dimword 64 ->
(w2n dst+size<=w2n src \/w2n src+size<=w2n dst) ->
has_word s(strlit "dst")dst ->has_word s(strlit "src")src ->has_word s(strlit "n")(n2w size) ->
evaluate(function_body guestFn_memcpy,s)=(Some(panSem.Return ret),t) ->
Qz54c.copy_prefix s t dst src size.
Proof.
intros Fit D S Sep DB SB Len Run;destruct(decide(both_aligned dst src)) as [Align|Mis].
2:{ exact(unaligned_memcpy_contents s t dst src size ret Mis ltac:(lia) D S Sep DB SB Len Run). }
destruct(aligned_copy_operands _ _ Align) as (AD & AS).
destruct(returned_decl _ _ _ _ _ _ _ Run) as (zero & last & [= <-] & R & ->).
set(entry:=set_var(strlit "i")(ValWord(n2w 0))s) in *.
set(loop:=fun n d=>While(chunk_guard(strlit "i")(strlit "n")d true)(word_copy_block n 0 d)).
change(evaluate(Seq(If memcpy_alignment (Seq(loop 4%nat 32)(loop 1%nat 8))panLang.Skip)memcpy_bytes,entry)=(Some(panSem.Return ret),last)) in R.
assert(DE:has_word entry(strlit "dst")dst) by(apply bind_other;[discriminate|exact DB]).
assert(SE:has_word entry(strlit "src")src) by(apply bind_other;[discriminate|exact SB]).
assert(C:cursor entry(strlit "i")(strlit "n")0 size) by(split;[apply bind_same|apply bind_other;[discriminate|exact Len]]).
rewrite evaluate_eqn in R;cbn [evaluate_body] in R;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _)) in R;cbn [evaluate_body] in R;
rewrite(memcpy_alignment_eval _ _ _ DE SE) in R.
assert(Z:bool_decide(both_aligned dst src)=true) by(apply bool_decide_spec;exact Align);rewrite Z in R.
cbn [ValWord] in R;change(negb(bool_decide((n2w 1:word 64)=n2w 0))) with true in R;cbn iota in R.
destruct(evaluate(Seq(loop 4%nat 32)(loop 1%nat 8),entry)) as [[res|] u] eqn:W.
- injection R as -> _;destruct(seq_return_after _ _ _ _ _ (copy_loop_no_return _ (word_copy_block 4 0 32) eq_refl) W) as (m & _ & Bad);exfalso;exact(copy_loop_no_return _ (word_copy_block 1 0 8) eq_refl _ _ _ Bad).
- destruct(seq_done _ _ _ _ W) as (v & Big & Small).
destruct(word_loop_contents s entry v dst src size 0 4 32 eq_refl ltac:(lia) AD AS Fit D S Sep
eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl (N.le_0_l _) C DE SE (copy_prefix_empty _ _ _) Big)
as (i & I & Bound & _ & Ci & Di & Si & Pi).
destruct(word_loop_contents s v u dst src size i 1 8 eq_refl ltac:(lia) AD AS ltac:(lia) D S Sep
eq_refl eq_refl eq_refl eq_refl eq_refl I Bound Ci Di Si Pi Small)
as (j & _ & J & _ & Cj & Dj & Sj & Pj).
exact(returning_byte_copy s u last dst src size j ret ltac:(lia) D S Sep J Cj Dj Sj Pj R).
Qed.
End Qz590.

Module Qz591.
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
Import Qzd Qzb Qz9d Qz99 Qzf Qzb1 Qzd5 Qz13a Qz20 Qzc Qz22 Qz96 Qzc7.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz13b Qzd5 Qz6f Qzeb Qzfb Qz119 Qz18d Qz199 Qz191 Qz19a Qzc4 Qz12c.
Import Qz19d Qz590 Qz54c Qz545 Qz559.
Lemma copy_call_contents {F} (s t:state 64 F) de se len dst src size:
code s=guest_table ->eval s de=Some(ValWord dst) ->eval s se=Some(ValWord src) ->eval s len=Some(ValWord(n2w size)) ->
size+32<dimword 64 ->w2n dst+size<=dimword 64 ->w2n src+size<=dimword 64 ->
(w2n dst+size<=w2n src \/ w2n src+size<=w2n dst) ->
evaluate(copy_call de se len,s)=(None,t) ->Qz54c.copy_prefix s t dst src size.
Proof.
intros C D S Len Fit DR SR Sep E;unfold copy_call in E;rewrite evaluate_eqn in E;cbn [evaluate_body extra.OPT_MMAP] in E.
rewrite D,S,Len in E;cbn [option.OPTION_BIND Basics.compose] in E;unfold lookup_code in E;rewrite C,(proj2 scan_code_lookup) in E;destruct (_ && _)%bool in E;try discriminate E.
destruct (clock s=?0) in E;try discriminate E;rewrite fix_clock_evaluate in E.
lazymatch type of E with context[evaluate(_,?st)]=>set (entry:=st) in E end.
destruct (evaluate(function_body guestFn_memcpy,entry)) as [[r|] u] eqn:R;try discriminate E;destruct r;try discriminate E.
destruct (negb _) in E;try discriminate E;injection E as <-.
exact(memcpy_contents entry u dst src size _ Fit DR SR Sep eq_refl eq_refl eq_refl R).
Qed.
Definition slot_address keys (idx:word 64) stride:=byte_offset keys(w2n idx*stride).
Theorem leaf_copy_contents {F} (s t:state 64 F) tab keys idx stride size key:
code s=guest_table ->has_word s(strlit "t")tab ->has_word s(strlit "key")key ->
memaddrs s(tab+n2w 32)%w ->gas_cell s tab 32=Word keys ->
has_word s(strlit "n")idx ->has_word s(strlit "stride")(n2w stride) ->has_word s(strlit "klen")(n2w size) ->
size+32<dimword 64 ->w2n(slot_address keys idx stride)+size<=dimword 64 ->w2n key+size<=dimword 64 ->
(w2n(slot_address keys idx stride)+size<=w2n key \/w2n key+size<=w2n(slot_address keys idx stride)) ->
evaluate(leaf_copy,s)=(None,t) ->Qz54c.copy_prefix s t (slot_address keys idx stride)key size.
Proof.
intros C T K Dom H I Str L Fit DR SR Sep Run;eapply(copy_call_contents s t leaf_copy_dest (Var Local(strlit "key"))(Var Local(strlit "klen")) (slot_address keys idx stride) key size C);[|exact K|exact L|exact Fit|exact DR|exact SR|exact Sep|exact Run].
unfold leaf_copy_dest;cbn [eval extra.OPT_MMAP];rewrite(header_read_at _ _ _ _ T Dom H),I,Str.
change(Some(ValWord(keys+(idx*n2w stride+n2w 0))%w)=Some(ValWord(slot_address keys idx stride))).
unfold slot_address,byte_offset;rewrite(proj1 WORD_ADD_0),<-(n2w_w2n idx) at 1;rewrite word_mul_n2w;reflexivity.
Qed.
End Qz591.

Module Qz592.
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
Import Qz584 Qz1c1 Qz1b3 Qza0.




Import Qz55a Qz582 Qz587 Qz591 Qz559.
Definition routed_index {F} (s:state 64 F) tab nodes order root size current cap live tag stored:=
indexed_rollback_table s tab nodes order root(n2w size)current cap live tag /\
partitioned_keys s nodes live tag stored(n2w(size*8)) /\shared_key_prefix s nodes live tag stored(n2w(size*8)).
End Qz592.

Module Qz593.
Import Base Classical.
Import words.
Import lemmas.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem.
Import Qz1c2 Qz1c3 Qz1bd Qz1a0 Qzd Qz12c Qzc4 Qzb Qz191 Qz195 Qz197 Qzb0 Qz9c Qz8a Qz99 Qz199.
Open Scope N_scope.
Local Opaque evaluate.

Definition existing_value_address : exp 64 :=
Op Add [table_arg 40;Panop Mul [Var Local(strlit "leaf");panLang.Const(n2w 32)];panLang.Const(n2w 8)].

Lemma update_existing_header {F} (s t:state 64 F) tab nodes order cap idx value ret :
array_ranges tab nodes order cap -> w2n idx<=cap ->
eval s (table_arg 40)=Some(ValWord nodes) -> has_word s (strlit "leaf") idx ->
eval s (Var Local(strlit "value"))=Some(Val value) ->
evaluate(update_existing,s)=(Some(panSem.Return ret),t) ->
memaddrs t=memaddrs s /\ forall off,off<88 -> gas_cell t tab off=gas_cell s tab off.
Proof.
intros (Low & Room & End) Id Nodes Leaf V Run.
change (evaluate(Seq (Store existing_value_address (Var Local(strlit "value")))
(panLang.Return (panLang.Const(n2w 0))),s)=(Some(panSem.Return ret),t)) in Run.
destruct (return_after_store _ _ _ _ _ _ Run) as (u & Write & Done).
rewrite evaluate_eqn in Done;cbn [evaluate_body eval] in Done;
destruct (_<=?_) in Done;[injection Done as _ <-|discriminate Done].
assert (A:eval s existing_value_address=Some(ValWord(node_field_word nodes idx (n2w 8)))).
{ unfold existing_value_address.
cbn [eval extra.OPT_MMAP];rewrite Nodes,Leaf;reflexivity. }
assert (B:w2n tab+88<=w2n(node_field_word nodes idx (n2w 8))).
{ rewrite (bounded_node_field _ _ _ cap);[lia|pose proof(w2n_lt order);lia|exact Id|reflexivity]. } exact (proj2(header_frame_store _ _ _ _ _ _ _ A V B Write)).
Qed.
End Qz593.

Module Qz594.
Import Base Classical.
Import words.
Import lemmas.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Qz1c2 Qz1c3 Qz1bd Qz1a0 Qzd Qz12c Qzc4 Qzb Qz191 Qz195 Qz197 Qzb0 Qz9c Qz8a Qz99 Qz199.
Open Scope N_scope.
Local Opaque evaluate.

Import Qz593 Qz1ba Qz198.
Lemma update_existing_footprint {F} (s t:state 64 F) nodes idx value ret :
eval s (table_arg 40)=Some(ValWord nodes) -> has_word s (strlit "leaf") idx ->
eval s (Var Local(strlit "value"))=Some(Val value) ->
evaluate(update_existing,s)=(Some(panSem.Return ret),t) ->
memaddrs t=memaddrs s /\forall p,p<>node_field_word nodes idx(n2w 8) ->memory t p=memory s p.
Proof.
intros Nodes Leaf V Run.
change (evaluate(Seq (Store existing_value_address (Var Local(strlit "value")))
(panLang.Return (panLang.Const(n2w 0))),s)=(Some(panSem.Return ret),t)) in Run.
destruct (return_after_store _ _ _ _ _ _ Run) as (u & Write & Done).
rewrite evaluate_eqn in Done;cbn [evaluate_body eval] in Done;
destruct (_<=?_) in Done;[injection Done as _ <-|discriminate Done].
assert (A:eval s existing_value_address=Some(ValWord(node_field_word nodes idx (n2w 8)))).
{ unfold existing_value_address.
cbn [eval extra.OPT_MMAP];rewrite Nodes,Leaf;reflexivity. }
split;[exact(proj1(evaluate_invariants _ _ _ _ Write))|exact(store_scalar_other _ _ _ _ _ _ A V Write)].
Qed.

Theorem update_existing_ordered {F} (s t:state 64 F) tab nodes order cap idx value ret bits (live:word 64->Prop) tag :
array_ranges tab nodes order cap -> w2n idx<=cap -> (forall i,live i ->w2n i<=cap) ->
tag idx=bits ->ordered_nodes s nodes bits live tag ->
eval s (table_arg 40)=Some(ValWord nodes) -> has_word s (strlit "leaf") idx ->
eval s (Var Local(strlit "value"))=Some(Val value) ->
evaluate(update_existing,s)=(Some(panSem.Return ret),t) ->ordered_nodes t nodes bits live tag.
Proof.
intros (Low & Room & End) Ix Bound Leaf Order Nodes Binding Value Run.
destruct(update_existing_footprint _ _ _ _ _ _ Nodes Binding Value Run) as (Dom & Mem).
assert(Fit:w2n nodes+(cap+1)*32<=dimword 64) by (pose proof(w2n_lt order);lia).
assert(Keep:forall i off w,live i ->off<32 ->(i<>idx \/ off<>8) ->
valid_field s nodes i off w -> valid_field t nodes i off w).
{ intros i off w Alive Small Dist [V D];unfold valid_field,node_link in *;rewrite Dom;split;[|exact D].
rewrite Mem;[exact V|]. intro Eq;apply(f_equal w2n) in Eq.
assert(O:w2n(n2w off:word 64)=off) by (rewrite w2n_n2w;apply N.mod_small;change (dimword 64) with 18446744073709551616;lia).
rewrite (bounded_node_field nodes i (n2w off) cap Fit (Bound i Alive) ltac:(rewrite O;exact Small)),
(bounded_node_field nodes idx (n2w 8) cap Fit Ix ltac:(reflexivity)),O in Eq.
change(w2n(n2w 8:word 64)) with 8 in Eq.
assert(Ei:w2n i=w2n idx) by lia. apply (f_equal (@n2w 64)) in Ei;rewrite !n2w_w2n in Ei;subst idx;destruct Dist as [Ne|Ne];[contradiction|apply Ne;lia]. }
intros i Alive;destruct(Order i Alive) as (V & Width & Edges).
split.
- apply (Keep i 24 (tag i) Alive);[reflexivity|right;discriminate|exact V].
- split;[exact Width|].
intros Internal;destruct(Edges Internal) as (l & h & VL & VH & Links).
exists l,h;split;[apply (Keep i 8 l Alive ltac:(reflexivity));[left;intro E;subst i;exact(Internal Leaf)|exact VL]|].
split;[apply (Keep i 16 h Alive ltac:(reflexivity));[right;discriminate|exact VH]|exact Links].
Qed.
End Qz594.

Module Qz595.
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
Import Qz537 Qz198.
Import Qz55c Qz55e.
Import Qz55f.
Import Qz53d Qz560.
Import Qz561 Qz540 Qz523 Qz51f Qz524 Qz1c0.
Import Qz584 Qz1c1 Qz1b3 Qza0.




Import Qz55a Qz582 Qz587 Qz591 Qz559.
Import Qz55d Qz52e.
Section Transport.
Context {F G:Type} (s:state 64 F)(t:state 64 G)(nodes relocated bits:word 64)(live:word 64->Prop)(tag:word 64->word 64).
Hypothesis tree:ordered_nodes s nodes bits live tag.
Definition link_frame:=forall i (side:bool),live i ->tag i<>bits ->
node_word t relocated i(if side then 16 else 8)=node_word s nodes i(if side then 16 else 8).
Lemma internal_child_live i (side:bool):live i ->tag i<>bits ->live(node_word s nodes i(if side then 16 else 8)).
Proof.
intros L N;destruct(tree i L) as (_ & _ & Edges);destruct(Edges N) as (l & h & Lf & Hf & LL & LH & _).
destruct side;[rewrite(link_value _ _ _ _ _ (proj1 Hf))|rewrite(link_value _ _ _ _ _ (proj1 Lf))];assumption.
Qed.
Lemma transport_descendant i j:link_frame ->below t relocated tag bits i j ->live i ->
live j /\below s nodes tag bits i j.
Proof.
intros Same Path;induction Path as [v|v side c leaf Internal Edge Rest IH];intro Live.
- split;[exact Live|apply below_self].
- rewrite(Same v side Live Internal) in Edge;subst c.
destruct(IH(internal_child_live v side Live Internal)) as (End & Old).
split;[exact End|eapply below_child;[exact Internal|reflexivity|exact Old]].
Qed.
Theorem transport_key_invariants stored new_stored:link_frame ->
(forall leaf q,live leaf ->tag leaf=bits ->w2n q<w2n bits ->key_bit t(new_stored leaf)q=key_bit s(stored leaf)q) ->
partitioned_keys s nodes live tag stored bits ->shared_key_prefix s nodes live tag stored bits ->
partitioned_keys t relocated live tag new_stored bits /\shared_key_prefix t relocated live tag new_stored bits.
Proof.
intros Same Keys Part Prefix;split.
- intros i side leaf Live Internal Leaf Path.
rewrite(Same i side Live Internal) in Path.
destruct(transport_descendant _ _ Same Path (internal_child_live i side Live Internal)) as (Valid & Old).
destruct(tree i Live) as (_ & Bound & _).
assert(Strict:w2n(tag i)<w2n bits) by(destruct(N.eq_dec(w2n(tag i))(w2n bits));[exfalso;apply Internal;apply word_eq_w2n;assumption|lia]).
rewrite(Keys leaf (tag i) Valid Leaf Strict);exact(Part i side leaf Live Internal Leaf Old).
- intros i x y Live X Y PX PY q Q.
destruct(transport_descendant _ _ Same PX Live) as (LX & AX);destruct(transport_descendant _ _ Same PY Live) as (LY & AY).
pose proof(proj1(proj2(tree i Live))) as Bound;rewrite(Keys x q LX X ltac:(lia)),(Keys y q LY Y ltac:(lia)).
exact(Prefix i x y Live X Y AX AY q Q).
Qed.
End Transport.
End Qz595.

Module Qz596.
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
Import Qz1a0 Qz19b Qz96 Qz9b Qz9c Qz9d Qz99 Qzc7 Qzc4 Qz8a Qzf Qzd Qz19d Qz199 Qzb4 Qz197 Qz22 Qz136 Qz1b8 Qzfe Qzd5.
Import Qz19c Qzd6 Qz1b5 Qz1b6 Qz1b9.
Import Qz1ba.
Import Qz1bb Qz1b7.
Import Qz195 Qz19a.
Import Qz1bd Qz1bc.
Import Qz1be Qz1bf.
Import Qz1c0 Qz511 Qz512.
Import Qz11 Qz1f.
Import Qz513 Qz198 Qz516.
Import Qz53e Qz53d.
Import alignment.
Import Qz531 Qz591 Qz54c Qz545.
Theorem leaf_record_keeps_key_array {F} (s t:state 64 F) tab nodes idx bytes value pos order cap ret:
array_ranges tab nodes order cap ->w2n idx<=cap ->w2n pos<=cap ->
has_word s(strlit "t")tab ->has_word s(strlit "n")idx ->has_word s(strlit "klen")bytes ->
FLOOKUP(locals s)(strlit "value")=Some(Val value) ->
leaf_table_slot s tab 40 nodes ->leaf_table_slot s tab 24 pos ->leaf_table_slot s tab 48 order ->
evaluate(leaf_after_copy,s)=(Some(panSem.Return ret),t) ->
forall a,w2n tab+88<=w2n a ->w2n a<w2n nodes ->loaded_byte t a=loaded_byte s a.
Proof.
intros Layout BI BP T I K V Ns Count Ord Run a Low High.
pose proof(leaf_after_copy_other _ _ _ _ _ _ _ _ _ _ _ Layout BI BP T I K V Ns Count Ord Run) as Keep.
destruct Layout as (_ & Room & Limit);pose proof(w2n_lt order) as OF.
assert(Lane:w2n(byte_align a)=w2n a/8*8) by(unfold byte_align;rewrite w2n_align;reflexivity).
assert(Stay:memory t(byte_align a)=memory s(byte_align a)).
{ apply Keep.
- intros (off & In & Eq);cbn [List.In] in In;assert(B:w2n(n2w off:word 64)<32)
by(repeat destruct In as [<-|In];try contradiction;reflexivity).
apply(f_equal w2n) in Eq;rewrite(bounded_node_field nodes idx _ cap ltac:(lia) BI B) in Eq;lia.
- intro Eq;apply(f_equal w2n) in Eq;rewrite(order_slot_unsigned _ _ _ Limit BP) in Eq;lia.
- intro Eq;apply(f_equal w2n) in Eq;rewrite(frame_slot_offset tab 24 ltac:(pose proof(w2n_lt a);lia)) in Eq;lia. }
destruct(evaluate_invariants _ _ _ _ Run) as (Domain & _ & Endian & _).
unfold loaded_byte,mem_load_byte;rewrite Stay,Domain,Endian;reflexivity.
Qed.
End Qz596.

Module Qz597.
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
Import Qz1a0 Qz19b Qz96 Qz9b Qz9c Qz9d Qz99 Qzc7 Qzc4 Qz8a Qzf Qzd Qz19d Qz199 Qzb4 Qz197 Qz22 Qz136 Qz1b8 Qzfe Qzd5.
Import Qz19c Qzd6 Qz1b5 Qz1b6 Qz1b9.
Import Qz1ba.
Import Qz1bb Qz1b7.
Import Qz195 Qz19a.
Import Qz1bd Qz1bc.
Import Qz1be Qz1bf.
Import Qz1c0 Qz511 Qz512.
Import Qz11 Qz1f.
Import Qz513 Qz198 Qz516.
Import Qz53e Qz53d.
Import Qz54c Qz591 Qz596 Qz545.
Theorem constructed_leaf_keys {F} (s t:state 64 F) tab idx size stride keys nodes order pos cap value key ret:
code s=guest_table -> has_word s (strlit "t") tab -> has_word s (strlit "n") idx ->
has_word s(strlit "key")key ->w2n key+size<=dimword 64 ->
(w2n(slot_address keys idx stride)+size<=w2n key \/w2n key+size<=w2n(slot_address keys idx stride)) ->
FLOOKUP (locals s) (strlit "value")=Some(Val value) ->
leaf_array_layout s tab idx size stride keys nodes order pos cap ->
evaluate(leaf_after_node,s)=(Some(panSem.Return ret),t) ->
(forall j,j<size ->loaded_byte t(byte_offset(slot_address keys idx stride)j)=loaded_byte s(byte_offset key j)) /\
(forall a,w2n keys<=w2n a ->w2n a<w2n nodes ->(forall j,j<size ->a<>byte_offset(slot_address keys idx stride)j) ->loaded_byte t a=loaded_byte s a).
Proof.
intros Code T I K SR Sep V (Ranges & Ix & Bound & Low & Room & Small & Len & Str & Key & Nodes & Count & Ord) Run.
destruct (returned_decl _ _ _ _ _ _ _ Run) as (len & last & Read & Tail & ->).
rewrite (header_read_at _ _ _ _ T (proj1 Len) (proj2 Len)) in Read;injection Read as <-.
set (one:=set_var (strlit "klen") (ValWord(n2w size)) s) in *.
assert (T1:has_word one (strlit "t") tab) by (apply bind_other;[discriminate|exact T]).
destruct (returned_decl _ _ _ _ _ _ _ Tail) as (w & fin & Read & Body & ->).
rewrite (header_read_at _ _ _ _ T1 (proj1 Str) (proj2 Str)) in Read;injection Read as <-.
set (two:=set_var (strlit "stride") (ValWord(n2w stride)) one) in *.
assert (T2:has_word two (strlit "t") tab) by (apply bind_other;[discriminate|exact T1]).
assert (I2:has_word two (strlit "n") idx) by (repeat (apply bind_other;[discriminate|]);exact I).
assert (K2:has_word two (strlit "klen") (n2w size)) by (apply bind_other;[discriminate|apply bind_same]).
destruct (seq_return_after _ _ _ _ _ (frame_statement_exit leaf_copy eq_refl) Body) as (u & Copy & Stores).
assert (Id:has_word two (strlit "n") (n2w(w2n idx))) by (now rewrite n2w_w2n).
destruct (leaf_key_copy two u tab keys nodes (w2n idx) stride size Code T2 (proj1 Key) (proj2 Key) Id (bind_same _ _ _) K2 Low Room ltac:(pose proof(w2n_lt nodes);lia) Small Copy) as (Lu & Hu & Upper & _).
pose proof (proj1(evaluate_invariants _ _ _ _ Copy)) as Du.
assert (Slots:forall f x,f+8<=88 -> leaf_table_slot s tab f x -> leaf_table_slot u tab f x).
{ intros f x B (D & C);split;[rewrite Du|rewrite Hu by exact B];assumption. }
assert (Vu:FLOOKUP (locals u) (strlit "value")=Some(Val value)) by (rewrite Lu;unfold two,one;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact V).
assert(Addr:w2n(slot_address keys idx stride)=w2n keys+w2n idx*stride)
by(unfold slot_address;apply byte_offset_value;pose proof(w2n_lt nodes);lia).
assert(Key2:has_word two(strlit "key")key) by(repeat(apply bind_other;[discriminate|]);exact K).
destruct(leaf_copy_contents two u tab keys idx stride size key Code T2 Key2 (proj1 Key)(proj2 Key) I2
(bind_same _ _ _) K2 Small ltac:(rewrite Addr;pose proof(w2n_lt nodes);lia) SR Sep Copy) as (Copied & Rest).
pose proof(leaf_record_keeps_key_array u fin tab nodes idx(n2w size)value pos order cap ret Ranges Ix Bound
ltac:(unfold has_word;rewrite Lu;exact T2) ltac:(unfold has_word;rewrite Lu;exact I2) ltac:(unfold has_word;rewrite Lu;exact K2) Vu
(Slots 40 _ ltac:(lia) Nodes)(Slots 24 _ ltac:(lia) Count)(Slots 48 _ ltac:(lia) Ord) Stores) as Preserve.
split.
- intros j J;set(a:=byte_offset(slot_address keys idx stride)j).
assert(Where:w2n a=w2n keys+w2n idx*stride+j) by(unfold a;rewrite byte_offset_value,Addr;pose proof(w2n_lt nodes);lia).
change(loaded_byte fin a=loaded_byte two(byte_offset key j));rewrite Preserve by lia;exact(Copied j J).
- intros a Lo Hi Outside;change(loaded_byte fin a=loaded_byte two a);rewrite Preserve by lia;exact(Rest a Outside).
Qed.
End Qz597.

Module Qz598.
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
Import Qz1a0 Qz19b Qz96 Qz9b Qz9c Qz9d Qz99 Qzc7 Qzc4 Qz8a Qzf Qzd Qz19d Qz199 Qzb4 Qz197 Qz22 Qz136 Qz1b8 Qzfe Qzd5.
Import Qz19c Qzd6 Qz1b5 Qz1b6 Qz1b9.
Import Qz1ba.
Import Qz1bb Qz1b7.
Import Qz195 Qz19a.
Import Qz1bd Qz1bc.
Import Qz1be Qz1bf.
Import Qz1c0 Qz511 Qz512.
Import Qz11 Qz1f.
Import Qz513 Qz198 Qz516.
Import Qz53e Qz53d.
Import Qz54c Qz591 Qz596 Qz545.
Import Qz597 Qz559.
Lemma slot_lane_value keys idx stride j:
w2n keys+w2n idx*stride+j<dimword 64 ->
w2n(byte_offset(slot_address keys idx stride)j)=w2n keys+w2n idx*stride+j.
Proof.
intros Fit;unfold slot_address;assert(B:w2n(byte_offset keys(w2n idx*stride))=w2n keys+w2n idx*stride) by(apply byte_offset_value;lia).
rewrite byte_offset_value,B;lia.
Qed.
Theorem constructed_leaf_bits {F} (s t:state 64 F) tab idx size stride keys nodes order pos cap value key ret:
code s=guest_table ->has_word s(strlit "t")tab ->has_word s(strlit "n")idx ->has_word s(strlit "key")key ->
w2n key+size<=dimword 64 ->(w2n(slot_address keys idx stride)+size<=w2n key \/w2n key+size<=w2n(slot_address keys idx stride)) ->
FLOOKUP(locals s)(strlit "value")=Some(Val value) ->leaf_array_layout s tab idx size stride keys nodes order pos cap ->
size<=stride ->evaluate(leaf_after_node,s)=(Some(panSem.Return ret),t) ->
forall bit,w2n bit<size*8 ->
key_bit t(slot_address keys idx stride)bit=key_bit s key bit /\
forall old,old<>idx ->w2n keys+w2n old*stride+size<=w2n nodes ->
key_bit t(slot_address keys old stride)bit=key_bit s(slot_address keys old stride)bit.
Proof.
intros Code T I K SR Sep V Layout Width Run bit Small.
destruct(constructed_leaf_keys _ _ _ _ _ _ _ _ _ _ _ _ _ _ Code T I K SR Sep V Layout Run) as (Copy & Other).
destruct Layout as (_ & _ & _ & Header & Room & _);pose proof(w2n_lt nodes) as End.
set(j:=w2n bit/8);assert(J:j<size) by(unfold j;apply N.div_lt_upper_bound;lia).
unfold key_bit;fold j;change (slot_address keys idx stride+n2w j)%w with (byte_offset(slot_address keys idx stride)j);rewrite(Copy j J);split;[reflexivity|].
intros old Diff OldRoom;set(a:=byte_offset(slot_address keys old stride)j).
change(loaded_byte t(slot_address keys old stride+n2w j)%w) with (loaded_byte t a);change(loaded_byte s(slot_address keys old stride+n2w j)%w) with (loaded_byte s a).
assert(A:w2n a=w2n keys+w2n old*stride+j) by(unfold a;apply slot_lane_value;lia).
rewrite Other;try lia;[reflexivity|].
intros k Bound Eq;apply(f_equal w2n) in Eq;rewrite A,slot_lane_value in Eq by lia.
assert(Ne:w2n old<>w2n idx) by(intro E;apply Diff;apply word_eq_w2n;exact E).
destruct(N.lt_ge_cases(w2n old)(w2n idx));nia.
Qed.
End Qz598.

Module Qz599.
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
Import Qz536 Qz531 Qz52e Qz518.
Import Qz1c3 Qz537 Qz594 Qz593 Qz1c2 Qz199.
Lemma update_existing_indexed {F} (s t:state 64 F) tab nodes order root bytes count cap live tag idx value ret :
indexed_rollback_table s tab nodes order root bytes count cap live tag ->
live idx ->tag idx=(bytes*n2w 8)%w ->
has_word s(strlit "t")tab ->has_word s(strlit "leaf")idx ->eval s(Var Local(strlit "value"))=Some(Val value) ->
evaluate(update_existing,s)=(Some(panSem.Return ret),t) ->
indexed_rollback_table t tab nodes order root bytes count cap live tag.
Proof.
intros (R & Cap & Len & Count & Ns & Ord & Root & (Tree & Live & B & Parents) & Order) Li Tag T I V Run.
pose proof(header_read_at _ _ _ _ T (proj1 Ns)(proj2 Ns)) as Read.
pose proof(update_existing_ordered s t tab nodes order cap idx value ret _ live tag R (B _ Li) B Tag Tree Read I V Run) as NewTree.
destruct(update_existing_footprint _ _ _ _ _ _ Read I V Run) as (Dom & Mem).
destruct(update_existing_header s t tab nodes order cap idx value ret R (B _ Li) Read I V Run) as (_ & Header).
assert(Slot:forall off w,off<88 ->leaf_table_slot s tab off w ->leaf_table_slot t tab off w)
by(intros off w Small [D Old];split;[rewrite Dom;exact D|rewrite Header by exact Small;exact Old]).
pose proof R as (Lo & NR & OR).
assert(Fit:w2n nodes+(cap+1)*32<=dimword 64) by(pose proof(w2n_lt order);lia).
assert(A:w2n(node_field_word nodes idx(n2w 8))=w2n nodes+w2n idx*32+8)
by(exact(bounded_node_field nodes idx(n2w 8) cap Fit (B _ Li) ltac:(reflexivity))).
assert(Field:forall i off,live i ->off<32 ->off<>8 ->node_word t nodes i off=node_word s nodes i off).
{ intros i off Valid Small Different;unfold node_word;rewrite Mem;[reflexivity|].
intro Eq;apply(f_equal w2n) in Eq.
assert(O:w2n(n2w off:word 64)=off) by(rewrite w2n_n2w;apply N.mod_small;change(dimword 64) with 18446744073709551616;lia).
rewrite A,(bounded_node_field nodes i (n2w off) cap Fit (B _ Valid) ltac:(rewrite O;exact Small)),O in Eq;lia. }
split;[exact R|split;[exact Cap|]];do 5 (split;[apply Slot;[reflexivity|assumption]|]).
split.
- split;[exact NewTree|split;[exact Live|split;[exact B|]]].
intros i Valid Leaf;destruct(Parents i Valid Leaf) as (Position & Parent).
rewrite (Field i 16 Valid ltac:(reflexivity) ltac:(discriminate)),(Field i 0 Valid ltac:(reflexivity) ltac:(discriminate)).
split;[exact Position|];intro Diff;destruct(Parent Diff) as (VParent & Internal & G).
cbv zeta;rewrite (Field _ 0 VParent ltac:(reflexivity) ltac:(discriminate));auto.
- intros j Below;destruct(Order j Below) as (i & Entry & Valid);exists i;split;[|exact Valid].
rewrite Mem;[exact Entry|];intro Eq;apply(f_equal w2n) in Eq.
rewrite(order_slot_unsigned order j cap OR ltac:(lia)),A in Eq;pose proof(B _ Li);lia.
Qed.
End Qz599.

Module Qz59a.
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
Import Qz536 Qz531 Qz52e Qz518.
Import Qz1c3 Qz537 Qz594 Qz593 Qz1c2 Qz199.
Import alignment.
Import Qz595 Qz592 Qz587 Qz582 Qz559 Qz546 Qz591 Qz54c Qz598 Qz599 Qz53c.
Theorem update_existing_routed {F} (s t:state 64 F) tab keys nodes order root size stride count cap live tag idx value ret:
let stored:=fun i=>slot_address keys i stride in
routed_index s tab nodes order root size count cap live tag stored ->
w2n tab+88<=w2n keys ->w2n keys+(cap+1)*stride<=w2n nodes ->size<=stride ->
live idx ->tag idx=n2w(size*8) ->
has_word s(strlit "t")tab ->has_word s(strlit "leaf")idx ->eval s(Var Local(strlit "value"))=Some(Val value) ->
evaluate(update_existing,s)=(Some(panSem.Return ret),t) ->
routed_index t tab nodes order root size count cap live tag stored.
Proof.
intros stored (Index & Part & Prefix) Low Room Size Live Leaf T I V Run.
assert(Cast:(n2w size*n2w 8)%w=(n2w(size*8):word 64)) by apply word_mul_n2w.
split;[apply(update_existing_indexed s t tab nodes order root(n2w size)count cap live tag idx value ret Index Live);[rewrite Cast;exact Leaf|exact T|exact I|exact V|exact Run]|].
destruct Index as (Ranges & Cap & Len & Count & Ns & Ord & Root & (Tree & Valid & Bounds & Parents) & Order).
rewrite Cast in Tree;pose proof(header_read_at _ _ _ _ T(proj1 Ns)(proj2 Ns)) as Read.
destruct(update_existing_footprint _ _ _ _ _ _ Read I V Run) as (_ & Mem).
apply(transport_key_invariants s t nodes nodes(n2w(size*8))live tag Tree stored stored);[| |exact Part|exact Prefix].
- intros i side Li Ne;unfold node_word;rewrite Mem;[reflexivity|intro Eq].
destruct(node_address_unique nodes order cap i idx (if side then 16 else 8) 8 (proj1(proj2 Ranges))
(Bounds _ Li)(Bounds _ Live) ltac:(destruct side;reflexivity) eq_refl Eq) as (ID & _);subst i;contradiction.
- intros leaf q Lf End Q;set(j:=w2n q/8);assert(J:j<size).
{ unfold j;apply N.Div0.div_lt_upper_bound;assert(B:w2n(n2w(size*8):word 64)<=size*8) by(rewrite w2n_n2w;apply N.Div0.mod_le);lia. }
unfold key_bit;fold j;f_equal;apply(frame_byte_from_cell _ _ _ _ _ Run);apply Mem.
refine(proj2(key_byte_away tab nodes order cap (byte_offset(stored leaf)j) Ranges _ _) idx 8 (Bounds _ Live) ltac:(lia)).
all:assert(Prod:w2n leaf*stride<=cap*stride) by(apply N.mul_le_mono_r;exact(Bounds _ Lf));
unfold stored;rewrite slot_lane_value by(pose proof(w2n_lt nodes);nia);nia.
Qed.
End Qz59a.

Module Qz59b.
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
Import Qz1a0 Qz19b Qz96 Qz9b Qz9c Qz9d Qz99 Qzc7 Qzc4 Qz8a Qzf Qzd Qz19d Qz199 Qzb4 Qz197 Qz22 Qz136 Qz1b8 Qzfe Qzd5.
Import Qz19c Qzd6 Qz1b5 Qz1b6 Qz1b9.
Import Qz1ba.
Import Qz1bb Qz1b7.
Import Qz195 Qz19a.
Import Qz1bd Qz1bc.
Import Qz1be Qz1bf.
Import Qz1c0 Qz511 Qz512.
Import Qz11 Qz1f.
Import Qz513.
Import Qz51f.
Import Qz54d Qz1c1 Qz198.

Import Qz550.
Import Qz1c2 Qz1b2 Qz1b0 Qz1b3 Qz81 Qz192 Qz75 Qza0 Qz8e.
Import Qz558 Qz551 Qz54a Qz556.
Lemma strict_difference_continuation {F} (s t:state 64 F) tail a b size ret:
mapped s ->has_word s(strlit "key")b ->eval s existing_key_address=Some(ValWord a) ->
has_word s(strlit "klen")(n2w size) ->size*8<dimword 64 ->different_keys s a b size ->
evaluate(first_difference_call tail,s)=(Some(panSem.Return ret),t) ->
exists d fuel fin,w2n d<size*8 /\
evaluate(tail,set_clock fuel(set_var(strlit "d")(ValWord d)s))=(Some(panSem.Return ret),fin) /\
state_frame t=state_frame fin.
Proof.
intros M B A Len Fit D Run;destruct(returned_bind_state _ _ _ _ _ _ _ _ Run) as (vs & pc & ls & sh & val & z & fin & Args & Look & Call & Tail & ->).
cbn [extra.OPT_MMAP] in Args;change(eval s(Var Local(strlit "key"))=Some(ValWord b)) in B;
change(eval s(Var Local(strlit "klen"))=Some(ValWord(n2w size))) in Len;rewrite B,A,Len in Args;injection Args as <-.
unfold lookup_code in Look;rewrite(proj1 M),(proj1 database_declarations) in Look;
destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st) in * end.
destruct D as (j & x & y & Small & X & Y & Diff).
destruct(first_diff_strict entry z b a j size y x val (proj1 M) eq_refl eq_refl eq_refl Small Fit Y X ltac:(congruence) Call) as (d & -> & Width).
pose proof(@read_only_observation F _ (fun w=>w) (fun _=>false) ltac:(intros f Bad;discriminate Bad)
(function_body guestFn_htab_first_diff) eq_refl entry z _ (proj1 M) Call) as Frame.
lazymatch type of Tail with evaluate(_,?st)=_=>set(cont:=st) in Tail end.
assert(Eq:cont=set_clock(clock cont)(set_var(strlit "d")(ValWord d)s)) by(apply recover_clock;[reflexivity|exact Frame]).
exists d,(clock cont),fin;rewrite <-Eq;auto.
Qed.
End Qz59b.

Module Qz59c.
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
Import Qz1a0 Qz19b Qz96 Qz9b Qz9c Qz9d Qz99 Qzc7 Qzc4 Qz8a Qzf Qzd Qz19d Qz199 Qzb4 Qz197 Qz22 Qz136 Qz1b8 Qzfe Qzd5.
Import Qz19c Qzd6 Qz1b5 Qz1b6 Qz1b9.
Import Qz1ba.
Import Qz1bb Qz1b7.
Import Qz195 Qz19a.
Import Qz1bd Qz1bc.
Import Qz1be Qz1bf.
Import Qz1c0 Qz511 Qz512.
Import Qz11 Qz1f.
Import Qz513.
Import Qz51f.
Import Qz54d Qz1c1 Qz198.

Import Qz550.
Import Qz1c2 Qz1b2 Qz1b0 Qz1b3 Qz81 Qz192 Qz75 Qza0 Qz8e.
Import Qz594 Qz593 Qz1c3.
Import Qz537 Qz599.
Import Qz59b Qz558 Qz556 Qz551.
Theorem compared_access_path {F} (s t:state 64 F) a b size ret:
mapped s ->has_word s(strlit "key")b ->eval s existing_key_address=Some(ValWord a) ->
has_word s(strlit "klen")(n2w size) ->(size=20 \/size=52) ->
evaluate(set_comparison,s)=(Some(panSem.Return ret),t) ->
(exists fuel w fin, w<>n2w 0 /\ evaluate(update_existing,set_clock fuel(set_var(strlit "eq")(ValWord w)s))=(Some(panSem.Return ret),fin) /\state_frame t=state_frame fin) \/
(exists f g d fin,w2n d<size*8 /\evaluate(insertion_setup insertion_allocations,
set_clock g(set_var(strlit "d")(ValWord d)(set_clock f(set_var(strlit "eq")(ValWord(n2w 0))s))))=(Some(panSem.Return ret),fin) /\state_frame t=state_frame fin).
Proof.
intros M B A Len Width E;rewrite set_comparison_shape in E.
destruct(returned_bind_state _ _ _ _ _ _ _ _ E) as (vs & pc & ls & sh & val & z & u & Args & Look & Call & Tail & ->).
cbn [extra.OPT_MMAP] in Args;change(eval s(Var Local(strlit "key"))=Some(ValWord b)) in B;
change(eval s(Var Local(strlit "klen"))=Some(ValWord(n2w size))) in Len;rewrite A,B,Len in Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "memeq")=Some([(strlit "a",One);(strlit "b",One);(strlit "n",One)],(function_body guestFn_memeq,One))) by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st) in * end.
pose proof(comparison_preserves_frame entry z _ (proj1 M) Call) as Frame.
lazymatch type of Tail with evaluate(_,?st)=_=>set(cont:=st) in * end.
assert(Recover:cont=set_clock(clock cont)(set_var(strlit "eq")val s)) by(apply recover_clock;[reflexivity|exact Frame]).
rewrite Recover in Tail;set(pre:=set_clock(clock cont)(set_var(strlit "eq")val s)) in *.
unfold after_set_comparison in Tail;rewrite evaluate_eqn in Tail;cbn [evaluate_body] in Tail;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _)) in Tail;cbn [evaluate_body same_key_guard eval] in Tail.
assert(V:FLOOKUP(locals pre)(strlit "eq")=Some val) by(unfold pre;cbn [set_clock set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
rewrite V in Tail;destruct val as [[w]| | ];try discriminate Tail.
cbn [ValWord word_cmp] in Tail;destruct(bool_decide(w=n2w 0)) eqn:Same.
- apply bool_decide_spec in Same;subst w;change(evaluate(new_key_insertion,pre)=(Some(panSem.Return ret),u)) in Tail.
assert(Key:eval pre existing_key_address=Some(ValWord a)) by(unfold pre,existing_key_address in *;cbn [eval extra.OPT_MMAP set_clock set_var set_locals locals] in *;rewrite !FLOOKUP_UPDATE;exact A).
assert(Bp:has_word pre(strlit "key")b) by(change(has_word (set_var(strlit "eq")(ValWord(n2w 0))s)(strlit "key")b);apply bind_other;[discriminate|exact B]).
assert(Lp:has_word pre(strlit "klen")(n2w size)) by(change(has_word (set_var(strlit "eq")(ValWord(n2w 0))s)(strlit "klen")(n2w size));apply bind_other;[discriminate|exact Len]).
pose proof(rejected_access_key entry z a b size M eq_refl eq_refl eq_refl Width Call) as D.
destruct(strict_difference_continuation pre u (insertion_setup insertion_allocations) a b size ret M Bp Key Lp
ltac:(destruct Width as [->| ->];reflexivity) (different_keys_frame pre entry _ _ _ eq_refl D) Tail) as (d & g & fin & Small & Run & Fr).
right;exists(clock cont),g,d,fin;auto.
- cbn [negb] in Tail;change (negb(bool_decide((n2w 1:word 64)=n2w 0))) with true in Tail.
destruct(evaluate(update_existing,pre)) as [[rr|] fin] eqn:Up;[injection Tail as -> <-|contradiction(update_existing_exits _ _ Up)].
left;exists(clock cont),w,fin;split;[intro Eq;apply(proj2(bool_decide_spec _)) in Eq;congruence|auto].
Qed.
End Qz59c.

Module Qz59d.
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

Import Qz534 Qz1c3 Qz198.
Import Qz537 Qz52e.
Import Qz524.
Theorem singleton_indexed {F} (s:state 64 F) tab keys nodes order size stride cap:
1<=cap ->ready_singleton s tab keys nodes order (n2w 0) (n2w 1) size stride cap ->
indexed_rollback_table s tab nodes order (n2w 1) (n2w size) (n2w 1) cap (fun i=>i=n2w 1) (fun _=>n2w(size*8)).
Proof.
intros Ix ((R & _ & _ & _ & _ & Len & _ & _ & Ns & Count & Ord) & _ & Root & Tree & Entry & Back).
split;[exact R|split;[exact Ix|split;[exact Len|split;[exact Count|split;[exact Ns|split;[exact Ord|split;[exact Root|]]]]]]].
split.
- split;[rewrite word_mul_n2w;exact Tree|split;[reflexivity|split;[intros i ->;exact Ix|]]].
intros i -> _;split;[unfold node_word,node_link in *;rewrite Back;apply N.le_0_l|contradiction].
- intros j Small;change(w2n j<1) in Small;assert(E:w2n j=0) by lia.
replace j with (n2w 0:word 64) by(rewrite <-(n2w_w2n j),E;reflexivity).
exists(n2w 1);auto.
Qed.
End Qz59d.

Module Qz59e.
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
Import Qz11 Qz75 Qzf6 Qz116 Qz1e Qz25 Qz6f Qzeb Qzd Qzb Qz104 Qz145 Qz8a Qzf Qz74 Qz9d Qz119.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1f Qz198 Qz199 Qz7f Qz195 Qz197 Qz7a Qz196 Qz70 Qz175 Qzfc Qza.
Import Qz1b1 Qz171.

Import Qz54d.
Import Qz567.
Import Qz57f Qz580 Qz52e Qz559.
Import Qz581.
Import Qz582 Qz55d.
Lemma leaf_has_no_descendants {F} (s:state 64 F) nodes tag bits i j:
tag i=bits ->below s nodes tag bits i j ->i=j.
Proof. intros End Path;inversion Path;subst;congruence. Qed.
Theorem singleton_key_partition {F} (s:state 64 F) nodes bits root stored:
partitioned_keys s nodes (fun i=>i=root)(fun _=>bits) stored bits.
Proof. intros i side leaf _ Internal;contradiction. Qed.
End Qz59e.

Module Qz59f.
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
Import Qz11 Qz75 Qzf6 Qz116 Qz1e Qz25 Qz6f Qzeb Qzd Qzb Qz104 Qz145 Qz8a Qzf Qz74 Qz9d Qz119.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1f Qz198 Qz199 Qz7f Qz195 Qz197 Qz7a Qz196 Qz70 Qz175 Qzfc Qza.
Import Qz1b1 Qz171.

Import Qz54d.
Import Qz567.
Import Qz57f Qz580 Qz52e Qz559.
Import Qz581.
Import Qz582 Qz55d.
Import Qz59e Qz587.
Theorem singleton_shared_prefix {F} (s:state 64 F) nodes bits root stored:
shared_key_prefix s nodes (fun i=>i=root)(fun _=>bits) stored bits.
Proof.
intros i x y _ _ _ X Y q _;pose proof(leaf_has_no_descendants _ _ _ _ _ _ eq_refl X);
pose proof(leaf_has_no_descendants _ _ _ _ _ _ eq_refl Y);congruence.
Qed.
End Qz59f.

Module Qz5a0.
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
Import Qz584 Qz1c1 Qz1b3 Qza0.
Import Qz59c Qz599 Qz59d Qz1c3 Qz1b0.
Import Qz592 Qz55a Qz59e Qz59f Qz582 Qz587 Qz591 Qz559.


Lemma routed_index_frame {F} (s t:state 64 F) tab nodes order root size count cap live tag stored:
state_frame t=state_frame s ->routed_index s tab nodes order root size count cap live tag stored ->
routed_index t tab nodes order root size count cap live tag stored.
Proof.
intros Frame H;change(routed_index(state_frame t)tab nodes order root size count cap live tag stored);rewrite Frame;exact H.
Qed.
End Qz5a0.

Module Qz5a1.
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
Import Qz11 Qz75 Qzf6 Qz116 Qz1e Qz25 Qz6f Qzeb Qzd Qzb Qz104 Qz145 Qz8a Qzf Qz74 Qz9d Qz119.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1f Qz198 Qz199 Qz7f Qz195 Qz197 Qz7a Qz196 Qz70 Qz175 Qzfc Qza.
Import Qz1b1 Qz171.

Import Qz52a.
Import Qz559 Qz57e Qz534 Qz52e.
Import Qz57f.
Import Qz191 Qz1c1 Qz19f Qzc7 Qz99 Qz1bd.
Theorem lookup_routed_result {F} (s t:state 64 F) tab bytes nodes root live tag key ret :
has_word s(strlit "key")key ->
has_word s (strlit "t") tab -> leaf_table_slot s tab 0 bytes -> leaf_table_slot s tab 40 nodes ->
leaf_table_slot s tab 56 root -> ordered_nodes s nodes (bytes*n2w 8)%w live tag -> live root ->
evaluate(function_body guestFn_htab_find_leaf,s)=(Some(panSem.Return ret),t) ->
exists i,ret=ValWord i /\ live i /\ lookup_path (lookup_next s nodes key tag)(fun j=>j=n2w 0 \/tag j=(bytes*n2w 8)%w) root i.
Proof.
intros Key T [D0 H0] [D40 H40] [D56 H56] O Live E.
destruct(returned_decl _ _ _ _ _ _ _ E) as (bits & last & Read & Body & ->).
change(eval s read_key_bits=Some bits) in Read;unfold read_key_bits in Read;cbn [eval extra.OPT_MMAP] in Read;
rewrite (header_read_at s tab 0 bytes T D0 H0) in Read;change(Some(ValWord(bytes*n2w 8)%w)=Some bits) in Read;injection Read as <-.
set(one:=set_var(strlit "keybits")(ValWord(bytes*n2w 8)%w) s) in *.
destruct(returned_decl _ _ _ _ _ _ _ Body) as (ptr & mid & Read & Tail & ->).
change(eval one (table_arg 40)=Some ptr) in Read;rewrite (header_read_at one tab 40 nodes ltac:(apply bind_other;[discriminate|exact T]) D40 H40) in Read;injection Read as <-.
set(two:=set_var(strlit "nodes")(ValWord nodes) one) in *.
destruct(returned_decl _ _ _ _ _ _ _ Tail) as (i & fin & Read & Run & ->).
change(eval two (table_arg 56)=Some i) in Read;rewrite (header_read_at two tab 56 root ltac:(repeat(apply bind_other;[discriminate|]);exact T) D56 H56) in Read;injection Read as <-.
set(entry:=set_var(strlit "n")(ValWord root) two) in *.
destruct(seq_return_after leaf_loop (panLang.Return(Var Local(strlit "n"))) entry fin ret
ltac:(intros a b w R;exact(proj2(walk_preserves_sound (strlit "t") leaf_loop eq_refl a b _ R))) Run) as (u & Loop & End).
destruct(routed_walk entry u nodes (bytes*n2w 8)%w live tag key root (lookup_next s nodes key tag) O
ltac:(apply bind_other;[discriminate|apply bind_same]) ltac:(apply bind_other;[discriminate|apply bind_other;[discriminate|apply bind_same]])
(bind_same _ _ _) Live ltac:(repeat(apply bind_other;[discriminate|]);exact Key) eq_refl Loop) as (leaf & L & Valid & Terminal).
rewrite evaluate_eqn in End;cbn [evaluate_body eval] in End;rewrite L in End;destruct(_<=?_) in End;[injection End as <- _;exists leaf;auto|discriminate End].
Qed.
End Qz5a1.

Module Qz5a2.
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
Import Qz537 Qz198.
Import Qz55c Qz55e.
Import Qz55f.
Import Qz53d Qz560.
Import Qz561 Qz540 Qz523 Qz51f Qz524 Qz1c0.
Import Qz584 Qz1c1 Qz1b3 Qza0.




Import Qz55a Qz582 Qz587 Qz591 Qz559.
Import Qz55d Qz52e.
Import Qz595.
Definition split_key_facts {F} (s:state 64 F) nodes bits live tag stored n witness d (side:bool):=
below s nodes tag bits n witness /\tag witness=bits /\
partitioned_keys s nodes live tag stored bits /\shared_key_prefix s nodes live tag stored bits /\
forall x,tag x=bits ->below s nodes tag bits n x ->key_bit s(stored x)d=Some(negb side).
Definition staged_key_facts {F} (s:state 64 F) nodes bits live tag stored n witness d nl key side:=
split_key_facts s nodes bits live tag stored n witness d side /\key_bit s key d=Some side /\
key_bit s(stored nl)d=Some side /\forall q,w2n q<w2n d ->key_bit s(stored nl)q=key_bit s(stored witness)q.
Theorem move_split_key_facts {F G} (s:state 64 F)(t:state 64 G) nodes relocated bits live tag stored copied n witness d side:
ordered_nodes s nodes bits live tag ->ordered_nodes t relocated bits live tag ->live n ->w2n d<w2n bits ->
link_frame s t nodes relocated bits live tag ->
(forall i q,live i ->tag i=bits ->w2n q<w2n bits ->key_bit t(copied i)q=key_bit s(stored i)q) ->
split_key_facts s nodes bits live tag stored n witness d side ->
split_key_facts t relocated bits live tag copied n witness d side.
Proof.
intros Old New Sub Small Links Keys (Path & Leaf & Part & Prefix & Opp).
assert(Back:link_frame t s relocated nodes bits live tag) by(intros i b V I;symmetry;exact(Links i b V I)).
destruct(transport_descendant t s relocated nodes bits live tag New n witness Back Path Sub) as (_ & Located).
destruct(transport_key_invariants s t nodes relocated bits live tag Old stored copied Links Keys Part Prefix) as (P & C).
split;[exact Located|split;[exact Leaf|split;[exact P|split;[exact C|]]]].
intros x X Desc;destruct(transport_descendant s t nodes relocated bits live tag Old n x Links Desc Sub) as (Valid & Before).
rewrite(Keys x d Valid X Small);exact(Opp x X Before).
Qed.
End Qz5a2.

Module Qz5a3.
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
Import Qz1a0 Qz19b Qz96 Qz9b Qz9c Qz9d Qz99 Qzc7 Qzc4 Qz8a Qzf Qzd Qz19d Qz199 Qzb4 Qz197 Qz22 Qz136 Qz1b8 Qzfe Qzd5.
Import Qz19c Qzd6 Qz1b5 Qz1b6 Qz1b9.

Import Qz1bb Qz1b7.
Import Qz195 Qz19a.
Import Qz1ba.
Import Qz198 Qz1bd Qz510.
Lemma free_arm_head {F} (s t:state 64 F) tab nodes free successor ret :
code s=guest_table -> has_word s (strlit "t") tab -> has_word s (strlit "f") free ->
leaf_table_slot s tab 40 nodes -> valid_field s nodes free 0 successor ->
evaluate(free_arm,s)=(Some(panSem.Return ret),t) -> globals t=globals s /\ gas_cell t tab 72=panSem.Word successor.
Proof.
intros C T Fv [D N] [Link Valid] E;split;[exact(globals_check_sound _ copy_globals_env free_arm eq_refl s t _ C E)|].
destruct(returned_decl _ _ _ _ _ _ _ E) as (ns & u & ReadNodes & Run & ->).
change(eval s (table_arg 40)=Some ns) in ReadNodes;rewrite (header_read_at _ _ _ _ T D N) in ReadNodes;injection ReadNodes as <-.
set (one:=set_var (strlit "nodes") (ValWord nodes) s) in *.
destruct(returned_decl _ _ _ _ _ _ _ Run) as (v & fin & Read & Writes & ->).
change(eval one (panLang.Load One (node_field_address (strlit "f") (n2w 0)))=Some v) in Read.
rewrite (node_read one nodes free 0 (strlit "f") successor (bind_same _ _ _) ltac:(apply bind_other;[discriminate|exact Fv]) Link Valid) in Read;injection Read as <-.
set(two:=set_var (strlit "nf") (ValWord successor) one) in *.
assert(T2:has_word two (strlit "t") tab) by (repeat(apply bind_other;[discriminate|]);exact T).
destruct(return_after_store _ _ _ _ _ _ Writes) as (z & Put & End).
destruct(stored_word two z _ (Var Local(strlit "nf")) _ successor (increment_eval two _ tab (n2w 72) T2) (bind_same _ _ _) Put) as (_ & Slot & _).
rewrite evaluate_eqn in End;cbn [evaluate_body] in End;destruct(eval _ _) in End;try discriminate End;destruct(_<=?_) in End;[injection End as _ <-;exact Slot|discriminate End].
Qed.
Lemma allocate_free_node_head {F} (s t:state 64 F) tab nodes free successor ret :
code s=guest_table -> leaf_table_slot s tab 40 nodes -> valid_field s nodes free 0 successor ->
has_word s (strlit "t") tab -> memaddrs s (tab+n2w 72)%w -> gas_cell s tab 72=panSem.Word free ->
free<>n2w 0 -> evaluate(function_body guestFn_htab_new_node,s)=(Some(panSem.Return ret),t) ->
globals t=globals s /\ gas_cell t tab 72=panSem.Word successor.
Proof.
intros C Ns Link T Dom Cell Nonzero Run;rewrite new_node_shape in Run.
destruct(returned_decl _ _ _ _ _ _ _ Run) as (w & last & Read & Body & ->).
rewrite (header_read_at _ _ _ _ T Dom Cell) in Read;injection Read as <-.
set (one:=set_var (strlit "f") (ValWord free) s) in *.
assert (Fv:has_word one (strlit "f") free) by apply bind_same.
assert (G:eval one free_node_test=Some(ValWord(n2w 1))).
{ cbn [free_node_test eval];rewrite Fv;cbn [ValWord word_cmp].
destruct(bool_decide (free=n2w 0)) eqn:Zero;[apply bool_decide_spec in Zero;contradiction|reflexivity]. }
rewrite evaluate_eqn in Body;cbn [evaluate_body] in Body;rewrite fix_clock_evaluate,(evaluate_eqn (If _ _ _)) in Body;cbn [evaluate_body] in Body;rewrite G in Body.
destruct(evaluate(free_arm,one)) as [[r|] endst] eqn:E;[injection Body as -> <-|exact(False_ind _ (free_arm_exits _ _ E))].
exact(free_arm_head one endst tab nodes free successor ret C ltac:(apply bind_other;[discriminate|exact T]) Fv Ns Link E).
Qed.
End Qz5a3.

Module Qz5a4.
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
Import Qz1a0 Qz19b Qz96 Qz9b Qz9c Qz9d Qz99 Qzc7 Qzc4 Qz8a Qzf Qzd Qz19d Qz199 Qzb4 Qz197 Qz22 Qz136 Qz1b8 Qzfe Qzd5.
Import Qz19c Qzd6 Qz1b5 Qz1b6 Qz1b9.
Import Qz1ba.
Import Qz1bb Qz1b7.
Import Qz195 Qz19a.
Import Qz1bd Qz1bc.
Import Qz1be Qz1bf.
Import Qz1c0 Qz511 Qz512.
Import Qz514 Qz51f.
Import Qz198 Qz5a3 Qz510 Qz560.
Theorem initialize_internal_effect {F} (s t:state 64 F) tab nodes idx bit ret:
has_word s(strlit "t")tab ->has_word s(strlit "n")idx ->has_word s(strlit "bit")bit ->leaf_table_slot s tab 40 nodes ->
evaluate(internal_after_alloc,s)=(Some(panSem.Return ret),t) ->
ret=ValWord idx /\ (forall k,List.In k [0;8;16;24] ->memaddrs s(node_field_word nodes idx(n2w k))) /\
forall a,memory t a=initialized_word internal_fields nodes idx bit a(memory s a).
Proof.
intros T I Bit [D Ns] Tail;destruct(returned_decl _ _ _ _ _ _ _ Tail) as (v & last & Get & Init & ->).
change(eval s(table_arg 40)=Some v) in Get;rewrite(header_read_at _ _ _ _ T D Ns) in Get;injection Get as <-.
lazymatch type of Init with evaluate(_,?st)=_=>set(stores:=st) in Init end.
assert(Dom:forall k,List.In k [0;8;16;24] ->memaddrs s(node_field_word nodes idx(n2w k))).
{ intros k In;exact(initialize_node_domains internal_fields stores last nodes idx bit ret ltac:(apply bind_same)
ltac:(apply bind_other;[discriminate|exact I]) ltac:(apply bind_other;[discriminate|exact Bit]) Init k In). }
destruct(initialize_node_contents internal_fields stores last nodes idx bit ret ltac:(apply bind_same)
ltac:(apply bind_other;[discriminate|exact I]) ltac:(apply bind_other;[discriminate|exact Bit]) Init) as (-> & Mem);auto.
Qed.
End Qz5a4.

Module Qz5a5.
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
Import Qz1a0 Qz19b Qz96 Qz9b Qz9c Qz9d Qz99 Qzc7 Qzc4 Qz8a Qzf Qzd Qz19d Qz199 Qzb4 Qz197 Qz22 Qz136 Qz1b8 Qzfe Qzd5.
Import Qz19c Qzd6 Qz1b5 Qz1b6 Qz1b9.
Import Qz1ba.
Import Qz1bb Qz1b7.
Import Qz195 Qz19a.
Import Qz1bd Qz1bc.
Import Qz1be Qz1bf.
Import Qz1c0 Qz511 Qz512.
Import Qz514 Qz51f.
Import Qz520 Qz53c Qz531 Qz515.
Import Qz5a4 Qz53d.
Theorem initialize_internal_frame {F} (s t:state 64 F) tab nodes order next cap bit ret:
array_ranges tab nodes order cap ->w2n next<=cap ->
has_word s(strlit "n")next ->has_word s(strlit "t")tab ->has_word s(strlit "bit")bit ->
leaf_table_slot s tab 40 nodes ->
evaluate(internal_after_alloc,s)=(Some(panSem.Return ret),t) ->
ret=ValWord next /\node_link t nodes next 24 bit /\
(forall off,off<64 ->gas_cell t tab off=gas_cell s tab off) /\
(forall i off,w2n i<=cap ->i<>next ->off<32 ->
memory t(node_field_word nodes i(n2w off))=memory s(node_field_word nodes i(n2w off))) /\
(forall j,w2n j<=cap ->memory t(order_slot order j)=memory s(order_slot order j)).
Proof.
intros Layout Next I T Bit Ns Run;pose proof Layout as (Lo & NR & OR).
destruct(initialize_internal_effect s t tab nodes next bit ret T I Bit Ns Run) as (Id & Dom & Mem).
assert(Sep:nodes_separate tab nodes cap) by(unfold nodes_separate;pose proof(w2n_lt order);split;[lia|split;[lia|auto]]).
assert(Keep:forall cell,cell<>(tab+n2w 64)%w ->~internal_cells nodes next cell ->memory t cell=memory s cell).
{ intros cell D Out;rewrite Mem,initialized_word_elsewhere by exact Out;reflexivity. }
split;[exact Id|split;[unfold node_link;rewrite Mem,checked_internal_field by auto;reflexivity|]].
split.
- intros off Less;apply Keep.
+ intro Eq;apply(proj1(offset_equal tab off 64 ltac:(change(off<18446744073709551616);lia) ltac:(reflexivity))) in Eq;lia.
+ intros(k & In & Eq);assert(K:k<32) by(cbn [List.In] in In;lia).
exact(header_outside_nodes tab nodes cap next (n2w k) off Sep Next ltac:(rewrite w2n_n2w,N.mod_small;[exact K|change(k<18446744073709551616);lia]) ltac:(lia) Eq).
- split.
+ intros i off Ix Diff O;apply Keep.
* intro Eq;apply (header_outside_nodes tab nodes cap i (n2w off) 64 Sep Ix ltac:(rewrite w2n_n2w,N.mod_small;[exact O|change(off<18446744073709551616);lia]) ltac:(reflexivity));symmetry;exact Eq.
* intros(k & In & Eq);apply Diff;apply(proj1(node_address_unique nodes order cap i next off k NR Ix Next O ltac:(cbn [List.In] in In;lia) Eq)).
+ intros j J;apply Keep.
* intro Eq;apply(f_equal w2n) in Eq;rewrite(order_slot_unsigned _ _ _ OR J) in Eq;unfold word_add in Eq;rewrite w2n_n2w in Eq;
change(w2n(n2w 64:word 64)) with 64 in Eq;change(dimword 64) with 18446744073709551616 in Eq;pose proof(w2n_lt nodes);rewrite N.mod_small in Eq by lia;lia.
* intros(k & In & Eq);apply(proj1(compacted_node_separate tab nodes order cap next next j k Layout Next Next J ltac:(cbn [List.In] in In;lia)));symmetry;exact Eq.
Qed.
End Qz5a5.

Module Qz5a6.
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
Import Qz56f Qz564 Qz566 Qz570 Qz568 Qz569.
Import Qz512 Qz57c Qz5a4 Qz5a5.
Definition initialized_split {F} (s:state 64 F) tab keys nodes ord root size stride pos ni nl n p d cap live tag :=
leaf_array_layout s tab ni size stride keys nodes ord(pos+n2w 1)%w cap /\
staged_leaf_index s tab nodes ord root(n2w size)pos nl cap live tag /\
insertion_parent live tag(recorded_edge s nodes)root d p n /\ valid_field s nodes ni 24 d /\
memaddrs s(node_field_word nodes ni(n2w 8)) /\memaddrs s(node_field_word nodes ni(n2w 16)).
Theorem initialized_split_after_alloc {F} (s t:state 64 F) tab keys nodes order root size stride pos ni nl n p d cap live tag ret:
leaf_array_layout s tab ni size stride keys nodes order(pos+n2w 1)%w cap ->
staged_leaf_index s tab nodes order root(n2w size)pos nl cap live tag ->
insertion_parent live tag(recorded_edge s nodes)root d p n ->~live ni ->ni<>nl ->w2n nl<=cap ->
has_word s(strlit "n")ni ->has_word s(strlit "t")tab ->has_word s(strlit "bit")d ->
evaluate(internal_after_alloc,s)=(Some(panSem.Return ret),t) ->
ret=ValWord ni /\initialized_split t tab keys nodes order root size stride pos ni nl n p d cap live tag.
Proof.
intros Layout (Root & Tree & TL & Back & Entries) Par Fresh Dist BL Id T Bit Run.
pose proof Layout as (Ranges & BI & Count & _ & _ & _ & _ & _ & _ & Ns & _).
destruct(initialize_internal_effect s t tab nodes ni d ret T Id Bit Ns Run) as (_ & D & _).
destruct(initialize_internal_frame s t tab nodes order ni cap d ret Ranges BI Id T Bit Ns Run) as (V & Internal & Header & Other & Order).
pose proof(proj1(evaluate_invariants _ _ _ _ Run)) as Dom.
split;[exact V|split;[exact(leaf_layout_transfer s t _ _ _ _ _ _ _ _ _ Dom Header Layout)|]].
pose proof Tree as (_ & _ & B & _).
assert(Field:forall i off,live i ->off<32 ->memory t(node_field_word nodes i(n2w off))=memory s(node_field_word nodes i(n2w off))).
{ intros i off L Small;apply Other;[exact(B i L)|intro Eq;apply Fresh;rewrite <-Eq;exact L|exact Small]. }
split.
- split;[destruct Root as (RD & Cell);split;[rewrite Dom;exact RD|rewrite Header by lia;exact Cell]|split].
+ apply(rollback_tree_transfer s t nodes nodes root _ cap live tag Tree);intros i off L Small;split;[exact(Field i off L Small)|rewrite Dom;auto].
+ split;[destruct TL as (Val & M);split;[unfold node_link;rewrite(Other nl 24 BL ltac:(congruence) ltac:(lia));exact Val|rewrite Dom;exact M]|].
split;[unfold node_link;rewrite(Other nl 16 BL ltac:(congruence) ltac:(lia));exact Back|].
intros j J;destruct(Entries j J) as (i & E & Valid);exists i;split;[rewrite(Order j ltac:(lia));exact E|exact Valid].
- split.
+ destruct Par as [R|(VP & Cut & Edge)];[left;exact R|right;split;[exact VP|split;[exact Cut|]]].
unfold recorded_edge,node_link in *;rewrite(Field p 8 VP ltac:(reflexivity)),(Field p 16 VP ltac:(reflexivity));exact Edge.
+ split;[split;[exact Internal|rewrite Dom;apply D;cbn;auto]|split;rewrite Dom;apply D;cbn;auto].
Qed.
End Qz5a6.

Module Qz5a7.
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
Import Qz1a0 Qz19b Qz96 Qz9b Qz9c Qz9d Qz99 Qzc7 Qzc4 Qz8a Qzf Qzd Qz19d Qz199 Qzb4 Qz197 Qz22 Qz136 Qz1b8 Qzfe Qzd5.
Import Qz19c Qzd6 Qz1b5 Qz1b6 Qz1b9.
Import Qz1ba.
Import Qz1bb Qz1b7.
Import Qz195 Qz19a.
Import Qz1bd Qz1bc.
Import Qz1be Qz1bf.
Import Qz1c0 Qz511 Qz512.
Import Qz11 Qz1f.
Import Qz513.
Import Qz53f Qz53d.
Import alignment.
Import Qz598 Qz540 Qz54c Qz591 Qz545 Qz559.
Theorem unused_leaf_bits {F} (s t:state 64 F) tab next size stride keys nodes order pos cap value key ret :
has_word s(strlit "key")key ->w2n key+size<=dimword 64 ->
(w2n(slot_address keys next stride)+size<=w2n key \/w2n key+size<=w2n(slot_address keys next stride)) ->
(forall j,j<size ->byte_align(byte_offset key j)<>(tab+n2w 64)%w) ->
mapped s -> has_word s (strlit "t") tab -> FLOOKUP(locals s)(strlit "value")=Some(Val value) ->
node_header s tab (n2w 0) next cap stride -> w2n next<=cap -> w2n pos<cap ->
insertion_table_layout s tab keys nodes order pos size stride cap ->
evaluate(function_body guestFn_htab_new_leaf,s)=(Some(panSem.Return ret),t) ->
forall bit,w2n bit<size*8 ->key_bit t(slot_address keys next stride)bit=key_bit s key bit /\
forall old,old<>next ->w2n old<=cap ->key_bit t(slot_address keys old stride)bit=key_bit s(slot_address keys old stride)bit.
Proof.
intros Key SR Sep NoAlias M T V Head Ix P Layout0 Run.
pose proof Layout0 as (Ranges & Low & Room & _ & Width & Len & Str & K & N & Count & O).
pose proof Ranges as (_ & RoomN & RoomO);change (w2n heap_limit) with 2952790016 in RoomO.
assert (Small:cap+2<dimword 64 /\ size+32<dimword 64) by (change (dimword 64) with 18446744073709551616;nia).
rewrite leaf_allocation_code in Run.
destruct (returned_bind_state _ _ _ _ _ _ _ _ Run) as (vs & pc & ls & sh & id & z & fin & A & L & Node & Tail & ->).
cbn [extra.OPT_MMAP eval] in A;rewrite T in A;injection A as <-.
assert (Fn:FLOOKUP guest_table (strlit "htab_new_node")=Some([(strlit "t",One)],(function_body guestFn_htab_new_node,One))) by (vm_compute;reflexivity).
unfold lookup_code in L;rewrite (proj1 M),Fn in L;destruct (_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Node with evaluate(_,?st)=_=>set (entry:=st) in * end.
lazymatch type of Tail with evaluate(_,?st)=_=>set (pre:=st) in * end.

assert (H:unused_node_header entry tab next (n2w cap)) by (intros off w Case;apply Head;destruct Case as [Eq|[Eq|Eq]];auto).
assert (Ixw:w2n next<=w2n(n2w cap:word 64)) by (rewrite w2n_n2w,N.mod_small by lia;exact Ix).
destruct(allocate_unused_node entry z tab next (n2w cap) id eq_refl H Ixw Node) as (-> & Changed & Outside).
assert (Cp:code pre=guest_table) by (change (code z=guest_table);rewrite (evaluate_code_invariant _ _ _ _ Node);exact(proj1 M)).
assert (Tp:has_word pre (strlit "t") tab) by (apply bind_other;[discriminate|exact T]).
assert (Vp:FLOOKUP(locals pre)(strlit "value")=Some(Val value)) by (unfold pre;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact V).
assert (Dz:memaddrs pre=memaddrs s) by exact(proj1(evaluate_invariants _ _ _ _ Node)).
assert (Post:forall off w,off+8<=88 -> off<>64 -> leaf_table_slot s tab off w -> leaf_table_slot pre tab off w).
{ intros off w B Diff [Dom Old];split;[rewrite Dz;exact Dom|].
change(memory z (tab+n2w off)%w=panSem.Word w);rewrite Outside;[exact Old|].
intro Eq;apply offset_equal in Eq;[lia|change(off<18446744073709551616);lia|reflexivity]. }
assert(LayoutP:insertion_table_layout pre tab keys nodes order pos size stride cap).
{ unfold insertion_table_layout;repeat first [assumption|solve[eapply Post;[lia|discriminate|assumption]]|split|lia]. }
assert(Kp:has_word pre(strlit "key")key) by(apply bind_other;[discriminate|exact Key]).
assert(Same:forall a,byte_align a<>(tab+n2w 64)%w ->loaded_byte pre a=loaded_byte s a).
{ intros a Safe;change(loaded_byte z a=loaded_byte entry a);unfold loaded_byte,mem_load_byte.
destruct(evaluate_invariants _ _ _ _ Node) as (Dom & _ & End & _);rewrite Outside by exact Safe;rewrite Dom,End;reflexivity. }
intros bit B;destruct(constructed_leaf_bits pre fin tab next size stride keys nodes order pos cap value key ret Cp Tp
(bind_same _ _ _) Kp SR Sep Vp (next_leaf_layout _ _ _ _ _ _ _ _ _ _ LayoutP Ix) Width Tail bit B) as (New & Prior).
set(j:=w2n bit/8);assert(J:j<size) by(unfold j;apply N.Div0.div_lt_upper_bound;lia).
split.
- change(key_bit fin(slot_address keys next stride)bit=key_bit s key bit);rewrite New;unfold key_bit;rewrite Same by(apply NoAlias;exact J);reflexivity.
- intros old Dist Bound;assert(Product:w2n old*stride<=cap*stride) by(apply N.mul_le_mono_r;exact Bound).
assert(OldRoom:w2n keys+w2n old*stride+size<=w2n nodes) by nia.
change(key_bit fin(slot_address keys old stride)bit=key_bit s(slot_address keys old stride)bit).
rewrite(Prior old Dist OldRoom);unfold key_bit;fold j.
rewrite Same;[reflexivity|intro Eq;apply(f_equal w2n) in Eq;unfold byte_align in Eq;rewrite w2n_align in Eq].
set(a:=byte_offset(slot_address keys old stride)j).
assert(A:w2n a=w2n keys+w2n old*stride+j) by(unfold a;apply slot_lane_value;pose proof(w2n_lt nodes);lia).
change(w2n a/8*8=w2n(tab+n2w 64)%w) in Eq;rewrite(frame_slot_offset tab 64 ltac:(pose proof(w2n_lt keys);lia)) in Eq;lia.
Qed.
End Qz5a7.

Module Qz5a8.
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
Import Qz11 Qz75 Qzf6 Qz116 Qz1e Qz25 Qz6f Qzeb Qzd Qzb Qz104 Qz145 Qz8a Qzf Qz74 Qz9d Qz119.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1f Qz1b0 Qz10 Qz70 Qz99 Qzc.
Import Qz542 Qz1b2.
Import Qz543.
Import Qz559 Qz545.
Import Qz1b7 Qz197 Qz57d Qz56a Qz515 Qz522.
Definition orient_children:=site [right_seq;right_seq;right_seq;left_seq] relink_fields.
Definition orientation_test:=match orient_children with If g _ _=>g|_=>panLang.Const(n2w 0) end.
Lemma orientation_eval {F} (s:state 64 F) key d:has_word s(strlit "key")key ->has_word s(strlit "d")d ->
eval s orientation_test=option_map(fun bit:bool=>ValWord(if bit then (n2w 0:word 64) else n2w 1))(key_bit s key d).
Proof.
intros K D;set(u:=set_var(strlit "b")(ValWord d)s).
pose proof(key_go_left_eval u key d ltac:(apply bind_other;[discriminate|exact K]) (bind_same _ _ _)) as Old.
change(key_bit u key d) with (key_bit s key d) in Old;rewrite <-Old.
let guard:=eval cbv [orientation_test orient_children site relink_fields insertion_relink insertion_internal insertion_allocations function_body guestFn_htab_set panLang.body] in orientation_test in change orientation_test with guard.
cbn [key_go_left key_probe branch_index within_byte eval extra.OPT_MMAP].
assert(K':has_word u(strlit "key")key) by(apply bind_other;[discriminate|exact K]).
assert(B':has_word u(strlit "b")d) by apply bind_same.
rewrite K,D,K',B';reflexivity.
Qed.
Import Qz195 Qz9c Qz521 Qzf Qz198.
Definition child_store off key:=Store (node_field_address(strlit "ni")(n2w off))(Var Local key).
Lemma store_two_children {F} (s t:state 64 F) nodes ni l h kl kh:
node_field_word nodes ni(n2w 8)<>node_field_word nodes ni(n2w 16) ->
has_word s(strlit "nodes")nodes ->has_word s(strlit "ni")ni ->has_word s kl l ->has_word s kh h ->
evaluate(Seq(child_store 8 kl)(child_store 16 kh),s)=(None,t) ->
node_link t nodes ni 8 l /\node_link t nodes ni 16 h.
Proof.
intros Apart B I L H Run;rewrite evaluate_eqn in Run;cbn [evaluate_body] in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(child_store 8 kl,s)) as [[r|] u] eqn:First;[discriminate Run|].
destruct(stored_word s u _ (Var Local kl) _ _ (node_field_eval s _ _ _ _ B I) L First) as (_ & Hit & _).
pose proof(proj1(store_keeps_bindings _ _ _ _ First)) as Loc.
assert(Keep:forall k v,has_word s k v ->has_word u k v) by(unfold has_word;intros;rewrite Loc;assumption).
destruct(stored_word u t _ (Var Local kh) _ _ (node_field_eval u _ _ _ _ (Keep _ _ B)(Keep _ _ I)) (Keep _ _ H) Run)
as (_ & High & Other);split;[unfold node_link;rewrite Other by exact Apart;exact Hit|exact High].
Qed.
Theorem oriented_child_links {F} (s t:state 64 F) nodes ni nl n key d:
node_field_word nodes ni(n2w 8)<>node_field_word nodes ni(n2w 16) ->
has_word s(strlit "nodes")nodes ->has_word s(strlit "ni")ni ->has_word s(strlit "nl")nl ->has_word s(strlit "n")n ->
has_word s(strlit "key")key ->has_word s(strlit "d")d ->evaluate(orient_children,s)=(None,t) ->
exists side:bool,key_bit s key d=Some side /\
node_link t nodes ni 8 (if side then n else nl) /\node_link t nodes ni 16 (if side then nl else n).
Proof.
intros Apart B I L N K D Run.
change(evaluate(If orientation_test (Seq(child_store 8(strlit "nl"))(child_store 16(strlit "n")))
(Seq(child_store 8(strlit "n"))(child_store 16(strlit "nl"))),s)=(None,t)) in Run.
rewrite evaluate_eqn in Run;cbn [evaluate_body] in Run;rewrite(orientation_eval s key d K D) in Run.
destruct(key_bit s key d) as [[|]|];[exists true|exists false|discriminate Run];split;try reflexivity.
- exact(store_two_children _ _ _ _ _ _ _ _ Apart B I N L Run).
- exact(store_two_children _ _ _ _ _ _ _ _ Apart B I L N Run).
Qed.
End Qz5a8.

Module Qz5a9.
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
Import Qz1a0 Qz19b Qz96 Qz9b Qz9c Qz9d Qz99 Qzc7 Qzc4 Qz8a Qzf Qzd Qz19d Qz199 Qzb4 Qz197 Qz22 Qz136 Qz1b8 Qzfe Qzd5.
Import Qz19c Qzd6 Qz1b5 Qz1b6 Qz1b9.
Import Qz1ba.
Import Qz1bb Qz1b7.
Import Qz195 Qz19a.
Import Qz1bd Qz1bc.
Import Qz1be Qz1bf.
Import Qz1f.

Import Qz521 Qz515.
Import Qz56a Qz522 Qz53c.
Import Qz5a8 Qz55e Qz137.
Definition parent_stores:=sequence_prefix 3 relink_fields.
Lemma expose_orientation {F} (s t:state 64 F) ret:
evaluate(relink_fields,s)=(Some(panSem.Return ret),t) ->
exists u v,evaluate(parent_stores,s)=(None,u) /\evaluate(orient_children,u)=(None,v) /\
evaluate(publish_choice,v)=(Some(panSem.Return ret),t).
Proof.
intro Run;rewrite <-(cut_sequence 3 relink_fields s) in Run.
destruct(seq_return_after parent_stores (Seq orient_children publish_choice) s t ret
(all_returns_sound(fun _=>false)(fun _=>False) ltac:(intros;discriminate)parent_stores eq_refl) Run) as (u & Prep & Next).
destruct(seq_return_after orient_children publish_choice u t ret
(all_returns_sound(fun _=>false)(fun _=>False) ltac:(intros;discriminate)orient_children eq_refl) Next) as (v & Orient & End).
exists u,v;auto.
Qed.
Theorem parent_stores_frame {F} (s t:state 64 F) tab nodes ni nl n p:
has_word s(strlit "t")tab ->has_word s(strlit "nodes")nodes ->
has_word s(strlit "ni")ni ->has_word s(strlit "nl")nl ->
has_word s(strlit "n")n ->has_word s(strlit "p")p ->
evaluate(parent_stores,s)=(None,t) ->locals t=locals s /\ (forall cell,
memory t cell=memory s cell \/exists w,memory t cell=Word w /\ List.In(cell,w)(firstn 3(relink_word_pairs tab nodes ni nl n p))).
Proof.
intros T Nodes I Leaf Sub Parent Run.
assert(Facts:forall(u:state 64 F) a k,locals u=locals s ->List.In(a,k)(firstn 3 relink_write_terms) ->exists dest w,eval u a=Some(ValWord dest) /\has_word u k w /\List.In(dest,w)(firstn 3(relink_word_pairs tab nodes ni nl n p))).
{
intros u a k Loc In;unfold relink_write_terms in In;cbn [firstn List.In] in In.
assert(B:forall key v,has_word s key v->has_word u key v) by(unfold has_word;intros;rewrite Loc;assumption).
repeat destruct In as [Eq|In];try contradiction;injection Eq as <- <-.
all:eexists;eexists;split;[first[eapply node_field_eval;apply B;eassumption|apply increment_eval;apply B;exact T]|split;[apply B;eassumption|unfold relink_word_pairs;cbn [firstn List.In];tauto]].
}
destruct(scalar_writes_sound parent_stores (firstn 3 relink_write_terms) eq_refl s t _ _ Facts Run) as (Mem & Loc);auto.
Qed.
Theorem publication_frame {F} (s t:state 64 F) tab nodes ni nl n p ret:
has_word s(strlit "t")tab ->has_word s(strlit "nodes")nodes ->
has_word s(strlit "ni")ni ->has_word s(strlit "nl")nl ->
has_word s(strlit "n")n ->has_word s(strlit "p")p ->
evaluate(publish_choice,s)=(Some(panSem.Return ret),t) ->(forall cell,
memory t cell=memory s cell \/exists w,memory t cell=Word w /\ List.In(cell,w)(skipn 7(relink_word_pairs tab nodes ni nl n p))).
Proof.
intros T Nodes I Leaf Sub Parent Run.
assert(Facts:forall(u:state 64 F) a k,locals u=locals s ->List.In(a,k)(skipn 7 relink_write_terms) ->exists dest w,eval u a=Some(ValWord dest) /\has_word u k w /\List.In(dest,w)(skipn 7(relink_word_pairs tab nodes ni nl n p))).
{
intros u a k Loc In;unfold relink_write_terms in In;cbn [skipn List.In] in In.
assert(B:forall key v,has_word s key v->has_word u key v) by(unfold has_word;intros;rewrite Loc;assumption).
repeat destruct In as [Eq|In];try contradiction;injection Eq as <- <-.
all:eexists;eexists;split;[first[eapply node_field_eval;apply B;eassumption|apply increment_eval;apply B;exact T]|split;[apply B;eassumption|unfold relink_word_pairs;cbn [skipn List.In];tauto]].
}
destruct(scalar_writes_sound publish_choice (skipn 7 relink_write_terms) eq_refl s t _ _ Facts Run) as (Mem & Loc);exact Mem.
Qed.
End Qz5a9.

Module Qz5aa.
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
Import Qz1a0 Qz19b Qz96 Qz9b Qz9c Qz9d Qz99 Qzc7 Qzc4 Qz8a Qzf Qzd Qz19d Qz199 Qzb4 Qz197 Qz22 Qz136 Qz1b8 Qzfe Qzd5.
Import Qz19c Qzd6 Qz1b5 Qz1b6 Qz1b9.
Import Qz1ba.
Import Qz1bb Qz1b7.
Import Qz195 Qz19a.
Import Qz1bd Qz1bc.
Import Qz1be Qz1bf.
Import Qz1f.

Import Qz521 Qz515.
Import Qz56a Qz522 Qz53c.
Import Qz5a8 Qz55e Qz137.
Import alignment.
Import Qz5a9 Qz5a8 Qz545 Qz559 Qz8e.
Definition split_byte_cell (key d:word 64):=byte_align(key+n2w(w2n d/8))%w.
Theorem oriented_relink_fields {F} (s t:state 64 F) tab nodes order cap ni nl n p key d ret:
array_ranges tab nodes order cap ->w2n ni<=cap ->w2n p<=cap ->ni<>p ->
(forall j,j=ni \/j=nl \/j=n ->split_byte_cell key d<>node_field_word nodes j (n2w 0)) ->
has_word s(strlit "t")tab ->has_word s(strlit "nodes")nodes ->has_word s(strlit "ni")ni ->has_word s(strlit "nl")nl ->
has_word s(strlit "n")n ->has_word s(strlit "p")p ->has_word s(strlit "key")key ->has_word s(strlit "d")d ->
evaluate(relink_fields,s)=(Some(panSem.Return ret),t) ->
exists side:bool,key_bit s key d=Some side /\node_link t nodes ni 8(if side then n else nl) /\node_link t nodes ni 16(if side then nl else n).
Proof.
intros (Hdr & Room & Lim) BI BP Diff Away T Ns I L N P K D Run.
destruct(expose_orientation _ _ _ Run) as (u & v & Prep & Written & Pub).
destruct(parent_stores_frame _ _ _ _ _ _ _ _ T Ns I L N P Prep) as (Loc & Frame).
assert(B:forall k w,has_word s k w ->has_word u k w) by(unfold has_word;intros;rewrite Loc;assumption).
assert(Same:memory u(split_byte_cell key d)=memory s(split_byte_cell key d)).
{ destruct(Frame(split_byte_cell key d)) as [Eq|(w & Val & In)];[exact Eq|exfalso].
unfold relink_word_pairs in In;cbn [firstn List.In] in In;repeat destruct In as [Eq|In];try contradiction;
apply(f_equal fst) in Eq;cbn [fst] in Eq;match type of Eq with node_field_word _ ?j _=_=>apply(Away j);[auto|symmetry;exact Eq] end. }
assert(Bit:key_bit u key d=key_bit s key d).
{ unfold key_bit,loaded_byte,mem_load_byte;fold(split_byte_cell key d);rewrite Same.
destruct(evaluate_invariants _ _ _ _ Prep) as (Dom & _ & End & _);rewrite Dom,End;reflexivity. }
assert(Apart:node_field_word nodes ni(n2w 8)<>node_field_word nodes ni(n2w 16))
by(intro Eq;destruct(node_address_unique nodes order cap ni ni 8 16 Room BI BI eq_refl eq_refl Eq);discriminate).
destruct(oriented_child_links _ _ _ _ _ _ _ _ Apart (B _ _ Ns)(B _ _ I)(B _ _ L)(B _ _ N)(B _ _ K)(B _ _ D) Written)
as (side & Selected & Left & Right).
assert(Keep:forall k w,framed k orient_children=true ->has_word s k w ->has_word v k w).
{ intros k w Safe Val;unfold has_word;rewrite(framed_sound _ _ Safe _ _ _ Written Logic.I);apply B;exact Val. }
pose proof(publication_frame _ _ _ _ _ _ _ _ _ (Keep _ _ eq_refl T)(Keep _ _ eq_refl Ns)(Keep _ _ eq_refl I)
(Keep _ _ eq_refl L)(Keep _ _ eq_refl N)(Keep _ _ eq_refl P) Pub) as Last.
assert(Sep:nodes_separate tab nodes cap) by(unfold nodes_separate;pose proof(w2n_lt order);split;[lia|split;[lia|auto]]).
assert(Stable:forall off,off=8 \/off=16 ->memory t(node_field_word nodes ni(n2w off))=memory v(node_field_word nodes ni(n2w off))).
{ intros off Bound;destruct(Last(node_field_word nodes ni(n2w off))) as [Eq|(w & Val & In)];[exact Eq|exfalso].
unfold relink_word_pairs in In;cbn [skipn List.In] in In;repeat destruct In as [Eq|In];try contradiction;apply(f_equal fst) in Eq;cbn [fst] in Eq.
- apply(header_outside_nodes tab nodes cap ni(n2w off)56 Sep BI);[destruct Bound as [->| ->];reflexivity|reflexivity|exact Eq].
- destruct(node_address_unique nodes order cap p ni 8 off Room BP BI eq_refl ltac:(lia) Eq);congruence.
- destruct(node_address_unique nodes order cap p ni 16 off Room BP BI eq_refl ltac:(lia) Eq);congruence. }
exists side;rewrite <-Bit;split;[exact Selected|unfold node_link;rewrite !Stable by auto;auto].
Qed.
End Qz5aa.

Module Qz5ab.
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
Import Qz537 Qz198.
Import Qz55c Qz55e.
Import Qz55f.
Import Qz53d Qz560.
Import Qz561 Qz540 Qz523 Qz51f Qz524 Qz1c0.
Import Qz584 Qz1c1 Qz1b3 Qza0.




Import Qz55a Qz587 Qz591 Qz559.
Import Qz55d Qz52e.
Import Qz564 Qz582.
Definition splice_projection ni nl n witness (i:word 64):=
if decide(i=ni) then n else if decide(i=nl) then witness else i.
Lemma child_path_compose field tag bits i j k:
child_path field tag bits i j ->child_path field tag bits j k ->child_path field tag bits i k.
Proof. intros A;induction A;intro B;[exact B|eapply below_child;[eassumption|eassumption|apply IHA;exact B]]. Qed.
Section Projection.
Context {F G:Type} (s:state 64 F)(t:state 64 G)(old nodes bits ni nl n witness d:word 64)(live:word 64->Prop)(tag:word 64->word 64).
Let post:=inserted_tag tag ni nl d bits.
Let proj:=splice_projection ni nl n witness.
Hypothesis tree:ordered_nodes s old bits live tag.
Hypothesis newtree:ordered_nodes t nodes bits(inserted_live live ni nl)post.
Hypothesis fresh:~live ni.
Hypothesis free:~live nl.
Hypothesis distinct:ni<>nl.
Hypothesis sub:live n.
Hypothesis rep:live witness.
Hypothesis located:below s old tag bits n witness.
Hypothesis edges:forall i (b:bool),live i ->tag i<>bits ->
let off:=if b then 16 else 8 in let c:=node_word s old i off in let next:=node_word t nodes i off in
next=c \/(next=ni /\c=n).
Hypothesis split_edge:forall b:bool,let c:=node_word t nodes ni(if b then 16 else 8) in c=n \/c=nl.
Lemma project_old i:live i ->proj i=i.
Proof. intros V;unfold proj,splice_projection;repeat destruct(decide _);subst;intuition. Qed.
Lemma project_internal:proj ni=n.
Proof. unfold proj,splice_projection;destruct(decide _);congruence. Qed.
Lemma project_leaf:proj nl=witness.
Proof. unfold proj,splice_projection;repeat destruct(decide _);congruence. Qed.
Lemma tag_before i:live i ->post i=tag i.
Proof. intros V;unfold post,inserted_tag;repeat destruct(decide _);subst;intuition. Qed.
Lemma child_tag_increases {H} (u:state 64 H) arr limit valid disc i (b:bool):
ordered_nodes u arr limit valid disc ->valid i ->disc i<>limit ->
let c:=node_word u arr i(if b then 16 else 8) in valid c /\w2n(disc i)<w2n(disc c).
Proof.
intros O V N;destruct(O i V) as (_ & _ & E);destruct(E N) as (l & h & EL & EH & VL & VH & LL & LH).
destruct b;cbn zeta;[rewrite(link_value _ _ _ _ _ (proj1 EH))|rewrite(link_value _ _ _ _ _ (proj1 EL))];auto.
Qed.
Theorem project_spliced_path i j:below t nodes post bits i j ->inserted_live live ni nl i ->
inserted_live live ni nl j /\below s old tag bits(proj i)(proj j) /\(live i ->j=nl ->w2n(tag i)<w2n d).
Proof.
intro Path;induction Path as [v|v b c leaf Internal Edge Rest IH].
- intro V;split;[exact V|split;[apply below_self|intros L ->;contradiction]].
- intro V;pose proof(child_tag_increases t nodes bits _ post v b newtree V Internal) as (CV & Rise);rewrite Edge in CV,Rise.
destruct(IH CV) as (End & Project & Rank);split;[exact End|].
destruct V as [Old|[Eq|Eq]].
+ assert(N:tag v<>bits) by(rewrite <-(tag_before v Old);exact Internal).
pose proof(child_tag_increases s old bits live tag v b tree Old N) as (LC & OC).
destruct(edges v b Old N) as [Same|(New & From)].
* rewrite <-Edge,Same in Project,Rank;rewrite(project_old _ LC) in Project.
split;[rewrite(project_old _ Old);eapply below_child;[exact N|reflexivity|exact Project]|intros _ Last;specialize(Rank LC Last);lia].
* rewrite <-Edge,New,project_internal in Project;split.
-- rewrite(project_old _ Old);eapply below_child;[exact N|exact From|exact Project].
-- intros _ _;rewrite <-Edge,New,(tag_before _ Old) in Rise;unfold post,inserted_tag in Rise;destruct(decide(ni=ni));[exact Rise|congruence].
+ subst v;split;[rewrite project_internal|intros L;contradiction].
destruct(split_edge b) as [E|E];rewrite <-Edge,E in Project.
* rewrite(project_old _ sub) in Project;exact Project.
* rewrite project_leaf in Project;eapply child_path_compose;[exact located|exact Project].
+ subst v;exfalso;apply Internal;unfold post,inserted_tag;repeat destruct(decide _);congruence.
Qed.
End Projection.
End Qz5ab.

Module Qz5ac.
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
Import Qz537 Qz198.
Import Qz55c Qz55e.
Import Qz55f.
Import Qz53d Qz560.
Import Qz561 Qz540 Qz523 Qz51f Qz524 Qz1c0.
Import Qz584 Qz1c1 Qz1b3 Qza0.




Import Qz55a Qz587 Qz591 Qz559.
Import Qz55d Qz52e.
Import Qz564 Qz582.
Import Qz5ab.
Section Partitions.
Context {F G:Type} (s:state 64 F)(t:state 64 G)(old nodes bits ni nl n witness d:word 64)(live:word 64->Prop)(tag:word 64->word 64).
Let post:=inserted_tag tag ni nl d bits.
Let proj:=splice_projection ni nl n witness.
Hypothesis tree:ordered_nodes s old bits live tag.
Hypothesis newtree:ordered_nodes t nodes bits(inserted_live live ni nl)post.
Hypothesis fresh:~live ni.
Hypothesis free:~live nl.
Hypothesis distinct:ni<>nl.
Hypothesis sub:live n.
Hypothesis rep:live witness.
Hypothesis located:below s old tag bits n witness.
Hypothesis edges:forall i (b:bool),live i ->tag i<>bits ->
let off:=if b then 16 else 8 in let c:=node_word s old i off in let next:=node_word t nodes i off in
next=c \/(next=ni /\c=n).
Hypothesis split_edge:forall b:bool,let c:=node_word t nodes ni(if b then 16 else 8) in c=n \/c=nl.
Variables stored new_stored:word 64->word 64.
Hypothesis old_prefix:shared_key_prefix s old live tag stored bits.
Hypothesis cut:w2n d<w2n(tag n).
Hypothesis witness_leaf:tag witness=bits.
Hypothesis old_key:forall x q,live x ->tag x=bits ->w2n q<w2n bits ->key_bit t(new_stored x)q=key_bit s(stored x)q.
Hypothesis new_key:forall q,w2n q<w2n d ->key_bit t(new_stored nl)q=key_bit s(stored witness)q.
Let image_path:=project_spliced_path s t old nodes bits ni nl n witness d live tag tree newtree fresh free distinct sub located edges split_edge.
Variable side:bool.
Hypothesis partition:partitioned_keys s old live tag stored bits.
Hypothesis new_bit:key_bit t(new_stored nl)d=Some side.
Hypothesis opposing:forall x,tag x=bits ->below s old tag bits n x ->key_bit s(stored x)d=Some(negb side).
Hypothesis orient:forall b:bool,node_word t nodes ni(if b then 16 else 8)=(if Bool.eqb b side then nl else n).
Lemma terminal_path_eq field disc (limit i j:word 64):disc i=limit ->child_path field disc limit i j ->j=i.
Proof. intros Leaf Path;inversion Path;congruence. Qed.
Theorem spliced_key_partition:partitioned_keys t nodes(inserted_live live ni nl)post new_stored bits.
Proof.
intros i b x V Internal Leaf Path.
pose proof(child_tag_increases t nodes bits _ post i b newtree V Internal) as (LC & Rise).
set(c:=node_word t nodes i(if b then 16 else 8)) in *.
destruct(image_path c x Path LC) as (LX & AX & RX).
assert(Tni:post ni=d) by(unfold post,inserted_tag;destruct(decide _);congruence).
assert(Tnl:post nl=bits) by(unfold post,inserted_tag;repeat destruct(decide _);congruence).
assert(Pni:proj ni=n) by exact(project_internal ni nl n witness).
assert(Pnl:proj nl=witness) by(unfold proj,splice_projection;repeat destruct(decide _);congruence).
assert(TO:forall j,live j ->post j=tag j) by exact(tag_before old bits ni nl n witness d live tag fresh free).
assert(PO:forall j,live j ->proj j=j) by exact(project_old old ni nl n witness live fresh free).
change(below s old tag bits(proj c)(proj x)) in AX.
destruct V as [Old|[->| ->]].
- rewrite(TO i Old) in Internal,Rise|-*.
pose proof(child_tag_increases s old bits live tag i b tree Old Internal) as (CO & Inc).
assert(Port:proj c=node_word s old i(if b then 16 else 8)).
{ destruct(edges i b Old Internal) as [Same|(New & From)];[fold c in Same|fold c in New].
- rewrite Same;apply PO;exact CO.
- rewrite New,Pni;congruence. }
rewrite Port in AX.
pose proof(proj1(proj2(newtree c LC))) as Limit.
assert(Rank:x=nl ->w2n(tag i)<w2n d).
{ intro Last;assert(Full:below t nodes post bits i nl) by(rewrite <-Last;eapply below_child;[rewrite(TO i Old);exact Internal|reflexivity|exact Path]).
exact(proj2(proj2(image_path i nl Full (or_introl Old))) Old eq_refl). }
destruct LX as [L|[->| ->]].
+ rewrite(TO x L) in Leaf;rewrite(PO x L) in AX;rewrite(old_key x (tag i) L Leaf ltac:(lia));exact(partition i b x Old Internal Leaf AX).
+ rewrite Tni in Leaf;pose proof(proj1(proj2(tree n sub)));rewrite Leaf in cut;lia.
+ rewrite Pnl in AX;rewrite(new_key _ (Rank eq_refl));exact(partition i b witness Old Internal witness_leaf AX).
- rewrite Tni;assert(C:c=(if Bool.eqb b side then nl else n)) by apply orient.
destruct(Bool.eqb b side) eqn:Test.
+ apply Bool.eqb_prop in Test;subst b;rewrite C in Path.
assert(X:x=nl) by(exact(terminal_path_eq _ _ _ _ _ Tnl Path));subst x;exact new_bit.
+ assert(B:b=negb side) by(destruct b,side;cbn in *;try reflexivity;discriminate).
assert(X:x<>nl) by(intro E;rewrite C in RX;specialize(RX sub E);lia).
destruct LX as [L|[E|E]];[|subst x;rewrite Tni in Leaf;pose proof(proj1(proj2(tree n sub)));rewrite Leaf in cut;lia|contradiction].
rewrite(TO x L) in Leaf;rewrite C,(PO n sub),(PO x L) in AX;pose proof(proj1(proj2(tree n sub))) as Limit.
rewrite(old_key x d L Leaf ltac:(lia)),B;exact(opposing x Leaf AX).
- contradiction.
Qed.
End Partitions.
End Qz5ac.

Module Qz5ad.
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
Import Qz537 Qz198.
Import Qz55c Qz55e.
Import Qz55f.
Import Qz53d Qz560.
Import Qz561 Qz540 Qz523 Qz51f Qz524 Qz1c0.
Import Qz584 Qz1c1 Qz1b3 Qza0.




Import Qz55a Qz587 Qz591 Qz559.
Import Qz55d Qz52e.
Import Qz564 Qz582.
Import Qz5ab.
Section Prefix.
Context {F G:Type} (s:state 64 F)(t:state 64 G)(old nodes bits ni nl n witness d:word 64)(live:word 64->Prop)(tag:word 64->word 64).
Let post:=inserted_tag tag ni nl d bits.
Let proj:=splice_projection ni nl n witness.
Hypothesis tree:ordered_nodes s old bits live tag.
Hypothesis newtree:ordered_nodes t nodes bits(inserted_live live ni nl)post.
Hypothesis fresh:~live ni.
Hypothesis free:~live nl.
Hypothesis distinct:ni<>nl.
Hypothesis sub:live n.
Hypothesis rep:live witness.
Hypothesis located:below s old tag bits n witness.
Hypothesis edges:forall i (b:bool),live i ->tag i<>bits ->
let off:=if b then 16 else 8 in let c:=node_word s old i off in let next:=node_word t nodes i off in
next=c \/(next=ni /\c=n).
Hypothesis split_edge:forall b:bool,let c:=node_word t nodes ni(if b then 16 else 8) in c=n \/c=nl.
Variables stored new_stored:word 64->word 64.
Hypothesis old_prefix:shared_key_prefix s old live tag stored bits.
Hypothesis cut:w2n d<w2n(tag n).
Hypothesis witness_leaf:tag witness=bits.
Hypothesis old_key:forall x q,live x ->tag x=bits ->w2n q<w2n bits ->key_bit t(new_stored x)q=key_bit s(stored x)q.
Hypothesis new_key:forall q,w2n q<w2n d ->key_bit t(new_stored nl)q=key_bit s(stored witness)q.
Let image_path:=project_spliced_path s t old nodes bits ni nl n witness d live tag tree newtree fresh free distinct sub located edges split_edge.
Lemma projected_key x q:inserted_live live ni nl x ->post x=bits ->w2n q<w2n bits ->(x=nl ->w2n q<w2n d) ->
tag(proj x)=bits /\key_bit t(new_stored x)q=key_bit s(stored(proj x))q.
Proof.
intros [V|[->| ->]] Leaf Small Limit.
- assert(P:proj x=x) by(apply(project_old old ni nl n witness live fresh free);assumption).
assert(T:post x=tag x) by(apply(tag_before old bits ni nl n witness d live tag fresh free);assumption).
rewrite P;rewrite T in Leaf;split;[exact Leaf|apply old_key;assumption].
- pose proof(proj1(proj2(tree n sub))) as N;unfold post,inserted_tag in Leaf;destruct(decide(ni=ni));[rewrite Leaf in cut;lia|contradiction].
- assert(P:proj nl=witness) by(unfold proj,splice_projection;repeat destruct(decide _);congruence).
rewrite P;split;[exact witness_leaf|apply new_key;apply Limit;reflexivity].
Qed.
Theorem spliced_shared_prefix:shared_key_prefix t nodes(inserted_live live ni nl)post new_stored bits.
Proof.
intros i x y V X Y PX PY q Q.
destruct(image_path i x PX V) as (LX & AX & RX);destruct(image_path i y PY V) as (LY & AY & RY).
pose proof(proj1(proj2(newtree i V))) as Bound.
destruct V as [Old|[->| ->]].
- assert(T:post i=tag i) by(apply(tag_before old bits ni nl n witness d live tag fresh free);assumption).
rewrite T in Q;assert(P:proj i=i) by(apply(project_old old ni nl n witness live fresh free);assumption).
change(below s old tag bits(proj i)(proj x)) in AX;change(below s old tag bits(proj i)(proj y)) in AY;rewrite P in AX,AY.
destruct(projected_key x q LX X ltac:(rewrite T in Bound;lia) ltac:(intros E;specialize(RX Old E);lia)) as (TX & KX).
destruct(projected_key y q LY Y ltac:(rewrite T in Bound;lia) ltac:(intros E;specialize(RY Old E);lia)) as (TY & KY).
rewrite KX,KY;exact(old_prefix i (proj x)(proj y) Old TX TY AX AY q Q).
- assert(T:post ni=d) by(unfold post,inserted_tag;destruct(decide _);congruence).
rewrite T in Q,Bound;change(below s old tag bits(proj ni)(proj x)) in AX;change(below s old tag bits(proj ni)(proj y)) in AY;
assert(P:proj ni=n) by(unfold proj,splice_projection;destruct(decide _);congruence);rewrite P in AX,AY.
destruct(projected_key x q LX X ltac:(lia) ltac:(auto)) as (TX & KX);destruct(projected_key y q LY Y ltac:(lia) ltac:(auto)) as (TY & KY).
rewrite KX,KY;apply(old_prefix n (proj x)(proj y) sub TX TY AX AY q);lia.
- assert(T:post nl=bits) by(unfold post,inserted_tag;repeat destruct(decide _);congruence).
assert(Same:forall z,below t nodes post bits nl z ->z=nl) by(intros z Path;inversion Path;subst;congruence).
rewrite(Same x PX),(Same y PY);reflexivity.
Qed.
End Prefix.
End Qz5ad.

Module Qz5ae.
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
Import Qz537 Qz52e.
Import Qz55c Qz55e.
Import Qz563 Qz56e Qz56c Qz55d Qz569 Qz198.
Theorem exact_splice_edges {F} (s t:state 64 F) tab nodes order cap ni nl n p bits live tag ret:
array_ranges tab nodes order cap ->w2n ni<=cap ->w2n nl<=cap ->w2n n<=cap ->w2n p<=cap ->
ordered_nodes s nodes bits live tag ->(forall i,live i ->w2n i<=cap) ->(forall i,live i ->i<>n2w 0) ->~live ni ->
(live p ->recorded_edge s nodes p n) ->has_word s(strlit "t")tab ->eval s(table_arg 40)=Some(ValWord nodes) ->
has_word s(strlit "ni")ni ->has_word s(strlit "nl")nl ->has_word s(strlit "n")n ->has_word s(strlit "p")p ->
evaluate(insertion_relink,s)=(Some(panSem.Return ret),t) ->
forall i (b:bool),live i ->tag i<>bits ->
let off:=if b then 16 else 8 in let c:=node_word s nodes i off in let next:=node_word t nodes i off in next=c \/(next=ni /\c=n).
Proof.
intros Range BI BL BN BP Tree Bound NZ Fresh Parent T Read I L N P Run i b Live Internal.
destruct(Tree i Live) as (_ & _ & Children);destruct(Children Internal) as (l & h & Left & Right & _).
assert(O:forall off c,(off=8 \/off=16) ->valid_field s nodes i off c ->
node_word t nodes i off=c \/(node_word t nodes i off=ni /\ c=n)).
{ intros off c Port V;destruct(N.eq_dec(w2n i)(w2n p)) as [E|Other].
- assert(Eq:i=p) by(apply word_eq_w2n;exact E);subst i.
destruct(insertion_parent_edges s t tab nodes order cap ni nl n p l ret Range BI BL BN BP ltac:(intros Eq;apply Fresh;rewrite <-Eq;exact Live)
(NZ p Live) T Read I L N P Left Run) as (_ & Written).
specialize(Written off Port);destruct(decide(off=publish_offset l n)) as [Hit|Miss].
+ right;split;[apply(link_value _ _ _ _ _ Written)|].
destruct(Parent Live) as [EL|EH];unfold publish_offset in Hit;
destruct(decide(l=n)) as [Same|Diff];subst off;unfold valid_field,node_link in *;intuition congruence.
+ left;apply(link_value _ _ _ _ _);unfold node_link;rewrite Written;exact(proj1 V).
- destruct(old_splice_edge s t tab nodes order cap ni nl n p ret i off c Range BI BL BN BP (Bound i Live) ltac:(intro Eq;apply Fresh;rewrite <-Eq;exact Live) Port V T Read I L N P Run) as [Same|(Eq & _)].
+ left;exact(link_value _ _ _ _ _ (proj1 Same)).
+ contradiction Other;rewrite Eq;reflexivity. }
destruct b;cbn zeta;[rewrite(link_value _ _ _ _ _ (proj1 Right));apply O;[auto|exact Right]|rewrite(link_value _ _ _ _ _ (proj1 Left));apply O;[auto|exact Left]].
Qed.
End Qz5ae.

Module Qz5af.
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
Import Qz1a0 Qz19b Qz96 Qz9b Qz9c Qz9d Qz99 Qzc7 Qzc4 Qz8a Qzf Qzd Qz19d Qz199 Qzb4 Qz197 Qz22 Qz136 Qz1b8 Qzfe Qzd5.
Import Qz19c Qzd6 Qz1b5 Qz1b6 Qz1b9.
Import Qz1ba.
Import Qz1bb Qz1b7.
Import Qz195 Qz19a.
Import Qz1bd Qz1bc.
Import Qz1be Qz1bf.
Import Qz1f.

Import Qz521 Qz515.
Import Qz56a Qz522 Qz53c.
Import Qz5a8 Qz55e Qz137.
Import alignment.
Import Qz5a9 Qz5a8 Qz545 Qz559 Qz8e.
Import Qz5aa.
Theorem oriented_insertion_relink {F} (s t:state 64 F) tab nodes order cap ni nl n p key d ret:
array_ranges tab nodes order cap ->w2n ni<=cap ->w2n p<=cap ->ni<>p ->
(forall j,j=ni \/j=nl \/j=n ->split_byte_cell key d<>node_field_word nodes j (n2w 0)) ->
has_word s(strlit "t")tab ->eval s(table_arg 40)=Some(ValWord nodes) ->has_word s(strlit "ni")ni ->has_word s(strlit "nl")nl ->
has_word s(strlit "n")n ->has_word s(strlit "p")p ->has_word s(strlit "key")key ->has_word s(strlit "d")d ->
evaluate(insertion_relink,s)=(Some(panSem.Return ret),t) ->
exists side:bool,key_bit s key d=Some side /\node_link t nodes ni 8(if side then n else nl) /\node_link t nodes ni 16(if side then nl else n).
Proof.
intros Range BI BP Fresh Away T Read I L N P K D Run.
change(evaluate(Seq(Assign Local(strlit "nodes")(table_arg 40))relink_fields,s)=(Some(panSem.Return ret),t)) in Run.
rewrite evaluate_eqn in Run;cbn [evaluate_body] in Run;rewrite fix_clock_evaluate,(evaluate_eqn(Assign _ _ _)) in Run;
cbn [evaluate_body] in Run;rewrite Read in Run;destruct(is_valid_value _ _ _ _) in Run;[|discriminate Run].
lazymatch type of Run with evaluate(_,?u)=_=>set(mid:=u) in Run end.
exact(oriented_relink_fields mid t tab nodes order cap ni nl n p key d ret Range BI BP Fresh Away
ltac:(apply bind_other;[discriminate|exact T]) ltac:(apply bind_same)
ltac:(apply bind_other;[discriminate|exact I]) ltac:(apply bind_other;[discriminate|exact L])
ltac:(apply bind_other;[discriminate|exact N]) ltac:(apply bind_other;[discriminate|exact P])
ltac:(apply bind_other;[discriminate|exact K]) ltac:(apply bind_other;[discriminate|exact D]) Run).
Qed.
End Qz5af.

Module Qz5b0.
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
Import Qz537 Qz198.
Import Qz55c Qz55e.
Import Qz55f.
Import Qz53d Qz560.
Import Qz561 Qz540 Qz523 Qz51f Qz524 Qz1c0.
Import Qz584 Qz1c1 Qz1b3 Qza0.




Import Qz55a Qz587 Qz591 Qz559.
Import Qz55d Qz52e.
Import Qz564 Qz582.
Import Qz5ab.
Import Qz5ac Qz5ad Qz569 Qz5ae Qz5aa Qz5af Qz546 Qz54c.
Theorem relink_preserves_key_routing {F} (s t:state 64 F) tab nodes ord cap bits ni nl n p witness d key live tag stored side ret:
let post:=inserted_tag tag ni nl d bits in
ordered_nodes s nodes bits live tag ->ordered_nodes t nodes bits(inserted_live live ni nl)post ->
~live ni ->~live nl ->ni<>nl ->ni<>p ->live n ->below s nodes tag bits n witness ->tag witness=bits ->w2n d<w2n(tag n) ->
(forall i,live i ->w2n i<=cap) ->(forall i,live i ->i<>n2w 0) ->(live p ->recorded_edge s nodes p n) ->
partitioned_keys s nodes live tag stored bits ->shared_key_prefix s nodes live tag stored bits ->
key_bit s key d=Some side ->key_bit s(stored nl)d=Some side ->
(forall q,w2n q<w2n d ->key_bit s(stored nl)q=key_bit s(stored witness)q) ->
(forall x,tag x=bits ->below s nodes tag bits n x ->key_bit s(stored x)d=Some(negb side)) ->
array_ranges tab nodes ord cap ->w2n ni<=cap ->w2n nl<=cap ->w2n p<=cap ->
away_from_links tab nodes cap(split_byte_cell key d) ->
(forall i q,w2n i<=cap ->w2n q<w2n bits ->away_from_links tab nodes cap(split_byte_cell(stored i)q)) ->
has_word s(strlit "t")tab ->eval s(table_arg 40)=Some(ValWord nodes) ->has_word s(strlit "ni")ni ->
has_word s(strlit "nl")nl ->has_word s(strlit "n")n ->has_word s(strlit "p")p ->has_word s(strlit "key")key ->has_word s(strlit "d")d ->
evaluate(insertion_relink,s)=(Some(panSem.Return ret),t) ->
partitioned_keys t nodes(inserted_live live ni nl)post stored bits /\shared_key_prefix t nodes(inserted_live live ni nl)post stored bits.
Proof.
intros post Tree New Fresh Free Dist NP Sub Located Leaf Cut Bounds NZ Parent Part Prefix Query NewBit Earlier Opp Range BI BL BP Away Safe T Read I L N P K D Run.
pose proof(Bounds n Sub) as BN;pose proof(proj1(proj2(Tree n Sub))) as Limit.
pose proof(exact_splice_edges s t tab nodes ord cap ni nl n p bits live tag ret Range BI BL BN BP Tree Bounds NZ Fresh Parent T Read I L N P Run) as Edges.
destruct(oriented_insertion_relink s t tab nodes ord cap ni nl n p key d ret Range BI BP NP
ltac:(intros j Cases;apply(proj2 Away j 0);[destruct Cases as [->|[->| ->]];assumption|reflexivity])
T Read I L N P K D Run) as (b & Val & Left & Right);rewrite Query in Val;injection Val as <-.
assert(Orient:forall b:bool,node_word t nodes ni(if b then 16 else 8)=(if Bool.eqb b side then nl else n)).
{ intros b;destruct b,side;cbn;apply link_value;assumption. }
assert(Split:forall b:bool,let c:=node_word t nodes ni(if b then 16 else 8) in c=n \/c=nl).
{ intro b;cbn zeta;rewrite Orient;destruct(Bool.eqb b side);auto. }
assert(Keep:forall i q,w2n i<=cap ->w2n q<w2n bits ->key_bit t(stored i)q=key_bit s(stored i)q).
{ intros i q B Q;unfold key_bit;rewrite(relink_bytes s t tab nodes cap ni nl n p ret BI BL BN BP T Read I L N P Run _ (Safe i q B Q));reflexivity. }
assert(Old:forall i q,live i ->tag i=bits ->w2n q<w2n bits ->key_bit t(stored i)q=key_bit s(stored i)q) by(intros;apply Keep;auto).
assert(NewPrefix:forall q,w2n q<w2n d ->key_bit t(stored nl)q=key_bit s(stored witness)q) by(intros q Q;rewrite Keep by lia;auto).
split.
- exact(spliced_key_partition s t nodes nodes bits ni nl n witness d live tag Tree New Fresh Free Dist Sub Located Edges Split stored stored Cut Leaf Old NewPrefix side Part ltac:(rewrite Keep by lia;exact NewBit) Opp Orient).
- exact(spliced_shared_prefix s t nodes nodes bits ni nl n witness d live tag Tree New Fresh Free Dist Sub Located Edges Split stored stored Prefix Cut Leaf Old NewPrefix).
Qed.
End Qz5b0.

Module Qz5b1.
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
Import Qz56f Qz564 Qz566 Qz570 Qz568 Qz569.
Import alignment.
Import Qz559 Qz5a2 Qz595 Qz591 Qz598 Qz54c Qz546 Qz55a Qz5a6 Qz57c Qz592 Qz587 Qz582.
Import Qz1c0 Qz5a7 Qz1bf Qz51f Qz561 Qz5aa Qz55b Qz5b0 Qz5af.
Theorem publish_separated_split {F} (s t:state 64 F) tab keys nodes order root size stride pos ni nl n p d cap live tag key witness side ret:
let bits:=(n2w size*n2w 8)%w in let stored:=fun i=>slot_address keys i stride in
initialized_split s tab keys nodes order root size stride pos ni nl n p d cap live tag ->
(forall i,live i ->i<>n2w 0) ->w2n nl<=cap ->w2n pos<=cap ->ni<>nl ->ni<>n2w 0 ->nl<>n2w 0 ->~live ni ->~live nl ->live n ->
w2n d<w2n(tag n) ->below s nodes tag bits n witness ->tag witness=bits ->
partitioned_keys s nodes live tag stored bits ->shared_key_prefix s nodes live tag stored bits ->
key_bit s key d=Some side ->key_bit s(stored nl)d=Some side ->
(forall q,w2n q<w2n d ->key_bit s(stored nl)q=key_bit s(stored witness)q) ->
(forall x,tag x=bits ->below s nodes tag bits n x ->key_bit s(stored x)d=Some(negb side)) ->
w2n keys+(cap+1)*stride<=w2n nodes ->size<=stride ->separated_query tab order cap key size ->w2n key+size<=dimword 64 ->
has_word s(strlit "t")tab ->has_word s(strlit "ni")ni ->has_word s(strlit "nl")nl ->has_word s(strlit "n")n ->has_word s(strlit "p")p ->has_word s(strlit "key")key ->has_word s(strlit "d")d ->
evaluate(insertion_relink,s)=(Some(panSem.Return ret),t) ->
routed_index t tab nodes order(splice_root p ni root)size(pos+n2w 1)%w cap(inserted_live live ni nl)(inserted_tag tag ni nl d bits)stored.
Proof.
intros bits stored (Layout & (Root & Tree & TL & Back & Entries) & Parent & TI & D8 & D16) NZ BL Pos Dist IZ LZ Fresh Free Sub Cut Located Leaf Part Prefix Query NewBit Earlier Opp Room Width Above SR T I L N P K D Run.
assert(Ordinal:w2n(node_word s nodes nl 16)<=cap) by(rewrite(link_value _ _ _ _ _ Back);exact Pos).
pose proof(general_splice_indexed s t tab nodes order keys size stride cap root(pos+n2w 1)%w ni nl n p d live tag ret Layout Root Tree NZ BL Dist IZ LZ Fresh Free Sub Parent Cut TI TL Ordinal D8 D16 Entries T I L N P Run) as Done.
pose proof Layout as (Ranges & BI & _ & Low & _ & _ & _ & _ & _ & Ns & _).
pose proof Tree as (Ordered & _ & Bounds & _);pose proof Done as (_ & _ & _ & _ & _ & _ & _ & (NewTree & _) & _).
pose proof Ranges as (Hdr & NR & OR);change(w2n heap_limit) with 2952790016 in OR.
assert(Small:size*8<dimword 64) by(change(dimword 64) with 18446744073709551616;nia).
assert(WidthBits:w2n bits=size*8) by(unfold bits;rewrite word_mul_n2w,w2n_n2w,N.mod_small by exact Small;reflexivity).
assert(BP:w2n p<=cap) by(destruct Parent as [(-> & _)|(V & _)];[apply N.le_0_l|apply Bounds;exact V]).
assert(NP:ni<>p) by(destruct Parent as [(-> & _)|(V & _)];[exact IZ|intro Eq;apply Fresh;rewrite Eq;exact V]).
assert(Edge:live p ->recorded_edge s nodes p n) by(intro V;destruct Parent as [(Z & _)|(_ & _ & H)];[contradiction(NZ _ V Z)|exact H]).
assert(Safe:forall i q,w2n i<=cap ->w2n q<w2n bits ->away_from_links tab nodes cap(split_byte_cell(stored i)q)).
{ intros i q Ix Q;set(j:=w2n q/8);assert(J:j<size) by(unfold j;apply N.Div0.div_lt_upper_bound;lia).
assert(Prod:w2n i*stride<=cap*stride) by(apply N.mul_le_mono_r;exact Ix).
assert(Slot:w2n(stored i)=w2n keys+w2n i*stride) by(unfold stored,slot_address;apply byte_offset_value;pose proof(w2n_lt nodes);nia).
assert(Addr:w2n(byte_offset(stored i)j)=w2n(stored i)+j) by(apply byte_offset_value;pose proof(w2n_lt nodes);nia).
change(away_from_links tab nodes cap(byte_align(byte_offset(stored i)j)));apply(key_byte_away _ _ _ _ _ Ranges);lia. }
assert(Away:away_from_links tab nodes cap(split_byte_cell key d)).
{ pose proof(proj1(proj2(Ordered n Sub))) as Bound;change(w2n(tag n)<=w2n bits) in Bound.
assert(B:w2n d/8<size) by(apply N.Div0.div_lt_upper_bound;lia).
exact(proj1(proj2(separated_byte_addresses tab nodes order cap key size Ranges Above SR (w2n d/8) B))). }
split;[exact Done|rewrite <-word_mul_n2w;exact(relink_preserves_key_routing s t tab nodes order cap bits ni nl n p witness d key live tag stored side ret Ordered NewTree Fresh Free Dist NP Sub Located Leaf Cut Bounds NZ Edge Part Prefix Query NewBit Earlier Opp Ranges BI BL BP Away Safe T (header_read_at _ _ _ _ T(proj1 Ns)(proj2 Ns)) I L N P K D Run)].
Qed.
Theorem separated_leaf_key_facts {F} (s t:state 64 F) tab keys nodes order pos size stride cap root nl n witness d key side live tag value ret:
let bits:=(n2w size*n2w 8)%w in let stored:=fun i=>slot_address keys i stride in
insertion_table_layout s tab keys nodes order pos size stride cap ->node_header s tab(n2w 0)nl cap stride ->
rollback_tree s nodes root bits cap live tag ->live n ->~live nl ->w2n nl<=cap ->w2n pos<cap ->w2n d<w2n bits ->
split_key_facts s nodes bits live tag stored n witness d side ->key_bit s key d=Some side ->
(forall q,w2n q<w2n d ->key_bit s key q=key_bit s(stored witness)q) ->
separated_query tab order cap key size ->w2n key+size<=dimword 64 ->
mapped s ->has_word s(strlit "t")tab ->has_word s(strlit "key")key ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->
evaluate(function_body guestFn_htab_new_leaf,s)=(Some(panSem.Return ret),t) ->
staged_key_facts t nodes bits live tag stored n witness d nl key side.
Proof.
intros bits stored Lay Head Tree Sub Fresh B Pos Cut Facts Query Earlier Above SR M T K V Run.
pose proof Lay as (Ranges & Low & Room & _ & Width & _);pose proof Ranges as (_ & NR & OR);change(w2n heap_limit) with 2952790016 in OR.
assert(WidthBits:w2n bits=size*8) by(unfold bits;rewrite word_mul_n2w,w2n_n2w,N.mod_small;[reflexivity|change(dimword 64) with 18446744073709551616;nia]).
assert(Prod:w2n nl*stride<=cap*stride) by(apply N.mul_le_mono_r;exact B).
assert(Sep:w2n(slot_address keys nl stride)+size<=w2n key \/w2n key+size<=w2n(slot_address keys nl stride)).
{ unfold slot_address;rewrite byte_offset_value by(pose proof(w2n_lt nodes);nia);unfold separated_query,key_above_table in Above;nia. }
pose proof(unused_leaf_bits s t tab nl size stride keys nodes order pos cap value key ret K SR Sep
ltac:(intros j J;apply(proj1(proj1(proj2(separated_byte_addresses tab nodes order cap key size Ranges Above SR j J)))64);lia)
M T V Head B Pos Lay Run) as Copy.
destruct(unused_leaf_old_records s t tab nl size stride keys nodes order pos cap value ret M T V Head B Pos Lay Run) as (Keep & _).
pose proof Tree as (O & _ & Bound & _).
assert(Field:forall i off,live i ->off<32 ->memory t(node_field_word nodes i(n2w off))=memory s(node_field_word nodes i(n2w off))) by(intros i off L J;apply Keep;[exact(Bound i L)|intro E;apply Fresh;rewrite <-E;exact L|exact J]).
assert(Tr:rollback_tree t nodes root bits cap live tag).
{ apply(rollback_tree_transfer s t nodes nodes root bits cap live tag Tree);intros i off L J;split;[exact(Field i off L J)|rewrite(proj1(evaluate_invariants _ _ _ _ Run));auto]. }
assert(Links:link_frame s t nodes nodes bits live tag) by(intros i b L I;unfold node_word;rewrite Field;[reflexivity|exact L|destruct b;reflexivity]).
assert(Old:forall i q,live i ->tag i=bits ->w2n q<w2n bits ->key_bit t(stored i)q=key_bit s(stored i)q).
{ intros i q L _ Q;apply(proj2(Copy q ltac:(lia)));[intro Eq;apply Fresh;rewrite <-Eq;exact L|exact(Bound i L)]. }
split;[exact(move_split_key_facts s t nodes nodes bits live tag stored stored n witness d side O(proj1 Tr) Sub Cut Links Old Facts)|].
split;[rewrite(unused_leaf_keeps_separated_query s t tab nl size stride keys nodes order pos cap value key ret M T V Head B Pos Lay Above SR Run d ltac:(lia));exact Query|].
split;[unfold stored;rewrite(proj1(Copy d ltac:(lia)));exact Query|].
destruct Facts as (Path & Leaf & _);destruct(transport_descendant s s nodes nodes bits live tag O n witness ltac:(unfold link_frame;intros;reflexivity) Path Sub) as (Valid & _).
intros q Q;rewrite(Old witness q Valid Leaf ltac:(lia));unfold stored;rewrite(proj1(Copy q ltac:(lia)));exact(Earlier q Q).
Qed.
End Qz5b1.

Module Qz5b2.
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
Import Qz56f Qz564 Qz566 Qz570 Qz568 Qz569.
Import alignment.
Import Qz559 Qz5a2 Qz595 Qz591 Qz598 Qz54c Qz546 Qz55a Qz5a6 Qz57c Qz592 Qz587 Qz582.
Theorem fresh_internal_routed {F} (s t:state 64 F) tab nodes order keys size stride cap root pos ni nl n p d live tag key witness side ret:
let bits:=(n2w size*n2w 8)%w in let stored:=fun i=>slot_address keys i stride in let count:=(pos+n2w 1)%w in
leaf_array_layout s tab ni size stride keys nodes order count cap ->staged_leaf_index s tab nodes order root(n2w size)pos nl cap live tag ->
(forall i,live i ->i<>n2w 0) ->w2n nl<=cap ->w2n pos<=cap ->ni<>nl ->ni<>n2w 0 ->nl<>n2w 0 ->~live ni ->~live nl ->live n ->
insertion_parent live tag(recorded_edge s nodes)root d p n ->w2n d<w2n(tag n) ->
staged_key_facts s nodes bits live tag stored n witness d nl key side ->w2n keys+(cap+1)*stride<=w2n nodes ->size<=stride ->separated_query tab order cap key size ->w2n key+size<=dimword 64 ->
unused_node_header s tab ni(n2w cap) ->code s=guest_table ->has_word s(strlit "d")d ->
has_word s(strlit "t")tab ->has_word s(strlit "nl")nl ->has_word s(strlit "n")n ->has_word s(strlit "p")p ->has_word s(strlit "key")key ->
evaluate(insertion_internal,s)=(Some(panSem.Return ret),t) ->
routed_index t tab nodes order(splice_root p ni root)size count cap(inserted_live live ni nl)(inserted_tag tag ni nl d bits)stored.
Proof.
intros bits stored count Layout (Root & Tree & TL & Back & Entries) NZ BL Pos Dist IZ LZ Fresh Free Sub Par Strict (Facts & Query & NewBit & Earlier) Room Width Above SR Head Code Bit T L N P K Run.
change insertion_internal with (DecCall(strlit "ni")One(strlit "htab_new_internal")[Var Local(strlit "t");Var Local(strlit "d")]insertion_relink) in Run.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Run) as (vs & pc & ls & sh & id & z & fin & Args & Look & Call & Tail & ->).
cbn [extra.OPT_MMAP eval] in Args;rewrite T,Bit in Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "htab_new_internal")=Some([(strlit "t",One);(strlit "bit",One)],(function_body guestFn_htab_new_internal,One))) by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite Code,Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st) in * end.
pose proof Layout as (Ranges & BI & Count & Low & _ & _ & _ & _ & _ & Ns & _).
assert(Ix:w2n ni<=w2n(n2w cap:word 64)).
{ pose proof Ranges as (Lo & NR & OR);change(w2n heap_limit) with 2952790016 in OR;rewrite w2n_n2w,N.mod_small;[exact BI|change(cap<18446744073709551616);lia]. }
assert(Domain:forall off,off=8 \/off=16 \/off=24 ->memaddrs s(node_field_word nodes ni(n2w off))).
{ intros off Test;apply(unused_internal_domains entry z tab nodes ni (n2w cap) d id Code eq_refl eq_refl Head Ix Ns Call);cbn [List.In];intuition congruence. }
destruct(unused_internal_frame entry z tab nodes order ni cap d id Ranges BI Code eq_refl eq_refl Head Ns Call) as (-> & Internal & Header & Other & Order).
lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st) in * end.
assert(Dom:memaddrs pre=memaddrs s) by exact(proj1(evaluate_invariants _ _ _ _ Call)).
assert(Lay:leaf_array_layout pre tab ni size stride keys nodes order count cap) by exact(leaf_layout_transfer s pre _ _ _ _ _ _ _ _ _ Dom Header Layout).
pose proof Tree as (_ & Top & Bounds & _).
assert(BN:w2n n<=cap) by exact(Bounds n Sub).
assert(Field:forall i off,live i ->off<32 ->memory pre(node_field_word nodes i(n2w off))=memory s(node_field_word nodes i(n2w off))).
{ intros i off V Small;apply Other;[apply Bounds;exact V|intro Eq;apply Fresh;rewrite <-Eq;exact V|exact Small]. }
assert(Tr:rollback_tree pre nodes root bits cap live tag).
{ apply(rollback_tree_transfer s pre nodes nodes root bits cap live tag Tree);intros i off V Small;split;[exact(Field i off V Small)|rewrite Dom;auto]. }
assert(Pr:insertion_parent live tag(recorded_edge pre nodes)root d p n).
{ destruct Par as [R|(VP & Cut & Edge)];[left;exact R|right;split;[exact VP|split;[exact Cut|]]].
unfold recorded_edge,node_link in *;rewrite(Field p 8 VP ltac:(reflexivity)),(Field p 16 VP ltac:(reflexivity));exact Edge. }
assert(Ready:initialized_split pre tab keys nodes order root size stride pos ni nl n p d cap live tag).
{ split;[exact Lay|split;[|split;[exact Pr|split;[split;[exact Internal|rewrite Dom;apply Domain;auto]|split;rewrite Dom;apply Domain;auto]]]].
split;[destruct Root as (RD & Cell);split;[rewrite Dom;exact RD|change(gas_cell z tab 56=Word root);rewrite Header by lia;exact Cell]|split;[exact Tr|]].
split;[destruct TL as (Val & DomL);split;[unfold node_link;change(memory pre) with (memory z);rewrite(Other nl 24 BL ltac:(congruence) ltac:(lia));exact Val|rewrite Dom;exact DomL]|].
split;[unfold node_link;change(memory pre) with (memory z);rewrite(Other nl 16 BL ltac:(congruence) ltac:(lia));exact Back|].
intros j J;change(w2n j<w2n count) in J;destruct(Entries j J) as (v & E & Valid);exists v;split;[change(memory pre) with (memory z);rewrite(Order j ltac:(lia));exact E|exact Valid]. }
pose proof(unused_internal_bytes entry z tab nodes order ni cap d _ Ranges BI Code eq_refl eq_refl Head Ns Call) as Bytes.
pose proof Ranges as (_ & NR & OR);change(w2n heap_limit) with 2952790016 in OR.
assert(W:w2n bits=size*8) by(unfold bits;rewrite word_mul_n2w,w2n_n2w,N.mod_small;[reflexivity|change(dimword 64) with 18446744073709551616;nia]).
assert(BoundD:w2n d<w2n bits) by(apply(N.lt_le_trans _ _ _ Strict);exact(proj1(proj2(proj1 Tree n Sub)))).
assert(Stable:forall i q,w2n i<=cap ->w2n q<w2n bits ->key_bit pre(stored i)q=key_bit s(stored i)q).
{ intros i q B Q;change(key_bit pre) with (key_bit z);unfold key_bit;rewrite Bytes;[reflexivity|].
set(j:=w2n q/8);assert(J:j<size) by(unfold j;apply N.Div0.div_lt_upper_bound;lia).
assert(Prod:w2n i*stride<=cap*stride) by(apply N.mul_le_mono_r;exact B).
assert(Slot:w2n(stored i)=w2n keys+w2n i*stride) by(unfold stored,slot_address;apply byte_offset_value;pose proof(w2n_lt nodes);nia).
apply(key_byte_away _ _ _ _ _ Ranges);change(w2n(stored i+n2w j)%w) with (w2n(byte_offset(stored i)j));rewrite byte_offset_value by(pose proof(w2n_lt nodes);nia);lia. }
assert(Links:link_frame s pre nodes nodes bits live tag) by(intros i b V H;unfold node_word;rewrite Field;[reflexivity|exact V|destruct b;reflexivity]).
destruct(move_split_key_facts s pre nodes nodes bits live tag stored stored n witness d side (proj1 Tree)(proj1 Tr) Sub BoundD Links ltac:(intros;apply Stable;auto) Facts) as (Located & Leaf & Part & Prefix & Opp).
assert(Witness:live witness) by(exact(proj1(transport_descendant pre pre nodes nodes bits live tag (proj1 Tr) n witness ltac:(unfold link_frame;intros;reflexivity) Located Sub))).
change(routed_index fin tab nodes order(splice_root p ni root)size count cap(inserted_live live ni nl)(inserted_tag tag ni nl d bits)stored).
apply(publish_separated_split pre fin tab keys nodes order root size stride pos ni nl n p d cap live tag key witness side ret Ready NZ BL Pos Dist IZ LZ Fresh Free Sub Strict Located Leaf Part Prefix).
- change(key_bit z key d=Some side);unfold key_bit;rewrite Bytes;[exact Query|apply(proj1(proj2(separated_byte_addresses tab nodes order cap key size Ranges Above SR (w2n d/8) ltac:(apply N.Div0.div_lt_upper_bound;lia))))].
- exact(eq_trans(Stable nl d BL BoundD)NewBit).
- intros q Q;change(key_bit pre(stored nl)q=key_bit pre(stored witness)q);rewrite(Stable nl q BL ltac:(lia)),(Stable witness q (Bounds witness Witness) ltac:(lia));exact(Earlier q Q).
- exact Opp.
- exact Room.
- exact Width.
- exact Above.
- exact SR.
- apply bind_other;[discriminate|exact T].
- apply bind_same.
- apply bind_other;[discriminate|exact L].
- apply bind_other;[discriminate|exact N].
- apply bind_other;[discriminate|exact P].
- apply bind_other;[discriminate|exact K].
- apply bind_other;[discriminate|exact Bit].
- exact Tail.
Qed.
End Qz5b2.

Module Qz5b3.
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
Theorem fresh_pair_routed {F} (s t:state 64 F) tab keys nodes order pos size stride cap root next n p d live tag key witness side value ret:
let ni:=(next+n2w 1)%w in let count:=(pos+n2w 1)%w in let bits:=(n2w size*n2w 8)%w in let stored:=fun i=>slot_address keys i stride in
insertion_table_layout s tab keys nodes order pos size stride cap ->
indexed_rollback_table s tab nodes order root(n2w size)pos cap live tag ->
node_header s tab(n2w 0)next cap stride ->w2n next+1<=cap ->w2n pos<cap ->next<>n2w 0 ->
(forall i,live i ->i<>n2w 0) ->~live ni ->~live next ->live n ->
insertion_parent live tag(recorded_edge s nodes)root d p n ->w2n d<w2n(tag n) ->
split_key_facts s nodes bits live tag stored n witness d side ->key_bit s key d=Some side ->
(forall q,w2n q<w2n d ->key_bit s key q=key_bit s(stored witness)q) ->
separated_query tab order cap key size ->w2n key+size<=dimword 64 ->has_word s(strlit "key")key ->
mapped s ->has_word s(strlit "t")tab ->has_word s(strlit "d")d ->
FLOOKUP(locals s)(strlit "value")=Some(Val value) ->has_word s(strlit "n")n ->has_word s(strlit "p")p ->
evaluate(insertion_allocations,s)=(Some(panSem.Return ret),t) ->
routed_index t tab nodes order(splice_root p ni root)size count cap(inserted_live live ni next)(inserted_tag tag ni next d bits)stored.
Proof.
intros ni count bits stored Lay (Ranges & _ & _ & _ & _ & _ & Root & Tree & Index) Head Room Pos LZ NZ Fresh Free Sub Par Strict Facts Query Earlier Above SR K M T Bit V N P Run.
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
assert(Alloc:unused_node_header pre tab ni(n2w cap)) by(intros off w Cases;apply Next;destruct Cases as [Eq|[Eq|Eq]];auto).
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
pose proof(separated_leaf_key_facts entry z tab keys nodes order pos size stride cap root next n witness d key side live tag value (ValWord next) Lay Head Tree Sub Free B Pos ltac:(apply(N.lt_le_trans _ _ _ Strict);exact(proj1(proj2(proj1 Tree n Sub))))) as KF.
specialize(KF Facts Query Earlier Above SR M eq_refl eq_refl eq_refl Call).
pose proof Lay as (_ & _ & KeyRoom & _ & Width & _).
change(routed_index fin tab nodes order(splice_root p ni root)size count cap(inserted_live live ni next)(inserted_tag tag ni next d bits)stored).
exact(fresh_internal_routed pre fin tab nodes order keys size stride cap root pos ni next n p d live tag key witness side ret
(next_leaf_layout pre tab keys nodes order count size stride cap ni Layout ltac:(lia)) Stage NZ B ltac:(lia)
ltac:(intro Eq;rewrite Eq in IS;lia) ltac:(intro Eq;rewrite Eq in IS;change(0=w2n next+1) in IS;lia) LZ Fresh Free Sub Pr Strict KF KeyRoom Width Above SR Alloc
(eq_trans(evaluate_code_invariant _ _ _ _ Call)(proj1 M)) ltac:(apply bind_other;[discriminate|exact Bit]) ltac:(apply bind_other;[discriminate|exact T])
(bind_same _ _ _) ltac:(apply bind_other;[discriminate|exact N]) ltac:(apply bind_other;[discriminate|exact P]) ltac:(apply bind_other;[discriminate|exact K]) Tail).
Qed.
End Qz5b3.

Module Qz5b4.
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
Import Qz56f Qz564 Qz566 Qz570 Qz568 Qz569.
Import Qz1c0 Qz520 Qz514 Qz531 Qz593.
Definition fresh_layout {F} (s:state 64 F) tab keys nodes order pos size stride cap next:=
insertion_table_layout s tab keys nodes order pos size stride cap /\node_header s tab(n2w 0) next cap stride.
Lemma transport_fresh_layout {F} (s t:state 64 F) tab keys nodes order pos size stride cap next:
(forall off w,off<88 ->off<>56 ->leaf_table_slot s tab off w ->leaf_table_slot t tab off w) ->
fresh_layout s tab keys nodes order pos size stride cap next ->fresh_layout t tab keys nodes order pos size stride cap next.
Proof.
intros Keep ((R & Low & Hi & P & W & Len & Str & K & Ns & Count & Ord) & Head).
split;[unfold insertion_table_layout;repeat first[assumption|solve[apply Keep;[lia|discriminate|assumption]]|split]|].
intros off w Cases;change(leaf_table_slot t tab off w);apply Keep;[| |apply Head;exact Cases];destruct Cases as [[= -> ->]|[[= -> ->]|[[= -> ->]|[= -> ->]]]];lia.
Qed.
Lemma allocated_internal_layout {F} (s t:state 64 F) tab keys nodes order pos size stride cap ni d ret:
fresh_layout s tab keys nodes order pos size stride cap ni ->w2n ni<=cap ->
code s=guest_table ->has_word s(strlit "t")tab ->has_word s(strlit "bit")d ->
evaluate(function_body guestFn_htab_new_internal,s)=(Some(panSem.Return ret),t) ->
ret=ValWord ni /\fresh_layout t tab keys nodes order pos size stride cap(ni+n2w 1)%w.
Proof.
intros (Layout & Head) BI Code T Bit Run;pose proof Layout as (R & Low & Hi & Pos & W & Len & Str & K & Ns & Count & Ord).
pose proof R as (Lo & NR & OR);change(w2n heap_limit) with 2952790016 in OR.
assert(Ix:w2n ni<=w2n(n2w cap:word 64)) by(rewrite w2n_n2w,N.mod_small;[exact BI|change(cap<18446744073709551616);lia]).
assert(H:unused_node_header s tab ni(n2w cap)) by(intros off w Cases;apply Head;destruct Cases as [Eq|[Eq|Eq]];auto).
destruct(unused_internal_words s t tab nodes ni(n2w cap)d ret Code T Bit H Ix Ns Run) as (-> & Cells).
assert(Sep:nodes_separate tab nodes cap) by(unfold nodes_separate;pose proof(w2n_lt order);split;[lia|split;[lia|auto]]).
assert(Raw:forall off,off<88 ->gas_cell t tab off=if decide(off=64) then Word(ni+n2w 1)%w else gas_cell s tab off).
{ intros off Small;unfold gas_cell;rewrite Cells,initialized_word_elsewhere.
- destruct(decide(off=64)) as [->|Ne];destruct(decide _);try congruence;exfalso;apply Ne;apply offset_equal in e;[exact e|change(off<18446744073709551616);lia|reflexivity].
- intros (k & In & Eq);apply(header_outside_nodes tab nodes cap ni(n2w k)off Sep BI ltac:(cbn [List.In] in In;rewrite w2n_n2w,N.mod_small;[lia|change(k<18446744073709551616);lia]) ltac:(lia));exact Eq. }
pose proof(proj1(evaluate_invariants _ _ _ _ Run)) as Dom.
assert(Keep:forall off w,off<88 ->off<>64 ->leaf_table_slot s tab off w ->leaf_table_slot t tab off w).
{ intros off w Small Diff (D & Old);split;[rewrite Dom;exact D|rewrite Raw by lia;destruct(decide _);congruence]. }
split;[reflexivity|split;[unfold insertion_table_layout;repeat first[assumption|solve[apply Keep;[lia|discriminate|assumption]]|split]|]].
intros off w Cases;change(leaf_table_slot t tab off w);destruct Cases as [[= -> ->]|[[= -> ->]|[[= -> ->]|[= -> ->]]]].
1,3,4:apply Keep;[lia|discriminate|apply Head;auto 8].
split;[rewrite Dom;exact(proj1(Head 64 ni (or_intror(or_introl eq_refl))))|rewrite Raw by lia;reflexivity].
Qed.
End Qz5b4.

Module Qz5b5.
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
Import Qz56f Qz564 Qz566 Qz570 Qz568 Qz569.
Import Qz5b4 Qz1c0.
Theorem internal_relink_layout {F} (s t:state 64 F) tab keys nodes order pos size stride cap ni nl n p d ret:
fresh_layout s tab keys nodes order pos size stride cap ni ->w2n ni<=cap ->w2n nl<=cap ->w2n n<=cap ->w2n p<=cap ->
code s=guest_table ->has_word s(strlit "t")tab ->has_word s(strlit "d")d ->has_word s(strlit "nl")nl ->has_word s(strlit "n")n ->has_word s(strlit "p")p ->
evaluate(insertion_internal,s)=(Some(panSem.Return ret),t) ->fresh_layout t tab keys nodes order pos size stride cap(ni+n2w 1)%w.
Proof.
intros Layout BI BL BN BP Code T Bit L N P Run.
change insertion_internal with (DecCall(strlit "ni")One(strlit "htab_new_internal")[Var Local(strlit "t");Var Local(strlit "d")]insertion_relink) in Run.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Run) as (vs & pc & ls & sh & id & z & fin & Args & Look & Call & Tail & ->).
cbn [extra.OPT_MMAP eval] in Args;rewrite T,Bit in Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "htab_new_internal")=Some([(strlit "t",One);(strlit "bit",One)],(function_body guestFn_htab_new_internal,One))) by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite Code,Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st) in * end.
destruct(allocated_internal_layout entry z tab keys nodes order pos size stride cap ni d id Layout BI Code eq_refl eq_refl Call) as (-> & New).
lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st) in * end.
pose proof New as ((Range & _ & _ & _ & _ & _ & _ & _ & Ns & _) & _).
assert(Tp:has_word pre(strlit "t")tab) by(apply bind_other;[discriminate|exact T]).
assert(Read:eval pre(table_arg 40)=Some(ValWord nodes)) by(exact(header_read_at pre tab 40 nodes Tp (proj1 Ns)(proj2 Ns))).
assert(Binds:forall k,List.In k link_indices ->exists i,has_word pre k i /\w2n i<=cap).
{ intros k [<-|[<-|[<-|[<-|Bad]]]];try contradiction.
- exists ni;split;[apply bind_same|exact BI].
- exists nl;split;[apply bind_other;[discriminate|exact L]|exact BL].
- exists n;split;[apply bind_other;[discriminate|exact N]|exact BN].
- exists p;split;[apply bind_other;[discriminate|exact P]|exact BP]. }
change(fresh_layout fin tab keys nodes order pos size stride cap(ni+n2w 1)%w).
apply(transport_fresh_layout pre fin);[|exact New].
intros off w Small Keep Slot;exact(relink_table_field pre fin tab nodes order cap w off ret Small Keep Range Tp Read Slot Binds Tail).
Qed.
End Qz5b5.

Module Qz5b6.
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
Import Qz593 Qz1c3 Qz5b4 Qz5b5.
Theorem fresh_pair_layout {F} (s t:state 64 F) tab keys nodes order pos size stride cap next n p d value ret:
fresh_layout s tab keys nodes order pos size stride cap next ->w2n next+1<=cap ->w2n pos<cap ->w2n n<=cap ->w2n p<=cap ->
mapped s ->has_word s(strlit "t")tab ->has_word s(strlit "d")d ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->has_word s(strlit "n")n ->has_word s(strlit "p")p ->
evaluate(insertion_allocations,s)=(Some(panSem.Return ret),t) ->
fresh_layout t tab keys nodes order(pos+n2w 1)%w size stride cap((next+n2w 1)+n2w 1)%w.
Proof.
intros (Lay & Head) Room Pos BN BP M T Bit V N P Run.
change insertion_allocations with (DecCall(strlit "nl")One(strlit "htab_new_leaf")[Var Local(strlit "t");Var Local(strlit "key");Var Local(strlit "value")]insertion_internal) in Run.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Run) as (vs & pc & ls & sh & id & z & fin & Args & Look & Call & Tail & ->).
cbn [extra.OPT_MMAP eval] in Args;rewrite T,V in Args;destruct(FLOOKUP(locals s)(strlit "key"));[injection Args as <-|discriminate Args].
assert(Fn:FLOOKUP guest_table(strlit "htab_new_leaf")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(function_body guestFn_htab_new_leaf,One))) by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st) in * end.
destruct(in_capacity_leaf_layout entry z tab next size stride keys nodes order pos cap value id M eq_refl eq_refl Head ltac:(lia) Pos Lay Call) as (-> & _ & Next & Layout).
lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st) in * end.
pose proof Lay as ((_ & _ & OR) & _);change(w2n heap_limit) with 2952790016 in OR.
assert(BI:w2n(next+n2w 1)%w<=cap) by(rewrite frame_slot_offset by(change(dimword 64) with 18446744073709551616;lia);lia).
exact(internal_relink_layout pre fin tab keys nodes order(pos+n2w 1)%w size stride cap(next+n2w 1)%w next n p d ret
(conj Layout Next) BI ltac:(lia) BN BP (eq_trans(evaluate_code_invariant _ _ _ _ Call)(proj1 M))
ltac:(apply bind_other;[discriminate|exact T]) ltac:(apply bind_other;[discriminate|exact Bit]) (bind_same _ _ _)
ltac:(apply bind_other;[discriminate|exact N]) ltac:(apply bind_other;[discriminate|exact P]) Tail).
Qed.
Lemma existing_fresh_layout {F} (s t:state 64 F) tab keys nodes order pos size stride cap next leaf value ret:
fresh_layout s tab keys nodes order pos size stride cap next ->w2n leaf<=cap ->has_word s(strlit "t")tab ->has_word s(strlit "leaf")leaf ->
eval s(Var Local(strlit "value"))=Some(Val value) ->evaluate(update_existing,s)=(Some(panSem.Return ret),t) ->
fresh_layout t tab keys nodes order pos size stride cap next.
Proof.
intros Layout B T L V Run;pose proof Layout as ((R & _ & _ & _ & _ & _ & _ & _ & Ns & _) & _).
destruct(update_existing_header s t tab nodes order cap leaf value ret R B (header_read_at s tab 40 nodes T(proj1 Ns)(proj2 Ns)) L V Run) as (Dom & H).
apply(transport_fresh_layout s t);[|exact Layout];intros off w Small _ (D & Slot);split;[rewrite Dom;exact D|rewrite H by lia;exact Slot].
Qed.
End Qz5b6.

Module Qz5b7.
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
Import Qz55b.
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

Import Qz583 Qz582 Qz559 Qz57f Qz1b3 Qza0 Qz7f Qz54d Qz1c1 Qz7a.
Import Qz5b3 Qz5a2 Qz592 Qz587 Qz591 Qz55a.
Import Qz5b4 Qz5b6.
Theorem searched_pair_state {F} (s t:state 64 F) tab keys nodes order pos size stride cap root next d live tag value key side leaf ret:
let ni:=(next+n2w 1)%w in let count:=(pos+n2w 1)%w in let bits:=(n2w size*n2w 8)%w in let stored:=fun i=>slot_address keys i stride in
insertion_table_layout s tab keys nodes order pos size stride cap ->
indexed_rollback_table s tab nodes order root(n2w size)pos cap live tag ->
node_header s tab(n2w 0)next cap stride ->0<w2n next ->w2n next+1<=cap ->w2n pos<cap ->
separated_query tab order cap key size ->w2n key+size<=dimword 64 ->
(forall i,live i ->0<w2n i<w2n next) ->mapped s ->has_word s(strlit "t")tab ->has_word s(strlit "d")d ->
FLOOKUP(locals s)(strlit "value")=Some(Val value) ->has_word s(strlit "key")key ->
w2n d<w2n bits ->tag leaf=bits ->partitioned_keys s nodes live tag stored bits ->shared_key_prefix s nodes live tag stored bits ->key_bit s key d=Some side ->key_bit s(stored leaf)d=Some(negb side) ->
(forall q,w2n q<w2n d ->key_bit s key q=key_bit s(stored leaf)q) ->
lookup_path(lookup_next s nodes key tag)(fun j=>j=n2w 0 \/tag j=bits)root leaf ->
evaluate(insertion_setup insertion_allocations,s)=(Some(panSem.Return ret),t) ->
exists p,fresh_layout t tab keys nodes order count size stride cap(ni+n2w 1)%w /\ routed_index t tab nodes order(splice_root p ni root)size count cap(inserted_live live ni next)(inserted_tag tag ni next d bits)stored.
Proof.
intros ni count bits stored Lay Index Head Nonzero Room Pos Above SR Before M T D V Key Cut Leaf Parts Prefix Query Opp Earlier Path Run.
pose proof Index as ((Lo & NR & OR) & _ & _ & _ & [ND NV] & _ & [RD RV] & (Tree & Top & _) & _).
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
assert(Post:routed_index fin tab nodes order(splice_root p ni root)size count cap(inserted_live live ni next)(inserted_tag tag ni next d bits)stored).
{ apply(fresh_pair_routed u fin tab keys nodes order pos size stride cap root next i p d live tag key leaf side value ret);try assumption.
all:first [change(insertion_table_layout(state_frame u)tab keys nodes order pos size stride cap)|change(indexed_rollback_table(state_frame u)tab nodes order root(n2w size)pos cap live tag)|change(node_header(state_frame u)tab(n2w 0)next cap stride)|change(insertion_parent live tag(recorded_edge(state_frame u)nodes)root d p i)|change(mapped(state_frame u))|change(split_key_facts(state_frame u)nodes bits live tag stored i leaf d side)|change(key_bit(state_frame u)key d=Some side)|change(forall q,w2n q<w2n d ->key_bit(state_frame u)key q=key_bit(state_frame u)(stored leaf)q)];rewrite Fr;assumption. }
assert(LayU:fresh_layout u tab keys nodes order pos size stride cap next).
{ change(fresh_layout(state_frame u)tab keys nodes order pos size stride cap next);rewrite Fr;exact(conj Lay Head). }
assert(BN:w2n i<=cap) by(pose proof(Before i L);lia).
assert(BP:w2n p<=cap) by(destruct Par as [(-> & _)|(VP & _)];[apply N.le_0_l|pose proof(Before p VP);lia]).
pose proof(fresh_pair_layout u fin tab keys nodes order pos size stride cap next i p d value ret LayU Room Pos BN BP ltac:(change(mapped(state_frame u));rewrite Fr;exact M) Tu Du Vu I P Tail) as Allocator.
exists p;split.
- change(fresh_layout(state_frame t)tab keys nodes order count size stride cap(ni+n2w 1)%w);rewrite <-Final;exact Allocator.
- change(routed_index(state_frame t)tab nodes order(splice_root p ni root)size count cap(inserted_live live ni next)(inserted_tag tag ni next d bits)stored);rewrite <-Final;exact Post.
Qed.
End Qz5b7.

Module Qz5b8.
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
Import Qz11 Qz75 Qzf6 Qz116 Qz1e Qz25 Qz6f Qzeb Qzd Qzb Qz104 Qz145 Qz8a Qzf Qz74 Qz9d Qz119.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1f Qz1b0 Qz10 Qz70 Qz99 Qzc.
Import Qz542 Qz1b2.
Import Qz543 Qza0 Qz197 Qz8e.
Import Qz544.
Import Qz545.
Import alignment byte.
Import Qz551.

Import SourceSemantics Parameters.
Import Qz552.
Import Qz553 Qz1a2.
Import Qz554.
Import Qz555 Qza0 Qz8e.
Import Qz556.
Import Qz557 Qz54a.
Definition hash_checks:list(bool*N):=[(false,0);(false,8);(false,16);(false,24)].
Lemma aligned_hash_arm {F} (s:state 64 F):has_word s(strlit "n")(n2w 32) ->
evaluate(aligned_comparisons,s)=evaluate(fixed_comparisons hash_checks,s).
Proof.
intro N;unfold aligned_comparisons;rewrite account_comparison_shape;rewrite seq_from_skip by(rewrite if_zero;[rewrite(evaluate_eqn panLang.Skip);reflexivity|rewrite(size_check _ _ _ N);reflexivity]).
change cmp32 with (If(size_guard 32)(fixed_comparisons hash_checks)panLang.Skip).
apply seq_from_left;[apply if_one;rewrite(size_check _ _ _ N);reflexivity|apply fixed_comparisons_exit].
Qed.
Theorem rejected_hash_key {F} (s t:state 64 F) a b:
mapped s ->has_word s(strlit "a")a ->has_word s(strlit "b")b ->has_word s cn(n2w 32) ->
evaluate(function_body guestFn_memeq,s)=(Some(panSem.Return(ValWord(n2w 0))),t) ->
different_keys s a b 32.
Proof.
intros M A B Len Run;rewrite <-cmp_program_shape in Run.
destruct(returned_decl _ _ _ _ _ _ _ Run) as (zero & fin & [= <-] & Body & _).
set(st:=set_var ci(ValWord(n2w 0))s) in *.
assert(AS:has_word st(strlit "a")a) by(apply bind_other;[discriminate|exact A]).
assert(BS:has_word st(strlit "b")b) by(apply bind_other;[discriminate|exact B]).
assert(LS:has_word st cn(n2w 32)) by(apply bind_other;[discriminate|exact Len]).
change(evaluate(Seq(If(alignment_test cmp_parts)aligned_comparisons panLang.Skip)(scan_suffix ci cn cmp_parts),st)=(Some(panSem.Return(ValWord(n2w 0))),fin)) in Body.
apply(different_keys_frame s st _ _ _ eq_refl).
rewrite evaluate_eqn in Body;cbn [evaluate_body] in Body;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _)) in Body;cbn [evaluate_body] in Body.
destruct(eval st(alignment_test cmp_parts)) as [[[flag]| | ]|];try discriminate Body;destruct(negb _).
- rewrite(aligned_hash_arm st LS) in Body;destruct(evaluate(fixed_comparisons hash_checks,st)) as [[rr|] u] eqn:E;
[injection Body as -> _|contradiction(fixed_comparisons_exit _ _ _ E)].
apply(fixed_comparisons_reject hash_checks st u a b 32);[intros single off In;cbn [hash_checks List.In] in In;repeat destruct In as [Eq|In];try contradiction;injection Eq as <- <-;vm_compute;discriminate || reflexivity|exact(proj2 M)|exact AS|exact BS|exact E].
- rewrite(evaluate_eqn panLang.Skip) in Body;cbn [evaluate_body] in Body;
apply(memeq_suffix_reject st fin a b 0 32 M AS BS (N.le_0_l _) eq_refl (conj(bind_same _ _ _) LS) Body).
Qed.
End Qz5b8.

Module Qz5b9.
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
Import Qz11 Qz75 Qzf6 Qz116 Qz1e Qz25 Qz6f Qzeb Qzd Qzb Qz104 Qz145 Qz8a Qzf Qz74 Qz9d Qz119.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1f Qz1b0 Qz10 Qz70 Qz99 Qzc.
Import Qz542 Qz1b2.
Import Qz543 Qza0 Qz197 Qz8e.
Import Qz544.
Import Qz545.
Import alignment byte.
Import Qz551.

Import SourceSemantics Parameters.
Import Qz552.
Import Qz553 Qz1a2.
Import Qz554.
Import Qz555 Qza0 Qz8e.
Import Qz556.
Import Qz557 Qz54a.
Fixpoint streaming_word_checks (offs:list N) (d:N):prog 64:=
match offs with []=>Assign Local ci (Qzb.increment ci(n2w d))
|off::tl=>Seq(reject_if_unequal(panLang.Load One(indexed_key_address(strlit "a")off))
(panLang.Load One(indexed_key_address(strlit "b")off)))(streaming_word_checks tl d) end.
Example word_loop_shape:word_block cmp_parts=streaming_word_checks [0] 8.
Proof. reflexivity. Qed.
Example wide_loop_shape:wide_block cmp_parts=streaming_word_checks [0;8;16;24] 32.
Proof. reflexivity. Qed.
Lemma streaming_word_rejection {F} offs (s t:state 64 F) a b d i size:
(forall off,List.In off offs ->off+8<=d) ->i+d<=size ->memaddrs s=ordinaryDomain ->
has_word s(strlit "a")a ->has_word s(strlit "b")b ->has_word s ci(n2w i) ->
evaluate(streaming_word_checks offs d,s)=(Some(panSem.Return(ValWord(n2w 0))),t) ->different_keys s a b size.
Proof.
induction offs as [|off tl IH];intros Fit Room Dom A B I Run.
- cbn [streaming_word_checks] in Run;rewrite evaluate_eqn in Run;cbn [evaluate_body] in Run;destruct(eval _ _) in Run;[destruct(is_valid_value _ _ _ _) in Run|];discriminate Run.
- destruct(mismatch_or_tail _ _ _ _ _ Run) as [(x & y & X & Y & Ne)|Next].
+ assert(O:off+8<=d) by(apply Fit;left;reflexivity).
exact(compared_load_mismatch s a b size (i+off) false _ _ x y Dom ltac:(change(i+off+8<=size);lia)
(indexed_key_eval _ _ _ _ _ A I)(indexed_key_eval _ _ _ _ _ B I) X Y Ne).
+ apply IH;try assumption;intros j V;apply Fit;right;exact V.
Qed.
Lemma word_comparison_loop_rejection {F} (body:prog 64) offs d full(s t:state 64 F) a b i size:
body=streaming_word_checks offs d ->(forall off,List.In off offs ->off+8<=d) ->
counter_effect ci body=Some d ->counter_effect cn body=Some 0 ->
framed(strlit "a")body=true ->framed(strlit "b")body=true ->read_only(fun _=>false)body=true ->
(full=false ->d=1) ->size+d<dimword 64 ->mapped s ->has_word s(strlit "a")a ->has_word s(strlit "b")b ->
i<=size ->cursor s ci cn i size ->
evaluate(While(chunk_guard ci cn d full)body,s)=(Some(panSem.Return(ValWord(n2w 0))),t) ->different_keys s a b size.
Proof.
intros Shape Fits Inc Keep FA FB RO Unit Fit;remember(clock s) as fuel;revert s Heqfuel i.
induction fuel as [fuel IH] using(well_founded_induction N.lt_wf_0).
intros s -> i Map A B Le Cur Run;rewrite evaluate_eqn in Run;cbn [evaluate_body] in Run;
rewrite(chunk_guard_eval _ _ _ _ _ _ _ Cur Le Fit Unit) in Run.
destruct(N.leb_spec (i+d) size) as [Room|];[|discriminate Run].
cbn [ValWord] in Run;change(negb(bool_decide((n2w 1:word 64)=n2w 0))) with true in Run;
destruct(clock s=?0) eqn:Zero;[discriminate Run|apply N.eqb_neq in Zero];rewrite fix_clock_evaluate in Run.
destruct Cur as (I & Len);pose proof(counter_effect_sound _ _ _ Inc (dec_clock s) _ I) as Next.
pose proof(counter_effect_sound _ _ _ Keep (dec_clock s) _ Len) as Same.
destruct(evaluate(body,dec_clock s)) as [[rr|] u] eqn:Step;[destruct rr|];try discriminate Run;try contradiction.
- injection Run as Rv End;subst;exact(streaming_word_rejection _ (dec_clock s) _ _ _ _ _ _ Fits Room (proj2 Map) A B I Step).
- pose proof(@read_only_observation F _ (fun y=>y) (fun _=>false) ltac:(intros f Bad;discriminate Bad) body RO (dec_clock s) u _ (proj1 Map) Step) as Frame.
apply(different_keys_frame s u _ _ _ Frame).
pose proof(evaluate_clock _ _ _ _ Step) as Cl;cbn [clock dec_clock set_clock] in Cl;rewrite word_add_n2w in Next;rewrite(proj1 WORD_ADD_0) in Same.
eapply(IH (clock u) ltac:(lia) u eq_refl (i+d) (mapped_preserved _ _ _ _ Step Map));try exact Room;try exact Run;try exact(conj Next Same).
+ unfold has_word;rewrite(framed_sound _ _ FA _ _ _ Step Logic.I);exact A.
+ unfold has_word;rewrite(framed_sound _ _ FB _ _ _ Step Logic.I);exact B.
Qed.
End Qz5b9.

Module Qz5ba.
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
Import Qz11 Qz75 Qzf6 Qz116 Qz1e Qz25 Qz6f Qzeb Qzd Qzb Qz104 Qz145 Qz8a Qzf Qz74 Qz9d Qz119.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1f Qz1b0 Qz10 Qz70 Qz99 Qzc.
Import Qz542 Qz1b2.
Import Qz543 Qza0 Qz197 Qz8e.
Import Qz544.
Import Qz545.
Import alignment byte.
Import Qz551.

Import SourceSemantics Parameters.
Import Qz552.
Import Qz553 Qz1a2.
Import Qz554.
Import Qz555 Qza0 Qz8e.
Import Qz556.
Import Qz557 Qz54a.
Import Qz5b9.
Definition fallback_compare:=Seq(chunk ci cn 32(wide_block cmp_parts))(chunk ci cn 8(word_block cmp_parts)).
Lemma aligned_fallback_arm {F}(s:state 64 F) size:
has_word s cn(n2w size) ->n2w size<>(n2w 20:word 64) ->n2w size<>(n2w 32:word 64) ->n2w size<>(n2w 52:word 64) ->
evaluate(aligned_comparisons,s)=evaluate(fallback_compare,s).
Proof.
intros N A B C;unfold aligned_comparisons;rewrite account_comparison_shape,storage_comparison_shape.
change cmp32 with (If(size_guard 32)(match cmp32 with If _ p _=>p|_=>panLang.Skip end)panLang.Skip).
repeat(rewrite seq_from_skip by(rewrite if_zero;[rewrite (evaluate_eqn panLang.Skip);reflexivity|
rewrite(size_check _ _ _ N);destruct(bool_decide _) eqn:Q;[apply bool_decide_spec in Q;contradiction|reflexivity]])).
reflexivity.
Qed.
Lemma word_stage {F}(s u:state 64 F) block offs d i size a b r:
block=streaming_word_checks offs d ->(forall off,List.In off offs ->off+8<=d) ->
comparison_chunk d block ->framed(strlit "a")block=true ->framed(strlit "b")block=true ->read_only(fun _=>false)block=true ->
0<d ->size+d<dimword 64 ->mapped s ->has_word s(strlit "a")a ->has_word s(strlit "b")b ->i<=size ->cursor s ci cn i size ->
evaluate(chunk ci cn d block,s)=(r,u) ->
(r=Some(panSem.Return(ValWord(n2w 0))) ->different_keys s a b size) /\
(r=None ->mapped u /\state_frame u=state_frame s /\has_word u(strlit "a")a /\has_word u(strlit "b")b /\cursor u ci cn (chunk_end i size d)size).
Proof.
intros Shape Off Chunk Fa Fb Ro D Fit M A B Le Cur Run;split.
- intros ->;exact(word_comparison_loop_rejection block offs d true s u a b i size Shape Off (proj1 Chunk)(proj1(proj2 Chunk))
Fa Fb Ro ltac:(discriminate) Fit M A B Le Cur Run).
- intros ->;pose proof(comparison_segment i size d true block Le D Fit ltac:(discriminate) Chunk s Cur) as Post.
unfold chunk in Run;rewrite Run in Post. split;[exact(mapped_preserved _ _ _ _ Run M)|split].
+ exact(@read_only_observation F _ (fun y=>y)(fun _=>false)ltac:(intros f Bad;discriminate Bad) (While(chunk_guard ci cn d true)block) Ro s u _ (proj1 M) Run).
+ split;[unfold has_word;rewrite(framed_sound(strlit "a")(While(chunk_guard ci cn d true)block) Fa _ _ _ Run Logic.I);exact A|].
split;[unfold has_word;rewrite(framed_sound(strlit "b")(While(chunk_guard ci cn d true)block) Fb _ _ _ Run Logic.I);exact B|exact(proj2 Post eq_refl)].
Qed.
End Qz5ba.

Module Qz5bb.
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
Import Qz11 Qz75 Qzf6 Qz116 Qz1e Qz25 Qz6f Qzeb Qzd Qzb Qz104 Qz145 Qz8a Qzf Qz74 Qz9d Qz119.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1f Qz1b0 Qz10 Qz70 Qz99 Qzc.
Import Qz542 Qz1b2.
Import Qz543 Qza0 Qz197 Qz8e.
Import Qz544.
Import Qz545.
Import alignment byte.
Import Qz551.

Import SourceSemantics Parameters.
Import Qz552.
Import Qz553 Qz1a2.
Import Qz554.
Import Qz555 Qza0 Qz8e.
Import Qz556.
Import Qz557 Qz54a.
Import Qz5b9 Qz5ba Qz558 Qz5b8.
Theorem fallback_word_reject {F}(s t:state 64 F)a b size:
mapped s ->has_word s(strlit "a")a ->has_word s(strlit "b")b ->cursor s ci cn 0 size ->size+32<dimword 64 ->
evaluate(Seq fallback_compare(scan_suffix ci cn cmp_parts),s)=(Some(panSem.Return(ValWord(n2w 0))),t) ->different_keys s a b size.
Proof.
intros M A B Cur Fit Run;destruct comparison_checks as(Wide & Word & _).
set(wide:=chunk ci cn 32(wide_block cmp_parts));set(wordloop:=chunk ci cn 8(word_block cmp_parts)).
change(evaluate(Seq (Seq wide wordloop)(scan_suffix ci cn cmp_parts),s)=(Some(panSem.Return(ValWord(n2w 0))),t)) in Run.
rewrite evaluate_eqn in Run;cbn [evaluate_body] in Run;rewrite fix_clock_evaluate,(evaluate_eqn(Seq wide wordloop)) in Run;
cbn [evaluate_body] in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(wide,s)) as[[r|]u] eqn:WideRun.
- injection Run as -> <-.
apply(proj1(word_stage s u _ [0;8;16;24] 32 0 size a b _ wide_loop_shape
ltac:(intros off Cases;cbn [List.In] in Cases;intuition subst;lia) Wide eq_refl eq_refl eq_refl ltac:(lia) Fit M A B (N.le_0_l _) Cur WideRun));reflexivity.
- destruct(proj2(word_stage s u _ [0;8;16;24] 32 0 size a b _ wide_loop_shape
ltac:(intros off Cases;cbn [List.In] in Cases;intuition subst;lia) Wide eq_refl eq_refl eq_refl ltac:(lia) Fit M A B (N.le_0_l _) Cur WideRun) eq_refl)
as(Mu & Frame & Au & Bu & Cu);apply(different_keys_frame s u _ _ _ Frame).
set(i:=chunk_end 0 size 32) in *;assert(Le:i<=size) by(apply chunk_end_le;lia).
destruct(evaluate(wordloop,u)) as[[r|]z] eqn:WordRun.
+ injection Run as -> <-;apply(proj1(word_stage u z _ [0] 8 i size a b _ word_loop_shape
ltac:(intros off [<-|Bad];[lia|contradiction]) Word eq_refl eq_refl eq_refl ltac:(lia) ltac:(lia) Mu Au Bu Le Cu WordRun));reflexivity.
+ destruct(proj2(word_stage u z _ [0] 8 i size a b _ word_loop_shape
ltac:(intros off [<-|Bad];[lia|contradiction]) Word eq_refl eq_refl eq_refl ltac:(lia) ltac:(lia) Mu Au Bu Le Cu WordRun) eq_refl) as(Mz & Fz & Az & Bz & Cz).
apply(different_keys_frame u z _ _ _ Fz);exact(memeq_suffix_reject z t a b (chunk_end i size 8) size Mz Az Bz (chunk_end_le _ _ _ Le) ltac:(lia) Cz Run).
Qed.
Theorem rejected_variable_key {F}(s t:state 64 F)a b size:
mapped s ->has_word s(strlit "a")a ->has_word s(strlit "b")b ->has_word s cn(n2w size) ->size+32<dimword 64 ->
evaluate(function_body guestFn_memeq,s)=(Some(panSem.Return(ValWord(n2w 0))),t) ->different_keys s a b size.
Proof.
intros M A B Len Fit Run.
destruct(N.eq_dec size 20) as[->|A20];[exact(rejected_access_key s t a b 20 M A B Len (or_introl eq_refl) Run)|].
destruct(N.eq_dec size 52) as[->|A52];[exact(rejected_access_key s t a b 52 M A B Len (or_intror eq_refl) Run)|].
destruct(N.eq_dec size 32) as[->|A32];[exact(rejected_hash_key s t a b M A B Len Run)|].
assert(No:forall k,k=20 \/k=32 \/k=52 ->n2w size<>(n2w k:word 64)).
{ intros k Keys E;apply(f_equal w2n) in E;rewrite !w2n_n2w,!N.mod_small in E by(change(dimword 64) with 18446744073709551616 in *;intuition subst;lia);intuition subst;lia. }
rewrite <-cmp_program_shape in Run;destruct(returned_decl _ _ _ _ _ _ _ Run) as(z & fin & [= <-] & Body & _).
set(st:=set_var ci(ValWord(n2w 0))s) in *.
assert(AS:has_word st(strlit "a")a) by(apply bind_other;[discriminate|exact A]).
assert(BS:has_word st(strlit "b")b) by(apply bind_other;[discriminate|exact B]).
assert(LS:has_word st cn(n2w size)) by(apply bind_other;[discriminate|exact Len]).
change(evaluate(Seq(If(alignment_test cmp_parts)aligned_comparisons panLang.Skip)(scan_suffix ci cn cmp_parts),st)=(Some(panSem.Return(ValWord(n2w 0))),fin)) in Body.
apply(different_keys_frame s st _ _ _ eq_refl);rewrite evaluate_eqn in Body;cbn [evaluate_body] in Body;
rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _)) in Body;cbn [evaluate_body] in Body.
destruct(eval st(alignment_test cmp_parts)) as [[[flag]| | ]|];try discriminate Body;destruct(negb _).
- apply(fallback_word_reject st fin a b size M AS BS (conj(bind_same _ _ _) LS) Fit).
rewrite evaluate_eqn;cbn [evaluate_body];rewrite fix_clock_evaluate.
rewrite(aligned_fallback_arm st size LS (No 20 ltac:(auto)) (No 32 ltac:(auto)) (No 52 ltac:(auto))) in Body;exact Body.
- rewrite(evaluate_eqn panLang.Skip) in Body;cbn [evaluate_body] in Body.
exact(memeq_suffix_reject st fin a b 0 size M AS BS (N.le_0_l _) ltac:(lia) (conj(bind_same _ _ _) LS) Body).
Qed.
End Qz5bb.

Module Qz5bc.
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
Import Qz1a0 Qz19b Qz96 Qz9b Qz9c Qz9d Qz99 Qzc7 Qzc4 Qz8a Qzf Qzd Qz19d Qz199 Qzb4 Qz197 Qz22 Qz136 Qz1b8 Qzfe Qzd5.
Import Qz19c Qzd6 Qz1b5 Qz1b6 Qz1b9.
Import Qz1ba.
Import Qz1bb Qz1b7.
Import Qz195 Qz19a.
Import Qz1bd Qz1bc.
Import Qz1be Qz1bf.
Import Qz1c0 Qz511 Qz512.
Import Qz11 Qz1f.
Import Qz513.
Import Qz51f.
Import Qz54d Qz1c1 Qz198.

Import Qz550.
Import Qz1c2 Qz1b2 Qz1b0 Qz1b3 Qz81 Qz192 Qz75 Qza0 Qz8e.
Import Qz594 Qz593 Qz1c3.
Import Qz537 Qz599.
Import Qz59b Qz558 Qz556 Qz551.
Import Qz586 Qz559.
Import Qz5b8.
Import Qz5bb.
Definition prefix_width_fits size:=size+32<dimword 64 /\size*8<dimword 64.
Theorem numeric_key_prefix_path {F} (s t:state 64 F) a b size ret:
mapped s ->has_word s(strlit "key")b ->eval s existing_key_address=Some(ValWord a) ->
has_word s(strlit "klen")(n2w size) ->prefix_width_fits size ->
evaluate(set_comparison,s)=(Some(panSem.Return ret),t) ->
(exists fuel w fin, w<>n2w 0 /\ evaluate(update_existing,set_clock fuel(set_var(strlit "eq")(ValWord w)s))=(Some(panSem.Return ret),fin) /\state_frame t=state_frame fin) \/
(exists f g d fin side,w2n d<size*8 /\key_bit s b d=Some side /\key_bit s a d=Some(negb side) /\
(forall q,w2n q<w2n d ->key_bit s b q=key_bit s a q) /\evaluate(insertion_setup insertion_allocations,
set_clock g(set_var(strlit "d")(ValWord d)(set_clock f(set_var(strlit "eq")(ValWord(n2w 0))s))))=(Some(panSem.Return ret),fin) /\state_frame t=state_frame fin).
Proof.
intros M B A Len [ByteFit BitFit] E;rewrite set_comparison_shape in E.
destruct(returned_bind_state _ _ _ _ _ _ _ _ E) as (vs & pc & ls & sh & val & z & u & Args & Look & Call & Tail & ->).
cbn [extra.OPT_MMAP] in Args;change(eval s(Var Local(strlit "key"))=Some(ValWord b)) in B;
change(eval s(Var Local(strlit "klen"))=Some(ValWord(n2w size))) in Len;rewrite A,B,Len in Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "memeq")=Some([(strlit "a",One);(strlit "b",One);(strlit "n",One)],(function_body guestFn_memeq,One))) by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st) in * end.
pose proof(comparison_preserves_frame entry z _ (proj1 M) Call) as Frame.
lazymatch type of Tail with evaluate(_,?st)=_=>set(cont:=st) in * end.
assert(Recover:cont=set_clock(clock cont)(set_var(strlit "eq")val s)) by(apply recover_clock;[reflexivity|exact Frame]).
rewrite Recover in Tail;set(pre:=set_clock(clock cont)(set_var(strlit "eq")val s)) in *.
unfold after_set_comparison in Tail;rewrite evaluate_eqn in Tail;cbn [evaluate_body] in Tail;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _)) in Tail;cbn [evaluate_body same_key_guard eval] in Tail.
assert(V:FLOOKUP(locals pre)(strlit "eq")=Some val) by(unfold pre;cbn [set_clock set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
rewrite V in Tail;destruct val as [[w]| | ];try discriminate Tail.
cbn [ValWord word_cmp] in Tail;destruct(bool_decide(w=n2w 0)) eqn:Same.
- apply bool_decide_spec in Same;subst w;change(evaluate(new_key_insertion,pre)=(Some(panSem.Return ret),u)) in Tail.
assert(Key:eval pre existing_key_address=Some(ValWord a)) by(unfold pre,existing_key_address in *;cbn [eval extra.OPT_MMAP set_clock set_var set_locals locals] in *;rewrite !FLOOKUP_UPDATE;exact A).
assert(Bp:has_word pre(strlit "key")b) by(change(has_word (set_var(strlit "eq")(ValWord(n2w 0))s)(strlit "key")b);apply bind_other;[discriminate|exact B]).
assert(Lp:has_word pre(strlit "klen")(n2w size)) by(change(has_word (set_var(strlit "eq")(ValWord(n2w 0))s)(strlit "klen")(n2w size));apply bind_other;[discriminate|exact Len]).
assert(D:different_keys entry a b size) by(exact(rejected_variable_key entry z a b size M eq_refl eq_refl eq_refl ByteFit Call)).
destruct(prefix_split_continuation pre u (insertion_setup insertion_allocations) a b size ret M Bp Key Lp
BitFit (different_keys_frame pre entry _ _ _ eq_refl D) Tail) as (d & g & fin & Small & _ & (side & Side & Opp) & Prefix & Run & Fr).
right;exists(clock cont),g,d,fin,side;split;[exact Small|split;[exact Side|split;[exact Opp|split;[intros q Q;symmetry;exact(Prefix q Q)|auto]]]].
- cbn [negb] in Tail;change (negb(bool_decide((n2w 1:word 64)=n2w 0))) with true in Tail.
destruct(evaluate(update_existing,pre)) as [[rr|] fin] eqn:Up;[injection Tail as -> <-|contradiction(update_existing_exits _ _ Up)].
left;exists(clock cont),w,fin;split;[intro Eq;apply(proj2(bool_decide_spec _)) in Eq;congruence|auto].
Qed.
End Qz5bc.

Module Qz5bd.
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
Import Qz1a0 Qz19b Qz96 Qz9b Qz9c Qz9d Qz99 Qzc7 Qzc4 Qz8a Qzf Qzd Qz19d Qz199 Qzb4 Qz197 Qz22 Qz136 Qz1b8 Qzfe Qzd5.
Import Qz19c Qzd6 Qz1b5 Qz1b6 Qz1b9.
Import Qz1ba.
Import Qz1bb Qz1b7.
Import Qz195 Qz19a.
Import Qz1bd Qz1bc.
Import Qz1be Qz1bf.
Import Qz1c0 Qz511 Qz512.
Import Qz11 Qz1f.
Import Qz513.
Import Qz51f.
Import Qz54d Qz1c1 Qz198.

Import Qz550.
Import Qz1c2 Qz1b2 Qz1b0 Qz1b3 Qz81 Qz192 Qz75 Qza0 Qz8e.
Import Qz594 Qz593 Qz1c3.
Import Qz537 Qz599.
Import Qz59b Qz558 Qz556 Qz551.
Import Qz586 Qz559.
Import Qz5b8.
Import Qz5bc.
Definition table_key_width size := (size=20 \/(size=52 \/ size=28 \/ size=60)) \/size=32.
Lemma table_key_width_fits size:table_key_width size ->prefix_width_fits size.
Proof. intros [[->|[->|[->| ->]]]| ->];split;reflexivity. Qed.
Lemma access_key_width size:size=20 \/size=52 ->table_key_width size.
Proof. unfold table_key_width;tauto. Qed.
Theorem table_key_prefix_path {F} (s t:state 64 F) a b size ret:
mapped s ->has_word s(strlit "key")b ->eval s existing_key_address=Some(ValWord a) ->
has_word s(strlit "klen")(n2w size) ->table_key_width size ->
evaluate(set_comparison,s)=(Some(panSem.Return ret),t) ->
(exists fuel w fin, w<>n2w 0 /\ evaluate(update_existing,set_clock fuel(set_var(strlit "eq")(ValWord w)s))=(Some(panSem.Return ret),fin) /\state_frame t=state_frame fin) \/
(exists f g d fin side,w2n d<size*8 /\key_bit s b d=Some side /\key_bit s a d=Some(negb side) /\
(forall q,w2n q<w2n d ->key_bit s b q=key_bit s a q) /\evaluate(insertion_setup insertion_allocations,
set_clock g(set_var(strlit "d")(ValWord d)(set_clock f(set_var(strlit "eq")(ValWord(n2w 0))s))))=(Some(panSem.Return ret),fin) /\state_frame t=state_frame fin).
Proof.
intros M Key Address Len Width;apply(numeric_key_prefix_path s t a b size ret M Key Address Len (table_key_width_fits _ Width)).
Qed.
End Qz5bd.

Module Qz5be.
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
Import Qz55b.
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

Import Qz583 Qz582 Qz559 Qz57f Qz1b3 Qz7f Qz54d Qz1c1 Qz7a.
Import Qz592 Qz591 Qz59a Qz1b0 Qz1c3 Qza0 Qz5a0.
Import Qz55a.
Import Qz5b7 Qz5b6 Qz5b4.
Definition ready_routed_table {F} (s:state 64 F) tab keys nodes order size stride cap pos next:=
fresh_layout s tab keys nodes order pos size stride cap next /\
exists root live tag,routed_index s tab nodes order root size pos cap live tag(fun i=>slot_address keys i stride) /\
forall i,live i ->0<w2n i<w2n next.
Definition ready_set_result {F} (t:state 64 F) tab keys nodes order size stride cap pos next:=
ready_routed_table t tab keys nodes order size stride cap pos next \/
ready_routed_table t tab keys nodes order size stride cap(pos+n2w 1)%w((next+n2w 1)+n2w 1)%w.
Import Qz5bd.
Theorem table_comparison_ready_state {F} (s t:state 64 F) tab keys nodes order pos size stride cap root next live tag value key leaf ret:
let stored:=fun i=>slot_address keys i stride in let bits:=(n2w size*n2w 8)%w in
insertion_table_layout s tab keys nodes order pos size stride cap ->routed_index s tab nodes order root size pos cap live tag stored ->
node_header s tab(n2w 0)next cap stride ->0<w2n next ->w2n next+1<=cap ->w2n pos<cap ->
separated_query tab order cap key size ->w2n key+size<=dimword 64 ->
(forall i,live i ->0<w2n i<w2n next) ->mapped s ->has_word s(strlit "t")tab ->
FLOOKUP(locals s)(strlit "value")=Some(Val value) ->has_word s(strlit "key")key ->
has_word s(strlit "klen")(n2w size) ->table_key_width size ->has_word s(strlit "leaf")leaf ->live leaf ->tag leaf=bits ->
eval s existing_key_address=Some(ValWord(stored leaf)) ->lookup_path(lookup_next s nodes key tag)(fun j=>j=n2w 0 \/tag j=bits)root leaf ->
evaluate(set_comparison,s)=(Some(panSem.Return ret),t) ->ready_set_result t tab keys nodes order size stride cap pos next.
Proof.
intros stored bits Lay Routed Head Nonzero Room Pos Above SR Before M T V Key Len Width Leaf Live Tag A Path Run.
destruct(table_key_prefix_path s t (stored leaf)key size ret M Key A Len Width Run) as [(f & w & fin & Ne & Up & Frame)|(f & g & d & fin & side & Small & Side & Opp & Earlier & New & Frame)].
- left;split.
+ lazymatch type of Up with evaluate(_,?st)=_=>set(pre:=st) in Up end.
pose proof(Before leaf Live) as LL.
change(fresh_layout(state_frame t)tab keys nodes order pos size stride cap next);rewrite Frame.
exact(existing_fresh_layout pre fin tab keys nodes order pos size stride cap next leaf value ret (conj Lay Head) ltac:(lia)
ltac:(unfold pre,has_word;cbn [set_clock set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact T)
ltac:(unfold pre,has_word;cbn [set_clock set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Leaf)
ltac:(unfold pre;cbn [eval set_clock set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact V) Up).
+ exists root,live,tag;split;[|exact Before];apply(routed_index_frame fin t _ _ _ _ _ _ _ _ _ _ Frame).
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
destruct(searched_pair_state pre fin tab keys nodes order pos size stride cap root next d live tag value key side leaf ret Lay Index Head Nonzero Room Pos Above SR Before M Tu Du Vu Ku Cut Tag
ltac:(rewrite word_mul_n2w;exact Part) ltac:(rewrite word_mul_n2w;exact Prefix) Side Opp Earlier Path New) as (p & Layout & Post).
set(ni:=(next+n2w 1)%w) in *;set(count:=(pos+n2w 1)%w) in *.
split;[change(fresh_layout(state_frame t)tab keys nodes order count size stride cap(ni+n2w 1)%w);rewrite Frame;exact Layout|].
exists (splice_root p ni root),(inserted_live live ni next),(inserted_tag tag ni next d bits);split.
+ change(routed_index(state_frame t)tab nodes order(splice_root p ni root)size count cap(inserted_live live ni next)(inserted_tag tag ni next d bits)stored);rewrite Frame;exact Post.
+ pose proof Lay as ((_ & _ & OR) & _);change(w2n heap_limit) with 2952790016 in OR.
assert(IS:w2n ni=w2n next+1) by(apply frame_slot_offset;change(dimword 64) with 18446744073709551616;lia).
intros i [Valid|[->| ->]];rewrite frame_slot_offset by(change(dimword 64) with 18446744073709551616;lia);[specialize(Before i Valid);lia|lia|lia].
Qed.
End Qz5be.

Module Qz5bf.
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
Import Qz55b.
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

Import Qz583 Qz582 Qz559 Qz57f Qz1b3 Qz7f Qz54d Qz1c1 Qz7a.
Import Qz592 Qz591 Qz59a Qz1b0 Qz1c3 Qza0 Qz5a0.
Import Qz5a1 Qz534 Qz192 Qz1ad Qz19a Qz54c.
Import Qz55a.
Import Qz5be Qz5b4.
Import Qz5bd.
Theorem table_ready_set {F} (s t:state 64 F) tab keys nodes order pos size stride cap next value key ret:
ready_routed_table s tab keys nodes order size stride cap pos next ->0<w2n next ->w2n next+1<=cap ->w2n pos<cap ->
separated_query tab order cap key size ->w2n key+size<=dimword 64 ->
mapped s ->has_word s(strlit "t")tab ->
FLOOKUP(locals s)(strlit "value")=Some(Val value) ->has_word s(strlit "key")key ->
table_key_width size ->evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
ready_set_result t tab keys nodes order size stride cap pos next.
Proof.
intros ((Lay & Head) & root & live & tag & Routed & Before) Nonzero Room Pos Above SR M T V K Width Run.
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
change(ready_set_result last tab keys nodes order size stride cap pos next).
apply(table_comparison_ready_state st0 last tab keys nodes order pos size stride cap root next live tag value key leaf ret).
- change(insertion_table_layout(state_frame st0)tab keys nodes order pos size stride cap);rewrite F0;exact Lay.
- exact(routed_index_frame s st0 _ _ _ _ _ _ _ _ _ _ F0 Routed).
- change(node_header(state_frame st0)tab(n2w 0)next cap stride);rewrite F0;exact Head.
- exact Nonzero.
- exact Room.
- exact Pos.
- exact Above.
- exact SR.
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
End Qz5bf.

Module Qz5c0.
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
Import Qz1a0 Qz19b Qz96 Qz9b Qz9c Qz9d Qz99 Qzc7 Qzc4 Qz8a Qzf Qzd Qz19d Qz199 Qzb4 Qz197 Qz22 Qz136 Qz1b8 Qzfe Qzd5.
Import Qz19c Qzd6 Qz1b5 Qz1b6 Qz1b9.
Import Qz1ba.
Import Qz1bb Qz1b7.
Import Qz195 Qz19a.
Import Qz1bd Qz1bc.
Import Qz1be Qz1bf.
Import Qz1c0 Qz511 Qz512.
Import Qz11 Qz1f.
Import Qz513 Qz198 Qz516.
Import Qz53e Qz53d.
Definition outside_table (tab order:word 64) cap (cell:word 64):=
w2n cell+8<=w2n tab \/ w2n order+(cap+1)*8<=w2n cell.
Lemma table_store_extent tab nodes order cap idx pos cell:
array_ranges tab nodes order cap ->w2n idx<=cap ->w2n pos<=cap ->outside_table tab order cap cell ->
~internal_cells nodes idx cell /\cell<>order_slot order pos /\cell<>(tab+n2w 24)%w.
Proof.
intros(H & N & O) Ix Pos Sep;change(w2n heap_limit) with 2952790016 in O.
assert(Ord:w2n(order_slot order pos)=w2n order+w2n pos*8).
{ unfold order_slot,word_add,word_mul;rewrite !w2n_n2w;change(w2n(n2w 8:word 64)) with 8;change(dimword 64) with 18446744073709551616;repeat rewrite N.mod_small by lia;reflexivity. }
assert(Cnt:w2n(tab+n2w 24)%w=w2n tab+24) by(apply frame_slot_offset;change(dimword 64) with 18446744073709551616;lia).
split;[|split;intro E;apply(f_equal w2n) in E;destruct Sep;lia].
intros(off & Off & E);apply(f_equal w2n) in E.
destruct Off as[<-|[<-|[<-|[<-|[]]]]];
rewrite (bounded_node_field nodes idx _ cap) in E by (first[exact Ix|reflexivity|change(w2n nodes+(cap+1)*32<=18446744073709551616);lia]);rewrite w2n_n2w in E;change(dimword 64) with 18446744073709551616 in E;rewrite N.mod_small in E by lia;destruct Sep;lia.
Qed.
Lemma leaf_copy_older {F} (s t:state 64 F) tab keys (nodes:word 64) idx stride size :
code s=guest_table -> has_word s (strlit "t") tab ->
memaddrs s (tab+n2w 32)%w -> gas_cell s tab 32=panSem.Word keys ->
has_word s (strlit "n") (n2w idx) -> has_word s (strlit "stride") (n2w stride) -> has_word s (strlit "klen") (n2w size) ->
w2n tab+88<=w2n keys -> w2n keys+idx*stride+size<=w2n nodes ->
w2n keys+idx*stride<dimword 64 -> size+32<dimword 64 ->
evaluate(leaf_copy,s)=(None,t) ->
forall a,w2n a+8<=w2n tab ->memory t a=memory s a.
Proof.
intros C T Dom Key I Str Len Below Above Addr Fit Run.
assert (D:eval s leaf_copy_dest=Some(ValWord(keys+n2w(idx*stride))%w)).
{ unfold leaf_copy_dest;cbn [eval extra.OPT_MMAP];rewrite (header_read_at _ _ _ _ T Dom Key),I,Str.
change (Some(ValWord(keys+((n2w idx*n2w stride)+n2w 0))%w)=Some(ValWord(keys+n2w(idx*stride))%w)).
rewrite (proj1 WORD_ADD_0),word_mul_n2w;reflexivity. }
pose proof (frame_slot_offset keys (idx*stride) Addr) as Address.
destruct (copy_call_range s t leaf_copy_dest (Var Local(strlit "key")) (Var Local(strlit "klen")) _ size C D Len Fit ltac:(rewrite Address;pose proof (w2n_lt nodes);lia) Run) as (Loc & O).
intros a Low;apply O;left;rewrite Address;lia.
Qed.
Theorem constructed_leaf_frame {F} (s t:state 64 F) tab idx size stride keys nodes order pos cap value ret:
code s=guest_table -> has_word s (strlit "t") tab -> has_word s (strlit "n") idx ->
FLOOKUP (locals s) (strlit "value")=Some(Val value) ->
leaf_array_layout s tab idx size stride keys nodes order pos cap ->
evaluate(leaf_after_node,s)=(Some(panSem.Return ret),t) ->
forall a,outside_table tab order cap a ->memory t a=memory s a.
Proof.
intros Code T I V (Ranges & Ix & Bound & Low & Room & Small & Len & Str & Key & Nodes & Count & Ord) Run.
destruct (returned_decl _ _ _ _ _ _ _ Run) as (len & last & Read & Tail & ->).
rewrite (header_read_at _ _ _ _ T (proj1 Len) (proj2 Len)) in Read;injection Read as <-.
set (one:=set_var (strlit "klen") (ValWord(n2w size)) s) in *.
assert (T1:has_word one (strlit "t") tab) by (apply bind_other;[discriminate|exact T]).
destruct (returned_decl _ _ _ _ _ _ _ Tail) as (w & fin & Read & Body & ->).
rewrite (header_read_at _ _ _ _ T1 (proj1 Str) (proj2 Str)) in Read;injection Read as <-.
set (two:=set_var (strlit "stride") (ValWord(n2w stride)) one) in *.
assert (T2:has_word two (strlit "t") tab) by (apply bind_other;[discriminate|exact T1]).
assert (I2:has_word two (strlit "n") idx) by (repeat (apply bind_other;[discriminate|]);exact I).
assert (K2:has_word two (strlit "klen") (n2w size)) by (apply bind_other;[discriminate|apply bind_same]).
destruct (seq_return_after _ _ _ _ _ (frame_statement_exit leaf_copy eq_refl) Body) as (u & Copy & Stores).
assert (Id:has_word two (strlit "n") (n2w(w2n idx))) by (now rewrite n2w_w2n).
destruct (leaf_key_copy two u tab keys nodes (w2n idx) stride size Code T2 (proj1 Key) (proj2 Key) Id (bind_same _ _ _) K2 Low Room ltac:(pose proof(w2n_lt nodes);lia) Small Copy) as (Lu & Hu & Upper & _).
pose proof (proj1(evaluate_invariants _ _ _ _ Copy)) as Du.
assert (Slots:forall f x,f+8<=88 -> leaf_table_slot s tab f x -> leaf_table_slot u tab f x).
{ intros f x B (D & C);split;[rewrite Du|rewrite Hu by exact B];assumption. }
assert (Vu:FLOOKUP (locals u) (strlit "value")=Some(Val value)) by (rewrite Lu;unfold two,one;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact V).
intros a Outside;destruct(table_store_extent tab nodes order cap idx pos a Ranges Ix Bound Outside) as(Out & Dist & CountDist).
transitivity(memory u a).
2:{ destruct Outside as[LowCell|HighCell].
- exact(leaf_copy_older two u tab keys nodes (w2n idx) stride size Code T2 (proj1 Key) (proj2 Key) Id (bind_same _ _ _) K2 Low Room ltac:(pose proof(w2n_lt nodes);lia) Small Copy a LowCell).
- apply Upper;destruct Ranges as(_ & Width & _);lia. }
exact (leaf_after_copy_other u fin tab nodes idx (n2w size) value pos order cap ret Ranges Ix Bound
ltac:(unfold has_word;rewrite Lu;exact T2) ltac:(unfold has_word;rewrite Lu;exact I2) ltac:(unfold has_word;rewrite Lu;exact K2) Vu
(Slots 40 _ ltac:(lia) Nodes) (Slots 24 _ ltac:(lia) Count) (Slots 48 _ ltac:(lia) Ord) Stores a Out Dist CountDist).
Qed.
End Qz5c0.

Module Qz5c1.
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
Import Qz1a0 Qz19b Qz96 Qz9b Qz9c Qz9d Qz99 Qzc7 Qzc4 Qz8a Qzf Qzd Qz19d Qz199 Qzb4 Qz197 Qz22 Qz136 Qz1b8 Qzfe Qzd5.
Import Qz19c Qzd6 Qz1b5 Qz1b6 Qz1b9.
Import Qz1ba.
Import Qz1bb Qz1b7.
Import Qz195 Qz19a.
Import Qz1bd Qz1bc.
Import Qz1be Qz1bf.
Import Qz1c0 Qz511 Qz512.
Import Qz11 Qz1f.
Import Qz513.
Import Qz51f Qz540.
Import Qz5c0.
Theorem unused_leaf_outside_table {F} (s t:state 64 F) tab next size stride keys nodes order pos cap value ret :
mapped s -> has_word s (strlit "t") tab -> FLOOKUP(locals s)(strlit "value")=Some(Val value) ->
node_header s tab (n2w 0) next cap stride -> w2n next<=cap -> w2n pos<cap ->
insertion_table_layout s tab keys nodes order pos size stride cap ->
evaluate(function_body guestFn_htab_new_leaf,s)=(Some(panSem.Return ret),t) ->
forall a,outside_table tab order cap a ->memory t a=memory s a.
Proof.
intros M T V Head Ix P Layout0 Run.
pose proof Layout0 as (Ranges & Low & Room & _ & Width & Len & Str & K & N & Count & O).
pose proof Ranges as (_ & RoomN & RoomO);change (w2n heap_limit) with 2952790016 in RoomO.
assert (Small:cap+2<dimword 64 /\ size+32<dimword 64) by (change (dimword 64) with 18446744073709551616;nia).
rewrite leaf_allocation_code in Run.
destruct (returned_bind_state _ _ _ _ _ _ _ _ Run) as (vs & pc & ls & sh & id & z & fin & A & L & Node & Tail & ->).
cbn [extra.OPT_MMAP eval] in A;rewrite T in A;injection A as <-.
assert (Fn:FLOOKUP guest_table (strlit "htab_new_node")=Some([(strlit "t",One)],(function_body guestFn_htab_new_node,One))) by (vm_compute;reflexivity).
unfold lookup_code in L;rewrite (proj1 M),Fn in L;destruct (_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Node with evaluate(_,?st)=_=>set (entry:=st) in * end.
lazymatch type of Tail with evaluate(_,?st)=_=>set (pre:=st) in * end.

assert (H:unused_node_header entry tab next (n2w cap)) by (intros off w Case;apply Head;destruct Case as [Eq|[Eq|Eq]];auto).
assert (Ixw:w2n next<=w2n(n2w cap:word 64)) by (rewrite w2n_n2w,N.mod_small by lia;exact Ix).
destruct(allocate_unused_node entry z tab next (n2w cap) id eq_refl H Ixw Node) as (-> & Changed & Outside).
assert (Cp:code pre=guest_table) by (change (code z=guest_table);rewrite (evaluate_code_invariant _ _ _ _ Node);exact(proj1 M)).
assert (Tp:has_word pre (strlit "t") tab) by (apply bind_other;[discriminate|exact T]).
assert (Vp:FLOOKUP(locals pre)(strlit "value")=Some(Val value)) by (unfold pre;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact V).
assert (Dz:memaddrs pre=memaddrs s) by exact(proj1(evaluate_invariants _ _ _ _ Node)).
assert (Post:forall off w,off+8<=88 -> off<>64 -> leaf_table_slot s tab off w -> leaf_table_slot pre tab off w).
{ intros off w B Diff [Dom Old];split;[rewrite Dz;exact Dom|].
change(memory z (tab+n2w off)%w=panSem.Word w);rewrite Outside;[exact Old|].
intro Eq;apply offset_equal in Eq;[lia|change(off<18446744073709551616);lia|reflexivity]. }
assert(LayoutP:insertion_table_layout pre tab keys nodes order pos size stride cap).
{ unfold insertion_table_layout;repeat first [assumption|solve[eapply Post;[lia|discriminate|assumption]]|split|lia]. }
intros cell Apart.
pose proof(next_leaf_layout pre tab keys nodes order pos size stride cap next LayoutP Ix) as Lp.
transitivity(memory pre cell);[exact(constructed_leaf_frame pre fin tab next size stride keys nodes order pos cap value ret Cp Tp (bind_same _ _ _) Vp Lp Tail cell Apart)|].
change(memory z cell=memory entry cell);apply Outside.
intro Eq;apply(f_equal w2n) in Eq;rewrite frame_slot_offset in Eq by(change(dimword 64) with 18446744073709551616;destruct Ranges as(HeaderRoom & NodeRoom & OrderRoom);change(w2n heap_limit) with 2952790016 in OrderRoom;lia).
destruct Ranges as(HeaderRoom & NodeRoom & OrderRoom);destruct Apart;lia.
Qed.
End Qz5c1.

Module Qz5c2.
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
Import Qz524.
Import Qz51f Qz5c1 Qz5c0.
Lemma first_insert_outside {F} (s t:state 64 F) tab idx size stride keys nodes order pos cap value ret:
mapped s -> has_word s (strlit "t") tab -> FLOOKUP(locals s)(strlit "value")=Some(Val value) ->
node_header s tab (n2w 0) idx cap stride -> w2n idx<=cap -> w2n pos<cap ->
insertion_table_layout s tab keys nodes order pos size stride cap ->
evaluate(first_insert_arm,s)=(Some(panSem.Return ret),t) -> forall cell,outside_table tab order cap cell ->memory t cell=memory s cell.
Proof.
intros M T V Head Ix Bound Layout Run.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Run) as (vs & b & ls & rt & val & z & u & A & L & Call & Tail & ->).

cbn [extra.OPT_MMAP eval] in A;rewrite T,V in A;destruct(FLOOKUP(locals s)(strlit "key"));[injection A as <-|discriminate].
assert (Fn:FLOOKUP guest_table(strlit "htab_new_leaf")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(function_body guestFn_htab_new_leaf,One))) by (vm_compute;reflexivity).
unfold lookup_code in L.
rewrite (proj1 M),Fn in L.
destruct(_ && _)%bool in L;[|discriminate L].
injection L as B LS RT;subst b ls rt.
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st) in * end.
destruct(in_capacity_leaf_layout entry z tab idx size stride keys nodes order pos cap value val M eq_refl eq_refl Head Ix Bound Layout Call) as (Id & G & H & Lay).
subst val;lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st) in * end.
assert(Tp:has_word pre(strlit "t")tab) by(apply bind_other;[discriminate|exact T]).
destruct(return_after_store _ _ _ _ _ _ Tail) as(post & Put & End).
destruct(stored_word pre post _ (Var Local(strlit "nl")) _ _ (increment_eval pre _ _ (n2w 56) Tp) (bind_same _ _ _) Put) as(_ & _ & Else).
rewrite evaluate_eqn in End;cbn [evaluate_body eval] in End;destruct (_<=?_) in End;[injection End as <- <-|discriminate].
intros cell Apart;change(memory post cell=memory s cell);rewrite Else.
- exact(unused_leaf_outside_table entry z tab idx size stride keys nodes order pos cap value _ M eq_refl eq_refl Head Ix Bound Layout Call cell Apart).
- intro Eq;apply(f_equal w2n) in Eq;destruct Layout as((HR & NR & OR) & _);change(w2n heap_limit) with 2952790016 in OR;rewrite frame_slot_offset in Eq by(change(dimword 64) with 18446744073709551616;lia);destruct Apart;lia.
Qed.
Theorem empty_setter_outside {F} (s t:state 64 F) tab idx size stride keys nodes order pos cap value ret:
mapped s -> has_word s (strlit "t") tab -> FLOOKUP(locals s)(strlit "value")=Some(Val value) ->
root_known_empty s tab -> node_header s tab (n2w 0) idx cap stride -> w2n idx<=cap -> w2n pos<cap ->
insertion_table_layout s tab keys nodes order pos size stride cap ->
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) -> forall cell,outside_table tab order cap cell ->memory t cell=memory s cell.
Proof.
intros M T V Empty Head Ix Bound Layout Run.
destruct(returned_decl _ _ _ _ _ _ _ Run) as (len & last1 & _ & R1 & ->).
destruct(returned_decl _ _ _ _ _ _ _ R1) as (str & last2 & _ & R2 & ->).
lazymatch type of R2 with evaluate(_,?st)=_=>set(before:=st) in * end.
assert (Tb:has_word before (strlit "t") tab) by (unfold before,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T).
destruct(returned_bind_state _ _ _ _ _ _ _ _ R2) as (vs & b & ls & rt & val & z & u & A & L & Call & Tail & ->);clear Run R1 R2.
cbn [extra.OPT_MMAP eval] in A;rewrite Tb in A;destruct(FLOOKUP(locals before)(strlit "key"));[injection A as <-|discriminate A].
assert (Fn:FLOOKUP guest_table(strlit "htab_find_leaf")=Some([(strlit "t",One);(strlit "key",One)],(function_body guestFn_htab_find_leaf,One))) by (vm_compute;reflexivity).
unfold lookup_code in L;change(code before) with (code s) in L;rewrite (proj1 M),Fn in L;destruct(_ && _)%bool in L;[|discriminate L].
injection L as B LS RT;subst b ls rt.
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st) in * end.
pose proof(empty_lookup_returns entry z tab val eq_refl Empty Call) as ->.
pose proof(leaf_preserves_frame entry z _ (proj1 M) Call) as Frame.
assert(Mem:memory z=memory s) by exact(f_equal (@memory 64 F) Frame).
assert(Gl:globals z=globals s) by exact(f_equal (@globals 64 F) Frame).
pose proof(proj1(evaluate_invariants _ _ _ _ Call)) as Dom;change (memaddrs z=memaddrs s) in Dom.
destruct(returned_decl _ _ _ _ _ _ _ Tail) as (kptr & fin & _ & Branch & ->).
lazymatch type of Branch with evaluate(_,?st)=_=>set(st0:=st) in * end.
assert (T0:has_word st0 (strlit "t") tab) by (unfold st0,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Tb).
assert (V0:FLOOKUP(locals st0)(strlit "value")=Some(Val value)) by (unfold st0,before;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact V).
assert (Zero:has_word st0 (strlit "leaf") (n2w 0)) by (unfold st0,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
assert (G:eval st0 zero_leaf_guard=Some(ValWord(n2w 1))) by (cbn [zero_leaf_guard eval];rewrite Zero;reflexivity).
lazymatch type of Branch with evaluate(Seq _ ?other,_) = _ => change (evaluate(Seq (If zero_leaf_guard first_insert_arm panLang.Skip) other,st0)=(Some(panSem.Return ret),fin)) in Branch end.
rewrite evaluate_eqn in Branch;cbn [evaluate_body] in Branch;rewrite fix_clock_evaluate,(evaluate_eqn (If _ _ _)) in Branch;cbn [evaluate_body] in Branch;rewrite G in Branch.
change (negb(bool_decide ((n2w 1:word 64)=n2w 0))) with true in Branch.
destruct (evaluate(first_insert_arm,st0)) as [[r|] finish] eqn:R;[injection Branch as -> ->|exact(False_ind _ (first_insert_exits st0 finish R))].
assert (Head0:node_header st0 tab (n2w 0) idx cap stride) by (unfold node_header,gas_cell;change(memaddrs st0) with (memaddrs z);change(memory st0) with (memory z);rewrite Dom,Mem;exact Head).
assert(Layout0:insertion_table_layout st0 tab keys nodes order pos size stride cap) by
(change(insertion_table_layout z tab keys nodes order pos size stride cap);unfold insertion_table_layout,leaf_table_slot,gas_cell;rewrite Dom,Mem;exact Layout).
intros cell Apart;change(memory fin cell=memory s cell);rewrite <-Mem.
exact(first_insert_outside st0 fin tab idx size stride keys nodes order pos cap value ret (mapped_preserved _ entry _ _ Call M) T0 V0 Head0 Ix Bound Layout0 R cell Apart).
Qed.
End Qz5c2.

Module Qz5c3.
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
Import Qz1a0 Qz19b Qz96 Qz9b Qz9c Qz9d Qz99 Qzc7 Qzc4 Qz8a Qzf Qzd Qz19d Qz199 Qzb4 Qz197 Qz22 Qz136 Qz1b8 Qzfe Qzd5.
Import Qz19c Qzd6 Qz1b5 Qz1b6 Qz1b9.
Import Qz1ba.
Import Qz1bb Qz1b7.
Import Qz195 Qz19a.
Import Qz1bd Qz1bc.
Import Qz1be Qz1bf.
Import Qz1f.

Import Qz515 Qz538.
Import Qz53c.
Import Qz537 Qz198 Qz52e.
Import Qz55c Qz55d Qz55e.
Import Qz55f.
Import Qz560.
Import Qz56f Qz564 Qz566 Qz570 Qz568 Qz569.
Import Qz5b4 Qz1c0.
Import Qz1c3 Qz520 Qz5c0 Qz5c1 Qz594 Qz522 Qz541 Qz53d.
Lemma outside_header tab nodes order cap cell off:
array_ranges tab nodes order cap ->outside_table tab order cap cell ->off<88 ->cell<>(tab+n2w off)%w.
Proof.
intros(A & B & C) Sep Small E;apply(f_equal w2n) in E;change(w2n heap_limit) with 2952790016 in C.
rewrite frame_slot_offset in E by(change(dimword 64) with 18446744073709551616;lia);destruct Sep;lia.
Qed.
Lemma outside_node tab nodes order cap cell i off:
array_ranges tab nodes order cap ->outside_table tab order cap cell ->w2n i<=cap ->
List.In off [0;8;16;24] ->cell<>node_field_word nodes i(n2w off).
Proof.
intros R Sep I Off E;apply(proj1(table_store_extent tab nodes order cap i i cell R I I Sep));exists off;auto.
Qed.
Lemma hit_outside {F}(s t:state 64 F) tab nodes order cap idx value ret cell:
array_ranges tab nodes order cap ->outside_table tab order cap cell ->w2n idx<=cap ->
eval s(table_arg 40)=Some(ValWord nodes) ->has_word s(strlit "leaf")idx ->eval s(Var Local(strlit "value"))=Some(Val value) ->
evaluate(update_existing,s)=(Some(panSem.Return ret),t) ->memory t cell=memory s cell.
Proof. intros R A I B L V E;apply(proj2(update_existing_footprint _ _ _ _ _ _ B L V E));exact(outside_node _ _ _ _ _ _ 8 R A I (or_intror(or_introl eq_refl))). Qed.
Lemma relink_outside {F}(s t:state 64 F) tab nodes order cap ni nl n p ret cell:
array_ranges tab nodes order cap ->outside_table tab order cap cell ->w2n ni<=cap ->w2n nl<=cap ->w2n n<=cap ->w2n p<=cap ->
has_word s(strlit "t")tab ->eval s(table_arg 40)=Some(ValWord nodes) ->has_word s(strlit "ni")ni ->has_word s(strlit "nl")nl ->
has_word s(strlit "n")n ->has_word s(strlit "p")p ->evaluate(insertion_relink,s)=(Some(panSem.Return ret),t) ->memory t cell=memory s cell.
Proof.
intros R A BI BL BN BP T Read I L N P Run.
destruct(insertion_relink_values _ _ _ _ _ _ _ _ _ T Read I L N P Run cell) as[Same|(w & _ & In)];[exact Same|exfalso].
assert(Node:forall i off,w2n i<=cap ->List.In off [0;8;16;24] ->cell<>node_field_word nodes i(n2w off)) by(intros;eapply outside_node;eassumption).
pose proof(outside_header _ _ _ _ _ 56 R A ltac:(lia)) as Header.
cbn [relink_word_pairs List.In] in In;repeat destruct In as[In|In];try contradiction;injection In as D Val;symmetry in D;first[contradiction|refine(Node _ _ _ _ D);[assumption|cbn;tauto]].
Qed.
Theorem internal_outside {F} (s t:state 64 F) tab keys nodes order pos size stride cap ni nl n p d ret:
fresh_layout s tab keys nodes order pos size stride cap ni ->w2n ni<=cap ->w2n nl<=cap ->w2n n<=cap ->w2n p<=cap ->
code s=guest_table ->has_word s(strlit "t")tab ->has_word s(strlit "d")d ->has_word s(strlit "nl")nl ->has_word s(strlit "n")n ->has_word s(strlit "p")p ->
evaluate(insertion_internal,s)=(Some(panSem.Return ret),t) ->forall cell,outside_table tab order cap cell ->memory t cell=memory s cell.
Proof.
intros Layout BI BL BN BP Code T Bit L N P Run.
change insertion_internal with (DecCall(strlit "ni")One(strlit "htab_new_internal")[Var Local(strlit "t");Var Local(strlit "d")]insertion_relink) in Run.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Run) as (vs & pc & ls & sh & id & z & fin & Args & Look & Call & Tail & ->).
cbn [extra.OPT_MMAP eval] in Args;rewrite T,Bit in Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "htab_new_internal")=Some([(strlit "t",One);(strlit "bit",One)],(function_body guestFn_htab_new_internal,One))) by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite Code,Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st) in * end.
destruct(allocated_internal_layout entry z tab keys nodes order pos size stride cap ni d id Layout BI Code eq_refl eq_refl Call) as (-> & New).
lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st) in * end.
pose proof New as ((Range & _ & _ & _ & _ & _ & _ & _ & Ns & _) & _).
assert(Tp:has_word pre(strlit "t")tab) by(apply bind_other;[discriminate|exact T]).
assert(Read:eval pre(table_arg 40)=Some(ValWord nodes)) by(exact(header_read_at pre tab 40 nodes Tp (proj1 Ns)(proj2 Ns))).
intros cell Apart;transitivity(memory pre cell).
- eapply(relink_outside pre fin tab nodes order cap ni nl n p ret cell Range Apart BI BL BN BP Tp Read (bind_same _ _ _));[apply bind_other;[discriminate|exact L]|apply bind_other;[discriminate|exact N]|apply bind_other;[discriminate|exact P]|exact Tail].
- destruct Layout as((R & _ & _ & _ & _ & _ & _ & _ & Ns0 & _) & Head).
assert(Bound:w2n ni<=w2n(n2w cap:word 64)) by(rewrite w2n_n2w,N.mod_small;[exact BI|destruct R as(_ & NR & OR);change(w2n heap_limit) with 2952790016 in OR;change(dimword 64) with 18446744073709551616;lia]).
assert(H:unused_node_header entry tab ni(n2w cap)) by(intros off w Case;apply Head;destruct Case as[Eq|[Eq|Eq]];auto).
destruct(unused_internal_words entry z tab nodes ni (n2w cap) d _ Code eq_refl eq_refl H Bound Ns0 Call) as(_ & Writes).
change(memory z cell=memory entry cell);rewrite Writes,initialized_word_elsewhere by exact(proj1(table_store_extent _ _ _ _ _ _ _ R BI BI Apart));destruct(decide _);[exfalso;exact(outside_header _ _ _ _ _ 64 R Apart ltac:(lia) ltac:(congruence))|reflexivity].
Qed.
End Qz5c3.

Module Qz5c4.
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
Import Qz593 Qz1c3 Qz5b4 Qz5b5.
Import Qz5c3 Qz5c1 Qz5c0.
Theorem allocated_pair_outside {F} (s t:state 64 F) tab keys nodes order pos size stride cap next n p d value ret:
fresh_layout s tab keys nodes order pos size stride cap next ->w2n next+1<=cap ->w2n pos<cap ->w2n n<=cap ->w2n p<=cap ->
mapped s ->has_word s(strlit "t")tab ->has_word s(strlit "d")d ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->has_word s(strlit "n")n ->has_word s(strlit "p")p ->
evaluate(insertion_allocations,s)=(Some(panSem.Return ret),t) ->
forall cell,outside_table tab order cap cell ->memory t cell=memory s cell.
Proof.
intros (Lay & Head) Room Pos BN BP M T Bit V N P Run.
change insertion_allocations with (DecCall(strlit "nl")One(strlit "htab_new_leaf")[Var Local(strlit "t");Var Local(strlit "key");Var Local(strlit "value")]insertion_internal) in Run.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Run) as (vs & pc & ls & sh & id & z & fin & Args & Look & Call & Tail & ->).
cbn [extra.OPT_MMAP eval] in Args;rewrite T,V in Args;destruct(FLOOKUP(locals s)(strlit "key"));[injection Args as <-|discriminate Args].
assert(Fn:FLOOKUP guest_table(strlit "htab_new_leaf")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(function_body guestFn_htab_new_leaf,One))) by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st) in * end.
destruct(in_capacity_leaf_layout entry z tab next size stride keys nodes order pos cap value id M eq_refl eq_refl Head ltac:(lia) Pos Lay Call) as (-> & _ & Next & Layout).
lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st) in * end.
pose proof Lay as ((_ & _ & OR) & _);change(w2n heap_limit) with 2952790016 in OR.
assert(BI:w2n(next+n2w 1)%w<=cap) by(rewrite frame_slot_offset by(change(dimword 64) with 18446744073709551616;lia);lia).
intros cell Apart;transitivity(memory pre cell).
- exact(internal_outside pre fin tab keys nodes order(pos+n2w 1)%w size stride cap(next+n2w 1)%w next n p d ret
(conj Layout Next) BI ltac:(lia) BN BP (eq_trans(evaluate_code_invariant _ _ _ _ Call)(proj1 M))
ltac:(apply bind_other;[discriminate|exact T]) ltac:(apply bind_other;[discriminate|exact Bit]) (bind_same _ _ _)
ltac:(apply bind_other;[discriminate|exact N]) ltac:(apply bind_other;[discriminate|exact P]) Tail cell Apart).
- exact(unused_leaf_outside_table entry z tab next size stride keys nodes order pos cap value _ M eq_refl eq_refl Head ltac:(lia) Pos Lay Call cell Apart).
Qed.
End Qz5c4.

Module Qz5c5.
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
Import Qz55b.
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

Import Qz583 Qz582 Qz559 Qz57f Qz1b3 Qza0 Qz7f Qz54d Qz1c1 Qz7a.
Import Qz5b3 Qz5a2 Qz592 Qz587 Qz591 Qz55a.
Import Qz5b4 Qz5b6.
Import Qz5c4 Qz5c0.
Theorem searched_pair_frame {F} (s t:state 64 F) tab keys nodes order pos size stride cap root next d live tag value key side leaf ret:
let ni:=(next+n2w 1)%w in let count:=(pos+n2w 1)%w in let bits:=(n2w size*n2w 8)%w in let stored:=fun i=>slot_address keys i stride in
insertion_table_layout s tab keys nodes order pos size stride cap ->
indexed_rollback_table s tab nodes order root(n2w size)pos cap live tag ->
node_header s tab(n2w 0)next cap stride ->0<w2n next ->w2n next+1<=cap ->w2n pos<cap ->
separated_query tab order cap key size ->w2n key+size<=dimword 64 ->
(forall i,live i ->0<w2n i<w2n next) ->mapped s ->has_word s(strlit "t")tab ->has_word s(strlit "d")d ->
FLOOKUP(locals s)(strlit "value")=Some(Val value) ->has_word s(strlit "key")key ->
w2n d<w2n bits ->tag leaf=bits ->partitioned_keys s nodes live tag stored bits ->shared_key_prefix s nodes live tag stored bits ->key_bit s key d=Some side ->key_bit s(stored leaf)d=Some(negb side) ->
(forall q,w2n q<w2n d ->key_bit s key q=key_bit s(stored leaf)q) ->
lookup_path(lookup_next s nodes key tag)(fun j=>j=n2w 0 \/tag j=bits)root leaf ->
evaluate(insertion_setup insertion_allocations,s)=(Some(panSem.Return ret),t) ->
forall cell,outside_table tab order cap cell ->memory t cell=memory s cell.
Proof.
intros ni count bits stored Lay Index Head Nonzero Room Pos Above SR Before M T D V Key Cut Leaf Parts Prefix Query Opp Earlier Path Run.
pose proof Index as ((Lo & NR & OR) & _ & _ & _ & [ND NV] & _ & [RD RV] & (Tree & Top & _) & _).
pose proof Lay as (_ & KL & KR & _ & W & _);change(w2n heap_limit) with 2952790016 in OR.
assert(NZ:forall i,live i ->i<>n2w 0) by(intros i L Eq;specialize(Before i L);rewrite Eq in Before;change(0<0<w2n next) in Before;lia).
destruct(insertion_setup_strict s t insertion_allocations nodes root bits live tag d key stored leaf ret NZ Tree Top D Cut Key Leaf Parts ltac:(rewrite Query,Opp;destruct side;discriminate) Path
(header_read_at s tab 40 nodes T ND NV)(header_read_at s tab 56 root T RD RV) Run) as (u & fin & (i & p & I & L & P & Par & Strict & Located) & Fr & Loc & Tail & Final).
assert(Tu:has_word u(strlit "t")tab) by(unfold has_word;rewrite(Loc(strlit "t")eq_refl ltac:(discriminate) ltac:(discriminate) ltac:(discriminate));exact T).
assert(Du:has_word u(strlit "d")d) by(unfold has_word;rewrite(Loc(strlit "d")eq_refl ltac:(discriminate) ltac:(discriminate) ltac:(discriminate));exact D).
assert(Vu:FLOOKUP(locals u)(strlit "value")=Some(Val value)) by(rewrite(Loc(strlit "value")eq_refl ltac:(discriminate) ltac:(discriminate) ltac:(discriminate));exact V).
assert(LayU:fresh_layout u tab keys nodes order pos size stride cap next).
{ change(fresh_layout(state_frame u)tab keys nodes order pos size stride cap next);rewrite Fr;exact(conj Lay Head). }
assert(BN:w2n i<=cap) by(pose proof(Before i L);lia).
assert(BP:w2n p<=cap) by(destruct Par as [(-> & _)|(VP & _)];[apply N.le_0_l|pose proof(Before p VP);lia]).
intros cell Apart;change(memory(state_frame t)cell=memory(state_frame s)cell);rewrite <-Final,<-Fr.
exact(allocated_pair_outside u fin tab keys nodes order pos size stride cap next i p d value ret LayU Room Pos BN BP ltac:(change(mapped(state_frame u));rewrite Fr;exact M) Tu Du Vu I P Tail cell Apart).
Qed.
End Qz5c5.

Module Qz5c6.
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
Import Qz55b.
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

Import Qz583 Qz582 Qz559 Qz57f Qz1b3 Qz7f Qz54d Qz1c1 Qz7a.
Import Qz592 Qz591 Qz59a Qz1b0 Qz1c3 Qza0 Qz5a0.
Import Qz5a1 Qz534 Qz192 Qz1ad Qz19a Qz54c.
Import Qz55a.
Import Qz5be Qz5b4.
Import Qz5c5 Qz5c0 Qz5c3.
Import Qz5bd.
Theorem table_comparison_outside {F} (s t:state 64 F) tab keys nodes order pos size stride cap root next live tag value key leaf ret:
let stored:=fun i=>slot_address keys i stride in let bits:=(n2w size*n2w 8)%w in
insertion_table_layout s tab keys nodes order pos size stride cap ->routed_index s tab nodes order root size pos cap live tag stored ->
node_header s tab(n2w 0)next cap stride ->0<w2n next ->w2n next+1<=cap ->w2n pos<cap ->
separated_query tab order cap key size ->w2n key+size<=dimword 64 ->
(forall i,live i ->0<w2n i<w2n next) ->mapped s ->has_word s(strlit "t")tab ->
FLOOKUP(locals s)(strlit "value")=Some(Val value) ->has_word s(strlit "key")key ->
has_word s(strlit "klen")(n2w size) ->table_key_width size ->has_word s(strlit "leaf")leaf ->live leaf ->tag leaf=bits ->
eval s existing_key_address=Some(ValWord(stored leaf)) ->lookup_path(lookup_next s nodes key tag)(fun j=>j=n2w 0 \/tag j=bits)root leaf ->
evaluate(set_comparison,s)=(Some(panSem.Return ret),t) ->forall cell,outside_table tab order cap cell ->memory t cell=memory s cell.
Proof.
intros stored bits Lay Routed Head Nonzero Room Pos Above SR Before M T V Key Len Width Leaf Live Tag A Path Run.
destruct(table_key_prefix_path s t (stored leaf)key size ret M Key A Len Width Run) as [(f & w & fin & Ne & Up & Frame)|(f & g & d & fin & side & Small & Side & Opp & Earlier & New & Frame)].
- lazymatch type of Up with evaluate(_,?st)=_=>set(pre:=st) in Up end.
intros cell Apart;change(memory(state_frame t)cell=memory s cell);rewrite Frame.
pose proof Lay as(Range & _ & _ & _ & _ & _ & _ & _ & Ns & _).
apply(hit_outside pre fin tab nodes order cap leaf value ret cell Range Apart ltac:(pose proof(Before leaf Live);lia)).
+ apply(header_read_at pre tab 40 nodes);[unfold pre,has_word;cbn [set_clock set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact T|exact(proj1 Ns)|exact(proj2 Ns)].
+ unfold pre,has_word;cbn [set_clock set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Leaf.
+ unfold pre;cbn [eval set_clock set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact V.
+ exact Up.
- lazymatch type of New with evaluate(_,?st)=_=>set(pre:=st) in New end.
destruct Routed as (Index & Part & Prefix).
assert(Cut:w2n d<w2n bits) by(unfold bits;rewrite word_mul_n2w,w2n_n2w,N.mod_small;[exact Small|exact(proj2(table_key_width_fits _ Width))]).
assert(Tu:has_word pre(strlit "t")tab) by(unfold pre,has_word;cbn [set_clock set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T).
assert(Ku:has_word pre(strlit "key")key) by(unfold pre,has_word;cbn [set_clock set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Key).
assert(Vu:FLOOKUP(locals pre)(strlit "value")=Some(Val value)) by(unfold pre;cbn [set_clock set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact V).
assert(Du:has_word pre(strlit "d")d) by apply bind_same.
intros cell Apart;change(memory(state_frame t)cell=memory s cell);rewrite Frame.
exact(searched_pair_frame pre fin tab keys nodes order pos size stride cap root next d live tag value key side leaf ret Lay Index Head Nonzero Room Pos Above SR Before M Tu Du Vu Ku Cut Tag ltac:(rewrite word_mul_n2w;exact Part) ltac:(rewrite word_mul_n2w;exact Prefix) Side Opp Earlier Path New cell Apart).
Qed.
Theorem table_set_outside {F} (s t:state 64 F) tab keys nodes order pos size stride cap next value key ret:
ready_routed_table s tab keys nodes order size stride cap pos next ->0<w2n next ->w2n next+1<=cap ->w2n pos<cap ->
separated_query tab order cap key size ->w2n key+size<=dimword 64 ->
mapped s ->has_word s(strlit "t")tab ->
FLOOKUP(locals s)(strlit "value")=Some(Val value) ->has_word s(strlit "key")key ->
table_key_width size ->evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
forall cell,outside_table tab order cap cell ->memory t cell=memory s cell.
Proof.
intros ((Lay & Head) & root & live & tag & Routed & Before) Nonzero Room Pos Above SR M T V K Width Run.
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
intros cell Apart;change(memory last cell=memory(state_frame s)cell);rewrite <-F0.
apply(table_comparison_outside st0 last tab keys nodes order pos size stride cap root next live tag value key leaf ret).
- change(insertion_table_layout(state_frame st0)tab keys nodes order pos size stride cap);rewrite F0;exact Lay.
- exact(routed_index_frame s st0 _ _ _ _ _ _ _ _ _ _ F0 Routed).
- change(node_header(state_frame st0)tab(n2w 0)next cap stride);rewrite F0;exact Head.
- exact Nonzero.
- exact Room.
- exact Pos.
- exact Above.
- exact SR.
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
- exact Apart.
Qed.
End Qz5c6.

Module Qz5c7.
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
Import Qz55b.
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

Import Qz583 Qz582 Qz559 Qz57f Qz1b3 Qz7f Qz54d Qz1c1 Qz7a.
Import Qz592 Qz591 Qz59a Qz1b0 Qza0 Qz5a0.
Import Qz5a1 Qz534 Qz192 Qz1ad Qz19a Qz54c.
Import Qz55a.
Import Qz5be Qz5b4.
Import Qz1c3 Qz1c2 Qz1ba Qz1b5 Qz1c0 Qz5bf.
Import Qz59d Qz524 Qz59e Qz59f.
Lemma singleton_ready_routed {F} (s:state 64 F) tab keys nodes order size stride cap:
1<=cap ->ready_singleton s tab keys nodes order(n2w 0)(n2w 1)size stride cap ->
ready_routed_table s tab keys nodes order size stride cap(n2w 1)(n2w 2).
Proof.
intros Cap Ready;pose proof Ready as (Lay & Head & _);split;[exact(conj Lay Head)|].
exists(n2w 1),(fun i=>i=n2w 1),(fun _=>n2w(size*8));split;[|intros i ->;change(0<1<2);lia].
split;[exact(singleton_indexed s tab keys nodes order size stride cap Cap Ready)|split;[apply singleton_key_partition|apply singleton_shared_prefix]].
Qed.
Section Calls.
Context {F:Type} (tab order:word 64)(size cap:N).
Inductive setter_calls:state 64 F ->state 64 F ->N ->N ->Prop:=
| setters_done s:setter_calls s s 0 0
| setters_step s entry t final value key heap ret work calls rest:
state_frame entry=state_frame s ->separated_query tab order cap key size ->w2n key+size<=dimword 64 ->
heap_ptr_at entry heap ->w2n tab+88<=w2n heap ->w2n heap<=w2n heap_limit ->
has_word entry(strlit "t")tab ->FLOOKUP(locals entry)(strlit "value")=Some(Val value) ->has_word entry(strlit "key")key ->
evaluate(function_body guestFn_htab_set,entry)=(Some(panSem.Return ret),t) ->
source_work statement_steps(function_body guestFn_htab_set)entry=Some work ->
setter_calls t final calls rest ->setter_calls s final (1+calls)(work+rest).


End Calls.
End Qz5c7.

Module Qz5c8.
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
Import Qzd Qzb Qzc4 Qz191 Qz195 Qz197 Qz198 Qz199 Qz9c Qz9d Qz12c.
Open Scope N_scope.
Import Qz19b Qz9b Qzb0 Qz8a Qzf Qzb4 Qz19a.
Local Opaque evaluate guest_table.
Import Qz1a0.
Import alignment.
Import Qzfe Qz1b8 Qz51a Qz51f Qz382.
Lemma heap_bind_frontier {F} k e q (s t:state 64 F) p bytes ret:
code s=guest_table -> heap_ptr_at s p -> w2n p<=w2n heap_limit -> eval s e=Some(ValWord bytes) ->
evaluate(DecCall k One (strlit "alloc") [e] q,s)=(Some(panSem.Return ret),t) ->
exists (entry final:state 64 F) next,next=heap_next p bytes /\locals entry=locals s |+ (k,ValWord p) /\ memory entry=memory s /\
code entry=guest_table /\ heap_ptr_at entry next /\ w2n p+w2n bytes<=w2n next /\ w2n next<=w2n heap_limit /\
evaluate(q,entry)=(Some(panSem.Return ret),final) /\ memory final=memory t /\globals final=globals t.
Proof.
intros C Hp Fit V E;destruct (returned_bind_state _ _ _ _ _ _ _ _ E) as (vs & pc & ls & sh & val & z & final & A & L & Alloc & Tail & ->).
cbn [extra.OPT_MMAP] in A;rewrite V in A;injection A as <-.
unfold lookup_code in L;rewrite C,alloc_lookup_fields in L;destruct (_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Alloc with evaluate(_,?st)=_=>destruct (heap_alloc_return st z bytes val C ltac:(reflexivity) Alloc)
as (base & Start & Room & Lim & -> & Mem & G) end.
change (heap_ptr_at s base) in Start;unfold heap_ptr_at in Start,Hp;rewrite Hp in Start;injection Start as <-.
lazymatch type of Tail with evaluate(_,?st)=_=>exists st,final,(heap_next p bytes) end.
repeat split;try reflexivity;try assumption.
- exact(eq_trans (evaluate_code_invariant _ _ _ _ Alloc) C).
- unfold heap_ptr_at;cbn [set_var set_locals globals];rewrite G,FLOOKUP_UPDATE;reflexivity.
- exact(Room Fit).
Qed.
Theorem allocate_arrays_frontier {F} (s t:state 64 F) tab nodes cap ret:
code s=guest_table -> has_word s (strlit "t") tab -> has_word s (strlit "ncap") (n2w cap) ->
heap_ptr_at s nodes -> w2n tab+88<=w2n nodes -> w2n nodes<=w2n heap_limit -> (cap+1)*32<dimword 64 ->
evaluate(allocate_arrays,s)=(Some(panSem.Return ret),t) ->
exists order stop,gas_cell t tab 40=panSem.Word nodes /\gas_cell t tab 48=panSem.Word order /\
heap_ptr_at t stop /\aligned 3 order /\aligned 3 stop /\w2n order+(cap+1)*8<=w2n stop /\w2n stop<=w2n heap_limit.
Proof.
intros C T Cap Hp Beyond Fit Counts E.
destruct (heap_bind_frontier _ _ _ _ _ _ _ _ C Hp Fit (array_size_eval _ _ 32 Cap) E)
as (u & final & order & OrderExact & Lu & Mu & Cu & Ou & Room & Limit & Run & Out & Gout).
assert (Tu:has_word u (strlit "t") tab /\ has_word u (strlit "nodes") nodes /\ has_word u (strlit "ncap") (n2w cap)).
{ unfold has_word;rewrite Lu,!FLOOKUP_UPDATE;auto. }
destruct Tu as (Tu & Nu & Capu).
destruct (return_after_store _ _ _ _ _ _ Run) as (v & Put & Tail).
destruct (stored_word _ _ _ (Var Local(strlit "nodes")) _ _ (increment_eval u _ _ (n2w 40) Tu) Nu Put) as (_ & Node & Other).
destruct (store_keeps_bindings _ _ _ _ Put) as [Lv Gv].
assert (Ov:heap_ptr_at v order) by (unfold heap_ptr_at;rewrite Gv;exact Ou).
assert (Cv:code v=guest_table) by exact(eq_trans (evaluate_code_invariant _ _ _ _ Put) Cu).
assert (Kv:has_word v (strlit "ncap") (n2w cap)) by (unfold has_word;rewrite Lv;exact Capu).
destruct (heap_bind_frontier _ _ _ _ _ _ _ _ Cv Ov Limit (array_size_eval v cap 8 Kv) Tail) as (w & z & stop & StopExact & Lw & Mw & Cw & Hstop & OrdRoom & End & Init & Mfinal & Gfinal).
assert (W:has_word w (strlit "t") tab /\ has_word w (strlit "order") order /\ has_word w (strlit "ncap") (n2w cap)).
{ unfold has_word;rewrite Lw,!FLOOKUP_UPDATE,Lv;auto. }
destruct W as (Tw & Ow & Kw).
destruct (store_trace_sound w w z _ _ _ order_init ret eq_refl (order_init_trace _ _ _ _ Tw Ow Kw) Init) as (-> & _ & Writes).
rewrite !w2n_n2w,N.mod_small in Room by exact Counts;rewrite w2n_n2w,N.mod_small in OrdRoom by lia.
exists order,stop.
assert (Read:forall off,off<dimword 64 -> gas_cell t tab off=offset_value (order_writes order (n2w cap)) off (gas_cell v tab off)).
{ intros off Bound;unfold gas_cell;rewrite <-Out,<-Mfinal,Writes,read_written_offset;[rewrite Mw;reflexivity|exact Bound|repeat constructor]. }
split;[rewrite Read by reflexivity;exact Node|split;[rewrite Read by reflexivity;reflexivity|]].
assert(G:globals z=globals w) by(exact(globals_check_sound _ copy_globals_env order_init eq_refl w z _ Cw Init)).
split;[unfold heap_ptr_at;rewrite <-Gout,<-Gfinal,G;exact Hstop|].
split;[rewrite OrderExact;apply aligned_align|split;[rewrite StopExact;apply aligned_align|lia]].
Qed.
End Qz5c8.

Module Qz5c9.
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
Import Qzd Qzb Qzc4 Qz191 Qz195 Qz197 Qz198 Qz199 Qz9c Qz9d Qz12c.
Open Scope N_scope.
Import Qz19b Qz9b Qzb0 Qz8a Qzf Qzb4 Qz19a.
Local Opaque evaluate guest_table.
Import Qz1a0.
Import Qz1a1 Qzd6 Qz99.
Import Qz51b Qz51a.
Definition table_stride (len:word 64):=word_and (len+(n2w 7+n2w 0))%w (n2w 0-n2w 8)%w.
Definition initial_node_array tab len (raw:word 64):=heap_next(heap_next tab (n2w 88))(n2w(N.max 2 (w2n raw)+1)*table_stride len)%w.
Import alignment.
Import Qz5c8 Qz1a1.
Definition table_array_storage {F}(s:state 64 F) tab cap:=exists keys nodes order stop,
gas_cell s tab 32=Word keys /\gas_cell s tab 40=Word nodes /\gas_cell s tab 48=Word order /\
aligned 3 keys /\aligned 3 nodes /\aligned 3 order /\heap_ptr_at s stop /\aligned 3 stop /\w2n order+(cap+1)*8<=w2n stop.
Lemma table_storage_transfer {F}(s t:state 64 F) tab cap:memory s=memory t ->globals s=globals t ->table_array_storage s tab cap ->table_array_storage t tab cap.
Proof. unfold table_array_storage,gas_cell,heap_ptr_at;intros <- <-;trivial. Qed.
Theorem init_storage_frontier {F} (s t:state 64 F) tab keys len stride raw cap ret:
aligned 3 keys ->code s=guest_table -> heap_ptr_at s keys -> w2n tab+88<=w2n keys -> w2n keys<=w2n heap_limit ->
has_word s (strlit "t") tab -> has_word s (strlit "key_len") len -> has_word s (strlit "stride") stride ->
has_word s (strlit "cap") raw -> has_word s (strlit "ncap") (n2w cap) -> (cap+1)*32<dimword 64 ->
evaluate(init_table_fields,s)=(Some(panSem.Return ret),t) -> table_array_storage t tab cap.
Proof.
intros AK C Hp HFit Fit T L S R K Small Run.
assert (Values:header_values s basic_fields (basic_words len stride raw)).
{ unfold basic_fields,basic_words;cbn [header_values];repeat split;intros u Lu;cbn [eval];rewrite ?Lu;assumption || reflexivity. }
destruct (header_stores_run s tab _ _ _ Values s t ret eq_refl T Run) as (u & Lu & Gu & Cu & Init & KeyRun).
assert (bytes:eval u key_array_size=Some(ValWord((n2w(cap+1))*stride)%w)).
{ cbn [key_array_size eval extra.OPT_MMAP];rewrite Lu,K,S;change (Some(ValWord(((n2w cap:word 64)+(n2w 1+n2w 0))*stride)%w)=Some(ValWord(n2w(cap+1)*stride)%w));rewrite (proj1 WORD_ADD_0),word_add_n2w;reflexivity. }
assert (Hu:heap_ptr_at u keys) by (unfold heap_ptr_at;rewrite Gu;exact Hp).
destruct (heap_bind_frontier _ _ _ _ _ _ _ _ (eq_trans Cu C) Hu Fit bytes KeyRun)
as (v & last & nodes & Exact & Lv & Mv & Cv & Nv & KeyRoom & NodeFit & Stores & End & GE).
assert (Tv:has_word v (strlit "t") tab /\ has_word v (strlit "keys") keys /\ has_word v (strlit "ncap") (n2w cap)).
{ unfold has_word;rewrite Lv,!FLOOKUP_UPDATE,Lu;auto. }
destruct Tv as (Tv & Key & Kv);destruct (return_after_store _ _ _ _ _ _ Stores) as (z & Put & Tail).
destruct (stored_word _ _ _ (Var Local(strlit "keys")) _ _ (increment_eval v _ _ (n2w 32) Tv) Key Put) as (_ & KeySlot & Old).
destruct (store_keeps_bindings _ _ _ _ Put) as (Lz & Gz).
assert (Tz:has_word z (strlit "t") tab) by (unfold has_word;rewrite Lz;exact Tv).
assert (Kz:has_word z (strlit "ncap") (n2w cap)) by (unfold has_word;rewrite Lz;exact Kv).
assert (Nz:heap_ptr_at z nodes) by (unfold heap_ptr_at;rewrite Gz;exact Nv).
pose proof(eq_trans(evaluate_code_invariant _ _ _ _ Put)Cv) as Cz.
destruct(allocate_arrays_result z last tab nodes cap ret Cz Tz Kz Nz ltac:(lia) NodeFit Small Tail) as(ord & _ & _ & _ & _ & _ & _ & _ & _ & Lower).
destruct(allocate_arrays_frontier z last tab nodes cap ret Cz Tz Kz Nz ltac:(lia) NodeFit Small Tail) as(order & stop & No & Or & H & AO & AS & Space & Lim).
apply(table_storage_transfer last t tab cap End GE);exists keys,nodes,order,stop;split;[rewrite Lower by lia;exact KeySlot|].
split;[exact No|split;[exact Or|split;[exact AK|split;[rewrite Exact;apply aligned_align|auto 8]]]].
Qed.
Theorem constructor_storage_frontier {F} (s t:state 64 F) tab len raw ret :
code s=guest_table -> heap_ptr_at s tab -> w2n tab<=w2n heap_limit ->
has_word s (strlit "key_len") len -> has_word s (strlit "cap") raw ->
(N.max 2 (w2n raw)+1)*32<dimword 64 ->
evaluate(function_body guestFn_htab_new,s)=(Some(panSem.Return ret),t) ->
table_array_storage t tab (N.max 2(w2n raw)).
Proof.
intros C Hp Fit Key Cap Small E.
destruct (heap_bind_frontier _ (Const(n2w 88)) _ _ _ _ (n2w 88) _ C Hp Fit eq_refl E)
as (entry & final & keys & Exact & L & M & Cu & Hu & Room & Limit & Tail & End & GE).
change (w2n tab+88<=w2n keys) in Room.
destruct (returned_decl _ _ _ _ _ _ _ Tail) as (v & u & V & T & ->).
assert(Le:has_word entry(strlit "key_len")len) by(unfold has_word;rewrite L,FLOOKUP_UPDATE;exact Key).
cbn [eval extra.OPT_MMAP] in V;rewrite Le in V;change(Some(ValWord(table_stride len))=Some v) in V;injection V as <-.
destruct (returned_decl _ _ _ _ _ _ _ T) as (v & z & Vc & Guard & ->).
cbn [eval set_var set_locals locals] in Vc;rewrite FLOOKUP_UPDATE,L,FLOOKUP_UPDATE,Cap in Vc;injection Vc as <-.
lazymatch type of Guard with evaluate(_,?st)=_=>set (before:=st) in Guard end.
assert (Ncap:has_word before (strlit "ncap") raw) by (unfold before,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
rewrite evaluate_eqn in Guard;cbn [evaluate_body] in Guard;rewrite fix_clock_evaluate,(evaluate_eqn (If _ _ _)) in Guard.
cbn [evaluate_body eval] in Guard;rewrite Ncap in Guard;cbn [ValWord word_cmp] in Guard;rewrite word_lo_w2n in Guard.
change (w2n(n2w 2:word 64)) with 2 in Guard.
assert (Result:table_array_storage z tab (N.max 2(w2n raw))).
{ destruct (N.ltb_spec (w2n raw) 2) as [Low|High] in Guard.
- cbn [negb] in Guard.
rewrite (evaluate_eqn (Assign _ _ _)) in Guard;cbn [evaluate_body eval] in Guard.
lazymatch type of Guard with context [is_valid_value ?x ?y ?z ?w]=>destruct (is_valid_value x y z w) in Guard end;try discriminate Guard.
eapply (init_storage_frontier _ _ tab keys len (table_stride len) raw);try exact Guard;try solve[rewrite Exact;apply aligned_align];try exact Small;try exact Hu;try exact Cu;try assumption;
unfold before,has_word;cbn [set_kvar set_var set_locals locals];rewrite !FLOOKUP_UPDATE,?L,?FLOOKUP_UPDATE;
try reflexivity;try assumption;rewrite N.max_l by lia;reflexivity.
- rewrite (evaluate_eqn panLang.Skip) in Guard.
eapply (init_storage_frontier before _ tab keys len (table_stride len) raw);try exact Guard;try solve[rewrite Exact;apply aligned_align];try exact Small;try exact Hu;try exact Cu;try assumption;
unfold before,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE,?L,?FLOOKUP_UPDATE;
try reflexivity;try assumption;rewrite N.max_r by lia;rewrite n2w_w2n;reflexivity. }
exact(table_storage_transfer _ _ _ _ End GE Result).
Qed.
End Qz5c9.

Module Qz5ca.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import alignment.
Import Parameters.
Import Qz432 Qz382 Qzed Qz383 Qz5c9 Qz1c0 Qz1a0 Qz9c Qzc4 Qzf Qzd Qz1e Qzaf Qz1c3.
Open Scope N_scope.
Definition table_floor_env:=fold_left add_arena_routine(map strlit ["trap_with";"htab_new";"htab_find_leaf";"memcpy";"htab_grow";"htab_new_node";"htab_new_leaf";"memeq";"htab_first_diff";"htab_new_internal";"htab_set"]) allocator_only.
Lemma table_floor_env_sound {F} low:@credit_env(allocated_through low) F table_floor_env.
Proof. exact(fold_property add_arena_routine (@credit_env(allocated_through low) F)
(@extend_credit_env(allocated_through low)(unrelated_heap_floor low)F) _ _ (allocator_heap_floor low)). Qed.
Definition backed_arrays {F}(s:state 64 F)(keys nodes order:word 64) cap:=
aligned 3 keys /\aligned 3 nodes /\aligned 3 order /\allocated_through(w2n order+(cap+1)*8)(globals s).


Lemma table_run_floor {F}(s t:state 64 F) p r low:
arena_check table_floor_env p=true ->mapped s ->allocated_through low(globals s) ->
evaluate(p,s)=(r,t) ->(r=None \/exists v,r=Some(panSem.Return v)) ->allocated_through low(globals t).
Proof.
intros Check M Floor Run [->|(v & ->)];eapply(credit_check_sound _ (unrelated_heap_floor low) _ (table_floor_env_sound low) p Check s t _ M Floor Run);exact Logic.I.
Qed.
End Qz5ca.

Module Qz5cb.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzf Qzd Qz1d0 Qz1dd Qz248 Qz30f Qz310 Qz312 Qz2c4 Qz33e Qz15 Qz1e2 Qza1.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qz33f Qz340 Qz1dd Qzb.
Import Qz341 Qz342 Qz2e4 Qz1d5 Qz1d1.
Import Qz34d Qz34f Qz1d4 Qz1db.
Import Qz350 Qz351.
Import Qz8e Qz12c Qz352 Qzb0 Qzb4 Qz353 Qzaf Qz9b Qzd7 Qza1 Qz355 Qz4b0 Qzc4 Qz96 Qzd5 Qz1e Qz2e2 Qz348 Qz1d6.
Import Parameters.
Import lemmas.
Import Qz4b1 Qzd9 Qz128.
Import Qz9d Qz4b2 Qz4b6 Qz9c Qzc0 Qz4b5 Qz3c4 Qz3d0 Qz3cf.
Import Qz4b7.
Import Qz4b8.
Import Qz506 Qz1ee Qz3d4 Qz1d9 Qz311 Qz2c1 Qz382 Qz432 Qz258 Qz383 Qzed.
Import Qz99 Qz507 Qz3bb Qz1f2 Qzc1 Qzc8 Qzd2.
Import Qz24e Qz2e3 Qz1f0 Qz209 Qz508 Qz1f4 Qz3cd Qz50a Qz509.
Import Qz50b Qz50c Qz353 Qz255 Qz256 Qz50d Qz34a Qz423 Qz34d.
Import Qz50e Qz1e3.
Import Qz50f.
Import Qz197 Qzc7 Qz19f Qz51e Qz5bf Qz5c2 Qz5c6 Qz5b4 Qz525 Qz5be Qz5c7 Qz5c0 Qz1c0 Qz1a0 Qz51c Qz51f Qz524 Qz1bd.
Import alignment.
Import Qz5ca Qz5c9.
Definition warm_sender:=Call(Some(None,None))(strlit "htab_set")[loc "aa";loc "sender";Const(n2w 1)].
Definition start_warming:=match root_after_stores with Seq _ (DecCall _ _ _ _ (Seq _ (Seq _ cont)))=>cont|_=>panLang.Skip end.
Definition bind_addresses:=match root_after_stores with Seq _ c=>c|_=>panLang.Skip end.












Local Opaque guest_table guestAst evaluate.


Definition initial_warming_mark(p:prog 64):=match p with
|Seq panLang.Skip(Seq (Assign Local _ _) (Seq (While (Cmp Less _ (Const w)) (Seq(Call _ f _) _)) _))=>bool_decide(w=n2w 18)&&bool_decide(f=strlit "htab_set")
|_=>false end.
Definition sender_path:=[seq_second;binding_tail;seq_second;seq_second].
End Qz5cb.

Module Qz5cc.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzf Qzd Qz1d0 Qz1dd Qz248 Qz30f Qz310 Qz312 Qz2c4 Qz33e Qz15 Qz1e2 Qza1.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qz33f Qz340 Qz1dd Qzb.
Import Qz341 Qz342 Qz2e4 Qz1d5 Qz1d1.
Import Qz34d Qz34f Qz1d4 Qz1db.
Import Qz350 Qz351.
Import Qz8e Qz12c Qz352 Qzb0 Qzb4 Qz353 Qzaf Qz9b Qzd7 Qza1 Qz355 Qz4b0 Qzc4 Qz96 Qzd5 Qz1e Qz2e2 Qz348 Qz1d6.
Import Parameters.
Import lemmas.
Import Qz4b1 Qzd9 Qz128.
Import Qz9d Qz4b2 Qz4b6 Qz9c Qzc0 Qz4b5 Qz3c4 Qz3d0 Qz3cf.
Import Qz4b7.
Import Qz4b8.
Import Qz506 Qz1ee Qz3d4 Qz1d9 Qz311 Qz2c1 Qz382 Qz432 Qz258 Qz383 Qzed.
Import Qz99 Qz507 Qz3bb Qz1f2 Qzc1 Qzc8 Qzd2.
Import Qz24e Qz2e3 Qz1f0 Qz209 Qz508 Qz1f4 Qz3cd Qz50a Qz509.
Import Qz50b Qz50c Qz353 Qz255 Qz256 Qz50d Qz34a Qz423 Qz34d.
Import Qz50e Qz1e3.
Import Qz50f.
Import Qz197 Qzc7 Qz19f Qz51e Qz5bf Qz5c2 Qz5c6 Qz5b4 Qz525 Qz5be Qz5c7 Qz5c0 Qz1c0 Qz1a0 Qz51c Qz51f Qz524 Qz1bd.
Import alignment.
Import Qz5cb Qz257 Qz2da Qz55b Qz1b3 Qzc.
Local Opaque guest_table guestAst evaluate.
Definition precompile_global:=strlit "precompile_addrs".
Definition setter_family:=member_name (List.map strlit ["htab_set";"htab_find_leaf";"htab_first_diff";"htab_grow";"htab_new_internal";"htab_new_leaf";"htab_new_node";"memcpy";"memeq";"alloc";"trap_with"]).
Example protected_precompiles:forallb(entry_ok precompile_global setter_family)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Definition warm_key(e:exp 64):=Call(Some(None,None))(strlit "htab_set")[loc "aa";e;Const(n2w 1)].
Import Qz5ca.
End Qz5cc.

Module Qz5cd.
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
Import Qz489 Qz343 Qzbf.
Fixpoint ordinary_with_bytes(p:prog 64):bool:=match p with
|StoreByte _ _=>true
|While _ q|Dec _ _ _ q|DecCall _ _ _ _ q=>ordinary_with_bytes q
|Seq x y|If _ x y=>ordinary_with_bytes x &&ordinary_with_bytes y
|_=>ordinary_or_raise p end.
Lemma byte_flow_sound {F} p:ordinary_with_bytes p=true ->forall(s t:state 64 F)r,evaluate(p,s)=(r,t) ->ordinary_exit r.
Proof.
induction p;cbn [ordinary_with_bytes];intros H st t r E;try solve[exact(ordinary_or_raise_sound _ H _ _ _ E)].
all:try solve[eapply(ordinary_while _ _ (IHp H));exact E].
all:rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite ?fix_clock_evaluate in E.
- destruct(eval st e);[destruct(bool_decide _)|];try solve[injection E as <- _;exact Logic.I].
destruct(evaluate(p,_)) as[o u] eqn:B;injection E as <- _;exact(IHp H _ _ _ B).
- destruct(eval st e) as[[[w]| | ]|],(eval st e0) as[[[v]| | ]|];try solve[injection E as <- _;exact Logic.I].
destruct(mem_store_byte _ _ _ _ _);injection E as <- _;exact Logic.I.
- apply andb_true_iff in H as[A B];destruct(evaluate(p1,st)) as[[o|]u] eqn:L;[injection E as <- <-;exact(IHp1 A _ _ _ L)|exact(IHp2 B _ _ _ E)].
- apply andb_true_iff in H as[A B];destruct(eval st e) as[[[w]| | ]|];try solve[injection E as <- _;exact Logic.I].
destruct(negb _);[exact(IHp1 A _ _ _ E)|exact(IHp2 B _ _ _ E)].
- destruct(extra.OPT_MMAP _ _);[|injection E as <- _;exact Logic.I];destruct(lookup_code _ _ _) as[[pc[ls rt]]|];[|injection E as <- _;exact Logic.I].
destruct(clock st=?0);[injection E as <- _;exact Logic.I|];rewrite fix_clock_evaluate in E;destruct(evaluate(pc,_)) as[[o|]u];[destruct o|];try solve[injection E as <- _;exact Logic.I].
destruct(_ && _)%bool;[|injection E as <- _;exact Logic.I];destruct(evaluate(p,_)) as[o z] eqn:B;injection E as <- _;exact(IHp H _ _ _ B).
Qed.
Theorem preserves_ordinary_while {F} root(start:state 64 F)(P:state 64 F->Prop) g p:
(forall s t,memory_globals t=memory_globals s ->P s ->P t) ->ordinary_with_bytes p=true ->
preserves_phrase root start P p ->preserves_phrase root start P (While g p).
Proof.
intros Same Safe Body s;remember(clock s) as fuel;revert s Heqfuel;induction fuel as[fuel IH] using(well_founded_induction N.lt_wf_0).
intros s -> r t At Credit E Flow;rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite fix_clock_evaluate in E.
destruct(eval s g) as[[[w]| | ]|] eqn:G;try solve[injection E as <- <-;contradiction].
destruct(negb _) eqn:On;[|injection E as <- <-;exact Credit].
destruct(clock s=?0) eqn:Tick;[injection E as <- <-;contradiction|apply N.eqb_neq in Tick].
assert(Nz:w<>n2w 0) by(intro Eq;subst w;discriminate On).
assert(Visit:reached root start p(dec_clock s)) by(exact(reached_child _ _ _ _ _ _ At (while_body_run _ _ _ _ G Nz Tick))).
assert(Fund:P(dec_clock s)) by exact(Same s (dec_clock s) eq_refl Credit).
destruct(evaluate(p,dec_clock s)) as[[v|]u] eqn:B.
- pose proof(byte_flow_sound p Safe _ _ _ B) as Ord;destruct v;try contradiction;
injection E as <- <-;exact(Body _ _ _ Visit Fund B Flow).
- assert(L:clock u<clock s) by(pose proof(evaluate_clock _ _ _ _ B);cbn [clock dec_clock set_clock] in *;lia).
apply(IH (clock u) L u eq_refl r t (reached_child _ _ _ _ _ _ At (while_next_run _ _ _ _ _ _ G Nz Tick B (or_introl eq_refl))) (Body _ _ _ Visit Fund B Logic.I) E Flow).
Qed.
End Qz5cd.

Module Qz5ce.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzf Qzd Qz1d0 Qz1dd Qz248 Qz30f Qz310 Qz312 Qz2c4 Qz33e Qz15 Qz1e2 Qza1.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qz33f Qz340 Qz1dd Qzb.
Import Qz341 Qz342 Qz2e4 Qz1d5 Qz1d1.
Import Qz34d Qz34f Qz1d4 Qz1db.
Import Qz350 Qz351.
Import Qz8e Qz12c Qz352 Qzb0 Qzb4 Qz353 Qzaf Qz9b Qzd7 Qza1 Qz355 Qz4b0 Qzc4 Qz96 Qzd5 Qz1e Qz2e2 Qz348 Qz1d6.
Import Parameters.
Import lemmas.
Import Qz4b1 Qzd9 Qz128.
Import Qz9d Qz4b2 Qz4b6 Qz9c Qzc0 Qz4b5 Qz3c4 Qz3d0 Qz3cf.
Import Qz4b7.
Import Qz4b8.
Import Qz506 Qz1ee Qz3d4 Qz1d9 Qz311 Qz2c1 Qz382 Qz432 Qz258 Qz383 Qzed.
Import Qz99 Qz507 Qz3bb Qz1f2 Qzc1 Qzc8 Qzd2.
Import Qz24e Qz2e3 Qz1f0 Qz209 Qz508 Qz1f4 Qz3cd Qz50a Qz509.
Import Qz50b Qz50c Qz353 Qz255 Qz256 Qz50d Qz34a Qz423 Qz34d.
Import Qz50e Qz1e3.
Import Qz50f.
Import Qz197 Qzc7 Qz19f Qz51e Qz5bf Qz5c2 Qz5c6 Qz5b4 Qz525 Qz5be Qz5c7 Qz5c0 Qz1c0 Qz1a0 Qz51c Qz51f Qz524 Qz1bd.
Import alignment.
Import Qz5cb Qz257 Qz2da Qz55b Qz1b3 Qzc.
Local Opaque guest_table guestAst evaluate.
Import Qz5cc Qz5cd Qzbf.
Definition warm_index:=strlit "i".
Definition precompile_key:=Op asm.Add[Var Global precompile_global;Panop Mul[Var Local warm_index;Const(n2w 20)]]:exp 64.
Definition bump_index:=Assign Local warm_index (increment warm_index (n2w 1)):prog 64.
Definition warm_iteration:=Seq(warm_key precompile_key)bump_index.
Definition warm_guard:=Cmp Less(Var Local warm_index)(Const(n2w 18)):exp 64.
Definition warm_loop:=While warm_guard warm_iteration.
Definition after_precompiles:=match start_warming with Seq _ (Seq _ (Seq _ tail))=>tail|_=>panLang.Skip end.
End Qz5ce.

Module Qz5cf.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzf Qzd Qz1d0 Qz1dd Qz248 Qz30f Qz310 Qz312 Qz2c4 Qz33e Qz15 Qz1e2 Qza1.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qz33f Qz340 Qz1dd Qzb.
Import Qz341 Qz342 Qz2e4 Qz1d5 Qz1d1.
Import Qz34d Qz34f Qz1d4 Qz1db.
Import Qz350 Qz351.
Import Qz8e Qz12c Qz352 Qzb0 Qzb4 Qz353 Qzaf Qz9b Qzd7 Qza1 Qz355 Qz4b0 Qzc4 Qz96 Qzd5 Qz1e Qz2e2 Qz348 Qz1d6.
Import Parameters.
Import lemmas.
Import Qz4b1 Qzd9 Qz128.
Import Qz9d Qz4b2 Qz4b6 Qz9c Qzc0 Qz4b5 Qz3c4 Qz3d0 Qz3cf.
Import Qz4b7.
Import Qz4b8.
Import Qz506 Qz1ee Qz3d4 Qz1d9 Qz311 Qz2c1 Qz382 Qz432 Qz258 Qz383 Qzed.
Import Qz99 Qz507 Qz3bb Qz1f2 Qzc1 Qzc8 Qzd2.
Import Qz24e Qz2e3 Qz1f0 Qz209 Qz508 Qz1f4 Qz3cd Qz50a Qz509.
Import Qz50b Qz50c Qz353 Qz255 Qz256 Qz50d Qz34a Qz423 Qz34d.
Import Qz50e Qz1e3.
Import Qz50f.
Import Qz197 Qzc7 Qz19f Qz51e Qz5bf Qz5c2 Qz5c6 Qz5b4 Qz525 Qz5be Qz5c7 Qz5c0 Qz1c0 Qz1a0 Qz51c Qz51f Qz524 Qz1bd.
Import alignment.
Import Qz5cb Qz257 Qz2da Qz55b Qz1b3 Qzc.
Local Opaque guest_table guestAst evaluate.
Import Qz5cc Qz5cd Qzbf.
Import Qz5ce.
Import Qz5bf Qz5c6.
Definition access_guard:=match after_precompiles with Seq _ (Seq (While g _) _)=>g|_=>Const(n2w 0) end.
Definition access_iteration:=match after_precompiles with Seq _ (Seq (While _ body) _)=>body|_=>panLang.Skip end.
Definition access_key:=match access_iteration with Seq (Call _ _ [_;e;_]) _=>e|_=>Const(n2w 0) end.
Definition access_loop:=While access_guard access_iteration.
Definition after_addresses:=match after_precompiles with Seq _ (Seq _ tail)=>tail|_=>panLang.Skip end.


Import Qz5ca.
Definition access_table {F}(s:state 64 F) tab cap keys nodes order pos next:=
ready_routed_table s tab keys nodes order 20 24 cap pos next /\backed_arrays s keys nodes order cap /\2<=cap /\0<w2n next<=cap+1 /\w2n pos<=cap /\w2n next=2*w2n pos /\exists half,cap=2*half.
Definition access_layout {F}(s:state 64 F) tab:=exists cap keys nodes order pos next,
access_table s tab cap keys nodes order pos next.


Local Opaque guest_table guestAst evaluate.
End Qz5cf.

Module Qz5d0.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzf Qzd Qz1d0 Qz1dd Qz248 Qz30f Qz310 Qz312 Qz2c4 Qz33e Qz15 Qz1e2 Qza1.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qz33f Qz340 Qz1dd Qzb.
Import Qz341 Qz342 Qz2e4 Qz1d5 Qz1d1.
Import Qz34d Qz34f Qz1d4 Qz1db.
Import Qz350 Qz351.
Import Qz8e Qz12c Qz352 Qzb0 Qzb4 Qz353 Qzaf Qz9b Qzd7 Qza1 Qz355 Qz4b0 Qzc4 Qz96 Qzd5 Qz1e Qz2e2 Qz348 Qz1d6.
Import Parameters.
Import lemmas.
Import Qz4b1 Qzd9 Qz128.
Import Qz9d Qz4b2 Qz4b6 Qz9c Qzc0 Qz4b5 Qz3c4 Qz3d0 Qz3cf.
Import Qz4b7.
Import Qz4b8.
Import Qz506 Qz1ee Qz3d4 Qz1d9 Qz311 Qz2c1 Qz382 Qz432 Qz258 Qz383 Qzed.
Import Qz99 Qz507 Qz3bb Qz1f2 Qzc1 Qzc8 Qzd2.
Import Qz24e Qz2e3 Qz1f0 Qz209 Qz508 Qz1f4 Qz3cd Qz50a Qz509.
Import Qz50b Qz50c Qz353 Qz255 Qz256 Qz50d Qz34a Qz423 Qz34d.
Import Qz50e Qz1e3.
Import Qz50f.
Import Qz197 Qzc7 Qz19f Qz51e Qz5bf Qz5c2 Qz5c6 Qz5b4 Qz525 Qz5be Qz5c7 Qz5c0 Qz1c0 Qz1a0 Qz51c Qz51f Qz524 Qz1bd.
Import alignment.
Import Qz5cb Qz257 Qz2da Qz55b Qz1b3 Qzc.
Local Opaque guest_table guestAst evaluate.
Import Qz5cc Qz5cd Qzbf.
Import Qz5ce.
Import Qz5bf Qz5c6.
Import Qz5cf Qz432 Qz8b.



Definition bounded_address_array {F}(s:state 64 F)(tab array:word 64) (count:N):=
forall j,j<count ->let slot:=indexed_word array (n2w j) 8 in
w2n slot+8<=w2n tab /\exists key,memory s slot=panSem.Word key /\w2n key+27<=w2n tab.
End Qz5d0.

Module Qz5d1.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzf Qzd Qz1d0 Qz1dd Qz248 Qz30f Qz310 Qz312 Qz2c4 Qz33e Qz15 Qz1e2 Qza1.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qz33f Qz340 Qz1dd Qzb.
Import Qz341 Qz342 Qz2e4 Qz1d5 Qz1d1.
Import Qz34d Qz34f Qz1d4 Qz1db.
Import Qz350 Qz351.
Import Qz8e Qz12c Qz352 Qzb0 Qzb4 Qz353 Qzaf Qz9b Qzd7 Qza1 Qz355 Qz4b0 Qzc4 Qz96 Qzd5 Qz1e Qz2e2 Qz348 Qz1d6.
Import Parameters.
Import lemmas.
Import Qz4b1 Qzd9 Qz128.
Import Qz9d Qz4b2 Qz4b6 Qz9c Qzc0 Qz4b5 Qz3c4 Qz3d0 Qz3cf.
Import Qz4b7.
Import Qz4b8.
Import Qz506 Qz1ee Qz3d4 Qz1d9 Qz311 Qz2c1 Qz382 Qz432 Qz258 Qz383 Qzed.
Import Qz99 Qz507 Qz3bb Qz1f2 Qzc1 Qzc8 Qzd2.
Import Qz24e Qz2e3 Qz1f0 Qz209 Qz508 Qz1f4 Qz3cd Qz50a Qz509.
Import Qz50b Qz50c Qz353 Qz255 Qz256 Qz50d Qz34a Qz423 Qz34d.
Import Qz50e Qz1e3.
Import Qz50f.
Import Qz197 Qzc7 Qz19f Qz51e Qz5bf Qz5c2 Qz5c6 Qz5b4 Qz525 Qz5be Qz5c7 Qz5c0 Qz1c0 Qz1a0 Qz51c Qz51f Qz524 Qz1bd.
Import alignment.
Import Qz5cb Qz257 Qz2da Qz55b Qz1b3 Qzc.
Local Opaque guest_table guestAst evaluate.
Local Opaque guest_table guestAst evaluate.
Import Qze Qz459 Qz20e Qz5cc Qz5cb.
Fixpoint init_spine(mark:prog 64->bool)(allow:funname->bool)(n:nat)(p:prog 64):bool:=
match n with O=>true|S k=>match p with Seq a b=>negb(mark p) &&excludes_site mark allow a &&init_spine mark allow k b|_=>false end end.
Lemma skipped_init_spine {F} mark allow n p (s:state 64 F) q t:
forallb(excluded_entry mark allow)(functions guestAst)=true ->code s=guest_table ->
init_spine mark allow n p=true ->mark q=true ->reached p s q t ->
exists u,evaluate(fst(split_sequence n p),s)=(None,u) /\reached(snd(split_sequence n p))u q t.
Proof.
intros Closed;revert p s;induction n as[|n IH];intros p s C Checked Mark Visit.
- exists s;split;[rewrite evaluate_eqn;reflexivity|exact Visit].
- destruct p;cbn [init_spine] in Checked;try discriminate Checked.
apply andb_true_iff in Checked as(Pair & Next);apply andb_true_iff in Pair as(Off & Left).
destruct(reach_first _ _ _ _ Visit) as[(<- & <-)|(r & v & Edge & More)];[rewrite Mark in Off;discriminate|].
inversion Edge;subst.
+ pose proof(excluded_reach _ _ Closed _ _ _ _ C Left More);congruence.
+ lazymatch goal with E:evaluate(p1,s)=(None,?mid) |- _=>pose proof E as First;destruct(IH _ mid (eq_trans(evaluate_code_invariant _ _ _ _ E) C) Next Mark More) as(u & Bind & Path) end.
cbn [split_sequence];lazymatch type of Bind with evaluate(fst(split_sequence _ ?tail),_)=_=>destruct(split_sequence n tail) as[a b] eqn:Parts in * end;cbn [fst snd] in *;exists u;split;[|exact Path].
rewrite evaluate_eqn;cbn [evaluate_body];rewrite fix_clock_evaluate,First;exact Bind.
Qed.
Definition fork_startup:=member_name startup_helpers.
Definition post_fork:=snd(split_sequence 14 main_body).
Definition after_fork_routine(f:funname):=negb(bool_decide(f=strlit "main")||bool_decide(f=strlit "fork_init")).
Example fork_site_checked:
forallb(excluded_entry initial_warming_mark fork_startup)(functions guestAst)=true /\init_spine initial_warming_mark fork_startup 14 main_body=true /\
forallb(entry_ok precompile_global after_fork_routine)(functions guestAst)=true /\keeps_key precompile_global after_fork_routine post_fork=true.
Proof. vm_compute;repeat split;reflexivity. Qed.


Import Qz45f.
End Qz5d1.

Module Qz5d2.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzf Qzd Qz1d0 Qz1dd Qz248 Qz30f Qz310 Qz312 Qz2c4 Qz33e Qz15 Qz1e2 Qza1.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qz33f Qz340 Qz1dd Qzb.
Import Qz341 Qz342 Qz2e4 Qz1d5 Qz1d1.
Import Qz34d Qz34f Qz1d4 Qz1db.
Import Qz350 Qz351.
Import Qz8e Qz12c Qz352 Qzb0 Qzb4 Qz353 Qzaf Qz9b Qzd7 Qza1 Qz355 Qz4b0 Qzc4 Qz96 Qzd5 Qz1e Qz2e2 Qz348 Qz1d6.
Import Parameters.
Import lemmas.
Import Qz4b1 Qzd9 Qz128.
Import Qz9d Qz4b2 Qz4b6 Qz9c Qzc0 Qz4b5 Qz3c4 Qz3d0 Qz3cf.
Import Qz4b7.
Import Qz4b8.
Import Qz506 Qz1ee Qz3d4 Qz1d9 Qz311 Qz2c1 Qz382 Qz432 Qz258 Qz383 Qzed.
Import Qz99 Qz507 Qz3bb Qz1f2 Qzc1 Qzc8 Qzd2.
Import Qz24e Qz2e3 Qz1f0 Qz209 Qz508 Qz1f4 Qz3cd Qz50a Qz509.
Import Qz50b Qz50c Qz353 Qz255 Qz256 Qz50d Qz34a Qz423 Qz34d.
Import Qz50e Qz1e3.
Import Qz50f.
Import Qz197 Qzc7 Qz19f Qz51e Qz5bf Qz5c2 Qz5c6 Qz5b4 Qz525 Qz5be Qz5c7 Qz5c0 Qz1c0 Qz1a0 Qz51c Qz51f Qz524 Qz1bd.
Import alignment.
Import Qz5cb Qz257 Qz2da Qz55b Qz1b3 Qzc.
Local Opaque guest_table guestAst evaluate.
Import Qze Qz171 Qz5cc Qz5d1 Qz428 Qz432 Qz383 ProtectedGlobal Qz382 Qz51c.
Definition fork_code:=function_body guestFn_fork_init.
Definition fork_prefix:=fst(split_sequence 2 fork_code).
Definition array_install:=Call(Some(Some(Global,precompile_global),None))(strlit "alloc")[Panop Mul[Const(n2w 18);Const(n2w 20)]]:prog 64.
Definition fork_suffix:=snd(split_sequence 3 fork_code).
Definition fork_floor_env:=fold_left add_arena_routine (map strlit ["bswap64";"st_be32";"st_be64";"addr_from_words"]) fill_credit_table.
Lemma fork_floor_sound {F} low:@credit_env(allocated_through low) F fork_floor_env.
Proof. exact(fold_property add_arena_routine (@credit_env(allocated_through low) F)
(@extend_credit_env(allocated_through low)(unrelated_heap_floor low)F) _ _ (helper_heap_floor low)). Qed.
Example fork_effects:arena_check fork_floor_env fork_prefix=true /\arena_check fork_floor_env fork_suffix=true /\keeps_key precompile_global after_fork_routine fork_suffix=true /\falls_through fork_prefix=true /\snd(split_sequence 2 fork_code)=Seq array_install fork_suffix.
Proof. vm_compute;repeat split;reflexivity. Qed.
Definition precompiles_allocated {F}(s:state 64 F):=exists base,FLOOKUP(globals s)precompile_global=Some(ValWord base) /\allocated_through(w2n base+360)(globals s).
Theorem fork_allocates_precompiles {F}(s t:state 64 F) ret:mapped s ->allocated_through 0(globals s) ->
evaluate(fork_code,s)=(Some(panSem.Return ret),t) ->precompiles_allocated t.
Proof.
intros M Floor Run;rewrite(split_sequence_evaluate 2 fork_code s) in Run;change(evaluate(Seq fork_prefix(snd(split_sequence 2 fork_code)),s)=(Some(panSem.Return ret),t)) in Run.
destruct fork_effects as(P & Suf & Safe & Flow & Shape);rewrite Shape in Run.
destruct(returning_sequence _ _ _ _ _ Flow Run) as(u & Before & Rest).
destruct(returning_sequence array_install fork_suffix u t ret eq_refl Rest) as(v & Alloc & Tail).
destruct(credit_check_sound _ (unrelated_heap_floor 0) _ (fork_floor_sound 0) _ P s u None M Floor Before Logic.I) as(base & Hp & _ & Limit).
assert(Mu:mapped u) by exact(mapped_preserved _ _ _ _ Before M).
assert(A:evaluate(allocate_global_bytes precompile_global 360,u)=(None,v)).
{ rewrite evaluate_eqn in Alloc|-*;exact Alloc. }
destruct(allocate_global_layout u v precompile_global 360 base (proj1 Mu) Hp Limit ltac:(reflexivity) A) as(Room & End & _ & G).
assert(Ptr:FLOOKUP(globals v)precompile_global=Some(ValWord base)) by(rewrite G,FLOOKUP_UPDATE;reflexivity).
assert(FloorV:allocated_through(w2n base+360)(globals v)).
{ exists(heap_next base(n2w 360));split;[rewrite G,!FLOOKUP_UPDATE;reflexivity|auto]. }
assert(Mv:mapped v) by exact(mapped_preserved _ _ _ _ Alloc Mu).
exists base;split;[rewrite(run_keeps_key _ _ (proj1(proj2(proj2 fork_site_checked)))(fork_suffix,v) (proj1 Mv) Safe _ _ Tail);exact Ptr|].
exact(credit_check_sound _ (unrelated_heap_floor _) _ (fork_floor_sound _) _ Suf v t _ Mv FloorV Tail Logic.I).
Qed.
End Qz5d2.

Module Qz5d3.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzf Qzd Qz1d0 Qz1dd Qz248 Qz30f Qz310 Qz312 Qz2c4 Qz33e Qz15 Qz1e2 Qza1.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qz33f Qz340 Qz1dd Qzb.
Import Qz341 Qz342 Qz2e4 Qz1d5 Qz1d1.
Import Qz34d Qz34f Qz1d4 Qz1db.
Import Qz350 Qz351.
Import Qz8e Qz12c Qz352 Qzb0 Qzb4 Qz353 Qzaf Qz9b Qzd7 Qza1 Qz355 Qz4b0 Qzc4 Qz96 Qzd5 Qz1e Qz2e2 Qz348 Qz1d6.
Import Parameters.
Import lemmas.
Import Qz4b1 Qzd9 Qz128.
Import Qz9d Qz4b2 Qz4b6 Qz9c Qzc0 Qz4b5 Qz3c4 Qz3d0 Qz3cf.
Import Qz4b7.
Import Qz4b8.
Import Qz506 Qz1ee Qz3d4 Qz1d9 Qz311 Qz2c1 Qz382 Qz432 Qz258 Qz383 Qzed.
Import Qz99 Qz507 Qz3bb Qz1f2 Qzc1 Qzc8 Qzd2.
Import Qz24e Qz2e3 Qz1f0 Qz209 Qz508 Qz1f4 Qz3cd Qz50a Qz509.
Import Qz50b Qz50c Qz353 Qz255 Qz256 Qz50d Qz34a Qz423 Qz34d.
Import Qz50e Qz1e3.
Import Qz50f.
Import Qz197 Qzc7 Qz19f Qz51e Qz5bf Qz5c2 Qz5c6 Qz5b4 Qz525 Qz5be Qz5c7 Qz5c0 Qz1c0 Qz1a0 Qz51c Qz51f Qz524 Qz1bd.
Import alignment.
Import Qz5cb Qz257 Qz2da Qz55b Qz1b3 Qzc.
Local Opaque guest_table guestAst evaluate.
Import Qze Qz171 Qz5cc Qz5d1 Qz428 Qz432 Qz383 ProtectedGlobal Qz382 Qz51c.
Import Qz5d2 Qz45c Qz45b Qz12.
Definition before_fork_calls:=fst(split_sequence 12 following_initializers).
Definition fork_call:prog 64:=Call(Some(None,None))(strlit "fork_init")[].
Example fork_call_position:snd(split_sequence 12 following_initializers)=Seq fork_call panLang.Skip /\arena_check checkpoint_env before_fork_calls=true.
Proof. split;vm_compute;reflexivity. Qed.
Theorem startup_allocates_precompiles {F}(s t:state 64 F):mapped s ->base_addr s=n2w sourceBase ->evaluate(startup_prefix,s)=(None,t) ->precompiles_allocated t.
Proof.
intros M Base Run;change(evaluate(Seq first_initializer following_initializers,s)=(None,t)) in Run.
rewrite evaluate_eqn in Run;cbn [evaluate_body] in Run;rewrite fix_clock_evaluate in Run;destruct(evaluate(first_initializer,s)) as[[stop|]u] eqn:First in Run;[discriminate|].
pose proof(first_initializer_arenas s u M Base First) as Init;pose proof(mapped_preserved _ _ _ _ First M) as Mu.
rewrite(split_sequence_evaluate 12 following_initializers u) in Run;change(evaluate(Seq before_fork_calls(Seq fork_call panLang.Skip),u)=(None,t)) in Run.
rewrite evaluate_eqn in Run;cbn [evaluate_body] in Run;rewrite fix_clock_evaluate in Run;destruct(evaluate(before_fork_calls,u)) as[[stop|]v] eqn:Initializers in Run;[discriminate|].
destruct(arena_check_sound checkpoint_env checkpoint_env_sound _ (proj2 fork_call_position) u v None Mu Init Initializers Logic.I) as(hp & fp & sp & Ptr & Ord).
pose proof(mapped_preserved _ _ _ _ Initializers Mu) as Mv.
rewrite evaluate_eqn in Run;cbn [evaluate_body] in Run;rewrite fix_clock_evaluate in Run;destruct(evaluate(fork_call,v)) as[[stop|]z] eqn:Fork in Run;[discriminate|].
rewrite evaluate_eqn in Run;injection Run as <-.
destruct(ordinary_call_exit _ _ _ _ _ Fork Logic.I) as(vs & p & ls & rt & ret & mid & A & L & Body & _ & ->).
assert(Fn:FLOOKUP guest_table(strlit "fork_init")=Some([], (fork_code,One))) by(vm_compute;reflexivity).
pose proof(mapped_body v _ _ _ _ _ _ _ _ (proj1 Mv) Fn L) as ->.
change(precompiles_allocated mid);apply(fork_allocates_precompiles (set_locals ls(dec_clock v)) mid ret Mv);[|exact Body].
exists hp;split;[exact(proj1 Ptr)|change(0<=w2n hp<=scratchStart);unfold ordered_arenas in Ord;lia].
Qed.
End Qz5d3.

Module Qz5d4.
Import Base Classical.
Import words.
Import list.
Import extra.
Import finite_map alist.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzf Qz1d0 Qz255 Qz1dd Qz256 ProtectedGlobal.
Import string.
Open Scope N_scope.


Import Qz257 Qz309.
Import Qz30a Qz30b Qz30f Qz463 Qz30c.
Section Property.
Variable property:option(panSem.v 64)->Prop.
Definition pointer_property {F}(s:state 64 F):=property(FLOOKUP(globals s)(strlit "heap_ptr")).
Definition pointer_post {F} lower (p:prog 64)(s:state 64 F):=forall r t,evaluate(p,s)=(r,t) ->
heap_resumes r ->lower<=clock t ->pointer_property s ->pointer_property t.
Definition pointer_children {F} lower p (s:state 64 F):=forall q u,child_run p s q u ->pointer_post lower q u.
Lemma same_pointer_property {F} (s t:state 64 F):FLOOKUP(globals t)(strlit "heap_ptr")=FLOOKUP(globals s)(strlit "heap_ptr") ->
pointer_property s ->pointer_property t.
Proof. unfold pointer_property;intros ->;trivial. Qed.
Lemma pointer_destination {F} kind k v (s:state 64 F):destination_ok(strlit "heap_ptr")(Some(kind,k))=true ->
pointer_property s ->pointer_property(set_kvar kind k v s).
Proof.
destruct kind;[exact(fun _ H=>H)|];cbn [destination_ok];intro Ne;apply bool_decide_spec in Ne.
apply same_pointer_property;cbn [set_kvar set_global set_globals globals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence.
Qed.
Local Opaque evaluate guest_table pointer_property.
Theorem pointer_call_post {F} lower kind f args (s:state 64 F):
writes_other_heap(Call kind f args)=true ->pointer_children lower (Call kind f args)s ->
pointer_post lower (Call kind f args)s.
Proof.
intros Q Children r t E Ok Lower Range;rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
destruct(OPT_MMAP _ _) as [vs|] eqn:A;[|injection E as <- <-;contradiction].
destruct(lookup_code _ _ _) as [[b [ls sh]]|] eqn:L;[|injection E as <- <-;contradiction].
destruct(clock s=?0) eqn:C;[injection E as <- <-;contradiction|apply N.eqb_neq in C];rewrite fix_clock_evaluate in E.
assert(Entry:entry_call s f args b ls sh) by(exists vs;auto).
destruct(evaluate(b,_)) as [o u] eqn:Body.
pose proof(Children _ _ (called_run kind _ _ _ _ _ _ Entry) o u Body) as Child.
destruct o as [[| | | |v|tag ex|event]|];try solve[injection E as <- <-;contradiction].
- destruct(negb _) in E;[injection E as <- <-;contradiction|].
destruct kind as [[[[k key]|] h]|];try solve[injection E as <- <-;exact(Child I Lower Range)].
destruct(is_valid_value _ _ _ _) in E;injection E as <- <-;[|contradiction].
apply pointer_destination;[unfold writes_other_heap in Q;change((true && (destination_ok (strlit "heap_ptr")(Some(k,key)) && match h with Some(_,(_,b0))=>writes_other_heap b0|None=>true end))%bool=true) in Q;apply andb_true_iff in Q as [_ Rest];apply andb_true_iff in Rest;tauto|].
destruct k;exact(Child I Lower Range).
- destruct kind as [[dst [[label [binding handler]]|]]|];try solve[injection E as <- <-;exact(Child I Lower Range)].
destruct(bool_decide(tag=label)) eqn:Tag;[apply bool_decide_spec in Tag;subst label|injection E as <- <-;exact(Child I Lower Range)].
destruct(FLOOKUP(eshapes s)tag) as [shape|] eqn:Sh;[|injection E as <- <-;contradiction].
destruct(_ && _)%bool eqn:H in E;[|injection E as <- <-;contradiction].
apply andb_true_iff in H as [T V];apply bool_decide_spec in T.
refine(Children _ _ (handler_run _ _ _ _ _ _ _ _ _ _ _ _ _ Entry Body Sh T V) _ _ E Ok Lower _).
apply(Child I);[|exact Range];pose proof(evaluate_clock _ _ _ _ E) as Bound;change(clock t<=clock u) in Bound;lia.
Qed.
Theorem pointer_binding_post {F} lower key shape f args q (s:state 64 F):
pointer_children lower (DecCall key shape f args q)s ->pointer_post lower (DecCall key shape f args q)s.
Proof.
intros Children r t E Ok Lower Range;rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
destruct(OPT_MMAP _ _) as [vs|] eqn:A;[|injection E as <- <-;contradiction].
destruct(lookup_code _ _ _) as [[b [ls sh]]|] eqn:L;[|injection E as <- <-;contradiction].
destruct(clock s=?0) eqn:C;[injection E as <- <-;contradiction|apply N.eqb_neq in C];rewrite fix_clock_evaluate in E.
assert(Entry:entry_call s f args b ls sh) by(exists vs;auto).
destruct(evaluate(b,_)) as [o u] eqn:Body.
pose proof(Children _ _ (bound_run key shape _ _ q _ _ _ _ Entry) o u Body) as Child.
destruct o as [[| | | |v|tag ex|event]|];try solve[injection E as <- <-;contradiction|injection E as <- <-;exact(Child I Lower Range)].
destruct(_ && _)%bool eqn:H;[|injection E as <- <-;contradiction].
apply andb_true_iff in H as [S T];apply bool_decide_spec in S,T.
destruct(evaluate(q,_)) as [res z] eqn:Tail;injection E as <- <-.
refine(Children _ _ (continuation_run _ _ _ _ _ _ _ _ _ _ _ Entry Body S T) _ _ Tail Ok Lower _).
apply(Child I);[|exact Range];pose proof(evaluate_clock _ _ _ _ Tail) as Bound;change(clock z<=clock u) in Bound.
change(lower<=clock z) in Lower;lia.
Qed.
Local Opaque guest_table evaluate.
Lemma elementary_pointer_post {F} lower p (s:state 64 F):
code s=guest_table ->keeps_key(strlit "heap_ptr")(fun _=>false)p=true ->pointer_post lower p s.
Proof. intros C Q r t E _ _;apply same_pointer_property;exact(run_keeps_key _ _ (no_callees_checked _) (p,s) C Q _ _ E). Qed.
Theorem pointer_step_post {F} lower p (s:state 64 F):
code s=guest_table ->writes_other_heap p=true ->pointer_children lower p s ->pointer_post lower p s.
Proof.
intros C Q Children;destruct p;try solve[apply elementary_pointer_post;[exact C|exact Q]|apply pointer_call_post;assumption|apply pointer_binding_post;exact Children].
all:intros r t E Ok Low Range;rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite ?fix_clock_evaluate in E.
- destruct(eval s e) as [val|] eqn:V;[|injection E as <- <-;contradiction].
destruct(bool_decide _) eqn:Sh;[apply bool_decide_spec in Sh|injection E as <- <-;contradiction].
destruct(evaluate(p,_)) as [res u] eqn:B;injection E as <- <-.
exact(Children _ _ (dec_run _ _ _ _ _ _ V Sh) _ _ B Ok Low Range).
- destruct(evaluate(p1,s)) as [[x|] u] eqn:B.
+ injection E as <- <-;exact(Children _ _ (seq_left_run p1 p2 s) _ _ B Ok Low Range).
+ refine(Children _ _ (seq_right_run _ _ _ _ B) _ _ E Ok Low _).
pose proof(evaluate_clock _ _ _ _ E);exact(Children _ _ (seq_left_run p1 p2 s) _ _ B I ltac:(lia) Range).
- destruct(eval s e) as [[[w]| | ]|] eqn:G;try solve[injection E as <- <-;contradiction].
pose proof(branch_run _ p1 p2 _ _ G) as Edge;destruct(negb _);exact(Children _ _ Edge _ _ E Ok Low Range).
- destruct(eval s e) as [[[w]| | ]|] eqn:G;try solve[injection E as <- <-;contradiction].
destruct(negb _) eqn:Z;[|injection E as <- <-;exact Range];apply Bool.negb_true_iff in Z.
assert(Nz:w<>n2w 0) by (intro Eq;apply (proj2(bool_decide_spec _)) in Eq;congruence).
destruct(clock s=?0) eqn:K;[injection E as <- <-;contradiction|apply N.eqb_neq in K].
destruct(evaluate(p,dec_clock s)) as [exit u] eqn:B;pose proof(Children _ _ (while_body_run _ _ _ _ G Nz K) exit u B) as Body.
destruct exit as [[| | | |v|tag ex|event]|];try solve[injection E as <- <-;contradiction|injection E as <- <-;exact(Body I Low Range)].
all: refine(Children _ _ (while_next_run _ _ _ _ _ _ G Nz K B ltac:(auto)) _ _ E Ok Low _);
pose proof(evaluate_clock _ _ _ _ E);apply Body;[exact I|lia|exact Range].
Qed.

End Property.
End Qz5d4.

Module Qz5d5.
Import Base Classical.
Import words.
Import list.
Import extra.
Import finite_map alist.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzf Qz1d0 Qz255 Qz1dd Qz256 ProtectedGlobal.
Import string.
Open Scope N_scope.


Import Qz257 Qz309.
Import Parameters.
Import Qz30a Qz30b Qz30c Qz30d Qz30e.
Import Qz30f Qz306 Qz307 Qz308 Qz248.
Definition heap_observer (p:prog 64):=match p with
|DecCall k _ f _ _=>bool_decide(f=strlit "heap_mark") || bool_decide(f=strlit "heap_release") ||
(bool_decide(k=strlit "mark") &&bool_decide(f=strlit "scratch_mark")) ||
(bool_decide(k=strlit "is_empty") &&bool_decide(f=strlit "memeq"))
|Call _ f _=>bool_decide(f=strlit "heap_release")
|_=>false end.
Definition writer_family f:=existsb(fun x=>bool_decide(f=x))(strlit "trap_with"::heap_writers).
Example observer_table:forallb(excluded_entry heap_observer writer_family)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma writer_allowed f:List.In f heap_writers ->writer_family f=true.
Proof. intro In;unfold writer_family;apply existsb_exists;exists f;split;[right;exact In|apply bool_decide_spec;reflexivity]. Qed.
Local Opaque evaluate guest_table.
Import Qz5d4.
Section ReachProperty.
Context {F:Type}(root:prog 64)(start:state 64 F)(lower:N)(property:option(panSem.v 64)->Prop).
Hypothesis Code:code start=guest_table.
Hypothesis ApplyWriter:forall p s q u,reached root start p s ->enters_heap_writer p s q u ->pointer_post property lower q u.
Theorem pointer_run_post x:reached root start (fst x)(snd x) ->writes_other_heap(fst x)=true ->pointer_post property lower(fst x)(snd x).
Proof.
induction x as [[p s] IH] using(well_founded_induction eval_lt_wf);cbn [fst snd].
intros Site Normal;pose proof(path_code _ _ Code _ _ Site) as CurrentCode;apply(pointer_step_post property lower p s CurrentCode Normal).
intros q u Edge;destruct(heap_child_class p s q u Edge CurrentCode Normal) as [Safe|W].
- exact(IH(q,u)(child_decreases _ _ _ _ Edge)(reached_child _ _ _ _ _ _ Site Edge) Safe).
- exact(ApplyWriter _ _ _ _ Site W).
Qed.
Let Valid p (s:state 64 F):=writes_other_heap p=true /\(lower<=clock s ->pointer_property property s).
Variable observer:prog 64->bool.
Hypothesis Table:forallb(excluded_entry observer writer_family)(functions guestAst)=true.
Let Closed p:=excludes_site observer writer_family p=true.
Lemma pointer_earlier_post p s q u:reached root start p s ->writes_other_heap p=true ->child_run p s q u ->
pointer_post property lower q u.
Proof.
intros Site Pure Edge;destruct(heap_child_class p s q u Edge (path_code _ _ Code _ _ Site) Pure) as [Safe|Writer].
- exact(pointer_run_post (q,u) (reached_child _ _ _ _ _ _ Site Edge) Safe).
- exact(ApplyWriter p s q u Site Writer).
Qed.
Lemma pointer_child p s q u:reached root start p s ->Valid p s ->child_run p s q u ->
(lower<=clock u ->pointer_property property u).
Proof.
intros Site (Safe & Range) Edge Low;specialize(Range (N.le_trans _ _ _ Low (child_clock_bound _ _ _ _ Edge))).
destruct Edge;try exact Range.
- exact(pointer_earlier_post _ _ _ _ Site Safe (seq_left_run _ _ _) _ _ H I Low Range).
- exact(pointer_earlier_post _ _ _ _ Site Safe (while_body_run _ _ _ _ H H0 H1) _ _ H2 ltac:(destruct H3 as [->| ->];exact I) Low Range).
- exact(pointer_earlier_post _ _ _ _ Site Safe (called_run _ _ _ _ _ _ _ H) _ _ H0 I Low Range).
- exact(pointer_earlier_post _ _ _ _ Site Safe (bound_run _ _ _ _ _ _ _ _ _ H) _ _ H0 I Low Range).
Qed.
Theorem reached_pointer_property:pointer_property property start ->writes_other_heap root=true ->
forall p s,reached root start p s ->observer p=true ->lower<=clock s ->pointer_property property s.
Proof.
intros Init Pure p s Path Mark Low.
assert(Track:Valid p s \/Closed p).
{ clear Mark Low;induction Path.
- left;split;auto.
- pose proof(path_code _ _ Code _ _ Path) as C.
destruct IHPath as [[Safe Range]|Disjoint].
+ destruct(heap_child_class _ _ _ _ H C Safe) as [Child|Writer].
* left;split;[exact Child|exact(pointer_child _ _ _ _ Path (conj Safe Range) H)].
* right;destruct Writer as (f & args & ls & sh & W & _ & Enter & _).
exact(excluded_body observer writer_family Table _ _ _ _ _ _ C Enter (writer_allowed f W)).
+ right;exact(exclusion_step observer writer_family Table _ _ _ _ C H Disjoint). }
destruct Track as [[_ V]|X];[exact(V Low)|].
pose proof(excluded_reach observer writer_family Table p s p s (path_code _ _ Code _ _ Path) X (reached_root _ _));congruence.
Qed.
End ReachProperty.
End Qz5d5.

Module Qz5d6.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import Qzf Qzd Qzb Qzaf.
Open Scope N_scope.

Import Qz1ee Qz9b Qz259 Qz2e9 Qz308 Qz307 Qz306 Qz1d0.
Local Opaque evaluate guest_table.
Import Qz309 Qz5d4 Qz30d Qz30a Qz432.
Definition above_floor low (value:option(panSem.v 64)):=exists hp,value=Some(ValWord hp) /\low<=w2n hp<=w2n heap_limit.
Lemma release_above_floor {F} low (s t:state 64 F) w v:has_word s(strlit "m")w ->
low<=w2n w<=w2n heap_limit ->evaluate(function_body guestFn_heap_release,s)=(Some(panSem.Return v),t) ->pointer_property(above_floor low) t.
Proof.
intros W B R;unfold function_body in R;cbn [guestFn_heap_release body] in R.
rewrite evaluate_eqn in R;cbn [evaluate_body] in R;rewrite fix_clock_evaluate in R.
rewrite (evaluate_eqn (Assign _ _ _)) in R;cbn [evaluate_body eval lookup_kvar] in R;unfold has_word in W;rewrite W in R.
destruct(is_valid_value _ _ _ _) in R;[|discriminate R];rewrite evaluate_eqn in R;cbn [evaluate_body eval] in R.
destruct(_<=?_) in R;[injection R as _ <-|discriminate R].
exists w;split;[cbn [globals empty_locals set_locals set_kvar set_global set_globals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence|exact B].
Qed.
Lemma exception_above_floor {F} low (s t:state 64 F) f ps p rt tag v:
List.In f heap_writers ->FLOOKUP guest_table f=Some(ps,(p,rt)) ->code s=guest_table ->pointer_property(above_floor low) s ->
evaluate(p,s)=(Some(Exception tag v),t) ->pointer_property(above_floor low) t.
Proof.
intros In Decl C (hp & Ptr & Range) E;pose proof writer_exceptions_checked as T.
assert(Member:List.In f arena_functions) by(cbv [heap_writers arena_functions List.map List.In] in *;tauto).
apply forallb_forall with(x:=f) in T;[|exact Member];unfold exception_fields in T;rewrite Decl in T.
apply forallb_forall with(x:=strlit "heap_ptr") in T;[|left;reflexivity].
exists hp;split;[rewrite(before_exception_sound _ _ _ T s t tag v C E);exact Ptr|exact Range].
Qed.
Lemma writer_above_floor {F} low lower f args b ls sh (s:state 64 F):
List.In f heap_writers ->f<>strlit "mem_init" ->lookup_code guest_table f args=Some(b,(ls,sh)) ->code s=guest_table ->
(lower<=clock s ->f=strlit "heap_release" ->forall w,FLOOKUP ls(strlit "m")=Some(ValWord w) ->low<=w2n w<=w2n heap_limit) ->
pointer_post(above_floor low) lower b(set_locals ls s).
Proof.
intros In Init Lookup C Marks r t E Ok Threshold Range;pose proof Lookup as L;unfold lookup_code in L.
destruct(FLOOKUP guest_table f) as [[ps [body rt]]|] eqn:D;[|discriminate].
destruct(_ && _)%bool in L;[injection L as <- _ _|discriminate].
pose proof(writer_exit_sound body false (writer_exits f ps body rt In D) _ _ _ E) as Exits.
destruct r as [[| | | |v|tag val|ev]|];try contradiction;try discriminate Exits.
- cbn [heap_writers List.map List.In] in In;destruct In as [<-|[<-|[<-|[]]]];[contradiction| |].
+ assert(A:FLOOKUP guest_table(strlit "alloc")=Some([(strlit "n",One)],(function_body guestFn_alloc,One))) by(vm_compute;reflexivity).
destruct(unary_entry_value _ _ _ _ _ _ _ _ A Lookup) as (n & _ & Arg & ->).
destruct(heap_alloc_return (set_locals ls s) t n v C Arg E) as (hp & P & Room & Fit & _ & _ & G).
destruct Range as (w & Ptr & Below & Upper);rewrite P in Ptr;injection Ptr as ->.
exists(heap_next w n);split;[rewrite G,FLOOKUP_UPDATE;reflexivity|specialize(Room Upper);lia].
+ destruct(unary_entry_value _ _ _ _ _ _ _ _ heap_release_entry Lookup) as (w & _ & W & ->).
refine(release_above_floor low (set_locals ls s) t w v W (Marks _ eq_refl w W) E).
pose proof(evaluate_clock _ _ _ _ E) as Bound;change(clock t<=clock s) in Bound;lia.
- exact(exception_above_floor low (set_locals ls s)t f ps body rt tag val In D C Range E).
Qed.
End Qz5d6.

Module Qz5d7.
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
Import Qz1ee Qz306 Qz307 Qz15.
Import Qz308 Qz309 Qz256.
Import Qz30c Qz5d6 Qz5d4 Qz5d5 Qz30d Qz30f Qz463 Qz248 Qzaf.
Import Parameters.
Import Qz30a Qz2e9 Qz9b.
Section Floor.
Context {F:Type} (root:prog 64) (start:state 64 F) (low:N).
Definition saved_floor_from lower:=forall p s args b ls sh w,
reached root start p s ->heap_release_call p args ->lower<=clock s ->
Qz1d0.entry_call s(strlit "heap_release")args b ls sh ->
has_word(set_locals ls(dec_clock s))(strlit "m")w ->low<=w2n w<=w2n heap_limit.
Definition captured_floor_from lower:=forall k sh tail s,
reached root start(DecCall k sh(strlit "heap_mark")[] tail)s ->lower<=clock s ->pointer_property(above_floor low)s.
Lemma saved_floor_follows_capture lower:code start=guest_table ->check_marks [] root=true ->
captured_floor_from(lower+1) ->saved_floor_from lower.
Proof.
intros C Check Capt p s args b ls sh w Path Release Le Entry Word.
assert(Old:captured_before root start(clock s)(ValWord w)).
{ destruct p;cbn [heap_release_call] in Release;try contradiction;destruct Release as [-> ->].
- eapply reached_release_argument;eassumption.
- eapply reached_bound_release_argument;eassumption. }
destruct Old as(st & k & mark_shape & tail & Earlier & Before & Ptr).
destruct(Capt _ _ _ _ Earlier ltac:(lia)) as(hp & P & Bounds).
rewrite P in Ptr;injection Ptr as ->;exact Bounds.
Qed.
Theorem all_saved_floors:
code start=guest_table ->check_marks [] root=true ->
(forall lower,saved_floor_from lower ->captured_floor_from lower) ->
saved_floor_from 0.
Proof.
intros C Check Propagate.
assert(R:forall fuel lower,clock start<lower+fuel ->saved_floor_from lower).
{ induction fuel as [fuel IH] using (well_founded_induction N.lt_wf_0).
intros lower Bound;destruct(N.eq_dec fuel 0) as [->|Pos].
- intros p s args b ls sh w Site Rel Le;pose proof(path_clock_bound _ _ _ _ Site);lia.
- apply(saved_floor_follows_capture lower C Check);apply Propagate.
apply(IH (fuel-1) ltac:(lia) (lower+1));lia. }
apply(R (clock start+1) 0);lia.
Qed.
Hypothesis Code:code start=guest_table.
Hypothesis NoInit:forall p s args,reached root start p s ->calls_here p(strlit "mem_init")args ->False.
Lemma reachable_floor_writer lower (Saved:saved_floor_from lower) p s q u:
reached root start p s ->enters_heap_writer p s q u ->pointer_post(above_floor low) lower q u.
Proof.
intros Site (f & args & ls & sh & In & Here & (vs & Args & L & Clock) & ->).
pose proof(path_code _ _ Code _ _ Site) as C;pose proof L as Lookup;rewrite C in Lookup.
refine(writer_above_floor low lower f vs q ls sh (dec_clock s) In _ Lookup C _).
- intros ->;exact(NoInit p s args Site Here).
- intros Low -> w M;refine(Saved p s args q ls sh w Site _ _ _ M).
+ destruct p;exact Here.
+ change(lower<=clock s-1) in Low;lia.
+ exists vs;auto.
Qed.
Theorem runtime_heap_floor observer:
forallb(excluded_entry observer writer_family)(functions guestAst)=true ->
check_marks [] root=true ->writes_other_heap root=true ->pointer_property(above_floor low)start ->
forall p s,reached root start p s ->observer p=true ->pointer_property(above_floor low)s.
Proof.
intros Table Marks Pure Init.
assert(Saved:saved_floor_from 0).
{ apply(all_saved_floors Code Marks);intros lower Old k sh tail s Site Bound.
exact(reached_pointer_property root start lower (above_floor low) Code (reachable_floor_writer lower Old)
heap_observer observer_table Init Pure _ _ Site ltac:(reflexivity) Bound). }
intros p s Site Mark;exact(reached_pointer_property root start 0 (above_floor low) Code
(reachable_floor_writer 0 Saved) observer Table Init Pure p s Site Mark (N.le_0_l _)).
Qed.
End Floor.
End Qz5d7.

Module Qz5d8.
Import Base Classical.
Import words.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzf Qzd Qz1d0 Qz1dd Qz30f Qz248 Qz30c Qz306 Qz307 Qz308 Qz30a Qz30b Qz5d5 Qz5d7 Qz5d4 Qz5d6 Qz309 Qz350 Qz5d1 Qz14 Qz5cb Qz257.
Import string.
Open Scope N_scope.
Definition output_body:=match post_fork with DecCall _ _ _ _ b=>b|_=>panLang.Skip end.
Definition address_mark(p:prog 64):=match p with DecCall k _ f _ _=>bool_decide(k=strlit "aa") &&bool_decide(f=strlit "htab_new")|_=>false end.
Definition mem_init_mark:=invokes_name(strlit "mem_init").
Example output_floor_checks:
post_fork=DecCall(strlit "out")One(strlit "alloc")[Const(n2w 256)]output_body /\
forallb(excluded_entry mem_init_mark after_fork_routine)(functions guestAst)=true /\
excludes_site mem_init_mark after_fork_routine output_body=true /\
check_marks [] output_body=true /\writes_other_heap output_body=true /\
forallb(excluded_entry address_mark writer_family)(functions guestAst)=true /\
forallb(excluded_entry address_mark fork_startup)(functions guestAst)=true /\
init_spine address_mark fork_startup 14 Qze.main_body=true /\
address_mark bind_addresses=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem address_constructor_floor {F} low (u s:state 64 F):
code u=guest_table ->pointer_property(above_floor low)u ->
reached output_body u bind_addresses s ->pointer_property(above_floor low)s.
Proof.
destruct output_floor_checks as(_ & Closed & Ex & Marks & Pure & Table & _ & _ & Site).
intros C Init Path;refine(runtime_heap_floor output_body u low C _ address_mark Table Marks Pure Init _ _ Path Site).
intros p st args At Here;pose proof(excluded_reach _ _ Closed _ _ _ _ C Ex At) as Absent.
destruct p;cbn [calls_here] in Here;try contradiction;destruct Here as[-> _];discriminate Absent.
Qed.
End Qz5d8.

Module Qz5d9.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzf Qzd Qz1d0 Qz1dd Qz248 Qz30f Qz310 Qz312 Qz2c4 Qz33e Qz15 Qz1e2 Qza1.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qz33f Qz340 Qz1dd Qzb.
Import Qz341 Qz342 Qz2e4 Qz1d5 Qz1d1.
Import Qz34d Qz34f Qz1d4 Qz1db.
Import Qz350 Qz351.
Import Qz8e Qz12c Qz352 Qzb0 Qzb4 Qz353 Qzaf Qz9b Qzd7 Qza1 Qz355 Qz4b0 Qzc4 Qz96 Qzd5 Qz1e Qz2e2 Qz348 Qz1d6.
Import Parameters.
Import lemmas.
Import Qz4b1 Qzd9 Qz128.
Import Qz9d Qz4b2 Qz4b6 Qz9c Qzc0 Qz4b5 Qz3c4 Qz3d0 Qz3cf.
Import Qz4b7.
Import Qz4b8.
Import Qz506 Qz1ee Qz3d4 Qz1d9 Qz311 Qz2c1 Qz382 Qz432 Qz258 Qz383 Qzed.
Import Qz99 Qz507 Qz3bb Qz1f2 Qzc1 Qzc8 Qzd2.
Import Qz24e Qz2e3 Qz1f0 Qz209 Qz508 Qz1f4 Qz3cd Qz50a Qz509.
Import Qz50b Qz50c Qz353 Qz255 Qz256 Qz50d Qz34a Qz423 Qz34d.
Import Qz50e Qz1e3.
Import Qz50f.
Import Qz197 Qzc7 Qz19f Qz51e Qz5bf Qz5c2 Qz5c6 Qz5b4 Qz525 Qz5be Qz5c7 Qz5c0 Qz1c0 Qz1a0 Qz51c Qz51f Qz524 Qz1bd.
Import alignment.
Import Qz5cb Qz257 Qz2da Qz55b Qz1b3 Qzc.
Local Opaque guest_table guestAst evaluate.
Import Qze Qz171 Qz5cc Qz5d1 Qz428 Qz432 Qz383 ProtectedGlobal Qz382.
Import Qz5d2 Qz45c Qz45b Qz12.
Import Qz5d3 Qz5d8 Qz5d7 Qz5d6 Qz5d4 Qz5d5 Qz463 Qz309 Qz248 Qz45f.
Import Qz2e9 Qz51c Qz2ef Qz459.
Local Opaque post_fork output_body bind_addresses.
Lemma output_growth {F}(s t:state 64 F) body ls rt ret low:
code s=guest_table ->allocated_through low(globals s) ->
Qz1d0.entry_call s(strlit "alloc")[Const(n2w 256)] body ls rt ->
evaluate(body,set_locals ls(dec_clock s))=(Some(panSem.Return ret),t) ->
allocated_through(low+256)(globals t).
Proof.
intros C (hp & P & L & H) (vs & Args & Lookup & _) E;cbn [extra.OPT_MMAP eval] in Args;injection Args as <-.
rewrite C in Lookup;destruct(unary_entry_value _ _ _ _ _ _ _ _ alloc_lookup_fields Lookup) as(n & Ns & Word & ->).
injection Ns as Eq;subst n.
destruct(heap_alloc_return (set_locals ls(dec_clock s)) t _ ret C Word E) as(p & B & Room & Fit & _ & _ & G).
change(FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord p)) in B;rewrite P in B;injection B as <-.
specialize(Room H);change(w2n hp+256<=w2n(heap_next hp(n2w 256))) in Room.
eexists;split;[rewrite G,FLOOKUP_UPDATE;reflexivity|lia].
Qed.
Lemma post_fork_address_floor {F}(s t:state 64 F) low:
code s=guest_table ->allocated_through low(globals s) ->reached post_fork s bind_addresses t ->
allocated_through(low+256)(globals t).
Proof.
intros C Floor Path;destruct output_floor_checks as(Shape & _ & _ & _ & _ & Table & _ & _ & Mark).
rewrite Shape in Path;destruct(reach_first _ _ _ _ Path) as[(Bad & _)|(q & u & Edge & More)].
- assert(Off:address_mark(DecCall(strlit "out")One(strlit "alloc")[Const(n2w 256)]output_body)=false) by reflexivity;congruence.
- inversion Edge;subst.
+ lazymatch goal with E:Qz1d0.entry_call _ _ _ _ _ _ |- _=>
pose proof(excluded_body address_mark writer_family Table _ _ _ _ _ _ C E ltac:(reflexivity)) as Ex end.
pose proof(excluded_reach _ _ Table q (set_locals ls(dec_clock s)) _ _ C Ex More);congruence.
+ lazymatch goal with B:evaluate(_,_)=(Some(panSem.Return _),?z), E:Qz1d0.entry_call _ _ _ _ _ _ |- _=>
pose proof(output_growth s z _ _ _ _ low C Floor E B) as Grow;
lazymatch type of More with reached _ ?st _ _=>refine(address_constructor_floor (low+256) st t (eq_trans(evaluate_code_invariant _ _ _ _ B) C) Grow More) end end.
Qed.
Theorem main_address_allocation {F}(s t:state 64 F):
mapped s ->base_addr s=n2w sourceBase ->reached main_body s bind_addresses t ->
exists base,FLOOKUP(globals t)precompile_global=Some(ValWord base) /\allocated_through(w2n base+360+256)(globals t).
Proof.
intros M Base Visit;destruct output_floor_checks as(_ & _ & _ & _ & _ & _ & Table & Spine & Mark).
destruct(skipped_init_spine _ _ 14 main_body s bind_addresses t Table (proj1 M) Spine Mark Visit) as(u & E & Path).
destruct(startup_allocates_precompiles s u M Base E) as(base & Ptr & Floor).
pose proof(eq_trans(evaluate_code_invariant _ _ _ _ E)(proj1 M)) as C.
destruct fork_site_checked as(_ & _ & Safe & Post);exists base;split.
- rewrite(proj2(reached_keeps_key _ _ Safe _ _ _ _ C Post Path));exact Ptr.
- exact(post_fork_address_floor u t _ C Floor Path).
Qed.
Theorem source_address_allocation {F}(start t:state 64 F):mapped start ->base_addr start=n2w sourceBase ->
reached Qz15.entry_call start bind_addresses t ->
exists base,FLOOKUP(globals t)precompile_global=Some(ValWord base) /\allocated_through(w2n base+360+256)(globals t).
Proof.
intros M Base Path;pose proof(proj1 M) as C;destruct(reach_first _ _ _ _ Path) as[(Bad & _)|(b & main & Edge & More)];[discriminate Bad|].
inversion Edge;subst.
lazymatch goal with E:Qz1d0.entry_call _ _ _ _ _ _ |- _=>destruct E as(vs & Args & L & _);unfold lookup_code in L;rewrite C,entry_declaration in L;destruct(_ && _)%bool in L;[injection L as <- _ _|discriminate L] end.
exact(main_address_allocation (set_locals ls(dec_clock start)) t M Base More).
Qed.
End Qz5d9.

Module Qz5da.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzf Qzd Qz1d0 Qz1dd Qz248 Qz30f Qz310 Qz312 Qz2c4 Qz33e Qz15 Qz1e2 Qza1.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qz33f Qz340 Qz1dd Qzb.
Import Qz341 Qz342 Qz2e4 Qz1d5 Qz1d1.
Import Qz34d Qz34f Qz1d4 Qz1db.
Import Qz350 Qz351.
Import Qz8e Qz12c Qz352 Qzb0 Qzb4 Qz353 Qzaf Qz9b Qzd7 Qza1 Qz355 Qz4b0 Qzc4 Qz96 Qzd5 Qz1e Qz2e2 Qz348 Qz1d6.
Import Parameters.
Import lemmas.
Import Qz4b1 Qzd9 Qz128.
Import Qz9d Qz4b2 Qz4b6 Qz9c Qzc0 Qz4b5 Qz3c4 Qz3d0 Qz3cf.
Import Qz4b7.
Import Qz4b8.
Import Qz506 Qz1ee Qz3d4 Qz1d9 Qz311 Qz2c1 Qz382 Qz432 Qz258 Qz383 Qzed.
Import Qz99 Qz507 Qz3bb Qz1f2 Qzc1 Qzc8 Qzd2.
Import Qz24e Qz2e3 Qz1f0 Qz209 Qz508 Qz1f4 Qz3cd Qz50a Qz509.
Import Qz50b Qz50c Qz353 Qz255 Qz256 Qz50d Qz34a Qz423 Qz34d.
Import Qz50e Qz1e3.
Import Qz50f.
Import Qz197 Qzc7 Qz19f Qz51e Qz5bf Qz5c2 Qz5c6 Qz5b4 Qz525 Qz5be Qz5c7 Qz5c0 Qz1c0 Qz1a0 Qz51c Qz51f Qz524 Qz1bd.
Import alignment.
Import Qz5cb Qz257 Qz2da Qz55b Qz1b3 Qzc.
Local Opaque guest_table guestAst evaluate.
Import Qze Qz171 Qz5cc Qz5d1 Qz428 Qz432 Qz383 ProtectedGlobal Qz382.
Import Qz5d2 Qz45c Qz45b Qz12.
Import Qz5d3 Qz5d8 Qz5d7 Qz5d6 Qz5d4 Qz5d5 Qz463 Qz309 Qz248 Qz45f.
Import Qz2e9 Qz51c Qz2ef.
Import Qz5d9 Qz1ab.
Local Opaque guest_table guestAst evaluate.
Import Qz5ce Qz5cf Qz5d2 Qz5d7 Qz5d4 Qz5d5 Qz306 Qz308 Qz30a Qz30b Qz30c Qz307 Qz20e Qz432.
Definition address_binding_tail:=Seq panLang.Skip(Seq warm_sender start_warming).
Definition address_insert_mark(p:prog 64):=match p with
|Call _ f [Var Local k;panLang.Load _ _;Const _]=>bool_decide(f=strlit "htab_set")&&bool_decide(k=strlit "aa")
|_=>false end.
Import Qz5ca.
Definition table_after_header:=match function_body guestFn_htab_new with DecCall _ _ _ _ q=>q|_=>panLang.Skip end.
Example table_floor_checks:arena_check table_floor_env table_after_header=true /\
function_body guestFn_htab_new=DecCall(strlit "t") One(strlit "alloc")[Const(n2w 88)]table_after_header /\
check_marks [] address_binding_tail=true /\writes_other_heap address_binding_tail=true /\
excludes_site mem_init_mark after_fork_routine address_binding_tail=true /\
forallb(excluded_entry address_insert_mark writer_family)(functions guestAst)=true /\address_insert_mark(warm_key access_key)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.






Lemma address_header_floor {F}(s t:state 64 F) tab ret:mapped s ->heap_ptr_at s tab ->w2n tab<=w2n heap_limit ->
evaluate(function_body guestFn_htab_new,s)=(Some(panSem.Return ret),t) ->allocated_through(w2n tab+88)(globals t).
Proof.
intros M Hp Lim Run;destruct table_floor_checks as(Checked & Shape & _);rewrite Shape in Run.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Run) as(vs & pc & ls & sh & val & z & fin & Args & Lookup & Body & Tail & ->).
cbn [extra.OPT_MMAP eval] in Args;injection Args as <-.
rewrite(proj1 M) in Lookup;destruct(unary_entry_value _ _ _ _ _ _ _ _ alloc_lookup_fields Lookup) as(n & Ns & Word & ->);injection Ns as Eq;subst n.
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st) in Body end.
destruct(heap_alloc_return en z (n2w 88) val (proj1 M) Word Body) as(p & Ptr & Room & Fit & _ & _ & Gl).
change(heap_ptr_at s p) in Ptr;unfold heap_ptr_at in Hp,Ptr;rewrite Hp in Ptr;injection Ptr as <-.
specialize(Room Lim);change(w2n tab+88<=w2n(heap_next tab(n2w 88))) in Room.
assert(Floor:allocated_through(w2n tab+88)(globals z)).
{ exists(heap_next tab(n2w 88));split;[rewrite Gl,FLOOKUP_UPDATE;reflexivity|lia]. }
lazymatch type of Tail with evaluate(_,?st)=_=>exact(credit_check_sound _ (unrelated_heap_floor _) _ (table_floor_env_sound _) _ Checked st fin _ (mapped_preserved _ _ _ _ Body M) Floor Tail Logic.I) end.
Qed.
End Qz5da.

Module Qz5db.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Qzd Qzc4 Qz8b Qz2c0 Qz12c Qz336 Qz9c Qz8e Qz5cc Qz5ce Qz5cf Qz1e3 Qzf Qz34f Qzc7 Qz1d0 Qzb.
Open Scope N_scope.

Import lemmas.
Import asm.
Import Qz5d0 Qz96 Qz1a1 Qzb4 Qz9d Qzb0 Qz79.
Definition listed_address_slot := Op asm.Add[Var Local(strlit "al_addrs");
Panop Mul[increment warm_index(n2w 1);panLang.Const(n2w 8)]] : exp 64.
Definition listed_address_store := panLang.Store listed_address_slot (panLang.Load One(increment(strlit "acc")(n2w 0))).
Definition first_address_store : prog 64 := panLang.Store (Var Local(strlit "al_addrs")) (panLang.Load One(Op asm.Add[Var Global(strlit "be");panLang.Const(n2w 32)])).
Import Qz1e2 Qz1d4 Qz137.
Definition listed_address_loop:prog 64:=match find_binding(strlit "al_addrs")tx_body with
|Some(DecCall _ _ _ _ (Seq _ (Dec _ _ _ (Dec _ _ _ (Seq loop _)))))=>loop
|_=>panLang.Skip end.


Lemma array_slot_number array j:w2n array+j*8<dimword 64 ->
w2n(indexed_word array(n2w j)8)=w2n array+j*8.
Proof. intro Small;unfold indexed_word;rewrite word_mul_n2w;apply frame_slot_offset;exact Small. Qed.
Lemma extend_address_array {F}(s t:state 64 F) tab array j key:
bounded_address_array s tab array j ->w2n array+(j+1)*8<=w2n tab ->w2n key+27<=w2n tab ->
memory t(indexed_word array(n2w j)8)=panSem.Word key ->
(forall cell,cell<>indexed_word array(n2w j)8 ->memory t cell=memory s cell) ->
bounded_address_array t tab array (j+1).
Proof.
intros B End Low W Keep i I;pose proof(w2n_lt tab) as Fit;pose proof(array_slot_number array j ltac:(lia)) as Last.
destruct(N.eq_dec i j) as[->|Ne].
- split;[lia|exists key;auto].
- destruct(B i ltac:(lia)) as(R & k & V & K);split;[exact R|exists k;split;[|exact K]].
rewrite Keep;[exact V|intro Eq;pose proof(array_slot_number array i ltac:(lia)) as Earlier;rewrite Eq in Earlier;lia].
Qed.
Lemma copy_address_value {F}(s t:state 64 F) a e dst src w:
eval s a=Some(ValWord dst) ->eval s e=Some(ValWord src) ->memory s src=panSem.Word w ->
evaluate(panLang.Store a (panLang.Load One e),s)=(None,t) ->
memory t dst=panSem.Word w /\forall cell,cell<>dst ->memory t cell=memory s cell.
Proof.
intros A S Mem Run;pose proof Run as R;rewrite evaluate_eqn in R;cbn [evaluate_body] in R;rewrite A in R.
destruct(eval s(panLang.Load One e)) as[v|] eqn:L in R;[|discriminate].
destruct(scalar_load_word s e v L) as(k & ->);pose proof(read_cell_word s e src k S L) as Cell;rewrite Mem in Cell;injection Cell as <-.
exact(proj2(stored_word s t a _ dst w A L Run)).
Qed.
Lemma first_address_initialized {F}(s t:state 64 F) tab array be key:
has_word s(strlit "al_addrs")array ->FLOOKUP(globals s)(strlit "be")=Some(ValWord be) ->
memory s(be+n2w 32)%w=panSem.Word key ->w2n array+8<=w2n tab ->w2n key+27<=w2n tab ->
evaluate(first_address_store,s)=(None,t) ->bounded_address_array t tab array 1.
Proof.
intros A Be Cell Room Low Run.
assert(Ptr:eval s(Op asm.Add[Var Global(strlit "be");panLang.Const(n2w 32)])=Some(ValWord(be+n2w 32)%w)).
{ cbn [eval extra.OPT_MMAP];rewrite Be;reflexivity. }
destruct(copy_address_value s t (Var Local(strlit "al_addrs")) _ array _ key A Ptr Cell Run) as(W & Frame).
assert(Z:indexed_word array(n2w 0)8=array) by(unfold indexed_word;rewrite word_mul_n2w;apply(proj1 WORD_ADD_0)).
apply(extend_address_array s t tab array 0 key);[intros j J;lia|lia|exact Low|rewrite Z;exact W|rewrite Z;exact Frame].
Qed.
Lemma listed_address_initialized {F}(s t:state 64 F) tab array j record key:
has_word s(strlit "al_addrs")array ->has_word s warm_index(n2w j) ->has_word s(strlit "acc")record ->
memory s record=panSem.Word key ->w2n array+(j+2)*8<=w2n tab ->w2n key+27<=w2n tab ->
bounded_address_array s tab array (j+1) ->evaluate(listed_address_store,s)=(None,t) ->
bounded_address_array t tab array (j+2).
Proof.
intros A I Rec Cell Room Low Old Run.
assert(Dst:eval s listed_address_slot=Some(ValWord(indexed_word array(n2w(j+1))8))).
{ cbn [listed_address_slot eval extra.OPT_MMAP];rewrite A,(increment_eval s _ _ _ I).
unfold indexed_word;rewrite word_add_n2w;change(Some(ValWord(array+((n2w(j+1)*n2w 8)+n2w 0))%w)=Some(ValWord(array+n2w(j+1)*n2w 8)%w));rewrite(proj1 WORD_ADD_0);reflexivity. }
pose proof(increment_eval s _ _ (n2w 0) Rec) as Src;rewrite(proj1 WORD_ADD_0) in Src.
destruct(copy_address_value s t _ _ _ record key Dst Src Cell Run) as(W & Keep).
replace (j+2) with ((j+1)+1) by lia;apply(extend_address_array s t tab array (j+1) key Old ltac:(lia) Low W Keep).
Qed.
End Qz5db.

Module Qz5dc.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzf Qzd Qz1d0 Qz1dd Qz248 Qz30f Qz310 Qz312 Qz2c4 Qz33e Qz15 Qz1e2 Qza1.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qz33f Qz340 Qz1dd Qzb.
Import Qz341 Qz342 Qz2e4 Qz1d5 Qz1d1.
Import Qz34d Qz34f Qz1d4 Qz1db.
Import Qz350 Qz351.
Import Qz8e Qz12c Qz352 Qzb0 Qzb4 Qz353 Qzaf Qz9b Qzd7 Qza1 Qz355 Qz4b0 Qzc4 Qz96 Qzd5 Qz1e Qz2e2 Qz348 Qz1d6.
Import Parameters.
Import lemmas.
Import Qz4b1 Qz1d9 Qz128.
Import Qz9d Qz1a0 Qz354 Qz355 Qz99 Qz9c Qzd9 Qz9b.
Local Opaque evaluate guest_table.
Theorem new_message_heap_prefix {F}(s t:state 64 F) ret:code s=guest_table ->
evaluate(function_body guestFn_msg_new,s)=(Some(panSem.Return ret),t) ->
exists m,heap_ptr_at s m /\ret=ValWord m /\
(w2n m+176<=dimword 64 ->forall cell,w2n cell+8<=w2n m ->memory t cell=memory s cell).
Proof.
intros C E;destruct(returned_bind_state _ _ _ _ _ _ _ _ E) as(vs & pc & ls & rt & val & u & last & A & L & B & Body & ->).
injection A as <-;unfold lookup_code in L;rewrite C,alloc_lookup_fields in L;destruct(_ && _)%bool in L;[injection L as BP LS RT;subst pc ls rt|discriminate].
lazymatch type of B with evaluate(_,?st)=_=>destruct(heap_alloc_return st u (n2w 176) val C eq_refl B) as(m & Hp & Space & Lim & -> & Mem & G) end.
lazymatch type of Body with evaluate(_,?st)=_=>set(entry:=st) in Body end.
assert(M:has_word entry(strlit "m")m) by(unfold entry,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(call_then_return _ _ _ _ _ _ Body) as(args & p & ls2 & rt2 & val & z & A & L2 & Clear & End).
cbn [extra.OPT_MMAP eval] in A;rewrite M in A;injection A as <-.
pose proof(returned_expression _ _ _ _ End) as V;change(FLOOKUP(locals entry)(strlit "m")=Some ret) in V;rewrite M in V;injection V as <-.
apply return_local_state in End;subst last;exists m;split;[exact Hp|split;[reflexivity|]].
assert(Ce:code entry=guest_table) by exact(eq_trans(evaluate_code_invariant _ _ _ _ B) C).
unfold lookup_code in L2;rewrite Ce,memzero_lookup_region in L2;destruct(_ && _)%bool in L2;[injection L2 as BP LS RT;subst p ls2 rt2|discriminate L2].
intros Room cell Low;lazymatch type of Clear with evaluate(_,?st)=_=>pose proof(cleared_range st z m 176 _ eq_refl eq_refl ltac:(reflexivity) Room Clear) as Keep end.
change(memory z cell=memory s cell);rewrite Keep by(left;exact Low);change(memory u cell=memory s cell);rewrite Mem;reflexivity.
Qed.
End Qz5dc.

Module Qz5dd.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzf Qzd Qz1d0 Qz1dd Qz248 Qz30f Qz310 Qz312 Qz2c4 Qz33e Qz15 Qz1e2 Qza1.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qz33f Qz340 Qzc4 Qz1dd Qzb.
Import Qz341 Qz342 Qz2e4 Qz1d6 Qz1d5 Qz1d1 Qza1.
Import Qz34d Qz1d4 Qz1db.
Import Qz350 Qz34e Qz34f Qz30c.
Local Opaque guest_table guestAst evaluate.
Theorem timed_message_operand {F} mark fn body arg sites (start en:state 64 F) msg:
caller_catalogue mark fn body arg sites ->code start=guest_table ->reached Qz15.entry_call start body en ->has_word en(strlit "msg")msg ->
exists p s,clock en<clock s /\List.In p sites /\reached Qz15.entry_call start p s /\has_word s arg msg /\memory_globals en=memory_globals s.
Proof.
intros ((D & P) & Header & Off & Initial & Fn & Only & Args) C R Ptr.
destruct(reached_incoming _ _ _ D P Qz15.entry_call start en body C Initial Off R Header) as(p & s & At & Edge & [Bad|(f & xs & ls & sh & Name & Here & Enter & ->)]);[discriminate Bad|].
unfold message_named in Name;apply bool_decide_spec in Name;subst f.
assert(Marked:invokes_name fn p=true).
{ destruct p;cbn [calls_here] in Here;try contradiction;destruct Here as[-> _];cbn [invokes_name];apply bool_decide_spec;reflexivity. }
pose proof(reached_selected _ _ _ _ _ C At Marked) as Member;change(List.In p (route_sites fn)) in Member;rewrite Only in Member.
rewrite List.Forall_forall in Args;specialize(Args _ Member).
assert(xs=[Var Local arg]) by(destruct p;cbn [calls_here] in Args,Here;tauto || congruence || intuition congruence).
subst xs;destruct Enter as(vs & A & L & Tick).
cbn [extra.OPT_MMAP eval] in A;destruct(FLOOKUP(locals s)arg) as[v|] eqn:V in A;[injection A as <-|discriminate].
unfold lookup_code in L;rewrite(path_code _ _ C _ _ At),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <-|discriminate].
unfold has_word in Ptr;cbn [set_locals locals] in Ptr;change(Some v=Some(ValWord msg)) in Ptr;injection Ptr as ->.
exists p,s;split;[change(clock s-1<clock s);lia|auto].
Qed.
Theorem timed_root_message {F}(start x:state 64 F) msg:code start=guest_table ->
reached Qz15.entry_call start root_open x ->has_word x(strlit "msg")msg ->
exists en,clock x=clock en /\reached Qz15.entry_call start process_body en /\has_word en(strlit "msg")msg /\memory_globals x=memory_globals en.
Proof.
intros C Site Msg;destruct root_parent_chain as(A & B & D & G).
destruct(recover_sole_parent _ _ _ _ _ A C Site eq_refl) as(s1 & At1 & E1).
destruct(recover_sole_parent _ _ _ _ _ B C At1 eq_refl) as(s2 & At2 & E2).
destruct(recover_sole_parent _ _ _ _ _ D C At2 eq_refl) as(s3 & At3 & E3).
destruct(recover_sole_parent _ _ _ _ _ G C At3 eq_refl) as(en & At & E).
change(child_run (Seq depth_guard_command guarded_open) en guarded_open s3) in E.
inversion E;subst;match goal with R:evaluate(depth_guard_command,_)=(None,_) |- _=>apply depth_guard_state in R;subst end.
unfold guarded_open in E3;inversion E3;subst;match goal with R:evaluate(panLang.Skip,_)=(None,_) |- _=>rewrite evaluate_eqn in R;injection R as <- end.
unfold parent_bind in E2;inversion E2;subst;unfold parent_cont_bind in E1;inversion E1;subst.
exists en;split;[reflexivity|];split;[exact At|split;[|reflexivity]];unfold has_word in Msg|-*;cbn [set_locals set_var locals] in Msg;rewrite !FLOOKUP_UPDATE in Msg;exact Msg.
Qed.
Theorem timed_snapshot {F}(start x:state 64 F):code start=guest_table ->
reached Qz15.entry_call start process_launch_tail x ->exists s z,clock x<=clock s /\
reached Qz15.entry_call start prepared s /\evaluate(snapshot_store,z)=(None,x) /\memory_globals z=memory_globals s /\exists w,has_word z(strlit "snapshot")w.
Proof.
intros Code X;destruct snapshot_origins as((D & P) & (D1 & P1) & (D2 & P2)).
destruct(reached_incoming _ _ _ D P Qz15.entry_call start x process_launch_tail Code eq_refl eq_refl X eq_refl)
as(p & z & At & Edge & [Mark|(f & a & ls & sh & Bad & _)]);[|discriminate Bad].
pose proof(child_clock_bound _ _ _ _ Edge) as T1.
apply before_start_exact in Mark;subst p;unfold snapshot_before_start in Edge;inversion Edge;subst.
destruct(reached_incoming _ _ _ D1 P1 Qz15.entry_call start z snapshot_before_start Code eq_refl eq_refl At eq_refl)
as(p & v & R & Step & [Mark|(f & a & ls & sh & Bad & _)]);[|discriminate Bad].
pose proof(child_clock_bound _ _ _ _ Step) as T2.
apply snapshot_bind_exact in Mark;subst p.
assert(Mem:memory_globals z=memory_globals v /\exists w,has_word z(strlit "snapshot")w).
{ unfold root_snapshot_bind in Step;inversion Step;subst.
- match goal with E:Qz1d0.entry_call _ _ _ _ _ _ |- _=>destruct E as(args & _ & L & _);
assert(Fn:FLOOKUP guest_table(strlit "state_snapshot")=Some([],(panLang.Return(Var Global(strlit "journal_n")),One))) by(vm_compute;reflexivity);
pose proof(mapped_body _ _ _ _ _ _ _ _ _ (path_code _ _ Code _ _ R) Fn L) as Bad;discriminate Bad end.
- match goal with E:Qz1d0.entry_call _ _ _ _ _ _ |- _=>destruct E as(args & _ & L & _);
assert(Fn:FLOOKUP guest_table(strlit "state_snapshot")=Some([],(panLang.Return(Var Global(strlit "journal_n")),One))) by(vm_compute;reflexivity);
pose proof(mapped_body _ _ _ _ _ _ _ _ _ (path_code _ _ Code _ _ R) Fn L) as Eq;match goal with B:evaluate(_,_)=(Some(panSem.Return _),_) |- _=>rewrite Eq in B end end.
split;[|match goal with H:shape_of ?a=One |- _=>destruct(shaped_one a H) as[w ->];exists w;unfold has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity end].
match goal with B:evaluate(panLang.Return _,?st)=(_,?last) |- _=>exact(read_only_sound (fun _=>false) ltac:(intros f Bad;discriminate Bad) (panLang.Return(Var Global(strlit "journal_n"))) eq_refl st last _ (path_code _ _ Code _ _ R) B) end. }
destruct(reached_incoming _ _ _ D2 P2 Qz15.entry_call start v root_snapshot_bind Code eq_refl eq_refl R eq_refl)
as(p & s & Prep & Before & [Mark|(f & a & ls & sh & Bad & _)]);[|discriminate Bad].
pose proof(child_clock_bound _ _ _ _ Before) as T3.
apply prepared_exact in Mark;subst p;rewrite root_prepare_tail_shape in Before;inversion Before;subst.
match goal with E:evaluate(panLang.Skip,_)=(None,_) |- _=>rewrite evaluate_eqn in E;injection E as <- end.
exists s,z;split;[eapply N.le_trans;[exact T1|eapply N.le_trans;[exact T2|exact T3]]|auto].
Qed.


Theorem timed_preparation_origin {F}(start s:state 64 F):code start=guest_table ->
reached Qz15.entry_call start prepared s ->exists x u en z ret,clock s<=clock x /\
reached Qz15.entry_call start root_open x /\
reached Qz15.entry_call start (function_body guestFn_frame_open) en /\
evaluate(function_body guestFn_frame_open,en)=(Some(panSem.Return ret),z) /\
has_word en(strlit "kind")(n2w 0) /\ (exists msg,has_word en(strlit "msg")msg /\has_word x(strlit "msg")msg) /\memory_globals en=memory_globals x /\ memory_globals u=memory_globals z /\
reached Qz15.entry_call start after_open_site u /\ evaluate(preparation,u)=(None,s).
Proof.
intros C R;destruct preparation_origins as(A & B & D).
destruct(recover_sole_parent _ _ _ _ _ A C R eq_refl) as(u & Ready & Step);pose proof(child_clock_bound _ _ _ _ Step) as T1;unfold after_open_site in Step;inversion Step;subst.
destruct(recover_sole_parent _ _ _ _ _ B C Ready eq_refl) as(v & Skip & Next);pose proof(child_clock_bound _ _ _ _ Next) as T2;unfold root_open_cont in Next;inversion Next;subst.
match goal with E:evaluate(panLang.Skip,_)=(None,_) |- _=>rewrite evaluate_eqn in E;injection E as <- end.
destruct(recover_sole_parent _ _ _ _ _ D C Skip eq_refl) as(x & Open & Call).
pose proof(child_clock_bound _ _ _ _ Call) as T3.
pose proof(path_code _ _ C _ _ Open) as Cx;unfold root_open in Call;inversion Call;subst.
- exfalso;match goal with E:Qz1d0.entry_call _ _ _ _ _ _ |- _=>destruct E as(vs & _ & L & _);
assert(Fn:FLOOKUP guest_table(strlit "frame_open")=Some([(strlit "msg",One);(strlit "kind",One)],(function_body guestFn_frame_open,One))) by(vm_compute;reflexivity);
pose proof(mapped_body _ _ _ _ _ _ _ _ _ Cx Fn L) as Bad;discriminate Bad end.
- match goal with E:Qz1d0.entry_call _ _ _ _ _ _ |- _=>pose proof E as(vs & Args & L & _) end.
cbn [extra.OPT_MMAP eval loc] in Args;destruct(FLOOKUP(locals x)(strlit "msg")) as[msg|] eqn:Vmsg in Args;[injection Args as <-|discriminate Args].
assert(Fn:FLOOKUP guest_table(strlit "frame_open")=Some([(strlit "msg",One);(strlit "kind",One)],(function_body guestFn_frame_open,One))) by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite Cx,Fn in L;destruct(_ && _)%bool eqn:Shape in L;[injection L as EQ1 EQ2 EQ3;try subst|discriminate L].
apply andb_true_iff in Shape as(_ & Rel);apply bool_decide_spec in Rel;inversion Rel as[|a v aa vv Sh Rest];subst;destruct(shaped_one msg (eq_sym Sh)) as[m ->].
match goal with E:evaluate(_,?en)=(Some(panSem.Return ?ret),?z) |- _=>
lazymatch type of Ready with reached _ _ _ ?u=>exists x,u,en,z,ret end end.
split;[eapply N.le_trans;[exact T1|eapply N.le_trans;[exact T2|exact T3]]|];split;[exact Open|split;[eapply reached_child;[exact Open|eapply bound_run;eassumption]|split;[assumption|]]].
split;[unfold has_word;cbn [set_locals locals];vm_compute;reflexivity|split;[exists m;split;[unfold has_word;cbn [set_locals locals];vm_compute;reflexivity|exact Vmsg]|split;[reflexivity|split;[reflexivity|auto]]]].
Qed.
End Qz5dd.

Module Qz5de.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzf Qzd Qz1d0 Qz1dd Qz248 Qz30f Qz310 Qz312 Qz2c4 Qz33e Qz15 Qz1e2 Qza1.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qz33f Qz340 Qzc4 Qz1dd Qzb.
Import Qz341 Qz342 Qz2e4 Qz1d6 Qz1d5 Qz1d1 Qza1.
Import Qz34d Qz34f Qz1d4 Qz1db.
Import Qz350 Qz351.
Import Qz4b5.
Import Qz4b6 Qz509 Qz1d2 Qz137.
Definition budget_node:=match split_launch launch_tail with Dec _ _ _ q=>q|_=>panLang.Skip end.
Definition budget_mark(p:prog 64):=match p with Dec k One (Op asm.Sub [Const w;RField 0 _]) _=>bool_decide(k=strlit "regular_budget")&&bool_decide(w=n2w 16777216)|_=>false end.
Definition validated_tail:=match charge_binding with DecCall _ _ _ _ q=>q|_=>panLang.Skip end.
Definition validate_to_budget:=spine_route budget_mark charge_binding.
Definition after_validate_steps:=spine_route budget_mark validated_tail.
Definition gas_store_site:=root_stores root_after_stores.
Definition after_regular_budget:=match budget_node with Dec _ _ _ q=>q|_=>panLang.Skip end.
Definition after_min_binding:=match after_regular_budget with DecCall _ _ _ _ q=>q|_=>panLang.Skip end.






Example validation_budget_checked:unique_route validate_to_budget budget_mark charge_binding budget_node /\slot_route(strlit "intrinsic")after_validate_steps validated_tail=true.
Proof. vm_compute;repeat split;reflexivity. Qed.


Lemma validation_tail_checks:unique_route after_validate_steps budget_mark validated_tail budget_node.
Proof. exact(proj2(proj1 validation_budget_checked)). Qed.
End Qz5de.

Module Qz5df.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qz250 Qz24f Qz6f Qzeb Qz1db Qz1d1 Qz24e Qz2e3 Qz256 Qz1d5 Qz255 Qzf Qzd Qz1d0 Qz12c Qzb Qzc4 Qza1.
Open Scope N_scope.

Definition funding_prefix:=before_mark process_message_binding root_after_stores.









Local Opaque evaluate guest_table root_after_stores message_continuation function_body.
Local Lemma single_binding table (fn key:mlstring) (body:prog 64) (m:word 64) pc ls rt:
FLOOKUP table fn=Some([(key,One)],(body,One)) ->
lookup_code table fn [ValWord m]=Some(pc,(ls,rt)) ->
pc=body /\FLOOKUP ls key=Some(ValWord m).
Proof.
intros D;unfold lookup_code;rewrite D;cbn [List.length];destruct(_ && _)%bool;
[intros [= <- <- <-];split;[reflexivity|change (FLOOKUP (FEMPTY |+ (key,ValWord m)) key=Some(ValWord m));rewrite FLOOKUP_UPDATE;destruct(decide _);congruence]|discriminate].
Qed.
End Qz5df.

Module Qz5e0.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzf Qzd Qz1d0 Qz1dd Qz248 Qz30f Qz310 Qz312 Qz2c4 Qz33e Qz15 Qz1e2 Qza1.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qz33f Qz340 Qzc4 Qz1dd Qzb.
Import Qz341 Qz342 Qz2e4 Qz1d5 Qz1d1 Qza1.
Import Qz34d Qz34f Qz1d4 Qz1db.
Import Qz350 Qz351.
Import Qz4b5.
Import Qz4b6 Qz509 Qz1d2 Qz137.
Import Qz5de Qz1d6.
Import lemmas.
Lemma budget_origin {F}(start s:state 64 F):code start=guest_table ->reached Qz15.entry_call start budget_node s ->
exists regular floor,FLOOKUP(locals s)(strlit "intrinsic")=Some(intrinsic_tuple regular floor) /\w2n regular<=16777216.
Proof.
intros C At;pose proof(proj1 validation_budget_checked) as Plan.
destruct(recover_route _ _ _ _ _ _ Plan C At) as(pre & R & Steps).
change(follows_route(binding_tail::after_validate_steps) charge_binding pre budget_node s) in Steps.
destruct Steps as(q & u & [= <-] & Edge & More).
assert(Cp:code pre=guest_table) by exact(path_code _ _ C _ _ R).
destruct(installed_binding_edge _ _ _ _ _ _ _ _ _ _ Plan Cp Edge) as(pc & ls & rt & value & z & Enter & B & ->).
destruct Enter as(vs & A & L & _).
assert(Fn:FLOOKUP guest_table(strlit "validate_transaction")=Some([(strlit "tx",One);(strlit "sender",One)],(function_body guestFn_validate_transaction,Comb[One;One;One]))) by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ Cp Fn L) as ->.
destruct(validate_gas_terms (set_locals ls(dec_clock pre)) _ _ Cp B) as(gas & reg & floor & _ & -> & _ & Cap & _).
exists reg,floor;split;[|lia].
lazymatch type of More with follows_route _ _ ?st _ _=>set(cv:=st) in More end.
rewrite(lexical_slot _ _ _ _ (strlit "intrinsic") cv s validation_tail_checks (proj2 validation_budget_checked) (eq_trans(evaluate_code_invariant _ _ _ _ B) Cp) More).
unfold cv;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
Qed.
End Qz5e0.

Module Qz5e1.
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
Import Qz3ef ProtectedGlobal Qz3f0 Qz3aa Qz258.
Import Qz3f1 Qz3f4 Qzcb.
Import Qz3f6 Qz3f5 Qz3f7 Qz3f8 Qz1d1 Qz332 Qz32c Qzaf.
Import Qz3f9 Qz452 Qz455 Qz456.
Import Qz457 Qz458 Qz41f Qz44f.
Import Qz248 Qz459 Qz45e Qz45d Qz428 Qz45c Qz45a Qz15 Qz462 Qz26 Qz45f.
Import Qz306 Qz307 Qz308.
Import Qz463 Qz30f Qz309 Qz30a.
Import Qz1e3 Qz465 Qz466 Qz468 Qz469 Qz336 Qz317 Qz313 Qz25e Qz2e9 Qz259 Qz257.
Import Qz46a Qz46b Qz46f Qz46c Qz30c Qz464.
Local Opaque guestAst guest_table evaluate.
Import Qz37f Qz380 Qz37e Qz1dd.
Import Qz470 Qz4b6.
Definition root_constructor_mark(p:prog 64):=match p with DecCall k One f [] _=>bool_decide(k=strlit "m") &&bool_decide(f=strlit "msg_new")|_=>false end.
End Qz5e1.

Module Qz5e2.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzf Qzd Qz1d0 Qz1dd Qz248 Qz30f Qz310 Qz312 Qz2c4 Qz33e Qz15 Qz1e2 Qza1.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qz33f Qz340 Qz1dd Qzb.
Import Qz341 Qz342 Qz2e4 Qz1d5 Qz1d1.
Import Qz34d Qz34f Qz1d4 Qz1db.
Import Qz350 Qz351.
Import Qz8e Qz12c Qz352 Qzb0 Qzb4 Qz353 Qzaf Qz9b Qzd7 Qza1 Qz355 Qz4b0 Qzc4 Qz96 Qzd5 Qz1e Qz2e2 Qz348 Qz1d6.
Import Parameters.
Import lemmas.
Import Qz4b1 Qzd9 Qz128.
Import Qz9d Qz4b2 Qz4b6 Qz9c Qzc0 Qz4b5 Qz3c4 Qz3d0 Qz3cf.
Import Qz4b7.

Import Qz506 Qz1ee Qz3d4 Qz1d9 Qz311 Qz2c1 Qz382 Qz432 Qz258 Qz383 Qzed.
Import Qz99 Qz507 Qz3bb Qz1f2 Qzc1 Qzc8 Qzd2.
Import Qz24e Qz2e3 Qz1f0 Qz209 Qz508 Qz1f4 Qz3cd Qz50a Qz509.
Import Qz50b Qz50c Qz353 Qz255 Qz256 Qz50d Qz34a Qz423 Qz34d.
Import Qz50e Qz1e3.
Import Qz50f.
Import Qz30c Qz5dd Qz5de Qz1da Qz5df Qz5e0 Qz4b8.
Local Opaque guest_table guestAst evaluate route_body creation_body create_route.
Lemma lexical_clock {F} ds p(s:state 64 F) q t:follows_route ds p s q t -> clock t<=clock s.
Proof. intro R;exact(path_clock_bound _ _ _ _ (route_reaches _ _ _ _ _ R)). Qed.
Lemma local_system_message_funded {F}(start last:state 64 F) msg:
code start=guest_table ->reached Qz15.entry_call start system_route last ->has_word last(strlit "m")msg ->
(forall s,reached Qz15.entry_call start system_constructor s ->clock last<=clock s ->mapped s /\guest_arenas s) ->
allocated_operand last msg /\gas_cell last msg 40=panSem.Word(n2w 30000000).
Proof.
intros C Site M Source;destruct(recover_route _ _ _ _ _ _ system_constructor_route C Site) as(en & At & Steps).
destruct(Source en At (lexical_clock _ _ _ _ _ Steps)) as(Map & Arena);rewrite(proj1 system_fields_shape),(proj2 system_fields_shape) in Steps.
destruct Steps as(q & u & [= <-] & New & Rest).
assert(Fn:FLOOKUP guest_table(strlit "msg_new")=Some([],(function_body guestFn_msg_new,One))) by(vm_compute;reflexivity).
inversion New;subst.
- match goal with E:Qz1d0.entry_call _ _ _ _ _ _ |- _=>destruct E as(vs & _ & L & _);
pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 Map) Fn L) as Bad;discriminate Bad end.
- lazymatch goal with E:Qz1d0.entry_call _ _ _ _ _ _,B:evaluate(_,?st)=(Some(panSem.Return _),_) |- _=>
destruct E as(vs & _ & L & _);pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 Map) Fn L) as Eq;rewrite Eq in B;
pose proof(mapped_preserved _ _ _ _ B Map) as Mu;
destruct(constructed_region st _ _ (proj1 Map) Arena B) as(m & -> & Region) end.
lazymatch type of Rest with follows_route _ _ ?st _ _=>set(entry:=st) in Rest end.
assert(W:has_word entry(strlit "m")m) by(unfold entry,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Fact:system_fact false entry m) by(split;[exact Mu|split;[exact W|split;[exact Region|discriminate]]]).
destruct(installed_system_fields entry last m Fact Rest) as(_ & Ml & R & G).
unfold has_word in Ml,M;rewrite M in Ml;injection Ml as <-;specialize(G eq_refl);split;[apply region_funded;[exact R|unfold cell_nat;rewrite G;vm_compute;discriminate]|exact G].
Qed.
Lemma local_transaction_region_at_call {F}(start s:state 64 F) msg:mapped start ->
(forall en,reached Qz15.entry_call start transaction_constructor en ->clock s<=clock en ->guest_arenas en) ->
reached Qz15.entry_call start invoke_message s ->has_word s(strlit "m")msg ->allocated_region s msg.
Proof.
intros Map Source Site Msg;destruct(recover_route _ _ _ _ _ _ transaction_constructor_route (proj1 Map) Site) as(en & At & Steps).
pose proof(lexical_clock _ _ _ _ _ Steps) as Earlier.
assert(Me:mapped en) by(split;[exact(path_code _ _ (proj1 Map) _ _ At)|rewrite(reached_domain _ _ _ _ At);exact(proj2 Map)]).
change(follows_route(binding_tail::tx_fields_steps)transaction_constructor en invoke_message s) in Steps.
destruct Steps as(q & u & [= <-] & Edge & Tail).
destruct(installed_binding_edge _ _ _ _ _ _ _ _ _ _ transaction_constructor_route (proj1 Me) Edge) as(pc & ls & rt & val & z & Enter & B & ->).
destruct Enter as(vs & _ & L & _);assert(Fn:FLOOKUP guest_table(strlit "msg_new")=Some([],(function_body guestFn_msg_new,One))) by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 Me) Fn L) as ->.
destruct(constructed_region (set_locals ls(dec_clock en)) z val (proj1 Me)(Source en At Earlier) B) as(m & -> & hp & fp & sp & Ptr & Ord & Below).
lazymatch type of Tail with follows_route _ _ ?st _ _=>set(bound:=st) in Tail end.
assert(Mb:mapped bound) by exact(mapped_preserved _ _ _ _ B Me).
destruct priced_heap_prefix as(AC & HC & SC & LC).
pose proof(lexical_slot _ _ _ _ (strlit "m") bound s tx_fields_unique LC (proj1 Mb) Tail) as LocalM.
unfold has_word in Msg;rewrite LocalM in Msg;unfold bound in Msg;cbn [set_var set_locals locals] in Msg;rewrite FLOOKUP_UPDATE in Msg;injection Msg as ->.
pose proof(lexical_prefix _ _ _ _ _ bound s tx_fields_unique SC (proj1 Mb) Tail) as Path.
assert(Ab:guest_arenas bound) by(exists hp,fp,sp;split;[exact Ptr|exact Ord]).
destruct(caller_path_arenas _ _ _ _ _ _ tx_setup_arenas_sound Path AC Mb Ab) as(hp2 & fp2 & sp2 & P2 & O2).
destruct(before_mark_state _ _ _ _ _ Path) as(last & E & Same);change(evaluate(tx_before_message,bound)=(None,last)) in E.
set(low:=w2n msg+176).
assert(Low:allocated_through low (globals bound)) by(exists hp;split;[exact(proj1 Ptr)|change(low<=w2n hp<=scratchStart);unfold ordered_arenas in Ord;lia]).
destruct(credit_check_sound _ (unrelated_heap_floor low) _ (tx_heap_env_sound low) _ HC bound last None Mb Low E Logic.I) as(out & G & Limit).
pose proof(f_equal snd Same) as Gl;change(globals last=globals s) in Gl;rewrite Gl,(proj1 P2) in G;injection G as <-.
exists hp2,fp2,sp2;auto;unfold low in *;tauto.
Qed.


Lemma local_ordinary_caller_funding {F}(start last:state 64 F) msg:code start=guest_table ->
reached Qz15.entry_call start (plain_route(strlit "process_message")) last ->
has_word last(strlit "msg")msg ->
(forall s ptr,clock last<=clock s ->reached Qz15.entry_call start route_body s ->has_word s(strlit "msg")ptr ->allocated_operand s ptr) ->
message_operand last msg.
Proof.
intros C At Msg Source;destruct(recover_route _ _ _ _ _ _ ordinary_route_checked C At) as(entry & R & Steps).
pose proof(lexical_clock _ _ _ _ _ Steps) as Earlier.
change(follows_route(out_path++[seq_first;conditional_no])route_body entry (plain_route(strlit "process_message")) last) in Steps.
destruct(follows_app _ _ _ _ _ _ Steps) as(p & u & Prefix & Suffix).
pose proof(output_prefix_slot entry u p (path_code _ _ C _ _ R) Prefix) as eq_slot.
destruct eq_slot as(L & ->);apply ordinary_selector_state in Suffix;subst last.
assert(Me:has_word entry(strlit "msg")msg) by(unfold has_word;rewrite <-L;exact Msg).
destruct(output_prefix_funded entry u _ msg (path_code _ _ C _ _ R) Me (Source entry msg Earlier R Me) Prefix) as(_ & _ & Fund).
exact(allocated_message_operand _ _ Fund).
Qed.




Import Qz5e1 Qz46b.
Definition earlier_constructors {F}(start:state 64 F) threshold:=forall p s,
(p=system_constructor \/p=transaction_constructor) ->reached Qz15.entry_call start p s ->
threshold<=clock s ->guest_arenas s.
End Qz5e2.

Module Qz5e3.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzf Qzd Qz1d0 Qz1dd Qz248 Qz30f Qz310 Qz312 Qz2c4 Qz33e Qz15 Qz1e2 Qza1.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qz33f Qz340 Qz1dd Qzb.
Import Qz341 Qz342 Qz2e4 Qz1d5 Qz1d1.
Import Qz34d Qz34f Qz1d4 Qz1db.
Import Qz350 Qz351.
Import Qz8e Qz12c Qz352 Qzb0 Qzb4 Qz353 Qzaf Qz9b Qzd7 Qza1 Qz355 Qz4b0 Qzc4 Qz96 Qzd5 Qz1e Qz2e2 Qz348 Qz1d6.
Import Parameters.
Import lemmas.
Import Qz4b1 Qzd9 Qz128.
Import Qz9d Qz4b2 Qz4b6 Qz9c Qzc0 Qz4b5 Qz3c4 Qz3d0 Qz3cf.
Import Qz4b7.
Import Qz4b8.
Import Qz506 Qz1ee Qz3d4 Qz1d9 Qz311 Qz2c1 Qz382 Qz432 Qz258 Qz383 Qzed.
Import Qz99 Qz507 Qz3bb Qz1f2 Qzc1 Qzc8 Qzd2.
Import Qz24e Qz2e3 Qz1f0 Qz209 Qz508 Qz1f4 Qz3cd Qz50a Qz509.
Import Qz5e2 Qz50b.
Import Qz22.
Fixpoint message_field_writes(p:prog 64):bool:=match p with
| Seq a b=>message_field_writes a &&message_field_writes b
| panLang.Skip=>true
| Store(Op asm.Add[Var Local key;Const off]) _=>bool_decide(key=strlit "m") && (w2n off <? 176)
|_=>false end.
End Qz5e3.

Module Qz5e4.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Qzd Qzc4 Qz8b Qz2c0 Qz12c Qz336 Qz9c Qz8e Qz5cc Qz5ce Qz5cf Qz1e3 Qzf Qz34f Qzc7 Qz1d0 Qzb.
Open Scope N_scope.

Import lemmas.
Import asm.
Import Qz5d0 Qz96 Qz1a1 Qzb4 Qz9d Qzb0 Qz79.
Import Qz5db Qz8a Qz22 Qzb1 Qza8 Qz197 Qz1d1 Qz76 Qz5cd Qz1e2 Qz1d4.
Import panProps.
Definition address_record_expr:=Op asm.Add[panLang.Load One(increment(strlit "tx")(n2w 208));
Panop Mul[Var Local warm_index;panLang.Const(n2w 24)]]:exp 64.
Definition address_row_body:=match listed_address_loop with While _ row=>row|_=>panLang.Skip end.
Definition address_count_bump:=panLang.Assign Local(strlit "nkeys")(Op asm.Add[Var Local(strlit "nkeys");panLang.Load One(increment(strlit "acc")(n2w 16))]):prog 64.
Example address_row_code:address_row_body=Dec(strlit "acc") One address_record_expr
(Seq listed_address_store(Seq address_count_bump bump_index)).
Proof. reflexivity. Qed.
Definition decoded_address_inputs {F}(s:state 64 F)(tx records array tab:word 64)(count:N):=
memory s (tx+n2w 208)%w=panSem.Word records /\ w2n(tx+n2w 208)%w+8<=w2n array /\
forall j,j<count ->let row:=indexed_word records(n2w j)24 in
w2n row+8<=w2n array /\exists k,memory s row=panSem.Word k /\w2n k+27<=w2n tab.
Lemma decoded_address_frame {F}(s t:state 64 F) tx records array tab n:
decoded_address_inputs s tx records array tab n ->
(forall a,w2n a+8<=w2n array ->memory t a=memory s a) ->
decoded_address_inputs t tx records array tab n.
Proof.
intros(V & Low & Rows) Keep;split;[rewrite Keep by exact Low;exact V|split;[exact Low|]].
intros j J;destruct(Rows j J) as(B & k & K & L);split;[exact B|exists k;rewrite Keep by exact B;auto].
Qed.
Lemma address_record_selected {F}(s:state 64 F) tx records j v:
has_word s(strlit "tx")tx ->has_word s warm_index(n2w j) ->
memory s(tx+n2w 208)%w=panSem.Word records ->eval s address_record_expr=Some v ->
v=ValWord(indexed_word records(n2w j)24).
Proof.
intros T I Cell V;destruct(addition_inputs s _ _ _ V) as(p & q & L & Scale & ->).
pose proof(read_cell_word _ _ _ _ (increment_eval s _ _ _ T) L) as W;rewrite Cell in W;injection W as <-.
cbn [eval extra.OPT_MMAP] in Scale;rewrite I in Scale;change(Some(ValWord(n2w j*n2w 24)%w)=Some(ValWord q)) in Scale;injection Scale as <-;reflexivity.
Qed.
Theorem address_row_copies {F}(s t:state 64 F) tx records array tab n j:
has_word s(strlit "tx")tx ->has_word s(strlit "al_addrs")array ->has_word s warm_index(n2w j) ->
decoded_address_inputs s tx records array tab n ->bounded_address_array s tab array (j+1) ->
j<n ->w2n array+(n+1)*8<=w2n tab ->
evaluate(address_row_body,s)=(None,t) ->
decoded_address_inputs t tx records array tab n /\bounded_address_array t tab array(j+2) /\
has_word t warm_index(n2w(j+1)).
Proof.
intros T A I Rows Old J Room Run;pose proof Run as Orig;rewrite address_row_code in Run.
destruct(normal_decl _ _ _ _ _ _ Run) as(v & last & V & Body & ->).
destruct Rows as(C & Low & All);pose proof(address_record_selected s tx records j v T I C V) as ->.
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st) in * end.
destruct(seq_done _ _ _ _ Body) as(u & Put & Tail);destruct(seq_done _ _ _ _ Tail) as(z & Bump & Next).
destruct(assignment_state _ _ _ _ Bump) as(w & _ & ->);destruct(assignment_state _ _ _ _ Next) as(w2 & _ & ->).
pose proof(All j J) as(_ & key & Cell & KeyLow).
assert(Ae:has_word en(strlit "al_addrs")array) by(apply bind_other;[discriminate|exact A]).
assert(Ie:has_word en warm_index(n2w j)) by(apply bind_other;[discriminate|exact I]).
assert(Re:has_word en(strlit "acc")(indexed_word records(n2w j)24)) by apply bind_same.
pose proof(listed_address_initialized en u tab array j _ key Ae Ie Re Cell ltac:(lia) KeyLow Old Put) as Extended.
assert(Dst:eval en listed_address_slot=Some(ValWord(indexed_word array(n2w(j+1))8))).
{ cbn [listed_address_slot eval extra.OPT_MMAP];rewrite Ae,(increment_eval en _ _ _ Ie),word_add_n2w.
unfold indexed_word;change(Some(ValWord(array+((n2w(j+1)*n2w 8)+n2w 0))%w)=Some(ValWord(array+n2w(j+1)*n2w 8)%w));rewrite(proj1 WORD_ADD_0);reflexivity. }
pose proof(increment_eval en _ _ (n2w 0) Re) as Src;rewrite(proj1 WORD_ADD_0) in Src.
destruct(copy_address_value en u _ _ _ _ _ Dst Src Cell Put) as(_ & Frame).
assert(Below:forall a,w2n a+8<=w2n array ->memory u a=memory s a).
{ intros a L;apply Frame;intro Eq;rewrite Eq in L;rewrite array_slot_number in L by(pose proof(w2n_lt tab);lia);lia. }
split;[exact(decoded_address_frame s u tx records array tab n (conj C(conj Low All)) Below)|split;[exact Extended|]].
pose proof(nested_stride_sound warm_index address_row_body 1 eq_refl s _ I) as Update;rewrite Orig in Update;rewrite word_add_n2w in Update;exact Update.
Qed.
End Qz5e4.

Module Qz5e5.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Qzd Qzc4 Qz8b Qz2c0 Qz12c Qz336 Qz9c Qz8e Qz5cc Qz5ce Qz5cf Qz1e3 Qzf Qz34f Qzc7 Qz1d0 Qzb.
Open Scope N_scope.

Import lemmas.
Import asm.
Import Qz5d0 Qz96 Qz1a1 Qzb4 Qz9d Qzb0 Qz79.
Import Qz5db Qz8a Qz22 Qzb1 Qza8 Qz1d1 Qz76 Qz5cd Qz1e2 Qz1d4.
Import panProps.
Import Qz5e4 Qz8e.
Definition listed_address_guard:=Cmp asm.Less(Var Local warm_index)(Var Local(strlit "nal")):exp 64.
Lemma listed_address_test {F}(s:state 64 F) j n:w2n(n2w j:word 64)=j ->w2n(n2w n:word 64)=n ->
j<=n ->n<INT_MIN 64 ->has_word s warm_index(n2w j) ->has_word s(strlit "nal")(n2w n) ->
eval s listed_address_guard=Some(ValWord(if j<?n then n2w 1 else n2w 0)).
Proof.
intros J Nn Le Small I Nl;cbn [eval listed_address_guard];rewrite I,Nl;cbn [ValWord word_cmp].
rewrite word_lt_Zs;unfold Zs;rewrite J,Nn;destruct (N.leb_spec (INT_MIN 64) j);[lia|];destruct(N.leb_spec (INT_MIN 64) n);[lia|].
destruct(Z.ltb_spec (Z.of_N j)(Z.of_N n)),(N.ltb_spec j n);try lia;reflexivity.
Qed.
End Qz5e5.

Module Qz5e6.
Import Base Classical.
Import words.
Import lemmas.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qz344 Qz3c6 Qz96 Qzd Qzf Qzb.
Open Scope N_scope.
Import Qz7b Qz22 Qz11 Qz8e Qzc4 Qz9c Qz9d Qzd6 Qzbf Qz8a Qzb1 Qz99 Qzd9 Qz171 Qz2c1 Qz1d1 Qz1e.
Import asm.
Import alist finite_map.
Import panProps.
Local Opaque evaluate.
Import Qz420 Qz7c Qzc7 Qz343 Qz10.
Import Qz421.
Lemma wrapped_sponge_guard {F}(s:state 64 F) n i:
has_word s(strlit "n")(n2w n) ->has_word s(strlit "i")(n2w i) ->n<dimword 64 ->
eval s(fst(fst hash_parts))=Some(ValWord(if (i+136) mod dimword 64<=?n then n2w 1 else n2w 0)).
Proof.
intros N I Fit;change(eval s(Cmp NotLower (local_arg "n")(increment(strlit "i")(n2w 136)))=Some(ValWord(if (i+136) mod dimword 64<=?n then n2w 1 else n2w 0))).
cbn [eval];rewrite(increment_eval _ _ _ _ I),N,word_add_n2w;cbn [word_cmp ValWord];rewrite word_lo_w2n,!w2n_n2w,(N.mod_small n _ Fit).
destruct(N.ltb_spec n ((i+136)mod dimword 64)),(N.leb_spec ((i+136)mod dimword 64)n);try lia;reflexivity.
Qed.
Theorem wrapped_sponge_blocks {F} base n:forall (s t:state 64 F) i,
code s=guest_table ->has_word s(strlit "n")(n2w n) ->has_word s(strlit "i")(n2w i) ->
has_word s(strlit "stp")base ->i<=n ->n<dimword 64 ->evaluate(full_block_loop,s)=(None,t) ->
exists stop,has_word t(strlit "i")(n2w stop) /\stop<=n /\n-stop<136 /\
(forall k,k<>strlit "i" ->FLOOKUP(locals t)k=FLOOKUP(locals s)k) /\
forall frame,disjoint_cells(cells frame)(keccak_lanes base) ->holds frame(memory s) ->holds frame(memory t).
Proof.
intro s;remember(clock s) as fuel;revert s Heqfuel;induction fuel as[fuel IH] using(well_founded_induction N.lt_wf_0).
intros s -> t i C Nw I B Le Fit E;unfold full_block_loop in E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
rewrite(wrapped_sponge_guard s n i Nw I Fit) in E;destruct(N.leb_spec ((i+136)mod dimword 64)n) as[More|Done].
2:{ injection E as <-;exists i;split;[exact I|split;[exact Le|split;[|auto]]].
destruct(N.lt_ge_cases(i+136)(dimword 64));[rewrite N.mod_small in Done by lia;lia|lia]. }
change(negb(bool_decide(n2w 1=n2w 0:>word 64))) with true in E;cbn iota in E.
destruct(clock s=?0) eqn:Tick;[discriminate E|];rewrite fix_clock_evaluate in E;fold hash_step in E.
destruct(evaluate(hash_step,dec_clock s)) as [[r|] u] eqn:Body.
{ pose proof(ordinary_or_raise_sound hash_step eq_refl _ _ _ Body) as Flow;destruct r;contradiction || discriminate E. }
change(evaluate(Seq(discard "keccak_absorb_block"[local_arg "stp";hash_ptr])
(Assign Local(strlit "i")(increment(strlit "i")(n2w 136))),dec_clock s)=(None,u)) in Body.
destruct(seq_done _ _ _ _ Body) as (v & Call & Next).
pose proof(discard_call_locals _ _ _ _ Call) as Lv.
assert(Iv:has_word v(strlit "i")(n2w i)) by (unfold has_word;rewrite Lv;exact I).
pose proof(evaluate_clock _ _ _ _ Body) as Dec.
destruct(assignment_state _ _ _ _ Next) as (w & V & ->);rewrite(increment_eval _ _ _ _ Iv),word_add_n2w in V;injection V as <-.
set(next:=set_var(strlit "i")(ValWord(n2w(i+136))) v) in *.
assert(Names:forall k,k<>strlit "i" ->FLOOKUP(locals next)k=FLOOKUP(locals s)k).
{ intros k D;unfold next;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE,Lv;destruct(decide _);congruence ||reflexivity. }
assert(Inext:has_word next(strlit "i")(n2w(i+136))) by (unfold next,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
set(j:=(i+136)mod dimword 64).
assert(Cast:(n2w j:word 64)=n2w(i+136)) by(unfold j;pose proof(n2w_w2n(n2w(i+136):word 64)) as R;rewrite w2n_n2w in R;exact R).
rewrite <-Cast in Inext;apply N.eqb_neq in Tick;change(clock next<=clock s-1) in Dec.
destruct(IH(clock next) ltac:(lia) next eq_refl t j (eq_trans(evaluate_code_invariant _ _ _ _ Body) C)
ltac:(unfold has_word;rewrite Names by discriminate;exact Nw) Inext ltac:(unfold has_word;rewrite Names by discriminate;exact B) More Fit E)
as(k & Id & Bound & Small & Later & Keep).
exists k;split;[exact Id|split;[exact Bound|split;[exact Small|split]]].
- intros key Ne;rewrite(Later key Ne);apply Names;exact Ne.
- intros frame D Own;apply(Keep frame D);exact(sponge_call_frame (dec_clock s) v (local_arg "stp") hash_ptr base C B Call frame D Own).
Qed.
End Qz5e6.

Module Qz5e7.
Import Base Classical.
Import words.
Import lemmas.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qz344 Qz3c6 Qz96 Qzd Qzf Qzb.
Open Scope N_scope.
Import Qz7b Qz22 Qz11 Qz8e Qzc4 Qz9c Qz9d Qzd6 Qzbf Qz8a Qzb1 Qz99 Qzd9 Qz171 Qz2c1 Qz1d1 Qz1e.
Import asm.
Import alist finite_map.
Import panProps.
Local Opaque evaluate.
Import Qz420 Qz7c Qzc7 Qz343 Qz10.
Import Qz421 Qz13b Qzd5 Qz1df Qz2c0.
Import Qz422 Qz2bb Qz2bd Qz2bc ProtectedGlobal Qz258 Qzd4 Qzc4 Qz9d Qz96.
Import alignment.
Import Qz424 Qzb0.
Import Qz425 Qzf.
Import Qz426 Qz5e6.
Lemma word_length_hash_index {F} (s t:state 64 F) st pad out n ret:
code s=guest_table ->FLOOKUP(globals s)(strlit "keccak_pad")=Some(ValWord pad) ->
has_word s(strlit "stp")st ->has_word s(strlit "out")out ->has_word s(strlit "n")(n2w n) ->
n<dimword 64 ->aligned 3 pad ->w2n st+200<=dimword 64 ->w2n pad+136<=dimword 64 ->w2n out+32<=dimword 64 ->
evaluate(hash_index_scope,s)=(Some(panSem.Return ret),t) ->
forall frame,hash_permissions frame st pad out ->holds frame(memory s) ->holds frame(memory t).
Proof.
intros C Pad St Out Nw Fit Al Rs Rp Ro E frame P Own.
destruct(returned_decl _ _ _ _ _ _ _ E) as (zero & last & [= <-] & Body & ->).
set(entry:=set_var (strlit "i")(ValWord(n2w 0)) s) in *.
destruct(seq_return_after full_block_loop remainder_body entry last ret (fun a b v R=>ordinary_or_raise_sound full_block_loop eq_refl a b _ R) Body) as (u & Loop & Tail).
assert(S:has_word entry(strlit "stp")st) by (unfold entry,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact St).
assert(Ns:has_word entry(strlit "n")(n2w n)) by (unfold entry,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Nw).
assert(Z:has_word entry(strlit "i")(n2w 0)) by (unfold entry,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(wrapped_sponge_blocks st n entry u 0 C Ns Z S ltac:(lia) Fit Loop) as (stop & Idx & Le & Small & Other & W).
pose proof(full_globals_sound (strlit "keccak_pad") _ (@preserves_key_sound F _ 6) full_block_loop eq_refl entry u None C Loop) as Gu.
refine(hash_remainder_frame u last st pad out n _ ret (eq_trans(evaluate_code_invariant _ _ _ _ Loop) C) (eq_trans Gu Pad) _ _ _ Idx Le ltac:(lia) Small Al Rs Rp Ro Tail frame P _).
- unfold has_word;rewrite Other by discriminate;exact S.
- unfold has_word;rewrite Other by discriminate;unfold entry;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Out.
- unfold has_word;rewrite Other by discriminate;exact Ns.
- exact(W frame (lane_separation frame st Rs (proj1 P)) Own).
Qed.
Theorem word_length_hash_frame {F} (s t:state 64 F) st pad out n ret:
code s=guest_table ->FLOOKUP(globals s)(strlit "keccak_st")=Some(ValWord st) ->
FLOOKUP(globals s)(strlit "keccak_pad")=Some(ValWord pad) ->
has_word s(strlit "out")out ->has_word s(strlit "n")(n2w n) ->
n<dimword 64 ->aligned 3 st ->aligned 3 pad ->
w2n st+200<=dimword 64 ->w2n pad+136<=dimword 64 ->w2n out+32<=dimword 64 ->
evaluate(hash_body,s)=(Some(panSem.Return ret),t) ->
forall frame,hash_permissions frame st pad out ->holds frame(memory s) ->holds frame(memory t).
Proof.
intros C St Pad Out Nw Fit As Ap Rs Rp Ro E frame P Own.
change hash_body with (Dec (strlit "stp") One (Var Global (strlit "keccak_st")) (Seq keccak_state_clear hash_index_scope)) in E.
destruct(returned_decl _ _ _ _ _ _ _ E) as (value & last & V & Body & ->).
cbn [eval] in V;rewrite St in V;injection V as <-.
set(entry:=set_var(strlit "stp")(ValWord st)s) in *.
destruct(returning_sequence keccak_state_clear _ entry last ret eq_refl Body) as (u & Clear & Rest).
assert(S:eval entry(local_arg "stp")=Some(ValWord st)) by (unfold entry;cbn [eval local_arg set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(clear_call_range entry u (local_arg "stp") 200 st C S eq_refl eq_refl As Rs Clear) as (Gu & W).
pose proof(discard_call_locals _ _ _ _ Clear) as Lu.
refine(word_length_hash_index u last st pad out n ret (eq_trans(evaluate_code_invariant _ _ _ _ Clear) C) _ _ _ _ Fit Ap Rs Rp Ro Rest frame P _).
- rewrite Gu;exact Pad.
- unfold has_word;rewrite Lu;exact S.
- unfold has_word;rewrite Lu;unfold entry;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Out.
- unfold has_word;rewrite Lu;unfold entry;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Nw.
- exact(frame_byte_range entry u _ _ W frame (proj1 P) Own).
Qed.

Lemma hash_call_word_length {F} (s t:state 64 F) src len dst st pad out n:
code s=guest_table ->FLOOKUP(globals s)(strlit "keccak_st")=Some(ValWord st) ->
FLOOKUP(globals s)(strlit "keccak_pad")=Some(ValWord pad) ->
eval s dst=Some(ValWord out) ->eval s len=Some(ValWord(n2w n)) ->
n<dimword 64 ->aligned 3 st ->aligned 3 pad ->w2n st+200<=dimword 64 ->
w2n pad+136<=dimword 64 ->w2n out+32<=dimword 64 ->
evaluate(discard "keccak256"[src;len;dst],s)=(None,t) ->
forall frame,hash_permissions frame st pad out ->holds frame(memory s) ->holds frame(memory t).
Proof.
intros C St Pad Out Nw Fit As Ap Rs Rp Ro E frame P Own.
destruct(ordinary_call_exit _ _ _ _ _ E Logic.I) as (vs & pc & ls & sh & rv & mid & Args & L & R & _ & ->).
cbn [extra.OPT_MMAP] in Args;rewrite Out,Nw in Args;destruct(eval s src) as [v|];[injection Args as <-|discriminate Args].
assert(Fn:FLOOKUP guest_table(strlit "keccak256")=Some([(strlit "p",One);(strlit "n",One);(strlit "out",One)],(hash_body,One))) by (vm_compute;reflexivity).
unfold lookup_code in L;rewrite C,Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of R with evaluate(_,?entry)=_=>refine(word_length_hash_frame entry mid st pad out n rv C St Pad _ _ Fit As Ap Rs Rp Ro R frame P Own) end.
all:unfold has_word;cbn [set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity.
Qed.

Lemma hash_call_length_operand {F}(s t:state 64 F) src len dst:
code s=guest_table ->evaluate(discard "keccak256"[src;len;dst],s)=(None,t) ->
exists w,eval s len=Some(ValWord w).
Proof.
intros C Run;destruct(ordinary_call_exit _ _ _ _ _ Run Logic.I) as(vs & pc & ls & sh & rv & mid & Args & Look & _).
cbn [extra.OPT_MMAP] in Args;destruct(eval s src) as[x|] in Args;[|discriminate Args].
destruct(eval s len) as[y|] eqn:L in Args;[|discriminate Args];destruct(eval s dst) as[z|] in Args;[injection Args as <-|discriminate Args].
assert(Fn:FLOOKUP guest_table(strlit "keccak256")=Some([(strlit "p",One);(strlit "n",One);(strlit "out",One)],(hash_body,One))) by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite C,Fn in Look;destruct(_ && _)%bool eqn:OK in Look;[|discriminate Look].
apply Bool.andb_true_iff in OK as[_ Shapes];apply bool_decide_spec in Shapes;inversion Shapes as[|? ? ? ? _ Rest];subst.
inversion Rest as[|? ? ? ? Sy _];subst;destruct y as[[w]| |];try discriminate Sy;exists w;exact L.
Qed.
End Qz5e7.

Module Qz5e8.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Qzd Qzc4 Qz8b Qz2c0 Qz12c Qz336 Qz9c Qz8e Qz5cc Qz5ce Qz5cf Qz1e3 Qzf Qz34f Qzc7 Qz1d0 Qzb.
Open Scope N_scope.

Import lemmas.
Import asm.
Import Qz5d0 Qz96 Qz1a1 Qzb4 Qz9d Qzb0 Qz79.
Import Qz5db Qz8a Qz22 Qzb1 Qza8 Qz197 Qz1d1 Qz76 Qz5cd Qz1e2 Qz1d4.
Import panProps.
Import Qz5e4 Qz5e5 Qz351 Qz1d0 Qz197.
Import Qz3c6 Qz422 Qz424 Qz429 Qz428 Qz5db Qz4b6.
Import alignment.
Import Qz5e7.
Definition address_array_assertion (array bound:word 64) (n:N):heap_assertion.
Proof.
refine {|cells:=fun cell=>exists j,j<n /\cell=indexed_word array(n2w j)8;
holds:=fun mem=>forall j,j<n ->let slot:=indexed_word array(n2w j)8 in
w2n slot+8<=w2n bound /\exists k,mem slot=panSem.Word k /\w2n k+27<=w2n bound|}.
intros mem next Same Old j J;destruct(Old j J) as(Low & k & W & K);split;[exact Low|exists k;rewrite Same;[auto|exists j;auto]].
Defined.
End Qz5e8.

Module Qz5e9.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Qzd Qzc4 Qz8b Qz2c0 Qz12c Qz336 Qz9c Qz8e Qz5cc Qz5ce Qz5cf Qz1e3 Qzf Qz34f Qzc7 Qz1d0 Qzb.
Open Scope N_scope.

Import lemmas.
Import asm.
Import Qz5d0 Qz96 Qz1a1 Qzb4 Qz9d Qzb0 Qz79.
Import Qz5db Qz8a Qz22 Qzb1 Qza8 Qz197 Qz1d1 Qz76 Qz5cd Qz1e2 Qz1d4.
Import panProps.
Import Qz5e4 Qz5e5 Qz351 Qz1d0 Qz197.
Definition after_listed_rows:=match find_binding(strlit "al_keys")tx_body with Some b=>b|_=>panLang.Skip end.
Definition address_output_builder:=match find_binding(strlit "al_addrs")tx_body with Some(DecCall _ _ _ _ q)=>q|_=>panLang.Skip end.
Definition address_copy_path:=[seq_second;declaration_tail;declaration_tail;seq_second].
Example address_builder_code:address_output_builder=
Seq first_address_store(Dec(strlit "nkeys") One(panLang.Const(n2w 0))(Dec warm_index One(panLang.Const(n2w 0))(Seq listed_address_loop after_listed_rows))).
Proof. reflexivity. Qed.
End Qz5e9.

Module Qz5ea.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzf Qzd Qz1d0 Qz1dd Qz248 Qz30f Qz310 Qz312 Qz2c4 Qz33e Qz15 Qz1e2 Qza1.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qz33f Qz340 Qz1dd Qzb.
Import Qz341 Qz342 Qz2e4 Qz1d5 Qz1d1.
Import Qz34d Qz34f Qz1d4 Qz1db.
Import Qz350 Qz351.
Import Qz8e Qz12c Qz352 Qzb0 Qzb4 Qz353 Qzaf Qz9b Qzd7 Qza1 Qz355 Qz4b0 Qzc4 Qz96 Qzd5 Qz1e Qz2e2 Qz348 Qz1d6.
Import Parameters.
Import lemmas.
Import Qz4b1 Qzd9 Qz128.
Import Qz9d Qz4b2 Qz4b6 Qz9c Qzc0 Qz4b5 Qz3c4 Qz3d0 Qz3cf.
Import Qz4b7.
Import Qz4b8.
Import Qz506 Qz1ee Qz3d4 Qz1d9 Qz311 Qz2c1 Qz382 Qz432 Qz258 Qz383 Qzed.
Import Qz99 Qz507 Qz3bb Qz1f2 Qzc1 Qzc8 Qzd2.
Import Qz24e Qz2e3 Qz1f0 Qz209 Qz508 Qz1f4 Qz3cd Qz50a Qz509.
Import Qz50b Qz50c Qz353 Qz255 Qz256 Qz50d Qz34a Qz423 Qz34d.
Import Qz50e Qz1e3.
Import Qz50f.
Import Qz197 Qzc7 Qz19f Qz51e Qz5bf Qz5c2 Qz5c6 Qz5b4 Qz525 Qz5be Qz5c7 Qz5c0 Qz1c0 Qz1a0 Qz51c Qz51f Qz524 Qz1bd.
Import alignment.
Import Qz5cb Qz257 Qz2da Qz55b Qz1b3 Qzc.
Local Opaque guest_table guestAst evaluate.
Import Qz5cc Qz5cd Qzbf.
Import Qz5ce.
Import Qz5bf Qz5c6.
Import Qz5cf Qz432 Qz8b.
Import Qz5d0 Qz5da Qz5ca.


Import Qz5db Qz2ef.
Import Qz5dc Qz5e3.
Import Qz22 Qz5e8 Qz5e7 Qz3c6 Qz428 Qz422 Qz424 Qz429 Qz5e9 Qz1ba.






Definition message_allocation_mark:=path_mark transaction_to_message transaction_route_mark.








Fixpoint write_receipt_fields(fs:list(N*exp 64)):prog 64:=match fs with
|[]=>Seq panLang.Skip panLang.Skip|(off,e)::tail=>Seq(Store(increment(strlit "te")(n2w off))e)(write_receipt_fields tail) end.
End Qz5ea.

Module Qz5eb.
Import Base Classical.
Import words alignment.
Import finite_map.
Import extra.
Import option.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz2bd Qz2bc Qzd7 Qzaf Qzd Qzf Qz1e Qzc7 Qzd9 Qz2bb Qzb Qz12c Qz1d0 Qz1d1 Qz1e2 Qz208 Qz171 Qz1db.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import Qz348 Qz381 Qz9b.
Import Qzb0 Qz1d1 Qz171.
Lemma reached_returning_bind_tail {F} root (start s t:state 64 F) key sh fn args q ret vs pc ls rt val mid:
reached root start (DecCall key sh fn args q)s ->
evaluate(DecCall key sh fn args q,s)=(Some(panSem.Return ret),t) ->
extra.OPT_MMAP(eval s)args=Some vs ->lookup_code(code s)fn vs=Some(pc,(ls,rt)) ->
evaluate(pc,set_locals ls(dec_clock s))=(Some(panSem.Return val),mid) ->
reached root start q(set_var key val(set_locals(locals s)mid)).
Proof.
intros R E A L B;destruct(returning_binding _ _ _ _ _ _ _ _ _ _ R E) as (vs2 & p2 & ls2 & rt2 & v2 & z & last & A2 & L2 & _ & B2 & Site & _).
rewrite A in A2;injection A2 as <-;rewrite L in L2;injection L2 as <- <- <-;rewrite B in B2;injection B2 as <- <-;exact Site.
Qed.
Lemma reached_after_void {F} root (start s t:state 64 F) fn args q ret vs pc ls rt value mid:
reached root start(Seq(Call(Some(None,None))fn args)q)s ->
evaluate(Seq(Call(Some(None,None))fn args)q,s)=(Some(panSem.Return ret),t) ->
extra.OPT_MMAP(eval s)args=Some vs ->lookup_code(code s)fn vs=Some(pc,(ls,rt)) ->
evaluate(pc,set_locals ls(dec_clock s))=(Some(panSem.Return value),mid) ->
reached root start q(set_locals(locals s)mid).
Proof.
intros R E A L B;rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite fix_clock_evaluate in E.
set(call:=Call(Some(None,None))fn args) in *;destruct(evaluate(call,s)) as [[r|] u] eqn:Run.
{ injection E as -> <-;exfalso;exact(falls_through_sound call eq_refl _ _ _ Run). }
destruct(ordinary_call_exit _ _ _ _ _ Run Logic.I) as (vs2 & pc2 & ls2 & sh2 & v2 & z & A2 & L2 & B2 & _ & ->).
rewrite A in A2;injection A2 as <-;rewrite L in L2;injection L2 as <- <- <-;rewrite B in B2;injection B2 as <- <-.
eapply reached_child;[exact R|apply seq_right_run;exact Run].
Qed.
End Qz5eb.

Module Qz5ec.
Import Base Classical.
Import words alignment.
Import finite_map.
Import extra.
Import option.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz2bd Qz2bc Qzd7 Qzaf Qzd Qzf Qz1e Qzc7 Qzd9 Qz2bb Qzb Qz12c Qz1d0 Qz1d1 Qz1e2 Qz208 Qz171 Qz1db.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import Qz348 Qz1d1 Qz381 Qz9b Qzb0.
Definition message_clear:prog 64:=Call(Some(None,None))(strlit "memzero")[Var Local(strlit "out");Const(n2w 96)].
Definition message_alloc:=DecCall(strlit "out") One(strlit "alloc")[Const(n2w 96)]
(Seq message_clear(Dec(strlit "frame")One(Const(n2w 0))route_site)).
Example message_setup_shape:message_wrapper=Seq Skip message_alloc.
Proof. reflexivity. Qed.
Local Opaque route_site guestAst guest_table evaluate.
Lemma clear_message_output {F} (s z:state 64 F) base pc ls sh value :
code s=guest_table ->lookup_code(code s)(strlit "memzero")[ValWord base;ValWord(n2w 96)]=Some(pc,(ls,sh)) ->
aligned 3 base ->w2n base+96<=dimword 64 ->
evaluate(pc,set_locals ls(dec_clock s))=(Some(panSem.Return value),z) ->
forall j,j<12 ->memory z(base+n2w(8*j))%w=panSem.Word(n2w 0).
Proof.
intros C L A Room Clear;unfold lookup_code in L;rewrite C,memzero_lookup_region in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate].
intros j J;refine(zeroed_word_range 96 _ z base value ltac:(vm_compute;reflexivity) eq_refl _ _ A Room Clear j J).
all:unfold has_word;change (locals(set_locals _ _)) with (FEMPTY |+ (strlit "dst",ValWord base) |+ (strlit "n",ValWord(n2w 96)));rewrite !FLOOKUP_UPDATE;reflexivity.
Qed.
Import Qz5eb.
Theorem message_routing_reached {F} (s t:state 64 F) base ret:
code s=guest_table ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord base) ->
w2n base<=w2n heap_limit ->aligned 3 base ->
evaluate(message_wrapper,s)=(Some(panSem.Return ret),t) ->
exists (route last:state 64 F),reached message_wrapper s route_site route /\has_word route(strlit "out")base /\gas_cell route base 80=panSem.Word(n2w 0) /\
gas_cell route base 88=panSem.Word(n2w 0) /\w2n base+96<=w2n heap_limit /\
code route=guest_table /\evaluate(route_site,route)=(Some(panSem.Return ret),last) /\memory last=memory t.
Proof.
intros C Hp Lim Align E;assert(Ar:reached message_wrapper s message_alloc s) by(rewrite message_setup_shape;eapply reached_child;[apply reached_root|apply seq_right_run;rewrite evaluate_eqn;reflexivity]).
rewrite message_setup_shape,evaluate_eqn in E;cbn [evaluate_body] in E;rewrite fix_clock_evaluate,(evaluate_eqn Skip) in E;cbn [evaluate_body] in E.
destruct(returned_bind_state _ _ _ _ _ _ _ _ E) as (vs & p & ls & rt & val & u & v & Args & Look & Body & Rest & ->).
pose proof(reached_returning_bind_tail _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Ar E Args Look Body) as AllocReach.
cbn [extra.OPT_MMAP eval] in Args;injection Args as <-;unfold lookup_code in Look;rewrite C,alloc_lookup_fields in Look;destruct(_ && _)%bool;[injection Look as <- <- <-|discriminate].
pose proof(evaluate_code_invariant _ _ _ _ Body) as Cu.
apply(heap_alloc_return _ _ (n2w 96) _) in Body;[|exact C|unfold has_word;change(FLOOKUP(FEMPTY |+ (strlit "n",ValWord(n2w 96:word 64)))(strlit "n")=Some(ValWord(n2w 96)));rewrite FLOOKUP_UPDATE;reflexivity].
destruct Body as (hp & At & Reserve & Ceiling & -> & _);change(FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp)) in At;rewrite Hp in At;injection At as <-.
pose proof(Reserve Lim) as Fits;change(w2n(n2w 96:word 64)) with 96 in Fits.
assert(Room:w2n base+96<=dimword 64) by(pose proof(w2n_lt heap_limit);lia).
set(nd:=set_var _ _ _) in Rest;destruct(call_then_return _ _ _ _ _ _ Rest) as (vs & pc & ls & sh & value & z & Args & L & Clear & Tail).
pose proof(reached_after_void _ _ _ _ _ _ _ _ _ _ _ _ _ _ AllocReach Rest Args L Clear) as BeforeFrame.
cbn [extra.OPT_MMAP eval] in Args;unfold nd in Args;cbn [set_var set_locals locals] in Args;rewrite FLOOKUP_UPDATE in Args;injection Args as <-.
assert(Cn:code nd=guest_table) by (unfold nd;cbn [set_var set_locals code];rewrite Cu;exact C).
pose proof(clear_message_output nd z base pc ls sh value Cn L Align Room Clear) as Words.
rewrite evaluate_eqn in Tail;cbn [evaluate_body eval shape_of] in Tail.
lazymatch type of Tail with context[evaluate(route_site,?st)]=>set(route:=st) in * end.
destruct(evaluate(route_site,route)) as [r last] eqn:R;destruct(bool_decide _) in Tail;[injection Tail as -> <-|discriminate Tail].
exists route,last;split;[eapply reached_child;[exact BeforeFrame|apply dec_run;reflexivity]|]. split;[unfold route,nd,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity|].
split;[exact(Words 10 ltac:(vm_compute;reflexivity))|split;[exact(Words 11 ltac:(vm_compute;reflexivity))|split;[lia|split;[|auto]]]].
change(code z=guest_table);exact(eq_trans(evaluate_code_invariant _ _ _ _ Clear) Cn).
Qed.
End Qz5ec.

Module Qz5ed.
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
Section Observer.
Context {F:Type} (root:prog 64) (start:state 64 F) (lower:N).
Hypothesis Code:code start=guest_table.
Hypothesis Base:base_addr start=n2w sourceBase.
Hypothesis Releases:releases_in_range_from root start lower.
Variable observe:prog 64->bool.
Hypothesis Table:forallb(excluded_entry observe writer_family)(functions guestAst)=true.
Theorem generic_heap_observer:heap_in_range start ->writes_other_heap root=true ->
forall p s,reached root start p s ->observe p=true ->lower<=clock s ->heap_in_range s.
Proof.
intros Init Pure p s Path Mark Low.
assert(Track:(writes_other_heap p=true /\(lower<=clock s ->heap_in_range s)) \/(excludes_site observe writer_family p=true)).
{ clear Mark Low;induction Path.
- left;split;auto.
- pose proof(path_code _ _ Code _ _ Path) as C.
destruct IHPath as [[Safe Range]|Disjoint].
+ destruct(heap_child_class _ _ _ _ H C Safe) as [Child|Writer].
* left;split;[exact Child|exact(ordinary_child root start lower Code Base Releases _ _ _ _ Path (conj Safe Range) H)].
* right;destruct Writer as (f & args & ls & sh & W & _ & Enter & _).
exact(excluded_body observe writer_family Table _ _ _ _ _ _ C Enter (writer_allowed f W)).
+ right;exact(exclusion_step observe writer_family Table _ _ _ _ C H Disjoint). }
destruct Track as [[_ V]|X];[exact(V Low)|].
pose proof(excluded_reach observe writer_family Table p s p s (path_code _ _ Code _ _ Path) X (reached_root _ _));congruence.
Qed.
End Observer.
Definition output_allocation_site (p:prog 64):=match p with
|DecCall k _ f _ _=>bool_decide(k=strlit "out") &&bool_decide(f=strlit "alloc")
|_=>false end.
Example output_allocation_exclusion:forallb(excluded_entry output_allocation_site writer_family)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Example output_init_exclusion:forallb(excluded_entry output_allocation_site init_only)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Theorem source_output_heap {F} (s u:state 64 F) p:mapped s ->base_addr s=n2w sourceBase ->
output_allocation_site p=true ->reached Qz15.entry_call s p u ->heap_in_range u.
Proof.
intros M Base Mark Path;destruct(reach_first _ _ _ _ Path) as [(<- & <-)|(q & t & Edge & Tail)];[discriminate|].
inversion Edge;subst.
match goal with E:Qz1d0.entry_call _ _ _ _ _ _ |- _=>destruct E as (vs & Args & L & _);
unfold lookup_code in L;rewrite(proj1 M),entry_declaration in L;destruct(_ && _)%bool in L;[injection L as <- _ _|discriminate] end.
lazymatch type of Tail with reached _ ?x _ _=>change(reached(Seq first_initializer after_mem_init)x p u) in Tail end.
destruct(reach_first _ _ _ _ Tail) as [(<- & <-)|(q & t & Edge2 & More)];[discriminate|].
inversion Edge2;subst.
- pose proof(excluded_reach output_allocation_site init_only output_init_exclusion first_initializer (set_locals ls(dec_clock s)) p u (proj1 M) eq_refl More);congruence.
- lazymatch goal with Init:evaluate(first_initializer,?st)=(None,?a) |- _=>
pose proof(first_initializer_arenas st a M Base Init) as (hp & fp & sp & (Ptr & _) & Lo & Hi & _ & _ & _ & Align & _);
pose proof(evaluate_invariants _ _ _ _ Init) as (_ & _ & _ & _ & BaseA & _);
assert(InitRange:heap_in_range a) by(exact(ex_intro _ hp(conj Ptr(conj Lo(conj Hi Align)))));
assert(C:code a=guest_table) by(exact(eq_trans(evaluate_code_invariant _ _ _ _ Init)(proj1 M)));
assert(B:base_addr a=n2w sourceBase) by(exact(eq_trans BaseA Base));
assert(Rel:releases_in_range_from after_mem_init a 0) by
(apply(all_release_values_valid after_mem_init a C post_init_marks);intros lower Sites k sh tail inner Visit Low;
exact(reached_heap_observer after_mem_init a lower C B Sites InitRange post_init_heap_frame _ inner Visit eq_refl Low));
exact(generic_heap_observer after_mem_init a 0 C B Rel output_allocation_site output_allocation_exclusion InitRange post_init_heap_frame p u More Mark (N.le_0_l _)) end.
Qed.

Import SourceSemantics.
Import Qz1db Qz12c Qz1e3.
Import HostMemory.
Local Transparent guest_table.
Local Opaque guestAst evaluate.
End Qz5ed.

Module Qz5ee.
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
Import Qz3ef ProtectedGlobal Qz3f0 Qz3aa Qz258.
Import Qz3f1 Qz3f4 Qzcb.
Import Qz3f6 Qz3f5 Qz3f7 Qz3f8 Qz1d1 Qz332 Qz32c Qzaf.
Import Qz3f9 Qz452 Qz455 Qz456.
Import Qz457 Qz458 Qz41f Qz44f.
Import alignment.
Import Qz44b Qz44d Qz3c6 Qz422 Qz430.
Import HostMemory.
Import SourceSemantics.
Import Qz434 Qz43a Qz439 Qz42f Qz318.
Definition disjoint_intervals (p:word64)(size:N)(q:word64)(len:N):Prop:=
w2n p+size<=w2n q \/w2n q+len<=w2n p.
Definition after_workspace (st pad p:word64):Prop:=
w2n st+200<=w2n p /\w2n pad+136<=w2n p.
Theorem populated_branch_input {F} (s:state 64 F) node hp st pad:
let child:=slot_at(memory s)node in let len:=length_at(memory s)node in
let value:=theWord(memory s(node+n2w 160)%w) in let vlen:=theWord(memory s(node+n2w 168)%w) in
let ptr:=byte_align value in
mapped s ->sourceBase<=w2n node ->aligned 3 node ->w2n node+176<=w2n hp ->w2n hp<=w2n heap_limit ->
aligned 3 st ->aligned 3 pad ->after_workspace st pad node ->memory s node=panSem.Word(n2w 3) ->
w2n vlen<=heapEnd ->
((n2w 0<+vlen)%w=true ->memaddrs s ptr /\w2n ptr+8<=w2n hp /\after_workspace st pad ptr /\disjoint_intervals ptr 8 node 176) ->
(forall i,i<16 ->child i<>n2w 0 ->w2n(child i)+32<=w2n hp /\after_workspace st pad(child i) /\disjoint_intervals(child i)32 node 176) ->
(forall i,i<16 ->needs_digest(child i)(tag_at(memory s)node i)(len i) ->
ordinaryDomain(child i+n2w 16)%w /\w2n(len i)<=heapEnd /\
(forall j,j<16 ->child j<>n2w 0 ->child i=child j \/disjoint_intervals(child i)32(child j)32) /\
((n2w 0<+vlen)%w=true ->disjoint_intervals ptr 8 (child i)32)) ->
branch_input s node hp st pad.
Proof.
intros child len value vlen ptr (_ & D) Base Al Room Lim As Ap Ws Kind VL Value Children Digest.
pose proof(w2n_lt hp) as Bound;destruct Ws as (St & Pad).
assert(A:forall i,i<=168 ->w2n(node+n2w i)%w=w2n node+i) by(intros;apply frame_slot_offset;lia).
assert(Addr:forall i,i<=168 ->i mod 8=0 ->ordinaryDomain(node+n2w i)%w).
{ intros i I Mod;apply heap_word_access;try(rewrite A by lia);try(change(w2n heap_limit) with scratchStart in Lim;lia).
apply aligned_iff;rewrite A by lia;apply aligned_iff in Al;change(w2n node mod 8=0) in Al;change((w2n node+i)mod 8=0);lia. }
set(tag:=tag_at(memory s)node).
set(frame:=saved_branch_cells(memory s)node child tag value vlen).
set(low:=fun a=>branch_metadata node child tag a \/branch_value_sources node value vlen a).
assert(Cases:forall a,low a ->(w2n node+32<=w2n a<=w2n node+168) \/
(exists i,i<16 /\child i<>n2w 0 /\w2n(child i)<=w2n a<=w2n(child i)+16) \/
((n2w 0<+vlen)%w=true /\a=ptr)).
{ intros a [(i & I & [->|[Non [->|[_ ->]]]])|[[<-|[<-|[]]]|[Pos ->]]].
- left;unfold slot_address;rewrite A by lia;lia.
- right;left;exists i;repeat split;auto;lia.
- right;left;exists i;destruct(Children i I Non) as (CS & _);rewrite frame_slot_offset by lia;repeat split;auto;lia.
- left;rewrite A by lia;lia.
- left;rewrite A by lia;lia.
- auto. }
assert(Protected:forall a,low a -> w2n a+8<=w2n hp /\after_workspace st pad a /\
(w2n a<w2n node \/w2n node+32<=w2n a)).
{ intros a Live;destruct(Cases a Live) as [Within|[(i & I & Non & CR)|(Pos & ->)]].
- unfold after_workspace;repeat split;lia.
- destruct(Children i I Non) as (CS & (S & P) & Apart);unfold disjoint_intervals in Apart;unfold after_workspace;repeat split;lia.
- destruct(Value Pos) as (_ & VS & (S & P) & Apart);unfold disjoint_intervals in Apart;unfold after_workspace;repeat split;lia. }
assert(Safe:forall a,cells frame a ->(w2n a<w2n node \/w2n node+32<=w2n a) /\after_workspace st pad a).
{ intros a [M|[V|High]];[specialize(Protected a(or_introl M))|specialize(Protected a(or_intror V))|];unfold after_workspace in *;intuition lia. }
unfold branch_input;fold child tag len value vlen frame.
split;[exact Kind|split;[rewrite D;apply Addr;lia|split;[rewrite D;apply Addr;lia|]]].
split;[intros Pos;exact(proj1(Value Pos))|split;[exact VL|split;[intros a R;exact(proj1(Protected a R))|]]].
split;[intro H;specialize(Safe _ H);rewrite A in Safe by lia;lia|].
split;[intro H;specialize(Safe _ H);rewrite A in Safe by lia;lia|].
split;[intros i I;unfold slot_address;apply Addr;lia|split;[exact As|split;[exact Ap|split;[lia|split;[lia|]]]]].
split;[intros a H [X Y];destruct(Safe _ H) as (_ & S & P);lia|split;[intros a H [X Y];destruct(Safe _ H) as (_ & S & P);lia|]].
intros i I Need;destruct(Digest i I Need) as (Dom & Size & Distinct & ValueApart).
destruct(Children i I (proj1 Need)) as (CS & _ & Apart);unfold disjoint_intervals in Apart.
split;[exact Dom|split;[change heapEnd with 33806089704 in Size;change(dimword 64) with 18446744073709551616;lia|]].
set(a:=(child i+n2w 24)%w);assert(Loc:w2n a=w2n(child i)+24) by(unfold a;apply frame_slot_offset;lia).
intros [M|[V|High]];[pose proof(Cases a(or_introl M)) as R|pose proof(Cases a(or_intror V)) as R|lia];
destruct R as [Own|[(j & J & Non & Site)|(Pos & Eq)]];try lia;
first [destruct(Distinct j J Non) as [E|Disj];[rewrite E in Loc;lia|unfold disjoint_intervals in Disj;lia]|
specialize(ValueApart Pos);unfold disjoint_intervals in ValueApart;subst a;rewrite <-Eq in ValueApart;lia].
Qed.
End Qz5ee.

Module Qz5ef.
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
Import Qz3ef ProtectedGlobal Qz3f0 Qz3aa Qz258.
Import Qz3f1 Qz3f4 Qzcb.
Import Qz3f6 Qz3f5 Qz3f7 Qz3f8 Qz1d1 Qz332 Qz32c Qzaf.
Import Qz3f9 Qz452 Qz455 Qz456.
Import Qz457 Qz458 Qz41f Qz44f.
Import Qz248 Qz459 Qz45e Qz45d Qz428 Qz45c Qz45a Qz15 Qz462 Qz26 Qz45f.
Definition early_calls f:=List.existsb(fun k=>bool_decide(f=k))(map strlit ["mem_init";"sha256_init";"keccak_init";"alloc";"trap_with"]).
Definition trie_scratch_mark (p:prog 64):=match p with
|DecCall k _ f _ _=>bool_decide(k=strlit "mark") && bool_decide(f=strlit "scratch_mark") || bool_decide(k=strlit "nd") && bool_decide(f=strlit "alloc")
|Dec k _ _ _=>bool_decide(k=strlit "k")
|If (Cmp _ (Var Local k) _) _ _=>bool_decide(k=strlit "found")
|_=>false end.
Example early_trie_exclusion:forallb(excluded_entry trie_scratch_mark early_calls)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma skip_early_call {F} a b (s dest:state 64 F) p:
code s=guest_table ->excludes_site trie_scratch_mark early_calls a=true ->trie_scratch_mark p=true ->
reached(Seq a b)s p dest ->exists u,evaluate(a,s)=(None,u) /\reached b u p dest.
Proof.
intros C Early Mark Visit;destruct(reach_first _ _ _ _ Visit) as [(<- & <-)|(q & t & Edge & Tail)];[discriminate|].
inversion Edge;subst.
- pose proof(excluded_reach _ _ early_trie_exclusion _ _ _ _ C Early Tail);congruence.
- eauto.
Qed.
Theorem source_trie_workspace {F} (s u:state 64 F) p:mapped s ->base_addr s=n2w sourceBase ->
trie_scratch_mark p=true ->reached Qz15.entry_call s p u ->
keccak_scratch_layout u sponge_state_address sponge_pad_address sponge_frontier.
Proof.
intros M Base Mark Path;destruct(reach_first _ _ _ _ Path) as [(<- & <-)|(q & t & Edge & Tail)];[discriminate|].
inversion Edge;subst.
match goal with E:Qz1d0.entry_call _ _ _ _ _ _ |- _=>destruct E as (vs & Args & L & _);
unfold lookup_code in L;rewrite(proj1 M),entry_declaration in L;destruct(_ && _)%bool in L;[injection L as <- _ _|discriminate] end.
lazymatch type of Tail with reached _ ?x _ _=>change(reached(function_body guestFn_main)x p u) in Tail end.
rewrite main_scratch_prefix in Tail.
lazymatch type of Tail with reached _ ?x _ _=>set(entry:=x) in Tail end.
assert(C:code entry=guest_table) by exact(proj1 M).
destruct(skip_early_call first_initializer _ entry u p C eq_refl Mark Tail) as (a & Mem & T1).
pose proof(evaluate_code_invariant _ _ _ _ Mem) as Ca;rewrite C in Ca.
destruct(skip_early_call sha_start _ a u p Ca eq_refl Mark T1) as (b & Sha & T2).
pose proof(evaluate_code_invariant _ _ _ _ Sha) as Cb;rewrite Ca in Cb.
destruct(skip_early_call sponge_start _ b u p Cb eq_refl Mark T2) as (c & Sponge & T3).
exact(fixed_runtime_scratch_layout entry a b c M Base Mem Sha Sponge p u T3).
Qed.
Import Qz41e Qz2ef Qz41a.


Import SourceSemantics.
Import Qz5ee.
Local Transparent guest_table.
Local Opaque guestAst.
End Qz5ef.

Module Qz5f0.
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
Import Qz5ef Qz45e Qz45d Qz462 Qz428.
Definition transaction_array_mark(p:prog 64):=match p with DecCall k _ f _ _=>
bool_decide(f=strlit "alloc") && List.existsb(fun name=>bool_decide(name=k))(map strlit ["al_addrs";"al_keys";"txh"])|_=>false end.
Example early_array_exclusion:forallb(excluded_entry transaction_array_mark early_calls)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma skip_before_arrays {F} a b (s dest:state 64 F) p:
code s=guest_table ->excludes_site transaction_array_mark early_calls a=true ->transaction_array_mark p=true ->
reached(Seq a b)s p dest ->exists u,evaluate(a,s)=(None,u) /\reached b u p dest.
Proof.
intros C Early Mark Visit;destruct(reach_first _ _ _ _ Visit) as [(<- & <-)|(q & t & Edge & Tail)];[discriminate|].
inversion Edge;subst.
- pose proof(excluded_reach _ _ early_array_exclusion _ _ _ _ C Early Tail);congruence.
- eauto.
Qed.


Example array_writers_exclusion:forallb(excluded_entry transaction_array_mark writer_family)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
End Qz5f0.

Module Qz5f1.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzf Qzd Qz1d0 Qz1dd Qz248 Qz30f Qz310 Qz312 Qz2c4 Qz33e Qz15 Qz1e2 Qza1.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qz33f Qz340 Qz1dd Qzb.
Import Qz341 Qz342 Qz2e4 Qz1d5 Qz1d1.
Import Qz34d Qz34f Qz1d4 Qz1db.
Import Qz350 Qz351.
Import Qz8e Qz12c Qz352 Qzb0 Qzb4 Qz353 Qzaf Qz9b Qzd7 Qza1 Qz355 Qz4b0 Qzc4 Qz96 Qzd5 Qz1e Qz2e2 Qz348 Qz1d6.
Import Parameters.
Import lemmas.
Import Qz4b1 Qzd9 Qz128.
Import Qz9d Qz4b2 Qz4b6 Qz9c Qzc0 Qz4b5 Qz3c4 Qz3d0 Qz3cf.
Import Qz4b7.
Import Qz4b8.
Import Qz506 Qz1ee Qz3d4 Qz1d9 Qz311 Qz2c1 Qz382 Qz432 Qz258 Qz383 Qzed.
Import Qz99 Qz507 Qz3bb Qz1f2 Qzc1 Qzc8 Qzd2.
Import Qz24e Qz2e3 Qz1f0 Qz209 Qz508 Qz1f4 Qz3cd Qz50a Qz509.
Import Qz50b Qz50c Qz353 Qz255 Qz256 Qz50d Qz34a Qz423 Qz34d.
Import Qz50e Qz1e3.
Import Qz50f.
Import Qz197 Qzc7 Qz19f Qz51e Qz5bf Qz5c2 Qz5c6 Qz5b4 Qz525 Qz5be Qz5c7 Qz5c0 Qz1c0 Qz1a0 Qz51c Qz51f Qz524 Qz1bd.
Import alignment.
Import Qz5cb Qz257 Qz2da Qz55b Qz1b3 Qzc.
Local Opaque guest_table guestAst evaluate.
Import Qz5cc Qz5cd Qzbf.
Import Qz5ce.
Import Qz5bf Qz5c6.
Import Qz5cf Qz432 Qz8b.
Import Qz5d0 Qz5da Qz5ca.


Import Qz5db Qz2ef.
Import Qz5dc Qz5e3.
Import Qz5e8 Qz5e7 Qz3c6 Qz428 Qz422 Qz424 Qz429 Qz5e9 Qz1ba.
Import Qz5ea Qz11 Qz22 Qz5de Qz137.
Import Qz5f0 Qz45e.
Import Qz20 Qz19d Qz96 Qzb Qzb1.
Import asm.
Definition key_copy_body:=match after_listed_rows with
|DecCall _ _ _ _ (Dec _ _ _ (Seq _ (Seq (While _ (Dec _ _ _ (Dec _ _ _ (Dec _ _ _ (Seq (While _ inner) _))))) _)))=>inner|_=>panLang.Skip end.
Definition key_address_expr:=indexed_address(strlit "al_keys")(strlit "k")52.
Definition key_payload_expr:exp 64:=Op Add[Var Local(strlit "al_keys");Panop Mul[Var Local(strlit "k");panLang.Const(n2w 52)];panLang.Const(n2w 20)].
Definition key_copy_sources:=match key_copy_body with Seq(panLang.Call _ _ [_;a;_])(Seq(panLang.Call _ _ [_;b;_])_) =>(a,b)|_=>(panLang.Const(n2w 0),panLang.Const(n2w 0)) end.
Definition bump_named (x:mlstring):prog 64:=panLang.Assign Local x (increment x(n2w 1)).
Example key_copy_shape:key_copy_body=
Seq(copy_call key_address_expr(fst key_copy_sources)(panLang.Const(n2w 20)))
(Seq(copy_call key_payload_expr(snd key_copy_sources)(panLang.Const(n2w 32)))
(Seq(bump_named(strlit "k"))(bump_named(strlit "j")))).
Proof. reflexivity. Qed.
Definition key_cursor_room (keys:word 64)(k:N):=w2n keys+52*k<=heapEnd+32.
Theorem key_copy_iteration {F}(s t:state 64 F) keys k:
mapped s ->has_word s(strlit "al_keys")keys ->has_word s(strlit "k")(n2w k) ->key_cursor_room keys k ->
evaluate(key_copy_body,s)=(None,t) ->
has_word t(strlit "k")(n2w(k+1)) /\key_cursor_room keys(k+1) /\
forall a,w2n a+8<=w2n keys ->memory t a=memory s a.
Proof.
intros M Keys K Room Run;unfold key_cursor_room in *;rewrite key_copy_shape in Run.
destruct(seq_done _ _ _ _ Run) as(u & One & Tail);destruct(seq_done _ _ _ _ Tail) as(v & Two & Rest).
destruct(seq_done _ _ _ _ Rest) as(w & Inc & Next).
set(base:=indexed_word keys(n2w k)52).
assert(B:w2n base=w2n keys+k*52) by(unfold base,indexed_word;rewrite word_mul_n2w;apply frame_slot_offset;change heapEnd with 33806089704 in *;change(dimword 64) with 18446744073709551616 in *;lia).
assert(D:eval s key_address_expr=Some(ValWord base)) by(exact(indexed_eval s _ _ _ _ _ Keys K)).
destruct(Qz19d.copy_call_range s u key_address_expr (fst key_copy_sources) (panLang.Const(n2w 20)) base 20 (proj1 M) D eq_refl eq_refl ltac:(change heapEnd with 33806089704 in *;change(dimword 64) with 18446744073709551616 in *;lia) One) as(Lu & W1).
assert(Du:eval u key_address_expr=Some(ValWord base)) by(apply indexed_eval;unfold has_word;rewrite Lu;assumption).
assert(D2:eval u key_payload_expr=Some(ValWord(base+n2w 20)%w)).
{ unfold key_payload_expr;cbn [eval extra.OPT_MMAP];rewrite Lu;unfold has_word in Keys,K;rewrite Keys,K.
change(Some(ValWord(keys+((n2w k*n2w 52)+(n2w 20+n2w 0)))%w)=Some(ValWord((keys+n2w k*n2w 52)+n2w 20)%w));rewrite(proj1 WORD_ADD_0);rewrite WORD_ADD_ASSOC;reflexivity. }
assert(P:w2n(base+n2w 20)%w=w2n base+20) by(apply frame_slot_offset;change heapEnd with 33806089704 in *;change(dimword 64) with 18446744073709551616 in *;lia).
pose proof(mapped_preserved _ _ _ _ One M) as Mu.
destruct(Qz19d.copy_call_range u v key_payload_expr (snd key_copy_sources) (panLang.Const(n2w 32)) _ 32 (proj1 Mu) D2 eq_refl eq_refl ltac:(change heapEnd with 33806089704 in *;change(dimword 64) with 18446744073709551616 in *;lia) Two) as(Lv & W2).
assert(Writable:writable_base(base+n2w 20)%w).
{ apply NNPP;intro No;pose proof(memcpy_call_requires_destination u key_payload_expr (snd key_copy_sources) _ Mu D2 No) as Fail;unfold fails in Fail;change(evaluate(discard "memcpy" [key_payload_expr;snd key_copy_sources;panLang.Const(n2w 32)],u)=(None,v)) in Two;rewrite Two in Fail;exact Fail. }
unfold writable_base in Writable.
destruct(assignment_state _ _ _ _ Inc) as(kw & Vk & ->);destruct(assignment_state _ _ _ _ Next) as(jw & Vj & ->).
assert(Kv:has_word v(strlit "k")(n2w k)) by(unfold has_word;rewrite Lv,Lu;exact K).
rewrite(increment_eval _ _ _ _ Kv),word_add_n2w in Vk;injection Vk as <-.
split;[apply bind_other;[discriminate|apply bind_same]|split;[lia|]].
intros a Low;change(memory v a=memory s a);rewrite W2,W1 by(left;lia);reflexivity.
Qed.
End Qz5f1.

Module Qz5f2.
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
Import Qz489 Qz343 Qzbf.
Import Qz5cd.
Lemma normal_while_invariant {F}(P:state 64 F->Prop) g body:
ordinary_with_bytes body=true ->(forall s,P s ->P(dec_clock s)) ->
(forall s t,P s ->evaluate(body,s)=(None,t) ->P t) ->
forall s t,P s -> evaluate(While g body,s)=(None,t) ->P t.
Proof.
intros Safe Tick Step s;remember(clock s) as fuel;revert s Heqfuel;induction fuel as[fuel IH] using(well_founded_induction N.lt_wf_0).
intros s -> t Inv Run;rewrite evaluate_eqn in Run;cbn [evaluate_body] in Run.
destruct(eval s g) as[[[w]| | ]|] eqn:G;try discriminate Run.
destruct(negb _) eqn:On in Run;[|injection Run as <-;exact Inv].
destruct(clock s=?0) eqn:Time in Run;[discriminate|apply N.eqb_neq in Time].
rewrite fix_clock_evaluate in Run;destruct(evaluate(body,dec_clock s)) as[[r|]u] eqn:B in Run.
- pose proof(byte_flow_sound body Safe _ _ _ B) as Ord;destruct r;try discriminate;contradiction.
- pose proof(evaluate_clock _ _ _ _ B) as C;change(clock u<=clock s-1) in C.
exact(IH(clock u) ltac:(lia) u eq_refl t (Step _ _ (Tick _ Inv) B) Run).
Qed.
End Qz5f2.

Module Qz5f3.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzf Qzd Qz1d0 Qz1dd Qz248 Qz30f Qz310 Qz312 Qz2c4 Qz33e Qz15 Qz1e2 Qza1.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qz33f Qz340 Qz1dd Qzb.
Import Qz341 Qz342 Qz2e4 Qz1d5 Qz1d1.
Import Qz34d Qz34f Qz1d4 Qz1db.
Import Qz350 Qz351.
Import Qz8e Qz12c Qz352 Qzb0 Qzb4 Qz353 Qzaf Qz9b Qzd7 Qza1 Qz355 Qz4b0 Qzc4 Qz96 Qzd5 Qz1e Qz2e2 Qz348 Qz1d6.
Import Parameters.
Import lemmas.
Import Qz4b1 Qzd9 Qz128.
Import Qz9d Qz4b2 Qz4b6 Qz9c Qzc0 Qz4b5 Qz3c4 Qz3d0 Qz3cf.
Import Qz4b7.
Import Qz4b8.
Import Qz506 Qz1ee Qz3d4 Qz1d9 Qz311 Qz2c1 Qz382 Qz432 Qz258 Qz383 Qzed.
Import Qz99 Qz507 Qz3bb Qz1f2 Qzc1 Qzc8 Qzd2.
Import Qz24e Qz2e3 Qz1f0 Qz209 Qz508 Qz1f4 Qz3cd Qz50a Qz509.
Import Qz50b Qz50c Qz353 Qz255 Qz256 Qz50d Qz34a Qz423 Qz34d.
Import Qz50e Qz1e3.
Import Qz50f.
Import Qz197 Qzc7 Qz19f Qz51e Qz5bf Qz5c2 Qz5c6 Qz5b4 Qz525 Qz5be Qz5c7 Qz5c0 Qz1c0 Qz1a0 Qz51c Qz51f Qz524 Qz1bd.
Import alignment.
Import Qz5cb Qz257 Qz2da Qz55b Qz1b3 Qzc.
Local Opaque guest_table guestAst evaluate.
Import Qz5cc Qz5cd Qzbf.
Import Qz5ce.
Import Qz5bf Qz5c6.
Import Qz5cf Qz432 Qz8b.
Import Qz5d0 Qz5da Qz5ca.


Import Qz5db Qz2ef.
Import Qz5dc Qz5e3.
Import Qz5e8 Qz5e7 Qz3c6 Qz428 Qz422 Qz424 Qz429 Qz5e9 Qz1ba.
Import Qz5ea Qz11 Qz22 Qz5de Qz137.
Import Qz5f0 Qz45e.
Import Qz20 Qz19d Qz96 Qzb Qzb1.
Import asm.
Import Qz5f1 Qz5f2 Qz8a Qz2f5 Qz5e4.
Definition key_outer_body:=match after_listed_rows with DecCall _ _ _ _ (Dec _ _ _ (Seq _ (Seq (While _ row) _)))=>row|_=>panLang.Skip end.
Definition key_outer_guard:=Cmp Less (Var Local(strlit "i"))(Var Local(strlit "nal")):exp 64.
Definition key_inner_guard:=Cmp Less (Var Local(strlit "j"))(Var Local(strlit "ns")):exp 64.
Definition key_area {F}(initial:state 64 F)(keys:word 64)(s:state 64 F):=
mapped s /\has_word s(strlit "al_keys")keys /\(exists k,has_word s(strlit "k")(n2w k) /\key_cursor_room keys k) /\
forall a,w2n a+8<=w2n keys ->memory s a=memory initial a.
Lemma key_area_locals {F}(initial s t:state 64 F) keys:key_area initial keys s ->mapped t ->
FLOOKUP(locals t)(strlit "al_keys")=FLOOKUP(locals s)(strlit "al_keys") ->
FLOOKUP(locals t)(strlit "k")=FLOOKUP(locals s)(strlit "k") ->memory t=memory s ->key_area initial keys t.
Proof. intros(_ & A & (k & K & R) & W) M Ak Kk Mem;split;[exact M|split;[unfold has_word;rewrite Ak;exact A|split;[exists k;unfold has_word;rewrite Kk;auto|intros a L;rewrite Mem;exact(W a L)]]]. Qed.
Lemma inner_keys_safe {F}(initial s t:state 64 F) keys:key_area initial keys s ->
evaluate(While key_inner_guard key_copy_body,s)=(None,t) ->key_area initial keys t.
Proof.
apply(normal_while_invariant (key_area initial keys) key_inner_guard key_copy_body eq_refl (fun _ H=>H)).
intros u v (M & Keys & (k & K & R) & W) Run.
destruct(key_copy_iteration u v keys k M Keys K R Run) as(Kv & Room & Keep).
split;[exact(mapped_preserved _ _ _ _ Run M)|split].
- unfold has_word;rewrite(Qz8e.framed_sound (strlit "al_keys") key_copy_body eq_refl _ _ _ Run Logic.I);exact Keys.
- split;[exists(k+1);auto|intros a L;rewrite Keep by exact L;exact(W a L)].
Qed.
End Qz5f3.

Module Qz5f4.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzf Qzd Qz1d0 Qz1dd Qz248 Qz30f Qz310 Qz312 Qz2c4 Qz33e Qz15 Qz1e2 Qza1.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qz33f Qz340 Qz1dd Qzb.
Import Qz341 Qz342 Qz2e4 Qz1d5 Qz1d1.
Import Qz34d Qz34f Qz1d4 Qz1db.
Import Qz350 Qz351.
Import Qz8e Qz12c Qz352 Qzb0 Qzb4 Qz353 Qzaf Qz9b Qzd7 Qza1 Qz355 Qz4b0 Qzc4 Qz96 Qzd5 Qz1e Qz2e2 Qz348 Qz1d6.
Import Parameters.
Import lemmas.
Import Qz4b1 Qzd9 Qz128.
Import Qz9d Qz4b2 Qz4b6 Qz9c Qzc0 Qz4b5 Qz3c4 Qz3d0 Qz3cf.
Import Qz4b7.
Import Qz4b8.
Import Qz506 Qz1ee Qz3d4 Qz1d9 Qz311 Qz2c1 Qz382 Qz432 Qz258 Qz383 Qzed.
Import Qz99 Qz507 Qz3bb Qz1f2 Qzc1 Qzc8 Qzd2.
Import Qz24e Qz2e3 Qz1f0 Qz209 Qz508 Qz1f4 Qz3cd Qz50a Qz509.
Import Qz50b Qz50c Qz353 Qz255 Qz256 Qz50d Qz34a Qz423 Qz34d.
Import Qz50e Qz1e3.
Import Qz50f.
Import Qz197 Qzc7 Qz19f Qz51e Qz5bf Qz5c2 Qz5c6 Qz5b4 Qz525 Qz5be Qz5c7 Qz5c0 Qz1c0 Qz1a0 Qz51c Qz51f Qz524 Qz1bd.
Import alignment.
Import Qz5cb Qz257 Qz2da Qz55b Qz1b3 Qzc.
Local Opaque guest_table guestAst evaluate.
Import Qz5cc Qz5cd Qzbf.
Import Qz5ce.
Import Qz5bf Qz5c6.
Import Qz5cf Qz432 Qz8b.
Import Qz5d0 Qz5da Qz5ca.


Import Qz5db Qz2ef.
Import Qz5dc Qz5e3.
Import Qz5e8 Qz5e7 Qz3c6 Qz428 Qz422 Qz424 Qz429 Qz5e9 Qz1ba.
Import Qz5ea Qz11 Qz22 Qz5de Qz137.
Import Qz5f0 Qz45e.
Import Qz20 Qz19d Qz96 Qzb Qzb1.
Import asm.
Import Qz5f1 Qz5f2 Qz8a Qz2f5 Qz5e4.
Import Qz5f3.
Definition key_allocation_tail:=match after_listed_rows with DecCall _ _ _ _ b=>b|_=>panLang.Skip end.
Definition fields_after_key_copies:=match key_allocation_tail with Dec _ _ _ (Seq _ (Seq _ rest))=>rest|_=>panLang.Skip end.
End Qz5f4.

Module Qz5f5.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Qzd Qzc4 Qz8b Qz2c0 Qz12c Qz336 Qz9c Qz8e Qz5cc Qz5ce Qz5cf Qz1e3 Qzf Qz34f Qzc7 Qz1d0 Qzb.
Open Scope N_scope.

Import lemmas.
Import asm.
Import Qz5d0 Qz96 Qz1a1 Qzb4 Qz9d Qzb0 Qz79.
Import Qz5db Qz8a Qz22 Qzb1 Qza8 Qz197 Qz1d1 Qz76 Qz5cd Qz1e2 Qz1d4.
Import panProps.
Import Qz5e4 Qz5e5 Qz351 Qz1d0 Qz197.
Import Qz5e9 Qz509 Qz9b Qz1a0.
Import alist.
Definition address_array_bytes:=Panop Mul[increment(strlit "nal")(n2w 1);panLang.Const(n2w 8)]:exp 64.
Definition address_array_allocation:=DecCall(strlit "al_addrs") One(strlit "alloc")[address_array_bytes]address_output_builder.


Example address_array_route:unique_route(binding_tail::address_copy_path)(binding_name "al_keys")address_array_allocation after_listed_rows.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma address_array_reserved {F}(s u:state 64 F) array n:
code s=guest_table ->heap_ptr_at s array ->w2n array<=w2n heap_limit ->
has_word s(strlit "nal")(n2w n) ->(n+1)*8<dimword 64 ->
child_run address_array_allocation s address_output_builder u ->
let stop:=heap_next array(n2w((n+1)*8)) in
has_word u(strlit "al_addrs")array /\w2n array+(n+1)*8<=w2n stop /\w2n stop<=w2n heap_limit /\
memory u=memory s /\globals u=globals s |+ (strlit "heap_ptr",ValWord stop) /\
locals u=locals s |+ (strlit "al_addrs",ValWord array).
Proof.
intros C H Fit Nl Small Edge;destruct(installed_binding_edge _ _ _ _ _ _ _ _ s u address_array_route C Edge) as(pc & ls & rt & ret & z & (vs & A & L & Tick) & Call & ->).
assert(Bytes:eval s address_array_bytes=Some(ValWord(n2w((n+1)*8)))).
{ cbn [address_array_bytes eval extra.OPT_MMAP];rewrite(increment_eval _ _ _ _ Nl);change(Some(ValWord((((n2w n:word 64)+n2w 1)*n2w 8)%w))=Some(ValWord(n2w((n+1)*8))));rewrite word_add_n2w,word_mul_n2w;reflexivity. }
cbn [extra.OPT_MMAP] in A;rewrite Bytes in A;injection A as <-.
unfold lookup_code in L;rewrite C,alloc_lookup_fields in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate].
lazymatch type of Call with evaluate(_,?st)=_=>destruct(heap_alloc_return st z _ ret C eq_refl Call) as(p & Ptr & Space & Lim & -> & Mem & G) end.
change(heap_ptr_at s p) in Ptr;unfold heap_ptr_at in Ptr,H;rewrite H in Ptr;injection Ptr as <-.
specialize(Space Fit);rewrite w2n_n2w,N.mod_small in Space by exact Small.
cbn zeta;split;[apply bind_same|split;[exact Space|split;[exact Lim|split;[exact Mem|split;[exact G|reflexivity]]]]].
Qed.
End Qz5f5.

Module Qz5f6.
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
Import Qz5ef Qz45e Qz45d Qz462 Qz428.
Import Qz4b6 Qz1d4 Qz1e2 Qz5f5 Qz351 Qz50a Qz509 Qz5ea Qz5e9 Qz34f.
Definition environment_mark(p:prog 64):=match p with DecCall k _ f [] _=>bool_decide(f=strlit "te_new")|_=>false end.
Example env_writers_exclusion:forallb(excluded_entry environment_mark writer_family)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Example env_init_exclusion:forallb(excluded_entry environment_mark init_only)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Theorem transaction_environment_heap {F} (s u:state 64 F) p:mapped s ->base_addr s=n2w sourceBase ->
environment_mark p=true ->reached Qz15.entry_call s p u ->heap_in_range u.
Proof.
intros M Base Mark Path;destruct(reach_first _ _ _ _ Path) as [(<- & <-)|(q & t & Edge & Tail)];[discriminate|].
inversion Edge;subst.
match goal with E:Qz1d0.entry_call _ _ _ _ _ _ |- _=>destruct E as (vs & Args & L & _);
unfold lookup_code in L;rewrite(proj1 M),entry_declaration in L;destruct(_ && _)%bool in L;[injection L as <- _ _|discriminate] end.
lazymatch type of Tail with reached _ ?x _ _=>change(reached(Seq first_initializer after_mem_init)x p u) in Tail end.
destruct(reach_first _ _ _ _ Tail) as [(<- & <-)|(q & t & Edge2 & More)];[discriminate|].
inversion Edge2;subst.
- pose proof(excluded_reach environment_mark init_only env_init_exclusion first_initializer (set_locals ls(dec_clock s)) p u (proj1 M) eq_refl More);congruence.
- lazymatch goal with Init:evaluate(first_initializer,?st)=(None,?a) |- _=>
pose proof(first_initializer_arenas st a M Base Init) as (hp & fp & sp & (Ptr & _) & Lo & Hi & _ & _ & _ & Align & _);
pose proof(evaluate_invariants _ _ _ _ Init) as (_ & _ & _ & _ & BaseA & _);
assert(InitRange:heap_in_range a) by(exact(ex_intro _ hp(conj Ptr(conj Lo(conj Hi Align)))));
assert(C:code a=guest_table) by(exact(eq_trans(evaluate_code_invariant _ _ _ _ Init)(proj1 M)));
assert(B:base_addr a=n2w sourceBase) by(exact(eq_trans BaseA Base));
assert(Rel:releases_in_range_from after_mem_init a 0) by
(apply(all_release_values_valid after_mem_init a C post_init_marks);intros lower Sites k sh tail inner Visit Low;
exact(reached_heap_observer after_mem_init a lower C B Sites InitRange post_init_heap_frame _ inner Visit eq_refl Low));
exact(generic_heap_observer after_mem_init a 0 C B Rel environment_mark env_writers_exclusion InitRange post_init_heap_frame p u More Mark (N.le_0_l _)) end.
Qed.
Definition environment_allocation:=match find_binding(strlit "te")tx_body with Some b=>b|_=>panLang.Skip end.
Definition environment_tail:=match environment_allocation with DecCall _ _ _ _ b=>b|_=>panLang.Skip end.
Definition environment_steps:=spine_route (binding_name "al_addrs")environment_tail.
Example environment_to_addresses:unique_route(binding_tail::environment_steps)(binding_name "al_addrs")environment_allocation address_array_allocation /\
spine_check environment_steps (binding_name "al_addrs")(binding_name "al_addrs")environment_tail=true /\slot_route(strlit "te")environment_steps environment_tail=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
End Qz5f6.

Module Qz5f7.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzf Qzd Qz1d0 Qz1dd Qz248 Qz30f Qz310 Qz312 Qz2c4 Qz33e Qz15 Qz1e2 Qza1.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qz33f Qz340 Qz1dd Qzb.
Import Qz341 Qz342 Qz2e4 Qz1d5 Qz1d1.
Import Qz34d Qz34f Qz1d4 Qz1db.
Import Qz350 Qz351.
Import Qz8e Qz12c Qz352 Qzb0 Qzb4 Qz353 Qzaf Qz9b Qzd7 Qza1 Qz355 Qz4b0 Qzc4 Qz96 Qzd5 Qz1e Qz2e2 Qz348 Qz1d6.
Import Parameters.
Import lemmas.
Import Qz4b1 Qz1d9 Qz128.
Import Qz9d Qz1a0 Qz354 Qz355 Qz99 Qz9c Qzd9 Qz9b.
Local Opaque evaluate guest_table.
Theorem new_transaction_environment {F}(s t:state 64 F) ret:code s=guest_table ->
evaluate(function_body guestFn_te_new,s)=(Some(panSem.Return ret),t) ->
exists te,heap_ptr_at s te /\ret=ValWord te /\heap_ptr_at t(heap_next te(n2w 200)) /\
(w2n te<=w2n heap_limit ->w2n te+200<=w2n(heap_next te(n2w 200))).
Proof.
intros C E;destruct(returned_bind_state _ _ _ _ _ _ _ _ E) as(vs & pc & ls & rt & val & u & last & A & L & B & Body & ->).
injection A as <-;unfold lookup_code in L;rewrite C,alloc_lookup_fields in L;destruct(_ && _)%bool in L;[injection L as BP LS RT;subst pc ls rt|discriminate].
lazymatch type of B with evaluate(_,?st)=_=>destruct(heap_alloc_return st u (n2w 200) val C eq_refl B) as(m & Hp & Space & Lim & -> & Mem & G) end.
lazymatch type of Body with evaluate(_,?st)=_=>set(entry:=st) in Body end.
assert(M:has_word entry(strlit "te")m) by(unfold entry,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(call_then_return _ _ _ _ _ _ Body) as(args & p & ls2 & rt2 & val & z & A & L2 & Clear & End).
cbn [extra.OPT_MMAP eval] in A;rewrite M in A;injection A as <-.
pose proof(returned_expression _ _ _ _ End) as V;change(FLOOKUP(locals entry)(strlit "te")=Some ret) in V;rewrite M in V;injection V as <-.
apply return_local_state in End;subst last;exists m;split;[exact Hp|split;[reflexivity|split;[|exact Space]]].
assert(Ce:code entry=guest_table) by exact(eq_trans(evaluate_code_invariant _ _ _ _ B) C).
unfold lookup_code in L2;rewrite Ce,memzero_lookup_region in L2;destruct(_ && _)%bool in L2;[injection L2 as BP LS RT;subst p ls2 rt2|discriminate L2].
lazymatch type of Clear with evaluate(_,?st)=_=>pose proof(memzero_keeps_globals st z _ Ce Clear) as Gz end.
change(FLOOKUP(globals z)(strlit "heap_ptr")=Some(ValWord(heap_next m(n2w 200))));rewrite Gz;change(FLOOKUP(globals u)(strlit "heap_ptr")=Some(ValWord(heap_next m(n2w 200))));rewrite G,FLOOKUP_UPDATE;reflexivity.
Qed.
End Qz5f7.

Module Qz5f8.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzf Qzd Qz1d0 Qz1dd Qz248 Qz30f Qz310 Qz312 Qz2c4 Qz33e Qz15 Qz1e2 Qza1.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qz33f Qz340 Qz1dd Qzb.
Import Qz341 Qz342 Qz2e4 Qz1d5 Qz1d1.
Import Qz34d Qz34f Qz1d4 Qz1db.
Import Qz350 Qz351.
Import Qz8e Qz12c Qz352 Qzb0 Qzb4 Qz353 Qzaf Qz9b Qzd7 Qza1 Qz355 Qz4b0 Qzc4 Qz96 Qzd5 Qz1e Qz2e2 Qz348 Qz1d6.
Import Parameters.
Import lemmas.
Import Qz4b1 Qzd9 Qz128.
Import Qz9d Qz4b2 Qz4b6 Qz9c Qzc0 Qz4b5 Qz3c4 Qz3d0 Qz3cf.
Import Qz4b7.
Import Qz4b8.
Import Qz506 Qz1ee Qz3d4 Qz1d9 Qz311 Qz2c1 Qz382 Qz432 Qz258 Qz383 Qzed.
Import Qz99 Qz507 Qz3bb Qz1f2 Qzc1 Qzc8 Qzd2.
Import Qz24e Qz2e3 Qz1f0 Qz209 Qz508 Qz1f4 Qz3cd Qz50a Qz509.
Import Qz50b Qz50c Qz353 Qz255 Qz256 Qz50d Qz34a Qz423 Qz34d.
Import Qz50e Qz1e3.
Import Qz50f.
Import Qz197 Qzc7 Qz19f Qz51e Qz5bf Qz5c2 Qz5c6 Qz5b4 Qz525 Qz5be Qz5c7 Qz5c0 Qz1c0 Qz1a0 Qz51c Qz51f Qz524 Qz1bd.
Import alignment.
Import Qz5cb Qz257 Qz2da Qz55b Qz1b3 Qzc.
Local Opaque guest_table guestAst evaluate.
Import Qz5cc Qz5cd Qzbf.
Import Qz5ce.
Import Qz5bf Qz5c6.
Import Qz5cf Qz432 Qz8b.
Import Qz5d0 Qz5da Qz5ca.


Import Qz5db Qz2ef.
Import Qz5dc Qz5e3.
Import Qz5e8 Qz5e7 Qz3c6 Qz428 Qz422 Qz424 Qz429 Qz5e9 Qz1ba.
Import Qz5ea Qz11 Qz22 Qz5de Qz137.
Import Qz5f0 Qz45e.
Import Qz20 Qz19d Qz96 Qzb Qzb1.
Import asm.
Import Qz5f1 Qz5f2 Qz8a Qz2f5 Qz5e4.
Import Qz5f3.
Import Qz5f4 Qza8.

Import Qz5f5 Qz5f6 Qz5f7 Qz1e0.
Import Qz2c1 Qzc0.
Definition be_address(off:N):exp 64:=Op Add[Var Global(strlit "be");panLang.Const(n2w off)].
Definition write_beneficiary:=panLang.Store(be_address 32)(panLang.Load One(increment(strlit "hdr")(n2w 24))).
Fixpoint after_beneficiary(p:prog 64):prog 64:=match p with
|Seq(panLang.Store(Op Add[Var Global nm;panLang.Const off]) _) b=>if (w2n off=?32) &&bool_decide(nm=strlit "be") then b else after_beneficiary b
|Seq _ b=>after_beneficiary b|_=>panLang.Skip end.
Definition beneficiary_tail:=after_beneficiary setup_after_alloc.
Definition beneficiary_prefix:=before_mark(before_call "execute_block")beneficiary_tail.
Lemma eval_be_address {F}(s:state 64 F) be off:FLOOKUP(globals s)(strlit "be")=Some(ValWord be) ->
eval s(be_address off)=Some(ValWord(be+n2w off)%w).
Proof. intro H;cbn [be_address eval extra.OPT_MMAP];rewrite H;change(Some(ValWord(be+(n2w off+n2w 0))%w)=Some(ValWord(be+n2w off)%w));rewrite(proj1 WORD_ADD_0);reflexivity. Qed.
Definition beneficiary_safe(p:prog 64):=forall F(s t:state 64 F) be,mapped s ->FLOOKUP(globals s)(strlit "be")=Some(ValWord be) ->
w2n be+120<dimword 64 ->evaluate(p,s)=(None,t) ->globals t=globals s /\memory t(be+n2w 32)%w=memory s(be+n2w 32)%w.
Lemma beneficiary_safe_store off e:40<=off<120 ->beneficiary_safe(panLang.Store(be_address off)e).
Proof. intros L F s t be M B Fit Run;split;[exact(proj2(store_keeps_bindings _ _ _ _ Run))|].
apply(store_above s t (be_address off) e (be+n2w off)%w (w2n be+40) M (eval_be_address s be off B));[rewrite frame_slot_offset by lia;lia|exact Run|rewrite frame_slot_offset by lia;lia].
Qed.
Lemma beneficiary_safe_seq p q:beneficiary_safe p ->beneficiary_safe q ->beneficiary_safe(Seq p q).
Proof. intros P Q F s t be M B Fit Run;destruct(seq_done _ _ _ _ Run) as(u & X & Y);destruct(P F s u be M B Fit X) as(G & W);
destruct(Q F u t be (mapped_preserved _ _ _ _ X M) ltac:(rewrite G;exact B) Fit Y) as(Gt & Wt);split;congruence. Qed.
Lemma beneficiary_prefix_safe:beneficiary_safe beneficiary_prefix.
Proof. repeat first[apply beneficiary_safe_seq|apply beneficiary_safe_store;lia|solve[intros F s t be M B Fit E;change(evaluate(panLang.Skip,s)=(None,t)) in E;rewrite evaluate_eqn in E;injection E as <-;auto]]. Qed.


Theorem beneficiary_at_block_setup {F}(s t:state 64 F) be hdr key:
mapped s ->FLOOKUP(globals s)(strlit "be")=Some(ValWord be) ->has_word s(strlit "hdr")hdr ->
w2n be+120<dimword 64 ->memory s(hdr+n2w 24)%w=panSem.Word key ->
evaluate(Seq write_beneficiary beneficiary_prefix,s)=(None,t) ->FLOOKUP(globals t)(strlit "be")=Some(ValWord be) /\memory t(be+n2w 32)%w=panSem.Word key.
Proof.
intros M B H Fit K Run;destruct(seq_done _ _ _ _ Run) as(u & Put & Rest).
pose proof(proj1(copy_address_value s u _ _ _ _ key (eval_be_address _ _ _ B)(increment_eval _ _ _ _ H) K Put)) as Cell.
pose proof(proj2(store_keeps_bindings _ _ _ _ Put)) as G;assert(Bu:FLOOKUP(globals u)(strlit "be")=Some(ValWord be)) by(rewrite G;exact B).
destruct(beneficiary_prefix_safe F u t be (mapped_preserved _ _ _ _ Put M) Bu Fit Rest) as(Gt & Keep);split;[rewrite Gt;exact Bu|rewrite Keep;exact Cell].
Qed.
End Qz5f8.

Module Qz5f9.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzf Qzd Qz1d0 Qz1dd Qz248 Qz30f Qz310 Qz312 Qz2c4 Qz33e Qz15 Qz1e2 Qza1.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qz33f Qz340 Qz1dd Qzb.
Import Qz341 Qz342 Qz2e4 Qz1d5 Qz1d1.
Import Qz34d Qz34f Qz1d4 Qz1db.
Import Qz350 Qz351.
Import Qz8e Qz12c Qz352 Qzb0 Qzb4 Qz353 Qzaf Qz9b Qzd7 Qza1 Qz355 Qz4b0 Qzc4 Qz96 Qzd5 Qz1e Qz2e2 Qz348 Qz1d6.
Import Parameters.
Import lemmas.
Import Qz4b1 Qzd9 Qz128.
Import Qz9d Qz4b2 Qz4b6 Qz9c Qzc0 Qz4b5 Qz3c4 Qz3d0 Qz3cf.
Import Qz4b7.
Import Qz4b8.
Import Qz506 Qz1ee Qz3d4 Qz1d9 Qz311 Qz2c1 Qz382 Qz432 Qz258 Qz383 Qzed.
Import Qz99 Qz507 Qz3bb Qz1f2 Qzc1 Qzc8 Qzd2.
Import Qz24e Qz2e3 Qz1f0 Qz209 Qz508 Qz1f4 Qz3cd Qz50a Qz509.
Import Qz50b Qz50c Qz353 Qz255 Qz256 Qz50d Qz34a Qz423 Qz34d.
Import Qz50e Qz1e3.
Import Qz50f.
Import Qz197 Qzc7 Qz19f Qz51e Qz5bf Qz5c2 Qz5c6 Qz5b4 Qz525 Qz5be Qz5c7 Qz5c0 Qz1c0 Qz1a0 Qz51c Qz51f Qz524 Qz1bd.
Import alignment.
Import Qz5cb Qz257 Qz2da Qz55b Qz1b3 Qzc.
Local Opaque guest_table guestAst evaluate.
Import Qz5cc Qz5cd Qzbf.
Import Qz5ce.
Import Qz5bf Qz5c6.
Import Qz5cf Qz432 Qz8b.
Import Qz5d0 Qz5da Qz5ca.


Import Qz5db Qz2ef.
Import Qz5dc Qz5e3.
Import Qz5e8 Qz5e7 Qz3c6 Qz428 Qz422 Qz424 Qz429 Qz5e9 Qz1ba.
Import Qz5ea Qz11 Qz22 Qz5de Qz137.
Import Qz5f0 Qz45e.
Import Qz20 Qz19d Qz96 Qzb Qzb1.
Import asm.
Import Qz5f1 Qz5f2 Qz8a Qz2f5 Qz5e4.
Import Qz5f3.
Import Qz5f4 Qza8.

Import Qz5f5 Qz5f6 Qz5f7 Qz1e0.
Import Qz2c1 Qzc0.
Import Qz5f8.
Import Qz3b0.
Definition beneficiary_header_mark(p:prog 64):=match p with Seq(panLang.Store(Op Add[Var Local dst;panLang.Const off])(Op Add[Var Local src;panLang.Const delta])) _=>
bool_decide(dst=strlit "h") && bool_decide(src=strlit "raw") &&(w2n off=?24)&&(w2n delta=?32)|_=>false end.


Definition header_address_site:=match prefix_target beneficiary_header_mark [] byte_tail with Some q=>q|_=>panLang.Skip end.
Definition header_raw_tail:=match payload_header_body with Dec _ _ _ (Dec _ _ _ q)=>q|_=>panLang.Skip end.
Definition before_byte_steps:=spine_route byte_prefix header_raw_tail.
Definition after_byte_steps:=spine_route beneficiary_header_mark byte_tail.
Definition qualified_byte:=path_mark(seq_second::after_byte_steps)beneficiary_header_mark.
Example raw_header_route:unique_route(declaration_tail::declaration_tail::before_byte_steps)qualified_byte payload_header_body (Seq byte_command byte_tail) /\
slot_route(strlit "raw")before_byte_steps header_raw_tail=true /\
unique_route(seq_second::after_byte_steps)beneficiary_header_mark (Seq byte_command byte_tail) header_address_site /\
slot_route(strlit "raw")after_byte_steps byte_tail=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
End Qz5f9.

Module Qz5fa.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzf Qzd Qz1d0 Qz1dd Qz248 Qz30f Qz310 Qz312 Qz2c4 Qz33e Qz15 Qz1e2 Qza1.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qz33f Qz340 Qz1dd Qzb.
Import Qz341 Qz342 Qz2e4 Qz1d5 Qz1d1.
Import Qz34d Qz34f Qz1d4 Qz1db.
Import Qz350 Qz351.
Import Qz8e Qz12c Qz352 Qzb0 Qzb4 Qz353 Qzaf Qz9b Qzd7 Qza1 Qz355 Qz4b0 Qzc4 Qz96 Qzd5 Qz1e Qz2e2 Qz348 Qz1d6.
Import Parameters.
Import lemmas.
Import Qz4b1 Qzd9 Qz128.
Import Qz9d Qz4b2 Qz4b6 Qz9c Qzc0 Qz4b5 Qz3c4 Qz3d0 Qz3cf.
Import Qz4b7.
Import Qz4b8.
Import Qz506 Qz1ee Qz3d4 Qz1d9 Qz311 Qz2c1 Qz382 Qz432 Qz258 Qz383 Qzed.
Import Qz99 Qz507 Qz3bb Qz1f2 Qzc1 Qzc8 Qzd2.
Import Qz24e Qz2e3 Qz1f0 Qz209 Qz508 Qz1f4 Qz3cd Qz50a Qz509.
Import Qz50b Qz50c Qz353 Qz255 Qz256 Qz50d Qz34a Qz423 Qz34d.
Import Qz50e Qz1e3.
Import Qz50f.
Import Qz197 Qzc7 Qz19f Qz51e Qz5bf Qz5c2 Qz5c6 Qz5b4 Qz525 Qz5be Qz5c7 Qz5c0 Qz1c0 Qz1a0 Qz51c Qz51f Qz524 Qz1bd.
Import alignment.
Import Qz5cb Qz257 Qz2da Qz55b Qz1b3 Qzc.
Local Opaque guest_table guestAst evaluate.
Import Qz5cc Qz5cd Qzbf.
Import Qz5ce.
Import Qz5bf Qz5c6.
Import Qz5cf Qz432 Qz8b.
Import Qz5d0 Qz5da Qz5ca.


Import Qz5db Qz2ef.
Import Qz5dc Qz5e3.
Import Qz5e8 Qz5e7 Qz3c6 Qz428 Qz422 Qz424 Qz429 Qz5e9 Qz1ba.
Import Qz5ea Qz11 Qz22 Qz5de Qz137.
Import Qz5f0 Qz45e.
Import Qz20 Qz19d Qz96 Qzb Qzb1.
Import asm.
Import Qz5f1 Qz5f2 Qz8a Qz2f5 Qz5e4.
Import Qz5f3.
Import Qz5f4 Qza8.

Import Qz5f5 Qz5f6 Qz5f7 Qz1e0.
Import Qz2c1 Qzc0.
Import Qz5f8.
Import Qz3b0.
Import Qz5f9 Qz2c0.
Local Definition decoder:=function_body guestFn_decode_payload.
Lemma ssz_failure_never_returns {F}(s t:state 64 F) ret:evaluate(function_body guestFn_ssz_fail,s)<>(Some(panSem.Return ret),t).
Proof.
intro E;change(evaluate(Seq(Raise(strlit "SszErr")(loc "code"))(panLang.Return(panLang.Const(n2w 0))),s)=(Some(panSem.Return ret),t)) in E.
rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite fix_clock_evaluate in E.
rewrite evaluate_eqn in E;cbn [evaluate_body] in E;destruct(FLOOKUP(eshapes s) _),(eval s(loc "code"));try discriminate;destruct(_ && _)%bool;discriminate.
Qed.
Definition payload_length_gate:prog 64:=If(Cmp Lower(loc "len")(panLang.Const(n2w 540)))(discard "ssz_fail"[panLang.Const(n2w 50)])panLang.Skip.
Lemma successful_payload_length {F}(s t:state 64 F) ret n:code s=guest_table ->has_word s(strlit "len")n ->
evaluate(decoder,s)=(Some(panSem.Return ret),t) ->540<=w2n n.
Proof.
intros C Len Run;set(tail:=match decoder with Seq _ q=>q|_=>panLang.Skip end).
change(evaluate(Seq payload_length_gate tail,s)=(Some(panSem.Return ret),t)) in Run.
destruct(returning_sequence payload_length_gate tail s t ret eq_refl Run) as(u & Gate & _).
unfold payload_length_gate,loc in Gate;rewrite evaluate_eqn in Gate;cbn [evaluate_body eval] in Gate;rewrite Len in Gate;cbn [ValWord word_cmp] in Gate;rewrite word_lo_w2n in Gate;change(w2n(n2w 540:word 64)) with 540 in Gate.
destruct(N.ltb_spec(w2n n)540) as[Low|Good] in Gate;[|lia].
change(evaluate(discard "ssz_fail"[panLang.Const(n2w 50)],s)=(None,u)) in Gate.
destruct(ordinary_call_exit _ _ _ _ _ Gate Logic.I) as(vs & pc & ls & rt & val & z & Args & Look & Body & _).
assert(Fn:FLOOKUP guest_table(strlit "ssz_fail")=Some([(strlit "code",One)],(function_body guestFn_ssz_fail,One))) by(vm_compute;reflexivity).
rewrite C in Look;pose proof(Qz1e0.lookup_body _ _ _ _ _ _ _ _ Fn Look) as ->.
exfalso;eapply ssz_failure_never_returns;exact Body.
Qed.
Lemma decoded_beneficiary_range {F}(s t:state 64 F) ret (raw n bound:word 64):
code s=guest_table ->has_word s(strlit "len")n ->evaluate(decoder,s)=(Some(panSem.Return ret),t) ->
w2n raw+w2n n<=w2n bound ->w2n(raw+n2w 32)%w+27<=w2n bound.
Proof. intros C L E Fit;pose proof(successful_payload_length s t ret n C L E);rewrite frame_slot_offset by(pose proof(w2n_lt bound);lia);lia. Qed.
End Qz5fa.

Module Qz5fb.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzf Qzd Qz1d0 Qz1dd Qz248 Qz30f Qz310 Qz312 Qz2c4 Qz33e Qz15 Qz1e2 Qza1.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qz33f Qz340 Qz1dd Qzb.
Import Qz341 Qz342 Qz2e4 Qz1d5 Qz1d1.
Import Qz34d Qz34f Qz1d4 Qz1db.
Import Qz350 Qz351.
Import Qz8e Qz12c Qz352 Qzb0 Qzb4 Qz353 Qzaf Qz9b Qzd7 Qza1 Qz355 Qz4b0 Qzc4 Qz96 Qzd5 Qz1e Qz2e2 Qz348 Qz1d6.
Import Parameters.
Import lemmas.
Import Qz4b1 Qzd9 Qz128.
Import Qz9d Qz4b2 Qz4b6 Qz9c Qzc0 Qz4b5 Qz3c4 Qz3d0 Qz3cf.
Import Qz4b7.
Import Qz4b8.
Import Qz506 Qz1ee Qz3d4 Qz1d9 Qz311 Qz2c1 Qz382 Qz432 Qz258 Qz383 Qzed.
Import Qz99 Qz507 Qz3bb Qz1f2 Qzc1 Qzc8 Qzd2.
Import Qz24e Qz2e3 Qz1f0 Qz209 Qz508 Qz1f4 Qz3cd Qz50a Qz509.
Import Qz50b Qz50c Qz353 Qz255 Qz256 Qz50d Qz34a Qz423 Qz34d.
Import Qz50e Qz1e3.
Import Qz50f.
Import Qz197 Qzc7 Qz19f Qz51e Qz5bf Qz5c2 Qz5c6 Qz5b4 Qz525 Qz5be Qz5c7 Qz5c0 Qz1c0 Qz1a0 Qz51c Qz51f Qz524 Qz1bd.
Import alignment.
Import Qz5cb Qz257 Qz2da Qz55b Qz1b3 Qzc.
Local Opaque guest_table guestAst evaluate.
Import Qz5cc Qz5cd Qzbf.
Import Qz5ce.
Import Qz5bf Qz5c6.
Import Qz5cf Qz432 Qz8b.
Import Qz5d0 Qz5da Qz5ca.


Import Qz5db Qz2ef.
Import Qz5dc Qz5e3.
Import Qz5e8 Qz5e7 Qz3c6 Qz428 Qz422 Qz424 Qz429 Qz5e9 Qz1ba.
Import Qz5ea Qz11 Qz22 Qz5de Qz137.
Import Qz5f0 Qz45e.
Import Qz20 Qz19d Qz96 Qzb Qzb1.
Import asm.
Import Qz5f1 Qz5f2 Qz8a Qz2f5 Qz5e4.
Import Qz5f3.
Import Qz5f4 Qza8.

Import Qz5f5 Qz5f6 Qz5f7 Qz1e0.
Import Qz2c1 Qzc0.
Import Qz5f8.
Import Qz3b0.
Import Qz5f9 Qz2c0.
Import Qzd6.

Import list.
Import option.
Definition expression_fits (bits:N)(e:exp 64):=forall F(s:state 64 F)v,eval s e=Some v ->exists w,v=ValWord w /\w2n w<2^bits.
Lemma or_upper x y bits:0<bits ->x<2^bits ->y<2^bits ->N.lor x y<2^bits.
Proof.
intros B X Y;destruct(N.eq_dec x 0) as[->|Nx];[rewrite N.lor_0_l;exact Y|].
destruct(N.eq_dec y 0) as[->|Ny];[rewrite N.lor_0_r;exact X|].
destruct(N.eq_dec(N.lor x y)0) as[->|Nz];[lia|].
apply(proj2(N.log2_lt_pow2 (N.lor x y) bits ltac:(lia)));rewrite N.log2_lor;apply N.max_lub_lt;[apply(proj1(N.log2_lt_pow2 x bits ltac:(lia))),X|apply(proj1(N.log2_lt_pow2 y bits ltac:(lia))),Y].
Qed.
Lemma bounded_load_byte e:expression_fits 8 (LoadByte e).
Proof.
intros F s v V;cbn [eval] in V;destruct(eval s e) as[[[a]| | ]|] in V;try discriminate V.
destruct(mem_load_byte _ _ _ _) as[x|] in V;try discriminate V;injection V as <-.
exists(w2w x);split;[reflexivity|unfold w2w;rewrite w2n_n2w;pose proof(w2n_lt x) as X;change (w2n x<256) in X;rewrite N.mod_small;[exact X|change(w2n x<18446744073709551616);lia]].
Qed.
Lemma bounded_lsl e bits shift:shift<64 ->expression_fits bits e ->
expression_fits (bits+shift)(panLang.Shift ast.Lsl e (panLang.Const(n2w shift))).
Proof.
intros Small Bound F s v V;cbn [eval] in V;destruct(eval s e) as[x|] eqn:First in V;try discriminate V.
destruct(Bound F s x First) as(w & -> & Fit);change(option.OPTION_MAP ValWord (wordLang.word_sh ast.Lsl w (w2n(n2w shift:word 64)))=Some v) in V;rewrite w2n_n2w,N.mod_small in V by(change(shift<18446744073709551616);lia).
unfold wordLang.word_sh in V;change(dimindex 64) with 64 in V;rewrite (proj2(N.leb_gt _ _) Small) in V;rewrite andb_false_r in V;injection V as <-.
exists(word_lsl w shift);split;[reflexivity|unfold word_lsl;change(dimindex 64-1) with 63;destruct(N.ltb_spec 63 shift);[lia|]].
rewrite w2n_n2w,N.pow_add_r;eapply N.le_lt_trans;[apply N.mod_le;discriminate|apply N.mul_lt_mono_pos_r;[pose proof(N.pow_nonzero 2 shift ltac:(discriminate));lia|exact Fit]].
Qed.
Lemma expression_fits_widen small big e:small<=big ->expression_fits small e ->expression_fits big e.
Proof. intros Le B F s v V;destruct(B F s v V) as(w & -> & W);exists w;split;[reflexivity|eapply N.lt_le_trans;[exact W|apply N.pow_le_mono_r;lia]]. Qed.
Lemma bitwise_or_list {F}(s:state 64 F) bits es:0<bits ->List.Forall(expression_fits bits)es ->
forall ws,extra.OPT_MMAP(eval s)es=Some ws ->exists words0,ws=map ValWord words0 /\
w2n (FOLDR word_or(n2w 0) words0:word 64)<2^bits.
Proof.
intros B All;induction All as[|e es E Rest IH];intros ws V;cbn [extra.OPT_MMAP] in V.
- injection V as <-;exists [];split;[reflexivity|change(0<2^bits);pose proof(N.pow_nonzero 2 bits ltac:(discriminate));lia].
- destruct(eval s e) as[v|] eqn:Ev in V;try discriminate V;destruct(extra.OPT_MMAP(eval s)es) as[tail|] eqn:T in V;try discriminate V;injection V as <-.
destruct(E F s v Ev) as(w & -> & W);destruct(IH tail T) as(words0 & -> & Fold).
exists(w::words0);split;[reflexivity|cbn [FOLDR];unfold word_or at 1;rewrite w2n_n2w;eapply N.le_lt_trans;[apply N.mod_le;discriminate|apply or_upper;assumption]].
Qed.
Lemma bounded_or es bits:0<bits ->List.Forall(expression_fits bits)es ->expression_fits bits(Op Or es).
Proof.
intros B All F s v V;cbn [eval] in V;destruct(extra.OPT_MMAP(eval s)es) as[ws|] eqn:E in V;try discriminate V.
destruct(bitwise_or_list s bits es B All ws E) as(words0 & -> & W).
destruct(EVERY _ _) in V;try discriminate V.
assert(Ids:MAP(fun x:panSem.v 64=>match x with Val(Word w)=>w|_=>ARB end)(map ValWord words0)=words0) by(clear -words0;induction words0 as[|w ws IH];[reflexivity|cbn [MAP map ValWord];f_equal;exact IH]).
rewrite Ids in V;injection V as <-;eexists;split;[reflexivity|exact W].
Qed.
End Qz5fb.

Module Qz5fc.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzf Qzd Qz1d0 Qz1dd Qz248 Qz30f Qz310 Qz312 Qz2c4 Qz33e Qz15 Qz1e2 Qza1.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qz33f Qz340 Qz1dd Qzb.
Import Qz341 Qz342 Qz2e4 Qz1d5 Qz1d1.
Import Qz34d Qz34f Qz1d4 Qz1db.
Import Qz350 Qz351.
Import Qz8e Qz12c Qz352 Qzb0 Qzb4 Qz353 Qzaf Qz9b Qzd7 Qza1 Qz355 Qz4b0 Qzc4 Qz96 Qzd5 Qz1e Qz2e2 Qz348 Qz1d6.
Import Parameters.
Import lemmas.
Import Qz4b1 Qzd9 Qz128.
Import Qz9d Qz4b2 Qz4b6 Qz9c Qzc0 Qz4b5 Qz3c4 Qz3d0 Qz3cf.
Import Qz4b7.
Import Qz4b8.
Import Qz506 Qz1ee Qz3d4 Qz1d9 Qz311 Qz2c1 Qz382 Qz432 Qz258 Qz383 Qzed.
Import Qz99 Qz507 Qz3bb Qz1f2 Qzc1 Qzc8 Qzd2.
Import Qz24e Qz2e3 Qz1f0 Qz209 Qz508 Qz1f4 Qz3cd Qz50a Qz509.
Import Qz50b Qz50c Qz353 Qz255 Qz256 Qz50d Qz34a Qz423 Qz34d.
Import Qz50e Qz1e3.
Import Qz50f.
Import Qz197 Qzc7 Qz19f Qz51e Qz5bf Qz5c2 Qz5c6 Qz5b4 Qz525 Qz5be Qz5c7 Qz5c0 Qz1c0 Qz1a0 Qz51c Qz51f Qz524 Qz1bd.
Import alignment.
Import Qz5cb Qz257 Qz2da Qz55b Qz1b3 Qzc.
Local Opaque guest_table guestAst evaluate.
Import Qz5cc Qz5cd Qzbf.
Import Qz5ce.
Import Qz5bf Qz5c6.
Import Qz5cf Qz432 Qz8b.
Import Qz5d0 Qz5da Qz5ca.


Import Qz5db Qz2ef.
Import Qz5dc Qz5e3.
Import Qz5e8 Qz5e7 Qz3c6 Qz428 Qz422 Qz424 Qz429 Qz5e9 Qz1ba.
Import Qz5ea Qz11 Qz22 Qz5de Qz137.
Import Qz5f0 Qz45e.
Import Qz20 Qz19d Qz96 Qzb Qzb1.
Import asm.
Import Qz5f1 Qz5f2 Qz8a Qz2f5 Qz5e4.
Import Qz5f3.
Import Qz5f4 Qza8.

Import Qz5f5 Qz5f6 Qz5f7 Qz1e0.
Import Qz2c1 Qzc0.
Import Qz5f8.
Import Qz3b0.
Import Qz5f9 Qz2c0.
Import Qzd6.

Import list.
Import Qz5fb.
Definition split_ssz_body:=function_body guestFn_ssz_split_var_list.
Definition split_first_decl:=match declaration_named(strlit "first")split_ssz_body with Some p=>p|_=>panLang.Skip end.
Definition split_first_value:=match split_first_decl with Dec _ _ e _=>e|_=>panLang.Const(n2w 0) end.
Definition split_first_tail:=match split_first_decl with Dec _ _ _ b=>b|_=>panLang.Skip end.
Example installed_split_first:expression_fits 32 split_first_value.
Proof.
apply bounded_or;[reflexivity|].
constructor;[apply (expression_fits_widen 8 32);[lia|apply bounded_load_byte]|].
constructor;[apply (expression_fits_widen (8+8) 32);[lia|apply bounded_lsl;[reflexivity|apply bounded_load_byte]]|].
constructor;[apply (expression_fits_widen (8+16) 32);[lia|apply bounded_lsl;[reflexivity|apply bounded_load_byte]]|].
constructor;[apply (expression_fits_widen (8+24) 32);[lia|apply bounded_lsl;[reflexivity|apply bounded_load_byte]]|constructor].
Qed.
Definition split_count_tail:=match declaration_named(strlit "count")split_first_tail with Some(Dec _ _ _ q)=>q|_=>panLang.Skip end.
Definition split_array_site:=match find_binding(strlit "arr")split_count_tail with Some p=>p|_=>panLang.Skip end.
Definition split_array_mark(p:prog 64):=match p with DecCall k _ f [Panop Mul [Var Local n;panLang.Const stride]] (Dec i _ _ (Dec prev _ _ _))=>
bool_decide(k=strlit "arr")&&bool_decide(f=strlit "alloc")&&bool_decide(n=strlit "count")&&(w2n stride=?16)&&bool_decide(prev=strlit "prev")|_=>false end.
Lemma installed_split_route:unique_route [declaration_tail;seq_second;declaration_tail;seq_second] split_array_mark split_first_decl split_array_site.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem allocated_split_count {F}(start last:state 64 F):code start=guest_table ->
reached Qz15.entry_call start split_array_site last ->
exists count,has_word last(strlit "count")count /\w2n count<1073741824.
Proof.
intros C At;destruct(recover_route _ _ _ _ _ _ installed_split_route C At) as(s & Site & q1 & u & [= <-] & D1 & q2 & v & [= <-] & Guard & q3 & w & [= <-] & D2 & q4 & z & [= <-] & Lim & _ & ->).
inversion D1;subst;inversion Guard;subst;inversion D2;subst;inversion Lim;subst.
lazymatch goal with V:eval s _=Some ?v|-_=>destruct(installed_split_first F s v V) as(first & -> & Small) end.
lazymatch goal with V:eval ?st(panLang.Shift _ _ _)=Some ?v|-_=>
assert(I:has_word st(strlit "first")first) by(unfold has_word;lazymatch goal with G:evaluate(?guard,?u)=(None,st)|-_=>rewrite(Qz8e.framed_sound (strlit "first") guard eq_refl u st _ G Logic.I);apply bind_same end);
cbn [eval] in V;rewrite I in V;injection V as <- end.
exists(word_lsr first 2);split.
- unfold has_word;lazymatch goal with E:evaluate(?guard,_)=(None,?st)|-FLOOKUP(locals ?st)_=_=>rewrite(Qz8e.framed_sound (strlit "count") guard eq_refl _ _ _ E Logic.I);apply bind_same end.
- rewrite w2n_lsr;change(w2n first/4<1073741824);change(w2n first<4294967296) in Small;lia.
Qed.
End Qz5fc.

Module Qz5fd.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzf Qzd Qz1d0 Qz1dd Qz248 Qz30f Qz310 Qz312 Qz2c4 Qz33e Qz15 Qz1e2 Qza1.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qz33f Qz340 Qz1dd Qzb.
Import Qz341 Qz342 Qz2e4 Qz1d5 Qz1d1.
Import Qz34d Qz34f Qz1d4 Qz1db.
Import Qz350 Qz351.
Import Qz8e Qz12c Qz352 Qzb0 Qzb4 Qz353 Qzaf Qz9b Qzd7 Qza1 Qz355 Qz4b0 Qzc4 Qz96 Qzd5 Qz1e Qz2e2 Qz348 Qz1d6.
Import Parameters.
Import lemmas.
Import Qz4b1 Qzd9 Qz128.
Import Qz9d Qz4b2 Qz4b6 Qz9c Qzc0 Qz4b5 Qz3c4 Qz3d0 Qz3cf.
Import Qz4b7.
Import Qz4b8.
Import Qz506 Qz1ee Qz3d4 Qz1d9 Qz311 Qz2c1 Qz382 Qz432 Qz258 Qz383 Qzed.
Import Qz99 Qz507 Qz3bb Qz1f2 Qzc1 Qzc8 Qzd2.
Import Qz24e Qz2e3 Qz1f0 Qz209 Qz508 Qz1f4 Qz3cd Qz50a Qz509.
Import Qz50b Qz50c Qz353 Qz255 Qz256 Qz50d Qz34a Qz423 Qz34d.
Import Qz50e Qz1e3.
Import Qz50f.
Import Qz197 Qzc7 Qz19f Qz51e Qz5bf Qz5c2 Qz5c6 Qz5b4 Qz525 Qz5be Qz5c7 Qz5c0 Qz1c0 Qz1a0 Qz51c Qz51f Qz524 Qz1bd.
Import alignment.
Import Qz5cb Qz257 Qz2da Qz55b Qz1b3 Qzc.
Local Opaque guest_table guestAst evaluate.
Import Qz5cc Qz5cd Qzbf.
Import Qz5ce.
Import Qz5bf Qz5c6.
Import Qz5cf Qz432 Qz8b.
Import Qz5d0 Qz5da Qz5ca.


Import Qz5db Qz2ef.
Import Qz5dc Qz5e3.
Import Qz5e8 Qz5e7 Qz3c6 Qz428 Qz422 Qz424 Qz429 Qz5e9 Qz1ba.
Import Qz5ea Qz11 Qz22 Qz5de Qz137.
Import Qz5f0 Qz45e.
Import Qz20 Qz19d Qz96 Qzb Qzb1.
Import asm.
Import Qz5f1 Qz5f2 Qz8a Qz2f5 Qz5e4.
Import Qz5f3.
Import Qz5f4 Qza8.

Import Qz5f5 Qz5f6 Qz5f7 Qz1e0.
Import Qz2c1 Qzc0.
Import Qz5f8.
Import Qz3b0.
Import Qz5f9 Qz2c0.
Local Definition decoder:=function_body guestFn_decode_payload.
Import Qz5fa Qz270.
Import Qz163 Qz505 Qza2 Qz32e Qz331 Qz332.

Import Qz8b Qz96 Qzc0.
Definition prior_length_address(k:mlstring):exp 64:=Op Add[loc "arr";Panop Mul[Op Sub[Var Local k;panLang.Const(n2w 1)];panLang.Const(n2w 16)];panLang.Const(n2w 8)].
Lemma prior_length_eval {F}(s:state 64 F) k arr j:has_word s(strlit "arr")arr ->has_word s k(n2w j) ->
eval s(prior_length_address k)=Some(ValWord((arr-n2w 8)+n2w(j*16))%w).
Proof.
intros A I;cbn [prior_length_address loc eval extra.OPT_MMAP];rewrite A,I.
change(Some(ValWord(arr+(((n2w j-n2w 1)*n2w 16)+(n2w 8+n2w 0)))%w)=Some(ValWord((arr-n2w 8)+n2w(j*16))%w)).
rewrite <-word_mul_n2w;assert(W:(arr+(((n2w j-n2w 1)*n2w 16)+(n2w 8+n2w 0)))%w=((arr-n2w 8)+n2w j*n2w 16)%w) by stack_removeProof.wring;rewrite W;reflexivity.
Qed.
Definition below_split_array {F}(s t:state 64 F) (arr:word 64):=forall a,w2n a+16<=w2n arr ->memory t a=memory s a.
Lemma prior_length_store {F}(s t:state 64 F) k e arr j:mapped s ->has_word s(strlit "arr")arr ->has_word s k(n2w j) ->
8<=w2n arr<=w2n heap_limit ->j<1073741824 ->evaluate(panLang.Store(prior_length_address k)e,s)=(None,t) ->below_split_array s t arr.
Proof.
intros M A I Range J Run;pose proof(prior_length_eval s k arr j A I) as Addr.
assert(P:w2n(arr-n2w 8)%w=w2n arr-8) by(rewrite word_sub_w2n by(apply WORD_LS;exact(proj1 Range));reflexivity).
intros a Low;apply(store_above s t (prior_length_address k) e _ (w2n arr-8) M Addr);[rewrite frame_slot_offset by(change(w2n heap_limit) with 2952790016 in Range;change(dimword 64) with 18446744073709551616;lia);lia|exact Run|lia].
Qed.
Lemma split_pointer_store {F}(s t:state 64 F) e arr j:mapped s ->has_word s(strlit "arr")arr ->has_word s(strlit "i")(n2w j) ->
w2n arr<=w2n heap_limit ->j<1073741824 ->evaluate(panLang.Store(indexed_address(strlit "arr")(strlit "i")16)e,s)=(None,t) ->below_split_array s t arr.
Proof.
intros M A I Fit J Run;intros a Low;apply(store_above s t (indexed_address(strlit "arr")(strlit "i")16) e _ (w2n arr) M (indexed_eval _ _ _ _ _ _ A I));[unfold indexed_word;rewrite word_mul_n2w,frame_slot_offset by(change(w2n heap_limit) with 2952790016 in Fit;change(dimword 64) with 18446744073709551616;lia);lia|exact Run|lia].
Qed.
End Qz5fd.

Module Qz5fe.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzf Qzd Qz1d0 Qz1dd Qz248 Qz30f Qz310 Qz312 Qz2c4 Qz33e Qz15 Qz1e2 Qza1.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qz33f Qz340 Qz1dd Qzb.
Import Qz341 Qz342 Qz2e4 Qz1d5 Qz1d1.
Import Qz34d Qz34f Qz1d4 Qz1db.
Import Qz350 Qz351.
Import Qz8e Qz12c Qz352 Qzb0 Qzb4 Qz353 Qzaf Qz9b Qzd7 Qza1 Qz355 Qz4b0 Qzc4 Qz96 Qzd5 Qz1e Qz2e2 Qz348 Qz1d6.
Import Parameters.
Import lemmas.
Import Qz4b1 Qzd9 Qz128.
Import Qz9d Qz4b2 Qz4b6 Qz9c Qzc0 Qz4b5 Qz3c4 Qz3d0 Qz3cf.
Import Qz4b7.
Import Qz4b8.
Import Qz506 Qz1ee Qz3d4 Qz1d9 Qz311 Qz2c1 Qz382 Qz432 Qz258 Qz383 Qzed.
Import Qz99 Qz507 Qz3bb Qz1f2 Qzc1 Qzc8 Qzd2.
Import Qz24e Qz2e3 Qz1f0 Qz209 Qz508 Qz1f4 Qz3cd Qz50a Qz509.
Import Qz50b Qz50c Qz353 Qz255 Qz256 Qz50d Qz34a Qz423 Qz34d.
Import Qz50e Qz1e3.
Import Qz50f.
Import Qz197 Qzc7 Qz19f Qz51e Qz5bf Qz5c2 Qz5c6 Qz5b4 Qz525 Qz5be Qz5c7 Qz5c0 Qz1c0 Qz1a0 Qz51c Qz51f Qz524 Qz1bd.
Import alignment.
Import Qz5cb Qz257 Qz2da Qz55b Qz1b3 Qzc.
Local Opaque guest_table guestAst evaluate.
Import Qz5cc Qz5cd Qzbf.
Import Qz5ce.
Import Qz5bf Qz5c6.
Import Qz5cf Qz432 Qz8b.
Import Qz5d0 Qz5da Qz5ca.


Import Qz5db Qz2ef.
Import Qz5dc Qz5e3.
Import Qz5e8 Qz5e7 Qz3c6 Qz428 Qz422 Qz424 Qz429 Qz5e9 Qz1ba.
Import Qz5ea Qz11 Qz22 Qz5de Qz137.
Import Qz5f0 Qz45e.
Import Qz20 Qz19d Qz96 Qzb Qzb1.
Import asm.
Import Qz5f1 Qz5f2 Qz8a Qz2f5 Qz5e4.
Import Qz5f3.
Import Qz5f4 Qza8.

Import Qz5f5 Qz5f6 Qz5f7 Qz1e0.
Import Qz2c1 Qzc0.
Import Qz5f8.
Import Qz3b0.
Import Qz5f9 Qz2c0.
Local Definition decoder:=function_body guestFn_decode_payload.
Import Qz5fa Qz270.
Import Qz163 Qz505 Qza2 Qz32e Qz331 Qz332.

Import Qz8b Qz96 Qzc0.
Import Qz76 Qz5fc Qz5fd Qz5e5.
Definition split_after_reserve:=match split_array_site with DecCall _ _ _ _ b=>b|_=>panLang.Skip end.
Definition split_row:=match split_after_reserve with Dec _ _ _ (Dec _ _ _ (Seq (While _ row) _))=>row|_=>panLang.Skip end.
Definition split_loop_test:=Cmp Less(loc "i")(loc "count"):exp 64.
Definition previous_length_store:=panLang.Store(prior_length_address(strlit "i"))(Op Sub[loc "o";loc "prev"]).
Definition if_previous:prog 64:=If(Cmp Less(panLang.Const(n2w 0))(loc "i"))previous_length_store panLang.Skip.
Definition put_split_pointer:=panLang.Store(indexed_address(strlit "arr")(strlit "i")16)(Op Add[loc "p";loc "o"]).
Definition split_guard:=match split_row with Dec _ _ _ (Seq g _)=>g|_=>panLang.Skip end.
Definition split_offset:=match split_row with Dec _ _ e _=>e|_=>panLang.Const(n2w 0) end.
Lemma split_row_shape:split_row=Dec(strlit "o") One split_offset(Seq split_guard(Seq if_previous(Seq put_split_pointer(Seq(panLang.Assign Local(strlit "prev")(loc "o"))(panLang.Assign Local(strlit "i")(increment(strlit "i")(n2w 1))))))).
Proof. reflexivity. Qed.
Lemma previous_write_prefix {F}(s t:state 64 F) arr j:mapped s ->has_word s(strlit "arr")arr ->has_word s(strlit "i")(n2w j) ->
8<=w2n arr<=w2n heap_limit ->j<1073741824 ->evaluate(if_previous,s)=(None,t) ->below_split_array s t arr.
Proof.
intros M A I Fit J E;unfold if_previous in E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E;destruct(eval s(Cmp Less(panLang.Const(n2w 0))(loc "i"))) as[[[w]| | ]|] in E;try discriminate E.
destruct(negb _) in E;[exact(prior_length_store s t _ _ arr j M A I Fit J E)|rewrite evaluate_eqn in E;injection E as <-;intros a _;reflexivity].
Qed.
Theorem split_row_prefix {F}(s t:state 64 F) arr j:mapped s ->has_word s(strlit "arr")arr ->has_word s(strlit "i")(n2w j) ->
8<=w2n arr<=w2n heap_limit ->j<1073741824 ->evaluate(split_row,s)=(None,t) ->
below_split_array s t arr /\has_word t(strlit "i")(n2w(j+1)).
Proof.
intros M A I Fit J Run;pose proof Run as Orig;rewrite split_row_shape in Run.
destruct(normal_decl _ _ _ _ _ _ Run) as(o & last & Ov & Body & ->).
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st) in Body end.
destruct(seq_done _ _ _ _ Body) as(u & Check & Rest);destruct(seq_done _ _ _ _ Rest) as(v & Maybe & R);destruct(seq_done _ _ _ _ R) as(z & Put & Bumps).
assert(Me:mapped en) by exact M.
pose proof(arithmetic_read_only_sound _ (arithmetic_functions_sound 3) split_guard eq_refl en u _ (proj1 Me) Check) as Data.
assert(Ae:has_word en(strlit "arr")arr) by(apply bind_other;[discriminate|exact A]);assert(Ie:has_word en(strlit "i")(n2w j)) by(apply bind_other;[discriminate|exact I]).
assert(Au:has_word u(strlit "arr")arr) by(unfold has_word;rewrite(Qz8e.framed_sound _ split_guard eq_refl _ _ _ Check Logic.I);exact Ae).
assert(Iu:has_word u(strlit "i")(n2w j)) by(unfold has_word;rewrite(Qz8e.framed_sound _ split_guard eq_refl _ _ _ Check Logic.I);exact Ie).
assert(Av:has_word v(strlit "arr")arr) by(unfold has_word;rewrite(Qz8e.framed_sound _ if_previous eq_refl _ _ _ Maybe Logic.I);exact Au).
assert(Iv:has_word v(strlit "i")(n2w j)) by(unfold has_word;rewrite(Qz8e.framed_sound _ if_previous eq_refl _ _ _ Maybe Logic.I);exact Iu).
pose proof(mapped_preserved _ _ _ _ Check Me) as Mu;pose proof(previous_write_prefix u v arr j Mu Au Iu Fit J Maybe) as P.
pose proof(split_pointer_store v z _ arr j (mapped_preserved _ _ _ _ Maybe Mu) Av Iv (proj2 Fit) J Put) as W.
destruct(seq_done _ _ _ _ Bumps) as(y & Prev & Next);destruct(assignment_state _ _ _ _ Prev) as(pv & Pv & ->);destruct(assignment_state _ _ _ _ Next) as(iv & Iv0 & ->).
split.
- intros a Low;change(memory z a=memory s a);rewrite W,P by exact Low;pose proof(f_equal fst Data) as D;change(memory u=memory s) in D;rewrite D;reflexivity.
- pose proof(nested_stride_sound (strlit "i") split_row 1 eq_refl s _ I) as N;rewrite Orig in N;rewrite word_add_n2w in N;exact N.
Qed.
End Qz5fe.

Module Qz5ff.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzf Qzd Qz1d0 Qz1dd Qz248 Qz30f Qz310 Qz312 Qz2c4 Qz33e Qz15 Qz1e2 Qza1.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qz33f Qz340 Qz1dd Qzb.
Import Qz341 Qz342 Qz2e4 Qz1d5 Qz1d1.
Import Qz34d Qz34f Qz1d4 Qz1db.
Import Qz350 Qz351.
Import Qz8e Qz12c Qz352 Qzb0 Qzb4 Qz353 Qzaf Qz9b Qzd7 Qza1 Qz355 Qz4b0 Qzc4 Qz96 Qzd5 Qz1e Qz2e2 Qz348 Qz1d6.
Import Parameters.
Import lemmas.
Import Qz4b1 Qzd9 Qz128.
Import Qz9d Qz4b2 Qz4b6 Qz9c Qzc0 Qz4b5 Qz3c4 Qz3d0 Qz3cf.
Import Qz4b7.
Import Qz4b8.
Import Qz506 Qz1ee Qz3d4 Qz1d9 Qz311 Qz2c1 Qz382 Qz432 Qz258 Qz383 Qzed.
Import Qz99 Qz507 Qz3bb Qz1f2 Qzc1 Qzc8 Qzd2.
Import Qz24e Qz2e3 Qz1f0 Qz209 Qz508 Qz1f4 Qz3cd Qz50a Qz509.
Import Qz50b Qz50c Qz353 Qz255 Qz256 Qz50d Qz34a Qz423 Qz34d.
Import Qz50e Qz1e3.
Import Qz50f.
Import Qz197 Qzc7 Qz19f Qz51e Qz5bf Qz5c2 Qz5c6 Qz5b4 Qz525 Qz5be Qz5c7 Qz5c0 Qz1c0 Qz1a0 Qz51c Qz51f Qz524 Qz1bd.
Import alignment.
Import Qz5cb Qz257 Qz2da Qz55b Qz1b3 Qzc.
Local Opaque guest_table guestAst evaluate.
Import Qz5cc Qz5cd Qzbf.
Import Qz5ce.
Import Qz5bf Qz5c6.
Import Qz5cf Qz432 Qz8b.
Import Qz5d0 Qz5da Qz5ca.


Import Qz5db Qz2ef.
Import Qz5dc Qz5e3.
Import Qz5e8 Qz5e7 Qz3c6 Qz428 Qz422 Qz424 Qz429 Qz5e9 Qz1ba.
Import Qz5ea Qz11 Qz22 Qz5de Qz137.
Import Qz5f0 Qz45e.
Import Qz20 Qz19d Qz96 Qzb Qzb1.
Import asm.
Import Qz5f1 Qz5f2 Qz8a Qz2f5 Qz5e4.
Import Qz5f3.
Import Qz5f4 Qza8.

Import Qz5f5 Qz5f6 Qz5f7 Qz1e0.
Import Qz2c1 Qzc0.
Import Qz5f8.
Import Qz3b0.
Import Qz5f9 Qz2c0.
Local Definition decoder:=function_body guestFn_decode_payload.
Import Qz5fa Qz270.
Import Qz163 Qz505 Qza2 Qz32e Qz331 Qz332.

Import Qz8b Qz96 Qzc0.
Import Qz76 Qz5fc Qz5fd Qz5e5.
Import Qz5fe Qz5cd.
Lemma split_guard_value {F}(s:state 64 F) j n:has_word s(strlit "i")(n2w j) ->has_word s(strlit "count")(n2w n) ->
j<=n ->n<1073741824 ->eval s split_loop_test=Some(ValWord(if j<?n then n2w 1 else n2w 0)).
Proof.
intros I C Le Small;cbn [split_loop_test loc eval];rewrite I,C;cbn [ValWord word_cmp];rewrite word_lt_Zs;unfold Zs.
change(INT_MIN 64) with 9223372036854775808;rewrite !w2n_n2w;repeat rewrite N.mod_small by(change(dimword 64) with 18446744073709551616;lia).
destruct(N.leb_spec 9223372036854775808 j);[lia|];destruct(N.leb_spec 9223372036854775808 n);[lia|].
destruct(Z.ltb_spec (Z.of_N j)(Z.of_N n)),(N.ltb_spec j n);try lia;reflexivity.
Qed.
Theorem split_loop_prefix {F} arr n:forall j(s t:state 64 F),mapped s ->has_word s(strlit "arr")arr ->
has_word s(strlit "i")(n2w j) ->has_word s(strlit "count")(n2w n) ->8<=w2n arr<=w2n heap_limit ->
j<=n ->n<1073741824 ->evaluate(While split_loop_test split_row,s)=(None,t) ->below_split_array s t arr.
Proof.
intros j s;remember(clock s) as fuel;revert j s Heqfuel;induction fuel as[fuel IH] using(well_founded_induction N.lt_wf_0).
intros j s -> t M A I C Fit J N Run;rewrite evaluate_eqn in Run;cbn [evaluate_body] in Run;rewrite(split_guard_value s j n I C J N) in Run.
destruct(N.ltb_spec j n) as[Lt|Done] in Run.
2:{ cbn in Run;injection Run as <-;intros a _;reflexivity. }
cbn [ValWord negb] in Run;change(bool_decide((n2w 1:word 64)=n2w 0)) with false in Run;cbn [negb] in Run.
destruct(clock s=?0) eqn:Tick in Run;[discriminate|apply N.eqb_neq in Tick];rewrite fix_clock_evaluate in Run.
destruct(evaluate(split_row,dec_clock s)) as[[r|]u] eqn:Row in Run.
{ pose proof(byte_flow_sound split_row eq_refl _ _ _ Row) as Flow;destruct r;try discriminate;contradiction. }
destruct(split_row_prefix (dec_clock s) u arr j M A I Fit ltac:(lia) Row) as(W & Id).
assert(Au:has_word u(strlit "arr")arr) by(unfold has_word;rewrite(Qz8e.framed_sound (strlit "arr") split_row eq_refl _ _ _ Row Logic.I);exact A).
assert(Cu:has_word u(strlit "count")(n2w n)) by(unfold has_word;rewrite(Qz8e.framed_sound (strlit "count") split_row eq_refl _ _ _ Row Logic.I);exact C).
pose proof(evaluate_clock _ _ _ _ Row) as Time;change(clock u<=clock s-1) in Time.
pose proof(IH(clock u) ltac:(lia) (j+1) u eq_refl t (mapped_preserved _ _ _ _ Row M) Au Id Cu Fit ltac:(lia) N Run) as Rest.
intros a L;exact(eq_trans(Rest a L)(W a L)).
Qed.
End Qz5ff.
