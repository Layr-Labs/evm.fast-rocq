From Candidate Require Import ProofBatch0068 ProofBatch0044 ProofBatch0063 ProofBatch0004 ProofBatch0007 ProofBatch0000 ProofBatch0024 ProofBatch0045 ProofBatch0029 ProofBatch0046 ProofBatch0010 ProofBatch0025 ProofBatch0038 ProofBatch0059 ProofBatch0051 ProofBatch0002 ProofBatch0058 ProofBatch0028 ProofBatch0050 ProofBatch0011 ProofBatch0006 ProofBatch0067 ProofBatch0012 ProofBatch0014 ProofBatch0003 ProofBatch0039 ProofBatch0060 ProofBatch0056 ProofBatch0027 ProofBatch0032 ProofBatch0021 ProofBatch0034 ProofBatch0023 ProofBatch0022 ProofBatch0035 ProofBatch0013 ProofBatch0048 ProofBatch0040 ProofBatch0005 ProofBatch0036 ProofBatch0042 ProofBatch0052 ProofBatch0030 ProofBatch0053 ProofBatch0055 ProofBatch0037 ProofBatch0054 ProofBatch0062 ProofBatch0057 ProofBatch0066 ProofBatch0043 ProofBatch0064 ProofBatch0001 ProofBatch0009 ProofBatch0061 ProofBatch0041 ProofBatch0031 ProofBatch0049 ProofBatch0008 ProofBatch0016 ProofBatch0026 ProofBatch0065.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.pancake Require panLang.
From Galette.cakeml.pancake.semantics Require panSem panProps.
From InitE.Guest Require Ast.
From InitE.InitE Require Parameters SourceSemantics.
From Galette.cakeml.compiler.encoders.asm Require asm.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.HOL.src.list.src Require list.
From Galette.HOL.src.list.src.list Require extra.
From Stdlib Require ZArith.
From Stdlib.Sorting Require Permutation.
From Galette.HOL.src.coretypes Require option.

Module Qz1500.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Parameters.
Import Qz14ff Qz8ad Qz1490 Qz14ac Qz14cd Qz123d Qz148f Qz81 Qze1 Qz1e Qz18 Qz31e Qz921 Qz3b8 Qz1 Qz5 Qz3 Qz935.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Local Example setter_decl:FLOOKUP guest_table(strlit "mpt_set")=Some(
[(strlit "m",One);(strlit "key",One);(strlit "klen",One);(strlit "vptr",One);(strlit "vlen",One)],(setter_body,One)).
Proof. vm_compute;reflexivity. Qed.

Import Qz9ac.
Theorem returning_zero_setter_call_words {F}(start caller last:state 64 F) kind m address keylen body ls rt ret
h hp out root sec live kinds end_ low:
let args:=[Var Local m;address;keylen;panLang.Const(n2w 0);panLang.Const(n2w 0)] in
key_workspace_end out<=low ->low<=w2n hp ->mapped start ->base_addr start=n2w sourceBase ->checked_live_saved_pairs start ->reached Qz1e.entry_call start(Call kind(strlit "mpt_set")args)caller ->
Qz81.entry_call caller(strlit "mpt_set")args body ls rt ->
evaluate(body,set_locals ls(dec_clock caller))=(Some(panSem.Return ret),last) ->
has_word caller m h ->
witness_path_graph_at caller h hp out root sec live kinds ->w2n h<end_ ->end_<=w2n hp ->
witness_paths caller(w2n hp)(OutsideInterval low (w2n h)end_)live kinds ->
exists next r more ks,witness_path_graph_at last h next out r sec more ks /\
witness_paths last(w2n next)(OutsideInterval low (w2n h)end_)more ks /\
ins_grown hp live kinds next more ks /\
forall w,key_workspace_end out<=w2n w ->w2n w+8<=w2n hp ->w<>h ->~live_node_cell live kinds w ->memory last w=memory caller w.
Proof.
intros args FloorBound Below M B Sites At Enter Run H Graph Gap Fit Paths.
pose proof(path_code _ _ (proj1 M) _ _ At)as C.
destruct(checked_scalar_call_argument caller _ args body ls rt _ _ _ 0%nat _ _ C Enter setter_decl eq_refl eq_refl)
as(handle & -> & Handle & Hm).
destruct(checked_scalar_call_argument caller _ args _ ls rt _ _ _ 3%nat _ _ C Enter setter_decl eq_refl eq_refl)
as(ptr & _ & Pointer & Vp).
destruct(checked_scalar_call_argument caller _ args _ ls rt _ _ _ 4%nat _ _ C Enter setter_decl eq_refl eq_refl)
as(size & _ & Size & Vn).
change(FLOOKUP(locals caller)m=Some(ValWord handle))in Handle;rewrite H in Handle;injection Handle as <-.
injection Pointer as <-. injection Size as <-.
refine(zero_setter_graph_and_words start (set_locals ls(dec_clock caller))last h hp out root sec live kinds end_ ret low FloorBound Below
M B Sites _ Hm Vp Vn Graph Gap Fit Paths Run).
exact(reached_child _ _ _ _ _ _ At(called_run kind _ args caller _ ls rt Enter)).
Qed.
Theorem returning_zero_setter_call_floor {F}(start caller last:state 64 F) kind m address keylen body ls rt ret
h hp out root sec live kinds end_ low:
let args:=[Var Local m;address;keylen;panLang.Const(n2w 0);panLang.Const(n2w 0)] in
key_workspace_end out<=low ->low<=w2n hp ->mapped start ->base_addr start=n2w sourceBase ->checked_live_saved_pairs start ->reached Qz1e.entry_call start(Call kind(strlit "mpt_set")args)caller ->
Qz81.entry_call caller(strlit "mpt_set")args body ls rt ->
evaluate(body,set_locals ls(dec_clock caller))=(Some(panSem.Return ret),last) ->
has_word caller m h ->
witness_path_graph_at caller h hp out root sec live kinds ->w2n h<end_ ->end_<=w2n hp ->
witness_paths caller(w2n hp)(OutsideInterval low (w2n h)end_)live kinds ->
exists next r more ks,witness_path_graph_at last h next out r sec more ks /\
witness_paths last(w2n next)(OutsideInterval low (w2n h)end_)more ks /\
ins_grown hp live kinds next more ks.
Proof.
intros args Floor Below M B Sites At Enter Run H Graph Gap Fit Paths.
destruct(returning_zero_setter_call_words start caller last kind m address keylen body ls rt ret h hp out root sec live kinds end_ low Floor Below M B Sites At Enter Run H Graph Gap Fit Paths)as(n & r & l & k & G & P & Growth & _).
exists n,r,l,k;auto.
Qed.
Theorem returning_zero_setter_call {F}(start caller last:state 64 F) kind m address keylen body ls rt ret
h hp out root sec live kinds end_:
let args:=[Var Local m;address;keylen;panLang.Const(n2w 0);panLang.Const(n2w 0)] in
mapped start ->base_addr start=n2w sourceBase ->checked_live_saved_pairs start ->reached Qz1e.entry_call start(Call kind(strlit "mpt_set")args)caller ->
Qz81.entry_call caller(strlit "mpt_set")args body ls rt ->
evaluate(body,set_locals ls(dec_clock caller))=(Some(panSem.Return ret),last) ->
has_word caller m h ->
witness_path_graph_at caller h hp out root sec live kinds ->w2n h<end_ ->end_<=w2n hp ->
witness_paths caller(w2n hp)(OutsideInterval(key_workspace_end out)(w2n h)end_)live kinds ->
exists next r more ks,witness_path_graph_at last h next out r sec more ks /\
witness_paths last(w2n next)(OutsideInterval(key_workspace_end out)(w2n h)end_)more ks /\
ins_grown hp live kinds next more ks.
Proof.
intros args M B Sites At Enter Run H Graph.
pose proof Graph as(_ & _ & Room & Low & _).
exact(returning_zero_setter_call_floor start caller last kind m address keylen body ls rt ret h hp out root sec live kinds end_ _ (N.le_refl _) ltac:(lia) M B Sites At Enter Run H Graph).
Qed.
End Qz1500.

Module Qz1501.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Parameters.
Import Qz14ec Qz14d6 Qz14d5 Qz14d4 Qz14b2 Qz14b0 Qz14fc Qz159 Qz14e1 Qz14df Qz14de Qz14ed Qz14db Qz14e0 Qz14d3 Qz14f5 Qz14f4 Qz14f2 Qz14ef Qz951 Qz1490 Qz148f Qz14fb Qz14ac Qz935 Qz1492 Qz1494 Qz330 Qz5d5 Qz81 Qze1 Qz1010 Qz18 Qz1e Qze3 Qz31e Qz5 Qz3 Qz101e Qzc14 Qz1 Qz1218 Qz4f.
Import Qz1500 Qz8ad Qzfbb Qz380.
Open Scope N_scope.
Local Abbreviation replay:=(function_body guestFn_compute_state_root).
Theorem normal_account_deletion {F}(start en s:state 64 F)h out sec:
mapped start ->base_addr start=n2w sourceBase ->checked_live_saved_pairs start ->
reached Qz1e.entry_call start replay en ->lreach replay en account_tail s ->has_word s(strlit "state_mpt")h ->
normal_region_phrase account_tail s(fun st=>account_loop_graph st h out sec)account_delete_site.
Proof.
intros M B Sites Outer Visit H caller t At(hp & root & live & kinds & Graph & Paths)Run.
destruct(call_none _ _ _ _ Run)as(body & ls & rt & ret & last & Enter & Exec & ->).
assert(Reached:reached Qz1e.entry_call start account_delete_site caller).
{ eapply reached_trans;[exact Outer|]. eapply reached_trans;apply lreach_reached;[exact Visit|exact At]. }
assert(Handle:has_word caller(strlit "state_mpt")h).
{ unfold has_word;rewrite(lreach_lkeep _ _ _ _ _ (proj2 ProofBatch0068.Qz14d5.account_checked)At);exact H. }
pose proof(proj1(proj2(proj2 Graph)))as Room.
destruct(returning_zero_setter_call start caller last (Some(None,None))(strlit "state_mpt")(Var Local(strlit "addr3"))(panLang.Const(n2w 20))
body ls rt ret h hp out root sec live kinds(w2n h+16)
M B Sites Reached Enter Exec Handle Graph ltac:(lia) Room Paths)
as(next & r & more & ks & End & Safe & _).
exists next,r,more,ks;exact(conj End Safe).
Qed.
End Qz1501.

Module Qz1502.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz3 Qzc20 Qz40 Qz55 Qze1 Qz81 Qz54 Qz14b Qz148a Qze3 Qz5 Qzbcb Qz173.

Open Scope N_scope.
Local Opaque evaluate guest_table.
Local Definition loc x:=Var Local(strlit x):exp 64.
Local Abbreviation cached_root:=(function_body guestFn_cache_get_root).

Local Definition read_cached_root:prog 64:=
DecCall(strlit "r")One(strlit "ws_storage_root_of")[loc "addr"](panLang.Return(loc "r")).
Local Definition cache_root_tail:prog 64:=
Seq(If(Cmp Equal(loc "has")(Const(n2w 0)))(panLang.Return(Var Global(strlit "empty_trie_root")))Skip)read_cached_root.

Local Example storage_root_frame_shape:
storage_root_body=DecCall(strlit "a")One(strlit "ws_get_account_optional")[loc "addr"]storage_root_tail.
Proof. reflexivity. Qed.

Local Example cache_root_frame_shape:
cached_root=DecCall(strlit "has")One(strlit "htab_has")[loc "cache";loc "addr"]cache_root_tail.
Proof. reflexivity. Qed.

Local Example storage_frame_decls:
FLOOKUP guest_table(strlit "ws_get_account_optional")=
Some([(strlit "addr",One)],(optional_account_body,One)) /\
FLOOKUP guest_table(strlit "ws_storage_root_of")=
Some([(strlit "addr",One)],(storage_root_body,One)).
Proof. vm_compute;split;reflexivity. Qed.

Local Lemma pure_state_frame {F}(s t:state 64 F)p r:
read_only(fun _=>false)p=true ->code s=guest_table ->
evaluate(p,s)=(r,t) ->state_frame t=state_frame s.
Proof.
intros Checked Code Run.
exact(pure_frame p Checked s t r Code Run).
Qed.

Definition optional_account_frame {F}(root:prog 64)(start:state 64 F)(P:state 64 F->Prop):Prop:=
forall en fin ret,reached root start optional_account_body en ->
evaluate(optional_account_body,en)=(Some(panSem.Return ret),fin) ->P en ->P fin.

Theorem storage_root_state_frame {F}(s t:state 64 F)ret(P:state 64 F->Prop):
code s=guest_table ->
(forall a b,state_frame b=state_frame a ->P a ->P b) ->
optional_account_frame storage_root_body s P ->
P s ->evaluate(storage_root_body,s)=(Some(panSem.Return ret),t) ->P t.
Proof.
intros Code Frame Optional Own Run;rewrite storage_root_frame_shape in Run.
destruct(returning_binding_state _ _ _ _ _ storage_root_body s s t ret
ltac:(rewrite <-storage_root_frame_shape;apply reached_root) Run)
as(vs & body & ls & rt & value & mid & last & _ & Lookup & Enter & Body & Later & Tail & ->).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ Code(proj1 storage_frame_decls)Lookup)as ->.
pose proof(Optional _ mid value Enter Body (Frame s (set_locals ls(dec_clock s)) eq_refl Own))as Keep.
pose proof(path_code _ _ Code _ _ Later)as C.
lazymatch type of Tail with evaluate(_,?next)=_=>set(z:=next)in * end.
pose proof(pure_state_frame z last storage_root_tail _ eq_refl C Tail)as Pure.
exact(Frame mid (leave_local s last(strlit "a")) Pure Keep).
Qed.

Theorem cache_root_state_frame {F}(s t:state 64 F)ret(P:state 64 F->Prop):
code s=guest_table ->
(forall a b,state_frame b=state_frame a ->P a ->P b) ->
optional_account_frame cached_root s P ->
P s ->evaluate(cached_root,s)=(Some(panSem.Return ret),t) ->P t.
Proof.
intros Code Frame Optional Own Run;rewrite cache_root_frame_shape in Run.
destruct(returning_binding_state _ _ _ _ _ cached_root s s t ret
ltac:(rewrite <-cache_root_frame_shape;apply reached_root) Run)
as(vs & body & ls & rt & value & mid & last & _ & Lookup & Enter & Body & Later & Tail & ->).
set(z:=set_var(strlit "has")value(set_locals(locals s)mid))in *.
rewrite Code in Lookup.
pose proof(ProofBatch0068.Qz148a.replay_readers_sound (strlit "htab_has") eq_refl vs body ls rt Lookup
(set_locals ls(dec_clock s)) mid (Some(panSem.Return value)) Code Body)as Read.
assert(OwnZ:P z)by(exact(Frame s z Read Own)).
assert(CodeZ:code z=guest_table)by exact(path_code _ _ Code _ _ Later).
unfold cache_root_tail in Tail;rewrite evaluate_eqn in Tail;cbn[evaluate_body]in Tail;rewrite fix_clock_evaluate in Tail.
lazymatch type of Tail with context[evaluate(If ?guard ?left ?right,z)] =>
set(q:=If guard left right)in * end.
destruct(evaluate(q,z))as[[out|]u]eqn:Guard in Tail.
- injection Tail as _ Last;subst last.
exact(Frame z (leave_local s u(strlit "has"))
(pure_state_frame z u q _ eq_refl CodeZ Guard)OwnZ).
- assert(Next:reached cached_root s read_cached_root u).
{ change(reached cached_root s(Seq q read_cached_root)z)in Later.
exact(reached_child _ _ _ _ _ _ Later (seq_right_run _ _ _ _ Guard)). }
pose proof(pure_state_frame z u q _ eq_refl CodeZ Guard)as G.
pose proof(path_code _ _ Code _ _ Next)as CodeU.
unfold read_cached_root in Tail.
destruct(returning_binding_state _ _ _ _ _ cached_root s u last ret Next Tail)
as(vs' & callee & ls' & rt' & result & post & fin & _ & L & At & Body' & Later' & Tail' & ->).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ CodeU(proj2 storage_frame_decls)L)as ->.
set(inner:=set_locals ls'(dec_clock u))in *.
assert(Inner:P inner)by exact(Frame z inner G OwnZ).
assert(Local:optional_account_frame storage_root_body inner P).
{ intros a b v Visit E OwnA;exact(Optional a b v (reached_trans _ _ _ _ _ _ At Visit)E OwnA). }
pose proof(storage_root_state_frame inner post result P CodeU Frame Local Inner Body')as Post.
lazymatch type of Tail' with evaluate(?phrase,?state)=_=>set(next:=state)in * end.
pose proof(path_code _ _ Code _ _ Later')as CodeNext.
exact(Frame post (leave_local s (leave_local u fin(strlit "r"))(strlit "has"))
(pure_state_frame next fin(panLang.Return(loc "r"))_ eq_refl CodeNext Tail')Post).
Qed.
End Qz1502.

Module Qz1503.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Parameters.
Import Qz14ec Qz14d6 Qz14d5 Qz14d4 Qz14b2 Qz14b0 Qz14fc Qz159 Qz14e1 Qz14df Qz14de Qz14ed Qz14db Qz14e0 Qz14d3 Qz14f5 Qz14f4 Qz14f2 Qz14ef Qz951 Qz1490 Qz148f Qz14fb Qz14ac Qz935 Qz1492 Qz1494 Qz330 Qz5d5 Qz81 Qze1 Qz1010 Qz18 Qz1e Qze3 Qz31e Qz5 Qz3 Qz101e Qzc14 Qz1 Qz1218 Qz4f.
Import Qz1500 Qz8ad Qzfbb Qz380.
Import Qz1501 Qz1502 Qzc3 Qz891 Qz173 Qzbcb Qz54.
Open Scope N_scope.
Local Abbreviation replay:=(function_body guestFn_compute_state_root).
Local Definition loc x:=Var Local(strlit x):exp 64.
Definition account_table_site:=Call(Some(None,None))(strlit "htab_set")[loc "cache";RField 1(loc "s2");Const(n2w 1)].
Definition account_cache_site:=Call(Some(Some(Local,strlit "sr2"),None))(strlit "cache_get_root")[loc "cache";loc "addr3"].
Local Example cached_root_decl:FLOOKUP guest_table(strlit "cache_get_root")=
Some([(strlit "cache",One);(strlit "addr",One)],(function_body guestFn_cache_get_root,One)).
Proof. vm_compute;reflexivity. Qed.
Local Example writers:List.filter ProofBatch0068.Qz14d5.plain_writer(subs account_tail)=[account_table_site;account_delete_site;account_cache_site].
Proof. vm_compute;reflexivity. Qed.

Theorem account_replay_writers {F}(start en s:state 64 F)h out sec:
mapped start ->base_addr start=n2w sourceBase ->checked_live_saved_pairs start ->
reached Qz1e.entry_call start replay en ->lreach replay en account_tail s ->has_word s(strlit "state_mpt")h ->
normal_region_phrase account_tail s(fun st=>account_loop_graph st h out sec)account_table_site ->
Qz1502.optional_account_frame account_tail s(fun st=>account_loop_graph st h out sec) ->
account_plain_frames s h out sec /\account_optional_frame s h out sec.
Proof.
intros M B Sites Outer Visit H Table Optional.
assert(Code:code s=guest_table)by exact(lreach_code _ _ _ _ (path_code _ _ (proj1 M) _ _ Outer)Visit).
split.
- intros p Mark caller t At Own Run.
assert(In:List.In p(List.filter ProofBatch0068.Qz14d5.plain_writer(subs account_tail)))by(apply filter_In;split;[exact(lreach_sub _ _ _ _ At)|exact Mark]).
rewrite writers in In;destruct In as[<-|[<-|[<-|[]]]].
+ exact(Table caller t At Own Run).
+ exact(normal_account_deletion start en s h out sec M B Sites Outer Visit H caller t At Own Run).
+ destruct(assignment_call _ _ _ _ _ Run)as(vs & body & ls & rt & val & z & Args & Lookup & Body & ->).
pose proof(lreach_code _ _ _ _ Code At)as C.
pose proof(mapped_body _ _ _ _ _ _ _ _ _ C cached_root_decl Lookup)as ->.
assert(R:reached account_tail s(function_body guestFn_cache_get_root)(set_locals ls(dec_clock caller))).
{ eapply reached_child;[exact(lreach_reached _ _ _ _ At)|apply called_run with(rt:=rt);exists vs;split;[exact Args|split;[exact Lookup|eapply assigned_call_clock;exact Run]]]. }
apply(cache_root_state_frame (set_locals ls(dec_clock caller))z val(fun st=>account_loop_graph st h out sec) C).
* intros a b Eq;exact(ProofBatch0068.Qz14d5.account_frame a b h out sec Eq).
* intros a b v Reach;exact(Optional a b v(reached_trans _ _ _ _ _ _ R Reach)).
* exact Own.
* exact Body.
- intros key sh args tail caller u At Edge Own.
pose proof(lreach_code _ _ _ _ Code At)as C.
inversion Edge;subst.
match goal with Enter:Qz81.entry_call _ _ _ _ _ _ |- _ =>pose proof Enter as(vs & _ & Lookup & _)end.
pose proof(mapped_body _ _ _ _ _ _ _ _ _ C(proj1 Qz1502.storage_frame_decls)Lookup)as Eq;subst.
match goal with Enter:Qz81.entry_call caller _ _ _ _ ?rt |- _ =>
pose proof(reached_child _ _ _ _ _ _ (lreach_reached _ _ _ _ At)
(bound_run key (shape_of val) _ args tail caller _ ls rt Enter))as Inner end.
exact(Optional _ u0 val Inner H9 Own).
Qed.
End Qz1503.

Module Qz1504.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1477 Qz184 Qz152 Qz1 Qz18 Qz4f Qz5 Qz3 Qz4d Qz159 Qze1 Qz1c6 Qz54 Qz67.
Import Parameters.
Import Qz1019 Qz148c Qz1503 Qz14d5 Qz14b1 Qz1218 Qzc14 Qz1011 Qz1010 Qz101e Qz123d Qz81 Qz658 Qz10da Qze97 Qzc08 Qz147e Qz147b Qz1482.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Local Abbreviation replay:=(function_body guestFn_compute_state_root).
Local Abbreviation args:=([Var Local(strlit "sw");Var Local(strlit "i")]:list(exp 64)).
Definition storage_cache_site:prog 64:=Call(Some(None,None))(strlit "htab_set")[Var Local(strlit "cache");Var Local(strlit "addr");Const(n2w 1)].
Local Definition writes_cache_addr(p:prog 64):=match p with Call _ f [_;Var Local k;_]=>bool_decide(f=strlit "htab_set") &&bool_decide(k=strlit "addr")|_=>false end.
Local Definition takes_address(p:prog 64):=match p with Dec k _ (RField 1(Var Local x)) _=>bool_decide(k=strlit "addr") &&bool_decide(x=strlit "s")|_=>false end.
Local Definition reads_storage_item(p:prog 64):=match p with DecCall k _ f _ _=>bool_decide(k=strlit "s") &&bool_decide(f=strlit "htab_item")|_=>false end.
Definition storage_cache_item:=Eval vm_compute in List.hd Skip(List.filter reads_storage_item(subs replay)).
Definition storage_cache_address:=Eval vm_compute in List.hd Skip(List.filter takes_address(subs replay)).
Definition storage_item_tail:=match storage_cache_item with DecCall _ _ _ _ q=>q|_=>Skip end.
Definition storage_address_tail:=match storage_cache_address with Dec _ _ _ q=>q|_=>Skip end.
Local Example key_origin_checks:
inside_mark takes_address writes_cache_addr replay=true /\List.filter takes_address(subs replay)=[storage_cache_address] /\
inside_mark reads_storage_item takes_address replay=true /\List.filter reads_storage_item(subs replay)=[storage_cache_item] /\
keeps_local(strlit "s")storage_item_tail &&nobind(strlit "s")storage_item_tail=true /\
keeps_local(strlit "addr")storage_address_tail &&nobind(strlit "addr")storage_address_tail=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Example item_proto:FLOOKUP guest_table(strlit "htab_item")=Some([(strlit "t",One);(strlit "ordinal",One)],(function_body guestFn_htab_item,Comb[One;One;One])).
Proof. vm_compute;reflexivity. Qed.
Definition storage_root_write:prog 64:=Call(Some(None,None))(strlit "htab_set")[Var Local(strlit "new_roots");Var Local(strlit "addr");Var Local(strlit "root")].
Import Qz31b.
Theorem storage_replay_item_key_history (roots:bool){F}(en caller:state 64 F)fence key:
mapped en ->lreach replay en (if roots then storage_root_write else storage_cache_site) caller ->has_word caller(strlit "addr")key ->
(forall s,lreach replay en storage_cache_item s ->clock caller<=clock s ->exists row,has_word s(strlit "sw")(table_address row) /\reusable_instance_ready s fence row /\table_bytes row=20) ->
w2n key+20+7<=w2n fence.
Proof.
intros M Site Key Source;destruct key_origin_checks as(EncA & SitesA & EncI & SitesI & KeepS & KeepA).
destruct(lexical_enclosing_site takes_address writes_cache_addr replay en caller _ EncA Site ltac:(destruct roots;reflexivity))as(q & a & Mark & A & Path).
assert(In:List.In q(List.filter takes_address(subs replay)))by(apply filter_In;split;[exact(lreach_sub _ _ _ _ A)|exact Mark]).
rewrite SitesA in In;destruct In as[<-|[]].
destruct(lreach_dec (strlit "addr")One(RField 1(Var Local(strlit "s")))storage_address_tail a _ caller Path)
as[(Bad & _)|(v & Read & Rest)];[destruct roots;discriminate Bad|].
unfold has_word in Key;rewrite(lreach_lkeep _ _ _ _ _ KeepA Rest)in Key;cbn[set_var set_locals locals]in Key;rewrite FLOOKUP_UPDATE in Key;injection Key as ->.
destruct(lexical_enclosing_site reads_storage_item takes_address replay en a storage_cache_address EncI A eq_refl)as(q & s & MarkI & At & PathI).
assert(In:List.In q(List.filter reads_storage_item(subs replay)))by(apply filter_In;split;[exact(lreach_sub _ _ _ _ At)|exact MarkI]).
rewrite SitesI in In;destruct In as[<-|[]].
destruct(Source s At ltac:(pose proof(path_clock_bound _ _ _ _(lreach_reached _ _ _ _ PathI))as Earlier;pose proof(path_clock_bound _ _ _ _(lreach_reached _ _ _ _ Path))as Later;lia))as(row & R & Ready & Size);pose proof(lreach_code _ _ _ _ (proj1 M)At)as Code.
destruct(lreach_deccall (strlit "s")(Comb[One;One;One])(strlit "htab_item")args storage_item_tail s _ a PathI)
as[(Bad & _)|(body & ls & rt & val & z & Enter & Body & _ & Tail)];[discriminate Bad|].
destruct(checked_scalar_call_argument s _ args body ls rt _ _ _ 0%nat _ _ Code Enter item_proto eq_refl eq_refl)
as(tab & -> & Addr & T);change(has_word s(strlit "sw")tab)in Addr;unfold has_word in Addr,R;rewrite R in Addr;injection Addr as <-.
destruct(checked_scalar_call_argument s _ args _ ls rt _ _ _ 1%nat _ _ Code Enter item_proto eq_refl eq_refl)as(idx & _ & _ & I).
pose proof(lreach_lkeep _ _ _ _ _ KeepS Tail)as Same.
cbn[eval]in Read;rewrite Same in Read;cbn[set_var set_locals locals]in Read;rewrite FLOOKUP_UPDATE in Read.
destruct(item_result_fields _ _ _ Body)as[->|(k & v & Eq)];subst.
- cbn[empty_item]in Read;injection Read as <-;destruct Ready as(Base & _ & _ & _ & _ & _ & _ & End & pos & nx & live & slots & ((Tn & No & Eo) & _) & _).
change sourceBase with 2701131776 in Base;change(w2n(n2w 0:word 64))with 0;lia.
- change(Some k=Some(ValWord key))in Read;injection Read as ->.
set(entry:=set_locals ls(dec_clock s));assert(Re:reusable_instance_ready entry fence row)by exact(ready_same_memory s entry fence row Ready eq_refl eq_refl eq_refl).
pose proof(earlier_item_key entry z fence row idx key v Re T I Body)as Bound;now rewrite Size in Bound.
Qed.
Theorem storage_replay_item_key (roots:bool){F}(en caller:state 64 F)fence key:
mapped en ->lreach replay en (if roots then storage_root_write else storage_cache_site) caller ->has_word caller(strlit "addr")key ->
(forall s,lreach replay en storage_cache_item s ->exists row,has_word s(strlit "sw")(table_address row) /\reusable_instance_ready s fence row /\table_bytes row=20) ->
w2n key+20+7<=w2n fence.
Proof. intros M At K Source;exact(storage_replay_item_key_history roots en caller fence key M At K(fun s Reach _=>Source s Reach)). Qed.
End Qz1504.

Module Qz1505.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1477 Qz184 Qz152 Qz1 Qz18 Qz4f Qz5 Qz3 Qz4d Qz159 Qze1 Qz1c6 Qz54 Qz67.
Import Parameters.
Import Qz148c Qz1503 Qz14d5 Qz14b1 Qz1218 Qzc14 Qz1011 Qz1010 Qz101e Qz123d Qz81 Qz658 Qz10da Qze97 Qzc08 Qz147e Qz147b Qz1482.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Local Abbreviation replay:=(function_body guestFn_compute_state_root).
Local Abbreviation args:=([Var Local(strlit "sw");Var Local(strlit "i")]:list(exp 64)).
Local Definition item_parent (p:prog 64):bool:=match p with DecCall key _ f _ _ =>
bool_decide(key=strlit "s2") &&bool_decide(f=strlit "htab_item")|_=>false end.
Local Definition cache_site (p:prog 64):bool:=match p with Call _ f [_;RField 1(Var Local k);_] =>
bool_decide(f=strlit "htab_set") &&bool_decide(k=strlit "s2")|_=>false end.
Definition account_cache_item:=Eval vm_compute in List.hd Skip(List.filter item_parent(subs replay)).
Definition account_item_tail:=match account_cache_item with DecCall _ _ _ _ q=>q|_=>Skip end.
Local Example item_encloses:inside_mark item_parent cache_site replay=true /\List.filter item_parent(subs replay)=[account_cache_item] /\
keeps_local(strlit "s2")account_item_tail &&nobind(strlit "s2")account_item_tail=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Example item_proto:FLOOKUP guest_table(strlit "htab_item")=Some([(strlit "t",One);(strlit "ordinal",One)],(function_body guestFn_htab_item,Comb[One;One;One])).
Proof. vm_compute;reflexivity. Qed.
Import Qz31b.
Theorem account_cache_item_key_history {F}(en caller:state 64 F)fence key:
mapped en ->lreach replay en account_table_site caller ->eval caller(RField 1(Var Local(strlit "s2")))=Some(ValWord key) ->
(forall s,lreach replay en account_cache_item s ->clock caller<=clock s ->exists row,has_word s(strlit "sw")(table_address row) /\reusable_instance_ready s fence row /\table_bytes row=20) ->
w2n key+20+7<=w2n fence.
Proof.
intros M Site Key Source.
destruct(lexical_enclosing_site item_parent cache_site replay en caller account_table_site(proj1 item_encloses)Site eq_refl)as(q & s & Mark & At & Path).
assert(In:List.In q(List.filter item_parent(subs replay)))by(apply filter_In;split;[exact(lreach_sub _ _ _ _ At)|exact Mark]).
rewrite(proj1(proj2 item_encloses))in In;destruct In as[<-|[]].
destruct(Source s At ltac:(exact(path_clock_bound _ _ _ _(lreach_reached _ _ _ _ Path))))as(row & R & Ready & Size);pose proof(lreach_code _ _ _ _ (proj1 M)At)as Code.
destruct(lreach_deccall (strlit "s2")(Comb[One;One;One])(strlit "htab_item")args account_item_tail s _ caller Path)
as[(Bad & _)|(body & ls & rt & val & z & Enter & Body & _ & Tail)];[discriminate Bad|].
destruct(checked_scalar_call_argument s _ args body ls rt _ _ _ 0%nat _ _ Code Enter item_proto eq_refl eq_refl)
as(tab & -> & Addr & T);change(has_word s(strlit "sw")tab)in Addr;unfold has_word in Addr,R;rewrite R in Addr;injection Addr as <-.
destruct(checked_scalar_call_argument s _ args _ ls rt _ _ _ 1%nat _ _ Code Enter item_proto eq_refl eq_refl)as(idx & _ & _ & I).
pose proof(lreach_lkeep _ _ _ _ _ (proj2(proj2 item_encloses))Tail)as Same.
cbn[eval]in Key;rewrite Same in Key;cbn[set_var set_locals locals]in Key;rewrite FLOOKUP_UPDATE in Key.
destruct(item_result_fields _ _ _ Body)as[->|(k & v & Eq)];subst.
- cbn[empty_item]in Key;injection Key as <-;destruct Ready as(Base & _ & _ & _ & _ & _ & _ & End & pos & nx & live & slots & ((Tn & No & Eo) & _) & _).
change sourceBase with 2701131776 in Base;change(w2n(n2w 0:word 64))with 0;lia.
- change(Some k=Some(ValWord key))in Key;injection Key as ->.
set(entry:=set_locals ls(dec_clock s));assert(Re:reusable_instance_ready entry fence row)by exact(ready_same_memory s entry fence row Ready eq_refl eq_refl eq_refl).
pose proof(earlier_item_key entry z fence row idx key v Re T I Body)as Bound;now rewrite Size in Bound.
Qed.

Theorem account_cache_item_key {F}(en caller:state 64 F)fence key:
mapped en ->lreach replay en account_table_site caller ->eval caller(RField 1(Var Local(strlit "s2")))=Some(ValWord key) ->
(forall s,lreach replay en account_cache_item s ->exists row,has_word s(strlit "sw")(table_address row) /\reusable_instance_ready s fence row /\table_bytes row=20) ->
w2n key+20+7<=w2n fence.
Proof. intros M At K Source;exact(account_cache_item_key_history en caller fence key M At K(fun s Reach _=>Source s Reach)). Qed.
End Qz1505.

Module Qz1506.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Parameters.
Import Qz14ec Qz14d6 Qz14d5 Qz14d4 Qz14b2 Qz14b0 Qz14fc Qz159 Qz14e1 Qz14df Qz14de Qz14ed Qz14db Qz14e0 Qz14d3 Qz14f5 Qz14f4 Qz14f2 Qz14ef Qz951 Qz1490 Qz148f Qz14fb Qz14ac Qz935 Qz1492 Qz1494 Qz330 Qz5d5 Qz81 Qze1 Qz1010 Qz18 Qz1e Qze3 Qz31e Qz5 Qz3 Qz101e Qzc14 Qz1 Qz1218 Qz4f.
Open Scope N_scope.
Local Abbreviation replay:=(function_body guestFn_compute_state_root).
Definition account_loop_frames {F}(start:state 64 F):Prop:=forall en s h out,
reached Qz1e.entry_call start replay en ->lreach replay en account_tail s ->has_word s(strlit "state_mpt")h ->
account_plain_frames s h out(n2w 1) /\ account_optional_frame s h out(n2w 1).

Lemma account_mutation_graph {F}(start en caller:state 64 F)p:
mapped start ->base_addr start=n2w sourceBase ->unpaired_releases_from Qz1e.entry_call start 0 ->
saved_pair_words Qz1e.entry_call start 0 ->replay_path_registry start -> account_loop_frames start ->
reached Qz1e.entry_call start replay en ->lreach replay en p caller ->account_mutation p=true ->
exists h out,has_word caller(strlit "state_mpt")h /\account_loop_graph caller h out(n2w 1).
Proof.
intros M B P S Registry Frames Outer At Target.
destruct(Registry en Outer)as(ws & hp & lo & hi & Floor & Space & Heap & Lim & Fit & Hi & Ws & Layout & Calls).
destruct(initialized_account_tail start en caller ws hp lo hi p M B P S Outer Floor Space Heap Lim Fit Hi Ws Layout Calls At Target)
as(s & h & out & Visit & Tail & H & Init).
destruct(Frames en s h out Outer Visit H)as(Plain & Optional).
exists h,out;split.
- unfold has_word;assert(K:keeps_local(strlit "state_mpt")account_tail && nobind(strlit "state_mpt")account_tail=true)by(vm_compute;reflexivity);rewrite(lreach_lkeep _ _ _ _ _ K Tail);exact H.
- exact(account_mutation_entry start en s caller h out(n2w 1)p M B Outer Visit H Plain Optional Init Tail Target).
Qed.

Local Definition state_set(p:prog 64):=match p with
|Call _ f (Var Local m::_)=>bool_decide(f=strlit "mpt_set") &&bool_decide(m=strlit "state_mpt")|_=>false end.
Local Definition loc x:=Var Local(strlit x):exp 64.
Local Example actual_accounts:List.filter state_set(subs replay)=
[account_insert_site(RField 1(loc "s2"))(strlit "enc")(strlit "n");account_delete_site;account_insert_site(loc "addr3")(strlit "enc2")(strlit "n2")].
Proof. vm_compute;reflexivity. Qed.

Theorem account_publications_from_loop {F}(start:state 64 F):
mapped start ->base_addr start=n2w sourceBase ->unpaired_releases_from Qz1e.entry_call start 0 ->
saved_pair_words Qz1e.entry_call start 0 ->replay_path_registry start ->account_loop_frames start ->
account_setter_publications start.
Proof.
intros M B P S Registry Frames en caller kind a b c d Outer At.
pose proof(lreach_sub _ _ _ _ At)as In.
match type of In with List.In ?p _=>assert(Seen:List.In p(List.filter state_set(subs replay)))by(apply filter_In;split;[exact In|reflexivity])end.
rewrite actual_accounts in Seen;destruct Seen as[Eq|[Eq|[Eq|[]]]];injection Eq as <- <- <- <- <-.
2:{ destruct(account_mutation_graph start en caller _ M B P S Registry Frames Outer At eq_refl)as(h & out & H & hp & root & live & kinds & G & _).
exists h;split;[exact H|apply witness_paths_publish_handle;do 6 eexists;exact G]. }
all:destruct(replay_account_insert_value start en caller _ _ _ M B Outer At)as(st & site & hp & Parent & Heap & Value);
destruct(account_mutation_graph start en st _ M B P S Registry Frames Outer Parent eq_refl)as(h & out & H & ptr & root & live & kinds & G & _);
pose proof(proj1 G)as Hp;unfold heap_ptr_at in Hp,Heap;rewrite Hp in Heap;injection Heap as <-;
destruct(Value h out root(n2w 1)live kinds H G)as(n & _ & _ & _ & Handle & End & _);
exists h;split;[exact Handle|apply witness_paths_publish_handle;do 6 eexists;exact End].
Qed.
End Qz1506.

Module Qz1507.
Import Base.
Import words.
Import panSem.
Import Qz1491 Qz1490 Qz148e Qz378 Qz932 Qz92b Qz9ab Qz9b1 Qz9ac Qz1028 Qz67 Qz973 Qz4a Qz159 Qz1029 Qz935.

Open Scope N_scope.

Import alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import Qz14d4 Qz14c4 Qz14ac Qz5 Qz3 Qze1.
Theorem account_graph_interval_frame {F}(s t:state 64 F)h hp out root sec live kinds next p r:
witness_path_graph_at s h hp out root sec live kinds ->
witness_paths s(w2n hp)(OutsideInterval(key_workspace_end out)(w2n h)(w2n h+16))live kinds ->
aligned 3 hp ->heap_ptr_at t next ->w2n hp<=w2n next ->
FLOOKUP(globals t)(strlit "mpt_hash_scratch")=FLOOKUP(globals s)(strlit "mpt_hash_scratch") ->
evaluate(p,s)=(r,t) ->
(forall a,key_workspace_end out<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a) ->
account_loop_graph t h out sec.
Proof.
intros Graph Paths Al Next Rise Hash Run Keep.
pose proof Graph as(_ & _ & Room & Low & Above & _ & Blocks & _ & _ & _ & _ & Stored & _).
set(writes:=fun a:word 64=>~(key_workspace_end out<=w2n a /\w2n a+8<=w2n hp)).
assert(Nodes:disjoint_cells(cells(witness_memory h hp kinds live))writes).
{ intros a(n & In & L & R)W;apply W;specialize(Above n In);pose proof(proj1 Blocks n In);lia. }
assert(Head:disjoint_cells(cells(trie_handle h root sec))writes).
{ intros a[->| ->]W;apply W;[lia|rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia]. }
assert(Slices:disjoint_cells(witness_path_cells s live kinds)writes).
{ intros a At W;apply W;split;[exact(proj1(region_path_address _ _ _ _ _ _ _ _ Paths At))|].
destruct At as(n & key & len & In & K & P & L & Cell).
destruct(Stored n In K)as(k & l & P' & L' & Sl & _).
rewrite P in P';injection P' as <-;rewrite L in L';injection L' as <-.
destruct Sl as[->|[Fit _]];[destruct Cell as(i & Bound & _);change(i<0)in Bound;lia|].
pose proof(nibble_cells_below key len _ a Fit(w2n_lt hp)Cell)as Small.
destruct Cell as(i & _ & ->);unfold byte_align in *;rewrite w2n_align in *.
apply aligned_iff in Al;change(w2n hp mod 8=0)in Al.
change(w2n(key+n2w i)%w/8*8+8<=w2n hp);change(w2n(key+n2w i)%w/8*8<w2n hp)in Small;lia. }
assert(Change:writes_within writes(memory s)(memory t)).
{ intros a Off;apply Keep;unfold writes in Off;lia. }
pose proof(witness_paths_frame_writes s t h hp next out root sec live kinds p r writes Graph Next Rise Hash Run Change Nodes Head Slices)as End.
exists next,root,live,kinds;split;[exact End|split;[destruct End as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & E & _);exact E|]].
intros n In K key len P L a Cell.
assert(Field:forall off,off=32 \/off=40 ->memory t(n+n2w off)%w=memory s(n+n2w off)%w).
{ intros off Off;apply Change;intro Hit;refine(Nodes (n+n2w off)%w _ Hit);exists n;split;[exact In|].
pose proof(proj1 Blocks n In)as Fit;destruct K as[K|K];rewrite K in Fit|-*;cbn[trie_block_bytes]in Fit|-*;
rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia. }
rewrite(Field 32(or_introl eq_refl))in P;rewrite(Field 40(or_intror eq_refl))in L.
exact(proj2 Paths n In K key len P L a Cell).
Qed.
End Qz1507.

Module Qz1508.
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
Import Qz3 Qz5 Qz159 Qz4f Qz41a Qz1c6 Qz18.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz8bb Qz2b5 Qz7.
Import Qz8e7 Qz8e8 ProtectedGlobal Qz17c Qz318 Qz3ad Qz3ae Qz5bf Qz3ab Qz333 Qz3ac.
Import Qz8e9.
Theorem initializer_nibble_hash_order {F}(s t:state 64 F)hp ret:
code s=guest_table ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->
evaluate(function_body guestFn_mpt_init,s)=(Some(panSem.Return ret),t) ->
exists buf hash,FLOOKUP(globals t)nibble_key=Some(ValWord buf) /\ FLOOKUP(globals t)(strlit "mpt_hash_scratch")=Some(ValWord hash) /\w2n buf+64<=w2n hash /\allocated_through(w2n buf+64)(globals t).
Proof.
intros C H Hi E;change(evaluate(allocation_prefix nibble_first(Seq(allocate_global_bytes nibble_key 64)nibble_suffix),s)=(Some(panSem.Return ret),t))in E.
pose proof(returned_allocation_prefix nibble_first _ s t hp ret eq_refl C H Hi E) as First.
destruct(allocation_result nibble_first hp(globals s))as[buf gs].
destruct First as(u & Gu & Ptr & (Low & Upper) & Cu & Tail).
destruct(returning_sequence (allocate_global_bytes nibble_key 64) nibble_suffix u t ret eq_refl Tail)as(b & Alloc & Rest).
destruct(allocate_global_layout u b nibble_key 64 buf Cu Ptr Upper eq_refl Alloc)as(Room & High & Al & Gb).
set(nh:=heap_next buf(n2w 64))in *.
assert(Hb:heap_ptr_at b nh)by(unfold heap_ptr_at;rewrite Gb,!FLOOKUP_UPDATE;reflexivity).
pose proof(eq_trans(evaluate_code_invariant _ _ _ _ Alloc) Cu)as Cb.
destruct(returning_sequence mpt_hash_allocation _ b t ret eq_refl Rest)as(v & Hash & Next).
destruct(allocate_global_layout b v _ 40 nh Cb Hb High eq_refl Hash)as(Rh & Vh & _ & Gv).
set(kh:=heap_next nh(n2w 40))in *.
assert(Hv:heap_ptr_at v kh)by(unfold heap_ptr_at;rewrite Gv,!FLOOKUP_UPDATE;reflexivity).
pose proof(eq_trans(evaluate_code_invariant _ _ _ _ Hash) Cb)as Cv.
destruct(returning_sequence mpt_key_allocation _ v t ret eq_refl Next)as(z & Key & End).
destruct(allocate_global_layout v z _ 16 kh Cv Hv Vh eq_refl Key)as(Rk & Zk & _ & Gz).
pose proof(eq_trans(evaluate_code_invariant _ _ _ _ Key) Cv)as Cz.
assert(G:forall k,call_global_check k(preserves_key k 6)mpt_after_allocations=true ->
FLOOKUP(globals t)k=FLOOKUP(globals z)k)by(intros k Q;exact(full_globals_sound k _ (preserves_key_sound k 6) _ Q z t _ Cz End)).
exists buf,nh;split;[rewrite(G _ eq_refl),Gz,Gv,Gb,!FLOOKUP_UPDATE;reflexivity|].
split;[rewrite(G _ eq_refl),Gz,Gv,!FLOOKUP_UPDATE;reflexivity|split;[exact Room|]].
exists(heap_next kh(n2w 16));split;[rewrite(G _ eq_refl),Gz,!FLOOKUP_UPDATE;reflexivity|lia].
Qed.
End Qz1508.

Module Qz1509.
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
Import Qz3 Qz5 Qz159 Qz4f Qz41a Qz1c6 Qz18.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz8bb Qz2b5 Qz7.
Import list.
Import Qz8e7 Qz81 Qz17c Qz44e Qz318 Qz3ae Qz3ad Qz319 Qz31a Qz2f2 Qz3ab Qz2db Qz197 Qz31e Qz173 ProtectedGlobal Qz17a Qze0 Qz8f.
Import extra.
Import Parameters.
Import Qz8e8 Qz44d Qz44b Qz76 Qz63 Qz44c Qz44a Qz1e Qz7 Qza Qz173.
Import Qz927 Qz8e9 Qz5fa Qz382 Qz600 Qz333 Qz3ac Qze1.
Import Qz1508 Qz1.

Import Qzbcb Qz609 Qz332 Qz454.
Local Definition leaf_call(p:prog 64):=match p with DecCall _ _ f _ _=>bool_decide(f=strlit "ws_account_leaf")|_=>false end.
Local Example leaf_heap_checks:forallb(excluded_entry leaf_call writer_family)(functions guestAst)=true /\
forallb(excluded_entry leaf_call init_only)(functions guestAst)=true.
Proof. vm_compute;split;reflexivity. Qed.
Theorem optional_entry_heap {F}(start s:state 64 F):
mapped start ->base_addr start=n2w sourceBase ->reached Qz1e.entry_call start optional_account_body s ->heap_in_range s.
Proof. intros M B At;destruct leaf_heap_checks as(W & I);exact(source_selected_heap leaf_call W I eq_refl eq_refl eq_refl start s optional_account_body M B eq_refl At). Qed.
Lemma before_optional {F} a b(s u:state 64 F):List.forallb(excluded_entry leaf_call before_database_calls)(functions guestAst)=true ->code s=guest_table ->
leaf_call(Seq a b)=false ->excludes_site leaf_call before_database_calls a=true ->
reached(Seq a b)s optional_account_body u ->exists t,evaluate(a,s)=(None,t) /\reached b t optional_account_body u.
Proof.
intros Early C Off Clean Path;assert(Mark:leaf_call optional_account_body=true)by reflexivity.
destruct(reach_first _ _ _ _ Path)as[(Eq & _)|(q & st & Edge & Rest)];[congruence|].
inversion Edge;subst;[pose proof(excluded_reach _ _ Early _ _ _ _ C Clean Rest);congruence|eauto].
Qed.
Theorem optional_scratch_order {F}(start u:state 64 F):
mapped start ->base_addr start=n2w sourceBase ->
reached Qz1e.entry_call start optional_account_body u ->
forall out,FLOOKUP(globals u)(strlit "mpt_hash_scratch")=Some(ValWord out) ->
forall nib,FLOOKUP(globals(startup_mpt_state start))nibble_key=Some(ValWord nib) ->w2n nib+64<=w2n out.
Proof.
intros M Base Path.
assert(Early:List.forallb(excluded_entry leaf_call before_database_calls)(functions guestAst)=true)by(vm_compute;reflexivity).
destruct(reach_first _ _ _ _ Path) as[(Bad & _)|(q & t & Edge & Tail)];[discriminate Bad|].
inversion Edge;subst.
match goal with E:Qz81.entry_call _ _ _ _ _ _ |- _=>destruct E as(vs & Args & Look & Fuel) end.
cbn [extra.OPT_MMAP] in Args;injection Args as <-.
unfold lookup_code in Look;rewrite(proj1 M),entry_declaration in Look.
destruct(_ && _)%bool in Look;[|discriminate Look]. injection Look as PC LS RT;subst.
set(entry:=set_locals FEMPTY(dec_clock start)).
change(reached(Seq first_initializer(Seq sha_start(Seq sponge_start(Seq mpt_ssz_start(Seq mpt_start after_mpt_startup)))))entry optional_account_body u) in Tail.
assert(M0:mapped entry) by exact M.
destruct(before_optional first_initializer _ entry u Early (proj1 M0) eq_refl eq_refl Tail) as(a & Mem & T1).
pose proof(mapped_preserved _ _ _ _ Mem M0) as Ma;pose proof(first_initializer_arenas entry a M0 Base Mem) as Aa.
destruct(before_optional sha_start _ a u Early (proj1 Ma) eq_refl eq_refl T1) as(b & Sha & T2).
pose proof(mapped_preserved _ _ _ _ Sha Ma) as Mb.
destruct(before_optional sponge_start _ b u Early (proj1 Mb) eq_refl eq_refl T2) as(c & Sponge & T3).
pose proof(mapped_preserved _ _ _ _ Sponge Mb) as Mc.
destruct(before_optional mpt_ssz_start _ c u Early (proj1 Mc) eq_refl eq_refl T3) as(d & SSZ & T4).
pose proof(mapped_preserved _ _ _ _ SSZ Mc) as Md.
destruct(before_optional mpt_start _ d u Early (proj1 Md) eq_refl eq_refl T4) as(e & Mpt & T5).
assert(Arenas:forall ph (x y:state 64 F),arena_check checkpoint_env ph=true ->mapped x ->guest_arenas x ->evaluate(ph,x)=(None,y) ->guest_arenas y).
{ intros ph x y Q Map A Run;exact(arena_check_sound _ checkpoint_env_sound ph Q x y None Map A Run Logic.I). }
pose proof(Arenas sha_start a b ltac:(vm_compute;reflexivity) Ma Aa Sha) as Ab.
pose proof(Arenas sponge_start b c ltac:(vm_compute;reflexivity) Mb Ab Sponge) as Ac.
destruct(Arenas mpt_ssz_start c d ltac:(vm_compute;reflexivity) Mc Ac SSZ) as(hp & fp & sp & (Ptr & _) & _ & Hi & _).

pose proof(eq_trans(evaluate_code_invariant _ _ _ _ Mpt)(proj1 Md))as Ce.
assert(Init:exists buf hash,FLOOKUP(globals e)nibble_key=Some(ValWord buf) /\FLOOKUP(globals e)(strlit "mpt_hash_scratch")=Some(ValWord hash) /\w2n buf+64<=w2n hash).
{ destruct(ordinary_call_exit _ _ _ _ _ Mpt Logic.I)as(vs & pc & ls & sh & val & z & Args & Look & Eval & _ & ->).
assert(Fn:FLOOKUP guest_table(strlit "mpt_init")=Some([],(function_body guestFn_mpt_init,One)))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 Md) Fn Look)as ->.
destruct(initializer_nibble_hash_order (set_locals ls(dec_clock d)) z hp val (proj1 Md) Ptr Hi Eval)as(buf & hash & N & H & Order & _).
exists buf,hash;auto. }
destruct Init as(buf & hash & Nib & Hash & Order).
intros out Out nib N;destruct mpt_scratch_checks as(Closed & Safe & _).
rewrite(proj2(reached_keeps_key _ _ Closed _ _ _ _ Ce Safe T5)),Hash in Out;injection Out as <-.
unfold startup_mpt_state in N;cbn[List.fold_left]in N;fold entry in N;rewrite Mem in N;cbn[snd]in N;rewrite Sha in N;cbn[snd]in N;
rewrite Sponge in N;cbn[snd]in N;rewrite SSZ in N;cbn[snd]in N;rewrite Mpt in N;cbn[snd]in N;rewrite Nib in N;injection N as <-;exact Order.
Qed.
End Qz1509.

Module Qz150a.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import list.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import ZArith.
Import Ast.
Import SourceSemantics Parameters.
Import Qz5 Qz3 Qz1e Qz81 Qze1 Qze3 Qz31e Qz622 Qz17a Qz466 Qz469 Qz46d Qz1b3 Qz8c.

Open Scope N_scope.

(* Local copies of the lexical-reach and callee-closure tools (SiteTracker, DivmnuCall) to keep the closure small. *)
Inductive ep_lchild {F}:prog 64 ->state 64 F ->prog 64 ->state 64 F ->Prop:=
| ep_l_dec x sh e p s val:eval s e=Some val ->sh=shape_of val ->ep_lchild(Dec x sh e p)s p(set_var x val s)
| ep_l_seql p q s:ep_lchild(Seq p q)s p s
| ep_l_seqr p q s u:evaluate(p,s)=(None,u) ->ep_lchild(Seq p q)s q u
| ep_l_branch g p q s w:eval s g=Some(ValWord w) ->ep_lchild(If g p q)s(if negb(bool_decide(w=n2w 0))then p else q)s
| ep_l_wbody g p s w:eval s g=Some(ValWord w) ->w<>n2w 0 ->clock s<>0 ->ep_lchild(While g p)s p(dec_clock s)
| ep_l_wnext g p s w r u:eval s g=Some(ValWord w) ->w<>n2w 0 ->clock s<>0 ->evaluate(p,dec_clock s)=(r,u) ->(r=None \/r=Some Continue) ->
ep_lchild(While g p)s(While g p)u
| ep_l_handler dst tag key h f args s body ls rt exn u sh:entry_call s f args body ls rt ->
evaluate(body,set_locals ls(dec_clock s))=(Some(Exception tag exn),u) ->FLOOKUP(eshapes s)tag=Some sh ->shape_of exn=sh ->
is_valid_value s Local key exn=true ->ep_lchild(panLang.Call(Some(dst,Some(tag,(key,h))))f args)s h(set_var key exn(set_locals(locals s)u))
| ep_l_cont key sh f args q s body ls rt val u:entry_call s f args body ls rt ->
evaluate(body,set_locals ls(dec_clock s))=(Some(panSem.Return val),u) ->shape_of val=sh ->shape_of val=rt ->
ep_lchild(DecCall key sh f args q)s q(set_var key val(set_locals(locals s)u)).


Lemma ep_child_cases {F} p(s:state 64 F) q u:child_run p s q u ->
ep_lchild p s q u \/exists f args ls rt,calls_here p f args /\entry_call s f args q ls rt /\u=set_locals ls(dec_clock s).
Proof.
destruct 1;try(left;econstructor;eassumption).
- right;exists f,args,ls,rt;split;[split;reflexivity|split;[exact H|reflexivity]].
- right;exists f,args,ls,rt;split;[split;reflexivity|split;[exact H|reflexivity]].
Qed.
Inductive ep_lreach {F}(root:prog 64)(start:state 64 F):prog 64 ->state 64 F ->Prop:=
| ep_lr0:ep_lreach root start root start
| ep_lrs p s q u:ep_lreach root start p s ->ep_lchild p s q u ->ep_lreach root start q u.


Fixpoint ep_subs(p:prog 64):list(prog 64):=p::match p with
| Dec _ _ _ b|While _ b|DecCall _ _ _ _ b=>ep_subs b
| Seq a b|If _ a b=>ep_subs a++ep_subs b
| panLang.Call(Some(_,Some(_,(_,h))))_ _=>ep_subs h
| _=>[] end.
Lemma ep_subs_refl p:In p(ep_subs p).
Proof. destruct p;left;reflexivity. Qed.
Lemma ep_subs_trans:forall p q r,In q(ep_subs p) ->In r(ep_subs q) ->In r(ep_subs p).
Proof.
fix IH 1;intros p q r Iq Ir;destruct p;cbn[ep_subs]in Iq|-*;destruct Iq as[<-|Iq];try exact Ir;right;
try match goal with o:option _ |- _=>destruct o as[[d[[t[k h]]|]]|];cbn in Iq|-* end;
first[exact(IH _ _ _ Iq Ir)|destruct Iq|(apply in_app_iff in Iq;apply in_app_iff;destruct Iq as[Iq|Iq];[left|right];exact(IH _ _ _ Iq Ir))].
Qed.
Lemma ep_lchild_sub {F} p(s:state 64 F) q u:ep_lchild p s q u ->In q(ep_subs p).
Proof.
destruct 1;cbn[ep_subs];try(right;apply ep_subs_refl);try(right;apply in_app_iff;left;apply ep_subs_refl);try(right;apply in_app_iff;right;apply ep_subs_refl).
- destruct(negb _);right;apply in_app_iff;[left|right];apply ep_subs_refl.
- left;reflexivity.
Qed.


Fixpoint ep_callees(p:prog 64):list funname:=match p with
| Dec _ _ _ b|While _ b=>ep_callees b
| Seq a b|If _ a b=>ep_callees a++ep_callees b
| DecCall _ _ g _ b=>g::ep_callees b
| panLang.Call k g _=>g::match k with Some(_,Some(_,(_,h)))=>ep_callees h |_=>[] end
| _=>[] end.
Lemma ep_calls_callees:forall p q f args,In q(ep_subs p) ->calls_here q f args ->In f(ep_callees p).
Proof.
fix IH 1;intros p q f args Iq Here;destruct p;cbn[ep_subs]in Iq;cbn[ep_callees];destruct Iq as[<-|Iq];
try(cbn[calls_here]in Here;try contradiction;destruct Here as[-> _];left;reflexivity);
try match goal with o:option _ |- _=>destruct o as[[d[[t[k h]]|]]|];cbn in Iq|-* end;
first[exact(IH _ _ _ _ Iq Here)|(right;exact(IH _ _ _ _ Iq Here))|destruct Iq
|(apply in_app_iff in Iq;apply in_app_iff;destruct Iq as[Iq|Iq];[left|right];exact(IH _ _ _ _ Iq Here))].
Qed.
Definition ep_bodyof(f:funname):prog 64:=match FLOOKUP guest_table f with Some(_,(b,_))=>b |None=>panLang.Skip end.
Lemma ep_entry_body {F}(s:state 64 F) f args b ls rt:code s=guest_table ->entry_call s f args b ls rt ->b=ep_bodyof f.
Proof.
intros C(vs & _ & L & _);unfold lookup_code in L;rewrite C in L;unfold ep_bodyof.
destruct(FLOOKUP guest_table f)as[[ps[b0 r0]]|];[|discriminate L];destruct(_ && _)%bool;[injection L as <- _ _;reflexivity|discriminate L].
Qed.



(* A reached program point is lexical in the root, or inside the body of a call entered from a lexical point. *)
Theorem reached_split {F} root(start:state 64 F) q u:reached root start q u ->
ep_lreach root start q u \/exists p x f args body ls rt,ep_lreach root start p x /\calls_here p f args /\
Qz81.entry_call x f args body ls rt /\reached body(set_locals ls(dec_clock x))q u.
Proof.
induction 1 as[|p s q u R IH Step];[left;apply ep_lr0|].
destruct IH as[A|(p0 & x & f & args & body & ls & rt & A & Here & En & Rb)].
- destruct(ep_child_cases p s q u Step)as[L|(f & args & ls & rt & Here & En & ->)].
+ left;exact(ep_lrs _ _ _ _ _ _ A L).
+ right;exists p,s,f,args,q,ls,rt;split;[exact A|split;[exact Here|split;[exact En|apply reached_root]]].
- right;exists p0,x,f,args,body,ls,rt;split;[exact A|split;[exact Here|split;[exact En|exact(reached_child _ _ _ _ _ _ Rb Step)]]].
Qed.

Lemma entry_reached {F} root(s:state 64 F) p x f args body ls rt:reached root s p x ->calls_here p f args ->
Qz81.entry_call x f args body ls rt ->reached root s body(set_locals ls(dec_clock x)).
Proof.
intros R H E;destruct p;try contradiction H;destruct H as[-> ->];
(eapply reached_child;[exact R|econstructor;exact E]).
Qed.

(* Writes reached from a store-free root are those of the callee bodies it enters. *)










Local Opaque guest_table evaluate ep_bodyof.

(* The only writes of a frame epilogue are those of the journal table updates its restore performs. *)






(* epilogue_launch_sites from the journal writers: at each reached epilogue selection with a live chain, either the frame
   has no error (no restore), or every reached htab_set/htab_del of its restore misses the launch cells. *)
End Qz150a.

Module Qz150b.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qzbcc Qzab2 Qz3 Qzc14 Qz1268 Qze1 Qz81 Qz3ab Qz1269 Qze3 Qz5 Qz1010.

Open Scope N_scope.
Local Opaque evaluate guest_table.
Local Abbreviation replay_body:=(function_body guestFn_compute_state_root).

Local Lemma replay_local_output_buffer {F}(en entry caller:state 64 F)root p floor span key target:
code en=guest_table ->allocated_through floor(globals en) ->
reached replay_body en root entry ->
keeps_local key root=true ->retains_allocated_buffer key span target false root=true ->
lreach root entry p caller ->target p=true ->
placed_lexical_buffer caller key span floor.
Proof.
intros Code Alloc From Keep Check Site Mark.
pose proof(path_code _ _ Code _ _ From)as EntryCode.
refine(lexical_allocated_buffer root entry key span floor target p caller EntryCode Keep Check _ Site Mark).
intros alloc state At;destruct alloc;try exact Logic.I.
intros _ Fixed;apply andb_true_iff in Fixed as(Name & _);apply bool_decide_spec in Name;subst m0.
refine(replay_heap_floor_at_destination en state floor _ Code Alloc
(reached_trans _ _ _ _ _ _ From(lreach_reached _ _ _ _ At))_).
vm_compute;reflexivity.
Qed.

Theorem replay_witness_hash_buffer {F}(en entry caller:state 64 F)floor p:
code en=guest_table ->allocated_through floor(globals en) ->
reached replay_body en (function_body guestFn_ws_account_leaf)entry ->
lreach(function_body guestFn_ws_account_leaf)entry p caller ->hash_site p=true ->
placed_lexical_buffer caller(strlit "h")32 floor.
Proof.
intros Code Alloc From Here Mark.
exact(replay_local_output_buffer en entry caller _ p floor 32 (strlit "h")hash_site
Code Alloc From ltac:(vm_compute;reflexivity)ltac:(vm_compute;reflexivity) Here Mark).
Qed.

Theorem replay_witness_decoder_buffer {F}(en entry caller:state 64 F)floor p:
code en=guest_table ->allocated_through floor(globals en) ->
reached replay_body en (function_body guestFn_ws_get_account_optional)entry ->
lreach(function_body guestFn_ws_get_account_optional)entry p caller ->decode_site p=true ->
placed_lexical_buffer caller(strlit "a")56 floor.
Proof.
intros Code Alloc From Here Mark.
exact(replay_local_output_buffer en entry caller _ p floor 56 (strlit "a")decode_site
Code Alloc From ltac:(vm_compute;reflexivity)ltac:(vm_compute;reflexivity)Here Mark).
Qed.
End Qz150b.

Module Qz150c.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Parameters.
Import Qzab2 Qz123d Qz3 Qz2b5 Qz44f Qz378 Qz7 Qz414 Qz416 Qz41a Qz1268 Qz18 Qze1 Qz81 Qz3ab Qz1485 Qz150b Qze3 Qz5 Qz1010 Qz1e Qz4f Qz697.

Open Scope N_scope.
Local Opaque evaluate guest_table.
Local Abbreviation replay_body:=(function_body guestFn_compute_state_root).
Local Abbreviation account_leaf_body:=(function_body guestFn_ws_account_leaf).

Local Example replay_leaf_keccak_decl:
FLOOKUP guest_table(strlit "keccak256")=
Some([(strlit "p",One);(strlit "n",One);(strlit "out",One)],(hash_body,One)).
Proof. vm_compute;reflexivity. Qed.

Import Qz1488 Qz126a.
Theorem scoped_returning_replay_leaf_hash {F}(local:bool)(start en entry caller fin:state 64 F) ws hi body ls rt ret:
mapped start ->base_addr start=n2w sourceBase ->
reached Qz1e.entry_call start (lookup_scope local) en ->
allocated_through(w2n ws)(globals en) ->reached (lookup_scope local) en account_leaf_body entry ->
lreach account_leaf_body entry account_hash caller ->
w2n sponge_frontier<=hi ->
Qz81.entry_call caller(strlit "keccak256")account_hash_args body ls rt ->
replay_registry_interval en ws hi caller ->
evaluate(body,set_locals ls(dec_clock caller))=(Some(panSem.Return ret),fin) ->
replay_registry_interval en ws hi fin.
Proof.
intros Map Base From Alloc Scope Visit Low Enter ((hp & Heap & Ws & Limit) & Keep) Run.
pose proof(path_code _ _ (proj1 Map) _ _ From)as Code.
pose proof(reached_trans _ _ _ _ _ _ From
(reached_trans _ _ _ _ _ _ Scope(lreach_reached _ _ _ _ Visit)))as Actual.
pose proof(path_code _ _ (proj1 Map) _ _ Actual)as CallerCode.
assert(Placed:placed_lexical_buffer caller(strlit "h")32(w2n ws)).
{ destruct local;[exact(optional_hash_buffer en entry caller _ _ Code Alloc Scope Visit eq_refl)|
exact(replay_witness_hash_buffer en entry caller _ _ Code Alloc Scope Visit eq_refl)]. }
destruct Placed as(out & At & Fresh & Extent).
destruct(source_account_hash_workspace start caller account_hash Map Base eq_refl Actual)
as(St & Pad & AlignedSt & AlignedPad & StRoom & PadRoom).
destruct(checked_scalar_call_argument caller(strlit "keccak256")account_hash_args body ls rt _ _ _
2%nat(strlit "out")(Var Local(strlit "h"))CallerCode Enter replay_leaf_keccak_decl eq_refl eq_refl)
as(dst & -> & Addr & Destination).
change(eval caller(Var Local(strlit "h"))=Some(ValWord out))in At.
rewrite At in Addr;injection Addr as <-.
destruct(checked_scalar_call_argument caller(strlit "keccak256")account_hash_args _ ls rt _ _ _
1%nat(strlit "n")(Const(n2w 20))CallerCode Enter replay_leaf_keccak_decl eq_refl eq_refl)
as(n & _ & [= <-] & Len).
set(z:=set_locals ls(dec_clock caller))in *.
assert(Width:w2n sponge_frontier<dimword 64)by apply w2n_lt.
split.
- exists hp;split;[|lia].
rewrite(full_globals_sound (strlit "heap_ptr") _ (@preserves_key_sound F _ 6) hash_body
ltac:(vm_compute;reflexivity) z fin _ CallerCode Run).
exact Heap.
- intros a Above Below.
set(frame:=word_points_to a (memory en a)).
assert(Own:holds frame(memory z))by exact(Keep a Above Below).
refine(word_keccak256_preserves_frame z fin sponge_state_address sponge_pad_address out 20 ret
CallerCode St Pad Destination Len ltac:(vm_compute;reflexivity) AlignedSt AlignedPad
ltac:(lia)ltac:(lia)ltac:(pose proof(w2n_lt heap_limit);lia) Run frame _ Own).
unfold hash_permissions,disjoint_cells,overlaps_bytes;repeat split;intros cell Member Over;
change(cell=a)in Member;subst cell;lia.
Qed.
End Qz150c.

Module Qz150d.
Import Base Classical.
Import words.
Import finite_map.
Import list.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz44c Qz3 Qz17c Qz318 Qz44a Qz927 Qz453 Qz18 Qz3b7 Qz31e Qz81 Qz44e Qz8e8 Qz5 Qz1e Qz44d.

Local Opaque evaluate guest_table.
Local Definition mpt_workspace_use(p:prog 64):=
invokes_name(strlit "encode_account")p || invokes_name(strlit "key_to_nibbles")p.
Local Definition mpt_start_stages:=[first_initializer;sha_start;sponge_start;mpt_ssz_start;mpt_start].
Local Definition followed_by stages tail:=List.fold_right (@Seq 64) tail stages.

Local Example workspace_use_after_initializers:
forallb(excluded_entry mpt_workspace_use before_database_calls)(functions guestAst)=true /\
forallb(excludes_site mpt_workspace_use before_database_calls)mpt_start_stages=true.
Proof. vm_compute;split;reflexivity. Qed.

Local Lemma workspace_use_after_stages {F}(en caller:state 64 F) stages tail p:
code en=guest_table ->
forallb(excludes_site mpt_workspace_use before_database_calls)stages=true ->
mpt_workspace_use p=true ->
reached(followed_by stages tail)en p caller ->
let ready:=List.fold_left(fun s q=>snd(evaluate(q,s)))stages en in
code ready=guest_table /\reached tail ready p caller.
Proof.
revert en;induction stages as[|q rest IH];[auto|].
intros en Code Checks Mark At;cbn[forallb]in Checks;apply andb_true_iff in Checks as(Q & Rest).
change(reached(Seq q(followed_by rest tail))en p caller)in At.
destruct(reach_first _ _ _ _ At)as[(<- & <-)|(body & u & Edge & Within)];[discriminate Mark|].
inversion Edge;subst.
- pose proof(excluded_reach _ _ (proj1 workspace_use_after_initializers) _ _ _ _ Code Q Within)as Impossible.
rewrite Mark in Impossible;discriminate Impossible.
- cbn[List.fold_left];lazymatch goal with H:evaluate(q,en)=(None,u)|-_=>rewrite H;
exact(IH u (eq_trans(evaluate_code_invariant _ _ _ _ H)Code)Rest Mark Within)end.
Qed.

Local Lemma installed_mpt_workspace_use {F}(start caller:state 64 F)p:
mapped start ->reached Qz1e.entry_call start p caller ->
mpt_workspace_use p=true ->
code(startup_mpt_state start)=guest_table /\
reached after_mpt_startup(startup_mpt_state start)p caller.
Proof.
intros Map At Mark.
destruct(reach_first _ _ _ _ At)as[(<- & <-)|(body & entry & Edge & Within)];[discriminate Mark|].
inversion Edge;subst.
match goal with E:Qz81.entry_call _ _ _ _ _ _ |- _=>destruct E as(vs & Args & Look & Fuel)end.
cbn[OPT_MMAP]in Args;injection Args as <-.
unfold lookup_code in Look;rewrite(proj1 Map),entry_declaration in Look.
destruct(_ && _)%bool in Look;[injection Look as <- <- _|discriminate Look].
change(reached(followed_by mpt_start_stages after_mpt_startup)(set_locals FEMPTY(dec_clock start))p caller)in Within.
destruct(workspace_use_after_stages (set_locals FEMPTY(dec_clock start)) caller mpt_start_stages after_mpt_startup p
(proj1 Map)(proj2 workspace_use_after_initializers)Mark Within)as(Code & Rest).
change(reached after_mpt_startup(startup_mpt_state start)p caller)in Rest.
change(code(startup_mpt_state start)=guest_table)in Code.
exact(conj Code Rest).
Qed.

Theorem account_encoder_installed_scratch {F}(start caller:state 64 F)p args:
mapped start ->reached Qz1e.entry_call start p caller ->
calls_here p(strlit "encode_account")args ->
FLOOKUP(globals caller)(strlit "mpt_hash_scratch")=
FLOOKUP(globals(startup_mpt_state start))(strlit "mpt_hash_scratch").
Proof.
intros Map At Here.
assert(Mark:mpt_workspace_use p=true).
{ unfold mpt_workspace_use;apply orb_true_iff;left.
unfold invokes_name;destruct p;cbn[calls_here]in Here;try contradiction;
destruct Here as[-> _];reflexivity. }
destruct(installed_mpt_workspace_use start caller p Map At Mark)as(Code & Rest).
destruct mpt_scratch_checks as(Closed & Safe & _).
exact(proj2(reached_keeps_key _ _ Closed _ _ _ _ Code Safe Rest)).
Qed.

Local Example nibble_workspace_kept:
forallb(entry_ok(strlit "mpt_nib_scratch")after_mpt_calls)(functions guestAst)=true /\
keeps_key(strlit "mpt_nib_scratch")after_mpt_calls after_mpt_startup=true.
Proof. vm_compute;split;reflexivity. Qed.

Theorem key_to_nibbles_installed_scratch {F}(start caller:state 64 F)p args:
mapped start ->reached Qz1e.entry_call start p caller ->
calls_here p(strlit "key_to_nibbles")args ->
FLOOKUP(globals caller)(strlit "mpt_nib_scratch")=
FLOOKUP(globals(startup_mpt_state start))(strlit "mpt_nib_scratch").
Proof.
intros Map At Here.
assert(Mark:mpt_workspace_use p=true).
{ unfold mpt_workspace_use;apply orb_true_iff;right.
unfold invokes_name;destruct p;cbn[calls_here]in Here;try contradiction;
destruct Here as[-> _];reflexivity. }
destruct(installed_mpt_workspace_use start caller p Map At Mark)as(Code & Rest).
destruct nibble_workspace_kept as(Closed & Safe).
exact(proj2(reached_keeps_key _ _ Closed _ _ _ _ Code Safe Rest)).
Qed.
End Qz150d.

Module Qz150e.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1c6 Qz123d Qz3 Qz1 Qzfbb Qz927 Qz18 Qz8e9 Qz9d Qze1 Qz31e Qz81 Qz54 Qz3ab Qz150d Qz1485 Qze3 Qz5 Qz1e Qz173 Qzb6 Qz4f.

Open Scope N_scope.
Local Opaque evaluate guest_table.
Local Definition loc x:=Var Local(strlit x):exp 64.
Local Definition nibble_out:=Var Global(strlit "mpt_nib_scratch"):exp 64.
Local Definition nibble_args:=[loc "key_hash32";Const(n2w 32);nibble_out].
Local Definition fill_nibbles:=Call(Some(None,None))(strlit "key_to_nibbles")nibble_args.
Local Definition follow_trie:=Call None(strlit "trie_walk")[loc "root";nibble_out;Const(n2w 64)].

Local Example replay_lookup_checked:
function_body guestFn_trie_lookup=Seq fill_nibbles follow_trie.
Proof. reflexivity. Qed.

Local Example replay_nibble_decl:
FLOOKUP guest_table(strlit "key_to_nibbles")=
Some([(strlit "key",One);(strlit "n",One);(strlit "out",One)],
(function_body guestFn_key_to_nibbles,One)).
Proof. vm_compute;reflexivity. Qed.

Local Definition follow_trie_calls f:=bool_decide(f=strlit "trie_walk").
Local Lemma follow_trie_readonly {F}:@observed_env F _ (fun s=>s) follow_trie_calls.
Proof.
unfold follow_trie_calls;intros f Name;apply bool_decide_spec in Name;subst f.
eapply(obs_decl _ [(strlit "node",One);(strlit "nibs",One);(strlit "nlen",One)]
(function_body guestFn_trie_walk)(Comb[One;One;One])).
- vm_compute;reflexivity.
- exact(@read_only_observation F _ (fun s=>s) walk_reads walk_read_env
(function_body guestFn_trie_walk) ltac:(vm_compute;reflexivity)).
Qed.

Local Lemma follow_trie_frame {F}(s t:state 64 F)ret:
code s=guest_table ->evaluate(follow_trie,s)=(Some(panSem.Return ret),t) ->
state_frame t=state_frame s.
Proof.
intros Code Run;unfold follow_trie in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
destruct(extra.OPT_MMAP _ _)as[vs|]in Run;[|discriminate Run].
rewrite Code in Run;destruct(lookup_code _ _ _)as[[body[ls rt]]|]eqn:Lookup in Run;[|discriminate Run].
destruct(clock s=?0);[discriminate Run|];rewrite fix_clock_evaluate in Run.
destruct(evaluate(body,set_locals ls(dec_clock s)))as[[r|]mid]eqn:E in Run;
[destruct r|];try discriminate Run.
destruct(negb _)in Run;[discriminate Run|].
injection Run as _ <-.
exact(@follow_trie_readonly F(strlit "trie_walk")eq_refl vs body ls rt Lookup
(set_locals ls(dec_clock s))mid (Some(panSem.Return v)) Code E).
Qed.

Theorem returning_replay_trie_lookup_frame {F}(start en s t:state 64 F) ws hi ret:
mapped start ->reached Qz1e.entry_call start (function_body guestFn_trie_lookup)s ->
(forall p,FLOOKUP(globals(startup_mpt_state start))(strlit "mpt_nib_scratch")=Some(ValWord p) ->
w2n p+64<=hi) ->
hi<=w2n ws ->replay_registry_interval en ws hi s ->
evaluate(function_body guestFn_trie_lookup,s)=(Some(panSem.Return ret),t) ->
replay_registry_interval en ws hi t.
Proof.
intros Map Scope Workspace Hi ((hp & Heap & Ws & Limit) & Keep) Run.
pose proof(path_code _ _ (proj1 Map) _ _ Scope)as Code.
rewrite replay_lookup_checked in Scope,Run.
destruct(returning_sequence fill_nibbles follow_trie s t ret eq_refl Run)as(u & Fill & Walk).
assert(Here:calls_here fill_nibbles(strlit "key_to_nibbles")nibble_args)by(split;reflexivity).
pose proof(reached_child _ _ _ _ _ _ Scope(seq_left_run _ _ _))as Site.
pose proof(key_to_nibbles_installed_scratch start s fill_nibbles nibble_args Map Site Here)as Binding.
destruct(call_none _ _ _ _ Fill)as(body & ls & rt & value & mid & Enter & Body & ->).
destruct(checked_scalar_call_argument s(strlit "key_to_nibbles")nibble_args
body ls rt _ _ _ 2%nat(strlit "out")nibble_out Code Enter replay_nibble_decl eq_refl eq_refl)
as(dst & -> & Addr & Dst).
change(FLOOKUP(globals s)(strlit "mpt_nib_scratch")=Some(ValWord dst))in Addr.
rewrite Binding in Addr;pose proof(Workspace dst Addr)as End.
destruct(checked_scalar_call_argument s(strlit "key_to_nibbles")nibble_args
_ ls rt _ _ _ 1%nat(strlit "n")(Const(n2w 32))Code Enter replay_nibble_decl eq_refl eq_refl)
as(n & _ & [= <-] & Len).
assert(Room:w2n dst+64<=dimword 64)by(pose proof(w2n_lt heap_limit);lia).
destruct(nibble_output_range _ mid dst(n2w 32)value Dst Len
ltac:(vm_compute;reflexivity)ltac:(change(w2n dst+64<=dimword 64);exact Room)Body)
as(Globals & Outside).
pose proof(path_code _ _ (proj1 Map) _ _
(reached_child _ _ _ _ _ _ Scope(seq_right_run _ _ _ _ Fill)))as MidCode.
pose proof(follow_trie_frame (set_locals(locals s)mid)t ret MidCode Walk)as Data.
assert(G:globals t=globals mid)by exact(f_equal (@globals 64 F)Data).
assert(M:memory t=memory mid)by exact(f_equal (@memory 64 F)Data).
split;[exists hp;rewrite G,Globals;auto|].
intros a L U;rewrite M,Outside;[exact(Keep a L U)|right;change(w2n dst+64<=w2n a);lia].
Qed.
End Qz150e.

Module Qz150f.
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
Import Parameters.
Import Qzab2 Qz4f7 Qz1c6 Qz3 Qz1 Qz150a Qzfbb Qz44f Qz197 Qz927 Qz18 Qz2ac Qz40 Qz7fe Qze1 Qz31e Qz81 Qz55 Qz3ab Qz1489 Qz150c Qz1485 Qz150e Qze3 Qz5 Qz1010 Qz1e Qz173.

Open Scope N_scope.
Local Opaque evaluate guest_table.
Local Abbreviation replay_body:=(function_body guestFn_compute_state_root).
Local Abbreviation leaf_body:=(function_body guestFn_ws_account_leaf).
Local Abbreviation lookup_body:=(function_body guestFn_trie_lookup).
Local Definition loc x:=Var Local(strlit x):exp 64.

Local Definition release_leaf_heap:prog 64:=Seq release_payload_mark(panLang.Return(loc "r")).
Local Definition leaf_trie_read:prog 64:=
DecCall(strlit "r")(Comb[One;One;One])(strlit "trie_lookup")
[panLang.Load One(Op Add[Var Global(strlit "ws");Const(n2w 24)]);loc "h"]release_leaf_heap.
Local Definition leaf_allocate:prog 64:=
DecCall(strlit "h")One(strlit "alloc")[Const(n2w 32)](Seq account_hash leaf_trie_read).
Local Definition leaf_open:prog 64:=
DecCall(strlit "mark")One(strlit "heap_mark")[]leaf_allocate.

Local Example replay_leaf_shape:leaf_body=leaf_open.
Proof. reflexivity. Qed.

Local Example replay_leaf_trie_decl:
FLOOKUP guest_table(strlit "trie_lookup")=
Some([(strlit "root",One);(strlit "key_hash32",One)],(lookup_body,Comb[One;One;One])).
Proof. vm_compute;reflexivity. Qed.

Lemma returning_local_binding {F} key shape f args tail(s t:state 64 F)ret:
evaluate(DecCall key shape f args tail,s)=(Some(panSem.Return ret),t) ->
exists body ls rt value mid last,Qz81.entry_call s f args body ls rt /\
evaluate(body,set_locals ls(dec_clock s))=(Some(panSem.Return value),mid) /\
let next:=set_var key value(set_locals(locals s)mid)in
lchild(DecCall key shape f args tail)s tail next /\
evaluate(tail,next)=(Some(panSem.Return ret),last) /\t=leave_local s last key.
Proof.
rewrite evaluate_eqn;cbn[evaluate_body].
destruct(OPT_MMAP _ _)as[vs|]eqn:A;[|discriminate].
destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:L;[|discriminate].
destruct(clock s=?0)eqn:C;[discriminate|apply N.eqb_neq in C].
rewrite fix_clock_evaluate;destruct(evaluate(b,_))as[[r|]z]eqn:R;[destruct r|];try discriminate.
destruct(_ && _)%bool eqn:S;[|discriminate];apply andb_true_iff in S as(X & Y);apply bool_decide_spec in X,Y.
destruct(evaluate(tail,_))as[o last]eqn:E;intros[= -> <-].
assert(Enter:Qz81.entry_call s f args b ls rt)by(exists vs;auto).
exists b,ls,rt,v,z,last;split;[exact Enter|split;[exact R|]].
split;[exact(l_cont key shape f args tail s b ls rt v z Enter R X Y)|auto].
Qed.

Local Lemma heap_mark_keeps_memory_globals {F}(s t:state 64 F)ret:
code s=guest_table ->
evaluate(function_body guestFn_heap_mark,s)=(Some(panSem.Return ret),t) ->
memory_globals t=memory_globals s.
Proof.
exact(read_only_sound (fun _=>false)ltac:(intros f No;discriminate No)
(function_body guestFn_heap_mark)eq_refl s t _).
Qed.

Import Qz1488.
Theorem scoped_returning_replay_account_leaf_frame {F}(local:bool)(start en s t:state 64 F)ws hi ret:
mapped start ->base_addr start=n2w sourceBase ->
reached Qz1e.entry_call start (lookup_scope local) en ->reached (lookup_scope local) en leaf_body s ->
allocated_through(w2n ws)(globals en) ->w2n sponge_frontier<=hi ->hi<=w2n ws ->
(forall p,FLOOKUP(globals(startup_mpt_state start))(strlit "mpt_nib_scratch")=Some(ValWord p) ->
w2n p+64<=hi) ->
replay_registry_interval en ws hi s ->
evaluate(leaf_body,s)=(Some(panSem.Return ret),t) ->
replay_registry_interval en ws hi t.
Proof.
intros Map Base From Scope Alloc Sponge Hi Nibbles P0 Total.
pose proof(path_mapped _ _ _ _ Map From)as EntryMap.
pose proof(path_code _ _ (proj1 EntryMap) _ _ Scope)as Code.
assert(Preserve:forall a b:state 64 F,memory_globals b=memory_globals a ->
replay_registry_interval en ws hi a ->replay_registry_interval en ws hi b)
by(intros a b Frame Own;exact(replay_registry_interval_frame en a b ws hi Frame Own)).
pose proof Total as Run;rewrite replay_leaf_shape in Run.
destruct(returning_local_binding _ _ _ _ _ s t ret Run)
as(body & ls & rt & value & mid & last & Enter & Mark & AllocEdge & AllocRun & Output).
pose proof Enter as(vs & Args & Look & Time).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ Code heap_mark_entry Look)as ->.
lazymatch type of AllocRun with evaluate(_,?state)=_=>set(pre:=state)in * end.
assert(AtAlloc:lreach leaf_body s leaf_allocate pre).
{ rewrite replay_leaf_shape;exact(lrs _ _ _ _ _ _ (lr0 _ _)AllocEdge). }
pose proof(heap_mark_keeps_memory_globals (set_locals ls(dec_clock s))mid value Code Mark)as Same.
assert(Ppre:replay_registry_interval en ws hi pre)by exact(Preserve s pre Same P0).
destruct(returning_local_binding _ _ _ _ _ pre last ret AllocRun)
as(callee & ls2 & rt2 & ptr & malloc & last2 & Enter2 & AllocBody & HashEdge & HashRun & Exit).
pose proof(scoped_replay_allocator_keeps_registry local en ws hi leaf_allocate(strlit "alloc")[Const(n2w 32)]
EntryMap eq_refl pre callee ls2 rt2 _ malloc
(reached_trans _ _ _ _ _ _ Scope(lreach_reached _ _ _ _ AtAlloc))Ppre Enter2 AllocBody Logic.I)as Palloc.
lazymatch type of HashRun with evaluate(_,?state)=_=>set(h:=state)in * end.
assert(HashPrefix:lreach leaf_body s(Seq account_hash leaf_trie_read)h)
by exact(lrs _ _ _ _ _ _ AtAlloc HashEdge).
destruct(returning_sequence account_hash leaf_trie_read h last2 ret eq_refl HashRun)
as(read & Hash & TrieRun).
assert(HashSite:lreach leaf_body s account_hash h)
by exact(lrs _ _ _ _ _ _ HashPrefix(l_seql account_hash leaf_trie_read h)).
destruct(call_none _ _ _ _ Hash)as(hashfn & hls & hrt & hval & hashed & EntHash & HashBody & ->).
pose proof(scoped_returning_replay_leaf_hash local start en s h hashed ws hi hashfn hls hrt hval
Map Base From Alloc Scope HashSite Sponge EntHash Palloc HashBody)as Phash.
set(lookup:=set_locals(locals h)hashed)in *.
assert(LookScope:reached (lookup_scope local) en leaf_trie_read lookup).
{ apply(reached_trans _ _ _ _ _ _ Scope),lreach_reached.
exact(lrs _ _ _ _ _ _ HashPrefix(l_seqr account_hash leaf_trie_read h lookup Hash)). }
destruct(returning_local_binding _ _ _ _ _ lookup last2 ret TrieRun)
as(trie & tls & trt & result & walked & last3 & EntTrie & Walk & DropEdge & Drop & Return).
pose proof(entry_reached _ _ _ _ _ _ _ _ _ LookScope (conj eq_refl eq_refl) EntTrie)as TrieAt.
pose proof(path_code _ _ (proj1 EntryMap) _ _ LookScope)as LookupCode.
pose proof EntTrie as(av & A & L & Tick).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ LookupCode replay_leaf_trie_decl L)as ->.
pose proof(returning_replay_trie_lookup_frame start en (set_locals tls(dec_clock lookup))walked ws hi result
Map(reached_trans _ _ _ _ _ _ From TrieAt)Nibbles Hi Phash Walk)as(_ & Words).
lazymatch type of Drop with evaluate(_,?state)=_=>set(done:=state)in * end.
assert(Done:reached (lookup_scope local) en release_leaf_heap done).
{ exact(reached_child _ _ _ _ _ _ LookScope(lchild_child _ _ _ _ DropEdge)). }
destruct(returning_sequence release_payload_mark (panLang.Return(loc "r")) done last3 ret eq_refl Drop)
as(after & Release & End).
pose proof(release_mark_memory done after(path_code _ _ (proj1 EntryMap) _ _ Done)Release)as Memory.
pose proof(returned_empty_locals _ _ _ _ End)as Final.
destruct(P0)as((old & Heap & Room) & _).
split.
- exists old;split;[exact(account_leaf_restores_heap s t old ret Code Heap Total)|exact Room].
- intros a Above Below;rewrite Output,Exit,Return,Final.
change(memory after a=memory en a);rewrite Memory;exact(Words a Above Below).
Qed.
End Qz150f.

Module Qz1510.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qz318 Qz3ad Qz319 Qz3ae Qz2db Qz5be Qz7c1 Qz31e Qz3ab Qz81 Qze1 Qz5 Qz3 Qz3b7.

Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz333 Qz3ac Qz332 Qz31b.
Local Abbreviation decoder:=(function_body guestFn_decode_account_from_leaf).
Theorem decoder_return_floor {F}(s t:state 64 F) low ret:
code s=guest_table ->allocated_through low(globals s) ->
evaluate(decoder,s)=(Some(panSem.Return ret),t) ->allocated_through low(globals t).
Proof.
intros C Init Run.
assert(Marks:check_marks [] decoder=true)by(vm_compute;reflexivity).
assert(Pure:writes_other_heap decoder=true)by(vm_compute;reflexivity).
assert(NoInit:forall q y args,reached decoder s q y ->calls_here q(strlit "mem_init")args ->False).
{ intros q y args Visit Here;destruct permanent_sponge_checks as(Closed & _).
pose proof(excluded_reach _ _ Closed decoder s _ _ C eq_refl Visit)as Off.
destruct q;cbn[calls_here]in Here;try contradiction;destruct Here as[-> _];discriminate Off. }
assert(Saved:saved_floor_from decoder s low 0).
{ apply(all_saved_floors decoder s low C Marks);intros lower Old k sh tail u Site Bound.
exact(reached_pointer_property decoder s lower (above_floor low) C
(reachable_floor_writer decoder s low C NoInit lower Old)
heap_observer observer_table Init Pure _ _ Site eq_refl Bound). }
exact(pointer_run_post decoder s 0 (above_floor low) C (reachable_floor_writer decoder s low C NoInit 0 Saved)
(decoder,s)(reached_root _ _)Pure _ _ Run Logic.I (N.le_0_l _) Init).
Qed.
End Qz1510.

Module Qz1511.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Parameters.
Import Qzbcc Qz459 Qz123d Qz3 Qz1 Qz318 Qzcfc Qz3de Qz453 Qz18 Qzd03 Qz5d5 Qz5f7 Qz454 Qze1 Qz630 Qz31e Qz81 Qz3ab Qz1485 Qz150b Qz330 Qze3 Qz5 Qz1010 Qz1e Qz44d Qz63 Qz4f.

Open Scope N_scope.
Local Opaque evaluate guest_table.
Local Abbreviation replay_body:=(function_body guestFn_compute_state_root).
Local Abbreviation optional_body:=(function_body guestFn_ws_get_account_optional).

Local Example replay_decode_observer_checked:
forallb(excluded_entry decode_site arena_family)(functions guestAst)=true /\
forallb(excluded_entry decode_site init_only)(functions guestAst)=true /\
excludes_site decode_site init_only first_initializer=true.
Proof. vm_compute;repeat split;reflexivity. Qed.

Local Example replay_decoder_decl:
FLOOKUP guest_table(strlit "decode_account_from_leaf")=
Some([(strlit "p",One);(strlit "n",One);(strlit "acct_out",One)],
(function_body guestFn_decode_account_from_leaf,One)).
Proof. vm_compute;reflexivity. Qed.

Import Qz1488 Qz126a Qz1510.
Theorem scoped_returning_replay_decoder_keeps_registry {F}(local:bool)(start en entry caller t final:state 64 F)
ws hi lower args body ls rt ret outcome:
mapped start ->base_addr start=n2w sourceBase ->
(forall key,List.In key root_constants ->global_word start key) ->
unpaired_releases_from Qz1e.entry_call start lower ->
saved_pair_words Qz1e.entry_call start lower ->
reached Qz1e.entry_call start (lookup_scope local) en ->
evaluate(lookup_scope local,en)=(outcome,final) ->lower<=clock final ->
allocated_through(w2n ws)(globals en) ->8<=w2n ws ->
reached (lookup_scope local) en optional_body entry ->
lreach optional_body entry decode_call caller ->
Qz81.entry_call caller(strlit "decode_account_from_leaf")args body ls rt ->
args=decode_args ->
replay_registry_interval en ws hi caller ->
evaluate(body,set_locals ls(dec_clock caller))=(Some(panSem.Return ret),t) ->
replay_registry_interval en ws hi t.
Proof.
intros Map Base Constants Standalone Saved From Whole Low Alloc Ws Scope Visit Enter -> (Live & Keep) Run.
pose proof(reached_trans _ _ _ _ _ _ Scope(lreach_reached _ _ _ _ Visit))as Replay.
pose proof(reached_trans _ _ _ _ _ _ From Replay)as Actual.
pose proof(path_code _ _ (proj1 Map) _ _ From)as Code.
pose proof(path_code _ _ (proj1 Map) _ _ Actual)as CallerCode.
pose proof(reached_exit_clock _ _ _ _ Replay)as Seen;rewrite Whole in Seen.
destruct replay_decode_observer_checked as(ArenaTable & InitTable & First).
destruct(paired_source_arena decode_site start caller decode_call lower
ArenaTable InitTable eq_refl eq_refl First ltac:(intros tag;destruct tag;reflexivity)ltac:(intros;reflexivity)
Map Base Standalone Saved eq_refl Actual (N.le_trans _ _ _ Low Seen))as(hp & fp & sp & Ptr & Arenas).
destruct Live as(actual & Heap & Live).
change(FLOOKUP(globals caller)(strlit "heap_ptr")=Some(ValWord actual))in Heap.
rewrite(proj1 Ptr)in Heap;injection Heap as <-.
assert(Placed:Qz1268.placed_lexical_buffer caller(strlit "a")56(w2n ws)).
{ destruct local;[exact(optional_decoder_buffer en entry caller _ _ Code Alloc Scope Visit eq_refl)|
exact(replay_witness_decoder_buffer en entry caller _ _ Code Alloc Scope Visit eq_refl)]. }
destruct Placed as(out & Out & Fresh & Extent).
destruct(checked_scalar_call_argument caller(strlit "decode_account_from_leaf")decode_args body ls rt _ _ _
2%nat(strlit "acct_out")(Var Local(strlit "a"))CallerCode Enter replay_decoder_decl eq_refl eq_refl)
as(dst & _ & Address & Destination).
change(eval caller(Var Local(strlit "a"))=Some(ValWord out))in Out.
rewrite Out in Address;injection Address as <-.
assert(Here:calls_here decode_call(strlit "decode_account_from_leaf")decode_args)by(split;reflexivity).
assert(Fit:w2n out+56<=dimword 64)by(pose proof(w2n_lt heap_limit);lia).
set(z:=set_locals ls(dec_clock caller))in *.
assert(Decl:body=function_body guestFn_decode_account_from_leaf).
{ pose proof Enter as(vs & _ & Lookup & _).
exact(Qz173.mapped_body _ _ _ _ _ _ _ _ _ CallerCode replay_decoder_decl Lookup). }
split.
- subst body;refine(decoder_return_floor z t (w2n ws) ret CallerCode _ Run).
exists hp;split;[exact(proj1 Ptr)|exact Live].
- intros a Above Below;rewrite <-(Keep a Above Below).
refine(older_decoder_cell start caller t decode_call decode_args body ls rt ret a out Map Base Actual Here Enter Constants
Destination ltac:(lia) Fit _ Run).
exists hp,fp,sp;split;[exact Ptr|split;[exact Arenas|]];lia.
Qed.
End Qz1511.

Module Qz1512.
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
Import Qzbcc Qz4f7 Qz1c6 Qz3 Qz1 Qz150a Qzfbb Qz44f Qzcfc Qz3de Qz927 Qz18 Qz8e9 Qz2ac Qz5d5 Qz40 Qze1 Qz31e Qz81 Qz55 Qz3ab Qz150f Qz1489 Qz1502 Qz1511 Qz1485 Qz330 Qze3 Qz5 Qz1010 Qz1e Qzbcb Qz173.

Open Scope N_scope.
Local Opaque evaluate guest_table.
Local Abbreviation replay_body:=(function_body guestFn_compute_state_root).
Local Abbreviation leaf_body:=(function_body guestFn_ws_account_leaf).
Local Definition loc x:=Var Local(strlit x):exp 64.

Local Definition no_account_branch:prog 64:=
If(Cmp Equal(RField 0(loc "leaf"))(Const(n2w 0)))(panLang.Return(Const(n2w 1)))Skip.

Local Definition optional_allocate:prog 64:=
DecCall(strlit "a")One(strlit "alloc")[Const(n2w 56)]
(Seq decode_call(panLang.Return(loc "a"))).

Local Definition optional_after_leaf:=Seq no_account_branch optional_allocate.

Local Example replay_optional_shape:optional_account_body=
DecCall(strlit "leaf")(Comb[One;One;One])(strlit "ws_account_leaf")[loc "addr"]optional_after_leaf.
Proof. reflexivity. Qed.

Local Example replay_account_leaf_decl:
FLOOKUP guest_table(strlit "ws_account_leaf")=
Some([(strlit "addr",One)],(leaf_body,Comb[One;One;One])).
Proof. vm_compute;reflexivity. Qed.

Local Lemma no_account_branch_frame {F}(en s t:state 64 F) ws hi r:
code s=guest_table ->replay_registry_interval en ws hi s ->
evaluate(no_account_branch,s)=(r,t) ->replay_registry_interval en ws hi t.
Proof.
intros Code Own Run;apply(replay_registry_interval_frame en s t ws hi);[|exact Own].
exact(read_only_sound (fun _=>false)ltac:(intros f NotRead;discriminate NotRead)no_account_branch
eq_refl s t r Code Run).
Qed.

Import Qz1488.
Theorem scoped_optional_account_frame_on_return {F}(local:bool)(start en final:state 64 F)ws hi lower outcome:
mapped start ->base_addr start=n2w sourceBase ->
(forall key,List.In key root_constants ->global_word start key) ->
unpaired_releases_from Qz1e.entry_call start lower ->
saved_pair_words Qz1e.entry_call start lower ->
reached Qz1e.entry_call start (lookup_scope local) en ->
evaluate(lookup_scope local,en)=(outcome,final) ->lower<=clock final ->
w2n sponge_frontier<=hi ->
(forall p,FLOOKUP(globals(startup_mpt_state start))(strlit "mpt_nib_scratch")=Some(ValWord p) ->w2n p+64<=hi) ->hi<=w2n ws ->
allocated_through(w2n ws)(globals en) ->
optional_account_frame (lookup_scope local) en (replay_registry_interval en ws hi).
Proof.
intros Map Base Constants Standalone Saved From Whole Low Sponge Nibble Hi Alloc s t ret Scope Run Prior.
pose proof(path_mapped _ _ _ _ Map From)as EntryMap.
pose proof(path_code _ _ (proj1 EntryMap) _ _ Scope)as Code.
assert(Eight:8<=w2n sponge_frontier)by(change(8<=2701132496);lia).
assert(Ws:8<=w2n ws)by lia.
rewrite replay_optional_shape in Run.
destruct(returning_local_binding _ _ _ _ _ s t ret Run)
as(body & ls & rt & value & mid & last & Enter & Leaf & Edge & Tail & ->).
pose proof Enter as(vs & Args & Lookup & Time).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ Code replay_account_leaf_decl Lookup)as ->.
assert(LeafAt:reached (lookup_scope local) en leaf_body(set_locals ls(dec_clock s))).
{ refine(entry_reached _ _ _ _ _ _ _ _ _ Scope _ Enter).
rewrite replay_optional_shape;split;reflexivity. }
assert(Nib:forall p,FLOOKUP(globals(startup_mpt_state start))(strlit "mpt_nib_scratch")=Some(ValWord p) ->
w2n p+64<=hi)by exact Nibble.
pose proof(scoped_returning_replay_account_leaf_frame local start en (set_locals ls(dec_clock s))mid ws hi value
Map Base From LeafAt Alloc Sponge Hi Nib Prior Leaf)as AfterLeaf.
lazymatch type of Tail with evaluate(_,?state)=_=>set(z:=state)in * end.
assert(Later:lreach optional_account_body s optional_after_leaf z).
{ rewrite replay_optional_shape;exact(lrs _ _ _ _ _ _ (lr0 _ _)Edge). }
pose proof(path_code _ _ Code _ _ (lreach_reached _ _ _ _ Later))as CodeZ.
change(evaluate(Seq no_account_branch optional_allocate,z)=(Some(panSem.Return ret),last))in Tail.
rewrite evaluate_eqn in Tail;cbn[evaluate_body]in Tail;rewrite fix_clock_evaluate in Tail.
destruct(evaluate(no_account_branch,z))as[[r|]u]eqn:Guard in Tail.
- injection Tail as _ Last;subst last.
exact(no_account_branch_frame en z u ws hi _ CodeZ AfterLeaf Guard).
- assert(AtAlloc:lreach optional_account_body s optional_allocate u)
by exact(lrs _ _ _ _ _ _ Later(l_seqr no_account_branch optional_allocate z u Guard)).
pose proof(no_account_branch_frame en z u ws hi _ CodeZ AfterLeaf Guard)as PriorAlloc.
unfold optional_allocate in Tail.
destruct(returning_local_binding _ _ _ _ _ u last ret Tail)
as(alloc & als & art & record & allocated & last' & AllocEnter & Allocate & AllocEdge & Rest & ->).
pose proof(scoped_replay_allocator_keeps_registry local en ws hi optional_allocate(strlit "alloc")[Const(n2w 56)]
EntryMap eq_refl u alloc als art _ allocated
(reached_trans _ _ _ _ _ _ Scope(lreach_reached _ _ _ _ AtAlloc))
PriorAlloc AllocEnter Allocate Logic.I)as AfterAlloc.
lazymatch type of Rest with evaluate(_,?state)=_=>set(d:=state)in * end.
assert(DecodePrefix:lreach optional_account_body s(Seq decode_call(panLang.Return(loc "a")))d)
by exact(lrs _ _ _ _ _ _ AtAlloc AllocEdge).
assert(DecodeSite:lreach optional_account_body s decode_call d)
by exact(lrs _ _ _ _ _ _ DecodePrefix(l_seql decode_call _ d)).
destruct(returning_sequence decode_call (panLang.Return(loc "a")) d last' ret eq_refl Rest)
as(w & Decode & End).
destruct(call_none _ _ _ _ Decode)as(decoder & dls & drt & dval & decoded & DecoderEnter & Decoder & ->).
pose proof(scoped_returning_replay_decoder_keeps_registry local start en s d decoded final ws hi lower decode_args decoder dls drt dval outcome
Map Base Constants Standalone Saved From Whole Low Alloc Ws Scope DecodeSite DecoderEnter eq_refl AfterAlloc Decoder)as P.
pose proof(returned_empty_locals _ _ _ _ End)as Final;subst last'.
exact P.
Qed.
End Qz1512.

Module Qz1513.
Import Base.
Import words.
Import panSem.
Import Qz1491 Qz1490 Qz148e Qz378 Qz932 Qz92b Qz9ab Qz9b1 Qz9ac Qz1028 Qz67 Qz973 Qz4a Qz159 Qz1029 Qz935.

Open Scope N_scope.

Import alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import Qz14d4 Qz14c4 Qz14ac Qz5 Qz3 Qze1.
Import finite_map.
Import Parameters.
Import Qz1507 Qz1509 Qz1512 Qz927 Qz1502 Qzcfc Qz3de Qz330 Qz5d5 Qzbcb Qz197 Qz2f2 Qz4f Qz1485 Qz3ab Qz81 Qz18 Qz1e Qz1 Qz2b5 Qz17c ProtectedGlobal Qz44f Qz8e8 Qz1488 Qze3 Qz31e.
Theorem optional_account_graph_on_return {F}(start s t:state 64 F)h out sec ret:
mapped start ->base_addr start=n2w sourceBase ->
(forall key,List.In key root_constants ->global_word start key) ->
unpaired_releases_from Qz1e.entry_call start 0 ->saved_pair_words Qz1e.entry_call start 0 ->
reached Qz1e.entry_call start optional_account_body s ->account_loop_graph s h out sec ->
evaluate(optional_account_body,s)=(Some(panSem.Return ret),t) ->account_loop_graph t h out sec.
Proof.
intros M B Constants P S At (hp & root & live & kinds & Graph & Paths) Run.
pose proof(proj1 Graph)as Hp;pose proof(proj1(proj2 Graph))as Hash.
destruct(optional_entry_heap start s M B At)as(old & Old & _ & Lim & Al).
unfold heap_ptr_at in Hp;rewrite Hp in Old;injection Old as <-.
assert(Alloc:allocated_through(w2n hp)(globals s))by(exists hp;split;[exact Hp|split;[lia|exact Lim]]).
set(lo:=key_workspace_end out).
assert(Front:w2n sponge_frontier<=lo)by(unfold lo,key_workspace_end;apply N.le_max_l).
assert(Nib:forall p,FLOOKUP(globals(startup_mpt_state start))(strlit "mpt_nib_scratch")=Some(ValWord p) ->w2n p+64<=lo).
{ intros p N;pose proof(optional_scratch_order start s M B At out Hash p N);
unfold lo,key_workspace_end;pose proof(N.le_max_r(w2n sponge_frontier)(w2n out+40));lia. }
assert(Fit:lo<=w2n hp)by(destruct Graph as(_ & _ & Size & Low & _);unfold lo;lia).
assert(Prior:replay_registry_interval s hp lo s)by(split;[exact Alloc|intros;reflexivity]).
pose proof(scoped_optional_account_frame_on_return true start s t hp lo 0 (Some(panSem.Return ret))
M B Constants P S At Run (N.le_0_l _) Front Nib Fit Alloc s t ret(reached_root _ _)Run
Prior)as((next & Next & Rise & _) & Words).
refine(account_graph_interval_frame s t h hp out root sec live kinds next optional_account_body _ Graph Paths Al Next Rise _ Run Words).
exact(run_keeps_key _ _ (proj1 mpt_scratch_checks)(optional_account_body,s)(path_code _ _ (proj1 M) _ _ At)eq_refl _ _ Run).
Qed.
End Qz1513.

Module Qz1514.
Import Base Classical.
Import words.
Import panSem.
Import Qz1491 Qz1490 Qz148e Qz378 Qz932 Qz92b Qz9ab Qz9b1 Qz9ac Qz1028 Qz67 Qz973 Qz4a Qz159 Qz1029 Qz935.

Open Scope N_scope.

Import alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import Qz14d4 Qz14c4 Qz14ac Qz5 Qz3 Qze1.
Import Ast.
Import Qz10bf Qzc08 Qze97 Qz64c Qz8e8 Qz1 Qz3ab Qz18 Qz81 ProtectedGlobal Qz17c Qz2b5 Qz4f.
Definition replay_trie_cells {F}(s:state 64 F)h hp root sec live kinds a:Prop:=
cells(witness_memory h hp kinds live)a \/cells(trie_handle h root sec)a \/witness_path_cells s live kinds a.
End Qz1514.

Module Qz1515.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Parameters.
Import Qz14ec Qz14d6 Qz14d5 Qz14d4 Qz14b2 Qz14b0 Qz14fc Qz159 Qz14e1 Qz14df Qz14de Qz14ed Qz14db Qz14e0 Qz14d3 Qz14f5 Qz14f4 Qz14f2 Qz14ef Qz951 Qz1490 Qz148f Qz14fb Qz14ac Qz935 Qz1492 Qz1494 Qz330 Qz5d5 Qz81 Qze1 Qz1010 Qz18 Qz1e Qze3 Qz31e Qz5 Qz3 Qz101e Qzc14 Qz1 Qz1218 Qz4f.
Import Qz1500 Qz8ad Qzfbb Qz380.
Import Qz1501 Qz1502 Qzc3 Qz891 Qz173 Qzbcb Qz54.
Import Qz1503 Qz1506 Qz1513 Qz1514 Qze98 Qze97 Qz10bf Qzc08 Qz123d Qzcfc Qz3de Qz2ac Qz609 Qz332 Qz454 Qz44d Qz318.
Open Scope N_scope.
Local Abbreviation replay:=(function_body guestFn_compute_state_root).


Local Definition cache_write(p:prog 64):=match p with Call _ f(Var Local m::_)=>bool_decide(f=strlit "htab_set") &&bool_decide(m=strlit "cache")|_=>false end.
Local Example cache_heap_checked:forallb(excluded_entry cache_write writer_family)(functions guestAst)=true /\
forallb(excluded_entry cache_write init_only)(functions guestAst)=true.
Proof. vm_compute;split;reflexivity. Qed.
Local Example table_decl:FLOOKUP guest_table(strlit "htab_set")=Some(
[(strlit "t",One);(strlit "key",One);(strlit "value",One)],(function_body guestFn_htab_set,One)).
Proof. vm_compute;reflexivity. Qed.
End Qz1515.

Module Qz1516.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1477 Qz184 Qz152 Qz1 Qz18 Qz4f Qz5 Qz3 Qz4d Qz159 Qz1c6 Qz54 Qz67.
Import Qz14d3 Qz31e Qz81 Qze1 Qz1010 Qzc3 Qzfbb Qz891 Qz64 Qz1011.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Definition normal_call_leaf (family:funname->bool)(p:prog 64):bool:=
match p with Skip|Assign Local _ _|panLang.Return _=>true
|Call(Some(None,None))f _|Call(Some(Some(Local,_),None))f _=>family f |_=>false end.
Definition returning_site_frame {F}(root:prog 64)(en:state 64 F)(P:state 64 F->Prop) p f args:=
forall s body ls rt ret t,lreach root en p s ->P s ->Qz81.entry_call s f args body ls rt ->
evaluate(body,set_locals ls(dec_clock s))=(Some(panSem.Return ret),t) ->P t.
Theorem checked_returning_calls {F} root(en:state 64 F)(P:state 64 F->Prop) family:
normal_region_check(normal_call_leaf family)family root=true ->
(forall s t,state_frame t=state_frame s ->P s ->P t) ->
(forall p f args,family f=true ->calls_here p f args ->returning_site_frame root en P p f args) ->
P en ->forall q s,lreach root en q s ->P s.
Proof.
intros Check Same Calls Initial q s Site.
assert(Atom:forall p,normal_call_leaf family p=true ->normal_region_phrase root en P p).
{ intros p Mark u t At Own Run;destruct p;cbn[normal_call_leaf]in Mark;try discriminate.
- rewrite evaluate_eqn in Run;injection Run as <-;exact Own.
- destruct v;try discriminate;destruct(assignment_state _ _ _ _ Run)as(x & _ & ->);eapply (Same u);[reflexivity|exact Own].
- destruct o as[[dst handler]|];try discriminate;destruct dst as[[scope key]|];[destruct scope|];destruct handler;try discriminate.
+ destruct(assignment_call _ _ _ _ _ Run)as(vs & body & ls & rt & val & z & Args & Lookup & Body & ->).
eapply (Same z);[reflexivity|];eapply(Calls (Call(Some(Some(Local,key),None))m l) m l Mark (conj eq_refl eq_refl) u body ls rt val z At Own);[exists vs;exact(conj Args(conj Lookup(assigned_call_clock _ _ _ _ _ Run)))|exact Body].
+ destruct(call_none _ _ _ _ Run)as(body & ls & rt & val & z & Enter & Body & ->).
eapply (Same z);[reflexivity|];exact(Calls (Call(Some(None,None))m l) m l Mark(conj eq_refl eq_refl) u body ls rt val z At Own Enter Body).
- rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;destruct(eval u e);try discriminate;destruct(_<=?_);discriminate. }
assert(Bind:forall key sh f args tail (st u:state 64 F),family f=true ->lreach root en(DecCall key sh f args tail)st ->
lchild(DecCall key sh f args tail)st tail u ->P st ->P u).
{ intros key sh f args tail st u Name At Edge Own;inversion Edge;subst.
match goal with Body:evaluate(_,_)=(Some(panSem.Return _),?z) |- _=>eapply(Same z);[reflexivity|]end;eapply(Calls (DecCall key (shape_of val) f args tail) f args Name(conj eq_refl eq_refl));eassumption. }
destruct(normal_region_at_site root en P (normal_call_leaf family)family Same Atom Bind q s Check Initial Site)as[(_ & Done)|(p & u & Leaf & At & Own & Last)];[exact Done|].
destruct(lreach_first _ _ _ _ Last)as[(_ & ->)|(? & ? & Edge & _)];[exact Own|].
inversion Edge;subst;cbn[normal_call_leaf]in Leaf;try discriminate.
match type of Leaf with context[match ?dst with _=>_ end]=>destruct dst as[[sc k]|];[destruct sc|];discriminate end.
Qed.
End Qz1516.

Module Qz1517.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1477 Qz184 Qz152 Qz1 Qz18 Qz4f Qz5 Qz3 Qz4d Qz159 Qze1 Qz1c6 Qz54 Qz67.
Import Qz1478 Qzeee Qzed5 Qzebc Qz10bf Qz670 Qzc06 Qze97 Qzc08 Qz3ab Qz64c.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Definition replay_table_pair {F} primary secondary (protect:word 64->Prop)(s:state 64 F):=
exists hp r peer,heap_ptr_at s hp /\w2n hp<=w2n heap_limit /\table_address r=primary /\table_address peer=secondary /\
table_bytes r=20 /\table_bytes peer=20 /\truncate_row s hp r /\truncate_row s hp peer /\apart_from(instance_segments peer)r /\
forall a,protect a ->separated_row_word hp r a /\separated_row_word hp peer a.
Lemma replay_pair_swap {F} primary secondary protect(s:state 64 F):
replay_table_pair primary secondary protect s ->replay_table_pair secondary primary protect s.
Proof.
intros(hp & r & peer & H & L & A & B & X & Y & R & Q & Apart & P).
exists hp,peer,r;split;[exact H|split;[exact L|split;[exact B|split;[exact A|split;[exact Y|split;[exact X|split;[exact Q|split;[exact R|split;[exact(apart_instances _ _ Apart)|]]]]]]]]].
intros a Hit;destruct(P a Hit);auto.
Qed.
Lemma separated_word_later (hp stop:word 64)row a:
w2n hp<=w2n stop ->separated_row_word hp row a ->separated_row_word stop row a.
Proof.
intros Grow(b & n & Low & Sz & Top & Apart & Own);exists b,n;split;[exact Low|split;[exact Sz|split;[lia|exact(conj Apart Own)]]].
Qed.
Theorem replay_pair_set {F}(s t:state 64 F)primary secondary protect key value ret:
replay_table_pair primary secondary protect s ->(forall hp,heap_ptr_at s hp ->aligned 3 hp) ->
w2n key+20+7<=w2n primary ->mapped s ->has_word s(strlit "t")primary ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
replay_table_pair primary secondary protect t /\forall a,protect a ->memory t a=memory s a.
Proof.
intros(hp & r & peer & H & Lim & <- & <- & Size & Bytes & Row & Peer & Apart & Protect) A Fit M T K V Run.
rewrite <-Size in Fit.
split;[|intros a Hit;exact(separated_row_set_word s t hp r key value ret a(proj1 Row)H Lim M T K V Run(proj1(Protect a Hit)))].
assert(Alloc:allocated_through(w2n hp)(globals s))by(exists hp;split;[exact H|lia]).
destruct(setter_keeps_frontier (w2n hp)s t _ M Alloc Run Logic.I)as(top & Ptr & Grow & Limit).
destruct(older_set_with_peer s t hp r peer key value ret Row Peer Apart H (A hp H) Lim Fit M T K V Run)as(P & [Same|(nodes & ord & stop & S & Al & New & Siblings)]).
- exists top,r,peer;split;[exact Ptr|split;[exact Limit|split;[reflexivity|split;[reflexivity|split;[exact Size|split;[exact Bytes|split;[exact(cache_heap_advance _ hp top _ Same Grow)|split;[exact(cache_heap_advance _ hp top _ P Grow)|split;[exact Apart|]]]]]]]]].
intros a Hit;destruct(Protect a Hit)as(X & Y);split;apply(separated_word_later hp top);assumption.
- unfold heap_ptr_at in S;rewrite Ptr in S;injection S as <-.
exists top,(relocated_row r hp nodes ord),peer;split;[exact Ptr|split;[exact Limit|split;[reflexivity|split;[reflexivity|split;[exact Size|split;[exact Bytes|split;[exact New|split;[exact(cache_heap_advance _ hp top _ P Grow)|split;[exact Siblings|]]]]]]]]].
intros a Hit;destruct(Protect a Hit)as(X & Y);split;[exact(moved_cache_separation t hp top r nodes ord a(proj1 New)Grow X)|exact(separated_word_later hp top peer a Grow Y)].
Qed.
End Qz1517.

Module Qz1518.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1477 Qz184 Qz152 Qz1 Qz18 Qz4f Qz5 Qz3 Qz4d Qz159 Qze1 Qz1c6 Qz54 Qz67.
Import Parameters.
Import Qz1482 Qz148b Qz1478 Qz6a4 Qzc0c Qz6aa Qz6a5 Qze96 Qzc06 Qze97 Qzc08 Qzebc Qzeb3 Qz158 Qz670 Qze99 Qz123d Qz81 Qz1010 Qz1489 Qz31e.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Definition after_root_table:prog 64:=match after_cache_copy with DecCall _ _ _ _ q=>q|_=>Skip end.
Local Example new_decl:FLOOKUP guest_table(strlit "htab_new")=Some([(strlit "key_len",One);(strlit "cap",One)],(function_body guestFn_htab_new,One)).
Proof. vm_compute;reflexivity. Qed.

Theorem replay_root_table_entry {F}(en caller:state 64 F)hp cache target:
mapped en ->heap_ptr_at en hp ->aligned 3 hp ->w2n hp<=w2n heap_limit ->truncate_row en hp cache ->
target<>after_cache_copy ->lreach after_cache_copy en target caller ->
exists u last roots,table_address roots=hp /\table_bytes roots=20 /\has_word u(strlit "new_roots")hp /\
mapped u /\heap_ptr_at u last /\aligned 3 last /\w2n hp+88<=w2n last<=w2n heap_limit /\
truncate_row u last cache /\truncate_row u last roots /\apart_from(instance_segments cache)roots /\
lreach after_cache_copy en after_root_table u /\lreach after_root_table u target caller.
Proof.
intros M H Al L Cache Diff At.
destruct(ProofBatch0068.Qz1482.binding_path _ _ _ _ after_root_table en caller target Diff At)as(pc & ls & rt & val & z & Enter & Body & Step & Tail).
set(args:=[Const(n2w 20);Const(n2w 64)]:list(exp 64)).
destruct(checked_scalar_call_argument en _ args pc ls rt _ _ _ 0%nat _ _ (proj1 M)Enter new_decl eq_refl eq_refl)
as(size & -> & Sz & K);change(Some(ValWord(n2w 20:word 64))=Some(ValWord size))in Sz;injection Sz as <-.
destruct(checked_scalar_call_argument en _ args _ ls rt _ _ _ 1%nat _ _ (proj1 M)Enter new_decl eq_refl eq_refl)
as(cap & _ & Cp & C);change(Some(ValWord(n2w 64:word 64))=Some(ValWord cap))in Cp;injection Cp as <-.
pose proof(proj1 Cache)as(Base & Width & Wide & Content).
assert(Top:w2n(table_address cache)+88<=w2n hp).
{ pose proof(reusable_table_contents_segments en hp _ _ _ _ Content Base Wide (table_address cache)88 (or_introl(conj eq_refl eq_refl)))as(_ & _ & Fit);exact Fit. }
set(entry:=set_locals ls(dec_clock en))in *.
destruct(returned_record_constructor entry z hp 20 24 32 val M H ltac:(lia) L Al ltac:(vm_compute;reflexivity) K C Body)
as(-> & stop & Ptr & Az & Ext & Empty).
destruct(empty_row_instance z hp stop account_index_table ltac:(lia) ltac:(apply block_row_compatible;apply in_or_app;right;left;reflexivity) Empty)
as(row & Addr & Bytes & Stride & BaseR & WidthR & WideR & ContentsR).
assert(New:truncate_row z stop row).
{ split;[exact(conj BaseR(conj WidthR(conj WideR(fresh_contents_reusable _ _ _ _ _ _ ContentsR))))|].
left;rewrite Addr;destruct Empty as(ks & ns & ord & half & _ & _ & E & _);exact E. }
destruct Enter as(vs & _ & Lookup & _);rewrite(proj1 M)in Lookup.
destruct(returning_replay_allocation en z (strlit "htab_new")vs _ ls rt hp (ValWord hp)eq_refl M H L Lookup Body)as(_ & Old).
destruct(evaluate_invariants _ _ _ _ Body)as(D & _ & Byte & _).
assert(Updated:truncate_row z stop cache)by exact(replay_older_cache_frame en z hp cache stop Cache ltac:(lia) D Byte Old).
set(u:=set_var(strlit "new_roots")(ValWord hp)(set_locals(locals en)z))in *.
exists u,stop,row;split;[exact Addr|split;[exact Bytes|split]].
- unfold u,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
- split;[exact(mapped_preserved _ _ _ _ Body M)|split;[exact Ptr|split;[exact Az|split;[exact Ext|split;[exact(truncate_row_data z u stop cache eq_refl eq_refl eq_refl Updated)|split;[exact(truncate_row_data z u stop row eq_refl eq_refl eq_refl New)|split;[|exact(conj Step Tail)]]]]]]].
intros b len d n Seg Target;pose proof(reusable_table_contents_segments en hp _ _ _ _ Content Base Wide b len Seg)as(_ & _ & Bound).
destruct (proj1 New) as(_ & _ & _ & _ & _ & _ & _ & _ & pos & next & live & slots & ((Tn & No & Eo) & Tk & Kn & _) & _).
destruct Target as[(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]];left;rewrite <-Addr in Bound;lia.
Qed.
End Qz1518.

Module Qz1519.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1477 Qz184 Qz152 Qz1 Qz18 Qz4f Qz5 Qz3 Qz4d Qz159 Qze1 Qz1c6 Qz54 Qz67.
Import Qz1518 Qz1482 Qz1517 Qz148b Qzebc Qze97 Qzc08 Qz670 Qz10bf Qz1010 Qz101e.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Local Abbreviation replay:=(function_body guestFn_compute_state_root).
Definition old_cache_words (fence a:word 64):Prop:=exists b n,88<=w2n b /\24<=n /\w2n b+n<=w2n fence /\contained_word b n a.
Lemma root_table_local {F}(en caller:state 64 F)roots target:
has_word en(strlit "new_roots")roots ->lreach after_root_table en target caller ->has_word caller(strlit "new_roots")roots.
Proof.
intros R S;unfold has_word;rewrite(lreach_lkeep (strlit "new_roots") after_root_table en target caller ltac:(vm_compute;reflexivity) S);exact R.
Qed.
Theorem initialized_replay_pair {F}(en caller:state 64 F)hp row bs target:
mapped en ->heap_ptr_at en hp ->aligned 3 hp ->w2n hp<=w2n heap_limit ->truncate_row en hp row ->table_bytes row=20 ->
FLOOKUP(globals en)(strlit "bs")=Some(ValWord bs) ->leaf_table_slot en bs 72(table_address row) ->
target<>replay ->target<>after_cache_copy ->lreach replay en target caller ->
exists copied u roots,lreach replay en after_cache_copy copied /\lreach after_cache_copy copied after_root_table u /\
has_word copied(strlit "cache")hp /\has_word u(strlit "new_roots")roots /\w2n hp+88<=w2n roots /\
mapped u /\replay_table_pair hp roots (old_cache_words hp)u /\lreach after_root_table u target caller.
Proof.
intros M H Al L Row Size Bs Slot Diff D2 Visit.
destruct(reached_cache_ownership true en caller hp row bs target(proj2 Row)M H Al L(proj1 Row)Bs Slot Diff Visit)
as(copied & c & next & Addr & Bytes & Cache & Mc & Hc & Ac & Lc & Rc & Jc & Old & Step & Rest).
pose proof Rc as(_ & _ & _ & _ & _ & _ & _ & End & pos & nx & live & slots & ((Tn & No & Eo) & _) & _).
assert(Edge:w2n hp+88<=w2n next)by(rewrite <-Addr;lia).
destruct(replay_root_table_entry copied caller next c target Mc Hc Ac Lc (conj Rc Jc) D2 Rest)
as(u & stop & roots & RootAddr & RootSize & Root & Mu & Hu & Au & Cap & C & R & Apart & Route & Tail).
exists copied,u,next;split;[exact Step|split;[exact Route|split;[exact Cache|split;[exact Root|split;[exact Edge|split;[exact Mu|split;[|exact Tail]]]]]]].
exists stop,c,roots;split;[exact Hu|split;[exact(proj2 Cap)|split;[exact Addr|split;[exact RootAddr|split;[congruence|split;[exact RootSize|split;[exact C|split;[exact R|split;[apply apart_instances;exact Apart|]]]]]]]]].
intros a (b & n & Low & Sz & Top & Own);split.
- eapply(earlier_region_separated_from_cache u stop c b n a(proj1 C)Low Sz);[now rewrite Addr|exact Own].
- eapply(earlier_region_separated_from_cache u stop roots b n a(proj1 R)Low Sz);[rewrite RootAddr;lia|exact Own].
Qed.
End Qz1519.

Module Qz151a.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1477 Qz184 Qz152 Qz1 Qz18 Qz4f Qz5 Qz3 Qz4d Qz159 Qze1 Qz1c6 Qz54 Qz67.
Import Parameters.
Import Qz148b Qz1482 Qz1504 Qz1505 Qz148a Qz1489 Qz1485 Qz1503 Qz1515 Qz1516 Qz14d3 Qzebc Qz10bf Qz670 Qzc08 Qze97 Qz123d Qz2ac Qze3 Qz1e Qz31e Qz81 Qz1010 Qz1218 Qz318.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Local Abbreviation replay:=(function_body guestFn_compute_state_root).
Local Definition cache_site:=Qz1515.cache_write.


Definition replay_item_inputs {F}(en:state 64 F)cache:Prop:=
forall p s,(p=account_cache_item \/p=storage_cache_item) ->lreach replay en p s ->
exists row,has_word s(strlit "sw")(table_address row) /\reusable_instance_ready s cache row /\table_bytes row=20.


Local Lemma lexical_compose {F} p(s:state 64 F)q u r t:lreach p s q u ->lreach q u r t ->lreach p s r t.
Proof. intros A B;induction B;[exact A|eapply lrs;eassumption]. Qed.
End Qz151a.

Module Qz151b.
Import Qz332 Qz454.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1477 Qz184 Qz152 Qz1 Qz18 Qz4f Qz5 Qz3 Qz4d Qz159 Qze1 Qz1c6 Qz54 Qz67.
Import Parameters.
Import Qz148b Qz1482 Qz1504 Qz1505 Qz148a Qz1489 Qz1485 Qz1503 Qz1515 Qz1516 Qz14d3 Qzebc Qz10bf Qz670 Qzc08 Qze97 Qz123d Qz2ac Qze3 Qz1e Qz31e Qz81 Qz1010 Qz1218 Qz318.
Open Scope N_scope.
Import Qz1517 Qz1519 Qz1518 Qz151a Qz609 Qz3ab Qze99 Qzeed.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Lemma replay_pair_frame {F} primary secondary protect(s t:state 64 F):
state_frame t=state_frame s ->replay_table_pair primary secondary protect s ->replay_table_pair primary secondary protect t.
Proof.
intros Frame(hp & a & b & H & L & A & B & X & Y & R & Q & Apart & P).
exists hp,a,b;split;[unfold heap_ptr_at;rewrite(f_equal (@globals 64 F) Frame : globals t=globals s);exact H|].
exact(conj L(conj A(conj B(conj X(conj Y(conj(truncate_row_frame s t hp a Frame R)(conj(truncate_row_frame s t hp b Frame Q)(conj Apart P)))))))).
Qed.
Lemma replay_pair_alloc {F}(s t:state 64 F)primary secondary protect f args pc ls rt ret:
mapped s ->replay_allocators f=true ->replay_table_pair primary secondary protect s ->Qz81.entry_call s f args pc ls rt ->
evaluate(pc,set_locals ls(dec_clock s))=(Some(panSem.Return ret),t) ->replay_table_pair primary secondary protect t.
Proof.
intros M A(hp & a & b & H & L & X & Y & Sa & Sb & R & Q & Apart & P)(vs & _ & Lookup & _) Run;rewrite(proj1 M)in Lookup.
destruct(returning_replay_allocation s t f vs pc ls rt hp ret A M H L Lookup Run)as((top & Ptr & Grow & Limit) & Old).
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & Byte & _).
exists top,a,b;split;[exact Ptr|split;[exact Limit|split;[exact X|split;[exact Y|split;[exact Sa|split;[exact Sb|split;[exact(replay_older_cache_frame s t hp a top R Grow D Byte Old)|split;[exact(replay_older_cache_frame s t hp b top Q Grow D Byte Old)|split;[exact Apart|]]]]]]]]].
intros w Hit;destruct(P w Hit);split;eapply separated_word_later;eassumption.
Qed.
Definition roots_write(p:prog 64):=match p with Call _ f(Var Local m::_)=>
bool_decide(f=strlit "htab_set") &&bool_decide(m=strlit "new_roots")|_=>false end.
Local Example roots_heap_checked:forallb(excluded_entry roots_write writer_family)(functions guestAst)=true /\
forallb(excluded_entry roots_write init_only)(functions guestAst)=true.
Proof. vm_compute;split;reflexivity. Qed.
Definition table_set_call name k v:prog 64:=Call(Some(None,None))(strlit "htab_set")[Var Local name;k;v].
Lemma replay_pair_set_call {F}(start caller t:state 64 F)primary secondary protect name k v pc ls rt ret:
mapped start ->base_addr start=n2w sourceBase ->reached Qz1e.entry_call start(table_set_call name k v)caller ->
(name=strlit "cache" \/name=strlit "new_roots") ->has_word caller name primary ->replay_table_pair primary secondary protect caller ->
(forall key,eval caller k=Some(ValWord key) ->w2n key+20+7<=w2n primary) ->
Qz81.entry_call caller(strlit "htab_set")[Var Local name;k;v]pc ls rt ->
evaluate(pc,set_locals ls(dec_clock caller))=(Some(panSem.Return ret),t) ->
replay_table_pair primary secondary protect t /\forall a,protect a ->memory t a=memory caller a.
Proof.
intros M B At Names Table Pair Fit Enter Run.
pose proof(path_mapped _ _ _ _ M At)as Mc.
assert(Al:forall hp,heap_ptr_at caller hp ->aligned 3 hp).
{ intros hp H;destruct Names as[->| ->].
- destruct Qz1515.cache_heap_checked as(W & I).
destruct(source_selected_heap _ W I eq_refl eq_refl eq_refl start caller (table_set_call(strlit "cache")k v) M B eq_refl At)as(old & Ptr & _ & _ & A).
unfold heap_ptr_at in H;rewrite H in Ptr;now injection Ptr as <-.
- destruct roots_heap_checked as(W & I).
destruct(source_selected_heap _ W I eq_refl eq_refl eq_refl start caller (table_set_call(strlit "new_roots")k v) M B eq_refl At)as(old & Ptr & _ & _ & A).
unfold heap_ptr_at in H;rewrite H in Ptr;now injection Ptr as <-. }
set(args:=[Var Local name;k;v]:list(exp 64))in *.
destruct(checked_scalar_call_argument caller _ args pc ls rt _ _ _ 0%nat _ _ (proj1 Mc)Enter Qz1515.table_decl eq_refl eq_refl)
as(tab & -> & Eq & T);change(has_word caller name tab)in Eq;unfold has_word in Eq,Table;rewrite Table in Eq;injection Eq as <-.
destruct(checked_scalar_call_argument caller _ args _ ls rt _ _ _ 1%nat _ _ (proj1 Mc)Enter Qz1515.table_decl eq_refl eq_refl)as(key & _ & Ev & K).
destruct(checked_scalar_call_argument caller _ args _ ls rt _ _ _ 2%nat _ _ (proj1 Mc)Enter Qz1515.table_decl eq_refl eq_refl)as(value & _ & _ & V).
set(en:=set_locals ls(dec_clock caller))in *.
exact(replay_pair_set en t primary secondary protect key value ret(replay_pair_frame _ _ _ caller en eq_refl Pair)Al(Fit key Ev)Mc T K V Run).
Qed.
End Qz151b.

Module Qz151c.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz3 Qzc20 Qz40 Qz55 Qze1 Qz81 Qz148a Qze3 Qz5 Qzbcb Qz173.

Open Scope N_scope.
Local Opaque evaluate guest_table.
Local Definition loc x:=Var Local(strlit x):exp 64.
Local Abbreviation cached_root:=(function_body guestFn_cache_get_root).

Local Definition read_cached_root:prog 64:=
DecCall(strlit "r")One(strlit "ws_storage_root_of")[loc "addr"](panLang.Return(loc "r")).
Local Definition cache_root_tail:prog 64:=
Seq(If(Cmp Equal(loc "has")(Const(n2w 0)))(panLang.Return(Var Global(strlit "empty_trie_root")))Skip)read_cached_root.

Local Example storage_root_frame_shape:
storage_root_body=DecCall(strlit "a")One(strlit "ws_get_account_optional")[loc "addr"]storage_root_tail.
Proof. reflexivity. Qed.

Local Example cache_root_frame_shape:
cached_root=DecCall(strlit "has")One(strlit "htab_has")[loc "cache";loc "addr"]cache_root_tail.
Proof. reflexivity. Qed.

Local Example storage_frame_decls:
FLOOKUP guest_table(strlit "ws_get_account_optional")=
Some([(strlit "addr",One)],(optional_account_body,One)) /\
FLOOKUP guest_table(strlit "ws_storage_root_of")=
Some([(strlit "addr",One)],(storage_root_body,One)).
Proof. vm_compute;split;reflexivity. Qed.

Local Lemma memory_globals_read_only {F}(s t:state 64 F)p r:
read_only(fun _=>false)p=true ->code s=guest_table ->
evaluate(p,s)=(r,t) ->memory_globals t=memory_globals s.
Proof.
intros Checked Code Run.
exact(read_only_sound (fun _=>false)ltac:(intros f No;discriminate No)p Checked s t r Code Run).
Qed.

Definition optional_account_frame {F}(root:prog 64)(start:state 64 F)(P:state 64 F->Prop):Prop:=
forall en fin ret,reached root start optional_account_body en ->
evaluate(optional_account_body,en)=(Some(panSem.Return ret),fin) ->P en ->P fin.

Theorem returning_storage_root_frame {F}(s t:state 64 F)ret(P:state 64 F->Prop):
code s=guest_table ->
(forall a b,memory_globals b=memory_globals a ->P a ->P b) ->
optional_account_frame storage_root_body s P ->
P s ->evaluate(storage_root_body,s)=(Some(panSem.Return ret),t) ->P t.
Proof.
intros Code Frame Optional Own Run;rewrite storage_root_frame_shape in Run.
destruct(returning_binding_state _ _ _ _ _ storage_root_body s s t ret
ltac:(rewrite <-storage_root_frame_shape;apply reached_root) Run)
as(vs & body & ls & rt & value & mid & last & _ & Lookup & Enter & Body & Later & Tail & ->).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ Code(proj1 storage_frame_decls)Lookup)as ->.
pose proof(Optional _ mid value Enter Body (Frame s (set_locals ls(dec_clock s)) eq_refl Own))as Keep.
pose proof(path_code _ _ Code _ _ Later)as C.
lazymatch type of Tail with evaluate(_,?next)=_=>set(z:=next)in * end.
pose proof(memory_globals_read_only z last storage_root_tail _ eq_refl C Tail)as Pure.
exact(Frame mid (leave_local s last(strlit "a")) Pure Keep).
Qed.

Theorem returning_cache_root_frame {F}(s t:state 64 F)ret(P:state 64 F->Prop):
code s=guest_table ->
(forall a b,memory_globals b=memory_globals a ->P a ->P b) ->
optional_account_frame cached_root s P ->
P s ->evaluate(cached_root,s)=(Some(panSem.Return ret),t) ->P t.
Proof.
intros Code Frame Optional Own Run;rewrite cache_root_frame_shape in Run.
destruct(returning_binding_state _ _ _ _ _ cached_root s s t ret
ltac:(rewrite <-cache_root_frame_shape;apply reached_root) Run)
as(vs & body & ls & rt & value & mid & last & _ & Lookup & Enter & Body & Later & Tail & ->).
set(z:=set_var(strlit "has")value(set_locals(locals s)mid))in *.
pose proof(replay_reader_memory_globals s mid(strlit "htab_has")vs body ls rt (Some(panSem.Return value))
Code eq_refl Lookup Body)as Read.
assert(OwnZ:P z)by(exact(Frame s z Read Own)).
assert(CodeZ:code z=guest_table)by exact(path_code _ _ Code _ _ Later).
unfold cache_root_tail in Tail;rewrite evaluate_eqn in Tail;cbn[evaluate_body]in Tail;rewrite fix_clock_evaluate in Tail.
lazymatch type of Tail with context[evaluate(If ?guard ?left ?right,z)] =>
set(q:=If guard left right)in * end.
destruct(evaluate(q,z))as[[out|]u]eqn:Guard in Tail.
- injection Tail as _ Last;subst last.
exact(Frame z (leave_local s u(strlit "has"))
(memory_globals_read_only z u q _ eq_refl CodeZ Guard)OwnZ).
- assert(Next:reached cached_root s read_cached_root u).
{ change(reached cached_root s(Seq q read_cached_root)z)in Later.
exact(reached_child _ _ _ _ _ _ Later (seq_right_run _ _ _ _ Guard)). }
pose proof(memory_globals_read_only z u q _ eq_refl CodeZ Guard)as G.
pose proof(path_code _ _ Code _ _ Next)as CodeU.
unfold read_cached_root in Tail.
destruct(returning_binding_state _ _ _ _ _ cached_root s u last ret Next Tail)
as(vs' & callee & ls' & rt' & result & post & fin & _ & L & At & Body' & Later' & Tail' & ->).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ CodeU(proj2 storage_frame_decls)L)as ->.
set(inner:=set_locals ls'(dec_clock u))in *.
assert(Inner:P inner)by exact(Frame z inner G OwnZ).
assert(Local:optional_account_frame storage_root_body inner P).
{ intros a b v Visit E OwnA;exact(Optional a b v (reached_trans _ _ _ _ _ _ At Visit)E OwnA). }
pose proof(returning_storage_root_frame inner post result P CodeU Frame Local Inner Body')as Post.
lazymatch type of Tail' with evaluate(?phrase,?state)=_=>set(next:=state)in * end.
pose proof(path_code _ _ Code _ _ Later')as CodeNext.
exact(Frame post (leave_local s (leave_local u fin(strlit "r"))(strlit "has"))
(memory_globals_read_only next fin(panLang.Return(loc "r"))_ eq_refl CodeNext Tail')Post).
Qed.
End Qz151c.

Module Qz151d.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qz3 Qz150a Qz473 Qze89 Qz123e Qze1 Qz31e Qz81 Qz1483 Qz151c Qz1485 Qze3 Qz5 Qz1010 Qzbcb Qz173.

Open Scope N_scope.
Local Opaque evaluate guest_table.
Local Abbreviation replay_body:=(function_body guestFn_compute_state_root).

Definition replay_witness_reader f:bool:=
bool_decide(f=strlit "ws_get_account_optional") ||
bool_decide(f=strlit "ws_storage_root_of") ||
bool_decide(f=strlit "cache_get_root").

Local Example replay_optional_decl:
FLOOKUP guest_table(strlit "ws_get_account_optional")=
Some([(strlit "addr",One)],(optional_account_body,One)) /\
evm_quiet_fn(strlit "ws_get_account_optional")=true.
Proof. vm_compute;split;reflexivity. Qed.

Local Example replay_storage_root_decl:
FLOOKUP guest_table(strlit "ws_storage_root_of")=
Some([(strlit "addr",One)],(storage_root_body,One)) /\
evm_quiet_fn(strlit "ws_storage_root_of")=true.
Proof. vm_compute;split;reflexivity. Qed.

Local Example replay_cache_root_decl:
FLOOKUP guest_table(strlit "cache_get_root")=
Some([(strlit "cache",One);(strlit "addr",One)],(function_body guestFn_cache_get_root,One)) /\
evm_quiet_fn(strlit "cache_get_root")=true.
Proof. vm_compute;split;reflexivity. Qed.

Theorem replay_witness_read_keeps_registry {F}(en:state 64 F) ws hi p f args:
code en=guest_table ->replay_witness_reader f=true ->calls_here p f args ->
optional_account_frame replay_body en (replay_registry_interval en ws hi) ->
preserves_lexical_invocation replay_body en (replay_registry_interval en ws hi)p f args.
Proof.
intros Code Reader Here Optional s body ls rt r t At Own Enter Run Flow.
pose proof(lreach_code _ _ _ _ Code At)as C.
pose proof(entry_reached _ _ _ _ _ _ _ _ _(lreach_reached _ _ _ _ At)Here Enter)as Visit.
destruct Enter as(vs & Args & Lookup & Time).
assert(Enter:Qz81.entry_call s f args body ls rt)by(exists vs;auto).
set(ready:=set_locals ls(dec_clock s))in *.
set(P:=replay_registry_interval en ws hi)in *.
assert(In:P ready)by exact Own.
assert(Frame:forall a b,Qz55.memory_globals b=Qz55.memory_globals a ->P a ->P b)
by(intros a b Change Preserve;exact(replay_registry_interval_frame en a b ws hi Change Preserve)).
unfold replay_witness_reader in Reader;repeat rewrite orb_true_iff in Reader.
destruct Reader as[[Op|Storage]|Cache];apply bool_decide_spec in Op || apply bool_decide_spec in Storage || apply bool_decide_spec in Cache.
- subst f.
destruct(quiet_call_finishes_as_return s t _ _ _ _ _ r C(proj2 replay_optional_decl)Enter Run Flow)as(ret & ->).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ C(proj1 replay_optional_decl)Lookup)as ->.
exact(Optional ready t ret Visit Run In).
- subst f.
destruct(quiet_call_finishes_as_return s t _ _ _ _ _ r C(proj2 replay_storage_root_decl)Enter Run Flow)as(ret & ->).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ C(proj1 replay_storage_root_decl)Lookup)as ->.
refine(returning_storage_root_frame ready t ret P C Frame _ In Run).
intros a b v Reached;exact(Optional a b v(reached_trans _ _ _ _ _ _ Visit Reached)).
- subst f.
destruct(quiet_call_finishes_as_return s t _ _ _ _ _ r C(proj2 replay_cache_root_decl)Enter Run Flow)as(ret & ->).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ C(proj1 replay_cache_root_decl)Lookup)as ->.
refine(returning_cache_root_frame ready t ret P C Frame _ In Run).
intros a b v Reached;exact(Optional a b v(reached_trans _ _ _ _ _ _ Visit Reached)).
Qed.
End Qz151d.

Module Qz151e.
Import Qzc06.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1477 Qz184 Qz152 Qz1 Qz18 Qz4f Qz5 Qz3 Qz4d Qz159 Qze1 Qz1c6 Qz54 Qz67.
Import Parameters.
Import Qz148b Qz1482 Qz1504 Qz1505 Qz148a Qz1489 Qz1485 Qz1503 Qz1515 Qz1516 Qz14d3 Qzebc Qz10bf Qz670 Qzc08 Qze97 Qz123d Qz2ac Qze3 Qz1e Qz31e Qz81 Qz1010 Qz1218 Qz318.
Open Scope N_scope.
Import Qz1517 Qz1519 Qz1518 Qz151a Qz609 Qz3ab Qze99 Qzeed.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz151b Qz1512 Qz1502 Qze2f Qzbcb Qzcfc Qz3de Qz330 Qz5d5 Qz44f Qz927 Qz197.
Lemma replay_segment_interval {F}(s:state 64 F)hp row b n a:
reusable_instance_ready s hp row ->instance_segments row b n ->contained_word b n a ->
w2n(table_address row)<=w2n a /\w2n a+8<=w2n hp.
Proof.
intros(_ & _ & _ & _ & _ & _ & _ & Top & pos & nx & live & slots & ((Tn & No & Eo) & Tk & Kn & _) & _) Seg Cell.
unfold contained_word in Cell;destruct Seg as[(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]];unfold array_capacity in *;lia.
Qed.
Lemma replay_pair_interval {F}(s t:state 64 F)cache roots protect:
w2n cache<=w2n roots ->replay_table_pair cache roots protect s ->
memaddrs t=memaddrs s ->be t=be s ->
(forall hp,heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->w2n cache<=w2n hp ->
replay_registry_interval s hp (w2n cache)t) ->replay_table_pair cache roots protect t.
Proof.
intros Order(hp & a & b & H & L & A & B & X & Y & R & Q & Apart & P) D Byte Preserve.
assert(End:w2n cache<=w2n hp).
{ destruct(proj1 R)as(_ & _ & _ & _ & _ & _ & _ & Top & pos & nx & live & slots & ((Tn & No & Eo) & Tk & Kn & _) & _);rewrite <-A;lia. }
destruct(Preserve hp H L End)as((top & Ptr & Grow & Limit) & Words).
assert(Keep:forall row,truncate_row s hp row ->w2n cache<=w2n(table_address row) ->truncate_row t top row).
{ intros row Row Lo;apply(replay_cache_segment_frame s t hp row top Row Grow D Byte).
intros base bytes addr Seg Cell;destruct(replay_segment_interval s hp row base bytes addr(proj1 Row)Seg Cell);apply Words;lia. }
exists top,a,b;split;[exact Ptr|split;[exact Limit|split;[exact A|split;[exact B|split;[exact X|split;[exact Y|split;[apply Keep;[exact R|rewrite A;lia]|split;[apply Keep;[exact Q|now rewrite B]|split;[exact Apart|]]]]]]]]].
intros w Hit;destruct(P w Hit);split;eapply separated_word_later;eassumption.
Qed.
Theorem optional_account_pair {F}(start s t:state 64 F)cache roots protect ret:
mapped start ->base_addr start=n2w sourceBase ->
(forall key,List.In key root_constants ->global_word start key) ->
unpaired_releases_from Qz1e.entry_call start 0 ->saved_pair_words Qz1e.entry_call start 0 ->
reached Qz1e.entry_call start optional_account_body s ->w2n sponge_frontier<=w2n cache ->
(forall p,FLOOKUP(globals(startup_mpt_state start))(strlit "mpt_nib_scratch")=Some(ValWord p) ->w2n p+64<=w2n cache) ->
w2n cache<=w2n roots ->replay_table_pair cache roots protect s ->
evaluate(optional_account_body,s)=(Some(panSem.Return ret),t) ->replay_table_pair cache roots protect t.
Proof.
intros M B Constants P S At Floor Scratch Order Own Run.
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & Byte & _).
apply(replay_pair_interval s t cache roots protect Order Own D Byte).
intros hp H Lim End.
assert(Alloc:allocated_through(w2n hp)(globals s))by(exists hp;split;[exact H|split;lia]).
exact(scoped_optional_account_frame_on_return true start s t hp (w2n cache) 0 (Some(panSem.Return ret))
M B Constants P S At Run (N.le_0_l _) Floor Scratch End Alloc s t ret(reached_root _ _)Run(conj Alloc(fun _ _ _=>eq_refl))).
Qed.
Import Qz151d Qz150a Qz173.
Theorem replay_pair_witness_read {F}(start s t:state 64 F)cache roots protect p f args pc ls rt ret:
mapped start ->base_addr start=n2w sourceBase ->
(forall key,List.In key root_constants ->global_word start key) ->
unpaired_releases_from Qz1e.entry_call start 0 ->saved_pair_words Qz1e.entry_call start 0 ->
w2n sponge_frontier<=w2n cache ->
(forall ptr,FLOOKUP(globals(startup_mpt_state start))(strlit "mpt_nib_scratch")=Some(ValWord ptr) ->w2n ptr+64<=w2n cache) ->
w2n cache<=w2n roots ->replay_witness_reader f=true ->reached Qz1e.entry_call start p s ->
calls_here p f args ->replay_table_pair cache roots protect s ->Qz81.entry_call s f args pc ls rt ->
evaluate(pc,set_locals ls(dec_clock s))=(Some(panSem.Return ret),t) ->replay_table_pair cache roots protect t.
Proof.
intros M B Constants P S Floor Nib Order Read At Here Own Enter Run.
pose proof(entry_reached _ _ _ _ _ _ _ _ _ At Here Enter)as Visit.
destruct Enter as(vs & _ & Lookup & _).
pose proof(path_code _ _ (proj1 M) _ _ At)as Code.
set(ready:=set_locals ls(dec_clock s))in *.
pose proof(replay_pair_frame cache roots protect s ready eq_refl Own)as Initial.
assert(Optional:optional_account_frame pc ready(replay_table_pair cache roots protect)).
{ intros a b v V E OwnA;exact(optional_account_pair start a b cache roots protect v M B Constants P S
(reached_trans _ _ _ _ _ _ Visit V)Floor Nib Order OwnA E). }
unfold replay_witness_reader in Read;repeat rewrite orb_true_iff in Read.
destruct Read as[[N|N]|N];apply bool_decide_spec in N;subst f.
- pose proof(mapped_body _ _ _ _ _ _ _ _ _ Code(proj1 Qz151d.replay_optional_decl)Lookup)as ->.
exact(Optional ready t ret(reached_root _ _)Run Initial).
- pose proof(mapped_body _ _ _ _ _ _ _ _ _ Code(proj1 Qz151d.replay_storage_root_decl)Lookup)as ->.
exact(storage_root_state_frame ready t ret _ Code(replay_pair_frame _ _ _)Optional Initial Run).
- pose proof(mapped_body _ _ _ _ _ _ _ _ _ Code(proj1 Qz151d.replay_cache_root_decl)Lookup)as ->.
exact(cache_root_state_frame ready t ret _ Code(replay_pair_frame _ _ _)Optional Initial Run).
Qed.
End Qz151e.

Module Qz151f.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz184 Qz67 Qz4f Qz159 Qze96 Qzc06 Qze97 Qz189 Qz16b Qzd4 Qzc08 Qz151e Qz670.
Open Scope N_scope.
Local Lemma table_number_bounds a b c d h :
a+(2*b+1)*(8*c)<=d -> d<h -> 8*c<h.
Proof. nia. Qed.
Local Lemma capacity_fits x y h: x+(2*y+1)*8<=h ->2*y<=h.
Proof. lia. Qed.
Local Lemma table_number_eq x y m:x<m ->y<m ->x mod m=y mod m ->x=y.
Proof. intros L R;rewrite(N.mod_small x m L),(N.mod_small y m R);auto. Qed.
Lemma ready_instance_unique {F}(s:state 64 F)hp top r old:
reusable_instance_ready s hp r ->reusable_instance_ready s top old ->table_address r=table_address old ->r=old.
Proof.
destruct r as[addr size lanes [keys nodes ord half]],old as[addr' size' lanes' [keys' nodes' ord' half']].
intros (_ & _ & _ & _ & _ & _ & _ & End & pos & nx & live & slots & (_ & _ & Kn & _ & Fits & Sz & Str & Ks & Ns & _ & Ord) & Header & _)
(_ & _ & _ & _ & _ & _ & _ & Prior & pos' & nx' & live' & slots' & (_ & _ & Kn' & _ & Fits' & Sz' & Str' & Ks' & Ns' & _ & Ord') & Header' & _) Eq.
cbn in Eq;subst addr'.
pose proof(proj2(Header 80 _ ltac:(right;right;left;reflexivity)))as Cap.
pose proof(proj2(Header' 80 _ ltac:(right;right;left;reflexivity)))as Cap'.
unfold leaf_table_slot in *;destruct Sz as(_ & Wsz),Sz' as(_ & Wsz'),Str as(_ & Wstr),Str' as(_ & Wstr'),Ks as(_ & K),Ks' as(_ & K'),Ns as(_ & Nw),Ns' as(_ & Nw'),Ord as(_ & O),Ord' as(_ & O').
cbn[table_address table_bytes table_lanes table_arrays_at array_keys array_nodes array_order]in *.
rewrite Wsz in Wsz';rewrite Wstr in Wstr';rewrite K in K';rewrite Nw in Nw';rewrite O in O';rewrite Cap in Cap'.
injection Wsz' as Size;injection Wstr' as Stride;injection Cap' as Capacity;injection K' as <-;injection Nw' as <-;injection O' as <-.
unfold array_capacity,Qzc08.table_stride in *;cbn[array_half table_arrays_at table_lanes]in *.
pose proof(w2n_lt hp);pose proof(w2n_lt top);pose proof(w2n_lt nodes).
assert(L1:8*lanes<dimword 64)by(exact(table_number_bounds _ _ _ _ _ Kn (w2n_lt nodes))).
assert(L2:8*lanes'<dimword 64)by(exact(table_number_bounds _ _ _ _ _ Kn' (w2n_lt nodes))).
pose proof(capacity_fits _ _ _ End)as Cap1;pose proof(capacity_fits _ _ _ Prior)as Cap2.
assert(Ehalf:2*half=2*half')by(apply(table_number_eq _ _ (dimword 64));[exact(N.le_lt_trans _ _ _ Cap1(w2n_lt hp))|exact(N.le_lt_trans _ _ _ Cap2(w2n_lt top))|exact Capacity]).
assert(Estride:8*lanes=8*lanes')by(exact(table_number_eq _ _ _ L1 L2 Stride)).
assert(Esize:size=size')by(exact(table_number_eq _ _ _ (N.le_lt_trans _ _ _ Fits L1)(N.le_lt_trans _ _ _ Fits' L2) Size)).
assert(Eh:half=half')by(clear -Ehalf;lia);assert(El:lanes=lanes')by(clear -Estride;lia);now rewrite Eh,El,Esize.
Qed.
End Qz151f.

Module Qz1520.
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
Import Qz1466 Qzf13 Qzed5 Qz11b0 Qz11aa Qz66e Qzebd Qz11a1.
Import Qz1467 Qz11ab Qzeed Qz11a9 Qz64c Qz3ab Qz2ac.
Import Qz1474 Qz1468.
Import Qz1475 Qz151f.
Theorem registered_publication_frames_peer {F}(s t:state 64 F)hp log outer src prior key:
let a:=table_arrays_at outer in let bits:=(n2w(table_bytes outer)*n2w 8)%w in
truncate_row s hp outer ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->w2n log+journal_bytes<=dimword 64 ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) ->
apart_from(fun b n=>b=log /\n=journal_bytes)outer ->
(root_known_empty s(table_address outer) \/resident_table_query(table_address outer)hp(array_keys a)(array_nodes a)(array_order a)(array_capacity a)(table_stride outer)key(table_bytes outer)) ->
mapped s ->has_word s(strlit "outer")(table_address outer) ->has_word s(strlit "addr")key ->has_word s(strlit "inner")(table_address src) ->
truncate_row s hp src ->root_known_empty s(table_address src) ->apart_from(instance_segments src)outer ->
apart_from(fun b n=>b=log /\n=journal_bytes)src ->w2n log+journal_bytes<=w2n hp ->
table_bytes src=32 ->owned_terminal_table s(table_address outer)bits(registered_storage_table prior) ->
evaluate(storage_outer_publication,s)=(None,t) ->
exists top row,heap_ptr_at t top /\aligned 3 top /\w2n hp<=w2n top<=w2n heap_limit /\table_address row=table_address outer /\
truncate_row t top row /\owned_terminal_table t(table_address row)bits(registered_storage_table(src::prior)) /\indexed_inner_values t row(src::prior) /\
table_bytes row=table_bytes outer /\truncate_row t top src /\root_known_empty t(table_address src) /\
apart_from(fun b n=>b=log /\n=journal_bytes)row /\apart_from(instance_segments row)src.
Proof.
intros a bits Row H Fit Bound J Cap Outside Query M T K V Peer Empty Apart Inside LogTop W Owned Run.
destruct(named_jset_run s t outer (table_address src)key(strlit "outer")(strlit "addr")(strlit "inner") M T K V Run)
as(en & fin & rv & Entry & Exit & Te & Ke & Ve & Body).
assert(Names:globals en=globals s)by exact(f_equal (@globals 64 F)Entry).
assert(Q:root_known_empty en(table_address outer) \/resident_table_query(table_address outer)hp(array_keys a)(array_nodes a)(array_order a)(array_capacity a)(table_stride outer)key(table_bytes outer)).
{ destruct Query as[Z|Q];[left;change(root_known_empty(state_frame en)(table_address outer));rewrite Entry;exact Z|right;exact Q]. }
destruct(journal_publish_registered_table en fin hp log outer src prior key rv(truncate_row_frame s en hp outer Entry Row)
ltac:(unfold heap_ptr_at;rewrite Names;exact H)Fit Bound ltac:(rewrite Names;exact J)ltac:(rewrite Names;exact Cap)Outside Q
ltac:(change(mapped(state_frame en));rewrite Entry;exact M) Te Ke Ve W
ltac:(change(owned_terminal_table(state_frame en)(table_address outer)bits(registered_storage_table prior));rewrite Entry;exact Owned)Body)
as(top & row & P & A & Size & Id & R & O & I).
destruct(journal_linked_table_frame en fin hp log outer key (table_address src)rv(truncate_row_frame s en hp outer Entry Row)
ltac:(unfold heap_ptr_at;rewrite Names;exact H)Fit Bound ltac:(rewrite Names;exact J)ltac:(rewrite Names;exact Cap)Outside Q
ltac:(change(mapped(state_frame en));rewrite Entry;exact M) Te Ke Ve Body)
as(stop & target & Hp & _ & _ & Id2 & Width & Shape & Sep & Keep).
assert(Eq:target=row)by exact(ready_instance_unique fin stop top target row(proj1 Shape)(proj1 R)ltac:(congruence));subst target.
assert(Words:forall b n x,instance_segments src b n ->contained_word b n x ->memory t x=memory s x).
{ intros b n x S Cell;pose proof(row_segments_below s hp src b n Peer S)as Bounds.
pose proof(proj1 Peer)as(Base & Wd & Wide & Rep);pose proof(reusable_table_contents_segments s hp _ _ _ _ Rep Base Wide b n S)as(Low & Len & High).
change(memory(state_frame t)x=memory(state_frame s)x);rewrite Exit,<-Entry.
apply(Keep b n x);try lia;try exact Cell.
- specialize(Inside _ _ _ _(conj eq_refl eq_refl)S);unfold segment_apart in *;lia.
- intros c len d size [-> ->] D;exact(Apart b n d size S D). }
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
assert(Linked:truncate_row t top src)by exact(raise_row_bound t hp top src(truncate_row_segments s t hp src Peer D B Words)(proj1 Size)).
assert(Z:root_known_empty t(table_address src)).
{ unfold root_known_empty,gas_cell in *;rewrite(Words(table_address src)88);[exact Empty|left;auto|].
pose proof(row_segments_below s hp src(table_address src)88 Peer(or_introl(conj eq_refl eq_refl)));unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia. }
exists top,row;split;[change(heap_ptr_at(state_frame t)top);rewrite Exit;exact P|].
refine(conj A(conj Size(conj Id(conj(truncate_row_frame fin t top row Exit R)_)))).
split;[change(owned_terminal_table(state_frame t)(table_address row)bits(registered_storage_table(src::prior)));rewrite Exit;exact O|].
split;[change(indexed_inner_values(state_frame t)row(src::prior));rewrite Exit;exact I|].
refine(conj Width(conj Linked(conj Z(conj(Sep log journal_bytes LogTop Outside)_)))).
intros b n c len Rseg Sseg.
assert(Away:apart_from(fun d k=>d=c /\k=len)row).
{ apply Sep;[pose proof(row_segments_below s hp src c len Peer Sseg);lia|].
intros d k y size [-> ->] Target;exact(Apart c len y size Sseg Target). }
specialize(Away _ _ _ _(conj eq_refl eq_refl)Rseg);unfold segment_apart in *;lia.
Qed.
End Qz1520.

Module Qz1521.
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
Import Qz1466 Qzf13 Qzed5 Qz11b0 Qz11aa Qz66e Qzebd Qz11a1.
Import Qz1467 Qz11ab Qzeed Qz11a9 Qz64c Qz2ac.
Import Qz10bf Qze98.
Import Qz1469 Qz1468 Qz146a.
Import Qz64 Qz1c6 Qz146c.
Import Qz146e Qz146d.

Import Qz146f.
Import Qz1470 Qz138f Qz138e Qz138d Qzc54 Qz2db Qz2f2 Qz318 Qz7c1 Qz3ab Qz1e.
Definition storage_key_before key r:=table_bytes r=32 /\w2n(key:word 64)+128<=w2n(table_address r).
Lemma earlier_storage_key_query {F}(s:state 64 F)hp key r:
aligned 3 hp ->truncate_row s hp r ->storage_key_before key r ->storage_query_at s hp r key.
Proof.
intros Al (Ready & _) (Width & Low).
destruct Ready as(_ & _ & _ & _ & _ & _ & _ & End & pos & z & ls & free & Lay & _).
right;eapply relative_key_query;[exact Lay|exact End|exact Al|left;lia].
Qed.
End Qz1521.

Module Qz1522.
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
Import Qz1466 Qzf13 Qzed5 Qz11b0 Qz11aa Qz66e Qzebd Qz11a1.
Import Qz1467 Qz11ab Qzeed Qz11a9 Qz64c Qz3ab Qz2ac.
Import Qz1474 Qz1468.
Import Qz145e.
Import Qz1471 Qz146b Qz1520 Qzd54 Qz17c Qz6ad.
Import Qz1521.
Definition storage_directory {F}(s:state 64 F)hp (log key:word64) outer prior:=
truncate_row s hp outer /\w2n log+journal_bytes<=w2n(table_address outer) /\
(forall r,List.In r prior ->truncate_row s hp r /\storage_key_before key r /\w2n log+journal_bytes<=w2n(table_address r) /\apart_from(instance_segments outer)r) /\
(forall r q,List.In r prior ->List.In q prior ->table_address r<>table_address q ->apart_from(instance_segments r)q).
Lemma journal_before_linked_row {F}(s:state 64 F)hp (log:word64) r:
truncate_row s hp r ->w2n log+journal_bytes<=w2n(table_address r) ->apart_from(fun b n=>b=log /\n=journal_bytes)r.
Proof.
intros((_ & _ & _ & _ & _ & _ & _ & _ & pos & z & ls & free & Lay & _) & _) Bound b n c k [-> ->] Seg.
destruct Lay as((Head & NodeEnd & OrdEnd) & Key & KeyEnd & _).
destruct Seg as[(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]];left;lia.
Qed.
Definition keep_other_storage_rows updated (prior:list table_instance):=
List.filter(fun r=>negb(N.eqb(w2n(table_address r))(w2n(table_address updated))))prior.
Lemma other_storage_rows updated prior r:List.In r(keep_other_storage_rows updated prior) <->
List.In r prior /\table_address r<>table_address updated.
Proof.
unfold keep_other_storage_rows;rewrite List.filter_In,negb_true_iff,N.eqb_neq;split;intros(I & D);split;try assumption.
- congruence.
- intro E;apply D;rewrite <-(n2w_w2n(table_address r)),<-(n2w_w2n(table_address updated));rewrite E;reflexivity.
Qed.
Theorem storage_directory_hit {F}(s t:state 64 F)hp top log key outer prior src updated:
storage_directory s hp log key outer prior ->List.In src prior ->table_address updated=table_address src ->table_bytes updated=32 ->
truncate_row t top outer ->truncate_row t top updated ->
(forall peer,truncate_row s hp peer ->apart_from(fun b n=>b=log /\n=journal_bytes)peer ->apart_from(instance_segments peer)src ->
truncate_row t top peer /\apart_from(instance_segments peer)updated) ->
storage_directory t top log key outer(updated::keep_other_storage_rows updated prior).
Proof.
intros(R & OL & Old & Pair) In Id Width Row Done Frame.
destruct(Old src In)as(Src & (_ & KL) & JL & Sep).
assert(Each:forall q,List.In q(keep_other_storage_rows updated prior) ->
truncate_row t top q /\storage_key_before key q /\w2n log+journal_bytes<=w2n(table_address q) /\apart_from(instance_segments outer)q /\apart_from(instance_segments q)updated).
{ intros q I;apply other_storage_rows in I as(I & Neq);destruct(Old q I)as(Q & K & L & D).
destruct(Frame q Q(journal_before_linked_row s hp log q Q L)(Pair q src I In ltac:(congruence)))as(Qf & Df);auto. }
refine(conj Row(conj OL(conj _ _))).
- intros r [<-|I].
+ refine(conj Done(conj(conj Width _)(conj _ _)));[congruence|congruence|exact(proj2(Frame outer R(journal_before_linked_row s hp log outer R OL)Sep))].
+ destruct(Each r I)as(Q & K & L & D & _);auto.
- intros r q [<-|I][<-|J] Neq;[congruence|exact(apart_instances _ _(proj2(proj2(proj2(proj2(Each q J))))))|exact(proj2(proj2(proj2(proj2(Each r I)))))|].
apply other_storage_rows in I,J;exact(Pair r q(proj1 I)(proj1 J)Neq).
Qed.
End Qz1522.

Module Qz1523.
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
Import Qz1466 Qzf13 Qzed5 Qz11b0 Qz11aa Qz66e Qzebd Qz11a1.
Import Qz1467 Qz11ab Qzeed Qz11a9 Qz64c Qz3ab Qz2ac.
Import Qz1474 Qz1468.
Import Qz145e.
Import Qz1471 Qz146b Qz1520 Qzd54 Qz17c Qz6ad.
Import Qz1521.
Import Qz1522.
Lemma storage_directory_frame {F}(s t:state 64 F)hp log key outer prior:state_frame t=state_frame s ->
storage_directory s hp log key outer prior ->storage_directory t hp log key outer prior.
Proof.
intros Frame(R & L & Old & Apart);refine(conj(truncate_row_frame s t hp outer Frame R)(conj L(conj _ Apart))).
intros q In;destruct(Old q In)as(Q & Tail);exact(conj(truncate_row_frame s t hp q Frame Q)Tail).
Qed.
Lemma registered_storage_rebase pre src post updated v:
table_bytes updated=32 ->registered_storage_table(List.app pre(updated::post))v ->
registered_storage_table(updated::keep_other_storage_rows updated(List.app pre(src::post)))v.
Proof.
intros Width(q & In & Ptr & Wide);destruct(classic(table_address q=table_address updated))as[E|D].
- exists updated;repeat split;[left;reflexivity|congruence|exact Width].
- exists q;split;[right;apply other_storage_rows;split;[|exact D]|auto].
apply List.in_app_iff in In as[I|[<-|I]];[apply List.in_or_app;left;exact I|congruence|apply List.in_or_app;right;right;exact I].
Qed.
Theorem storage_directory_miss {F}(s t:state 64 F)hp top log key outer prior row src:
storage_directory s hp log key outer prior ->w2n key+128<=w2n hp ->table_address src=hp ->table_bytes src=32 ->table_address row=table_address outer ->
truncate_row t top row ->truncate_row t top src ->apart_from(instance_segments row)src ->
(forall peer,truncate_row s hp peer ->apart_from(fun b n=>b=log /\n=journal_bytes)peer ->apart_from(instance_segments peer)outer ->
truncate_row t top peer /\apart_from(instance_segments peer)row /\apart_from(instance_segments peer)src) ->
storage_directory t top log key row(src::prior).
Proof.
intros(R & OL & Old & Pair) Low Id Width RowPtr RR Fresh Sep Frame.
pose proof(row_segments_below s hp outer (table_address outer)88 R(or_introl(conj eq_refl eq_refl)))as OuterEnd.
assert(Each:forall peer,List.In peer prior ->truncate_row t top peer /\storage_key_before key peer /\w2n log+journal_bytes<=w2n(table_address peer) /\apart_from(instance_segments row)peer /\apart_from(instance_segments peer)src).
{ intros q I;destruct(Old q I)as(Q & K & L & D).
destruct(Frame q Q(journal_before_linked_row s hp log q Q L)(apart_instances _ _ D))as(Qf & D1 & D2).
exact(conj Qf(conj K(conj L(conj(apart_instances _ _ D1)D2)))). }
refine(conj RR(conj _(conj _ _)));[congruence| |].
- intros r [<-|I].
+ refine(conj Fresh(conj(conj Width _)(conj _ Sep)));rewrite Id;lia.
+ destruct(Each r I)as(Q & K & L & D & _);auto.
- intros r q [<-|I][<-|J] Neq;[congruence|exact(apart_instances _ _(proj2(proj2(proj2(proj2(Each q J))))))|exact(proj2(proj2(proj2(proj2(Each r I)))))|exact(Pair r q I J Neq)].
Qed.
End Qz1523.

Module Qz1524.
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
Import Qz1466 Qzf13 Qzed5 Qz11b0 Qz11aa Qz66e Qzebd Qz11a1.
Import Qz1467 Qz11ab Qzeed Qz11a9 Qz64c Qz2ac.
Import Qz10bf Qze98.
Import Qz1469 Qz1468 Qz146a.
Import Qz64 Qz1c6 Qz146c.
Import Qz146e Qz146d.

Import Qz146f.
Import Qz1470 Qz138f Qz138e Qz138d Qzc54 Qz2db Qz2f2 Qz318 Qz7c1 Qz3ab Qz1e.
Import Qz1522 Qz1523.
Definition transaction_storage_directory {F}(s:state 64 F)tx hp log key outer prior:=
FLOOKUP(globals s)(strlit "ts")=Some(ValWord tx) /\leaf_table_slot s tx 32(table_address outer) /\
sourceBase<=w2n hp /\aligned 3 hp /\heap_ptr_at s hp /\w2n hp<=w2n heap_limit /\
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) /\FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) /\
storage_directory s hp log key outer prior /\owned_terminal_table s(table_address outer)(n2w(table_bytes outer)*n2w 8)%w(registered_storage_table prior).
End Qz1524.

Module Qz1525.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import Qz1e Qz5 Qz3 Qz81 Qz18 Qz2ac Qz4f Qz159 Qz6a8 Qz6a4 Qz6a6 Qz6a5 Qz8c5 Qz8c6 Qz8c7 Qz8c9 Qz8ca Qz8f Qz184 Qz679 Qz8c4 Qz8c3 Qz54 Qz1 Qz67 Qz64a Qz890 Qz1c6.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz8cb Qz138f Qz138e Qz138d Qz1470 Qz1471 Qzc0c Qzc09 Qzebc Qz11a9 Qz11ab Qz670 Qzc08 Qze97 Qzd57 Qzd52 Qz378 Qz3ab.
Import Qz1472 Qz876 Qz6ad Qzd54 Qz32a Qz17c Qz5bf Qz5fb Qze1 Qze3 Qz3ad Qz600.
Local Abbreviation fresh:=Qz8c7.fresh_tx_call.
Import Qz1473 Qz1524 Qz1522.
Theorem initialized_transaction_storage_directory {F}(start s t:state 64 F):
mapped start ->base_addr start=n2w sourceBase ->reached Qz1e.entry_call start fresh s ->evaluate(fresh,s)=(None,t) ->
exists key tx hp log outer,FLOOKUP(globals(installed_evm_key_state start))evm_key_name=Some(ValWord key) /\
sourceBase<=w2n key /\aligned 3 key /\w2n key+128<=w2n tx /\w2n log+journal_bytes<=w2n tx /\w2n tx+72<=w2n(table_address outer) /\table_bytes outer=20 /\
transaction_storage_directory t tx hp log key outer [] /\forall addr,storage_query_at t hp outer addr.
Proof.
intros M B Site Run;destruct fresh_after_state_init_checks as(Closed & Safe & Bad).
destruct(reached_cut _ _ _ Closed _ _ _ _ (proj1 M)Safe Bad Site)as(q & st & Cut & Init & Next).
pose proof(reached_selected tail_marker _ _ _ _ (proj1 M)Init Cut)as Mem;rewrite unique_initialized_tail in Mem;destruct Mem as[<-|[]].
pose proof(path_code _ _ (proj1 M)_ _ Init)as C.
destruct(initialized_tail_journal start st M B Init)as(buf & log & stop & (_ & J & Cap & Pt) & _ & Size).
pose proof(observed_output_floor fresh_tx_site initialized_attempt_tail st s fresh(w2n log+journal_bytes)
fresh_tx_writers_exclusion C(proj1(proj2 initialized_tail_checked))ltac:(exists stop;exact(conj Pt Size))Next eq_refl)as(front & H & Bound).
destruct(fresh_transaction_allocated_here start s t M B Site Run)as(tx0 & P & Tx);unfold heap_ptr_at in P;rewrite H in P;injection P as <-.
destruct(initialized_fresh_storage_registry start s t M B Site Run)as(key & tx & hp & outer & Install & Low & A & KL & OL & Ts & Slot & Width & Ptr & Row & Seed).
rewrite Tx in Ts;injection Ts as <-.
assert(Globals:forall k,fixed_journal_global k ->keeps_key k after_init_name fresh=true ->FLOOKUP(globals t)k=FLOOKUP(globals st)k).
{ intros k(Stable & All)Here;rewrite(run_keeps_key _ _ All (_,s)(path_code _ _ C _ _ Next)Here _ _ Run).
exact(proj2(reached_keeps_key _ _ All _ _ _ _ C Stable Next)). }
destruct journal_globals_fixed as(Jf & Cf).
assert(Each:forall addr,storage_update_entry t front hp log outer [] addr key(fun b n=>b=log /\n=journal_bytes)[])by
(intro addr;exact(Seed log addr(eq_trans(Globals _ Jf eq_refl)J)(eq_trans(Globals _ Cf eq_refl)Cap)(proj1 Bound))).
destruct(Each (n2w 0))as(Txg & St & Base & Align & _ & _ & _ & _ & R & Ht & Fit & _ & Jg & Cg & _ & Owned).
exists key,front,hp,log,outer;refine(conj Install(conj Low(conj A(conj KL(conj(proj1 Bound)(conj OL(conj Width(conj _ _)))))))).
- refine(conj Txg(conj St(conj Base(conj Align(conj Ht(conj Fit(conj Jg(conj Cg(conj _ Owned))))))))).
refine(conj R(conj _(conj _ _)));[lia|intros r []|intros r q []].
- intro addr;destruct(Each addr)as(_ & _ & _ & _ & _ & _ & _ & Q & _);exact Q.
Qed.
End Qz1525.

Module Qz1526.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Parameters.
Import Qz10d5 Qz8b7 Qzd4 Qz184 Qz18 Qzdf7 Qz6a6 Qz5d5 Qzd5d Qz4a Qz8c7 Qz81 Qz5 Qzc08 Qz1e Qz8f2 Qz6a5 Qz8cb Qzce0 Qz159 Qz129f Qz8c5 Qz4f.

Open Scope N_scope.

Local Lemma ordered_record_field_floor {F}(s:state 64 F)base lo hi specs:
records_in_order s base lo hi specs ->
forall row tab,List.In row specs ->gas_cell s base(record_offset row)=Word tab ->
w2n lo<=w2n tab.
Proof.
revert lo;induction specs as[|spec specs IH];intros lo Ordered row tab Member Field;[contradiction|].
destruct Ordered as(address & stop & Lower & (Slot & Span & _) & Limit & More).
destruct Member as[<-|Member].
- destruct Slot as(_ & Current);rewrite Field in Current;injection Current as <-;exact Lower.
- pose proof(IH stop More row tab Member Field);lia.
Qed.

Theorem returning_fresh_transaction_fields_after_record {F}(start s t:state 64 F):
mapped start ->base_addr start=n2w sourceBase ->
reached Qz1e.entry_call start Qz8c7.fresh_tx_call s ->
evaluate(Qz8c7.fresh_tx_call,s)=(None,t) ->
exists tx,FLOOKUP(globals t)(strlit "ts")=Some(ValWord tx) /\transaction_fields_after_record t tx.
Proof.
intros Map Base Visit Run.
destruct(fresh_record_geometry start s t Map Base Visit Run)
as(tx & stop & _ & Floor & Tx & Ptr & Align & Span & Records).
exists tx;split;[exact Tx|].
intros row tab Member Field;rewrite <-Floor.
exact(ordered_record_field_floor t tx (heap_next tx(n2w 72)) stop tx_rows Records row tab Member Field).
Qed.
End Qz1526.

Module Qz1527.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1024 Qz102a Qz3ae Qz332 Qz318 Qz7c1 Qzc54 Qz3ab Qz11ed Qz382 Qz17a.
Import Parameters.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import panSem.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import Qz3 Qz5 Qz1 Qz2c8 Qz2b5 Qz17b Qz2c Qz899 Qz8b0 Qz378 Qz101d Qzde.
Import Qz4a Qzd4 Qz8b1 Qz8b5 Qz1bd Qz1da Qz1a9 Qz1b3 Qz81 Qz54 Qz8b6 Qzd65.
Import Qzd66 Qzddd Qz18 Qz17c ProtectedGlobal Qz159 Qz4f Qze3 Qzdde Qze65 Qz2ee Qz2c2.
Import Qz3c8 Qzc Qz10 Qz8c Qz190 Qz4c6 Qz473 Qze66 Qz4c0 Qz4b7.
Import Qze67 Qze6a Qze68 Qz173 Qz479 Qz31e Qze50 Qzdf7 Qz2ac Qz120 Qzdb Qze1.
Import Qze6b Qze6c Qz477 Qz55 Qze72 Qze73 Qze6f Qze71 Qz4f5 Qze8f Qze8e PlacedSites.
Import Qzfc7 Qzfc8 Qzfc9 Qz4c4 Qzf24 Qz60f Qz68 Qz149 Qz3d2 Qzfd3 RunInvCont Qzfca.
Import Qze89 Qzfcc SiteEm Qzfbe Qzfbd Qzfa9 Qzfaf Qzf98 Qzfbb.
Import Qzfbc Qzfa1 Qzfcf Qzfd4 Qzfd5 Qzfd1 Qz459 Qz458 Qz45c Qze82 Qze78 Qzfd6.
Import Qze79 HandlerFam3 Qzfd7 CoreSites2 Qzfa3 Qzfc3 Qze7a Qze7e Qze7d Qze77 CoreSites3.
Import Qz100d Qz17d Qz9d Qz1a8 Qz100e Qz63 Qz67 Qz2ef Qz100f Qzc14 Qz4f9 Qz1010.
Import Qzfb5 Qzfb4 Qzea Qzfab Qz18e Qzf9f Qzdd Qzf9e Qz1011 Qz1018 Qz1019 Qz101a.
Import Qz101c Qz418 Qz416 Qz414 Qz7 Qzfbf Qz1017 Qz4d Qz1c6 Qz101e Qz97d Qz101f.
Import Qz1020 Qz1021 Qz1022 Qz1023 Qz1029 Qz5ff Qz1114 Qz333 Qz3ad Qz2db Qz1e Qz3ac.
Import Qz319 Qz5be Qz11e9 Qz11df Qz11e0 Qz11e7 Qzdfc Qz3b7 Qz1009 Qz11ea Qzaa9.
Import Qzbcc Qzab2 Qz873 Qz874 Qz708 Qz82 Qzfda Qz1c3 Qz6fe Qzfdb.
Import Qzcef Qzfdd Qzfde Qzbce Qzab1 Qz150 Qz898 Qzcf0 Qz5c0 Qz44f.
Import Qz32a Qz23 Qz31b Qz31f Qz6ad Qzcfc Qz44a Qz45a Qzaac Qz3de Qz41a Qz64a.
Import Qz649 Qz629 Qz627 Qz3b3 Qz5f9 Qz317 Qz5fb Qz381 Qz8e9 Qzd03 Qz5bf.
Import Qzfe0 Qz5d5 Qz5bd Qz61c Qz630 Qz5fa Qz88f Qz5fc Qz316 Qz330.
Import Qz5fd Qz64e Qz389 Qz32b Qz329 Qze97 Qz62d Qz709 Qzaa7 Qz331 Qz600 Qz647.
Import Qzff0 Qzfef Qzff1 Qz16f Qz8f Qz5bb Qz697 Qzcf1 Qzab6 Qzfdc.
Import Qzfee Qzfe1 Qzef Qzd0 Qza1 Qzed Qzf0 Qzf1 Qz4c Qz42 Qzf2 Qz3a0.
Import Qzf3 Qz2c5 Qz4e8 Qz610 Qz2ec Qz3e4 Qze74 Qz88c Qze75 Qze76 Qze7f.
Import Qze80 Qz6b4 Qz456 Qz2df Qze83 Qze84 Qze87 Qze88 Qz2c4 Qzfa6 Qzd7b Qz2b8.
Import Qz304 Qzfa7 Qzfd0 Qzff2 Qzff8 Qzff9 LowCells Qzffa Qzffb Qzffe Qzfff Qzdbc.
Import Qz6f5 Qz1000 Qz1001 Qz1002 Qz4a2 Qz1003 Qz1007 Qz450 Qz4a6.
Import Qz4a5 Qz11eb Qz11ec Qz1004 Qz1006 Qzd75 Qz4a1 Qz1005 Qz11e8 Qz11e2 Qz8c7.
Import Qzcb7 Qzd5d Qzd64 Qzd5e Qz8b7 Qz8f2 Qz10d5 Qz679 Qzbfc Qz1197 Qz8b8 Qz906.
Import Qz1195 Qz1196 Qz8d7 Qz115c Qz116d Qz1136 Qzcca Qz876 Qz6ac Qzccc Qz10aa Qzd51.
Import Qz1191 Qz1194 Qzab5 Qz109b Qz1190 Qz118b Qz117f Qz1182 Qz1180 Qz114a Qz111f Qz1157.
Import Qz114e Qzdd7 Qz8c3 Qzdd9 Qzcdb Qz1099 Qz1181 Qzde2 Qzd60 Qz670 Qzd71 Qz8c5.
Import Qz6aa Qz6a5 Qzc0c Qze30 Qzf34 Qz118f Qzc08 Qz184 Qz662 Qz11e3 Qz957 Qzaff.
Import Qzb00 Qzaea Qze0 Qz628 Qz877 Qz4ff Qz890 Qz8b9 Qz8d0 Qz3b8 Qzf7 Qz453.
Import Qz8d4 Qz6a4 Qz6a6 Qz8cb Qz8dd Qz676 Qz8de Qz8ec Qz8eb Qz8f3 Qz8ea.
Import Qz8e6 Qz7c5 Qz8f4 Qz362 Qz883 Qze6 Qz8f5 Qz8fd Qz8fe Qz8ff Qz908 Qz8f6.
Import Qzae4 Qzae5 Qzb01 Qzae6 Qzb02 Qzb03 Qzb1d Qzb5f Qzb9c Qzb1e Qzb5c Qzb5b.
Import Qz82c Qzb9d Qzba0 Qzc4a Qzc53 Qzc55 Qzc7f Qzc80 Qzc75 Qzc49 Qzc81 Qzc87.
Import Qzc85 Qzc88 Qz624 Qzcab Qzcac Qzc77 Qzc63 Qzc60 Qzfc Qz2e9 Qz4fa Qzcad.
Import Qz1c2 Qzcb0 Qzcaf Qzcb3 Qzcb8 Qzcb9 Qzd1f Qzd20 Qzd21 Qzd22 Qzd23 Qzd45.
Import Qzd43 Qzd41 Qzd46 Qzd57 Qzd58 Qzcc1 Qzcc3 Qzcc2 Qzc0b Qzd59 Qzd5a Qzd4f.
Import Qzd52 Qzc09 Qzd5b Qz5ad Qzc06 Qz663 Qzc07 Qzd5f Qzd6f Qz6a8 Qzdda Qz455.
Import Qz2f2 Qz197 Qzcee Qzd14 Qzd13 Qzddb Qze2e Qz927 Qze2f Qz64 Qz11e4 Qz11e5.
Import Qz11e6 Qzde0.
Import Qz11ff.
Import panProps.
Import finite_map alist.
Import extra.
Import words alignment.
Import Qzff4 Qz11f2 Qz11f5 Qz11f4 Qz1200 Qz1201.
Import Qz1202 Qz11f6 Qz11f1 Qz1204 Qz1207 Qz1205 Qz1208.
Import Qzc74 Qz120b Qz11f7 Qz11f8 Qz11f9 Qz11fa.
Import Qze86 Qz11ef Qz11ee Qz11f0 Qz49e Qz11fb Qz75 Qz76 Qze43 Qz5f7 Qz11f3.
Import Qz87 Qz4e Qz334 Qz335 Qz40 Qz88 Qz11c Qz7b Qz336 Qz337.
Import Qz369 Qz7e Qz2d7 Qz2b0 Qz7c Qz2b1 Qz207 Qz7f Qz365 Qz175 Qzdf.
Import Qz393 Qz35d Qz364 Qz51 Qz65 Qz2 Qz394 Qz50 Qz395 Qz396.
Import Qz1c Qz26 Qz1c5 Qz398 Qz38b Qz30a Qzc3 Qz399 Qz79 Qz39a Qz39c.
Import Qz39b Qz39d Qz39e Qz39f Qz3a1 Qz3a2 Qz3a3 Qz3a4 Qz3a5 Qz35c Qz3a6 Qz3a9.
Import Qz93 Qz3e9 Qz3e8 Qz3ea Qz3eb Qz30f Qz309 Qz3ec Qz443 Qz446 Qz447.
Import Qz448 Qz449 Qz411 Qz440 Qz44e Qz44d Qz44b Qz2f0 Qz2f1 Qz313 Qz2f4 Qz2dc.
Import Qz2e0 Qz45b Qz45f Qz454 Qz1b4 Qz5d7 Qz32d Qz5d8 Qz5f6 Qz460.
Import Qze8b Qz481 Qz3e6 Qzff3 Qze4b Qzff6 Qzff7 Qz11fc Qz11fd Qz895 Qz1008 Qz11fe.
Import Qz466 Qz321 Qz326 Qz327 Qz328 Qz2ea Qze7 Qz3b5 Qz3b6 Qz3b9 Qz3ba.
Import Qz9f Qz3bc Qz4a0 Qz2e8 Qzf5 Qz74 Qz376 Qz385 Qz384 Qz4a7 Qz4a8 Qz8da.
Import Qz8be Qz8db Qz8bc Qz8cc Qz8ae Qz776 Qz2da Qz64f Qz320 Qzd76 Qzdc3.
Import Qz120c Qz1215.
Import Qz1206 Qzafc Qzaf9 Qz1209 Qz120a Qz1210 Qz1214 Qz1213 Qz4 Qz120f Qz120d.
Import Qz625 Qz204 Qz8 Qz38c Qz41b.
Import Qz121b Qz121a.
Import Parameters SourceSemantics.
Import option.
Import Qz1219 Qz1216 Qz1217 Qz1218 Qzc91 Qzc8f Qz2aa Qzc92 Qzc8d Qzc8e Qz171 Qz170.
Import Qz1c7 Qz38f Qz44 Qz43 Qzc8a Qz56 Qz13 Qzc90 Qz0 Qz28 Qz84 Qz12.
Import Qz2ab Qz4b4 Qzc8b Qzc8c Qz39 Qz3a.
Import Qz11c7 Qz96b Qz96c Qz8d4 Qz624 Qz120d Qz6ad Qz625 Qz121a Qz121c.
Import Qz8e8 Qz154 Qz62f Qz631 Qz632 Qz645 Qz646 Qz640 Qz5ae Qz158.
Import Qz189 Qz16b Qz648 Qz50e Qz607 Qz5af Qz54b Qz64b Qz64c Qz5b9 Qz64d Qz515.
Import Qz5b7 Qz653 Qz652 Qz654 Qz659 Qz65a Qz672 Qz66f Qz673.
Import Qz153 Qz674 Qz14e Qz521 Qz151 Qz527 Qz560 Qz585 Qz549 Qz535 Qz581 Qz51e.
Import Qz675 Qz691 Qz68f Qz683 Qz68b Qz692 Qz5ba Qz67a Qz693 Qz677 Qz6a3.
Import Qz6a2 Qz6a7 Qz6a9 Qz8d1 Qz8d2 Qz8d3 Qz88e Qz8df Qz96a.
Import Qz121d Qz121f Qzc85.
Import Qzc84 Qzcc7 Qzcc6 Qz121e.
Import Qz122a Qz1229.
Import Qz1228 Qz31a Qz31c Qz31d Qz49 Qz1226 LinRel Qz1225 Qz1220 Qz1221 Qz1222 LinDom.
Import Qz363 Qzc9 Qz1227.
Import Qz122b Qz1230 Qz124a Qz1249 Qz1210.
Import ZArith.
Import Qz1211 Qz1212 Qz122d Qz122e Qz122f Qz1239 Qz1233 Qz123f Qz1241 Qz123d Qz1232 Qz123b.
Import Qz123e Qz4f2 Qz623 Qzbcd Qz1245 Qz1244 RmdEffect ShaEffect.
Import Qz124b.

Import Qz1260 Qzca8 Qz121a Qz121d Qz121f Qzc85 Qz11f7.
Import Qz419 Qz124c Qz124f Qzbb3 Qzc82 Qz1251 Qz608 Qz1253 Qz1014 Qz1254 Qzfdf.
Import Qz1255 Qz1256 Qz1257 Qz125a Qzc94 Qzca9 Qz125b Qz125c Qzca7 Qz125d Qz125e.
Import Qz125f Qzc93 Qz1238 Qz1236 Qz1237 Qz122c Qz1235 Qzc9b Qz1261.
Import Qz1262 Qz1263 Qz1264 Qz1265 Qz1266 Qz1267 Qz126b Qz126d Qz126e Qz126f.
Import Qz1216 Qz1024 Qz1022 Qz101a Qzc14 Qz1010 Qz101e Qzff8.
Import Qz189 Qz187 Qze94 Qz155 Qz17e Qz16b Qz159 Qz184 Qz16c Qz167 Qz14e Qz153 Qzd4.
Import Qz629 Qz627 Qz2b5 Qz318 Qz17b Qze78.
Import Classical.
Local Abbreviation sys_body:=(function_body guestFn_process_unchecked_system_transaction).

(* Read-only calls of the setter prefix: htab_find_leaf, memeq, htab_first_diff. *)
Import Qz1381 Qz1270.
Import Qz5 Qz18 Qz1010 Qz81 Qz31e Qz1 Qze97 Qzdcb Qzdcd Qzdca Qzd52 Qz4f Qz67 Qz414 Qz9d Qz7 Qz86 Qz16a Qzef Qz4f5 Qz55 Qz1382 Qzdd3 Qz11fb Qz11fd Qz1011 Qz1262 Qz101e Qzc14 Qz137b Qz4a Qz49.
Import alignment.
Import Qz1383 Qz1384 Qzdf2 Qz6aa Qz8c5 Qzd65 Qz6a5 Qz8b7.
Import Qz1385 Qz6ac Qzdf7 Qz1321 Qz41a Qz41b Qz416 Qz378 Qz414 Qz44f Qz4f5.
Import Qz138b Qz1525 Qz1526 Qz8c7 Qz1524 Qz450 Qzd5d Qz138e Qz138f Qz138d.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.
Definition sys_rest:=match sys_body with Seq _ r=>r |_=>panLang.Skip end.
Lemma sys_shape:sys_body=Seq Qz8c7.fresh_tx_call sys_rest.
Proof. reflexivity. Qed.
(* The system transaction opens with state_fresh_tx; after it the transaction record lies above the journal and the key buffers. *)
End Qz1527.

Module Qz1528.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1024 Qz102a Qz3ae Qz332 Qz318 Qz7c1 Qzc54 Qz3ab Qz11ed Qz382 Qz17a.
Import Parameters.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import panSem.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import Qz3 Qz5 Qz1 Qz2c8 Qz2b5 Qz17b Qz2c Qz899 Qz8b0 Qz378 Qz101d Qzde.
Import Qz4a Qzd4 Qz8b1 Qz8b5 Qz1bd Qz1da Qz1a9 Qz1b3 Qz81 Qz54 Qz8b6 Qzd65.
Import Qzd66 Qzddd Qz18 Qz17c ProtectedGlobal Qz159 Qz4f Qze3 Qzdde Qze65 Qz2ee Qz2c2.
Import Qz3c8 Qzc Qz10 Qz8c Qz190 Qz4c6 Qz473 Qze66 Qz4c0 Qz4b7.
Import Qze67 Qze6a Qze68 Qz173 Qz479 Qz31e Qze50 Qzdf7 Qz2ac Qz120 Qzdb Qze1.
Import Qze6b Qze6c Qz477 Qz55 Qze72 Qze73 Qze6f Qze71 Qz4f5 Qze8f Qze8e PlacedSites.
Import Qzfc7 Qzfc8 Qzfc9 Qz4c4 Qzf24 Qz60f Qz68 Qz149 Qz3d2 Qzfd3 RunInvCont Qzfca.
Import Qze89 Qzfcc SiteEm Qzfbe Qzfbd Qzfa9 Qzfaf Qzf98 Qzfbb.
Import Qzfbc Qzfa1 Qzfcf Qzfd4 Qzfd5 Qzfd1 Qz459 Qz458 Qz45c Qze82 Qze78 Qzfd6.
Import Qze79 HandlerFam3 Qzfd7 CoreSites2 Qzfa3 Qzfc3 Qze7a Qze7e Qze7d Qze77 CoreSites3.
Import Qz100d Qz17d Qz9d Qz1a8 Qz100e Qz63 Qz67 Qz2ef Qz100f Qzc14 Qz4f9 Qz1010.
Import Qzfb5 Qzfb4 Qzea Qzfab Qz18e Qzf9f Qzdd Qzf9e Qz1011 Qz1018 Qz1019 Qz101a.
Import Qz101c Qz418 Qz416 Qz414 Qz7 Qzfbf Qz1017 Qz4d Qz1c6 Qz101e Qz97d Qz101f.
Import Qz1020 Qz1021 Qz1022 Qz1023 Qz1029 Qz5ff Qz1114 Qz333 Qz3ad Qz2db Qz1e Qz3ac.
Import Qz319 Qz5be Qz11e9 Qz11df Qz11e0 Qz11e7 Qzdfc Qz3b7 Qz1009 Qz11ea Qzaa9.
Import Qzbcc Qzab2 Qz873 Qz874 Qz708 Qz82 Qzfda Qz1c3 Qz6fe Qzfdb.
Import Qzcef Qzfdd Qzfde Qzbce Qzab1 Qz150 Qz898 Qzcf0 Qz5c0 Qz44f.
Import Qz32a Qz23 Qz31b Qz31f Qz6ad Qzcfc Qz44a Qz45a Qzaac Qz3de Qz41a Qz64a.
Import Qz649 Qz629 Qz627 Qz3b3 Qz5f9 Qz317 Qz5fb Qz381 Qz8e9 Qzd03 Qz5bf.
Import Qzfe0 Qz5d5 Qz5bd Qz61c Qz630 Qz5fa Qz88f Qz5fc Qz316 Qz330.
Import Qz5fd Qz64e Qz389 Qz32b Qz329 Qze97 Qz62d Qz709 Qzaa7 Qz331 Qz600 Qz647.
Import Qzff0 Qzfef Qzff1 Qz16f Qz8f Qz5bb Qz697 Qzcf1 Qzab6 Qzfdc.
Import Qzfee Qzfe1 Qzef Qzd0 Qza1 Qzed Qzf0 Qzf1 Qz4c Qz42 Qzf2 Qz3a0.
Import Qzf3 Qz2c5 Qz4e8 Qz610 Qz2ec Qz3e4 Qze74 Qz88c Qze75 Qze76 Qze7f.
Import Qze80 Qz6b4 Qz456 Qz2df Qze83 Qze84 Qze87 Qze88 Qz2c4 Qzfa6 Qzd7b Qz2b8.
Import Qz304 Qzfa7 Qzfd0 Qzff2 Qzff8 Qzff9 LowCells Qzffa Qzffb Qzffe Qzfff Qzdbc.
Import Qz6f5 Qz1000 Qz1001 Qz1002 Qz4a2 Qz1003 Qz1007 Qz450 Qz4a6.
Import Qz4a5 Qz11eb Qz11ec Qz1004 Qz1006 Qzd75 Qz4a1 Qz1005 Qz11e8 Qz11e2 Qz8c7.
Import Qzcb7 Qzd5d Qzd64 Qzd5e Qz8b7 Qz8f2 Qz10d5 Qz679 Qzbfc Qz1197 Qz8b8 Qz906.
Import Qz1195 Qz1196 Qz8d7 Qz115c Qz116d Qz1136 Qzcca Qz876 Qz6ac Qzccc Qz10aa Qzd51.
Import Qz1191 Qz1194 Qzab5 Qz109b Qz1190 Qz118b Qz117f Qz1182 Qz1180 Qz114a Qz111f Qz1157.
Import Qz114e Qzdd7 Qz8c3 Qzdd9 Qzcdb Qz1099 Qz1181 Qzde2 Qzd60 Qz670 Qzd71 Qz8c5.
Import Qz6aa Qz6a5 Qzc0c Qze30 Qzf34 Qz118f Qzc08 Qz184 Qz662 Qz11e3 Qz957 Qzaff.
Import Qzb00 Qzaea Qze0 Qz628 Qz877 Qz4ff Qz890 Qz8b9 Qz8d0 Qz3b8 Qzf7 Qz453.
Import Qz8d4 Qz6a4 Qz6a6 Qz8cb Qz8dd Qz676 Qz8de Qz8ec Qz8eb Qz8f3 Qz8ea.
Import Qz8e6 Qz7c5 Qz8f4 Qz362 Qz883 Qze6 Qz8f5 Qz8fd Qz8fe Qz8ff Qz908 Qz8f6.
Import Qzae4 Qzae5 Qzb01 Qzae6 Qzb02 Qzb03 Qzb1d Qzb5f Qzb9c Qzb1e Qzb5c Qzb5b.
Import Qz82c Qzb9d Qzba0 Qzc4a Qzc53 Qzc55 Qzc7f Qzc80 Qzc75 Qzc49 Qzc81 Qzc87.
Import Qzc85 Qzc88 Qz624 Qzcab Qzcac Qzc77 Qzc63 Qzc60 Qzfc Qz2e9 Qz4fa Qzcad.
Import Qz1c2 Qzcb0 Qzcaf Qzcb3 Qzcb8 Qzcb9 Qzd1f Qzd20 Qzd21 Qzd22 Qzd23 Qzd45.
Import Qzd43 Qzd41 Qzd46 Qzd57 Qzd58 Qzcc1 Qzcc3 Qzcc2 Qzc0b Qzd59 Qzd5a Qzd4f.
Import Qzd52 Qzc09 Qzd5b Qz5ad Qzc06 Qz663 Qzc07 Qzd5f Qzd6f Qz6a8 Qzdda Qz455.
Import Qz2f2 Qz197 Qzcee Qzd14 Qzd13 Qzddb Qze2e Qz927 Qze2f Qz64 Qz11e4 Qz11e5.
Import Qz11e6 Qzde0.
Import Qz11ff.
Import panProps.
Import finite_map alist.
Import extra.
Import words alignment.
Import Qzff4 Qz11f2 Qz11f5 Qz11f4 Qz1200 Qz1201.
Import Qz1202 Qz11f6 Qz11f1 Qz1204 Qz1207 Qz1205 Qz1208.
Import Qzc74 Qz120b Qz11f7 Qz11f8 Qz11f9 Qz11fa.
Import Qze86 Qz11ef Qz11ee Qz11f0 Qz49e Qz11fb Qz75 Qz76 Qze43 Qz5f7 Qz11f3.
Import Qz87 Qz4e Qz334 Qz335 Qz40 Qz88 Qz11c Qz7b Qz336 Qz337.
Import Qz369 Qz7e Qz2d7 Qz2b0 Qz7c Qz2b1 Qz207 Qz7f Qz365 Qz175 Qzdf.
Import Qz393 Qz35d Qz364 Qz51 Qz65 Qz2 Qz394 Qz50 Qz395 Qz396.
Import Qz1c Qz26 Qz1c5 Qz398 Qz38b Qz30a Qzc3 Qz399 Qz79 Qz39a Qz39c.
Import Qz39b Qz39d Qz39e Qz39f Qz3a1 Qz3a2 Qz3a3 Qz3a4 Qz3a5 Qz35c Qz3a6 Qz3a9.
Import Qz93 Qz3e9 Qz3e8 Qz3ea Qz3eb Qz30f Qz309 Qz3ec Qz443 Qz446 Qz447.
Import Qz448 Qz449 Qz411 Qz440 Qz44e Qz44d Qz44b Qz2f0 Qz2f1 Qz313 Qz2f4 Qz2dc.
Import Qz2e0 Qz45b Qz45f Qz454 Qz1b4 Qz5d7 Qz32d Qz5d8 Qz5f6 Qz460.
Import Qze8b Qz481 Qz3e6 Qzff3 Qze4b Qzff6 Qzff7 Qz11fc Qz11fd Qz895 Qz1008 Qz11fe.
Import Qz466 Qz321 Qz326 Qz327 Qz328 Qz2ea Qze7 Qz3b5 Qz3b6 Qz3b9 Qz3ba.
Import Qz9f Qz3bc Qz4a0 Qz2e8 Qzf5 Qz74 Qz376 Qz385 Qz384 Qz4a7 Qz4a8 Qz8da.
Import Qz8be Qz8db Qz8bc Qz8cc Qz8ae Qz776 Qz2da Qz64f Qz320 Qzd76 Qzdc3.
Import Qz120c Qz1215.
Import Qz1206 Qzafc Qzaf9 Qz1209 Qz120a Qz1210 Qz1214 Qz1213 Qz4 Qz120f Qz120d.
Import Qz625 Qz204 Qz8 Qz38c Qz41b.
Import Qz121b Qz121a.
Import Parameters SourceSemantics.
Import option.
Import Qz1219 Qz1216 Qz1217 Qz1218 Qzc91 Qzc8f Qz2aa Qzc92 Qzc8d Qzc8e Qz171 Qz170.
Import Qz1c7 Qz38f Qz44 Qz43 Qzc8a Qz56 Qz13 Qzc90 Qz0 Qz28 Qz84 Qz12.
Import Qz2ab Qz4b4 Qzc8b Qzc8c Qz39 Qz3a.
Import Qz11c7 Qz96b Qz96c Qz8d4 Qz624 Qz120d Qz6ad Qz625 Qz121a Qz121c.
Import Qz8e8 Qz154 Qz62f Qz631 Qz632 Qz645 Qz646 Qz640 Qz5ae Qz158.
Import Qz189 Qz16b Qz648 Qz50e Qz607 Qz5af Qz54b Qz64b Qz64c Qz5b9 Qz64d Qz515.
Import Qz5b7 Qz653 Qz652 Qz654 Qz659 Qz65a Qz672 Qz66f Qz673.
Import Qz153 Qz674 Qz14e Qz521 Qz151 Qz527 Qz560 Qz585 Qz549 Qz535 Qz581 Qz51e.
Import Qz675 Qz691 Qz68f Qz683 Qz68b Qz692 Qz5ba Qz67a Qz693 Qz677 Qz6a3.
Import Qz6a2 Qz6a7 Qz6a9 Qz8d1 Qz8d2 Qz8d3 Qz88e Qz8df Qz96a.
Import Qz121d Qz121f Qzc85.
Import Qzc84 Qzcc7 Qzcc6 Qz121e.
Import Qz122a Qz1229.
Import Qz1228 Qz31a Qz31c Qz31d Qz49 Qz1226 LinRel Qz1225 Qz1220 Qz1221 Qz1222 LinDom.
Import Qz363 Qzc9 Qz1227.
Import Qz122b Qz1230 Qz124a Qz1249 Qz1210.
Import ZArith.
Import Qz1211 Qz1212 Qz122d Qz122e Qz122f Qz1239 Qz1233 Qz123f Qz1241 Qz123d Qz1232 Qz123b.
Import Qz123e Qz4f2 Qz623 Qzbcd Qz1245 Qz1244 RmdEffect ShaEffect.
Import Qz124b.

Import Qz1260 Qzca8 Qz121a Qz121d Qz121f Qzc85 Qz11f7.
Import Qz419 Qz124c Qz124f Qzbb3 Qzc82 Qz1251 Qz608 Qz1253 Qz1014 Qz1254 Qzfdf.
Import Qz1255 Qz1256 Qz1257 Qz125a Qzc94 Qzca9 Qz125b Qz125c Qzca7 Qz125d Qz125e.
Import Qz125f Qzc93 Qz1238 Qz1236 Qz1237 Qz122c Qz1235 Qzc9b Qz1261.
Import Qz1262 Qz1263 Qz1264 Qz1265 Qz1266 Qz1267 Qz126b Qz126d Qz126e Qz126f.
Import Qz1216 Qz1024 Qz1022 Qz101a Qzc14 Qz1010 Qz101e Qzff8.
Import Qz189 Qz187 Qze94 Qz155 Qz17e Qz16b Qz159 Qz184 Qz16c Qz167 Qz14e Qz153 Qzd4.
Import Qz629 Qz627 Qz2b5 Qz318 Qz17b Qze78.
Import Classical.
Local Abbreviation sys_body:=(function_body guestFn_process_unchecked_system_transaction).

(* Read-only calls of the setter prefix: htab_find_leaf, memeq, htab_first_diff. *)
Import Qz1381 Qz1270.
Import Qz5 Qz18 Qz1010 Qz81 Qz31e Qz1 Qze97 Qzdcb Qzdcd Qzdca Qzd52 Qz4f Qz67 Qz414 Qz9d Qz7 Qz86 Qz16a Qzef Qz4f5 Qz55 Qz1382 Qzdd3 Qz11fb Qz11fd Qz1011 Qz1262 Qz101e Qzc14 Qz137b Qz4a Qz49.
Import alignment.
Import Qz1383 Qz1384 Qzdf2 Qz6aa Qz8c5 Qzd65 Qz6a5 Qz8b7.
Import Qz1385 Qz6ac Qzdf7 Qz1321 Qz41a Qz41b Qz416 Qz378 Qz414 Qz44f.
Import Qz1387 Qz1386 Qz190 Qz18e Qz1018 Qz1017 Qz8f Qz8c Qze77 Qzde Qz17d Qz9d Qz4f5.
Import Qz1310 Qz12fe Qz12bc Qze93 Qz8b1 Qz1a9 Qz9a Qz1218.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.

(* Fall-through-free statements: a None result leaves the state untouched. *)
Fixpoint dsafe(p:prog 64):bool:=match p with
| panLang.Skip=>true
| If _ a b=>dsafe a && dsafe b
| Seq a b=>(dsafe a && dsafe b) || ends_path b
| panLang.Return _|Raise _ _=>true
| _=>false end.


Definition any_call(q:prog 64):bool:=match q with panLang.Call _ _ _|DecCall _ _ _ _ _=>true |_=>false end.
Definition nocall(p:prog 64):bool:=forallb(fun q=>negb(any_call q))(subs p).


Lemma nocall_child {F} p(s:state 64 F) q u:lchild p s q u ->nocall p=true ->nocall q=true.
Proof.
intros L N;unfold nocall in *;apply forallb_forall;intros r Ir.
apply(proj1(forallb_forall _ _)N);exact(Qz1218.subs_trans _ _ _(Qz1218.lchild_sub _ _ _ _ L)Ir).
Qed.








(* Reaching the op_tstore call inside op_dispatch passes only guards: its entry has the dispatch caller's data. *)


(* Remaining explicit ownership: evm_key_buf is apart from every runtime layout cell. *)
Definition key_apart_cells {F}(s:state 64 F) bs pl rows n bo arr tx log builder msg fence first(kb:word 64):=
forall hp old fresh warm,runtime_lookup_layout s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ->
forall a,lookup_layout_cell bs tx msg((old++fresh)++warm)a ->w2n a+8<=w2n kb \/w2n kb+32<=w2n a.
Lemma key_apart_from_tables {F}(s:state 64 F) bs pl rows n bo arr tx log builder msg fence first kb:
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->key_apart_cells s bs pl rows n bo arr tx log builder msg fence first kb ->
key_apart_layout s bs pl rows n bo arr tx log builder msg fence first kb.
Proof. intros(hp & old & fresh & warm & Lay)K;exists hp,old,fresh,warm;split;[exact Lay|exact(K hp old fresh warm Lay)]. Qed.
(* From a reached opcode dispatch with indexed_driver_live, through op_dispatch, op_tstore and set_transient_storage,
   every journaled call meets owner_jcall. *)
End Qz1528.

Module Qz1529.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1024 Qz102a Qz3ae Qz332 Qz318 Qz7c1 Qzc54 Qz3ab Qz11ed Qz382 Qz17a.
Import Parameters.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import panSem.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import Qz3 Qz5 Qz1 Qz2c8 Qz2b5 Qz17b Qz2c Qz899 Qz8b0 Qz378 Qz101d Qzde.
Import Qz4a Qzd4 Qz8b1 Qz8b5 Qz1bd Qz1da Qz1a9 Qz1b3 Qz81 Qz54 Qz8b6 Qzd65.
Import Qzd66 Qzddd Qz18 Qz17c ProtectedGlobal Qz159 Qz4f Qze3 Qzdde Qze65 Qz2ee Qz2c2.
Import Qz3c8 Qzc Qz10 Qz8c Qz190 Qz4c6 Qz473 Qze66 Qz4c0 Qz4b7.
Import Qze67 Qze6a Qze68 Qz173 Qz479 Qz31e Qze50 Qzdf7 Qz2ac Qz120 Qzdb Qze1.
Import Qze6b Qze6c Qz477 Qz55 Qze72 Qze73 Qze6f Qze71 Qz4f5 Qze8f Qze8e PlacedSites.
Import Qzfc7 Qzfc8 Qzfc9 Qz4c4 Qzf24 Qz60f Qz68 Qz149 Qz3d2 Qzfd3 RunInvCont Qzfca.
Import Qze89 Qzfcc SiteEm Qzfbe Qzfbd Qzfa9 Qzfaf Qzf98 Qzfbb.
Import Qzfbc Qzfa1 Qzfcf Qzfd4 Qzfd5 Qzfd1 Qz459 Qz458 Qz45c Qze82 Qze78 Qzfd6.
Import Qze79 HandlerFam3 Qzfd7 CoreSites2 Qzfa3 Qzfc3 Qze7a Qze7e Qze7d Qze77 CoreSites3.
Import Qz100d Qz17d Qz9d Qz1a8 Qz100e Qz63 Qz67 Qz2ef Qz100f Qzc14 Qz4f9 Qz1010.
Import Qzfb5 Qzfb4 Qzea Qzfab Qz18e Qzf9f Qzdd Qzf9e Qz1011 Qz1018 Qz1019 Qz101a.
Import Qz101c Qz418 Qz416 Qz414 Qz7 Qzfbf Qz1017 Qz4d Qz1c6 Qz101e Qz97d Qz101f.
Import Qz1020 Qz1021 Qz1022 Qz1023 Qz1029 Qz5ff Qz1114 Qz333 Qz3ad Qz2db Qz1e Qz3ac.
Import Qz319 Qz5be Qz11e9 Qz11df Qz11e0 Qz11e7 Qzdfc Qz3b7 Qz1009 Qz11ea Qzaa9.
Import Qzbcc Qzab2 Qz873 Qz874 Qz708 Qz82 Qzfda Qz1c3 Qz6fe Qzfdb.
Import Qzcef Qzfdd Qzfde Qzbce Qzab1 Qz150 Qz898 Qzcf0 Qz5c0 Qz44f.
Import Qz32a Qz23 Qz31b Qz31f Qz6ad Qzcfc Qz44a Qz45a Qzaac Qz3de Qz41a Qz64a.
Import Qz649 Qz629 Qz627 Qz3b3 Qz5f9 Qz317 Qz5fb Qz381 Qz8e9 Qzd03 Qz5bf.
Import Qzfe0 Qz5d5 Qz5bd Qz61c Qz630 Qz5fa Qz88f Qz5fc Qz316 Qz330.
Import Qz5fd Qz64e Qz389 Qz32b Qz329 Qze97 Qz62d Qz709 Qzaa7 Qz331 Qz600 Qz647.
Import Qzff0 Qzfef Qzff1 Qz16f Qz8f Qz5bb Qz697 Qzcf1 Qzab6 Qzfdc.
Import Qzfee Qzfe1 Qzef Qzd0 Qza1 Qzed Qzf0 Qzf1 Qz4c Qz42 Qzf2 Qz3a0.
Import Qzf3 Qz2c5 Qz4e8 Qz610 Qz2ec Qz3e4 Qze74 Qz88c Qze75 Qze76 Qze7f.
Import Qze80 Qz6b4 Qz456 Qz2df Qze83 Qze84 Qze87 Qze88 Qz2c4 Qzfa6 Qzd7b Qz2b8.
Import Qz304 Qzfa7 Qzfd0 Qzff2 Qzff8 Qzff9 LowCells Qzffa Qzffb Qzffe Qzfff Qzdbc.
Import Qz6f5 Qz1000 Qz1001 Qz1002 Qz4a2 Qz1003 Qz1007 Qz450 Qz4a6.
Import Qz4a5 Qz11eb Qz11ec Qz1004 Qz1006 Qzd75 Qz4a1 Qz1005 Qz11e8 Qz11e2 Qz8c7.
Import Qzcb7 Qzd5d Qzd64 Qzd5e Qz8b7 Qz8f2 Qz10d5 Qz679 Qzbfc Qz1197 Qz8b8 Qz906.
Import Qz1195 Qz1196 Qz8d7 Qz115c Qz116d Qz1136 Qzcca Qz876 Qz6ac Qzccc Qz10aa Qzd51.
Import Qz1191 Qz1194 Qzab5 Qz109b Qz1190 Qz118b Qz117f Qz1182 Qz1180 Qz114a Qz111f Qz1157.
Import Qz114e Qzdd7 Qz8c3 Qzdd9 Qzcdb Qz1099 Qz1181 Qzde2 Qzd60 Qz670 Qzd71 Qz8c5.
Import Qz6aa Qz6a5 Qzc0c Qze30 Qzf34 Qz118f Qzc08 Qz184 Qz662 Qz11e3 Qz957 Qzaff.
Import Qzb00 Qzaea Qze0 Qz628 Qz877 Qz4ff Qz890 Qz8b9 Qz8d0 Qz3b8 Qzf7 Qz453.
Import Qz8d4 Qz6a4 Qz6a6 Qz8cb Qz8dd Qz676 Qz8de Qz8ec Qz8eb Qz8f3 Qz8ea.
Import Qz8e6 Qz7c5 Qz8f4 Qz362 Qz883 Qze6 Qz8f5 Qz8fd Qz8fe Qz8ff Qz908 Qz8f6.
Import Qzae4 Qzae5 Qzb01 Qzae6 Qzb02 Qzb03 Qzb1d Qzb5f Qzb9c Qzb1e Qzb5c Qzb5b.
Import Qz82c Qzb9d Qzba0 Qzc4a Qzc53 Qzc55 Qzc7f Qzc80 Qzc75 Qzc49 Qzc81 Qzc87.
Import Qzc85 Qzc88 Qz624 Qzcab Qzcac Qzc77 Qzc63 Qzc60 Qzfc Qz2e9 Qz4fa Qzcad.
Import Qz1c2 Qzcb0 Qzcaf Qzcb3 Qzcb8 Qzcb9 Qzd1f Qzd20 Qzd21 Qzd22 Qzd23 Qzd45.
Import Qzd43 Qzd41 Qzd46 Qzd57 Qzd58 Qzcc1 Qzcc3 Qzcc2 Qzc0b Qzd59 Qzd5a Qzd4f.
Import Qzd52 Qzc09 Qzd5b Qz5ad Qzc06 Qz663 Qzc07 Qzd5f Qzd6f Qz6a8 Qzdda Qz455.
Import Qz2f2 Qz197 Qzcee Qzd14 Qzd13 Qzddb Qze2e Qz927 Qze2f Qz64 Qz11e4 Qz11e5.
Import Qz11e6 Qzde0.
Import Qz11ff.
Import panProps.
Import finite_map alist.
Import extra.
Import words alignment.
Import Qzff4 Qz11f2 Qz11f5 Qz11f4 Qz1200 Qz1201.
Import Qz1202 Qz11f6 Qz11f1 Qz1204 Qz1207 Qz1205 Qz1208.
Import Qzc74 Qz120b Qz11f7 Qz11f8 Qz11f9 Qz11fa.
Import Qze86 Qz11ef Qz11ee Qz11f0 Qz49e Qz11fb Qz75 Qz76 Qze43 Qz5f7 Qz11f3.
Import Qz87 Qz4e Qz334 Qz335 Qz40 Qz88 Qz11c Qz7b Qz336 Qz337.
Import Qz369 Qz7e Qz2d7 Qz2b0 Qz7c Qz2b1 Qz207 Qz7f Qz365 Qz175 Qzdf.
Import Qz393 Qz35d Qz364 Qz51 Qz65 Qz2 Qz394 Qz50 Qz395 Qz396.
Import Qz1c Qz26 Qz1c5 Qz398 Qz38b Qz30a Qzc3 Qz399 Qz79 Qz39a Qz39c.
Import Qz39b Qz39d Qz39e Qz39f Qz3a1 Qz3a2 Qz3a3 Qz3a4 Qz3a5 Qz35c Qz3a6 Qz3a9.
Import Qz93 Qz3e9 Qz3e8 Qz3ea Qz3eb Qz30f Qz309 Qz3ec Qz443 Qz446 Qz447.
Import Qz448 Qz449 Qz411 Qz440 Qz44e Qz44d Qz44b Qz2f0 Qz2f1 Qz313 Qz2f4 Qz2dc.
Import Qz2e0 Qz45b Qz45f Qz454 Qz1b4 Qz5d7 Qz32d Qz5d8 Qz5f6 Qz460.
Import Qze8b Qz481 Qz3e6 Qzff3 Qze4b Qzff6 Qzff7 Qz11fc Qz11fd Qz895 Qz1008 Qz11fe.
Import Qz466 Qz321 Qz326 Qz327 Qz328 Qz2ea Qze7 Qz3b5 Qz3b6 Qz3b9 Qz3ba.
Import Qz9f Qz3bc Qz4a0 Qz2e8 Qzf5 Qz74 Qz376 Qz385 Qz384 Qz4a7 Qz4a8 Qz8da.
Import Qz8be Qz8db Qz8bc Qz8cc Qz8ae Qz776 Qz2da Qz64f Qz320 Qzd76 Qzdc3.
Import Qz120c Qz1215.
Import Qz1206 Qzafc Qzaf9 Qz1209 Qz120a Qz1210 Qz1214 Qz1213 Qz4 Qz120f Qz120d.
Import Qz625 Qz204 Qz8 Qz38c Qz41b.
Import Qz121b Qz121a.
Import Parameters SourceSemantics.
Import option.
Import Qz1219 Qz1216 Qz1217 Qz1218 Qzc91 Qzc8f Qz2aa Qzc92 Qzc8d Qzc8e Qz171 Qz170.
Import Qz1c7 Qz38f Qz44 Qz43 Qzc8a Qz56 Qz13 Qzc90 Qz0 Qz28 Qz84 Qz12.
Import Qz2ab Qz4b4 Qzc8b Qzc8c Qz39 Qz3a.
Import Qz11c7 Qz96b Qz96c Qz8d4 Qz624 Qz120d Qz6ad Qz625 Qz121a Qz121c.
Import Qz8e8 Qz154 Qz62f Qz631 Qz632 Qz645 Qz646 Qz640 Qz5ae Qz158.
Import Qz189 Qz16b Qz648 Qz50e Qz607 Qz5af Qz54b Qz64b Qz64c Qz5b9 Qz64d Qz515.
Import Qz5b7 Qz653 Qz652 Qz654 Qz659 Qz65a Qz672 Qz66f Qz673.
Import Qz153 Qz674 Qz14e Qz521 Qz151 Qz527 Qz560 Qz585 Qz549 Qz535 Qz581 Qz51e.
Import Qz675 Qz691 Qz68f Qz683 Qz68b Qz692 Qz5ba Qz67a Qz693 Qz677 Qz6a3.
Import Qz6a2 Qz6a7 Qz6a9 Qz8d1 Qz8d2 Qz8d3 Qz88e Qz8df Qz96a.
Import Qz121d Qz121f Qzc85.
Import Qzc84 Qzcc7 Qzcc6 Qz121e.
Import Qz122a Qz1229.
Import Qz1228 Qz31a Qz31c Qz31d Qz49 Qz1226 LinRel Qz1225 Qz1220 Qz1221 Qz1222 LinDom.
Import Qz363 Qzc9 Qz1227.
Import Qz122b Qz1230 Qz124a Qz1249 Qz1210.
Import ZArith.
Import Qz1211 Qz1212 Qz122d Qz122e Qz122f Qz1239 Qz1233 Qz123f Qz1241 Qz123d Qz1232 Qz123b.
Import Qz123e Qz4f2 Qz623 Qzbcd Qz1245 Qz1244 RmdEffect ShaEffect.
Import Qz124b.

Import Qz1260 Qzca8 Qz121a Qz121d Qz121f Qzc85 Qz11f7.
Import Qz419 Qz124c Qz124f Qzbb3 Qzc82 Qz1251 Qz608 Qz1253 Qz1014 Qz1254 Qzfdf.
Import Qz1255 Qz1256 Qz1257 Qz125a Qzc94 Qzca9 Qz125b Qz125c Qzca7 Qz125d Qz125e.
Import Qz125f Qzc93 Qz1238 Qz1236 Qz1237 Qz122c Qz1235 Qzc9b Qz1261.
Import Qz1262 Qz1263 Qz1264 Qz1265 Qz1266 Qz1267 Qz126b Qz126d Qz126e Qz126f.
Import Qz1216 Qz1024 Qz1022 Qz101a Qzc14 Qz1010 Qz101e Qzff8.
Import Qz189 Qz187 Qze94 Qz155 Qz17e Qz16b Qz159 Qz184 Qz16c Qz167 Qz14e Qz153 Qzd4.
Import Qz629 Qz627 Qz2b5 Qz318 Qz17b Qze78.
Import Classical.
Local Abbreviation sys_body:=(function_body guestFn_process_unchecked_system_transaction).

(* Read-only calls of the setter prefix: htab_find_leaf, memeq, htab_first_diff. *)
Import Qz1381 Qz1270.
Import Qz5 Qz18 Qz1010 Qz81 Qz31e Qz1 Qze97 Qzdcb Qzdcd Qzdca Qzd52 Qz4f Qz67 Qz414 Qz9d Qz7 Qz86 Qz16a Qzef Qz4f5 Qz55 Qz1382 Qzdd3 Qz11fb Qz11fd Qz1011 Qz1262 Qz101e Qzc14 Qz137b Qz4a Qz49.
Import alignment.
Import Qz1383 Qz1384 Qzdf2 Qz6aa Qz8c5 Qzd65 Qz6a5 Qz8b7.
Import Qz1385 Qz6ac Qzdf7 Qz1321 Qz41a Qz41b Qz416 Qz378 Qz414 Qz44f Qz4f5.
Import Qz138b Qz1525 Qz1526 Qz8c7 Qz1524 Qzd5d.
Import Qz1527 Qz1528 Qz1387 Qz318 Qz17c Qz6ad Qz138e Qzfbb Qz1310 Qz1a9 Qz1386 Qz138f Qz138d Qz450 Qz2ac.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.
Definition dmark(q:prog 64):bool:=match q with panLang.Call _ f _=>bool_decide(f=strlit "op_dispatch") |_=>false end.
Definition fresh_names:=Eval vm_compute in call_closure 5000 [] [strlit "state_fresh_tx"].
Definition fresh_allowed(f:funname):bool:=existsb(fun g=>bool_decide(g=f))fresh_names.
Example fresh_checks:forallb(excluded_entry dmark fresh_allowed)(functions guestAst)=true /\
excludes_site dmark fresh_allowed Qz8c7.fresh_tx_call=true /\
keeps_key evm_key_name key_after_init_calls sys_body=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
(* A reached op_dispatch call in the system body lies after the opening state_fresh_tx. *)


(* First-system specialization: startup fixes tx, the journal and the key buffer; at every reached frame dispatch carrying
   indexed_driver_live at those values, every journaled call reached through op_tstore meets owner_jcall. *)
End Qz1529.

Module Qz152a.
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
Import Qz3 Qz5 Qz159 Qz4f Qz41a Qz1c6 Qz18.
Import Qz8bb Qz2b5 Qz7.
Import list.
Import Qz8e7 Qz81 Qz17c Qz44e Qz318 Qz3ae Qz3ad Qz319 Qz31a Qz2f2 Qz3ab Qz2db Qz197 Qz31e Qz173 ProtectedGlobal Qz17a Qze0 Qz8f.
Import extra.
Import Parameters.
Import Qz8e8 Qz44d Qz44b Qz76 Qz63 Qz44c Qz44a Qz1e Qz7 Qza Qz173.
Import Qz77f.
Import Qz138d Qz54.
Import Qz4.
Import Qz138e Qz138f Qz8d4.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.
Definition allocates_bs(p:prog 64):=match p with
|panLang.Call(Some(Some(Global,k),None)) f _=>bool_decide(k=strlit "bs" /\f=strlit "alloc")
|_=>false end.
Example block_key_marks:
forallb(excluded_entry allocates_bs key_startup_callees)(functions guestAst)=true /\
forallb(excluded_entry allocates_bs writer_family)(functions guestAst)=true.
Proof. vm_compute;split;reflexivity. Qed.
Theorem evm_key_before_block {F}(s t u:state 64 F)p:
mapped s ->guest_arenas s ->evaluate(evm_start,s)=(None,t) ->
reached after_key_startup t p u ->allocates_bs p=true ->
exists key,sourceBase<=w2n key /\aligned 3 key /\FLOOKUP(globals u)evm_key_name=Some(ValWord key) /\allocated_through(w2n key+128)(globals u).
Proof.
intros M A Run At Mark;destruct(evm_start_global s t M A Run)as(key & hp & B & Al & K & H & Fit).
pose proof(eq_trans(evaluate_code_invariant _ _ _ _ Run)(proj1 M))as Ct.
destruct evm_startup_checks as(_ & Obs & Closed & Safe & Pure & Marks & Writes).
exists key;refine(conj B(conj Al(conj _ _))).
- rewrite(proj2(reached_keeps_key _ _ Closed _ _ _ _ Ct Safe At));exact K.
- refine(runtime_heap_floor after_key_startup t(w2n key+128)Ct _ allocates_bs (proj2 block_key_marks) Marks Writes _ p u At Mark).
+ intros q y args Visit Here;pose proof(excluded_reach _ _ (proj1(proj2(proj2 mpt_scratch_checks))) _ _ _ _ Ct Pure Visit)as No.
destruct q;cbn[calls_here]in Here;try contradiction;destruct Here as[-> _];discriminate No.
+ exists hp;exact(conj H Fit).
Qed.

Lemma block_key_action_before {F} p q(e u:state 64 F)target:
code e=guest_table ->excludes_site allocates_bs key_startup_callees p=true ->allocates_bs target=true ->
reached(Seq p q)e target u ->exists mid,evaluate(p,e)=(None,mid) /\reached q mid target u.
Proof.
intros C Check Mark Path;destruct(reach_first _ _ _ _ Path)as[(<- & <-)|(body & x & Edge & Tail)];[discriminate|].
inversion Edge;subst;[pose proof(excluded_reach _ _ (proj1 block_key_marks) _ _ _ _ C Check Tail);congruence|eauto].
Qed.
Lemma block_key_spine_install {F} xs(e u:state 64 F)p:
forallb(fun a=>excludes_site allocates_bs key_startup_callees a && arena_check checkpoint_env a)xs=true ->
mapped e ->guest_arenas e ->allocates_bs p=true ->reached(key_spine xs)e p u ->
exists key,sourceBase<=w2n key /\aligned 3 key /\
FLOOKUP(globals(key_startup_state e(List.app xs [evm_start])))evm_key_name=Some(ValWord key) /\
FLOOKUP(globals u)evm_key_name=Some(ValWord key) /\allocated_through(w2n key+128)(globals u).
Proof.
revert e;induction xs as[|a rest IH];intros e Check M A Mark Path.
- destruct(block_key_action_before evm_start after_key_startup e u p(proj1 M)eq_refl Mark Path)as(t & Run & R).
destruct(evm_key_before_block e t u p M A Run R Mark)as(key & B & Al & K & Floor).
exists key;refine(conj B(conj Al(conj _(conj K Floor)))).
unfold key_startup_state;cbn[List.app List.fold_left];rewrite Run;cbn[snd].
destruct evm_startup_checks as(_ & _ & Closed & Safe & _).
rewrite <-(proj2(reached_keeps_key _ _ Closed _ _ _ _ (proj1(mapped_preserved _ _ _ _ Run M)) Safe R));exact K.
- cbn[forallb]in Check;apply andb_true_iff in Check as[H Rest];apply andb_true_iff in H as[No Good].
destruct(block_key_action_before a(key_spine rest)e u p(proj1 M)No Mark Path)as(mid & Run & R).
destruct(IH mid Rest(mapped_preserved _ _ _ _ Run M)(arena_check_sound checkpoint_env checkpoint_env_sound _ Good e mid None M A Run Logic.I)Mark R)
as(key & B & Al & Init & End & Floor).
exists key;refine(conj B(conj Al(conj _(conj End Floor)))).
unfold key_startup_state;cbn[List.app List.fold_left];rewrite Run;exact Init.
Qed.
Theorem block_allocation_evm_key {F}(start u:state 64 F)p:
mapped start ->base_addr start=n2w sourceBase ->allocates_bs p=true ->reached Qz1e.entry_call start p u ->
exists key,sourceBase<=w2n key /\aligned 3 key /\FLOOKUP(globals(installed_evm_key_state start))evm_key_name=Some(ValWord key) /\
FLOOKUP(globals u)evm_key_name=Some(ValWord key) /\allocated_through(w2n key+128)(globals u).
Proof.
intros M Base Mark Path;destruct(reach_first _ _ _ _ Path)as[(<- & <-)|(q & t & Edge & Tail)];[discriminate|].
inversion Edge;subst.
match goal with E:Qz81.entry_call _ _ _ _ _ _|-_=>destruct E as(vs & Args & Look & Fuel)end.
cbn[extra.OPT_MMAP]in Args;injection Args as <-.
unfold lookup_code in Look;rewrite(proj1 M),entry_declaration in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
set(en:=set_locals FEMPTY(dec_clock start));change(reached(Seq first_initializer(key_spine key_startup_actions))en p u)in Tail.
destruct(block_key_action_before first_initializer _ en u p(proj1 M)eq_refl Mark Tail)as(mid & Mem & Rest).
destruct(block_key_spine_install key_startup_actions mid u p ltac:(vm_compute;reflexivity)(mapped_preserved _ _ _ _ Mem M)(first_initializer_arenas en mid M Base Mem)Mark Rest)
as(key & B & Al & Init & K & Floor).
exists key;refine(conj B(conj Al(conj _(conj K Floor)))).
unfold installed_evm_key_state,key_startup_state;fold en;cbn[List.fold_left];rewrite Mem;exact Init.
Qed.
End Qz152a.

Module Qz152b.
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
Import Qz450 Qzd4 Qz1 Qz67 Qz8c Qz4a Qz44f Qz8eb.
Import Qz8f3 Qzc84 Qz625 Qz624 Qz8ec Qz876 Qz32a Qz8e6 Qz32b Qz1c6.
Import Qzc85 Qz1a9.
Definition before_driver_init:=outside_names(map strlit ["execute_block";"process_checked_system_transaction";"process_create_message";"process_general_purpose_requests";"process_message";"process_message_call";"process_transaction";"process_unchecked_system_transaction";"run_frames"]).
Definition invokes_dispatch(p:prog 64):=match p with panLang.Call _ f _=>bool_decide(f=strlit "op_dispatch")|_=>false end.
Example dispatch_after_init_checked:
forallb(cut_entry tail_marker invokes_dispatch before_driver_init)(functions guestAst)=true /\
before_cut tail_marker invokes_dispatch before_driver_init Qz1e.entry_call=true /\
before_cut tail_marker invokes_dispatch before_driver_init frame_dispatch_call=false.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem initialized_dispatch_after_digits input ctxt s0 k s:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start frame_dispatch_call s ->block_after_digits s.
Proof.
intros D start Site;assert(C:code start=guest_table)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct dispatch_after_init_checked as(Closed & Init & Bad).
destruct(reached_cut _ _ _ Closed _ _ _ _ C Init Bad Site)as(q & st & K & Reach & From).
pose proof(reached_selected tail_marker _ _ _ _ C Reach K)as Member;rewrite unique_initialized_tail in Member;destruct Member as[<-|[]].
destruct(initialized_block_after_digits input ctxt s0 k st D Reach)as(bs & ws & B & W & Room).
pose proof(path_code _ _ C _ _ Reach)as Cs.
exists bs,ws;split;[rewrite(proj2(reached_keeps_key _ _ (proj1 block_pointer_after_init) _ st _ s Cs (proj2 block_pointer_after_init) From));exact B|].
split;[rewrite(proj2(reached_keeps_key _ _ workspace_table_checked initialized_attempt_tail st _ s Cs eq_refl From));exact W|exact Room].
Qed.
End Qz152b.

Module Qz152c.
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
Import Qz5 Qz3 Qz1 Qz40 Qz67 Qz18 Qz55 Qz56 Qz42 Qz378 Qz4f Qz2ef Qz50 Qz4a Qz154 Qz384 Qz629 Qz74 Qz150 Qz51.
Import Qz81 Qze1 Qz1c7 Qz600 Qz62f Qz5ff Qz62d Qz5d5 Qz330 Qz1e.
Import Qz631 Qz630 Qz628.
Import Qze3 Qz632 Qz645 Qz646 Qz640 Qz5ad Qz158 Qz189 Qz16b Qz159.
Import Qz647 Qz649 Qz648 Qz54.
Import Qz64a Qz50e Qz607 Qz3ab.
Import Qz5af Qz5ae Qz54b.
Import alignment.
Import Qz64b Qz334.
Import Qz5b9.
Import Qz64d Qz515 Qz5b7.
Import Qz653 Qz652.
Import Qz654 Qz659.
Import Qz65a Qz672 Qz670 Qz66f.
Import Qz673 Qz153 Qz662.
Import Qz674 Qz14e Qz521 Qz151 Qz527 Qz560 Qz585 Qz549 Qz535 Qz581 Qz51e.
Import Qz675 Qz676 Qz691 Qz68f Qz683 Qz68b.
Import Qz692 Qz679 Qz5ba Qz67a Qz693.
Import Qz6a4 Qz184.
Import Qz6a5.
Import Qz1c6 Qz6a6 Qz6a2 Qz6a3.
Import Qz6a7 Qz6a8 Qz6a9 Qz64c.
Import Qz6aa Qz677 Qzd4.
Import Qz8d1 Qz8d2.
Import Qz8d3 Qzfc Qz2e9 Qz88e Qz320 Qz41a Qz63 Qz76.
Import Qz8df Qz8eb Qz8d4 Qz44f Qz2ac.
Import Qz8ec Qzbe7 Qz624.
Import Qz5 Qz3 Qz81 Qze1 Qze0 Qz5bf Qz17c Qz3ad Qz5c0 Qz317 Qz600 Qz5fa Qz5ff Qz382 Qz3b3 Qz1 Qz3ab Qz333 Qz3ac ProtectedGlobal Qz6ac Qz628 Qz318.
Import Qz6ad Qz876 Qz877 Qz32b Qz330 Qz88f Qz8f Qz173 Qz7 Qz55 Qz8c Qz18.
Import Qze3 Qz4ff Qz32a Qz890 Qz8b9 Qz8d0 Qz4a6 Qz4a5 Qz4f9 Qz3b8 Qz1e Qzf7 Qz159 Qz4f Qz31e Qz2db.
Import SourceSemantics.
Import Qz2ac Qz23 Qz453 Qz8d4 Qz6aa Qz6a4 Qz6a6 Qz6a5 Qz184 Qz64a Qz44a Qz1e Qz874.
Import Qz8cb Qz8dd Qz676.
Import Qz8de.
Import Qz450 Qzd4 Qz1 Qz67 Qz8c Qz4a Qz44f Qz8eb.
Import Qz8f3 Qzc84 Qz625 Qz624 Qz8ec Qz876 Qz32a Qz8e6 Qz32b Qz1c6.
Import alignment.
Import Qz152a Qz138e Qz138f Qz138d Qz152b Qz1a9 Qzc84 Qzc85.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.
Definition block_after_evm_key {F}(s:state 64 F):=exists bs key,aligned 3 key /\
FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) /\FLOOKUP(globals s)evm_key_name=Some(ValWord key) /\w2n key+128<=w2n bs.
Theorem state_init_after_evm_key {F}(start s t:state 64 F) ret:
mapped start ->base_addr start=n2w sourceBase ->reached Qz1e.entry_call start(function_body guestFn_state_init)s ->
evaluate(function_body guestFn_state_init,s)=(Some(panSem.Return ret),t) ->
block_after_evm_key t.
Proof.
intros M Base Site Run;set(root:=function_body guestFn_state_init)in *.
destruct(checked_prefix_path _ _ _ _ block_factory_position root s s t ret (reached_root _ _) Run)as(u & last & Path & At & _ & Whole).
pose proof(reached_trans _ _ _ _ _ _ Site At)as Visit.
assert(A:reached Qz1e.entry_call start (allocate_global_bytes(strlit "bs")80) u)by(eapply reached_child;[exact Visit|apply seq_left_run]).
destruct(block_allocation_evm_key start u (allocate_global_bytes(strlit "bs")80) M Base eq_refl A)as(ws & BaseW & AlW & _ & W & bs & H & Low & Hi).
pose proof(path_mapped _ _ _ _ M Visit)as Mu.
destruct(returning_sequence (allocate_global_bytes(strlit "bs")80) block_state_fields u last ret eq_refl Whole)as(mid & Alloc & Init).
destruct(allocate_global_layout u mid _ 80 bs (proj1 Mu) H Hi eq_refl Alloc)as(_ & _ & _ & G).
assert(Bs:FLOOKUP(globals mid)(strlit "bs")=Some(ValWord bs))by(rewrite G,FLOOKUP_UPDATE;reflexivity).
destruct(caller_path_exit_memory _ _ _ _ _ Path _ _ Whole)as(z & All & Keep);change(evaluate(root,s)=(Some(panSem.Return ret),z))in All;rewrite Run in All;injection All as <-.
pose proof(f_equal snd Keep)as Gl;change(globals t=globals last)in Gl.
exists bs,ws;split;[exact AlW|];split;[rewrite Gl,(run_keeps_key _ _ (proj1 block_pointer_after_init) (block_state_fields,mid) (proj1(mapped_preserved _ _ _ _ Alloc Mu)) initialized_block_key_frame _ _ Init);exact Bs|split;[|exact Low]].
rewrite Gl,(run_keeps_key _ _ (proj1(proj2(proj2 evm_startup_checks))) (block_state_fields,mid)(proj1(mapped_preserved _ _ _ _ Alloc Mu)) eq_refl _ _ Init);cbn [snd];rewrite G,FLOOKUP_UPDATE;exact W.
Qed.

Theorem initialized_block_after_evm_key input ctxt s0 k st:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start initialized_attempt_tail st ->block_after_evm_key st.
Proof.
intros D start Site.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
destruct(recover_sole_parent _ _ _ _ _ initialized_tail_parent (proj1 M) Site eq_refl)as(pre & P & Edge).
rewrite initialize_then_tail_shape in Edge;destruct(seq_child_cases _ _ _ _ _ Edge)as[[Bad _]|[_ Returned]].
{ assert(N:initialized_attempt_tail<>Call(Some(None,None))(strlit "state_init")state_setup_args)by(vm_compute;discriminate);congruence. }
destruct(ordinary_call_exit _ _ _ _ _ Returned Logic.I)as(vs & body & ls & sh & v & last & Args & Look & Run & _ & ->).
assert(C:code pre=guest_table)by exact(path_code _ _ (proj1 M) _ _ P).
assert(Fn:FLOOKUP guest_table(strlit "state_init")=Some([(strlit "nodedb",One);(strlit "state_root",One);(strlit "codedb",One)],(function_body guestFn_state_init,One)))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ C Fn Look)as ->.
assert(Tick:clock pre<>0).
{ exact(returned_discard_has_clock _ _ _ _ Returned). }
assert(E:reached Qz1e.entry_call start(function_body guestFn_state_init)(set_locals ls(dec_clock pre))).
{ eapply reached_child;[eapply reached_child;[exact P|rewrite initialize_then_tail_shape;apply seq_left_run]|].
apply called_run with (rt:=sh);exists vs;auto. }
exact(state_init_after_evm_key start _ _ _ M (declaration_base _ _ _ D) E Run).
Qed.

Theorem initialized_dispatch_after_evm_key input ctxt s0 k s:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start frame_dispatch_call s ->block_after_evm_key s.
Proof.
intros D start Site;assert(C:code start=guest_table)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct dispatch_after_init_checked as(Closed & Init & Bad).
destruct(reached_cut _ _ _ Closed _ _ _ _ C Init Bad Site)as(q & st & K & Reach & From).
pose proof(reached_selected tail_marker _ _ _ _ C Reach K)as Member;rewrite unique_initialized_tail in Member;destruct Member as[<-|[]].
destruct(initialized_block_after_evm_key input ctxt s0 k st D Reach)as(bs & ws & Al & B & W & Room).
pose proof(path_code _ _ C _ _ Reach)as Cs.
exists bs,ws;split;[exact Al|];split;[rewrite(proj2(reached_keeps_key _ _ (proj1 block_pointer_after_init) _ st _ s Cs (proj2 block_pointer_after_init) From));exact B|].
split;[rewrite(proj2(reached_keeps_key _ _ (proj1(proj2(proj2 evm_startup_checks))) initialized_attempt_tail st _ s Cs eq_refl From));exact W|exact Room].
Qed.
End Qz152c.

Module Qz152d.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1024 Qz102a Qz3ae Qz332 Qz318 Qz7c1 Qzc54 Qz3ab Qz11ed Qz382 Qz17a.
Import Parameters.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import panSem.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import Qz3 Qz5 Qz1 Qz2c8 Qz2b5 Qz17b Qz2c Qz899 Qz8b0 Qz378 Qz101d Qzde.
Import Qz4a Qzd4 Qz8b1 Qz8b5 Qz1bd Qz1da Qz1a9 Qz1b3 Qz81 Qz54 Qz8b6 Qzd65.
Import Qzd66 Qzddd Qz18 Qz17c ProtectedGlobal Qz159 Qz4f Qze3 Qzdde Qze65 Qz2ee Qz2c2.
Import Qz3c8 Qzc Qz10 Qz8c Qz190 Qz4c6 Qz473 Qze66 Qz4c0 Qz4b7.
Import Qze67 Qze6a Qze68 Qz173 Qz479 Qz31e Qze50 Qzdf7 Qz2ac Qz120 Qzdb Qze1.
Import Qze6b Qze6c Qz477 Qz55 Qze72 Qze73 Qze6f Qze71 Qz4f5 Qze8f Qze8e PlacedSites.
Import Qzfc7 Qzfc8 Qzfc9 Qz4c4 Qzf24 Qz60f Qz68 Qz149 Qz3d2 Qzfd3 RunInvCont Qzfca.
Import Qze89 Qzfcc SiteEm Qzfbe Qzfbd Qzfa9 Qzfaf Qzf98 Qzfbb.
Import Qzfbc Qzfa1 Qzfcf Qzfd4 Qzfd5 Qzfd1 Qz459 Qz458 Qz45c Qze82 Qze78 Qzfd6.
Import Qze79 HandlerFam3 Qzfd7 CoreSites2 Qzfa3 Qzfc3 Qze7a Qze7e Qze7d Qze77 CoreSites3.
Import Qz100d Qz17d Qz9d Qz1a8 Qz100e Qz63 Qz67 Qz2ef Qz100f Qzc14 Qz4f9 Qz1010.
Import Qzfb5 Qzfb4 Qzea Qzfab Qz18e Qzf9f Qzdd Qzf9e Qz1011 Qz1018 Qz1019 Qz101a.
Import Qz101c Qz418 Qz416 Qz414 Qz7 Qzfbf Qz1017 Qz4d Qz1c6 Qz101e Qz97d Qz101f.
Import Qz1020 Qz1021 Qz1022 Qz1023 Qz1029 Qz5ff Qz1114 Qz333 Qz3ad Qz2db Qz1e Qz3ac.
Import Qz319 Qz5be Qz11e9 Qz11df Qz11e0 Qz11e7 Qzdfc Qz3b7 Qz1009 Qz11ea Qzaa9.
Import Qzbcc Qzab2 Qz873 Qz874 Qz708 Qz82 Qzfda Qz1c3 Qz6fe Qzfdb.
Import Qzcef Qzfdd Qzfde Qzbce Qzab1 Qz150 Qz898 Qzcf0 Qz5c0 Qz44f.
Import Qz32a Qz23 Qz31b Qz31f Qz6ad Qzcfc Qz44a Qz45a Qzaac Qz3de Qz41a Qz64a.
Import Qz649 Qz629 Qz627 Qz3b3 Qz5f9 Qz317 Qz5fb Qz381 Qz8e9 Qzd03 Qz5bf.
Import Qzfe0 Qz5d5 Qz5bd Qz61c Qz630 Qz5fa Qz88f Qz5fc Qz316 Qz330.
Import Qz5fd Qz64e Qz389 Qz32b Qz329 Qze97 Qz62d Qz709 Qzaa7 Qz331 Qz600 Qz647.
Import Qzff0 Qzfef Qzff1 Qz16f Qz8f Qz5bb Qz697 Qzcf1 Qzab6 Qzfdc.
Import Qzfee Qzfe1 Qzef Qzd0 Qza1 Qzed Qzf0 Qzf1 Qz4c Qz42 Qzf2 Qz3a0.
Import Qzf3 Qz2c5 Qz4e8 Qz610 Qz2ec Qz3e4 Qze74 Qz88c Qze75 Qze76 Qze7f.
Import Qze80 Qz6b4 Qz456 Qz2df Qze83 Qze84 Qze87 Qze88 Qz2c4 Qzfa6 Qzd7b Qz2b8.
Import Qz304 Qzfa7 Qzfd0 Qzff2 Qzff8 Qzff9 LowCells Qzffa Qzffb Qzffe Qzfff Qzdbc.
Import Qz6f5 Qz1000 Qz1001 Qz1002 Qz4a2 Qz1003 Qz1007 Qz450 Qz4a6.
Import Qz4a5 Qz11eb Qz11ec Qz1004 Qz1006 Qzd75 Qz4a1 Qz1005 Qz11e8 Qz11e2 Qz8c7.
Import Qzcb7 Qzd5d Qzd64 Qzd5e Qz8b7 Qz8f2 Qz10d5 Qz679 Qzbfc Qz1197 Qz8b8 Qz906.
Import Qz1195 Qz1196 Qz8d7 Qz115c Qz116d Qz1136 Qzcca Qz876 Qz6ac Qzccc Qz10aa Qzd51.
Import Qz1191 Qz1194 Qzab5 Qz109b Qz1190 Qz118b Qz117f Qz1182 Qz1180 Qz114a Qz111f Qz1157.
Import Qz114e Qzdd7 Qz8c3 Qzdd9 Qzcdb Qz1099 Qz1181 Qzde2 Qzd60 Qz670 Qzd71 Qz8c5.
Import Qz6aa Qz6a5 Qzc0c Qze30 Qzf34 Qz118f Qzc08 Qz184 Qz662 Qz11e3 Qz957 Qzaff.
Import Qzb00 Qzaea Qze0 Qz628 Qz877 Qz4ff Qz890 Qz8b9 Qz8d0 Qz3b8 Qzf7 Qz453.
Import Qz8d4 Qz6a4 Qz6a6 Qz8cb Qz8dd Qz676 Qz8de Qz8ec Qz8eb Qz8f3 Qz8ea.
Import Qz8e6 Qz7c5 Qz8f4 Qz362 Qz883 Qze6 Qz8f5 Qz8fd Qz8fe Qz8ff Qz908 Qz8f6.
Import Qzae4 Qzae5 Qzb01 Qzae6 Qzb02 Qzb03 Qzb1d Qzb5f Qzb9c Qzb1e Qzb5c Qzb5b.
Import Qz82c Qzb9d Qzba0 Qzc4a Qzc53 Qzc55 Qzc7f Qzc80 Qzc75 Qzc49 Qzc81 Qzc87.
Import Qzc85 Qzc88 Qz624 Qzcab Qzcac Qzc77 Qzc63 Qzc60 Qzfc Qz2e9 Qz4fa Qzcad.
Import Qz1c2 Qzcb0 Qzcaf Qzcb3 Qzcb8 Qzcb9 Qzd1f Qzd20 Qzd21 Qzd22 Qzd23 Qzd45.
Import Qzd43 Qzd41 Qzd46 Qzd57 Qzd58 Qzcc1 Qzcc3 Qzcc2 Qzc0b Qzd59 Qzd5a Qzd4f.
Import Qzd52 Qzc09 Qzd5b Qz5ad Qzc06 Qz663 Qzc07 Qzd5f Qzd6f Qz6a8 Qzdda Qz455.
Import Qz2f2 Qz197 Qzcee Qzd14 Qzd13 Qzddb Qze2e Qz927 Qze2f Qz64 Qz11e4 Qz11e5.
Import Qz11e6 Qzde0.
Import Qz11ff.
Import panProps.
Import finite_map alist.
Import extra.
Import words alignment.
Import Qzff4 Qz11f2 Qz11f5 Qz11f4 Qz1200 Qz1201.
Import Qz1202 Qz11f6 Qz11f1 Qz1204 Qz1207 Qz1205 Qz1208.
Import Qzc74 Qz120b Qz11f7 Qz11f8 Qz11f9 Qz11fa.
Import Qze86 Qz11ef Qz11ee Qz11f0 Qz49e Qz11fb Qz75 Qz76 Qze43 Qz5f7 Qz11f3.
Import Qz87 Qz4e Qz334 Qz335 Qz40 Qz88 Qz11c Qz7b Qz336 Qz337.
Import Qz369 Qz7e Qz2d7 Qz2b0 Qz7c Qz2b1 Qz207 Qz7f Qz365 Qz175 Qzdf.
Import Qz393 Qz35d Qz364 Qz51 Qz65 Qz2 Qz394 Qz50 Qz395 Qz396.
Import Qz1c Qz26 Qz1c5 Qz398 Qz38b Qz30a Qzc3 Qz399 Qz79 Qz39a Qz39c.
Import Qz39b Qz39d Qz39e Qz39f Qz3a1 Qz3a2 Qz3a3 Qz3a4 Qz3a5 Qz35c Qz3a6 Qz3a9.
Import Qz93 Qz3e9 Qz3e8 Qz3ea Qz3eb Qz30f Qz309 Qz3ec Qz443 Qz446 Qz447.
Import Qz448 Qz449 Qz411 Qz440 Qz44e Qz44d Qz44b Qz2f0 Qz2f1 Qz313 Qz2f4 Qz2dc.
Import Qz2e0 Qz45b Qz45f Qz454 Qz1b4 Qz5d7 Qz32d Qz5d8 Qz5f6 Qz460.
Import Qze8b Qz481 Qz3e6 Qzff3 Qze4b Qzff6 Qzff7 Qz11fc Qz11fd Qz895 Qz1008 Qz11fe.
Import Qz466 Qz321 Qz326 Qz327 Qz328 Qz2ea Qze7 Qz3b5 Qz3b6 Qz3b9 Qz3ba.
Import Qz9f Qz3bc Qz4a0 Qz2e8 Qzf5 Qz74 Qz376 Qz385 Qz384 Qz4a7 Qz4a8 Qz8da.
Import Qz8be Qz8db Qz8bc Qz8cc Qz8ae Qz776 Qz2da Qz64f Qz320 Qzd76 Qzdc3.
Import Qz120c Qz1215.
Import Qz1206 Qzafc Qzaf9 Qz1209 Qz120a Qz1210 Qz1214 Qz1213 Qz4 Qz120f Qz120d.
Import Qz625 Qz204 Qz8 Qz38c Qz41b.
Import Qz121b Qz121a.
Import Parameters SourceSemantics.
Import option.
Import Qz1219 Qz1216 Qz1217 Qz1218 Qzc91 Qzc8f Qz2aa Qzc92 Qzc8d Qzc8e Qz171 Qz170.
Import Qz1c7 Qz38f Qz44 Qz43 Qzc8a Qz56 Qz13 Qzc90 Qz0 Qz28 Qz84 Qz12.
Import Qz2ab Qz4b4 Qzc8b Qzc8c Qz39 Qz3a.
Import Qz11c7 Qz96b Qz96c Qz8d4 Qz624 Qz120d Qz6ad Qz625 Qz121a Qz121c.
Import Qz8e8 Qz154 Qz62f Qz631 Qz632 Qz645 Qz646 Qz640 Qz5ae Qz158.
Import Qz189 Qz16b Qz648 Qz50e Qz607 Qz5af Qz54b Qz64b Qz64c Qz5b9 Qz64d Qz515.
Import Qz5b7 Qz653 Qz652 Qz654 Qz659 Qz65a Qz672 Qz66f Qz673.
Import Qz153 Qz674 Qz14e Qz521 Qz151 Qz527 Qz560 Qz585 Qz549 Qz535 Qz581 Qz51e.
Import Qz675 Qz691 Qz68f Qz683 Qz68b Qz692 Qz5ba Qz67a Qz693 Qz677 Qz6a3.
Import Qz6a2 Qz6a7 Qz6a9 Qz8d1 Qz8d2 Qz8d3 Qz88e Qz8df Qz96a.
Import Qz121d Qz121f Qzc85.
Import Qzc84 Qzcc7 Qzcc6 Qz121e.
Import Qz122a Qz1229.
Import Qz1228 Qz31a Qz31c Qz31d Qz49 Qz1226 LinRel Qz1225 Qz1220 Qz1221 Qz1222 LinDom.
Import Qz363 Qzc9 Qz1227.
Import Qz122b Qz1230 Qz124a Qz1249 Qz1210.
Import ZArith.
Import Qz1211 Qz1212 Qz122d Qz122e Qz122f Qz1239 Qz1233 Qz123f Qz1241 Qz123d Qz1232 Qz123b.
Import Qz123e Qz4f2 Qz623 Qzbcd Qz1245 Qz1244 RmdEffect ShaEffect.
Import Qz124b.

Import Qz1260 Qzca8 Qz121a Qz121d Qz121f Qzc85 Qz11f7.
Import Qz419 Qz124c Qz124f Qzbb3 Qzc82 Qz1251 Qz608 Qz1253 Qz1014 Qz1254 Qzfdf.
Import Qz1255 Qz1256 Qz1257 Qz125a Qzc94 Qzca9 Qz125b Qz125c Qzca7 Qz125d Qz125e.
Import Qz125f Qzc93 Qz1238 Qz1236 Qz1237 Qz122c Qz1235 Qzc9b Qz1261.
Import Qz1262 Qz1263 Qz1264 Qz1265 Qz1266 Qz1267 Qz126b Qz126d Qz126e Qz126f.
Import Qz1216 Qz1024 Qz1022 Qz101a Qzc14 Qz1010 Qz101e Qzff8.
Import Qz189 Qz187 Qze94 Qz155 Qz17e Qz16b Qz159 Qz184 Qz16c Qz167 Qz14e Qz153 Qzd4.
Import Qz629 Qz627 Qz2b5 Qz318 Qz17b Qze78.
Import Classical.
Local Abbreviation sys_body:=(function_body guestFn_process_unchecked_system_transaction).

(* Read-only calls of the setter prefix: htab_find_leaf, memeq, htab_first_diff. *)
Import Qz1381 Qz1270.
Import Qz5 Qz18 Qz1010 Qz81 Qz31e Qz1 Qze97 Qzdcb Qzdcd Qzdca Qzd52 Qz4f Qz67 Qz414 Qz9d Qz7 Qz86 Qz16a Qzef Qz4f5 Qz55 Qz1382 Qzdd3 Qz11fb Qz11fd Qz1011 Qz1262 Qz101e Qzc14 Qz137b Qz4a Qz49.
Import alignment.
Import Qz1383 Qz1384 Qzdf2 Qz6aa Qz8c5 Qzd65 Qz6a5 Qz8b7.
Import Qz1385 Qz6ac Qzdf7 Qz1321 Qz41a Qz41b Qz416 Qz378 Qz414 Qz44f Qz4f5.
Import Qz138b Qz1525 Qz1526 Qz8c7 Qz1524 Qzd5d.
Import Qz1529 Qz152c Qz1527 Qz1528 Qz1387 Qz318 Qz17c Qz6ad Qz138e Qzfbb Qz1310 Qz1a9 Qz1386 Qz138f Qz138d Qz450 Qz2ac.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.

(* The key buffer lies inside the owned prefix [88,bs+80) and before every record: it is apart from every runtime layout cell. *)
Lemma key_apart_actual {F}(a:state 64 F) bs pl rows n bo arr tx log builder msg fence first kb:
88<=w2n kb ->w2n kb+128<=w2n bs ->key_apart_cells a bs pl rows n bo arr tx log builder msg fence first kb.
Proof.
intros Lo Ord hp old fresh warm Lay c Cell.
pose proof Lay as(_ & _ & _ & BsTx & TxFence & Fence & Msg & _ & _ & _ & _ & _ & _ & (Items & _) & _).
destruct Cell as[B|[T|[Mm|(r & b & len & In & Seg & W)]]];unfold contained_word in *;try(right;lia).
destruct(Items r In)as(_ & Apart).
assert(Own:message_table_regions bs pl rows n bo arr tx log builder fence first(n2w 88)(w2n bs+80-88)).
{ left;left;unfold withdrawal_block_regions;right;right;right;right;right;split;reflexivity. }
pose proof(Apart _ _ _ _ Own Seg)as Sa;unfold segment_apart in Sa.
change(w2n(n2w 88:word 64))with 88 in Sa;destruct Sa as[Sa|Sa];[right|left];lia.
Qed.
(* First-system TSTORE specialization with no remaining key-buffer premise. *)
End Qz152d.

Module Qz152e.
Import Base.
Import words alignment.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import Qzd65 Qzd4 Qz3 Qz1 Qz18 Qzdf2 Qz128c Qz1293 Qze97 Qzf84 Qz5 Qz670 Qzc08 Qz6a5 Qzf83 Qz159 Qzc06 Qzebc Qz4f.

Open Scope N_scope.

Definition runtime_set_key {F}(s:state 64 F)hp row key:=
supported_set_key(table_address row)(array_order(table_arrays_at row))
(array_capacity(table_arrays_at row))key hp(table_bytes row) \/repeat_read_key s hp row key.

Theorem runtime_set_with_key {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first owner spec row hp key value ret:
let R:=fun st=>runtime_message_tables st bs pl rows n bo arr tx log builder msg fence first in
let owns:=message_table_regions bs pl rows n bo arr tx log builder fence first in
R s ->List.In spec(owner_rows owner) ->
gas_cell s(owner_record owner bs tx msg)(record_offset spec)=Word(table_address row) ->
truncate_row s hp row ->heap_ptr_at s hp ->aligned 3 hp ->w2n hp<=w2n heap_limit ->
runtime_set_key s hp row key ->
mapped s ->has_word s(strlit "t")(table_address row) ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
exists stop target,heap_ptr_at t stop /\w2n hp<=w2n stop<=w2n heap_limit /\
table_address target=table_address row /\table_bytes target=table_bytes row /\truncate_row t stop target /\
R t /\forall b len a,owns b len ->contained_word b len a ->memory t a=memory s a.
Proof.
intros R owns Layout Member Field Linked Ptr Align Limit [Separated|Resident] Map T K V Run.
- exact(runtime_supported_set s t bs pl rows n bo arr tx log builder msg fence first
owner spec row hp key value ret Layout Member Field Linked Ptr Align Limit Separated Map T K V Run).
- destruct(runtime_heap_read_set false s t bs pl rows n bo arr tx log builder msg fence first
owner spec row hp key value ret Layout Member Field Linked Ptr Align Limit Resident Map T K V Run)
as(stop & target & Next & Span & _ & Address & Size & New & Tables & Keep).
exists stop,target;exact(conj Next(conj Span(conj Address(conj Size(conj New(conj Tables Keep)))))).
Qed.
End Qz152e.

Module Qz152f.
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
Import Qz3 Qz1 Qz5 Qz67 Qzc Qz10 Qz157 Qz169 Qz167 Qz18 Qz80 Qz12f Qz14a Qzd4 Qz8c.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz159 Qz154 Qz4a Qz4f Qz50 Qz51 Qz4d Qz8f Qz8c Qz40 Qz5 Qz3 Qz156 Qz152 Qz68 Qz150 Qz1c Qzde Qz86 Qz9d.
Import Qz155 Qz9e Qz169 Qz16b Qz16c.
Import Qz16d.
Import Qz17e Qz183.
Import Qz14e Qz153.
Import Qz184 Qz186.
Import Qz187 Qz188.
Import Qz189.
Import Qz500.
Import Qz501 Qz166 Qz16a Qz158 Qz14b Qz54.
Import Qz509 Qz507 Qz165 Qz15a Qz50d Qz50c Qz164.
Import Parameters.
Import Qz50e Qz515 Qz514 Qz163.
Import Qz151 Qz51c Qz505.
Import Qze96 Qze9d Qze94 Qze95 Qzc06.
Import alignment.
Import Qzc08 Qze9e Qze97 Qze9f Qze96 Qz582 Qzea2 Qzdf2 Qzd65 Qzc0c.
Import Qzd84 Qz52c Qz54d Qz521 Qzea3 Qzea4 Qzea5 Qze94 Qzea7 Qz52d Qz2f5 Qze9a Qzead Qz527.
Import Qzeae Qzeb5 Qzeb2 Qzea8.
Import Qzeb6 Qz158 Qz515.
Import Qzeb7 Qzeb8 Qzebc Qzeb3.
Import Qzebd Qz54b.
Import Qzed5 Qzee5 Qzee1 Qzee4 Qz663 Qz662 Qz66e.
Import Qzee9 Qzec2 Qz670 Qz5ae Qzed4.
Import Qzcd5 Qze99 Qze9c.
Import Qzef9.
Theorem arbitrary_key_set_high {F}(s t:state 64 F)hp r key value ret:
let a:=table_arrays_at r in let tab:=table_address r in let size:=table_bytes r in let cap:=array_capacity a in
truncate_row s hp r ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->
mapped s ->has_word s(strlit "t")tab ->has_word s(strlit "key")key ->
has_word s(strlit "value")value ->evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
forall cell,w2n heap_limit<=w2n cell ->memory t cell=memory s cell.
Proof.
intros a tab size cap (Ready & Shape) Heap Limit M T K V Run cell High.
assert(Apart:table_outside_segment cell 8 tab(array_keys a)(array_nodes a)(array_order a)cap(Qzc08.table_stride r)).
{ apply(proj1(apart_as_segments (fun b n=>b=cell /\n=8)r));[|exact(conj eq_refl eq_refl)].
intros b n c w [-> ->] Seg;right;destruct Ready as(Base & Width & Wide & Contents);pose proof(reusable_table_contents_segments s hp _ _ _ _ Contents Base Wide c w Seg)as(_ & _ & End);lia. }
assert(Own:contained_word cell 8 cell)by(unfold contained_word;lia).
destruct Shape as[Empty|(pos & frontier & live & tag & slots & root & Pos & Row)].
- exact(empty_set_preserves_segment s t hp r _ ret Ready Empty M T V Run cell 8 cell Apart Own).
- destruct Ready as(Low & Width & Wide & Min & Ak & An & Ao & End & Rep).
destruct slots as[|i rest].
+ destruct(linked_ready_from_row s r pos frontier live tag root Row)as(Fresh & rt & l & g & (Routed & Journal) & Bound).
destruct Row as(Lay & Head & Pool & Bal & Nx & _);change(0<w2n frontier<=cap)in Nx.
assert(Room:w2n pos<cap)by(unfold pool_balance in Bal;assert(E:(w2n pos=?0)=false)by(apply N.eqb_neq;lia);rewrite E in Bal;cbn[length]in Bal;lia).
pose proof Lay as((HR & NR & OR) & KL & KN & _);change(w2n(array_order a)+(cap+1)*8<=w2n hp)in End.
refine(public_set_high_cell s t tab hp(array_keys a)(array_nodes a)(array_order a)pos size(Qzc08.table_stride r)cap frontier (Word value)key ret _ (proj1 Nx) ltac:(lia) ltac:(lia) _ Heap _ Limit M T V K Width Run cell High).
* split;[exact Fresh|exists rt,l,g;auto].
* change(1<=array_half a)in Min;unfold cap,array_capacity;lia.
* change(w2n tab+88<=w2n hp);change(w2n tab+88<=w2n(array_nodes a))in HR;change(w2n(array_nodes a)+(cap+1)*32<=w2n(array_order a))in NR;lia.
+ exact(public_recycled_write_frame s t r pos frontier live tag i rest root (Word value) key ret Low An Pos Row M T V K Width Run cell 8 cell Apart Own).
Qed.
End Qz152f.

Module Qz1530.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qz3 Qz16a Qzde Qz5 Qz8f.

Open Scope N_scope.

Theorem returning_storage_key_is_buffer {F}(s t:state 64 F)buf ret:
code s=guest_table ->FLOOKUP(globals s)(strlit "sk_buf")=Some(ValWord buf) ->
w2n buf+52<=dimword 64 ->evaluate(function_body guestFn_sk_make,s)=(Some(panSem.Return ret),t) ->
ret=ValWord buf.
Proof.
intros Code Buf Fit Run.
pose proof(proj1(storage_key_range s t buf ret Code Buf Fit Run))as Names.
change(evaluate(Seq storage_key_copy1(Seq storage_key_copy2 storage_key_return),s)=
(Some(panSem.Return ret),t))in Run.
destruct(seq_return_after _ _ _ _ _ (frame_statement_exit storage_key_copy1 eq_refl)Run)
as(u & First & Tail).
destruct(seq_return_after _ _ _ _ _ (frame_statement_exit storage_key_copy2 eq_refl)Tail)
as(v & Second & End).
unfold storage_key_return in End;rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End.
destruct(FLOOKUP(globals v)(strlit "sk_buf"))as[value|]eqn:Read in End;[|discriminate End].
destruct(_<=?_)in End;[|discriminate End].
injection End as <- <-;change(globals v=globals s)in Names.
rewrite Names,Buf in Read;now injection Read.
Qed.
End Qz1530.

Module Qz1531.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1024 Qz102a Qz3ae Qz332 Qz318 Qz7c1 Qzc54 Qz3ab Qz11ed Qz382 Qz17a.
Import Parameters.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import panSem.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import Qz3 Qz5 Qz1 Qz2c8 Qz2b5 Qz17b Qz2c Qz899 Qz8b0 Qz378 Qz101d Qzde.
Import Qz4a Qzd4 Qz8b1 Qz8b5 Qz1bd Qz1da Qz1a9 Qz1b3 Qz81 Qz54 Qz8b6 Qzd65.
Import Qzd66 Qzddd Qz18 Qz17c ProtectedGlobal Qz159 Qz4f Qze3 Qzdde Qze65 Qz2ee Qz2c2.
Import Qz3c8 Qzc Qz10 Qz8c Qz190 Qz4c6 Qz473 Qze66 Qz4c0 Qz4b7.
Import Qze67 Qze6a Qze68 Qz173 Qz479 Qz31e Qze50 Qzdf7 Qz2ac Qz120 Qzdb Qze1.
Import Qze6b Qze6c Qz477 Qz55 Qze72 Qze73 Qze6f Qze71 Qz4f5 Qze8f Qze8e PlacedSites.
Import Qzfc7 Qzfc8 Qzfc9 Qz4c4 Qzf24 Qz60f Qz68 Qz149 Qz3d2 Qzfd3 RunInvCont Qzfca.
Import Qze89 Qzfcc SiteEm Qzfbe Qzfbd Qzfa9 Qzfaf Qzf98 Qzfbb.
Import Qzfbc Qzfa1 Qzfcf Qzfd4 Qzfd5 Qzfd1 Qz459 Qz458 Qz45c Qze82 Qze78 Qzfd6.
Import Qze79 HandlerFam3 Qzfd7 CoreSites2 Qzfa3 Qzfc3 Qze7a Qze7e Qze7d Qze77 CoreSites3.
Import Qz100d Qz17d Qz9d Qz1a8 Qz100e Qz63 Qz67 Qz2ef Qz100f Qzc14 Qz4f9 Qz1010.
Import Qzfb5 Qzfb4 Qzea Qzfab Qz18e Qzf9f Qzdd Qzf9e Qz1011 Qz1018 Qz1019 Qz101a.
Import Qz101c Qz418 Qz416 Qz414 Qz7 Qzfbf Qz1017 Qz4d Qz1c6 Qz101e Qz97d Qz101f.
Import Qz1020 Qz1021 Qz1022 Qz1023 Qz1029 Qz5ff Qz1114 Qz333 Qz3ad Qz2db Qz1e Qz3ac.
Import Qz319 Qz5be Qz11e9 Qz11df Qz11e0 Qz11e7 Qzdfc Qz3b7 Qz1009 Qz11ea Qzaa9.
Import Qzbcc Qzab2 Qz873 Qz874 Qz708 Qz82 Qzfda Qz1c3 Qz6fe Qzfdb.
Import Qzcef Qzfdd Qzfde Qzbce Qzab1 Qz150 Qz898 Qzcf0 Qz5c0 Qz44f.
Import Qz32a Qz23 Qz31b Qz31f Qz6ad Qzcfc Qz44a Qz45a Qzaac Qz3de Qz41a Qz64a.
Import Qz649 Qz629 Qz627 Qz3b3 Qz5f9 Qz317 Qz5fb Qz381 Qz8e9 Qzd03 Qz5bf.
Import Qzfe0 Qz5d5 Qz5bd Qz61c Qz630 Qz5fa Qz88f Qz5fc Qz316 Qz330.
Import Qz5fd Qz64e Qz389 Qz32b Qz329 Qze97 Qz62d Qz709 Qzaa7 Qz331 Qz600 Qz647.
Import Qzff0 Qzfef Qzff1 Qz16f Qz8f Qz5bb Qz697 Qzcf1 Qzab6 Qzfdc.
Import Qzfee Qzfe1 Qzef Qzd0 Qza1 Qzed Qzf0 Qzf1 Qz4c Qz42 Qzf2 Qz3a0.
Import Qzf3 Qz2c5 Qz4e8 Qz610 Qz2ec Qz3e4 Qze74 Qz88c Qze75 Qze76 Qze7f.
Import Qze80 Qz6b4 Qz456 Qz2df Qze83 Qze84 Qze87 Qze88 Qz2c4 Qzfa6 Qzd7b Qz2b8.
Import Qz304 Qzfa7 Qzfd0 Qzff2 Qzff8 Qzff9 LowCells Qzffa Qzffb Qzffe Qzfff Qzdbc.
Import Qz6f5 Qz1000 Qz1001 Qz1002 Qz4a2 Qz1003 Qz1007 Qz450 Qz4a6.
Import Qz4a5 Qz11eb Qz11ec Qz1004 Qz1006 Qzd75 Qz4a1 Qz1005 Qz11e8 Qz11e2 Qz8c7.
Import Qzcb7 Qzd5d Qzd64 Qzd5e Qz8b7 Qz8f2 Qz10d5 Qz679 Qzbfc Qz1197 Qz8b8 Qz906.
Import Qz1195 Qz1196 Qz8d7 Qz115c Qz116d Qz1136 Qzcca Qz876 Qz6ac Qzccc Qz10aa Qzd51.
Import Qz1191 Qz1194 Qzab5 Qz109b Qz1190 Qz118b Qz117f Qz1182 Qz1180 Qz114a Qz111f Qz1157.
Import Qz114e Qzdd7 Qz8c3 Qzdd9 Qzcdb Qz1099 Qz1181 Qzde2 Qzd60 Qz670 Qzd71 Qz8c5.
Import Qz6aa Qz6a5 Qzc0c Qze30 Qzf34 Qz118f Qzc08 Qz184 Qz662 Qz11e3 Qz957 Qzaff.
Import Qzb00 Qzaea Qze0 Qz628 Qz877 Qz4ff Qz890 Qz8b9 Qz8d0 Qz3b8 Qzf7 Qz453.
Import Qz8d4 Qz6a4 Qz6a6 Qz8cb Qz8dd Qz676 Qz8de Qz8ec Qz8eb Qz8f3 Qz8ea.
Import Qz8e6 Qz7c5 Qz8f4 Qz362 Qz883 Qze6 Qz8f5 Qz8fd Qz8fe Qz8ff Qz908 Qz8f6.
Import Qzae4 Qzae5 Qzb01 Qzae6 Qzb02 Qzb03 Qzb1d Qzb5f Qzb9c Qzb1e Qzb5c Qzb5b.
Import Qz82c Qzb9d Qzba0 Qzc4a Qzc53 Qzc55 Qzc7f Qzc80 Qzc75 Qzc49 Qzc81 Qzc87.
Import Qzc85 Qzc88 Qz624 Qzcab Qzcac Qzc77 Qzc63 Qzc60 Qzfc Qz2e9 Qz4fa Qzcad.
Import Qz1c2 Qzcb0 Qzcaf Qzcb3 Qzcb8 Qzcb9 Qzd1f Qzd20 Qzd21 Qzd22 Qzd23 Qzd45.
Import Qzd43 Qzd41 Qzd46 Qzd57 Qzd58 Qzcc1 Qzcc3 Qzcc2 Qzc0b Qzd59 Qzd5a Qzd4f.
Import Qzd52 Qzc09 Qzd5b Qz5ad Qzc06 Qz663 Qzc07 Qzd5f Qzd6f Qz6a8 Qzdda Qz455.
Import Qz2f2 Qz197 Qzcee Qzd14 Qzd13 Qzddb Qze2e Qz927 Qze2f Qz64 Qz11e4 Qz11e5.
Import Qz11e6 Qzde0.
Import Qz11ff.
Import panProps.
Import finite_map alist.
Import extra.
Import words alignment.
Import Qzff4 Qz11f2 Qz11f5 Qz11f4 Qz1200 Qz1201.
Import Qz1202 Qz11f6 Qz11f1 Qz1204 Qz1207 Qz1205 Qz1208.
Import Qzc74 Qz120b Qz11f7 Qz11f8 Qz11f9 Qz11fa.
Import Qze86 Qz11ef Qz11ee Qz11f0 Qz49e Qz11fb Qz75 Qz76 Qze43 Qz5f7 Qz11f3.
Import Qz87 Qz4e Qz334 Qz335 Qz40 Qz88 Qz11c Qz7b Qz336 Qz337.
Import Qz369 Qz7e Qz2d7 Qz2b0 Qz7c Qz2b1 Qz207 Qz7f Qz365 Qz175 Qzdf.
Import Qz393 Qz35d Qz364 Qz51 Qz65 Qz2 Qz394 Qz50 Qz395 Qz396.
Import Qz1c Qz26 Qz1c5 Qz398 Qz38b Qz30a Qzc3 Qz399 Qz79 Qz39a Qz39c.
Import Qz39b Qz39d Qz39e Qz39f Qz3a1 Qz3a2 Qz3a3 Qz3a4 Qz3a5 Qz35c Qz3a6 Qz3a9.
Import Qz93 Qz3e9 Qz3e8 Qz3ea Qz3eb Qz30f Qz309 Qz3ec Qz443 Qz446 Qz447.
Import Qz448 Qz449 Qz411 Qz440 Qz44e Qz44d Qz44b Qz2f0 Qz2f1 Qz313 Qz2f4 Qz2dc.
Import Qz2e0 Qz45b Qz45f Qz454 Qz1b4 Qz5d7 Qz32d Qz5d8 Qz5f6 Qz460.
Import Qze8b Qz481 Qz3e6 Qzff3 Qze4b Qzff6 Qzff7 Qz11fc Qz11fd Qz895 Qz1008 Qz11fe.
Import Qz466 Qz321 Qz326 Qz327 Qz328 Qz2ea Qze7 Qz3b5 Qz3b6 Qz3b9 Qz3ba.
Import Qz9f Qz3bc Qz4a0 Qz2e8 Qzf5 Qz74 Qz376 Qz385 Qz384 Qz4a7 Qz4a8 Qz8da.
Import Qz8be Qz8db Qz8bc Qz8cc Qz8ae Qz776 Qz2da Qz64f Qz320 Qzd76 Qzdc3.
Import Qz120c Qz1215.
Import Qz1206 Qzafc Qzaf9 Qz1209 Qz120a Qz1210 Qz1214 Qz1213 Qz4 Qz120f Qz120d.
Import Qz625 Qz204 Qz8 Qz38c Qz41b.
Import Qz121b Qz121a.
Import Parameters SourceSemantics.
Import option.
Import Qz1219 Qz1216 Qz1217 Qz1218 Qzc91 Qzc8f Qz2aa Qzc92 Qzc8d Qzc8e Qz171 Qz170.
Import Qz1c7 Qz38f Qz44 Qz43 Qzc8a Qz56 Qz13 Qzc90 Qz0 Qz28 Qz84 Qz12.
Import Qz2ab Qz4b4 Qzc8b Qzc8c Qz39 Qz3a.
Import Qz11c7 Qz96b Qz96c Qz8d4 Qz624 Qz120d Qz6ad Qz625 Qz121a Qz121c.
Import Qz8e8 Qz154 Qz62f Qz631 Qz632 Qz645 Qz646 Qz640 Qz5ae Qz158.
Import Qz189 Qz16b Qz648 Qz50e Qz607 Qz5af Qz54b Qz64b Qz64c Qz5b9 Qz64d Qz515.
Import Qz5b7 Qz653 Qz652 Qz654 Qz659 Qz65a Qz672 Qz66f Qz673.
Import Qz153 Qz674 Qz14e Qz521 Qz151 Qz527 Qz560 Qz585 Qz549 Qz535 Qz581 Qz51e.
Import Qz675 Qz691 Qz68f Qz683 Qz68b Qz692 Qz5ba Qz67a Qz693 Qz677 Qz6a3.
Import Qz6a2 Qz6a7 Qz6a9 Qz8d1 Qz8d2 Qz8d3 Qz88e Qz8df Qz96a.
Import Qz121d Qz121f Qzc85.
Import Qzc84 Qzcc7 Qzcc6 Qz121e.
Import Qz122a Qz1229.
Import Qz1228 Qz31a Qz31c Qz31d Qz49 Qz1226 LinRel Qz1225 Qz1220 Qz1221 Qz1222 LinDom.
Import Qz363 Qzc9 Qz1227.
Import Qz122b Qz1230 Qz124a Qz1249 Qz1210.
Import ZArith.
Import Qz1211 Qz1212 Qz122d Qz122e Qz122f Qz1239 Qz1233 Qz123f Qz1241 Qz123d Qz1232 Qz123b.
Import Qz123e Qz4f2 Qz623 Qzbcd Qz1245 Qz1244 RmdEffect ShaEffect.
Import Qz124b.

Import Qz1260 Qzca8 Qz121a Qz121d Qz121f Qzc85 Qz11f7.
Import Qz419 Qz124c Qz124f Qzbb3 Qzc82 Qz1251 Qz608 Qz1253 Qz1014 Qz1254 Qzfdf.
Import Qz1255 Qz1256 Qz1257 Qz125a Qzc94 Qzca9 Qz125b Qz125c Qzca7 Qz125d Qz125e.
Import Qz125f Qzc93 Qz1238 Qz1236 Qz1237 Qz122c Qz1235 Qzc9b Qz1261.
Import Qz1262 Qz1263 Qz1264 Qz1265 Qz1266 Qz1267 Qz126b Qz126d Qz126e Qz126f.
Import Qz1216 Qz1024 Qz1022 Qz101a Qzc14 Qz1010 Qz101e Qzff8.
Import Qz189 Qz187 Qze94 Qz155 Qz17e Qz16b Qz159 Qz184 Qz16c Qz167 Qz14e Qz153 Qzd4.
Import Qz629 Qz627 Qz2b5 Qz318 Qz17b Qze78.
Import Classical.
Local Abbreviation sys_body:=(function_body guestFn_process_unchecked_system_transaction).

(* Read-only calls of the setter prefix: htab_find_leaf, memeq, htab_first_diff. *)
Import Qz1381 Qz1270.
Import Qz5 Qz18 Qz1010 Qz81 Qz31e Qz1 Qze97 Qzdcb Qzdcd Qzdca Qzd52 Qz4f Qz67 Qz414 Qz9d Qz7 Qz86 Qz16a Qzef Qz4f5 Qz55 Qz1382 Qzdd3 Qz11fb Qz11fd Qz1011 Qz1262 Qz101e Qzc14 Qz137b Qz4a Qz49.
Import alignment.

Import Qz1321 Qz41a Qz41b Qz416 Qz378 Qz414 Qz44f.
Import Qz1386 Qz190 Qz18e Qz1018 Qz1017 Qz8f Qz8c Qz17d Qz9d Qz4f5.
Import Qz1381 Qz1380 Qz6aa Qz1385.
Import Qz138a Qz152d Qz1528 Qz1387 Qz1389 Qzf0c Qz6f5 Qzd65 Qzde Qze77 Qz318 Qz382 Qz1384 Qz1383 Qz5 Qz1388 Qzdf2 Qz8c5 Qz6a5 Qz8b7 Qzdf7 Qz6ac Qzd52.
Open Scope N_scope.
Import Qzf79 Qz152e Qz1343 Qzf20 Qz152f Qzeed Qz1530 Qz1385 Qz8f Qzef6 Qzc08 Qze99 Qzf83 Qzf13 Qz9d Qz137b Qzebc Qz670 Qzd62 Qzf18 Qz54.
Local Opaque guest_table guestAst evaluate.
Lemma iwsk_lookup:FLOOKUP guest_table(strlit "is_warm_storage_key")=Some(params(strlit "is_warm_storage_key"),(function_body guestFn_is_warm_storage_key,One)).
Proof. vm_compute;reflexivity. Qed.
Lemma skc_lookup:FLOOKUP guest_table(strlit "sk_make")=Some([(strlit "addr",One);(strlit "key",One)],(function_body guestFn_sk_make,One)).
Proof. vm_compute;reflexivity. Qed.


Lemma ret_full {F}(s t:state 64 F) k v:evaluate(panLang.Return(Var Local k),s)=(Some(panSem.Return v),t) ->
memory t=memory s /\globals t=globals s /\memaddrs t=memaddrs s /\be t=be s /\code t=code s.
Proof.
intros E;rewrite evaluate_eqn in E;cbn[evaluate_body eval]in E.
destruct(FLOOKUP(locals s)k)as[v0|];[|discriminate E];destruct(_<=?_);[|discriminate E].
injection E as _ <-;repeat split;reflexivity.
Qed.
(* is_warm_storage_key writes only the storage key buffer; with the runtime tables it keeps them. *)
Theorem iwsk_frame {F}(c z:state 64 F) v kaddr:code c=guest_table ->FLOOKUP(globals c)sk_key=Some(ValWord kaddr) ->w2n kaddr+52<=dimword 64 ->
evaluate(function_body guestFn_is_warm_storage_key,c)=(Some(panSem.Return v),z) ->
globals z=globals c /\memaddrs z=memaddrs c /\be z=be c /\code z=guest_table /\
(forall a,w2n a+8<=w2n kaddr \/w2n kaddr+52<=w2n a ->memory z a=memory c a) /\
(forall bs pl rows n bo arr tx log builder msg fence first,kaddr=block_key_address bs ->storage_key_order bs tx ->
runtime_message_tables c bs pl rows n bo arr tx log builder msg fence first ->runtime_message_tables z bs pl rows n bo arr tx log builder msg fence first).
Proof.
intros C Sk Fit E;cbn[function_body guestFn_is_warm_storage_key body]in E.
destruct(returned_bind_state _ _ _ _ _ _ _ _ E)as(vs1 & b1 & ls1 & rt1 & v1 & z1 & u1 & _ & L1 & Run1 & Tail & ->).
unfold lookup_code in L1;rewrite C,skc_lookup in L1;destruct(_ && _)%bool in L1;[injection L1 as <- <- <-|discriminate L1].
set(c1:=set_locals(FEMPTY |++ list.ZIP(map fst[(strlit "addr",One);(strlit "key",One)],vs1))(dec_clock c))in *.
destruct(storage_key_range c1 z1 kaddr v1 C Sk Fit Run1)as(G1 & U1).
destruct(evaluate_invariants _ _ _ _ Run1)as(D1 & _ & B1 & _).
assert(C1:code z1=guest_table)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Run1)C).
destruct(returned_bind_state _ _ _ _ _ _ _ _ Tail)as(vs2 & b2 & ls2 & rt2 & v2 & z2 & u2 & _ & L2 & Run2 & Tail2 & ->).
assert(C1':code(set_var(strlit "k")v1(set_locals(locals c)z1))=guest_table)by exact C1.
rewrite C1' in L2.
pose proof(arithmetic_reader_sound 8(strlit "htab_has")ltac:(vm_compute;reflexivity)vs2 b2 ls2 rt2 L2(set_locals ls2(dec_clock(set_var(strlit "k")v1(set_locals(locals c)z1))))z2 _ C1 Run2)as Data;injection Data as M2 G2.
destruct(evaluate_invariants _ _ _ _ Run2)as(D2 & _ & B2 & _).
destruct(ret_full _ _ _ _ Tail2)as(Mu & Gu & Du & Bu & Cu).
cbn[set_var set_locals memory globals memaddrs be code]in Mu,Gu,Du,Bu,Cu.
unfold leave_local;cbn[set_locals globals memaddrs be code memory].
assert(Mz:forall a,w2n a+8<=w2n kaddr \/w2n kaddr+52<=w2n a ->memory u2 a=memory c a).
{ intros a Out;rewrite Mu,M2;exact(U1 a Out). }
split;[rewrite Gu,G2;exact G1|split;[rewrite Du,D2;exact D1|split;[rewrite Bu,B2;exact B1|split;[rewrite Cu;exact(eq_trans(evaluate_code_invariant _ _ _ _ Run2)C1)|split;[exact Mz|]]]]].
intros bs pl rows n bo arr tx log builder msg fence first -> Order Rc.
pose proof(rt_same c c1 _ _ _ _ _ _ _ _ _ _ _ _ Rc eq_refl eq_refl eq_refl eq_refl)as Rc1.
pose proof(returning_storage_key_keeps_runtime_tables c1 z1 bs pl rows n bo arr tx log builder msg fence first v1 C Sk Order Rc1 Run1)as Rz1.
refine(rt_same z1 _ _ _ _ _ _ _ _ _ _ _ _ _ Rz1 _ _ _ _).
- cbn[set_locals memory];rewrite Mu;exact M2.
- cbn[set_locals globals];rewrite Gu;exact G2.
- cbn[set_locals memaddrs];rewrite Du;exact D2.
- cbn[set_locals be];rewrite Bu;exact B2.
Qed.

Lemma seq_none {F}(s t:state 64 F) a b:evaluate(Seq a b,s)=(None,t) ->exists m,evaluate(a,s)=(None,m) /\evaluate(b,m)=(None,t).
Proof.
intros E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(a,s))as[[r|]m]eqn:Ea;[discriminate E|exists m;auto].
Qed.
Lemma if_none {F}(s t:state 64 F) g a b:evaluate(If g a b,s)=(None,t) ->evaluate(a,s)=(None,t) \/evaluate(b,s)=(None,t).
Proof.
intros E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s g)as[[[w]| |]|];try discriminate E;destruct(negb _);auto.
Qed.
Lemma hset_lookup:FLOOKUP guest_table(strlit "htab_set")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(function_body guestFn_htab_set,One)).
Proof. vm_compute;reflexivity. Qed.
Lemma wsk2_lookup:FLOOKUP guest_table(strlit "warm_storage_key")=Some([(strlit "addr",One);(strlit "key",One)],(function_body guestFn_warm_storage_key,One)).
Proof. vm_compute;reflexivity. Qed.
Example sk_setter_check:call_global_check sk_key(preserves_key sk_key 8)(function_body guestFn_htab_set)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma seq_call_ret {F}(s t:state 64 F) f args q v:evaluate(Seq(panLang.Call(Some(None,None))f args)q,s)=(Some(panSem.Return v),t) ->
exists m,evaluate(panLang.Call(Some(None,None))f args,s)=(None,m) /\evaluate(q,m)=(Some(panSem.Return v),t).
Proof.
intros E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(panLang.Call(Some(None,None))f args,s))as[[r|]m]eqn:Ea.
- injection E as -> _;destruct(ordinary_call_exit _ _ s m _ Ea Logic.I)as(_ & _ & _ & _ & _ & _ & _ & _ & _ & Q & _);discriminate Q.
- exists m;auto.
Qed.
Lemma ret_const {F}(s t:state 64 F) w v:evaluate(panLang.Return(Const w),s)=(Some(panSem.Return v),t) ->
memory t=memory s /\globals t=globals s /\memaddrs t=memaddrs s /\be t=be s /\code t=code s.
Proof.
intros E;rewrite evaluate_eqn in E;cbn[evaluate_body eval]in E.
repeat match type of E with context[if ?c then _ else _]=>destruct c end;try discriminate E.
injection E as _ <-;repeat split;reflexivity.
Qed.
Lemma hset_entry {F}(u:state 64 F) ev kv vs p ls rt:code u=guest_table ->FLOOKUP(globals u)(strlit "ev")=Some(ValWord ev) ->
FLOOKUP(locals u)(strlit "k")=Some(ValWord kv) ->
extra.OPT_MMAP(eval u)[panLang.Load One(Op asm.Add[Var Global(strlit "ev");Const(n2w 176)]);Var Local(strlit "k");Const(n2w 1)]=Some vs ->
lookup_code(code u)(strlit "htab_set")vs=Some(p,(ls,rt)) ->
exists tab,p=function_body guestFn_htab_set /\gas_cell u ev 176=Word tab /\
has_word(set_locals ls(dec_clock u))(strlit "t")tab /\has_word(set_locals ls(dec_clock u))(strlit "key")kv /\
has_word(set_locals ls(dec_clock u))(strlit "value")(n2w 1).
Proof.
intros C Ev Kl Args Lk.
cbn[extra.OPT_MMAP]in Args.
destruct(eval u(panLang.Load One(Op asm.Add[Var Global(strlit "ev");Const(n2w 176)])))as[v0|]eqn:E0;[|discriminate Args].
destruct(ld1 u _ v0 E0)as(ad & A & ->).
cbn[eval extra.OPT_MMAP]in A;rewrite Ev in A;cbn in A;injection A as <-.
cbn[eval extra.OPT_MMAP]in Args;rewrite Kl in Args;cbn in Args;injection Args as <-.
assert(Ad:(ev+(n2w 176+n2w 0))%w=(ev+n2w 176)%w)by(rewrite(proj1 WORD_ADD_0);reflexivity).
rewrite Ad in Lk.
destruct(memory u(ev+n2w 176)%w)as[tw]eqn:Mt.
unfold lookup_code in Lk;rewrite C,hset_lookup in Lk;destruct(_ && _)%bool in Lk;[injection Lk as <- <- _|discriminate Lk].
exists tw;split;[reflexivity|split;[unfold gas_cell;exact Mt|]].
unfold has_word;cbn[set_locals locals list.ZIP list.MAP List.map fst];split;[|split];rewrite FLOOKUP_FUPDATE_LIST;reflexivity.
Qed.
Section Sload.
Context {F:Type}(h:state 64 F)(bs pl rows n bo arr tx log:word 64)(builder:builder_region)(msg fence first ev kb:word 64).
Definition sinv(x:state 64 F):=mapped x /\runtime_message_tables x bs pl rows n bo arr tx log builder msg fence first /\
(FLOOKUP(globals x)(strlit "ev")=Some(ValWord ev) /\FLOOKUP(globals x)sk_key=Some(ValWord(block_key_address bs))) /\child_message_links x ev msg.
Hypotheses(M:mapped h)(Rh:runtime_message_tables h bs pl rows n bo arr tx log builder msg fence first)
(Ev:FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev))(Fr:frame_record ev)(Links:child_message_links h ev msg)
(Kb:FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb))(K88:88<=w2n kb)(KB:w2n kb+128<=w2n bs)
(Sk:FLOOKUP(globals h)sk_key=Some(ValWord(block_key_address bs)))(Order:storage_key_order bs tx).
Definition link_cell(a:word 64):=a=(ev+n2w 168)%w \/a=(ev+n2w 176)%w \/a=(msg+n2w 152)%w \/a=(msg+n2w 160)%w.
Lemma links_keep(x y:state 64 F):child_message_links x ev msg ->(forall a,link_cell a ->memory y a=memory x a) ->child_message_links y ev msg.
Proof.
intros(L1 & L2) K;unfold child_message_links,load_table in *.
rewrite(K(ev+n2w 168)%w ltac:(left;reflexivity)),(K(ev+n2w 176)%w ltac:(right;left;reflexivity)),
(K(msg+n2w 152)%w ltac:(right;right;left;reflexivity)),(K(msg+n2w 160)%w ltac:(right;right;right;reflexivity));split;assumption.
Qed.
(* Every link cell lies at or above tx and is a fixed offset of ev or msg. *)
Lemma link_bounds a:link_cell a ->w2n tx<=w2n a /\(w2n a=w2n ev+168 \/w2n a=w2n ev+176 \/w2n a+8<=w2n ev).
Proof.
pose proof Rh as(hp & _ & _ & _ & Py & _ & Hy & BsTx & TxF & FM & MF & FH & _).
pose proof(frame_record_room ev Fr)as(EvHi & EvLo);change scratchEnd with 2965299200 in EvHi;change scratchStart with 2952790016 in EvLo.
rewrite limit_val in Hy.
intros[->|[->|[->| ->]]];rewrite frame_slot_offset by(first[change(dimword 64)with 18446744073709551616;lia|pose proof(w2n_lt first);lia]);lia.
Qed.
Lemma rfq_of(x:state 64 F):runtime_message_tables x bs pl rows n bo arr tx log builder msg fence first ->
rfq x bs pl rows n bo arr tx log builder msg fence first(tstore_side ev kb).
Proof. intros Rx;exact(key_apart_rfq x _ _ _ _ _ _ _ _ _ _ _ _ ev kb(key_apart_from_tables x _ _ _ _ _ _ _ _ _ _ _ _ _ Rx(key_apart_actual x _ _ _ _ _ _ _ _ _ _ _ _ _ K88 KB))). Qed.
(* A step that keeps globals, the memory domain and every cell outside a write set W preserves sinv when W misses the layout and link cells. *)
Lemma sinv_step(x t:state 64 F)(W:word 64->Prop):sinv x ->code t=guest_table ->globals t=globals x ->memaddrs t=memaddrs x ->be t=be x ->
(forall a,~W a ->memory t a=memory x a) ->(forall a,tstore_side ev kb a ->~W a) ->(forall a,link_cell a ->~W a) ->sinv t.
Proof.
intros(Mx & Rx & Gx & Lx) C G D B Keep Sl Ll.
split;[split;[exact C|rewrite D;exact(proj2 Mx)]|].
split;[exact(rfq_R _ _ _ _ _ _ _ _ _ _ _ _ _ _(rfq_same x t _ _ _ _ _ _ _ _ _ _ _ _ _(rfq_of x Rx)G D B(fun a Sa=>Keep a(Sl a Sa))))|].
split;[rewrite G;exact Gx|exact(links_keep x t Lx(fun a La=>Keep a(Ll a La)))].
Qed.


Lemma ev_off a k:k<=184 ->(tstore_side ev kb a \/link_cell a) ->k<>168 ->k<>176 ->a<>(ev+n2w k)%w.
Proof.
intros K[S|Lc] N1 N2 Q;subst a.
- destruct S as(S & _);pose proof(frame_record_room ev Fr)as(EvHi & EvLo);change scratchStart with 2952790016 in S,EvLo;change scratchEnd with 2965299200 in EvHi.
rewrite frame_slot_offset in S by(change(dimword 64)with 18446744073709551616;lia);lia.
- pose proof(frame_record_room ev Fr)as(EvHi & EvLo);change scratchEnd with 2965299200 in EvHi.
destruct(link_bounds _ Lc)as(_ & B);rewrite frame_slot_offset in B by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
(* Cold-path row facts: the frame's warm tables are truncate-ready, apart from the key buffer kb, and above the storage key. *)
Definition cold(x:state 64 F):=exists fl a b,child_access_rows x fl ev a b /\w2n fl<=w2n heap_limit /\
apart_from(fun c l=>c=kb /\l=32)a /\apart_from(fun c l=>c=kb /\l=32)b /\
w2n(block_key_address bs)+59<=w2n(load_table(memory x)ev 176).
Lemma ev_high k:k<=184 ->w2n heap_limit<=w2n(ev+n2w k)%w.
Proof.
intros K;pose proof(frame_record_room ev Fr)as(EvHi & EvLo);change scratchStart with 2952790016 in EvLo;change scratchEnd with 2965299200 in EvHi.
rewrite limit_val,frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
Lemma cold_step(x t:state 64 F)(W:word 64->Prop):cold x ->memaddrs t=memaddrs x ->be t=be x ->(forall a,~W a ->memory t a=memory x a) ->
(forall a,link_cell a ->~W a) ->(forall a,W a ->w2n heap_limit<=w2n a \/~(w2n a+8<=w2n kb \/w2n kb+32<=w2n a)) ->cold t.
Proof.
intros(fl & a & b & (Pa & Pb & Wa & Wb & Ra & Rb & Ap & Ca & Cb) & Fl & Ka & Kb2 & Kk) D B Keep Lw Ww.
assert(L168:load_table(memory t)ev 168=load_table(memory x)ev 168)by(unfold load_table;f_equal;apply Keep;apply Lw;left;reflexivity).
assert(L176:load_table(memory t)ev 176=load_table(memory x)ev 176)by(unfold load_table;f_equal;apply Keep;apply Lw;right;left;reflexivity).
assert(Tr:forall r,truncate_row x fl r ->apart_from(fun c l=>c=kb /\l=32)r ->truncate_row t fl r).
{ intros r Row Sep;pose proof Row as((Base & Width & Wide & Contents) & _).
apply(truncate_row_segments x t fl r Row D B);intros base len cell Seg Cn;apply Keep;intros Wc.
pose proof(Sep kb 32 base len(conj eq_refl eq_refl)Seg)as Sa.
pose proof(reusable_table_contents_segments x fl _ _ _ _ Contents Base Wide base len Seg)as(_ & _ & End).
unfold contained_word,segment_apart in *;destruct(Ww cell Wc)as[H|H];lia. }
exists fl,a,b;split;[split;[rewrite L168;exact Pa|split;[rewrite L176;exact Pb|split;[exact Wa|split;[exact Wb|split;[exact(Tr a Ra Ka)|split;[exact(Tr b Rb Kb2)|exact(conj Ap(conj Ca Cb))]]]]]]|].
split;[exact Fl|split;[exact Ka|split;[exact Kb2|rewrite L176;exact Kk]]].
Qed.
(* The cold-path call: warm_storage_key inserts the key into the inherited storage warm table and keeps sinv. *)
Theorem wsk_sinv(x z:state 64 F):sinv x ->cold x ->
evaluate(panLang.Call(Some(None,None))(strlit "warm_storage_key")[Var Local(strlit "target");Var Local(strlit "key")],x)=(None,z) ->sinv z.
Proof.
intros(Mx & Rx & Gx & Lx)(fl & a & b & Car & _ & _ & _ & Older) E.
pose proof(proj1 Mx)as C.
pose proof Car as(_ & Pb0 & _ & Wb0 & _);rewrite<-Pb0 in Older.
destruct(ordinary_call_exit _ _ x z None E Logic.I)as(vs & p & ls & rt & v & u & _ & Lk & Run & _ & ->).
unfold lookup_code in Lk;rewrite C,wsk2_lookup in Lk;destruct(_ && _)%bool in Lk;[injection Lk as <- <- <-|discriminate Lk].
set(c:=set_locals(FEMPTY |++ list.ZIP(map fst[(strlit "addr",One);(strlit "key",One)],vs))(dec_clock x))in *.
cbn[function_body guestFn_warm_storage_key body]in Run.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Run)as(vs1 & b1 & ls1 & rt1 & v1 & z1 & u1 & _ & L1 & Run1 & Tail & ->).
assert(Cc:code c=guest_table)by exact C.
unfold lookup_code in L1;lazymatch type of L1 with context[code ?st]=>assert(Cst:code st=guest_table)by exact C;rewrite Cst,skc_lookup in L1 end;destruct(_ && _)%bool in L1;[injection L1 as <- <- <-|discriminate L1].
set(c1:=set_locals(FEMPTY |++ list.ZIP(map fst[(strlit "addr",One);(strlit "key",One)],vs1))(dec_clock c))in *.
assert(Sk1:FLOOKUP(globals c1)sk_key=Some(ValWord(block_key_address bs)))by exact(proj2 Gx).
assert(Fit:w2n(block_key_address bs)+52<=dimword 64)by(destruct Order;pose proof(w2n_lt tx);lia).
pose proof(returning_storage_key_is_buffer c1 z1 _ v1 C Sk1 Fit Run1)as ->.
destruct(storage_key_range c1 z1 _ _ C Sk1 Fit Run1)as(G1 & U1).
destruct(evaluate_invariants _ _ _ _ Run1)as(D1 & _ & B1 & _).
assert(C1:code z1=guest_table)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Run1)C).
pose proof(rt_same x c1 _ _ _ _ _ _ _ _ _ _ _ _ Rx eq_refl eq_refl eq_refl eq_refl)as Rc1.
pose proof(returning_storage_key_keeps_runtime_tables c1 z1 bs pl rows n bo arr tx log builder msg fence first _ C Sk1 Order Rc1 Run1)as Rz1.
destruct(key_buffer_child_rows c1 z1 bs pl rows n bo arr tx log builder msg fence first ev fl a b Rc1(child_access_rows_frame x c1 fl ev a b eq_refl Car)Lx Fr Order D1 B1 U1)as(Car1 & Lz1).
set(x1:=set_var(strlit "k")(ValWord(block_key_address bs))(set_locals(locals c)z1))in Tail.
destruct(seq_call_ret _ _ _ _ _ _ Tail)as(m & Em & Er).
destruct(ordinary_call_exit _ _ x1 m None Em Logic.I)as(vs2 & p2 & ls2 & rt2 & v2 & u2 & A2 & Lk2 & Run2 & _ & ->).
assert(Cx1:code x1=guest_table)by exact C1.
assert(Ev1:FLOOKUP(globals x1)(strlit "ev")=Some(ValWord ev))by(change(FLOOKUP(globals z1)(strlit "ev")=Some(ValWord ev));rewrite G1;exact(proj1 Gx)).
assert(Kl:FLOOKUP(locals x1)(strlit "k")=Some(ValWord(block_key_address bs)))by(unfold x1;lk;reflexivity).
destruct(hset_entry x1 ev(block_key_address bs)vs2 p2 ls2 rt2 Cx1 Ev1 Kl A2 Lk2)as(tab & -> & Slot & T & K & V).
set(e:=set_locals ls2(dec_clock x1))in *.
pose proof Car1 as(_ & Pb1 & _).
assert(Tb:table_address b=tab)by(rewrite Pb1;unfold load_table;change(memory z1)with(memory x1);unfold gas_cell in Slot;rewrite Slot;reflexivity).
assert(Field:gas_cell e(owner_record warm_fields bs tx msg)(record_offset(Build_record_table 160 52 56 4))=Word(table_address b)).
{ unfold gas_cell in *;cbn[owner_record record_offset];rewrite Tb;exact(theword_cell x1 _ _ tab Slot(proj2 Lz1)). }
assert(Re:runtime_message_tables e bs pl rows n bo arr tx log builder msg fence first)
by exact(rt_same z1 e _ _ _ _ _ _ _ _ _ _ _ _ Rz1 eq_refl eq_refl eq_refl eq_refl).
pose proof Re as(hp & old & fresh & warm & Hp & Al & Lim & _ & _ & _ & _ & _ & _ & _ & _ & _ & Wm & Gr & _).
destruct(rollback_warm_members e hp fl ev msg old fresh warm a b _ Wm Gr(child_access_rows_frame z1 e fl ev a b eq_refl Car1)Lz1)as(_ & _ & Tb2).
assert(Key:runtime_set_key e hp b(block_key_address bs)).
{ left;left;left;rewrite Wb0;lia. }
assert(Me:mapped e)by(split;[exact Cx1|change(memaddrs z1=ordinaryDomain);rewrite D1;exact(proj2 Mx)]).
rewrite<-Tb in T.
destruct(runtime_set_with_key e u2 bs pl rows n bo arr tx log builder msg fence first warm_fields(Build_record_table 160 52 56 4)b hp(block_key_address bs)(n2w 1)v2
Re warm160 Field Tb2 Hp Al Lim Key Me T K V Run2)as(stop & target & _ & _ & _ & _ & _ & Ru2 & Keep).
pose proof(arbitrary_key_set_high e u2 hp b _ _ v2 Tb2 Hp Lim Me T K V Run2)as High.
destruct(setter_layout_globals e u2 hp v2 Me Hp Al Lim Run2)as(Keys & _).
pose proof(full_globals_sound sk_key _(preserves_key_sound sk_key 8)_ sk_setter_check e u2 _(proj1 Me)Run2)as Gsk.
destruct(evaluate_invariants _ _ _ _ Run2)as(D2 & _ & B2 & _).
assert(C2:code u2=guest_table)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Run2)Cx1).
destruct(ret_const _ _ _ _ Er)as(Mu & Gu & Du & Bu & Cu).
cbn[set_locals memory globals memaddrs be code]in Mu,Gu,Du,Bu,Cu.
pose proof Re as(hq & oq & fq & wq & Hq & _ & LimH & _ & _ & FM & MF & FH & _).
pose proof(frame_record_room ev Fr)as(EvHi & EvLo).
unfold leave_local;cbn[set_locals].
match goal with |- sinv ?zz=>
assert(Mz:memory zz=memory u1)by reflexivity;assert(Gz:globals zz=globals u1)by reflexivity;
assert(Dz:memaddrs zz=memaddrs u1)by reflexivity;assert(Bz:be zz=be u1)by reflexivity;assert(Cz:code zz=code u1)by reflexivity;
set(zv:=zz)in * end.
split;[split;[rewrite Cz,Cu;exact C2|rewrite Dz,Du,D2;change(memaddrs z1=ordinaryDomain);rewrite D1;exact(proj2 Mx)]|].
split;[exact(rt_same u2 zv _ _ _ _ _ _ _ _ _ _ _ _ Ru2(eq_trans Mz Mu)(eq_trans Gz Gu)(eq_trans Dz Du)(eq_trans Bz Bu))|].
split.
- rewrite Gz,Gu;split.
+ rewrite(Keys(strlit "ev")ltac:(cbn;tauto));exact Ev1.
+ rewrite Gsk;change(FLOOKUP(globals z1)sk_key=Some(ValWord(block_key_address bs)));rewrite G1;exact(proj2 Gx).
- apply(links_keep e zv Lz1);intros a0 La;rewrite Mz,Mu.
destruct La as[-> |[-> |[-> | ->]]].
+ apply High;exact(ev_high 168 ltac:(lia)).
+ apply High;exact(ev_high 176 ltac:(lia)).
+ apply(Keep fence(w2n first-w2n fence));[right;split;reflexivity|unfold contained_word;rewrite limit_val in LimH;rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia].
+ apply(Keep fence(w2n first-w2n fence));[right;split;reflexivity|unfold contained_word;rewrite limit_val in LimH;rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia].
Qed.
Hypothesis Cold:cold h.
Ltac snc E0 Hc Hg:=rewrite E0 in Hc;cbn[calls_here]in Hc;first[(destruct Hc as[Q _];destruct Hg as[Hg|Hg];rewrite Hg in Q;vm_compute in Q;discriminate Q)|destruct Hc].
(* Every reached warm_storage_key / get_storage call in op_sload sees sinv. *)
Theorem sload_calls(y:state 64 F)(q:prog 64) g args:lreach(function_body guestFn_op_sload)h q y ->calls_here q g args ->
g=strlit "warm_storage_key" \/g=strlit "get_storage" ->sinv y.
Proof.
intros L Hc Hg.
pose proof(proj1 M)as C.
assert(S0:sinv h)by(split;[exact M|split;[exact Rh|split;[exact(conj Ev Sk)|exact Links]]]).
pose proof Rh as(hp0 & _ & _ & _ & Py & _ & Hy & BsTx & TxF & FM & MF & FH & _).
assert(Kfit:w2n kb+32<=dimword 64)by(pose proof(w2n_lt tx);lia).
cbn[function_body guestFn_op_sload body]in L.
apply lreach_deccall_inv in L;destruct L as[[E0 _]|(b1 & ls1 & rt1 & v1 & z1 & En1 & Run1 & _ & _ & L)];[snc E0 Hc Hg|].
destruct(pop_call h b1 ls1 rt1 v1 z1 ev C Ev En1 Run1)as(G1 & D1 & B1 & C1 & M1).
set(x1:=set_var(strlit "kv")v1(set_locals(locals h)z1))in L.
assert(S1:sinv x1).
{ refine(sinv_step h x1(fun a=>a=(ev+n2w 16)%w)S0(eq_trans C1 C)G1 D1 B1 _ _ _).
- intros a Na;exact(M1 a Na).
- intros a Sa Q;exact(ev_off a 16 ltac:(lia)(or_introl Sa)ltac:(lia)ltac:(lia)Q).
- intros a La Q;exact(ev_off a 16 ltac:(lia)(or_intror La)ltac:(lia)ltac:(lia)Q). }
assert(Q1:cold x1).
{ refine(cold_step h x1(fun a=>a=(ev+n2w 16)%w)Cold D1 B1(fun a Na=>M1 a Na)_ _).
- intros a La Q;exact(ev_off a 16 ltac:(lia)(or_intror La)ltac:(lia)ltac:(lia)Q).
- intros a ->;left;exact(ev_high 16 ltac:(lia)). }
apply lreach_dec_inv in L;destruct L as[[E0 _]|(v2 & Ev2 & _ & L)];[snc E0 Hc Hg|].
cbn[eval]in Ev2;change(FLOOKUP(globals z1)(strlit "evm_key_buf")=Some v2)in Ev2;rewrite G1,Kb in Ev2;injection Ev2 as <-.
set(x2:=set_var(strlit "key")(ValWord kb)x1)in L.
assert(Q2:cold x2)by(destruct Q1 as(fl & a & b & Car & Rest);exists fl,a,b;exact(conj(child_access_rows_frame x1 x2 fl ev a b eq_refl Car)Rest)).
assert(S2:sinv x2)by(destruct S1 as(Ma & Ra & Ga & La);split;[exact Ma|split;[exact(rt_same x1 x2 _ _ _ _ _ _ _ _ _ _ _ _ Ra eq_refl eq_refl eq_refl eq_refl)|split;[exact Ga|exact La]]]).
apply lreach_seq_inv in L;destruct L as[[E0 _]|[L|(x3 & E3 & L)]];[snc E0 Hc Hg|destruct(call_leaf _ _ _ _ _ L)as(E0 & _);snc E0 Hc Hg|].
destruct(u256_call x2 x3 _ _ kb ltac:(exact(proj1(proj1 S2)))ltac:(unfold x2;lk;reflexivity)Kfit E3)as(G3 & D3 & B3 & C3 & L3 & M3).
assert(S3:sinv x3).
{ refine(sinv_step x2 x3(fun a=>~(w2n a+8<=w2n kb \/w2n kb+32<=w2n a))S2 ltac:(rewrite C3;exact(proj1(proj1 S2)))G3 D3 B3 _ _ _).
- intros a Na;apply M3;destruct(classic(w2n a+8<=w2n kb \/w2n kb+32<=w2n a))as[O|O];[exact O|contradiction].
- intros a(_ & Sa) Q;exact(Q Sa).
- intros a La Q;apply Q;right;destruct(link_bounds _ La)as(T & _);lia. }
assert(Q3:cold x3).
{ refine(cold_step x2 x3(fun a=>~(w2n a+8<=w2n kb \/w2n kb+32<=w2n a))Q2 D3 B3 _ _ _).
- intros a Na;apply M3;destruct(classic(w2n a+8<=w2n kb \/w2n kb+32<=w2n a))as[O|O];[exact O|contradiction].
- intros a La Q;apply Q;right;destruct(link_bounds _ La)as(T & _);lia.
- intros a Wa;right;exact Wa. }
apply lreach_dec_inv in L;destruct L as[[E0 _]|(v4 & _ & _ & L)];[snc E0 Hc Hg|].
set(x4:=set_var(strlit "target")v4 x3)in L.
assert(Q4:cold x4)by(destruct Q3 as(fl & a & b & Car & Rest);exists fl,a,b;exact(conj(child_access_rows_frame x3 x4 fl ev a b eq_refl Car)Rest)).
assert(S4:sinv x4)by(destruct S3 as(Ma & Ra & Ga & La);split;[exact Ma|split;[exact(rt_same x3 x4 _ _ _ _ _ _ _ _ _ _ _ _ Ra eq_refl eq_refl eq_refl eq_refl)|split;[exact Ga|exact La]]]).
apply lreach_deccall_inv in L;destruct L as[[E0 _]|(b5 & ls5 & rt5 & v5 & z5 & En5 & Run5 & _ & _ & L)];[snc E0 Hc Hg|].
assert(C4:code x4=guest_table)by exact(proj1(proj1 S4)).
pose proof(Qz11ff.lookup_body x4 _ _ _ _ _ _ _ _ C4 En5 iwsk_lookup)as ->.
assert(Sk4:FLOOKUP(globals(set_locals ls5(dec_clock x4)))sk_key=Some(ValWord(block_key_address bs))).
{ change(FLOOKUP(globals x4)sk_key=Some(ValWord(block_key_address bs)));destruct S4 as(_ & _ & Ga & _);exact(proj2 Ga). }
destruct(iwsk_frame(set_locals ls5(dec_clock x4))z5 v5(block_key_address bs)C4 Sk4 ltac:(destruct Order;pose proof(w2n_lt tx);lia)Run5)as(G5 & D5 & B5 & C5 & M5 & R5f).
set(x5:=set_var(strlit "warm")v5(set_locals(locals x4)z5))in L.
assert(S5:sinv x5).
{ destruct S4 as(Ma & Ra & Ga & La).
split;[split;[exact C5|change(memaddrs z5=ordinaryDomain);rewrite D5;exact(proj2 Ma)]|].
split;[exact(rt_same z5 x5 _ _ _ _ _ _ _ _ _ _ _ _(R5f bs pl rows n bo arr tx log builder msg fence first eq_refl Order
(rt_same x4(set_locals ls5(dec_clock x4))_ _ _ _ _ _ _ _ _ _ _ _ Ra eq_refl eq_refl eq_refl eq_refl))eq_refl eq_refl eq_refl eq_refl)|].
split;[change(FLOOKUP(globals z5)(strlit "ev")=Some(ValWord ev) /\FLOOKUP(globals z5)sk_key=Some(ValWord(block_key_address bs)));rewrite G5;exact Ga|].
apply(links_keep x4 x5 La);intros a Lc;change(memory z5 a=memory x4 a);apply M5;right.
destruct(link_bounds _ Lc)as(T & _);destruct Order;lia. }
assert(Q5:cold x5).
{ destruct S4 as(Ma & Ra & Ga & La);destruct Q4 as(fl & a & b & Car & Fl & Ka & Kb2 & Kk).
destruct(key_buffer_child_rows(set_locals ls5(dec_clock x4))z5 bs pl rows n bo arr tx log builder msg fence first ev fl a b
(rt_same x4(set_locals ls5(dec_clock x4))_ _ _ _ _ _ _ _ _ _ _ _ Ra eq_refl eq_refl eq_refl eq_refl)
(child_access_rows_frame x4(set_locals ls5(dec_clock x4))fl ev a b eq_refl Car)La Fr Order D5 B5 M5)as(Car5 & _).
assert(L176:load_table(memory z5)ev 176=load_table(memory x4)ev 176).
{ unfold load_table;f_equal;apply M5;right;destruct(link_bounds(ev+n2w 176)%w ltac:(right;left;reflexivity))as(T & _);destruct Order;lia. }
exists fl,a,b;split;[exact(child_access_rows_frame z5 x5 fl ev a b eq_refl Car5)|].
split;[exact Fl|split;[exact Ka|split;[exact Kb2|change(w2n(block_key_address bs)+59<=w2n(load_table(memory z5)ev 176));rewrite L176;exact Kk]]]. }
apply lreach_seq_inv in L;destruct L as[[E0 _]|[L|(x6 & E6 & L)]];[snc E0 Hc Hg| |].
{ apply lreach_if_inv in L;destruct L as[[E0 _]|(w & _ & L)];[snc E0 Hc Hg|];destruct(negb _).
- destruct(call_leaf _ _ _ _ _ L)as(E0 & _);snc E0 Hc Hg.
- apply lreach_seq_inv in L;destruct L as[[E0 _]|[L|(x7 & E7 & L)]];[snc E0 Hc Hg|destruct(call_leaf _ _ _ _ _ L)as(E0 & _);snc E0 Hc Hg|].
destruct(charge_call x5 x7 _ ev ltac:(exact(proj1(proj1 S5)))ltac:(destruct S5 as(_ & _ & Ga & _);exact(proj1 Ga))E7)as(G7 & D7 & B7 & C7 & _ & M7).
destruct(call_leaf _ _ _ _ _ L)as(_ & ->).
refine(sinv_step x5 x7(fun a=>a=(ev+n2w 64)%w \/a=(ev+n2w 184)%w)S5 ltac:(rewrite C7;exact(proj1(proj1 S5)))G7 D7 B7 _ _ _).
+ intros a Na;apply M7;intro Q;apply Na;auto.
+ intros a Sa[Q|Q];[exact(ev_off a 64 ltac:(lia)(or_introl Sa)ltac:(lia)ltac:(lia)Q)|exact(ev_off a 184 ltac:(lia)(or_introl Sa)ltac:(lia)ltac:(lia)Q)].
+ intros a La[Q|Q];[exact(ev_off a 64 ltac:(lia)(or_intror La)ltac:(lia)ltac:(lia)Q)|exact(ev_off a 184 ltac:(lia)(or_intror La)ltac:(lia)ltac:(lia)Q)]. }
assert(S6:sinv x6).
{ destruct(if_none _ _ _ _ _ E6)as[E|E].
- destruct(charge_call x5 x6 _ ev ltac:(exact(proj1(proj1 S5)))ltac:(destruct S5 as(_ & _ & Ga & _);exact(proj1 Ga))E)as(G6 & D6 & B6 & C6 & _ & M6).
refine(sinv_step x5 x6(fun a=>a=(ev+n2w 64)%w \/a=(ev+n2w 184)%w)S5 ltac:(rewrite C6;exact(proj1(proj1 S5)))G6 D6 B6 _ _ _).
+ intros a Na;apply M6;intro Q;apply Na;auto.
+ intros a Sa[Q|Q];[exact(ev_off a 64 ltac:(lia)(or_introl Sa)ltac:(lia)ltac:(lia)Q)|exact(ev_off a 184 ltac:(lia)(or_introl Sa)ltac:(lia)ltac:(lia)Q)].
+ intros a La[Q|Q];[exact(ev_off a 64 ltac:(lia)(or_intror La)ltac:(lia)ltac:(lia)Q)|exact(ev_off a 184 ltac:(lia)(or_intror La)ltac:(lia)ltac:(lia)Q)].
- destruct(seq_none _ _ _ _ E)as(m & Em & Ew).
destruct(charge_call x5 m _ ev ltac:(exact(proj1(proj1 S5)))ltac:(destruct S5 as(_ & _ & Ga & _);exact(proj1 Ga))Em)as(Gm & Dm & Bm & Cm & _ & Mm).
assert(Qm:cold m).
{ refine(cold_step x5 m(fun a=>a=(ev+n2w 64)%w \/a=(ev+n2w 184)%w)Q5 Dm Bm _ _ _).
- intros a Na;apply Mm;intro Q;apply Na;auto.
- intros a La[Q|Q];[exact(ev_off a 64 ltac:(lia)(or_intror La)ltac:(lia)ltac:(lia)Q)|exact(ev_off a 184 ltac:(lia)(or_intror La)ltac:(lia)ltac:(lia)Q)].
- intros a[-> | ->];left;[exact(ev_high 64 ltac:(lia))|exact(ev_high 184 ltac:(lia))]. }
apply(wsk_sinv m x6);[|exact Qm|exact Ew].
refine(sinv_step x5 m(fun a=>a=(ev+n2w 64)%w \/a=(ev+n2w 184)%w)S5 ltac:(rewrite Cm;exact(proj1(proj1 S5)))Gm Dm Bm _ _ _).
+ intros a Na;apply Mm;intro Q;apply Na;auto.
+ intros a Sa[Q|Q];[exact(ev_off a 64 ltac:(lia)(or_introl Sa)ltac:(lia)ltac:(lia)Q)|exact(ev_off a 184 ltac:(lia)(or_introl Sa)ltac:(lia)ltac:(lia)Q)].
+ intros a La[Q|Q];[exact(ev_off a 64 ltac:(lia)(or_intror La)ltac:(lia)ltac:(lia)Q)|exact(ev_off a 184 ltac:(lia)(or_intror La)ltac:(lia)ltac:(lia)Q)]. }
apply lreach_deccall_inv in L;destruct L as[[E0 ->]|(b8 & ls8 & rt8 & v8 & z8 & _ & _ & _ & _ & L)];[exact S6|].
exfalso;destruct Hg as[->| ->];refine(ncall_reach _ _ _ _ _ _ _ L Hc);vm_compute;reflexivity.
Qed.
(* Callee entry readiness: warm_ready at warm_storage_key, row_ready at get_storage. *)


End Sload.
End Qz1531.

Module Qz1532.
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
Import Qz1466 Qzf13 Qzed5 Qz11b0 Qz11aa Qz66e Qzebd Qz11a1.
Import Qz1467 Qz11ab Qzeed Qz11a9 Qz64c Qz2ac.
Import Qz10bf Qze98.
Import Qz1469 Qz1468 Qz146a.
Import Qz64 Qz1c6 Qz146c.
Import Qz146e Qz146d.

Import Qz146f.
Import Qz1470 Qz138f Qz138e Qz138d Qzc54 Qz2db Qz2f2 Qz318 Qz7c1 Qz3ab Qz1e.
Import Qz1522 Qz1523.
Import Qz1524 Qzf79 Qzd54 Qz17c Qz6ad.
Definition storage_directory_regions tx outer prior b n:=
(b=tx /\n=72) \/instance_segments outer b n \/exists r,List.In r prior /\instance_segments r b n.
Theorem transaction_storage_directory_frame {F}(s t:state 64 F)tx hp top log key outer prior:
transaction_storage_directory s tx hp log key outer prior ->w2n tx+72<=w2n hp ->
heap_ptr_at t top ->aligned 3 top ->w2n hp<=w2n top<=w2n heap_limit ->
(forall k,List.In k [strlit "ts";strlit "journal";strlit "journal_cap"] ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->
memaddrs t=memaddrs s ->be t=be s ->
(forall b n a,storage_directory_regions tx outer prior b n ->contained_word b n a ->memory t a=memory s a) ->
transaction_storage_directory t tx top log key outer prior.
Proof.
intros(Ts & (Slot & Tab) & Base & Align & H & Fit & J & Cap & Dir & Owned)Tx Pt A Range G Dom Byte Keep.
destruct Dir as(Row & L & Old & Pair).
assert(Word:forall b n x,instance_segments outer b n ->contained_word b n x ->memory t x=memory s x)by(intros;apply(Keep b n);[right;left;assumption|assumption]).
assert(New:storage_directory t top log key outer prior).
{ refine(conj(raise_row_bound t hp top outer(truncate_row_segments s t hp outer Row Dom Byte Word)(proj1 Range))(conj L(conj _ Pair))).
intros r I;destruct(Old r I)as(Q & Tail);split;[|exact Tail].
apply(raise_row_bound t hp top r);[|lia];apply(truncate_row_segments s t hp r Q Dom Byte);intros b n x Seg Cell.
apply(Keep b n x);[right;right;exists r;auto|exact Cell]. }
assert(Field:leaf_table_slot t tx 32(table_address outer)).
{ split;[rewrite Dom;exact Slot|unfold gas_cell in *;rewrite(Keep tx 72);[exact Tab|left;auto|unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia]]. }
refine(conj _(conj Field(conj _(conj A(conj Pt(conj(proj2 Range)(conj _(conj _(conj New(owned_terminal_segments s t hp outer _ _ Row Dom Word Owned))))))))));try lia;
rewrite G by(cbn;tauto);assumption.
Qed.
Theorem setter_frames_storage_directory {F}(s t:state 64 F)tx hp log key outer prior target addr value rv:
transaction_storage_directory s tx hp log key outer prior ->88<=w2n tx ->w2n tx+72<=w2n hp ->
reusable_instance_ready s hp target ->apart_from(storage_directory_regions tx outer prior)target ->
mapped s ->has_word s(strlit "t")(table_address target) ->has_word s(strlit "key")addr ->has_word s(strlit "value")value ->
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return rv),t) ->
exists top,w2n hp<=w2n top /\transaction_storage_directory t tx top log key outer prior.
Proof.
intros Dir Base Tx Target Apart M T K V Run;pose proof Dir as(_ & _ & _ & Align & H & Fit & _ & _ & (R & _ & Rows & _) & _).
destruct(setter_layout_globals s t hp rv M H Align Fit Run)as(Names & top & Pt & Al & Size).
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _);exists top;split;[lia|].
apply(transaction_storage_directory_frame s t tx hp top log key outer prior Dir Tx Pt Al Size);[|exact D|exact B|].
- intros k [<-|[<-|[<-|[]]]];[apply Names;cbn;tauto| |];destruct journal_globals_fixed as[(Js & Jt)(Cs & Ct)];
[exact(run_keeps_key _ _ Jt (function_body guestFn_htab_set,s)(proj1 M)eq_refl _ _ Run)|exact(run_keeps_key _ _ Ct (function_body guestFn_htab_set,s)(proj1 M)eq_refl _ _ Run)].
- intros b n x Seg Cell;apply(separated_row_set_word s t hp target addr value rv x Target H Fit M T K V Run).
exists b,n;assert(Sz:88<=w2n b /\24<=n /\w2n b+n<=w2n hp).
{ destruct Seg as[(-> & ->)|[O|(r & I & S)]];[lia| |].
- destruct(proj1 R)as(L & W & Wide & Rep);exact(reusable_table_contents_segments s hp _ _ _ _ Rep L Wide b n O).
- destruct(proj1(proj1(Rows r I)))as(L & W & Wide & Rep);exact(reusable_table_contents_segments s hp _ _ _ _ Rep L Wide b n S). }
destruct Sz as(L & N & End);exact(conj L(conj N(conj End(conj(proj1(apart_as_segments _ _)Apart b n Seg)Cell)))).
Qed.
End Qz1532.

Module Qz1533.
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
Import Qz3 Qz1 Qz150 Qz378 Qzd52 Qzdca Qzdcb Qze0 Qz81 Qz54 Qz5 Qz4d.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Definition delete_fields:list(N*exp 64):=[(0,Var Local(strlit "t"));(8,Var Local(strlit "kc"));(16,Const(n2w 1));(24,RField 1(Var Local(strlit "old")))].
Definition publish_delete:prog 64:=Seq(Assign Global(strlit "journal_n")(Op asm.Add[Var Global(strlit "journal_n");Const(n2w 1)]))
(Seq(Call(Some(None,None))(strlit "htab_del")[Var Local(strlit "t");Var Local(strlit "key")])(panLang.Return(Const(n2w 0)))).
Definition delete_record:=Dec(strlit "r")One journal_slot_exp(journal_store_list delete_fields publish_delete).
Theorem deleted_record_before_publish {F} root(start s t:state 64 F)log n table copy x y ret:
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_n")=Some(ValWord n) ->
w2n n<journal_capacity ->w2n log+journal_bytes<=dimword 64 ->
FLOOKUP(locals s)(strlit "t")=Some(Val table) ->FLOOKUP(locals s)(strlit "kc")=Some(Val copy) ->
FLOOKUP(locals s)(strlit "old")=Some(panSem.RStruct[Val x;Val y]) ->
reached root start delete_record s ->evaluate(delete_record,s)=(Some(panSem.Return ret),t) ->
exists z fin,reached root start publish_delete z /\evaluate(publish_delete,z)=(Some(panSem.Return ret),fin) /\
state_frame t=state_frame fin /\clock t=clock fin /\globals z=globals s /\memaddrs z=memaddrs s /\be z=be s /\
locals z=locals s |+(strlit "r",ValWord(journal_slot log n)) /\
writes_within(fun a=>w2n log<=w2n a<w2n log+journal_bytes)(memory s)(memory z).
Proof.
intros J N Room Fit T K O At Run;pose proof(journal_slot_eval s log n J N)as Addr.
destruct(returning_declaration _ _ _ _ _ _ _ _ _ At Run)as(slot & last & Read & Shape & In & Ev);rewrite Addr in Read;injection Read as <-.
destruct(returned_decl _ _ _ _ _ _ _ Run)as(w & fin & E & Body & ->);rewrite Addr in E;injection E as <-;rewrite Ev in Body;injection Body as <-.
set(en:=set_var(strlit "r")(ValWord(journal_slot log n))s)in *.
destruct(journal_slot_range log n Room Fit)as(Pos & End).
assert(Sizes:forall off e,List.In(off,e)delete_fields ->off+8<=32)by(intros off e [Q|[Q|[Q|[Q|[]]]]];injection Q as <- <-;lia).
assert(Types:forall(u:state 64 F) off e,locals u=locals en ->List.In(off,e)delete_fields ->exists v,eval u e=Some(Val v)).
{ intros u off e L [Q|[Q|[Q|[Q|[]]]]];injection Q as <- <-;cbn [eval];try rewrite L;unfold en;cbn [set_var set_locals locals];rewrite ?FLOOKUP_UPDATE;first[exists table;exact T|exists copy;exact K|exists(Word(n2w 1));reflexivity|rewrite O;exists y;reflexivity]. }
destruct(returning_journal_stores root start en last delete_fields publish_delete (journal_slot log n) ret Sizes ltac:(lia)
ltac:(apply bind_same) Types In Ev)as(z & Next & Final & L & G & D & B & W).
exists z,last;split;[exact Next|split;[exact Final|split;[reflexivity|split;[reflexivity|split;[exact G|split;[exact D|split;[exact B|split;[exact L|]]]]]]]].
intros a Away;apply(W a);unfold journal_record_cells;intro Inside;apply Away;lia.
Qed.
End Qz1533.

Module Qz1534.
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
Import Qz18 Qz8c Qz184 Qz158 Qz680 Qze1 Qz4d Qz67 Qz4a Qz55 Qz4f5 Qz82 Qz3 Qz5 Qz67e Qz150 Qz1 Qzd4.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz81 Qz1e Qze3 Qz69f Qz5f3 Qz479 Qz54 Qz42 Qz8f Qz8b8.
Import Qzd73 Qz679 Qzf0 Qzdc9 Qze0 Qz890 Qz173 Qz1c6 Qz4d Qz3b8.
Import Qz677 Qzd52 Qz378 Qz4a Qz4f Qz51.
Import Qzdca Qz1533 Qzdcb.
Definition journal_payload {F}(s:state 64 F)slot table copy flag old:=
gas_cell s slot 0=table /\gas_cell s slot 8=copy /\gas_cell s slot 16=flag /\gas_cell s slot 24=old.
Definition record_fields(deleting:bool):=if deleting then delete_fields else journal_fields.
Definition record_flag(deleting:bool)(oldFlag:word_lab 64):=if deleting then Word(n2w 1) else oldFlag.
Lemma journal_append_payload {F} root(start s t:state 64 F)(deleting:bool)tail slot table copy flag old ret:
w2n slot+32<=dimword 64 ->has_word s(strlit "r")slot ->
FLOOKUP(locals s)(strlit "t")=Some(Val table) ->FLOOKUP(locals s)(strlit "kc")=Some(Val copy) ->
FLOOKUP(locals s)(strlit "old")=Some(panSem.RStruct[Val flag;Val old]) ->
reached root start(journal_store_list (record_fields deleting) tail)s ->evaluate(journal_store_list (record_fields deleting) tail,s)=(Some(panSem.Return ret),t) ->
exists z,reached root start tail z /\evaluate(tail,z)=(Some(panSem.Return ret),t) /\globals z=globals s /\journal_payload z slot table copy (record_flag deleting flag) old /\
writes_within(journal_record_cells slot)(memory s)(memory z).
Proof.
intros Room R T K O At Run.
set(fe:=if deleting then Const(n2w 1):exp 64 else RField 0(Var Local(strlit "old"))).
assert(Fields:record_fields deleting=[(0,Var Local(strlit "t"));(8,Var Local(strlit "kc"));(16,fe);(24,RField 1(Var Local(strlit "old")))])by(destruct deleting;reflexivity).
assert(Fe:forall st:state 64 F,locals st=locals s ->eval st fe=Some(Val(record_flag deleting flag))).
{ intros st L;unfold fe;destruct deleting;cbn[record_flag eval];[reflexivity|rewrite L,O;reflexivity]. }
rewrite Fields in At,Run;cbn[journal_store_list fold_right]in Run,At.
let step:=ltac:(fun st off exp val Run At =>
let u:=fresh "next" in let Write:=fresh "Write" in let Tail:=fresh "Tail" in
destruct(returning_sequence (Store(journal_address off)exp) _ st t ret eq_refl Run)as(u & Write & Tail);
let Next:=fresh "Visit" in pose proof(reached_child _ _ _ _ _ _ At(seq_right_run _ _ _ _ Write))as Next;
let A:=fresh "Address" in assert(A:eval st(journal_address off)=Some(ValWord(slot+n2w off)%w))by
(apply journal_address_eval;unfold has_word in *;repeat match goal with Eq:locals ?q=locals ?p |- context[locals ?q]=>rewrite Eq end;exact R);
let V:=fresh "Value" in assert(V:eval st exp=Some(Val val))by(cbn[eval];repeat match goal with Eq:locals ?q=locals ?p |- context[locals ?q]=>rewrite Eq end;first[exact T|exact K|rewrite O;reflexivity|apply Fe;repeat match goal with Eq:locals ?q=locals ?p |- context[locals ?q]=>rewrite Eq end;reflexivity]);
let Hit:=fresh "Hit" in let Miss:=fresh "Miss" in destruct(stored_scalar _ _ _ _ _ _ A V Write)as(_ & Hit & Miss);
let Global:=fresh "G" in pose proof(proj2(store_keeps_bindings _ _ _ _ Write))as Global;let Eq:=fresh "Loc" in pose proof(proj1(store_keeps_bindings _ _ _ _ Write))as Eq;clear Run At Write A V)
in repeat lazymatch goal with Run:evaluate(Seq(Store(journal_address ?off)?e)?q,?st)=_, At:reached ?root ?start (Seq(Store(journal_address ?off)?e)?q)?st |- _ =>
lazymatch off with 0=>step st off e table Run At|8=>step st off e copy Run At|16=>step st off e (record_flag deleting flag) Run At|24=>step st off e old Run At end end.
lazymatch goal with At:reached root start tail ?z, Ev:evaluate(tail,?z)=_ |- _=>exists z;refine(conj At(conj Ev(conj _ (conj _ _))))end.
all:try solve[congruence].
all:try solve[unfold journal_payload,gas_cell;repeat split;repeat first[assumption|match goal with H:forall a,a<>?written ->memory ?v a=memory ?u a |- memory ?v ?addr=_ =>
rewrite H by(intro E;apply(f_equal (@w2n 64))in E;rewrite !frame_slot_offset in E by lia;lia) end]].
all:intros a Outside;unfold journal_record_cells in Outside;
repeat first[reflexivity|match goal with H:forall a,a<>?written ->memory ?v a=memory ?u a |- memory ?v ?addr=_ =>
rewrite H by(intros ->;apply Outside;rewrite frame_slot_offset by lia;lia) end].
Qed.


Definition journal_append_record deleting tail:=Dec(strlit "r")One journal_slot_exp(journal_store_list(record_fields deleting)tail).
Theorem published_journal_payload {F} root(start s t:state 64 F)deleting tail log n table copy flag old ret:
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_n")=Some(ValWord n) ->
w2n n<journal_capacity ->w2n log+journal_bytes<=dimword 64 ->
FLOOKUP(locals s)(strlit "t")=Some(Val table) ->FLOOKUP(locals s)(strlit "kc")=Some(Val copy) ->
FLOOKUP(locals s)(strlit "old")=Some(panSem.RStruct[Val flag;Val old]) ->
reached root start(journal_append_record deleting tail)s ->evaluate(journal_append_record deleting tail,s)=(Some(panSem.Return ret),t) ->
exists z fin,reached root start tail z /\evaluate(tail,z)=(Some(panSem.Return ret),fin) /\state_frame t=state_frame fin /\
globals z=globals s /\journal_payload z(journal_slot log n)table copy(record_flag deleting flag)old /\
forall i off,w2n i<w2n n ->off+8<=32 ->gas_cell z(journal_slot log i)off=gas_cell s(journal_slot log i)off.
Proof.
intros J N Room Fit T K O At Run;pose proof(journal_slot_eval s log n J N)as Addr.
unfold journal_append_record in At,Run.
destruct(returning_declaration _ _ _ _ _ _ _ _ _ At Run)as(slot & last & Read & Sh & In & Ev);rewrite Addr in Read;injection Read as <-.
destruct(returned_decl _ _ _ _ _ _ _ Run)as(w & fin & E & Body & ->);rewrite Addr in E;injection E as <-;rewrite Ev in Body;injection Body as <-.
set(en:=set_var(strlit "r")(ValWord(journal_slot log n))s)in *.
destruct(journal_slot_range log n Room Fit)as(Pos & End).
destruct(journal_append_payload root start en last deleting tail (journal_slot log n)table copy flag old ret ltac:(lia)
ltac:(apply bind_same) ltac:(unfold en;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact T)
ltac:(unfold en;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact K)
ltac:(unfold en;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact O)In Ev)
as(z & Next & Final & Names & Payload & Away).
exists z,last;refine(conj Next(conj Final(conj eq_refl(conj Names(conj Payload _))))).
intros i off Earlier Size;destruct(journal_slot_range log i ltac:(lia)Fit)as(I & Ei).
unfold gas_cell;apply Away;unfold journal_record_cells;rewrite frame_slot_offset by lia;lia.
Qed.
End Qz1534.

Module Qz1535.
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
Import Qz18 Qz8c Qz184 Qz158 Qz680 Qze1 Qz4d Qz67 Qz4a Qz55 Qz4f5 Qz82 Qz3 Qz5 Qz67e Qz150 Qz1 Qzd4.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz81 Qz1e Qze3 Qz69f Qz5f3 Qz479 Qz54 Qz42 Qz8f Qz8b8.
Import Qzd73 Qz679 Qzf0 Qzdc9 Qze0 Qz890 Qz173 Qz1c6 Qz4d Qz3b8.
Import Qz677 Qzd52 Qz378 Qz4a Qz4f Qz51.
Import Qzdca Qz1533 Qzdcb.
Import Qz1534 Qzc08 Qz1466 Qzc09 Qzc0c.
Definition retained_journal_pointers {F}(s:state 64 F)log count outer prior:=
forall i,w2n i<count ->gas_cell s(journal_slot log i)0=Word(table_address outer) ->
gas_cell s(journal_slot log i)16<>Word(n2w 0) ->
exists ptr,gas_cell s(journal_slot log i)24=Word ptr /\registered_storage_table prior ptr.


Lemma retained_journal_rebase {F}(s:state 64 F)log count outer prior row sources:
retained_journal_pointers s log count outer prior ->table_address row=table_address outer ->
(forall ptr,registered_storage_table prior ptr ->registered_storage_table sources ptr) ->
retained_journal_pointers s log count row sources.
Proof.
intros Old Id Grow i In T Flag;rewrite Id in T;destruct(Old i In T Flag)as(ptr & V & Own);exists ptr;auto.
Qed.
Theorem append_retains_storage_pointers {F} root(start s t:state 64 F)deleting tail log n table copy flag old ret outer prior:
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_n")=Some(ValWord n) ->
w2n n<journal_capacity ->w2n log+journal_bytes<=dimword 64 ->
FLOOKUP(locals s)(strlit "t")=Some(Val table) ->FLOOKUP(locals s)(strlit "kc")=Some(Val copy) ->
FLOOKUP(locals s)(strlit "old")=Some(panSem.RStruct[Val flag;Val old]) ->
retained_journal_pointers s log(w2n n)outer prior ->
(table=Word(table_address outer) ->record_flag deleting flag<>Word(n2w 0) ->exists ptr,old=Word ptr /\registered_storage_table prior ptr) ->
reached root start(journal_append_record deleting tail)s ->evaluate(journal_append_record deleting tail,s)=(Some(panSem.Return ret),t) ->
exists z fin,reached root start tail z /\evaluate(tail,z)=(Some(panSem.Return ret),fin) /\state_frame t=state_frame fin /\
retained_journal_pointers z log(w2n n+1)outer prior.
Proof.
intros J N Room Fit T K O Past New At Run.
destruct(published_journal_payload root start s t deleting tail log n table copy flag old ret J N Room Fit T K O At Run)
as(z & fin & Next & Eval & Exit & _ & (Target & _ & Present & Value) & Keep).
exists z,fin;refine(conj Next(conj Eval(conj Exit _))).
intros i Below Tab Has;destruct(N.lt_ge_cases(w2n i)(w2n n))as[L|H].
- rewrite(Keep i 0 L ltac:(lia))in Tab;rewrite(Keep i 16 L ltac:(lia))in Has;rewrite(Keep i 24 L ltac:(lia)).
exact(Past i L Tab Has).
- assert(Eq:i=n)by(apply w2n_11;lia);subst i.
destruct(New ltac:(congruence)ltac:(congruence))as(ptr & V & Own);exists ptr;split;[congruence|exact Own].
Qed.
Import Qz682 Qz68b Qz67e Qz11ab Qzebc.
Theorem journal_lookup_registered_value {F}(en z:state 64 F)hp outer prior tab addr oldflag oldvalue deleting:
code en=guest_table ->has_word en(strlit "t")tab ->has_word en(strlit "key")addr ->
truncate_row en hp outer ->owned_terminal_table en(table_address outer)(n2w(table_bytes outer)*n2w 8)%w(registered_storage_table prior) ->
evaluate(function_body guestFn_htab_get,en)=(Some(panSem.Return(panSem.RStruct[ValWord oldflag;ValWord oldvalue])),z) ->
(deleting=true ->oldflag<>n2w 0) ->
Word tab=Word(table_address outer) ->record_flag deleting(Word oldflag)<>Word(n2w 0) ->
exists ptr,Word oldvalue=Word ptr /\registered_storage_table prior ptr.
Proof.
intros C T K Row Owned Get Guard Id Nonzero;injection Id as ->.
destruct(lookup_return_value en z _ Get)as[Missing|(u & x & _ & _ & Found)].
- injection Missing as F0 V0;subst oldflag;destruct deleting;[exfalso;exact(Guard eq_refl eq_refl)|exfalso;exact(Nonzero eq_refl)].
- injection Found as F1 V1;subst oldflag;exists oldvalue;split;[reflexivity|].
exact(outer_hit_owned en z (table_address outer)addr oldvalue _ C T K(linked_outer_values en hp outer _ _ eq_refl Row Owned)Get).
Qed.
End Qz1535.

Module Qz1536.
Import Base Classical.
Import words.
Import lemmas.
Import string.
Import finite_map.
Import extra.
Import mlstring.
Import panLang.
Import panSem.

Import Ast.
Import Qzd4 Qz8c Qz1 Qz5 Qz3 Qz81 Qzdcb Qzdca Qz1535 Qz1466 Qzc08.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Definition undo_field off:exp 64:=panLang.Load One(Op asm.Add[Var Local(strlit "r");Const(n2w off)]).
Definition undo_guard:=Cmp asm.NotEqual(undo_field 16)(Const(n2w 0)).
Definition undo_args:=[Var Local(strlit "t");Var Local(strlit "key");undo_field 24].
Definition undo_set:=Call(Some(None,None))(strlit "htab_set")undo_args.


Lemma undo_field_read {F}(s:state 64 F)r off x:
has_word s(strlit "r")r ->eval s(undo_field off)=Some x ->x=Val(gas_cell s r off).
Proof.
intros R E;cbn[undo_field eval extra.OPT_MMAP]in E;rewrite R in E.
change(mem_load One(r+(n2w off+n2w 0))%w(memaddrs s)(memory s)(structs s)=Some x)in E.
rewrite(proj1 WORD_ADD_0)in E;cbn[mem_load mem_load_f]in E;destruct(classical_dec _)in E;[now injection E|discriminate E].
Qed.
Theorem undo_set_registered_operand {F}(s:state 64 F)log count i outer prior test bd ls rt:
code s=guest_table ->w2n i<count ->retained_journal_pointers s log count outer prior ->
has_word s(strlit "r")(journal_slot log i) ->has_word s(strlit "t")(table_address outer) ->
gas_cell s(journal_slot log i)0=Word(table_address outer) ->
eval s undo_guard=Some(ValWord test) ->test<>n2w 0 ->
Qz81.entry_call s(strlit "htab_set")undo_args bd ls rt ->
let en:=set_locals ls(dec_clock s) in bd=function_body guestFn_htab_set /\has_word en(strlit "t")(table_address outer) /\
exists ptr,has_word en(strlit "value")ptr /\registered_storage_table prior ptr.
Proof.
intros C Below Hist R T Target Guard Live (vs & Args & Lookup & Clock).
assert(Flag:gas_cell s(journal_slot log i)16<>Word(n2w 0)).
{ intro Zero;change(eval s(Cmp asm.NotEqual(undo_field 16)(Const(n2w 0)))=Some(ValWord test))in Guard.
cbn[eval]in Guard;fold (eval s(undo_field 16))in Guard.
destruct(eval s(undo_field 16))as[x|]eqn:E in Guard;[|discriminate Guard].
rewrite(undo_field_read s _ _ x R E),Zero in Guard;injection Guard as <-;apply Live;reflexivity. }
destruct(Hist i Below Target Flag)as(ptr & Old & Own).
unfold undo_args in Args;cbn[extra.OPT_MMAP]in Args.
change(eval s(Var Local(strlit "t")))with(FLOOKUP(locals s)(strlit "t"))in Args;rewrite T in Args.
destruct(eval s(Var Local(strlit "key")))as[k|]eqn:K in Args;destruct(eval s(undo_field 24))as[v|]eqn:E in Args;try discriminate Args.
rewrite(undo_field_read s _ _ v R E),Old in Args;injection Args as <-.
assert(D:FLOOKUP guest_table(strlit "htab_set")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(function_body guestFn_htab_set,One)))by(vm_compute;reflexivity).
unfold lookup_code in Lookup;rewrite C,D in Lookup;destruct(_ && _)%bool in Lookup;[injection Lookup as <- <- <-|discriminate Lookup].
split;[reflexivity|split;[reflexivity|exists ptr;split;[reflexivity|exact Own]]].
Qed.
End Qz1536.

Module Qz1537.
Import Base Classical.
Import words.
Import lemmas.
Import string.
Import finite_map.
Import extra.
Import mlstring.
Import panLang.
Import panSem.

Import Ast.
Import Qzd4 Qz8c Qz1 Qz5 Qz3 Qz81 Qzdcb Qzdca Qz1535 Qz1466 Qzc08.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qz1536 Qz1ba Qz40 Qz1c Qz54.
Definition undo_delete:=Call(Some(None,None))(strlit "htab_del")[Var Local(strlit "t");Var Local(strlit "key")]:prog 64.
Definition undo_dispatch:=If undo_guard undo_set undo_delete.
Definition undo_key:=Dec(strlit "key") One(undo_field 8)undo_dispatch.
Definition undo_table:=Dec(strlit "t") One(panLang.Load One(Var Local(strlit "r")))undo_key.
Definition undo_record:=Dec(strlit "r") One journal_slot_exp undo_table.
Lemma undo_iteration_shape:journal_body=Seq(Assign Global journal_key(Op asm.Sub[Var Global journal_key;Const(n2w 1)]))undo_record.
Proof. reflexivity. Qed.
Theorem selected_restore_record {F}(s t:state 64 F)log n:
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)journal_key=Some(ValWord n) ->
0<w2n n ->evaluate(journal_body,s)=(None,t) ->
let i:=(n-n2w 1)%w in let slot:=journal_slot log i in
exists en fin,w2n i+1=w2n n /\has_word en(strlit "r")slot /\
FLOOKUP(locals en)(strlit "t")=Some(Val(gas_cell s slot 0)) /\FLOOKUP(locals en)(strlit "key")=Some(Val(gas_cell s slot 8)) /\
memory en=memory s /\code en=code s /\state_frame en=state_frame(set_global journal_key(ValWord i)s) /\globals en=globals s |+(journal_key,ValWord i) /\
reached journal_body s undo_dispatch en /\evaluate(undo_dispatch,en)=(None,fin) /\state_frame t=state_frame fin.
Proof.
intros J N Pos Run;cbn zeta;rewrite undo_iteration_shape in Run.
destruct(seq_done _ _ _ _ Run)as(mid & Dec & Tail).
assert(Sub:eval s(Op asm.Sub[Var Global journal_key;Const(n2w 1)])=Some(ValWord(n-n2w 1)%w))
by(cbn[eval extra.OPT_MMAP];rewrite N;reflexivity).
pose proof Dec as Step;rewrite evaluate_eqn in Dec;cbn[evaluate_body]in Dec;rewrite Sub in Dec;destruct(is_valid_value _ _ _ _)in Dec;[injection Dec as <-|discriminate Dec].
set(i:=(n-n2w 1)%w)in *;set(u:=set_global journal_key(ValWord i)s)in *.
assert(Ju:FLOOKUP(globals u)(strlit "journal")=Some(ValWord log))by(unfold u,journal_key;cbn[set_global set_globals globals];rewrite FLOOKUP_UPDATE;exact J).
assert(Nu:FLOOKUP(globals u)(strlit "journal_n")=Some(ValWord i))by(unfold u,journal_key;cbn[set_global set_globals globals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(normal_decl _ _ _ _ _ _ Tail)as(r & after & Er & Tr & ->);rewrite(journal_slot_eval u log i Ju Nu)in Er;injection Er as <-.
set(slot:=journal_slot log i)in *;set(a:=set_var(strlit "r")(ValWord slot)u)in *.
destruct(normal_decl _ _ _ _ _ _ Tr)as(tab & endtab & Et & Tt & ->).
assert(R:has_word a(strlit "r")slot)by(unfold a,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
pose proof Et as LoadTable;cbn[eval]in Et;rewrite R in Et;change(mem_load One slot(memaddrs a)(memory a)(structs a)=Some tab)in Et.
cbn[mem_load mem_load_f]in Et;destruct(classical_dec _)in Et;[injection Et as <-|discriminate Et].
set(b:=set_var(strlit "t")(Val(memory a slot))a)in *.
destruct(normal_decl _ _ _ _ _ _ Tt)as(key & fin & Ek & Tk & ->).
assert(Rb:has_word b(strlit "r")slot)by(unfold b,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact R).
rewrite(undo_field_read b slot 8 key Rb Ek)in Tk.
exists (set_var(strlit "key")(Val(gas_cell b slot 8))b),fin.
split;[unfold i;rewrite word_sub_w2n by(apply WORD_LS;change(1<=w2n n);lia);change(w2n n-1+1=w2n n);lia|].
unfold has_word;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE.
split;[exact Rb|split;[unfold b;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;unfold gas_cell;rewrite(proj1 WORD_ADD_0);reflexivity|]].
split;[reflexivity|split;[reflexivity|split;[reflexivity|split;[reflexivity|split;[reflexivity|split;[|exact(conj Tk eq_refl)]]]]]].
rewrite undo_iteration_shape;eapply reached_child;[eapply reached_child;[eapply reached_child;[eapply reached_child;[apply reached_root|apply seq_right_run;exact Step]|apply dec_run;[exact(journal_slot_eval u log i Ju Nu)|reflexivity]]|apply dec_run;[exact LoadTable|reflexivity]]|].
apply dec_run;[rewrite <-(undo_field_read b slot 8 key Rb Ek);exact Ek|reflexivity].
Qed.
End Qz1537.

Module Qz1538.
Import Base Classical.
Import words.
Import lemmas.
Import string.
Import finite_map.
Import extra.
Import mlstring.
Import panLang.
Import panSem.

Import Ast.
Import Qzd4 Qz8c Qz1 Qz5 Qz3 Qz81 Qzdcb Qzdca Qz1535 Qz1466 Qzc08.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qz1537 Qz1536 Qz1ba Qz54 Qz8f Qz890.
Theorem restore_outer_iteration {F}(s t:state 64 F)log n outer prior key:
code s=guest_table ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)journal_key=Some(ValWord n) ->
0<w2n n ->retained_journal_pointers s log(w2n n)outer prior ->
let slot:=journal_slot log(n-n2w 1)%w in
gas_cell s slot 0=Word(table_address outer) ->gas_cell s slot 8=Word key ->
evaluate(journal_body,s)=(None,t) ->
exists en fin rv,has_word en(strlit "t")(table_address outer) /\has_word en(strlit "key")key /\state_frame en=state_frame(set_global journal_key(ValWord(n-n2w 1)%w)s) /\state_frame t=state_frame fin /\
((reached journal_body s(function_body guestFn_htab_del)en /\evaluate(function_body guestFn_htab_del,en)=(Some(panSem.Return rv),fin)) \/
(reached journal_body s(function_body guestFn_htab_set)en /\evaluate(function_body guestFn_htab_set,en)=(Some(panSem.Return rv),fin) /\
exists ptr,gas_cell s slot 24=Word ptr /\has_word en(strlit "value")ptr /\registered_storage_table prior ptr)).
Proof.
intros C J N Pos Past slot Tab Key Run.
destruct(selected_restore_record s t log n J N Pos Run)as(st & last & Below & R & T & K & Mem & Code & Initial & G & At & Choice & Exit).
fold slot in R,T,K;rewrite Tab in T;rewrite Key in K.
rewrite evaluate_eqn in Choice;cbn[undo_dispatch evaluate_body]in Choice;destruct(eval st undo_guard)as[[[test]| |]|]eqn:Guard in Choice;try discriminate Choice.
pose proof(branch_run undo_guard undo_set undo_delete st test Guard)as Branch.
destruct(negb(bool_decide(test=n2w 0)))eqn:Flag in Branch,Choice.
- destruct(ordinary_call_exit _ _ _ _ _ Choice Logic.I)as(vs & body & ls & rt & rv & fin & Args & Look & Ev & _ & ->).
assert(Enter:Qz81.entry_call st(strlit "htab_set")undo_args body ls rt)by(exists vs;exact(conj Args(conj Look(returned_discard_has_clock _ _ _ _ Choice)))).
assert(Site:reached journal_body s body(set_locals ls(dec_clock st)))by(eapply reached_child;[eapply reached_child;[exact At|exact Branch]|eapply called_run;exact Enter]).
assert(History:retained_journal_pointers st log(w2n n)outer prior)by(unfold retained_journal_pointers,gas_cell;rewrite Mem;exact Past).
assert(Tgt:gas_cell st slot 0=Word(table_address outer))by(unfold gas_cell;rewrite Mem;exact Tab).
apply Bool.negb_true_iff in Flag;assert(Live:test<>n2w 0)by(intro Eq;apply(proj2(bool_decide_spec _))in Eq;congruence).
destruct(undo_set_registered_operand st log(w2n n)(n-n2w 1)%w outer prior test body ls rt ltac:(congruence)ltac:(lia)History R T Tgt Guard Live Enter)as(-> & Targ & ptr & V & Own).
unfold undo_args in Args;cbn[extra.OPT_MMAP]in Args;change(eval st(Var Local(strlit "t")))with(FLOOKUP(locals st)(strlit "t"))in Args;
change(eval st(Var Local(strlit "key")))with(FLOOKUP(locals st)(strlit "key"))in Args;rewrite T,K in Args.
destruct(eval st(undo_field 24))as[v|]eqn:Loaded in Args;[|discriminate Args];rewrite(undo_field_read st slot 24 v R Loaded)in Args;injection Args as <-.
assert(D:FLOOKUP guest_table(strlit "htab_set")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(function_body guestFn_htab_set,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite Code,C,D in Look;destruct(_ && _)%bool in Look;[injection Look as <- <-|discriminate Look].
lazymatch type of Ev with evaluate(_,?en)=_=>exists en,fin,rv end;refine(conj Targ(conj _ (conj Initial(conj Exit(or_intror(conj Site(conj Ev(ex_intro _ ptr(conj _ (conj V Own))))))))));[reflexivity|].
change(Some(Val(gas_cell st slot 24))=Some(ValWord ptr))in V;unfold gas_cell in V;rewrite Mem in V;now injection V.
- destruct(ordinary_call_exit _ _ _ _ _ Choice Logic.I)as(vs & body & ls & rt & rv & fin & Args & Look & Ev & _ & ->).
assert(Enter:Qz81.entry_call st(strlit "htab_del")[Var Local(strlit "t");Var Local(strlit "key")]body ls rt)by(exists vs;exact(conj Args(conj Look(returned_discard_has_clock _ _ _ _ Choice)))).
assert(Site:reached journal_body s body(set_locals ls(dec_clock st)))by(eapply reached_child;[eapply reached_child;[exact At|exact Branch]|eapply called_run;exact Enter]).
cbn[extra.OPT_MMAP eval]in Args;rewrite T,K in Args;injection Args as <-.
assert(D:FLOOKUP guest_table(strlit "htab_del")=Some([(strlit "t",One);(strlit "key",One)],(function_body guestFn_htab_del,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite Code,C,D in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Ev with evaluate(_,?en)=_=>exists en,fin,rv end;refine(conj _ (conj _ (conj Initial(conj Exit(or_introl(conj Site Ev))))));reflexivity.
Qed.
End Qz1538.

Module Qz1539.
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
Import Qz1466 Qzf13 Qzed5 Qz11b0 Qz11aa Qz66e Qzebd Qz11a1.
Import Qz1467 Qz11ab Qzeed Qz11a9 Qz64c Qz3ab Qz2ac.
Import Qz1378.
Theorem journal_linked_table_result {F}(s t:state 64 F)hp log outer key value ret:
let a:=table_arrays_at outer in
truncate_row s hp outer ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->w2n log+journal_bytes<=dimword 64 ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) ->
apart_from(fun b n=>b=log /\n=journal_bytes)outer ->
(root_known_empty s(table_address outer) \/resident_table_query(table_address outer)hp(array_keys a)(array_nodes a)(array_order a)(array_capacity a)(table_stride outer)key(table_bytes outer)) ->
mapped s ->has_word s(strlit "t")(table_address outer) ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->
evaluate(function_body guestFn_jset,s)=(Some(panSem.Return ret),t) ->
exists top row,heap_ptr_at t top /\aligned 3 top /\w2n hp<=w2n top<=w2n heap_limit /\table_address row=table_address outer /\
table_bytes row=table_bytes outer /\truncate_row t top row.
Proof.
intros a Row H Fit Bound J Cap Away Query M T K V Run.
destruct(returning_jset_writer _ s s t hp log _ key _ ret M H Fit Bound J Cap T K V(reached_root _ _)Run)
as(en & fin & rv & next & n & At & SetRun & Frame & _ & Te & Ke & Ve & A & Grow & _ & Names & Dom & Byte & Mem).
assert(Old:forall b len x,instance_segments outer b len ->contained_word b len x ->memory en x=memory s x).
{ intros b len x Seg Cell;pose proof(row_segments_below s hp outer b len Row Seg);pose proof(Away log journal_bytes b len(conj eq_refl eq_refl)Seg).
apply Mem;unfold contained_word in Cell;unfold segment_apart in *;lia. }
assert(P:heap_ptr_at en next)by(unfold heap_ptr_at;rewrite Names,!FLOOKUP_UPDATE;reflexivity).
assert(Me:mapped en)by exact(path_mapped _ _ _ _ M At).
assert(Q:root_known_empty en(table_address outer) \/resident_table_query(table_address outer)next(array_keys a)(array_nodes a)(array_order a)(array_capacity a)(table_stride outer)key(table_bytes outer)).
{ destruct Query as[Empty|Query].
- left;unfold root_known_empty,gas_cell in *;rewrite(Old(table_address outer)88);[exact Empty|left;auto|].
pose proof(row_segments_below s hp outer (table_address outer)88 Row(or_introl(conj eq_refl eq_refl)));unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
- right;destruct Query as(Allocated & Fit' & Disjoint);split;[intros x I;destruct(Allocated x I);split;[lia|assumption]|split;[lia|exact Disjoint]]. }
assert(R:truncate_row en next outer)by exact(raise_row_bound en hp next outer(truncate_row_segments s en hp outer Row Dom Byte Old)(proj1 Grow)).
destruct(setter_keeps_frontier (w2n next)en fin _ Me ltac:(exists next;split;[exact P|lia])SetRun Logic.I)as(top & Pt & More & Limit).
destruct(setter_keeps_heap_alignment en fin _ Me ltac:(exists next;exact(conj P A))SetRun Logic.I)as(q & Pq & Aq).
rewrite Pt in Pq;injection Pq as <-.
assert(After:exists r,table_address r=table_address outer /\table_bytes r=table_bytes outer /\truncate_row fin top r).
{ destruct Q as[Z|Res].
- exists outer;split;[reflexivity|split;[reflexivity|]];apply(raise_row_bound fin next top outer);[exact(proj2(empty_linked_set en fin next outer(Word value)rv(proj1 R)Z Me Te Ve SetRun))|lia].
- destruct(resident_query_truncate_result en fin next outer key value rv R P A(proj2 Grow)Res Me Te Ke Ve SetRun)as[Same|(ns & ord & ht & Ht & _ & Moved)].
+ exists outer;exact(conj eq_refl(conj eq_refl(raise_row_bound fin next top outer Same More))).
+ unfold heap_ptr_at in Ht,Pt;rewrite Pt in Ht;injection Ht as <-.
exists(relocated_row outer next ns ord);exact(conj eq_refl(conj eq_refl Moved)). }
destruct After as(r & Id & Width & Done);exists top,r;split;[change(heap_ptr_at(state_frame t)top);rewrite Frame;exact Pt|].
refine(conj Aq(conj _(conj Id(conj Width(truncate_row_frame fin t top r Frame Done)))));lia.
Qed.
End Qz1539.

Module Qz153a.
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
Import Qz1466 Qzf13 Qzed5 Qz11b0 Qz11aa Qz66e Qzebd Qz11a1.
Import Qz1467 Qz11ab Qzeed Qz11a9 Qz64c Qz3ab Qz2ac.
Import Qz10bf Qze98.
Import Qz146a Qz1539.
Theorem journal_updates_storage_registry {F}(s t:state 64 F)hp log outer inner pre post key value ret:
let bits:=(n2w(table_bytes outer)*n2w 8)%w in
truncate_row s hp outer ->truncate_row s hp inner ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->w2n log+journal_bytes<=dimword 64 ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) ->
apart_from(fun b n=>b=log /\n=journal_bytes)outer ->apart_from(fun b n=>b=log /\n=journal_bytes)inner ->
apart_from(instance_segments outer)inner ->mapped s ->has_word s(strlit "t")(table_address inner) ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->
(root_known_empty s(table_address inner) \/resident_table_query(table_address inner)hp(array_keys(table_arrays_at inner))(array_nodes(table_arrays_at inner))(array_order(table_arrays_at inner))(array_capacity(table_arrays_at inner))(table_stride inner)key(table_bytes inner)) ->
owned_terminal_table s(table_address outer)bits(registered_storage_table(List.app pre(inner::post))) ->evaluate(function_body guestFn_jset,s)=(Some(panSem.Return ret),t) ->
exists top updated,heap_ptr_at t top /\aligned 3 top /\w2n hp<=w2n top<=w2n heap_limit /\truncate_row t top outer /\
table_address updated=table_address inner /\table_bytes updated=table_bytes inner /\truncate_row t top updated /\
owned_terminal_table t(table_address outer)bits(registered_storage_table(List.app pre(updated::post))) /\indexed_inner_values t outer(List.app pre(updated::post)).
Proof.
intros bits Row Inner H Fit Bound J Cap Outside Inside Apart M T K V Q Owned Run.
destruct(journal_preserves_outer_registry s t hp log outer inner(List.app pre(inner::post))key value ret Row(proj1 Inner)H Fit Bound J Cap Outside Inside Apart M T K V Owned Run)
as(top & Pt & Al & Size & R & O & I).
destruct(journal_linked_table_result s t hp log inner key value ret Inner H Fit Bound J Cap Inside Q M T K V Run)as(endp & updated & P & _ & _ & Addr & Width & Done).
unfold heap_ptr_at in P,Pt;rewrite Pt in P;injection P as <-.
assert(Change:forall v,registered_storage_table(List.app pre(inner::post))v ->registered_storage_table(List.app pre(updated::post))v).
{ intros v(src & In & Id & W);apply List.in_app_iff in In as[L|[E|Rest]].
- exists src;split;[apply List.in_or_app;left;exact L|auto].
- subst src;exists updated;split;[apply List.in_or_app;right;left;reflexivity|split;congruence].
- exists src;split;[apply List.in_or_app;right;right;exact Rest|auto]. }
pose proof(owned_terminal_mono t(table_address outer)bits _ _ Change O)as Registry.
exists top,updated;exact(conj Pt(conj Al(conj Size(conj R(conj Addr(conj Width(conj Done(conj Registry(indexed_values_of_terminals t top outer _ R Registry))))))))).
Qed.
End Qz153a.

Module Qz153b.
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
Import Qz1466 Qzf13 Qzed5 Qz11b0 Qz11aa Qz66e Qzebd Qz11a1.
Import Qz1467 Qz11ab Qzeed Qz11a9 Qz64c Qz3ab Qz2ac.
Import Qz1378.
Import Qzeef Qz10bf.
Import Qz1475 Qze98.
Theorem journal_linked_table_peers {F}(s t:state 64 F)hp log outer key value ret:
let a:=table_arrays_at outer in
truncate_row s hp outer ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->w2n log+journal_bytes<=dimword 64 ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) ->
apart_from(fun b n=>b=log /\n=journal_bytes)outer ->
(root_known_empty s(table_address outer) \/resident_table_query(table_address outer)hp(array_keys a)(array_nodes a)(array_order a)(array_capacity a)(table_stride outer)key(table_bytes outer)) ->
mapped s ->has_word s(strlit "t")(table_address outer) ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->
evaluate(function_body guestFn_jset,s)=(Some(panSem.Return ret),t) ->
exists top row,heap_ptr_at t top /\aligned 3 top /\w2n hp<=w2n top<=w2n heap_limit /\table_address row=table_address outer /\
table_bytes row=table_bytes outer /\truncate_row t top row /\
(forall peer,truncate_row s hp peer ->apart_from(fun b n=>b=log /\n=journal_bytes)peer ->apart_from(instance_segments peer)outer ->
truncate_row t top peer /\apart_from(instance_segments peer)row).
Proof.
intros a R H Fit Bound J Cap Outside Q M T K V Run.
destruct(journal_linked_table_frame s t hp log outer key value ret R H Fit Bound J Cap Outside Q M T K V Run)
as(top & row & P & A & Size & Id & Width & Done & Sep & Keep).
exists top,row;refine(conj P(conj A(conj Size(conj Id(conj Width(conj Done _)))))).
intros peer Peer Inside Apart.
assert(Single:forall b n,instance_segments peer b n ->apart_from(fun c len=>c=b /\len=n)outer).
{ intros b n Seg c len d k [-> ->] D;exact(Apart b n d k Seg D). }
split.
- destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
apply(raise_row_bound t hp top peer);[|exact(proj1 Size)].
apply(truncate_row_segments s t hp peer Peer D B);intros b n x Seg Cell.
pose proof(proj1 Peer)as(Base & Wd & Wide & Rep);destruct(reusable_table_contents_segments s hp _ _ _ _ Rep Base Wide b n Seg)as(Low & Len & High).
apply(Keep b n x Low Len High);[specialize(Inside _ _ _ _(conj eq_refl eq_refl)Seg);unfold segment_apart in *;lia|exact(Single b n Seg)|exact Cell].
- intros b n c k Seg Target;exact(Sep b n(row_segments_below s hp peer b n Peer Seg)(Single b n Seg)b n c k(conj eq_refl eq_refl)Target).
Qed.
End Qz153b.

Module Qz153c.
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
Import Qz1466 Qzf13 Qzed5 Qz11b0 Qz11aa Qz66e Qzebd Qz11a1.
Import Qz1467 Qz11ab Qzeed Qz11a9 Qz64c Qz3ab Qz2ac.
Import Qz10bf Qze98.
Import Qz1469 Qz1468 Qz146a.
Import Qz153a.
Import Qz153b Qz151f.
Import Qz1475.
Lemma earlier_region_apart {F}(s:state 64 F)hp r (b:word64)n:
truncate_row s hp r ->w2n b+n<=w2n(table_address r) ->apart_from(fun c len=>c=b /\len=n)r.
Proof.
intros((_ & _ & _ & _ & _ & _ & _ & _ & pos & z & ls & free & Lay & _) & _) Bound c len d k [-> ->] Seg.
destruct Lay as((Head & NodeEnd & OrdEnd) & Key & KeyEnd & _).
destruct Seg as[(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]];left;lia.
Qed.
Theorem storage_value_keeps_older_region {F}(s t:state 64 F)hp log inner key ret b n:
truncate_row s hp inner ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->w2n log+journal_bytes<=dimword 64 ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) ->
apart_from(fun c len=>c=log /\len=journal_bytes)inner ->mapped s ->has_word s(strlit "inner")(table_address inner) ->has_word s(strlit "key")key ->
(root_known_empty s(table_address inner) \/resident_table_query(table_address inner)hp(array_keys(table_arrays_at inner))(array_nodes(table_arrays_at inner))(array_order(table_arrays_at inner))(array_capacity(table_arrays_at inner))(table_stride inner)key(table_bytes inner)) ->
88<=w2n (b:word64) ->24<=n ->w2n b+n<=w2n(table_address inner) ->segment_apart b n log journal_bytes ->
evaluate(value_publication_tail,s)=(Some(panSem.Return ret),t) ->
forall x,contained_word b n x ->memory t x=memory s x.
Proof.
intros Inner H Fit Bound J Cap Inside M T K Q Low Len Prefix LogApart Run.
destruct(value_publication_prefix s t hp ret M H Fit Run)as(u & last & Mu & Loc & Gl & Span & Dom & Byte & Old & Write & End).
set(next:=heap_next hp(n2w 32))in *.
destruct(named_jset_run u last inner hp key(strlit "inner")(strlit "key")(strlit "v") Mu
ltac:(unfold has_word;rewrite Loc,FLOOKUP_UPDATE;exact T)ltac:(unfold has_word;rewrite Loc,FLOOKUP_UPDATE;exact K)
ltac:(unfold has_word;rewrite Loc,FLOOKUP_UPDATE;reflexivity)Write)as(en & fin & rv & Entry & Exit & Te & Ke & Ve & Body).
assert(Words:forall r,reusable_instance_ready s hp r ->forall b len x,instance_segments r b len ->contained_word b len x ->memory en x=memory s x).
{ intros r(Base & W & Wide & Rep)c len x S Cell.
change(memory(state_frame en)x=memory s x);rewrite Entry;apply Old;pose proof(reusable_table_contents_segments s hp _ _ _ _ Rep Base Wide c len S);unfold contained_word in Cell;lia. }
assert(De:memaddrs en=memaddrs s)by exact(eq_trans(f_equal (@memaddrs 64 F)Entry)Dom).
assert(Be:be en=be s)by exact(eq_trans(f_equal (@be 64 F)Entry)Byte).
assert(Names:globals en=globals s |+(strlit "heap_ptr",ValWord next))by exact(eq_trans(f_equal (@globals 64 F)Entry)Gl).
assert(Ri:truncate_row en next inner)by exact(raise_row_bound en hp next inner(truncate_row_segments s en hp inner Inner De Be(Words inner(proj1 Inner)))ltac:(lia)).
assert(Qe:root_known_empty en(table_address inner) \/resident_table_query(table_address inner)next(array_keys(table_arrays_at inner))(array_nodes(table_arrays_at inner))(array_order(table_arrays_at inner))(array_capacity(table_arrays_at inner))(table_stride inner)key(table_bytes inner)).
{ destruct Q as[Z|Res].
- left;unfold root_known_empty,gas_cell in *;rewrite(Words inner(proj1 Inner)(table_address inner)88);[exact Z|left;auto|].
pose proof(row_segments_below s hp inner (table_address inner)88 Inner(or_introl(conj eq_refl eq_refl)));unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
- right;destruct Res as(Alloc & Fit' & Away);split;[intros x I;destruct(Alloc x I);split;[lia|assumption]|split;[lia|exact Away]]. }
destruct(journal_linked_table_frame en fin next log inner key hp rv Ri
ltac:(unfold heap_ptr_at;rewrite Names,FLOOKUP_UPDATE;reflexivity)(proj2 Span)Bound
ltac:(rewrite Names,FLOOKUP_UPDATE;exact J)ltac:(rewrite Names,FLOOKUP_UPDATE;exact Cap)Inside Qe
ltac:(change(mapped(state_frame en));rewrite Entry;exact Mu)Te Ke Ve Body)
as(stop & target & _ & _ & _ & _ & _ & _ & _ & Keep).
pose proof(row_segments_below s hp inner (table_address inner)88 Inner(or_introl(conj eq_refl eq_refl)))as Top.
intros x Cell;change(memory(state_frame t)x=memory s x);rewrite End,Exit.
transitivity(memory en x).
- exact(Keep b n x Low Len ltac:(lia)LogApart(earlier_region_apart en next inner b n Ri Prefix)Cell).
- change(memory(state_frame en)x=memory s x);rewrite Entry;apply Old;unfold contained_word in Cell;lia.
Qed.
End Qz153c.

Module Qz153d.
Import Base Classical.
Import words.
Import lemmas.
Import string.
Import finite_map.
Import extra.
Import mlstring.
Import panLang.
Import panSem.

Import Ast.
Import Qzd4 Qz8c Qz1 Qz5 Qz3 Qz81 Qzdcb Qzdca Qz1535 Qz1466 Qzc08.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import alignment.
Import Qz1538 Qz1ba Qz18 Qz1467 Qz11aa Qzebc Qz68b Qz683 Qz66e Qz158 Qz4f Qz4a Qz378 Qz1464 Qz2ac Qzc06 Qz159 Qz11ab Qz54 Qzed5 Qzc09 Qzc0c.
Import Qze99 Qz153c Qz1532 Qz670 Qz1522 Qz17c Qz1524 Qz184 Qze98 Qzf79 Qzeef Qze9f Qzd54 Qz6ad Qz11a9 Qzeed.
Definition older_region_framed {F}(s t:state 64 F)(hp:word 64) outer:=forall b n x,88<=w2n b ->24<=n ->w2n b+n<=w2n hp ->
apart_from(fun c len=>c=b /\len=n)outer ->contained_word b n x ->memory t x=memory s x.
Definition outer_update_form outer row (hp:word 64):=row=outer \/exists ns ord,row=Qzed5.relocated_row outer hp ns ord.
Theorem updated_transaction_outer {F}(s t:state 64 F)tx hp top log buf outer row prior:
transaction_storage_directory s tx hp log buf outer prior ->88<=w2n tx ->w2n tx+72<=w2n(table_address outer) ->
heap_ptr_at t top ->aligned 3 top ->w2n hp<=w2n top<=w2n heap_limit ->
(forall k,List.In k [strlit "ts";strlit "journal";strlit "journal_cap"] ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->
memaddrs t=memaddrs s ->be t=be s ->older_region_framed s t hp outer ->
outer_update_form outer row hp ->truncate_row t top row ->
owned_terminal_table t(table_address row)(n2w(table_bytes row)*n2w 8)%w(registered_storage_table prior) ->
transaction_storage_directory t tx top log buf row prior.
Proof.
intros(Ts & (Slot & Tab) & Base & Align & H & Fit & J & Cap & (R & L & Old & Pair) & Owned)Tx Order Pt A Size G Dom Byte Keep Form New Values.
assert(Id:table_address row=table_address outer)by(destruct Form as[->|(ns & ord & ->)];reflexivity).
assert(TxEnd:w2n tx+72<=w2n hp)by(pose proof(row_segments_below s hp outer _ _ R(or_introl(conj eq_refl eq_refl)));lia).
assert(Field:leaf_table_slot t tx 32(table_address row)).
{ split;[rewrite Dom;exact Slot|unfold gas_cell in *;rewrite Id,(Keep tx 72);[exact Tab|exact Tx|lia|exact TxEnd|exact(earlier_region_apart s hp outer tx 72 R Order)|]].
unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia. }
assert(Dir:storage_directory t top log buf row prior).
{ refine(conj New(conj _ (conj _ Pair)));[rewrite Id;exact L|].
intros peer I;destruct(Old peer I)as(P & K & Before & Apart).
assert(Other:apart_from(instance_segments peer)outer)by(exact(apart_instances _ _ Apart)).
assert(Fr:truncate_row t top peer).
{ apply(raise_row_bound t hp top peer);[|lia];apply(truncate_row_segments s t hp peer P Dom Byte);intros b n x Seg Cell.
destruct(proj1 P)as(Low & Width & Wide & Rep);destruct(reusable_table_contents_segments s hp _ _ _ _ Rep Low Wide b n Seg)as(B & N & End).
apply(Keep b n x B N End);[intros c len d k[-> ->] D;exact(Other b n d k Seg D)|exact Cell]. }
refine(conj Fr(conj K(conj Before _)));destruct Form as[->|(ns & ord & ->)];[exact Apart|].
apply apart_instances;intros b n c k Seg Sg.
pose proof(row_segments_below s hp peer b n P Seg)as Below.
exact(relocated_row_keeps_segment_apart t outer hp ns ord top b n(proj1 New)Below(Other b n _ _ Seg(or_introl(conj eq_refl eq_refl))) b n c k(conj eq_refl eq_refl)Sg). }
refine(conj _(conj Field(conj _(conj A(conj Pt(conj(proj2 Size)(conj _(conj _(conj Dir Values)))))))));try lia;rewrite G by(cbn;tauto);assumption.
Qed.
End Qz153d.

Module Qz153e.
Import Base Classical.
Import words.
Import lemmas.
Import string.
Import finite_map.
Import extra.
Import mlstring.
Import panLang.
Import panSem.

Import Ast.
Import Qzd4 Qz8c Qz1 Qz5 Qz3 Qz81 Qzdcb Qzdca Qz1535 Qz1466 Qzc08.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import alignment.
Import Qz1538 Qz1ba Qz18 Qz1467 Qz11aa Qzebc Qz68b Qz683 Qz66e Qz158 Qz4f Qz4a Qz378 Qz1464 Qz2ac Qzc06 Qz159 Qz11ab Qz54 Qzed5 Qzc09 Qzc0c.
Import Qz63e Qz662 Qz663 Qzf13 Qz670 Qz153c Qz675 Qz1475.
Definition journal_key_region (hp:word 64) r (key:word 64):=exists stop:word 64,
aligned 3 key /\aligned 3 stop /\w2n key+table_bytes r<=w2n stop /\w2n stop<=w2n hp /\
forall b len,instance_segments r b len ->w2n stop<=w2n b \/ w2n b+len<=w2n key.
Lemma journal_region_query hp r key:journal_key_region hp r key ->
let a:=table_arrays_at r in resident_table_query(table_address r)hp(array_keys a)(array_nodes a)(array_order a)(array_capacity a)(table_stride r)key(table_bytes r).
Proof.
intros(stop & Ak & Az & End & Top & Apart)a.
assert(Cells:forall x,query_words key(table_bytes r)x ->w2n key<=w2n x /\w2n x+8<=w2n stop).
{ apply aligned_iff in Ak,Az;change(w2n key mod 8=0)in Ak;change(w2n stop mod 8=0)in Az.
intros x(j & Size & ->);rewrite(query_cell_address key(table_bytes r)j ltac:(pose proof(w2n_lt hp);lia)Size);lia. }
assert(Outside:forall x b len,query_words key(table_bytes r)x ->instance_segments r b len ->outside_array x b len).
{ intros x b len Read Seg;destruct(Cells x Read);destruct(Apart b len Seg);unfold outside_array;[left|right];lia. }
assert(Header:instance_segments r(table_address r)88)by(left;auto).
split;[intros x Read;split;[destruct(Cells x Read);lia|exact(Outside x _ _ Read Header)]|split;[lia|]].
assert(Keys:instance_segments r(array_keys a)((array_capacity a+1)*table_stride r))by(right;left;auto).
split;[destruct(Apart _ _ Keys);[left|right];lia|].
intros x Read;repeat split;apply(Outside x _ _ Read);[exact Header|exact Keys|right;right;left;auto|right;right;right;auto].
Qed.
Lemma newly_copied_journal_key {F}(s:state 64 F)hp row top:
truncate_row s hp row ->aligned 3 hp ->aligned 3 top ->w2n hp+table_bytes row<=w2n top ->journal_key_region top row hp.
Proof.
intros R A B End;exists top;refine(conj A(conj B(conj End(conj(N.le_refl _) _)))).
intros b len Seg;right;exact(row_segments_below s hp row b len R Seg).
Qed.
Lemma journal_key_region_grow hp row key next:journal_key_region hp row key ->w2n hp<=w2n next ->journal_key_region next row key.
Proof. intros(stop & A & B & End & Top & Apart)Grow;exists stop;repeat first[assumption|split|lia]. Qed.
Lemma journal_key_region_relocate {F}(s:state 64 F)hp row key next nodes order:
journal_key_region hp row key ->truncate_row s next (Qzed5.relocated_row row hp nodes order) ->w2n hp<=w2n next ->
journal_key_region next(Qzed5.relocated_row row hp nodes order)key.
Proof.
intros(stop & Ak & Az & End & Top & Apart)((_ & _ & _ & _ & _ & _ & _ & _ & pos & z & ls & free & Lay & _) & _)Grow.
destruct Lay as((Head & NodeEnd & OrdEnd) & Key & KeyEnd & _).
exists stop;refine(conj Ak(conj Az(conj End(conj (N.le_trans _ _ _ Top Grow) _)))).
intros b len Seg;destruct Seg as[(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]].
- apply Apart;left;auto.
- left;exact Top.
- left;cbn[Qzed5.relocated_row table_address table_arrays_at array_keys array_nodes array_order]in *;lia.
- left;cbn[Qzed5.relocated_row table_address table_arrays_at array_keys array_nodes array_order]in *;lia.
Qed.
End Qz153e.

Module Qz153f.
Import Base.
Import words.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import Qz1535 Qz670 Qz8c Qzdcb Qzdca Qzd52 Qz153c Qz10bf Qzc08 Qz159 Qz378 Qze97 Qz4a Qzebc Qz11ab Qze9a Qz18 Qz5 Qz3 Qz1 Qz4f Qzd4.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Lemma retained_journal_frame {F}(s t:state 64 F)log count outer prior:
count<=journal_capacity ->w2n log+journal_bytes<=dimword 64 ->
(forall x,contained_word log journal_bytes x ->memory t x=memory s x) ->
retained_journal_pointers s log count outer prior ->retained_journal_pointers t log count outer prior.
Proof.
intros Cap Fit Keep Past i Below.
assert(Cells:forall off,off+8<=32 ->gas_cell t(journal_slot log i)off=gas_cell s(journal_slot log i)off).
{ intros off Size;destruct(journal_slot_range log i ltac:(lia) Fit)as(Pos & End).
unfold gas_cell;apply Keep;unfold contained_word;rewrite frame_slot_offset by lia;lia. }
rewrite(Cells 0 ltac:(lia)),(Cells 16 ltac:(lia)),(Cells 24 ltac:(lia));apply Past;exact Below.
Qed.
Theorem setter_retains_journal {F}(s t:state 64 F)hp row log count outer prior key value ret:
truncate_row s hp row ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->mapped s ->
has_word s(strlit "t")(table_address row) ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->
88<=w2n log ->w2n log+journal_bytes<=w2n(table_address row) ->w2n log+journal_bytes<=w2n hp ->count<=journal_capacity ->
retained_journal_pointers s log count outer prior ->
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
retained_journal_pointers t log count outer prior.
Proof.
intros Row H Lim M T K V Low Before Top Cap Past Run;pose proof(w2n_lt hp).
apply(retained_journal_frame s t log count outer prior Cap ltac:(lia));[|exact Past].
intros x Cell;apply(separated_row_set_word s t hp row key value ret x(proj1 Row)H Lim M T K V Run).
exists log,journal_bytes;refine(conj Low(conj _ (conj Top(conj _ Cell)))).
- change(24<=16777216);lia.
- exact(proj1(apart_as_segments _ row)(earlier_region_apart s hp row log journal_bytes Row Before) _ _ (conj eq_refl eq_refl)).
Qed.
Theorem deletion_retains_journal {F}(s t:state 64 F)hp row log count outer prior ret:
truncate_row s hp row ->code s=guest_table ->has_word s(strlit "t")(table_address row) ->
w2n log+journal_bytes<=w2n(table_address row) ->count<=journal_capacity ->
retained_journal_pointers s log count outer prior ->
evaluate(function_body guestFn_htab_del,s)=(Some(panSem.Return ret),t) ->
retained_journal_pointers t log count outer prior.
Proof.
intros Row C T Before Cap Past Run;pose proof(w2n_lt(table_address row)).
apply(retained_journal_frame s t log count outer prior Cap ltac:(lia));[|exact Past].
intros x Cell;apply(runtime_delete_writes s t row hp ret(proj1 Row)C T Run);intros(b & n & Seg & Start & End).
pose proof(earlier_region_apart s hp row log journal_bytes Row Before log journal_bytes b n(conj eq_refl eq_refl)Seg)as Apart.
unfold contained_word in Cell;unfold segment_apart in Apart;destruct Apart;lia.
Qed.
End Qz153f.

Module Qz1540.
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
Import Qzd4 Qz8c Qz1 Qz5 Qz3 Qz81 Qzdcb Qzdca Qz1535 Qz1466 Qzc08.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import alignment.
Import Qz1538 Qz18 Qz1467 Qz11aa Qzebc Qz66e Qz158 Qz4f Qz4a Qz378 Qz1464 Qz2ac Qzc06 Qz159 Qz11ab Qz54 Qzed5 Qzc09 Qzc0c.
Import Qz153c Qz1532 Qz670 Qz1522 Qz1524 Qz184 Qze98 Qzf79 Qzeef Qzd54 Qz6ad Qz11a9 Qzeed.
Import Qz153d Qz153e Qze9a Qz10bf Qz683 Qz68b Qz17c Qze9f Qz1ba.
Import Qze97 Qzd52 Qz153f.
Definition rollback_external_segments tx log outer prior b n:=storage_directory_regions tx outer prior b n \/(b=log /\n=journal_bytes).
Definition external_rollback_target {F}(en:state 64 F)tx hp log outer prior:=
exists r,has_word en(strlit "t")(table_address r) /\reusable_instance_ready en hp r /\apart_from(rollback_external_segments tx log outer prior)r.
Theorem external_rollback_table {F}(s t:state 64 F)tx hp log buf outer prior rv:
transaction_storage_directory s tx hp log buf outer prior ->88<=w2n tx ->w2n tx+72<=w2n hp ->88<=w2n log ->w2n log+journal_bytes<=w2n hp ->
mapped s ->external_rollback_target s tx hp log outer prior ->
((exists addr value,has_word s(strlit "key")addr /\has_word s(strlit "value")value /\evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return rv),t)) \/
evaluate(function_body guestFn_htab_del,s)=(Some(panSem.Return rv),t)) ->
exists top,w2n hp<=w2n top /\transaction_storage_directory t tx top log buf outer prior /\
forall x,contained_word log journal_bytes x ->memory t x=memory s x.
Proof.
intros Dir Low End LoJ LogEnd M(r & T & R & Apart) [ (addr & v & K & V & SetRun)|Del].
all:pose proof Dir as(_ & _ & _ & A & H & Fit & _).
- destruct(setter_frames_storage_directory s t tx hp log buf outer prior r addr v rv Dir Low End R ltac:(intros b n c k Reg Seg;exact(Apart b n c k(or_introl Reg)Seg)) M T K V SetRun)as(top & Grow & Done).
exists top;refine(conj Grow(conj Done _));intros x Cell.
apply(separated_row_set_word s t hp r addr v rv x R H Fit M T K V SetRun).
exists log,journal_bytes;refine(conj LoJ(conj _ (conj LogEnd(conj _ Cell)))).
+ change(24<=16777216);lia.
+ exact(proj1(apart_as_segments _ r)Apart log journal_bytes(or_intror(conj eq_refl eq_refl))).
- pose proof(runtime_delete_writes s t r hp rv R(proj1 M)T Del)as Writes.
assert(Keep:forall b n x,rollback_external_segments tx log outer prior b n ->contained_word b n x ->memory t x=memory s x).
{ intros b n x Reg Cell;apply Writes;intros(c & k & Seg & Start & Finish);pose proof(Apart b n c k Reg Seg)as Sep.
unfold contained_word in Cell;unfold segment_apart in Sep;destruct Sep;lia. }
exists hp;split;[lia|split;[|intros x Cell;exact(Keep log journal_bytes x(or_intror(conj eq_refl eq_refl))Cell)]].
destruct(evaluate_invariants _ _ _ _ Del)as(D & _ & B & _).
refine(transaction_storage_directory_frame s t tx hp hp log buf outer prior Dir End _ A(conj(N.le_refl _)Fit)_ D B _).
+ unfold heap_ptr_at;rewrite(Qze9f.delete_global_read s t (strlit "heap_ptr")rv ltac:(cbn;tauto)(proj1 M)Del);exact H.
+ intros k [<-|[<-|[<-|[]]]];[apply(Qze9f.delete_global_read s t (strlit "ts")rv ltac:(cbn;tauto)(proj1 M)Del)| |];destruct journal_globals_fixed as[(Js & Jt)(Cs & Ct)];
[exact(run_keeps_key _ _ Jt (function_body guestFn_htab_del,s)(proj1 M)eq_refl _ _ Del)|exact(run_keeps_key _ _ Ct (function_body guestFn_htab_del,s)(proj1 M)eq_refl _ _ Del)].
+ intros b n x Seg Cell;exact(Keep b n x(or_introl Seg)Cell).
Qed.
End Qz1540.

Module Qz1541.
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
Import Qz18 Qz8c Qz184 Qz158 Qz680 Qze1 Qz4d Qz67 Qz4a Qz55 Qz4f5 Qz82 Qz3 Qz5 Qz67e Qz150 Qz1 Qzd4.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz81 Qz1e Qze3 Qz69f Qz5f3 Qz479 Qz54 Qz42 Qz8f Qz8b8.
Import Qzd73 Qz679 Qzf0 Qzdc9 Qze0 Qz890 Qz173 Qz1c6 Qz4d Qz3b8.
Import Qz677 Qzd52 Qz378 Qz4a Qz4f Qz51.
Import Qzdca Qz1533 Qzdcb.
Import Qz1534 Qzc08 Qz1466 Qzc09 Qzc0c.

Import Qz31f Qz32a Qz318 Qz31e Qz327.
Definition journal_name f:=bool_decide(f=strlit "jset")||bool_decide(f=strlit "jdel").
Definition journal_call(p:prog 64):=match p with panLang.Call _ f _|DecCall _ _ f _ _=>journal_name f|_=>false end.
Definition journal_table_field off:exp 64:=panLang.Load One(Op asm.Add[Var Global(strlit "ts");Const(n2w off)]).
Definition journal_origin_arg(f:funname)(x:exp 64):bool:=
match x with
|panLang.Load One(Op asm.Add[Var Global g;Const off])=>bool_decide(g=strlit "ts")&&
((w2n off=?64)|| (bool_decide(f=strlit "jset")&&((w2n off=?16)||(w2n off=?48))))
|Var Local g=>bool_decide(g=strlit "outer")||(bool_decide(f=strlit "jset")&&bool_decide(g=strlit "inner"))
|_=>false end.
Definition journal_origin_site(p:prog 64):bool:=match p with
|panLang.Call _ f (x::_)=>journal_origin_arg f x|_=>false end.
Definition journal_function_start(p:prog 64):bool:=match p with
|DecCall k _ f _ _=>bool_decide(k=strlit "old")&&bool_decide(f=strlit "htab_get")|_=>false end.
Example journal_origin_checks:
forallb(declaration_origin journal_function_start journal_name)(functions guestAst)=true /\
forallb(excluded_entry(disallowed_parent journal_function_start(fun _=>false))(fun _=>true))(functions guestAst)=true /\
forallb journal_origin_site(guest_sites journal_call Qz1e.entry_call)=true /\
List.length(guest_sites journal_call Qz1e.entry_call)=7%nat.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem reached_journal_target_origin {F}(start en:state 64 F) body:
code start=guest_table ->(body=function_body guestFn_jset \/body=function_body guestFn_jdel) ->
reached Qz1e.entry_call start body en ->
exists kind f x xs caller ls rt,reached Qz1e.entry_call start(panLang.Call kind f(x::xs))caller /\
journal_name f=true /\journal_origin_arg f x=true /\Qz81.entry_call caller f(x::xs)body ls rt /\en=set_locals ls(dec_clock caller).
Proof.
intros C Kind At;destruct journal_origin_checks as(Names & Parents & Sites & _).
assert(M:journal_function_start body=true)by(destruct Kind as[->| ->];reflexivity).
destruct(reached_incoming journal_function_start(fun _=>false)journal_name Names Parents Qz1e.entry_call start en body C eq_refl eq_refl At M)
as(p & u & Seen & _ & [Bad|(f & args & ls & rt & N & Call & Enter & ->)]);[discriminate Bad|].
assert(Mark:journal_call p=true)by(destruct p;cbn[calls_here]in Call;try contradiction;destruct Call as[-> ->];exact N).
pose proof(reached_selected journal_call _ _ _ _ C Seen Mark)as Member.
pose proof(proj1(List.forallb_forall _ _)Sites p Member)as Allowed.
destruct p;try discriminate Allowed;destruct Call as[-> ->];destruct args as[|x xs];[discriminate Allowed|].
eexists;exists f,x,xs,u,ls,rt;exact(conj Seen(conj N(conj Allowed(conj Enter eq_refl)))).
Qed.
End Qz1541.

Module Qz1542.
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
Import Qzdd3 Qzdcd Qzd97 Qzd57 Qzd4 Qz378.

Import Qz1465.
Import Qzead Qzebc Qz11a8 Qz68b Qz683.
Import Qz1466 Qzf13 Qzed5 Qz11b0 Qz11aa Qz66e Qzebd Qz11a1.
Import Qz1467 Qz11ab Qzeed Qz11a9 Qz64c Qz2ac.
Import Qz10bf Qze98.
Import Qz1469 Qz1468 Qz146a.
Import Qz64 Qz1c6 Qz146c.
Import Qz146e Qz146d.

Import Qz146f.
Import Qz1470 Qz138f Qz138e Qz138d Qzc54 Qz2db Qz2f2 Qz318 Qz7c1 Qz3ab Qz1e.
Import Qz1522 Qz1523.
Import Qz1524 Qzf79 Qzd54 Qz17c Qz6ad.
Import Qz1532 Qz1190 Qzdd7 Qz8f.
Import Qzf0d Qz151f Qzd64 Qzd60 Qz6aa.

Import Qz1540 Qz6a5 Qze40 Qzd65 Qzd52 Qz184 Qz8c5.
Definition runtime_catalog_slot {F}(s:state 64 F)bs tx msg tab:=exists base rows spec,
((base=bs /\rows=List.app block_rows [account_index_table]) \/(base=tx /\rows=tx_rows) \/(base=msg /\rows=message_access_rows)) /\
List.In spec rows /\leaf_table_slot s base(record_offset spec)tab.

Lemma catalog_member_address {F}(s:state 64 F)base rows items spec tab:
List.Forall2(represents_block_row s base)rows items ->List.In spec rows ->leaf_table_slot s base(record_offset spec)tab ->
exists r,List.In r items /\table_address r=tab.
Proof.
intros R I (_ & Read);destruct(row_binding_member s base rows items spec R I)as(pre & r & post & -> & (_ & Eq) & _).
exists r;split;[apply List.in_or_app;right;left;reflexivity|congruence].
Qed.

Theorem runtime_external_rollback_target {F}(s:state 64 F)bs tx hp log key outer prior msg fence first owns tab:
runtime_tables_owning s bs tx msg fence first owns ->owns tx 72 ->owns log journal_bytes ->
(forall r,List.In r prior ->forall b n,instance_segments r b n ->owns b n) ->
transaction_storage_directory s tx hp log key outer prior ->has_word s(strlit "t")tab ->tab<>table_address outer ->
runtime_catalog_slot s bs tx msg tab ->external_rollback_target s tx hp log outer prior.
Proof.
intros(h & old & fresh & warm & Ptr & A & Fit & Gap & Tlo & Floor & Msg & Bound & Bs & Ts & Bl & Tr & W & Group & ND & Bounds) Tx Log Covered
(_ & Slot & _ & _ & H & _ & _ & _ & (R & _) & _) T Other (base & specs & spec & Which & InSpec & Entry).
unfold heap_ptr_at in Ptr,H;rewrite H in Ptr;injection Ptr as <-.
set(items:=List.app(List.app old fresh)warm)in *.
assert(Member:exists r,List.In r items /\table_address r=tab).
{ destruct Which as[(-> & ->)|[(-> & ->)|(-> & ->)]].
- destruct(catalog_member_address s bs _ _ spec tab Bl InSpec Entry)as(r & I & E);exists r;split;[unfold items;apply List.in_or_app;left;apply List.in_or_app;auto|exact E].
- destruct(catalog_member_address s tx _ _ spec tab Tr InSpec Entry)as(r & I & E);exists r;split;[unfold items;apply List.in_or_app;left;apply List.in_or_app;auto|exact E].
- destruct(catalog_member_address s msg _ _ spec tab W InSpec Entry)as(r & I & E);exists r;split;[unfold items;apply List.in_or_app;auto|exact E]. }
destruct Member as(r & I & Id).
pose (os:=Build_record_table 32 20 24 8).
assert(Io:List.In os tx_rows)by(unfold tx_rows,os;cbn;tauto).
destruct(catalog_member_address s tx _ _ os (table_address outer)Tr Io Slot)as(o & O & Address).
assert(Oi:List.In o items)by(unfold items;apply List.in_or_app;left;apply List.in_or_app;auto).
assert(Eq:o=outer)by(exact(ready_instance_unique s hp hp o outer(proj1(proj1 Group o Oi))(proj1 R)Address));subst o.
destruct(proj1 Group r I)as(Ready & Apart).
exists r;refine(conj _ (conj Ready _));[rewrite Id;exact T|].
intros b n c k [[(-> & ->)|[Seg|(q & Q & Seg)]]|(-> & ->)] S.
- exact(Apart _ _ _ _ Tx S).
- exact(proj2 Group r outer I Oi ltac:(congruence) _ _ _ _ Seg S).
- exact(Apart _ _ _ _(Covered q Q b n Seg) S).
- exact(Apart _ _ _ _ Log S).
Qed.
End Qz1542.

Module Qz1543.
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
Import Qzdd3 Qzdcd Qzd97 Qzd57 Qzd4 Qz378.

Import Qz1465.
Import Qzead Qzebc Qz11a8 Qz68b Qz683.
Import Qz1466 Qzf13 Qzed5 Qz11b0 Qz11aa Qz66e Qzebd Qz11a1.
Import Qz1467 Qz11ab Qzeed Qz11a9 Qz64c Qz2ac.
Import Qz10bf Qze98.
Import Qz1469 Qz1468 Qz146a.
Import Qz64 Qz1c6 Qz146c.
Import Qz146e Qz146d.

Import Qz146f.
Import Qz1470 Qz138f Qz138e Qz138d Qzc54 Qz2db Qz2f2 Qz318 Qz7c1 Qz3ab Qz1e.
Import Qz1522 Qz1523.
Import Qz1524 Qzf79 Qzd54 Qz17c Qz6ad.
Import Qz1532 Qz1190 Qzdd7 Qz8f.
Import Qzf0d Qz151f Qzd64 Qzd60 Qz6aa.

Import Qz1540 Qz6a5 Qze40 Qzd65 Qzd52 Qz184 Qz8c5.

Import Qz1541 Qz1542 Qz31e.
Lemma loaded_journal_slot {F}(s:state 64 F)tx off tab:
FLOOKUP(globals s)(strlit "ts")=Some(ValWord tx) ->eval s(journal_table_field off)=Some(ValWord tab) ->
leaf_table_slot s tx off tab.
Proof.
intros G Read;cbn[journal_table_field eval extra.OPT_MMAP]in Read;rewrite G in Read.
change(mem_load One(tx+(n2w off+n2w 0))%w(memaddrs s)(memory s)(structs s)=Some(ValWord tab))in Read.
rewrite(proj1 WORD_ADD_0)in Read;cbn[mem_load mem_load_f]in Read;destruct(classical_dec _)as[D|No];[|discriminate Read].
split;[exact D|injection Read as Eq;exact Eq].
Qed.
End Qz1543.

Module Qz1544.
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
Import Qz3 Qz1 Qz150 Qzd52 Qzdcd Qz1533 Qzd72 Qze0 Qz18 Qz81 Qz54 Qz5 Qz4d Qz159 Qz4f.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Definition delete_after_guard:=Dec(strlit "klen")One journal_key_length(copied_key_before delete_record).
Lemma delete_before_increment_frame {F} root(start s t:state 64 F)hp log n tab x y ret:
mapped s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->
FLOOKUP(globals s)(strlit "journal_n")=Some(ValWord n) ->w2n n<journal_capacity ->w2n log+journal_bytes<=dimword 64 ->
has_word s(strlit "t")tab ->FLOOKUP(locals s)(strlit "old")=Some(panSem.RStruct[Val x;Val y]) ->
reached root start delete_after_guard s ->evaluate(delete_after_guard,s)=(Some(panSem.Return ret),t) ->
exists z fin next,reached root start publish_delete z /\evaluate(publish_delete,z)=(Some(panSem.Return ret),fin) /\
state_frame t=state_frame fin /\clock t=clock fin /\aligned 3 next /\w2n hp<=w2n next<=w2n heap_limit /\
globals z=globals s |+(strlit "heap_ptr",ValWord next) /\memaddrs z=memaddrs s /\be z=be s /\
journal_write_frame s z hp next log /\ forall k,List.In k [strlit "t";strlit "key";strlit "value"] ->FLOOKUP(locals z)k=FLOOKUP(locals s)k.
Proof.
intros M H Fit J N Room Bound T O At Run.
destruct(returning_declaration _ _ _ _ _ _ _ _ _ At Run)as(v & last & Read & Sh & Visit & Ev).
destruct(returned_decl _ _ _ _ _ _ _ Run)as(w & u & Read' & Ev' & ->);rewrite Read in Read';injection Read' as <-;rewrite Ev in Ev';injection Ev' as <-.
destruct v as[[bytes]| |];try discriminate Sh;set(en:=set_var(strlit "klen")(ValWord bytes)s)in *.
destruct(copied_key_continuation_frame delete_record root start en last hp bytes ret M H Fit ltac:(apply bind_same) Visit Ev)
as(mid & done_ & Record & Body & Frame & Cl & L & (G & W) & D & B & Span & Top).
assert(Jm:FLOOKUP(globals mid)(strlit "journal")=Some(ValWord log))by(rewrite G,FLOOKUP_UPDATE;exact J).
assert(Nm:FLOOKUP(globals mid)(strlit "journal_n")=Some(ValWord n))by(rewrite G,FLOOKUP_UPDATE;exact N).
assert(Tm:FLOOKUP(locals mid)(strlit "t")=Some(ValWord tab))by(rewrite L;unfold en;cbn[set_var set_locals locals];repeat rewrite FLOOKUP_UPDATE;exact T).
assert(K:FLOOKUP(locals mid)(strlit "kc")=Some(ValWord hp))by(rewrite L,FLOOKUP_UPDATE;reflexivity).
assert(Om:FLOOKUP(locals mid)(strlit "old")=Some(panSem.RStruct[Val x;Val y]))by(rewrite L;unfold en;cbn[set_var set_locals locals];repeat rewrite FLOOKUP_UPDATE;exact O).
destruct(deleted_record_before_publish root start mid done_ log n (Word tab)(Word hp)x y ret Jm Nm Room Bound Tm K Om Record Body)
as(z & fin & Next & Pub & Last & Cfin & Gz & Dz & Bz & Lz & Away).
exists z,fin,(heap_next hp bytes);split;[exact Next|split;[exact Pub|split;[exact(eq_trans Frame Last)|split;[exact(eq_trans Cl Cfin)|split;[apply aligned_align|split;[lia|split;[exact(eq_trans Gz G)|split;[exact(eq_trans Dz D)|split;[exact(eq_trans Bz B)|]]]]]]]]].
split;[intros a OutsideCopy Outside;rewrite(Away a Outside);apply W;destruct OutsideCopy as[Low|High];[left;exact Low|right;lia]|].
intros k [<-|[<-|[<-|[]]]];rewrite Lz,L;unfold en;cbn[set_var set_locals locals];repeat rewrite FLOOKUP_UPDATE;reflexivity.
Qed.
End Qz1544.

Module Qz1545.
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
Import Qz1 Qz150 Qzd52 Qzd72 Qzdcc Qzdcb Qzdca Qze0 Qz18 Qz81 Qz54 Qz5 Qz4d Qz159 Qz4f.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qz1534 Qz1535 Qzdcd Qz1544 Qz1533 Qz1466 Qzc08 Qzd4 Qz4a.
Definition guarded_storage_append deleting tail:=Dec(strlit "klen")One journal_key_length(copied_key_before(journal_append_record deleting tail)).


Theorem guarded_append_retains_history {F} root(start s t:state 64 F)deleting tail hp log n tab flag old ret outer prior:
mapped s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->w2n log+journal_bytes<=w2n hp ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_n")=Some(ValWord n) ->
w2n n<journal_capacity ->has_word s(strlit "t")tab ->FLOOKUP(locals s)(strlit "old")=Some(panSem.RStruct[Val flag;Val old]) ->
retained_journal_pointers s log(w2n n)outer prior ->
(tab=table_address outer ->record_flag deleting flag<>Word(n2w 0) ->exists ptr,old=Word ptr /\registered_storage_table prior ptr) ->
reached root start(guarded_storage_append deleting tail)s ->evaluate(guarded_storage_append deleting tail,s)=(Some(panSem.Return ret),t) ->
exists z fin,reached root start tail z /\evaluate(tail,z)=(Some(panSem.Return ret),fin) /\state_frame t=state_frame fin /\retained_journal_pointers z log(w2n n+1)outer prior.
Proof.
intros M H Fit LogEnd J N Room T O Past New At Run.
unfold guarded_storage_append in At,Run.
destruct(returning_declaration _ _ _ _ _ _ _ _ _ At Run)as(v & last & Read & Sh & Visit & Ev).
destruct(returned_decl _ _ _ _ _ _ _ Run)as(w & u & Read' & Ev' & ->);rewrite Read in Read';injection Read' as <-;rewrite Ev in Ev';injection Ev' as <-.
destruct v as[[bytes]| |];try discriminate Sh;set(en:=set_var(strlit "klen")(ValWord bytes)s)in *.
destruct(copied_key_continuation_frame _ root start en last hp bytes ret M H Fit ltac:(apply bind_same) Visit Ev)
as(mid & done_ & Record & Body & Frame & Cl & L & (G & W) & D & B & Span & Top).
assert(Jm:FLOOKUP(globals mid)(strlit "journal")=Some(ValWord log))by(rewrite G,FLOOKUP_UPDATE;exact J).
assert(Nm:FLOOKUP(globals mid)(strlit "journal_n")=Some(ValWord n))by(rewrite G,FLOOKUP_UPDATE;exact N).
assert(Tm:FLOOKUP(locals mid)(strlit "t")=Some(ValWord tab))by(rewrite L;unfold en;cbn[set_var set_locals locals];repeat rewrite FLOOKUP_UPDATE;exact T).
assert(K:FLOOKUP(locals mid)(strlit "kc")=Some(ValWord hp))by(rewrite L,FLOOKUP_UPDATE;reflexivity).
assert(Om:FLOOKUP(locals mid)(strlit "old")=Some(panSem.RStruct[Val flag;Val old]))by(rewrite L;unfold en;cbn[set_var set_locals locals];repeat rewrite FLOOKUP_UPDATE;exact O).
assert(Bound:w2n log+journal_bytes<=dimword 64)by(pose proof(w2n_lt hp);lia).
assert(Word:forall i off,w2n i<w2n n ->off+8<=32 ->gas_cell mid(journal_slot log i)off=gas_cell s(journal_slot log i)off).
{ intros i off In Size;destruct(journal_slot_range log i ltac:(lia)Bound)as(Pos & End).
unfold gas_cell;apply W;left;rewrite frame_slot_offset by lia;lia. }
assert(History:retained_journal_pointers mid log(w2n n)outer prior).
{ intros i In Table Flag;rewrite(Word i 0 In ltac:(lia))in Table;rewrite(Word i 16 In ltac:(lia))in Flag;
rewrite(Word i 24 In ltac:(lia));exact(Past i In Table Flag). }
destruct(append_retains_storage_pointers root start mid done_ deleting tail log n (panSem.Word tab)(panSem.Word hp)flag old ret outer prior Jm Nm Room Bound Tm K Om History
ltac:(intros Id Pos;injection Id as Id;exact(New Id Pos))Record Body)as(z & fin & Next & Pub & Fz & Final).
exists z,fin;exact(conj Next(conj Pub(conj(eq_trans Frame Fz)Final))).
Qed.
End Qz1545.

Module Qz1546.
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
Import Qz4f5 Qz1c6 Qz3 Qzdd1 Qz1 Qzd52 Qzdcd Qzdcb Qz18 Qzef Qz81 Qz54 Qzbfc Qz5 Qz159 Qz4f.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qzdd2 Qz1545 Qz1535 Qz1534 Qzdca Qz68b Qz1466 Qzc08 Qz11ab Qzebc Qze1 Qz906 Qz682 Qzd4.
Theorem jset_retains_rollback_history {F} root(start s t:state 64 F)hp log n tab addr ret outer prior:
mapped s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->w2n log+journal_bytes<=w2n hp ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) ->
FLOOKUP(globals s)(strlit "journal_n")=Some(ValWord n) ->has_word s(strlit "t")tab ->has_word s(strlit "key")addr ->
truncate_row s hp outer ->owned_terminal_table s(table_address outer)(n2w(table_bytes outer)*n2w 8)%w(registered_storage_table prior) ->
retained_journal_pointers s log(w2n n)outer prior ->reached root start(function_body guestFn_jset)s ->
evaluate(function_body guestFn_jset,s)=(Some(panSem.Return ret),t) ->
exists z fin,reached root start publish_journal z /\evaluate(publish_journal,z)=(Some(panSem.Return ret),fin) /\state_frame t=state_frame fin /\w2n n<journal_capacity /\retained_journal_pointers z log(w2n n+1)outer prior.
Proof.
intros M H Fit Bound J Cap Count T K Row Owned Past At Run;rewrite journal_set_shape in Run,At.
destruct(binding_returns_with_clock _ _ _ _ _ _ _ _ _ _ At Run)as(vs & pc & ls & sh & v & mid & last & Args & L & Enter & Get & Next & Body & End & Cl).
destruct(shaped_pair v(return_bind_width _ _ _ _ _ _ _ _ _ _ _ _ _ _ Run Args L Get))as(x & y & ->).
rewrite(proj1 M)in L;lazymatch type of Get with evaluate(_,?en)=_=>pose proof(arithmetic_reader_sound 8 (strlit "htab_get")ltac:(vm_compute;reflexivity) vs pc ls sh L en mid _ (proj1 M)Get)as Data end.
injection Data as Mem Gl;change(memory mid=memory s)in Mem;change(globals mid=globals s)in Gl.
lazymatch type of Body with evaluate(_,?st)=_=>set(b:=st)in * end.
assert(Mb:mapped b)by(exact(mapped_preserved _ _ _ _ Get M)).
destruct(returning_sequence journal_guard journal_after_guard b last ret eq_refl Body)as(u & Guard & Tail).
assert(G:globals b=globals s)by(exact Gl).
destruct(guard_has_room b u (n2w journal_capacity)(proj1 Mb)ltac:(rewrite G;exact Cap)Guard)as(-> & observed & N & Room).
rewrite G,Count in N;injection N as <-;change(w2n n<journal_capacity)in Room.
assert(V:reached root start journal_after_guard b)by(eapply reached_child;[exact Next|apply seq_right_run;exact Guard]).
assert(Tb:has_word b(strlit "t")tab)by(unfold b,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact T).
assert(Old:FLOOKUP(locals b)(strlit "old")=Some(panSem.RStruct[ValWord x;ValWord y]))by(unfold b;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
cbn[extra.OPT_MMAP eval]in Args;rewrite T,K in Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "htab_get")=Some([(strlit "t",One);(strlit "key",One)],(function_body guestFn_htab_get,Comb[One;One])))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Get with evaluate(_,?st)=_=>set(read:=st)in Get end.
assert(New:tab=table_address outer ->record_flag false(Word x)<>Word(n2w 0) ->exists ptr,Word y=Word ptr /\registered_storage_table prior ptr).
{ intros Eq;apply(journal_lookup_registered_value read mid hp outer prior tab addr x y false (proj1 M)eq_refl eq_refl
(truncate_row_frame s read hp outer eq_refl Row)ltac:(exact(owned_terminal_segments s read hp outer _ _ Row eq_refl ltac:(intros;reflexivity)Owned))Get ltac:(discriminate)ltac:(congruence)). }
assert(PastB:retained_journal_pointers b log(w2n n)outer prior).
{ unfold retained_journal_pointers,gas_cell;change(memory b)with(memory mid);rewrite Mem;exact Past. }
destruct(guarded_append_retains_history root start b last false publish_journal hp log n tab (Word x)(Word y)ret outer prior Mb
ltac:(unfold heap_ptr_at;rewrite G;exact H)Fit Bound ltac:(rewrite G;exact J)ltac:(rewrite G;exact Count)Room Tb Old PastB New V Tail)
as(z & fin & Next' & Pub & Fz & Safe);exists z,fin;exact(conj Next'(conj Pub(conj(eq_trans End Fz)(conj Room Safe)))).
Qed.
End Qz1546.

Module Qz1547.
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
Import Qz4f5 Qz1c6 Qz3 Qzdd1 Qz1 Qzd52 Qzdcd Qz1544 Qz1533 Qzd72 Qz18 Qzef Qz81 Qz54 Qz55 Qz88a Qzbfc Qz5 Qz4d Qz159 Qz49 Qz4f.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Definition delete_guard:prog 64:=If(Cmp asm.NotLower(Var Global(strlit "journal_n"))(Var Global(strlit "journal_cap")))
(Call(Some(None,None))(strlit "trap_with")[Const(n2w 5)]) Skip.
Lemma deletion_guard_has_room {F}(s t:state 64 F)cap:code s=guest_table ->
FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord cap) ->evaluate(delete_guard,s)=(None,t) ->
t=s /\exists n,FLOOKUP(globals s)(strlit "journal_n")=Some(ValWord n) /\w2n n<w2n cap.
Proof.
intros C Cap E;unfold delete_guard in E;rewrite evaluate_eqn in E;cbn[evaluate_body eval]in E;rewrite Cap in E.
destruct(FLOOKUP(globals s)(strlit "journal_n"))as[[[n]| |]|]eqn:N in E;try discriminate E.
destruct(word_lo n cap)eqn:B.
- assert(L:asm.word_cmp asm.NotLower n cap=false)by(change(negb(word_lo n cap)=false);now rewrite B).
cbn[ValWord]in E;rewrite L in E;change(evaluate(Skip,s)=(None,t))in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;injection E as <-;split;[reflexivity|exists n;split;[exact N|exact(proj1(WORD_LO n cap)B)]].
- assert(L:asm.word_cmp asm.NotLower n cap=true)by(change(negb(word_lo n cap)=true);now rewrite B).
cbn[ValWord]in E;rewrite L in E;exfalso;exact(trap_no_success s t _ None C E).
Qed.
Definition no_old_leaf:exp 64:=Cmp asm.Equal(RField 0(Var Local(strlit "old")))(Const(n2w 0)).
Definition journal_delete_work:=Seq delete_guard delete_after_guard.
Definition delete_if_missing:=If no_old_leaf (panLang.Return(Const(n2w 0))) Skip.
Lemma early_delete_exit_state {F} root(start s t:state 64 F)ret:
reached root start (Seq delete_if_missing journal_delete_work)s ->
evaluate(Seq delete_if_missing journal_delete_work,s)=(Some(panSem.Return ret),t) ->
state_frame t=state_frame s \/(reached root start journal_delete_work s /\evaluate(journal_delete_work,s)=(Some(panSem.Return ret),t)).
Proof.
intros At Run;rewrite evaluate_eqn in Run;cbn [evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(delete_if_missing,s))as[[r|]u]eqn:G in Run.
- injection Run as -> ->;left;rewrite evaluate_eqn in G;cbn [delete_if_missing evaluate_body]in G;destruct(eval s no_old_leaf)as[[[test]| |]|]in G;try discriminate G;destruct(negb _)in G;[rewrite(return_state _ _ _ _ G);reflexivity|rewrite evaluate_eqn in G;discriminate G].
- assert(U:u=s).
{ rewrite evaluate_eqn in G;cbn [delete_if_missing evaluate_body]in G;destruct(eval s no_old_leaf)as[[[test]| |]|]in G;try discriminate G;destruct(negb _)in G;rewrite evaluate_eqn in G;cbn [evaluate_body eval]in G;try congruence;destruct(_<=?_)in G;congruence. }
subst u;right;split;[eapply reached_child;[exact At|apply seq_right_run;exact G]|exact Run].
Qed.



Definition delete_body:=DecCall(strlit "old")(Comb[One;One])(strlit "htab_get")[Var Local(strlit "t");Var Local(strlit "key")](Seq delete_if_missing journal_delete_work).
Example journal_delete_shape:function_body guestFn_jdel=delete_body.
Proof. reflexivity. Qed.
Theorem jdel_publication_layout {F} root(start s t:state 64 F)hp log ret:
mapped s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->w2n log+journal_bytes<=dimword 64 ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) ->
reached root start (function_body guestFn_jdel)s ->evaluate(function_body guestFn_jdel,s)=(Some(panSem.Return ret),t) ->
memory_globals t=memory_globals s \/exists z fin next,
reached root start publish_delete z /\evaluate(publish_delete,z)=(Some(panSem.Return ret),fin) /\
state_frame t=state_frame fin /\aligned 3 next /\w2n hp<=w2n next<=w2n heap_limit /\
globals z=globals s |+(strlit "heap_ptr",ValWord next) /\memaddrs z=memaddrs s /\be z=be s /\
journal_write_frame s z hp next log /\
(forall k,List.In k [strlit "t";strlit "key"] ->FLOOKUP(locals z)k=FLOOKUP(locals s)k).
Proof.
intros M H Fit Bound J Cap At Run;rewrite journal_delete_shape in Run,At.
destruct(binding_returns_with_clock _ _ _ _ _ _ _ _ _ _ At Run)as(vs & pc & ls & sh & v & mid & last & Args & L & Enter & Get & Next & Body & End & Cl).
destruct(shaped_pair v(return_bind_width _ _ _ _ _ _ _ _ _ _ _ _ _ _ Run Args L Get))as(x & y & ->).
rewrite(proj1 M)in L;lazymatch type of Get with evaluate(_,?en)=_=>pose proof(arithmetic_reader_sound 8(strlit "htab_get")ltac:(vm_compute;reflexivity)vs pc ls sh L en mid _ (proj1 M)Get)as Data end.
injection Data as Mem Gl;lazymatch type of Body with evaluate(_,?st)=_=>set(b:=st)in * end.
assert(Mb:mapped b)by exact(mapped_preserved _ _ _ _ Get M).
assert(G:globals b=globals s)by exact Gl.
destruct(early_delete_exit_state root start b last ret Next Body)as[Early|(Visit & Work)].
- left;change(memory_globals(state_frame t)=memory_globals s);rewrite End,Early.
unfold memory_globals;change((memory mid,globals mid)=(memory s,globals s));now rewrite Mem,Gl.
- right;destruct(returning_sequence delete_guard delete_after_guard b last ret eq_refl Work)as(u & Guard & Tail).
destruct(deletion_guard_has_room b u (n2w journal_capacity)(proj1 Mb)ltac:(rewrite G;exact Cap)Guard)as(-> & n & N & Room).
assert(Path:reached root start delete_after_guard b)by(eapply reached_child;[exact Visit|apply seq_right_run;exact Guard]).
assert(Tab:exists tab,has_word b(strlit "t")tab).
{ destruct(returned_decl _ _ _ _ _ _ _ Tail)as(xv & z & Read & _);unfold journal_key_length in Read;cbn [increment eval extra.OPT_MMAP]in Read.
destruct(FLOOKUP(locals b)(strlit "t"))as[[[w]| |]|]eqn:Tb in Read;try discriminate Read;exists w;exact Tb. }
destruct Tab as(tab & Tb);assert(O:FLOOKUP(locals b)(strlit "old")=Some(panSem.RStruct[ValWord x;ValWord y]))by(unfold b;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(delete_before_increment_frame root start b last hp log n tab (Word x)(Word y) ret Mb ltac:(unfold heap_ptr_at;rewrite G;exact H) Fit ltac:(rewrite G;exact J) N Room Bound Tb O Path Tail)
as(z & fin & hp' & Seen & Pub & Last & _ & Align & Range & Names & Domain & Byte & Protect & Locals).
destruct(evaluate_invariants _ _ _ _ Get)as(D & _ & B & _).
exists z,fin,hp';split;[exact Seen|split;[exact Pub|split;[exact(eq_trans End Last)|]]].
split;[exact Align|split;[exact Range|split;[now rewrite Names,G|]]].
split;[rewrite Domain;exact D|split;[rewrite Byte;exact B|split]].
+ intros a Away Outside;rewrite(Protect a Away Outside);exact(f_equal(fun m=>m a)Mem).
+ intros k In;rewrite(Locals k ltac:(cbn[List.In]in *;tauto)).
destruct In as[<-|[<-|[]]];unfold b;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
Qed.
End Qz1547.

Module Qz1548.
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
Import Qz4f5 Qz1c6 Qz3 Qzdd1 Qz1 Qzd52 Qzdcd Qzdcb Qz18 Qzef Qz81 Qz54 Qzbfc Qz5 Qz159 Qz4f.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qz1533 Qz1547 Qz1544 Qzdd2 Qz1545 Qz1535 Qz1534 Qzdca Qz55 Qz68b Qz1466 Qzc08 Qz11ab Qzebc Qze1 Qz906 Qz682 Qzd4.
Theorem jdel_retains_rollback_history {F} root(start s t:state 64 F)hp log n tab addr ret outer prior:
mapped s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->w2n log+journal_bytes<=w2n hp ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) ->
FLOOKUP(globals s)(strlit "journal_n")=Some(ValWord n) ->has_word s(strlit "t")tab ->has_word s(strlit "key")addr ->
truncate_row s hp outer ->owned_terminal_table s(table_address outer)(n2w(table_bytes outer)*n2w 8)%w(registered_storage_table prior) ->
retained_journal_pointers s log(w2n n)outer prior ->reached root start(function_body guestFn_jdel)s ->
evaluate(function_body guestFn_jdel,s)=(Some(panSem.Return ret),t) ->
(memory_globals t=memory_globals s) \/exists z fin,reached root start publish_delete z /\evaluate(publish_delete,z)=(Some(panSem.Return ret),fin) /\state_frame t=state_frame fin /\w2n n<journal_capacity /\retained_journal_pointers z log(w2n n+1)outer prior.
Proof.
intros M H Fit Bound J Cap Count T K Row Owned Past At Run;rewrite journal_delete_shape in Run,At.
destruct(binding_returns_with_clock _ _ _ _ _ _ _ _ _ _ At Run)as(vs & pc & ls & sh & v & mid & last & Args & L & Enter & Get & Next & Body & End & Cl).
destruct(shaped_pair v(return_bind_width _ _ _ _ _ _ _ _ _ _ _ _ _ _ Run Args L Get))as(x & y & ->).
rewrite(proj1 M)in L;lazymatch type of Get with evaluate(_,?en)=_=>pose proof(arithmetic_reader_sound 8 (strlit "htab_get")ltac:(vm_compute;reflexivity) vs pc ls sh L en mid _ (proj1 M)Get)as Data end.
injection Data as Mem Gl;change(memory mid=memory s)in Mem;change(globals mid=globals s)in Gl.
lazymatch type of Body with evaluate(_,?st)=_=>set(b:=st)in * end.
assert(Mb:mapped b)by(exact(mapped_preserved _ _ _ _ Get M)).
assert(Old:FLOOKUP(locals b)(strlit "old")=Some(panSem.RStruct[ValWord x;ValWord y]))by(unfold b;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Early:state_frame last=state_frame b ->memory_globals t=memory_globals s).
{ intro Fm;change(memory_globals(state_frame t)=memory_globals s);rewrite End,Fm;change((memory mid,globals mid)=(memory s,globals s));rewrite Mem,Gl;reflexivity. }
destruct(classic(x=n2w 0))as[Zero|Positive].
{ left;apply Early;subst x;rewrite evaluate_eqn in Body;cbn[evaluate_body]in Body;rewrite fix_clock_evaluate,(evaluate_eqn delete_if_missing)in Body;
cbn[delete_if_missing no_old_leaf evaluate_body eval]in Body;rewrite Old in Body;rewrite(evaluate_eqn(panLang.Return _))in Body.
change((Some(panSem.Return(ValWord(n2w 0))),empty_locals b)=(Some(panSem.Return ret),last))in Body;injection Body as _ <-;reflexivity. }
destruct(early_delete_exit_state root start b last ret Next Body)as[Same|(Visit & Work)];[left;exact(Early Same)|right].
destruct(returning_sequence delete_guard delete_after_guard b last ret eq_refl Work)as(u & Guard & Tail).
assert(G:globals b=globals s)by(exact Gl).
destruct(deletion_guard_has_room b u (n2w journal_capacity)(proj1 Mb)ltac:(rewrite G;exact Cap)Guard)as(-> & observed & N & Room).
rewrite G,Count in N;injection N as <-;change(w2n n<journal_capacity)in Room.
assert(V:reached root start delete_after_guard b)by(eapply reached_child;[exact Visit|apply seq_right_run;exact Guard]).
assert(Tb:has_word b(strlit "t")tab)by(unfold b,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact T).
cbn[extra.OPT_MMAP eval]in Args;rewrite T,K in Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "htab_get")=Some([(strlit "t",One);(strlit "key",One)],(function_body guestFn_htab_get,Comb[One;One])))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Get with evaluate(_,?st)=_=>set(read:=st)in Get end.
assert(New:tab=table_address outer ->record_flag true(Word x)<>Word(n2w 0) ->exists ptr,Word y=Word ptr /\registered_storage_table prior ptr).
{ intros Eq;apply(journal_lookup_registered_value read mid hp outer prior tab addr x y true (proj1 M)eq_refl eq_refl
(truncate_row_frame s read hp outer eq_refl Row)ltac:(exact(owned_terminal_segments s read hp outer _ _ Row eq_refl ltac:(intros;reflexivity)Owned))Get ltac:(intros;exact Positive)ltac:(congruence)). }
assert(PastB:retained_journal_pointers b log(w2n n)outer prior).
{ unfold retained_journal_pointers,gas_cell;change(memory b)with(memory mid);rewrite Mem;exact Past. }
destruct(guarded_append_retains_history root start b last true publish_delete hp log n tab (Word x)(Word y)ret outer prior Mb
ltac:(unfold heap_ptr_at;rewrite G;exact H)Fit Bound ltac:(rewrite G;exact J)ltac:(rewrite G;exact Count)Room Tb Old PastB New V Tail)
as(z & fin & Next' & Pub & Fz & Safe);exists z,fin;exact(conj Next'(conj Pub(conj(eq_trans End Fz)(conj Room Safe)))).
Qed.
End Qz1548.

Module Qz1549.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz153f Qz1535 Qz8c Qzdcb Qz1533 Qz64f Qz64e Qze1 Qz81 Qz54 Qze3 Qz2ac Qz1e Qz18 Qzebc Qzc08 Qz159 Qz378 Qze97 Qz4a Qz5 Qz3 Qz1 Qz4f Qzd4 Qzd52.
Open Scope N_scope.
Definition journal_global_write(p:prog 64):=match p with Assign Global _ _=>true|_=>false end.
Definition journal_table_update f:=bool_decide(f=strlit "htab_set") ||bool_decide(f=strlit "htab_del").
Definition journal_control:=checked_frame_control journal_global_write journal_table_update.
Example journal_control_checked:journal_control publish_journal=true /\journal_control publish_delete=true /\journal_control(function_body guestFn_state_restore)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Definition journal_set_layout {F}(en:state 64 F)(log:word 64):=exists hp row key value,
truncate_row en hp row /\heap_ptr_at en hp /\w2n hp<=w2n heap_limit /\has_word en(strlit "t")(table_address row) /\
has_word en(strlit "key")key /\has_word en(strlit "value")value /\w2n log+journal_bytes<=w2n(table_address row) /\w2n log+journal_bytes<=w2n hp.
Definition journal_delete_layout {F}(en:state 64 F)(log:word 64):=exists hp row,
truncate_row en hp row /\has_word en(strlit "t")(table_address row) /\w2n log+journal_bytes<=w2n(table_address row).
Local Opaque evaluate guest_table guestAst.
Theorem journal_control_retains_pointers {F} root(start s t:state 64 F)p log count outer prior ret:
mapped start ->88<=w2n log ->count<=journal_capacity ->journal_control p=true ->
(forall en,reached root start(function_body guestFn_htab_set)en ->journal_set_layout en log) ->
(forall en,reached root start(function_body guestFn_htab_del)en ->journal_delete_layout en log) ->
reached root start p s ->evaluate(p,s)=(Some(panSem.Return ret),t) ->
retained_journal_pointers s log count outer prior ->retained_journal_pointers t log count outer prior.
Proof.
intros M Low Cap Check Sets Deletes At Run Past.
set(P:=fun u:state 64 F=>retained_journal_pointers u log count outer prior).
assert(Calls:returning_frame_calls root start P journal_table_update).
{ intros f vs body ls sh Allowed Lookup en fin rv Site Ev Hist.
unfold journal_table_update in Allowed;apply orb_true_iff in Allowed as[A|A];apply bool_decide_spec in A;subst f.
- assert(D:FLOOKUP guest_table(strlit "htab_set")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(function_body guestFn_htab_set,One)))by(vm_compute;reflexivity).
unfold lookup_code in Lookup;rewrite D in Lookup;destruct(_ && _)%bool in Lookup;[injection Lookup as <- _ _|discriminate Lookup].
destruct(Sets en Site)as(h & r & k & v & Row & H & Fit & T & K & V & Before & Top).
exact(setter_retains_journal en fin h r log count outer prior k v rv Row H Fit(path_mapped _ _ _ _ M Site)T K V Low Before Top Cap Hist Ev).
- assert(D:FLOOKUP guest_table(strlit "htab_del")=Some([(strlit "t",One);(strlit "key",One)],(function_body guestFn_htab_del,One)))by(vm_compute;reflexivity).
unfold lookup_code in Lookup;rewrite D in Lookup;destruct(_ && _)%bool in Lookup;[injection Lookup as <- _ _|discriminate Lookup].
destruct(Deletes en Site)as(h & r & Row & T & Before).
exact(deletion_retains_journal en fin h r log count outer prior rv Row(path_code _ _ (proj1 M)_ _ Site)T Before Cap Hist Ev). }
assert(Global:forall q,journal_global_write q=true ->normal_frame root start P q).
{ intros q CheckG;destruct q;try discriminate CheckG;destruct v;try discriminate CheckG.
intros en fin res Site Ev Good Hist;rewrite evaluate_eqn in Ev;cbn[evaluate_body]in Ev.
destruct(eval en e)as[x|]in Ev;[destruct(is_valid_value _ _ _ _)in Ev|];injection Ev as _ <-;exact Hist. }
exact(checked_normal_frame_control root start P(proj1 M)journal_global_write journal_table_update Calls Global p Check s t _ At Run Logic.I Past).
Qed.
End Qz1549.

Module Qz154a.
Import Base Classical.
Import words.
Import lemmas.
Import string.
Import finite_map.
Import extra.
Import mlstring.
Import panLang.
Import panSem.

Import Ast.
Import Qzd4 Qz8c Qz1 Qz5 Qz3 Qz81 Qzdcb Qzdca Qz1535 Qz1466 Qzc08.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import alignment.
Import Qz1538 Qz1ba Qz18 Qz1467 Qz11aa Qzebc Qz68b Qz683 Qz66e Qz158 Qz4f Qz4a Qz378 Qz1464 Qz2ac Qzc06 Qz159 Qz11ab Qz54 Qzed5 Qzc09 Qzc0c.
Import Qz63e Qz662 Qz663 Qzf13 Qz670 Qz153c Qz675 Qz1475.
Import Qz153e.
Definition retained_journal_keys {F}(s:state 64 F)log count hp outer:=forall i,w2n i<count ->
gas_cell s(journal_slot log i)0=Word(table_address outer) ->exists key,
gas_cell s(journal_slot log i)8=Word key /\journal_key_region hp outer key.
Lemma retained_keys_empty {F}(s:state 64 F)log hp outer:retained_journal_keys s log 0 hp outer.
Proof. intros i Below;lia. Qed.
Lemma retained_keys_transport {F}(s t:state 64 F)log count oldcount hp next outer row:
count<=oldcount ->table_address row=table_address outer ->
(forall i off,w2n i<count ->(off=0 \/off=8) ->gas_cell t(journal_slot log i)off=gas_cell s(journal_slot log i)off) ->
(forall key,journal_key_region hp outer key ->journal_key_region next row key) ->
retained_journal_keys s log oldcount hp outer ->retained_journal_keys t log count next row.
Proof.
intros Bound Id Frame Move Hist i I Target;rewrite Id,(Frame i 0 I(or_introl eq_refl))in Target.
destruct(Hist i ltac:(lia) Target)as(key & K & Region);exists key;split;[rewrite(Frame i 8 I(or_intror eq_refl));exact K|exact(Move key Region)].
Qed.
End Qz154a.

Module Qz154b.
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
Import Qz1 Qz150 Qzd52 Qzd72 Qzdcc Qzdcb Qzdca Qze0 Qz18 Qz81 Qz54 Qz5 Qz4d Qz159 Qz4f.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qz1534 Qz1535 Qzdcd Qz1544 Qz1533 Qz1466 Qzc08 Qzd4 Qz4a.
Import Qz1545 Qz153e Qz154a Qzebc Qz5ad Qz189 Qz184 Qz67.
Lemma journal_lookup_key_width {F}(s:state 64 F)hp row bytes:
truncate_row s hp row ->has_word s(strlit "t")(table_address row) ->eval s journal_key_length=Some(ValWord bytes) ->
w2n bytes=table_bytes row.
Proof.
intros((_ & Wide & _ & _ & _ & _ & _ & _ & pos & z & ls & free & Lay & _) & _)T Read.
destruct Lay as(_ & _ & _ & _ & _ & (_ & Size) & _).
unfold journal_key_length in Read;cbn[increment eval extra.OPT_MMAP]in Read;rewrite T in Read.
change(mem_load One(table_address row+(n2w 0+n2w 0))%w(memaddrs s)(memory s)(structs s)=Some(ValWord bytes))in Read.
rewrite(proj1 WORD_ADD_0)in Read;cbn[mem_load mem_load_f]in Read;destruct(classical_dec _)in Read;[|discriminate Read].
unfold gas_cell in Size;rewrite Size in Read;injection Read as <-;destruct Wide as[[->|[->|[->| ->]]]| ->];reflexivity.
Qed.
Theorem guarded_append_retains_keys {F} root(start s t:state 64 F)deleting tail hp log n tab flag old ret outer:
mapped s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->w2n log+journal_bytes<=w2n hp ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_n")=Some(ValWord n) ->
w2n n<journal_capacity ->has_word s(strlit "t")tab ->FLOOKUP(locals s)(strlit "old")=Some(panSem.RStruct[Val flag;Val old]) ->
aligned 3 hp ->truncate_row s hp outer ->retained_journal_keys s log(w2n n)hp outer ->
reached root start(guarded_storage_append deleting tail)s ->evaluate(guarded_storage_append deleting tail,s)=(Some(panSem.Return ret),t) ->
exists bytes z fin,eval s journal_key_length=Some(ValWord bytes) /\reached root start tail z /\evaluate(tail,z)=(Some(panSem.Return ret),fin) /\state_frame t=state_frame fin /\w2n hp+w2n bytes<=w2n(heap_next hp bytes)<=w2n heap_limit /\heap_ptr_at z(heap_next hp bytes) /\retained_journal_keys z log(w2n n+1)(heap_next hp bytes)outer.
Proof.
intros M H Fit LogEnd J N Room T O Align Row Past At Run.
unfold guarded_storage_append in At,Run.
destruct(returning_declaration _ _ _ _ _ _ _ _ _ At Run)as(v & last & Read & Sh & Visit & Ev).
destruct(returned_decl _ _ _ _ _ _ _ Run)as(w & u & Read' & Ev' & ->);rewrite Read in Read';injection Read' as <-;rewrite Ev in Ev';injection Ev' as <-.
destruct v as[[bytes]| |];try discriminate Sh;set(en:=set_var(strlit "klen")(ValWord bytes)s)in *.
destruct(copied_key_continuation_frame _ root start en last hp bytes ret M H Fit ltac:(apply bind_same) Visit Ev)
as(mid & done_ & Record & Body & Frame & Cl & L & (G & W) & D & B & Span & Top).
assert(Jm:FLOOKUP(globals mid)(strlit "journal")=Some(ValWord log))by(rewrite G,FLOOKUP_UPDATE;exact J).
assert(Nm:FLOOKUP(globals mid)(strlit "journal_n")=Some(ValWord n))by(rewrite G,FLOOKUP_UPDATE;exact N).
assert(Tm:FLOOKUP(locals mid)(strlit "t")=Some(ValWord tab))by(rewrite L;unfold en;cbn[set_var set_locals locals];repeat rewrite FLOOKUP_UPDATE;exact T).
assert(K:FLOOKUP(locals mid)(strlit "kc")=Some(ValWord hp))by(rewrite L,FLOOKUP_UPDATE;reflexivity).
assert(Om:FLOOKUP(locals mid)(strlit "old")=Some(panSem.RStruct[Val flag;Val old]))by(rewrite L;unfold en;cbn[set_var set_locals locals];repeat rewrite FLOOKUP_UPDATE;exact O).
assert(Bound:w2n log+journal_bytes<=dimword 64)by(pose proof(w2n_lt hp);lia).
assert(Word:forall i off,w2n i<w2n n ->off+8<=32 ->gas_cell mid(journal_slot log i)off=gas_cell s(journal_slot log i)off).
{ intros i off In Size;destruct(journal_slot_range log i ltac:(lia)Bound)as(Pos & End).
unfold gas_cell;apply W;left;rewrite frame_slot_offset by lia;lia. }
destruct(published_journal_payload root start mid done_ deleting tail log n (panSem.Word tab)(panSem.Word hp)flag old ret
Jm Nm Room Bound Tm K Om Record Body)as(z & fin & Next & Pub & Fz & Names & (Target & Copy & _ ) & Keep).
exists bytes,z,fin;refine(conj Read(conj Next(conj Pub(conj(eq_trans Frame Fz)(conj(conj Span Top)(conj _ _)))))).
{ unfold heap_ptr_at;rewrite Names,G,FLOOKUP_UPDATE;reflexivity. }
intros i Below Match;destruct(N.lt_ge_cases(w2n i)(w2n n))as[Lt|Ge].
- rewrite(Keep i 0 Lt ltac:(lia)),(Word i 0 Lt ltac:(lia))in Match.
destruct(Past i Lt Match)as(key & K0 & Reg);exists key;split.
+ rewrite(Keep i 8 Lt ltac:(lia)),(Word i 8 Lt ltac:(lia));exact K0.
+ exact(journal_key_region_grow hp outer key(heap_next hp bytes)Reg ltac:(lia)).
- assert(Eq:i=n)by(apply w2n_11;lia);subst i;rewrite Target in Match;injection Match as Id.
exists hp;split;[exact Copy|];apply(newly_copied_journal_key s hp outer (heap_next hp bytes) Row Align).
+ unfold heap_next;apply aligned_align.
+ rewrite Id in T;rewrite <-(journal_lookup_key_width s hp outer bytes Row T Read);exact Span.
Qed.
End Qz154b.

Module Qz154c.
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
Import Qz4f5 Qz1c6 Qz3 Qzdd1 Qz1 Qzd52 Qzdcd Qzdcb Qz18 Qzef Qz81 Qz54 Qzbfc Qz5 Qz159 Qz4f.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qzdd2 Qz1545 Qz1535 Qz1534 Qzdca Qz68b Qz1466 Qzc08 Qz11ab Qzebc Qze1 Qz906 Qz682 Qzd4.
Import Qz154a Qz154b.
Theorem jset_records_copied_keys {F} root(start s t:state 64 F)hp log n tab ret outer:
mapped s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->w2n log+journal_bytes<=w2n hp ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) ->
FLOOKUP(globals s)(strlit "journal_n")=Some(ValWord n) ->has_word s(strlit "t")tab ->
truncate_row s hp outer ->aligned 3 hp ->
retained_journal_keys s log(w2n n)hp outer ->reached root start(function_body guestFn_jset)s ->
evaluate(function_body guestFn_jset,s)=(Some(panSem.Return ret),t) ->
exists top z fin,reached root start publish_journal z /\evaluate(publish_journal,z)=(Some(panSem.Return ret),fin) /\state_frame t=state_frame fin /\w2n n<journal_capacity /\w2n hp<=w2n top<=w2n heap_limit /\aligned 3 top /\heap_ptr_at z top /\retained_journal_keys z log(w2n n+1)top outer.
Proof.
intros M H Fit Bound J Cap Count T Row Al Past At Run;rewrite journal_set_shape in Run,At.
destruct(binding_returns_with_clock _ _ _ _ _ _ _ _ _ _ At Run)as(vs & pc & ls & sh & v & mid & last & Args & L & Enter & Get & Next & Body & End & Cl).
destruct(shaped_pair v(return_bind_width _ _ _ _ _ _ _ _ _ _ _ _ _ _ Run Args L Get))as(x & y & ->).
rewrite(proj1 M)in L;lazymatch type of Get with evaluate(_,?en)=_=>pose proof(arithmetic_reader_sound 8 (strlit "htab_get")ltac:(vm_compute;reflexivity) vs pc ls sh L en mid _ (proj1 M)Get)as Data end.
injection Data as Mem Gl;change(memory mid=memory s)in Mem;change(globals mid=globals s)in Gl.
lazymatch type of Body with evaluate(_,?st)=_=>set(b:=st)in * end.
assert(Mb:mapped b)by(exact(mapped_preserved _ _ _ _ Get M)).
destruct(returning_sequence journal_guard journal_after_guard b last ret eq_refl Body)as(u & Guard & Tail).
assert(G:globals b=globals s)by(exact Gl).
destruct(guard_has_room b u (n2w journal_capacity)(proj1 Mb)ltac:(rewrite G;exact Cap)Guard)as(-> & observed & N & Room).
rewrite G,Count in N;injection N as <-;change(w2n n<journal_capacity)in Room.
assert(V:reached root start journal_after_guard b)by(eapply reached_child;[exact Next|apply seq_right_run;exact Guard]).
assert(Tb:has_word b(strlit "t")tab)by(unfold b,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact T).
assert(Old:FLOOKUP(locals b)(strlit "old")=Some(panSem.RStruct[ValWord x;ValWord y]))by(unfold b;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(PastB:retained_journal_keys b log(w2n n)hp outer).
{ unfold retained_journal_keys,gas_cell;change(memory b)with(memory mid);rewrite Mem;exact Past. }
destruct(evaluate_invariants _ _ _ _ Get)as(Dom & _ & Byte & _).
assert(Rb:truncate_row b hp outer)by(exact(truncate_row_data s b hp outer Mem Dom Byte Row)).
destruct(guarded_append_retains_keys root start b last false publish_journal hp log n tab (Word x)(Word y)ret outer Mb
ltac:(unfold heap_ptr_at;rewrite G;exact H)Fit Bound ltac:(rewrite G;exact J)ltac:(rewrite G;exact Count)Room Tb Old Al Rb PastB V Tail)
as(bytes & z & fin & _ & Next' & Pub & Fz & Range & Heap & Safe).
exists (heap_next hp bytes),z,fin;refine(conj Next'(conj Pub(conj(eq_trans End Fz)(conj Room(conj _ (conj _ (conj Heap Safe))))))).
- lia.
- unfold heap_next;apply aligned_align.
Qed.
End Qz154c.

Module Qz154d.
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
Import Qz4f5 Qz1c6 Qz3 Qzdd1 Qz1 Qzd52 Qzdcd Qzdcb Qz18 Qzef Qz81 Qz54 Qzbfc Qz5 Qz159 Qz4f.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qz1533 Qz1547 Qz1544 Qzdd2 Qz1545 Qz1535 Qz1534 Qzdca Qz55 Qz68b Qz1466 Qzc08 Qz11ab Qzebc Qze1 Qz906 Qz682 Qzd4.
Import Qz154a Qz154b.
Theorem jdel_records_copied_keys {F} root(start s t:state 64 F)hp log n tab ret outer:
mapped s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->w2n log+journal_bytes<=w2n hp ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) ->
FLOOKUP(globals s)(strlit "journal_n")=Some(ValWord n) ->has_word s(strlit "t")tab ->
truncate_row s hp outer ->aligned 3 hp ->
retained_journal_keys s log(w2n n)hp outer ->reached root start(function_body guestFn_jdel)s ->
evaluate(function_body guestFn_jdel,s)=(Some(panSem.Return ret),t) ->
(memory_globals t=memory_globals s) \/exists top z fin,reached root start publish_delete z /\evaluate(publish_delete,z)=(Some(panSem.Return ret),fin) /\state_frame t=state_frame fin /\w2n n<journal_capacity /\w2n hp<=w2n top<=w2n heap_limit /\aligned 3 top /\heap_ptr_at z top /\retained_journal_keys z log(w2n n+1)top outer.
Proof.
intros M H Fit Bound J Cap Count T Row Al Past At Run;rewrite journal_delete_shape in Run,At.
destruct(binding_returns_with_clock _ _ _ _ _ _ _ _ _ _ At Run)as(vs & pc & ls & sh & v & mid & last & Args & L & Enter & Get & Next & Body & End & Cl).
destruct(shaped_pair v(return_bind_width _ _ _ _ _ _ _ _ _ _ _ _ _ _ Run Args L Get))as(x & y & ->).
rewrite(proj1 M)in L;lazymatch type of Get with evaluate(_,?en)=_=>pose proof(arithmetic_reader_sound 8 (strlit "htab_get")ltac:(vm_compute;reflexivity) vs pc ls sh L en mid _ (proj1 M)Get)as Data end.
injection Data as Mem Gl;change(memory mid=memory s)in Mem;change(globals mid=globals s)in Gl.
lazymatch type of Body with evaluate(_,?st)=_=>set(b:=st)in * end.
assert(Mb:mapped b)by(exact(mapped_preserved _ _ _ _ Get M)).
assert(Old:FLOOKUP(locals b)(strlit "old")=Some(panSem.RStruct[ValWord x;ValWord y]))by(unfold b;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Early:state_frame last=state_frame b ->memory_globals t=memory_globals s).
{ intro Fm;change(memory_globals(state_frame t)=memory_globals s);rewrite End,Fm;change((memory mid,globals mid)=(memory s,globals s));rewrite Mem,Gl;reflexivity. }
destruct(classic(x=n2w 0))as[Zero|Positive].
{ left;apply Early;subst x;rewrite evaluate_eqn in Body;cbn[evaluate_body]in Body;rewrite fix_clock_evaluate,(evaluate_eqn delete_if_missing)in Body;
cbn[delete_if_missing no_old_leaf evaluate_body eval]in Body;rewrite Old in Body;rewrite(evaluate_eqn(panLang.Return _))in Body.
change((Some(panSem.Return(ValWord(n2w 0))),empty_locals b)=(Some(panSem.Return ret),last))in Body;injection Body as _ <-;reflexivity. }
destruct(early_delete_exit_state root start b last ret Next Body)as[Same|(Visit & Work)];[left;exact(Early Same)|right].
destruct(returning_sequence delete_guard delete_after_guard b last ret eq_refl Work)as(u & Guard & Tail).
assert(G:globals b=globals s)by(exact Gl).
destruct(deletion_guard_has_room b u (n2w journal_capacity)(proj1 Mb)ltac:(rewrite G;exact Cap)Guard)as(-> & observed & N & Room).
rewrite G,Count in N;injection N as <-;change(w2n n<journal_capacity)in Room.
assert(V:reached root start delete_after_guard b)by(eapply reached_child;[exact Visit|apply seq_right_run;exact Guard]).
assert(Tb:has_word b(strlit "t")tab)by(unfold b,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact T).
assert(PastB:retained_journal_keys b log(w2n n)hp outer).
{ unfold retained_journal_keys,gas_cell;change(memory b)with(memory mid);rewrite Mem;exact Past. }
destruct(evaluate_invariants _ _ _ _ Get)as(Dom & _ & Byte & _).
assert(Rb:truncate_row b hp outer)by(exact(truncate_row_data s b hp outer Mem Dom Byte Row)).
destruct(guarded_append_retains_keys root start b last true publish_delete hp log n tab (Word x)(Word y)ret outer Mb
ltac:(unfold heap_ptr_at;rewrite G;exact H)Fit Bound ltac:(rewrite G;exact J)ltac:(rewrite G;exact Count)Room Tb Old Al Rb PastB V Tail)
as(bytes & z & fin & _ & Next' & Pub & Fz & Range & Heap & Safe).
exists (heap_next hp bytes),z,fin;refine(conj Next'(conj Pub(conj(eq_trans End Fz)(conj Room(conj _ (conj _ (conj Heap Safe))))))).
- lia.
- unfold heap_next;apply aligned_align.
Qed.
End Qz154d.

Module Qz154e.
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
Import Qz4f5 Qz1c6 Qz3 Qzdd1 Qz1 Qzd52 Qzdcd Qzdcb Qz18 Qzef Qz81 Qz54 Qzbfc Qz5 Qz159 Qz4f.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qzdd2 Qz1545 Qz1535 Qz1534 Qzdca Qz68b Qz1466 Qzc08 Qz11ab Qzebc Qze1 Qz906 Qz682 Qzd4.
Import Qz1546 Qz1548 Qz1549 Qz2ac Qze3 Qz55 Qz1533.
Definition ordered_journal_updates {F} root(s:state 64 F)log:=
(forall en,reached root s(function_body guestFn_htab_set)en ->journal_set_layout en log) /\
(forall en,reached root s(function_body guestFn_htab_del)en ->journal_delete_layout en log).
Theorem returning_jset_rollback_history {F}(s t:state 64 F)hp log n tab addr ret outer prior:
mapped s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->w2n log+journal_bytes<=w2n hp ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) ->
FLOOKUP(globals s)(strlit "journal_n")=Some(ValWord n) ->has_word s(strlit "t")tab ->has_word s(strlit "key")addr ->
truncate_row s hp outer ->owned_terminal_table s(table_address outer)(n2w(table_bytes outer)*n2w 8)%w(registered_storage_table prior) ->
retained_journal_pointers s log(w2n n)outer prior ->88<=w2n log ->ordered_journal_updates (function_body guestFn_jset)s log ->
evaluate(function_body guestFn_jset,s)=(Some(panSem.Return ret),t) ->
retained_journal_pointers t log(w2n n+1)outer prior.
Proof.
intros M H Fit Bound J Cap Count T K Row Owned Past Low (Sets & Deletes) Run.
destruct(jset_retains_rollback_history (function_body guestFn_jset) s s t hp log n tab addr ret outer prior M H Fit Bound J Cap Count T K Row Owned Past(reached_root _ _)Run)
as(z & fin & At & Pub & Frame & Room & Hist).
pose proof(journal_control_retains_pointers (function_body guestFn_jset)s z fin publish_journal log(w2n n+1) outer prior ret
M Low ltac:(lia) (proj1 journal_control_checked) Sets Deletes At Pub Hist)as Final.
change(retained_journal_pointers (state_frame t) log(w2n n+1)outer prior);rewrite Frame;exact Final.
Qed.
Theorem returning_jdel_rollback_history {F}(s t:state 64 F)hp log n tab addr ret outer prior:
mapped s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->w2n log+journal_bytes<=w2n hp ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) ->
FLOOKUP(globals s)(strlit "journal_n")=Some(ValWord n) ->has_word s(strlit "t")tab ->has_word s(strlit "key")addr ->
truncate_row s hp outer ->owned_terminal_table s(table_address outer)(n2w(table_bytes outer)*n2w 8)%w(registered_storage_table prior) ->
retained_journal_pointers s log(w2n n)outer prior ->88<=w2n log ->ordered_journal_updates (function_body guestFn_jdel)s log ->
evaluate(function_body guestFn_jdel,s)=(Some(panSem.Return ret),t) ->
(memory_globals t=memory_globals s) \/retained_journal_pointers t log(w2n n+1)outer prior.
Proof.
intros M H Fit Bound J Cap Count T K Row Owned Past Low (Sets & Deletes) Run.
destruct(jdel_retains_rollback_history (function_body guestFn_jdel) s s t hp log n tab addr ret outer prior M H Fit Bound J Cap Count T K Row Owned Past(reached_root _ _)Run)
as[Same|(z & fin & At & Pub & Frame & Room & Hist)];[left;exact Same|right].
pose proof(journal_control_retains_pointers (function_body guestFn_jdel)s z fin publish_delete log(w2n n+1) outer prior ret
M Low ltac:(lia) (proj1(proj2 journal_control_checked)) Sets Deletes At Pub Hist)as Final.
change(retained_journal_pointers (state_frame t) log(w2n n+1)outer prior);rewrite Frame;exact Final.
Qed.
End Qz154e.

Module Qz154f.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz153f Qz1535 Qz8c Qzdcb Qz1533 Qz64f Qz64e Qze1 Qz81 Qz54 Qze3 Qz2ac Qz1e Qz18 Qzebc Qzc08 Qz159 Qz378 Qze97 Qz4a Qz5 Qz3 Qz1 Qz4f Qzd4 Qzd52.
Open Scope N_scope.
Import Qz1549 Qz670 Qz153c Qz10bf Qze9a.
Local Opaque evaluate guest_table guestAst.
Theorem journal_control_frames_record_word {F} root(start s t:state 64 F)p log x ret:
mapped start ->88<=w2n log ->contained_word log journal_bytes x ->journal_control p=true ->
(forall en,reached root start(function_body guestFn_htab_set)en ->journal_set_layout en log) ->
(forall en,reached root start(function_body guestFn_htab_del)en ->journal_delete_layout en log) ->
reached root start p s ->evaluate(p,s)=(Some(panSem.Return ret),t) ->
memory t x=memory s x.
Proof.
intros M Low Cell Check Sets Deletes At Run.
set(P:=fun u:state 64 F=>memory u x=memory s x).
assert(Calls:returning_frame_calls root start P journal_table_update).
{ intros f vs body ls sh Allowed Lookup en fin rv Site Ev Hist.
unfold journal_table_update in Allowed;apply orb_true_iff in Allowed as[A|A];apply bool_decide_spec in A;subst f.
- assert(D:FLOOKUP guest_table(strlit "htab_set")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(function_body guestFn_htab_set,One)))by(vm_compute;reflexivity).
unfold lookup_code in Lookup;rewrite D in Lookup;destruct(_ && _)%bool in Lookup;[injection Lookup as <- _ _|discriminate Lookup].
destruct(Sets en Site)as(h & r & k & v & Row & H & Fit & T & K & V & Before & Top).
unfold P in *;rewrite <-Hist;apply(separated_row_set_word en fin h r k v rv x(proj1 Row)H Fit(path_mapped _ _ _ _ M Site)T K V Ev).
exists log,journal_bytes;refine(conj Low(conj _ (conj Top(conj _ Cell)))).
+ change(24<=16777216);lia.
+ exact(proj1(apart_as_segments _ r)(earlier_region_apart en h r log journal_bytes Row Before) _ _ (conj eq_refl eq_refl)).
- assert(D:FLOOKUP guest_table(strlit "htab_del")=Some([(strlit "t",One);(strlit "key",One)],(function_body guestFn_htab_del,One)))by(vm_compute;reflexivity).
unfold lookup_code in Lookup;rewrite D in Lookup;destruct(_ && _)%bool in Lookup;[injection Lookup as <- _ _|discriminate Lookup].
destruct(Deletes en Site)as(h & r & Row & T & Before).
unfold P in *;rewrite <-Hist;apply(runtime_delete_writes en fin r h rv(proj1 Row)(path_code _ _ (proj1 M)_ _ Site)T Ev).
intros(b & len & Seg & Start & End);pose proof(earlier_region_apart en h r log journal_bytes Row Before log journal_bytes b len(conj eq_refl eq_refl)Seg)as Apart.
unfold contained_word in Cell;unfold segment_apart in Apart;destruct Apart;lia. }
assert(Global:forall q,journal_global_write q=true ->normal_frame root start P q).
{ intros q CheckG;destruct q;try discriminate CheckG;destruct v;try discriminate CheckG.
intros en fin res Site Ev Good Hist;rewrite evaluate_eqn in Ev;cbn[evaluate_body]in Ev.
destruct(eval en e)as[value|]in Ev;[destruct(is_valid_value _ _ _ _)in Ev|];injection Ev as _ <-;exact Hist. }
exact(checked_normal_frame_control root start P(proj1 M)journal_global_write journal_table_update Calls Global p Check s t _ At Run Logic.I eq_refl).
Qed.
End Qz154f.

Module Qz1550.
Import Base Classical.
Import words.
Import lemmas.
Import string.
Import finite_map.
Import extra.
Import mlstring.
Import panLang.
Import panSem.

Import Ast.
Import Qzd4 Qz8c Qz1 Qz5 Qz3 Qz81 Qzdcb Qzdca Qz1535 Qz1466 Qzc08.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qz1537 Qz1536 Qz1ba Qz54 Qz8f Qz890.
Theorem restore_physical_table_update {F}(s t:state 64 F)log n:
code s=guest_table ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)journal_key=Some(ValWord n) ->
0<w2n n ->evaluate(journal_body,s)=(None,t) ->
let i:=(n-n2w 1)%w in let slot:=journal_slot log i in exists en fin rv,
FLOOKUP(locals en)(strlit "t")=Some(Val(gas_cell s slot 0)) /\FLOOKUP(locals en)(strlit "key")=Some(Val(gas_cell s slot 8)) /\
state_frame en=state_frame(set_global journal_key(ValWord i)s) /\state_frame t=state_frame fin /\
((reached journal_body s(function_body guestFn_htab_del)en /\evaluate(function_body guestFn_htab_del,en)=(Some(panSem.Return rv),fin)) \/
(reached journal_body s(function_body guestFn_htab_set)en /\evaluate(function_body guestFn_htab_set,en)=(Some(panSem.Return rv),fin) /\
FLOOKUP(locals en)(strlit "value")=Some(Val(gas_cell s slot 24)))).
Proof.
intros C J N Pos Run i slot.
destruct(selected_restore_record s t log n J N Pos Run)as(st & last & Below & R & T & K & Mem & Code & Initial & Names & At & Choice & Exit).
fold i slot in R,T,K,Initial;rewrite evaluate_eqn in Choice;cbn[undo_dispatch evaluate_body]in Choice;destruct(eval st undo_guard)as[[[test]| |]|]eqn:G in Choice;try discriminate Choice.
pose proof(branch_run undo_guard undo_set undo_delete st test G)as Branch;destruct(negb(bool_decide(test=n2w 0)))eqn:Flag in Branch,Choice.
- destruct(ordinary_call_exit _ _ _ _ _ Choice Logic.I)as(vs & body & ls & rt & rv & fin & Args & Look & Ev & _ & ->).
assert(Enter:Qz81.entry_call st(strlit "htab_set")undo_args body ls rt)by(exists vs;exact(conj Args(conj Look(returned_discard_has_clock _ _ _ _ Choice)))).
assert(Site:reached journal_body s body(set_locals ls(dec_clock st)))by(eapply reached_child;[eapply reached_child;[exact At|exact Branch]|eapply called_run;exact Enter]).
unfold undo_args in Args;cbn[extra.OPT_MMAP]in Args;change(eval st(Var Local(strlit "t")))with(FLOOKUP(locals st)(strlit "t"))in Args;
change(eval st(Var Local(strlit "key")))with(FLOOKUP(locals st)(strlit "key"))in Args;rewrite T,K in Args.
destruct(eval st(undo_field 24))as[v|]eqn:E in Args;[|discriminate Args];rewrite(undo_field_read st slot 24 v R E)in Args;unfold gas_cell in Args;rewrite Mem in Args;injection Args as <-.
assert(D:FLOOKUP guest_table(strlit "htab_set")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(function_body guestFn_htab_set,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite Code,C,D in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Ev with evaluate(_,?en)=_=>exists en,fin,rv end;exact(conj eq_refl(conj eq_refl(conj Initial(conj Exit(or_intror(conj Site(conj Ev eq_refl))))))).
- destruct(ordinary_call_exit _ _ _ _ _ Choice Logic.I)as(vs & body & ls & rt & rv & fin & Args & Look & Ev & _ & ->).
assert(Enter:Qz81.entry_call st(strlit "htab_del")[Var Local(strlit "t");Var Local(strlit "key")]body ls rt)by(exists vs;exact(conj Args(conj Look(returned_discard_has_clock _ _ _ _ Choice)))).
assert(Site:reached journal_body s body(set_locals ls(dec_clock st)))by(eapply reached_child;[eapply reached_child;[exact At|exact Branch]|eapply called_run;exact Enter]).
cbn[extra.OPT_MMAP eval]in Args;rewrite T,K in Args;injection Args as <-.
assert(D:FLOOKUP guest_table(strlit "htab_del")=Some([(strlit "t",One);(strlit "key",One)],(function_body guestFn_htab_del,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite Code,C,D in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Ev with evaluate(_,?en)=_=>exists en,fin,rv end;exact(conj eq_refl(conj eq_refl(conj Initial(conj Exit(or_introl(conj Site Ev)))))).
Qed.
End Qz1550.

Module Qz1551.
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
Import Qz18 Qz8c Qz184 Qz158 Qz680 Qze1 Qz4d Qz67 Qz4a Qz55 Qz4f5 Qz82 Qz3 Qz5 Qz67e Qz150 Qz1 Qzd4.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz81 Qz1e Qze3 Qz69f Qz5f3 Qz479 Qz54 Qz42 Qz8f Qz8b8.
Import Qzd73 Qz679 Qzf0 Qzdc9 Qze0 Qz890 Qz173 Qz1c6 Qz4d Qz3b8.
Import Qz677 Qzd52 Qz378 Qz4a Qz4f Qz51.
Import Qzdca Qz1533 Qzdcb.
Import Qz1534 Qzc08 Qz1466 Qzc09 Qzc0c.

Import Qz1550 Qz1ba.
Local Opaque guestAst.
Definition journal_targets {F}(s:state 64 F) log count (allowed:word 64 -> word 64 -> Prop):=
forall i,w2n i<count ->exists tab key old,
gas_cell s(journal_slot log i)0=Word tab /\gas_cell s(journal_slot log i)8=Word key /\
gas_cell s(journal_slot log i)24=Word old /\allowed tab key.

Lemma journal_targets_empty {F}(s:state 64 F) log A:journal_targets s log 0 A.
Proof. intros i I;lia. Qed.

Theorem journal_targets_append {F} root(start s t:state 64 F) deleting tail log n tab key flag old ret A:
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_n")=Some(ValWord n) ->
w2n n<journal_capacity ->w2n log+journal_bytes<=dimword 64 ->
has_word s(strlit "t")tab ->has_word s(strlit "kc")key ->
FLOOKUP(locals s)(strlit "old")=Some(panSem.RStruct[Val flag;ValWord old]) ->
journal_targets s log(w2n n) A ->A tab key ->
reached root start(journal_append_record deleting tail)s ->evaluate(journal_append_record deleting tail,s)=(Some(panSem.Return ret),t) ->
exists z fin,reached root start tail z /\evaluate(tail,z)=(Some(panSem.Return ret),fin) /\state_frame t=state_frame fin /\
globals z=globals s /\journal_targets z log(w2n n+1) A.
Proof.
intros J N Cap Room T K O Hist Good Site Run.
destruct(published_journal_payload _ _ _ _ _ _ _ _ _ _ _ _ _ J N Cap Room T K O Site Run)
as(z & fin & Z & Ev & Exit & G & (Tab & Key & Flag & Old) & Frame).
exists z,fin;refine(conj Z(conj Ev(conj Exit(conj G _)))).
intros i Below;destruct(classic(i=n))as[->|Ne].
- exists tab,key,old;auto.
- assert(Lt:w2n i<w2n n)by(assert(w2n i<>w2n n)by(intro E;apply Ne;rewrite <-(n2w_w2n i),<-(n2w_w2n n);now rewrite E);lia).
destruct(Hist i Lt)as(a & k & v & H1 & H2 & H3 & H4).
exists a,k,v;rewrite !(Frame i _ Lt) by lia;auto.
Qed.
End Qz1551.

Module Qz1552.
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
Import Qz1 Qz150 Qzd52 Qzd72 Qzdcc Qzdcb Qzdca Qze0 Qz18 Qz81 Qz54 Qz5 Qz4d Qz159 Qz4f.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qz1534 Qz1535 Qzdcd Qz1544 Qz1533 Qz1466 Qzc08 Qzd4 Qz4a.
Import Qz1545 Qz153e Qz154a Qzebc Qz5ad Qz189 Qz184 Qz67.
Import Qz1551.
Theorem guarded_append_targets {F} root(start s t:state 64 F)deleting tail hp log n tab flag (old:word 64) ret (A:word 64 -> word 64 -> Prop):
mapped s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->w2n log+journal_bytes<=w2n hp ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_n")=Some(ValWord n) ->
w2n n<journal_capacity ->has_word s(strlit "t")tab ->FLOOKUP(locals s)(strlit "old")=Some(panSem.RStruct[Val flag;ValWord old]) ->
A tab hp ->journal_targets s log(w2n n) A ->
reached root start(guarded_storage_append deleting tail)s ->evaluate(guarded_storage_append deleting tail,s)=(Some(panSem.Return ret),t) ->
exists bytes z fin,eval s journal_key_length=Some(ValWord bytes) /\reached root start tail z /\evaluate(tail,z)=(Some(panSem.Return ret),fin) /\state_frame t=state_frame fin /\w2n hp+w2n bytes<=w2n(heap_next hp bytes)<=w2n heap_limit /\heap_ptr_at z(heap_next hp bytes) /\journal_targets z log(w2n n+1) A.
Proof.
intros M H Fit LogEnd J N Room T O Good Past At Run.
unfold guarded_storage_append in At,Run.
destruct(returning_declaration _ _ _ _ _ _ _ _ _ At Run)as(v & last & Read & Sh & Visit & Ev).
destruct(returned_decl _ _ _ _ _ _ _ Run)as(w & u & Read' & Ev' & ->);rewrite Read in Read';injection Read' as <-;rewrite Ev in Ev';injection Ev' as <-.
destruct v as[[bytes]| |];try discriminate Sh;set(en:=set_var(strlit "klen")(ValWord bytes)s)in *.
destruct(copied_key_continuation_frame _ root start en last hp bytes ret M H Fit ltac:(apply bind_same) Visit Ev)
as(mid & done_ & Record & Body & Frame & Cl & L & (G & W) & D & B & Span & Top).
assert(Jm:FLOOKUP(globals mid)(strlit "journal")=Some(ValWord log))by(rewrite G,FLOOKUP_UPDATE;exact J).
assert(Nm:FLOOKUP(globals mid)(strlit "journal_n")=Some(ValWord n))by(rewrite G,FLOOKUP_UPDATE;exact N).
assert(Tm:FLOOKUP(locals mid)(strlit "t")=Some(ValWord tab))by(rewrite L;unfold en;cbn[set_var set_locals locals];repeat rewrite FLOOKUP_UPDATE;exact T).
assert(K:FLOOKUP(locals mid)(strlit "kc")=Some(ValWord hp))by(rewrite L,FLOOKUP_UPDATE;reflexivity).
assert(Om:FLOOKUP(locals mid)(strlit "old")=Some(panSem.RStruct[Val flag;ValWord old]))by(rewrite L;unfold en;cbn[set_var set_locals locals];repeat rewrite FLOOKUP_UPDATE;exact O).
assert(Bound:w2n log+journal_bytes<=dimword 64)by(pose proof(w2n_lt hp);lia).
assert(Word:forall i off,w2n i<w2n n ->off+8<=32 ->gas_cell mid(journal_slot log i)off=gas_cell s(journal_slot log i)off).
{ intros i off In Size;destruct(journal_slot_range log i ltac:(lia)Bound)as(Pos & End).
unfold gas_cell;apply W;left;rewrite frame_slot_offset by lia;lia. }

assert(Hist:journal_targets mid log(w2n n) A).
{ intros i I;destruct(Past i I)as(a & k & v & Tab & Key & Saved & Allowed).
exists a,k,v;rewrite !(Word i _ I) by lia;auto. }
destruct(journal_targets_append root start mid done_ deleting tail log n tab hp flag old ret A Jm Nm Room Bound Tm K Om Hist Good Record Body)
as(z & fin & Next & Pub & Fz & Names & Targets).
exists bytes,z,fin;refine(conj Read(conj Next(conj Pub(conj(eq_trans Frame Fz)(conj(conj Span Top)(conj _ Targets)))))).
unfold heap_ptr_at;rewrite Names,G,FLOOKUP_UPDATE;reflexivity.
Qed.
End Qz1552.

Module Qz1553.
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
Import Qz4f5 Qz1c6 Qz3 Qzdd1 Qz1 Qzd52 Qzdcd Qzdcb Qz18 Qzef Qz81 Qz54 Qzbfc Qz5 Qz159 Qz4f.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qzdd2 Qz1545 Qz1535 Qz1534 Qz68b Qz1466 Qzc08 Qz11ab Qzebc Qze1 Qz906 Qz682 Qzd4.
Import Qz1546 Qz1548 Qz1549 Qz2ac Qze3 Qz55 Qz1533.

Import Qz154c Qz154d Qz154e Qz154f Qz154a Qz153e Qzdca Qz4a Qz378.
Lemma published_keys_at_return {F} root(start z fin t:state 64 F)p log count top outer ret:
mapped start ->88<=w2n log ->w2n log+journal_bytes<=dimword 64 ->count<=journal_capacity ->
ordered_journal_updates root start log ->journal_control p=true ->reached root start p z ->
evaluate(p,z)=(Some(panSem.Return ret),fin) ->state_frame t=state_frame fin ->retained_journal_keys z log count top outer ->
retained_journal_keys t log count top outer.
Proof.
intros M Low Fit Cap (Sets & Dels) Check Site Run Exit Past.
refine(retained_keys_transport z t log count count top top outer outer ltac:(lia) eq_refl _ (fun k R=>R) Past).
intros i off Below Off;unfold gas_cell;change(gas_cell(state_frame t)(journal_slot log i)off=gas_cell z(journal_slot log i)off);rewrite Exit.
assert(Cell:Qz670.contained_word log journal_bytes (journal_slot log i+n2w off)%w).
{ destruct(journal_slot_range log i ltac:(lia) Fit)as(Pos & End).
unfold Qz670.contained_word;rewrite frame_slot_offset by lia;destruct Off;lia. }
exact(journal_control_frames_record_word root start z fin p log _ ret M Low Cell Check Sets Dels Site Run).
Qed.
End Qz1553.

Module Qz1554.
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
Import Qz4f5 Qz1c6 Qz3 Qzdd1 Qz1 Qzd52 Qzdcd Qzdcb Qz18 Qzef Qz81 Qz54 Qzbfc Qz5 Qz159 Qz4f.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qzdd2 Qz1545 Qz1535 Qz1534 Qzdca Qz68b Qz1466 Qzc08 Qz11ab Qzebc Qze1 Qz906 Qz682 Qzd4.
Import Qz154a Qz154b.
Import Qz1551 Qz1552 Qz154d Qz1553 Qz154e Qz154f Qz1549 Qz670 Qz1533 Qz1548.
Theorem jset_publishes_catalog {F} root(start s t:state 64 F)hp log n tab ret (A:word 64 -> word 64 -> Prop):
mapped s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->w2n log+journal_bytes<=w2n hp ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) ->
FLOOKUP(globals s)(strlit "journal_n")=Some(ValWord n) ->has_word s(strlit "t")tab ->
A tab hp ->journal_targets s log(w2n n) A ->reached root start(function_body guestFn_jset)s ->
evaluate(function_body guestFn_jset,s)=(Some(panSem.Return ret),t) ->
exists top z fin,reached root start publish_journal z /\evaluate(publish_journal,z)=(Some(panSem.Return ret),fin) /\state_frame t=state_frame fin /\w2n n<journal_capacity /\w2n hp<=w2n top<=w2n heap_limit /\aligned 3 top /\heap_ptr_at z top /\journal_targets z log(w2n n+1) A.
Proof.
intros M H Fit Bound J Cap Count T Good Past At Run;rewrite journal_set_shape in Run,At.
destruct(binding_returns_with_clock _ _ _ _ _ _ _ _ _ _ At Run)as(vs & pc & ls & sh & v & mid & last & Args & L & Enter & Get & Next & Body & End & Cl).
destruct(shaped_pair v(return_bind_width _ _ _ _ _ _ _ _ _ _ _ _ _ _ Run Args L Get))as(x & y & ->).
rewrite(proj1 M)in L;lazymatch type of Get with evaluate(_,?en)=_=>pose proof(arithmetic_reader_sound 8 (strlit "htab_get")ltac:(vm_compute;reflexivity) vs pc ls sh L en mid _ (proj1 M)Get)as Data end.
injection Data as Mem Gl;change(memory mid=memory s)in Mem;change(globals mid=globals s)in Gl.
lazymatch type of Body with evaluate(_,?st)=_=>set(b:=st)in * end.
assert(Mb:mapped b)by(exact(mapped_preserved _ _ _ _ Get M)).
destruct(returning_sequence journal_guard journal_after_guard b last ret eq_refl Body)as(u & Guard & Tail).
assert(G:globals b=globals s)by(exact Gl).
destruct(guard_has_room b u (n2w journal_capacity)(proj1 Mb)ltac:(rewrite G;exact Cap)Guard)as(-> & observed & N & Room).
rewrite G,Count in N;injection N as <-;change(w2n n<journal_capacity)in Room.
assert(V:reached root start journal_after_guard b)by(eapply reached_child;[exact Next|apply seq_right_run;exact Guard]).
assert(Tb:has_word b(strlit "t")tab)by(unfold b,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact T).
assert(Old:FLOOKUP(locals b)(strlit "old")=Some(panSem.RStruct[ValWord x;ValWord y]))by(unfold b;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(PastB:journal_targets b log(w2n n) A).
{ unfold journal_targets,gas_cell;change(memory b)with(memory mid);rewrite Mem;exact Past. }
destruct(guarded_append_targets root start b last false publish_journal hp log n tab (Word x)y ret A Mb
ltac:(unfold heap_ptr_at;rewrite G;exact H)Fit Bound ltac:(rewrite G;exact J)ltac:(rewrite G;exact Count)Room Tb Old Good PastB V Tail)
as(bytes & z & fin & _ & Next' & Pub & Fz & Range & Heap & Safe).
exists (heap_next hp bytes),z,fin;refine(conj Next'(conj Pub(conj(eq_trans End Fz)(conj Room(conj _ (conj _ (conj Heap Safe))))))).
- lia.
- unfold heap_next;apply aligned_align.
Qed.
Import Qz1533 Qz1547 Qz1544 Qzdd2 Qz1545 Qz1535 Qz1534 Qzdca Qz55 Qz68b Qz1466 Qzc08 Qz11ab Qzebc Qze1 Qz906 Qz682 Qzd4.
Import Qz154a Qz154b.
Theorem jdel_publishes_catalog {F} root(start s t:state 64 F)hp log n tab ret (A:word 64 -> word 64 -> Prop):
mapped s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->w2n log+journal_bytes<=w2n hp ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) ->
FLOOKUP(globals s)(strlit "journal_n")=Some(ValWord n) ->has_word s(strlit "t")tab ->
A tab hp ->journal_targets s log(w2n n) A ->reached root start(function_body guestFn_jdel)s ->
evaluate(function_body guestFn_jdel,s)=(Some(panSem.Return ret),t) ->
(memory_globals t=memory_globals s) \/exists top z fin,reached root start publish_delete z /\evaluate(publish_delete,z)=(Some(panSem.Return ret),fin) /\state_frame t=state_frame fin /\w2n n<journal_capacity /\w2n hp<=w2n top<=w2n heap_limit /\aligned 3 top /\heap_ptr_at z top /\journal_targets z log(w2n n+1) A.
Proof.
intros M H Fit Bound J Cap Count T Good Past At Run;rewrite journal_delete_shape in Run,At.
destruct(binding_returns_with_clock _ _ _ _ _ _ _ _ _ _ At Run)as(vs & pc & ls & sh & v & mid & last & Args & L & Enter & Get & Next & Body & End & Cl).
destruct(shaped_pair v(return_bind_width _ _ _ _ _ _ _ _ _ _ _ _ _ _ Run Args L Get))as(x & y & ->).
rewrite(proj1 M)in L;lazymatch type of Get with evaluate(_,?en)=_=>pose proof(arithmetic_reader_sound 8 (strlit "htab_get")ltac:(vm_compute;reflexivity) vs pc ls sh L en mid _ (proj1 M)Get)as Data end.
injection Data as Mem Gl;change(memory mid=memory s)in Mem;change(globals mid=globals s)in Gl.
lazymatch type of Body with evaluate(_,?st)=_=>set(b:=st)in * end.
assert(Mb:mapped b)by(exact(mapped_preserved _ _ _ _ Get M)).
assert(Old:FLOOKUP(locals b)(strlit "old")=Some(panSem.RStruct[ValWord x;ValWord y]))by(unfold b;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Early:state_frame last=state_frame b ->memory_globals t=memory_globals s).
{ intro Fm;change(memory_globals(state_frame t)=memory_globals s);rewrite End,Fm;change((memory mid,globals mid)=(memory s,globals s));rewrite Mem,Gl;reflexivity. }
destruct(classic(x=n2w 0))as[Zero|Positive].
{ left;apply Early;subst x;rewrite evaluate_eqn in Body;cbn[evaluate_body]in Body;rewrite fix_clock_evaluate,(evaluate_eqn delete_if_missing)in Body;
cbn[delete_if_missing no_old_leaf evaluate_body eval]in Body;rewrite Old in Body;rewrite(evaluate_eqn(panLang.Return _))in Body.
change((Some(panSem.Return(ValWord(n2w 0))),empty_locals b)=(Some(panSem.Return ret),last))in Body;injection Body as _ <-;reflexivity. }
destruct(early_delete_exit_state root start b last ret Next Body)as[Same|(Visit & Work)];[left;exact(Early Same)|right].
destruct(returning_sequence delete_guard delete_after_guard b last ret eq_refl Work)as(u & Guard & Tail).
assert(G:globals b=globals s)by(exact Gl).
destruct(deletion_guard_has_room b u (n2w journal_capacity)(proj1 Mb)ltac:(rewrite G;exact Cap)Guard)as(-> & observed & N & Room).
rewrite G,Count in N;injection N as <-;change(w2n n<journal_capacity)in Room.
assert(V:reached root start delete_after_guard b)by(eapply reached_child;[exact Visit|apply seq_right_run;exact Guard]).
assert(Tb:has_word b(strlit "t")tab)by(unfold b,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact T).
assert(PastB:journal_targets b log(w2n n) A).
{ unfold journal_targets,gas_cell;change(memory b)with(memory mid);rewrite Mem;exact Past. }
destruct(guarded_append_targets root start b last true publish_delete hp log n tab (Word x)y ret A Mb
ltac:(unfold heap_ptr_at;rewrite G;exact H)Fit Bound ltac:(rewrite G;exact J)ltac:(rewrite G;exact Count)Room Tb Old Good PastB V Tail)
as(bytes & z & fin & _ & Next' & Pub & Fz & Range & Heap & Safe).
exists (heap_next hp bytes),z,fin;refine(conj Next'(conj Pub(conj(eq_trans End Fz)(conj Room(conj _ (conj _ (conj Heap Safe))))))).
- lia.
- unfold heap_next;apply aligned_align.
Qed.
End Qz1554.

Module Qz1555.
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
Import Qz4f5 Qz1c6 Qz3 Qzdd1 Qz1 Qzd52 Qzdcd Qzdcb Qz18 Qzef Qz81 Qz54 Qzbfc Qz5 Qz159 Qz4f.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qzdd2 Qz1545 Qz1535 Qz1534 Qz68b Qz1466 Qzc08 Qz11ab Qzebc Qze1 Qz906 Qz682 Qzd4.
Import Qz1546 Qz1548 Qz1549 Qz2ac Qze3 Qz55 Qz1533.

Import Qz154c Qz154d Qz154e Qz154f Qz154a Qz153e Qzdca Qz4a Qz378.
Import Qz1551 Qz1554.
Lemma published_catalog_at_return {F} root(start z fin t:state 64 F)p log count (A:word 64 -> word 64 -> Prop) ret:
mapped start ->88<=w2n log ->w2n log+journal_bytes<=dimword 64 ->count<=journal_capacity ->
ordered_journal_updates root start log ->journal_control p=true ->reached root start p z ->
evaluate(p,z)=(Some(panSem.Return ret),fin) ->state_frame t=state_frame fin ->journal_targets z log count A ->
journal_targets t log count A.
Proof.
intros M Low Fit Cap (Sets & Dels) Check Site Run Exit Past.
intros i Below;destruct(Past i Below)as(a & k & v & Tab & Key & Saved & Allowed).
assert(Kept:forall off,off+8<=32 ->gas_cell t(journal_slot log i)off=gas_cell z(journal_slot log i)off).
{ intros off Off;unfold gas_cell;change(gas_cell(state_frame t)(journal_slot log i)off=gas_cell z(journal_slot log i)off);rewrite Exit.
assert(Cell:Qz670.contained_word log journal_bytes (journal_slot log i+n2w off)%w).
{ destruct(journal_slot_range log i ltac:(lia) Fit)as(Pos & End).
unfold Qz670.contained_word;rewrite frame_slot_offset by lia;lia. }
exact(journal_control_frames_record_word root start z fin p log _ ret M Low Cell Check Sets Dels Site Run). }
exists a,k,v;rewrite !(Kept _) by lia;auto.
Qed.
Theorem returning_jset_journal_catalog {F}(s t:state 64 F)hp log n tab ret (A:word 64 -> word 64 -> Prop):
mapped s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->w2n log+journal_bytes<=w2n hp ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) ->
FLOOKUP(globals s)(strlit "journal_n")=Some(ValWord n) ->has_word s(strlit "t")tab ->A tab hp ->
journal_targets s log(w2n n)A ->88<=w2n log ->ordered_journal_updates(function_body guestFn_jset)s log ->
evaluate(function_body guestFn_jset,s)=(Some(panSem.Return ret),t) ->
exists top z,reached(function_body guestFn_jset)s publish_journal z /\heap_ptr_at z top /\w2n hp<=w2n top<=w2n heap_limit /\aligned 3 top /\journal_targets t log(w2n n+1)A.
Proof.
intros M H Fit Bound J Cap Count T Good Past Low Updates Run.
destruct(jset_publishes_catalog _ s s t hp log n tab ret A M H Fit Bound J Cap Count T Good Past(reached_root _ _)Run)
as(top & z & fin & Site & Ev & Exit & Room & Range & Az & Hp & Keys).
exists top,z;refine(conj Site(conj Hp(conj Range(conj Az _)))).
exact(published_catalog_at_return _ s z fin t publish_journal log(w2n n+1)A ret M Low ltac:(pose proof(w2n_lt hp);lia)ltac:(lia)Updates(proj1 journal_control_checked)Site Ev Exit Keys).
Qed.
Theorem returning_jdel_journal_catalog {F}(s t:state 64 F)hp log n tab ret (A:word 64 -> word 64 -> Prop):
mapped s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->w2n log+journal_bytes<=w2n hp ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) ->
FLOOKUP(globals s)(strlit "journal_n")=Some(ValWord n) ->has_word s(strlit "t")tab ->A tab hp ->
journal_targets s log(w2n n)A ->88<=w2n log ->ordered_journal_updates(function_body guestFn_jdel)s log ->
evaluate(function_body guestFn_jdel,s)=(Some(panSem.Return ret),t) ->
memory_globals t=memory_globals s \/exists top z,reached(function_body guestFn_jdel)s publish_delete z /\heap_ptr_at z top /\w2n hp<=w2n top<=w2n heap_limit /\aligned 3 top /\journal_targets t log(w2n n+1)A.
Proof.
intros M H Fit Bound J Cap Count T Good Past Low Updates Run.
destruct(jdel_publishes_catalog _ s s t hp log n tab ret A M H Fit Bound J Cap Count T Good Past(reached_root _ _)Run)
as[Same|(top & z & fin & Site & Ev & Exit & Room & Range & Az & Hp & Keys)];[left;exact Same|right].
exists top,z;refine(conj Site(conj Hp(conj Range(conj Az _)))).
exact(published_catalog_at_return _ s z fin t publish_delete log(w2n n+1)A ret M Low ltac:(pose proof(w2n_lt hp);lia)ltac:(lia)Updates(proj1(proj2 journal_control_checked))Site Ev Exit Keys).
Qed.
End Qz1555.

Module Qz1556.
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
Import Qzdd3 Qzdcd Qzd97 Qzd57 Qzd4 Qz378.

Import Qz1465.
Import Qzead Qzebc Qz11a8 Qz68b Qz683.
Import Qz1466 Qzf13 Qzed5 Qz11b0 Qz11aa Qz66e Qzebd Qz11a1.
Import Qz1467 Qz11ab Qzeed Qz11a9 Qz64c Qz2ac.
Import Qz10bf Qze98.
Import Qz1469 Qz1468 Qz146a.
Import Qz64 Qz1c6 Qz146c.
Import Qz146e Qz146d.

Import Qz146f.
Import Qz1470 Qz138f Qz138e Qz138d Qzc54 Qz2db Qz2f2 Qz318 Qz7c1 Qz3ab Qz1e.
Import Qz1522 Qz1523.
Import Qz1524 Qzf79 Qzd54 Qz17c Qz6ad.
Import Qz1532 Qz1190 Qzdd7 Qz8f.
Import Qzf0d Qz151f Qzd64 Qzd60 Qz6aa.

Import Qz1540 Qz6a5 Qze40 Qzd65 Qzd52 Qz184 Qz8c5.

Import Qz1541 Qz1542 Qz31e.

Import Qz1543 Qz1555 Qz1551 Qz154e Qz1533 Qz32a.
Definition known_journal_table {F}(en:state 64 F)tx (outer:word 64) prior (tab key:word 64):Prop:=
(exists off,List.In off [16;48;64] /\leaf_table_slot en tx off tab) \/tab=outer \/registered_storage_table prior tab.
End Qz1556.

Module Qz1557.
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
Import Qz1466 Qzf13 Qzed5 Qz11b0 Qz11aa Qz66e Qzebd Qz11a1.
Import Qz1467 Qz11ab Qzeed Qz11a9 Qz64c Qz2ac.
Import Qz10bf Qze98.
Import Qz1469 Qz1468 Qz146a.
Import Qz64 Qz1c6 Qz146c.
Import Qz146e Qz146d.

Import Qz146f.
Import Qz1470 Qz138f Qz138e Qz138d Qzc54 Qz2db Qz2f2 Qz318 Qz7c1 Qz3ab Qz1e.
Import Qz1522 Qz1523.
Import Qz1524 Qzf79 Qzd54 Qz17c Qz6ad.
Import Qz1532 Qz1190 Qzdd7 Qz8f.
Lemma transaction_directory_same_frame {F}(s t:state 64 F)tx hp log key outer prior:state_frame t=state_frame s ->
transaction_storage_directory s tx hp log key outer prior ->transaction_storage_directory t tx hp log key outer prior.
Proof.
intros Frame(Ts & Slot & Base & A & H & Fit & J & Cap & Dir & Owned).
assert(G:globals t=globals s)by exact(f_equal (@globals 64 F)Frame).
refine(conj _(conj _(conj Base(conj A(conj _(conj Fit(conj _(conj _(conj(storage_directory_frame s t _ _ _ _ _ Frame Dir)_))))))))).
- rewrite G;exact Ts.
- change(leaf_table_slot(state_frame t)tx 32(table_address outer));rewrite Frame;exact Slot.
- unfold heap_ptr_at;rewrite G;exact H.
- rewrite G;exact J.
- rewrite G;exact Cap.
- change(owned_terminal_table(state_frame t)(table_address outer)(n2w(table_bytes outer)*n2w 8)%w(registered_storage_table prior));rewrite Frame;exact Owned.
Qed.
End Qz1557.

Module Qz1558.
Import Base Classical.
Import words.
Import lemmas.
Import string.
Import finite_map.
Import extra.
Import mlstring.
Import panLang.
Import panSem.

Import Ast.
Import Qzd4 Qz8c Qz1 Qz5 Qz3 Qz81 Qzdcb Qzdca Qz1535 Qz1466 Qzc08.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import alignment.
Import Qz1538 Qz18 Qz1467 Qz11aa Qzebc Qz68b Qz683 Qz66e Qz158 Qz4f Qz4a Qz378 Qz1464 Qz2ac Qzc06 Qz159 Qz11ab Qz54 Qzed5 Qzc09 Qzc0c.
Import Qze99 Qz153c Qz1532 Qz670 Qz1522 Qz17c Qz1524 Qz184 Qze98 Qzf79 Qzeef Qze9f Qzd54 Qz6ad Qz11a9 Qzeed.
Import Qz153d Qz153e Qz154a Qzd52 Qz1ba Qz1557.
Lemma decrement_keeps_directory {F}(s en:state 64 F)tx hp log buf outer prior i:
transaction_storage_directory s tx hp log buf outer prior ->w2n tx+72<=w2n hp ->
state_frame en=state_frame(set_global journal_key(ValWord i)s) ->transaction_storage_directory en tx hp log buf outer prior.
Proof.
intros Dir Tx Frame;pose proof Dir as(_ & _ & _ & Al & H & Fit & _).
apply(transaction_directory_same_frame (set_global journal_key(ValWord i)s) en _ _ _ _ _ _ Frame).
refine(transaction_storage_directory_frame s (set_global journal_key(ValWord i)s) tx hp hp log buf outer prior Dir Tx _ Al (conj(N.le_refl _)Fit) _ eq_refl eq_refl _).
- unfold heap_ptr_at,journal_key;cbn[set_global set_globals globals];rewrite FLOOKUP_UPDATE;exact H.
- intros k [<-|[<-|[<-|[]]]];unfold journal_key;cbn[set_global set_globals globals];rewrite FLOOKUP_UPDATE;reflexivity.
- intros;reflexivity.
Qed.
Lemma rollback_directory_history {F}(s t:state 64 F)log count newcount hp top outer row prior:
88<=w2n log ->w2n log+journal_bytes<=w2n(table_address outer) ->count<=journal_capacity ->newcount<=count ->
truncate_row s hp outer ->truncate_row t top row ->w2n hp<=w2n top ->outer_update_form outer row hp ->
older_region_framed s t hp outer ->retained_journal_keys s log count hp outer ->retained_journal_pointers s log count outer prior ->
retained_journal_keys t log newcount top row /\retained_journal_pointers t log newcount row prior.
Proof.
intros Low End Cap Fewer Row New Grow Form Keep Keys Ptrs.
pose proof(row_segments_below s hp outer _ _ Row(or_introl(conj eq_refl eq_refl)))as Header.
assert(Id:table_address row=table_address outer)by(destruct Form as[->|(ns & ord & ->)];reflexivity).
assert(Word:forall i off,w2n i<newcount ->off+8<=32 ->gas_cell t(journal_slot log i)off=gas_cell s(journal_slot log i)off).
{ intros i off In Size;destruct(journal_slot_range log i ltac:(lia)ltac:(pose proof(w2n_lt hp);lia))as(Pos & Last).
unfold gas_cell;apply(Keep log journal_bytes _ Low ltac:(change(24<=16777216);lia)ltac:(lia)(earlier_region_apart s hp outer log journal_bytes Row End)).
unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia. }
split.
- refine(retained_keys_transport s t log newcount count hp top outer row Fewer Id _ _ Keys).
+ intros i off In [->| ->];apply Word;lia.
+ intros key K;destruct Form as[->|(ns & ord & ->)];[exact(journal_key_region_grow hp outer key top K Grow)|exact(journal_key_region_relocate t hp outer key top ns ord K New Grow)].
- intros i In Target Flag;rewrite Id,(Word i 0 In ltac:(lia))in Target;rewrite(Word i 16 In ltac:(lia))in Flag;rewrite(Word i 24 In ltac:(lia));exact(Ptrs i ltac:(lia)Target Flag).
Qed.
End Qz1558.

Module Qz1559.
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
Import Qzd4 Qz8c Qz1 Qz5 Qz3 Qz81 Qzdcb Qzdca Qz1535 Qz1466 Qzc08.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import alignment.
Import Qz1538 Qz18 Qz1467 Qz11aa Qzebc Qz66e Qz158 Qz4f Qz4a Qz378 Qz1464 Qz2ac Qzc06 Qz159 Qz11ab Qz54 Qzed5 Qzc09 Qzc0c.
Import Qz153c Qz1532 Qz670 Qz1522 Qz1524 Qz184 Qze98 Qzf79 Qzeef Qzd54 Qz6ad Qz11a9 Qzeed.
Import Qz153d Qz153e Qze9a Qz10bf Qz683 Qz68b Qz17c Qze9f Qz1ba.
Theorem rollback_directory_set {F}(s t:state 64 F)tx hp log buf outer prior key ptr rv:
transaction_storage_directory s tx hp log buf outer prior ->88<=w2n tx ->w2n tx+72<=w2n(table_address outer) ->
mapped s ->has_word s(strlit "t")(table_address outer) ->has_word s(strlit "key")key ->has_word s(strlit "value")ptr ->
registered_storage_table prior ptr ->journal_key_region hp outer key ->
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return rv),t) ->
exists top row,w2n hp<=w2n top /\outer_update_form outer row hp /\older_region_framed s t hp outer /\
transaction_storage_directory t tx top log buf row prior.
Proof.
intros Dir Tx Ord M T K V(src & In & Id & Width)Region Run.
pose proof Dir as(_ & _ & _ & A & H & Fit & _ & _ & (R & _) & O).
destruct(setter_layout_globals s t hp rv M H A Fit Run)as(Names & top & Pt & Al & Size).
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
assert(Keep:older_region_framed s t hp outer).
{ intros b n x Low Len End Apart Cell;apply(separated_row_set_word s t hp outer key ptr rv x(proj1 R)H Fit M T K V Run).
exists b,n;exact(conj Low(conj Len(conj End(conj(proj1(apart_as_segments _ _)Apart b n(conj eq_refl eq_refl))Cell)))). }
rewrite <-Id in V;destruct(publish_registered_table s t hp outer src prior key rv R H A Fit (or_intror(journal_region_query hp outer key Region)) M T K V Width O Run)
as(stop & row & Mode & New & Values & _).
assert(Shape:outer_update_form outer row hp /\table_bytes row=table_bytes outer /\w2n stop<=w2n top).
{ destruct Mode as[(-> & ->)|(ns & ord & -> & Ptr & _)].
- split;[left;reflexivity|auto;split;[reflexivity|lia]].
- unfold heap_ptr_at in Ptr,Pt;rewrite Pt in Ptr;injection Ptr as <-.
split;[right;exists ns,ord;reflexivity|split;[reflexivity|lia]]. }
destruct Shape as(Form & W & Bound).
exists top,row;refine(conj(proj1 Size)(conj Form(conj Keep _))).
refine(updated_transaction_outer s t tx hp top log buf outer row prior Dir Tx Ord Pt Al Size _ D B Keep Form (raise_row_bound t stop top row New Bound) _).
- intros k [<-|[<-|[<-|[]]]];[apply Names;cbn;tauto| |];destruct journal_globals_fixed as[(Js & Jt)(Cs & Ct)];
[exact(run_keeps_key _ _ Jt (function_body guestFn_htab_set,s)(proj1 M)eq_refl _ _ Run)|exact(run_keeps_key _ _ Ct (function_body guestFn_htab_set,s)(proj1 M)eq_refl _ _ Run)].
- rewrite W;destruct Values as(ns & nx & S1 & S2 & Rows).
exists ns,nx;refine(conj S1(conj S2 _));intros i value L Tg Vl.
destruct(Rows i value L Tg Vl)as(q & [Eq|I] & Addr & Sz);[subst q;exists src;auto|exists q;auto].
Qed.
Theorem rollback_directory_delete {F}(s t:state 64 F)tx hp log buf outer prior rv:
transaction_storage_directory s tx hp log buf outer prior ->88<=w2n tx ->w2n tx+72<=w2n(table_address outer) ->
code s=guest_table ->has_word s(strlit "t")(table_address outer) ->evaluate(function_body guestFn_htab_del,s)=(Some(panSem.Return rv),t) ->
older_region_framed s t hp outer /\transaction_storage_directory t tx hp log buf outer prior.
Proof.
intros Dir Tx Ord C T Run;pose proof Dir as(_ & _ & _ & A & H & Fit & _ & _ & (R & _) & O).
destruct(valued_delete s t hp outer rv _ R O C T Run)as(New & Values).
assert(Keep:older_region_framed s t hp outer).
{ intros b n x Low Len End Apart Cell;apply(runtime_delete_writes s t outer hp rv(proj1 R)C T Run).
intros(c & k & Sg & Start & Finish);pose proof(Apart b n c k(conj eq_refl eq_refl)Sg)as Sep.
unfold contained_word in Cell;unfold segment_apart in Sep;destruct Sep;lia. }
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
assert(Pt:heap_ptr_at t hp)by(unfold heap_ptr_at;rewrite(Qze9f.delete_global_read s t (strlit "heap_ptr") rv ltac:(cbn;tauto) C Run);exact H).
split;[exact Keep|];refine(updated_transaction_outer s t tx hp hp log buf outer outer prior Dir Tx Ord Pt A (conj(N.le_refl _)Fit) _ D B Keep (or_introl eq_refl) New Values).
intros k [<-|[<-|[<-|[]]]];[apply(Qze9f.delete_global_read s t (strlit "ts") rv ltac:(cbn;tauto) C Run)| |];destruct journal_globals_fixed as[(Js & Jt)(Cs & Ct)];
[exact(run_keeps_key _ _ Jt (function_body guestFn_htab_del,s) C eq_refl _ _ Run)|exact(run_keeps_key _ _ Ct (function_body guestFn_htab_del,s) C eq_refl _ _ Run)].
Qed.
End Qz1559.

Module Qz155a.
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
Import Qzd4 Qz8c Qz1 Qz5 Qz3 Qz81 Qzdcb Qzdca Qz1535 Qz1466 Qzc08.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import alignment.
Import Qz18 Qz1467 Qz11aa Qzebc Qz68b Qz683 Qz66e Qz158 Qz4f Qz4a Qz378 Qz1464 Qz2ac Qzc06 Qz159 Qz11ab Qz54 Qzed5 Qzc09 Qzc0c.
Import Qze99 Qz153c Qz1532 Qz670 Qz1522 Qz17c Qz1524 Qz184 Qze98 Qzf79 Qzeef Qze9f Qzd54 Qz6ad Qz11a9 Qzeed.
Import Qz153d Qz153e Qz154a Qzd52 Qz1ba Qz1557.
Import Qz1558 Qz1559 Qz1538 Qz1537 Qze1 Qz1c ProtectedGlobal Qz86.
Lemma restore_iteration_count {F}(s t:state 64 F)n:
mapped s ->FLOOKUP(globals s)journal_key=Some(ValWord n) ->evaluate(journal_body,s)=(None,t) ->
FLOOKUP(globals t)journal_key=Some(ValWord(n-n2w 1)%w).
Proof.
intros M N Run;rewrite undo_iteration_shape in Run;destruct(seq_done _ _ _ _ Run)as(mid & Dec & Tail).
pose proof(evaluate_code_invariant _ _ _ _ Dec)as C;rewrite(proj1 M)in C.
rewrite(ProtectedGlobal.globals_check_sound journal_key _ (@routine_keeps_global_sound F journal_key 16) journal_tail (f_equal fst journal_analysis) mid t _ C Tail).
rewrite evaluate_eqn in Dec;cbn[evaluate_body]in Dec.
assert(Sub:eval s(Op asm.Sub[Var Global journal_key;Const(n2w 1)])=Some(ValWord(n-n2w 1)%w))by(cbn[eval extra.OPT_MMAP];rewrite N;reflexivity).
rewrite Sub in Dec;destruct(is_valid_value _ _ _ _)in Dec;[injection Dec as <-|discriminate Dec].
cbn[set_kvar set_global set_globals globals];rewrite FLOOKUP_UPDATE;reflexivity.
Qed.
End Qz155a.

Module Qz155b.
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
Import Qzd4 Qz8c Qz1 Qz5 Qz3 Qz81 Qzdcb Qzdca Qz1535 Qz1466 Qzc08.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import alignment.
Import Qz18 Qz1467 Qz11aa Qzebc Qz68b Qz683 Qz66e Qz158 Qz4f Qz4a Qz378 Qz1464 Qz2ac Qzc06 Qz159 Qz11ab Qz54 Qzed5 Qzc09 Qzc0c.
Import Qze99 Qz153c Qz1532 Qz670 Qz1522 Qz17c Qz1524 Qz184 Qze98 Qzf79 Qzeef Qze9f Qzd54 Qz6ad Qz11a9 Qzeed.
Import Qz153d Qz153e Qz154a Qzd52 Qz1ba Qz1557.
Import Qz1558 Qz1559 Qz1538 Qz1537 Qze1 Qz1c ProtectedGlobal Qz86.
Import Qz155a.
Theorem framed_outer_rollback {F}(s t:state 64 F)tx hp log buf outer prior n:
mapped s ->transaction_storage_directory s tx hp log buf outer prior ->88<=w2n tx ->w2n tx+72<=w2n(table_address outer) ->88<=w2n log ->
FLOOKUP(globals s)journal_key=Some(ValWord n) ->0<w2n n<=journal_capacity ->
retained_journal_pointers s log(w2n n)outer prior ->retained_journal_keys s log(w2n n)hp outer ->
let i:=(n-n2w 1)%w in gas_cell s(journal_slot log i)0=Word(table_address outer) ->evaluate(journal_body,s)=(None,t) ->
FLOOKUP(globals t)journal_key=Some(ValWord i) /\(forall x,contained_word log journal_bytes x ->memory t x=memory s x) /\exists top row,w2n hp<=w2n top /\table_address row=table_address outer /\
transaction_storage_directory t tx top log buf row prior /\retained_journal_pointers t log(w2n i)row prior /\retained_journal_keys t log(w2n i)top row.
Proof.
intros M Dir Tx Order Low Count (Pos & Cap) Ptrs Keys i Target Run;split;[exact(restore_iteration_count s t n M Count Run)|].
assert(Below:w2n i<w2n n)by(unfold i;rewrite word_sub_w2n by(apply WORD_LS;change(1<=w2n n);lia);change(w2n n-1<w2n n);lia).
destruct(Keys i Below Target)as(key & K0 & Reg).
pose proof Dir as(_ & _ & _ & _ & _ & _ & J & _ & (R & Log & _) & _).
pose proof(row_segments_below s hp outer _ _ R(or_introl(conj eq_refl eq_refl)))as Header.
destruct(restore_outer_iteration s t log n outer prior key(proj1 M)J Count Pos Ptrs Target K0 Run)
as(en & fin & rv & T & K & Before & After & Branch).
pose proof(decrement_keeps_directory s en tx hp log buf outer prior i Dir ltac:(lia)Before)as Den.
assert(Result:exists top row,w2n hp<=w2n top /\outer_update_form outer row hp /\older_region_framed en fin hp outer /\transaction_storage_directory fin tx top log buf row prior).
{ destruct Branch as[(At & Del)|(At & SetRun & ptr & V0 & V & Own)].
- destruct(rollback_directory_delete en fin tx hp log buf outer prior rv Den Tx Order(path_code _ _ (proj1 M)_ _ At)T Del)as(Keep & Done).
exists hp,outer;exact(conj(N.le_refl _)(conj(or_introl eq_refl)(conj Keep Done))).
- exact(rollback_directory_set en fin tx hp log buf outer prior key ptr rv Den Tx Order(path_mapped _ _ _ _ M At)T K V Own Reg SetRun). }
destruct Result as(top & row & Grow & Form & Keep & Done).
pose proof(transaction_directory_same_frame fin t _ _ _ _ _ _ After Done)as Dt.
pose proof Dt as(_ & _ & _ & _ & _ & _ & _ & _ & (New & _) & _).
assert(Word:older_region_framed s t hp outer).
{ intros b k x B Len End Apart Cell;change(memory(state_frame t)x=memory s x);rewrite After;change(memory fin x=memory s x);rewrite(Keep b k x B Len End Apart Cell);exact(f_equal(fun z:state 64 F=>memory z x)Before). }
destruct(rollback_directory_history s t log(w2n n)(w2n i)hp top outer row prior Low Log Cap ltac:(lia)R New Grow Form Word Keys Ptrs)as(KeysT & PtrT).
split;[intros x Cell;exact(Word log journal_bytes x Low ltac:(change(24<=16777216);lia) ltac:(lia)(earlier_region_apart s hp outer log journal_bytes R Log) Cell)|].
exists top,row;refine(conj Grow(conj _ (conj Dt(conj PtrT KeysT))));destruct Form as[->|(ns & ord & ->)];reflexivity.
Qed.
End Qz155b.

Module Qz155c.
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
Import Qzd4 Qz8c Qz1 Qz5 Qz3 Qz81 Qzdcb Qzdca Qz1535 Qz1466 Qzc08.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import alignment.
Import Qz18 Qz1467 Qz11aa Qzebc Qz68b Qz683 Qz66e Qz158 Qz4f Qz4a Qz378 Qz1464 Qz2ac Qzc06 Qz159 Qz11ab Qz54 Qzed5 Qzc09 Qzc0c.
Import Qze99 Qz153c Qz1532 Qz670 Qz1522 Qz17c Qz1524 Qz184 Qze98 Qzf79 Qzeef Qze9f Qzd54 Qz6ad Qz11a9 Qzeed.
Import Qz153d Qz153e Qz154a Qzd52 Qz1ba Qz1557.
Import Qz1558 Qz1559 Qz1538 Qz1537 Qz1c ProtectedGlobal Qz86.
Import Qz155a Qz5f3 Qze1 Qz1c6.
Import Qz155b.
Definition keeps_journal {F}(s t:state 64 F)log:=forall x,contained_word log journal_bytes x ->memory t x=memory s x.
End Qz155c.

Module Qz155d.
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
Import Qzd4 Qz8c Qz1 Qz5 Qz3 Qz81 Qzdcb Qzdca Qz1535 Qz1466 Qzc08.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import alignment.
Import Qz18 Qz1467 Qz11aa Qzebc Qz68b Qz683 Qz66e Qz158 Qz4f Qz4a Qz378 Qz1464 Qz2ac Qzc06 Qz159 Qz11ab Qz54 Qzed5 Qzc09 Qzc0c.
Import Qze99 Qz153c Qz1532 Qz1522 Qz17c Qz1524 Qz184 Qze98 Qzf79 Qzeef Qze9f Qzd54 Qz6ad Qz11a9 Qzeed.
Import Qz153d Qz153e Qz154a Qzd52 Qz1ba Qz1557.
Import Qz1558 Qz1559 Qz1538 Qz1537 Qz1c ProtectedGlobal Qz86.
Import Qz155a Qz5f3 Qze1 Qz1c6.
Import Qz1550 Qz1540 Qz153f Qz670 Qze3.

Import Qz155c Qz1551.
Lemma journal_targets_prefix {F}(s t:state 64 F)log count n A:
journal_targets s log n A ->count<=n ->n<=journal_capacity ->w2n log+journal_bytes<=dimword 64 ->
keeps_journal s t log ->journal_targets t log count A.
Proof.
intros Hist Cut Cap Fit Keep i I;destruct(Hist i ltac:(lia))as(tab & key & old & T & K & V & Ok).
assert(Word:forall off,off+8<=32 ->gas_cell t(journal_slot log i)off=gas_cell s(journal_slot log i)off).
{ intros off Size;destruct(journal_slot_range log i ltac:(lia)Fit)as(Pos & End).
unfold gas_cell;apply Keep;unfold contained_word;rewrite frame_slot_offset by lia;lia. }
exists tab,key,old;rewrite !(Word _) by lia;auto.
Qed.
End Qz155d.

Module Qz155e.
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
Import Qzd4 Qz8c Qz1 Qz5 Qz3 Qz81 Qzdcb Qzdca Qz1535 Qz1466 Qzc08.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import alignment.
Import Qz1538 Qz18 Qz1467 Qz11aa Qzebc Qz66e Qz158 Qz4f Qz4a Qz378 Qz1464 Qz2ac Qzc06 Qz159 Qz11ab Qz54 Qzed5 Qzc09 Qzc0c.
Import Qz153c Qz1532 Qz670 Qz1522 Qz1524 Qz184 Qze98 Qzf79 Qzeef Qzd54 Qz6ad Qz11a9 Qzeed.
Import Qz153d Qz153e Qze9a Qz10bf Qz683 Qz68b Qz17c Qze9f Qz1ba.
Import Qze97 Qzd52 Qz153f.

Import Qz1540.
Definition table_restore_run {F}(en fin:state 64 F)rv:=
(exists k v,has_word en(strlit "key")k /\has_word en(strlit "value")v /\evaluate(function_body guestFn_htab_set,en)=(Some(panSem.Return rv),fin)) \/
evaluate(function_body guestFn_htab_del,en)=(Some(panSem.Return rv),fin).
Lemma rollback_frames_region {F}(s t:state 64 F)hp row base len rv:
reusable_instance_ready s hp row ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->mapped s ->has_word s(strlit "t")(table_address row) ->
88<=w2n base ->24<=len ->w2n base+len<=w2n hp ->apart_from(fun b n=>b=base /\n=len)row ->table_restore_run s t rv ->
forall x,contained_word base len x ->memory t x=memory s x.
Proof.
intros R H Fit M T Lo Size End Apart [(k & v & K & V & SetRun)|Del]x Cell.
- apply(separated_row_set_word s t hp row k v rv x R H Fit M T K V SetRun).
exists base,len;exact(conj Lo(conj Size(conj End(conj(proj1(apart_as_segments _ row)Apart base len(conj eq_refl eq_refl))Cell)))).
- apply(runtime_delete_writes s t row hp rv R(proj1 M)T Del);intros(b & n & Seg & Start & Finish).
pose proof(Apart base len b n(conj eq_refl eq_refl)Seg)as Sep.
unfold contained_word in Cell;unfold segment_apart in Sep;destruct Sep;lia.
Qed.
Theorem rollback_frames_transaction {F}(s t:state 64 F)tx hp log buf outer rows rv:
transaction_storage_directory s tx hp log buf outer rows ->88<=w2n tx ->w2n tx+72<=w2n hp ->mapped s ->
(external_rollback_target s tx hp log outer rows \/
exists r,truncate_row s hp r /\has_word s(strlit "t")(table_address r) /\w2n tx+72<=w2n(table_address r)) ->
table_restore_run s t rv ->forall x,contained_word tx 72 x ->memory t x=memory s x.
Proof.
intros(_ & _ & _ & _ & H & Fit & _) Low End M [(r & T & R & Apart)|(r & R & T & Order)] Run.
- refine(rollback_frames_region s t hp r tx 72 rv R H Fit M T Low ltac:(lia)End _ Run).
intros b n c k E S;exact(Apart b n c k(or_introl(or_introl E))S).
- exact(rollback_frames_region s t hp r tx 72 rv(proj1 R)H Fit M T Low ltac:(lia)End(earlier_region_apart s hp r tx 72 R Order)Run).
Qed.
End Qz155e.

Module Qz155f.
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
Import Qzd4 Qz8c Qz1 Qz5 Qz3 Qz81 Qzdcb Qzdca Qz1535 Qz1466 Qzc08.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import alignment.
Import Qz18 Qz1467 Qz11aa Qzebc Qz68b Qz683 Qz66e Qz158 Qz4f Qz4a Qz378 Qz1464 Qz2ac Qzc06 Qz159 Qz11ab Qz54 Qzed5 Qzc09 Qzc0c.
Import Qze99 Qz153c Qz1532 Qz670 Qz1522 Qz17c Qz1524 Qz184 Qze98 Qzf79 Qzeef Qze9f Qzd54 Qz6ad Qz11a9 Qzeed.
Import Qz153d Qz153e Qz154a Qzd52 Qz1ba Qz1557.
Import Qz1558 Qz1559 Qz1538 Qz1537 Qze1 Qz1c ProtectedGlobal Qz86.
Import Qz155a.

Import Qz155b Qz155e.
Lemma outer_transaction_frame {F}(s t:state 64 F)tx hp log buf outer prior n:
mapped s ->transaction_storage_directory s tx hp log buf outer prior ->88<=w2n tx ->w2n tx+72<=w2n(table_address outer) ->
FLOOKUP(globals s)journal_key=Some(ValWord n) ->0<w2n n<=journal_capacity ->
retained_journal_pointers s log(w2n n)outer prior ->retained_journal_keys s log(w2n n)hp outer ->
let i:=(n-n2w 1)%w in gas_cell s(journal_slot log i)0=Word(table_address outer) ->evaluate(journal_body,s)=(None,t) ->
forall x,contained_word tx 72 x ->memory t x=memory s x.
Proof.
intros M Dir Tx Order Count (Pos & Cap) Ptrs Keys i Target Run.
assert(Below:w2n i<w2n n)by(unfold i;rewrite word_sub_w2n by(apply WORD_LS;change(1<=w2n n);lia);change(w2n n-1<w2n n);lia).
destruct(Keys i Below Target)as(key & K0 & Reg).
pose proof Dir as(_ & _ & _ & _ & H & Fit & J & _ & (R & Log & _) & _).
pose proof(row_segments_below s hp outer _ _ R(or_introl(conj eq_refl eq_refl)))as Header.
destruct(restore_outer_iteration s t log n outer prior key(proj1 M)J Count Pos Ptrs Target K0 Run)
as(en & fin & rv & T & K & Before & After & Branch).
pose proof(decrement_keeps_directory s en tx hp log buf outer prior i Dir ltac:(lia)Before)as Den.
pose proof Den as(_ & _ & _ & _ & _ & _ & _ & _ & (Re & _) & _).
assert(Fin:forall x,contained_word tx 72 x ->memory fin x=memory en x).
{ destruct Branch as[(At & Del)|(At & SetRun & ptr & V0 & V & Own)].
- apply(rollback_frames_transaction en fin tx hp log buf outer prior rv Den Tx ltac:(lia)(path_mapped _ _ _ _ M At)
(or_intror(ex_intro _ outer(conj Re(conj T Order))))(or_intror Del)).
- apply(rollback_frames_transaction en fin tx hp log buf outer prior rv Den Tx ltac:(lia)(path_mapped _ _ _ _ M At)
(or_intror(ex_intro _ outer(conj Re(conj T Order))))(or_introl(ex_intro _ key(ex_intro _ ptr(conj K(conj V SetRun)))))). }
intros x Cell;change(memory(state_frame t)x=memory s x);rewrite After;change(memory fin x=memory s x);rewrite(Fin x Cell);exact(f_equal(fun z:state 64 F=>memory z x)Before).
Qed.
End Qz155f.

Module Qz1560.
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
Import Qzd4 Qz8c Qz1 Qz5 Qz3 Qz81 Qzdcb Qzdca Qz1535 Qz1466 Qzc08.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import alignment.
Import Qz18 Qz1467 Qz11aa Qzebc Qz68b Qz683 Qz66e Qz158 Qz4f Qz4a Qz378 Qz1464 Qz2ac Qzc06 Qz159 Qz11ab Qz54 Qzed5 Qzc09 Qzc0c.
Import Qze99 Qz153c Qz1532 Qz670 Qz1522 Qz17c Qz1524 Qz184 Qze98 Qzf79 Qzeef Qze9f Qzd54 Qz6ad Qz11a9 Qzeed.
Import Qz153d Qz153e Qz154a Qzd52 Qz1ba Qz1557.
Import Qz1558 Qz1559 Qz1538 Qz1537 Qz1c ProtectedGlobal Qz86.
Import Qz155a Qz5f3 Qze1 Qz1c6.
Import Qz155b.

Import Qz155f Qz155c.
Definition preserves_rollback_records {F}(s t:state 64 F)tx log:=forall x,
contained_word tx 72 x \/contained_word log journal_bytes x ->memory t x=memory s x.
End Qz1560.

Module Qz1561.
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
Import Qzd4 Qz8c Qz1 Qz5 Qz3 Qz81 Qzdcb Qzdca Qz1535 Qz1466 Qzc08.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import alignment.
Import Qz18 Qz1467 Qz11aa Qzebc Qz68b Qz683 Qz66e Qz158 Qz4f Qz4a Qz378 Qz1464 Qz2ac Qzc06 Qz159 Qz11ab Qz54 Qzed5 Qzc09 Qzc0c.
Import Qze99 Qz153c Qz1532 Qz1522 Qz17c Qz1524 Qze98 Qzf79 Qzeef Qze9f Qzd54 Qz6ad Qz11a9 Qzeed.
Import Qz153d Qz153e Qz154a Qzd52 Qz1ba Qz1557.
Import Qz1558 Qz1559 Qz1538 Qz1537 Qz1c ProtectedGlobal Qz86.
Import Qz155a Qz5f3 Qze1 Qz1c6.
Import Qz1550 Qz1540 Qz153f Qz670 Qze3.

Import Qz155c Qz1551.
Import Qz155d Qz1542 Qzf0d.

Import Qz1556 Qz8c5 Qz6a5 Qz184.

Import Qz1560 Qz1c7.
Lemma restored_tx_slot {F}(s t:state 64 F)tx log off tab:
w2n tx+72<=dimword 64 ->off+8<=72 ->memaddrs t=memaddrs s ->preserves_rollback_records s t tx log ->
leaf_table_slot s tx off tab ->leaf_table_slot t tx off tab.
Proof.
intros Room Size D Save (Access & Val);split;[rewrite D;exact Access|].
assert(Cell:contained_word tx 72 (tx+n2w off)%w)by(unfold contained_word;rewrite frame_slot_offset by lia;lia).
unfold gas_cell in *;rewrite(Save _ (or_introl Cell));exact Val.
Qed.
End Qz1561.

Module Qz1562.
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
Import Qzd4 Qz8c Qz1 Qz5 Qz3 Qz81 Qzdcb Qzdca Qz1535 Qz1466 Qzc08.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import alignment.
Import Qz18 Qz1467 Qz11aa Qzebc Qz68b Qz683 Qz66e Qz158 Qz4f Qz4a Qz378 Qz1464 Qz2ac Qzc06 Qz159 Qz11ab Qz54 Qzed5 Qzc09 Qzc0c.
Import Qze99 Qz153c Qz1532 Qz1522 Qz17c Qz1524 Qze98 Qzf79 Qzeef Qze9f Qzd54 Qz6ad Qz11a9 Qzeed.
Import Qz153d Qz153e Qz154a Qzd52 Qz1ba Qz1557.
Import Qz1558 Qz1559 Qz1538 Qz1537 Qz1c ProtectedGlobal Qz86.
Import Qz155a Qz5f3 Qze1 Qz1c6.
Import Qz1550 Qz1540 Qz153f Qz670 Qze3.

Import Qz155c Qz1551.
Import Qz155d Qz1542 Qzf0d.

Import Qz1556 Qz8c5 Qz6a5 Qz184.

Import Qz1560 Qz1c7.

Import Qz1561.
Definition retained_inner_layout (top:word 64)(old:table_instance)(next:word 64)(row:table_instance):=
table_address row=table_address old /\table_bytes row=table_bytes old /\w2n top<=w2n next /\
forall b len,instance_segments row b len ->instance_segments old b len \/w2n top<=w2n b.




Lemma retained_inner_key top old next row key:retained_inner_layout top old next row ->
journal_key_region top old key ->journal_key_region next row key.
Proof.
intros(Id & Size & Grow & Regions)(stop & A & B & Fits & Low & Apart).
exists stop;split;[exact A|split;[exact B|split;[rewrite Size;exact Fits|split;[lia|]]]].
intros b len Seg;destruct(Regions b len Seg)as[S|Fresh];[exact(Apart b len S)|left;lia].
Qed.














Lemma relocated_inner_layout {F}(s:state 64 F)hp row next nodes order:
truncate_row s next(Qzed5.relocated_row row hp nodes order) ->w2n hp<=w2n next ->
retained_inner_layout hp row next(Qzed5.relocated_row row hp nodes order).
Proof.
intros((_ & _ & _ & _ & _ & _ & _ & _ & pos & z & ls & free & Lay & _) & _)Grow.
destruct Lay as((Head & NodeEnd & OrdEnd) & Key & KeyEnd & _).
split;[reflexivity|split;[reflexivity|split;[exact Grow|]]].
intros b len [(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]].
- left;left;auto.
- right;apply N.le_refl.
- right;cbn[Qzed5.relocated_row table_address table_arrays_at array_keys array_nodes array_order]in *;lia.
- right;cbn[Qzed5.relocated_row table_address table_arrays_at array_keys array_nodes array_order]in *;lia.
Qed.
Theorem surviving_inner_key_history {F}(s t:state 64 F)tx log count oldcount hp next oldrows rows:
count<=oldcount ->oldcount<=journal_capacity ->w2n log+journal_bytes<=dimword 64 ->
preserves_rollback_records s t tx log ->
(forall r,List.In r oldrows ->w2n tx+72<=w2n(table_address r) /\retained_journal_keys s log oldcount hp r) ->
(forall r,List.In r rows ->exists old,List.In old oldrows /\retained_inner_layout hp old next r) ->
forall r,List.In r rows ->w2n tx+72<=w2n(table_address r) /\retained_journal_keys t log count next r.
Proof.
intros Le Cap Fit Frame Hist Move r I;destruct(Move r I)as(old & O & Line).
destruct(Hist old O)as(Low & Keys);pose proof Line as(Id & _);split;[rewrite Id;exact Low|].
apply(retained_keys_transport s t log count oldcount hp next old r Le Id);[|intros k;exact(retained_inner_key hp old next r k Line)|exact Keys].
intros i off Lt Off;assert(Size:off+8<=32)by(destruct Off as[->| ->];lia).
destruct(journal_slot_range log i ltac:(lia)Fit)as(Pos & End).
unfold gas_cell;apply Frame;right;unfold contained_word;rewrite frame_slot_offset by lia;lia.
Qed.
End Qz1562.

Module Qz1563.
Import Base Classical.
Import words.
Import lemmas.
Import string.
Import finite_map.
Import extra.
Import mlstring.
Import panLang.
Import panSem.

Import Ast.
Import Qzd4 Qz8c Qz1 Qz5 Qz3 Qz81 Qzdcb Qzdca Qz1535 Qz1466 Qzc08.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import alignment.
Import Qz1538 Qz1ba Qz18 Qz1467 Qz11aa Qzebc Qz68b Qz683 Qz66e Qz158 Qz4f Qz4a Qz378 Qz1464 Qz2ac Qzc06 Qz159 Qz11ab Qz54 Qzed5 Qzc09 Qzc0c.
Import Qze99 Qz153c Qz1532 Qz670 Qz1522 Qz17c Qz1524 Qz184 Qze98 Qzf79 Qzeef Qze9f Qzd54 Qz6ad Qz11a9 Qzeed.
Import Qz153d Qz1521.
Lemma updated_inner_registry prior src row:
List.In src prior ->table_address row=table_address src ->table_bytes row=32 ->table_bytes src=32 ->
forall ptr,registered_storage_table(row::keep_other_storage_rows row prior)ptr <->registered_storage_table prior ptr.
Proof.
intros In Id W S ptr;split.
- intros(q & [<-|Other] & A & Width);[exists src;split;[exact In|split;congruence]|].
exists q;apply other_storage_rows in Other;exact(conj(proj1 Other)(conj A Width)).
- intros(q & I & A & Width);destruct(classic(table_address q=table_address row))as[Eq|Ne].
+ exists row;split;[left;reflexivity|split;congruence].
+ exists q;split;[right;apply other_storage_rows;auto|auto].
Qed.
Theorem updated_transaction_inner {F}(s t:state 64 F)tx hp top log buf outer prior src row:
transaction_storage_directory s tx hp log buf outer prior ->List.In src prior ->88<=w2n tx ->w2n tx+72<=w2n(table_address src) ->
heap_ptr_at t top ->aligned 3 top ->w2n hp<=w2n top<=w2n heap_limit ->
(forall k,List.In k [strlit "ts";strlit "journal";strlit "journal_cap"] ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->
memaddrs t=memaddrs s ->be t=be s ->older_region_framed s t hp src ->
outer_update_form src row hp ->truncate_row t top row ->
transaction_storage_directory t tx top log buf outer (row::keep_other_storage_rows row prior).
Proof.
intros Dir In Tx Order Pt A Size G Dom Byte Keep Form New.
destruct Dir as(Ts & (Slot & Tab) & Base & Align & H & Fit & J & Cap & Dir & Owned).
pose proof Dir as(R & JL & Old & Pairs).
destruct(Old src In)as(Src & (Width & Buf) & L & Sep).
assert(Id:table_address row=table_address src /\table_bytes row=32)by(destruct Form as[->|(ns & ord & ->)];exact(conj eq_refl Width)).
assert(TxEnd:w2n tx+72<=w2n hp)by(pose proof(row_segments_below s hp src _ _ Src(or_introl(conj eq_refl eq_refl)));lia).
assert(Field:leaf_table_slot t tx 32(table_address outer)).
{ split;[rewrite Dom;exact Slot|unfold gas_cell in *;rewrite(Keep tx 72);[exact Tab|exact Tx|lia|exact TxEnd|exact(earlier_region_apart s hp src tx 72 Src Order)|]].
unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia. }
assert(Cells:forall q,truncate_row s hp q ->apart_from(instance_segments q)src ->forall b n x,instance_segments q b n ->contained_word b n x ->memory t x=memory s x).
{ intros q ((Low & Wide & W & Rep) & _) Apart b n x Seg Cell.
destruct(reusable_table_contents_segments s hp _ _ _ _ Rep Low W b n Seg)as(B & Len & End).
exact(Keep b n x B Len End ltac:(intros c k d l[-> ->] D;exact(Apart b n d l Seg D))Cell). }
assert(Peers:forall q,truncate_row s hp q ->apart_from(instance_segments q)src ->truncate_row t top q /\apart_from(instance_segments q)row).
{ intros q Q Apart;split.
- apply(raise_row_bound t hp top q);[exact(truncate_row_segments s t hp q Q Dom Byte(Cells q Q Apart))|lia].
- destruct Form as[->|(ns & ord & ->)];[exact Apart|];intros b n c k Seg Sg.
exact(relocated_row_keeps_segment_apart t src hp ns ord top b n(proj1 New)(row_segments_below s hp q b n Q Seg)
(Apart b n _ _ Seg(or_introl(conj eq_refl eq_refl))) b n c k(conj eq_refl eq_refl)Sg). }
pose proof(storage_directory_hit s t hp top log buf outer prior src row Dir In(proj1 Id)(proj2 Id)(proj1(Peers outer R Sep))New
ltac:(intros q Q _ Apart;exact(Peers q Q Apart)))as Done.
refine(conj _(conj Field(conj _(conj A(conj Pt(conj(proj2 Size)(conj _(conj _(conj Done _)))))))));try lia;try(rewrite G by(cbn;tauto);assumption).
destruct(owned_terminal_segments s t hp outer _ _ R Dom (Cells outer R Sep)Owned)as(ns & nx & N1 & N2 & Rows).
exists ns,nx;refine(conj N1(conj N2 _));intros i value B Tg Vl;apply(proj2(updated_inner_registry prior src row In(proj1 Id)(proj2 Id)Width value));exact(Rows i value B Tg Vl).
Qed.
End Qz1563.

Module Qz1564.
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
Import Qzd4 Qz8c Qz1 Qz5 Qz3 Qz81 Qzdcb Qzdca Qz1535 Qz1466 Qzc08.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import alignment.
Import Qz1538 Qz18 Qz1467 Qz11aa Qzebc Qz66e Qz158 Qz4f Qz4a Qz378 Qz1464 Qz2ac Qzc06 Qz159 Qz11ab Qz54 Qzed5 Qzc09 Qzc0c.
Import Qz153c Qz1532 Qz670 Qz1522 Qz1524 Qz184 Qze98 Qzf79 Qzeef Qzd54 Qz6ad Qz11a9 Qzeed.
Import Qz153d Qz153e Qze9a Qz10bf Qz683 Qz68b Qz17c Qze9f Qz1ba.
Import Qz1563 Qz1378 Qzeb3 Qzd52.
Theorem inner_rollback_table_update {F}(s t:state 64 F)tx hp log buf outer prior src rv:
transaction_storage_directory s tx hp log buf outer prior ->List.In src prior ->88<=w2n tx ->w2n tx+72<=w2n(table_address src) ->88<=w2n log ->
mapped s ->has_word s(strlit "t")(table_address src) ->
((exists addr value,has_word s(strlit "key")addr /\has_word s(strlit "value")value /\journal_key_region hp src addr /\evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return rv),t)) \/
evaluate(function_body guestFn_htab_del,s)=(Some(panSem.Return rv),t)) ->
exists top row,w2n hp<=w2n top /\outer_update_form src row hp /\truncate_row t top row /\
transaction_storage_directory t tx top log buf outer (row::keep_other_storage_rows row prior) /\forall x,contained_word log journal_bytes x ->memory t x=memory s x.
Proof.
intros Dir In Tx Ord Low M T Op;pose proof Dir as(_ & _ & _ & A & H & Fit & _ & _ & (_ & _ & Old & _) & _).
destruct(Old src In)as(R & (Width & _) & End & _).
pose proof(row_segments_below s hp src _ _ R(or_introl(conj eq_refl eq_refl)))as Header.
assert(Result:exists top row,heap_ptr_at t top /\aligned 3 top /\w2n hp<=w2n top<=w2n heap_limit /\outer_update_form src row hp /\truncate_row t top row /\
(forall k,List.In k [strlit "ts";strlit "journal";strlit "journal_cap"] ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) /\memaddrs t=memaddrs s /\be t=be s /\older_region_framed s t hp src).
{ destruct Op as[(key & value & K & V & Reg & Run)|Run].
- destruct(setter_layout_globals s t hp rv M H A Fit Run)as(Names & top & Pt & Al & Size).
assert(New:exists row,outer_update_form src row hp /\truncate_row t top row).
{ destruct(resident_query_truncate_result s t hp src key value rv R H A Fit(journal_region_query hp src key Reg)M T K V Run)as[Same|(ns & ord & ht & Ht & _ & Moved)].
- exists src;exact(conj(or_introl eq_refl)(raise_row_bound t hp top src Same(proj1 Size))).
- unfold heap_ptr_at in Ht,Pt;rewrite Pt in Ht;injection Ht as <-;exists(Qzed5.relocated_row src hp ns ord);split;[right;exists ns,ord;reflexivity|exact Moved]. }
all:destruct New as(row & Form & New);exists top,row;destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _);refine(conj Pt(conj Al(conj Size(conj Form(conj New(conj _ (conj D(conj B _)))))))).
all:try solve[intros k [<-|[<-|[<-|[]]]];[apply Names;cbn;tauto| |];destruct journal_globals_fixed as[(Js & Jt)(Cs & Ct)];[exact(run_keeps_key _ _ Jt (function_body guestFn_htab_set,s)(proj1 M)eq_refl _ _ Run)|exact(run_keeps_key _ _ Ct (function_body guestFn_htab_set,s)(proj1 M)eq_refl _ _ Run)]].
all:intros b n x B0 Len E Apart Cell;apply(separated_row_set_word s t hp src key value rv x(proj1 R)H Fit M T K V Run);exists b,n;exact(conj B0(conj Len(conj E(conj(proj1(apart_as_segments _ src)Apart b n(conj eq_refl eq_refl))Cell)))).
- destruct(linked_member_delete s t hp src rv(proj1 R)(proj2 R)(proj1 M)T Run)as(Rep & Shape).
assert(New:truncate_row t hp src)by(destruct(proj1 R)as(Base & Wide & W & _);exact(conj(conj Base(conj Wide(conj W Rep)))Shape)).
assert(Pt:heap_ptr_at t hp)by(unfold heap_ptr_at;rewrite(Qze9f.delete_global_read s t (strlit "heap_ptr")rv ltac:(cbn;tauto)(proj1 M)Run);exact H).
exists hp,src;destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _);refine(conj Pt(conj A(conj(conj(N.le_refl _)Fit)(conj(or_introl eq_refl)(conj New(conj _ (conj D(conj B _)))))))).
+ intros k [<-|[<-|[<-|[]]]];[apply(Qze9f.delete_global_read s t (strlit "ts")rv ltac:(cbn;tauto)(proj1 M)Run)| |];destruct journal_globals_fixed as[(Js & Jt)(Cs & Ct)];[exact(run_keeps_key _ _ Jt (function_body guestFn_htab_del,s)(proj1 M)eq_refl _ _ Run)|exact(run_keeps_key _ _ Ct (function_body guestFn_htab_del,s)(proj1 M)eq_refl _ _ Run)].
+ intros b n x L Size Top Apart Cell;apply(runtime_delete_writes s t src hp rv(proj1 R)(proj1 M)T Run);intros(c & k & Seg & Start & Finish).
pose proof(Apart b n c k(conj eq_refl eq_refl)Seg)as Sep;unfold contained_word in Cell;unfold segment_apart in Sep;destruct Sep;lia. }
destruct Result as(top & row & Pt & Al & Size & Form & New & Names & D & B & Keep).
exists top,row;refine(conj(proj1 Size)(conj Form(conj New(conj _ _)))).
- exact(updated_transaction_inner s t tx hp top log buf outer prior src row Dir In Tx Ord Pt Al Size Names D B Keep Form New).
- intros x Cell;apply(Keep log journal_bytes x Low ltac:(change(24<=16777216);lia)ltac:(lia)(earlier_region_apart s hp src log journal_bytes R End)Cell).
Qed.
End Qz1564.

Module Qz1565.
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
Import Qzd4 Qz8c Qz1 Qz5 Qz3 Qz81 Qzdcb Qzdca Qz1535 Qz1466 Qzc08.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import alignment.
Import Qz18 Qz1467 Qz11aa Qzebc Qz68b Qz683 Qz66e Qz158 Qz4f Qz4a Qz378 Qz1464 Qz2ac Qzc06 Qz159 Qz11ab Qz54 Qzed5 Qzc09 Qzc0c.
Import Qze99 Qz153c Qz1532 Qz1522 Qz17c Qz1524 Qze98 Qzf79 Qzeef Qze9f Qzd54 Qz6ad Qz11a9 Qzeed.
Import Qz153d Qz153e Qz154a Qzd52 Qz1ba Qz1557.
Import Qz1558 Qz1559 Qz1538 Qz1537 Qz1c ProtectedGlobal Qz86.
Import Qz155a Qz5f3 Qze1 Qz1c6.
Import Qz1550 Qz1540 Qz153f Qz670 Qze3.

Import Qz155c Qz1551.
Import Qz155d Qz1542 Qzf0d.

Import Qz1556 Qz8c5 Qz6a5 Qz184.

Import Qz1560 Qz1c7.

Import Qz1561.

Import Qz1562 Qz1563.
Definition inner_registry_layout hp prior next rows:=forall r,List.In r rows ->
exists old,List.In old prior /\retained_inner_layout hp old next r.
Lemma inner_registry_unchanged hp prior next:w2n hp<=w2n next ->inner_registry_layout hp prior next prior.
Proof.
intros Grow r I;exists r;split;[exact I|split;[reflexivity|split;[reflexivity|split;[exact Grow|auto]]]].
Qed.
Lemma updated_inner_registry_layout {F}(s:state 64 F)hp prior src next row:
List.In src prior ->w2n hp<=w2n next ->outer_update_form src row hp ->truncate_row s next row ->
inner_registry_layout hp prior next(row::keep_other_storage_rows row prior).
Proof.
intros In Grow Form Row r [<-|Other].
- exists src;split;[exact In|];destruct Form as[->|(nodes & order & ->)].
+ split;[reflexivity|split;[reflexivity|split;[exact Grow|auto]]].
+ exact(relocated_inner_layout s hp src next nodes order Row Grow).
- apply other_storage_rows in Other;exact(inner_registry_unchanged hp prior next Grow r(proj1 Other)).
Qed.


Theorem updated_rollback_key_history {F}(s t:state 64 F)tx log count oldcount hp next prior src row:
count<=oldcount ->oldcount<=journal_capacity ->w2n log+journal_bytes<=dimword 64 ->
preserves_rollback_records s t tx log ->List.In src prior ->w2n hp<=w2n next ->outer_update_form src row hp ->
truncate_row t next row ->
(forall r,List.In r prior ->w2n tx+72<=w2n(table_address r) /\retained_journal_keys s log oldcount hp r) ->
forall r,List.In r(row::keep_other_storage_rows row prior) ->
w2n tx+72<=w2n(table_address r) /\retained_journal_keys t log count next r.
Proof.
intros Le Cap Fit Frame I Grow Form Row Keys;exact(surviving_inner_key_history s t tx log count oldcount hp next prior _
Le Cap Fit Frame Keys(updated_inner_registry_layout t hp prior src next row I Grow Form Row)).
Qed.
End Qz1565.

Module Qz1566.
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
Import Qzd4 Qz8c Qz1 Qz5 Qz3 Qz81 Qzdcb Qzdca Qz1535 Qz1466 Qzc08.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import alignment.
Import Qz18 Qz1467 Qz11aa Qzebc Qz68b Qz683 Qz66e Qz158 Qz4f Qz4a Qz378 Qz1464 Qz2ac Qzc06 Qz159 Qz11ab Qz54 Qzed5 Qzc09 Qzc0c.
Import Qze99 Qz153c Qz1532 Qz1522 Qz17c Qz1524 Qze98 Qzf79 Qzeef Qze9f Qzd54 Qz6ad Qz11a9 Qzeed.
Import Qz153d Qz153e Qz154a Qzd52 Qz1ba Qz1557.
Import Qz1558 Qz1559 Qz1538 Qz1537 Qz1c ProtectedGlobal Qz86.
Import Qz155a Qz5f3 Qze1 Qz1c6.
Import Qz1550 Qz1540 Qz153f Qz670 Qze3.

Import Qz155c Qz1551.
Import Qz155d Qz1542 Qzf0d.

Import Qz1556 Qz8c5 Qz6a5 Qz184.

Import Qz1560 Qz1c7.

Import Qz1561.

Import Qz1562 Qz1563.

Import Qz155b Qz155f Qz1564 Qz1565 Qz155e.

Definition inner_key_history {F}(s:state 64 F)(tx:word 64) log count hp rows:=forall r,List.In r rows ->
w2n tx+72<=w2n(table_address r) /\retained_journal_keys s log count hp r.
Definition full_journal_directory {F}(s:state 64 F)tx (floor:word 64) log buf address prior count:=
exists hp outer rows,(forall ptr,registered_storage_table rows ptr <->registered_storage_table prior ptr) /\
w2n floor<=w2n hp /\table_address outer=address /\transaction_storage_directory s tx hp log buf outer rows /\
retained_journal_pointers s log count outer rows /\retained_journal_keys s log count hp outer /\inner_key_history s tx log count hp rows.
Lemma full_directory_frame {F}(s t:state 64 F)tx floor log buf address prior count:state_frame t=state_frame s ->
full_journal_directory s tx floor log buf address prior count ->full_journal_directory t tx floor log buf address prior count.
Proof.
intros Frame(hp & outer & rows & Registry & Grow & Id & Dir & Ptr & Keys & Inner).
pose proof(f_equal (@memory 64 F)Frame:memory t=memory s)as Mem.
exists hp,outer,rows;refine(conj Registry(conj Grow(conj Id(conj(transaction_directory_same_frame s t _ _ _ _ _ _ Frame Dir)(conj _ (conj _ _)))))).
- unfold retained_journal_pointers,gas_cell;rewrite Mem;exact Ptr.
- unfold retained_journal_keys,gas_cell;rewrite Mem;exact Keys.
- unfold inner_key_history,retained_journal_keys,gas_cell;rewrite Mem;exact Inner.
Qed.
Lemma rollback_outer_key_directory {F}(s t:state 64 F)tx floor log buf address prior count:
mapped s ->88<=w2n tx ->w2n tx+72<=w2n address ->88<=w2n log ->0<w2n count<=journal_capacity ->
FLOOKUP(globals s)journal_key=Some(ValWord count) ->full_journal_directory s tx floor log buf address prior(w2n count) ->
gas_cell s(journal_slot log(count-n2w 1)%w)0=Word address ->evaluate(journal_body,s)=(None,t) ->
preserves_rollback_records s t tx log /\full_journal_directory t tx floor log buf address prior(w2n(count-n2w 1)%w).
Proof.
intros M Tx Ord Low Cap C(hp & outer & rows & Registry & Grow & Id & Dir & Ptr & Keys & Inner)Target B.
destruct(framed_outer_rollback s t tx hp log buf outer rows count M Dir Tx ltac:(congruence) Low C Cap Ptr Keys ltac:(congruence)B)
as(_ & Save & top & row & More & Addr & Post & Retained & Copies).
pose proof(outer_transaction_frame s t tx hp log buf outer rows count M Dir Tx ltac:(congruence) C Cap Ptr Keys ltac:(congruence)B)as TxSave.
assert(Keep:preserves_rollback_records s t tx log)by(intros x [Cell|Cell];[exact(TxSave x Cell)|exact(Save x Cell)]).
split;[exact Keep|];exists top,row,rows;refine(conj Registry(conj(N.le_trans _ _ _ Grow More)(conj(eq_trans Addr Id)(conj Post(conj Retained(conj Copies _)))))).
pose proof Dir as(_ & _ & _ & _ & _ & _ & _ & _ & (R & L & _) & _).
pose proof(row_segments_below s hp outer _ _ R(or_introl(conj eq_refl eq_refl)))as Header.
assert(Lt:w2n(count-n2w 1)%w<=w2n count)by(rewrite word_sub_w2n by(apply WORD_LS;change(1<=w2n count);lia);lia).
exact(surviving_inner_key_history s t tx log _ _ hp top rows rows Lt(proj2 Cap)ltac:(pose proof(w2n_lt hp);lia)Keep Inner(inner_registry_unchanged hp rows top More)).
Qed.
End Qz1566.

Module Qz1567.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1024 Qz102a Qz3ae Qz332 Qz318 Qz7c1 Qzc54 Qz3ab Qz11ed Qz382 Qz17a.
Import Parameters.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import panSem.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import Qz3 Qz5 Qz1 Qz2c8 Qz2b5 Qz17b Qz2c Qz899 Qz8b0 Qz378 Qz101d Qzde.
Import Qz4a Qzd4 Qz8b1 Qz8b5 Qz1bd Qz1da Qz1a9 Qz1b3 Qz81 Qz54 Qz8b6 Qzd65.
Import Qzd66 Qzddd Qz18 Qz17c ProtectedGlobal Qz159 Qz4f Qze3 Qzdde Qze65 Qz2ee Qz2c2.
Import Qz3c8 Qzc Qz10 Qz8c Qz190 Qz4c6 Qz473 Qze66 Qz4c0 Qz4b7.
Import Qze67 Qze6a Qze68 Qz173 Qz479 Qz31e Qze50 Qzdf7 Qz2ac Qz120 Qzdb Qze1.
Import Qze6b Qze6c Qz477 Qz55 Qze72 Qze73 Qze6f Qze71 Qz4f5 Qze8f Qze8e PlacedSites.
Import Qzfc7 Qzfc8 Qzfc9 Qz4c4 Qzf24 Qz60f Qz68 Qz149 Qz3d2 Qzfd3 RunInvCont Qzfca.
Import Qze89 Qzfcc SiteEm Qzfbe Qzfbd Qzfa9 Qzfaf Qzf98 Qzfbb.
Import Qzfbc Qzfa1 Qzfcf Qzfd4 Qzfd5 Qzfd1 Qz459 Qz458 Qz45c Qze82 Qze78 Qzfd6.
Import Qze79 HandlerFam3 Qzfd7 CoreSites2 Qzfa3 Qzfc3 Qze7a Qze7e Qze7d Qze77 CoreSites3.
Import Qz100d Qz17d Qz9d Qz1a8 Qz100e Qz63 Qz67 Qz2ef Qz100f Qzc14 Qz4f9 Qz1010.
Import Qzfb5 Qzfb4 Qzea Qzfab Qz18e Qzf9f Qzdd Qzf9e Qz1011 Qz1018 Qz1019 Qz101a.
Import Qz101c Qz418 Qz416 Qz414 Qz7 Qzfbf Qz1017 Qz4d Qz1c6 Qz101e Qz97d Qz101f.
Import Qz1020 Qz1021 Qz1022 Qz1023 Qz1029 Qz5ff Qz1114 Qz333 Qz3ad Qz2db Qz1e Qz3ac.
Import Qz319 Qz5be Qz11e9 Qz11df Qz11e0 Qz11e7 Qzdfc Qz3b7 Qz1009 Qz11ea Qzaa9.
Import Qzbcc Qzab2 Qz873 Qz874 Qz708 Qz82 Qzfda Qz1c3 Qz6fe Qzfdb.
Import Qzcef Qzfdd Qzfde Qzbce Qzab1 Qz150 Qz898 Qzcf0 Qz5c0 Qz44f.
Import Qz32a Qz23 Qz31b Qz31f Qz6ad Qzcfc Qz44a Qz45a Qzaac Qz3de Qz41a Qz64a.
Import Qz649 Qz629 Qz627 Qz3b3 Qz5f9 Qz317 Qz5fb Qz381 Qz8e9 Qzd03 Qz5bf.
Import Qzfe0 Qz5d5 Qz5bd Qz61c Qz630 Qz5fa Qz88f Qz5fc Qz316 Qz330.
Import Qz5fd Qz64e Qz389 Qz32b Qz329 Qze97 Qz62d Qz709 Qzaa7 Qz331 Qz600 Qz647.
Import Qzff0 Qzfef Qzff1 Qz16f Qz8f Qz5bb Qz697 Qzcf1 Qzab6 Qzfdc.
Import Qzfee Qzfe1 Qzef Qzd0 Qza1 Qzed Qzf0 Qzf1 Qz4c Qz42 Qzf2 Qz3a0.
Import Qzf3 Qz2c5 Qz4e8 Qz610 Qz2ec Qz3e4 Qze74 Qz88c Qze75 Qze76 Qze7f.
Import Qze80 Qz6b4 Qz456 Qz2df Qze83 Qze84 Qze87 Qze88 Qz2c4 Qzfa6 Qzd7b Qz2b8.
Import Qz304 Qzfa7 Qzfd0 Qzff2 Qzff8 Qzff9 LowCells Qzffa Qzffb Qzffe Qzfff Qzdbc.
Import Qz6f5 Qz1000 Qz1001 Qz1002 Qz4a2 Qz1003 Qz1007 Qz450 Qz4a6.
Import Qz4a5 Qz11eb Qz11ec Qz1004 Qz1006 Qzd75 Qz4a1 Qz1005 Qz11e8 Qz11e2 Qz8c7.
Import Qzcb7 Qzd5d Qzd64 Qzd5e Qz8b7 Qz8f2 Qz10d5 Qz679 Qzbfc Qz1197 Qz8b8 Qz906.
Import Qz1195 Qz1196 Qz8d7 Qz115c Qz116d Qz1136 Qzcca Qz876 Qz6ac Qzccc Qz10aa Qzd51.
Import Qz1191 Qz1194 Qzab5 Qz109b Qz1190 Qz118b Qz117f Qz1182 Qz1180 Qz114a Qz111f Qz1157.
Import Qz114e Qzdd7 Qz8c3 Qzdd9 Qzcdb Qz1099 Qz1181 Qzde2 Qzd60 Qz670 Qzd71 Qz8c5.
Import Qz6aa Qz6a5 Qzc0c Qze30 Qzf34 Qz118f Qzc08 Qz184 Qz662 Qz11e3 Qz957 Qzaff.
Import Qzb00 Qzaea Qze0 Qz628 Qz877 Qz4ff Qz890 Qz8b9 Qz8d0 Qz3b8 Qzf7 Qz453.
Import Qz8d4 Qz6a4 Qz6a6 Qz8cb Qz8dd Qz676 Qz8de Qz8ec Qz8eb Qz8f3 Qz8ea.
Import Qz8e6 Qz7c5 Qz8f4 Qz362 Qz883 Qze6 Qz8f5 Qz8fd Qz8fe Qz8ff Qz908 Qz8f6.
Import Qzae4 Qzae5 Qzb01 Qzae6 Qzb02 Qzb03 Qzb1d Qzb5f Qzb9c Qzb1e Qzb5c Qzb5b.
Import Qz82c Qzb9d Qzba0 Qzc4a Qzc53 Qzc55 Qzc7f Qzc80 Qzc75 Qzc49 Qzc81 Qzc87.
Import Qzc85 Qzc88 Qz624 Qzcab Qzcac Qzc77 Qzc63 Qzc60 Qzfc Qz2e9 Qz4fa Qzcad.
Import Qz1c2 Qzcb0 Qzcaf Qzcb3 Qzcb8 Qzcb9 Qzd1f Qzd20 Qzd21 Qzd22 Qzd23 Qzd45.
Import Qzd43 Qzd41 Qzd46 Qzd57 Qzd58 Qzcc1 Qzcc3 Qzcc2 Qzc0b Qzd59 Qzd5a Qzd4f.
Import Qzd52 Qzc09 Qzd5b Qz5ad Qzc06 Qz663 Qzc07 Qzd5f Qzd6f Qz6a8 Qzdda Qz455.
Import Qz2f2 Qz197 Qzcee Qzd14 Qzd13 Qzddb Qze2e Qz927 Qze2f Qz64 Qz11e4 Qz11e5.
Import Qz11e6 Qzde0.
Import Qz11ff.
Import panProps.
Import finite_map alist.
Import extra.
Import words alignment.
Import Qzff4 Qz11f2 Qz11f5 Qz11f4 Qz1200 Qz1201.
Import Qz1202 Qz11f6 Qz11f1 Qz1204 Qz1207 Qz1205 Qz1208.
Import Qzc74 Qz120b Qz11f7 Qz11f8 Qz11f9 Qz11fa.
Import Qze86 Qz11ef Qz11ee Qz11f0 Qz49e Qz11fb Qz75 Qz76 Qze43 Qz5f7 Qz11f3.
Import Qz87 Qz4e Qz334 Qz335 Qz40 Qz88 Qz11c Qz7b Qz336 Qz337.
Import Qz369 Qz7e Qz2d7 Qz2b0 Qz7c Qz2b1 Qz207 Qz7f Qz365 Qz175 Qzdf.
Import Qz393 Qz35d Qz364 Qz51 Qz65 Qz2 Qz394 Qz50 Qz395 Qz396.
Import Qz1c Qz26 Qz1c5 Qz398 Qz38b Qz30a Qzc3 Qz399 Qz79 Qz39a Qz39c.
Import Qz39b Qz39d Qz39e Qz39f Qz3a1 Qz3a2 Qz3a3 Qz3a4 Qz3a5 Qz35c Qz3a6 Qz3a9.
Import Qz93 Qz3e9 Qz3e8 Qz3ea Qz3eb Qz30f Qz309 Qz3ec Qz443 Qz446 Qz447.
Import Qz448 Qz449 Qz411 Qz440 Qz44e Qz44d Qz44b Qz2f0 Qz2f1 Qz313 Qz2f4 Qz2dc.
Import Qz2e0 Qz45b Qz45f Qz454 Qz1b4 Qz5d7 Qz32d Qz5d8 Qz5f6 Qz460.
Import Qze8b Qz481 Qz3e6 Qzff3 Qze4b Qzff6 Qzff7 Qz11fc Qz11fd Qz895 Qz1008 Qz11fe.
Import Qz466 Qz321 Qz326 Qz327 Qz328 Qz2ea Qze7 Qz3b5 Qz3b6 Qz3b9 Qz3ba.
Import Qz9f Qz3bc Qz4a0 Qz2e8 Qzf5 Qz74 Qz376 Qz385 Qz384 Qz4a7 Qz4a8 Qz8da.
Import Qz8be Qz8db Qz8bc Qz8cc Qz8ae Qz776 Qz2da Qz64f Qz320 Qzd76 Qzdc3.
Import Qz120c Qz1215.
Import Qz1206 Qzafc Qzaf9 Qz1209 Qz120a Qz1210 Qz1214 Qz1213 Qz4 Qz120f Qz120d.
Import Qz625 Qz204 Qz8 Qz38c Qz41b.
Import Qz121b Qz121a.
Import Parameters SourceSemantics.
Import option.
Import Qz1219 Qz1216 Qz1217 Qz1218 Qzc91 Qzc8f Qz2aa Qzc92 Qzc8d Qzc8e Qz171 Qz170.
Import Qz1c7 Qz38f Qz44 Qz43 Qzc8a Qz56 Qz13 Qzc90 Qz0 Qz28 Qz84 Qz12.
Import Qz2ab Qz4b4 Qzc8b Qzc8c Qz39 Qz3a.
Import Qz11c7 Qz96b Qz96c Qz8d4 Qz624 Qz120d Qz6ad Qz625 Qz121a Qz121c.
Import Qz8e8 Qz154 Qz62f Qz631 Qz632 Qz645 Qz646 Qz640 Qz5ae Qz158.
Import Qz189 Qz16b Qz648 Qz50e Qz607 Qz5af Qz54b Qz64b Qz64c Qz5b9 Qz64d Qz515.
Import Qz5b7 Qz653 Qz652 Qz654 Qz659 Qz65a Qz672 Qz66f Qz673.
Import Qz153 Qz674 Qz14e Qz521 Qz151 Qz527 Qz560 Qz585 Qz549 Qz535 Qz581 Qz51e.
Import Qz675 Qz691 Qz68f Qz683 Qz68b Qz692 Qz5ba Qz67a Qz693 Qz677 Qz6a3.
Import Qz6a2 Qz6a7 Qz6a9 Qz8d1 Qz8d2 Qz8d3 Qz88e Qz8df Qz96a.
Import Qz121d Qz121f Qzc85.
Import Qzc84 Qzcc7 Qzcc6 Qz121e.
Import Qz122a Qz1229.
Import Qz1228 Qz31a Qz31c Qz31d Qz49 Qz1226 LinRel Qz1225 Qz1220 Qz1221 Qz1222 LinDom.
Import Qz363 Qzc9 Qz1227.
Import Qz122b Qz1230 Qz124a Qz1249 Qz1210.
Import ZArith.
Import Qz1211 Qz1212 Qz122d Qz122e Qz122f Qz1239 Qz1233 Qz123f Qz1241 Qz123d Qz1232 Qz123b.
Import Qz123e Qz4f2 Qz623 Qzbcd Qz1245 Qz1244 RmdEffect ShaEffect.
Import Qz124b.

Import Qz1260 Qzca8 Qz121a Qz121d Qz121f Qzc85 Qz11f7.
Import Qz419 Qz124c Qz124f Qzbb3 Qzc82 Qz1251 Qz608 Qz1253 Qz1014 Qz1254 Qzfdf.
Import Qz1255 Qz1256 Qz1257 Qz125a Qzc94 Qzca9 Qz125b Qz125c Qzca7 Qz125d Qz125e.
Import Qz125f Qzc93 Qz1238 Qz1236 Qz1237 Qz122c Qz1235 Qzc9b Qz1261.
Import Qz1262 Qz1263 Qz1264 Qz1265 Qz1266 Qz1267 Qz126b Qz126d Qz126e Qz126f.
Import Qz1216 Qz1024 Qz1022 Qz101a Qzc14 Qz1010 Qz101e Qzff8.
Import Qz189 Qz187 Qze94 Qz155 Qz17e Qz16b Qz159 Qz184 Qz16c Qz167 Qz14e Qz153 Qzd4.
Import Qz629 Qz627 Qz2b5 Qz318 Qz17b Qze78.
Import Classical.
Local Abbreviation sys_body:=(function_body guestFn_process_unchecked_system_transaction).

(* Read-only calls of the setter prefix: htab_find_leaf, memeq, htab_first_diff. *)
Import Qz1381 Qz1270.
Import Qz5 Qz18 Qz1010 Qz81 Qz31e Qz1 Qze97 Qzdcb Qzdcd Qzdca Qzd52 Qz4f Qz67 Qz414 Qz9d Qz7 Qz86 Qz16a Qzef Qz4f5 Qz55 Qz1382 Qzdd3 Qz11fb Qz11fd Qz1011 Qz1262 Qz101e Qzc14 Qz137b Qz4a Qz49.
Import alignment.

Import Qz1321 Qz41a Qz41b Qz416 Qz378 Qz414 Qz44f.
Import Qz1386 Qz190 Qz18e Qz1018 Qz1017 Qz8f Qz8c Qz17d Qz9d Qz4f5.
Import Qz1381 Qz1380 Qz6aa Qz1385.
Import Qz138a Qz152d Qz1528 Qz1387 Qz1389 Qzf0c Qz6f5 Qzd65 Qzde Qze77 Qz318 Qz382 Qz1384 Qz1383 Qz5 Qz1388 Qzdf2 Qz8c5 Qz6a5 Qz8b7 Qzdf7 Qz6ac Qzd52.
Open Scope N_scope.
Import Qzf79 Qz152e Qz1343 Qzf20 Qz152f Qzeed Qz1530 Qz1385 Qz8f Qzef6 Qzc08 Qze99 Qzf83 Qzf13 Qz9d Qz137b Qz670 Qzd62 Qzf18 Qz54.
Import Qz1531 Qz138a Qz1389 Qz1388 Qz126e Qz1218 Qz1524 Qz1522 Qzebc Qz1270 Qz4a Qz8b7 Qz1556 Qz1566 Qz1466 Qz184 Qz8c5 Qzdf2.
Local Opaque guest_table guestAst evaluate.
(* state_restore: the journal rollback loop calls htab_set / htab_del only on its local t. Its caller obligation reduces to
   a registered owner-row table in t at each reached call. *)
Definition targ(q:prog 64):bool:=match q with panLang.Call _ _ (Var Local k::_)=>bool_decide(k=strlit "t") |_=>false end.






(* The per-call residual: local t is a table registered in an owner row, with the runtime tables and builder bounds. *)


(* Rollback targets are owner rows (set_account, set_transient_storage, set_code, the outer storage table) or the reusable
   per-account inner storage table journaled by set_storage; the latter must meet local_ready at the call entry. *)


(* The inner alternative: a registered per-account storage table of the transaction storage directory, placed above tx+72,
   is local_ready at the htab entry whenever the obligation buffer ends by tx. *)


(* Both builder kinds end by tx once the key buffer precedes tx. *)


(* The existing rollback history target predicate known_journal_table splits into the two alternatives of state_restore_obl:
   transaction leaf slots 16/48/64 and the outer table ts+32 are owner rows; registered storage tables are inner rows. *)
End Qz1567.

Module Qz1568.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1024 Qz102a Qz3ae Qz332 Qz318 Qz7c1 Qzc54 Qz3ab Qz11ed Qz382 Qz17a.
Import Parameters.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import panSem.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import Qz3 Qz5 Qz1 Qz2c8 Qz2b5 Qz17b Qz2c Qz899 Qz8b0 Qz378 Qz101d Qzde.
Import Qz4a Qzd4 Qz8b1 Qz8b5 Qz1bd Qz1da Qz1a9 Qz1b3 Qz81 Qz54 Qz8b6 Qzd65.
Import Qzd66 Qzddd Qz18 Qz17c ProtectedGlobal Qz159 Qz4f Qze3 Qzdde Qze65 Qz2ee Qz2c2.
Import Qz3c8 Qzc Qz10 Qz8c Qz190 Qz4c6 Qz473 Qze66 Qz4c0 Qz4b7.
Import Qze67 Qze6a Qze68 Qz173 Qz479 Qz31e Qze50 Qzdf7 Qz2ac Qz120 Qzdb Qze1.
Import Qze6b Qze6c Qz477 Qz55 Qze72 Qze73 Qze6f Qze71 Qz4f5 Qze8f Qze8e PlacedSites.
Import Qzfc7 Qzfc8 Qzfc9 Qz4c4 Qzf24 Qz60f Qz68 Qz149 Qz3d2 Qzfd3 RunInvCont Qzfca.
Import Qze89 Qzfcc SiteEm Qzfbe Qzfbd Qzfa9 Qzfaf Qzf98 Qzfbb.
Import Qzfbc Qzfa1 Qzfcf Qzfd4 Qzfd5 Qzfd1 Qz459 Qz458 Qz45c Qze82 Qze78 Qzfd6.
Import Qze79 HandlerFam3 Qzfd7 CoreSites2 Qzfa3 Qzfc3 Qze7a Qze7e Qze7d Qze77 CoreSites3.
Import Qz100d Qz17d Qz9d Qz1a8 Qz100e Qz63 Qz67 Qz2ef Qz100f Qzc14 Qz4f9 Qz1010.
Import Qzfb5 Qzfb4 Qzea Qzfab Qz18e Qzf9f Qzdd Qzf9e Qz1011 Qz1018 Qz1019 Qz101a.
Import Qz101c Qz418 Qz416 Qz414 Qz7 Qzfbf Qz1017 Qz4d Qz1c6 Qz101e Qz97d Qz101f.
Import Qz1020 Qz1021 Qz1022 Qz1023 Qz1029 Qz5ff Qz1114 Qz333 Qz3ad Qz2db Qz1e Qz3ac.
Import Qz319 Qz5be Qz11e9 Qz11df Qz11e0 Qz11e7 Qzdfc Qz3b7 Qz1009 Qz11ea Qzaa9.
Import Qzbcc Qzab2 Qz873 Qz874 Qz708 Qz82 Qzfda Qz1c3 Qz6fe Qzfdb.
Import Qzcef Qzfdd Qzfde Qzbce Qzab1 Qz150 Qz898 Qzcf0 Qz5c0 Qz44f.
Import Qz32a Qz23 Qz31b Qz31f Qz6ad Qzcfc Qz44a Qz45a Qzaac Qz3de Qz41a Qz64a.
Import Qz649 Qz629 Qz627 Qz3b3 Qz5f9 Qz317 Qz5fb Qz381 Qz8e9 Qzd03 Qz5bf.
Import Qzfe0 Qz5d5 Qz5bd Qz61c Qz630 Qz5fa Qz88f Qz5fc Qz316 Qz330.
Import Qz5fd Qz64e Qz389 Qz32b Qz329 Qze97 Qz62d Qz709 Qzaa7 Qz331 Qz600 Qz647.
Import Qzff0 Qzfef Qzff1 Qz16f Qz8f Qz5bb Qz697 Qzcf1 Qzab6 Qzfdc.
Import Qzfee Qzfe1 Qzef Qzd0 Qza1 Qzed Qzf0 Qzf1 Qz4c Qz42 Qzf2 Qz3a0.
Import Qzf3 Qz2c5 Qz4e8 Qz610 Qz2ec Qz3e4 Qze74 Qz88c Qze75 Qze76 Qze7f.
Import Qze80 Qz6b4 Qz456 Qz2df Qze83 Qze84 Qze87 Qze88 Qz2c4 Qzfa6 Qzd7b Qz2b8.
Import Qz304 Qzfa7 Qzfd0 Qzff2 Qzff8 Qzff9 LowCells Qzffa Qzffb Qzffe Qzfff Qzdbc.
Import Qz6f5 Qz1000 Qz1001 Qz1002 Qz4a2 Qz1003 Qz1007 Qz450 Qz4a6.
Import Qz4a5 Qz11eb Qz11ec Qz1004 Qz1006 Qzd75 Qz4a1 Qz1005 Qz11e8 Qz11e2 Qz8c7.
Import Qzcb7 Qzd5d Qzd64 Qzd5e Qz8b7 Qz8f2 Qz10d5 Qz679 Qzbfc Qz1197 Qz8b8 Qz906.
Import Qz1195 Qz1196 Qz8d7 Qz115c Qz116d Qz1136 Qzcca Qz876 Qz6ac Qzccc Qz10aa Qzd51.
Import Qz1191 Qz1194 Qzab5 Qz109b Qz1190 Qz118b Qz117f Qz1182 Qz1180 Qz114a Qz111f Qz1157.
Import Qz114e Qzdd7 Qz8c3 Qzdd9 Qzcdb Qz1099 Qz1181 Qzde2 Qzd60 Qz670 Qzd71 Qz8c5.
Import Qz6aa Qz6a5 Qzc0c Qze30 Qzf34 Qz118f Qzc08 Qz184 Qz662 Qz11e3 Qz957 Qzaff.
Import Qzb00 Qzaea Qze0 Qz628 Qz877 Qz4ff Qz890 Qz8b9 Qz8d0 Qz3b8 Qzf7 Qz453.
Import Qz8d4 Qz6a4 Qz6a6 Qz8cb Qz8dd Qz676 Qz8de Qz8ec Qz8eb Qz8f3 Qz8ea.
Import Qz8e6 Qz7c5 Qz8f4 Qz362 Qz883 Qze6 Qz8f5 Qz8fd Qz8fe Qz8ff Qz908 Qz8f6.
Import Qzae4 Qzae5 Qzb01 Qzae6 Qzb02 Qzb03 Qzb1d Qzb5f Qzb9c Qzb1e Qzb5c Qzb5b.
Import Qz82c Qzb9d Qzba0 Qzc4a Qzc53 Qzc55 Qzc7f Qzc80 Qzc75 Qzc49 Qzc81 Qzc87.
Import Qzc85 Qzc88 Qz624 Qzcab Qzcac Qzc77 Qzc63 Qzc60 Qzfc Qz2e9 Qz4fa Qzcad.
Import Qz1c2 Qzcb0 Qzcaf Qzcb3 Qzcb8 Qzcb9 Qzd1f Qzd20 Qzd21 Qzd22 Qzd23 Qzd45.
Import Qzd43 Qzd41 Qzd46 Qzd57 Qzd58 Qzcc1 Qzcc3 Qzcc2 Qzc0b Qzd59 Qzd5a Qzd4f.
Import Qzd52 Qzc09 Qzd5b Qz5ad Qzc06 Qz663 Qzc07 Qzd5f Qzd6f Qz6a8 Qzdda Qz455.
Import Qz2f2 Qz197 Qzcee Qzd14 Qzd13 Qzddb Qze2e Qz927 Qze2f Qz64 Qz11e4 Qz11e5.
Import Qz11e6 Qzde0.
Import Qz11ff.
Import panProps.
Import finite_map alist.
Import extra.
Import words alignment.
Import Qzff4 Qz11f2 Qz11f5 Qz11f4 Qz1200 Qz1201.
Import Qz1202 Qz11f6 Qz11f1 Qz1204 Qz1207 Qz1205 Qz1208.
Import Qzc74 Qz120b Qz11f7 Qz11f8 Qz11f9 Qz11fa.
Import Qze86 Qz11ef Qz11ee Qz11f0 Qz49e Qz11fb Qz75 Qz76 Qze43 Qz5f7 Qz11f3.
Import Qz87 Qz4e Qz334 Qz335 Qz40 Qz88 Qz11c Qz7b Qz336 Qz337.
Import Qz369 Qz7e Qz2d7 Qz2b0 Qz7c Qz2b1 Qz207 Qz7f Qz365 Qz175 Qzdf.
Import Qz393 Qz35d Qz364 Qz51 Qz65 Qz2 Qz394 Qz50 Qz395 Qz396.
Import Qz1c Qz26 Qz1c5 Qz398 Qz38b Qz30a Qzc3 Qz399 Qz79 Qz39a Qz39c.
Import Qz39b Qz39d Qz39e Qz39f Qz3a1 Qz3a2 Qz3a3 Qz3a4 Qz3a5 Qz35c Qz3a6 Qz3a9.
Import Qz93 Qz3e9 Qz3e8 Qz3ea Qz3eb Qz30f Qz309 Qz3ec Qz443 Qz446 Qz447.
Import Qz448 Qz449 Qz411 Qz440 Qz44e Qz44d Qz44b Qz2f0 Qz2f1 Qz313 Qz2f4 Qz2dc.
Import Qz2e0 Qz45b Qz45f Qz454 Qz1b4 Qz5d7 Qz32d Qz5d8 Qz5f6 Qz460.
Import Qze8b Qz481 Qz3e6 Qzff3 Qze4b Qzff6 Qzff7 Qz11fc Qz11fd Qz895 Qz1008 Qz11fe.
Import Qz466 Qz321 Qz326 Qz327 Qz328 Qz2ea Qze7 Qz3b5 Qz3b6 Qz3b9 Qz3ba.
Import Qz9f Qz3bc Qz4a0 Qz2e8 Qzf5 Qz74 Qz376 Qz385 Qz384 Qz4a7 Qz4a8 Qz8da.
Import Qz8be Qz8db Qz8bc Qz8cc Qz8ae Qz776 Qz2da Qz64f Qz320 Qzd76 Qzdc3.
Import Qz120c Qz1215.
Import Qz1206 Qzafc Qzaf9 Qz1209 Qz120a Qz1210 Qz1214 Qz1213 Qz4 Qz120f Qz120d.
Import Qz625 Qz204 Qz8 Qz38c Qz41b.
Import Qz121b Qz121a.
Import Parameters SourceSemantics.
Import option.
Import Qz1219 Qz1216 Qz1217 Qz1218 Qzc91 Qzc8f Qz2aa Qzc92 Qzc8d Qzc8e Qz171 Qz170.
Import Qz1c7 Qz38f Qz44 Qz43 Qzc8a Qz56 Qz13 Qzc90 Qz0 Qz28 Qz84 Qz12.
Import Qz2ab Qz4b4 Qzc8b Qzc8c Qz39 Qz3a.
Import Qz11c7 Qz96b Qz96c Qz8d4 Qz624 Qz120d Qz6ad Qz625 Qz121a Qz121c.
Import Qz8e8 Qz154 Qz62f Qz631 Qz632 Qz645 Qz646 Qz640 Qz5ae Qz158.
Import Qz189 Qz16b Qz648 Qz50e Qz607 Qz5af Qz54b Qz64b Qz64c Qz5b9 Qz64d Qz515.
Import Qz5b7 Qz653 Qz652 Qz654 Qz659 Qz65a Qz672 Qz66f Qz673.
Import Qz153 Qz674 Qz14e Qz521 Qz151 Qz527 Qz560 Qz585 Qz549 Qz535 Qz581 Qz51e.
Import Qz675 Qz691 Qz68f Qz683 Qz68b Qz692 Qz5ba Qz67a Qz693 Qz677 Qz6a3.
Import Qz6a2 Qz6a7 Qz6a9 Qz8d1 Qz8d2 Qz8d3 Qz88e Qz8df Qz96a.
Import Qz121d Qz121f Qzc85.
Import Qzc84 Qzcc7 Qzcc6 Qz121e.
Import Qz122a Qz1229.
Import Qz1228 Qz31a Qz31c Qz31d Qz49 Qz1226 LinRel Qz1225 Qz1220 Qz1221 Qz1222 LinDom.
Import Qz363 Qzc9 Qz1227.
Import Qz122b Qz1230 Qz124a Qz1249 Qz1210.
Import ZArith.
Import Qz1211 Qz1212 Qz122d Qz122e Qz122f Qz1239 Qz1233 Qz123f Qz1241 Qz123d Qz1232 Qz123b.
Import Qz123e Qz4f2 Qz623 Qzbcd Qz1245 Qz1244 RmdEffect ShaEffect.
Import Qz124b.

Import Qz1260 Qzca8 Qz121a Qz121d Qz121f Qzc85 Qz11f7.
Import Qz419 Qz124c Qz124f Qzbb3 Qzc82 Qz1251 Qz608 Qz1253 Qz1014 Qz1254 Qzfdf.
Import Qz1255 Qz1256 Qz1257 Qz125a Qzc94 Qzca9 Qz125b Qz125c Qzca7 Qz125d Qz125e.
Import Qz125f Qzc93 Qz1238 Qz1236 Qz1237 Qz122c Qz1235 Qzc9b Qz1261.
Import Qz1262 Qz1263 Qz1264 Qz1265 Qz1266 Qz1267 Qz126b Qz126d Qz126e Qz126f.
Import Qz1216 Qz1024 Qz1022 Qz101a Qzc14 Qz1010 Qz101e Qzff8.
Import Qz189 Qz187 Qze94 Qz155 Qz17e Qz16b Qz159 Qz184 Qz16c Qz167 Qz14e Qz153 Qzd4.
Import Qz629 Qz627 Qz2b5 Qz318 Qz17b Qze78.
Import Classical.
Local Abbreviation sys_body:=(function_body guestFn_process_unchecked_system_transaction).

(* Read-only calls of the setter prefix: htab_find_leaf, memeq, htab_first_diff. *)
Import Qz1381 Qz1270.
Import Qz5 Qz18 Qz1010 Qz81 Qz31e Qz1 Qze97 Qzdcb Qzdcd Qzdca Qzd52 Qz4f Qz67 Qz414 Qz9d Qz7 Qz86 Qz16a Qzef Qz4f5 Qz55 Qz1382 Qzdd3 Qz11fb Qz11fd Qz1011 Qz1262 Qz101e Qzc14 Qz137b Qz4a Qz49.
Import alignment.

Import Qz1321 Qz41a Qz41b Qz416 Qz378 Qz414 Qz44f.
Import Qz1386 Qz190 Qz18e Qz1018 Qz1017 Qz8f Qz8c Qz17d Qz9d Qz4f5.
Import Qz1381 Qz1380 Qz6aa Qz1385.
Import Qz138a Qz152d Qz1528 Qz1387 Qz1389 Qzf0c Qz6f5 Qzd65 Qzde Qze77 Qz318 Qz382 Qz1384 Qz1383 Qz5 Qz1388 Qzdf2 Qz8c5 Qz6a5 Qz8b7 Qzdf7 Qz6ac Qzd52.
Open Scope N_scope.
Import Qzf79 Qz152e Qz1343 Qzf20 Qz152f Qzeed Qz1530 Qz1385 Qz8f Qzef6 Qzc08 Qze99 Qzf83 Qzf13 Qz9d Qz137b Qz670 Qzd62 Qzf18 Qz54.
Import Qz1531 Qz138a Qz1389 Qz1388 Qz126e Qz1218 Qz1524 Qz1522 Qzebc Qz1270 Qz4a Qz8b7 Qz1556 Qz1566 Qz1466 Qz184 Qz8c5 Qzdf2.
Import Qz1567 Qz1537 Qz1536 Qzdcb Qz1ba Qz1551 Qz11fb Qz1383 Qz1010 Qz40.
Local Opaque guest_table guestAst evaluate.




Ltac nocall E0 Hc:=rewrite E0 in Hc;cbn[calls_here]in Hc;destruct Hc.
(* One rollback iteration: at any reached call, local t holds the slot-0 word of entry journal_n-1 read at the iteration start. *)


Lemma restore_shape:function_body guestFn_state_restore=
Seq(While(Cmp asm.Lower(Var Local(strlit "snap"))(Var Global(strlit "journal_n")))journal_body)(panLang.Return(Const(n2w 0))).
Proof. vm_compute;reflexivity. Qed.
(* The replay connection: each rollback call's table is the iteration's journal entry; journal_targets with known_journal_table
   splits it into the owner / inner alternatives. The runtime tables and directory facts at the call stay explicit. *)
End Qz1568.

Module Qz1569.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1024 Qz102a Qz3ae Qz332 Qz318 Qz7c1 Qzc54 Qz3ab Qz11ed Qz382 Qz17a.
Import Parameters.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import panSem.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import Qz3 Qz5 Qz1 Qz2c8 Qz2b5 Qz17b Qz2c Qz899 Qz8b0 Qz378 Qz101d Qzde.
Import Qz4a Qzd4 Qz8b1 Qz8b5 Qz1bd Qz1da Qz1a9 Qz1b3 Qz81 Qz54 Qz8b6 Qzd65.
Import Qzd66 Qzddd Qz18 Qz17c ProtectedGlobal Qz159 Qz4f Qze3 Qzdde Qze65 Qz2ee Qz2c2.
Import Qz3c8 Qzc Qz10 Qz8c Qz190 Qz4c6 Qz473 Qze66 Qz4c0 Qz4b7.
Import Qze67 Qze6a Qze68 Qz173 Qz479 Qz31e Qze50 Qzdf7 Qz2ac Qz120 Qzdb Qze1.
Import Qze6b Qze6c Qz477 Qz55 Qze72 Qze73 Qze6f Qze71 Qz4f5 Qze8f Qze8e PlacedSites.
Import Qzfc7 Qzfc8 Qzfc9 Qz4c4 Qzf24 Qz60f Qz68 Qz149 Qz3d2 Qzfd3 RunInvCont Qzfca.
Import Qze89 Qzfcc SiteEm Qzfbe Qzfbd Qzfa9 Qzfaf Qzf98 Qzfbb.
Import Qzfbc Qzfa1 Qzfcf Qzfd4 Qzfd5 Qzfd1 Qz459 Qz458 Qz45c Qze82 Qze78 Qzfd6.
Import Qze79 HandlerFam3 Qzfd7 CoreSites2 Qzfa3 Qzfc3 Qze7a Qze7e Qze7d Qze77 CoreSites3.
Import Qz100d Qz17d Qz9d Qz1a8 Qz100e Qz63 Qz67 Qz2ef Qz100f Qzc14 Qz4f9 Qz1010.
Import Qzfb5 Qzfb4 Qzea Qzfab Qz18e Qzf9f Qzdd Qzf9e Qz1011 Qz1018 Qz1019 Qz101a.
Import Qz101c Qz418 Qz416 Qz414 Qz7 Qzfbf Qz1017 Qz4d Qz1c6 Qz101e Qz97d Qz101f.
Import Qz1020 Qz1021 Qz1022 Qz1023 Qz1029 Qz5ff Qz1114 Qz333 Qz3ad Qz2db Qz1e Qz3ac.
Import Qz319 Qz5be Qz11e9 Qz11df Qz11e0 Qz11e7 Qzdfc Qz3b7 Qz1009 Qz11ea Qzaa9.
Import Qzbcc Qzab2 Qz873 Qz874 Qz708 Qz82 Qzfda Qz1c3 Qz6fe Qzfdb.
Import Qzcef Qzfdd Qzfde Qzbce Qzab1 Qz150 Qz898 Qzcf0 Qz5c0 Qz44f.
Import Qz32a Qz23 Qz31b Qz31f Qz6ad Qzcfc Qz44a Qz45a Qzaac Qz3de Qz41a Qz64a.
Import Qz649 Qz629 Qz627 Qz3b3 Qz5f9 Qz317 Qz5fb Qz381 Qz8e9 Qzd03 Qz5bf.
Import Qzfe0 Qz5d5 Qz5bd Qz61c Qz630 Qz5fa Qz88f Qz5fc Qz316 Qz330.
Import Qz5fd Qz64e Qz389 Qz32b Qz329 Qze97 Qz62d Qz709 Qzaa7 Qz331 Qz600 Qz647.
Import Qzff0 Qzfef Qzff1 Qz16f Qz8f Qz5bb Qz697 Qzcf1 Qzab6 Qzfdc.
Import Qzfee Qzfe1 Qzef Qzd0 Qza1 Qzed Qzf0 Qzf1 Qz4c Qz42 Qzf2 Qz3a0.
Import Qzf3 Qz2c5 Qz4e8 Qz610 Qz2ec Qz3e4 Qze74 Qz88c Qze75 Qze76 Qze7f.
Import Qze80 Qz6b4 Qz456 Qz2df Qze83 Qze84 Qze87 Qze88 Qz2c4 Qzfa6 Qzd7b Qz2b8.
Import Qz304 Qzfa7 Qzfd0 Qzff2 Qzff8 Qzff9 LowCells Qzffa Qzffb Qzffe Qzfff Qzdbc.
Import Qz6f5 Qz1000 Qz1001 Qz1002 Qz4a2 Qz1003 Qz1007 Qz450 Qz4a6.
Import Qz4a5 Qz11eb Qz11ec Qz1004 Qz1006 Qzd75 Qz4a1 Qz1005 Qz11e8 Qz11e2 Qz8c7.
Import Qzcb7 Qzd5d Qzd64 Qzd5e Qz8b7 Qz8f2 Qz10d5 Qz679 Qzbfc Qz1197 Qz8b8 Qz906.
Import Qz1195 Qz1196 Qz8d7 Qz115c Qz116d Qz1136 Qzcca Qz876 Qz6ac Qzccc Qz10aa Qzd51.
Import Qz1191 Qz1194 Qzab5 Qz109b Qz1190 Qz118b Qz117f Qz1182 Qz1180 Qz114a Qz111f Qz1157.
Import Qz114e Qzdd7 Qz8c3 Qzdd9 Qzcdb Qz1099 Qz1181 Qzde2 Qzd60 Qz670 Qzd71 Qz8c5.
Import Qz6aa Qz6a5 Qzc0c Qze30 Qzf34 Qz118f Qzc08 Qz184 Qz662 Qz11e3 Qz957 Qzaff.
Import Qzb00 Qzaea Qze0 Qz628 Qz877 Qz4ff Qz890 Qz8b9 Qz8d0 Qz3b8 Qzf7 Qz453.
Import Qz8d4 Qz6a4 Qz6a6 Qz8cb Qz8dd Qz676 Qz8de Qz8ec Qz8eb Qz8f3 Qz8ea.
Import Qz8e6 Qz7c5 Qz8f4 Qz362 Qz883 Qze6 Qz8f5 Qz8fd Qz8fe Qz8ff Qz908 Qz8f6.
Import Qzae4 Qzae5 Qzb01 Qzae6 Qzb02 Qzb03 Qzb1d Qzb5f Qzb9c Qzb1e Qzb5c Qzb5b.
Import Qz82c Qzb9d Qzba0 Qzc4a Qzc53 Qzc55 Qzc7f Qzc80 Qzc75 Qzc49 Qzc81 Qzc87.
Import Qzc85 Qzc88 Qz624 Qzcab Qzcac Qzc77 Qzc63 Qzc60 Qzfc Qz2e9 Qz4fa Qzcad.
Import Qz1c2 Qzcb0 Qzcaf Qzcb3 Qzcb8 Qzcb9 Qzd1f Qzd20 Qzd21 Qzd22 Qzd23 Qzd45.
Import Qzd43 Qzd41 Qzd46 Qzd57 Qzd58 Qzcc1 Qzcc3 Qzcc2 Qzc0b Qzd59 Qzd5a Qzd4f.
Import Qzd52 Qzc09 Qzd5b Qz5ad Qzc06 Qz663 Qzc07 Qzd5f Qzd6f Qz6a8 Qzdda Qz455.
Import Qz2f2 Qz197 Qzcee Qzd14 Qzd13 Qzddb Qze2e Qz927 Qze2f Qz64 Qz11e4 Qz11e5.
Import Qz11e6 Qzde0.
Import Qz11ff.
Import panProps.
Import finite_map alist.
Import extra.
Import words alignment.
Import Qzff4 Qz11f2 Qz11f5 Qz11f4 Qz1200 Qz1201.
Import Qz1202 Qz11f6 Qz11f1 Qz1204 Qz1207 Qz1205 Qz1208.
Import Qzc74 Qz120b Qz11f7 Qz11f8 Qz11f9 Qz11fa.
Import Qze86 Qz11ef Qz11ee Qz11f0 Qz49e Qz11fb Qz75 Qz76 Qze43 Qz5f7 Qz11f3.
Import Qz87 Qz4e Qz334 Qz335 Qz40 Qz88 Qz11c Qz7b Qz336 Qz337.
Import Qz369 Qz7e Qz2d7 Qz2b0 Qz7c Qz2b1 Qz207 Qz7f Qz365 Qz175 Qzdf.
Import Qz393 Qz35d Qz364 Qz51 Qz65 Qz2 Qz394 Qz50 Qz395 Qz396.
Import Qz1c Qz26 Qz1c5 Qz398 Qz38b Qz30a Qzc3 Qz399 Qz79 Qz39a Qz39c.
Import Qz39b Qz39d Qz39e Qz39f Qz3a1 Qz3a2 Qz3a3 Qz3a4 Qz3a5 Qz35c Qz3a6 Qz3a9.
Import Qz93 Qz3e9 Qz3e8 Qz3ea Qz3eb Qz30f Qz309 Qz3ec Qz443 Qz446 Qz447.
Import Qz448 Qz449 Qz411 Qz440 Qz44e Qz44d Qz44b Qz2f0 Qz2f1 Qz313 Qz2f4 Qz2dc.
Import Qz2e0 Qz45b Qz45f Qz454 Qz1b4 Qz5d7 Qz32d Qz5d8 Qz5f6 Qz460.
Import Qze8b Qz481 Qz3e6 Qzff3 Qze4b Qzff6 Qzff7 Qz11fc Qz11fd Qz895 Qz1008 Qz11fe.
Import Qz466 Qz321 Qz326 Qz327 Qz328 Qz2ea Qze7 Qz3b5 Qz3b6 Qz3b9 Qz3ba.
Import Qz9f Qz3bc Qz4a0 Qz2e8 Qzf5 Qz74 Qz376 Qz385 Qz384 Qz4a7 Qz4a8 Qz8da.
Import Qz8be Qz8db Qz8bc Qz8cc Qz8ae Qz776 Qz2da Qz64f Qz320 Qzd76 Qzdc3.
Import Qz120c Qz1215.
Import Qz1206 Qzafc Qzaf9 Qz1209 Qz120a Qz1210 Qz1214 Qz1213 Qz4 Qz120f Qz120d.
Import Qz625 Qz204 Qz8 Qz38c Qz41b.
Import Qz121b Qz121a.
Import Parameters SourceSemantics.
Import option.
Import Qz1219 Qz1216 Qz1217 Qz1218 Qzc91 Qzc8f Qz2aa Qzc92 Qzc8d Qzc8e Qz171 Qz170.
Import Qz1c7 Qz38f Qz44 Qz43 Qzc8a Qz56 Qz13 Qzc90 Qz0 Qz28 Qz84 Qz12.
Import Qz2ab Qz4b4 Qzc8b Qzc8c Qz39 Qz3a.
Import Qz11c7 Qz96b Qz96c Qz8d4 Qz624 Qz120d Qz6ad Qz625 Qz121a Qz121c.
Import Qz8e8 Qz154 Qz62f Qz631 Qz632 Qz645 Qz646 Qz640 Qz5ae Qz158.
Import Qz189 Qz16b Qz648 Qz50e Qz607 Qz5af Qz54b Qz64b Qz64c Qz5b9 Qz64d Qz515.
Import Qz5b7 Qz653 Qz652 Qz654 Qz659 Qz65a Qz672 Qz66f Qz673.
Import Qz153 Qz674 Qz14e Qz521 Qz151 Qz527 Qz560 Qz585 Qz549 Qz535 Qz581 Qz51e.
Import Qz675 Qz691 Qz68f Qz683 Qz68b Qz692 Qz5ba Qz67a Qz693 Qz677 Qz6a3.
Import Qz6a2 Qz6a7 Qz6a9 Qz8d1 Qz8d2 Qz8d3 Qz88e Qz8df Qz96a.
Import Qz121d Qz121f Qzc85.
Import Qzc84 Qzcc7 Qzcc6 Qz121e.
Import Qz122a Qz1229.
Import Qz1228 Qz31a Qz31c Qz31d Qz49 Qz1226 LinRel Qz1225 Qz1220 Qz1221 Qz1222 LinDom.
Import Qz363 Qzc9 Qz1227.
Import Qz122b Qz1230 Qz124a Qz1249 Qz1210.
Import ZArith.
Import Qz1211 Qz1212 Qz122d Qz122e Qz122f Qz1239 Qz1233 Qz123f Qz1241 Qz123d Qz1232 Qz123b.
Import Qz123e Qz4f2 Qz623 Qzbcd Qz1245 Qz1244 RmdEffect ShaEffect.
Import Qz124b.

Import Qz1260 Qzca8 Qz121a Qz121d Qz121f Qzc85 Qz11f7.
Import Qz419 Qz124c Qz124f Qzbb3 Qzc82 Qz1251 Qz608 Qz1253 Qz1014 Qz1254 Qzfdf.
Import Qz1255 Qz1256 Qz1257 Qz125a Qzc94 Qzca9 Qz125b Qz125c Qzca7 Qz125d Qz125e.
Import Qz125f Qzc93 Qz1238 Qz1236 Qz1237 Qz122c Qz1235 Qzc9b Qz1261.
Import Qz1262 Qz1263 Qz1264 Qz1265 Qz1266 Qz1267 Qz126b Qz126d Qz126e Qz126f.
Import Qz1216 Qz1024 Qz1022 Qz101a Qzc14 Qz1010 Qz101e Qzff8.
Import Qz189 Qz187 Qze94 Qz155 Qz17e Qz16b Qz159 Qz184 Qz16c Qz167 Qz14e Qz153 Qzd4.
Import Qz629 Qz627 Qz2b5 Qz318 Qz17b Qze78.
Import Classical.
Local Abbreviation sys_body:=(function_body guestFn_process_unchecked_system_transaction).

(* Read-only calls of the setter prefix: htab_find_leaf, memeq, htab_first_diff. *)
Import Qz1381 Qz1270.
Import Qz5 Qz18 Qz1010 Qz81 Qz31e Qz1 Qze97 Qzdcb Qzdcd Qzdca Qzd52 Qz4f Qz67 Qz414 Qz9d Qz7 Qz86 Qz16a Qzef Qz4f5 Qz55 Qz1382 Qzdd3 Qz11fb Qz11fd Qz1011 Qz1262 Qz101e Qzc14 Qz137b Qz4a Qz49.
Import alignment.

Import Qz1321 Qz41a Qz41b Qz416 Qz378 Qz414 Qz44f.
Import Qz1386 Qz190 Qz18e Qz1018 Qz1017 Qz8f Qz8c Qz17d Qz9d Qz4f5.
Import Qz1381 Qz1380 Qz6aa Qz1385.
Import Qz138a Qz152d Qz1528 Qz1387 Qz1389 Qzf0c Qz6f5 Qzd65 Qzde Qze77 Qz318 Qz382 Qz1384 Qz1383 Qz5 Qz1388 Qzdf2 Qz8c5 Qz6a5 Qz8b7 Qzdf7 Qz6ac Qzd52.
Open Scope N_scope.
Import Qz152e Qz1343 Qzf20 Qz152f Qzeed Qz1530 Qz1385 Qz8f Qzef6 Qzf83 Qzf13 Qz9d Qz137b Qz670 Qzf18.
Import Qz1531 Qz138a Qz1389 Qz1388 Qz126e Qz1218 Qz1522 Qzebc Qz1270 Qz4a Qz8b7 Qz8c5 Qzdf2.
Import Qz1567 Qz1537 Qz1536 Qzdcb Qz1ba Qz1551 Qz11fb Qz1383 Qz1010 Qz40 Qz1568 Qz1566 Qz1560 Qz5f3 Qz155a Qz1558 Qz155d Qz155c Qz11ab Qz2ac Qz1540 Qz1556 Qz1524 Qz1466 Qz184.
Import Qz1382 Qz1550 Qz54 Qzdcd.
Import Qz1321 Qz10bf Qze9a Qzf79 Qze9f Qzc08 Qzd65 Qzd62 Qzd5e Qzd5d Qze97 Qze99 Qz378.
Local Opaque guest_table guestAst evaluate.
(* Regions the runtime tables read: the owned message regions and every live group member's segments. *)
Definition layout_regions(owns:word 64->N->Prop)(items:list table_instance)(b:word 64)(n:N):=owns b n \/exists m,List.In m items /\instance_segments m b n.
Lemma layout_cell_region {F}(s:state 64 F) bs pl rows n bo arr tx log builder msg fence first hp old fresh warm a:
runtime_lookup_layout s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ->
lookup_layout_cell bs tx msg((old++fresh)++warm)a ->
exists b len,layout_regions(message_table_regions bs pl rows n bo arr tx log builder fence first)((old++fresh)++warm)b len /\
88<=w2n b /\24<=len /\w2n b+len<=w2n hp /\contained_word b len a.
Proof.
intros Lay Cell;pose proof Lay as(_ & _ & _ & _ & _ & FM & MF & _ & _ & _ & _ & _ & _ & Gr & _ & Bounds).
destruct Cell as[Cb|[Ct|[Cm|(m & b & len & Im & Sg & Cc)]]].
- assert(O:message_table_regions bs pl rows n bo arr tx log builder fence first bs 80)by(left;left;left;split;reflexivity).
destruct(Bounds _ _ O)as(L & N & E);exists bs,80;exact(conj(or_introl O)(conj L(conj N(conj E Cb)))).
- assert(O:message_table_regions bs pl rows n bo arr tx log builder fence first tx 72)by(left;right;split;reflexivity).
destruct(Bounds _ _ O)as(L & N & E);exists tx,72;exact(conj(or_introl O)(conj L(conj N(conj E Ct)))).
- assert(O:message_table_regions bs pl rows n bo arr tx log builder fence first fence(w2n first-w2n fence))by(right;split;reflexivity).
destruct(Bounds _ _ O)as(L & N & E);exists fence,(w2n first-w2n fence);split;[exact(or_introl O)|split;[exact L|split;[exact N|split;[exact E|]]]].
unfold contained_word in *;lia.
- pose proof(proj1(proj1 Gr m Im))as(L & W & Wide & Rep).
destruct(reusable_table_contents_segments s hp _ _ _ _ Rep L Wide b len Sg)as(Lb & Ln & Eb).
exists b,len;split;[right;exists m;exact(conj Im Sg)|exact(conj Lb(conj Ln(conj Eb Cc)))].
Qed.
(* A rollback htab_set / htab_del on a table apart from every region the runtime tables read keeps the runtime tables. *)
Theorem inner_rollback_keeps_tables {F}(s t:state 64 F) bs pl rows n bo arr tx log builder msg fence first r key rv(deleting:bool):
(forall hp old fresh warm,runtime_lookup_layout s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ->
reusable_instance_ready s hp r /\
apart_from(layout_regions(message_table_regions bs pl rows n bo arr tx log builder fence first)((old++fresh)++warm))r) ->
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->mapped s ->
has_word s(strlit "t")(table_address r) ->has_word s(strlit "key")key ->(deleting=false ->exists value,has_word s(strlit "value")value) ->
evaluate(function_body(if deleting then guestFn_htab_del else guestFn_htab_set),s)=(Some(panSem.Return rv),t) ->
runtime_message_tables t bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros Sep(hp & old & fresh & warm & Lay) M T K V Run.
destruct(Sep hp old fresh warm Lay)as(Ready & Apart).
pose proof Lay as(H & Al & Lim & _).
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
destruct deleting.
- pose proof(runtime_delete_writes s t r hp rv Ready(proj1 M)T Run)as Writes.
assert(Ht:heap_ptr_at t hp)by(unfold heap_ptr_at in *;rewrite(Qze9f.delete_global_read s t(strlit "heap_ptr")rv ltac:(cbn;tauto)(proj1 M)Run);exact H).
exists hp,old,fresh,warm.
refine(runtime_lookup_layout_frame s t bs pl rows n bo arr tx log builder msg fence first hp hp old fresh warm Lay Ht Al(conj(N.le_refl _)Lim)
(Qze9f.delete_global_read s t(strlit "bs")rv ltac:(cbn;tauto)(proj1 M)Run)
(Qze9f.delete_global_read s t(strlit "ts")rv ltac:(cbn;tauto)(proj1 M)Run)D B _).
intros a La;apply Writes;intros(c & k & Seg & Cin).
destruct(layout_cell_region s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm a Lay La)as(b & len & Reg & _ & _ & _ & Cc).
pose proof(Apart b len c k Reg Seg)as Sp;unfold segment_apart,contained_word in *;lia.
- destruct(V eq_refl)as(value & Vv).
destruct(setter_layout_globals s t hp rv M H Al Lim Run)as(Names & top & Pt & Alt & Span).
exists top,old,fresh,warm.
refine(runtime_lookup_layout_frame s t bs pl rows n bo arr tx log builder msg fence first hp top old fresh warm Lay Pt Alt Span
(Names(strlit "bs")ltac:(cbn;tauto))(Names(strlit "ts")ltac:(cbn;tauto))D B _).
intros a La;apply(separated_row_set_word s t hp r key value rv a Ready H Lim M T K Vv Run).
destruct(layout_cell_region s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm a Lay La)as(b & len & Reg & Lb & Ln & Eb & Cc).
exists b,len;exact(conj Lb(conj Ln(conj Eb(conj(proj1(apart_as_segments _ r)Apart b len Reg)Cc)))).
Qed.
End Qz1569.

Module Qz156a.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1024 Qz102a Qz3ae Qz332 Qz318 Qz7c1 Qzc54 Qz3ab Qz11ed Qz382 Qz17a.
Import Parameters.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import panSem.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import Qz3 Qz5 Qz1 Qz2c8 Qz2b5 Qz17b Qz2c Qz899 Qz8b0 Qz378 Qz101d Qzde.
Import Qz4a Qzd4 Qz8b1 Qz8b5 Qz1bd Qz1da Qz1a9 Qz1b3 Qz81 Qz54 Qz8b6 Qzd65.
Import Qzd66 Qzddd Qz18 Qz17c ProtectedGlobal Qz159 Qz4f Qze3 Qzdde Qze65 Qz2ee Qz2c2.
Import Qz3c8 Qzc Qz10 Qz8c Qz190 Qz4c6 Qz473 Qze66 Qz4c0 Qz4b7.
Import Qze67 Qze6a Qze68 Qz173 Qz479 Qz31e Qze50 Qzdf7 Qz2ac Qz120 Qzdb Qze1.
Import Qze6b Qze6c Qz477 Qz55 Qze72 Qze73 Qze6f Qze71 Qz4f5 Qze8f Qze8e PlacedSites.
Import Qzfc7 Qzfc8 Qzfc9 Qz4c4 Qzf24 Qz60f Qz68 Qz149 Qz3d2 Qzfd3 RunInvCont Qzfca.
Import Qze89 Qzfcc SiteEm Qzfbe Qzfbd Qzfa9 Qzfaf Qzf98 Qzfbb.
Import Qzfbc Qzfa1 Qzfcf Qzfd4 Qzfd5 Qzfd1 Qz459 Qz458 Qz45c Qze82 Qze78 Qzfd6.
Import Qze79 HandlerFam3 Qzfd7 CoreSites2 Qzfa3 Qzfc3 Qze7a Qze7e Qze7d Qze77 CoreSites3.
Import Qz100d Qz17d Qz9d Qz1a8 Qz100e Qz63 Qz67 Qz2ef Qz100f Qzc14 Qz4f9 Qz1010.
Import Qzfb5 Qzfb4 Qzea Qzfab Qz18e Qzf9f Qzdd Qzf9e Qz1011 Qz1018 Qz1019 Qz101a.
Import Qz101c Qz418 Qz416 Qz414 Qz7 Qzfbf Qz1017 Qz4d Qz1c6 Qz101e Qz97d Qz101f.
Import Qz1020 Qz1021 Qz1022 Qz1023 Qz1029 Qz5ff Qz1114 Qz333 Qz3ad Qz2db Qz1e Qz3ac.
Import Qz319 Qz5be Qz11e9 Qz11df Qz11e0 Qz11e7 Qzdfc Qz3b7 Qz1009 Qz11ea Qzaa9.
Import Qzbcc Qzab2 Qz873 Qz874 Qz708 Qz82 Qzfda Qz1c3 Qz6fe Qzfdb.
Import Qzcef Qzfdd Qzfde Qzbce Qzab1 Qz150 Qz898 Qzcf0 Qz5c0 Qz44f.
Import Qz32a Qz23 Qz31b Qz31f Qz6ad Qzcfc Qz44a Qz45a Qzaac Qz3de Qz41a Qz64a.
Import Qz649 Qz629 Qz627 Qz3b3 Qz5f9 Qz317 Qz5fb Qz381 Qz8e9 Qzd03 Qz5bf.
Import Qzfe0 Qz5d5 Qz5bd Qz61c Qz630 Qz5fa Qz88f Qz5fc Qz316 Qz330.
Import Qz5fd Qz64e Qz389 Qz32b Qz329 Qze97 Qz62d Qz709 Qzaa7 Qz331 Qz600 Qz647.
Import Qzff0 Qzfef Qzff1 Qz16f Qz8f Qz5bb Qz697 Qzcf1 Qzab6 Qzfdc.
Import Qzfee Qzfe1 Qzef Qzd0 Qza1 Qzed Qzf0 Qzf1 Qz4c Qz42 Qzf2 Qz3a0.
Import Qzf3 Qz2c5 Qz4e8 Qz610 Qz2ec Qz3e4 Qze74 Qz88c Qze75 Qze76 Qze7f.
Import Qze80 Qz6b4 Qz456 Qz2df Qze83 Qze84 Qze87 Qze88 Qz2c4 Qzfa6 Qzd7b Qz2b8.
Import Qz304 Qzfa7 Qzfd0 Qzff2 Qzff8 Qzff9 LowCells Qzffa Qzffb Qzffe Qzfff Qzdbc.
Import Qz6f5 Qz1000 Qz1001 Qz1002 Qz4a2 Qz1003 Qz1007 Qz450 Qz4a6.
Import Qz4a5 Qz11eb Qz11ec Qz1004 Qz1006 Qzd75 Qz4a1 Qz1005 Qz11e8 Qz11e2 Qz8c7.
Import Qzcb7 Qzd5d Qzd64 Qzd5e Qz8b7 Qz8f2 Qz10d5 Qz679 Qzbfc Qz1197 Qz8b8 Qz906.
Import Qz1195 Qz1196 Qz8d7 Qz115c Qz116d Qz1136 Qzcca Qz876 Qz6ac Qzccc Qz10aa Qzd51.
Import Qz1191 Qz1194 Qzab5 Qz109b Qz1190 Qz118b Qz117f Qz1182 Qz1180 Qz114a Qz111f Qz1157.
Import Qz114e Qzdd7 Qz8c3 Qzdd9 Qzcdb Qz1099 Qz1181 Qzde2 Qzd60 Qz670 Qzd71 Qz8c5.
Import Qz6aa Qz6a5 Qzc0c Qze30 Qzf34 Qz118f Qzc08 Qz184 Qz662 Qz11e3 Qz957 Qzaff.
Import Qzb00 Qzaea Qze0 Qz628 Qz877 Qz4ff Qz890 Qz8b9 Qz8d0 Qz3b8 Qzf7 Qz453.
Import Qz8d4 Qz6a4 Qz6a6 Qz8cb Qz8dd Qz676 Qz8de Qz8ec Qz8eb Qz8f3 Qz8ea.
Import Qz8e6 Qz7c5 Qz8f4 Qz362 Qz883 Qze6 Qz8f5 Qz8fd Qz8fe Qz8ff Qz908 Qz8f6.
Import Qzae4 Qzae5 Qzb01 Qzae6 Qzb02 Qzb03 Qzb1d Qzb5f Qzb9c Qzb1e Qzb5c Qzb5b.
Import Qz82c Qzb9d Qzba0 Qzc4a Qzc53 Qzc55 Qzc7f Qzc80 Qzc75 Qzc49 Qzc81 Qzc87.
Import Qzc85 Qzc88 Qz624 Qzcab Qzcac Qzc77 Qzc63 Qzc60 Qzfc Qz2e9 Qz4fa Qzcad.
Import Qz1c2 Qzcb0 Qzcaf Qzcb3 Qzcb8 Qzcb9 Qzd1f Qzd20 Qzd21 Qzd22 Qzd23 Qzd45.
Import Qzd43 Qzd41 Qzd46 Qzd57 Qzd58 Qzcc1 Qzcc3 Qzcc2 Qzc0b Qzd59 Qzd5a Qzd4f.
Import Qzd52 Qzc09 Qzd5b Qz5ad Qzc06 Qz663 Qzc07 Qzd5f Qzd6f Qz6a8 Qzdda Qz455.
Import Qz2f2 Qz197 Qzcee Qzd14 Qzd13 Qzddb Qze2e Qz927 Qze2f Qz64 Qz11e4 Qz11e5.
Import Qz11e6 Qzde0.
Import Qz11ff.
Import panProps.
Import finite_map alist.
Import extra.
Import words alignment.
Import Qzff4 Qz11f2 Qz11f5 Qz11f4 Qz1200 Qz1201.
Import Qz1202 Qz11f6 Qz11f1 Qz1204 Qz1207 Qz1205 Qz1208.
Import Qzc74 Qz120b Qz11f7 Qz11f8 Qz11f9 Qz11fa.
Import Qze86 Qz11ef Qz11ee Qz11f0 Qz49e Qz11fb Qz75 Qz76 Qze43 Qz5f7 Qz11f3.
Import Qz87 Qz4e Qz334 Qz335 Qz40 Qz88 Qz11c Qz7b Qz336 Qz337.
Import Qz369 Qz7e Qz2d7 Qz2b0 Qz7c Qz2b1 Qz207 Qz7f Qz365 Qz175 Qzdf.
Import Qz393 Qz35d Qz364 Qz51 Qz65 Qz2 Qz394 Qz50 Qz395 Qz396.
Import Qz1c Qz26 Qz1c5 Qz398 Qz38b Qz30a Qzc3 Qz399 Qz79 Qz39a Qz39c.
Import Qz39b Qz39d Qz39e Qz39f Qz3a1 Qz3a2 Qz3a3 Qz3a4 Qz3a5 Qz35c Qz3a6 Qz3a9.
Import Qz93 Qz3e9 Qz3e8 Qz3ea Qz3eb Qz30f Qz309 Qz3ec Qz443 Qz446 Qz447.
Import Qz448 Qz449 Qz411 Qz440 Qz44e Qz44d Qz44b Qz2f0 Qz2f1 Qz313 Qz2f4 Qz2dc.
Import Qz2e0 Qz45b Qz45f Qz454 Qz1b4 Qz5d7 Qz32d Qz5d8 Qz5f6 Qz460.
Import Qze8b Qz481 Qz3e6 Qzff3 Qze4b Qzff6 Qzff7 Qz11fc Qz11fd Qz895 Qz1008 Qz11fe.
Import Qz466 Qz321 Qz326 Qz327 Qz328 Qz2ea Qze7 Qz3b5 Qz3b6 Qz3b9 Qz3ba.
Import Qz9f Qz3bc Qz4a0 Qz2e8 Qzf5 Qz74 Qz376 Qz385 Qz384 Qz4a7 Qz4a8 Qz8da.
Import Qz8be Qz8db Qz8bc Qz8cc Qz8ae Qz776 Qz2da Qz64f Qz320 Qzd76 Qzdc3.
Import Qz120c Qz1215.
Import Qz1206 Qzafc Qzaf9 Qz1209 Qz120a Qz1210 Qz1214 Qz1213 Qz4 Qz120f Qz120d.
Import Qz625 Qz204 Qz8 Qz38c Qz41b.
Import Qz121b Qz121a.
Import Parameters SourceSemantics.
Import option.
Import Qz1219 Qz1216 Qz1217 Qz1218 Qzc91 Qzc8f Qz2aa Qzc92 Qzc8d Qzc8e Qz171 Qz170.
Import Qz1c7 Qz38f Qz44 Qz43 Qzc8a Qz56 Qz13 Qzc90 Qz0 Qz28 Qz84 Qz12.
Import Qz2ab Qz4b4 Qzc8b Qzc8c Qz39 Qz3a.
Import Qz11c7 Qz96b Qz96c Qz8d4 Qz624 Qz120d Qz6ad Qz625 Qz121a Qz121c.
Import Qz8e8 Qz154 Qz62f Qz631 Qz632 Qz645 Qz646 Qz640 Qz5ae Qz158.
Import Qz189 Qz16b Qz648 Qz50e Qz607 Qz5af Qz54b Qz64b Qz64c Qz5b9 Qz64d Qz515.
Import Qz5b7 Qz653 Qz652 Qz654 Qz659 Qz65a Qz672 Qz66f Qz673.
Import Qz153 Qz674 Qz14e Qz521 Qz151 Qz527 Qz560 Qz585 Qz549 Qz535 Qz581 Qz51e.
Import Qz675 Qz691 Qz68f Qz683 Qz68b Qz692 Qz5ba Qz67a Qz693 Qz677 Qz6a3.
Import Qz6a2 Qz6a7 Qz6a9 Qz8d1 Qz8d2 Qz8d3 Qz88e Qz8df Qz96a.
Import Qz121d Qz121f Qzc85.
Import Qzc84 Qzcc7 Qzcc6 Qz121e.
Import Qz122a Qz1229.
Import Qz1228 Qz31a Qz31c Qz31d Qz49 Qz1226 LinRel Qz1225 Qz1220 Qz1221 Qz1222 LinDom.
Import Qz363 Qzc9 Qz1227.
Import Qz122b Qz1230 Qz124a Qz1249 Qz1210.
Import ZArith.
Import Qz1211 Qz1212 Qz122d Qz122e Qz122f Qz1239 Qz1233 Qz123f Qz1241 Qz123d Qz1232 Qz123b.
Import Qz123e Qz4f2 Qz623 Qzbcd Qz1245 Qz1244 RmdEffect ShaEffect.
Import Qz124b.

Import Qz1260 Qzca8 Qz121a Qz121d Qz121f Qzc85 Qz11f7.
Import Qz419 Qz124c Qz124f Qzbb3 Qzc82 Qz1251 Qz608 Qz1253 Qz1014 Qz1254 Qzfdf.
Import Qz1255 Qz1256 Qz1257 Qz125a Qzc94 Qzca9 Qz125b Qz125c Qzca7 Qz125d Qz125e.
Import Qz125f Qzc93 Qz1238 Qz1236 Qz1237 Qz122c Qz1235 Qzc9b Qz1261.
Import Qz1262 Qz1263 Qz1264 Qz1265 Qz1266 Qz1267 Qz126b Qz126d Qz126e Qz126f.
Import Qz1216 Qz1024 Qz1022 Qz101a Qzc14 Qz1010 Qz101e Qzff8.
Import Qz189 Qz187 Qze94 Qz155 Qz17e Qz16b Qz159 Qz184 Qz16c Qz167 Qz14e Qz153 Qzd4.
Import Qz629 Qz627 Qz2b5 Qz318 Qz17b Qze78.
Import Classical.
Local Abbreviation sys_body:=(function_body guestFn_process_unchecked_system_transaction).

(* Read-only calls of the setter prefix: htab_find_leaf, memeq, htab_first_diff. *)
Import Qz1381 Qz1270.
Import Qz5 Qz18 Qz1010 Qz81 Qz31e Qz1 Qze97 Qzdcb Qzdcd Qzdca Qzd52 Qz4f Qz67 Qz414 Qz9d Qz7 Qz86 Qz16a Qzef Qz4f5 Qz55 Qz1382 Qzdd3 Qz11fb Qz11fd Qz1011 Qz1262 Qz101e Qzc14 Qz137b Qz4a Qz49.
Import alignment.

Import Qz1321 Qz41a Qz41b Qz416 Qz378 Qz414 Qz44f.
Import Qz1386 Qz190 Qz18e Qz1018 Qz1017 Qz8f Qz8c Qz17d Qz9d Qz4f5.
Import Qz1381 Qz1380 Qz6aa Qz1385.
Import Qz138a Qz152d Qz1528 Qz1387 Qz1389 Qzf0c Qz6f5 Qzd65 Qzde Qze77 Qz318 Qz382 Qz1384 Qz1383 Qz5 Qz1388 Qzdf2 Qz8c5 Qz6a5 Qz8b7 Qzdf7 Qz6ac Qzd52.
Open Scope N_scope.
Import Qz152e Qz1343 Qzf20 Qz152f Qzeed Qz1530 Qz1385 Qz8f Qzef6 Qzf83 Qzf13 Qz9d Qz137b Qz670 Qzf18.
Import Qz1531 Qz138a Qz1389 Qz1388 Qz126e Qz1218 Qz1522 Qz1270 Qz4a Qz8b7 Qz8c5 Qzdf2.
Import Qz1567 Qz1537 Qz1536 Qzdcb Qz1ba Qz1551 Qz11fb Qz1383 Qz1010 Qz40 Qz1568 Qz1566 Qz1560 Qz5f3 Qz155a Qz1558 Qz155d Qz155c Qz11ab Qz2ac Qz1540 Qz1556 Qz1524 Qz1466 Qz184.
Import Qz1382 Qz1550 Qz54 Qzdcd.
Import Qz1321 Qz10bf Qze9a Qzf79 Qze9f Qzc08 Qzd65 Qzd62 Qzd5e Qzd5d Qze97 Qze99 Qz378.
Import Qz1569 Qzf0d Qzed2 Qzc0c Qzebc.
Local Opaque guest_table guestAst evaluate.
Lemma rows_unique {F}(s:state 64 F) base rws hp hq:forall xs ys,List.Forall2(represents_block_row s base)rws xs ->List.Forall2(represents_block_row s base)rws ys ->
(forall x,List.In x xs ->reusable_instance_ready s hp x) ->(forall y,List.In y ys ->reusable_instance_ready s hq y) ->xs=ys.
Proof.
intros xs ys Fx;revert ys;induction Fx as[|row x rws' xs' Rx Fx IH];intros ys Fy Rdx Rdy;inversion Fy as[|row' y rws'' ys' Ry Fy' E1 E2];subst;[reflexivity|].
f_equal.
- destruct Rx as((_ & Sx) & _);destruct Ry as((_ & Sy) & _).
rewrite Sx in Sy;injection Sy as Ea.
exact(reusable_address_unique s hp hq x y(Rdx x(or_introl eq_refl))(Rdy y(or_introl eq_refl))Ea).
- apply IH;[exact Fy'|intros x0 I;apply Rdx;right;exact I|intros y0 I;apply Rdy;right;exact I].
Qed.
(* Bridge from an owning runtime family that covers the inner row: readiness at the runtime heap pointer and separation from
   every live member come from the group; only separation from the owned message regions remains. *)


(* The inner rollback step under the lead's owning-family interface plus separation from the owned message regions. *)
End Qz156a.

Module Qz156b.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1024 Qz102a Qz3ae Qz332 Qz318 Qz7c1 Qzc54 Qz3ab Qz11ed Qz382 Qz17a.
Import Parameters.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import panSem.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import Qz3 Qz5 Qz1 Qz2c8 Qz2b5 Qz17b Qz2c Qz899 Qz8b0 Qz378 Qz101d Qzde.
Import Qz4a Qzd4 Qz8b1 Qz8b5 Qz1bd Qz1da Qz1a9 Qz1b3 Qz81 Qz54 Qz8b6 Qzd65.
Import Qzd66 Qzddd Qz18 Qz17c ProtectedGlobal Qz159 Qz4f Qze3 Qzdde Qze65 Qz2ee Qz2c2.
Import Qz3c8 Qzc Qz10 Qz8c Qz190 Qz4c6 Qz473 Qze66 Qz4c0 Qz4b7.
Import Qze67 Qze6a Qze68 Qz173 Qz479 Qz31e Qze50 Qzdf7 Qz2ac Qz120 Qzdb Qze1.
Import Qze6b Qze6c Qz477 Qz55 Qze72 Qze73 Qze6f Qze71 Qz4f5 Qze8f Qze8e PlacedSites.
Import Qzfc7 Qzfc8 Qzfc9 Qz4c4 Qzf24 Qz60f Qz68 Qz149 Qz3d2 Qzfd3 RunInvCont Qzfca.
Import Qze89 Qzfcc SiteEm Qzfbe Qzfbd Qzfa9 Qzfaf Qzf98 Qzfbb.
Import Qzfbc Qzfa1 Qzfcf Qzfd4 Qzfd5 Qzfd1 Qz459 Qz458 Qz45c Qze82 Qze78 Qzfd6.
Import Qze79 HandlerFam3 Qzfd7 CoreSites2 Qzfa3 Qzfc3 Qze7a Qze7e Qze7d Qze77 CoreSites3.
Import Qz100d Qz17d Qz9d Qz1a8 Qz100e Qz63 Qz67 Qz2ef Qz100f Qzc14 Qz4f9 Qz1010.
Import Qzfb5 Qzfb4 Qzea Qzfab Qz18e Qzf9f Qzdd Qzf9e Qz1011 Qz1018 Qz1019 Qz101a.
Import Qz101c Qz418 Qz416 Qz414 Qz7 Qzfbf Qz1017 Qz4d Qz1c6 Qz101e Qz97d Qz101f.
Import Qz1020 Qz1021 Qz1022 Qz1023 Qz1029 Qz5ff Qz1114 Qz333 Qz3ad Qz2db Qz1e Qz3ac.
Import Qz319 Qz5be Qz11e9 Qz11df Qz11e0 Qz11e7 Qzdfc Qz3b7 Qz1009 Qz11ea Qzaa9.
Import Qzbcc Qzab2 Qz873 Qz874 Qz708 Qz82 Qzfda Qz1c3 Qz6fe Qzfdb.
Import Qzcef Qzfdd Qzfde Qzbce Qzab1 Qz150 Qz898 Qzcf0 Qz5c0 Qz44f.
Import Qz32a Qz23 Qz31b Qz31f Qz6ad Qzcfc Qz44a Qz45a Qzaac Qz3de Qz41a Qz64a.
Import Qz649 Qz629 Qz627 Qz3b3 Qz5f9 Qz317 Qz5fb Qz381 Qz8e9 Qzd03 Qz5bf.
Import Qzfe0 Qz5d5 Qz5bd Qz61c Qz630 Qz5fa Qz88f Qz5fc Qz316 Qz330.
Import Qz5fd Qz64e Qz389 Qz32b Qz329 Qze97 Qz62d Qz709 Qzaa7 Qz331 Qz600 Qz647.
Import Qzff0 Qzfef Qzff1 Qz16f Qz8f Qz5bb Qz697 Qzcf1 Qzab6 Qzfdc.
Import Qzfee Qzfe1 Qzef Qzd0 Qza1 Qzed Qzf0 Qzf1 Qz4c Qz42 Qzf2 Qz3a0.
Import Qzf3 Qz2c5 Qz4e8 Qz610 Qz2ec Qz3e4 Qze74 Qz88c Qze75 Qze76 Qze7f.
Import Qze80 Qz6b4 Qz456 Qz2df Qze83 Qze84 Qze87 Qze88 Qz2c4 Qzfa6 Qzd7b Qz2b8.
Import Qz304 Qzfa7 Qzfd0 Qzff2 Qzff8 Qzff9 LowCells Qzffa Qzffb Qzffe Qzfff Qzdbc.
Import Qz6f5 Qz1000 Qz1001 Qz1002 Qz4a2 Qz1003 Qz1007 Qz450 Qz4a6.
Import Qz4a5 Qz11eb Qz11ec Qz1004 Qz1006 Qzd75 Qz4a1 Qz1005 Qz11e8 Qz11e2 Qz8c7.
Import Qzcb7 Qzd5d Qzd64 Qzd5e Qz8b7 Qz8f2 Qz10d5 Qz679 Qzbfc Qz1197 Qz8b8 Qz906.
Import Qz1195 Qz1196 Qz8d7 Qz115c Qz116d Qz1136 Qzcca Qz876 Qz6ac Qzccc Qz10aa Qzd51.
Import Qz1191 Qz1194 Qzab5 Qz109b Qz1190 Qz118b Qz117f Qz1182 Qz1180 Qz114a Qz111f Qz1157.
Import Qz114e Qzdd7 Qz8c3 Qzdd9 Qzcdb Qz1099 Qz1181 Qzde2 Qzd60 Qz670 Qzd71 Qz8c5.
Import Qz6aa Qz6a5 Qzc0c Qze30 Qzf34 Qz118f Qzc08 Qz184 Qz662 Qz11e3 Qz957 Qzaff.
Import Qzb00 Qzaea Qze0 Qz628 Qz877 Qz4ff Qz890 Qz8b9 Qz8d0 Qz3b8 Qzf7 Qz453.
Import Qz8d4 Qz6a4 Qz6a6 Qz8cb Qz8dd Qz676 Qz8de Qz8ec Qz8eb Qz8f3 Qz8ea.
Import Qz8e6 Qz7c5 Qz8f4 Qz362 Qz883 Qze6 Qz8f5 Qz8fd Qz8fe Qz8ff Qz908 Qz8f6.
Import Qzae4 Qzae5 Qzb01 Qzae6 Qzb02 Qzb03 Qzb1d Qzb5f Qzb9c Qzb1e Qzb5c Qzb5b.
Import Qz82c Qzb9d Qzba0 Qzc4a Qzc53 Qzc55 Qzc7f Qzc80 Qzc75 Qzc49 Qzc81 Qzc87.
Import Qzc85 Qzc88 Qz624 Qzcab Qzcac Qzc77 Qzc63 Qzc60 Qzfc Qz2e9 Qz4fa Qzcad.
Import Qz1c2 Qzcb0 Qzcaf Qzcb3 Qzcb8 Qzcb9 Qzd1f Qzd20 Qzd21 Qzd22 Qzd23 Qzd45.
Import Qzd43 Qzd41 Qzd46 Qzd57 Qzd58 Qzcc1 Qzcc3 Qzcc2 Qzc0b Qzd59 Qzd5a Qzd4f.
Import Qzd52 Qzc09 Qzd5b Qz5ad Qzc06 Qz663 Qzc07 Qzd5f Qzd6f Qz6a8 Qzdda Qz455.
Import Qz2f2 Qz197 Qzcee Qzd14 Qzd13 Qzddb Qze2e Qz927 Qze2f Qz64 Qz11e4 Qz11e5.
Import Qz11e6 Qzde0.
Import Qz11ff.
Import panProps.
Import finite_map alist.
Import extra.
Import words alignment.
Import Qzff4 Qz11f2 Qz11f5 Qz11f4 Qz1200 Qz1201.
Import Qz1202 Qz11f6 Qz11f1 Qz1204 Qz1207 Qz1205 Qz1208.
Import Qzc74 Qz120b Qz11f7 Qz11f8 Qz11f9 Qz11fa.
Import Qze86 Qz11ef Qz11ee Qz11f0 Qz49e Qz11fb Qz75 Qz76 Qze43 Qz5f7 Qz11f3.
Import Qz87 Qz4e Qz334 Qz335 Qz40 Qz88 Qz11c Qz7b Qz336 Qz337.
Import Qz369 Qz7e Qz2d7 Qz2b0 Qz7c Qz2b1 Qz207 Qz7f Qz365 Qz175 Qzdf.
Import Qz393 Qz35d Qz364 Qz51 Qz65 Qz2 Qz394 Qz50 Qz395 Qz396.
Import Qz1c Qz26 Qz1c5 Qz398 Qz38b Qz30a Qzc3 Qz399 Qz79 Qz39a Qz39c.
Import Qz39b Qz39d Qz39e Qz39f Qz3a1 Qz3a2 Qz3a3 Qz3a4 Qz3a5 Qz35c Qz3a6 Qz3a9.
Import Qz93 Qz3e9 Qz3e8 Qz3ea Qz3eb Qz30f Qz309 Qz3ec Qz443 Qz446 Qz447.
Import Qz448 Qz449 Qz411 Qz440 Qz44e Qz44d Qz44b Qz2f0 Qz2f1 Qz313 Qz2f4 Qz2dc.
Import Qz2e0 Qz45b Qz45f Qz454 Qz1b4 Qz5d7 Qz32d Qz5d8 Qz5f6 Qz460.
Import Qze8b Qz481 Qz3e6 Qzff3 Qze4b Qzff6 Qzff7 Qz11fc Qz11fd Qz895 Qz1008 Qz11fe.
Import Qz466 Qz321 Qz326 Qz327 Qz328 Qz2ea Qze7 Qz3b5 Qz3b6 Qz3b9 Qz3ba.
Import Qz9f Qz3bc Qz4a0 Qz2e8 Qzf5 Qz74 Qz376 Qz385 Qz384 Qz4a7 Qz4a8 Qz8da.
Import Qz8be Qz8db Qz8bc Qz8cc Qz8ae Qz776 Qz2da Qz64f Qz320 Qzd76 Qzdc3.
Import Qz120c Qz1215.
Import Qz1206 Qzafc Qzaf9 Qz1209 Qz120a Qz1210 Qz1214 Qz1213 Qz4 Qz120f Qz120d.
Import Qz625 Qz204 Qz8 Qz38c Qz41b.
Import Qz121b Qz121a.
Import Parameters SourceSemantics.
Import option.
Import Qz1219 Qz1216 Qz1217 Qz1218 Qzc91 Qzc8f Qz2aa Qzc92 Qzc8d Qzc8e Qz171 Qz170.
Import Qz1c7 Qz38f Qz44 Qz43 Qzc8a Qz56 Qz13 Qzc90 Qz0 Qz28 Qz84 Qz12.
Import Qz2ab Qz4b4 Qzc8b Qzc8c Qz39 Qz3a.
Import Qz11c7 Qz96b Qz96c Qz8d4 Qz624 Qz120d Qz6ad Qz625 Qz121a Qz121c.
Import Qz8e8 Qz154 Qz62f Qz631 Qz632 Qz645 Qz646 Qz640 Qz5ae Qz158.
Import Qz189 Qz16b Qz648 Qz50e Qz607 Qz5af Qz54b Qz64b Qz64c Qz5b9 Qz64d Qz515.
Import Qz5b7 Qz653 Qz652 Qz654 Qz659 Qz65a Qz672 Qz66f Qz673.
Import Qz153 Qz674 Qz14e Qz521 Qz151 Qz527 Qz560 Qz585 Qz549 Qz535 Qz581 Qz51e.
Import Qz675 Qz691 Qz68f Qz683 Qz68b Qz692 Qz5ba Qz67a Qz693 Qz677 Qz6a3.
Import Qz6a2 Qz6a7 Qz6a9 Qz8d1 Qz8d2 Qz8d3 Qz88e Qz8df Qz96a.
Import Qz121d Qz121f Qzc85.
Import Qzc84 Qzcc7 Qzcc6 Qz121e.
Import Qz122a Qz1229.
Import Qz1228 Qz31a Qz31c Qz31d Qz49 Qz1226 LinRel Qz1225 Qz1220 Qz1221 Qz1222 LinDom.
Import Qz363 Qzc9 Qz1227.
Import Qz122b Qz1230 Qz124a Qz1249 Qz1210.
Import ZArith.
Import Qz1211 Qz1212 Qz122d Qz122e Qz122f Qz1239 Qz1233 Qz123f Qz1241 Qz123d Qz1232 Qz123b.
Import Qz123e Qz4f2 Qz623 Qzbcd Qz1245 Qz1244 RmdEffect ShaEffect.
Import Qz124b.

Import Qz1260 Qzca8 Qz121a Qz121d Qz121f Qzc85 Qz11f7.
Import Qz419 Qz124c Qz124f Qzbb3 Qzc82 Qz1251 Qz608 Qz1253 Qz1014 Qz1254 Qzfdf.
Import Qz1255 Qz1256 Qz1257 Qz125a Qzc94 Qzca9 Qz125b Qz125c Qzca7 Qz125d Qz125e.
Import Qz125f Qzc93 Qz1238 Qz1236 Qz1237 Qz122c Qz1235 Qzc9b Qz1261.
Import Qz1262 Qz1263 Qz1264 Qz1265 Qz1266 Qz1267 Qz126b Qz126d Qz126e Qz126f.
Import Qz1216 Qz1024 Qz1022 Qz101a Qzc14 Qz1010 Qz101e Qzff8.
Import Qz189 Qz187 Qze94 Qz155 Qz17e Qz16b Qz159 Qz184 Qz16c Qz167 Qz14e Qz153 Qzd4.
Import Qz629 Qz627 Qz2b5 Qz318 Qz17b Qze78.
Import Classical.
Local Abbreviation sys_body:=(function_body guestFn_process_unchecked_system_transaction).

(* Read-only calls of the setter prefix: htab_find_leaf, memeq, htab_first_diff. *)
Import Qz1381 Qz1270.
Import Qz5 Qz18 Qz1010 Qz81 Qz31e Qz1 Qze97 Qzdcb Qzdcd Qzdca Qzd52 Qz4f Qz67 Qz414 Qz9d Qz7 Qz86 Qz16a Qzef Qz4f5 Qz55 Qz1382 Qzdd3 Qz11fb Qz11fd Qz1011 Qz1262 Qz101e Qzc14 Qz137b Qz4a Qz49.
Import alignment.

Import Qz1321 Qz41a Qz41b Qz416 Qz378 Qz414 Qz44f.
Import Qz1386 Qz190 Qz18e Qz1018 Qz1017 Qz8f Qz8c Qz17d Qz9d Qz4f5.
Import Qz1381 Qz1380 Qz6aa Qz1385.
Import Qz138a Qz152d Qz1528 Qz1387 Qz1389 Qzf0c Qz6f5 Qzd65 Qzde Qze77 Qz318 Qz382 Qz1384 Qz1383 Qz5 Qz1388 Qzdf2 Qz8c5 Qz6a5 Qz8b7 Qzdf7 Qz6ac Qzd52.
Open Scope N_scope.
Import Qz152e Qz1343 Qzf20 Qz152f Qzeed Qz1530 Qz1385 Qz8f Qzef6 Qzf83 Qzf13 Qz9d Qz137b Qz670 Qzf18.
Import Qz1531 Qz138a Qz1389 Qz1388 Qz126e Qz1218 Qz1522 Qz1270 Qz4a Qz8b7 Qz8c5 Qzdf2.
Import Qz1567 Qz1537 Qz1536 Qzdcb Qz1ba Qz1551 Qz11fb Qz1383 Qz1010 Qz40 Qz1568 Qz1566 Qz1560 Qz5f3 Qz155a Qz1558 Qz155d Qz155c Qz11ab Qz2ac Qz1540 Qz1556 Qz1524 Qz1466 Qz184.
Import Qz1382 Qz1550 Qz54 Qzdcd.
Import Qz1321 Qz10bf Qze9a Qzf79 Qze9f Qzc08 Qzd65 Qzd62 Qzd5e Qzd5d Qze97 Qze99 Qz378.
Import Qz1569 Qzf0d Qzed2 Qzc0c Qzebc.
Import Qz156a.
Local Opaque guest_table guestAst evaluate.
(* The forward invariant for registered inner storage rows: they extend the live runtime group over the same owned message
   regions, with addresses distinct from every live member. *)
Definition inner_extended {F}(s:state 64 F) bs pl rows n bo arr tx log builder msg fence first(inners:list table_instance):=
forall hp old fresh warm,runtime_lookup_layout s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ->
reusable_instance_group s hp(message_table_regions bs pl rows n bo arr tx log builder fence first)(inners++(old++fresh)++warm) /\
forall r m,List.In r inners ->List.In m((old++fresh)++warm) ->table_address r<>table_address m.
Theorem inner_extended_sep {F}(s:state 64 F) bs pl rows n bo arr tx log builder msg fence first inners r:
inner_extended s bs pl rows n bo arr tx log builder msg fence first inners ->List.In r inners ->
forall hp old fresh warm,runtime_lookup_layout s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ->
reusable_instance_ready s hp r /\
apart_from(layout_regions(message_table_regions bs pl rows n bo arr tx log builder fence first)((old++fresh)++warm))r.
Proof.
intros Ext Ir hp old fresh warm Lay;destruct(Ext hp old fresh warm Lay)as(Gr & Ne).
assert(Ir':List.In r(inners++(old++fresh)++warm))by(apply in_or_app;left;exact Ir).
destruct(proj1 Gr r Ir')as(Ready & Own);split;[exact Ready|].
intros b len c k[Ob|(m & Im & Sm)] Sr;[exact(Own b len c k Ob Sr)|].
assert(Im':List.In m(inners++(old++fresh)++warm))by(apply in_or_app;right;exact Im).
exact(proj2 Gr r m Ir' Im'(Ne r m Ir Im)b len c k Sm Sr).
Qed.
(* The inner rollback step under the extended invariant. *)
Theorem inner_rollback_extended {F}(s t:state 64 F) bs pl rows n bo arr tx log builder msg fence first inners r key rv(deleting:bool):
inner_extended s bs pl rows n bo arr tx log builder msg fence first inners ->List.In r inners ->
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->mapped s ->
has_word s(strlit "t")(table_address r) ->has_word s(strlit "key")key ->(deleting=false ->exists value,has_word s(strlit "value")value) ->
evaluate(function_body(if deleting then guestFn_htab_del else guestFn_htab_set),s)=(Some(panSem.Return rv),t) ->
runtime_message_tables t bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros Ext Ir Rs M T K V Run.
exact(inner_rollback_keeps_tables s t bs pl rows n bo arr tx log builder msg fence first r key rv deleting
(inner_extended_sep s bs pl rows n bo arr tx log builder msg fence first inners r Ext Ir)Rs M T K V Run).
Qed.
End Qz156b.

Module Qz156c.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1024 Qz102a Qz3ae Qz332 Qz318 Qz7c1 Qzc54 Qz3ab Qz11ed Qz382 Qz17a.
Import Parameters.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import panSem.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import Qz3 Qz5 Qz1 Qz2c8 Qz2b5 Qz17b Qz2c Qz899 Qz8b0 Qz378 Qz101d Qzde.
Import Qz4a Qzd4 Qz8b1 Qz8b5 Qz1bd Qz1da Qz1a9 Qz1b3 Qz81 Qz54 Qz8b6 Qzd65.
Import Qzd66 Qzddd Qz18 Qz17c ProtectedGlobal Qz159 Qz4f Qze3 Qzdde Qze65 Qz2ee Qz2c2.
Import Qz3c8 Qzc Qz10 Qz8c Qz190 Qz4c6 Qz473 Qze66 Qz4c0 Qz4b7.
Import Qze67 Qze6a Qze68 Qz173 Qz479 Qz31e Qze50 Qzdf7 Qz2ac Qz120 Qzdb Qze1.
Import Qze6b Qze6c Qz477 Qz55 Qze72 Qze73 Qze6f Qze71 Qz4f5 Qze8f Qze8e PlacedSites.
Import Qzfc7 Qzfc8 Qzfc9 Qz4c4 Qzf24 Qz60f Qz68 Qz149 Qz3d2 Qzfd3 RunInvCont Qzfca.
Import Qze89 Qzfcc SiteEm Qzfbe Qzfbd Qzfa9 Qzfaf Qzf98 Qzfbb.
Import Qzfbc Qzfa1 Qzfcf Qzfd4 Qzfd5 Qzfd1 Qz459 Qz458 Qz45c Qze82 Qze78 Qzfd6.
Import Qze79 HandlerFam3 Qzfd7 CoreSites2 Qzfa3 Qzfc3 Qze7a Qze7e Qze7d Qze77 CoreSites3.
Import Qz100d Qz17d Qz9d Qz1a8 Qz100e Qz63 Qz67 Qz2ef Qz100f Qzc14 Qz4f9 Qz1010.
Import Qzfb5 Qzfb4 Qzea Qzfab Qz18e Qzf9f Qzdd Qzf9e Qz1011 Qz1018 Qz1019 Qz101a.
Import Qz101c Qz418 Qz416 Qz414 Qz7 Qzfbf Qz1017 Qz4d Qz1c6 Qz101e Qz97d Qz101f.
Import Qz1020 Qz1021 Qz1022 Qz1023 Qz1029 Qz5ff Qz1114 Qz333 Qz3ad Qz2db Qz1e Qz3ac.
Import Qz319 Qz5be Qz11e9 Qz11df Qz11e0 Qz11e7 Qzdfc Qz3b7 Qz1009 Qz11ea Qzaa9.
Import Qzbcc Qzab2 Qz873 Qz874 Qz708 Qz82 Qzfda Qz1c3 Qz6fe Qzfdb.
Import Qzcef Qzfdd Qzfde Qzbce Qzab1 Qz150 Qz898 Qzcf0 Qz5c0 Qz44f.
Import Qz32a Qz23 Qz31b Qz31f Qz6ad Qzcfc Qz44a Qz45a Qzaac Qz3de Qz41a Qz64a.
Import Qz649 Qz629 Qz627 Qz3b3 Qz5f9 Qz317 Qz5fb Qz381 Qz8e9 Qzd03 Qz5bf.
Import Qzfe0 Qz5d5 Qz5bd Qz61c Qz630 Qz5fa Qz88f Qz5fc Qz316 Qz330.
Import Qz5fd Qz64e Qz389 Qz32b Qz329 Qze97 Qz62d Qz709 Qzaa7 Qz331 Qz600 Qz647.
Import Qzff0 Qzfef Qzff1 Qz16f Qz8f Qz5bb Qz697 Qzcf1 Qzab6 Qzfdc.
Import Qzfee Qzfe1 Qzef Qzd0 Qza1 Qzed Qzf0 Qzf1 Qz4c Qz42 Qzf2 Qz3a0.
Import Qzf3 Qz2c5 Qz4e8 Qz610 Qz2ec Qz3e4 Qze74 Qz88c Qze75 Qze76 Qze7f.
Import Qze80 Qz6b4 Qz456 Qz2df Qze83 Qze84 Qze87 Qze88 Qz2c4 Qzfa6 Qzd7b Qz2b8.
Import Qz304 Qzfa7 Qzfd0 Qzff2 Qzff8 Qzff9 LowCells Qzffa Qzffb Qzffe Qzfff Qzdbc.
Import Qz6f5 Qz1000 Qz1001 Qz1002 Qz4a2 Qz1003 Qz1007 Qz450 Qz4a6.
Import Qz4a5 Qz11eb Qz11ec Qz1004 Qz1006 Qzd75 Qz4a1 Qz1005 Qz11e8 Qz11e2 Qz8c7.
Import Qzcb7 Qzd5d Qzd64 Qzd5e Qz8b7 Qz8f2 Qz10d5 Qz679 Qzbfc Qz1197 Qz8b8 Qz906.
Import Qz1195 Qz1196 Qz8d7 Qz115c Qz116d Qz1136 Qzcca Qz876 Qz6ac Qzccc Qz10aa Qzd51.
Import Qz1191 Qz1194 Qzab5 Qz109b Qz1190 Qz118b Qz117f Qz1182 Qz1180 Qz114a Qz111f Qz1157.
Import Qz114e Qzdd7 Qz8c3 Qzdd9 Qzcdb Qz1099 Qz1181 Qzde2 Qzd60 Qz670 Qzd71 Qz8c5.
Import Qz6aa Qz6a5 Qzc0c Qze30 Qzf34 Qz118f Qzc08 Qz184 Qz662 Qz11e3 Qz957 Qzaff.
Import Qzb00 Qzaea Qze0 Qz628 Qz877 Qz4ff Qz890 Qz8b9 Qz8d0 Qz3b8 Qzf7 Qz453.
Import Qz8d4 Qz6a4 Qz6a6 Qz8cb Qz8dd Qz676 Qz8de Qz8ec Qz8eb Qz8f3 Qz8ea.
Import Qz8e6 Qz7c5 Qz8f4 Qz362 Qz883 Qze6 Qz8f5 Qz8fd Qz8fe Qz8ff Qz908 Qz8f6.
Import Qzae4 Qzae5 Qzb01 Qzae6 Qzb02 Qzb03 Qzb1d Qzb5f Qzb9c Qzb1e Qzb5c Qzb5b.
Import Qz82c Qzb9d Qzba0 Qzc4a Qzc53 Qzc55 Qzc7f Qzc80 Qzc75 Qzc49 Qzc81 Qzc87.
Import Qzc85 Qzc88 Qz624 Qzcab Qzcac Qzc77 Qzc63 Qzc60 Qzfc Qz2e9 Qz4fa Qzcad.
Import Qz1c2 Qzcb0 Qzcaf Qzcb3 Qzcb8 Qzcb9 Qzd1f Qzd20 Qzd21 Qzd22 Qzd23 Qzd45.
Import Qzd43 Qzd41 Qzd46 Qzd57 Qzd58 Qzcc1 Qzcc3 Qzcc2 Qzc0b Qzd59 Qzd5a Qzd4f.
Import Qzd52 Qzc09 Qzd5b Qz5ad Qzc06 Qz663 Qzc07 Qzd5f Qzd6f Qz6a8 Qzdda Qz455.
Import Qz2f2 Qz197 Qzcee Qzd14 Qzd13 Qzddb Qze2e Qz927 Qze2f Qz64 Qz11e4 Qz11e5.
Import Qz11e6 Qzde0.
Import Qz11ff.
Import panProps.
Import finite_map alist.
Import extra.
Import words alignment.
Import Qzff4 Qz11f2 Qz11f5 Qz11f4 Qz1200 Qz1201.
Import Qz1202 Qz11f6 Qz11f1 Qz1204 Qz1207 Qz1205 Qz1208.
Import Qzc74 Qz120b Qz11f7 Qz11f8 Qz11f9 Qz11fa.
Import Qze86 Qz11ef Qz11ee Qz11f0 Qz49e Qz11fb Qz75 Qz76 Qze43 Qz5f7 Qz11f3.
Import Qz87 Qz4e Qz334 Qz335 Qz40 Qz88 Qz11c Qz7b Qz336 Qz337.
Import Qz369 Qz7e Qz2d7 Qz2b0 Qz7c Qz2b1 Qz207 Qz7f Qz365 Qz175 Qzdf.
Import Qz393 Qz35d Qz364 Qz51 Qz65 Qz2 Qz394 Qz50 Qz395 Qz396.
Import Qz1c Qz26 Qz1c5 Qz398 Qz38b Qz30a Qzc3 Qz399 Qz79 Qz39a Qz39c.
Import Qz39b Qz39d Qz39e Qz39f Qz3a1 Qz3a2 Qz3a3 Qz3a4 Qz3a5 Qz35c Qz3a6 Qz3a9.
Import Qz93 Qz3e9 Qz3e8 Qz3ea Qz3eb Qz30f Qz309 Qz3ec Qz443 Qz446 Qz447.
Import Qz448 Qz449 Qz411 Qz440 Qz44e Qz44d Qz44b Qz2f0 Qz2f1 Qz313 Qz2f4 Qz2dc.
Import Qz2e0 Qz45b Qz45f Qz454 Qz1b4 Qz5d7 Qz32d Qz5d8 Qz5f6 Qz460.
Import Qze8b Qz481 Qz3e6 Qzff3 Qze4b Qzff6 Qzff7 Qz11fc Qz11fd Qz895 Qz1008 Qz11fe.
Import Qz466 Qz321 Qz326 Qz327 Qz328 Qz2ea Qze7 Qz3b5 Qz3b6 Qz3b9 Qz3ba.
Import Qz9f Qz3bc Qz4a0 Qz2e8 Qzf5 Qz74 Qz376 Qz385 Qz384 Qz4a7 Qz4a8 Qz8da.
Import Qz8be Qz8db Qz8bc Qz8cc Qz8ae Qz776 Qz2da Qz64f Qz320 Qzd76 Qzdc3.
Import Qz120c Qz1215.
Import Qz1206 Qzafc Qzaf9 Qz1209 Qz120a Qz1210 Qz1214 Qz1213 Qz4 Qz120f Qz120d.
Import Qz625 Qz204 Qz8 Qz38c Qz41b.
Import Qz121b Qz121a.
Import Parameters SourceSemantics.
Import option.
Import Qz1219 Qz1216 Qz1217 Qz1218 Qzc91 Qzc8f Qz2aa Qzc92 Qzc8d Qzc8e Qz171 Qz170.
Import Qz1c7 Qz38f Qz44 Qz43 Qzc8a Qz56 Qz13 Qzc90 Qz0 Qz28 Qz84 Qz12.
Import Qz2ab Qz4b4 Qzc8b Qzc8c Qz39 Qz3a.
Import Qz11c7 Qz96b Qz96c Qz8d4 Qz624 Qz120d Qz6ad Qz625 Qz121a Qz121c.
Import Qz8e8 Qz154 Qz62f Qz631 Qz632 Qz645 Qz646 Qz640 Qz5ae Qz158.
Import Qz189 Qz16b Qz648 Qz50e Qz607 Qz5af Qz54b Qz64b Qz64c Qz5b9 Qz64d Qz515.
Import Qz5b7 Qz653 Qz652 Qz654 Qz659 Qz65a Qz672 Qz66f Qz673.
Import Qz153 Qz674 Qz14e Qz521 Qz151 Qz527 Qz560 Qz585 Qz549 Qz535 Qz581 Qz51e.
Import Qz675 Qz691 Qz68f Qz683 Qz68b Qz692 Qz5ba Qz67a Qz693 Qz677 Qz6a3.
Import Qz6a2 Qz6a7 Qz6a9 Qz8d1 Qz8d2 Qz8d3 Qz88e Qz8df Qz96a.
Import Qz121d Qz121f Qzc85.
Import Qzc84 Qzcc7 Qzcc6 Qz121e.
Import Qz122a Qz1229.
Import Qz1228 Qz31a Qz31c Qz31d Qz49 Qz1226 LinRel Qz1225 Qz1220 Qz1221 Qz1222 LinDom.
Import Qz363 Qzc9 Qz1227.
Import Qz122b Qz1230 Qz124a Qz1249 Qz1210.
Import ZArith.
Import Qz1211 Qz1212 Qz122d Qz122e Qz122f Qz1239 Qz1233 Qz123f Qz1241 Qz123d Qz1232 Qz123b.
Import Qz123e Qz4f2 Qz623 Qzbcd Qz1245 Qz1244 RmdEffect ShaEffect.
Import Qz124b.

Import Qz1260 Qzca8 Qz121a Qz121d Qz121f Qzc85 Qz11f7.
Import Qz419 Qz124c Qz124f Qzbb3 Qzc82 Qz1251 Qz608 Qz1253 Qz1014 Qz1254 Qzfdf.
Import Qz1255 Qz1256 Qz1257 Qz125a Qzc94 Qzca9 Qz125b Qz125c Qzca7 Qz125d Qz125e.
Import Qz125f Qzc93 Qz1238 Qz1236 Qz1237 Qz122c Qz1235 Qzc9b Qz1261.
Import Qz1262 Qz1263 Qz1264 Qz1265 Qz1266 Qz1267 Qz126b Qz126d Qz126e Qz126f.
Import Qz1216 Qz1024 Qz1022 Qz101a Qzc14 Qz1010 Qz101e Qzff8.
Import Qz189 Qz187 Qze94 Qz155 Qz17e Qz16b Qz159 Qz184 Qz16c Qz167 Qz14e Qz153 Qzd4.
Import Qz629 Qz627 Qz2b5 Qz318 Qz17b Qze78.
Import Classical.
Local Abbreviation sys_body:=(function_body guestFn_process_unchecked_system_transaction).

(* Read-only calls of the setter prefix: htab_find_leaf, memeq, htab_first_diff. *)
Import Qz1381 Qz1270.
Import Qz5 Qz18 Qz1010 Qz81 Qz31e Qz1 Qze97 Qzdcb Qzdcd Qzdca Qzd52 Qz4f Qz67 Qz414 Qz9d Qz7 Qz86 Qz16a Qzef Qz4f5 Qz55 Qz1382 Qzdd3 Qz11fb Qz11fd Qz1011 Qz1262 Qz101e Qzc14 Qz137b Qz4a Qz49.
Import alignment.

Import Qz1321 Qz41a Qz41b Qz416 Qz378 Qz414 Qz44f.
Import Qz1386 Qz190 Qz18e Qz1018 Qz1017 Qz8f Qz8c Qz17d Qz9d Qz4f5.
Import Qz1381 Qz1380 Qz6aa Qz1385.
Import Qz138a Qz152d Qz1528 Qz1387 Qz1389 Qzf0c Qz6f5 Qzd65 Qzde Qze77 Qz318 Qz382 Qz1384 Qz1383 Qz5 Qz1388 Qzdf2 Qz8c5 Qz6a5 Qz8b7 Qzdf7 Qz6ac Qzd52.
Open Scope N_scope.
Import Qz152e Qz1343 Qzf20 Qz152f Qzeed Qz1530 Qz1385 Qz8f Qzef6 Qzf83 Qzf13 Qz9d Qz137b Qz670 Qzf18.
Import Qz1531 Qz138a Qz1389 Qz1388 Qz126e Qz1218 Qz1522 Qz1270 Qz4a Qz8b7 Qz8c5 Qzdf2.
Import Qz1567 Qz1537 Qz1536 Qzdcb Qz1ba Qz1551 Qz11fb Qz1383 Qz1010 Qz40 Qz1568 Qz1566 Qz1560 Qz5f3 Qz155a Qz1558 Qz155d Qz155c Qz11ab Qz2ac Qz1540 Qz1556 Qz1524 Qz1466 Qz184.
Import Qz1382 Qz1550 Qz54 Qzdcd.
Import Qz1321 Qz10bf Qze9a Qzf79 Qze9f Qzc08 Qzd65 Qzd62 Qzd5e Qzd5d Qze99 Qz378.
Import Qz1569 Qzf0d Qzed2 Qzc0c Qzebc.
Import Qz156a.
Import Qz156b Qz145e Qz679 Qz17c Qz6a3 Qze97.
Local Opaque guest_table guestAst evaluate.
Lemma inner_constructor_layout_keys:forallb(fun key=>forallb(entry_ok key field_constructors)(functions guestAst) && keeps_key key field_constructors(function_body guestFn_htab_new))[strlit "bs";strlit "ts"]=true.
Proof. vm_compute;reflexivity. Qed.
Lemma ctor_globals {F}(s t:state 64 F) name k:List.In k[strlit "bs";strlit "ts"] ->mapped s ->
evaluate(named_inner_constructor name,s)=(None,t) ->FLOOKUP(globals t)k=FLOOKUP(globals s)k.
Proof.
intros I M Run.
destruct(returning_local_call s t(Some name)_ _ Run)as(body & ls & sh & ret & u & (vs & Args & Lookup & Tick) & Body & Frame & Loc).
cbn[extra.OPT_MMAP eval]in Args;injection Args as <-.
unfold lookup_code in Lookup;rewrite(proj1 M)in Lookup.
assert(D:FLOOKUP guest_table(strlit "htab_new")=Some([(strlit "key_len",One);(strlit "cap",One)],(function_body guestFn_htab_new,One)))by(vm_compute;reflexivity).
rewrite D in Lookup;destruct(_ && _)%bool in Lookup;[injection Lookup as <- <- <-|discriminate Lookup].
change(FLOOKUP(globals(state_frame t))k=FLOOKUP(globals s)k);rewrite Frame.
pose proof(proj1(forallb_forall _ _)inner_constructor_layout_keys k I)as Check;apply andb_true_iff in Check as[Closed Checked].
lazymatch type of Body with evaluate(_,?x)=_=>set(en:=x)in Body end.
exact(run_keeps_key _ _ Closed(_,en)(proj1 M)Checked _ _ Body).
Qed.
Lemma group_same {F}(s:state 64 F) hp owns l1 l2:(forall x,List.In x l1 <->List.In x l2) ->
reusable_instance_group s hp owns l1 ->reusable_instance_group s hp owns l2.
Proof.
intros E(A & B);split;[intros r I;exact(A r(proj2(E r)I))|intros r q Ir Iq Ne;exact(B r q(proj2(E r)Ir)(proj2(E q)Iq)Ne)].
Qed.
(* Creating a new inner storage table keeps the runtime tables and extends the inner invariant, keeping the earlier inner rows. *)
End Qz156c.

Module Qz156d.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1024 Qz102a Qz3ae Qz332 Qz318 Qz7c1 Qzc54 Qz3ab Qz11ed Qz382 Qz17a.
Import Parameters.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import panSem.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import Qz3 Qz5 Qz1 Qz2c8 Qz2b5 Qz17b Qz2c Qz899 Qz8b0 Qz378 Qz101d Qzde.
Import Qz4a Qzd4 Qz8b1 Qz8b5 Qz1bd Qz1da Qz1a9 Qz1b3 Qz81 Qz54 Qz8b6 Qzd65.
Import Qzd66 Qzddd Qz18 Qz17c ProtectedGlobal Qz159 Qz4f Qze3 Qzdde Qze65 Qz2ee Qz2c2.
Import Qz3c8 Qzc Qz10 Qz8c Qz190 Qz4c6 Qz473 Qze66 Qz4c0 Qz4b7.
Import Qze67 Qze6a Qze68 Qz173 Qz479 Qz31e Qze50 Qzdf7 Qz2ac Qz120 Qzdb Qze1.
Import Qze6b Qze6c Qz477 Qz55 Qze72 Qze73 Qze6f Qze71 Qz4f5 Qze8f Qze8e PlacedSites.
Import Qzfc7 Qzfc8 Qzfc9 Qz4c4 Qzf24 Qz60f Qz68 Qz149 Qz3d2 Qzfd3 RunInvCont Qzfca.
Import Qze89 Qzfcc SiteEm Qzfbe Qzfbd Qzfa9 Qzfaf Qzf98 Qzfbb.
Import Qzfbc Qzfa1 Qzfcf Qzfd4 Qzfd5 Qzfd1 Qz459 Qz458 Qz45c Qze82 Qze78 Qzfd6.
Import Qze79 HandlerFam3 Qzfd7 CoreSites2 Qzfa3 Qzfc3 Qze7a Qze7e Qze7d Qze77 CoreSites3.
Import Qz100d Qz17d Qz9d Qz1a8 Qz100e Qz63 Qz67 Qz2ef Qz100f Qzc14 Qz4f9 Qz1010.
Import Qzfb5 Qzfb4 Qzea Qzfab Qz18e Qzf9f Qzdd Qzf9e Qz1011 Qz1018 Qz1019 Qz101a.
Import Qz101c Qz418 Qz416 Qz414 Qz7 Qzfbf Qz1017 Qz4d Qz1c6 Qz101e Qz97d Qz101f.
Import Qz1020 Qz1021 Qz1022 Qz1023 Qz1029 Qz5ff Qz1114 Qz333 Qz3ad Qz2db Qz1e Qz3ac.
Import Qz319 Qz5be Qz11e9 Qz11df Qz11e0 Qz11e7 Qzdfc Qz3b7 Qz1009 Qz11ea Qzaa9.
Import Qzbcc Qzab2 Qz873 Qz874 Qz708 Qz82 Qzfda Qz1c3 Qz6fe Qzfdb.
Import Qzcef Qzfdd Qzfde Qzbce Qzab1 Qz150 Qz898 Qzcf0 Qz5c0 Qz44f.
Import Qz32a Qz23 Qz31b Qz31f Qz6ad Qzcfc Qz44a Qz45a Qzaac Qz3de Qz41a Qz64a.
Import Qz649 Qz629 Qz627 Qz3b3 Qz5f9 Qz317 Qz5fb Qz381 Qz8e9 Qzd03 Qz5bf.
Import Qzfe0 Qz5d5 Qz5bd Qz61c Qz630 Qz5fa Qz88f Qz5fc Qz316 Qz330.
Import Qz5fd Qz64e Qz389 Qz32b Qz329 Qze97 Qz62d Qz709 Qzaa7 Qz331 Qz600 Qz647.
Import Qzff0 Qzfef Qzff1 Qz16f Qz8f Qz5bb Qz697 Qzcf1 Qzab6 Qzfdc.
Import Qzfee Qzfe1 Qzef Qzd0 Qza1 Qzed Qzf0 Qzf1 Qz4c Qz42 Qzf2 Qz3a0.
Import Qzf3 Qz2c5 Qz4e8 Qz610 Qz2ec Qz3e4 Qze74 Qz88c Qze75 Qze76 Qze7f.
Import Qze80 Qz6b4 Qz456 Qz2df Qze83 Qze84 Qze87 Qze88 Qz2c4 Qzfa6 Qzd7b Qz2b8.
Import Qz304 Qzfa7 Qzfd0 Qzff2 Qzff8 Qzff9 LowCells Qzffa Qzffb Qzffe Qzfff Qzdbc.
Import Qz6f5 Qz1000 Qz1001 Qz1002 Qz4a2 Qz1003 Qz1007 Qz450 Qz4a6.
Import Qz4a5 Qz11eb Qz11ec Qz1004 Qz1006 Qzd75 Qz4a1 Qz1005 Qz11e8 Qz11e2 Qz8c7.
Import Qzcb7 Qzd5d Qzd64 Qzd5e Qz8b7 Qz8f2 Qz10d5 Qz679 Qzbfc Qz1197 Qz8b8 Qz906.
Import Qz1195 Qz1196 Qz8d7 Qz115c Qz116d Qz1136 Qzcca Qz876 Qz6ac Qzccc Qz10aa Qzd51.
Import Qz1191 Qz1194 Qzab5 Qz109b Qz1190 Qz118b Qz117f Qz1182 Qz1180 Qz114a Qz111f Qz1157.
Import Qz114e Qzdd7 Qz8c3 Qzdd9 Qzcdb Qz1099 Qz1181 Qzde2 Qzd60 Qz670 Qzd71 Qz8c5.
Import Qz6aa Qz6a5 Qzc0c Qze30 Qzf34 Qz118f Qzc08 Qz184 Qz662 Qz11e3 Qz957 Qzaff.
Import Qzb00 Qzaea Qze0 Qz628 Qz877 Qz4ff Qz890 Qz8b9 Qz8d0 Qz3b8 Qzf7 Qz453.
Import Qz8d4 Qz6a4 Qz6a6 Qz8cb Qz8dd Qz676 Qz8de Qz8ec Qz8eb Qz8f3 Qz8ea.
Import Qz8e6 Qz7c5 Qz8f4 Qz362 Qz883 Qze6 Qz8f5 Qz8fd Qz8fe Qz8ff Qz908 Qz8f6.
Import Qzae4 Qzae5 Qzb01 Qzae6 Qzb02 Qzb03 Qzb1d Qzb5f Qzb9c Qzb1e Qzb5c Qzb5b.
Import Qz82c Qzb9d Qzba0 Qzc4a Qzc53 Qzc55 Qzc7f Qzc80 Qzc75 Qzc49 Qzc81 Qzc87.
Import Qzc85 Qzc88 Qz624 Qzcab Qzcac Qzc77 Qzc63 Qzc60 Qzfc Qz2e9 Qz4fa Qzcad.
Import Qz1c2 Qzcb0 Qzcaf Qzcb3 Qzcb8 Qzcb9 Qzd1f Qzd20 Qzd21 Qzd22 Qzd23 Qzd45.
Import Qzd43 Qzd41 Qzd46 Qzd57 Qzd58 Qzcc1 Qzcc3 Qzcc2 Qzc0b Qzd59 Qzd5a Qzd4f.
Import Qzd52 Qzc09 Qzd5b Qz5ad Qzc06 Qz663 Qzc07 Qzd5f Qzd6f Qz6a8 Qzdda Qz455.
Import Qz2f2 Qz197 Qzcee Qzd14 Qzd13 Qzddb Qze2e Qz927 Qze2f Qz64 Qz11e4 Qz11e5.
Import Qz11e6 Qzde0.
Import Qz11ff.
Import panProps.
Import finite_map alist.
Import extra.
Import words alignment.
Import Qzff4 Qz11f2 Qz11f5 Qz11f4 Qz1200 Qz1201.
Import Qz1202 Qz11f6 Qz11f1 Qz1204 Qz1207 Qz1205 Qz1208.
Import Qzc74 Qz120b Qz11f7 Qz11f8 Qz11f9 Qz11fa.
Import Qze86 Qz11ef Qz11ee Qz11f0 Qz49e Qz11fb Qz75 Qz76 Qze43 Qz5f7 Qz11f3.
Import Qz87 Qz4e Qz334 Qz335 Qz40 Qz88 Qz11c Qz7b Qz336 Qz337.
Import Qz369 Qz7e Qz2d7 Qz2b0 Qz7c Qz2b1 Qz207 Qz7f Qz365 Qz175 Qzdf.
Import Qz393 Qz35d Qz364 Qz51 Qz65 Qz2 Qz394 Qz50 Qz395 Qz396.
Import Qz1c Qz26 Qz1c5 Qz398 Qz38b Qz30a Qzc3 Qz399 Qz79 Qz39a Qz39c.
Import Qz39b Qz39d Qz39e Qz39f Qz3a1 Qz3a2 Qz3a3 Qz3a4 Qz3a5 Qz35c Qz3a6 Qz3a9.
Import Qz93 Qz3e9 Qz3e8 Qz3ea Qz3eb Qz30f Qz309 Qz3ec Qz443 Qz446 Qz447.
Import Qz448 Qz449 Qz411 Qz440 Qz44e Qz44d Qz44b Qz2f0 Qz2f1 Qz313 Qz2f4 Qz2dc.
Import Qz2e0 Qz45b Qz45f Qz454 Qz1b4 Qz5d7 Qz32d Qz5d8 Qz5f6 Qz460.
Import Qze8b Qz481 Qz3e6 Qzff3 Qze4b Qzff6 Qzff7 Qz11fc Qz11fd Qz895 Qz1008 Qz11fe.
Import Qz466 Qz321 Qz326 Qz327 Qz328 Qz2ea Qze7 Qz3b5 Qz3b6 Qz3b9 Qz3ba.
Import Qz9f Qz3bc Qz4a0 Qz2e8 Qzf5 Qz74 Qz376 Qz385 Qz384 Qz4a7 Qz4a8 Qz8da.
Import Qz8be Qz8db Qz8bc Qz8cc Qz8ae Qz776 Qz2da Qz64f Qz320 Qzd76 Qzdc3.
Import Qz120c Qz1215.
Import Qz1206 Qzafc Qzaf9 Qz1209 Qz120a Qz1210 Qz1214 Qz1213 Qz4 Qz120f Qz120d.
Import Qz625 Qz204 Qz8 Qz38c Qz41b.
Import Qz121b Qz121a.
Import Parameters SourceSemantics.
Import option.
Import Qz1219 Qz1216 Qz1217 Qz1218 Qzc91 Qzc8f Qz2aa Qzc92 Qzc8d Qzc8e Qz171 Qz170.
Import Qz1c7 Qz38f Qz44 Qz43 Qzc8a Qz56 Qz13 Qzc90 Qz0 Qz28 Qz84 Qz12.
Import Qz2ab Qz4b4 Qzc8b Qzc8c Qz39 Qz3a.
Import Qz11c7 Qz96b Qz96c Qz8d4 Qz624 Qz120d Qz6ad Qz625 Qz121a Qz121c.
Import Qz8e8 Qz154 Qz62f Qz631 Qz632 Qz645 Qz646 Qz640 Qz5ae Qz158.
Import Qz189 Qz16b Qz648 Qz50e Qz607 Qz5af Qz54b Qz64b Qz64c Qz5b9 Qz64d Qz515.
Import Qz5b7 Qz653 Qz652 Qz654 Qz659 Qz65a Qz672 Qz66f Qz673.
Import Qz153 Qz674 Qz14e Qz521 Qz151 Qz527 Qz560 Qz585 Qz549 Qz535 Qz581 Qz51e.
Import Qz675 Qz691 Qz68f Qz683 Qz68b Qz692 Qz5ba Qz67a Qz693 Qz677 Qz6a3.
Import Qz6a2 Qz6a7 Qz6a9 Qz8d1 Qz8d2 Qz8d3 Qz88e Qz8df Qz96a.
Import Qz121d Qz121f Qzc85.
Import Qzc84 Qzcc7 Qzcc6 Qz121e.
Import Qz122a Qz1229.
Import Qz1228 Qz31a Qz31c Qz31d Qz49 Qz1226 LinRel Qz1225 Qz1220 Qz1221 Qz1222 LinDom.
Import Qz363 Qzc9 Qz1227.
Import Qz122b Qz1230 Qz124a Qz1249 Qz1210.
Import ZArith.
Import Qz1211 Qz1212 Qz122d Qz122e Qz122f Qz1239 Qz1233 Qz123f Qz1241 Qz123d Qz1232 Qz123b.
Import Qz123e Qz4f2 Qz623 Qzbcd Qz1245 Qz1244 RmdEffect ShaEffect.
Import Qz124b.

Import Qz1260 Qzca8 Qz121a Qz121d Qz121f Qzc85 Qz11f7.
Import Qz419 Qz124c Qz124f Qzbb3 Qzc82 Qz1251 Qz608 Qz1253 Qz1014 Qz1254 Qzfdf.
Import Qz1255 Qz1256 Qz1257 Qz125a Qzc94 Qzca9 Qz125b Qz125c Qzca7 Qz125d Qz125e.
Import Qz125f Qzc93 Qz1238 Qz1236 Qz1237 Qz122c Qz1235 Qzc9b Qz1261.
Import Qz1262 Qz1263 Qz1264 Qz1265 Qz1266 Qz1267 Qz126b Qz126d Qz126e Qz126f.
Import Qz1216 Qz1024 Qz1022 Qz101a Qzc14 Qz1010 Qz101e Qzff8.
Import Qz189 Qz187 Qze94 Qz155 Qz17e Qz16b Qz159 Qz184 Qz16c Qz167 Qz14e Qz153 Qzd4.
Import Qz629 Qz627 Qz2b5 Qz318 Qz17b Qze78.
Import Classical.
Local Abbreviation sys_body:=(function_body guestFn_process_unchecked_system_transaction).

(* Read-only calls of the setter prefix: htab_find_leaf, memeq, htab_first_diff. *)
Import Qz1381 Qz1270.
Import Qz5 Qz18 Qz1010 Qz81 Qz31e Qz1 Qze97 Qzdcb Qzdcd Qzdca Qzd52 Qz4f Qz67 Qz414 Qz9d Qz7 Qz86 Qz16a Qzef Qz4f5 Qz55 Qz1382 Qzdd3 Qz11fb Qz11fd Qz1011 Qz1262 Qz101e Qzc14 Qz137b Qz4a Qz49.
Import alignment.

Import Qz1321 Qz41a Qz41b Qz416 Qz378 Qz414 Qz44f.
Import Qz1386 Qz190 Qz18e Qz1018 Qz1017 Qz8f Qz8c Qz17d Qz9d Qz4f5.
Import Qz1381 Qz1380 Qz6aa Qz1385.
Import Qz138a Qz152d Qz1528 Qz1387 Qz1389 Qzf0c Qz6f5 Qzd65 Qzde Qze77 Qz318 Qz382 Qz1384 Qz1383 Qz5 Qz1388 Qzdf2 Qz8c5 Qz6a5 Qz8b7 Qzdf7 Qz6ac Qzd52.
Open Scope N_scope.
Import Qz152e Qz1343 Qzf20 Qz152f Qzeed Qz1530 Qz1385 Qz8f Qzef6 Qzf83 Qzf13 Qz9d Qz137b Qz670 Qzf18.
Import Qz1531 Qz138a Qz1389 Qz1388 Qz126e Qz1218 Qz1522 Qz1270 Qz4a Qz8b7 Qz8c5 Qzdf2.
Import Qz1567 Qz1537 Qz1536 Qzdcb Qz1ba Qz1551 Qz11fb Qz1383 Qz1010 Qz40 Qz1568 Qz1566 Qz1560 Qz5f3 Qz155a Qz1558 Qz155d Qz155c Qz11ab Qz2ac Qz1540 Qz1556 Qz1524 Qz1466 Qz184.
Import Qz1382 Qz1550 Qz54.
Import Qz1321 Qz10bf Qze9a Qzf79 Qze9f Qzc08 Qzd65 Qzd62 Qzd5e Qzd5d Qze99 Qz378.
Import Qz1569 Qzf0d Qzed2 Qzc0c Qzebc.
Import Qz156a.
Import Qz156b Qz145e Qz679 Qz6a3 Qze97.
Import Qz156c Qzdd3 Qz1468 Qz1469 Qz146c Qzdcd Qzd54 Qz6ad Qz17c Qz1431 Qz146b Qz143c Qz18 Qz1c6 Qz1465.
Local Opaque guest_table guestAst evaluate.
(* Frame on the owned regions outside the journal, at each level of the first storage miss path. *)










(* Only state_fresh_tx writes ts; the storage write path never enters it. *)
Definition no_fresh_tx f:=after_init_name f && negb(existsb(fun n=>bool_decide(f=strlit n))["state_fresh_tx";"process_unchecked_system_transaction";
"process_checked_system_transaction";"process_transaction";"process_withdrawals";"execute_block";"process_general_purpose_requests"]).
Example miss_layout_keys:forallb(fun key=>forallb(Qz17c.entry_ok key no_fresh_tx)(functions guestAst) &&
keeps_key key no_fresh_tx storage_selection_and_write)[strlit "bs";strlit "ts"]=true.
Proof. vm_compute;reflexivity. Qed.
End Qz156d.

Module Qz156e.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1024 Qz102a Qz3ae Qz332 Qz318 Qz7c1 Qzc54 Qz3ab Qz11ed Qz382 Qz17a.
Import Parameters.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import panSem.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import Qz3 Qz5 Qz1 Qz2c8 Qz2b5 Qz17b Qz2c Qz899 Qz8b0 Qz378 Qz101d Qzde.
Import Qz4a Qzd4 Qz8b1 Qz8b5 Qz1bd Qz1da Qz1a9 Qz1b3 Qz81 Qz54 Qz8b6 Qzd65.
Import Qzd66 Qzddd Qz18 Qz17c ProtectedGlobal Qz159 Qz4f Qze3 Qzdde Qze65 Qz2ee Qz2c2.
Import Qz3c8 Qzc Qz10 Qz8c Qz190 Qz4c6 Qz473 Qze66 Qz4c0 Qz4b7.
Import Qze67 Qze6a Qze68 Qz173 Qz479 Qz31e Qze50 Qzdf7 Qz2ac Qz120 Qzdb Qze1.
Import Qze6b Qze6c Qz477 Qz55 Qze72 Qze73 Qze6f Qze71 Qz4f5 Qze8f Qze8e PlacedSites.
Import Qzfc7 Qzfc8 Qzfc9 Qz4c4 Qzf24 Qz60f Qz68 Qz149 Qz3d2 Qzfd3 RunInvCont Qzfca.
Import Qze89 Qzfcc SiteEm Qzfbe Qzfbd Qzfa9 Qzfaf Qzf98 Qzfbb.
Import Qzfbc Qzfa1 Qzfcf Qzfd4 Qzfd5 Qzfd1 Qz459 Qz458 Qz45c Qze82 Qze78 Qzfd6.
Import Qze79 HandlerFam3 Qzfd7 CoreSites2 Qzfa3 Qzfc3 Qze7a Qze7e Qze7d Qze77 CoreSites3.
Import Qz100d Qz17d Qz9d Qz1a8 Qz100e Qz63 Qz67 Qz2ef Qz100f Qzc14 Qz4f9 Qz1010.
Import Qzfb5 Qzfb4 Qzea Qzfab Qz18e Qzf9f Qzdd Qzf9e Qz1011 Qz1018 Qz1019 Qz101a.
Import Qz101c Qz418 Qz416 Qz414 Qz7 Qzfbf Qz1017 Qz4d Qz1c6 Qz101e Qz97d Qz101f.
Import Qz1020 Qz1021 Qz1022 Qz1023 Qz1029 Qz5ff Qz1114 Qz333 Qz3ad Qz2db Qz1e Qz3ac.
Import Qz319 Qz5be Qz11e9 Qz11df Qz11e0 Qz11e7 Qzdfc Qz3b7 Qz1009 Qz11ea Qzaa9.
Import Qzbcc Qzab2 Qz873 Qz874 Qz708 Qz82 Qzfda Qz1c3 Qz6fe Qzfdb.
Import Qzcef Qzfdd Qzfde Qzbce Qzab1 Qz150 Qz898 Qzcf0 Qz5c0 Qz44f.
Import Qz32a Qz23 Qz31b Qz31f Qz6ad Qzcfc Qz44a Qz45a Qzaac Qz3de Qz41a Qz64a.
Import Qz649 Qz629 Qz627 Qz3b3 Qz5f9 Qz317 Qz5fb Qz381 Qz8e9 Qzd03 Qz5bf.
Import Qzfe0 Qz5d5 Qz5bd Qz61c Qz630 Qz5fa Qz88f Qz5fc Qz316 Qz330.
Import Qz5fd Qz64e Qz389 Qz32b Qz329 Qze97 Qz62d Qz709 Qzaa7 Qz331 Qz600 Qz647.
Import Qzff0 Qzfef Qzff1 Qz16f Qz8f Qz5bb Qz697 Qzcf1 Qzab6 Qzfdc.
Import Qzfee Qzfe1 Qzef Qzd0 Qza1 Qzed Qzf0 Qzf1 Qz4c Qz42 Qzf2 Qz3a0.
Import Qzf3 Qz2c5 Qz4e8 Qz610 Qz2ec Qz3e4 Qze74 Qz88c Qze75 Qze76 Qze7f.
Import Qze80 Qz6b4 Qz456 Qz2df Qze83 Qze84 Qze87 Qze88 Qz2c4 Qzfa6 Qzd7b Qz2b8.
Import Qz304 Qzfa7 Qzfd0 Qzff2 Qzff8 Qzff9 LowCells Qzffa Qzffb Qzffe Qzfff Qzdbc.
Import Qz6f5 Qz1000 Qz1001 Qz1002 Qz4a2 Qz1003 Qz1007 Qz450 Qz4a6.
Import Qz4a5 Qz11eb Qz11ec Qz1004 Qz1006 Qzd75 Qz4a1 Qz1005 Qz11e8 Qz11e2 Qz8c7.
Import Qzcb7 Qzd5d Qzd64 Qzd5e Qz8b7 Qz8f2 Qz10d5 Qz679 Qzbfc Qz1197 Qz8b8 Qz906.
Import Qz1195 Qz1196 Qz8d7 Qz115c Qz116d Qz1136 Qzcca Qz876 Qz6ac Qzccc Qz10aa Qzd51.
Import Qz1191 Qz1194 Qzab5 Qz109b Qz1190 Qz118b Qz117f Qz1182 Qz1180 Qz114a Qz111f Qz1157.
Import Qz114e Qzdd7 Qz8c3 Qzdd9 Qzcdb Qz1099 Qz1181 Qzde2 Qzd60 Qz670 Qzd71 Qz8c5.
Import Qz6aa Qz6a5 Qzc0c Qze30 Qzf34 Qz118f Qzc08 Qz184 Qz662 Qz11e3 Qz957 Qzaff.
Import Qzb00 Qzaea Qze0 Qz628 Qz877 Qz4ff Qz890 Qz8b9 Qz8d0 Qz3b8 Qzf7 Qz453.
Import Qz8d4 Qz6a4 Qz6a6 Qz8cb Qz8dd Qz676 Qz8de Qz8ec Qz8eb Qz8f3 Qz8ea.
Import Qz8e6 Qz7c5 Qz8f4 Qz362 Qz883 Qze6 Qz8f5 Qz8fd Qz8fe Qz8ff Qz908 Qz8f6.
Import Qzae4 Qzae5 Qzb01 Qzae6 Qzb02 Qzb03 Qzb1d Qzb5f Qzb9c Qzb1e Qzb5c Qzb5b.
Import Qz82c Qzb9d Qzba0 Qzc4a Qzc53 Qzc55 Qzc7f Qzc80 Qzc75 Qzc49 Qzc81 Qzc87.
Import Qzc85 Qzc88 Qz624 Qzcab Qzcac Qzc77 Qzc63 Qzc60 Qzfc Qz2e9 Qz4fa Qzcad.
Import Qz1c2 Qzcb0 Qzcaf Qzcb3 Qzcb8 Qzcb9 Qzd1f Qzd20 Qzd21 Qzd22 Qzd23 Qzd45.
Import Qzd43 Qzd41 Qzd46 Qzd57 Qzd58 Qzcc1 Qzcc3 Qzcc2 Qzc0b Qzd59 Qzd5a Qzd4f.
Import Qzd52 Qzc09 Qzd5b Qz5ad Qzc06 Qz663 Qzc07 Qzd5f Qzd6f Qz6a8 Qzdda Qz455.
Import Qz2f2 Qz197 Qzcee Qzd14 Qzd13 Qzddb Qze2e Qz927 Qze2f Qz64 Qz11e4 Qz11e5.
Import Qz11e6 Qzde0.
Import Qz11ff.
Import panProps.
Import finite_map alist.
Import extra.
Import words alignment.
Import Qzff4 Qz11f2 Qz11f5 Qz11f4 Qz1200 Qz1201.
Import Qz1202 Qz11f6 Qz11f1 Qz1204 Qz1207 Qz1205 Qz1208.
Import Qzc74 Qz120b Qz11f7 Qz11f8 Qz11f9 Qz11fa.
Import Qze86 Qz11ef Qz11ee Qz11f0 Qz49e Qz11fb Qz75 Qz76 Qze43 Qz5f7 Qz11f3.
Import Qz87 Qz4e Qz334 Qz335 Qz40 Qz88 Qz11c Qz7b Qz336 Qz337.
Import Qz369 Qz7e Qz2d7 Qz2b0 Qz7c Qz2b1 Qz207 Qz7f Qz365 Qz175 Qzdf.
Import Qz393 Qz35d Qz364 Qz51 Qz65 Qz2 Qz394 Qz50 Qz395 Qz396.
Import Qz1c Qz26 Qz1c5 Qz398 Qz38b Qz30a Qzc3 Qz399 Qz79 Qz39a Qz39c.
Import Qz39b Qz39d Qz39e Qz39f Qz3a1 Qz3a2 Qz3a3 Qz3a4 Qz3a5 Qz35c Qz3a6 Qz3a9.
Import Qz93 Qz3e9 Qz3e8 Qz3ea Qz3eb Qz30f Qz309 Qz3ec Qz443 Qz446 Qz447.
Import Qz448 Qz449 Qz411 Qz440 Qz44e Qz44d Qz44b Qz2f0 Qz2f1 Qz313 Qz2f4 Qz2dc.
Import Qz2e0 Qz45b Qz45f Qz454 Qz1b4 Qz5d7 Qz32d Qz5d8 Qz5f6 Qz460.
Import Qze8b Qz481 Qz3e6 Qzff3 Qze4b Qzff6 Qzff7 Qz11fc Qz11fd Qz895 Qz1008 Qz11fe.
Import Qz466 Qz321 Qz326 Qz327 Qz328 Qz2ea Qze7 Qz3b5 Qz3b6 Qz3b9 Qz3ba.
Import Qz9f Qz3bc Qz4a0 Qz2e8 Qzf5 Qz74 Qz376 Qz385 Qz384 Qz4a7 Qz4a8 Qz8da.
Import Qz8be Qz8db Qz8bc Qz8cc Qz8ae Qz776 Qz2da Qz64f Qz320 Qzd76 Qzdc3.
Import Qz120c Qz1215.
Import Qz1206 Qzafc Qzaf9 Qz1209 Qz120a Qz1210 Qz1214 Qz1213 Qz4 Qz120f Qz120d.
Import Qz625 Qz204 Qz8 Qz38c Qz41b.
Import Qz121b Qz121a.
Import Parameters SourceSemantics.
Import option.
Import Qz1219 Qz1216 Qz1217 Qz1218 Qzc91 Qzc8f Qz2aa Qzc92 Qzc8d Qzc8e Qz171 Qz170.
Import Qz1c7 Qz38f Qz44 Qz43 Qzc8a Qz56 Qz13 Qzc90 Qz0 Qz28 Qz84 Qz12.
Import Qz2ab Qz4b4 Qzc8b Qzc8c Qz39 Qz3a.
Import Qz11c7 Qz96b Qz96c Qz8d4 Qz624 Qz120d Qz6ad Qz625 Qz121a Qz121c.
Import Qz8e8 Qz154 Qz62f Qz631 Qz632 Qz645 Qz646 Qz640 Qz5ae Qz158.
Import Qz189 Qz16b Qz648 Qz50e Qz607 Qz5af Qz54b Qz64b Qz64c Qz5b9 Qz64d Qz515.
Import Qz5b7 Qz653 Qz652 Qz654 Qz659 Qz65a Qz672 Qz66f Qz673.
Import Qz153 Qz674 Qz14e Qz521 Qz151 Qz527 Qz560 Qz585 Qz549 Qz535 Qz581 Qz51e.
Import Qz675 Qz691 Qz68f Qz683 Qz68b Qz692 Qz5ba Qz67a Qz693 Qz677 Qz6a3.
Import Qz6a2 Qz6a7 Qz6a9 Qz8d1 Qz8d2 Qz8d3 Qz88e Qz8df Qz96a.
Import Qz121d Qz121f Qzc85.
Import Qzc84 Qzcc7 Qzcc6 Qz121e.
Import Qz122a Qz1229.
Import Qz1228 Qz31a Qz31c Qz31d Qz49 Qz1226 LinRel Qz1225 Qz1220 Qz1221 Qz1222 LinDom.
Import Qz363 Qzc9 Qz1227.
Import Qz122b Qz1230 Qz124a Qz1249 Qz1210.
Import ZArith.
Import Qz1211 Qz1212 Qz122d Qz122e Qz122f Qz1239 Qz1233 Qz123f Qz1241 Qz123d Qz1232 Qz123b.
Import Qz123e Qz4f2 Qz623 Qzbcd Qz1245 Qz1244 RmdEffect ShaEffect.
Import Qz124b.

Import Qz1260 Qzca8 Qz121a Qz121d Qz121f Qzc85 Qz11f7.
Import Qz419 Qz124c Qz124f Qzbb3 Qzc82 Qz1251 Qz608 Qz1253 Qz1014 Qz1254 Qzfdf.
Import Qz1255 Qz1256 Qz1257 Qz125a Qzc94 Qzca9 Qz125b Qz125c Qzca7 Qz125d Qz125e.
Import Qz125f Qzc93 Qz1238 Qz1236 Qz1237 Qz122c Qz1235 Qzc9b Qz1261.
Import Qz1262 Qz1263 Qz1264 Qz1265 Qz1266 Qz1267 Qz126b Qz126d Qz126e Qz126f.
Import Qz1216 Qz1024 Qz1022 Qz101a Qzc14 Qz1010 Qz101e Qzff8.
Import Qz189 Qz187 Qze94 Qz155 Qz17e Qz16b Qz159 Qz184 Qz16c Qz167 Qz14e Qz153 Qzd4.
Import Qz629 Qz627 Qz2b5 Qz318 Qz17b Qze78.
Import Classical.
Local Abbreviation sys_body:=(function_body guestFn_process_unchecked_system_transaction).

(* Read-only calls of the setter prefix: htab_find_leaf, memeq, htab_first_diff. *)
Import Qz1381 Qz1270.
Import Qz5 Qz18 Qz1010 Qz81 Qz31e Qz1 Qze97 Qzdcb Qzdcd Qzdca Qzd52 Qz4f Qz67 Qz414 Qz9d Qz7 Qz86 Qz16a Qzef Qz4f5 Qz55 Qz1382 Qzdd3 Qz11fb Qz11fd Qz1011 Qz1262 Qz101e Qzc14 Qz137b Qz4a Qz49.
Import alignment.

Import Qz1321 Qz41a Qz41b Qz416 Qz378 Qz414 Qz44f.
Import Qz1386 Qz190 Qz18e Qz1018 Qz1017 Qz8f Qz8c Qz17d Qz9d Qz4f5.
Import Qz1381 Qz1380 Qz6aa Qz1385.
Import Qz138a Qz152d Qz1528 Qz1387 Qz1389 Qzf0c Qz6f5 Qzd65 Qzde Qze77 Qz318 Qz382 Qz1384 Qz1383 Qz5 Qz1388 Qzdf2 Qz8c5 Qz6a5 Qz8b7 Qzdf7 Qz6ac Qzd52.
Open Scope N_scope.
Import Qz152e Qz1343 Qzf20 Qz152f Qzeed Qz1530 Qz1385 Qz8f Qzef6 Qzf83 Qzf13 Qz9d Qz137b Qz670 Qzf18.
Import Qz1531 Qz138a Qz1389 Qz1388 Qz126e Qz1218 Qz1522 Qz1270 Qz4a Qz8b7 Qz8c5 Qzdf2.
Import Qz1567 Qz1537 Qz1536 Qzdcb Qz1ba Qz1551 Qz11fb Qz1383 Qz1010 Qz40 Qz1568 Qz1566 Qz1560 Qz5f3 Qz155a Qz1558 Qz155d Qz155c Qz11ab Qz2ac Qz1540 Qz1556 Qz1524 Qz1466 Qz184.
Import Qz1382 Qz1550 Qz54.
Import Qz1321 Qz10bf Qze9a Qzf79 Qze9f Qzc08 Qzd65 Qzd62 Qzd5e Qzd5d Qze99 Qz378.
Import Qz1569 Qzf0d Qzed2 Qzebc.
Import Qz156a.
Import Qz156b Qz145e Qz679 Qz6a3 Qze97.
Import Qz156c Qzdd3 Qz1468 Qz1469 Qz146c Qzdcd Qzd54 Qz6ad Qz17c Qz1431 Qz146b Qz143c Qz18 Qz1c6 Qz1465.
Import Qz156d Qzd60 Qzc0c.
Local Opaque guest_table guestAst evaluate.
Lemma group_sub {F}(s:state 64 F) hp owns l1 l2:(forall x,List.In x l2 ->List.In x l1) ->
reusable_instance_group s hp owns l1 ->reusable_instance_group s hp owns l2.
Proof. intros E(A & B);split;[intros r I;exact(A r(E r I))|intros r q Ir Iq Ne;exact(B r q(E r Ir)(E q Iq)Ne)]. Qed.
(* Rebuild the runtime layout at t from kept records, the bs/ts globals and a group over the same members at the new heap pointer. *)
Lemma layout_rebuild {F}(s t:state 64 F) bs pl rows n bo arr tx log builder msg fence first hp top old fresh warm:
runtime_lookup_layout s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ->
heap_ptr_at t top ->aligned 3 top ->w2n hp<=w2n top<=w2n heap_limit ->
FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") ->
memaddrs t=memaddrs s ->
(forall x,contained_word bs 80 x \/contained_word tx 72 x \/contained_word msg 176 x ->memory t x=memory s x) ->
reusable_instance_group t top(message_table_regions bs pl rows n bo arr tx log builder fence first)((old++fresh)++warm) ->
runtime_lookup_layout t bs pl rows n bo arr tx log builder msg fence first top old fresh warm.
Proof.
intros(H & Ah & Hi & BsFit & TxFit & Floor & Top & First & Bs & Ts & Block & Tx & Warm & Gr & Unique & Bounds) Stop Al Span BG TG Dom Keep Gt.
split;[exact Stop|split;[exact Al|split;[lia|split;[exact BsFit|split;[exact TxFit|split;[exact Floor|split;[exact Top|split;[lia|]]]]]]]].
split;[rewrite BG;exact Bs|split;[rewrite TG;exact Ts|]].
split.
- apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x V;apply Keep;left;exact V]|exact Block].
intros row I;apply in_app_or in I as[I|[<-|[]]];[exact(planned_offsets _ _ block_rows_checked _ I)|reflexivity].
- split.
+ apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x V;apply Keep;right;left;exact V]|exact Tx].
intros row I;unfold tx_rows in I;cbn[List.In]in I;repeat destruct I as[<-|I];try contradiction;reflexivity || (vm_compute;discriminate).
+ split.
* apply(transfer_table_bindings s t msg _ _ 176 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x V;apply Keep;right;right;exact V]|exact Warm].
intros row [<-|[<-|[]]];vm_compute;discriminate.
* split;[exact Gt|split;[exact Unique|intros b len O;specialize(Bounds b len O);lia]].
Qed.
(* The actual first-miss path (outer table empty): the runtime tables and the inner invariant, with the new inner table added. *)
End Qz156e.

Module Qz156f.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1024 Qz102a Qz3ae Qz332 Qz318 Qz7c1 Qzc54 Qz3ab Qz11ed Qz382 Qz17a.
Import Parameters.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import panSem.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import Qz3 Qz5 Qz1 Qz2c8 Qz2b5 Qz17b Qz2c Qz899 Qz8b0 Qz378 Qz101d Qzde.
Import Qz4a Qzd4 Qz8b1 Qz8b5 Qz1bd Qz1da Qz1a9 Qz1b3 Qz81 Qz54 Qz8b6 Qzd65.
Import Qzd66 Qzddd Qz18 Qz17c ProtectedGlobal Qz159 Qz4f Qze3 Qzdde Qze65 Qz2ee Qz2c2.
Import Qz3c8 Qzc Qz10 Qz8c Qz190 Qz4c6 Qz473 Qze66 Qz4c0 Qz4b7.
Import Qze67 Qze6a Qze68 Qz173 Qz479 Qz31e Qze50 Qzdf7 Qz2ac Qz120 Qzdb Qze1.
Import Qze6b Qze6c Qz477 Qz55 Qze72 Qze73 Qze6f Qze71 Qz4f5 Qze8f Qze8e PlacedSites.
Import Qzfc7 Qzfc8 Qzfc9 Qz4c4 Qzf24 Qz60f Qz68 Qz149 Qz3d2 Qzfd3 RunInvCont Qzfca.
Import Qze89 Qzfcc SiteEm Qzfbe Qzfbd Qzfa9 Qzfaf Qzf98 Qzfbb.
Import Qzfbc Qzfa1 Qzfcf Qzfd4 Qzfd5 Qzfd1 Qz459 Qz458 Qz45c Qze82 Qze78 Qzfd6.
Import Qze79 HandlerFam3 Qzfd7 CoreSites2 Qzfa3 Qzfc3 Qze7a Qze7e Qze7d Qze77 CoreSites3.
Import Qz100d Qz17d Qz9d Qz1a8 Qz100e Qz63 Qz67 Qz2ef Qz100f Qzc14 Qz4f9 Qz1010.
Import Qzfb5 Qzfb4 Qzea Qzfab Qz18e Qzf9f Qzdd Qzf9e Qz1011 Qz1018 Qz1019 Qz101a.
Import Qz101c Qz418 Qz416 Qz414 Qz7 Qzfbf Qz1017 Qz4d Qz1c6 Qz101e Qz97d Qz101f.
Import Qz1020 Qz1021 Qz1022 Qz1023 Qz1029 Qz5ff Qz1114 Qz333 Qz3ad Qz2db Qz1e Qz3ac.
Import Qz319 Qz5be Qz11e9 Qz11df Qz11e0 Qz11e7 Qzdfc Qz3b7 Qz1009 Qz11ea Qzaa9.
Import Qzbcc Qzab2 Qz873 Qz874 Qz708 Qz82 Qzfda Qz1c3 Qz6fe Qzfdb.
Import Qzcef Qzfdd Qzfde Qzbce Qzab1 Qz150 Qz898 Qzcf0 Qz5c0 Qz44f.
Import Qz32a Qz23 Qz31b Qz31f Qz6ad Qzcfc Qz44a Qz45a Qzaac Qz3de Qz41a Qz64a.
Import Qz649 Qz629 Qz627 Qz3b3 Qz5f9 Qz317 Qz5fb Qz381 Qz8e9 Qzd03 Qz5bf.
Import Qzfe0 Qz5d5 Qz5bd Qz61c Qz630 Qz5fa Qz88f Qz5fc Qz316 Qz330.
Import Qz5fd Qz64e Qz389 Qz32b Qz329 Qze97 Qz62d Qz709 Qzaa7 Qz331 Qz600 Qz647.
Import Qzff0 Qzfef Qzff1 Qz16f Qz8f Qz5bb Qz697 Qzcf1 Qzab6 Qzfdc.
Import Qzfee Qzfe1 Qzef Qzd0 Qza1 Qzed Qzf0 Qzf1 Qz4c Qz42 Qzf2 Qz3a0.
Import Qzf3 Qz2c5 Qz4e8 Qz610 Qz2ec Qz3e4 Qze74 Qz88c Qze75 Qze76 Qze7f.
Import Qze80 Qz6b4 Qz456 Qz2df Qze83 Qze84 Qze87 Qze88 Qz2c4 Qzfa6 Qzd7b Qz2b8.
Import Qz304 Qzfa7 Qzfd0 Qzff2 Qzff8 Qzff9 LowCells Qzffa Qzffb Qzffe Qzfff Qzdbc.
Import Qz6f5 Qz1000 Qz1001 Qz1002 Qz4a2 Qz1003 Qz1007 Qz450 Qz4a6.
Import Qz4a5 Qz11eb Qz11ec Qz1004 Qz1006 Qzd75 Qz4a1 Qz1005 Qz11e8 Qz11e2 Qz8c7.
Import Qzcb7 Qzd5d Qzd64 Qzd5e Qz8b7 Qz8f2 Qz10d5 Qz679 Qzbfc Qz1197 Qz8b8 Qz906.
Import Qz1195 Qz1196 Qz8d7 Qz115c Qz116d Qz1136 Qzcca Qz876 Qz6ac Qzccc Qz10aa Qzd51.
Import Qz1191 Qz1194 Qzab5 Qz109b Qz1190 Qz118b Qz117f Qz1182 Qz1180 Qz114a Qz111f Qz1157.
Import Qz114e Qzdd7 Qz8c3 Qzdd9 Qzcdb Qz1099 Qz1181 Qzde2 Qzd60 Qz670 Qzd71 Qz8c5.
Import Qz6aa Qz6a5 Qzc0c Qze30 Qzf34 Qz118f Qzc08 Qz184 Qz662 Qz11e3 Qz957 Qzaff.
Import Qzb00 Qzaea Qze0 Qz628 Qz877 Qz4ff Qz890 Qz8b9 Qz8d0 Qz3b8 Qzf7 Qz453.
Import Qz8d4 Qz6a4 Qz6a6 Qz8cb Qz8dd Qz676 Qz8de Qz8ec Qz8eb Qz8f3 Qz8ea.
Import Qz8e6 Qz7c5 Qz8f4 Qz362 Qz883 Qze6 Qz8f5 Qz8fd Qz8fe Qz8ff Qz908 Qz8f6.
Import Qzae4 Qzae5 Qzb01 Qzae6 Qzb02 Qzb03 Qzb1d Qzb5f Qzb9c Qzb1e Qzb5c Qzb5b.
Import Qz82c Qzb9d Qzba0 Qzc4a Qzc53 Qzc55 Qzc7f Qzc80 Qzc75 Qzc49 Qzc81 Qzc87.
Import Qzc85 Qzc88 Qz624 Qzcab Qzcac Qzc77 Qzc63 Qzc60 Qzfc Qz2e9 Qz4fa Qzcad.
Import Qz1c2 Qzcb0 Qzcaf Qzcb3 Qzcb8 Qzcb9 Qzd1f Qzd20 Qzd21 Qzd22 Qzd23 Qzd45.
Import Qzd43 Qzd41 Qzd46 Qzd57 Qzd58 Qzcc1 Qzcc3 Qzcc2 Qzc0b Qzd59 Qzd5a Qzd4f.
Import Qzd52 Qzc09 Qzd5b Qz5ad Qzc06 Qz663 Qzc07 Qzd5f Qzd6f Qz6a8 Qzdda Qz455.
Import Qz2f2 Qz197 Qzcee Qzd14 Qzd13 Qzddb Qze2e Qz927 Qze2f Qz64 Qz11e4 Qz11e5.
Import Qz11e6 Qzde0.
Import Qz11ff.
Import panProps.
Import finite_map alist.
Import extra.
Import words alignment.
Import Qzff4 Qz11f2 Qz11f5 Qz11f4 Qz1200 Qz1201.
Import Qz1202 Qz11f6 Qz11f1 Qz1204 Qz1207 Qz1205 Qz1208.
Import Qzc74 Qz120b Qz11f7 Qz11f8 Qz11f9 Qz11fa.
Import Qze86 Qz11ef Qz11ee Qz11f0 Qz49e Qz11fb Qz75 Qz76 Qze43 Qz5f7 Qz11f3.
Import Qz87 Qz4e Qz334 Qz335 Qz40 Qz88 Qz11c Qz7b Qz336 Qz337.
Import Qz369 Qz7e Qz2d7 Qz2b0 Qz7c Qz2b1 Qz207 Qz7f Qz365 Qz175 Qzdf.
Import Qz393 Qz35d Qz364 Qz51 Qz65 Qz2 Qz394 Qz50 Qz395 Qz396.
Import Qz1c Qz26 Qz1c5 Qz398 Qz38b Qz30a Qzc3 Qz399 Qz79 Qz39a Qz39c.
Import Qz39b Qz39d Qz39e Qz39f Qz3a1 Qz3a2 Qz3a3 Qz3a4 Qz3a5 Qz35c Qz3a6 Qz3a9.
Import Qz93 Qz3e9 Qz3e8 Qz3ea Qz3eb Qz30f Qz309 Qz3ec Qz443 Qz446 Qz447.
Import Qz448 Qz449 Qz411 Qz440 Qz44e Qz44d Qz44b Qz2f0 Qz2f1 Qz313 Qz2f4 Qz2dc.
Import Qz2e0 Qz45b Qz45f Qz454 Qz1b4 Qz5d7 Qz32d Qz5d8 Qz5f6 Qz460.
Import Qze8b Qz481 Qz3e6 Qzff3 Qze4b Qzff6 Qzff7 Qz11fc Qz11fd Qz895 Qz1008 Qz11fe.
Import Qz466 Qz321 Qz326 Qz327 Qz328 Qz2ea Qze7 Qz3b5 Qz3b6 Qz3b9 Qz3ba.
Import Qz9f Qz3bc Qz4a0 Qz2e8 Qzf5 Qz74 Qz376 Qz385 Qz384 Qz4a7 Qz4a8 Qz8da.
Import Qz8be Qz8db Qz8bc Qz8cc Qz8ae Qz776 Qz2da Qz64f Qz320 Qzd76 Qzdc3.
Import Qz120c Qz1215.
Import Qz1206 Qzafc Qzaf9 Qz1209 Qz120a Qz1210 Qz1214 Qz1213 Qz4 Qz120f Qz120d.
Import Qz625 Qz204 Qz8 Qz38c Qz41b.
Import Qz121b Qz121a.
Import Parameters SourceSemantics.
Import option.
Import Qz1219 Qz1216 Qz1217 Qz1218 Qzc91 Qzc8f Qz2aa Qzc92 Qzc8d Qzc8e Qz171 Qz170.
Import Qz1c7 Qz38f Qz44 Qz43 Qzc8a Qz56 Qz13 Qzc90 Qz0 Qz28 Qz84 Qz12.
Import Qz2ab Qz4b4 Qzc8b Qzc8c Qz39 Qz3a.
Import Qz11c7 Qz96b Qz96c Qz8d4 Qz624 Qz120d Qz6ad Qz625 Qz121a Qz121c.
Import Qz8e8 Qz154 Qz62f Qz631 Qz632 Qz645 Qz646 Qz640 Qz5ae Qz158.
Import Qz189 Qz16b Qz648 Qz50e Qz607 Qz5af Qz54b Qz64b Qz64c Qz5b9 Qz64d Qz515.
Import Qz5b7 Qz653 Qz652 Qz654 Qz659 Qz65a Qz672 Qz66f Qz673.
Import Qz153 Qz674 Qz14e Qz521 Qz151 Qz527 Qz560 Qz585 Qz549 Qz535 Qz581 Qz51e.
Import Qz675 Qz691 Qz68f Qz683 Qz68b Qz692 Qz5ba Qz67a Qz693 Qz677 Qz6a3.
Import Qz6a2 Qz6a7 Qz6a9 Qz8d1 Qz8d2 Qz8d3 Qz88e Qz8df Qz96a.
Import Qz121d Qz121f Qzc85.
Import Qzc84 Qzcc7 Qzcc6 Qz121e.
Import Qz122a Qz1229.
Import Qz1228 Qz31a Qz31c Qz31d Qz49 Qz1226 LinRel Qz1225 Qz1220 Qz1221 Qz1222 LinDom.
Import Qz363 Qzc9 Qz1227.
Import Qz122b Qz1230 Qz124a Qz1249 Qz1210.
Import ZArith.
Import Qz1211 Qz1212 Qz122d Qz122e Qz122f Qz1239 Qz1233 Qz123f Qz1241 Qz123d Qz1232 Qz123b.
Import Qz123e Qz4f2 Qz623 Qzbcd Qz1245 Qz1244 RmdEffect ShaEffect.
Import Qz124b.

Import Qz1260 Qzca8 Qz121a Qz121d Qz121f Qzc85 Qz11f7.
Import Qz419 Qz124c Qz124f Qzbb3 Qzc82 Qz1251 Qz608 Qz1253 Qz1014 Qz1254 Qzfdf.
Import Qz1255 Qz1256 Qz1257 Qz125a Qzc94 Qzca9 Qz125b Qz125c Qzca7 Qz125d Qz125e.
Import Qz125f Qzc93 Qz1238 Qz1236 Qz1237 Qz122c Qz1235 Qzc9b Qz1261.
Import Qz1262 Qz1263 Qz1264 Qz1265 Qz1266 Qz1267 Qz126b Qz126d Qz126e Qz126f.
Import Qz1216 Qz1024 Qz1022 Qz101a Qzc14 Qz1010 Qz101e Qzff8.
Import Qz189 Qz187 Qze94 Qz155 Qz17e Qz16b Qz159 Qz184 Qz16c Qz167 Qz14e Qz153 Qzd4.
Import Qz629 Qz627 Qz2b5 Qz318 Qz17b Qze78.
Import Classical.
Local Abbreviation sys_body:=(function_body guestFn_process_unchecked_system_transaction).

(* Read-only calls of the setter prefix: htab_find_leaf, memeq, htab_first_diff. *)
Import Qz1381 Qz1270.
Import Qz5 Qz18 Qz1010 Qz81 Qz31e Qz1 Qze97 Qzdcb Qzdcd Qzdca Qzd52 Qz4f Qz67 Qz414 Qz9d Qz7 Qz86 Qz16a Qzef Qz4f5 Qz55 Qz1382 Qzdd3 Qz11fb Qz11fd Qz1011 Qz1262 Qz101e Qzc14 Qz137b Qz4a Qz49.
Import alignment.

Import Qz1321 Qz41a Qz41b Qz416 Qz378 Qz414 Qz44f.
Import Qz1386 Qz190 Qz18e Qz1018 Qz1017 Qz8f Qz8c Qz17d Qz9d Qz4f5.
Import Qz1381 Qz1380 Qz6aa Qz1385.
Import Qz138a Qz152d Qz1528 Qz1387 Qz1389 Qzf0c Qz6f5 Qzd65 Qzde Qze77 Qz318 Qz382 Qz1384 Qz1383 Qz5 Qz1388 Qzdf2 Qz8c5 Qz6a5 Qz8b7 Qzdf7 Qz6ac Qzd52.
Open Scope N_scope.
Import Qz152e Qz1343 Qzf20 Qz152f Qzeed Qz1530 Qz1385 Qz8f Qzef6 Qzf83 Qzf13 Qz9d Qz137b Qzf18.
Import Qz1531 Qz138a Qz1389 Qz1388 Qz126e Qz1218 Qz1522 Qz1270 Qz4a Qz8b7 Qz8c5 Qzdf2.
Import Qz1567 Qz1537 Qz1536 Qzdcb Qz1ba Qz1551 Qz11fb Qz1383 Qz1010 Qz40 Qz1568 Qz1566 Qz1560 Qz5f3 Qz155a Qz1558 Qz155d Qz155c Qz11ab Qz2ac Qz1540 Qz1556 Qz1524 Qz1466 Qz184.
Import Qz1382 Qz1550 Qz54.
Import Qz1321 Qze9a Qze9f Qzc08 Qzd65 Qzd62 Qzd5e Qzd5d Qze99 Qz378.
Import Qz1569 Qzf0d Qzed2 Qzebc.
Import Qz156a.
Import Qz156b Qz145e Qz679 Qz6a3 Qze97.
Import Qz156c Qzdd3 Qz1468 Qz1469 Qz146c Qzdcd Qzd54 Qz6ad Qz17c Qz1431 Qz146b Qz143c Qz18 Qz1c6 Qz1465.
Import Qz156d Qzd60 Qzc0c.
Import Qz156e Qzf7b Qzf7d Qzef0 Qz1378 Qz10bf Qz153e Qzf79 Qz66e Qz670.
Local Opaque guest_table guestAst evaluate.
(* An owner-row set whose key is a resident query of the table keeps the runtime tables. No fresh frontier is needed. *)
Theorem runtime_resident_set {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first o row r hp key value ret:
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->
List.In row(owner_rows o) ->gas_cell s(owner_record o bs tx msg)(record_offset row)=Word(table_address r) ->
truncate_row s hp r ->heap_ptr_at s hp ->aligned 3 hp ->w2n hp<=w2n heap_limit ->
resident_table_query(table_address r)hp(array_keys(table_arrays_at r))(array_nodes(table_arrays_at r))(array_order(table_arrays_at r))
(array_capacity(table_arrays_at r))(table_stride r)key(table_bytes r) ->
mapped s ->has_word s(strlit "t")(table_address r) ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
runtime_message_tables t bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros Tables Member Field R H Al Limit Rel M T K V Run.
pose proof(proj1 R)as Ready.
assert(Keep:forall base bytes addr,88<=w2n base /\24<=bytes /\w2n base+bytes<=w2n hp ->
table_outside_segment base bytes(table_address r)(array_keys(table_arrays_at r))(array_nodes(table_arrays_at r))(array_order(table_arrays_at r))(array_capacity(table_arrays_at r))(table_stride r) ->
contained_word base bytes addr ->memory t addr=memory s addr).
{ intros base bytes addr(B1 & B2 & B3) Out Cell;apply(separated_row_set_word s t hp r key value ret addr Ready H Limit M T K V Run).
exists base,bytes;exact(conj B1(conj B2(conj B3(conj Out Cell)))). }
destruct(setter_layout_globals s t hp ret M H Al Limit Run)as(Keys & stop & Ptr & Ast & Span).
pose proof(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
pose proof(Keys(strlit "bs")ltac:(cbn;auto))as Bg;pose proof(Keys(strlit "ts")ltac:(cbn;auto))as Tg.
destruct(resident_query_truncate_result s t hp r key value ret R H Al Limit Rel M T K V Run)as[Same|(ns & ord & stop2 & Hp2 & _ & Grown)].
- pose proof(widen_truncate_row t hp stop r(proj1 Span)Same)as New.
exact(proj1(runtime_member_after_set s t bs pl rows n bo arr tx log builder msg fence first o row r hp stop Tables Member Field H Ptr Ast Span Ready(proj1 New)Dom Byte Bg Tg Keep)).
- unfold heap_ptr_at in Hp2,Ptr;rewrite Ptr in Hp2;injection Hp2 as <-.
exact(proj1(runtime_relocated_member_after_set s t bs pl rows n bo arr tx log builder msg fence first o row r hp stop ns ord Tables Member Field H Ptr Ast Span Ready(proj1 Grown)Dom Byte Bg Tg Keep)).
Qed.
(* The rollback owner-row set: a retained journal key region for the owner table is enough. *)
Theorem owner_rollback_set {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first o row r hp key value ret:
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->
List.In row(owner_rows o) ->gas_cell s(owner_record o bs tx msg)(record_offset row)=Word(table_address r) ->
truncate_row s hp r ->heap_ptr_at s hp ->aligned 3 hp ->w2n hp<=w2n heap_limit ->journal_key_region hp r key ->
mapped s ->has_word s(strlit "t")(table_address r) ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
runtime_message_tables t bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros Tables Member Field R H Al Limit JK M T K V Run.
exact(runtime_resident_set s t bs pl rows n bo arr tx log builder msg fence first o row r hp key value ret Tables Member Field R H Al Limit
(journal_region_query hp r key JK)M T K V Run).
Qed.
End Qz156f.

Module Qz1570.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1024 Qz102a Qz3ae Qz332 Qz318 Qz7c1 Qzc54 Qz3ab Qz11ed Qz382 Qz17a.
Import Parameters.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import panSem.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import Qz3 Qz5 Qz1 Qz2c8 Qz2b5 Qz17b Qz2c Qz899 Qz8b0 Qz378 Qz101d Qzde.
Import Qz4a Qzd4 Qz8b1 Qz8b5 Qz1bd Qz1da Qz1a9 Qz1b3 Qz81 Qz54 Qz8b6 Qzd65.
Import Qzd66 Qzddd Qz18 Qz17c ProtectedGlobal Qz159 Qz4f Qze3 Qzdde Qze65 Qz2ee Qz2c2.
Import Qz3c8 Qzc Qz10 Qz8c Qz190 Qz4c6 Qz473 Qze66 Qz4c0 Qz4b7.
Import Qze67 Qze6a Qze68 Qz173 Qz479 Qz31e Qze50 Qzdf7 Qz2ac Qz120 Qzdb Qze1.
Import Qze6b Qze6c Qz477 Qz55 Qze72 Qze73 Qze6f Qze71 Qz4f5 Qze8f Qze8e PlacedSites.
Import Qzfc7 Qzfc8 Qzfc9 Qz4c4 Qzf24 Qz60f Qz68 Qz149 Qz3d2 Qzfd3 RunInvCont Qzfca.
Import Qze89 Qzfcc SiteEm Qzfbe Qzfbd Qzfa9 Qzfaf Qzf98 Qzfbb.
Import Qzfbc Qzfa1 Qzfcf Qzfd4 Qzfd5 Qzfd1 Qz459 Qz458 Qz45c Qze82 Qze78 Qzfd6.
Import Qze79 HandlerFam3 Qzfd7 CoreSites2 Qzfa3 Qzfc3 Qze7a Qze7e Qze7d Qze77 CoreSites3.
Import Qz100d Qz17d Qz9d Qz1a8 Qz100e Qz63 Qz67 Qz2ef Qz100f Qzc14 Qz4f9 Qz1010.
Import Qzfb5 Qzfb4 Qzea Qzfab Qz18e Qzf9f Qzdd Qzf9e Qz1011 Qz1018 Qz1019 Qz101a.
Import Qz101c Qz418 Qz416 Qz414 Qz7 Qzfbf Qz1017 Qz4d Qz1c6 Qz101e Qz97d Qz101f.
Import Qz1020 Qz1021 Qz1022 Qz1023 Qz1029 Qz5ff Qz1114 Qz333 Qz3ad Qz2db Qz1e Qz3ac.
Import Qz319 Qz5be Qz11e9 Qz11df Qz11e0 Qz11e7 Qzdfc Qz3b7 Qz1009 Qz11ea Qzaa9.
Import Qzbcc Qzab2 Qz873 Qz874 Qz708 Qz82 Qzfda Qz1c3 Qz6fe Qzfdb.
Import Qzcef Qzfdd Qzfde Qzbce Qzab1 Qz150 Qz898 Qzcf0 Qz5c0 Qz44f.
Import Qz32a Qz23 Qz31b Qz31f Qz6ad Qzcfc Qz44a Qz45a Qzaac Qz3de Qz41a Qz64a.
Import Qz649 Qz629 Qz627 Qz3b3 Qz5f9 Qz317 Qz5fb Qz381 Qz8e9 Qzd03 Qz5bf.
Import Qzfe0 Qz5d5 Qz5bd Qz61c Qz630 Qz5fa Qz88f Qz5fc Qz316 Qz330.
Import Qz5fd Qz64e Qz389 Qz32b Qz329 Qze97 Qz62d Qz709 Qzaa7 Qz331 Qz600 Qz647.
Import Qzff0 Qzfef Qzff1 Qz16f Qz8f Qz5bb Qz697 Qzcf1 Qzab6 Qzfdc.
Import Qzfee Qzfe1 Qzef Qzd0 Qza1 Qzed Qzf0 Qzf1 Qz4c Qz42 Qzf2 Qz3a0.
Import Qzf3 Qz2c5 Qz4e8 Qz610 Qz2ec Qz3e4 Qze74 Qz88c Qze75 Qze76 Qze7f.
Import Qze80 Qz6b4 Qz456 Qz2df Qze83 Qze84 Qze87 Qze88 Qz2c4 Qzfa6 Qzd7b Qz2b8.
Import Qz304 Qzfa7 Qzfd0 Qzff2 Qzff8 Qzff9 LowCells Qzffa Qzffb Qzffe Qzfff Qzdbc.
Import Qz6f5 Qz1000 Qz1001 Qz1002 Qz4a2 Qz1003 Qz1007 Qz450 Qz4a6.
Import Qz4a5 Qz11eb Qz11ec Qz1004 Qz1006 Qzd75 Qz4a1 Qz1005 Qz11e8 Qz11e2 Qz8c7.
Import Qzcb7 Qzd5d Qzd64 Qzd5e Qz8b7 Qz8f2 Qz10d5 Qz679 Qzbfc Qz1197 Qz8b8 Qz906.
Import Qz1195 Qz1196 Qz8d7 Qz115c Qz116d Qz1136 Qzcca Qz876 Qz6ac Qzccc Qz10aa Qzd51.
Import Qz1191 Qz1194 Qzab5 Qz109b Qz1190 Qz118b Qz117f Qz1182 Qz1180 Qz114a Qz111f Qz1157.
Import Qz114e Qzdd7 Qz8c3 Qzdd9 Qzcdb Qz1099 Qz1181 Qzde2 Qzd60 Qz670 Qzd71 Qz8c5.
Import Qz6aa Qz6a5 Qzc0c Qze30 Qzf34 Qz118f Qzc08 Qz184 Qz662 Qz11e3 Qz957 Qzaff.
Import Qzb00 Qzaea Qze0 Qz628 Qz877 Qz4ff Qz890 Qz8b9 Qz8d0 Qz3b8 Qzf7 Qz453.
Import Qz8d4 Qz6a4 Qz6a6 Qz8cb Qz8dd Qz676 Qz8de Qz8ec Qz8eb Qz8f3 Qz8ea.
Import Qz8e6 Qz7c5 Qz8f4 Qz362 Qz883 Qze6 Qz8f5 Qz8fd Qz8fe Qz8ff Qz908 Qz8f6.
Import Qzae4 Qzae5 Qzb01 Qzae6 Qzb02 Qzb03 Qzb1d Qzb5f Qzb9c Qzb1e Qzb5c Qzb5b.
Import Qz82c Qzb9d Qzba0 Qzc4a Qzc53 Qzc55 Qzc7f Qzc80 Qzc75 Qzc49 Qzc81 Qzc87.
Import Qzc85 Qzc88 Qz624 Qzcab Qzcac Qzc77 Qzc63 Qzc60 Qzfc Qz2e9 Qz4fa Qzcad.
Import Qz1c2 Qzcb0 Qzcaf Qzcb3 Qzcb8 Qzcb9 Qzd1f Qzd20 Qzd21 Qzd22 Qzd23 Qzd45.
Import Qzd43 Qzd41 Qzd46 Qzd57 Qzd58 Qzcc1 Qzcc3 Qzcc2 Qzc0b Qzd59 Qzd5a Qzd4f.
Import Qzd52 Qzc09 Qzd5b Qz5ad Qzc06 Qz663 Qzc07 Qzd5f Qzd6f Qz6a8 Qzdda Qz455.
Import Qz2f2 Qz197 Qzcee Qzd14 Qzd13 Qzddb Qze2e Qz927 Qze2f Qz64 Qz11e4 Qz11e5.
Import Qz11e6 Qzde0.
Import Qz11ff.
Import panProps.
Import finite_map alist.
Import extra.
Import words alignment.
Import Qzff4 Qz11f2 Qz11f5 Qz11f4 Qz1200 Qz1201.
Import Qz1202 Qz11f6 Qz11f1 Qz1204 Qz1207 Qz1205 Qz1208.
Import Qzc74 Qz120b Qz11f7 Qz11f8 Qz11f9 Qz11fa.
Import Qze86 Qz11ef Qz11ee Qz11f0 Qz49e Qz11fb Qz75 Qz76 Qze43 Qz5f7 Qz11f3.
Import Qz87 Qz4e Qz334 Qz335 Qz40 Qz88 Qz11c Qz7b Qz336 Qz337.
Import Qz369 Qz7e Qz2d7 Qz2b0 Qz7c Qz2b1 Qz207 Qz7f Qz365 Qz175 Qzdf.
Import Qz393 Qz35d Qz364 Qz51 Qz65 Qz2 Qz394 Qz50 Qz395 Qz396.
Import Qz1c Qz26 Qz1c5 Qz398 Qz38b Qz30a Qzc3 Qz399 Qz79 Qz39a Qz39c.
Import Qz39b Qz39d Qz39e Qz39f Qz3a1 Qz3a2 Qz3a3 Qz3a4 Qz3a5 Qz35c Qz3a6 Qz3a9.
Import Qz93 Qz3e9 Qz3e8 Qz3ea Qz3eb Qz30f Qz309 Qz3ec Qz443 Qz446 Qz447.
Import Qz448 Qz449 Qz411 Qz440 Qz44e Qz44d Qz44b Qz2f0 Qz2f1 Qz313 Qz2f4 Qz2dc.
Import Qz2e0 Qz45b Qz45f Qz454 Qz1b4 Qz5d7 Qz32d Qz5d8 Qz5f6 Qz460.
Import Qze8b Qz481 Qz3e6 Qzff3 Qze4b Qzff6 Qzff7 Qz11fc Qz11fd Qz895 Qz1008 Qz11fe.
Import Qz466 Qz321 Qz326 Qz327 Qz328 Qz2ea Qze7 Qz3b5 Qz3b6 Qz3b9 Qz3ba.
Import Qz9f Qz3bc Qz4a0 Qz2e8 Qzf5 Qz74 Qz376 Qz385 Qz384 Qz4a7 Qz4a8 Qz8da.
Import Qz8be Qz8db Qz8bc Qz8cc Qz8ae Qz776 Qz2da Qz64f Qz320 Qzd76 Qzdc3.
Import Qz120c Qz1215.
Import Qz1206 Qzafc Qzaf9 Qz1209 Qz120a Qz1210 Qz1214 Qz1213 Qz4 Qz120f Qz120d.
Import Qz625 Qz204 Qz8 Qz38c Qz41b.
Import Qz121b Qz121a.
Import Parameters SourceSemantics.
Import option.
Import Qz1219 Qz1216 Qz1217 Qz1218 Qzc91 Qzc8f Qz2aa Qzc92 Qzc8d Qzc8e Qz171 Qz170.
Import Qz1c7 Qz38f Qz44 Qz43 Qzc8a Qz56 Qz13 Qzc90 Qz0 Qz28 Qz84 Qz12.
Import Qz2ab Qz4b4 Qzc8b Qzc8c Qz39 Qz3a.
Import Qz11c7 Qz96b Qz96c Qz8d4 Qz624 Qz120d Qz6ad Qz625 Qz121a Qz121c.
Import Qz8e8 Qz154 Qz62f Qz631 Qz632 Qz645 Qz646 Qz640 Qz5ae Qz158.
Import Qz189 Qz16b Qz648 Qz50e Qz607 Qz5af Qz54b Qz64b Qz64c Qz5b9 Qz64d Qz515.
Import Qz5b7 Qz653 Qz652 Qz654 Qz659 Qz65a Qz672 Qz66f Qz673.
Import Qz153 Qz674 Qz14e Qz521 Qz151 Qz527 Qz560 Qz585 Qz549 Qz535 Qz581 Qz51e.
Import Qz675 Qz691 Qz68f Qz683 Qz68b Qz692 Qz5ba Qz67a Qz693 Qz677 Qz6a3.
Import Qz6a2 Qz6a7 Qz6a9 Qz8d1 Qz8d2 Qz8d3 Qz88e Qz8df Qz96a.
Import Qz121d Qz121f Qzc85.
Import Qzc84 Qzcc7 Qzcc6 Qz121e.
Import Qz122a Qz1229.
Import Qz1228 Qz31a Qz31c Qz31d Qz49 Qz1226 LinRel Qz1225 Qz1220 Qz1221 Qz1222 LinDom.
Import Qz363 Qzc9 Qz1227.
Import Qz122b Qz1230 Qz124a Qz1249 Qz1210.
Import ZArith.
Import Qz1211 Qz1212 Qz122d Qz122e Qz122f Qz1239 Qz1233 Qz123f Qz1241 Qz123d Qz1232 Qz123b.
Import Qz123e Qz4f2 Qz623 Qzbcd Qz1245 Qz1244 RmdEffect ShaEffect.
Import Qz124b.

Import Qz1260 Qzca8 Qz121a Qz121d Qz121f Qzc85 Qz11f7.
Import Qz419 Qz124c Qz124f Qzbb3 Qzc82 Qz1251 Qz608 Qz1253 Qz1014 Qz1254 Qzfdf.
Import Qz1255 Qz1256 Qz1257 Qz125a Qzc94 Qzca9 Qz125b Qz125c Qzca7 Qz125d Qz125e.
Import Qz125f Qzc93 Qz1238 Qz1236 Qz1237 Qz122c Qz1235 Qzc9b Qz1261.
Import Qz1262 Qz1263 Qz1264 Qz1265 Qz1266 Qz1267 Qz126b Qz126d Qz126e Qz126f.
Import Qz1216 Qz1024 Qz1022 Qz101a Qzc14 Qz1010 Qz101e Qzff8.
Import Qz189 Qz187 Qze94 Qz155 Qz17e Qz16b Qz159 Qz184 Qz16c Qz167 Qz14e Qz153 Qzd4.
Import Qz629 Qz627 Qz2b5 Qz318 Qz17b Qze78.
Import Classical.
Local Abbreviation sys_body:=(function_body guestFn_process_unchecked_system_transaction).

(* Read-only calls of the setter prefix: htab_find_leaf, memeq, htab_first_diff. *)
Import Qz1381 Qz1270.
Import Qz5 Qz18 Qz1010 Qz81 Qz31e Qz1 Qze97 Qzdcb Qzdcd Qzdca Qzd52 Qz4f Qz67 Qz414 Qz9d Qz7 Qz86 Qz16a Qzef Qz4f5 Qz55 Qz1382 Qzdd3 Qz11fb Qz11fd Qz1011 Qz1262 Qz101e Qzc14 Qz137b Qz4a Qz49.
Import alignment.

Import Qz1321 Qz41a Qz41b Qz416 Qz378 Qz414 Qz44f.
Import Qz1386 Qz190 Qz18e Qz1018 Qz1017 Qz8f Qz8c Qz17d Qz9d Qz4f5.
Import Qz1381 Qz1380 Qz6aa Qz1385.
Import Qz138a Qz152d Qz1528 Qz1387 Qz1389 Qzf0c Qz6f5 Qzd65 Qzde Qze77 Qz318 Qz382 Qz1384 Qz1383 Qz5 Qz1388 Qzdf2 Qz8c5 Qz6a5 Qz8b7 Qzdf7 Qz6ac Qzd52.
Open Scope N_scope.
Import Qz152e Qz1343 Qzf20 Qz152f Qzeed Qz1530 Qz1385 Qz8f Qzef6 Qzf83 Qzf13 Qz9d Qz137b Qzf18.
Import Qz1531 Qz138a Qz1389 Qz1388 Qz126e Qz1218 Qz1522 Qz1270 Qz4a Qz8b7 Qz8c5 Qzdf2.
Import Qz1567 Qz1537 Qz1536 Qz1ba Qz1551 Qz11fb Qz1383 Qz1010 Qz40 Qz1568 Qz1566 Qz1560 Qz5f3 Qz155a Qz1558 Qz155d Qz155c Qz11ab Qz2ac Qz1540 Qz1556 Qz1524 Qz1466 Qz184.
Import Qz1382 Qz1550 Qz54.
Import Qz1321 Qze9a Qze9f Qzc08 Qzd65 Qzd62 Qzd5e Qzd5d Qze99 Qz378.
Import Qz1569 Qzf0d Qzed2 Qzebc.
Import Qz156a.
Import Qz156b Qz145e Qz679 Qz6a3 Qze97.
Import Qz156c Qzdd3 Qz1468 Qz1469 Qz146c Qzdcd Qzd54 Qz6ad Qz17c Qz1431 Qz146b Qz143c Qz18 Qz1c6 Qz1465.
Import Qz156d Qzd60 Qzc0c.
Import Qz156e Qzf7b Qzf7d Qzef0 Qz1378 Qz10bf Qz153e Qzf79 Qz66e Qz670.
Import Qz156f Qz154a Qzdcb Qzed5.
Local Opaque guest_table guestAst evaluate.
(* A relocated row keeps the header and puts its arrays at or above hp: apartness from regions ending below hp carries over. *)
Lemma apart_relocated {F}(t:state 64 F)(X:word 64->N->Prop) r hp stop ns ord:
apart_from X r ->(forall b n0,X b n0 ->w2n b+n0<=w2n hp) ->truncate_row t stop(relocated_row r hp ns ord) ->
apart_from X(relocated_row r hp ns ord).
Proof.
intros Ap Below((_ & _ & _ & _ & _ & _ & _ & _ & pos & z & ls & free & Lay & _) & _) b n0 c k Xb Seg.
destruct Lay as((Head & NodeEnd & OrdEnd) & Key & KeyEnd & _).
pose proof(Below b n0 Xb)as Bb.
destruct Seg as[(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]].
- exact(Ap b n0 _ _ Xb(or_introl(conj eq_refl eq_refl))).
- left;cbn[relocated_row table_address table_arrays_at array_keys array_nodes array_order]in *;lia.
- left;cbn[relocated_row table_address table_arrays_at array_keys array_nodes array_order]in *;lia.
- left;cbn[relocated_row table_address table_arrays_at array_keys array_nodes array_order]in *;lia.
Qed.
(* The rollback owner-row set keeps the runtime tables and the retained journal key history of the remaining entries,
   moved to the updated (possibly relocated) instance of the owner table. *)
Theorem owner_rollback_keys {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first o row r hp key value ret c:
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->
List.In row(owner_rows o) ->gas_cell s(owner_record o bs tx msg)(record_offset row)=Word(table_address r) ->
truncate_row s hp r ->heap_ptr_at s hp ->aligned 3 hp ->w2n hp<=w2n heap_limit ->journal_key_region hp r key ->
apart_from(fun b n0=>b=log /\n0=journal_bytes)r ->88<=w2n log ->w2n log+journal_bytes<=w2n hp ->c<=journal_capacity ->
retained_journal_keys s log c hp r ->
mapped s ->has_word s(strlit "t")(table_address r) ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
runtime_message_tables t bs pl rows n bo arr tx log builder msg fence first /\
exists stop r',heap_ptr_at t stop /\w2n hp<=w2n stop /\table_address r'=table_address r /\truncate_row t stop r' /\
retained_journal_keys t log c stop r' /\apart_from(fun b n0=>b=log /\n0=journal_bytes)r' /\
(forall X,apart_from X r ->(forall b n0,X b n0 ->w2n b+n0<=w2n hp) ->apart_from X r').
Proof.
intros Tables Member Field R H Al Limit JK Away Low LogEnd Cap Hist M T K V Run.
split;[exact(owner_rollback_set s t bs pl rows n bo arr tx log builder msg fence first o row r hp key value ret Tables Member Field R H Al Limit JK M T K V Run)|].
pose proof(proj1 R)as Ready.
assert(Fit:w2n log+journal_bytes<=dimword 64)by(pose proof(w2n_lt hp);lia).
assert(Frame:forall i off,w2n i<c ->(off=0 \/off=8) ->gas_cell t(journal_slot log i)off=gas_cell s(journal_slot log i)off).
{ intros i off I Off;unfold gas_cell;apply(separated_row_set_word s t hp r key value ret _ Ready H Limit M T K V Run).
destruct(journal_slot_range log i ltac:(lia)Fit)as(Pos & End).
exists log,journal_bytes;split;[exact Low|split;[change(24<=16777216);lia|split;[exact LogEnd|split]]].
- exact(proj1(apart_as_segments _ r)Away log journal_bytes(conj eq_refl eq_refl)).
- unfold contained_word;rewrite frame_slot_offset by lia;destruct Off as[->| ->];lia. }
destruct(setter_layout_globals s t hp ret M H Al Limit Run)as(_ & stop & Ptr & Ast & Span).
destruct(resident_query_truncate_result s t hp r key value ret R H Al Limit(journal_region_query hp r key JK)M T K V Run)
as[Same|(ns & ord & stop2 & Hp2 & _ & Grown)].
- exists stop,r;split;[exact Ptr|split;[lia|split;[reflexivity|split;[exact(widen_truncate_row t hp stop r(proj1 Span)Same)|]]]].
split;[exact(retained_keys_transport s t log c c hp stop r r(N.le_refl _)eq_refl Frame(fun k Rg=>journal_key_region_grow hp r k stop Rg(proj1 Span))Hist)|].
split;[exact Away|intros X AX _;exact AX].
- unfold heap_ptr_at in Hp2,Ptr;rewrite Ptr in Hp2;injection Hp2 as <-.
exists stop,(relocated_row r hp ns ord);split;[exact Ptr|split;[lia|split;[reflexivity|split;[exact Grown|]]]].
split;[exact(retained_keys_transport s t log c c hp stop r(relocated_row r hp ns ord)(N.le_refl _)eq_refl Frame
(fun k Rg=>journal_key_region_relocate t hp r k stop ns ord Rg Grown(proj1 Span))Hist)|].
split;[exact(apart_relocated t _ r hp stop ns ord Away ltac:(intros b n0[-> ->];lia)Grown)|].
intros X AX BX;exact(apart_relocated t X r hp stop ns ord AX BX Grown).
Qed.
End Qz1570.

Module Qz1571.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1436 Qzd5f Qzc08 Qzc06 Qz670 Qz114b Qz114a Qz114d Qz111f Qz1147 Qz114f Qz1136 Qz1104 Qz1103 Qz1437 Qz17c Qz18 Qz1e Qz5 Qz3 Qz81 Qze1 Qz1 Qz159 Qz4f Qz2ac Qze3.
Open Scope N_scope.
Local Abbreviation body:=(function_body guestFn_htab_set).

Import Qz1438 Qz143b Qze97.
Import Qz1439 Qz662 Qz1101.
Import Qze99 Qze96 Qzc06 Qz675 Qz189.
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
End Qz1571.

Module Qz1572.
Import Base Classical.
Import words alignment.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qz111f Qz1101 Qz114b Qz114d Qz1136 Qz3 Qz17c Qz1 Qz114a Qz1103 Qz1570 Qzed5 Qz18 Qzf82 Qzf13 Qz1378 Qz1379 Qz1571 Qze98 Qzefe Qz11a9 Qz1293 Qze99 Qze97 Qz670 Qzc08 Qzf79 Qz159 Qzc06 Qzebc Qz4f.
Open Scope N_scope.
Import finite_map.
Import panLang.


(* Common query interface for transaction and block read marks. *)
Definition read_query hp r key:Prop:=
(w2n heap_limit<=w2n key /\w2n key+table_bytes r<=dimword 64) \/resident_read_key hp r key.

Lemma read_query_phase {F}phase(s:state 64 F)hp r key:
truncate_row s hp r ->aligned 3 hp ->heap_read_key phase s hp r key ->read_query hp r key.
Proof.
intros Row Al Key;right.
assert(Rel:first_read_key hp r key ->resident_read_key hp r key).
{ intro R;pose proof Row as((_ & _ & _ & _ & _ & _ & _ & End & pos & _ & _ & _ & Lay & _) & _).
exact(proj2(relative_key_query s (table_address r) hp _ _ _ pos _ key _ _ Lay End Al R)). }
destruct phase;[exact(Rel Key)|].
destruct Key as[R|(_ & Res)];[exact(Rel R)|exact Res].
Qed.

Theorem read_result {F}(s t:state 64 F)hp r key value ret:
truncate_row s hp r ->heap_ptr_at s hp ->aligned 3 hp ->w2n hp<=w2n heap_limit ->
read_query hp r key ->
mapped s ->has_word s(strlit "t")(table_address r) ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
truncate_row t hp r \/exists nodes order stop,heap_ptr_at t stop /\aligned 3 stop /\truncate_row t stop(relocated_row r hp nodes order).
Proof.
intros R H A B [(Hi & Fit)|Res] M T K V Run.
- exact(public_set_high_key s t hp r key (Word value) ret R H A B Hi Fit M T K V Run).
- exact(resident_query_truncate_result s t hp r key value ret R H A B Res M T K V Run).
Qed.

Theorem read_group_insert {F}(s t:state 64 F)hp owns r rows key value ret:
truncate_row s hp r ->reusable_instance_group s hp owns(r::rows) ->(forall q,List.In q rows ->table_address r<>table_address q) ->
(forall b n,owns b n ->88<=w2n b /\24<=n /\w2n b+n<=w2n hp) ->
read_query hp r key ->heap_ptr_at s hp ->aligned 3 hp ->w2n hp<=w2n heap_limit ->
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
{ destruct(read_result s t hp r key value ret Row H Ah Hi Q M T K V Run)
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
(* Frame the directory pieces together with the other table rows. *)
Theorem read_directory_insert {F}(s t:state 64 F)hp owns dst rows key value directory segments records zones rv:
mapped s ->has_word s(strlit "t")(table_address dst) ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->
read_query hp dst key ->(forall q,List.In q rows ->table_address dst<>table_address q) ->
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
destruct(read_group_insert s t hp protected dst rows key value rv Strong WithDirectory ND Fit Rq(proj1 Dir)Align Limit Ms T K V Run)as(top & arrays & Ptr & A & Span & Origin & NewStrong & Final & Keep).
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
End Qz1572.

Module Qz1573.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1436 Qzd5f Qzc08 Qzc06 Qz670 Qz114b Qz114a Qz114d Qz111f Qz1147 Qz114f Qz1136 Qz1104 Qz1103 Qz1437 Qz17c Qz18 Qz1e Qz5 Qz3 Qz81 Qze1 Qz1 Qz159 Qz4f Qz2ac Qze3.
Open Scope N_scope.
Local Abbreviation body:=(function_body guestFn_htab_set).

Import Qz1438 Qz143b Qze97.
Import Qz1439 Qz662 Qz1101.
Theorem mixed_insert_preserves_directory {F}(s t:state 64 F)hp owns dst rows key value directory segments records zones rv:
mapped s ->has_word s(strlit "t")(table_address dst) ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->
(forall x,query_words key(table_bytes dst)x ->exists b n,other_segments owns rows b n /\contained_word b n x) ->
w2n key+table_bytes dst<=dimword 64 ->(forall q,List.In q rows ->table_address dst<>table_address q) ->
(forall b len,owns b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n hp) ->
catalog_directory s hp directory segments records zones ->aligned 3 hp ->w2n hp<=w2n heap_limit ->
instance_ready s hp dst ->reusable_instance_group s hp owns(dst::rows) ->
(forall r,List.In r(dst::rows) ->catalog_separates_table segments records zones r) ->
evaluate(body,s)=(Some(panSem.Return rv),t) ->
exists top arrays,
let more:=external_regions segments hp top in
heap_ptr_at t top /\aligned 3 top /\w2n hp<=w2n top<=w2n heap_limit /\
catalog_directory t top directory more records zones /\directory_growth hp segments records zones more records zones /\
instance_ready t top (replace_arrays dst arrays) /\reusable_instance_group t top owns(replace_arrays dst arrays::rows) /\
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
destruct(insert_block_row_with_reusable_peers s t hp protected dst rows key value rv Strong WithDirectory ND Fit Q Width (proj1 Dir) Align Limit Ms T K V Run)as(top & arrays & Ptr & A & Span & Origin & NewStrong & Final & Keep).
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
* exact(catalog_relocated_table s t hp top directory segments records zones dst (replace_arrays dst arrays) Dir
(Sep dst (or_introl eq_refl))NewStrong eq_refl Origin).
* intros b len Seg;destruct(Sep r (or_intror In)b len Seg)as((p & size & Range & L & H) & Outside).
split;[exists p,size;split;[destruct Shape as[->| (-> & _)];[exact Range|left;exact Range]|auto]|exact Outside].
+ split;[intros b len a Piece Cell;exact(Keep b len a (or_introl(or_intror Piece))Cell)|].
intros b len a [O|PeerRow] Cell.
* exact(Keep b len a (or_introl(or_introl O))Cell).
* exact(Keep b len a (or_intror PeerRow)Cell).
Qed.
End Qz1573.

Module Qz1574.
Import Base Classical.
Import words alignment.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import panLang.
Import Qz111f Qz662 Qz137a Qz1572 Qz114d Qz1136 Qzd4 Qz3 Qz1 Qz114a Qz1439 Qz18 Qz1573 Qz673 Qzed2 Qze97 Qz670 Qzc08 Qz159 Qzc06 Qzebc Qz4f.
Open Scope N_scope.
Local Abbreviation body:=(function_body guestFn_htab_set).

Definition mark_key {F}(s:state 64 F)(dst key:word 64):=
exists hp r,heap_ptr_at s hp /\table_address r=dst /\truncate_row s hp r /\read_query hp r key.
Lemma mark_key_at {F}(s:state 64 F)dst key hp r:
mark_key s dst key ->heap_ptr_at s hp ->table_address r=dst ->reusable_instance_ready s hp r ->
truncate_row s hp r /\read_query hp r key.
Proof.
intros(h & q & H & A & R & K) P E I.
assert(q=r)by(apply(reusable_address_unique s h hp q r(proj1 R)I);congruence).
unfold heap_ptr_at in H,P;rewrite P in H;injection H as <-;now subst q.
Qed.
Lemma mark_null {F}(s t:state 64 F)hp r key value ret:
instance_ready s hp r ->truncate_row s hp r ->heap_ptr_at s hp ->aligned 3 hp ->w2n hp<=w2n heap_limit ->
read_query hp r key ->mapped s ->has_word s(strlit "t")(table_address r) ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->
evaluate(body,s)=(Some(panSem.Return ret),t) ->
gas_cell t(table_address r)72=Word(n2w 0).
Proof.
intros Fresh Row H Al Lim [(Hi & Fit)|Q] M T K V Run.
- exact(high_read_null s t hp r key (Word value) ret Fresh Row H Al Lim Hi Fit M T K V Run).
- exact(resident_read_null s t hp r key (Word value) ret Fresh Row H Al Lim Q M T K V Run).
Qed.

(* A linked read mark can use the general query proof. For a table
   outside rollback we can also use its fresh layout and a key stored
   entirely in an owned region. This includes the tx+24 storage mark. *)
Definition mark_support {F}(s:state 64 F)hp owns r key:Prop:=
(truncate_row s hp r /\read_query hp r key) \/
(instance_ready s hp r /\owned_query (table_bytes r) owns key).

Definition supported_mark {F}(s:state 64 F)owns dst key:Prop:=
forall hp r,heap_ptr_at s hp ->table_address r=dst ->reusable_instance_ready s hp r ->
mark_support s hp owns r key.

Lemma linked_mark_support {F}(s:state 64 F)owns dst key:
mark_key s dst key ->supported_mark s owns dst key.
Proof. intros Mk h r H T R;left;exact(mark_key_at s dst key h r Mk H T R). Qed.

Lemma widen_mark {F}(s:state 64 F)hp (small large:word 64->N->Prop) r key:
(forall b n,small b n ->large b n) ->mark_support s hp small r key ->mark_support s hp large r key.
Proof.
intros Inc [L|(Strong & Fit & Q)];[now left|right;split;[exact Strong|split;[exact Fit|]]].
intros x W;destruct(Q x W)as(b & n & O & C);exists b,n;auto.
Qed.

Theorem mark_group_insert {F}(s t:state 64 F)hp owns r rows key value ret:
mark_support s hp owns r key ->reusable_instance_group s hp owns(r::rows) ->(forall q,List.In q rows ->table_address r<>table_address q) ->
(forall b n,owns b n ->88<=w2n b /\24<=n /\w2n b+n<=w2n hp) ->
heap_ptr_at s hp ->aligned 3 hp ->w2n hp<=w2n heap_limit ->
mapped s ->has_word s(strlit "t")(table_address r) ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
exists stop new,heap_ptr_at t stop /\aligned 3 stop /\w2n hp<=w2n stop<=w2n heap_limit /\
(replace_arrays r new=r \/w2n hp<=w2n(array_keys new)) /\reusable_instance_group t stop owns(replace_arrays r new::rows) /\
forall b n a,other_segments owns rows b n ->contained_word b n a ->memory t a=memory s a.
Proof.
intros [ (R & J) | (R & Fit & Owned) ] G Ne Bounds H A Max M T K V Run.
- destruct(read_group_insert s t hp owns r rows key value ret R G Ne Bounds J H A Max M T K V Run)
as(stop & new & P & Al & Span & Origin & _ & Gr & Keep).
exists stop,new;exact(conj P(conj Al(conj Span(conj Origin(conj Gr Keep))))).
- assert(Q:forall x,query_words key(table_bytes r)x ->exists b n,other_segments owns rows b n /\contained_word b n x).
{ intros x W;destruct(Owned x W)as(b & n & O & C);exists b,n;exact(conj(or_introl O)C). }
destruct(insert_block_row_with_reusable_peers s t hp owns r rows key value ret R G Ne Bounds Q Fit H A Max M T K V Run)
as(stop & new & P & Al & Span & Origin & _ & Gr & Keep).
exists stop,new;exact(conj P(conj Al(conj Span(conj Origin(conj Gr Keep))))).
Qed.

Theorem mark_directory_insert {F}(s t:state 64 F)hp owns dst rows key value directory segments records zones rv:
mapped s ->has_word s(strlit "t")(table_address dst) ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->
mark_support s hp owns dst key ->(forall q,List.In q rows ->table_address dst<>table_address q) ->
(forall b len,owns b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n hp) ->
catalog_directory s hp directory segments records zones ->aligned 3 hp ->w2n hp<=w2n heap_limit ->
instance_ready s hp dst ->reusable_instance_group s hp owns(dst::rows) ->
(forall r,List.In r(dst::rows) ->catalog_separates_table segments records zones r) ->
evaluate(body,s)=(Some(panSem.Return rv),t) ->
exists top arrays,
let more:=external_regions segments hp top in
heap_ptr_at t top /\aligned 3 top /\w2n hp<=w2n top<=w2n heap_limit /\
catalog_directory t top directory more records zones /\directory_growth hp segments records zones more records zones /\
instance_ready t top (replace_arrays dst arrays) /\reusable_instance_group t top owns(replace_arrays dst arrays::rows) /\
(forall r,List.In r(replace_arrays dst arrays::rows) ->catalog_separates_table more records zones r) /\
(forall b len a,directory_read_piece s hp directory segments records zones b len ->contained_word b len a ->memory t a=memory s a) /\
(forall b len a,other_segments owns rows b len ->contained_word b len a ->memory t a=memory s a).
Proof.
intros M T K V [(R & J)|(_ & Fit & Owned)] Ne Bounds Dir Al Limit Strong G Sep Run.
- destruct(read_directory_insert s t hp owns dst rows key value directory segments records zones rv M T K V J Ne Bounds Dir Al Limit R G Sep Run)
as(top & arrays & P & A & Span & _ & Final & Growth & New & Gr & Away & Words & Keep).
exists top,arrays;split;[exact P|split;[exact A|split;[exact Span|split;[exact Final|split;[exact Growth|]]]]].
split;[|exact(conj Gr(conj Away(conj Words Keep)))].
exact(fresh_of_null t top _ (proj1 New)(mark_null s t hp dst key value rv Strong R (proj1 Dir) Al Limit J M T K V Run)).
- refine(mixed_insert_preserves_directory s t hp owns dst rows key value directory segments records zones rv M T K V _ Fit Ne Bounds Dir Al Limit Strong G Sep Run).
intros x W;destruct(Owned x W)as(b & n & O & C);exists b,n;exact(conj(or_introl O)C).
Qed.
End Qz1574.

Module Qz1575.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Qz6aa Qzd4 Qz3 Qzc0c Qzc08 Qz6a5 Qzd60 Qz8c5.
Open Scope N_scope.
Import alignment.
Local Abbreviation union_body := (function_body guestFn_htab_union_into).

Local Abbreviation setter := (function_body guestFn_htab_set).

(* Both marks update one row of the concatenated block and transaction
   tables. Describe the partition once, independently of array growth. *)
Definition mark_slot {F}(s:state 64 F)bs tx dst:Prop:=
gas_cell s bs 72=Word dst \/
exists spec,List.In spec tx_rows /\List.In(record_offset spec)[8;24;40;56] /\
gas_cell s tx(record_offset spec)=Word dst.

Lemma split_mark {F}(s:state 64 F)bs tx dst old fresh:
List.Forall2(represents_block_row s bs)(block_rows++[account_index_table])old ->
List.Forall2(represents_block_row s tx)tx_rows fresh ->mark_slot s bs tx dst ->
exists front item post,old++fresh=front++item::post /\table_address item=dst /\
(List.In item old \/exists i,List.In i[8;24;40;56] /\gas_cell s tx i=Word(table_address item)) /\
forall a,exists old' fresh',old'++fresh'=front++replace_arrays item a::post /\
(forall t:state 64 F,
List.Forall2(represents_block_row t bs)(block_rows++[account_index_table])old ->
List.Forall2(represents_block_row t tx)tx_rows fresh ->
List.Forall2(represents_block_row t bs)(block_rows++[account_index_table])old' /\
List.Forall2(represents_block_row t tx)tx_rows fresh') /\
(forall r,List.In r old' ->r=replace_arrays item a \/List.In r old).
Proof.
intros Block Tx [D|(spec & Tin & Mut & D)].
- assert(I:List.In account_index_table(block_rows++[account_index_table]))by(apply in_or_app;right;now left).
destruct(row_binding_member s bs _ _ _ Block I)as(pre & item & rest & E & ((_ & Slot) & _)).
change(gas_cell s bs 72=Word(table_address item))in Slot.
exists pre,item,(rest++fresh);split;[rewrite E,<-app_assoc;reflexivity|split;[congruence|split]].
+ left;rewrite E;apply in_elt.
+ intro a;exists(pre++replace_arrays item a::rest),fresh;split;[rewrite <-app_assoc;reflexivity|split].
* intros t B T;split;[apply updated_row_bindings;now rewrite <-E|exact T].
* intros r J;apply in_app_or in J as[J|[<-|J]];[right;rewrite E;apply in_or_app;now left|now left|].
right;rewrite E;apply in_or_app;right;now right.
- destruct(row_binding_member s tx _ _ spec Tx Tin)as(pre & item & rest & E & ((_ & Slot) & _)).
exists(old++pre),item,rest;split;[rewrite E,<-app_assoc;reflexivity|split;[congruence|split]].
+ right;exists(record_offset spec);auto.
+ intro a;exists old,(pre++replace_arrays item a::rest);split;[rewrite <-app_assoc;reflexivity|split].
* intros t B T;split;[exact B|apply updated_row_bindings;now rewrite <-E].
* auto.
Qed.
End Qz1575.

Module Qz1576.
Import Qz301.
Import Qzdfe.
Import Qzd65.
Import Qz899 Qz1da Qz5ff.
Import Qzdf1 Qzcca.
Import Qz8b8.
Import Qz957.
Import Qz5d5 Qzaff Qz4a Qzb00 Qzaea.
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
Import Qz450 Qzd4 Qz1 Qz67 Qz8c Qz4a Qz8ec Qz8eb.
Import Qz8f3 Qz8ea Qz32a Qz876 Qz8e6 Qz32b Qz7c5 Qz8f4 Qz362 Qz883 Qz44a Qz2ac Qz173 Qze6 Qz55.
Import Qz8fd Qz8fe Qz8ff Qz8f6.
Import Qzae4 Qzae5.
Import Qzb01 Qzae6.
Import Qzb02 Qzb03 Qzb1d Qzb5f Qzb9c Qzb1e Qzb5c Qzb5b Qz82c Qz908 Qz44f.
Import Qzb9d Qzba0.
Import Qz31b Qzc4a Qzc53 Qzc54.
Import Qzc55 Qzc7f Qzc80 Qzc75 Qz1c6.
Import Qzc81 Qzc87 Qzc85 Qzc88 Qz624 Qz8f.
Import Qzcab Qzcac Qzc77 Qzc63 Qzc60 Qzfc Qz2e9 Qz4fa Qz4ff Qzc49 Qz63 Qz17c.
Import Qzcad Qz1c2 Qz8f5.
Import Qzcb0 Qzcaf Qz1c3 Qzcb3 Qzcb8.
Import Qzcb9 Qzd1f Qzd20 Qzd21 Qzd22 Qzd23.
Import Qzd45 Qzd43 Qzd41 Qzd46.
Import Qzd57 Qzd58 Qzcc1 Qzcc3 Qzcc2 Qz54.
Import Qz8f2 Qzc0b.
Import Qzd59 Qzc0c Qzc08 Qzcca Qzcb7 Qzd5a Qzd4f Qzd52.
Import Qzc09 Qz8c5 Qzd5b Qz5ad.
Import Qzc06 Qz663 Qzc07 Qz662 Qz670.
Import alignment.
Import Qzd5e Qzd5d Qzd5f Qz8c3.
Import Qzd60 Qzd64 Qzd6f Qz6a8.
Import Qzd71.
Import Qz906 Qzef Qzddf Qz8c4 Qz8cc Qz8db Qz8be Qzce6 Qz679.
Import Qzde0 Qza9f Qzcda Qz8d7 Qz8cb.
Import Qzde1 Qzde5 Qzddb Qzde6.
Import Qzde7 Qzdff Qzd57 Qzd41 Qzcc3 Qzcc1 Qzcb8.
Import Qz3b4 Qz8af Qz8b2 Qzdbd.

Import Qze04 Qzdc8 Qze01 Qzdf7 Qzdc9 Qze06.
Import Qze11.
Import Qz1da.
Import Qze5a Qze5c Qze5d Qze5b Qz321 Qzd7f Qzabc Qzd78 Qze64 Qz184.
Import Qz3d2 Qz3c8 Qzde Qz8b4 Qz3c9 Qz4e8 Qz2c2 Qz1af Qzddd Qz17c Qz8b1.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz3 Qz5 Qz1 Qz2c8 Qz2b5 Qz17b Qz2c Qz899 Qz8b0 Qz378 Qzde Qz4a Qzd4 Qz8b1 Qz8b5 Qz1bd Qz1da Qz1a9 Qz1b3 Qz81 Qz54.
Open Scope N_scope.
Import Parameters.
Import Qz8b6 Qzd65 Qzd66 Qzddd Qz18 Qz17c ProtectedGlobal Qz17a Qz159 Qz4f Qze3.
Import Qzdde Qze65 Qz2ee Qz2c2 Qz3c8 Qzc Qz10.
Import Qze6c Qz107e.
Definition catalog_opcode_keys:=table_global_keys++[strlit "bal_accounts";builder_index_name false].
Definition catalog_leaf_keys:=handler_global_keys++catalog_opcode_keys.




Local Opaque dispatcher evaluate guest_table.


Lemma exception_catalog_footprint {F}(s t:state 64 F)ev rec err rv:
mapped s ->empty_word s ->active_child s ev ->frame_record ev ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->
scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->has_word s(strlit "err")err ->evaluate(exception_fn,s)=(Some(panSem.Return rv),t) ->
(forall k,List.In k catalog_opcode_keys ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) /\forall a,w2n a<scratchStart ->memory t a=memory s a.
Proof.
intros M Empty Ev Fr Cur Low Gap Err Run;split.
- intros k Member;set(helpers:=fun f=>bool_decide(f=strlit "refill_frame_state_gas") || bool_decide(f=strlit "frame_halt")).
refine(run_keeps_key k helpers _ (exception_fn,s)(proj1 M) _ _ _ Run);destruct Member as[<-|[<-|[<-|[<-|[<-|[]]]]]];vm_compute;reflexivity.
- intros a Bound;assert(Cells:handler_frame_cells ev)by(apply constructor_cells;rewrite <-(proj2 M);apply(scalar_frame_access s ev _ M Fr);[lia|reflexivity|lia|reflexivity]).
assert(Away:handler_outside ev rec a).
{ destruct Fr as(Lo & Top & _);split.
- intros i In E;assert(I:i<=192)by(destruct In as[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]];lia).
apply(f_equal w2n)in E;rewrite frame_slot_offset in E by(pose proof(proj1 Cells);lia);lia.
- intro E;apply(f_equal w2n)in E;rewrite frame_slot_offset in E by(pose proof(w2n_lt ev);lia);lia. }
exact(proj2(proj2(mapped_handler_cell s t ev rec err rv a (memory s a) M Empty (conj Ev(conj Cur eq_refl)) Gap Cells Away Err Run))).
Qed.
End Qz1576.

Module Qz1577.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz3 Qz5 Qz1 Qz2c8 Qz2b5 Qz17b Qz2c Qz899 Qz8b0 Qz378 Qzde Qz4a Qzd4 Qz8b1 Qz8b5 Qz1bd Qz1da Qz1a9 Qz1b3 Qz81 Qz54.
Open Scope N_scope.
Import Parameters.
Import Qz8b6 Qzd65 Qzd66 Qzddd Qz18 Qz17c ProtectedGlobal Qz17a Qz159 Qz4f Qze3.
Import Qzdde Qz3c8.
Import Qz8c Qz190 Qz4c6 Qze66 Qz4c0 Qz4b7 Qzd4 Qz4a.
Import Qze67 Qze6a Qze68 Qz173 Qz479 Qz31e Qze50 Qzdf7 Qz473 Qz2ac Qz120 Qzdb Qze1.
Import Qze6b Qze6c Qz2ee Qz2c2 Qz1a9 Qze65 Qz10 Qzc Qz477 Qz55.
Import Qze72 Qze73 Qze6f Qze71.
Local Opaque guest_table guestAst evaluate dispatcher.
Import Qzf02 Qz4f6.
Import Qz1576 Qze6e Qz4c4 Qze93 Qz17b Qze6f ProtectedGlobal Qz2c2.
Example checked_stack_catalog_keys:forallb(fun k=>forallb(preserves_key k 7)effect_helpers)catalog_leaf_keys=true.
Proof. vm_compute;reflexivity. Qed.
Lemma catalog_push_older_words {F}(s t:state 64 F)ev r:
mapped s ->frame_record ev ->active_child s ev ->placed_stack s ev ->
(forall v,FLOOKUP(locals s)(strlit "v")=Some v ->N.of_nat(List.length(flatten v))<=4) ->
evaluate(function_body guestFn_stack_push,s)=(r,t) ->finish_or_error r ->
forall a,w2n a+8<=scratchStart ->memory t a=memory s a.
Proof.
intros M Fr Ev Stack Width Run Flow.
destruct Stack as(base & sp & cap & fp & top & B & Sp & Cap & Size & Limit & Low & Gap & High & Bottom & Floor & Ordered & Top).
destruct r as[[| | | |rv|tag exn|evt]|];try contradiction Flow.
- intros addr Small;destruct(N.lt_ge_cases(w2n sp)(w2n cap))as[Room|Full].
+ apply(returning_stack_push_frame s t ev base cap sp rv M Fr Ev B Sp Cap Room (proj2 Limit) ltac:(pose proof(w2n_lt ev);lia) Width Run addr);[left;lia|apply scratch_frame_slot_disjoint;try exact Fr;lia].
+ destruct(N.lt_ge_cases(w2n cap)1024)as[Grow|Max].
* exact(returning_grown_push_heap s t ev sp cap fp top rv M Fr Ev Sp Cap High Bottom Floor Ordered ltac:(lia) ltac:(lia) Width Run addr Small).
* destruct(full_stack_exit s t ev sp cap _ M Fr Ev Sp Cap Max Full Run)as([Bad|Bad] & _);discriminate Bad.
- change(tag=strlit "EvmErr")in Flow;subst tag;intros;destruct(caught_stack_push s t ev sp cap exn M Fr Ev Sp Cap Size (proj2 Limit) Run)as(_ & _ & Eq);now rewrite(f_equal fst Eq:memory t=memory s).
Qed.
Lemma catalog_pop_older_words {F}(s t:state 64 F)ev r:
mapped s ->frame_record ev ->active_child s ev ->evaluate(function_body guestFn_stack_pop,s)=(r,t) ->finish_or_error r ->
forall a,w2n a+8<=scratchStart ->memory t a=memory s a.
Proof.
intros M Fr Ev Run Flow;destruct r as[[| | | |rv|tag exn|evt]|];try contradiction Flow.
- destruct(active_frame_read s ev 16 M Fr Ev ltac:(lia) eq_refl)as(sp & Sp).
destruct(stack_pop_frame s t ev sp rv Ev Sp Run)as(_ & _ & Words).
intros a Low;apply Words;exact(scratch_frame_slot_disjoint ev 16 a Fr ltac:(lia) ltac:(lia)).
- pose proof(pop_exception_memory s t tag exn (proj1 M) Run)as Eq;intros;now rewrite(f_equal fst Eq:memory t=memory s).
Qed.
Lemma catalog_slot_older_words {F}(s t:state 64 F)f args p ls rt ev r:
member_name mark_slot_helpers f=true ->mapped s ->active_child s ev ->frame_record ev ->
Qz81.entry_call s f args p ls rt ->evaluate(p,set_locals ls(dec_clock s))=(r,t) ->
forall a,w2n a+8<=scratchStart ->memory t a=memory s a.
Proof.
intros Name M Ev Fr Enter Run;set(en:=set_locals ls(dec_clock s))in *.
destruct mark_slot_programs as(Calls & Globals).
pose proof Enter as(vs & A & L & _);rewrite(proj1 M)in L.
pose proof(slot_calls_checked _ _ Calls f vs p ls rt Name L)as Check.
intros a Low;assert(Away:forall i,List.In i mark_safe_slots ->a<>(ev+n2w i)%w).
{ intros i [<-|[<-|[<-|[<-|[]]]]];apply scratch_frame_slot_disjoint;try exact Fr;lia. }
pose proof(frame_slots_separate p en ev _ _ a (proj1 M) Ev (slot_globals_checked _ _ Globals) (slot_calls_checked _ _ Calls) Check Away)as Safe.
exact(run_memory_cell p en a (proj1 M) Safe (p,en)(reached_root _ _) (Qz17b.checked_callee _ _ _ _ _ _ (proj1 M) Enter) r t Run).
Qed.
Definition stack_catalog_observation {F}(origin:state 64 F)ev rec (s:state 64 F):=
startup_stack s ev rec /\(forall k,List.In k catalog_leaf_keys ->FLOOKUP(globals s)k=FLOOKUP(globals origin)k) /\
forall a,w2n a+8<=scratchStart ->memory s a=memory origin a.
Lemma stack_call_catalog_observation {F} root (start origin:state 64 F) ev rec:
mapped start ->frame_record ev ->forall site f args,stack_effect f=true ->calls_here site f args ->
preserves_invocation root start (stack_catalog_observation origin ev rec) site f args.
Proof.
intros M Fr.
intros site f args Check Here x p ls rt o z Visit ((Ex & Cur & Empty & St) & Kx & Wx) Enter Body Good;pose proof(path_mapped _ _ _ _ M Visit)as Mx.
pose proof Enter as(vs & _ & L & _);rewrite(proj1 Mx)in L.
assert(KeysZ:forall k,List.In k catalog_leaf_keys ->FLOOKUP(globals z)k=FLOOKUP(globals x)k).
{ intros k In;pose proof((proj1(forallb_forall _ _))checked_stack_catalog_keys k In)as Ks.
exact(preserves_key_sound k 7 f ((proj1(forallb_forall _ _))Ks f(effect_member f Check)) vs p ls rt L (set_locals ls(dec_clock x)) z o (proj1 Mx) Body). }
assert(Khandler:forall k,List.In k handler_global_keys ->FLOOKUP(globals z)k=FLOOKUP(globals x)k)by(intros k I;exact(KeysZ k(in_or_app _ _ _(or_introl I)))).
split.
{ split;[unfold active_child;rewrite Khandler by(cbn;auto);exact Ex|split;[rewrite Khandler by(cbn;auto);exact Cur|split]].
- destruct Empty as(w & W);exists w;rewrite Khandler by(cbn;auto);exact W.
- unfold stack_effect in Check;repeat rewrite orb_true_iff in Check;destruct Check as[[Slot|Pop]|Push].
+ exact(slot_helper_placed x z f args p ls rt ev o Slot Mx Ex St Enter Body).
+ apply bool_decide_spec in Pop;subst f.
assert(D:FLOOKUP guest_table(strlit "stack_pop")=Some([],(function_body guestFn_stack_pop,Comb[One;One;One;One])))by(vm_compute;reflexivity).
pose proof Enter as(vv & _ & Look & _);pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 Mx) D Look)as ->.
exact(stack_pop_placed (set_locals ls(dec_clock x)) z ev o Mx Fr Ex St Body Good).
+ apply bool_decide_spec in Push;subst f;destruct(stack_push_entry_width x args p ls rt (proj1 Mx) Enter)as(-> & Width);exact(stack_push_placed (set_locals ls(dec_clock x)) z ev o Mx Fr Ex St Width Body Good). }

split;[intros k I;exact(eq_trans(KeysZ k I)(Kx k I))|].
intros a Small;rewrite <-(Wx a Small).
unfold stack_effect in Check;repeat rewrite orb_true_iff in Check;destruct Check as[[Slot|Pop]|Push].
- exact(catalog_slot_older_words x z f args p ls rt ev o Slot Mx Ex Fr Enter Body a Small).
- apply bool_decide_spec in Pop;subst f.
assert(D:FLOOKUP guest_table(strlit "stack_pop")=Some([],(function_body guestFn_stack_pop,Comb[One;One;One;One])))by(vm_compute;reflexivity).
pose proof Enter as(vv & _ & Look & _);pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 Mx) D Look)as ->.
exact(catalog_pop_older_words(set_locals ls(dec_clock x)) z ev o Mx Fr Ex Body Good a Small).
- apply bool_decide_spec in Push;subst f;destruct(stack_push_entry_width x args p ls rt (proj1 Mx) Enter)as(-> & Width).
exact(catalog_push_older_words(set_locals ls(dec_clock x))z ev o Mx Fr Ex St Width Body Good a Small).
Qed.

Theorem stack_phrase_catalog_footprint {F} stmt(s t:state 64 F)ev rec fuel r:
checked_effects(effect_function stack_effect fuel)stmt=true ->mapped s ->frame_record ev ->
startup_stack s ev rec ->evaluate(stmt,s)=(r,t) ->launch_flow r ->
startup_stack t ev rec /\(forall k,List.In k catalog_leaf_keys ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) /\
forall a,w2n a+8<=scratchStart ->memory t a=memory s a.
Proof.
intros Static M Fr Live Run Flow.
set(P:=fun x:state 64 F=>startup_stack x ev rec /\(forall k,List.In k catalog_leaf_keys ->FLOOKUP(globals x)k=FLOOKUP(globals s)k) /\forall a,w2n a+8<=scratchStart ->memory x a=memory s a).
assert(Transport:forall x y,memory_globals y=memory_globals x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y).
{ intros x y Eq D B (St & K & W);split;[exact(startup_stack_data x y ev rec Eq St)|split].
- intros key I;rewrite(f_equal snd Eq:globals y=globals x);exact(K key I).
- intros a L;rewrite(f_equal fst Eq:memory y=memory x);exact(W a L). }
refine(checked_effects_sound stmt s P Transport _ (checked_function_invocation stmt s P Transport stack_effect _ M fuel) M stmt Static s r t (reached_root _ _) (conj Live(conj(fun _ _=>eq_refl)(fun _ _=>eq_refl))) Run Flow).
exact(stack_call_catalog_observation stmt s s ev rec M Fr).
Qed.
End Qz1577.

Module Qz1578.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz3 Qz5 Qz1 Qz2c8 Qz2b5 Qz17b Qz2c Qz899 Qz8b0 Qz378 Qzde Qz4a Qzd4 Qz8b1 Qz8b5 Qz1bd Qz1da Qz1a9 Qz1b3 Qz81 Qz54.
Open Scope N_scope.
Import Parameters.
Import Qz8b6 Qzd65 Qzd66 Qzddd Qz18 Qz17c ProtectedGlobal Qz17a Qz159 Qz4f Qze3.
Import Qzdde Qz3c8.
Import Qz8c Qz190 Qz4c6 Qze66 Qz4c0 Qz4b7 Qzd4 Qz4a.
Import Qze67 Qze6a Qze68 Qz173 Qz479 Qz31e Qze50 Qzdf7 Qz473 Qz2ac Qz120 Qzdb Qze1.
Import Qze6b Qze6c Qz2ee Qz2c2 Qz1a9 Qze65 Qz10 Qzc Qz477 Qz55.
Import Qze72 Qze73 Qze6f Qze71.
Local Opaque guest_table guestAst evaluate dispatcher.
Import Qze92.
Definition stack_tables_state {F}(s:state 64 F)ev rec bs pl rows n bo arr tx log builder msg fence first:=
active_child s ev /\FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) /\empty_word s /\placed_stack s ev /\active_message_tables s bs pl rows n bo arr tx log builder msg fence first.
Import Qz1577 Qz1576 Qze93 Qz1394 Qzf0d Qz8b7.
Theorem stack_dispatch_catalog_footprint {F}(s t:state 64 F)ev rec op fuel:
opcode_effect_check stack_effect fuel op=true ->eval s frame_opcode_fetch=Some(ValWord op) ->mapped s ->frame_record ev ->
scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->startup_stack s ev rec ->
evaluate(frame_dispatch_call,s)=(None,t) ->
startup_stack t ev rec /\(forall k,List.In k catalog_opcode_keys ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) /\forall a,w2n a+8<=scratchStart ->memory t a=memory s a.
Proof.
intros Static Fetch M Fr Low Gap St Call;set(en:=dispatch_entry s op).
assert(Transfer:forall z r,evaluate(dispatcher,en)=(r,z) ->finish_or_error r ->
startup_stack z ev rec /\(forall k,List.In k catalog_leaf_keys ->FLOOKUP(globals z)k=FLOOKUP(globals s)k) /\forall a,w2n a+8<=scratchStart ->memory z a=memory s a).
{ intros z r Run Good;unfold opcode_effect_check in Static;destruct(dispatch_route op dispatcher)as[[depth[p|]]|]eqn:R in Static;try discriminate Static.
destruct(dispatch_route_sound _ _ _ R en eq_refl)as(_ & Same & _);rewrite Same in Run.
apply(stack_phrase_catalog_footprint p en z ev rec fuel r Static M Fr (startup_stack_data s en ev rec eq_refl St)Run).
destruct r as[[| | | |v|tag ex|evt]|];exact Good || contradiction. }
destruct(source_work_total statement_steps frame_dispatch_call s)as(k & W).
destruct(frame_call_execution s t op k (proj1 M) Fetch Call W)as(z & j & J & [(rv & Run & -> & _)|(exn & h & Run & Handler & H & _)]).
- destruct(Transfer z _ Run Logic.I)as(S & K & Words);split;[exact(startup_stack_data z _ ev rec eq_refl S)|split;[intros key I;exact(K key(in_or_app _ _ _(or_intror I)))|exact Words]].
- destruct(Transfer z _ Run eq_refl)as((Ez & Cz & Bz & Sz) & Keys & Words).
pose proof(mapped_preserved _ en _ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in * end.
destruct(caught_handler_body caught t exn (proj1 Mz) eq_refl Handler)as(err & ls & u & v & _ & Arg & Body & End).
set(entry:=set_locals ls(dec_clock caught))in *.
pose proof(exception_stack_placement entry u ev rec err v Mz Bz Ez Fr Cz Gap Sz Arg Body)as Su.
destruct(exception_catalog_footprint entry u ev rec err v Mz Bz Ez Fr Cz Low Gap Arg Body)as(Ku & Wu).
split;[apply(startup_stack_data u t ev rec(f_equal (@memory_globals F) End));exact Su|split].
+ intros key I;rewrite(f_equal(fun x=>FLOOKUP(globals x)key)End:FLOOKUP(globals t)key=FLOOKUP(globals u)key).
exact(eq_trans(Ku key I)(Keys key(in_or_app _ _ _(or_intror I)))).
+ intros a Small;rewrite(f_equal(fun x=>memory x a)End:memory t a=memory u a).
exact(eq_trans(Wu a ltac:(lia))(Words a Small)).
Qed.
End Qz1578.

Module Qz1579.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz3 Qz5 Qz1 Qz2c8 Qz2b5 Qz17b Qz2c Qz899 Qz8b0 Qz378 Qzde Qz4a Qzd4 Qz8b1 Qz8b5 Qz1bd Qz1da Qz1a9 Qz1b3 Qz81 Qz54.
Open Scope N_scope.
Import Parameters.
Import Qz8b6 Qzd65 Qzd66 Qzddd Qz18 Qz17c ProtectedGlobal Qz17a Qz159 Qz4f Qze3.
Import Qzdde Qz3c8.
Import Qz8c Qz190 Qz4c6 Qze66 Qz4c0 Qz4b7 Qzd4 Qz4a.
Import Qze67 Qze6a Qze68 Qz173 Qz479 Qz31e Qze50 Qzdf7 Qz473 Qz2ac Qz120 Qzdb Qze1.
Import Qze6b Qze6c Qz2ee Qz2c2 Qz1a9 Qze65 Qz10 Qzc Qz477 Qz55.
Import Qze72 Qze73 Qze6f Qze71.
Local Opaque guest_table guestAst evaluate dispatcher.
Import Qzf02.
Import Qzf04 Qz4f4 Qz4f0 Qz755 Qz4f2 Qz197 Qz9d Qzf05 Qz68 Qz4f6.
Import Qz1577 Qz1576 Qze93.
Theorem immediate_suffix_catalog_footprint {F}(s t:state 64 F)ev rec nbytes hp r:
mapped s ->frame_record ev ->has_word s(strlit "nbytes")nbytes ->w2n nbytes<=32 ->
startup_stack s ev rec ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->evaluate(immediate_suffix,s)=(r,t) ->finish_or_error r ->
startup_stack t ev rec /\(forall k,List.In k catalog_leaf_keys ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) /\
forall a,w2n a+8<=w2n hp ->memory t a=memory s a.
Proof.
intros M Fr Arg Size (V & C & B & Stack) Hp Hi Run Good.
assert(Buf:exists (x last:state 64 F),be x=be s /\mapped x /\memory x=memory s /\globals x=globals s |+ (strlit "heap_ptr",ValWord(heap_next hp(n2w 32))) /\
has_word x(strlit "mark")hp /\has_word x(strlit "tmp")hp /\has_word x(strlit "nbytes")nbytes /\
w2n hp+32<=w2n heap_limit /\evaluate(immediate_buffer,x)=(r,last) /\memory_globals t=memory_globals last).
{ destruct r as[[| | | |v|tag ex|evt]|];try contradiction;[exact(immediate_buffer_allocated_order s t hp nbytes v M Hp Hi Arg Run)|change(tag=strlit "EvmErr")in Good;subst tag;exact(immediate_alloc_exception_order s t hp nbytes ex M Hp Hi Arg Run)]. }
destruct Buf as(x & last & Bx & Mx & Mem & Gx & Mk & Tmp & Nbytes & Fit & Buf & End).
assert(Tail:exists u z,be u=be x /\mapped u /\globals u=globals x |+ (strlit "heap_ptr",ValWord hp) /\unchanged_around_bytes x u(w2n hp)(w2n nbytes) /\evaluate(immediate_push_end,u)=(r,z) /\memory_globals last=memory_globals z).
{ destruct r as[[| | | |v|tag ex|evt]|];try contradiction;[exact(immediate_buffer_return_order x last hp nbytes hp v Mx Tmp Nbytes Mk Size ltac:(pose proof(w2n_lt heap_limit);lia) Buf)|change(tag=strlit "EvmErr")in Good;subst tag;exact(immediate_buffer_exception_order x last hp nbytes hp ex Mx Tmp Nbytes Mk Size ltac:(pose proof(w2n_lt heap_limit);lia) Buf)]. }
destruct Tail as(u & z & Bu & Mu & Gu & Outside & Tail & Last).
assert(Gl:globals u=globals s)by(rewrite Gu,Gx,FUPDATE_EQ;apply fmap_eq_flookup;intro key;rewrite FLOOKUP_UPDATE;destruct(decide _)as[E|];[subst key;symmetry;exact Hp|reflexivity]).
assert(Upper:forall i,i<=232 ->gas_cell u ev i=gas_cell s ev i).
{ intros i I;unfold gas_cell;rewrite Outside;[rewrite Mem;reflexivity|right].
destruct Fr as(Low & Top & _);change(w2n ev+280<=2965299200)in Top;rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);change(w2n heap_limit)with scratchStart in Fit;lia. }
assert(Lu:startup_stack u ev rec).
{ split;[unfold active_child;now rewrite Gl|split;[now rewrite Gl|split;[unfold empty_word in *;now rewrite Gl|]]].
destruct Stack as(base & h & cap & fp & top & Facts);exists base,h,cap,fp,top;rewrite !Upper by lia;rewrite Gl;exact Facts.
}
destruct(stack_phrase_catalog_footprint immediate_push_end u z ev rec 2 r immediate_tail_checked Mu Fr Lu Tail ltac:(destruct r as[[| | | |v|tag ex|evt]|];exact Good || contradiction))as(St & Keys & Low).
pose proof(eq_trans End Last)as Exit;split;[exact(startup_stack_data z t ev rec Exit St)|split].
- intros k InK;rewrite(f_equal snd Exit:globals t=globals z),(Keys k InK),Gl;reflexivity.
- intros a Small;rewrite(f_equal fst Exit:memory t=memory z),(Low a ltac:(change(w2n heap_limit)with scratchStart in Hi;lia)).
rewrite Outside by(left;exact Small);now rewrite Mem.
Qed.
End Qz1579.

Module Qz157a.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz3 Qz5 Qz1 Qz2c8 Qz2b5 Qz17b Qz2c Qz899 Qz8b0 Qz378 Qzde Qz4a Qzd4 Qz8b1 Qz8b5 Qz1bd Qz1da Qz1a9 Qz1b3 Qz81 Qz54.
Open Scope N_scope.
Import Parameters.
Import Qz8b6 Qzd65 Qzd66 Qzddd Qz18 Qz17c ProtectedGlobal Qz17a Qz159 Qz4f Qze3.
Import Qzdde Qz3c8.
Import Qz8c Qz190 Qz4c6 Qze66 Qz4c0 Qz4b7 Qzd4 Qz4a.
Import Qze67 Qze6a Qze68 Qz173 Qz479 Qz31e Qze50 Qzdf7 Qz473 Qz2ac Qz120 Qzdb Qze1.
Import Qze6b Qze6c Qz2ee Qz2c2 Qz1a9 Qze65 Qz10 Qzc Qz477 Qz55.
Import Qze72 Qze73 Qze6f Qze71.
Local Opaque guest_table guestAst evaluate dispatcher.
Import Qzf02.
Import Qzf04 Qz4f4 Qz4f0 Qz755 Qz4f2 Qz197 Qz9d Qzf05 Qz68 Qz4f6.
Import Qz1579 Qz1577 Qz1576 Qze93 Qz7 Qzed Qz74d Qz74e Qz757.
Definition push_charge n:=panLang.Call (Some(None,None)) (strlit "charge_gas") [Const (immediate_price n)].
Lemma push_charge_checked n:checked_effects(effect_function stack_effect 1)(push_charge n)=true.
Proof. reflexivity. Qed.
Lemma push_body_catalog {F}(s t:state 64 F)ev rec nbytes hp r:
mapped s ->frame_record ev ->has_word s(strlit "nbytes")nbytes ->w2n nbytes<=32 ->
startup_stack s ev rec ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->evaluate(function_body guestFn_op_push,s)=(r,t) ->finish_or_error r ->
startup_stack t ev rec /\(forall k,List.In k catalog_leaf_keys ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) /\forall a,w2n a+8<=w2n hp ->memory t a=memory s a.
Proof.
intros M Fr Arg Size Live Hp Hi Run Good;rewrite(immediate_charge_selected s nbytes Arg)in Run.
change(evaluate(Seq(push_charge nbytes)immediate_suffix,s)=(r,t))in Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(push_charge nbytes,s))as[[ex|]u]eqn:E in Run.
- injection Run as <- <-;destruct(stack_phrase_catalog_footprint _ s u ev rec 1 _ (push_charge_checked nbytes) M Fr Live E Good)as(S & K & W).
split;[exact S|split;[exact K|intros a Small;apply W;change(w2n heap_limit)with scratchStart in Hi;lia]].
- destruct(stack_phrase_catalog_footprint _ s u ev rec 1 _ (push_charge_checked nbytes) M Fr Live E Logic.I)as(S & K & W).
assert(A:has_word u(strlit "nbytes")nbytes)by(unfold has_word;rewrite(discard_call_locals s u _ _ E);exact Arg).
assert(H:heap_ptr_at u hp)by(unfold heap_ptr_at;rewrite K by(apply in_or_app;right;now left);exact Hp).
destruct(immediate_suffix_catalog_footprint u t ev rec nbytes hp r (mapped_preserved _ _ _ _ E M) Fr A Size S H Hi Run Good)as(T & J & Y).
split;[exact T|split;[intros k I;exact(eq_trans(J k I)(K k I))|intros a Fit;rewrite(Y a Fit);apply W;change(w2n heap_limit)with scratchStart in Hi;lia]].
Qed.
Theorem push_dispatch_catalog {F} b (s t:state 64 F)ev rec hp r:
95<=b<=127 ->has_word s(strlit "op")(n2w b) ->mapped s ->frame_record ev ->
startup_stack s ev rec ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->evaluate(dispatcher,s)=(r,t) ->finish_or_error r ->
startup_stack t ev rec /\(forall k,List.In k catalog_leaf_keys ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) /\forall a,w2n a+8<=w2n hp ->memory t a=memory s a.
Proof.
intros Range O M Fr Live Hp Hi Run Good;pose proof(push_byte_route b Range)as L.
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
destruct(push_body_catalog en u ev rec _ hp result M Fr A Size Live Hp Hi Body G)as(S & K & W).
split;[exact(startup_stack_data u t ev rec End S)|split].
- intros k I;rewrite(f_equal(fun x=>FLOOKUP(snd x)k)End:FLOOKUP(globals t)k=FLOOKUP(globals u)k);exact(K k I).
- intros a Fit;rewrite(f_equal(fun x=>fst x a)End:memory t a=memory u a);exact(W a Fit).
Qed.
End Qz157a.

Module Qz157b.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz3 Qz5 Qz1 Qz2c8 Qz2b5 Qz17b Qz2c Qz899 Qz8b0 Qz378 Qzde Qz4a Qzd4 Qz8b1 Qz8b5 Qz1bd Qz1da Qz1a9 Qz1b3 Qz81 Qz54.
Open Scope N_scope.
Import Parameters.
Import Qz8b6 Qzd65 Qzd66 Qzddd Qz18 Qz17c ProtectedGlobal Qz17a Qz159 Qz4f Qze3.
Import Qzdde Qz3c8.
Import Qz8c Qz190 Qz4c6 Qze66 Qz4c0 Qz4b7 Qzd4 Qz4a.
Import Qze67 Qze6a Qze68 Qz173 Qz479 Qz31e Qze50 Qzdf7 Qz473 Qz2ac Qz120 Qzdb Qze1.
Import Qze6b Qze6c Qz2ee Qz2c2 Qz1a9 Qze65 Qz10 Qzc Qz477 Qz55.
Import Qze72 Qze73 Qze6f Qze71.
Local Opaque guest_table guestAst evaluate dispatcher.
Import Qze92.
Import Qz1577 Qz1576 Qze93 Qz157a.
Lemma heap_dispatch_frame_catalog {F}(s t:state 64 F)ev rec hp op:
eval s frame_opcode_fetch=Some(ValWord op) ->mapped s ->frame_record ev ->
scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->startup_stack s ev rec ->
heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->
(forall z r,evaluate(dispatcher,dispatch_entry s op)=(r,z) ->finish_or_error r ->
startup_stack z ev rec /\(forall k,List.In k catalog_leaf_keys ->FLOOKUP(globals z)k=FLOOKUP(globals s)k) /\
forall a,w2n a+8<=w2n hp ->memory z a=memory s a) ->evaluate(frame_dispatch_call,s)=(None,t) ->
startup_stack t ev rec /\(forall k,List.In k catalog_opcode_keys ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) /\forall a,w2n a+8<=w2n hp ->memory t a=memory s a.
Proof.
intros Fetch M Fr Low Gap St Hp Hi Transfer Call;set(en:=dispatch_entry s op)in *.
destruct(source_work_total statement_steps frame_dispatch_call s)as(k & W).
destruct(frame_call_execution s t op k (proj1 M) Fetch Call W)as(z & j & J & [(rv & Run & -> & _)|(exn & h & Run & Handler & H & _)]).
- destruct(Transfer z _ Run Logic.I)as(S & K & Words);split;[exact(startup_stack_data z _ ev rec eq_refl S)|split;[intros key I;exact(K key(in_or_app _ _ _(or_intror I)))|exact Words]].
- destruct(Transfer z _ Run eq_refl)as((Ez & Cz & Bz & Sz) & Keys & Words).
pose proof(mapped_preserved _ en _ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in * end.
destruct(caught_handler_body caught t exn (proj1 Mz) eq_refl Handler)as(err & ls & u & v & _ & Arg & Body & End).
set(entry:=set_locals ls(dec_clock caught))in *.
pose proof(exception_stack_placement entry u ev rec err v Mz Bz Ez Fr Cz Gap Sz Arg Body)as Su.
destruct(exception_catalog_footprint entry u ev rec err v Mz Bz Ez Fr Cz Low Gap Arg Body)as(Ku & Wu).
split;[apply(startup_stack_data u t ev rec(f_equal (@memory_globals F) End));exact Su|split].
+ intros key I;rewrite(f_equal(fun x=>FLOOKUP(globals x)key)End:FLOOKUP(globals t)key=FLOOKUP(globals u)key).
exact(eq_trans(Ku key I)(Keys key(in_or_app _ _ _(or_intror I)))).
+ intros a Small;rewrite(f_equal(fun x=>memory x a)End:memory t a=memory u a).
change(w2n heap_limit)with scratchStart in Hi;exact(eq_trans(Wu a ltac:(lia))(Words a Small)).
Qed.


Theorem push_frame_catalog_footprint {F}(s t:state 64 F)ev rec hp b:
95<=b<=127 ->eval s frame_opcode_fetch=Some(ValWord(n2w b)) ->mapped s ->frame_record ev ->
scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->startup_stack s ev rec ->
heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->evaluate(frame_dispatch_call,s)=(None,t) ->
startup_stack t ev rec /\(forall k,List.In k catalog_opcode_keys ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) /\forall a,w2n a+8<=w2n hp ->memory t a=memory s a.
Proof.
intros Range Fetch M Fr Low Gap St Hp Hi.
apply(heap_dispatch_frame_catalog s t ev rec hp _ Fetch M Fr Low Gap St Hp Hi).
intros z r;exact(push_dispatch_catalog b (dispatch_entry s(n2w b)) z ev rec hp r Range eq_refl M Fr St Hp Hi).
Qed.
End Qz157b.

Module Qz157c.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz3 Qz5 Qz1 Qz2c8 Qz2b5 Qz17b Qz2c Qz899 Qz8b0 Qz378 Qzde Qz4a Qzd4 Qz8b1 Qz8b5 Qz1bd Qz1da Qz1a9 Qz1b3 Qz81 Qz54.
Open Scope N_scope.
Import Parameters.
Import Qz8b6 Qzd65 Qzd66 Qzddd Qz18 Qz17c ProtectedGlobal Qz17a Qz159 Qz4f Qze3.
Import Qzdde Qz3c8.
Import Qz8c Qz190 Qz4c6 Qze66 Qz4c0 Qz4b7 Qzd4 Qz4a.
Import Qze67 Qze6a Qze68 Qz173 Qz479 Qz31e Qze50 Qzdf7 Qz473 Qz2ac Qz120 Qzdb Qze1.
Import Qze6b Qze6c Qz2ee Qz2c2 Qz1a9 Qze65 Qz10 Qzc Qz477 Qz55.
Import Qze72 Qze73 Qze6f Qze71.
Local Opaque guest_table guestAst evaluate dispatcher.
Import Qzf02.
Import Qzf04 Qz4f4 Qz4f0 Qz755 Qz4f2 Qz197 Qzf05 Qz68 Qz4f6.
Import Qz4b7 Qz4bc Qzd1 Qzdd Qz4b9 Qze6f Qz51 Qz40 Qz9d.
Import asm.
Import lemmas.
Import Qzf06 Qz8ce Qz4d Qz150 Qz149 Qz3d2.
Import Qzf29 Qzf26.
Import Qze93.
Import Qz1576 Qz1577.
(* The successful swap writes only within the operand array present at entry. *)
Theorem swap_positions_memory {F}(s t:state 64 F) ev i j sp base (cap:word 64) rv:
mapped s ->frame_record ev ->active_child s ev ->has_word s(strlit "i")i ->has_word s(strlit "j")j ->
gas_cell s ev 16=panSem.Word sp ->gas_cell s ev 8=panSem.Word base ->
w2n base+32*w2n cap<=w2n ev ->w2n sp<=w2n cap ->w2n i<w2n sp ->w2n j<w2n sp ->
evaluate(function_body guestFn_stack_swap_positions,s)=(Some(panSem.Return rv),t) ->
globals t=globals s /\forall a,outside_interval(w2n base)(32*w2n cap)a ->memory t a=memory s a.
Proof.
intros M Fr Ev I J Height Ptr Gap Size Li Lj Run.
assert(Rd:forall k v,List.In k [8;16] ->gas_cell s ev k=panSem.Word v ->eval s(gas_load(strlit "ev")k)=Some(ValWord v)).
{ intros k v K Cell;apply(frame_slot_read s ev k v Ev);[apply(scalar_frame_access s ev k M Fr);destruct K as[<-|[<-|[]]];vm_compute;congruence|exact Cell]. }
destruct(returned_decl _ _ _ _ _ _ _ Run)as(v1 & u1 & A1 & B1 & ->).
change(eval s(gas_load(strlit "ev")16)=Some v1)in A1;rewrite(Rd 16 sp ltac:(cbn;auto) Height)in A1;injection A1 as <-.
set(s1:=set_var(strlit "sp")(ValWord sp)s)in B1.
destruct(returned_decl _ _ _ _ _ _ _ B1)as(v2 & u2 & A2 & B2 & ->).
change(eval s1(gas_load(strlit "ev")8)=Some v2)in A2.
assert(D:eval s1(gas_load(strlit "ev")8)=Some(ValWord base))by exact(Rd 8 base ltac:(cbn;auto) Ptr).
rewrite D in A2;injection A2 as <-;set(s2:=set_var(strlit "stk")(ValWord base)s1)in B2.
destruct(returned_decl _ _ _ _ _ _ _ B2)as(v3 & u3 & A3 & B3 & ->).
change(eval s2(swap_address(strlit "i"))=Some v3)in A3.
assert(Sa:has_word s2(strlit "stk")base)by(apply bind_same).
assert(Sh:has_word s2(strlit "sp")sp)by(apply bind_other;[discriminate|apply bind_same]).
assert(Si:has_word s2(strlit "i")i)by(unfold s2,s1;repeat apply bind_other;try discriminate;exact I).
rewrite(swap_address_value s2 _ _ _ _ Sa Sh Si Li)in A3;injection A3 as <-.
set(pa:=swap_pointer base sp i);set(pb:=swap_pointer base sp j);set(s3:=set_var(strlit "pa")(ValWord pa)s2)in B3.
destruct(returned_decl _ _ _ _ _ _ _ B3)as(v4 & u4 & A4 & B4 & ->).
change(eval s3(swap_address(strlit "j"))=Some v4)in A4.
assert(Sj:has_word s3(strlit "j")j)by(unfold s3,s2,s1;repeat apply bind_other;try discriminate;exact J).
assert(Sa3:has_word s3(strlit "stk")base)by(apply bind_other;[discriminate|exact Sa]).
assert(Sh3:has_word s3(strlit "sp")sp)by(apply bind_other;[discriminate|exact Sh]).
rewrite(swap_address_value s3 _ _ _ _ Sa3 Sh3 Sj Lj)in A4;injection A4 as <-.
set(s4:=set_var(strlit "pb")(ValWord pb)s3)in B4.
destruct(returned_decl _ _ _ _ _ _ _ B4)as(va & u5 & ReadA & B5 & ->).
pose proof(quad_setup_width _ _ _ ReadA)as WidthA.
set(s5:=set_var(strlit "a")va s4)in B5.
destruct(returned_decl _ _ _ _ _ _ _ B5)as(vb & u6 & ReadB & B6 & ->).
pose proof(quad_setup_width _ _ _ ReadB)as WidthB.
set(s6:=set_var(strlit "b")vb s5)in B6.
destruct(return_after_store _ _ _ _ _ _ B6)as(u & WriteA & After);destruct(return_after_store _ _ _ _ _ _ After)as(z & WriteB & End).
assert(A:eval s6(Var Local(strlit "pa"))=Some(ValWord pa))by(unfold s6,s5,s4,s3;cbn[eval set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
assert(VB:eval s6(Var Local(strlit "b"))=Some vb)by(unfold s6;cbn[eval set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Band:forall k:word 64,w2n k<w2n sp ->
w2n base<=w2n(swap_pointer base sp k) /\w2n(swap_pointer base sp k)+32<=w2n base+32*w2n cap).
{ intros k K;unfold swap_pointer;rewrite frame_slot_offset by(pose proof(w2n_lt ev);lia);lia. }
destruct(Band i Li)as(LoA & HiA);destruct(Band j Lj)as(LoB & HiB);fold pa in LoA,HiA;fold pb in LoB,HiB.
destruct(bounded_store_effect _ _ s6 u None pa 32 A ltac:(pose proof(w2n_lt ev);lia)
ltac:(intros v H;rewrite VB in H;injection H as <-;lia) WriteA)as(Gu & Ku).
destruct(store_keeps_bindings _ _ _ _ WriteA)as(Loc & _).
assert(B:eval u(Var Local(strlit "pb"))=Some(ValWord pb))by(cbn[eval];rewrite Loc;unfold s6,s5,s4;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
assert(VA:eval u(Var Local(strlit "a"))=Some va)by(cbn[eval];rewrite Loc;unfold s6,s5;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
destruct(bounded_store_effect _ _ u z None pb 32 B ltac:(pose proof(w2n_lt ev);lia)
ltac:(intros v H;rewrite VA in H;injection H as <-;lia) WriteB)as(Gz & Kz).
rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;destruct(_<=?_)in End;[injection End as _ <-|discriminate End].
split;[exact(eq_trans Gz Gu)|intros a Out;change(memory z a=memory s a)].
rewrite Kz,Ku;[reflexivity|unfold outside_interval in *;lia..].
Qed.
End Qz157c.

Module Qz157d.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz3 Qz5 Qz1 Qz2c8 Qz2b5 Qz17b Qz2c Qz899 Qz8b0 Qz378 Qzde Qz4a Qzd4 Qz8b1 Qz8b5 Qz1bd Qz1da Qz1a9 Qz1b3 Qz81 Qz54.
Open Scope N_scope.
Import Parameters.
Import Qz8b6 Qzd65 Qzd66 Qzddd Qz18 Qz17c ProtectedGlobal Qz17a Qz159 Qz4f Qze3.
Import Qzdde Qz3c8.
Import Qz8c Qz190 Qz4c6 Qze66 Qz4c0 Qz4b7 Qzd4 Qz4a.
Import Qze67 Qze6a Qze68 Qz173 Qz479 Qz31e Qze50 Qzdf7 Qz473 Qz2ac Qz120 Qzdb Qze1.
Import Qze6b Qze6c Qz2ee Qz2c2 Qz1a9 Qze65 Qz10 Qzc Qz477 Qz55.
Import Qze72 Qze73 Qze6f Qze71.
Local Opaque guest_table guestAst evaluate dispatcher.
Import Qzf02.
Import Qzf04 Qz4f4 Qz4f0 Qz755 Qz4f2 Qz197 Qzf05 Qz68 Qz4f6.
Import Qz4b7 Qz4bc Qzd1 Qzdd Qz4b9 Qze6f Qz51 Qz40 Qz9d.
Import asm.
Import lemmas.
Import Qzf06 Qz8ce Qz4d Qz150 Qz149 Qz3d2.
Import Qzf29 Qzf26.
Import Qze93.
Import Qz1576 Qz1577.
Definition swap_catalog_state {F}(origin s:state 64 F)ev rec:=
startup_stack s ev rec /\
(forall k,List.In k catalog_leaf_keys ->FLOOKUP(globals s)k=FLOOKUP(globals origin)k) /\
forall a,w2n a+8<=scratchStart ->memory s a=memory origin a.
Lemma swap_catalog_data {F}(origin s t:state 64 F)ev rec:
memory_globals t=memory_globals s ->swap_catalog_state origin s ev rec ->swap_catalog_state origin t ev rec.
Proof.
intros E (S & K & W);split;[exact(startup_stack_data s t ev rec E S)|split].
- intros k In;rewrite(f_equal snd E:globals t=globals s);exact(K k In).
- intros a B;rewrite(f_equal fst E:memory t=memory s);exact(W a B).
Qed.


Import Qz157c.
Lemma swap_positions_catalog_return {F}(origin s t:state 64 F)ev rec i j sp rv:
mapped s ->frame_record ev ->has_word s(strlit "i")i ->has_word s(strlit "j")j ->
gas_cell s ev 16=panSem.Word sp ->w2n i<w2n sp ->w2n j<w2n sp ->
swap_catalog_state origin s ev rec ->
evaluate(function_body guestFn_stack_swap_positions,s)=(Some(panSem.Return rv),t) ->
swap_catalog_state origin t ev rec.
Proof.
intros M Fr I J Height Li Lj ((Ev & R & Empty & St) & Keys & Words) Run.
destruct St as(base & h & cap & fp & top & Ptr & Ht & Cap & Size & Limit & Floor & Gap & Rest).
rewrite Height in Ht;injection Ht as <-.
destruct(swap_positions_memory s t ev i j sp base cap rv M Fr Ev I J Height Ptr Gap Size Li Lj Run)as(G & Keep).
assert(Fields:forall off,off<=232 ->gas_cell t ev off=gas_cell s ev off).
{ intros off Bound;apply Keep;right;rewrite frame_slot_offset by(destruct Fr as(_ & Hi & _);change(w2n ev+280<=2965299200)in Hi;change(dimword 64)with 18446744073709551616;lia);lia. }
split.
- split;[unfold active_child in *;now rewrite G|split;[now rewrite G|split;[unfold empty_word in *;now rewrite G|]]].
exists base,sp,cap,fp,top;rewrite !Fields by lia;rewrite G;auto 9.
- split;[intros k In;rewrite G;exact(Keys k In)|].
intros a A;rewrite Keep;[exact(Words a A)|left;lia].
Qed.
End Qz157d.

Module Qz157e.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz3 Qz5 Qz1 Qz2c8 Qz2b5 Qz17b Qz2c Qz899 Qz8b0 Qz378 Qzde Qz4a Qzd4 Qz8b1 Qz8b5 Qz1bd Qz1da Qz1a9 Qz1b3 Qz81 Qz54.
Open Scope N_scope.
Import Parameters.
Import Qz8b6 Qzd65 Qzd66 Qzddd Qz18 Qz17c ProtectedGlobal Qz17a Qz159 Qz4f Qze3.
Import Qzdde Qz3c8.
Import Qz8c Qz190 Qz4c6 Qze66 Qz4c0 Qz4b7 Qzd4 Qz4a.
Import Qze67 Qze6a Qze68 Qz173 Qz479 Qz31e Qze50 Qzdf7 Qz473 Qz2ac Qz120 Qzdb Qze1.
Import Qze6b Qze6c Qz2ee Qz2c2 Qz1a9 Qze65 Qz10 Qzc Qz477 Qz55.
Import Qze72 Qze73 Qze6f Qze71.
Local Opaque guest_table guestAst evaluate dispatcher.
Import Qzf02.
Import Qzf04 Qz4f4 Qz4f0 Qz755 Qz4f2 Qz197 Qzf05 Qz68 Qz4f6.
Import Qz4b7 Qz4bc Qzd1 Qzdd Qz4b9 Qze6f Qz51 Qz40 Qz9d.
Import asm.
Import lemmas.
Import Qzf06 Qz8ce Qz4d Qz150.
Import Qz491 Qz48e Qze6b Qzf07 Qz7 Qz149 Qz3d2.
Import asm.
Import lemmas.
Import Qzf09 Qzf08 Qze93.
Import Qz1576.
Section SwapInvariant.
Context {F:Type} (ev rec:word 64)(P:state 64 F->Prop).
Hypothesis data:forall s t,memory_globals t=memory_globals s ->P s ->P t.
Hypothesis stack:forall s,P s ->startup_stack s ev rec.
Hypothesis phrase:forall stmt s t fuel r,checked_effects(effect_function stack_effect fuel)stmt=true ->
mapped s ->frame_record ev ->P s ->evaluate(stmt,s)=(r,t) ->launch_flow r ->P t.
Hypothesis positions:forall s t i j sp rv,mapped s ->frame_record ev ->has_word s(strlit "i")i ->has_word s(strlit "j")j ->
gas_cell s ev 16=panSem.Word sp ->w2n i<w2n sp ->w2n j<w2n sp ->P s ->
evaluate(function_body guestFn_stack_swap_positions,s)=(Some(panSem.Return rv),t) ->P t.
Lemma swap_call_invariant (s t:state 64 F) item sp r:
mapped s ->frame_record ev ->has_word s(strlit "item")item ->gas_cell s ev 16=panSem.Word sp ->w2n item<w2n sp ->
P s ->evaluate(swap_call,s)=(r,t) ->launch_flow r ->
P t.
Proof.
intros M Fr Item Height Fits Live E Flow;unfold swap_call in E;rewrite evaluate_eqn in E;cbn[evaluate_body swap_args extra.OPT_MMAP eval]in E;rewrite Item in E;cbn[option.OPTION_BIND]in E.
assert(Fn:FLOOKUP guest_table(strlit "stack_swap_positions")=Some([(strlit "i",One);(strlit "j",One)],(function_body guestFn_stack_swap_positions,One)))by(vm_compute;reflexivity).
unfold lookup_code in E;rewrite(proj1 M),Fn in E;destruct(_ && _)%bool in E;[|injection E as <- <-;contradiction].
destruct(clock s=?0)in E;[injection E as <- <-;contradiction|];rewrite fix_clock_evaluate in E.
lazymatch type of E with context[evaluate(function_body guestFn_stack_swap_positions,?st)]=>set(en:=st)in E end.
destruct(evaluate(function_body guestFn_stack_swap_positions,en))as[[res|]u]eqn:Body;try rewrite Body in E.
2:{ injection E as <- <-;contradiction. }
destruct res as[| | | |v|tag ex|evt];try solve[injection E as <- <-;contradiction].
- destruct(negb _)in E;injection E as <- <-;[contradiction|].
apply(data u (set_locals (locals s) u) eq_refl);exact(positions en u (n2w 0) item sp _ M Fr eq_refl eq_refl Height ltac:(change(0<w2n sp);lia) Fits (data s en eq_refl Live) Body).
- injection E as <- <-;change(tag=strlit "EvmErr")in Flow;subst tag.
exfalso;exact(evm_error_free_sound (fun _=>false)(fun _ Bad=>False_rect _ ltac:(discriminate Bad)) (function_body guestFn_stack_swap_positions) eq_refl en u _ (proj1 M) Body).
Qed.
Theorem op_swap_invariant (s t:state 64 F) item r:
mapped s ->frame_record ev ->has_word s(strlit "item")item ->
P s ->evaluate(function_body guestFn_op_swap,s)=(r,t) ->finish_or_error r ->
P t.
Proof.
intros M Fr Item Live Run Flow;rewrite swap_shape,evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(push_charge(n2w 1),s))as[[err|]x]eqn:Charge in Run.
- injection Run as <- <-;exact(phrase _ s x 1 _ (push_charge_checked _) M Fr Live Charge Flow).
- pose proof(phrase _ s x 1 _ (push_charge_checked _) M Fr Live Charge Logic.I)as Lx.
pose proof(mapped_preserved _ _ _ _ Charge M)as Mx.
pose proof(stack x Lx)as(V & _ & _ & (_base & sp & _cap & _fp & _top & _ & Height & _)).
assert(It:has_word x(strlit "item")item)by(unfold has_word;rewrite(discard_call_locals _ _ _ _ Charge);exact Item).
assert(H:eval x(gas_load(strlit "ev")16)=Some(ValWord sp))by(apply(frame_slot_read x ev _ _ V);[apply(scalar_frame_access x ev _ Mx Fr);[lia|reflexivity]|exact Height]).
assert(Guard:eval x swap_guard=Some(@ValWord 64 (if w2n sp<=?w2n item then n2w 1 else n2w 0))).
{ unfold swap_guard;change(match FLOOKUP(locals x)(strlit "item") with Some(Val(panSem.Word a))=>match eval x(gas_load(strlit "ev")16)with Some(Val(panSem.Word b))=>Some(@ValWord 64 (if word_cmp NotLower a b then n2w 1 else n2w 0))|_=>None end|_=>None end=Some(@ValWord 64 (if w2n sp<=?w2n item then n2w 1 else n2w 0))).
rewrite It,H;cbn[ValWord word_cmp];rewrite word_lo_w2n;destruct(w2n item<?w2n sp)eqn:L, (w2n sp<=?w2n item)eqn:R;try reflexivity;apply N.ltb_lt in L || apply N.ltb_ge in L;apply N.leb_le in R || apply N.leb_gt in R;lia. }
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in Run;cbn[evaluate_body]in Run;rewrite Guard in Run.
destruct(w2n sp<=?w2n item)eqn:Test;cbn[ValWord]in Run.
+ change(negb(bool_decide(n2w 1=n2w 0:>word 64)))with true in Run;cbn iota in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body eval]in Run;destruct(FLOOKUP(eshapes x)(strlit "EvmErr"))in Run;[destruct(_ && _)%bool in Run|];injection Run as <- <-;first[exact Lx|exact(data x (empty_locals x) eq_refl Lx)].
+ change(negb(bool_decide(n2w 0=n2w 0:>word 64)))with false in Run;cbn iota in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
apply N.leb_gt in Test;destruct(evaluate(swap_call,x))as[[err|]u]eqn:Swap in Run.
* injection Run as <- <-;exact(swap_call_invariant x u item sp _ Mx Fr It Height Test Lx Swap Flow).
* pose proof(swap_call_invariant x u item sp _ Mx Fr It Height Test Lx Swap Logic.I)as Lu.
exact(phrase swap_end u t 1 r eq_refl (mapped_preserved _ _ _ _ Swap Mx) Fr Lu Run ltac:(destruct r as[[| | | |v|tag ex|evt]|];exact Flow || contradiction)).
Qed.
Theorem swap_dispatch_invariant b (s t:state 64 F) r:
144<=b<=159 ->has_word s(strlit "op")(n2w b) ->mapped s ->frame_record ev ->
P s ->evaluate(dispatcher,s)=(r,t) ->finish_or_error r ->
P t.
Proof.
intros Range O M Fr Live Run Good;pose proof(swap_byte_route b Range)as L.
unfold Qzf09.routed_leaf in L;destruct(dispatch_route _ _)as[[cost [leaf|]]|]eqn:R;try discriminate L;injection L as ->.
destruct(dispatch_route_sound _ _ _ R s O)as(_ & Path & _);rewrite Path in Run.
set(en:=set_locals(swap_locals(n2w(b-143)))(dec_clock s)).
assert(A:has_word en(strlit "item")(n2w(b-143)))by(unfold has_word,en,swap_locals;cbn[locals set_locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Exit:exists result u,evaluate(function_body guestFn_op_swap,en)=(result,u) /\finish_or_error result /\memory_globals t=memory_globals u).
{ destruct r as[[| | | |v|tag ex|evt]|];try contradiction.
- destruct(swap_leaf_returns b s t v Range (proj1 M) O Run)as(value & u & Body & End);exists(Some(panSem.Return value)),u;auto.
- change(tag=strlit "EvmErr")in Good;subst tag;destruct(swap_leaf_exception b s t ex Range (proj1 M) O Run)as(u & Body & End);exists(Some(Exception(strlit "EvmErr")ex)),u;exact(conj Body(conj eq_refl End)). }
destruct Exit as(result & u & Body & G & End).
pose proof(op_swap_invariant en u _ result M Fr A (data s en eq_refl Live) Body G)as Lu.
exact(data u t End Lu).
Qed.
End SwapInvariant.
End Qz157e.

Module Qz157f.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz3 Qz5 Qz1 Qz2c8 Qz2b5 Qz17b Qz2c Qz899 Qz8b0 Qz378 Qzde Qz4a Qzd4 Qz8b1 Qz8b5 Qz1bd Qz1da Qz1a9 Qz1b3 Qz81 Qz54.
Open Scope N_scope.
Import Parameters.
Import Qz8b6 Qzd65 Qzd66 Qzddd Qz18 Qz17c ProtectedGlobal Qz17a Qz159 Qz4f Qze3.
Import Qzdde Qz3c8.
Import Qz8c Qz190 Qz4c6 Qze66 Qz4c0 Qz4b7 Qzd4 Qz4a.
Import Qze67 Qze6a Qze68 Qz173 Qz479 Qz31e Qze50 Qzdf7 Qz473 Qz2ac Qz120 Qzdb Qze1.
Import Qze6b Qze6c Qz2ee Qz2c2 Qz1a9 Qze65 Qz10 Qzc Qz477 Qz55.
Import Qze72 Qze73 Qze6f Qze71.
Local Opaque guest_table guestAst evaluate dispatcher.
Import Qzf02.
Import Qzf04 Qz4f4 Qz4f0 Qz755 Qz4f2 Qz197 Qzf05 Qz68 Qz4f6.
Import Qz4b7 Qz4bc Qzd1 Qzdd Qz4b9 Qze6f Qz51 Qz40 Qz9d.
Import asm.
Import lemmas.
Import Qzf06 Qz8ce Qz4d Qz150.
Import Qz491 Qz48e Qze6b Qzf07 Qz7 Qz149 Qz3d2.
Import asm.
Import lemmas.
Import Qzf09 Qzf08 Qze93.
Import Qz1577 Qz157d Qz1576.
Lemma swap_catalog_phrase {F}(origin:state 64 F)stmt (s t:state 64 F)ev rec fuel r:
checked_effects(effect_function stack_effect fuel)stmt=true ->mapped s ->frame_record ev ->
swap_catalog_state origin s ev rec ->evaluate(stmt,s)=(r,t) ->launch_flow r ->
swap_catalog_state origin t ev rec.
Proof.
intros Static M Fr (St & K & W) Run Flow.
destruct(stack_phrase_catalog_footprint stmt s t ev rec fuel r Static M Fr St Run Flow)as(St' & K' & W').
exact(conj St'(conj(fun k H=>eq_trans(K' k H)(K k H))(fun a H=>eq_trans(W' a H)(W a H)))).
Qed.
Import Qz157e.




Theorem swap_dispatch_catalog {F} b (origin s t:state 64 F)ev rec r:
144<=b<=159 ->has_word s(strlit "op")(n2w b) ->mapped s ->frame_record ev ->
swap_catalog_state origin s ev rec ->evaluate(dispatcher,s)=(r,t) ->finish_or_error r ->
swap_catalog_state origin t ev rec.
Proof. exact(swap_dispatch_invariant ev rec (fun x=>swap_catalog_state origin x ev rec)
(fun x y=>swap_catalog_data origin x y ev rec)(fun _ H=>proj1 H)
(fun stmt x y=>swap_catalog_phrase origin stmt x y ev rec)
(fun x y=>swap_positions_catalog_return origin x y ev rec) b s t r). Qed.
End Qz157f.
