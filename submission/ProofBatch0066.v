From Candidate Require Import ProofBatch0064 ProofBatch0063 ProofBatch0059 ProofBatch0014 ProofBatch0058 ProofBatch0000 ProofBatch0015 ProofBatch0004 ProofBatch0013 ProofBatch0024 ProofBatch0042 ProofBatch0035 ProofBatch0034 ProofBatch0018 ProofBatch0044 ProofBatch0065 ProofBatch0026 ProofBatch0045 ProofBatch0001 ProofBatch0005 ProofBatch0043 ProofBatch0023 ProofBatch0056 ProofBatch0012 ProofBatch0022 ProofBatch0055 ProofBatch0047 ProofBatch0054 ProofBatch0033 ProofBatch0027 ProofBatch0046 ProofBatch0039 ProofBatch0041 ProofBatch0030 ProofBatch0007 ProofBatch0006 ProofBatch0049 ProofBatch0009 ProofBatch0040 ProofBatch0038 ProofBatch0050 ProofBatch0031 ProofBatch0029 ProofBatch0037 ProofBatch0028 ProofBatch0008 ProofBatch0025 ProofBatch0003 ProofBatch0019 ProofBatch0021 ProofBatch0032 ProofBatch0016 ProofBatch0053 ProofBatch0051 ProofBatch0061 ProofBatch0060 ProofBatch0052 ProofBatch0036 ProofBatch0011 ProofBatch0057 ProofBatch0020 ProofBatch0010 ProofBatch0062 ProofBatch0048.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.compiler.encoders.asm Require asm.
From Galette.cakeml.pancake Require panLang.
From Galette.cakeml.pancake.semantics Require panSem panProps.
From InitE.Guest Require Ast GasLimit.
From InitE.InitE Require Parameters SourceSemantics Challenge NatE SubmissionModel Observations.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.HOL.src.list.src.list Require extra.
From Galette.HOL.src.coretypes Require option.
From Galette.HOL.src.list.src Require list.
From Galette.cakeml.semantics.ffi Require ffi.
From InitE.Baseline Require Submission.

Module Qz1380.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.

Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qz12aa Qz12ac Qz1266 Qz1283 Qz1282 Qz125c Qz1029 Qz102a Qz1d0 Qzfc9 Qzb Qz1e Qz15 Qzf Qzd Qz1dd Qz1e3 Qz1260 Qz9b Qz125f Qz1262 Qz1a0 Qz30f Qz79e Qz463 Qz464 Qz45c Qz248.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Local Abbreviation replay:=(function_body guestFn_compute_state_root).
Local Definition loc x:=Var Local(strlit x):exp 64.
Local Definition dst8:=Op asm.Add[loc "vbuf";Const(n2w 8)].
Local Definition dst40:=Op asm.Add[loc "vbuf";Const(n2w 8);Const(n2w 32)].
Local Definition scalar_args:=[loc "v";dst8].
Local Definition string_args:=[dst40;dst8;loc "n"].
Local Definition copy_args:=[loc "enc";Op asm.Add[loc "vbuf";Const(n2w 40)];loc "w"].
Definition storage_insert_site:prog 64:=Call(Some(None,None))(strlit "mpt_set")
[loc "mpt";RField 1(loc "e");Const(n2w 32);loc "enc";loc "w"].
Local Definition copy_site:=Call(Some(None,None))(strlit "memcpy")copy_args.
Local Definition alloc_site:=DecCall(strlit "enc")One(strlit "alloc")[Const(n2w 40)](Seq copy_site storage_insert_site).
Local Definition string_site:=DecCall(strlit "w")One(strlit "rlp_encode_bytes")string_args alloc_site.
Local Definition scalar_site:=DecCall(strlit "n")One(strlit "u256_to_be_min")scalar_args string_site.
Local Definition scalar_mark(p:prog 64):=match p with DecCall _ _ f _ _=>bool_decide(f=strlit "u256_to_be_min")|_=>false end.
Local Definition insert_mark(p:prog 64):=match p with
|Call _ f [Var Local key;_;_;Var Local buf;_]=>bool_decide(f=strlit "mpt_set") &&bool_decide(key=strlit "mpt") &&bool_decide(buf=strlit "enc")
|_=>false end.
Local Example insert_in_scalar:inside_mark scalar_mark insert_mark replay=true /\
List.filter scalar_mark(subs replay)=[scalar_site].
Proof. vm_compute;split;reflexivity. Qed.

Local Lemma matched_binding {F} root(en s caller:state 64 F) key sh f args tail:
lreach root en(DecCall key sh f args tail)s ->lreach(DecCall key sh f args tail)s storage_insert_site caller ->
exists a ls rt val t,Qz1d0.entry_call s f args a ls rt /\
evaluate(a,set_locals ls(dec_clock s))=(Some(panSem.Return val),t) /\
let bound:=set_var key val(set_locals(locals s)t)in lreach root en tail bound /\lreach tail bound storage_insert_site caller.
Proof.
intros At Route;destruct(lreach_first _ _ _ _ Route)as[(Bad & _)|(q & u & Edge & Next)];[discriminate Bad|].
pose proof(lrs _ _ _ _ _ _ At Edge)as Bound;inversion Edge;subst;do 5 eexists;split;[eassumption|split;[eassumption|split;eassumption]].
Qed.

Local Example alloc40_checked:
forallb(excluded_entry (fun p=>match p with DecCall _ _ f _ _=>bool_decide(f=strlit "alloc")|_=>false end)writer_family)(functions guestAst)=true /\
forallb(excluded_entry (fun p=>match p with DecCall _ _ f _ _=>bool_decide(f=strlit "alloc")|_=>false end)init_only)(functions guestAst)=true.
Proof. vm_compute;split;reflexivity. Qed.

Import Qz127e Qz8b4.
Import Qz137e Qz137f Qz12ad.
Theorem storage_insert_prefix_older_words {F}(start en s caller:state 64 F):
mapped start ->base_addr start=n2w sourceBase ->reached Qz15.entry_call start replay en ->
lreach replay en scalar_site s ->lreach scalar_site s storage_insert_site caller ->
forall h hp out root sec live kinds (buf:word 64) region,
has_word s(strlit "mpt")h ->has_word s(strlit "vbuf")buf ->w2n buf+96<dimword 64 ->
witness_path_graph_at s h hp out root sec live kinds ->witness_paths s(w2n hp)region live kinds ->
replay_buffer_away s h hp root sec live kinds(replay_buffer_words(w2n buf)96) ->
forall w,w2n w+8<=w2n buf ->w2n w+8<=w2n hp ->memory caller w=memory s w.
Proof.
intros Map Base Visit At Route;intros h hp out root sec live kinds buf region Mpt Buf Cap Graph Zone Away.
destruct(matched_binding _ _ _ _ _ _ _ _ _ At Route)as(a & als & art & val & t & Scalar & Run & Bound & Next).
destruct(matched_binding _ _ _ _ _ _ _ _ _ Bound Next)as(b & bls & brt & rv & z & Rlp & Enc & BufAt & Tail).
destruct(matched_binding _ _ _ _ _ _ _ _ _ BufAt Tail)as(c & cls & crt & ptr & u & Alloc & Returns & Pair & ToSet).
destruct(lreach_seq _ _ _ _ _ ToSet)as[(Bad & _)|[Wrong|(v & Copied & Final)]];[discriminate Bad| |].
{ pose proof(lreach_plain _ _ _ _ _ _ Wrong)as Bad;discriminate Bad. }
destruct(call_none _ _ _ _ Copied)as(cb & cs & ct & cv & last & Copy & CopyRun & ->).
destruct(lreach_plain2 _ _ _ _ _ _ Final)as(_ & ->).
pose proof(path_code _ _ (proj1 Map) _ _ Visit)as Code.
pose proof(storage_encoding_older_words en s t z scalar_site scalar_args a als art val string_site string_args b bls brt rv h hp out root sec live kinds buf region
Code At (conj eq_refl eq_refl) Buf Cap Graph Zone Away Scalar Run Bound (conj eq_refl eq_refl) Rlp Enc)as Older.
destruct(returned_storage_encoding_region en s t z scalar_site scalar_args a als art val string_site string_args b bls brt rv h hp out root sec live kinds buf region
Code At (conj eq_refl eq_refl) Buf Cap Graph Zone Away Scalar Run Bound (conj eq_refl eq_refl) Rlp Enc)as(n & Size & R & New & More & Safe).
set(st:=set_var(strlit "w")rv(set_locals(locals(set_var(strlit "n")val(set_locals(locals s)t)))z))in *.
pose proof(reached_trans _ _ _ _ _ _ Visit(lreach_reached _ _ _ _ BufAt))as Actual.
destruct alloc40_checked as(W & I).
destruct(source_selected_heap _ W I eq_refl eq_refl eq_refl start st alloc_site Map Base eq_refl Actual)
as(real & Ptr & _ & Limit & Align).
pose proof(proj1 New)as Heap;change(heap_ptr_at st hp)in Heap;unfold heap_ptr_at in Heap;rewrite Heap in Ptr;injection Ptr as <-.
assert(Len:has_word st(strlit "w")(n2w n))by(unfold st,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE,R;reflexivity).
pose proof(allocated_storage_older_words st u last h hp out root sec live kinds c cls crt ptr copy_args cb cs ct cv n region
(path_code _ _ (proj1 Map) _ _ Actual)Limit Align Size Len New More Alloc Returns eq_refl eq_refl Copy CopyRun)as CopyFrame.
intros w Bbuf Bhp;change(memory last w=memory s w);rewrite(CopyFrame w Bhp);exact(Older w Bbuf).
Qed.
End Qz1380.

Module Qz1381.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Parameters.
Import Qz12a2 Qz1260 Qz127e Qz129f Qz1265 Qz125f Qz1d0 Qz1dd Qz15 Qz1e Qz30f Qz89b Qz351 Qzb Qzf Qzd Qz8b4.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Local Example setter_decl:FLOOKUP guest_table(strlit "mpt_set")=Some(
[(strlit "m",One);(strlit "key",One);(strlit "klen",One);(strlit "vptr",One);(strlit "vlen",One)],(setter_body,One)).
Proof. vm_compute;reflexivity. Qed.

Import alignment.
Import Qz1358 Qz91e Qz1a0.
Theorem returning_positive_setter_call_words {F}(start caller last:state 64 F) kind m address bytes buf len body ls rt ret
h hp out root sec live kinds vp vn end_:
let args:=[Var Local m;address;panLang.Const bytes;Var Local buf;Var Local len] in
(bytes=n2w 20 \/bytes=n2w 32) ->mapped start ->base_addr start=n2w sourceBase ->reached Qz15.entry_call start(Call kind(strlit "mpt_set")args)caller ->
Qz1d0.entry_call caller(strlit "mpt_set")args body ls rt ->
evaluate(body,set_locals ls(dec_clock caller))=(Some(panSem.Return ret),last) ->
has_word caller m h ->has_word caller buf vp ->has_word caller len vn ->
vp<>n2w 0 ->vn<>n2w 0 ->setter_value hp h kinds live vp vn ->
witness_path_graph_at caller h hp out root sec live kinds ->w2n h<end_ ->end_<=w2n hp ->
witness_paths caller(w2n hp)(OutsideInterval (key_workspace_end out) (w2n h)end_)live kinds ->
exists next,heap_ptr_at last next /\aligned 3 next /\w2n hp+40<=w2n next /\
forall w,key_workspace_end out<=w2n w ->w2n w+8<=w2n hp ->w<>h ->~live_node_cell live kinds w ->memory last w=memory caller w.
Proof.
intros args Width M B At Enter Run H P L Pnz Lnz Value Graph Gap Fit Paths.
pose proof(path_code _ _ (proj1 M) _ _ At)as C.
destruct(checked_scalar_call_argument caller _ args body ls rt _ _ _ 0%nat _ _ C Enter setter_decl eq_refl eq_refl)
as(handle & -> & Handle & Hm).
destruct(checked_scalar_call_argument caller _ args _ ls rt _ _ _ 3%nat _ _ C Enter setter_decl eq_refl eq_refl)
as(ptr & _ & Pointer & Vp).
destruct(checked_scalar_call_argument caller _ args _ ls rt _ _ _ 4%nat _ _ C Enter setter_decl eq_refl eq_refl)
as(size & _ & Size & Vn).
change(FLOOKUP(locals caller)m=Some(ValWord handle))in Handle;rewrite H in Handle;injection Handle as <-.
change(FLOOKUP(locals caller)buf=Some(ValWord ptr))in Pointer;rewrite P in Pointer;injection Pointer as <-.
change(FLOOKUP(locals caller)len=Some(ValWord size))in Size;rewrite L in Size;injection Size as <-.
destruct(checked_scalar_call_argument caller _ args _ ls rt _ _ _ 2%nat _ _ C Enter setter_decl eq_refl eq_refl)as(k & _ & Key & Klen).
injection Key as <-.
refine(positive_replay_setter_words start (set_locals ls(dec_clock caller))last h hp out root sec live kinds vp vn end_ ret bytes Width
M B _ Hm Vp Vn Pnz Lnz Value Graph Gap Fit Paths Klen Run).
exact(reached_child _ _ _ _ _ _ At(called_run kind _ args caller _ ls rt Enter)).
Qed.
End Qz1381.

Module Qz1382.
Import Base Classical.
Import words.
Import lemmas.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Parameters.
Import Qz12ad Qz12a3 Qz12ae Qz1260 Qz1261 Qz125f Qz127e Qz1053 Qz8b4 Qz1262 Qz1266 Qz9b Qzb Qz1d0 Qz1dd Qz1029 Qz1e Qz15 Qz1e3 Qz30f Qzf Qzd.
Open Scope N_scope.
Local Abbreviation replay:=(function_body guestFn_compute_state_root).

Import Qz12a4 Qz1283 Qz125c.
Import Qz1380 Qz1381 Qz91e.
Theorem returned_storage_preserves_older {F}(start en s caller last:state 64 F) body ls rt ret:
mapped start ->base_addr start=n2w sourceBase ->reached Qz15.entry_call start replay en ->
lreach replay en ProofBatch0064.Qz12ad.scalar_site s ->lreach ProofBatch0064.Qz12ad.scalar_site s storage_insert_site caller ->lreach replay en storage_insert_site caller ->
Qz1d0.entry_call caller(strlit "mpt_set")
[Var Local(strlit "mpt");RField 1(Var Local(strlit "e"));Const(n2w 32);Var Local(strlit "enc");Var Local(strlit "w")]body ls rt ->
evaluate(body,set_locals ls(dec_clock caller))=(Some(panSem.Return ret),last) ->
forall h hp out root sec live kinds (buf:word 64)low,let end_:=w2n buf+96 in
let region:=OutsideInterval low (w2n h)end_ in
key_workspace_end out<=low ->low<=w2n hp ->(forall n,live n ->low<=w2n n) ->has_word s(strlit "mpt")h ->has_word s(strlit "vbuf")buf ->end_<dimword 64 ->
w2n h+16<=w2n buf ->end_<=w2n hp ->
witness_path_graph_at s h hp out root sec live kinds ->witness_paths s(w2n hp)region live kinds ->
replay_buffer_away s h hp root sec live kinds(replay_buffer_words(w2n buf)96) ->
forall w,key_workspace_end out<=w2n w ->w2n w+8<=low ->low<=w2n h ->memory last w=memory s w.
Proof.
intros M B Outer Scalar Route At Enter Run h hp out root sec live kinds buf low end_ region Bound Below Nodes H Buf Cap Room Fit Graph Paths Away.
destruct(storage_insert_from_scalar start en s caller M B Outer Scalar Route h hp out root sec live kinds buf region H Buf Cap Graph Paths Away)
as(bytes & Width & Ptr & Len & Handle & New & Zone & Payload).
set(top:=heap_next hp(n2w 40))in *.
destruct(positive_setter_extent top h kinds live hp bytes ltac:(change(dimword 64)with 18446744073709551616;lia)Payload)
as(Pnz & Lnz & Ext).
pose proof(reached_trans _ _ _ _ _ _ Outer(lreach_reached _ _ _ _ At))as Site.
assert(Weaker:witness_paths caller(w2n top)(OutsideInterval(key_workspace_end out)(w2n h)end_)live kinds).
{ split;[exact(proj1 Zone)|];intros n In K k l Key PathLen a Cell;destruct(proj2 Zone n In K k l Key PathLen a Cell)as(Floor & Outside);split;[lia|exact Outside]. }
destruct(returning_positive_setter_call_words start caller last (Some(None,None))(strlit "mpt")
(RField 1(Var Local(strlit "e")))(n2w 32)(strlit "enc")(strlit "w")body ls rt ret
h top out root sec live kinds hp (n2w bytes)end_ (or_intror eq_refl) M B Site Enter Run Handle Ptr Len Pnz Lnz Payload New
ltac:(unfold end_;lia)ltac:(lia)Weaker)as(next & Heap & Al & Grow & Words).
intros w Base Old Hlow;rewrite(Words w Base ltac:(lia)).
- apply(storage_insert_prefix_older_words start en s caller M B Outer Scalar Route h hp out root sec live kinds buf region H Buf Cap Graph Paths Away);lia.
- intros ->;lia.
- intros(n & In & Offset);specialize(Nodes n In);lia.
Qed.
End Qz1382.

Module Qz1383.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qz12af Qz12ad Qz1d0 Qz1dd Qz1029 Qz1e Qz15 Qz1e3 Qz30f Qzf Qzd Qz1260 Qz1261 Qz127e Qz8b4 Qz1262 Qz1266 Qzb Qz8a Qz22 Qzfc9 Qza0.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Local Abbreviation replay:=(function_body guestFn_compute_state_root).
Local Abbreviation scalar:=ProofBatch0064.Qz12ad.scalar_site.
Import Qz12a5.
Import Qz1382 Qz12b0.
Theorem normal_storage_insertion_words {F}(start en s t:state 64 F)h out sec buf low:
key_workspace_end out<=low ->low<=w2n h ->
mapped start ->base_addr start=n2w sourceBase ->reached Qz15.entry_call start replay en ->
lreach replay en scalar s ->has_word s(strlit "mpt")h ->has_word s(strlit "vbuf")buf ->
w2n buf+96<dimword 64 ->w2n h+16<=w2n buf ->
storage_graph_above s h out sec buf low ->evaluate(scalar,s)=(None,t) ->forall w,key_workspace_end out<=w2n w ->w2n w+8<=low ->memory t w=memory s w.
Proof.
intros Bound Start M B Outer At H Buf Cap Room(hp & root & live & kinds & Fit & Graph & Nodes & Paths & Away)Run.
destruct(normal_lexical_binding _ _ _ _ _ _ _ Run)as(u & a & E1 & R1 & ->).
destruct(normal_lexical_binding _ _ _ _ _ _ _ R1)as(v & b & E2 & R2 & ->).
destruct(normal_lexical_binding _ _ _ _ _ _ _ R2)as(w & c & E3 & R3 & ->).
destruct(seq_done _ _ _ _ R3)as(caller & Copy & Setter).
destruct(call_none _ _ _ _ Setter)as(body & ls & rt & ret & last & Enter & Exec & ->).
pose proof(l_seqr _ storage_insert_site _ _ Copy)as E4.
assert(Route:lreach scalar s storage_insert_site caller)by(eapply lrs;[eapply lrs;[eapply lrs;[eapply lrs;[apply lr0|exact E1]|exact E2]|exact E3]|exact E4]).
assert(Site:lreach replay en storage_insert_site caller)by(eapply lrs;[eapply lrs;[eapply lrs;[eapply lrs;[exact At|exact E1]|exact E2]|exact E3]|exact E4]).
intros addr Lo Hi;exact(returned_storage_preserves_older start en s caller last body ls rt ret M B Outer At Route Site Enter Exec
h hp out root sec live kinds buf low Bound ltac:(lia) Nodes H Buf Cap Room Fit Graph Paths Away addr Lo Hi Start).
Qed.
End Qz1383.

Module Qz1384.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Parameters.
Import Qz12b0 Qz12ad Qz12b2 Qz12a5 Qz12c6 Qz12c5 Qz12c3 Qz8e2 Qz8d6 Qz1260 Qz125f Qz12cc Qz127e Qz8b4 Qz1262 Qz1266 Qz7ad Qz7ca Qz1d0 Qz1dd Qz1029 Qz1e Qz15 Qz1e3 Qz30f Qzf Qzd Qz1038 Qz953 Qzb Qz125c Qz9b.
Import Qz12d1 Qz12ae Qz87e Qzfc9 Qz344 Qz12b1.
Open Scope N_scope.
Import Qz137a Qz2ef Qza0.
Local Abbreviation replay:=(function_body guestFn_compute_state_root).
Import Qz1383 Qz91e.
Theorem storage_pass_keeps_words {F}(start en s t:state 64 F)h out buf low (word_at:word 64):
key_workspace_end out<=w2n word_at ->w2n word_at+8<=low ->
mapped start ->base_addr start=n2w sourceBase ->checked_live_saved_pairs start ->reached Qz15.entry_call start replay en ->
lreach replay en storage_pass_loop s ->has_word s(strlit "mpt")h ->has_word s(strlit "vbuf")buf ->
key_workspace_end out<=low ->low<=w2n h ->w2n buf+96<dimword 64 ->w2n h+16<=w2n buf ->
storage_graph_above s h out(n2w 1)buf low ->evaluate(storage_pass_loop,s)=(None,t) ->memory t word_at=memory s word_at.
Proof.
intros Lo Hi M B Sites Outer Visit H Buf Bound Base Cap Room Own Run.
assert(Initial:storage_graph_above s h out(n2w 1)buf low /\memory s word_at=memory s word_at)by auto.
refine(proj2 (storage_pass_return en s t (fun st=>storage_graph_above st h out(n2w 1)buf low /\memory st word_at=memory s word_at)(path_mapped _ _ _ _ M Outer) Visit _ _ _ Initial Run)).
- intros a b E;change((storage_graph_above(state_frame a)h out(n2w 1)buf low /\memory(state_frame a)word_at=memory s word_at) -> (storage_graph_above(state_frame b)h out(n2w 1)buf low /\memory(state_frame b)word_at=memory s word_at));now rewrite E.
- intros st z At (Graph & Same) Ev.
pose proof(ProofBatch0064.Qz12b1.lreach_compose _ _ _ _ _ _ Visit At)as Site.
assert(Handle:has_word st(strlit "mpt")h)by(unfold has_word;rewrite(lreach_lkeep _ _ _ _ _ (proj1(proj2 ProofBatch0064.Qz12b1.pass_checked))At);exact H).
assert(Buffer:has_word st(strlit "vbuf")buf)by(unfold has_word;rewrite(lreach_lkeep _ _ _ _ _ (proj1(proj2(proj2 ProofBatch0064.Qz12b1.pass_checked)))At);exact Buf).
split;[exact(normal_storage_insertion_above start en st z h out(n2w 1)buf low Bound Base M B Outer Site Handle Buffer Cap Room Graph Ev)|].
rewrite(normal_storage_insertion_words start en st z h out(n2w 1)buf low Bound Base M B Outer Site Handle Buffer Cap Room Graph Ev word_at Lo Hi);exact Same.
- intros caller z At((hp & root & live & kinds & Fit & Graph & Nodes & Paths & Away) & Same) Ev.
destruct(call_none _ _ _ _ Ev)as(body & ls & rt & ret & last & Enter & Exec & ->).
assert(Reached:reached Qz15.entry_call start storage_delete_site caller).
{ eapply reached_trans;[exact Outer|]. eapply reached_trans;apply lreach_reached;[exact Visit|exact At]. }
assert(Handle:has_word caller(strlit "mpt")h).
{ unfold has_word;rewrite(lreach_lkeep _ _ _ _ _ (proj1(proj2 ProofBatch0064.Qz12b1.pass_checked))At);exact H. }
destruct(returning_zero_setter_call_words start caller last (Some(None,None))(strlit "mpt")(RField 1(Var Local(strlit "e")))(panLang.Const(n2w 32))
body ls rt ret h hp out root(n2w 1)live kinds(w2n buf+96)
low Bound ltac:(lia) M B Sites Reached Enter Exec Handle Graph ltac:(lia) Fit Paths)
as(next & r & more & ks & End & Safe & Grow & Words).
split;[|change(memory last word_at=memory s word_at);rewrite(Words word_at Lo ltac:(lia));[exact Same|intros ->;lia|intros(n & In & Offset);specialize(Nodes n In);lia]].
pose proof(updated_storage_buffer_away caller last h hp hp next root(n2w 1)live kinds more ks r(w2n buf)96
low Away Room Fit Grow Safe)as Clear.
exists next,r,more,ks;split;[pose proof(proj1 Grow);lia|split;[exact End|split;[|exact(conj Safe Clear)]]].
intros n In;destruct(proj2(proj2 Grow)n In);[auto|lia].
Qed.
End Qz1384.

Module Qz1385.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.

Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qz12a5 Qz12b0 Qz12ad Qz1d0 Qz1dd Qz1029 Qz1e Qz15 Qz1e3 Qz30f Qzf Qzd Qz1038 Qzb1 Qz953 Qza0 Qz124f Qz8e Qz344 Qz1248 Qz343 Qz125c Qz102a Qzb.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Local Abbreviation replay:=(function_body guestFn_compute_state_root).
Local Abbreviation scalar:=ProofBatch0064.Qz12ad.scalar_site.
Import Qz12b1.
Theorem storage_pass_mutation_at {F}(en s t:state 64 F) p(P:state 64 F->Prop):
mapped en ->lreach replay en storage_pass_loop s ->(forall a b,state_frame b=state_frame a ->P a ->P b) ->
normal_region_phrase storage_pass_loop s P scalar ->
normal_region_phrase storage_pass_loop s P storage_delete_site ->P s ->lreach storage_pass_loop s p t ->ProofBatch0064.Qz12b1.mutation_mark p=true ->P t.
Proof.
intros M Visit Same Insert Delete Initial At Mut.
assert(Atom:forall q,ProofBatch0064.Qz12b1.storage_leaf q=true ->normal_region_phrase storage_pass_loop s P q).
{ intros q Leaf st u Reach Own Step;destruct(ProofBatch0064.Qz12b1.mutation_mark q)eqn:Mark.
2:{ destruct q;cbn[ProofBatch0064.Qz12b1.storage_leaf]in Leaf;try solve[rewrite Mark in Leaf;discriminate];try discriminate.
- rewrite evaluate_eqn in Step;injection Step as <-;exact Own.
- destruct v;try discriminate;destruct(assignment_state _ _ _ _ Step)as(x & _ & ->);apply(Same st _);[reflexivity|exact Own]. }
assert(Hit:List.In q(List.filter ProofBatch0064.Qz12b1.mutation_mark(subs storage_pass_loop)))by(apply filter_In;split;[exact(lreach_sub _ _ _ _ Reach)|exact Mark]).
rewrite(proj2(proj2(proj2 ProofBatch0064.Qz12b1.pass_checked)))in Hit;destruct Hit as[<-|[<-|[]]];[exact(Insert _ _ Reach Own Step)|exact(Delete _ _ Reach Own Step)]. }
assert(Bind:forall key sh f args tail (st u:state 64 F),replay_readers f=true ->lreach storage_pass_loop s(DecCall key sh f args tail)st ->
lchild(DecCall key sh f args tail)st tail u ->P st ->P u).
{ intros key sh f args tail st u Reader Reach Edge Own;inversion Edge;subst.
match goal with Enter:Qz1d0.entry_call _ _ _ _ _ _ |- _=>destruct Enter as(vs & _ & Lookup & _)end.
pose proof(lreach_code _ _ _ _ (lreach_code _ _ _ _ (proj1 M)Visit)Reach)as C.
rewrite C in Lookup.
match goal with R:evaluate(?p,set_locals ?ls(dec_clock st))=(Some(panSem.Return _),?z) |- _ =>
pose proof(ProofBatch0063.Qz124f.replay_readers_sound f Reader vs p ls _ Lookup (set_locals ls(dec_clock st)) z _ C R)as Eq end.
apply(Same st _);[exact Eq|exact Own]. }

destruct(normal_region_at_site storage_pass_loop s P ProofBatch0064.Qz12b1.storage_leaf replay_readers Same Atom Bind p t (proj1 ProofBatch0064.Qz12b1.pass_checked)Initial At)as[(_ & Done)|(q & u & Leaf & Reach & Own & Tail)];[exact Done|].
destruct(lreach_first _ _ _ _ Tail)as[(_ & ->)|(next & v & Edge & Route)];[exact Own|].
destruct(ProofBatch0064.Qz12b1.mutation_mark q)eqn:Mark.
- assert(Hit:List.In q(List.filter ProofBatch0064.Qz12b1.mutation_mark(subs storage_pass_loop)))by(apply filter_In;split;[exact(lreach_sub _ _ _ _ Reach)|exact Mark]).
rewrite(proj2(proj2(proj2 ProofBatch0064.Qz12b1.pass_checked)))in Hit;destruct Hit as[<-|[<-|[]]];inversion Edge;subst.
assert(Seen:List.In p(List.filter ProofBatch0064.Qz12b1.mutation_mark(subs ProofBatch0064.Qz12ad.string_site)))by(apply filter_In;split;[exact(lreach_sub _ _ _ _ Route)|exact Mut]).
rewrite ProofBatch0064.Qz12b1.scalar_continuation_clear in Seen;contradiction.
- destruct q;cbn[ProofBatch0064.Qz12b1.storage_leaf]in Leaf;try solve[rewrite Mark in Leaf;discriminate];try discriminate;inversion Edge.
Qed.
End Qz1385.

Module Qz1386.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Parameters.
Import Qz12b0 Qz12ad Qz12b2 Qz12a5 Qz12c6 Qz12c5 Qz12c3 Qz8e2 Qz8d6 Qz1260 Qz125f Qz12cc Qz127e Qz8b4 Qz1262 Qz1266 Qz7ad Qz7ca Qz1d0 Qz1dd Qz1029 Qz1e Qz15 Qz1e3 Qz30f Qzf Qzd Qz1038 Qz953 Qzb Qz125c Qz9b.
Import Qz12d1 Qz12ae Qz87e Qzfc9 Qz344 Qz12b1.
Open Scope N_scope.
Import Qz137a Qz2ef Qza0.
Local Abbreviation replay:=(function_body guestFn_compute_state_root).
Import Qz1383 Qz91e.
Import Qz1385.
Theorem storage_mutation_graph_and_words {F}(start en s t:state 64 F)h out buf low p:
mapped start ->base_addr start=n2w sourceBase ->checked_live_saved_pairs start ->reached Qz15.entry_call start replay en ->
lreach replay en storage_pass_loop s ->has_word s(strlit "mpt")h ->has_word s(strlit "vbuf")buf ->
key_workspace_end out<=low ->low<=w2n h ->w2n buf+96<dimword 64 ->w2n h+16<=w2n buf ->
storage_graph_above s h out(n2w 1)buf low ->lreach storage_pass_loop s p t ->ProofBatch0064.Qz12b1.mutation_mark p=true ->storage_graph_above t h out(n2w 1)buf low /\forall word_at,key_workspace_end out<=w2n word_at ->w2n word_at+8<=low ->memory t word_at=memory s word_at.
Proof.
intros M B Sites Outer Visit H Buf Bound Base Cap Room Own Path Mark.
assert(Initial:storage_graph_above s h out(n2w 1)buf low /\forall word_at,key_workspace_end out<=w2n word_at ->w2n word_at+8<=low ->memory s word_at=memory s word_at)by auto.
refine(storage_pass_mutation_at en s t p (fun st=>storage_graph_above st h out(n2w 1)buf low /\forall word_at,key_workspace_end out<=w2n word_at ->w2n word_at+8<=low ->memory st word_at=memory s word_at)(path_mapped _ _ _ _ M Outer) Visit _ _ _ Initial Path Mark).
- intros a b E;change((storage_graph_above(state_frame a)h out(n2w 1)buf low /\forall word_at,key_workspace_end out<=w2n word_at ->w2n word_at+8<=low ->memory(state_frame a)word_at=memory s word_at) -> (storage_graph_above(state_frame b)h out(n2w 1)buf low /\forall word_at,key_workspace_end out<=w2n word_at ->w2n word_at+8<=low ->memory(state_frame b)word_at=memory s word_at));now rewrite E.
- intros st z At (Graph & Same) Ev.
pose proof(ProofBatch0064.Qz12b1.lreach_compose _ _ _ _ _ _ Visit At)as Site.
assert(Handle:has_word st(strlit "mpt")h)by(unfold has_word;rewrite(lreach_lkeep _ _ _ _ _ (proj1(proj2 ProofBatch0064.Qz12b1.pass_checked))At);exact H).
assert(Buffer:has_word st(strlit "vbuf")buf)by(unfold has_word;rewrite(lreach_lkeep _ _ _ _ _ (proj1(proj2(proj2 ProofBatch0064.Qz12b1.pass_checked)))At);exact Buf).
split;[exact(normal_storage_insertion_above start en st z h out(n2w 1)buf low Bound Base M B Outer Site Handle Buffer Cap Room Graph Ev)|].
intros word_at Lo Hi;rewrite(normal_storage_insertion_words start en st z h out(n2w 1)buf low Bound Base M B Outer Site Handle Buffer Cap Room Graph Ev word_at Lo Hi);exact(Same word_at Lo Hi).
- intros caller z At((hp & root & live & kinds & Fit & Graph & Nodes & Paths & Away) & Same) Ev.
destruct(call_none _ _ _ _ Ev)as(body & ls & rt & ret & last & Enter & Exec & ->).
assert(Reached:reached Qz15.entry_call start storage_delete_site caller).
{ eapply reached_trans;[exact Outer|]. eapply reached_trans;apply lreach_reached;[exact Visit|exact At]. }
assert(Handle:has_word caller(strlit "mpt")h).
{ unfold has_word;rewrite(lreach_lkeep _ _ _ _ _ (proj1(proj2 ProofBatch0064.Qz12b1.pass_checked))At);exact H. }
destruct(returning_zero_setter_call_words start caller last (Some(None,None))(strlit "mpt")(RField 1(Var Local(strlit "e")))(panLang.Const(n2w 32))
body ls rt ret h hp out root(n2w 1)live kinds(w2n buf+96)
low Bound ltac:(lia) M B Sites Reached Enter Exec Handle Graph ltac:(lia) Fit Paths)
as(next & r & more & ks & End & Safe & Grow & Words).
split;[|intros word_at Lo Hi;change(memory last word_at=memory s word_at);rewrite(Words word_at Lo ltac:(lia));[exact(Same word_at Lo Hi)|intros ->;lia|intros(n & In & Offset);specialize(Nodes n In);lia]].
pose proof(updated_storage_buffer_away caller last h hp hp next root(n2w 1)live kinds more ks r(w2n buf)96
low Away Room Fit Grow Safe)as Clear.
exists next,r,more,ks;split;[pose proof(proj1 Grow);lia|split;[exact End|split;[|exact(conj Safe Clear)]]].
intros n In;destruct(proj2(proj2 Grow)n In);[auto|lia].
Qed.
End Qz1386.

Module Qz1387.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Parameters.
Import Qz12b0 Qz12ad Qz12b2 Qz12a5 Qz12c6 Qz12c5 Qz12c3 Qz8e2 Qz8d6 Qz1260 Qz125f Qz12cc Qz127e Qz8b4 Qz1262 Qz1266 Qz7ad Qz7ca Qz1d0 Qz1dd Qz1029 Qz1e Qz15 Qz1e3 Qz30f Qzf Qzd Qz1038 Qz953 Qzb Qz125c Qz9b.
Import Qz12d1 Qz12ae Qz87e Qzfc9 Qz344 Qz12b1.
Open Scope N_scope.
Import Qz137a Qz2ef Qza0.
Local Abbreviation replay:=(function_body guestFn_compute_state_root).
Import Qz137c Qz137b Qz12b3 Qz137d Qz1342 Qz1296 Qz45e Qz1a0 Qzebb Qz124a Qz12b9.
Import Qz1384 Qz12b5 Qz844 Qz1e2 Qzaf.
Import Qz1386 Qz30c.
Theorem storage_mutation_from_constructor {F}(start en before:state 64 F)ws entryhp lo hi p:
ProofBatch0064.Qz12b1.mutation_mark p=true ->storage_replay_target p=true ->
mapped start ->base_addr start=n2w sourceBase ->unpaired_releases_from Qz15.entry_call start 0 ->
saved_pair_words Qz15.entry_call start 0 ->checked_live_saved_pairs start ->reached Qz15.entry_call start replay en ->
w2n sponge_frontier<=lo ->w2n sponge_frontier+16<=w2n ws ->heap_ptr_at en entryhp ->w2n entryhp<=w2n heap_limit ->
w2n ws+8<=w2n entryhp ->hi<=w2n ws ->FLOOKUP(globals en)(strlit "ws")=Some(ValWord ws) ->
registered_witness_layout start en ws lo hi ->lreach replay en p before ->
(forall st,lreach replay en storage_handle_binding st ->clock before<clock st ->replay_registry_interval en ws hi st) ->
exists st fence h out buf,lreach replay en storage_handle_binding st /\clock before<clock st /\heap_ptr_at st fence /\w2n fence<=w2n h /\
has_word before(strlit "mpt")h /\has_word before(strlit "vbuf")buf /\w2n buf+96<dimword 64 /\w2n h+16<=w2n buf /\key_workspace_end out<=hi /\storage_graph_above before h out(n2w 1)buf(N.max(key_workspace_end out)(w2n fence)) /\
(forall addr,hi<=w2n addr ->w2n addr+8<=w2n fence ->memory before addr=memory st addr).
Proof.
intros Mark Target M B P S Sites Outer Floor Space Heap Lim Fit High Ws Layout At Prior.
destruct(storage_pass_origin en before p At Target)as(st & pc & ls & rt & val & z & Make & Enter & Run & a & als & art & ptr & t & BufAt & Alloc & Returns & Visit & Done).
assert(Earlier:clock before<clock st).
{ destruct Enter as(vs & _ & _ & Tick).
pose proof(evaluate_clock _ _ _ _ Run)as Step;pose proof(evaluate_clock _ _ _ _ Returns)as BufTime;pose proof(path_clock_bound _ _ _ _(lreach_reached _ _ _ _ Done))as End.
cbn[clock set_clock set_locals dec_clock set_var]in *;lia. }
pose proof(Prior st Make Earlier)as Interval.
destruct(proj1 Interval)as(fence & Fp & _).
destruct(reached_replay_constructor_frontier start en st z storage_handle_binding storage_constructor_args pc ls rt val ws entryhp lo hi 0 fence M B P S Outer Floor Space Heap Lim Fit High Ws Layout Interval Fp (lreach_reached _ _ _ _ Make)(N.le_0_l _)(conj eq_refl eq_refl)Enter Run)
as(h & out & root & live & kinds & -> & Hash & Graph & Paths & Rise & Nodes & Slice).
set(u:=set_var(strlit "mpt")(ValWord h)(set_locals(locals st)z))in *.
destruct(reached_storage_buffer_region start en u t _ a als art ptr M B Outer BufAt Alloc Returns)as(hp & Ptr & After).
pose proof(proj1 Graph)as Hg;change(heap_ptr_at u(heap_next h(n2w 16)))in Hg;change(heap_ptr_at u hp)in Ptr;unfold heap_ptr_at in Hg,Ptr;rewrite Hg in Ptr;injection Ptr as <-.
set(buf:=heap_next h(n2w 16))in *.
pose proof Graph as(_ & _ & Bound & Work & Live & _ & _ & _ & _ & _ & _ & _ & Above).
set(low:=N.max(key_workspace_end out)(w2n fence)).
assert(Low:low<=w2n h)by(unfold low;lia).
assert(Zone:witness_paths u(w2n buf)(OutsideInterval low(w2n h)(w2n buf+96))live kinds).
{ apply(protect_decoded_region u buf h low _ live kinds ltac:(lia) Paths).
intros n I K key len Key Len addr Cell;apply N.max_lub;[exact(Above n I K key len Key Len addr Cell)|exact(Slice n I K key len Key Len addr Cell)]. }
assert(Hm:has_word u(strlit "mpt")h)by(unfold u,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(After h out root(n2w 1)live kinds Graph Hm _ Zone)as(H & V & Cap & New & Grown & End & Clear).
set(first:=set_var(strlit "pass")(ValWord(n2w 0))(set_var(strlit "vbuf")ptr(set_locals(locals u)t)))in *.
assert(Hfirst:has_word first(strlit "mpt")h)by(unfold first,has_word;cbn[set_var set_locals locals];repeat rewrite FLOOKUP_UPDATE;exact H).
assert(Vfirst:has_word first(strlit "vbuf")buf)by(unfold first,has_word;cbn[set_var set_locals locals];repeat rewrite FLOOKUP_UPDATE;exact V).
assert(Own:storage_graph_above first h out(n2w 1)buf low).
{ exists(heap_next buf(n2w 96)),root,live,kinds;split;[exact Grown|split;[exact New|split;[|exact(conj End Clear)]]].
intros n I;exact(N.max_lub _ _ _ (Live n I)(Nodes n I)). }
exists st,fence,h,out,buf;split;[exact Make|split;[exact Earlier|split;[exact Fp|split;[exact Rise|split]]]].
- unfold has_word;rewrite(lreach_lkeep _ _ _ _ _ (proj1(proj2 ProofBatch0064.Qz12b1.pass_checked))Done);exact Hfirst.
- assert(Vb:has_word before(strlit "vbuf")buf).
{ unfold has_word;rewrite(lreach_lkeep _ _ _ _ _ (proj1(proj2(proj2 ProofBatch0064.Qz12b1.pass_checked)))Done);exact Vfirst. }
destruct(storage_mutation_graph_and_words start en first before h out buf low p M B Sites Outer Visit Hfirst Vfirst (N.le_max_l _ _) Low Cap Bound Own Done Mark)as(Gr & Wpass).
split;[exact Vb|split;[exact Cap|split;[exact Bound|split;[destruct Layout as(Sponge & _ & _ & _ & HashRoom & _);specialize(HashRoom out Hash);unfold key_workspace_end;lia|split;[exact Gr|]]]]].
intros addr AfterRegistry Old.
pose proof Layout as(Sponge & _ & _ & _ & HashRoom & _);specialize(HashRoom out Hash).
assert(WorkLo:key_workspace_end out<=w2n addr)by(unfold key_workspace_end;lia).
assert(AddrFloor:88<=w2n addr)by(change(w2n sponge_frontier)with 2701132496 in Sponge;lia).
rewrite(Wpass addr WorkLo ltac:(unfold low;lia)).
pose proof(reached_trans _ _ _ _ _ _ Outer(lreach_reached _ _ _ _ Make))as Actual.
pose proof(path_mapped _ _ _ _ M Actual)as Ms.
destruct(ProofBatch0064.Qz12b9.reached_witness_constructor_arenas start st storage_handle_binding storage_constructor_args 0 M B P S Actual(N.le_0_l _)(conj eq_refl eq_refl))as(old & fp & sp & Arena & Ord).
unfold heap_ptr_at in Fp;rewrite(proj1 Arena)in Fp;injection Fp as <-.
destruct Enter as(vs & _ & Lookup & _).
pose proof(mapped_body _ _ _ _ _ _ _ _ _(proj1 Ms)(proj1 ProofBatch0064.Qz12b9.witness_constructor_decl)Lookup)as ->.
pose proof(proj2(returning_replay_preserves_older_words(set_locals ls(dec_clock st))z old fp sp (ValWord h) Ms Arena Ord Run) addr AddrFloor Old)as Keep.
destruct Alloc as(vs2 & _ & Lookup2 & _).
pose proof(lreach_code _ _ _ _ (path_code _ _ (proj1 M) _ _ Outer)BufAt)as Cu.
rewrite Cu in Lookup2.
pose proof(allocating_call_memory vs2 a als art(dec_clock u)t ptr Lookup2 Cu Returns)as Mem.
change(memory t addr=memory st addr);rewrite Mem;exact Keep.
Qed.
End Qz1387.

Module Qz1388.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Parameters.
Import Qz12b0 Qz12ad Qz12b2 Qz12a5 Qz12c6 Qz12c5 Qz12c3 Qz8e2 Qz8d6 Qz1260 Qz125f Qz12cc Qz127e Qz8b4 Qz1262 Qz1266 Qz7ad Qz7ca Qz1d0 Qz1dd Qz1029 Qz1e Qz15 Qz1e3 Qz30f Qzf Qzd Qz1038 Qz953 Qzb Qz125c Qz9b.
Import Qz12d1 Qz12ae Qz87e Qzfc9 Qz344 Qz12b1.
Open Scope N_scope.
Import Qz137a Qz2ef Qza0.
Local Abbreviation replay:=(function_body guestFn_compute_state_root).
Import Qz137c Qz137b Qz12b3 Qz137d Qz1342 Qz1296 Qz45e Qz1a0 Qzebb Qz124a Qz12b9.
Import Qz1384 Qz12b5 Qz844 Qz1e2 Qzaf.
Import Qz1386 Qz30c.
Import Qz1387 Qz91e.
Theorem storage_deletion_concrete_frame {F}(start en before last:state 64 F)ws entryhp lo hi pc ls rt ret:
mapped start ->base_addr start=n2w sourceBase ->unpaired_releases_from Qz15.entry_call start 0 ->
saved_pair_words Qz15.entry_call start 0 ->checked_live_saved_pairs start ->reached Qz15.entry_call start replay en ->
w2n sponge_frontier<=lo ->w2n sponge_frontier+16<=w2n ws ->heap_ptr_at en entryhp ->w2n entryhp<=w2n heap_limit ->
w2n ws+8<=w2n entryhp ->hi<=w2n ws ->FLOOKUP(globals en)(strlit "ws")=Some(ValWord ws) ->
registered_witness_layout start en ws lo hi ->lreach replay en storage_delete_site before ->
(forall st,lreach replay en storage_handle_binding st ->clock before<clock st ->replay_registry_interval en ws hi st) ->
Qz1d0.entry_call before(strlit "mpt_set")[Var Local(strlit "mpt");RField 1(Var Local(strlit "e"));Const(n2w 32);Const(n2w 0);Const(n2w 0)]pc ls rt ->
evaluate(pc,set_locals ls(dec_clock before))=(Some(panSem.Return ret),last) ->
exists st fence hp next,lreach replay en storage_handle_binding st /\clock before<clock st /\heap_ptr_at st fence /\heap_ptr_at before hp /\heap_ptr_at last next /\w2n fence<=w2n hp /\w2n hp<=w2n next /\
forall addr,hi<=w2n addr ->w2n addr+8<=w2n fence ->memory before addr=memory st addr /\memory last addr=memory before addr.
Proof.
intros M B P S Sites Outer Floor Space Heap Lim Fit High Ws Layout At Prior Enter Run.
destruct(storage_mutation_from_constructor start en before ws entryhp lo hi storage_delete_site eq_refl eq_refl M B P S Sites Outer Floor Space Heap Lim Fit High Ws Layout At Prior)
as(st & fence & h & out & buf & Make & Earlier & HpSt & Rise & Handle & Buf & Cap & Room & Work & (hp & root & live & kinds & End & Graph & Nodes & Paths & Away) & Old).
pose proof(reached_trans _ _ _ _ _ _ Outer(lreach_reached _ _ _ _ At))as Site.
destruct(returning_zero_setter_call_words start before last (Some(None,None))(strlit "mpt")(RField 1(Var Local(strlit "e")))(Const(n2w 32))pc ls rt ret h hp out root(n2w 1)live kinds (w2n buf+96)
(N.max(key_workspace_end out)(w2n fence)) (N.le_max_l _ _) ltac:(pose proof Graph as(_ & _ & _ & G & _);lia) M B Sites Site Enter Run Handle Graph ltac:(lia) End Paths)
as(next & r & more & ks & Updated & Safe & Growth & Words).
exists st,fence,hp,next;split;[exact Make|split;[exact Earlier|split;[exact HpSt|split;[exact(proj1 Graph)|split;[exact(proj1 Updated)|split;[lia|split;[exact(proj1 Growth)|]]]]]]].
intros addr Lo Hi;split;[exact(Old addr Lo Hi)|apply Words;try lia].
- intros ->;lia.
- intros(n & In & Offset);specialize(Nodes n In);lia.
Qed.
End Qz1388.

Module Qz1389.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Parameters.
Import Qz12b0 Qz12ad Qz12b2 Qz12a5 Qz12c6 Qz12c5 Qz12c3 Qz8e2 Qz8d6 Qz1260 Qz125f Qz12cc Qz127e Qz8b4 Qz1262 Qz1266 Qz7ad Qz7ca Qz1d0 Qz1dd Qz1029 Qz1e Qz15 Qz1e3 Qz30f Qzf Qzd Qz1038 Qz953 Qzb Qz125c Qz9b.
Import Qz12d1 Qz12ae Qz87e Qzfc9 Qz344 Qz12b1.
Open Scope N_scope.
Import Qz137a Qz2ef Qza0.
Local Abbreviation replay:=(function_body guestFn_compute_state_root).
Import Qz137c Qz137b Qz12b3 Qz137d Qz1342 Qz1296 Qz45e Qz1a0 Qzebb Qz124a Qz12b9.
Import Qz1384 Qz12b5 Qz844 Qz1e2 Qzaf.
Import Qz1386.
Import Qz1387 Qz91e.
Import Qz1380 Qz1381 Qz12a4 Qz1283 Qz30c.
Theorem storage_insertion_concrete_frame {F}(start en before last:state 64 F)ws entryhp lo hi pc ls rt ret:
mapped start ->base_addr start=n2w sourceBase ->unpaired_releases_from Qz15.entry_call start 0 ->
saved_pair_words Qz15.entry_call start 0 ->checked_live_saved_pairs start ->reached Qz15.entry_call start replay en ->
w2n sponge_frontier<=lo ->w2n sponge_frontier+16<=w2n ws ->heap_ptr_at en entryhp ->w2n entryhp<=w2n heap_limit ->
w2n ws+8<=w2n entryhp ->hi<=w2n ws ->FLOOKUP(globals en)(strlit "ws")=Some(ValWord ws) ->
registered_witness_layout start en ws lo hi ->lreach replay en storage_insert_site before ->
(forall st,lreach replay en storage_handle_binding st ->clock before<clock st ->replay_registry_interval en ws hi st) ->
Qz1d0.entry_call before(strlit "mpt_set")[Var Local(strlit "mpt");RField 1(Var Local(strlit "e"));Const(n2w 32);Var Local(strlit "enc");Var Local(strlit "w")]pc ls rt ->
evaluate(pc,set_locals ls(dec_clock before))=(Some(panSem.Return ret),last) ->
exists st fence hp next,lreach replay en storage_handle_binding st /\clock before<clock st /\heap_ptr_at st fence /\heap_ptr_at before hp /\heap_ptr_at last next /\w2n fence<=w2n hp /\w2n hp<=w2n next /\
forall addr,hi<=w2n addr ->w2n addr+8<=w2n fence ->memory before addr=memory st addr /\memory last addr=memory before addr.
Proof.
intros M B P S Sites Outer Floor Space Heap Lim Fit High Ws Layout At Prior Enter Run.
destruct(lexical_enclosing_site ProofBatch0064.Qz12ad.scalar_mark ProofBatch0064.Qz12ad.insert_mark replay en before storage_insert_site (proj1 ProofBatch0064.Qz12ad.insert_in_scalar)At eq_refl)as(q & s & Mark & Scalar & Route).
assert(Seen:List.In q(List.filter ProofBatch0064.Qz12ad.scalar_mark(subs replay)))by(apply filter_In;split;[exact(lreach_sub _ _ _ _ Scalar)|exact Mark]).
rewrite(proj2 ProofBatch0064.Qz12ad.insert_in_scalar)in Seen;destruct Seen as[<-|[]].
pose proof(path_clock_bound _ _ _ _(lreach_reached _ _ _ _ Route))as Time.
destruct(storage_mutation_from_constructor start en s ws entryhp lo hi ProofBatch0064.Qz12ad.scalar_site eq_refl eq_refl M B P S Sites Outer Floor Space Heap Lim Fit High Ws Layout Scalar (fun st Mk E=>Prior st Mk ltac:(lia)))
as(st & fence & h & out & buf & Make & Earlier & HpSt & Rise & Handle & Buf & Cap & Room & Work & (hp & root & live & kinds & End & Graph & Nodes & Paths & Away) & Old).
set(region:=OutsideInterval(N.max(key_workspace_end out)(w2n fence))(w2n h)(w2n buf+96))in *.
destruct(storage_insert_from_scalar start en s before M B Outer Scalar Route h hp out root(n2w 1)live kinds buf region Handle Buf Cap Graph Paths Away)
as(bytes & Width & Ptr & Len & Hbefore & New & Zone & Payload).
set(top:=heap_next hp(n2w 40))in *.
destruct(positive_setter_extent top h kinds live hp bytes ltac:(change(dimword 64)with 18446744073709551616;lia)Payload)as(Pnz & Lnz & Ext).
assert(Weaker:witness_paths before(w2n top)(OutsideInterval(key_workspace_end out)(w2n h)(w2n buf+96))live kinds).
{ split;[exact(proj1 Zone)|];intros n In K k l Key PathLen a Cell;destruct(proj2 Zone n In K k l Key PathLen a Cell)as(Floor2 & Outside);split;[lia|exact Outside]. }
pose proof(reached_trans _ _ _ _ _ _ Outer(lreach_reached _ _ _ _ At))as Site.
destruct(returning_positive_setter_call_words start before last (Some(None,None))(strlit "mpt")(RField 1(Var Local(strlit "e")))(n2w 32)(strlit "enc")(strlit "w")pc ls rt ret
h top out root(n2w 1)live kinds hp (n2w bytes)(w2n buf+96)(or_intror eq_refl) M B Site Enter Run Hbefore Ptr Len Pnz Lnz Payload New ltac:(lia)ltac:(lia)Weaker)
as(next & HpNext & Al & Inc & Frame).
exists st,fence,top,next;split;[exact Make|split;[lia|split;[exact HpSt|split;[exact(proj1 New)|split;[exact HpNext|split;[lia|split;[lia|]]]]]]].
intros addr Lo Hi;split.
- rewrite(storage_insert_prefix_older_words start en s before M B Outer Scalar Route h hp out root(n2w 1)live kinds buf region Handle Buf Cap Graph Paths Away addr ltac:(lia) ltac:(lia));exact(Old addr Lo Hi).
- apply Frame;try lia;[intros ->;lia|intros(n & In & Offset);specialize(Nodes n In);lia].
Qed.
End Qz1389.

Module Qz138a.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz123b Qz1bd Qz199 Qzb Qz1e Qz9b Qzf Qzd Qz99 Qz1a0 Qz1dd Qz2c1 Qza0 Qzb0.
Import Parameters.
Import Qz1250 Qz1247 Qz12d6 Qz12d7 Qz124f Qz124e Qz124a Qz12d4 Qz12ea Qz12eb Qz12a5 Qze32 Qz123c Qz819 Qza12 Qzd81 Qz1265 Qz2ef Qz1e3 Qz15 Qz30f Qz1d0 Qz1029 Qz125c Qz248.
Open Scope N_scope.
Import Qz12ec Qz12ee Qz12ed Qz12ef Qz79e Qz432 Qzdff Qze6a.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1305 Qz123d.
(** Both tables, including the free lists and journal links, fit below a
    fixed buffer. The actual heap pointer can advance during the storage pass. *)
Import Qz132b Qz1336 Qz96 Qz135b.
Theorem matching_row_storage_frame {F}(prior caller last:state 64 F) old_top fence row old hi:
reusable_instance_ready prior old_top old ->truncate_row caller fence row ->table_address row=table_address old ->hi<=w2n(table_address old) ->
memaddrs last=memaddrs caller ->be last=be caller ->
(forall a,hi<=w2n a ->w2n a+8<=w2n old_top ->memory caller a=memory prior a /\memory last a=memory caller a) ->
truncate_row last fence row.
Proof.
intros O R Addr Low Dom Byte Words.
assert(Head:w2n(table_address old)+88<=w2n old_top).
{ destruct O as(_ & _ & _ & _ & _ & _ & _ & Top & pos & nx & ll & slots & ((Tn & No & Eo) & Tk & Kn & _) & _);lia. }
assert(Ready:reusable_instance_ready caller old_top row).
{ apply(matching_row_before_heap caller prior fence old_top row old (proj1 R) O);[|exact Addr].
intros off Cases;rewrite Addr;assert(E:w2n(table_address old+n2w off)%w=w2n(table_address old)+off)by(apply frame_slot_offset;pose proof(w2n_lt old_top);destruct Cases;lia).
exact(proj1(Words (table_address old+n2w off)%w ltac:(lia) ltac:(destruct Cases;lia))). }
apply(truncate_row_segments caller last fence row R Dom Byte).
intros b n a Seg Cell;destruct(replay_segment_interval caller old_top row b n a Ready Seg Cell)as(L & H).
exact(proj2(Words a ltac:(rewrite Addr in L;lia) H)).
Qed.
Theorem storage_setter_keeps_table_pair {F}(prior caller last:state 64 F) old_top fence cache roots protect args pc ls rt ret hi:
heap_ptr_at prior old_top ->replay_table_pair cache roots protect prior ->
bounded_replay_tables cache roots protect fence caller ->hi<=w2n cache ->hi<=w2n roots ->
code caller=guest_table ->Qz1d0.entry_call caller(strlit "mpt_set")args pc ls rt ->
evaluate(pc,set_locals ls(dec_clock caller))=(Some(panSem.Return ret),last) ->
(forall a,hi<=w2n a ->w2n a+8<=w2n old_top ->memory caller a=memory prior a /\memory last a=memory caller a) ->
bounded_replay_tables cache roots protect fence last.
Proof.
intros Hp (top & x & y & H & _ & X & Y & _ & _ & Rx & Ry & _) (Alloc & r & q & A & B & W & Z & R & Q & Apart & P) L U C Enter Run Words.
unfold heap_ptr_at in Hp,H;rewrite Hp in H;injection H as <-.
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & Byte & _).
split;[exact(returning_trie_setter_frontier caller last args pc ls rt ret _ C Alloc Enter Run)|].
exists r,q;split;[exact A|split;[exact B|split;[exact W|split;[exact Z|split;[|split;[|exact(conj Apart P)]]]]]].
- exact(matching_row_storage_frame prior caller last old_top fence r x hi (proj1 Rx) R ltac:(congruence) ltac:(now rewrite X) D Byte Words).
- exact(matching_row_storage_frame prior caller last old_top fence q y hi (proj1 Ry) Q ltac:(congruence) ltac:(now rewrite Y) D Byte Words).
Qed.
End Qz138a.

Module Qz138b.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Parameters.
Import Qz12b0 Qz12ad Qz12b2 Qz12a5 Qz12c6 Qz12c5 Qz12c3 Qz8e2 Qz8d6 Qz1260 Qz125f Qz12cc Qz127e Qz8b4 Qz1262 Qz1266 Qz7ad Qz7ca Qz1d0 Qz1dd Qz1029 Qz1e Qz15 Qz1e3 Qz30f Qzf Qzd Qz1038 Qz953 Qzb Qz125c Qz9b.
Import Qz12d1 Qz12ae Qz87e Qzfc9 Qz344 Qz12b1.
Open Scope N_scope.
Import Qz137a Qz2ef Qza0.
Local Abbreviation replay:=(function_body guestFn_compute_state_root).
Import Qz137c Qz137b Qz12b3 Qz137d Qz1342 Qz1296 Qz45e Qz1a0 Qzebb Qz124a Qz12b9.
Import Qz1384 Qz12b5 Qz844 Qz1e2 Qzaf.
Import Qz1386 Qz30c.
Import Qz1387 Qz91e.
Import Qz1388 Qz1389 Qz138a Qz12ec Qz132b Qz135b Qz432.
Theorem storage_setter_preserves_replay_data {F}(start en before last:state 64 F)ws entryhp lo hi pc ls rt ret p args cache roots protect bound upper:
(p=storage_delete_site \/p=storage_insert_site) ->calls_here p(strlit "mpt_set")args ->
w2n ws<=w2n upper ->hi<=w2n cache ->hi<=w2n roots ->
mapped start ->base_addr start=n2w sourceBase ->unpaired_releases_from Qz15.entry_call start 0 ->
saved_pair_words Qz15.entry_call start 0 ->checked_live_saved_pairs start ->reached Qz15.entry_call start replay en ->
w2n sponge_frontier<=lo ->w2n sponge_frontier+16<=w2n ws ->heap_ptr_at en entryhp ->w2n entryhp<=w2n heap_limit ->
w2n ws+8<=w2n entryhp ->hi<=w2n ws ->FLOOKUP(globals en)(strlit "ws")=Some(ValWord ws) ->
registered_witness_layout start en ws lo hi ->lreach replay en p before ->
(forall st,lreach replay en storage_handle_binding st ->clock before<clock st ->replay_registry_interval en upper hi st /\replay_table_pair cache roots protect st) ->
Qz1d0.entry_call before(strlit "mpt_set")args pc ls rt ->
evaluate(pc,set_locals ls(dec_clock before))=(Some(panSem.Return ret),last) ->
bounded_replay_tables cache roots protect bound before ->replay_registry_interval en upper hi before ->
bounded_replay_tables cache roots protect bound last /\replay_registry_interval en upper hi last.
Proof.
intros Choices Here WsUpper Cmin Rmin M B P S Sites Outer Floor Space Heap Lim Fit High Ws Layout At Prior Enter Run Tables Reg.
assert(Narrow:forall st,lreach replay en storage_handle_binding st ->clock before<clock st ->replay_registry_interval en ws hi st).
{ intros st Make Time;destruct(Prior st Make Time)as(((hp & H & R & Cap) & W) & _).
split;[exists hp;split;[exact H|lia]|intros addr L U;exact(W addr L ltac:(lia))]. }
assert(Actual:exists st fence hp next,lreach replay en storage_handle_binding st /\clock before<clock st /\heap_ptr_at st fence /\heap_ptr_at before hp /\heap_ptr_at last next /\w2n fence<=w2n hp /\w2n hp<=w2n next /\
forall addr,hi<=w2n addr ->w2n addr+8<=w2n fence ->memory before addr=memory st addr /\memory last addr=memory before addr).
{ destruct Choices as[->| ->];destruct Here as(_ & <-).
- exact(storage_deletion_concrete_frame start en before last ws entryhp lo hi pc ls rt ret M B P S Sites Outer Floor Space Heap Lim Fit High Ws Layout At Narrow Enter Run).
- exact(storage_insertion_concrete_frame start en before last ws entryhp lo hi pc ls rt ret M B P S Sites Outer Floor Space Heap Lim Fit High Ws Layout At Narrow Enter Run). }
destruct Actual as(st & fence & hp & next & Make & Earlier & Ptr & _ & _ & _ & _ & Words).
destruct(Prior st Make Earlier)as(((top & Top & FitTop & _) & _) & Pair).
unfold heap_ptr_at in Ptr;rewrite Ptr in Top;injection Top as <-.
pose proof(lreach_code _ _ _ _ (path_code _ _ (proj1 M) _ _ Outer) At)as C.
split;[exact(storage_setter_keeps_table_pair st before last fence bound cache roots protect args pc ls rt ret hi Ptr Pair Tables Cmin Rmin C Enter Run Words)|].
destruct Reg as(Alloc & Old);split;[exact(returning_trie_setter_frontier before last args pc ls rt ret _ C Alloc Enter Run)|].
intros addr L U;rewrite(proj2(Words addr L ltac:(lia)));exact(Old addr L U).
Qed.
End Qz138b.

Module Qz138c.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Parameters.
Import Qz12b3 Qz12b0 Qz12bf Qz12ad Qz12b2 Qz12a5 Qz12c6 Qz12c5 Qz12c3 Qz8e2 Qz8d6 Qz1260 Qz125f Qz12cc Qz127e Qz8b4 Qz1262 Qz1266 Qz7ad Qz7ca Qz1d0 Qz1dd Qz1029 Qz1e Qz15 Qz1e3 Qz30f Qzf Qzd Qz1038 Qz953 Qzb Qz125c Qz9b.
Import Qz12cd Qz12d1 Qz12ae Qz87e Qzfc9 Qz344 Qz12b1.
Open Scope N_scope.
Theorem checked_storage_deletion_frames {F}(start:state 64 F):
mapped start ->base_addr start=n2w sourceBase ->checked_live_saved_pairs start ->storage_deletion_frames start.
Proof.
intros M B Sites en s h out buf Outer Visit H Buf Cap Room caller t At
(hp & root & live & kinds & Fit & Graph & Paths & Away) Run.
destruct(call_none _ _ _ _ Run)as(body & ls & rt & ret & last & Enter & Exec & ->).
assert(Reached:reached Qz15.entry_call start storage_delete_site caller).
{ eapply reached_trans;[exact Outer|]. eapply reached_trans;apply lreach_reached;[exact Visit|exact At]. }
assert(Handle:has_word caller(strlit "mpt")h).
{ unfold has_word;rewrite(lreach_lkeep _ _ _ _ _ (proj1(proj2 ProofBatch0064.Qz12b1.pass_checked))At);exact H. }
destruct(returning_zero_setter_call start caller last (Some(None,None))(strlit "mpt")(RField 1(Var Local(strlit "e")))(panLang.Const(n2w 32))
body ls rt ret h hp out root(n2w 1)live kinds(w2n buf+96)
M B Sites Reached Enter Exec Handle Graph ltac:(lia) Fit Paths)
as(next & r & more & ks & End & Safe & Grow).
pose proof(updated_storage_buffer_away caller last h hp hp next root(n2w 1)live kinds more ks r(w2n buf)96
(key_workspace_end out)Away Room Fit Grow Safe)as Clear.
exists next,r,more,ks;split;[pose proof(proj1 Grow);lia|exact(conj End(conj Safe Clear))].
Qed.
End Qz138c.

Module Qz138d.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz123b Qz1bd Qz199 Qzb Qz1e Qz9b Qzf Qzd Qz99 Qz1a0 Qz1dd Qz2c1 Qza0 Qzb0.
Import Parameters.
Import Qz1250 Qz1247 Qz12d6 Qz12d7 Qz124f Qz124e Qz124a Qz12d4 Qz12ea Qz12eb Qz12a5 Qze32 Qz123c Qz819 Qza12 Qzd81 Qz1265 Qz2ef Qz1e3 Qz15 Qz30f Qz1d0 Qz1029 Qz125c Qz248.
Open Scope N_scope.
Import Qz12ec Qz12ee Qz12ed Qz12ef Qz79e Qz432 Qzdff Qze6a.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz131c Qz131e Qz1322 Qz1321 Qz1320 Qz102a.
Local Abbreviation replay:=(function_body guestFn_compute_state_root).
Import Qz1323.
Import Qz1375 Qz1379 Qz138b Qzebb Qz12b3 Qz137c Qz12a8 Qz12a7 Qz1284 Qz12b0 Qz138c Qz1282 Qz132b Qz7ad Qz7ca Qz45e Qz8a6 Qz377 Qz993 Qz87e Qz8b4.
Import Qz12b1 Qz12ad.
Local Definition setter_site(p:prog 64):=match p with Call _ f _|DecCall _ _ f _ _=>bool_decide(f=strlit "mpt_set")|_=>false end.
Local Definition account_writes(p:prog 64):Prop:=p=account_delete_site \/exists addr buf len,p=Qz1284.account_insert_site addr buf len.
Local Lemma replay_setter_sites {F}(en caller:state 64 F)p args:
lreach replay en p caller ->calls_here p(strlit "mpt_set")args ->
(p=storage_delete_site \/p=storage_insert_site) \/account_writes p.
Proof.
intros Path Here;assert(Mark:setter_site p=true)by(destruct p;cbn[calls_here]in Here;try contradiction;destruct Here as[-> _];reflexivity).
assert(In:List.In p(List.filter setter_site(subs replay)))by(apply filter_In;split;[exact(lreach_sub _ _ _ _ Path)|exact Mark]).
let ps:=eval vm_compute in (List.filter setter_site(subs replay))in change(List.In p ps)in In.
repeat destruct In as[<-|In];try contradiction;first[ left;left;reflexivity|left;right;reflexivity|right;left;reflexivity|right;right;do 3 eexists;reflexivity].
Qed.
Theorem replay_setter_from_prior_calls {F}(start en copied gate caller last:state 64 F)cache roots upper bs row storage ws lo hi bound p args pc ls rt ret:
mapped start ->base_addr start=n2w sourceBase ->(forall key,List.In key root_constants ->global_word start key) ->
unpaired_releases_from Qz15.entry_call start 0 ->saved_pair_words Qz15.entry_call start 0 ->checked_live_saved_pairs start ->reached Qz15.entry_call start replay en ->
heap_ptr_at en cache ->aligned 3 cache ->w2n cache<=w2n heap_limit ->reusable_instance_ready en cache row ->
FLOOKUP(globals en)(strlit "bs")=Some(ValWord bs) ->leaf_table_slot en bs 72(table_address row) ->w2n bs+40<=w2n cache ->
leaf_table_slot en bs 32(table_address storage) ->w2n upper<=w2n cache ->reusable_instance_ready en upper storage ->table_bytes storage=20 ->
registered_witness_layout start en ws lo hi ->hi<=w2n(table_address storage) ->hi<=w2n ws ->w2n ws<=w2n upper ->w2n ws+8<=w2n cache ->
w2n sponge_frontier<=lo ->w2n sponge_frontier+16<=w2n ws ->FLOOKUP(globals en)(strlit "ws")=Some(ValWord ws) ->
lchild replay en after_cache_copy copied ->lchild after_cache_copy copied after_root_table gate ->
has_word copied(strlit "cache")cache ->has_word gate(strlit "new_roots")roots ->w2n cache<=w2n roots ->
lreach after_root_table gate p caller ->calls_here p(strlit "mpt_set")args ->Qz1d0.entry_call caller(strlit "mpt_set")args pc ls rt ->
evaluate(pc,set_locals ls(dec_clock caller))=(Some(panSem.Return ret),last) ->
(forall q st,lreach after_root_table gate q st ->clock last<clock st ->replay_tables_and_source en cache roots upper hi st) ->
bounded_replay_tables cache roots(old_cache_words cache)bound caller ->replay_registry_interval en upper hi caller ->
bounded_replay_tables cache roots(old_cache_words cache)bound last /\replay_registry_interval en upper hi last.
Proof.
intros M B Constants P S Sites En Hp Al Lim Row Bs Slot Fit Sw Upper Ready Width Layout Floor Hi Older Space Low Sspace Ws Copy New Cache Roots Order At Here Enter Run History Tables Reg.
pose proof(lrs _ _ _ _ _ _(lr0 _ _)Copy)as First;pose proof(lrs _ _ _ _ _ _(lr0 _ _)New)as Second.
pose proof(ProofBatch0064.Qz12ef.lexical_compose _ _ _ _ _ _ First (ProofBatch0064.Qz12ef.lexical_compose _ _ _ _ _ _ Second At))as All.
assert(Time:clock last<clock caller)by(pose proof Enter as(vs & _ & _ & Tick);pose proof(evaluate_clock _ _ _ _ Run);cbn[set_locals dec_clock set_clock clock]in *;lia).
assert(Prior:forall q st,q<>replay ->q<>after_cache_copy ->lreach replay en q st ->clock last<clock st ->replay_tables_and_source en cache roots upper hi st).
{ intros q st D1 D2 Path T;exact(History q st(replay_suffix_at en copied gate st q Copy New D1 D2 Path)T). }
destruct(replay_setter_sites en caller p args All Here)as[Storage|Account].
- eapply(storage_setter_preserves_replay_data start en caller last ws cache lo hi pc ls rt ret p args cache roots _ bound upper);try eassumption;try lia.
intros st Make T;destruct(Prior storage_handle_binding st ltac:(discriminate) ltac:(discriminate) Make ltac:(lia))as(Pair & I);exact(conj I Pair).
- apply(account_setter_preserves_replay_data start en caller last cache roots upper hi bound (old_cache_words cache)p args pc ls rt ret Account Here M B Sites En All Order);[|exact Enter|exact Run|exact Tables|exact Reg].
intros q st Path Mut T.
pose proof Layout as(Sp & _ & _ & Nib & Hash & _).
assert(Below:forall out,FLOOKUP(globals(startup_mpt_state start))(strlit "mpt_hash_scratch")=Some(ValWord out) ->key_workspace_end out<=hi)by(intros out H;specialize(Hash out H);unfold key_workspace_end;lia).
assert(Items:forall x,lreach replay en account_cache_item x ->clock st<clock x ->exists r,has_word x(strlit "sw")(table_address r) /\reusable_instance_ready x cache r /\table_bytes r=20).
{ intros x Item When;destruct(Prior account_cache_item x ltac:(discriminate) ltac:(discriminate) Item ltac:(lia))as(_ & Words).
destruct(replay_item_from_interval en x cache upper bs row storage hi _ (path_mapped _ _ _ _ M En)Hp Al Lim Row Bs Slot Fit Sw Upper Ready Floor (or_introl eq_refl)Item Words)as(Local & Data).
exists storage;exact(conj Local(conj Data Width)). }
assert(Constructor:forall x,lreach replay en account_constructor x ->clock st<clock x ->replay_registry_interval en ws hi x /\replay_table_pair cache roots(old_cache_words cache)x).
{ intros x Make When;destruct(Prior account_constructor x ltac:(discriminate) ltac:(discriminate) Make ltac:(lia))as(Pair & (top & Htop & Grow & Cap) & Words).
split;[split;[exists top;split;[exact Htop|lia]|intros w L U;exact(Words w L ltac:(lia))]|exact Pair]. }
destruct(account_mutation_from_prior_history start en st cache roots upper ws lo hi(old_cache_words cache)q M B Sites Constants P S En Upper Low Sspace Hp Lim Space Hi Ws Layout
(fun s Path=>replay_cache_local copied s cache account_tail Cache(fixed_binding_tail _ _ _ _ _ en copied s account_tail Copy ltac:(discriminate) Path))
(fun out H=>N.le_trans _ hi (w2n cache) (Below out H)ltac:(lia))Order (fun ptr H=>N.le_trans _ hi (w2n cache) (Nib ptr H) ltac:(lia)) Items Constructor Path Mut)as(h & out & Handle & HashOut & Graph).
exists h,out;split;[exact Handle|split;[exact(Below out HashOut)|split;[pose proof(Below out HashOut);lia|exact Graph]]].
Qed.
End Qz138d.

Module Qz138e.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Parameters.
Import Qz12b3 Qz12b1 Qz12b0 Qz12bf Qz12ad Qz12b2 Qz12a5 Qz12c6 Qz12c5 Qz12c3 Qz8e2 Qz8d6 Qz1260 Qz125f Qz12cc Qz127e Qz8b4 Qz1262 Qz1266 Qz7ad Qz7ca Qz1d0 Qz1dd Qz1029 Qz1e Qz15 Qz1e3 Qz30f Qzf Qzd Qz1038 Qz953 Qzb Qz125c Qz9b.
Open Scope N_scope.
Local Abbreviation replay:=(function_body guestFn_compute_state_root).
Import Qz138c Qz87e Qz124f.
Local Example no_pass_in_mutations:
List.filter ProofBatch0064.Qz12b1.pass_mark(subs ProofBatch0064.Qz12ad.scalar_site)=[] /\
List.filter ProofBatch0064.Qz12b1.pass_mark(subs storage_delete_site)=[].
Proof. vm_compute;split;reflexivity. Qed.
Theorem storage_pass_finishes_with_graph {F}(start en s t:state 64 F):
mapped start ->base_addr start=n2w sourceBase ->unpaired_releases_from Qz15.entry_call start 0 ->
saved_pair_words Qz15.entry_call start 0 ->checked_live_saved_pairs start ->replay_path_registry start ->
reached Qz15.entry_call start replay en ->lreach replay en storage_pass_loop s ->
evaluate(storage_pass_loop,s)=(None,t) ->
exists h out buf,has_word t(strlit "mpt")h /\storage_loop_graph t h out(n2w 1)buf.
Proof.
intros M B P S Sites Registry Outer At Run.
destruct(Registry en Outer)as(ws & hp & lo & hi & Floor & Space & Heap & Lim & Fit & Hi & Ws & Layout & Frames).
destruct(initialized_storage_pass start en s ws hp lo hi storage_pass_loop M B P S Outer Floor Space Heap Lim Fit Hi Ws Layout Frames At eq_refl)
as(first & h & out & buf & Visit & Tail & H & Buf & Cap & Room & Init).
pose proof(checked_storage_deletion_frames start M B Sites en first h out buf Outer Visit H Buf Cap Room)as Delete.
destruct(storage_pass_preservers start en first h out (n2w 1) buf M B Outer Visit H Buf Cap Room Delete)as(Atomic & Bind).
pose proof(ProofBatch0064.Qz12b1.pass_checked)as(Check & MH & VH & Leaves).
pose proof(normal_region_at_site storage_pass_loop first (fun st=>storage_loop_graph st h out(n2w 1)buf)
ProofBatch0064.Qz12b1.storage_leaf replay_readers (fun a b=>ProofBatch0064.Qz12b1.storage_frame a b h out(n2w 1)buf) Atomic Bind _ _ Check Init Tail)as Status.
assert(Own:storage_loop_graph s h out(n2w 1)buf).
{ destruct Status as[(_ & Done)|(q & u & Leaf & Reach & _ & Route)];[exact Done|].
assert(Inside:List.In storage_pass_loop(List.filter ProofBatch0064.Qz12b1.pass_mark(subs q)))by(apply filter_In;split;[exact(lreach_sub _ _ _ _ Route)|reflexivity]).
destruct(ProofBatch0064.Qz12b1.mutation_mark q)eqn:Mark.
- assert(Hit:List.In q(List.filter ProofBatch0064.Qz12b1.mutation_mark(subs storage_pass_loop)))by(apply filter_In;split;[exact(lreach_sub _ _ _ _ Reach)|exact Mark]).
rewrite Leaves in Hit;destruct Hit as[<-|[<-|[]]];[rewrite(proj1 no_pass_in_mutations)in Inside|rewrite(proj2 no_pass_in_mutations)in Inside];contradiction.
- destruct q;cbn[ProofBatch0064.Qz12b1.storage_leaf]in Leaf;try solve[rewrite Mark in Leaf;discriminate];try discriminate;
try destruct v;try discriminate;cbn in Inside;contradiction. }
exists h,out,buf;split;[unfold has_word;rewrite(keeps_local_sound (strlit "mpt") (storage_pass_loop,s)(proj1(proj1(andb_true_iff _ _) MH)) _ _ Run (or_introl eq_refl));cbn[snd];rewrite(lreach_lkeep _ _ _ _ _ MH Tail);exact H|].
exact(normal_region_sound storage_pass_loop first (fun st=>storage_loop_graph st h out(n2w 1)buf)
ProofBatch0064.Qz12b1.storage_leaf replay_readers (fun a b=>ProofBatch0064.Qz12b1.storage_frame a b h out(n2w 1)buf) Atomic Bind _ Check s t Tail Own Run).
Qed.
End Qz138e.

Module Qz138f.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Parameters.
Import Qz12b3 Qz12b1 Qz12b0 Qz12bf Qz12ad Qz12b2 Qz12a5 Qz12c6 Qz12c5 Qz12c3 Qz8e2 Qz8d6 Qz1260 Qz125f Qz12cc Qz127e Qz8b4 Qz1262 Qz1266 Qz7ad Qz7ca Qz1d0 Qz1dd Qz1029 Qz1e Qz15 Qz1e3 Qz30f Qzf Qzd Qz1038 Qz953 Qzb Qz125c Qz9b.
Open Scope N_scope.
Local Abbreviation replay:=(function_body guestFn_compute_state_root).
Import Qz138c Qz87e.
Import Qz138e Qz137b Qz1283 Qz102a Qz124f Qz1a0 Qz1265 Qz79e Qz463 Qz464 Qz45c Qz248.
Local Abbreviation alloc_mark:=ProofBatch0065.Qz137b.at_digest_allocation.
Local Definition at_storage_digest (p:prog 64):=match p with
|Call _ f [Var Local k;Var Local arg]=>bool_decide(f=strlit "mpt_root") &&bool_decide(k=strlit "mpt") &&bool_decide(arg=strlit "root")|_=>false end.
Local Definition digest:prog 64:=Call(Some(None,None))(strlit "mpt_root")[Var Local(strlit "mpt");Var Local(strlit "root")].
Local Definition following:=match digest_pass_tail with DecCall _ _ _ _ (Seq _ q)=>q|_=>Skip end.
Local Example actual_digest:
inside_mark alloc_mark at_storage_digest replay=true /\List.filter alloc_mark(subs replay)=[digest_pass_tail] /\
List.filter at_storage_digest(subs following)=[].
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Example digest_heap_checks:
forallb(excluded_entry alloc_mark writer_family)(functions guestAst)=true /\
forallb(excluded_entry alloc_mark init_only)(functions guestAst)=true /\
excludes_site alloc_mark init_only first_initializer=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Import Qz127f.
Theorem storage_digest_graph_transfer {F}(start en caller:state 64 F):
mapped start ->base_addr start=n2w sourceBase ->reached Qz15.entry_call start replay en ->lreach replay en digest caller ->
exists before upper,lreach replay en digest_pass_tail before /\clock caller<clock before /\heap_ptr_at before upper /\
forall h out root sec live kinds region,has_word before(strlit "mpt")h ->witness_path_graph_at before h upper out root sec live kinds ->
witness_paths before(w2n upper)region live kinds ->
has_word caller(strlit "mpt")h /\witness_path_graph_at caller h(heap_next upper(n2w 32))out root sec live kinds /\
witness_paths caller(w2n(heap_next upper(n2w 32)))region live kinds.
Proof.
intros M B Outer At.
destruct actual_digest as(Check & Marks & NoneAfter).
destruct(lexical_enclosing_site alloc_mark at_storage_digest replay en caller digest Check At eq_refl)as(q & before & Is & Visit & Path).
assert(In:List.In q(List.filter alloc_mark(subs replay)))by(apply filter_In;split;[exact(lreach_sub _ _ _ _ Visit)|exact Is]).
rewrite Marks in In;destruct In as[<-|[]].
change(lreach(DecCall(strlit "root")One(strlit "alloc")[Const(n2w 32)](Seq digest following))before digest caller)in Path.
destruct(lreach_deccall _ _ _ _ _ _ _ _ Path)as[(D & _)|(a & ls & rt & val & t & Enter & Alloc & _ & Tail)];[discriminate D|].
destruct(lreach_seq _ _ _ _ _ Tail)as[(D & _)|[Direct|(mid & _ & Bad)]];[discriminate D| |].
2:{ assert(In:List.In digest(List.filter at_storage_digest(subs following)))by(apply filter_In;split;[exact(lreach_sub _ _ _ _ Bad)|reflexivity]).
rewrite NoneAfter in In;contradiction. }
destruct(lreach_first _ _ _ _ Direct)as[(_ & ->)|(p & u & Edge & _)];[|inversion Edge].
pose proof(reached_trans _ _ _ _ _ _ Outer(lreach_reached _ _ _ _ Visit))as Reach.
destruct digest_heap_checks as(W & I & Init).
destruct(source_selected_heap alloc_mark W I Init eq_refl eq_refl start before digest_pass_tail M B eq_refl Reach)as(base & Hp & _ & Lim & _).
pose proof(path_code _ _ (proj1 M)_ _ Reach)as C.
destruct(checked_scalar_call_argument before _ _ a ls rt _ _ _ 0%nat _ _ C Enter ProofBatch0064.Qz12b2.alloc_decl eq_refl eq_refl)as(n & -> & Eq & Narg).
change(Some(ValWord(n2w 32))=Some(ValWord n))in Eq;injection Eq as <-.
assert(Earlier:clock t<clock before)by(destruct Enter as(vs & _ & _ & Tick);pose proof(evaluate_clock _ _ _ _ Alloc);cbn[clock set_locals dec_clock set_clock]in *;lia).
exists before,base;split;[exact Visit|split;[exact Earlier|split;[exact Hp|]]].
intros h out root sec live kinds region Handle Graph Paths.
destruct(returning_replay_buffer (set_locals ls(dec_clock before)) t h base out root sec live kinds _ val C Lim Narg Graph Alloc)as(-> & Grow & New & _).
split;[unfold has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Handle|split;[exact New|]].
destruct Graph as(_ & _ & _ & _ & _ & _ & Blocks & _).
destruct(heap_alloc_return (set_locals ls(dec_clock before)) t _ _ C Narg Alloc)as(q & _ & _ & _ & _ & Mem & _).
eapply(frame_path_region before _ h base _ out root sec live kinds region (fun _=>False));[exact Blocks|exact Paths| | |exact New].
- intros addr _;exact(f_equal(fun m=>m addr)Mem).
- intros addr _ Bad;exact Bad.
Qed.
Theorem storage_digest_has_graph {F}(start en caller:state 64 F):
mapped start ->base_addr start=n2w sourceBase ->unpaired_releases_from Qz15.entry_call start 0 ->
saved_pair_words Qz15.entry_call start 0 ->checked_live_saved_pairs start ->replay_path_registry start ->
reached Qz15.entry_call start replay en ->lreach replay en digest caller ->
exists h hp out root live kinds,has_word caller(strlit "mpt")h /\
witness_path_graph_at caller h hp out root(n2w 1)live kinds.
Proof.
intros M B P S Sites Registry Outer At.
destruct(storage_digest_graph_transfer start en caller M B Outer At)as(before & upper & Path & _ & Hp & After).
destruct(storage_digest_after_pass en before Path)as(first & Start & Run).
destruct(storage_pass_finishes_with_graph start en first before M B P S Sites Registry Outer Start Run)
as(h & out & buf & Handle & hp & root & live & kinds & _ & Graph & Paths & _).
pose proof(proj1 Graph)as Hg;unfold heap_ptr_at in Hg,Hp;rewrite Hg in Hp;injection Hp as <-.
destruct(After h out root(n2w 1)live kinds _ Handle Graph Paths)as(H & Updated & _).
do 6 eexists;exact(conj H Updated).
Qed.
End Qz138f.

Module Qz1390.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Parameters.
Import Qz12b0 Qz12ad Qz12b2 Qz12a5 Qz12c6 Qz12c5 Qz12c3 Qz8e2 Qz8d6 Qz1260 Qz125f Qz12cc Qz127e Qz8b4 Qz1262 Qz1266 Qz7ad Qz7ca Qz1d0 Qz1dd Qz1029 Qz1e Qz15 Qz1e3 Qz30f Qzf Qzd Qz1038 Qz953 Qzb Qz125c Qz9b.
Import Qz12d1 Qz12ae Qz87e Qzfc9 Qz344 Qz12b1.
Open Scope N_scope.
Import Qz137a Qz2ef Qza0.
Local Abbreviation replay:=(function_body guestFn_compute_state_root).
Import Qz137c Qz137b Qz12b3 Qz137d Qz1342 Qz1296 Qz45e Qz1a0 Qzebb Qz124a Qz12b9.
Import Qz1384 Qz12b5 Qz844 Qz1e2 Qzaf.
Theorem storage_digest_graph_and_older_words {F}(start en before:state 64 F)ws entryhp lo hi:
mapped start ->base_addr start=n2w sourceBase ->unpaired_releases_from Qz15.entry_call start 0 ->
saved_pair_words Qz15.entry_call start 0 ->checked_live_saved_pairs start ->reached Qz15.entry_call start replay en ->
w2n sponge_frontier<=lo ->w2n sponge_frontier+16<=w2n ws ->heap_ptr_at en entryhp ->w2n entryhp<=w2n heap_limit ->
w2n ws+8<=w2n entryhp ->hi<=w2n ws ->FLOOKUP(globals en)(strlit "ws")=Some(ValWord ws) ->
registered_witness_layout start en ws lo hi ->lreach replay en digest_pass_tail before ->
(forall st,lreach replay en storage_handle_binding st ->clock before<clock st ->replay_registry_interval en ws hi st) ->
exists st fence h out buf,lreach replay en storage_handle_binding st /\clock before<clock st /\heap_ptr_at st fence /\w2n fence<=w2n h /\
has_word before(strlit "mpt")h /\storage_graph_above before h out(n2w 1)buf(N.max(key_workspace_end out)(w2n fence)) /\
(forall addr,hi<=w2n addr ->w2n addr+8<=w2n fence ->memory before addr=memory st addr).
Proof.
intros M B P S Sites Outer Floor Space Heap Lim Fit High Ws Layout At Prior.
destruct(storage_digest_construction en before At)as(st & pc & ls & rt & val & z & Make & Enter & Run & a & als & art & ptr & t & BufAt & Alloc & Returns & Visit & Done).
assert(Earlier:clock before<clock st).
{ destruct Enter as(vs & _ & _ & Tick).
pose proof(evaluate_clock _ _ _ _ Run)as Step;pose proof(evaluate_clock _ _ _ _ Returns)as BufTime;pose proof(evaluate_clock _ _ _ _ Done)as End.
cbn[clock set_clock set_locals dec_clock set_var]in *;lia. }
pose proof(Prior st Make Earlier)as Interval.
destruct(proj1 Interval)as(fence & Fp & _).
destruct(reached_replay_constructor_frontier start en st z storage_handle_binding storage_constructor_args pc ls rt val ws entryhp lo hi 0 fence M B P S Outer Floor Space Heap Lim Fit High Ws Layout Interval Fp (lreach_reached _ _ _ _ Make)(N.le_0_l _)(conj eq_refl eq_refl)Enter Run)
as(h & out & root & live & kinds & -> & Hash & Graph & Paths & Rise & Nodes & Slice).
set(u:=set_var(strlit "mpt")(ValWord h)(set_locals(locals st)z))in *.
destruct(reached_storage_buffer_region start en u t _ a als art ptr M B Outer BufAt Alloc Returns)as(hp & Ptr & After).
pose proof(proj1 Graph)as Hg;change(heap_ptr_at u(heap_next h(n2w 16)))in Hg;change(heap_ptr_at u hp)in Ptr;unfold heap_ptr_at in Hg,Ptr;rewrite Hg in Ptr;injection Ptr as <-.
set(buf:=heap_next h(n2w 16))in *.
pose proof Graph as(_ & _ & Bound & Work & Live & _ & _ & _ & _ & _ & _ & _ & Above).
set(low:=N.max(key_workspace_end out)(w2n fence)).
assert(Low:low<=w2n h)by(unfold low;lia).
assert(Zone:witness_paths u(w2n buf)(OutsideInterval low(w2n h)(w2n buf+96))live kinds).
{ apply(protect_decoded_region u buf h low _ live kinds ltac:(lia) Paths).
intros n I K key len Key Len addr Cell;apply N.max_lub;[exact(Above n I K key len Key Len addr Cell)|exact(Slice n I K key len Key Len addr Cell)]. }
assert(Hm:has_word u(strlit "mpt")h)by(unfold u,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(After h out root(n2w 1)live kinds Graph Hm _ Zone)as(H & V & Cap & New & Grown & End & Clear).
set(first:=set_var(strlit "pass")(ValWord(n2w 0))(set_var(strlit "vbuf")ptr(set_locals(locals u)t)))in *.
assert(Hfirst:has_word first(strlit "mpt")h)by(unfold first,has_word;cbn[set_var set_locals locals];repeat rewrite FLOOKUP_UPDATE;exact H).
assert(Vfirst:has_word first(strlit "vbuf")buf)by(unfold first,has_word;cbn[set_var set_locals locals];repeat rewrite FLOOKUP_UPDATE;exact V).
assert(Own:storage_graph_above first h out(n2w 1)buf low).
{ exists(heap_next buf(n2w 96)),root,live,kinds;split;[exact Grown|split;[exact New|split;[|exact(conj End Clear)]]].
intros n I;exact(N.max_lub _ _ _ (Live n I)(Nodes n I)). }
exists st,fence,h,out,buf;split;[exact Make|split;[exact Earlier|split;[exact Fp|split;[exact Rise|split]]]].
- unfold has_word;rewrite(keeps_local_sound (strlit "mpt")(storage_pass_loop,first)(proj1(proj1(andb_true_iff _ _)(proj1(proj2 ProofBatch0064.Qz12b1.pass_checked)))) _ _ Done (or_introl eq_refl));exact Hfirst.
- split;[exact(storage_pass_keeps_floor start en first before h out buf low M B Sites Outer Visit Hfirst Vfirst (N.le_max_l _ _) Low Cap Bound Own Done)|].
intros addr AfterRegistry Old.
pose proof Layout as(Sponge & _ & _ & _ & HashRoom & _);specialize(HashRoom out Hash).
assert(WorkLo:key_workspace_end out<=w2n addr)by(unfold key_workspace_end;lia).
assert(AddrFloor:88<=w2n addr)by(change(w2n sponge_frontier)with 2701132496 in Sponge;lia).
rewrite(storage_pass_keeps_words start en first before h out buf low addr WorkLo ltac:(unfold low;lia) M B Sites Outer Visit Hfirst Vfirst (N.le_max_l _ _) Low Cap Bound Own Done).
pose proof(reached_trans _ _ _ _ _ _ Outer(lreach_reached _ _ _ _ Make))as Actual.
pose proof(path_mapped _ _ _ _ M Actual)as Ms.
destruct(ProofBatch0064.Qz12b9.reached_witness_constructor_arenas start st storage_handle_binding storage_constructor_args 0 M B P S Actual(N.le_0_l _)(conj eq_refl eq_refl))as(old & fp & sp & Arena & Ord).
unfold heap_ptr_at in Fp;rewrite(proj1 Arena)in Fp;injection Fp as <-.
destruct Enter as(vs & _ & Lookup & _).
pose proof(mapped_body _ _ _ _ _ _ _ _ _(proj1 Ms)(proj1 ProofBatch0064.Qz12b9.witness_constructor_decl)Lookup)as ->.
pose proof(proj2(returning_replay_preserves_older_words(set_locals ls(dec_clock st))z old fp sp (ValWord h) Ms Arena Ord Run) addr AddrFloor Old)as Keep.
destruct Alloc as(vs2 & _ & Lookup2 & _).
pose proof(lreach_code _ _ _ _ (path_code _ _ (proj1 M) _ _ Outer)BufAt)as Cu.
rewrite Cu in Lookup2.
pose proof(allocating_call_memory vs2 a als art(dec_clock u)t ptr Lookup2 Cu Returns)as Mem.
change(memory t addr=memory st addr);rewrite Mem;exact Keep.
Qed.
End Qz1390.

Module Qz1391.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Parameters.
Import Qz137b Qz12b2 Qz12a5 Qz12c6 Qz12c5 Qz1260 Qz127e Qz8b4 Qz1262 Qz1266 Qz1d0 Qz1dd Qz1029 Qz1e Qz15 Qz1e3 Qz30f Qzf Qzd Qz1038 Qz953 Qzb Qz125c Qz9b.
Open Scope N_scope.
Local Abbreviation replay:=(function_body guestFn_compute_state_root).

Import Qz138e Qz137b Qz1283 Qz102a Qz124f Qz1a0 Qz1265 Qz79e Qz463 Qz464 Qz45c Qz248.
Import Qz138f.
Import Qz127f.
Theorem storage_digest_memory_transfer {F}(start en caller:state 64 F):
mapped start ->base_addr start=n2w sourceBase ->reached Qz15.entry_call start replay en ->lreach replay en Qz138f.digest caller ->
exists before upper,lreach replay en digest_pass_tail before /\clock caller<clock before /\heap_ptr_at before upper /\memory caller=memory before /\
forall h out root sec live kinds region,has_word before(strlit "mpt")h ->witness_path_graph_at before h upper out root sec live kinds ->
witness_paths before(w2n upper)region live kinds ->
has_word caller(strlit "mpt")h /\witness_path_graph_at caller h(heap_next upper(n2w 32))out root sec live kinds /\
witness_paths caller(w2n(heap_next upper(n2w 32)))region live kinds.
Proof.
intros M B Outer At.
destruct Qz138f.actual_digest as(Check & Marks & NoneAfter).
destruct(lexical_enclosing_site ProofBatch0065.Qz137b.at_digest_allocation Qz138f.at_storage_digest replay en caller Qz138f.digest Check At eq_refl)as(q & before & Is & Visit & Path).
assert(In:List.In q(List.filter ProofBatch0065.Qz137b.at_digest_allocation(subs replay)))by(apply filter_In;split;[exact(lreach_sub _ _ _ _ Visit)|exact Is]).
rewrite Marks in In;destruct In as[<-|[]].
change(lreach(DecCall(strlit "root")One(strlit "alloc")[Const(n2w 32)](Seq Qz138f.digest Qz138f.following))before Qz138f.digest caller)in Path.
destruct(lreach_deccall _ _ _ _ _ _ _ _ Path)as[(D & _)|(a & ls & rt & val & t & Enter & Alloc & _ & Tail)];[discriminate D|].
destruct(lreach_seq _ _ _ _ _ Tail)as[(D & _)|[Direct|(mid & _ & Bad)]];[discriminate D| |].
2:{ assert(In:List.In Qz138f.digest(List.filter Qz138f.at_storage_digest(subs Qz138f.following)))by(apply filter_In;split;[exact(lreach_sub _ _ _ _ Bad)|reflexivity]).
rewrite NoneAfter in In;contradiction. }
destruct(lreach_first _ _ _ _ Direct)as[(_ & ->)|(p & u & Edge & _)];[|inversion Edge].
pose proof(reached_trans _ _ _ _ _ _ Outer(lreach_reached _ _ _ _ Visit))as Reach.
destruct Qz138f.digest_heap_checks as(W & I & Init).
destruct(source_selected_heap ProofBatch0065.Qz137b.at_digest_allocation W I Init eq_refl eq_refl start before digest_pass_tail M B eq_refl Reach)as(base & Hp & _ & Lim & _).
pose proof(path_code _ _ (proj1 M)_ _ Reach)as C.
destruct(checked_scalar_call_argument before _ _ a ls rt _ _ _ 0%nat _ _ C Enter ProofBatch0064.Qz12b2.alloc_decl eq_refl eq_refl)as(n & -> & Eq & Narg).
change(Some(ValWord(n2w 32))=Some(ValWord n))in Eq;injection Eq as <-.
assert(Earlier:clock t<clock before)by(destruct Enter as(vs & _ & _ & Tick);pose proof(evaluate_clock _ _ _ _ Alloc);cbn[clock set_locals dec_clock set_clock]in *;lia).
exists before,base;split;[exact Visit|split;[exact Earlier|split;[exact Hp|split;[|]]]].
{ destruct(heap_alloc_return (set_locals ls(dec_clock before)) t _ _ C Narg Alloc)as(q & _ & _ & _ & _ & Mem & _);exact Mem. }
intros h out root sec live kinds region Handle Graph Paths.
destruct(returning_replay_buffer (set_locals ls(dec_clock before)) t h base out root sec live kinds _ val C Lim Narg Graph Alloc)as(-> & Grow & New & _).
split;[unfold has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Handle|split;[exact New|]].
destruct Graph as(_ & _ & _ & _ & _ & _ & Blocks & _).
destruct(heap_alloc_return (set_locals ls(dec_clock before)) t _ _ C Narg Alloc)as(q & _ & _ & _ & _ & Mem & _).
eapply(frame_path_region before _ h base _ out root sec live kinds region (fun _=>False));[exact Blocks|exact Paths| | |exact New].
- intros addr _;exact(f_equal(fun m=>m addr)Mem).
- intros addr _ Bad;exact Bad.
Qed.
End Qz1391.

Module Qz1392.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Parameters.
Import Qz12b0 Qz12ad Qz12b2 Qz12a5 Qz12c6 Qz12c5 Qz12c3 Qz8e2 Qz8d6 Qz1260 Qz125f Qz12cc Qz127e Qz8b4 Qz1262 Qz1266 Qz7ad Qz7ca Qz1d0 Qz1dd Qz1029 Qz1e Qz15 Qz1e3 Qz30f Qzf Qzd Qz1038 Qz953 Qzb Qz125c Qz9b.
Import Qz12d1 Qz12ae Qz87e Qzfc9 Qz344 Qz12b1.
Open Scope N_scope.
Import Qz137a Qz2ef Qza0.
Local Abbreviation replay:=(function_body guestFn_compute_state_root).
Import Qz137c Qz137b Qz12b3 Qz137d Qz1342 Qz1296 Qz45e Qz1a0 Qzebb Qz124a Qz12b9.
Import alignment.
Import Qz138f Qz133f Qz12e9 Qz133c Qzd81.
Import lemmas.
Import Qz1390 Qz1391 Qz1336 Qza12 Qz96.
Theorem storage_digest_matching_rows {F}(start en caller:state 64 F)ws entryhp lo hi:
mapped start ->base_addr start=n2w sourceBase ->unpaired_releases_from Qz15.entry_call start 0 ->
saved_pair_words Qz15.entry_call start 0 ->checked_live_saved_pairs start ->reached Qz15.entry_call start replay en ->
w2n sponge_frontier<=lo ->w2n sponge_frontier+16<=w2n ws ->heap_ptr_at en entryhp ->w2n entryhp<=w2n heap_limit ->
w2n ws+8<=w2n entryhp ->hi<=w2n ws ->FLOOKUP(globals en)(strlit "ws")=Some(ValWord ws) ->
registered_witness_layout start en ws lo hi ->lreach replay en Qz138f.digest caller ->
(forall st,lreach replay en storage_handle_binding st ->clock caller<clock st ->replay_registry_interval en ws hi st) ->
exists st fence h hp out root live kinds,lreach replay en storage_handle_binding st /\clock caller<clock st /\heap_ptr_at st fence /\
has_word caller(strlit "mpt")h /\witness_path_graph_at caller h hp out root(n2w 1)live kinds /\
(forall n,live n ->w2n fence<=w2n n) /\forall row old,reusable_instance_ready caller hp row ->reusable_instance_ready st fence old ->
table_address row=table_address old ->hi<=w2n(table_address old) ->
forall a,replay_trie_cells caller h hp root(n2w 1)live kinds a ->table_cell_away hp row a.
Proof.
intros M B P S Sites Outer Floor Space Heap Lim Fit High Ws Layout At Prior.
destruct(storage_digest_memory_transfer start en caller M B Outer At)as(before & top & Path & Time & Hp & Mem & After).
destruct(storage_digest_graph_and_older_words start en before ws entryhp lo hi M B P S Sites Outer Floor Space Heap Lim Fit High Ws Layout Path
(fun st Make Earlier=>Prior st Make ltac:(lia)))as(st & fence & h & out & buf & Make & Earlier & Fp & Hfloor & Handle & (hp & root & live & kinds & _ & Graph & Nodes & Paths & _) & Words).
pose proof(proj1 Graph)as Hg;unfold heap_ptr_at in Hg,Hp;rewrite Hg in Hp;injection Hp as <-.
destruct(After h out root(n2w 1)live kinds _ Handle Graph Paths)as(H & Updated & Zone).
assert(NodesAbove:forall n,live n ->w2n fence<=w2n n)by(intros n Nn;specialize(Nodes n Nn);lia).
destruct(proj1(Prior st Make ltac:(lia)))as(base & Fbase & EarlierHp & Cap).
unfold heap_ptr_at in Fp;rewrite Fp in Fbase;injection Fbase as <-.
exists st,fence,h,(heap_next hp(n2w 32)),out,root,live,kinds;split;[exact Make|split;[lia|split;[exact Fp|split;[exact H|split;[exact Updated|split;[exact NodesAbove|]]]]]].
intros row old Current Old Addr Above.
assert(Head:w2n(table_address old)+88<=w2n fence).
{ destruct Old as(_ & _ & _ & _ & _ & _ & _ & Top & pos & nx & ll & slots & ((Tn & No & Eo) & Tk & Kn & _) & _);lia. }
assert(R:reusable_instance_ready caller fence row).
{ apply(matching_row_before_heap caller st _ fence row old Current Old);[|exact Addr].
intros off Cases;rewrite Addr,Mem;apply Words;rewrite frame_slot_offset by(pose proof(w2n_lt fence);destruct Cases;lia);destruct Cases;lia. }
apply(fresh_trie_cells_away caller caller fence row h _ out root(n2w 1)live kinds R ltac:(change(w2n sponge_frontier)with 2701132496 in Space;lia) Hfloor (aligned_align _ _) Updated NodesAbove).
intros n Nn K key len Key Len addr Cell;pose proof(proj1(proj2 Zone n Nn K key len Key Len addr Cell))as G;exact(N.le_trans _ _ _ (N.le_max_r _ _) G).
Qed.
End Qz1392.

Module Qz1393.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Parameters.
Import Qz12b0 Qz12ad Qz12b2 Qz12a5 Qz12c6 Qz12c5 Qz12c3 Qz8e2 Qz8d6 Qz1260 Qz125f Qz12cc Qz127e Qz8b4 Qz1262 Qz1266 Qz7ad Qz7ca Qz1d0 Qz1dd Qz1029 Qz1e Qz15 Qz1e3 Qz30f Qzf Qzd Qz1038 Qz953 Qzb Qz125c Qz9b.
Import Qz12d1 Qz12ae Qz87e Qzfc9 Qz344 Qz12b1.
Open Scope N_scope.
Import Qz137a Qz2ef Qza0.
Local Abbreviation replay:=(function_body guestFn_compute_state_root).
Import Qz137c Qz137b Qz12b3 Qz137d Qz1342 Qz1296 Qz45e Qz1a0 Qzebb Qz124a Qz12b9.
Import alignment.
Import Qz138f Qz133f Qz12e9 Qz133c Qzd81.
Import lemmas.
Import Qz1390 Qz1391 Qz1336 Qza12.
Import Qz12ec Qz1392 Qze32.
Theorem storage_digest_with_prior_pair {F}(start en caller:state 64 F)ws entryhp lo hi (cache roots upper:word 64) protect:
w2n upper<=w2n cache ->hi<=w2n cache ->hi<=w2n roots ->
mapped start ->base_addr start=n2w sourceBase ->unpaired_releases_from Qz15.entry_call start 0 ->
saved_pair_words Qz15.entry_call start 0 ->checked_live_saved_pairs start ->reached Qz15.entry_call start replay en ->
w2n sponge_frontier<=lo ->w2n sponge_frontier+16<=w2n ws ->heap_ptr_at en entryhp ->w2n entryhp<=w2n heap_limit ->
w2n ws+8<=w2n entryhp ->hi<=w2n ws ->FLOOKUP(globals en)(strlit "ws")=Some(ValWord ws) ->
registered_witness_layout start en ws lo hi ->lreach replay en Qz138f.digest caller ->
(forall st,lreach replay en storage_handle_binding st ->clock caller<clock st ->replay_registry_interval en ws hi st /\replay_table_pair cache roots protect st) ->
exists h hp out root live kinds,has_word caller(strlit "mpt")h /\witness_path_graph_at caller h hp out root(n2w 1)live kinds /\
(forall n,live n ->w2n upper<=w2n n) /\forall row,reusable_instance_ready caller hp row ->(table_address row=cache \/table_address row=roots) ->
forall a,replay_trie_cells caller h hp root(n2w 1)live kinds a ->table_cell_away hp row a.
Proof.
intros Cbound Cmin Rmin M B P S Sites Outer Floor Space Heap Lim Fit High Ws Layout At Prior.
destruct(storage_digest_matching_rows start en caller ws entryhp lo hi M B P S Sites Outer Floor Space Heap Lim Fit High Ws Layout At
(fun st Make Time=>proj1(Prior st Make Time)))as(st & fence & h & hp & out & root & live & kinds & Make & Time & Fp & Handle & Graph & Nodes & Separated).
destruct(Prior st Make Time)as(_ & base & r & peer & Hp & _ & A & D & _ & _ & R & Q & _).
assert(Bound:w2n upper<=w2n base).
{ destruct(proj1 R)as(_ & _ & _ & _ & _ & _ & _ & Top & pos & nx & ll & slots & ((Tn & No & Eo) & Tk & Kn & _) & _);rewrite <-A in Cbound;lia. }
unfold heap_ptr_at in Fp,Hp;rewrite Fp in Hp;injection Hp as <-.
exists h,hp,out,root,live,kinds;split;[exact Handle|split;[exact Graph|split;[intros n In;specialize(Nodes n In);lia|]]].
intros row Current [Addr|Addr];[apply(Separated row r Current (proj1 R));congruence || (rewrite A;exact Cmin)|apply(Separated row peer Current (proj1 Q));congruence || (rewrite D;exact Rmin)].
Qed.
End Qz1393.

Module Qz1394.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import extra.
Import Qz2c1 Qzd Qzb Qza38 Qz1e2 Qz1b8 Qz9d Qz61d Qz11 Qz422 Qz1e Qz1dd Qz1d0 Qz754 Qz3d4 Qzf Qz8b3 Qzfe.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Local Abbreviation root_body:=(function_body guestFn_mpt_root).
Local Abbreviation digest_body:=(function_body guestFn_node_hash).
Local Example replay_hash_decl:
FLOOKUP guest_table(strlit "node_hash")=Some([(strlit "node",One)],(digest_body,One)).
Proof. vm_compute;reflexivity. Qed.

Theorem returning_root_separated_copy {F}(s t:state 64 F) dst ret (frame:state 64 F->Prop):
code s=guest_table ->has_word s(strlit "out")dst ->w2n dst+32<=dimword 64 ->
(forall before after, (forall a,w2n a+8<=w2n dst \/w2n dst+32<=w2n a ->memory after a=memory before a) ->
globals after=globals before ->memaddrs after=memaddrs before ->be after=be before ->frame before ->frame after) ->
(forall entry final value handle root,reached root_body s digest_body entry ->
has_word s(strlit "m")handle ->memory s handle=Word root ->root<>n2w 0 ->has_word entry(strlit "node")root ->
entry=set_locals (locals entry)(dec_clock(set_var(strlit "root")(ValWord root)s)) ->
evaluate(digest_body,entry)=(Some(panSem.Return value),final) ->frame s ->frame final) ->
frame s ->evaluate(root_body,s)=(Some(panSem.Return ret),t) ->frame t.
Proof.
intros Code Out Fit Frame Hash Own Run.
destruct(declaration_return_frame _ _ _ _ _ _ _ _ _ (reached_root _ _) Run)
as(v & last & Read & _ & Visit & Tail & Outer).
destruct(setter_root_read s v Read)as(handle & root & Handle & Root & ->).
destruct(decide(root=n2w 0))as[Zero|Nonzero].
- subst root;destruct(empty_index_root_around s t handle dst ret Code Handle Root Out Fit Run)
as(Globals & Keep);destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & Byte & _);exact(Frame s t Keep Globals D Byte Own).
- set(entry:=set_var(strlit "root")(ValWord root)s)in *.
assert(RootWord:has_word entry(strlit "root")root).
{ unfold entry,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity. }
assert(NotZero:bool_decide(root=n2w 0)=false).
{ destruct(bool_decide _)eqn:E;[apply bool_decide_spec in E;contradiction|reflexivity]. }
lazymatch type of Tail with evaluate(Seq ?first ?rest,_)=_=>set(test:=first)in * end.
assert(Test:evaluate(test,entry)=(None,entry)).
{ unfold test;rewrite evaluate_eqn;cbn[evaluate_body eval];rewrite RootWord;cbn[ValWord asm.word_cmp];rewrite NotZero;reflexivity. }
assert(Path:reached root_body s nonempty_root_hash entry).
{ eapply reached_child;[exact Visit|apply seq_right_run;exact Test]. }
rewrite(evaluate_eqn(Seq _ _))in Tail;cbn[evaluate_body]in Tail;rewrite fix_clock_evaluate,Test in Tail.
destruct(tail_binding_view _ _ _ _ _ _ _ _ _ _ Path Tail)
as(vs & body & ls & rt & value & z & finish & Args & Found & At & Digest & _ & CopyAt & CopyTail & End).
pose proof(path_code _ _ Code _ _ Path)as C.
pose proof(mapped_body _ _ _ _ _ _ _ _ _ C replay_hash_decl Found)as ->.
cbn[extra.OPT_MMAP eval]in Args;rewrite RootWord in Args;injection Args as <-.
unfold lookup_code in Found;rewrite C,replay_hash_decl in Found;destruct (_ && _)%bool in Found;[injection Found as <- _|discriminate Found].
pose proof(Hash _ _ _ handle root At Handle Root Nonzero ltac:(unfold has_word;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity) eq_refl Digest Own)as Oz.
lazymatch type of CopyTail with evaluate(Seq ?copy ?last,?following)=_=>set(after:=following)in *;
destruct(returning_sequence copy last after finish ret eq_refl CopyTail)as(mid & Copy & Ret)end.
destruct(encoding_return mid finish (panLang.Const(n2w 0))(n2w 0)ret eq_refl Ret)as(-> & ->).
assert(O:has_word after(strlit "out")dst).
{ unfold after,entry,has_word;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Out. }
pose proof(path_code _ _ Code _ _ CopyAt)as Co.
pose proof(Qz422.copy_call_range after mid (Var Local(strlit "out")) (Var Local(strlit "h"))
(panLang.Const(n2w 32))dst 32 Co O eq_refl eq_refl Fit Copy)as Keep.
lazymatch type of Copy with evaluate(?call,_)=_=>
pose proof(Qzfe.globals_check_sound _ copy_globals_env call eq_refl after mid None Co Copy)as Globals end.
rewrite Outer,End.
apply(Frame z).
+ intros a Low;change(memory mid a=memory after a);apply Keep;exact Low.
+ exact Globals.
+ exact(proj1(evaluate_invariants _ _ _ _ Copy)).
+ exact(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Copy)))).
+ exact Oz.
Qed.
End Qz1394.

Module Qz1395.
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
Import Qzc4 Qz1e3.
Import Qzf Qzd Qzb Qz2c1 Qz1e Qzd5 Qz3d9 Qz3dd Qza2c Qz3d4 Qz3d3 Qzb0 Qz2c6 Qz96 Qz1d5 Qzb1.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qzb3e Qzb3d Qzb46 Qzb42 Qzb45 Qz45e Qz12c Qz2c0 Qz8b Qz11 Qz22 Qz9b.
Import Qzb47 Qz6a6 Qz5cd Qz8e.

Import Qzb97 Qzb98 Qzb59 Qzb82 Qzb6d Qz936 Qz428 Qzaf Qz3f0 Qzf2 Qz3f6 Qz3aa Qzb57 Qzb2 Qzb55 Qz343.
Import Qz1054 Qz1053 Qz91e.
Theorem returning_witness_encoding_loop {F}(s t:state 64 F)hp sp frames live kinds:
mapped s ->guest_arenas s ->packed_walk s sp frames ->dv_pool s hp live kinds ->
indexed_walk_frames s frames hp live kinds ->
keccak_scratch_layout s sponge_state_address sponge_pad_address sponge_frontier ->
evaluate(fill_encoding_loop,s)=(None,t) ->forall a,w2n sponge_frontier<=w2n a ->w2n a+8<=w2n hp ->~live_node_cell live kinds a ->memory t a=memory s a.
Proof.
remember(clock s)as fuel;revert s t hp sp frames Heqfuel;induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0).
intros s t hp sp frames Same M Arena Pack Pool Frames Layout E.
change(evaluate(While(Cmp asm.NotEqual(Var Local top_key)(panLang.Const(n2w 0)))rlp_walk,s)=(None,t))in E.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
lazymatch type of E with context[eval s ?g]=>destruct(eval s g)as[[[w]| |]|]eqn:G;try discriminate E end.
destruct(negb(bool_decide(w=n2w 0)))eqn:On;[|injection E as <-;auto].
destruct(clock s=?0)eqn:Tick;[discriminate E|apply N.eqb_neq in Tick];rewrite fix_clock_evaluate in E.
assert(Nz:w<>n2w 0)by(intro Eq;subst w;discriminate On).
destruct(evaluate(rlp_walk,dec_clock s))as[[r|]u]eqn:Run.
{ pose proof(byte_flow_sound rlp_walk eq_refl _ _ _ Run)as Bad;destruct r;contradiction || discriminate E. }
destruct frames as[|q rest].
{ destruct Pack as(_ & _ & Top & _);cbn[eval]in G;rewrite Top in G;injection G as <-;contradiction Nz;reflexivity. }
destruct(dv_encoding_row_framed (dec_clock s) u hp sp q rest live kinds M Arena Pack Pool Frames Layout Run)
as(after & ptr & next & Pa & Po & Fs & Grow & Old).
assert(Mu:mapped u)by(exact(mapped_preserved _ (dec_clock s) _ _ Run M)).
assert(Au:guest_arenas u)by(exact(walk_keeps_arenas (dec_clock s) u None M Arena Run Logic.I)).
assert(Lu:keccak_scratch_layout u sponge_state_address sponge_pad_address sponge_frontier)by(exact(walk_sponge_layout (dec_clock s) u (proj1 M) Layout Run)).
assert(Short:clock u<fuel)by(pose proof(evaluate_clock _ _ _ _ Run);cbn[clock dec_clock set_clock]in *;lia).
intros a Low End Outside;rewrite(IH (clock u) Short u t next ptr after eq_refl Mu Au Pa Po Fs Lu E a Low ltac:(lia) Outside);exact(Old a Low End Outside).
Qed.
End Qz1395.

Module Qz1396.
Import Qz87e.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1dd Qz15 Qzf Qzd Qzb Qz1d6 Qz1d0 Qz351 Qz509 Qz34e Qz894 Qz893 Qz891 Qz9b.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz22 Qz8e Qz344 Qz197 Qz8a Qz385 Qz1e Qz3aa Qz895 Qz896 Qz897 Qz898 Qz734 Qzc4.
Import lemmas.
Import Qz899 Qz102 Qz3a9 Qz2fc Qz101 Qz5cd Qz735 Qz89d Qz8a1 Qzf5.
Import Parameters.
Import Qz8a2 Qz735 Qz310 Qz342 Qz33f Qz30c Qz102 Qz30f.
Import Qz89b Qz89c Qz89d Qz8a1 Qz89a Qz8a0 Qzcb.
Import Qz8a7 Qz8a9 Qz8a8 Qz45e Qz428 Qz3c6 Qz424 Qz422 Qz8b1 Qz8b2 Qz8af Qz434 Qz96 Qz432 Qz8b3 Qz8a6.
Import Parameters.
Import Qz8b6 Qz8a1 Qz89d Qz881 Qz884 Qz8af Qz8b9 Qz8ba Qz735 Qzaf Qzb2 Qz8a Qz8e Qz8ab Qz880 Qzed Qz45b.
Import Qz8bb Qz733 Qz3aa Qz882 Qz722 Qz3ae Qz706 Qz730 Qz3ed Qz9c Qz3b5 Qz112.

Import Qz8c2 Qz8c1 Qz8c3 Qz895 Qz897 Qz880 Qz351 Qz856 Qz102.
Import Qz8c4 Qz9d.
Import Qz310 Qz248 Qz342 Qz6f Qz33f Qz8ba.
Import Qz8c5 Qz8c6 Qz8c7 Qz8be Qz8c0 Qz8c8 Qz885 Qz8c9 Qz1e3 Qz8b6 Qz89b.
Import Qz8d5 Qz8b2 Qzb0 Qz8b1 Qz8b4 Qz381 Qz432 Qz8a6.
Import Qz8d6.
Import Qz8db Qz8da Qz269 Qz3d3.
Import Qz8dd Qz8de Qz8d9 Qz8dc Qz8d2.
Import Qza02 Qza37 Qza35 Qz45e Qz81f Qz1bd Qzc4 Qz1e Qz1d6 Qz11 Qz45f Qz3d4 Qz12c Qz848 Qz26 Qz2ef Qz847.
Import SourceSemantics.
Import Qz422 Qza1c Qz8b3 Qza28 Qz1b8 Qz3d4 Qza25 Qz2bf Qz382 Qzed Qz2c1 Qz99 Qzfe.
Local Opaque guestAst guest_table evaluate.
Import Qza39 Qza43 Qz936 Qz754 Qz918 Qz8e9.
Import Qz2e9 Qz1a0 Qzb0 Qza44 Qza27 Qza19 Qz9d.
Import Qza45 Qza46 Qz61d.
Import Qz1e2 Qz423 Qz2c0 Qz407 Qzcc Qz9c9 Qzc7 Qz506.
Lemma return_pair_words {F}(s t:state 64 F)(x y:exp 64)ret:
(forall v,eval s x=Some v ->exists w,v=ValWord w) ->
(forall v,eval s y=Some v ->exists w,v=ValWord w) ->
evaluate(panLang.Return(panLang.RStruct[x;y]),s)=(Some(panSem.Return ret),t) ->
exists a b,ret=panSem.RStruct[ValWord a;ValWord b] /\t=empty_locals s.
Proof.
intros X Y;rewrite evaluate_eqn;cbn[evaluate_body eval extra.OPT_MMAP].
destruct(eval s x)as[v|]eqn:A;[|discriminate];destruct(eval s y)as[w|]eqn:B;[|discriminate].
destruct(X _ eq_refl)as(a & ->);destruct(Y _ eq_refl)as(b & ->);intros[= <- <-];exists a,b;auto.
Qed.
Import Qz93.
Theorem hashed_node_cache_miss_no_return {F} root(start s t:state 64 F) node ret:
mapped start ->reached root start(function_body guestFn_node_rlp)s ->has_word s(strlit "node")node ->
memory s node=panSem.Word(n2w 0) ->memory s(node+n2w 8)%w=panSem.Word(n2w 0) ->
evaluate(function_body guestFn_node_rlp,s)=(Some(panSem.Return ret),t) ->False.
Proof.
intros M At Nd EmptyTag EmptyCache E;pose proof(path_code _ _(proj1 M)_ _ At)as C.
destruct(declaration_return_frame _ _ _ _ _ _ _ _ _ At E)as(v & last & Read & _ & Site & Run & ->).
pose proof(node_field_value s node 8 (n2w 0) v Nd EmptyCache Read)as ->.
lazymatch type of Run with evaluate(Seq(If ?g ?early _) ?later,?st)=_=>set(entry:=st)in *;destruct(guarded_returns entry last g early later ret eq_refl Run)as(w & G & More)end.
assert(K:has_word entry(strlit "cached")(n2w 0))by reflexivity.
cbn[eval]in G;rewrite K in G;cbn[ValWord asm.word_cmp]in G;injection G as <-.

lazymatch type of More with context[evaluate(Seq ?test (Seq ?call ?end_),_)]=>
destruct(returning_sequence test _ entry last ret eq_refl More)as(u & Test & Tail) end.
assert(N:has_word entry(strlit "node")node)by(unfold entry,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Nd).
rewrite evaluate_eqn in Test;cbn[evaluate_body eval]in Test.
lazymatch type of Test with context[if is_wf_shape _ _ then ?x else None]=>change (if is_wf_shape (structs entry) One then x else None) with (eval entry(leaf_field 0)) in Test end.
destruct(eval entry(leaf_field 0))as[val|]eqn:ReadTag;[|discriminate Test].
assert(V:val=ValWord(n2w 0))by(apply(node_field_value entry node 0 _ val N);[rewrite(proj1 WORD_ADD_0);exact EmptyTag|exact ReadTag]).
rewrite V in Test.
change(evaluate(Call(Some(None,None))(strlit "mpt_fail")[panLang.Const(n2w 2)],entry)=(None,u))in Test.
rewrite evaluate_eqn in Test;cbn[evaluate_body]in Test;destruct(extra.OPT_MMAP _ _)eqn:A;[|discriminate Test].
change(code entry)with(code s)in Test;rewrite C in Test;unfold lookup_code in Test;rewrite mpt_fail_lookup in Test.
destruct(_ && _)%bool;[|discriminate Test];destruct(clock entry=?0);[discriminate Test|];rewrite fix_clock_evaluate in Test.
lazymatch type of Test with context[evaluate ?arg]=>destruct(evaluate arg)as[[r|]z]eqn:B end;[destruct r|];try discriminate Test;eapply raise_no_return;exact B.
Qed.
End Qz1396.

Module Qz1397.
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
Import Qzc4 Qz1e3.
Import Qzf Qzd Qzb Qz2c1 Qz1e Qzd5 Qz3d9 Qz3dd Qza2c Qz3d4 Qz3d3 Qzb0 Qz2c6 Qz96 Qz1d5 Qzb1.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qzb3e Qzb3d Qzb46 Qzb42 Qzb45 Qz12c Qz2c0 Qz8b Qz11 Qz22 Qz9b.
Import Qzb47 Qz6a6 Qz5cd Qz8e.

Import Qzb69 Qzb6f Qzb70 Qzb6d Qz936 Qz1a0 Qz428 Qzaf Qz3f0 Qz41e Qz3f5 Qz452 Qz1d0 Qz209 Qz63c Qz8b4 Qz41a Qzb68 Qz45e.
Import Parameters.
Import Qzb7b Qzb82 Qzb76 Qz8e9.
Import Qz2ef Qz1053 Qz91e Qz1395 Qzb98 Qzb5a.
Theorem witness_fill_separated_word {F}(s t:state 64 F)hp live kinds node ret:
mapped s ->guest_arenas s ->dv_pool s hp live kinds ->live node ->memory s node<>panSem.Word(n2w 0) ->
keccak_scratch_layout s sponge_state_address sponge_pad_address sponge_frontier ->
has_word s(strlit "node")node ->evaluate(function_body guestFn__node_rlp_fill,s)=(Some(panSem.Return ret),t) ->
forall a,w2n sponge_frontier<=w2n a ->w2n a+8<=w2n hp ->~live_node_cell live kinds a ->memory t a=memory s a.
Proof.
intros M Arena Pool In NonHash Lay Node Run.
pose proof Pool as(Hp & Blocks & Graph & Floor & _).
pose proof Arena as(p & fp & sp & (P & _) & _ & Cap & _);unfold heap_ptr_at in Hp;rewrite Hp in P;injection P as <-.
pose proof(dv_pool_begin s hp live kinds node M Pool Cap In NonHash Lay)as Input.
pose proof(proj1(Graph node In))as Tag;destruct(memory s node)as[k]eqn:Mem;change(k=trie_block_tag(kinds node))in Tag;subst k.
destruct(returning_resumable_fill_walk _ s s t node hp live kinds ret Input M Arena Hp Node Blocks In Mem ltac:(pose proof(Floor node In);pose proof(proj1 Blocks node In);lia) (reached_root _ _) Run)
as(fr & head & post & next & At & Loop & Stack & Next & Data & Cur & Child & Old & Exit & Ar & next' & Next' & Grow).
unfold heap_ptr_at in Next;rewrite Next in Next';injection Next' as <-.
pose proof(dv_pool_frame s head hp next live kinds Pool (proj1 Grow) Next Old)as PH.
assert(Frames:indexed_walk_frames head [fr] next live kinds).
{ pose proof Stack as(_ & Lo & _ & _ & _ & _ & End);change(w2n fr+48<=scratchEnd)in End.
split;[|intros p I;contradiction];split;[exact Lo|split;[unfold scratchEnd in End;change(dimword 64)with 18446744073709551616;lia|exists node,0;repeat first[assumption|split|lia]]]. }
pose proof(returning_witness_encoding_loop head post next fr [fr] live kinds (path_mapped _ _ _ _ M At) Ar Stack PH Frames
(reached_fill_sponge s head _ (proj1 M) At Lay) Loop)as Keep.
intros a A B C;rewrite Exit,(Keep a A ltac:(lia) C);exact(Old a B).
Qed.
End Qz1397.

Module Qz1398.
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
Import Qzc4 Qz1e3.
Import Qzf Qzd Qzb Qz2c1 Qz1e Qzd5 Qz3d9 Qz3dd Qza2c Qz3d4 Qz3d3 Qzb0 Qz2c6 Qz96 Qz1d5 Qzb1.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qzb3e Qzb3d Qzb46 Qzb42 Qzb45 Qz12c Qz2c0 Qz8b Qz11 Qz22 Qz9b.
Import Qzb47 Qz6a6 Qz5cd Qz8e.

Import Qzb69 Qzb6f Qzb70 Qzb6d Qz936 Qz1a0 Qz428 Qzaf Qz3f0 Qz41e Qz3f5 Qz452 Qz1d0 Qz209 Qz63c Qz8b4 Qz41a Qzb68 Qz45e.
Import Parameters.
Import Qzb7b Qzb82 Qzb76 Qz8e9.
Import Qz2ef Qz1053 Qz91e Qz1395 Qzb98 Qzb5a.
Import Qz1396 Qz1397 Qza47 Qz432 Qz382 Qzed ProtectedGlobal Qz258.
Theorem witness_node_rlp_words {F} root(start s t:state 64 F)hp live kinds node ret:
mapped start ->reached root start(function_body guestFn_node_rlp)s ->guest_arenas s ->
dv_pool s hp live kinds ->live node ->
has_word s(strlit "node")node ->keccak_scratch_layout s sponge_state_address sponge_pad_address sponge_frontier ->
evaluate(function_body guestFn_node_rlp,s)=(Some(panSem.Return ret),t) ->
exists ptr len next,ret=panSem.RStruct[ValWord ptr;ValWord len] /\heap_ptr_at t next /\
w2n hp<=w2n next<=w2n heap_limit /\keccak_scratch_layout t sponge_state_address sponge_pad_address sponge_frontier /\
forall a,w2n sponge_frontier<=w2n a ->w2n a+8<=w2n hp ->~live_node_cell live kinds a ->memory t a=memory s a.
Proof.
intros M At Arena Pool In Nd Layout Run.
pose proof Pool as(Hp & _);pose proof Arena as(h & fp & sp & (H & _) & _ & Cap & _);unfold heap_ptr_at in Hp;rewrite Hp in H;injection H as <-;change(w2n hp<=w2n heap_limit)in Cap.
destruct(returning_node_rlp_view_from root start s t node ret M At Nd Run)as(ptr & len & -> & Arms).
destruct Arms as[(Mem & G & D)|(en & z & rv & Ent & N & Same & Miss & Fill & Mem & G & D)].
- exists ptr,len,hp;split;[reflexivity|split;[unfold heap_ptr_at;now rewrite G|split;[lia|split;[unfold keccak_scratch_layout in *;now rewrite G|intros;now rewrite Mem]]]].
- pose proof(path_mapped _ _ _ _ M Ent)as Me.
assert(Floor:allocated_through(w2n hp)(globals en))by(rewrite Same;exists hp;repeat first[assumption|split|lia]).
destruct(credit_check_sound _ (unrelated_heap_floor _) _ (fill_floor_sound _) _ fill_floor_checked en z _ Me Floor Fill Logic.I)as(next & Hn & Grow & Bound).
assert(Lay:keccak_scratch_layout en sponge_state_address sponge_pad_address sponge_frontier)by(now rewrite Same).
assert(Tag:memory s node<>panSem.Word(n2w 0)).
{ intro T;rewrite Same in Miss;exact(hashed_node_cache_miss_no_return root start s t node _ M At Nd T Miss Run). }
assert(Keep:forall a,w2n sponge_frontier<=w2n a ->w2n a+8<=w2n hp ->~live_node_cell live kinds a ->memory z a=memory en a).
{ apply(witness_fill_separated_word en z hp live kinds node rv Me);try assumption;rewrite Same;assumption. }
exists ptr,len,next;split;[reflexivity|split;[unfold heap_ptr_at;now rewrite G|split;[lia|split]]].
+ unfold keccak_scratch_layout;rewrite G;destruct Lay as(St & Pad & A & P & H1 & H2).
split;[|split;[|auto]].
* rewrite(full_globals_sound _ _ (preserves_key_sound (strlit "keccak_st") 12)(function_body guestFn__node_rlp_fill)ltac:(vm_compute;reflexivity) en z _ (proj1 Me) Fill);exact St.
* rewrite(full_globals_sound _ _ (preserves_key_sound (strlit "keccak_pad") 12)(function_body guestFn__node_rlp_fill)ltac:(vm_compute;reflexivity) en z _ (proj1 Me) Fill);exact Pad.
+ intros a A B C;rewrite Mem,(Keep a A B C),Same;reflexivity.
Qed.
End Qz1398.

Module Qz1399.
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
Import Qzc4 Qz1e3.
Import Qzf Qzd Qzb Qz2c1 Qz1e Qzd5 Qz3d9 Qz3dd Qza2c Qz3d4 Qz3d3 Qzb0 Qz2c6 Qz96 Qz1d5 Qzb1.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qzb3e Qzb3d Qzb46 Qzb42 Qzb45 Qz12c Qz2c0 Qz8b Qz11 Qz22 Qz9b.
Import Qzb47 Qz6a6 Qz5cd Qz8e.

Import Qzb69 Qzb6f Qzb70 Qzb6d Qz936 Qz1a0 Qz428 Qzaf Qz3f0 Qz41e Qz3f5 Qz452 Qz1d0 Qz209 Qz63c Qz8b4 Qz41a Qzb68 Qz45e.
Import Parameters.
Import Qzb7b Qzb82 Qzb76 Qz8e9.
Import Qz2ef Qz1053 Qz91e Qz1395 Qzb98 Qzb5a.
Import Qzd4d Qza43 Qz422 Qz754 Qz1d1 Qza44 Qz2e9 Qz9d Qz42a Qz648 Qz432 Qza1c Qz8b3 Qz9c.
Theorem publish_digest_separated_word {F}(s t:state 64 F)a node dst len ret:
code s=guest_table ->keccak_scratch_layout s sponge_state_address sponge_pad_address sponge_frontier ->
has_word s(strlit "node")node ->has_word s(strlit "h")dst ->
eval s(RField 1(Var Local(strlit "r")))=Some(ValWord len) ->
a<>(node+n2w 24)%w ->w2n sponge_frontier<=w2n a ->w2n a+8<=w2n dst ->w2n dst+32<=dimword 64 ->
evaluate(publish_root_digest,s)=(Some(panSem.Return ret),t) ->
memory t a=memory s a.
Proof.
intros C (St & Pad & As & Ap & Rs & Rp) Node Dst Len AwayNode S Base Fit E.
change(evaluate(Seq(discard "keccak256"[RField 0(Var Local(strlit "r"));RField 1(Var Local(strlit "r"));Var Local(strlit "h")])
(Seq(panLang.Store(increment(strlit "node")(n2w 24))(Var Local(strlit "h")))(panLang.Return(Var Local(strlit "h")))),s)=(Some(panSem.Return ret),t))in E.
lazymatch type of E with evaluate(Seq ?p ?q,_)=_=>destruct(returning_sequence p q _ _ _ eq_refl E)as(u & Hash & Tail)end.
pose proof(discard_call_locals _ _ _ _ Hash)as Lu.
assert(Nu:has_word u(strlit "node")node)by(unfold has_word;rewrite Lu;exact Node).
assert(Du:has_word u(strlit "h")dst)by(unfold has_word;rewrite Lu;exact Dst).
destruct(return_after_store _ _ _ _ _ _ Tail)as(v & Store & Done).
destruct(stored_word u v _ (Var Local(strlit "h")) _ dst (increment_eval u _ _ _ Nu) Du Store)as(_ & W & Away).
destruct(store_keeps_bindings _ _ _ _ Store)as(Lv & Gv).
assert(Dv:eval v(Var Local(strlit "h"))=Some(ValWord dst))by(cbn[eval];rewrite Lv;exact Du).
destruct(encoding_return v t _ _ _ Dv Done)as[-> ->].

change(memory v a=memory s a);rewrite Away by exact AwayNode.
exact(keccak_preserves_low_cell s u (RField 0(Var Local(strlit "r")))(RField 1(Var Local(strlit "r")))(Var Local(strlit "h")) _ _ dst len a C St Pad Dst Len As Ap ltac:(lia) ltac:(lia) ltac:(lia) Fit Hash).
Qed.

Theorem allocate_digest_separated_word {F}(s t:state 64 F)a node hp ptr len ret:
code s=guest_table ->keccak_scratch_layout s sponge_state_address sponge_pad_address sponge_frontier ->
heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->has_word s(strlit "node")node ->
FLOOKUP(locals s)(strlit "r")=Some(panSem.RStruct[ValWord ptr;ValWord len]) ->
a<>(node+n2w 24)%w ->w2n sponge_frontier<=w2n a ->w2n a+8<=w2n hp ->
evaluate(allocate_root_digest,s)=(Some(panSem.Return ret),t) ->memory t a=memory s a.
Proof.
intros C (St & Pad & As & Ap & Rs & Rp) Hp Bound Node Pair AwayNode S Base E.
destruct(returned_bind_state _ _ _ _ _ _ _ _ E)as(vs & pc & ls & rt & rv & z & fin & [= <-] & L & Alloc & Tail & ->).
change(lookup_code(code s)(strlit "alloc")[ValWord(n2w 32)]=Some(pc,(ls,rt)))in L;rewrite C in L.
destruct(unary_entry_value _ _ _ _ _ _ _ _ alloc_lookup_fields L)as(arg & [= <-] & A & ->).
pose proof(evaluate_code_invariant _ _ _ _ Alloc)as Cz;pose proof(proj1(evaluate_invariants _ _ _ _ Alloc))as Dz.
destruct(heap_alloc_return (set_locals ls(dec_clock s)) z _ _ C A Alloc)as(p & Gp & Room & Limit & -> & Mem & Glob).
change(heap_ptr_at s p)in Gp;unfold heap_ptr_at in Gp,Hp;rewrite Hp in Gp;injection Gp as <-.
specialize(Room Bound);change(w2n hp+32<=w2n(heap_next hp(n2w 32)))in Room.
lazymatch type of Tail with evaluate(_,?st)=_=>set(en:=st)in * end.
assert(Scratch:keccak_scratch_layout en sponge_state_address sponge_pad_address sponge_frontier).
{ split;[change(FLOOKUP(globals z)(strlit "keccak_st")=Some(ValWord sponge_state_address));rewrite Glob,FLOOKUP_UPDATE;exact St|split;[change(FLOOKUP(globals z)(strlit "keccak_pad")=Some(ValWord sponge_pad_address));rewrite Glob,FLOOKUP_UPDATE;exact Pad|auto]]. }
assert(Nd:has_word en(strlit "node")node)by(unfold en,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Node).
assert(Len:eval en(RField 1(Var Local(strlit "r")))=Some(ValWord len))by(unfold en;cbn[eval set_var set_locals locals];rewrite FLOOKUP_UPDATE,Pair;reflexivity).
pose proof(publish_digest_separated_word en fin a node hp len ret (eq_trans Cz C) Scratch Nd eq_refl Len AwayNode S Base ltac:(pose proof(w2n_lt heap_limit);lia) Tail)as K.
change(memory fin a=memory s a);rewrite K;change(memory z a=memory s a);rewrite Mem;reflexivity.
Qed.
End Qz1399.

Module Qz139a.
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
Import Qzc4 Qz1e3.
Import Qzf Qzd Qzb Qz2c1 Qz1e Qzd5 Qz3d9 Qz3dd Qza2c Qz3d4 Qz3d3 Qzb0 Qz2c6 Qz96 Qz1d5 Qzb1.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qzb3e Qzb3d Qzb46 Qzb42 Qzb45 Qz12c Qz2c0 Qz8b Qz11 Qz22 Qz9b.
Import Qzb47 Qz6a6 Qz5cd Qz8e.

Import Qzb69 Qzb6f Qzb70 Qzb6d Qz936 Qz1a0 Qz428 Qzaf Qz3f0 Qz41e Qz3f5 Qz452 Qz1d0 Qz209 Qz63c Qz8b4 Qz41a Qzb68 Qz45e.
Import Parameters.
Import Qzb7b Qzb82 Qzb76 Qz8e9.
Import Qz2ef Qz1053 Qz91e Qz1395 Qzb98 Qzb5a.
Import Qzd4d Qza43 Qz422 Qz754 Qz1d1 Qza44 Qz2e9 Qz9d Qz42a Qz648 Qz432 Qza1c Qz8b3 Qz9c.
Import Qz1dd Qz61d Qz1398 Qz1399 Qzb6a.
Theorem witness_uncached_digest_words {F}(root:prog 64)(start s t:state 64 F)hp live kinds node ret:
mapped start ->reached root start node_hash_uncached s ->guest_arenas s ->dv_pool s hp live kinds ->
live node ->has_word s(strlit "node")node ->keccak_scratch_layout s sponge_state_address sponge_pad_address sponge_frontier ->
evaluate(node_hash_uncached,s)=(Some(panSem.Return ret),t) ->
forall a,w2n sponge_frontier<=w2n a ->w2n a+8<=w2n hp ->~live_node_cell live kinds a ->memory t a=memory s a.
Proof.
intros M At Arena Pool In Nd Layout E.
destruct(tail_binding_view _ _ _ _ _ _ _ _ _ _ At E)as(vs & pc & ls & rt & val & z & last & Args & Look & Enter & Run & _ & Site & Tail & ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite Nd in Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "node_rlp")=Some([(strlit "node",One)],(function_body guestFn_node_rlp,Comb[One;One])))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(path_code _ _(proj1 M)_ _ At),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Run with evaluate(_,?st)=_=>set(en:=st)in * end.
assert(N:has_word en(strlit "node")node)by(unfold en,has_word;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(witness_node_rlp_words root start en z hp live kinds node val M Enter Arena Pool In N Layout Run)as(ptr & len & next & -> & Hp & Grow & Scratch & First).
lazymatch type of Tail with evaluate(_,?st)=_=>set(after:=st)in * end.
assert(Na:has_word after(strlit "node")node)by(unfold after,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Nd).

intros a Lo Hi Apart.
assert(Away:a<>(node+n2w 24)%w).
{ intros ->;apply Apart;exists node;split;[exact In|].
pose proof Pool as(_ & Blocks & _);pose proof(proj1 Blocks node In);pose proof(trie_minimum_block(kinds node)).
rewrite frame_slot_offset;pose proof(w2n_lt hp);lia. }
change(memory last a=memory en a).
rewrite(allocate_digest_separated_word after last a node next ptr len ret (path_code _ _(proj1 M)_ _ Site) Scratch Hp (proj2 Grow) Na eq_refl Away Lo ltac:(lia) Tail).
exact(First a Lo Hi Apart).
Qed.
End Qz139a.

Module Qz139b.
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
Import Qzc4 Qz1e3.
Import Qzf Qzd Qzb Qz2c1 Qz1e Qzd5 Qz3d9 Qz3dd Qza2c Qz3d4 Qz3d3 Qzb0 Qz2c6 Qz96 Qz1d5 Qzb1.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qzb3e Qzb3d Qzb46 Qzb42 Qzb45 Qz12c Qz2c0 Qz8b Qz11 Qz22 Qz9b.
Import Qzb47 Qz6a6 Qz5cd Qz8e.

Import Qzb69 Qzb6f Qzb70 Qzb6d Qz936 Qz1a0 Qz428 Qzaf Qz3f0 Qz41e Qz3f5 Qz452 Qz1d0 Qz209 Qz63c Qz8b4 Qz41a Qzb68 Qz45e.
Import Parameters.
Import Qzb7b Qzb82 Qzb76 Qz8e9.
Import Qz2ef Qz1053 Qz91e Qz1395 Qzb98 Qzb5a.
Import Qzd4d Qza43 Qz422 Qz754 Qz1d1 Qza44 Qz2e9 Qz9d Qz42a Qz648 Qz432 Qza1c Qz8b3 Qz9c.
Import Qz1dd Qz61d Qz1398 Qz1399 Qzb6a.
Import Qz139a Qz2fc.
Theorem witness_node_hash_words {F}root(start s t:state 64 F)hp live kinds node ret:
mapped start ->reached root start(function_body guestFn_node_hash)s ->guest_arenas s ->dv_pool s hp live kinds ->
live node ->has_word s(strlit "node")node ->keccak_scratch_layout s sponge_state_address sponge_pad_address sponge_frontier ->
evaluate(function_body guestFn_node_hash,s)=(Some(panSem.Return ret),t) ->
forall a,w2n sponge_frontier<=w2n a ->w2n a+8<=w2n hp ->~live_node_cell live kinds a ->memory t a=memory s a.
Proof.
intros M At Arena Pool In Nd Lay E a A B C.
destruct(declaration_return_frame _ _ _ _ _ _ _ _ _ At E)as(v & last & Read & _ & Site & Run & ->).
destruct(memory s(node+n2w 24)%w)as[cached]eqn:Cell;pose proof(node_field_value s node 24 cached v Nd Cell Read)as ->.
lazymatch type of Run with evaluate(Seq ?p ?q,?st)=_=>set(en:=st)in *;set(test:=p)in * end.
assert(K:has_word en(strlit "cached")cached)by reflexivity.
destruct(decide(cached=n2w 0))as[->|Nonzero].
- assert(Skip:evaluate(test,en)=(None,en))by(unfold test;rewrite evaluate_eqn;cbn[evaluate_body eval];rewrite K;reflexivity).
assert(Next:reached root start node_hash_uncached en)by(eapply reached_child;[exact Site|apply seq_right_run;exact Skip]).
rewrite(evaluate_eqn(Seq _ _))in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate,Skip in Run.
exact(witness_uncached_digest_words root start en last hp live kinds node ret M Next Arena Pool In
ltac:(unfold en,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Nd) Lay Run a A B C).
- assert(Bd:bool_decide(cached=n2w 0)=false)by(destruct(bool_decide _)eqn:V;[apply bool_decide_spec in V;contradiction|reflexivity]).
assert(Done:evaluate(test,en)=(Some(panSem.Return(ValWord cached)),empty_locals en)).
{ unfold test;rewrite evaluate_eqn;cbn[evaluate_body eval];rewrite K;cbn[ValWord asm.word_cmp];rewrite Bd;cbn;rewrite evaluate_eqn;cbn[evaluate_body eval];rewrite K;reflexivity. }
rewrite(evaluate_eqn(Seq _ _))in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate,Done in Run;injection Run as _ <-;reflexivity.
Qed.
End Qz139b.

Module Qz139c.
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
Import Qzc4 Qz1e3.
Import Qzf Qzd Qzb Qz2c1 Qz1e Qzd5 Qz3d9 Qz3dd Qza2c Qz3d4 Qz3d3 Qzb0 Qz2c6 Qz96 Qz1d5 Qzb1.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qzb3e Qzb3d Qzb46 Qzb42 Qzb45 Qz12c Qz2c0 Qz8b Qz11 Qz22 Qz9b.
Import Qzb47 Qz6a6 Qz5cd Qz8e.

Import Qzb69 Qzb6f Qzb70 Qzb6d Qz936 Qz1a0 Qz428 Qzaf Qz3f0 Qz41e Qz3f5 Qz452 Qz1d0 Qz209 Qz63c Qz8b4 Qz41a Qzb68 Qz45e.
Import Parameters.
Import Qzb7b Qzb82 Qzb76 Qz8e9.
Import Qz2ef Qz1053 Qz91e Qz1395 Qzb98 Qzb5a.
Import Qz1396 Qz1397 Qza47 Qz432 Qz382 Qzed ProtectedGlobal Qz258.
Definition digest_floor_calls:=add_arena_routine (add_arena_routine fill_floor_calls (strlit "_node_rlp_fill")) (strlit "node_rlp").
Local Example digest_floor_check:arena_check digest_floor_calls(function_body guestFn_node_hash)=true.
Proof. vm_compute;reflexivity. Qed.
Theorem returning_digest_allocation {F}(s t:state 64 F)low ret:
mapped s ->allocated_through low(globals s) ->evaluate(function_body guestFn_node_hash,s)=(Some(panSem.Return ret),t) ->
allocated_through low(globals t).
Proof.
intros M A R;assert(Env:@credit_env(allocated_through low) F digest_floor_calls).
{ unfold digest_floor_calls;apply extend_credit_env;[apply unrelated_heap_floor|];apply extend_credit_env;[apply unrelated_heap_floor|apply fill_floor_sound]. }
exact(credit_check_sound _ (unrelated_heap_floor low) _ Env _ digest_floor_check s t _ M A R Logic.I).
Qed.
End Qz139c.

Module Qz139d.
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
Import Qzd Qzf Qz1e Qz2ef Qzb Qz1053 Qz91e Qzaf Qz428 Qz45e Qz432 Qz1394 Qz139b Qz139c.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Theorem witness_root_separated_words {F}(s t:state 64 F)h hp node dst live kinds floor (keep:word 64->Prop) ret:
mapped s ->guest_arenas s ->dv_pool s hp live kinds ->(node=n2w 0 \/ live node) ->
has_word s(strlit "m")h ->memory s h=Word node ->has_word s(strlit "out")dst ->w2n dst+32<=dimword 64 ->
keccak_scratch_layout s sponge_state_address sponge_pad_address sponge_frontier ->
allocated_through floor(globals s) ->
(forall a,keep a ->(w2n a+8<=w2n dst \/w2n dst+32<=w2n a) /\w2n sponge_frontier<=w2n a /\w2n a+8<=w2n hp /\~live_node_cell live kinds a) ->
evaluate(function_body guestFn_mpt_root,s)=(Some(panSem.Return ret),t) ->
allocated_through floor(globals t) /\forall a,keep a ->memory t a=memory s a.
Proof.
intros M Arena Pool Live Handle Root Out Fit Lay Alloc Sep E.
refine(returning_root_separated_copy s t dst ret (fun u=>allocated_through floor(globals u) /\forall a,keep a ->memory u a=memory s a)
(proj1 M) Out Fit _ _ (conj Alloc (fun _ _=>eq_refl)) E).
- intros before after Words G _ _ (A & Old);split;[now rewrite G|intros a K;rewrite Words by exact(proj1(Sep a K));exact(Old a K)].
- intros en fin value handle root At Hm R NZ N Same Run _.
unfold has_word in Handle,Hm;rewrite Handle in Hm;injection Hm as <-;rewrite Root in R;injection R as <-.
destruct Live as[Z|In];[contradiction|].
assert(Me:mapped en)by(exact(path_mapped _ _ _ _ M At)).
split.
+ apply(returning_digest_allocation en fin floor value Me);[rewrite Same;exact Alloc|exact Run].
+ intros a K;destruct(Sep a K)as(_ & A & B & C).
rewrite (witness_node_hash_words (function_body guestFn_mpt_root)s en fin hp live kinds node value M At
ltac:(rewrite Same;exact Arena) ltac:(rewrite Same;exact Pool) In N ltac:(rewrite Same;exact Lay) Run a A B C),Same;reflexivity.
Qed.
End Qz139d.

Module Qz139e.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1e Qzb Qzf Qzd Qz1a0 Qz1053 Qz91e Qzaf Qz428 Qz45e Qz432 Qz139d Qz134e Qz12e9 Qz1305 Qz1260 Qz125e Qz3c6 Qze32 Qze6a Qz133c Qza12 Qz819 Qza0c Qzb0 Qzb6a.
Open Scope N_scope.
Import Qz1248 Qz124a Qz12f1 Qz12dd Qz1265 Qz30f Qz1029 Qz1d0 Qz959 Qz95a Qz9b Qz509 Qz2ef.
Local Abbreviation replay:=(function_body guestFn_compute_state_root).
Local Abbreviation rootbody:=(function_body guestFn_mpt_root).
Local Example root_lookup:FLOOKUP guest_table(strlit "mpt_root")=
Some([(strlit "m",One);(strlit "out",One)],(rootbody,One)) /\evm_quiet_fn(strlit "mpt_root")=true.
Proof. vm_compute;split;reflexivity. Qed.
End Qz139e.

Module Qz139f.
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
Import Qzd Qzf Qz1d0 Qz248 Qz9b Qz428 Qz45e Qz15 Qz1e3 Qz1e.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qz459 Qz45d Qz428 Qz45f Qza Qz5ef Qz45c.
Import Qz469 Qz7cd Qz7ca Qzaf Qz7ad Qz5d5 Qz464.
Local Definition root_mark(p:prog 64):=match p with
|Dec k _ (panLang.Load _ _) (Seq (If _ _ _) (DecCall _ _ name _ _))=>bool_decide(k=strlit "root" /\name=strlit "node_hash")
|_=>false end.
Example early_root_exclusion:forallb(excluded_entry root_mark early_calls)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma skip_before_root {F} a b (s dest:state 64 F) p:
code s=guest_table ->excludes_site root_mark early_calls a=true ->root_mark p=true ->
reached(Seq a b)s p dest ->exists u,evaluate(a,s)=(None,u) /\reached b u p dest.
Proof.
intros C Early Mark Visit;destruct(reach_first _ _ _ _ Visit) as [(<- & <-)|(q & t & Edge & Tail)];[discriminate|].
inversion Edge;subst.
- pose proof(excluded_reach _ _ early_root_exclusion _ _ _ _ C Early Tail);congruence.
- eauto.
Qed.
Theorem source_root_workspace {F} (s u:state 64 F) p:mapped s ->base_addr s=n2w sourceBase ->
root_mark p=true ->reached Qz15.entry_call s p u ->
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
destruct(skip_before_root first_initializer _ entry u p C eq_refl Mark Tail) as (a & Mem & T1).
pose proof(evaluate_code_invariant _ _ _ _ Mem) as Ca;rewrite C in Ca.
destruct(skip_before_root sha_start _ a u p Ca eq_refl Mark T1) as (b & Sha & T2).
pose proof(evaluate_code_invariant _ _ _ _ Sha) as Cb;rewrite Ca in Cb.
destruct(skip_before_root sponge_start _ b u p Cb eq_refl Mark T2) as (c & Sponge & T3).
exact(fixed_runtime_scratch_layout entry a b c M Base Mem Sha Sponge p u T3).
Qed.

Local Example root_arena_exclusions:
forallb(excluded_entry root_mark arena_family)(functions guestAst)=true /\
forallb(excluded_entry root_mark init_only)(functions guestAst)=true.
Proof. vm_compute;split;reflexivity. Qed.
Theorem reached_root_resources {F}(start s:state 64 F):
mapped start ->base_addr start=n2w sourceBase ->unpaired_releases_from Qz15.entry_call start 0 ->
saved_pair_words Qz15.entry_call start 0 ->reached Qz15.entry_call start(function_body guestFn_mpt_root)s ->
guest_arenas s /\keccak_scratch_layout s sponge_state_address sponge_pad_address sponge_frontier.
Proof.
intros M B U P R;split;[|exact(source_root_workspace start s (function_body guestFn_mpt_root) M B eq_refl R)].
destruct root_arena_exclusions as(A & I).
refine(paired_source_arena root_mark start s (function_body guestFn_mpt_root) 0 A I eq_refl eq_refl _ _ _ M B U P eq_refl R (N.le_0_l _)).
- vm_compute;reflexivity.
- intros tag;destruct tag;reflexivity.
- intros tag tail;destruct tag;reflexivity.
Qed.
End Qz139f.

Module Qz13a0.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1e Qzb Qzf Qzd Qz1a0 Qz1053 Qz91e Qzaf Qz428 Qz45e Qz432 Qz139d Qz134e Qz12e9 Qz1305 Qz1260 Qz125e Qz3c6 Qze32 Qze6a Qz133c Qza12 Qz819 Qza0c Qzb0 Qzb6a.
Open Scope N_scope.
Import Qz1248 Qz124a Qz12f1 Qz12dd Qz1265 Qz30f Qz1029 Qz1d0 Qz959 Qz95a Qz9b Qz509 Qz2ef.
Local Abbreviation replay:=(function_body guestFn_compute_state_root).
Local Abbreviation rootbody:=(function_body guestFn_mpt_root).
Local Example root_lookup:FLOOKUP guest_table(strlit "mpt_root")=
Some([(strlit "m",One);(strlit "out",One)],(rootbody,One)) /\evm_quiet_fn(strlit "mpt_root")=true.
Proof. vm_compute;split;reflexivity. Qed.
Import Qz139e Qz12ed Qz12ee Qz12ef.
End Qz13a0.

Module Qz13a1.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1e Qzb Qzf Qzd Qz1a0 Qz1053 Qz91e Qzaf Qz428 Qz45e Qz432 Qz139d Qz134e Qz12e9 Qz1305 Qz1260 Qz125e Qz3c6 Qze32 Qze6a Qz133c Qza12 Qz819 Qza0c Qzb0 Qzb6a.
Open Scope N_scope.
Import Qz1248 Qz124a Qz12f1 Qz12dd Qz1265 Qz30f Qz1029 Qz1d0 Qz959 Qz95a Qz9b Qz509 Qz2ef.
Local Abbreviation replay:=(function_body guestFn_compute_state_root).
Local Abbreviation rootbody:=(function_body guestFn_mpt_root).
Local Example root_lookup:FLOOKUP guest_table(strlit "mpt_root")=
Some([(strlit "m",One);(strlit "out",One)],(rootbody,One)) /\evm_quiet_fn(strlit "mpt_root")=true.
Proof. vm_compute;split;reflexivity. Qed.
Import Qz139e Qz12ed Qz12ee Qz12ef.
Import Parameters.
Import Qz12dc Qz139f Qz13a0 Qz15 Qz7ad Qz7ca Qz1e3.
End Qz13a1.

Module Qz13a2.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qz12a6 Qz1284 Qz1282 Qz12a5 Qz1d0 Qz1dd Qz1029 Qz1e Qz15 Qz1e3 Qz30f Qzf Qzd Qz1038 Qz953 Qzb1 Qza0 Qz124f Qz22 Qz102a Qz1283 Qz125c Qzb.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Local Abbreviation replay:=(function_body guestFn_compute_state_root).
Import Qz12a7 Qz1366 Qz1367 Qz135f Qz1363 Qz136a Qz12d4 Qz136c Qzfc9 Qz12ef Qz12d3 Qz87e Qz7ad Qz7ca Qz45e Qz8a6 Qz993 Qz377 Qz8a5 Qzc14 Qz1247.
Import Qz8b4.
Import Qz136e Qz1371 Qz12d7 Qza12 Qz30c.
Import Qz1372 Qz1373 Qz1374 Qz12ec Qz124a Qzebb Qz1a0 Qz133c Qz12e9 Qz1305 Qz1260 Qz9b Qz127e Qze32.
Import Qzd81.
Import Qz2ef.
Theorem account_digest_from_prior_history {F}(start en caller:state 64 F) (cache roots upper ws:word 64) lo hi protect ls rt:
mapped start ->base_addr start=n2w sourceBase ->checked_live_saved_pairs start ->(forall key,List.In key root_constants ->global_word start key) ->
unpaired_releases_from Qz15.entry_call start 0 ->saved_pair_words Qz15.entry_call start 0 ->reached Qz15.entry_call start replay en ->
w2n upper<=w2n cache ->w2n sponge_frontier<=lo ->w2n sponge_frontier+16<=w2n ws ->heap_ptr_at en cache ->w2n cache<=w2n heap_limit ->w2n ws+8<=w2n cache ->hi<=w2n ws ->
FLOOKUP(globals en)(strlit "ws")=Some(ValWord ws) ->registered_witness_layout start en ws lo hi ->
(forall s,lreach replay en account_tail s ->has_word s(strlit "cache")cache) ->has_word caller(strlit "new_roots")roots ->
(forall out,FLOOKUP(globals(startup_mpt_state start))(strlit "mpt_hash_scratch")=Some(ValWord out) ->key_workspace_end out<=w2n cache) ->w2n cache<=w2n roots ->
(forall ptr,FLOOKUP(globals(startup_mpt_state start))(strlit "mpt_nib_scratch")=Some(ValWord ptr) ->w2n ptr+64<=w2n cache) ->
(forall x,lreach replay en account_cache_item x ->clock caller<clock x ->exists row,has_word x(strlit "sw")(table_address row) /\reusable_instance_ready x cache row /\table_bytes row=20) ->
(forall st,lreach replay en account_constructor st ->clock caller<clock st ->replay_registry_interval en ws hi st /\replay_table_pair cache roots protect st) ->
lreach replay en account_digest_site caller ->Qz1d0.entry_call caller(strlit "mpt_root")[Var Local(strlit "state_mpt");Var Local(strlit "out")](function_body guestFn_mpt_root)ls rt ->
let body:=set_locals ls(dec_clock caller)in
exists h hp out root live kinds,has_word body(strlit "m")h /\witness_path_graph_at body h hp out root(n2w 1)live kinds /\
(forall n,live n ->w2n upper<=w2n n) /\forall row,truncate_row body hp row ->(table_address row=cache \/has_word caller(strlit "new_roots")(table_address row)) ->
forall w,replay_trie_cells body h hp root(n2w 1)live kinds w ->table_cell_away hp row w.
Proof.
intros M B Sites Constants P S En U Floor Space Hp Lim Fit Hi Ws Layout Cache Roots Scratch Order Nib Items History At Enter body.
destruct(account_digest_reached_operation en caller At)as(s & Visit & Path & Mark).
pose proof(path_clock_bound _ _ _ _ (lreach_reached _ _ _ _ Path))as Time.
destruct(account_tail_from_constructor_history start en s cache roots upper ws lo hi protect M B P S En U Floor Space Hp Lim Fit Hi Ws Layout Visit
(fun st Make Prior=>History st Make ltac:(lia)))as(h & out & Handle & Hash & Graph).
pose proof(account_operation_from_prior_items start en s caller cache roots upper h out(n2w 1) _ M B Sites Constants P S En Visit Handle(Cache s Visit)(Scratch out Hash)Order ltac:(lia)Nib Items Graph Path Mark)as Done.
assert(H:has_word caller(strlit "state_mpt")h)by(unfold has_word;rewrite(lreach_lkeep _ _ _ _ _ (proj2 ProofBatch0064.Qz12a7.account_checked)Path);exact Handle).
destruct(account_digest_opens_rows en caller cache roots upper h out _ ls rt(path_mapped _ _ _ _ M En)At eq_refl Roots H Done Enter)as(hp & root & live & kinds & Arg & G & Ns & Away).
exists h,hp,out,root,live,kinds;exact(conj Arg(conj G(conj Ns Away))).
Qed.
End Qz13a2.

Module Qz13a3.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qz12a6 Qz1284 Qz1282 Qz12a5 Qz1d0 Qz1dd Qz1029 Qz1e Qz15 Qz1e3 Qz30f Qzf Qzd Qz1038 Qz953 Qzb1 Qza0 Qz124f Qz22 Qz102a Qz1283 Qz125c Qzb.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Local Abbreviation replay:=(function_body guestFn_compute_state_root).
Import Qz12a7 Qz1366 Qz1367 Qz135f Qz1363 Qz136a Qz12d4 Qz136c Qzfc9 Qz12ef Qz12d3 Qz87e Qz7ad Qz7ca Qz45e Qz8a6 Qz993 Qz377 Qz8a5 Qzc14 Qz1247.
Import Qz8b4.
Import Qz136e Qz1371 Qz12d7 Qza12 Qz30c.
Import Qz1372 Qz1373 Qz1374 Qz12ec Qz124a Qzebb Qz1a0 Qz133c Qz12e9 Qz1305 Qz1260 Qz9b Qz127e Qze32.
Import Qzd81.
Import Qz1393 Qz138f Qz12b3 Qz12b1 Qz137c Qz13a1 Qz13a2 Qz1265.
Local Definition root_call(p:prog 64):=match p with Call _ f _|DecCall _ _ f _ _=>bool_decide(f=strlit "mpt_root")|_=>false end.
Local Example root_sites:List.filter root_call(subs replay)=[Qz138f.digest;account_digest_site].
Proof. vm_compute;reflexivity. Qed.
Import Qz2ef.
Theorem replay_digest_from_prior_history {F}(start en caller:state 64 F) (cache roots upper ws:word 64) lo hi protect p args ls rt:
mapped start ->base_addr start=n2w sourceBase ->checked_live_saved_pairs start ->(forall key,List.In key root_constants ->global_word start key) ->
unpaired_releases_from Qz15.entry_call start 0 ->saved_pair_words Qz15.entry_call start 0 ->reached Qz15.entry_call start replay en ->
w2n upper<=w2n cache ->w2n sponge_frontier<=lo ->w2n sponge_frontier+16<=w2n ws ->heap_ptr_at en cache ->w2n cache<=w2n heap_limit ->w2n ws+8<=w2n cache ->hi<=w2n ws ->
FLOOKUP(globals en)(strlit "ws")=Some(ValWord ws) ->registered_witness_layout start en ws lo hi ->
(forall s,lreach replay en account_tail s ->has_word s(strlit "cache")cache) ->has_word caller(strlit "new_roots")roots ->
(forall out,FLOOKUP(globals(startup_mpt_state start))(strlit "mpt_hash_scratch")=Some(ValWord out) ->key_workspace_end out<=w2n cache) ->w2n cache<=w2n roots ->
(forall ptr,FLOOKUP(globals(startup_mpt_state start))(strlit "mpt_nib_scratch")=Some(ValWord ptr) ->w2n ptr+64<=w2n cache) ->
(forall x,lreach replay en account_cache_item x ->clock caller<clock x ->exists row,has_word x(strlit "sw")(table_address row) /\reusable_instance_ready x cache row /\table_bytes row=20) ->
(forall st,lreach replay en account_constructor st ->clock caller<clock st ->replay_registry_interval en ws hi st /\replay_table_pair cache roots protect st) ->
(forall st,lreach replay en storage_handle_binding st ->clock caller<clock st ->replay_registry_interval en ws hi st /\replay_table_pair cache roots protect st) ->
lreach replay en p caller ->calls_here p(strlit "mpt_root")args ->Qz1d0.entry_call caller(strlit "mpt_root")args(function_body guestFn_mpt_root)ls rt ->
let body:=set_locals ls(dec_clock caller)in
exists h hp out root sec live kinds,has_word body(strlit "m")h /\witness_path_graph_at body h hp out root sec live kinds /\
(forall n,live n ->w2n upper<=w2n n) /\forall row,truncate_row body hp row ->(table_address row=cache \/has_word caller(strlit "new_roots")(table_address row)) ->
forall w,replay_trie_cells body h hp root sec live kinds w ->table_cell_away hp row w.
Proof.
intros M B Sites Constants P S En U Floor Space Hp Lim Fit Hi Ws Layout Cache Roots Scratch Order Nib Items History Storage At Here Enter body.
assert(Mark:root_call p=true)by(destruct p;cbn[calls_here]in Here;try contradiction;destruct Here as[-> _];reflexivity).
assert(In:List.In p(List.filter root_call(subs replay)))by(apply filter_In;split;[exact(lreach_sub _ _ _ _ At)|exact Mark]).
rewrite root_sites in In;destruct In as[<-|[<-|[]]];destruct Here as(_ & <-).
- destruct(storage_digest_with_prior_pair start en caller ws cache lo hi cache roots upper protect U ltac:(lia) ltac:(lia) M B P S Sites En Floor Space Hp Lim Fit Hi Ws Layout At Storage)
as(h & hp & out & root & live & kinds & H & G & Ns & Away).
pose proof(lreach_code _ _ _ _ (proj1(path_mapped _ _ _ _ M En))At)as C.
destruct(checked_scalar_call_argument caller _ _ _ ls rt _ _ _ 0%nat _ _ C Enter ProofBatch0065.Qz1374.root_decl eq_refl eq_refl)as(w & _ & Ev & Arg).
change(has_word caller(strlit "mpt")w)in Ev;unfold has_word in Ev,H;rewrite H in Ev;injection Ev as <-.
exists h,hp,out,root,(n2w 1),live,kinds;split;[exact Arg|split;[exact G|split;[exact Ns|]]].
intros row Row Cases x In;apply(Away row (proj1(truncate_row_frame body caller hp row eq_refl Row)));[destruct Cases as[Eq|Local];[auto|right;unfold has_word in Local,Roots;rewrite Roots in Local;now injection Local]|exact In].
- destruct(account_digest_from_prior_history start en caller cache roots upper ws lo hi protect ls rt M B Sites Constants P S En U Floor Space Hp Lim Fit Hi Ws Layout Cache Roots Scratch Order Nib Items History At Enter)
as(h & hp & out & root & live & kinds & Arg & G & Ns & Away);exists h,hp,out,root,(n2w 1),live,kinds;exact(conj Arg(conj G(conj Ns Away))).
Qed.
End Qz13a3.

Module Qz13a4.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1e Qzb Qzf Qzd Qz1a0 Qz1053 Qz91e Qzaf Qz428 Qz45e Qz432 Qz139d Qz134e Qz12e9 Qz1305 Qz1260 Qz125e Qz3c6 Qze32 Qze6a Qz133c Qza12 Qz819 Qza0c Qzb0 Qzb6a.
Open Scope N_scope.
Theorem witness_root_preserves_row {F}(s t:state 64 F)h hp out root sec live kinds row fence dst ret:
mapped s ->guest_arenas s ->witness_path_graph_at s h hp out root sec live kinds ->
has_word s(strlit "m")h ->has_word s(strlit "out")dst ->w2n dst+32<=dimword 64 ->
keccak_scratch_layout s sponge_state_address sponge_pad_address sponge_frontier ->
allocated_through(w2n fence)(globals s) ->truncate_row s fence row ->
w2n sponge_frontier<=w2n(table_address row) ->
(forall x,replay_trie_cells s h hp root sec live kinds x ->table_cell_away hp row x) ->
(forall b n a,instance_segments row b n ->contained_word b n a ->w2n a+8<=w2n dst \/w2n dst+32<=w2n a) ->
evaluate(function_body guestFn_mpt_root,s)=(Some(panSem.Return ret),t) ->
allocated_through(w2n fence)(globals t) /\truncate_row t fence row.
Proof.
intros M Arena Graph H Out Fit Lay Alloc Row Low Apart Outside E.
destruct Graph as(Hp & _ & _ & _ & _ & _ & Blocks & Floor & (Data & _) & (Root & _) & Live & _).
assert(Pool:dv_pool s hp live kinds)by(apply dv_pool_memory;exact(conj Hp(conj Blocks(conj Floor Data)))).
pose proof Alloc as(top & Top & Bound & _);unfold heap_ptr_at in Hp;rewrite Hp in Top;injection Top as <-.
set(keep:=fun a=>exists b n,instance_segments row b n /\contained_word b n a).
destruct(witness_root_separated_words s t h hp root dst live kinds (w2n fence) keep ret M Arena Pool Live H Root Out Fit Lay Alloc
ltac:(intros a(b & n & Seg & Cell);destruct(replay_segment_interval s fence row b n a(proj1 Row)Seg Cell);split;[exact(Outside b n a Seg Cell)|split;[lia|split;[lia|exact(cache_segment_outside_live s h hp root sec live kinds row b n a Blocks Apart Seg Cell)]]]) E)as(Final & Words).
destruct(evaluate_invariants _ _ _ _ E)as(D & _ & Byte & _).
split;[exact Final|apply(truncate_row_segments s t fence row Row D Byte)].
intros b n a Seg Cell;apply Words;exists b,n;auto.
Qed.
End Qz13a4.

Module Qz13a5.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1e Qzb Qzf Qzd Qz1a0 Qz1053 Qz91e Qzaf Qz428 Qz45e Qz432 Qz139d Qz134e Qz12e9 Qz1305 Qz1260 Qz125e Qz3c6 Qze32 Qze6a Qz133c Qza12 Qz819 Qza0c Qzb0 Qzb6a.
Open Scope N_scope.
Import Qz13a4 Qz12ec Qz1321 Qz12ed Qz1338 Qz1029 Qz30f Qz1d0 Qz2ef.
Local Abbreviation replay:=(function_body guestFn_compute_state_root).
Import Qz132b Qz12eb Qz123d Qz12ef.
Import Qz139e Qz12f1 Qz12ee Qz13a0 Qz1265 Qz12dd Qz124a Qz1323.
Import Qz9b.
Theorem replay_digest_resident_frame {F}(en gate caller t:state 64 F)cache roots upper external hi bound p args ls rt ret:
mapped en ->has_word en(strlit "out")external ->w2n external+32<=w2n cache ->w2n cache<=w2n roots ->
placed_lexical_buffer en(strlit "out")32(w2n upper) ->allocated_through(w2n upper)(globals en) ->w2n sponge_frontier<=hi ->hi<=w2n cache ->
lreach replay en after_root_table gate ->has_word gate(strlit "new_roots")roots ->lreach after_root_table gate p caller ->calls_here p(strlit "mpt_root")args ->
Qz1d0.entry_call caller(strlit "mpt_root")args(function_body guestFn_mpt_root)ls rt ->
let body:=set_locals ls(dec_clock caller)in
evaluate(function_body guestFn_mpt_root,body)=(Some(panSem.Return ret),t) ->
(forall q st,lreach after_root_table gate q st ->clock t<clock st ->replay_table_pair cache roots(old_cache_words cache)st) ->
guest_arenas body ->keccak_scratch_layout body sponge_state_address sponge_pad_address sponge_frontier ->
(exists h hp scratch root sec live kinds,has_word body(strlit "m")h /\witness_path_graph_at body h hp scratch root sec live kinds /\
(forall n,live n ->w2n upper<=w2n n) /\forall row,truncate_row body hp row ->(table_address row=cache \/has_word caller(strlit "new_roots")(table_address row)) ->
forall x,replay_trie_cells body h hp root sec live kinds x ->table_cell_away hp row x) ->
bounded_replay_tables cache roots(old_cache_words cache)bound caller ->replay_registry_interval en upper hi caller ->
bounded_replay_tables cache roots(old_cache_words cache)bound t /\replay_registry_interval en upper hi t.
Proof.
intros M External Gap Order Placed Init Low Floor Begin Roots At Here Enter body Run Prior Arena Layout (h & hp & scratch & root & sec & live & kinds & Handle & Graph & Nodes & Cells) (Alloc & a & b & A & B & X & Y & R & Q & Apart & P) (Reg & Old).
pose proof(ProofBatch0064.Qz12ef.lexical_compose _ _ _ _ _ _ Begin At)as Full.
assert(Ms:mapped body)by exact(path_mapped _ _ _ _ M(lreach_reached _ _ _ _ Full)).
pose proof(evaluate_clock _ _ _ _ Run)as Time;change(clock t<=clock caller-1)in Time.
destruct(replay_root_table_destination en gate caller cache roots external (old_cache_words cache)(clock t)p args (function_body guestFn_mpt_root) ls rt M External Gap Order Begin At Here Enter ltac:(lia)Prior)as(dst & _ & Out & Fit & Away).
destruct Alloc as(top & Pt & Grow & Cap);pose proof(proj1 Graph)as Hg;unfold heap_ptr_at in Hg;change(FLOOKUP(globals caller)(strlit "heap_ptr")=Some(ValWord hp))in Hg;rewrite Hg in Pt;injection Pt as <-.
split.
- assert(Keep:forall row,truncate_row caller bound row ->(table_address row=cache \/table_address row=roots) ->allocated_through(w2n bound)(globals t) /\truncate_row t bound row).
{ intros row Row Tag;pose proof(truncate_row_frame caller body bound row eq_refl Row)as Rb.
eapply(witness_root_preserves_row body t h hp scratch root sec live kinds row bound dst ret Ms Arena Graph Handle Out Fit Layout ltac:(exists hp;exact(conj Hg(conj Grow Cap)))Rb ltac:(destruct Tag as[->| ->];lia)).
- apply(Cells _ (cache_heap_advance body bound hp row Rb Grow));destruct Tag as[E|E];[auto|right;rewrite E;exact(root_table_local gate caller roots p Roots At)].
- exact(fun base n w=>Away bound row base n w(proj1 Row)Tag).
- exact Run. }
destruct(Keep a R(or_introl A))as(Next & First);pose proof(proj2(Keep b Q(or_intror B)))as Second.
split;[exact Next|exists a,b;repeat first[assumption|split]].
- destruct(replay_root_buffer en caller(w2n upper)p args(proj1 M)Init Placed Full Here)as(addr & ex & Field & Addr & Fresh & Extent).
destruct(checked_scalar_call_argument caller _ _ _ ls rt _ _ _ 1%nat _ ex(proj1 Ms)Enter(proj1 Qz139e.root_lookup)eq_refl Field)as(actual & _ & Ev & Local).
rewrite Addr in Ev;injection Ev as <-;unfold has_word in Out,Local;rewrite Out in Local;injection Local as <-.
destruct Graph as(_ & _ & _ & _ & _ & _ & Blocks & Fd & (Data & _) & (Root & _) & Live & _).
assert(Pool:dv_pool body hp live kinds)by(apply dv_pool_memory;exact(conj Hg(conj Blocks(conj Fd Data)))).
pose proof Reg as(top & Hreg & Bound & _);rewrite Hg in Hreg;injection Hreg as <-.
destruct(witness_root_separated_words body t h hp root dst live kinds(w2n upper)(fun a=>hi<=w2n a /\w2n a+8<=w2n upper)ret Ms Arena Pool Live Handle Root Out ltac:(pose proof(w2n_lt heap_limit);lia)
Layout Reg ltac:(intros w(L & U);split;[left;lia|split;[lia|split;[lia|intros(n & In & Offset);specialize(Nodes n In);lia]]]) Run)as(Next & W).
split;[exact Next|intros w L U;rewrite(W w(conj L U));exact(Old w L U)].
Qed.
End Qz13a5.

Module Qz13a6.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz123b Qz1bd Qz199 Qzb Qz1e Qz9b Qzf Qzd Qz99 Qz1a0 Qz1dd Qz2c1 Qza0 Qzb0.
Import Parameters.
Import Qz1250 Qz1247 Qz12d6 Qz12d7 Qz124f Qz124e Qz124a Qz12d4 Qz12ea Qz12eb Qz12a5 Qze32 Qz123c Qz819 Qza12 Qzd81 Qz1265 Qz2ef Qz1e3 Qz15 Qz30f Qz1d0 Qz1029 Qz125c Qz248.
Open Scope N_scope.
Import Qz12ec Qz12ee Qz12ed Qz12ef Qz79e Qz432 Qzdff Qze6a.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz131c Qz131e Qz1322 Qz1321 Qz1320 Qz102a.
Local Abbreviation replay:=(function_body guestFn_compute_state_root).
Import Qz1323.
Import Qz1375 Qz1379 Qz138b Qzebb Qz12b3 Qz137c Qz12a8 Qz12a7 Qz1284 Qz12b0 Qz138c Qz1282 Qz132b Qz7ad Qz7ca Qz45e Qz8a6 Qz377 Qz993 Qz87e Qz8b4.
Import Qz13a3 Qz13a5 Qz1338 Qz139f Qz12dd Qz1265 Qz1374 Qzc14 Qz1e2.
Import Qz12dc.
Theorem replay_digest_from_prior_calls {F}(start en copied gate caller last:state 64 F)cache roots upper bs row storage ws lo hi bound external p args pc ls rt ret:
mapped start ->base_addr start=n2w sourceBase ->(forall key,List.In key root_constants ->global_word start key) ->
unpaired_releases_from Qz15.entry_call start 0 ->saved_pair_words Qz15.entry_call start 0 ->checked_live_saved_pairs start ->reached Qz15.entry_call start replay en ->
heap_ptr_at en cache ->aligned 3 cache ->w2n cache<=w2n heap_limit ->reusable_instance_ready en cache row ->
FLOOKUP(globals en)(strlit "bs")=Some(ValWord bs) ->leaf_table_slot en bs 72(table_address row) ->w2n bs+40<=w2n cache ->
leaf_table_slot en bs 32(table_address storage) ->w2n upper<=w2n cache ->reusable_instance_ready en upper storage ->table_bytes storage=20 ->
registered_witness_layout start en ws lo hi ->hi<=w2n(table_address storage) ->hi<=w2n ws ->w2n ws<=w2n upper ->w2n ws+8<=w2n cache ->
w2n sponge_frontier<=lo ->w2n sponge_frontier+16<=w2n ws ->FLOOKUP(globals en)(strlit "ws")=Some(ValWord ws) ->
lchild replay en after_cache_copy copied ->lchild after_cache_copy copied after_root_table gate ->
has_word copied(strlit "cache")cache ->has_word gate(strlit "new_roots")roots ->w2n cache<=w2n roots ->
has_word en(strlit "out")external ->w2n external+32<=w2n cache ->placed_lexical_buffer en(strlit "out")32(w2n upper) ->
lreach after_root_table gate p caller ->calls_here p(strlit "mpt_root")args ->Qz1d0.entry_call caller(strlit "mpt_root")args pc ls rt ->
evaluate(pc,set_locals ls(dec_clock caller))=(Some(panSem.Return ret),last) ->
(forall q st,lreach after_root_table gate q st ->clock last<clock st ->replay_tables_and_source en cache roots upper hi st) ->
bounded_replay_tables cache roots(old_cache_words cache)bound caller ->replay_registry_interval en upper hi caller ->
bounded_replay_tables cache roots(old_cache_words cache)bound last /\replay_registry_interval en upper hi last.
Proof.
intros M B Constants P S Sites En Hp Al Lim Row Bs Slot Fit Sw Upper Ready Width Layout Floor Hi Older Space Low Sspace Ws Copy New Cache Roots Order External Gap Placed At Here Enter Run History Tables Reg.
pose proof(lrs _ _ _ _ _ _(lr0 _ _)Copy)as First;pose proof(lrs _ _ _ _ _ _(lr0 _ _)New)as Second.
pose proof(ProofBatch0064.Qz12ef.lexical_compose _ _ _ _ _ _ First (ProofBatch0064.Qz12ef.lexical_compose _ _ _ _ _ _ Second At))as All.
assert(Time:clock last<clock caller)by(pose proof Enter as(vs & _ & _ & Tick);pose proof(evaluate_clock _ _ _ _ Run);cbn[set_locals dec_clock set_clock clock]in *;lia).
assert(Prior:forall q st,q<>replay ->q<>after_cache_copy ->lreach replay en q st ->clock last<clock st ->replay_tables_and_source en cache roots upper hi st).
{ intros q st D1 D2 Path T;exact(History q st(replay_suffix_at en copied gate st q Copy New D1 D2 Path)T). }
pose proof Layout as(Sp & _ & _ & Nib & Hash & _).
assert(Below:forall out,FLOOKUP(globals(startup_mpt_state start))(strlit "mpt_hash_scratch")=Some(ValWord out) ->key_workspace_end out<=hi)by(intros out H;specialize(Hash out H);unfold key_workspace_end;lia).
assert(Items:forall x,lreach replay en account_cache_item x ->clock caller<clock x ->exists r,has_word x(strlit "sw")(table_address r) /\reusable_instance_ready x cache r /\table_bytes r=20).
{ intros x Item When;destruct(Prior account_cache_item x ltac:(discriminate) ltac:(discriminate) Item ltac:(lia))as(_ & Words).
destruct(replay_item_from_interval en x cache upper bs row storage hi _ (path_mapped _ _ _ _ M En)Hp Al Lim Row Bs Slot Fit Sw Upper Ready Floor (or_introl eq_refl)Item Words)as(Local & Data).
exists storage;exact(conj Local(conj Data Width)). }
assert(Constructor:forall x,lreach replay en account_constructor x ->clock caller<clock x ->replay_registry_interval en ws hi x /\replay_table_pair cache roots(old_cache_words cache)x).
{ intros x Make When;destruct(Prior account_constructor x ltac:(discriminate) ltac:(discriminate) Make ltac:(lia))as(Pair & (top & Htop & Grow & Cap) & Words).
split;[split;[exists top;split;[exact Htop|lia]|intros w L U;exact(Words w L ltac:(lia))]|exact Pair]. }
assert(Storage:forall x,lreach replay en storage_handle_binding x ->clock caller<clock x ->replay_registry_interval en ws hi x /\replay_table_pair cache roots(old_cache_words cache)x).
{ intros x Make When;destruct(Prior storage_handle_binding x ltac:(discriminate) ltac:(discriminate) Make ltac:(lia))as(Pair & (top & Htop & Grow & Cap) & Words).
split;[split;[exists top;split;[exact Htop|lia]|intros w L U;exact(Words w L ltac:(lia))]|exact Pair]. }
pose proof(reached_trans _ _ _ _ _ _ En(lreach_reached _ _ _ _ All))as Actual.
pose proof(path_code _ _ (proj1 M) _ _ Actual)as C;pose proof Enter as(vs & _ & Lookup & _).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ C ProofBatch0065.Qz1374.root_decl Lookup)as ->.
pose proof(entry_reached _ _ _ _ _ _ _ _ _ Actual Here Enter)as Act.
destruct(reached_root_resources start _ M B P S Act)as(Arena & Lay).
pose proof(replay_digest_from_prior_history start en caller cache roots upper ws lo hi(old_cache_words cache)p args ls rt M B Sites Constants P S En Upper Low Sspace Hp Lim Space Hi Ws Layout
(fun s Path=>replay_cache_local copied s cache account_tail Cache(fixed_binding_tail _ _ _ _ _ en copied s account_tail Copy ltac:(discriminate) Path))
(root_table_local gate caller roots p Roots At) (fun out H=>N.le_trans _ hi (w2n cache) (Below out H)ltac:(lia))Order (fun ptr H=>N.le_trans _ hi (w2n cache) (Nib ptr H)ltac:(lia))
Items Constructor Storage All Here Enter)as Graph.
exact(replay_digest_resident_frame en gate caller last cache roots upper external hi bound p args ls rt ret (path_mapped _ _ _ _ M En)External Gap Order Placed
ltac:(exists cache;exact(conj Hp(conj Upper Lim)))Sp ltac:(lia)(ProofBatch0064.Qz12ef.lexical_compose _ _ _ _ _ _ First Second)Roots At Here Enter Run (fun q st R T=>proj1(History q st R T))Arena Lay Graph Tables Reg).
Qed.
End Qz13a6.

Module Qz13a7.
Import Qz1038.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz123b Qz1bd Qz199 Qzb Qz1e Qz9b Qzf Qzd Qz99 Qz1a0 Qz1dd Qz2c1 Qza0 Qzb0.
Import Parameters.
Import Qz1250 Qz1247 Qz12d6 Qz12d7 Qz124f Qz124e Qz124a Qz12d4 Qz12ea Qz12eb Qz12a5 Qze32 Qz123c Qz819 Qza12 Qzd81 Qz1265 Qz2ef Qz1e3 Qz15 Qz30f Qz1d0 Qz1029 Qz125c Qz248.
Open Scope N_scope.
Import Qz12ec Qz12ee Qz12ed Qz12ef Qz79e Qz432 Qzdff Qze6a.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz132a Qz12b1 Qz132b Qz132c.
Local Abbreviation replay:=(function_body guestFn_compute_state_root).
Import Qz132d Qz1320.
Theorem storage_tables_on_pass_before {F}(en u:state 64 F)cache roots protect buf cut:
mapped en ->lreach replay en storage_pass_loop u ->has_word u(strlit "vbuf")buf ->w2n buf+96<=w2n heap_limit ->
bounded_replay_tables cache roots protect buf u ->
(forall p args,calls_here p(strlit "mpt_set")args ->forall st pc ls rt ret t,lreach storage_pass_loop u p st ->bounded_replay_tables cache roots protect buf st ->Qz1d0.entry_call st(strlit "mpt_set")args pc ls rt ->evaluate(pc,set_locals ls(dec_clock st))=(Some(panSem.Return ret),t) ->cut<=clock t ->bounded_replay_tables cache roots protect buf t) ->
forall q caller,lreach storage_pass_loop u q caller ->cut<=clock caller ->bounded_replay_tables cache roots protect buf caller.
Proof.
intros M Loop Buf Room Init Trie.
pose proof(path_mapped _ _ _ _ M(lreach_reached _ _ _ _ Loop))as Mu.
set(P:=fun st:state 64 F=>cut<=clock st ->bounded_replay_tables cache roots protect buf st).
apply(monotone_returning_calls storage_pass_loop u P storage_pass_calls ProofBatch0065.Qz132d.checked_storage_calls);[intros a b E Time Before Active;exact(bounded_tables_frame _ _ _ _ a b E(Before ltac:(lia)))| |intros _;exact Init].
intros p f args Family Here s pc ls rt ret t At Before Enter Run Time;pose proof(evaluate_clock _ _ _ _ Run)as Le;cbn[set_locals dec_clock clock set_clock]in Le;pose proof(Before ltac:(lia))as Own.
pose proof(ProofBatch0064.Qz12ef.lexical_compose _ _ _ _ _ _ Loop At)as Route.
pose proof(path_mapped _ _ _ _ M(lreach_reached _ _ _ _ Route))as Ms.
destruct(replay_readers f)eqn:Read.
{ destruct Enter as(vs & _ & Lookup & _);rewrite(proj1 Ms)in Lookup;apply(bounded_tables_frame _ _ _ _ s t);
[exact(ProofBatch0063.Qz124f.replay_readers_sound f Read vs pc ls rt Lookup (set_locals ls(dec_clock s))t _ (proj1 Ms)Run)|exact Own]. }
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & Byte & _).
destruct(storage_buffer_writer f)eqn:Encoder.
{ assert(HereBuf:has_word s(strlit "vbuf")buf).
{ unfold has_word;rewrite(lreach_lkeep (strlit "vbuf") storage_pass_loop u p s (proj1(proj2(proj2 ProofBatch0064.Qz12b1.pass_checked))) At);exact Buf. }
destruct(storage_buffer_writes_above en s t buf p f args pc ls rt ret M Route Encoder Here HereBuf Room Enter Run)as(G & Old).
apply(bounded_older_frame _ _ _ _ s t Own);[rewrite G;exact(proj1 Own)|exact D|exact Byte|exact Old]. }
unfold storage_pass_calls in Family;rewrite Read,Encoder in Family;cbn in Family.
repeat rewrite orb_true_iff in Family.
destruct Family as[[A|C]|T];apply bool_decide_spec in A||apply bool_decide_spec in C||apply bool_decide_spec in T;subst f.
- destruct Enter as(vs & _ & Lookup & _);rewrite(proj1 Ms)in Lookup.
destruct(proj1 Own)as(hp & H & Bound & Lim).
destruct(returning_replay_allocation s t (strlit "alloc") vs pc ls rt hp ret ltac:(vm_compute;reflexivity)Ms H Lim Lookup Run)
as((top & Ptr & Grow & Limit) & Words).
apply(bounded_older_frame _ _ _ _ s t Own);[exists top;split;[exact Ptr|split;lia]|exact D|exact Byte|intros a Fit;apply Words;lia].
- destruct(storage_copy_above_buffer u s t buf p args pc ls rt ret Mu(proj1 Init)At Here Enter Run)as(G & Old).
apply(bounded_older_frame _ _ _ _ s t Own);[rewrite G;exact(proj1 Own)|exact D|exact Byte|exact Old].
- exact(Trie p args Here s pc ls rt ret t At Own Enter Run Time).
Qed.
End Qz13a7.

Module Qz13a8.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz123b Qz1bd Qz199 Qzb Qz1e Qz9b Qzf Qzd Qz99 Qz1a0 Qz1dd Qz2c1 Qza0 Qzb0.
Import Parameters.
Import Qz1250 Qz1247 Qz12d6 Qz12d7 Qz124f Qz124e Qz124a Qz12d4 Qz12ea Qz12eb Qz12a5 Qze32 Qz123c Qz819 Qza12 Qzd81 Qz1265 Qz2ef Qz1e3 Qz15 Qz30f Qz1d0 Qz1029 Qz125c Qz248.
Open Scope N_scope.
Import Qz12ec Qz12ee Qz12ed Qz12ef Qz79e Qz432 Qzdff Qze6a.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz132a Qz132b Qz132d Qz12b1 Qz12b3 Qz132e Qz1281 Qz30c Qz12f0 Qz350 Qz1038.
Local Abbreviation replay:=(function_body guestFn_compute_state_root).
Import Qz13a7.
Theorem storage_encoding_from_prior_setters {F}(en u caller t:state 64 F)cache roots protect p f args pc ls rt ret:
mapped en ->lreach replay en after_root_table u ->lreach after_root_table u p caller ->
storage_buffer_writer f=true ->calls_here p f args ->Qz1d0.entry_call caller f args pc ls rt ->
evaluate(pc,set_locals ls(dec_clock caller))=(Some(panSem.Return ret),t) ->
(forall q prior,lreach after_root_table u q prior ->clock t<clock prior ->replay_table_pair cache roots protect prior) ->
(forall fence q args,calls_here q(strlit "mpt_set")args ->
forall st callee vars result val last,lreach after_root_table u q st ->bounded_replay_tables cache roots protect fence st ->Qz1d0.entry_call st(strlit "mpt_set")args callee vars result ->evaluate(callee,set_locals vars(dec_clock st))=(Some(panSem.Return val),last) ->clock caller<=clock last ->bounded_replay_tables cache roots protect fence last) ->
replay_table_pair cache roots protect t.
Proof.
intros M Begin At Encoder Here Enter Run History Trie.
pose proof(ProofBatch0064.Qz12ef.lexical_compose _ _ _ _ _ _ Begin At)as Route.
assert(Mark:replay_value_encoding p=true).
{ destruct p;cbn[calls_here]in Here;try contradiction;destruct Here as[-> _];exact Encoder. }
destruct(storage_encoder_buffer_origin u caller p At Mark)as(s & a & als & art & val & mid & Parent & Alloc & Returns & Visit & Tail).
pose proof(path_code _ _ (proj1 M) _ _(lreach_reached _ _ _ _(ProofBatch0064.Qz12ef.lexical_compose _ _ _ _ _ _ Begin Parent)))as Cs.
pose proof Alloc as(_ & _ & _ & Nz).
assert(Lt:clock t<clock s).
{ pose proof(path_clock_bound _ _ _ _(lreach_reached _ _ _ _ Tail));pose proof(evaluate_clock _ _ _ _ Returns);
pose proof(evaluate_clock _ _ _ _ Run);cbn[clock set_clock dec_clock set_var set_locals]in *;lia. }
pose proof(History _ s Parent Lt)as Own.
destruct(checked_scalar_call_argument s _ _ a als art _ _ _ 0%nat _ _ Cs Alloc ProofBatch0064.Qz1281.alloc_decl eq_refl eq_refl)
as(n & -> & Eq & Narg).
change(Some(ValWord(n2w 96))=Some(ValWord n))in Eq;injection Eq as <-.
destruct(heap_alloc_return (set_locals als(dec_clock s))mid _ val Cs Narg Returns)as(hp & Ptr & Grow & Limit & -> & Mem & Glob).
change(heap_ptr_at s hp)in Ptr.
set(beg:=set_var(strlit "pass")(ValWord(n2w 0))(set_var(strlit "vbuf")(ValWord hp)(set_locals(locals s)mid)))in *.
pose proof(bound_replay_tables cache roots protect hp s Ptr Own)as Before.
destruct(proj1 Before)as(old & H & _ & Lim);unfold heap_ptr_at in Ptr;rewrite Ptr in H;injection H as <-.
pose proof(Grow Lim)as Room;change(w2n(n2w 96:word 64))with 96 in Room.
assert(Hp:allocated_through(w2n hp)(globals beg)).
{ exists(heap_next hp(n2w 96));split;[change(FLOOKUP(globals mid)(strlit "heap_ptr")=Some(ValWord(heap_next hp(n2w 96))));rewrite Glob,FLOOKUP_UPDATE;reflexivity|split;lia]. }
destruct(evaluate_invariants _ _ _ _ Returns)as(D & _ & Byte & _).
assert(Init:bounded_replay_tables cache roots protect hp beg)
by(exact(bounded_older_frame _ _ _ _ s beg Before Hp D Byte(fun w _=>f_equal(fun m=>m w)Mem))).
assert(Buf:has_word beg(strlit "vbuf")hp)by(unfold beg,has_word;cbn[set_var locals set_locals];rewrite !FLOOKUP_UPDATE;reflexivity).
assert(Tables:bounded_replay_tables cache roots protect hp caller).
{ eapply(storage_tables_on_pass_before en beg cache roots protect hp (clock caller) M(ProofBatch0064.Qz12ef.lexical_compose _ _ _ _ _ _ Begin Visit)Buf ltac:(lia) Init);[|exact Tail|apply N.le_refl].
intros q as0 Call st b ls0 rt0 r z Path Current In Exec Time;exact(Trie hp q as0 Call st b ls0 rt0 r z (ProofBatch0064.Qz12ef.lexical_compose _ _ _ _ _ _ Visit Path) Current In Exec Time). }
assert(Local:has_word caller(strlit "vbuf")hp)by(unfold has_word;rewrite(lreach_lkeep (strlit "vbuf") storage_pass_loop beg p caller (proj1(proj2(proj2 ProofBatch0064.Qz12b1.pass_checked))) Tail);exact Buf).
destruct(storage_buffer_writes_above en caller t hp p f args pc ls rt ret M Route Encoder Here Local ltac:(lia) Enter Run)as(G & W).
destruct(evaluate_invariants _ _ _ _ Run)as(D2 & _ & B2 & _).
apply(bounded_tables_owned _ _ _ hp).
apply(bounded_older_frame _ _ _ _ caller t Tables);[rewrite G;exact(proj1 Tables)|exact D2|exact B2|exact W].
Qed.
End Qz13a8.

Module Qz13a9.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz123b Qz1bd Qz199 Qzb Qz1e Qz9b Qzf Qzd Qz99 Qz1a0 Qz1dd Qz2c1 Qza0 Qzb0.
Import Parameters.
Import Qz1250 Qz1247 Qz12d6 Qz12d7 Qz124f Qz124e Qz124a Qz12d4 Qz12ea Qz12eb Qz12a5 Qze32 Qz123c Qz819 Qza12 Qzd81 Qz1265 Qz2ef Qz1e3 Qz15 Qz30f Qz1d0 Qz1029 Qz125c Qz248.
Open Scope N_scope.
Import Qz12ec Qz12ee Qz12ed Qz12ef Qz79e Qz432 Qzdff Qze6a.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz1323 Qz131c Qz133a Qz1330 Qz1334 Qz1302 Qz1321 Qz1328 Qz1331 Qz12e7 Qzebb Qz993 Qz377 Qz7ad Qz7ca Qz45e Qz8a6 Qz1248 Qz1320 Qza1 Qz1324.
Local Abbreviation replay:=(function_body guestFn_compute_state_root).
Import Qz1038 Qz132f Qz132a Qz132b.
Import Qz138d Qz13a6 Qz13a8 Qz87e Qz12dd.
Theorem replay_sources_and_tables_verified {F}(start en fin caller:state 64 F)cache upper bs row storage ws lo hi q outcome external:
mapped start ->base_addr start=n2w sourceBase ->(forall key,List.In key root_constants ->global_word start key) ->
unpaired_releases_from Qz15.entry_call start 0 ->saved_pair_words Qz15.entry_call start 0 ->
reached Qz15.entry_call start replay en ->evaluate(replay,en)=(outcome,fin) ->
heap_ptr_at en cache ->aligned 3 cache ->w2n cache<=w2n heap_limit ->truncate_row en cache row ->table_bytes row=20 ->
FLOOKUP(globals en)(strlit "bs")=Some(ValWord bs) ->leaf_table_slot en bs 72(table_address row) ->w2n bs+40<=w2n cache ->
leaf_table_slot en bs 32(table_address storage) ->w2n upper<=w2n cache ->reusable_instance_ready en upper storage ->table_bytes storage=20 ->
registered_witness_layout start en ws lo hi ->hi<=w2n(table_address storage) ->hi<=w2n upper ->
checked_live_saved_pairs start ->hi<=w2n ws ->w2n ws<=w2n upper ->w2n ws+8<=w2n cache ->
w2n sponge_frontier<=lo ->w2n sponge_frontier+16<=w2n ws ->FLOOKUP(globals en)(strlit "ws")=Some(ValWord ws) ->
has_word en(strlit "out")external ->w2n external+32<=w2n cache ->placed_lexical_buffer en(strlit "out")32(w2n upper) ->
q<>replay ->q<>after_cache_copy ->lreach replay en q caller ->
exists roots,has_word caller(strlit "new_roots")roots /\replay_tables_and_source en cache roots upper hi caller.
Proof.
intros M B Constants P S En Whole H Al Lim Row Size Bs Slot Fit Sw Upper Ready Width Layout Floor Early Sites Hi Older Space Low Sspace Ws External Gap Placed D1 D2 At.
pose proof(path_mapped _ _ _ _ M En)as Me.
destruct(initialized_replay_pair en caller cache row bs q Me H Al Lim Row Size Bs Slot D1 D2 At)
as(copied & gate & roots & Copy & New & Cache & Roots & Order & Mg & Init & Tail).
destruct(replay_prefix_edges en copied gate Copy New)as(E1 & E2).
pose proof(ProofBatch0064.Qz12ef.lexical_compose _ _ _ _ _ _ Copy New)as Begin.
pose proof Layout as(Sponge & _ & _ & Nibble & _).
assert(Enough:112<=hi)by(change(w2n sponge_frontier)with 2701132496 in Sponge;lia).
assert(Alloc:allocated_through(w2n upper)(globals en))by(exists cache;exact(conj H(conj Upper Lim))).
pose proof(scoped_optional_account_frame_on_return false start en fin upper hi 0 outcome M B Constants P S En Whole
(N.le_0_l _) Sponge Nibble Early Alloc)as Opt.
exists roots;split.
{ unfold has_word;rewrite(lreach_lkeep (strlit "new_roots")after_root_table gate q caller ltac:(vm_compute;reflexivity)Tail);exact Roots. }
refine(returning_calls_with_history after_root_table gate (replay_tables_and_source en cache roots upper hi) replay_call_family(proj1 ProofBatch0065.Qz1321.pair_sites_checked) _ _ _ q caller Tail).
- intros a b Frame (Tables & Old);split;[exact(replay_pair_frame _ _ _ a b Frame Tables)|].
exact(replay_registry_interval_frame en a b upper hi(f_equal (@memory_globals F) Frame)Old).
- intros p f args Family Here s pc ls rt ret t Site Own Enter Run History.
destruct(bool_decide(f=strlit "htab_set"))eqn:IsSet.
{ apply bool_decide_spec in IsSet;subst f.
exact(replay_table_step_from_history start en copied gate cache roots upper bs row storage hi p args M B En H Al Lim (proj1 Row)
Bs Slot Fit Sw Upper Ready Width ltac:(lia)ltac:(lia)Floor E1 E2 Cache Roots Order Here s pc ls rt ret t Site Own Enter Run History). }
pose proof(ProofBatch0064.Qz12ef.lexical_compose _ _ _ _ _ _ Begin Site)as All.
pose proof(reached_trans _ _ _ _ _ _ En(lreach_reached _ _ _ _ All))as Actual.
pose proof(path_mapped _ _ _ _ M Actual)as Ms.
assert(StepTime:clock t<clock s)by(pose proof Enter as(vs & _ & _ & Tick);pose proof(evaluate_clock _ _ _ _ Run);cbn[set_locals dec_clock clock set_clock]in *;lia).
assert(Setter:forall x final fence q operands callee vars result val,lreach after_root_table gate q x ->calls_here q(strlit "mpt_set")operands ->
Qz1d0.entry_call x(strlit "mpt_set")operands callee vars result ->evaluate(callee,set_locals vars(dec_clock x))=(Some(panSem.Return val),final) ->
clock t<=clock final ->bounded_replay_tables cache roots(old_cache_words cache)fence x ->replay_registry_interval en upper hi x ->
bounded_replay_tables cache roots(old_cache_words cache)fence final /\replay_registry_interval en upper hi final).
{ intros x final fence q0 operands callee vars result val Visit Call In Body Time Cur I.
exact(replay_setter_from_prior_calls start en copied gate x final cache roots upper bs row storage ws lo hi fence q0 operands callee vars result val M B Constants P S Sites En H Al Lim(proj1 Row) Bs Slot Fit Sw Upper Ready Width Layout Floor Hi Older Space Low Sspace Ws E1 E2 Cache Roots ltac:(lia) Visit Call In Body (fun v z V T=>History v z V ltac:(lia))Cur I). }
destruct Own as(Tables & Old).
destruct(bool_decide(f=strlit "mpt_set"))eqn:IsTrie.
{ apply bool_decide_spec in IsTrie;subst f;pose proof Tables as(hp & a & b & Ptr & _).
destruct(Setter s t hp p args pc ls rt ret Site Here Enter Run (N.le_refl _) (bound_replay_tables _ _ _ hp s Ptr Tables)Old)as(Updated & I).
exact(conj(bounded_tables_owned _ _ _ hp t Updated)I). }
destruct(bool_decide(f=strlit "mpt_root"))eqn:IsRoot.
{ apply bool_decide_spec in IsRoot;subst f;pose proof Tables as(hp & a & b & Ptr & _).
destruct(replay_digest_from_prior_calls start en copied gate s t cache roots upper bs row storage ws lo hi hp external p args pc ls rt ret M B Constants P S Sites En H Al Lim(proj1 Row) Bs Slot Fit Sw Upper Ready Width Layout Floor Hi Older Space Low Sspace Ws E1 E2 Cache Roots ltac:(lia)External Gap Placed Site Here Enter Run History (bound_replay_tables _ _ _ hp s Ptr Tables) Old)as(Updated & I).
exact(conj(bounded_tables_owned _ _ _ hp t Updated)I). }
split.
+ destruct(storage_buffer_writer f)eqn:Enc.
{ apply(storage_encoding_from_prior_setters en gate s t cache roots(old_cache_words cache)p f args pc ls rt ret Me Begin Site Enc Here Enter Run (fun q x V Time=>proj1(History q x V Time))).
intros fence q0 operands Call x callee vars result val final Visit Cur In Body Bound.
assert(Time:clock t<clock x)by(pose proof(evaluate_clock _ _ _ _ Body);cbn[set_locals dec_clock clock set_clock]in *;lia).
exact(proj1(Setter x final fence q0 operands callee vars result val Visit Call In Body ltac:(lia) Cur (proj2(History q0 x Visit Time)))). }
destruct(replay_readers f)eqn:Read.
{ destruct Enter as(vs & _ & Lookup & _);rewrite(proj1 Ms)in Lookup.
exact(replay_pair_frame _ _ _ s t(ProofBatch0063.Qz124f.replay_readers_sound f Read vs pc ls rt Lookup (set_locals ls(dec_clock s))t _ (proj1 Ms)Run)Tables). }
destruct(replay_allocators f)eqn:Allocates;[exact(replay_pair_alloc s t cache roots _ f args pc ls rt ret Ms Allocates Tables Enter Run)|].
refine(replay_other_pair_frames start en gate cache roots ws lo hi M B Constants P S En Layout ltac:(lia) Begin Order p f args _ _ Here s pc ls rt ret t Site Tables Enter Run (fun q x V Lt=>proj1(History q x V Lt))).
{ unfold replay_buffer_or_trie,storage_buffer_writer in *;cbn[List.map existsb]in *;repeat rewrite Bool.orb_false_iff in *;intuition congruence. }
unfold remaining_pair_writer;rewrite Family,Read,Allocates,IsSet;reflexivity.
+ refine(replay_interval_at_call start en fin ws lo hi upper 0 outcome p f args M B P S En Whole(N.le_0_l _) ltac:(lia) Layout Early Alloc Opt Family Here _ s pc ls rt _ t All Old Enter Run Logic.I).
intro Writer;exfalso.
unfold replay_registry_writers in Writer;apply existsb_exists in Writer as(n & In & E);apply bool_decide_spec in E;subst f;cbn[List.map]in In.
destruct In as[<-|[<-|[<-|[]]]];[discriminate IsSet|discriminate IsTrie|discriminate IsRoot].
- split;[exact Init|].
destruct(replay_suffix_interval en copied gate cache hi Me H Lim E1 E2)as((top & Ptr & Grow & Cap) & Words).
split;[exists top;split;[exact Ptr|lia]|intros w Lower End;apply Words;lia].
Qed.
End Qz13a9.

Module Qz13aa.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz123b Qz1bd Qz199 Qzb Qz1e Qz9b Qzf Qzd Qz99 Qz1a0 Qz1dd Qz2c1 Qza0 Qzb0.
Import Parameters.
Import Qz1250 Qz1247 Qz12d6 Qz12d7 Qz124f Qz124e Qz124a Qz12d4 Qz12ea Qz12eb Qz12a5 Qze32 Qz123c Qz819 Qza12 Qzd81 Qz1265 Qz2ef Qz1e3 Qz15 Qz30f Qz1d0 Qz1029 Qz125c Qz248.
Open Scope N_scope.
Import Qz12ec Qz12ee Qz12ed Qz12ef Qz79e Qz432 Qzdff Qze6a.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz1323 Qz131e Qz116e Qz1334 Qz993 Qz377 Qz7ad Qz7ca Qz45e Qzebb Qz1248.
Local Abbreviation replay:=(function_body guestFn_compute_state_root).
Import Qz1321 Qz132b Qz12ee.
Import Qz12dd.
Import Qz12f8.
Import Qz13a9 Qz138d Qz13a6 Qz131c Qz1339 Qz87e Qz959 Qz95a.
Theorem prepared_replay_history {F}(start en:state 64 F)cache upper bs storage ws lo hi:
mapped start ->base_addr start=n2w sourceBase ->(forall key,List.In key root_constants ->global_word start key) ->
unpaired_releases_from Qz15.entry_call start 0 ->saved_pair_words Qz15.entry_call start 0 ->checked_live_saved_pairs start ->
reached Qz15.entry_call start replay en ->heap_ptr_at en cache ->aligned 3 cache ->w2n cache<=w2n heap_limit ->
has_word en(strlit "out")upper ->placed_lexical_buffer en(strlit "out")32(w2n upper) ->w2n upper+32<=w2n cache ->block_before_output start en upper ws lo hi bs storage ->
replay_source_tables en cache /\replay_trie_table_frames en cache /\
forall p f args,trie_writer f ->calls_here p f args ->preserves_lexical_invocation replay en(replay_registry_interval en ws hi)p f args.
Proof.
intros M B Constants P S Sites En H Al Cap External Placed Gap (_ & Low & Sp & Hi & Older & Ws & Layout & Bs & BsFit & (top & row & Hp & Slot & Row & Size) & Sw & Ready & Width & Floor).
unfold heap_ptr_at in H,Hp;rewrite H in Hp;injection Hp as <-.
destruct(evaluate(replay,en))as[res fin]eqn:Whole.
pose proof(path_mapped _ _ _ _ M En)as Me.
assert(All:forall q caller,q<>replay ->q<>after_cache_copy ->lreach replay en q caller ->exists r,has_word caller(strlit "new_roots")r /\replay_tables_and_source en cache r upper hi caller).
{ intros q caller D E Path;exact(replay_sources_and_tables_verified start en fin caller cache upper bs row storage ws lo hi q res upper M B Constants P S En Whole H Al Cap Row Size Bs Slot ltac:(lia)Sw ltac:(lia)Ready Width Layout Floor ltac:(lia) Sites Hi ltac:(lia)ltac:(lia)Low ltac:(lia)Ws External Gap Placed D E Path). }
split.
- exists bs,row;split;[exact Row|split;[exact Size|split;[exact Bs|split;[exact Slot|]]]].
intros p x Item At;destruct(All p x ltac:(destruct Item as[->| ->];discriminate) ltac:(destruct Item as[->| ->];discriminate)At)as(r & _ & _ & Interval).
destruct(replay_item_from_interval en x cache upper bs row storage hi p Me H Al Cap(proj1 Row)Bs Slot ltac:(lia)Sw ltac:(lia)Ready Floor Item At Interval)as(Local & Data).
exists storage;exact(conj Local(conj Data Width)).
- assert(Call:forall p f args caller pc ls rt ret t fence,trie_writer f ->calls_here p f args ->lreach replay en p caller ->
Qz1d0.entry_call caller f args pc ls rt ->evaluate(pc,set_locals ls(dec_clock caller))=(Some(panSem.Return ret),t) ->
exists roots,has_word caller(strlit "new_roots")roots /\
(bounded_replay_tables cache roots(old_cache_words cache)fence caller -> bounded_replay_tables cache roots(old_cache_words cache)fence t) /\replay_registry_interval en upper hi t).
{ intros p f args caller pc ls rt ret t fence Name Here At Enter Run.
assert(D1:p<>replay)by(intros ->;destruct Name as[->| ->];discriminate(proj1 Here)).
assert(D2:p<>after_cache_copy)by(intros ->;destruct Name as[->| ->];discriminate(proj1 Here)).
destruct(initialized_replay_pair en caller cache row bs p Me H Al Cap Row Size Bs Slot D1 D2 At)as(copied & gate & roots & Copy & New & Cache & Roots & Order & _ & _ & Tail).
destruct(replay_prefix_edges en copied gate Copy New)as(E1 & E2);pose proof(ProofBatch0064.Qz12ef.lexical_compose _ _ _ _ _ _ Copy New)as Begin.
assert(Every:forall q st,lreach after_root_table gate q st ->replay_tables_and_source en cache roots upper hi st).
{ intros q st V;destruct(replay_suffix_excludes_constructors gate st q V)as(D & E).
destruct(All q st D E(ProofBatch0064.Qz12ef.lexical_compose _ _ _ _ _ _ Begin V))as(r & Actual & Own).
pose proof(root_table_local gate st roots q Roots V)as R;unfold has_word in R,Actual;rewrite R in Actual;injection Actual as <-;exact Own. }
destruct(Every _ _ Tail)as(Pair & Reg).
assert(Keep:forall b,bounded_replay_tables cache roots(old_cache_words cache)b caller ->bounded_replay_tables cache roots(old_cache_words cache)b t /\replay_registry_interval en upper hi t).
{ intros b Tables;destruct Name as[->| ->].
- exact(replay_setter_from_prior_calls start en copied gate caller t cache roots upper bs row storage ws lo hi b p args pc ls rt ret M B Constants P S Sites En H Al Cap(proj1 Row)Bs Slot ltac:(lia)Sw ltac:(lia)Ready Width Layout Floor Hi ltac:(lia)ltac:(lia)Low ltac:(lia)Ws E1 E2 Cache Roots ltac:(lia)Tail Here Enter Run(fun q st V _=>Every q st V)Tables Reg).
- exact(replay_digest_from_prior_calls start en copied gate caller t cache roots upper bs row storage ws lo hi b upper p args pc ls rt ret M B Constants P S Sites En H Al Cap(proj1 Row)Bs Slot ltac:(lia)Sw ltac:(lia)Ready Width Layout Floor Hi ltac:(lia)ltac:(lia)Low ltac:(lia)Ws E1 E2 Cache Roots ltac:(lia) External Gap Placed Tail Here Enter Run(fun q st V _=>Every q st V)Tables Reg). }
exists roots;split;[exact(root_table_local gate caller roots p Roots Tail)|split;[intro Tables;exact(proj1(Keep fence Tables))|]].
pose proof Pair as(hp & a & b & Ptr & _);exact(proj2(Keep hp(bound_replay_tables _ _ _ hp caller Ptr Pair))). }
split.
+ intros gate roots p f args Begin Roots Name Here b caller pc ls rt ret t At Tables Enter Run.
destruct(Call p f args caller pc ls rt ret t b Name Here(ProofBatch0064.Qz12ef.lexical_compose _ _ _ _ _ _ Begin At)Enter Run)as(r & Actual & Keep & _).
pose proof(root_table_local gate caller roots p Roots At)as R;unfold has_word in R,Actual;rewrite R in Actual;injection Actual as <-;exact(Keep Tables).
+ intros p f args Name Here caller pc ls rt status t At Reg Enter Run Flow.
assert(Quiet:evm_quiet_fn f=true)by(destruct Name as[->| ->];vm_compute;reflexivity).
destruct(quiet_call_finishes_as_return caller t f args pc ls rt status (lreach_code _ _ _ _(proj1 Me)At)Quiet Enter Run Flow)as(ret & ->).
destruct(Call p f args caller pc ls rt ret t upper Name Here At Enter Run)as(r & _ & _ & (hp & Pt & Grow & Limit) & Words).
split;[exists hp;split;[exact Pt|lia]|intros w L U;exact(Words w L ltac:(lia))].
Qed.
End Qz13aa.

Module Qz13ab.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz123b Qz1bd Qz199 Qzb Qz1e Qz9b Qzf Qzd Qz99 Qz1a0 Qz1dd Qz2c1 Qza0 Qzb0.
Import Parameters.
Import Qz1250 Qz1247 Qz12d6 Qz12d7 Qz124f Qz124e Qz124a Qz12d4 Qz12ea Qz12eb Qz12a5 Qze32 Qz123c Qz819 Qza12 Qzd81 Qz1265 Qz2ef Qz1e3 Qz15 Qz30f Qz1d0 Qz1029 Qz125c Qz248.
Open Scope N_scope.
Import Qz12ec Qz12ee Qz12ed Qz12ef Qz79e Qz432 Qzdff Qze6a.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz1369 Qz125f Qz135e Qz1347 Qz1344 Qz12a6 Qz1284 Qz1348 Qz12a7 Qz12a8 Qz1282 Qz1038 Qz953 Qz7ad Qz7ca Qz45e Qz8a6 Qz1296 Qz127e Qz923 Qz1260 Qz12e9 Qz133c Qze32 Qz8b4 Qz79e Qz463 Qz464 Qz45c Qz102a.
Local Abbreviation replay:=(function_body guestFn_compute_state_root).
Theorem normal_joint_insert_block {F}(start en s t:state 64 F)cache h out sec addr buf len xs:
mapped start ->base_addr start=n2w sourceBase ->reached Qz15.entry_call start replay en ->
lreach replay en(account_encoding_block addr buf len xs)s ->List.nth_error xs 4=Some(Var Local buf) ->
key_workspace_end out<=w2n cache ->owned_cache_graph s cache h out sec(OutsideInterval(key_workspace_end out)(w2n h)(w2n h+16)) ->
has_word s(strlit "state_mpt")h ->buf<>len ->buf<>strlit "state_mpt" ->len<>strlit "state_mpt" ->
evaluate(account_encoding_block addr buf len xs,s)=(None,t) ->owned_cache_graph t cache h out sec(OutsideInterval(key_workspace_end out)(w2n h)(w2n h+16)).
Proof.
intros M B En At Operand Early(hp & row & root & live & kinds & Addr & Size & Row & G & Paths & Apart) Handle Diff Bh Lh Run.
destruct(ProofBatch0064.Qz12a6.binding_actual _ _ _ _ _ _ _ Run)as(a & als & art & ptr & mid & last & Alloc & Returns & E1 & EncRun & ->).
destruct(ProofBatch0064.Qz12a6.binding_actual _ _ _ _ _ _ _ EncRun)as(b & bls & brt & rv & z & endstate & Encode & Enc & E2 & SetRun & ->).
pose proof(reached_trans _ _ _ _ _ _ En(lreach_reached _ _ _ _ At))as Actual.
destruct account_alloc_checked as(W & I & Init).
destruct(source_selected_heap account_alloc W I Init eq_refl eq_refl start s (account_encoding_block addr buf len xs) M B eq_refl Actual)
as(top & Ptr & _ & Lim & Al).
pose proof(proj1 G)as Hp;unfold heap_ptr_at in Hp;rewrite Hp in Ptr;injection Ptr as <-.
set(region:=OutsideInterval(key_workspace_end out)(w2n h)(w2n h+16)).
destruct(allocated_account_contents s mid z cache h hp out root sec row live kinds region buf a als art ptr xs b bls brt rv
(path_code _ _ (proj1 M) _ _ Actual) Lim Al Addr Size Row G Paths Apart ltac:(unfold key_workspace_end in Early;lia) Alloc Returns Operand Encode Enc)
as(PtrVal & Ready & Graph & Zone & Sep & bytes & Width & Ret & Value).
pose proof(lrs _ _ _ _ _ _ (lrs _ _ _ _ _ _ At E1)E2)as Site.
lazymatch type of Site with lreach _ _ _ ?state=>set(caller:=state)in * end.
assert(Args:has_word caller(strlit "state_mpt")h /\has_word caller buf hp /\has_word caller len(n2w bytes)).
{ unfold caller,has_word;cbn[set_var set_locals locals];repeat rewrite FLOOKUP_UPDATE;rewrite PtrVal,Ret;repeat destruct(decide _);intuition congruence. }
destruct Args as(Ah & Ap & An).
apply(owned_cache_graph_frame endstate);[reflexivity|].
exact(account_insert_call_joint start caller endstate cache h (heap_next hp(n2w 128))out root sec row live kinds addr buf len hp bytes
M B (reached_trans _ _ _ _ _ _ En(lreach_reached _ _ _ _ Site)) Ah Ap An Width Value Addr Size
(truncate_row_frame z caller _ _ eq_refl Ready) Graph Zone Sep Early SetRun).
Qed.


Theorem first_account_loop_insertions {F}(start en u:state 64 F)cache h out sec:
mapped start ->base_addr start=n2w sourceBase ->reached Qz15.entry_call start replay en ->
lreach replay en account_cache_loop u ->key_workspace_end out<=w2n cache ->
has_word u(strlit "state_mpt")h ->
forall p,account_alloc p=true ->normal_region_phrase account_cache_loop u(fun st=>owned_cache_graph st cache h out sec(OutsideInterval(key_workspace_end out)(w2n h)(w2n h+16)))p.
Proof.
intros M B En Loop Early Handle p Alloc s t At Prior Run.
assert(In:List.In p(List.filter account_alloc(subs account_cache_loop)))by(apply filter_In;split;[exact(lreach_sub _ _ _ _ At)|exact Alloc]).
let one:=eval vm_compute in (List.filter account_alloc(subs account_cache_loop))in change(List.In p one)in In.
destruct In as[<-|[]].
assert(H:has_word s(strlit "state_mpt")h)by(unfold has_word;rewrite(lreach_lkeep (strlit "state_mpt") account_cache_loop u _ s ltac:(vm_compute;reflexivity)At);exact Handle).
eapply(normal_joint_insert_block start en s t);[exact M|exact B|exact En|exact(ProofBatch0064.Qz12ef.lexical_compose _ _ _ _ _ _ Loop At)|reflexivity|exact Early|exact Prior|exact H|discriminate|discriminate|discriminate|exact Run].
Qed.
End Qz13ab.

Module Qz13ac.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz123b Qz1bd Qz199 Qzb Qz1e Qz9b Qzf Qzd Qz99 Qz1a0 Qz1dd Qz2c1 Qza0 Qzb0.
Import Parameters.
Import Qz1250 Qz1247 Qz12d6 Qz12d7 Qz124f Qz124e Qz124a Qz12d4 Qz12ea Qz12eb Qz12a5 Qze32 Qz123c Qz819 Qza12 Qzd81 Qz1265 Qz2ef Qz1e3 Qz15 Qz30f Qz1d0 Qz1029 Qz125c Qz248.
Open Scope N_scope.
Import Qz12ec Qz12ee Qz12ed Qz12ef Qz79e Qz432 Qzdff Qze6a.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz1362 Qz1347 Qz12a7 Qz12a8 Qz1344 Qz1345 Qzebb Qz1333 Qz1342 Qz45e Qz8a6 Qz7ad Qz7ca Qz1296 Qz127e Qz8b4 Qz1e2.
Import Qz1248 Qz1334 Qz1330 Qz1332 Qz993 Qz377.
Local Abbreviation replay:=(function_body guestFn_compute_state_root).
Theorem account_tail_from_trie_frames {F}(start en s:state 64 F)cache ws lo hi:
mapped start ->base_addr start=n2w sourceBase ->(forall key,List.In key root_constants ->global_word start key) ->unpaired_releases_from Qz15.entry_call start 0 ->
saved_pair_words Qz15.entry_call start 0 ->reached Qz15.entry_call start replay en ->
w2n sponge_frontier<=lo ->w2n sponge_frontier+16<=w2n ws ->heap_ptr_at en cache ->aligned 3 cache ->w2n cache<=w2n heap_limit ->w2n ws+8<=w2n cache ->hi<=w2n ws ->
FLOOKUP(globals en)(strlit "ws")=Some(ValWord ws) ->registered_witness_layout start en ws lo hi ->
replay_source_tables en cache ->replay_trie_table_frames en cache ->
(forall p f args,trie_writer f ->calls_here p f args ->preserves_lexical_invocation replay en(replay_registry_interval en ws hi)p f args) ->
lreach replay en account_tail s ->
exists h out,has_word s(strlit "state_mpt")h /\has_word s(strlit "cache")cache /\
FLOOKUP(globals(startup_mpt_state start))(strlit "mpt_hash_scratch")=Some(ValWord out) /\
owned_cache_graph s cache h out(n2w 1)(OutsideInterval(key_workspace_end out)(w2n h)(w2n h+16)).
Proof.
intros M B Constants P S Outer Floor Space H Al Lim Fit Hi Ws Layout Source Tables Trie Visit.
destruct(account_tail_parent en s Visit)as(caller & Earlier & Edge).
pose proof(replay_registry_from_trie_frames start en ws cache lo hi M B Constants P S Outer H Al Lim Hi ltac:(lia) Layout Source Tables Trie)as Writers.
assert(A:allocated_through(w2n ws)(globals en))by(exists cache;unfold heap_ptr_at in H;split;[exact H|lia]).
destruct(evaluate(replay,en))as[res fin]eqn:Whole.
pose proof(proj1 Layout)as Room;change(w2n sponge_frontier)with 2701132496 in Room.
pose proof(replay_registry_frames_at_initialized_entry start en fin ws lo hi 0 res M B Constants P S Outer Whole(N.le_0_l _)ltac:(lia) Layout Hi A Writers)as Calls.
let args:=eval vm_compute in (match account_constructor with DecCall _ _ _ a _=>a|_=>[]end)in
pose proof(replay_registry_at_constructor en caller ws hi account_constructor args (path_code _ _ (proj1 M) _ _ Outer)A Calls(lreach_reached _ _ _ _ Earlier)(conj eq_refl eq_refl))as Reg.
destruct Source as(bs & row & Row & Size & Bs & Slot & Items).
destruct(replay_pair_from_trie_frames start en caller cache row bs ws lo hi account_constructor M B Constants P S Outer H Al Lim Row Size Bs Slot Layout ltac:(lia) Items Tables ltac:(discriminate) ltac:(discriminate)Earlier)
as(roots & Cache & Roots & Wide & Pair).
let args:=eval vm_compute in (match account_constructor with DecCall _ _ _ a _=>a|_=>[]end)in
change(lchild(DecCall(strlit "state_mpt")One(strlit "mpt_from_witness")args account_tail)caller account_tail s)in Edge;
inversion Edge;subst;
match goal with Enter:Qz1d0.entry_call caller _ _ ?pc ?ls ?rt, Run:evaluate(_,_)=(Some(panSem.Return ?ret),?t) |- _=>
destruct(constructor_opens_cache_graph start en caller t cache roots (old_cache_words cache) account_constructor args pc ls rt ret ws cache lo hi
M B P S Outer Floor Space H Lim Fit Hi Ws Layout Reg Pair (lreach_reached _ _ _ _ Earlier)(conj eq_refl eq_refl) Enter Run)as(h & out & -> & Hash & Own) end.
exists h,out;split;[unfold has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity|split];
[unfold has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Cache|split;[exact Hash|apply(owned_cache_graph_frame u);[reflexivity|exact Own]]].
Qed.
End Qz13ac.

Module Qz13ad.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz123b Qz1bd Qz199 Qzb Qz1e Qz9b Qzf Qzd Qz99 Qz1a0 Qz1dd Qz2c1 Qza0 Qzb0.
Import Parameters.
Import Qz1250 Qz1247 Qz12d6 Qz12d7 Qz124f Qz124e Qz124a Qz12d4 Qz12ea Qz12eb Qz12a5 Qze32 Qz123c Qz819 Qza12 Qzd81 Qz1265 Qz2ef Qz1e3 Qz15 Qz30f Qz1d0 Qz1029 Qz125c Qz248.
Open Scope N_scope.
Import Qz12ec Qz12ee Qz12ed Qz12ef Qz79e Qz432 Qzdff Qze6a.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz1362 Qz1347 Qz12a7 Qz12a8 Qz1345 Qzebb Qz1333 Qz1342 Qz45e Qz8a6 Qz7ad Qz7ca Qz1296 Qz127e Qz8b4 Qz1e2.
Import Qz1248 Qz1334 Qz1330 Qz1332 Qz993 Qz377.
Import Qz13ab Qz134b Qz134a Qz12a6 Qz1348 Qz12e9 Qz133c Qz1344 Qz1038 Qz953 Qz125f Qz13ac.
Local Abbreviation replay:=(function_body guestFn_compute_state_root).
Import Qz1260 Qz923.
Theorem reached_account_cache_packets {F}(start en s caller:state 64 F)cache ws lo hi h out:
mapped start ->base_addr start=n2w sourceBase ->(forall key,List.In key root_constants ->global_word start key) ->unpaired_releases_from Qz15.entry_call start 0 ->
saved_pair_words Qz15.entry_call start 0 ->reached Qz15.entry_call start replay en ->
w2n sponge_frontier<=lo ->w2n sponge_frontier+16<=w2n ws ->heap_ptr_at en cache ->aligned 3 cache ->w2n cache<=w2n heap_limit ->w2n ws+8<=w2n cache ->hi<=w2n ws ->
FLOOKUP(globals en)(strlit "ws")=Some(ValWord ws) ->registered_witness_layout start en ws lo hi ->
replay_source_tables en cache ->replay_trie_table_frames en cache ->
(forall p f args,trie_writer f ->calls_here p f args ->preserves_lexical_invocation replay en(replay_registry_interval en ws hi)p f args) ->
lreach replay en account_tail s ->has_word s(strlit "state_mpt")h ->
lreach account_tail s account_table_site caller ->account_loop_graph caller h out(n2w 1) ->
exists hp root live kinds row,has_word caller(strlit "cache")(table_address row) /\
witness_path_graph_at caller h hp out root(n2w 1)live kinds /\
witness_paths caller(w2n hp)(OutsideInterval(key_workspace_end out)(w2n h)(w2n h+16))live kinds /\
reusable_instance_ready caller hp row /\forall a,replay_trie_cells caller h hp root(n2w 1)live kinds a ->table_cell_away hp row a.
Proof.
intros M B Constants P S En Floor Space Hp Al Lim Fit Hi Ws Layout Source Tables Trie Tail H Site Prev.
destruct(account_tail_from_trie_frames start en s cache ws lo hi M B Constants P S En Floor Space Hp Al Lim Fit Hi Ws Layout Source Tables Trie Tail)
as(handle & buf & Handle & Cache & Hash & Init).
unfold has_word in Handle;rewrite H in Handle;injection Handle as <-.
destruct Layout as(Low & _ & _ & Nibs & HashRoom & _).
assert(Early:key_workspace_end buf<=w2n cache)by(specialize(HashRoom buf Hash);unfold key_workspace_end;lia).
destruct Source as(bs & table & Ready & Size & Bsp & Slot & Items).
assert(Block:forall u,lreach account_tail s account_cache_loop u ->forall p,Qz1282.account_alloc p=true ->normal_region_phrase account_cache_loop u(fun st=>owned_cache_graph st cache h buf(n2w 1)(OutsideInterval(key_workspace_end buf)(w2n h)(w2n h+16)))p).
{ intros u Loop;apply(first_account_loop_insertions start en u cache h buf(n2w 1) M B En (ProofBatch0064.Qz12ef.lexical_compose _ _ _ _ _ _ Tail Loop)Early).
unfold has_word;rewrite(lreach_lkeep (strlit "state_mpt") account_tail s account_cache_loop u ltac:(vm_compute;reflexivity) Loop);exact H. }
destruct(cache_packet_at_loop_site start en s caller cache h buf(n2w 1) M B Constants P S En Tail Cache ltac:(lia)
ltac:(intros ptr Found;pose proof(Nibs ptr Found);lia) Items Init Block Site)
as(top & root & live & kinds & row & Tab & G & Paths & Row & Apart).
destruct Prev as(prior & r & ns & ks & Prev & _).
pose proof(proj1(proj2 G))as Hash1;pose proof(proj1(proj2 Prev))as Hash2;rewrite Hash2 in Hash1;injection Hash1 as <-.
exists top,root,live,kinds,row;exact(conj Tab(conj G(conj Paths(conj Row Apart)))).
Qed.
End Qz13ad.

Module Qz13ae.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz123b Qz1bd Qz199 Qzb Qz1e Qz9b Qzf Qzd Qz99 Qz1a0 Qz1dd Qz2c1 Qza0 Qzb0.
Import Parameters.
Import Qz1250 Qz1247 Qz12d6 Qz12d7 Qz124f Qz124e Qz124a Qz12d4 Qz12ea Qz12eb Qz12a5 Qze32 Qz123c Qz819 Qza12 Qzd81 Qz1265 Qz2ef Qz1e3 Qz15 Qz30f Qz1d0 Qz1029 Qz125c Qz248.
Open Scope N_scope.
Import Qz12ec Qz12ee Qz12ed Qz12ef Qz79e Qz432 Qzdff Qze6a.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz1362 Qz1347 Qz12a7 Qz12a8 Qz1345 Qzebb Qz1333 Qz1342 Qz45e Qz8a6 Qz7ad Qz7ca Qz1296 Qz127e Qz8b4 Qz1e2.
Import Qz1248 Qz1334 Qz1330 Qz1332 Qz993 Qz377.
Import Qz13ab Qz134b Qz134a Qz12a6 Qz1348 Qz12e9 Qz133c Qz1344 Qz1038 Qz953 Qz125f Qz13ac.
Import Qz13ad Qz12bd Qz12c6 Qz1331.
Local Abbreviation replay:=(function_body guestFn_compute_state_root).
Definition replay_trie_entry_data {F}(start:state 64 F):Prop:=forall en,reached Qz15.entry_call start replay en ->
exists ws cache lo hi,w2n sponge_frontier<=lo /\w2n sponge_frontier+16<=hi /\heap_ptr_at en cache /\aligned 3 cache /\w2n cache<=w2n heap_limit /\
w2n ws+8<=w2n cache /\hi<=w2n ws /\FLOOKUP(globals en)(strlit "ws")=Some(ValWord ws) /\registered_witness_layout start en ws lo hi /\
replay_source_tables en cache /\replay_trie_table_frames en cache /\
forall p f args,trie_writer f ->calls_here p f args ->preserves_lexical_invocation replay en(replay_registry_interval en ws hi)p f args.
Theorem account_replay_from_entry_data {F}(start:state 64 F):
mapped start ->base_addr start=n2w sourceBase ->(forall key,List.In key root_constants ->global_word start key) ->
unpaired_releases_from Qz15.entry_call start 0 ->saved_pair_words Qz15.entry_call start 0 ->
replay_trie_entry_data start ->replay_entry_writers start /\replay_account_packets start.
Proof.
intros M B Constants P S Facts;split.
- intros en At;destruct(Facts en At)as(ws & cache & lo & hi & Floor & Room & Hp & Al & Lim & Fit & Hi & Ws & Layout & Source & Tables & Trie).
exists ws,cache,lo,hi;split;[exact Floor|split;[exact Room|split;[exact Hp|split;[exact Lim|split;[exact Fit|split;[exact Hi|split;[exact Ws|split;[exact Layout|]]]]]]]].
exact(replay_registry_from_trie_frames start en ws cache lo hi M B Constants P S At Hp Al Lim Hi ltac:(lia) Layout Source Tables Trie).
- intros en s caller h out At Tail H Site Prev;destruct(Facts en At)as(ws & cache & lo & hi & Floor & Room & Hp & Al & Lim & Fit & Hi & Ws & Layout & Source & Tables & Trie).
exact(reached_account_cache_packets start en s caller cache ws lo hi h out M B Constants P S At Floor ltac:(lia) Hp Al Lim Fit Hi Ws Layout Source Tables Trie Tail H Site Prev).
Qed.
End Qz13ae.

Module Qz13af.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz123b Qz1bd Qz199 Qzb Qz1e Qz9b Qzf Qzd Qz99 Qz1a0 Qz1dd Qz2c1 Qza0 Qzb0.
Import Parameters.
Import Qz1250 Qz1247 Qz12d6 Qz12d7 Qz124f Qz124e Qz124a Qz12d4 Qz12ea Qz12eb Qz12a5 Qze32 Qz123c Qz819 Qza12 Qzd81 Qz1265 Qz2ef Qz1e3 Qz15 Qz30f Qz1d0 Qz1029 Qz125c Qz248.
Open Scope N_scope.
Import Qz12ec Qz12ee Qz12ed Qz12ef Qz79e Qz432 Qzdff Qze6a.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz12f1 Qz1283 Qz12dd Qz102a Qz1038 Qz1037 Qz953 Qz12b2 Qz306 Qz1e Qze2a Qz2e9.
Import Qz350.
Import Qz10e2 Qz12f3 Qz12f4 Qzcf0 Qz108e Qz12f6 Qz10e9 Qz1d1 Qz12f2 Qzc93 Qz12f5.
Local Abbreviation replay:=(function_body guestFn_compute_state_root).
Local Abbreviation system:=(function_body guestFn_process_unchecked_system_transaction).
Import Qz12f7 Qz12f9 Qz12f8 Qz12fa.
Import SourceSemantics.
Import Qz26 Qz130b Qz1308 Qz1309 Qz131b Qz114a Qz1e2 Qz45f Qzd5b Qz7ad Qz7ca.
Local Opaque guestAst.
Theorem ordered_replay_from_beacon {F}(start entry:state 64 F):
mapped start ->reached Qz15.entry_call start replay entry ->
(forall b sys,reached Qz15.entry_call start beacon_call_site b ->reached beacon_call_site b system sys ->ordered_live_replay_block start b) ->
(forall b,reached Qz15.entry_call start beacon_call_site b ->lexical_frame_calls beacon_call_site b(ordered_live_replay_block start)replay_block_calls) ->
exists ws lo hi bs storage upper cache,heap_ptr_at entry cache /\aligned 3 cache /\w2n cache<=w2n heap_limit /\
has_word entry(strlit "out")upper /\placed_lexical_buffer entry(strlit "out")32(w2n upper) /\w2n upper+32<=w2n cache /\block_before_output start entry upper ws lo hi bs storage.
Proof.
intros M Visit Seed Calls.
assert(Assign:forall b,reached Qz15.entry_call start beacon_call_site b ->forall p,block_index_assignment p=true ->
lexical_frame beacon_call_site b(ordered_live_replay_block start)p).
{ intros b _ p;destruct p;try discriminate;destruct v;try discriminate;cbn[block_index_assignment];intro Key;apply bool_decide_spec in Key;subst.
intros s t r _ E _ Own.
apply(ordered_replay_frame start t(state_frame t) eq_refl).
exact(bal_index_ordered_layout start s t _ r E(ordered_replay_frame start (state_frame s)s eq_refl Own)). }
destruct(reached_replay_layout_origin start entry(ordered_live_replay_block start) M Visit
(fun b sys At Path=>ordered_replay_frame start b (state_frame b) eq_refl(Seed b sys At Path)) Assign Calls)
as(before & upper & Layout & H & Out & Hp & Mem & D & B & G & Grow & Cap).
destruct(proj1(ordered_replay_frame start (state_frame before)before eq_refl Layout))as(top & ws & lo & hi & bs & storage & Old & Fields).
unfold heap_ptr_at in H,Old;rewrite H in Old;injection Old as <-.
exact(prepared_entry_from_allocation start before entry upper H Out Hp Mem D B G Grow Cap(ex_intro _ ws(ex_intro _ lo(ex_intro _ hi(ex_intro _ bs(ex_intro _ storage Fields)))))).
Qed.

Theorem initialized_layout_from_ordered_calls input ctxt s0 k entry:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz15.entry_call start(function_body guestFn_compute_state_root)entry ->
unpaired_releases_from Qz15.entry_call start 0 ->saved_pair_words Qz15.entry_call start 0 ->
(forall b,reached Qz15.entry_call start beacon_call_site b ->lexical_frame_calls beacon_call_site b(ordered_live_replay_block start)other_ordered_block_call) ->
exists ws lo hi bs storage upper cache,heap_ptr_at entry cache /\aligned 3 cache /\w2n cache<=w2n heap_limit /\
has_word entry(strlit "out")upper /\placed_lexical_buffer entry(strlit "out")32(w2n upper) /\w2n upper+32<=w2n cache /\block_before_output start entry upper ws lo hi bs storage.
Proof.
intros D start Visit U P Calls.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
assert(Seed:forall b sys,reached Qz15.entry_call start beacon_call_site b ->reached beacon_call_site b system sys ->ordered_live_replay_block start b).
{ intros b sys At First;destruct(initialized_ordered_replay_block input ctxt s0 k sys 0 D (reached_trans _ _ _ _ _ _ At First)(N.le_0_l _)U P)
as(b' & hp & ws & lo & hi & bs & storage & At' & _ & H & Layout & O).
pose proof(unique_beacon_call_state start b b'(proj1 M)At At')as ->.
exact(ordered_block_from_layout start b' hp ws lo hi bs storage H Layout O). }
apply(ordered_replay_from_beacon start entry M Visit Seed).
exact(fun b At=>ordered_block_frames start b M(declaration_base _ _ _ D)U P At(Calls b At)).
Qed.
End Qz13af.

Module Qz13b0.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz123b Qz1bd Qz199 Qzb Qz1e Qz9b Qzf Qzd Qz99 Qz1a0 Qz1dd Qz2c1 Qza0 Qzb0.
Import Parameters.
Import Qz1250 Qz1247 Qz12d6 Qz12d7 Qz124f Qz124e Qz124a Qz12d4 Qz12ea Qz12eb Qz12a5 Qze32 Qz123c Qz819 Qza12 Qzd81 Qz1265 Qz2ef Qz1e3 Qz15 Qz30f Qz1d0 Qz1029 Qz125c Qz248.
Open Scope N_scope.
Import Qz12ec Qz12ee Qz12ed Qz12ef Qz79e Qz432 Qzdff Qze6a.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz1362 Qz1347 Qz12a7 Qz12a8 Qz1345 Qzebb Qz1333 Qz1342 Qz45e Qz8a6 Qz7ad Qz7ca Qz1296 Qz127e Qz8b4 Qz1e2.
Import Qz1248 Qz1334 Qz1330 Qz1332 Qz993 Qz377.
Import Qz13ab Qz134b Qz134a Qz12a6 Qz1348 Qz12e9 Qz133c Qz1344 Qz1038 Qz953 Qz125f Qz13ac.
Import Qz13ad Qz12bd Qz12c6 Qz1331.
Local Abbreviation replay:=(function_body guestFn_compute_state_root).
Import Qz13ae Qz1373 Qz1367 Qz138f Qz1053 Qz12b3 Qz1260 Qz9b Qz139d Qz12d8 Qz134a Qz1344 Qz13ac Qz12a7 Qz12a6 Qz87e Qz12ea.
Import Qz125e.
Local Definition root_call(p:prog 64):=match p with Call _ f _|DecCall _ _ f _ _=>bool_decide(f=strlit "mpt_root")|_=>false end.
Local Example root_sites:List.filter root_call(subs replay)=[Qz138f.digest;account_digest_site].
Proof. vm_compute;reflexivity. Qed.

Theorem replay_live_digest_pool {F}(start:state 64 F):
mapped start ->base_addr start=n2w sourceBase ->(forall key,List.In key root_constants ->global_word start key) ->
unpaired_releases_from Qz15.entry_call start 0 ->saved_pair_words Qz15.entry_call start 0 ->
checked_live_saved_pairs start ->replay_trie_entry_data start ->
forall node h en site caller args,reached Qz15.entry_call start replay en ->
lreach replay en site caller ->calls_here site(strlit "mpt_root")args ->
((args=[Var Local(strlit "mpt");Var Local(strlit "root")] /\has_word caller(strlit "mpt")h) \/
(args=[Var Local(strlit "state_mpt");Var Local(strlit "out")] /\has_word caller(strlit "state_mpt")h)) ->
memory caller h=panSem.Word node ->node<>n2w 0 ->exists hp live kinds,dv_pool caller hp live kinds /\live node.
Proof.
intros M B Constants P S Sites Entry node h en site caller args Outer At Here Case Cell NZ.
destruct(account_replay_from_entry_data start M B Constants P S Entry)as(Writers & Packets).
pose proof(replay_registry_from_writers start M B Constants P S Writers)as Registry.
assert(In:List.In site(List.filter root_call(subs replay))).
{ apply filter_In;split;[exact(lreach_sub _ _ _ _ At)|].
destruct site;cbn[calls_here]in Here;try contradiction;destruct Here as[-> _];reflexivity. }
assert(Graph:witness_path_graph caller h).
{ rewrite root_sites in In;destruct In as[<-|[<-|[]]];destruct Here as(_ & <-).
- destruct Case as[(_ & Local)|(Bad & _)];[|discriminate Bad].
destruct(storage_digest_has_graph start en caller M B P S Sites Registry Outer At)as(g & hp & out & root & live & kinds & H & G).
unfold has_word in Local,H;rewrite H in Local;injection Local as <-.
exists hp,out,root,(n2w 1),live,kinds;exact G.
- destruct Case as[(Bad & _)|(_ & Local)];[discriminate Bad|].
destruct(account_digest_reached_operation en caller At)as(s & Visit & Path & Mark).
destruct(Entry en Outer)as(ws & cache & lo & hi & Floor & Space & Hp & Al & Lim & Fit & Hi & Ws & Layout & Source & Tables & Trie).
destruct(account_tail_from_trie_frames start en s cache ws lo hi M B Constants P S Outer Floor ltac:(lia) Hp Al Lim Fit Hi Ws Layout Source Tables Trie Visit)
as(g & out & H & _ & _ & hp & row & root & live & kinds & _ & _ & _ & G & Paths & _).
assert(Id:g=h)by(unfold has_word in Local,H;rewrite(lreach_lkeep _ _ _ _ _ (proj2 ProofBatch0064.Qz12a7.account_checked)Path),H in Local;now injection Local);subst g.
destruct(account_frames_from_packets start M B Constants P S Sites Packets en s h out Outer Visit H)as(Plain & Opt).
destruct(account_tail_preservers start en s h out(n2w 1) M B Outer Visit H Plain Opt)as(Atomic & Bind).
assert(Same:forall a b:state 64 F,state_frame b=state_frame a ->account_loop_graph a h out(n2w 1) ->account_loop_graph b h out(n2w 1)).
{ intros a b E;change(account_loop_graph(state_frame a)h out(n2w 1) ->account_loop_graph(state_frame b)h out(n2w 1));now rewrite E. }
assert(Init:account_loop_graph s h out(n2w 1))by(exists hp,root,live,kinds;auto).
destruct(account_replay_at_operation s caller _ _ Same Atomic Bind Init Path Mark)as(endhp & r & l & k & Graph & _).
exists endhp,out,r,(n2w 1),l,k;exact Graph. }
destruct Graph as(hp & out & root & sec & live & kinds & H & _ & _ & _ & _ & _ & Blocks & Fd & (Data & _) & (Root & _) & Valid & _).
rewrite Cell in Root;injection Root as <-.
exists hp,live,kinds;split;[apply dv_pool_memory;exact(conj H(conj Blocks(conj Fd Data)))|destruct Valid;congruence].
Qed.
End Qz13b0.

Module Qz13b1.
Import Base.
Import words.
Import panSem.
Import Parameters.
Import Qz13ae Qz134a Qz1333 Qz993 Qz377 Qz7ad Qz7ca Qz12d8 Qz12cd Qz138c Qz15 Qz1e Qz87e Qz8e2 Qz87a.
Open Scope N_scope.
Theorem replay_setters_from_entry_data {F}(start:state 64 F):
mapped start ->base_addr start=n2w sourceBase ->(forall key,List.In key root_constants ->global_word start key) ->
checked_live_saved_pairs start ->replay_trie_entry_data start ->witness_setters_owned start.
Proof.
intros M B Constants Driver Data.
destruct(checked_pair_order start M B(live_saved_pairs_sound _ (proj1 M)Driver))as(P & S).
destruct(account_replay_from_entry_data start M B Constants P S Data)as(Entry & Packets).
pose proof(replay_registry_from_writers start M B Constants P S Entry)as Registry.
pose proof(account_frames_from_packets start M B Constants P S Driver Packets)as Accounts.
exact(replay_setters_from_storage_passes start M B P S Registry (checked_storage_deletion_frames start M B Driver)
(account_publications_from_loop start M B P S Registry Accounts)).
Qed.
End Qz13b1.

Module Qz13b2.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz123b Qz1bd Qz199 Qzb Qz1e Qz9b Qzf Qzd Qz99 Qz1a0 Qz1dd Qz2c1 Qza0 Qzb0.
Import Parameters.
Import Qz1250 Qz1247 Qz12d6 Qz12d7 Qz124f Qz124e Qz124a Qz12d4 Qz12ea Qz12eb Qz12a5 Qze32 Qz123c Qz819 Qza12 Qzd81 Qz1265 Qz2ef Qz1e3 Qz15 Qz30f Qz1d0 Qz1029 Qz125c Qz248.
Open Scope N_scope.
Import Qz12ec Qz12ee Qz12ed Qz12ef Qz79e Qz432 Qzdff Qze6a.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz12f1 Qz1283 Qz12dd Qz102a Qz1038 Qz1037 Qz953 Qz12b2 Qz306 Qz1e Qze2a Qz2e9.
Import Qz350.
Import Qz10e2 Qz12f3 Qz12f4 Qzcf0 Qz108e Qz12f6 Qz10e9 Qz1d1 Qz12f2 Qzc93 Qz12f5.
Local Abbreviation replay:=(function_body guestFn_compute_state_root).
Local Abbreviation system:=(function_body guestFn_process_unchecked_system_transaction).
Import Qz12f7 Qz12f9 Qz12f8 Qz12fa.
Import SourceSemantics.
Import Qz26 Qz130b Qz1308 Qz1309 Qz131b Qz114a Qz1e2 Qz45f Qzd5b Qz7ad Qz7ca.
Local Opaque guestAst.
Import Qz13aa Qz13ae Qz13af Qz87e Qz377 Qz993 Qz87a.
Theorem initialized_replay_data_from_block_writers input ctxt s0 k:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
checked_live_saved_pairs start ->
(forall b,reached Qz15.entry_call start beacon_call_site b ->lexical_frame_calls beacon_call_site b(ordered_live_replay_block start)other_ordered_block_call) ->
replay_trie_entry_data start.
Proof.
intros D start Sites Writers en En.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
pose proof(declaration_base _ _ _ D)as B;change(base_addr start=n2w sourceBase)in B.
destruct(checked_pair_order start M B(live_saved_pairs_sound _ (proj1 M) Sites))as(P & S).
destruct(initialized_layout_from_ordered_calls input ctxt s0 k en D En P S Writers)as(ws & lo & hi & bs & storage & upper & cache & Hp & Al & Cap & Out & Buf & Gap & Prepared).
pose proof Prepared as(_ & Low & Sp & Hi & Older & Ws & Layout & _).
exists ws,cache,lo,hi;split;[exact Low|split;[exact Sp|split;[exact Hp|split;[exact Al|split;[exact Cap|split;[lia|split;[exact Hi|split;[exact Ws|split;[exact Layout|]]]]]]]]].
exact(prepared_replay_history start en cache upper bs storage ws lo hi M B(installed_root_constants input ctxt s0 k D)P S Sites En Hp Al Cap Out Buf Gap Prepared).
Qed.
End Qz13b2.

Module Qz13b3.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz123b Qz1bd Qz199 Qzb Qz1e Qz9b Qzf Qzd Qz99 Qz1a0 Qz1dd Qz2c1 Qza0 Qzb0.
Import Parameters.
Import Qz1250 Qz1247 Qz12d6 Qz12d7 Qz124f Qz124e Qz124a Qz12d4 Qz12ea Qz12eb Qz12a5 Qze32 Qz123c Qz819 Qza12 Qzd81 Qz1265 Qz2ef Qz1e3 Qz15 Qz30f Qz1d0 Qz1029 Qz125c Qz248.
Open Scope N_scope.
Import Qz12ec Qz12ee Qz12ed Qz12ef Qz79e Qz432 Qzdff Qze6a.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz12f1 Qz1283 Qz12dd Qz102a Qz1038 Qz1037 Qz953 Qz12b2 Qz306 Qz1e Qze2a Qz2e9.
Import Qz350.
Import Qz10e2 Qz12f3 Qz12f4 Qzcf0 Qz108e Qz12f6 Qz10e9 Qz1d1 Qz12f2 Qzc93 Qz12f5.
Local Abbreviation replay:=(function_body guestFn_compute_state_root).
Local Abbreviation system:=(function_body guestFn_process_unchecked_system_transaction).
Import Qz12f7 Qz12f9 Qz12f8 Qz12fa.
Import SourceSemantics.
Import Qz26 Qz130b Qz1308 Qz1309 Qz131b Qz114a Qz1e2 Qz45f Qzd5b Qz7ad Qz7ca.
Local Opaque guestAst.
Import Qz13aa Qz13ae Qz13af Qz87e Qz377 Qz993 Qz87a.
Import Qz13b0 Qz13b1 Qz8e2 Qz1053 Qz13b2.
Theorem initialized_replay_ownership input ctxt s0 k:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
checked_live_saved_pairs start ->
(forall b,reached Qz15.entry_call start beacon_call_site b ->lexical_frame_calls beacon_call_site b(ordered_live_replay_block start)other_ordered_block_call) ->
witness_setters_owned start /\forall node h en site caller args,reached Qz15.entry_call start replay en ->
lreach replay en site caller ->calls_here site(strlit "mpt_root")args ->
((args=[Var Local(strlit "mpt");Var Local(strlit "root")] /\has_word caller(strlit "mpt")h) \/
(args=[Var Local(strlit "state_mpt");Var Local(strlit "out")] /\has_word caller(strlit "state_mpt")h)) ->
memory caller h=panSem.Word node ->node<>n2w 0 ->exists hp live kinds,dv_pool caller hp live kinds /\live node.
Proof.
intros D start Sites Writers.
pose proof(initialized_replay_data_from_block_writers input ctxt s0 k D Sites Writers)as Entry.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
pose proof(declaration_base _ _ _ D)as B;change(base_addr start=n2w sourceBase)in B.
destruct(checked_pair_order start M B(live_saved_pairs_sound _ (proj1 M) Sites))as(P & S).
split;[exact(replay_setters_from_entry_data start M B (installed_root_constants input ctxt s0 k D)Sites Entry)|
exact(replay_live_digest_pool start M B (installed_root_constants input ctxt s0 k D)P S Sites Entry)].
Qed.
End Qz13b3.

Module Qz13b4.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz257 Qz37d Qz489 Qz785 Qz10b3 Qz248 Qz483 Qz487 Qza1 Qza0 Qz1d0 Qz1dd Qz15 Qz1e Qzf Qzd Qz1e3 Qz30f Qz12dc Qz1e2 Qzfa Qzb Qz2ef Qz200.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.






Definition cont_stable:=keeps_key(strlit "cur_cont")leaves_active.
Fixpoint open_callee (fuel:nat) f:bool:=
if bool_decide(f=strlit "frame_open") then true else if leaves_active f then true else
match fuel with O=>false|S d=>match FLOOKUP guest_table f with
|Some(_, (b,_))=>invariant_check cont_stable(open_callee d)b|None=>false end end.




Definition opened_record {F} root(start:state 64 F) rec:=exists en t v,
reached root start(function_body guestFn_frame_open)en /\
evaluate(function_body guestFn_frame_open,en)=(Some(panSem.Return v),t) /\
FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord rec).

Section Origins.
Context {F:Type}(root:prog 64)(start:state 64 F)(rec:word 64).
Hypothesis Code:code start=guest_table.
Let P(s:state 64 F):=FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->opened_record root start rec.













End Origins.

Import extra.
Import Qz485.
End Qz13b4.

Module Qz13b5.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz484 Qz485 Qz257 Qz37d Qz200 Qz275 Qz365 Qz274 Qz203 Qz206 Qzf Qzd Qz1d0 Qz1dd Qza0 Qzfa Qz6f Qzeb Qzb.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.




Lemma ordinary_dispatch_pointer {F}(s z:state 64 F)(b:word 8) result:
code s=guest_table ->has_word s(strlit "op")(w2w b:word 64) ->activation_opcode(w2n b)=false ->
evaluate(dispatcher,s)=(result,z) ->
FLOOKUP(globals z)(strlit "cur_cont")=FLOOKUP(globals s)(strlit "cur_cont").
Proof.
intros C Arg Ordinary Run.
destruct(dispatch_launch_leaf s (w2n b)(w2n_lt b) Arg)as(n & leaf & Route & Same & [Bad|(Keeps & _)]).
- congruence.
- rewrite Same in Run;exact(run_keeps_key _ _ (proj2 active_writer_table)(leaf,s) C Keeps result z Run).
Qed.
End Qz13b5.

Module Qz13b6.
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
Import Qz1d0 Qz1dd Qza0 Qzd Qzf Qz137 Qzc7 Qz1e2 Qz3ba Qz86a Qz2c1 Qz171 Qzb Qz1e Qz9d Qz9c Qz96 Qz1e3 Qzd9f Qzd9e Qzde3 Qz9f6 Qz9f5 Qz9f4.
Open Scope N_scope.
Import Parameters.
Import Qz15 Qz1d9 Qzf50 Qze16 Qz281 Qz8a Qz202 Qz348 Qz3bb Qze91 Qz340 Qzf51 Qzf52 Qz26 Qz7ca Qz7ad Qz2ef Qz9eb Qzaf Qz25e Qz1e.
Import lemmas.
Local Opaque evaluate guest_table.
Import Qzf53 Qzf4f Qz47d Qzb0 Qz99 Qzc4.
Lemma empty_restore {F}(s t:state 64 F)ret:
FLOOKUP(globals s)(strlit "journal_n")=Some(ValWord(n2w 0)) ->
evaluate(restore_body,s)=(Some(panSem.Return ret),t) ->t=empty_locals s.
Proof.
intros Sync Run;change(evaluate(Seq restore_loop (panLang.Return(Const(n2w 0))),s)=(Some(panSem.Return ret),t))in Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
unfold restore_loop in Run;rewrite(evaluate_eqn(While _ _))in Run;cbn[evaluate_body]in Run.
change (Cmp Lower (Var Local(strlit "snap"))(Var Global(strlit "journal_n")))with journal_guard in *.
assert(Never:forall w,eval s journal_guard=Some(ValWord w) ->w=n2w 0).
{ intros w G;destruct(decide(w=n2w 0));[assumption|].
destruct(journal_guard_live s w G n)as(snap & size & L & Q & Less).
unfold has_word in L;change(FLOOKUP(globals s)(strlit "journal_n")=Some(ValWord size))in Q.
rewrite Sync in Q;injection Q as <-;rewrite w2n_n2w in Less;lia. }
destruct(eval s journal_guard)as[[[w]| |]|]eqn:G in Run;try discriminate Run.
rewrite(Never w G)in Run;change(evaluate(panLang.Return(Const(n2w 0)),s)=(Some(panSem.Return ret),t))in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body eval]in Run;destruct(_<=?_)in Run;[now injection Run|discriminate Run].
Qed.
Lemma empty_restore_argument {F}(s t:state 64 F) arg:
code s=guest_table ->FLOOKUP(globals s)(strlit "journal_n")=Some(ValWord(n2w 0)) ->
evaluate(Call(Some(None,None))(strlit "state_restore")[arg],s)=(None,t) ->state_frame t=state_frame s.
Proof.
intros C Size Call;destruct(ordinary_call_exit _ _ _ _ _ Call Logic.I)as(vs & b & ls & rt & rv & z & Args & L & Body & _ & ->).

assert(Fn:FLOOKUP guest_table(strlit "state_restore")=Some([(strlit "snap",One)],(restore_body,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite C,Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Body with evaluate(_,?en)=_=>assert(Same:z=empty_locals en)by(apply(empty_restore en z rv);[exact(Size)|exact Body])end.
subst z;reflexivity.
Qed.
Lemma empty_epilogue_state {F}(s t:state 64 F):
code s=guest_table ->FLOOKUP(globals s)(strlit "journal_n")=Some(ValWord(n2w 0)) ->
evaluate(Qz47d.epilogue_call,s)=(None,t) ->state_frame t=state_frame s.
Proof.
intros C Size Run;destruct(ordinary_call_exit _ _ _ _ _ Run Logic.I)as(vs & b & ls & rt & rv & z & [= <-] & L & Body & _ & ->).
assert(Fn:FLOOKUP guest_table(strlit "frame_epilogue")=Some([],(function_body guestFn_frame_epilogue,One)))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ C Fn L)as ->.
set(en:=set_locals ls(dec_clock s))in *.
cbv[function_body guestFn_frame_epilogue body]in Body.
lazymatch type of Body with evaluate(Seq ?p _,_)=_=>destruct(seq_return_after _ _ _ _ _ (fun x y v H=>falls_through_sound p eq_refl x y _ H) Body)as(mid & Choose & End)end.
assert(Same:state_frame mid=state_frame en).
{ rewrite evaluate_eqn in Choose;cbn[evaluate_body]in Choose;destruct(eval en _)as[[[flag]| |]|]in Choose;try discriminate Choose.
destruct(negb _)in Choose.
- exact(empty_restore_argument en mid (gas_load(strlit "cur_cont")24) C Size Choose).
- rewrite evaluate_eqn in Choose;injection Choose as <-;reflexivity. }
rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;destruct(_<=?_)in End;try discriminate End;injection End as _ <-;exact Same.
Qed.
End Qz13b6.

Module Qz13b7.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz15 Qzd Qzf Qz1e Qz136 Qz96 Qz2d0 Qz12c Qz9f5 Qz9f4 Qz9f6 Qzd9f Qz312 Qz2c4 Qz1d0 Qz1dd Qz1e3 Qz9e8 Qz207 Qz206 Qz2df Qz6f Qzeb Qz70 Qz4f8 Qz36b Qzda1 Qz964 Qza0 Qz2c1 Qzc7 Qz1e2 Qzb.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qzd80.
Import Qzf15 Qz200 Qzef2 Qzeeb Qz136 Qz96 Qz2ef Qz482 Qz203 Qz206 Qz47f Qz8a Qzf16 Qza1 Qzfa Qzeec.
Import Parameters.
Import Qzf4d Qzf4f Qzf33 Qzf38 Qzf4b Qzf56 Qzf54 Qzf40 Qzf0e Qzd81.
Import Qzf57.
Import Qz310 Qz342 Qz33f Qz7ad Qzf58.
Import Qzf59.
Import Qz30f Qz248 Qz351 Qz350 Qzf5a Qz33d Qz33e Qzf5b Qz50f.
Import Qzf5c Qzf5d Qzf11 Qze73.
Import Qz47d Qz202 Qz203.
Import Qzf63 Qzf60 Qz7f8 Qz7f7 Qz7b2 Qzf61 Qz257 Qz37d.
Lemma finish_route_reaches_epilogue {F}(iter site mid:state 64 F):
follows_route finish_edges frame_iteration iter finish_invocation site ->
evaluate(frame_step_select,before_selection iter)=(None,mid) ->
reached frame_iteration iter Qz47d.epilogue_call mid.
Proof.
intros(q1 & s1 & [= <-] & E1 & q2 & u & [= <-] & E2 & q3 & s3 & [= <-] & E3 & q4 & p & [= <-] & E4 & _) Step.
assert(S1:s1=before_selection iter).
{ inversion E1;subst;match goal with H:eval _ _=Some ?v |- _=>change(Some(ValWord(n2w 0))=Some v)in H;injection H as <-;reflexivity end. }
subst s1;destruct(seq_child_cases _ _ _ _ _ E2)as[(Bad & _)|(_ & Eval)];[discriminate Bad|].
change(evaluate(frame_step_select,before_selection iter)=(None,u))in Eval;assert(Eq:u=mid)by(congruence);subst u.
assert(S3:s3=mid)by(inversion E3;reflexivity);subst s3.
destruct(seq_child_cases _ _ _ _ _ E4)as[(Bad & _)|(_ & Skip)];[discriminate Bad|].
change(evaluate(panLang.Skip,mid)=(None,p))in Skip;rewrite evaluate_eqn in Skip;injection Skip as <-.
eapply reached_child;[|apply seq_left_run];eapply reached_child;[|exact E4];eapply reached_child;[|exact E3];eapply reached_child;[|exact E2];eapply reached_child;[apply reached_root|exact E1].
Qed.
End Qz13b7.

Module Qz13b8.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz33d Qz12c Qzc4 Qz1e Qz136 Qz18e Qz471 Qz476 Qz352 Qz36b Qz36a Qz496 Qz2d9 Qz499 Qz12b.
Open Scope N_scope.

Import Qz965 Qz4c6 Qz357 Qz966.
Inductive nested_frames : word 64 ->list(word 64) ->list(word 64*word 64) ->Prop:=
| single_frame ev root:frame_record ev ->w2n root+104<=w2n ev ->nested_frames root [] [(ev,root)]
| allocated_child root stack parent prev tail child rec:
nested_frames root stack ((parent,prev)::tail) ->frame_record child ->w2n child+280<=w2n prev ->
w2n rec+104<=w2n child ->nested_frames root (rec::stack)((child,rec)::(parent,prev)::tail).

Lemma nested_frame_geometry root stack fs:nested_frames root stack fs ->
match fs with []=>False |(ev,rec)::tail=>separated_records ev rec tail /\ record_chain_band ev rec root stack end.
Proof.
intro Frames;induction Frames as[ev root Frame Gap|root stack parent prev tail child rec Old IH Frame Below Gap].
- split;[split;[exact Frame|split;[exact Gap|intros f I;contradiction]]|split;[now left|intros r I;contradiction]].
- destruct IH as(Geo & Root & Older).
pose proof(parent_cells_above parent prev tail (w2n prev) Geo (N.le_refl _))as Above.
split.
+ split;[exact Frame|split;[exact Gap|]].
refine(footprint_implies _ _ _ _ Above);intros a Bound;split;[right|];lia.
+ destruct Geo as((Lo & End & Al) & ParentGap & _).
change(w2n parent+280<=2965299200) in End.
assert(Room:w2n parent+280<=dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
assert(Extend:forall p,record_band parent prev p ->record_band child rec p).
{ intros p [->|(Upper & Space)];right;lia. }
split;[exact(Extend _ Root)|intros p [->|I];[now left|exact(Extend _ (Older _ I))]].
Qed.




Import Qzd Qzf Qzb Qzaf Qz96 Qz789.
Theorem open_nested_child {F}(s t:state 64 F) root stack parent prev tail kind msg sp ret:
mapped s ->guest_arenas s ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord parent) ->
FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord prev) ->
has_word s(strlit "kind")kind ->has_word s(strlit "msg")msg ->
FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) ->w2n sp<=w2n prev ->
nested_frames root stack ((parent,prev)::tail) ->
evaluate(function_body guestFn_frame_open,s)=(Some(panSem.Return ret),t) ->
exists child rec,ret=ValWord child /\FLOOKUP(globals t)(strlit "ev")=Some(ValWord child) /\
FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord rec) /\
nested_frames root (rec::stack)((child,rec)::(parent,prev)::tail).
Proof.
intros M (hp & fp & scratch & (_ & Fp & Sp) & _ & _ & Floor & Order & _) Ev Cur K Msg S Below Stack Run.
rewrite S in Sp;injection Sp as <-.
destruct(nested_frame_geometry _ _ _ Stack)as((Parent & Gap & _) & _).
destruct(frame_open_separation s t parent fp sp ret (proj1 M) Ev Fp S Floor Order ltac:(lia) Parent Run)
as(child & Ret & Kid & Place & _).
destruct(frame_open_record_gap s t parent kind msg ret M Ev (ex_intro _ prev Cur) K Msg Run)
as(actual & rec & A & EvT & RecT & End);rewrite Ret in A;injection A as <-.
exists child,rec;split;[exact Ret|split;[exact EvT|split;[exact RecT|]]].
apply allocated_child;try assumption;lia.
Qed.
End Qz13b8.

Module Qz13b9.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz257 Qz37d Qz489 Qz785 Qz10b3 Qz248 Qz483 Qz487 Qza1 Qza0 Qz1d0 Qz1dd Qz15 Qz1e Qzf Qzd Qz1e3 Qz30f Qz12dc Qz1e2 Qzfa Qzb Qz2ef Qz200.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.


Import Qz13b4 Qz955 Qz33d Qz47c Qz206.
Local Abbreviation previous_operand:=(panLang.Load One(increment(strlit "rec")(n2w 8)) :exp 64).
Definition pop_origin {F} root(start:state 64 F) rec:=exists en,
reached root start finish_pop_cont en /\eval en previous_operand=Some(ValWord rec).
Import asm.
Import Qz341.
Definition pop_assignment (p:prog 64):=match p with
|Assign Global k(panLang.Load One(Op asm.Add[Var Local r;panLang.Const c]))=>
bool_decide(k=strlit "cur_cont") && bool_decide(r=strlit "rec") && bool_decide(c=n2w 8)
|_=>false end.


Definition pop_leaf p:=cont_stable p || pop_assignment p.
End Qz13b9.

Module Qz13ba.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzd Qzf Qzb Qz2da Qz258 Qz256 Qzfa Qz9f4 Qzd9e Qz3c6 Qz1037 Qz136 Qz96 Qz12c Qzd9f Qzda2 Qz275 Qz2c4 Qz200 Qz206 Qz1d0 Qza0.
Open Scope N_scope.
Import Parameters.
Import Qzd80 Qzd8c Qzdfe Qz1e ProtectedGlobal Qz1a0 Qz1e3.
Import Qze74 Qz361.
Import Qzee8 Qz4d0 Qz4c7 Qz12c Qz96.
Import Qzee9 Qzeeb Qze14 Qz489 Qz30f Qze0d Qze13 Qz2ef Qz1dd.
Import Qzeec Qz2e8 Qz2d0 Qz200 Qzee7 Qzeb Qz6f Qz487.
Import Qzef3 Qzef0.
Import Qzfe0 Qz4d4 Qz4d6 Qzef4 Qze04 Qz2da Qz258 Qzef2 Qzeed Qzf36 Qz788 Qzfec RunInvCont Qzfe5 Qzfc1 Qzfaa Qzfb3.
Import SiteEm Qzfed Qzfea Qz469 Qz468 Qz46c Qzefe Qz248 Qz957 Qzfef PlacedSites Qzf0a HandlerFam3 Qzf09 Qzff0 Qz257 Qzfe1 CoreSites2 Qzfb5 Qzfdc Qzef6 Qzefa Qzef9 Qz1ff Qzfe2 Qzfe3 Qz959 Qz483 Qz9b Qzaf Qzb0 Qz2e9 Qz509 Qz1029 Qzfcf Qzfce Qz15e Qzfbd Qzc4 Qz1e6 Qz1e8 Qz160 Qz505 Qzfd6 Qzfd7 Qzfc9 Qzfd5 Qz1e2 Qza1 Qzfb1 Qz135 Qz133 Qzfb0 Qzfbb Qz190 Qz36b Qz956 Qzb4 Qz102a Qz1032 Qz1033 Qz1034 Qz1036 Qz426 Qz424 Qz422 Qz11 Qz3c6 Qz1037 Qzfd8 Qz1031 Qz1e4 Qzd5 Qz1027 Qz1028 Qzfee Qzfe8 CoreSites3 Qz99 Qz2c1 Qz1026 Qz256 Qz1038 Qz255 Qz8ee Qz1252 Qz1253 Qz1254 Qz953 Qz958 Qz1255 Qz1257 Qz1264.
Import alignment.
Import lemmas.
Import list.
Import alist.
Local Opaque guest_table guestAst evaluate dispatcher.
(* Call graph (untrusted helper: only used to enumerate the checked set). *)
Fixpoint callees(p:prog 64):list funname:=match p with
| Dec _ _ _ b|While _ b=>callees b
| Seq a b|If _ a b=>callees a++callees b
| DecCall _ _ g _ b=>g::callees b
| panLang.Call k g _=>g::match k with Some(_,Some(_,(_,h)))=>callees h |_=>[] end
| _=>[] end.
Fixpoint rawstores(p:prog 64):nat:=match p with
| Dec _ _ _ b|While _ b|DecCall _ _ _ _ b=>rawstores b
| Seq a b|If _ a b=>rawstores a+rawstores b
| panLang.Call(Some(_,Some(_,(_,h))))_ _=>rawstores h
| panLang.Store de _=>match ev_offset de with Some _=>0 |None=>1 end
| StoreByte _ _=>1 |_=>0 end.
Definition bodyof f:=match FLOOKUP guest_table f with Some(_,(b,_))=>b |None=>panLang.Skip end.
Fixpoint reach(n:nat)(seen todo:list funname):list funname:=match n with O=>seen |S n=>match todo with []=>seen
| f::rest=>if memb f seen then reach n seen rest else if isW1 f then reach n seen rest else reach n(f::seen)(callees(bodyof f)++rest) end end.
Definition rootS r:=filter(fun f=>negb(isW1 f))(reach 5000 [] [r]).
(* Untrusted span-contract inference: per-parameter maximal offset+size requirement from the body and from callee
   contracts, iterated to a fixpoint. The contracts are trusted only through the vm-checked fcheck below. *)
Fixpoint alook(al:list(varname*option(varname*N)))(x:varname):option(varname*N):=match al with []=>None |(y,o)::r=>if bool_decide(y=x) then o else alook r x end.
Definition resolve al e:=match pform e with Some(x,c)=>match alook al x with Some(p,o)=>Some(p,o+c) |None=>None end |None=>None end.
Fixpoint ilook(ix:list(varname*N))(i:varname):option N:=match ix with []=>None |(j,b)::r=>if bool_decide(j=i) then Some b else ilook r i end.
Definition one al e n:=match resolve al e with Some(x,o)=>[(x,o+n)] |None=>[] end.
Definition onei al(ix:list(varname*N)) e n:=match resolve al e with Some(x,o)=>[(x,o+n)]
|None=>match ipat e with Some(x,i,k,_)=>match alook al x,ilook ix i with Some(p,o),Some b=>[(p,o+b*w2n k)] |_,_=>[] end |None=>[] end end.
Section Inf.
Variable sp:funname->list(nat*N).
Definition callreq al ix f args:=if isW1 f then match wreq1 f args with Some rs=>flat_map(fun r=>onei al ix(fst r)(snd r))rs |None=>[] end
else flat_map(fun jr=>match nth_error args(fst jr)with Some e=>onei al ix e(snd jr) |None=>[] end)(sp f).
Fixpoint ireq al ix(se:senv)(p:prog 64):list(varname*N):=match p with
| Seq a b|If _ a b=>ireq al ix se a++ireq al ix se b
| While g b=>ireq al(ixadd g ix)se b
| Dec y sh e b=>ireq((y,resolve al e)::al)ix((y,sh)::se)b
| DecCall y sh f args b=>callreq al ix f args++ireq((y,None)::al)ix((y,sh)::se)b
| panLang.Call o f args=>callreq al ix f args++match o with Some(_,Some(_,(key,h)))=>ireq((key,None)::al)ix se h |_=>[] end
| panLang.Store de dv=>match ev_offset de with Some _=>[] |None=>match vsize se dv with Some n=>onei al ix de(8*n) |None=>[] end end
| StoreByte de _=>onei al ix de 1
| _=>[] end.
End Inf.
Definition maxreq(rs:list(varname*N))(x:varname):N:=fold_left(fun m r=>if bool_decide(fst r=x) then N.max m(snd r) else m)rs 0.
Fixpoint idx {A}(l:list A)(n:nat):list(nat*A):=match l with []=>[] |a::r=>(n,a)::idx r(S n) end.
Definition spec_of(sp:funname->list(nat*N))(f:funname):list(nat*N):=
let ps:=params f in let rs:=ireq sp(map(fun p=>(fst p,Some(fst p,0)))ps)[] ps(bodyof f) in
filter(fun jr=>negb(N.eqb(snd jr)0))(map(fun jp=>(fst jp,maxreq rs(fst(snd jp))))(idx ps 0)).
Fixpoint tlook(t:list(funname*list(nat*N)))(f:funname):list(nat*N):=match t with []=>[] |(g,s)::r=>if bool_decide(g=f) then s else tlook r f end.
Fixpoint iter(n:nat)(fs:list funname)(t:list(funname*list(nat*N))):list(funname*list(nat*N)):=match n with O=>t |S n=>iter n fs(map(fun f=>(f,spec_of(tlook t)f))fs) end.
Definition roots:=map strlit["pre_ecrecover";"pre_sha256";"pre_ripemd160";"pre_identity";"pre_modexp";"pre_alt_bn128_add";"pre_alt_bn128_mul";
"pre_alt_bn128_pairing_check";"pre_blake2f";"pre_kzg_point_evaluation";"pre_bls_g1_add";"pre_bls_g1_msm";"pre_bls_g2_add";"pre_bls_g2_msm";
"pre_bls_pairing";"pre_bls_map_fp_to_g1";"pre_bls_map_fp2_to_g2";"pre_p256verify"].
Definition allS:=fold_left(fun acc r=>acc++filter(fun f=>negb(memb f acc))(rootS r))roots [].
Definition T:=iter 30 allS [].
Definition spT:=tlook T.
Definition rootok(r:funname):bool:=
let calleesHere:=rootS r in
chk isW1 wreq1 spT(fun g=>memb g calleesHere)[] [] [] [] (bodyof r) &&
forallb(fcheck isW1 wreq1 spT(fun g=>memb g calleesHere)[]) calleesHere.
Definition closed:=map strlit["pre_identity";"pre_bls_g1_add";"pre_bls_g1_msm";"pre_bls_g2_add";"pre_bls_g2_msm";"pre_bls_pairing";"pre_bls_map_fp2_to_g2";"pre_bls_map_fp_to_g1"].
Example closed_ok:forallb rootok closed=true.
Proof. vm_compute;reflexivity. Qed.
Section Closed.
Context {F:Type}(r:funname)(H:N)(start:state 64 F).
Hypothesis Ir:In r closed.
Hypothesis C:code start=guest_table.
Hypothesis Hd:H<dimword 64.
Hypothesis HS:scratchStart<=H.
Hypothesis HAall:forall y sh args tl(s:state 64 F),reached(bodyof r)start(DecCall y sh(strlit "alloc")args tl)s ->
exists hp,FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) /\w2n hp<=scratchStart.
Lemma closed_root:rootok r=true.
Proof. pose proof closed_ok as A;rewrite forallb_forall in A;exact(A r Ir). Qed.
Lemma closed_fall f:memb f(rootS r)=true ->fcheck isW1 wreq1 spT(fun g=>memb g(rootS r))[] f=true.
Proof. intro M;pose proof closed_root as A;apply andb_true_iff in A as(_ & A);rewrite forallb_forall in A;exact(A f(memb_in f _ M)). Qed.
Lemma closed_chk:chk isW1 wreq1 spT(fun g=>memb g(rootS r))[] [] [] [] (bodyof r)=true.
Proof. pose proof closed_root as A;apply andb_true_iff in A;tauto. Qed.
Lemma okH0:okH H [] start.
Proof. intros x c p I;destruct I. Qed.
Lemma sok0:sok [] start.
Proof. intros x sh G;discriminate G. Qed.
Lemma okG0 q(u:state 64 F):reached(bodyof r)start q u ->okG H [] u.
Proof. intros _ g c p I;destruct I. Qed.




Theorem closed_byte b0 e0 de dv(s:state 64 F) dst:act isW1(bodyof r)start b0 e0(StoreByte de dv)s ->eval s de=Some(ValWord dst) ->w2n dst+1<=H.
Proof. exact(act_byte isW1 wreq1 spT _ [] H(bodyof r)start [] [] C Hd HS HAall closed_chk okG0 okH0 sok0 closed_fall b0 e0 de dv s dst). Qed.
Theorem closed_wcall b0 e0 q(s:state 64 F) f args:act isW1(bodyof r)start b0 e0 q s ->calls_here q f args ->isW1 f=true ->
exists rs,wreq1 f args=Some rs /\forall x n a,In(x,n)rs ->eval s x=Some(ValWord a) ->w2n a+n<=H.
Proof. exact(act_wcall isW1 wreq1 spT _ [] H(bodyof r)start [] [] C Hd HS HAall closed_chk okG0 okH0 sok0 closed_fall b0 e0 q s f args). Qed.
End Closed.
End Qz13ba.

Module Qz13bb.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzd Qzf Qzb Qz2da Qz258 Qz256 Qzfa Qz9f4 Qzd9e Qz3c6 Qz1037 Qz136 Qz96 Qz12c Qzd9f Qzda2 Qz275 Qz2c4 Qz200 Qz206 Qz1d0 Qza0.
Open Scope N_scope.
Import Parameters.
Import Qzd80 Qzd8c Qzdfe Qz1e ProtectedGlobal Qz1a0 Qz1e3.
Import Qze74 Qz361.
Import Qzee8 Qz4d0 Qz4c7 Qz12c Qz96.
Import Qzee9 Qzeeb Qze14 Qz489 Qz30f Qze0d Qze13 Qz2ef Qz1dd.
Import Qzeec Qz2e8 Qz2d0 Qz200 Qzee7 Qzeb Qz6f Qz487.
Import Qzef3 Qzef0.
Import Qzfe0 Qz4d4 Qz4d6 Qzef4 Qze04 Qz2da Qz258 Qzef2 Qzeed Qzf36 Qz788 Qzfec RunInvCont Qzfe5 Qzfc1 Qzfaa Qzfb3.
Import SiteEm Qzfed Qzfea Qz469 Qz468 Qz46c Qzefe Qz248 Qz957 Qzfef PlacedSites Qzf0a HandlerFam3 Qzf09 Qzff0 Qzfe1 CoreSites2 Qzfb5 Qzfdc Qzef6 Qzefa Qzef9 Qz1ff Qzfe2 Qzfe3 Qz959 Qz483 Qz9b Qzaf Qzb0 Qz2e9 Qz509 Qzfcf Qzfce Qz15e Qzfbd Qzc4 Qz1e6 Qz1e8 Qz160 Qz505 Qzfd6 Qzfd7 Qzfc9 Qzfd5 Qz1e2 Qza1 Qzfb1 Qz135 Qz133 Qzfb0 Qzfbb Qz190 Qz36b Qz956 Qzb4 Qz102a Qz1032 Qz1033 Qz1034 Qz1036 Qz426 Qz424 Qz422 Qz11 Qz3c6 Qzfd8 Qz1031 Qz1e4 Qzd5 Qz1027 Qz1028 Qzfee Qzfe8 CoreSites3 Qz99 Qz2c1 Qz1026 Qz8ee Qz1252 Qz1253 Qz1254 Qz953 Qz958 Qz1255 Qz1256 Qz1257 Qz1037 Qz257 Qz1258 Qz1259 Qz125a Qz1038 Qz125b Qz1029 Qz125c Qz256 Qz255.
Import alignment.
Import lemmas.
Import list.
Import alist.
Local Opaque guest_table guestAst evaluate dispatcher.
(* divmnu keeps every cell at or above its q/r/u256_ws spans: the memory-preservation form used by scanned_division_frame. *)
Definition dk_stat:renv:=[(strlit "u256_ws",216)].
Example dk_checked:itrk dv_rl dk_stat [] dv_env dv_ie dv_body=true /\
forallb(fun q=>match q with panLang.Store de _=>match ev_offset de with None=>true |_=>false end |StoreByte _ _=>false |_=>true end)(subs dv_body)=true /\
checked_writes dv_body=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem divmnu_keeps {F}(en out:state 64 F) rv(q r m n ws addr:word 64):code en=guest_table ->
has_word en(strlit "q")q ->has_word en(strlit "r")r ->has_word en(strlit "m")m ->has_word en(strlit "n")n ->
1<=w2n n ->w2n n<=w2n m ->w2n n<=8 ->w2n m<=16 ->
w2n q+128<=w2n addr ->w2n r+64<=w2n addr ->FLOOKUP(globals en)(strlit "u256_ws")=Some(ValWord ws) ->w2n ws+216<=w2n addr ->
evaluate(function_body guestFn_divmnu,en)=(Some(panSem.Return rv),out) ->memory out addr=memory en addr.
Proof.
intros C Hq Hr Hm Hn N1 Nm N8 M16 Bq Br Gw Bw E.
pose proof(w2n_lt addr)as Ha;set(H:=w2n addr).
destruct dk_checked as(A & Syn & Chk).
destruct dv_checked as(_ & Kmn & Rk).
repeat rewrite andb_true_iff in Kmn;destruct Kmn as(((Km & Nm') & Kn) & Nn').
assert(O:okH H dv_env en).
{ intros x c p[Eq|[Eq|[]]]L;injection Eq as <- <-;[unfold has_word in Hq;rewrite Hq in L|unfold has_word in Hr;rewrite Hr in L];injection L as <-;unfold H;lia. }
assert(Oi:iok dv_ie en).
{ intros x lo hi[Eq|[Eq|[]]];injection Eq as <- <- <-;[exists m;split;[exact Hm|lia]|exists n;split;[exact Hn|lia]]. }
assert(R:rok dv_rl en).
{ intros a b wa wb[Eq|[]]La Lb;injection Eq as <- <-;unfold has_word in Hm,Hn;rewrite Hm in La;rewrite Hn in Lb;injection La as <-;injection Lb as <-;exact Nm. }
assert(Kw:keeps_key(strlit "u256_ws")(sallow(strlit "u256_ws"))dv_body=true).
{ unfold root_keeps in Rk;rewrite forallb_forall in Rk;exact(Rk(strlit "u256_ws",640)(or_introl eq_refl)). }
assert(Cl:forallb(entry_ok(strlit "u256_ws")(sallow(strlit "u256_ws")))(functions guestAst)=true)by exact(stat_closed_g _ 640(or_introl eq_refl)).
assert(HG:forall p(x:state 64 F),lreach dv_body en p x ->okG H dk_stat x).
{ intros p x Rx g c p0[Eq|[]]L;injection Eq as <- <-.
rewrite(proj2(reached_keeps_key _ _ Cl dv_body en p x C Kw(lreach_reached _ _ _ _ Rx)))in L;rewrite Gw in L;injection L as <-;unfold H;lia. }
assert(RK:forall p(x:state 64 F),lreach dv_body en p x ->rok dv_rl x).
{ intros p x Rx a b wa wb I La Lb;destruct I as[Eq|[]];injection Eq as <- <-.
rewrite(lreach_lkeep _ _ en p x(proj2(andb_true_iff _ _)(conj Km Nm'))Rx)in La.
rewrite(lreach_lkeep _ _ en p x(proj2(andb_true_iff _ _)(conj Kn Nn'))Rx)in Lb.
exact(R _ _ wa wb(or_introl eq_refl)La Lb). }
assert(So:sok [] en)by(intros x sh G;discriminate G).
destruct dvC_ok as(A1 & A2 & A3).
assert(Split:forall q0(u:state 64 F),reached dv_body en q0 u ->lreach dv_body en q0 u \/exists g,In g dvC /\In q0(subs(bodyof g))).
{ intros q0 u Ru;exact(reached_closure dv_body en dvC C
(fun f I=>memb_in f dvC(proj1(forallb_forall _ _)A1 f I))
(fun g f Ig If=>memb_in f dvC(proj1(forallb_forall _ _)(proj1(forallb_forall _ _)A2 g Ig)f If))q0 u Ru). }
assert(Lay:table_writes_separate dv_body en addr).
{ split.
- intros de dv0 s dst v Rs D V;destruct(Split _ _ Rs)as[L|(g & Ig & Iq)].
+ pose proof(proj1(forallb_forall _ _)Syn _(lreach_sub _ _ _ _ L))as K;cbn in K.
destruct(ev_offset de)eqn:Ko;[discriminate K|].
pose proof(itrk_store dv_rl dk_stat H dv_body en ltac:(unfold H;change(dimword 64)with 18446744073709551616 in Ha|-*;lia)HG RK [] dv_env dv_ie de dv0 s dst v A O Oi So L Ko D V)as Bd.
apply misses_below;unfold H in Bd;lia.
+ exfalso;pose proof(proj1(forallb_forall _ _)(proj1(forallb_forall _ _)A3 g Ig)_ Iq)as NS;discriminate NS.
- intros de dv0 s dst Rs D;exfalso;destruct(Split _ _ Rs)as[L|(g & Ig & Iq)].
+ pose proof(proj1(forallb_forall _ _)Syn _(lreach_sub _ _ _ _ L))as K;discriminate K.
+ pose proof(proj1(forallb_forall _ _)(proj1(forallb_forall _ _)A3 g Ig)_ Iq)as NS;discriminate NS. }
exact(run_memory_cell dv_body en addr C Lay(dv_body,en)(reached_root _ _)Chk _ out E).
Qed.
End Qz13bb.

Module Qz13bc.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzd Qzf Qzb Qz2da Qz258 Qz256 Qzfa Qz9f4 Qzd9e Qz3c6 Qz1037 Qz136 Qz96 Qz12c Qzd9f Qzda2 Qz275 Qz2c4 Qz200 Qz206 Qz1d0 Qza0.
Open Scope N_scope.
Import Parameters.
Import Qzd80 Qzd8c Qzdfe Qz1e ProtectedGlobal Qz1a0 Qz1e3.
Import Qze74 Qz361.
Import Qzee8 Qz4d0 Qz4c7 Qz12c Qz96.
Import Qzee9 Qzeeb Qze14 Qz489 Qz30f Qze0d Qze13 Qz1dd.
Import Qzeec Qz2e8 Qz2d0 Qz200 Qzee7 Qzeb Qz6f Qz487.
Import Qzef3 Qzef0.
Import Qzfe0 Qz4d4 Qz4d6 Qzef4 Qze04 Qz2da Qz258 Qzef2 Qzeed Qzf36 Qz788 Qzfec RunInvCont Qzfe5 Qzfc1 Qzfaa Qzfb3.
Import SiteEm Qzfed Qzfea Qz469 Qz468 Qz46c Qzefe Qz248 Qz957 Qzfef PlacedSites Qzf0a HandlerFam3 Qzf09 Qzff0 Qzfe1 CoreSites2 Qzfb5 Qzfdc Qzef6 Qzefa Qzef9 Qz1ff Qzfe2 Qzfe3 Qz959 Qz483 Qz9b Qzaf Qzb0 Qz2e9 Qz509 Qzfcf Qzfce Qz15e Qzfbd Qzc4 Qz1e6 Qz1e8 Qz160 Qz505 Qzfd6 Qzfd7 Qzfc9 Qzfd5 Qz1e2 Qza1 Qzfb1 Qz135 Qz133 Qzfb0 Qzfbb Qz190 Qz36b Qz956 Qzb4 Qz102a Qz1032 Qz1033 Qz1034 Qz1036 Qz426 Qz424 Qz422 Qz11 Qz3c6 Qzfd8 Qz1031 Qz1e4 Qzd5 Qz1027 Qz1028 Qzfee Qzfe8 CoreSites3 Qz99 Qz2c1 Qz1026 Qz8ee Qz1252 Qz1253 Qz1254 Qz953 Qz958 Qz1255 Qz1256 Qz1257 Qz1037 Qz257 Qz1258 Qz1259 Qz125a Qz1038 Qz125b Qz1029 Qz125c Qz256 Qz255 Qz13bb Qzcd2 Qz2ee Qzcd1 Qzcca Qz2ef.
Import alignment.
Import lemmas.
Import list.
Import alist.
Local Opaque guest_table guestAst evaluate dispatcher.
(* scanned_division_frame with its divmnu premise discharged by divmnu_keeps. *)
Example scan_keeps_ws:keeps_key(strlit "u256_ws")(sallow(strlit "u256_ws"))scan_suffix=true.
Proof. vm_compute;reflexivity. Qed.


(* digits_divmod level: from a nonzero divisor and m<=8, the scan suffix (clears plus the divmnu call) keeps every cell at or
   above u256_ws+416. The divmnu-entry facts q=ws+216 and u256_ws=ws come from nonzero_workspace_suffix and reached_keeps_key. *)
Example body_keeps_ws:keeps_key(strlit "u256_ws")(sallow(strlit "u256_ws"))scan_body=true.
Proof. vm_compute;reflexivity. Qed.
End Qz13bc.

Module Qz13bd.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzd Qzf Qzb Qz2da Qz258 Qz256 Qzfa Qz9f4 Qzd9e Qz3c6 Qz1037 Qz136 Qz96 Qz12c Qzd9f Qzda2 Qz275 Qz2c4 Qz200 Qz206 Qz1d0 Qza0.
Open Scope N_scope.
Import Parameters.
Import Qzd80 Qzd8c Qzdfe Qz1e ProtectedGlobal Qz1a0 Qz1e3.
Import Qze74 Qz361.
Import Qzee8 Qz4d0 Qz4c7 Qz12c Qz96.
Import Qzee9 Qzeeb Qze14 Qz489 Qz30f Qze0d Qze13 Qz1dd.
Import Qzeec Qz2e8 Qz2d0 Qz200 Qzee7 Qzeb Qz6f Qz487.
Import Qzef3 Qzef0.
Import Qzfe0 Qz4d4 Qz4d6 Qzef4 Qze04 Qz2da Qz258 Qzef2 Qzeed Qzf36 Qz788 Qzfec RunInvCont Qzfe5 Qzfc1 Qzfaa Qzfb3.
Import SiteEm Qzfed Qzfea Qz469 Qz468 Qz46c Qzefe Qz248 Qz957 Qzfef PlacedSites Qzf0a HandlerFam3 Qzf09 Qzff0 Qzfe1 CoreSites2 Qzfb5 Qzfdc Qzef6 Qzefa Qzef9 Qz1ff Qzfe2 Qzfe3 Qz959 Qz483 Qz9b Qzaf Qzb0 Qz2e9 Qz509 Qzfcf Qzfce Qz15e Qzfbd Qzc4 Qz1e6 Qz1e8 Qz160 Qz505 Qzfd6 Qzfd7 Qzfc9 Qzfd5 Qz1e2 Qza1 Qzfb1 Qz135 Qz133 Qzfb0 Qzfbb Qz190 Qz36b Qz956 Qzb4 Qz102a Qz1032 Qz1033 Qz1034 Qz1036 Qz426 Qz424 Qz422 Qz11 Qz3c6 Qzfd8 Qz1031 Qz1e4 Qzd5 Qz1027 Qz1028 Qzfee Qzfe8 CoreSites3 Qz99 Qz2c1 Qz1026 Qz8ee Qz1252 Qz1253 Qz1254 Qz953 Qz958 Qz1255 Qz1256 Qz1257 Qz1037 Qz257 Qz1258 Qz1259 Qz125a Qz1038 Qz125b Qz1029 Qz125c Qz256 Qz255 Qz13bb Qzcd2 Qz2ee Qzcd1 Qzcca Qz2ef.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import Qz13bc Qzc7 Qz2c1 Qzcc5 Qz2ee Qz4c4 Qzccf Qzcd0 Qz163 Qz1e Qz99 Qzcd1 Qzcd2.
Import extra.
Local Opaque guest_table guestAst evaluate dispatcher.
(* m<=16 variants of divider_call_above / workspace_division_tail / scanned_division_frame (the existing m<=8 theorems are
   unchanged). The n=1 branch is single_digit_workspace_frame (no cap on m); the n>=2 branch is the divmnu premise. *)
Theorem divider_call_above16 {F}(s t:state 64 F) q r m n addr:
code s=guest_table ->has_word s(strlit "q")q ->has_word s(strlit "r")r ->has_word s(strlit "mm")m ->has_word s(strlit "n")n ->
0<w2n n<=w2n m ->w2n m<=16 ->w2n q+8*w2n m<=w2n addr ->r<>addr ->
(forall en out ret,reached divide_call s (function_body guestFn_divmnu) en ->
has_word en(strlit "q")q ->has_word en(strlit "r")r ->has_word en(strlit "m")m ->has_word en(strlit "n")n ->2<=w2n n ->
evaluate(function_body guestFn_divmnu,en)=(Some(panSem.Return ret),out) ->memory out addr=memory en addr) ->
evaluate(divide_call,s)=(None,t) ->memory t addr=memory s addr.
Proof.
intros C Q Rem M Nn Bound Cap Fit Sep Multi Run;destruct(ordinary_call_exit _ _ _ _ _ Run Logic.I) as(vs & pc & ls & rt & ret & mid & Args & L & Body & _ & ->).
assert(Clock:clock s<>0) by(intro Zero;pose proof Run as Bad;rewrite(evaluate_eqn divide_call) in Bad;cbn [divide_call evaluate_body] in Bad;rewrite Args,L,Zero in Bad;discriminate Bad).
cbn [division_args List.map local_arg OPT_MMAP eval] in Args;rewrite Q,Rem,M,Nn in Args.
destruct(FLOOKUP(locals s)(strlit "u")) as[inp|] eqn:U;[|discriminate Args];destruct(FLOOKUP(locals s)(strlit "v")) as[den|] eqn:V;[injection Args as <-|discriminate Args].
assert(D:FLOOKUP guest_table(strlit "divmnu")=Some(div_params,(function_body guestFn_divmnu,One))) by(vm_compute;reflexivity).
assert(E:Qz1d0.entry_call s(strlit "divmnu")division_args pc ls rt) by(exists[ValWord q;ValWord r;inp;ValWord m;den;ValWord n];split;[cbn [division_args List.map OPT_MMAP local_arg eval];rewrite Q,Rem,M,Nn,U,V;reflexivity|auto]).
rewrite C in L;destruct(point_dispatch _ _ _ _ D _ _ _ _ L) as(-> & ->).
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st) in * end.
assert(S:has_word en(strlit "q")q /\has_word en(strlit "r")r /\has_word en(strlit "m")m /\has_word en(strlit "n")n)
by(unfold en,has_word;cbn [div_params set_locals locals list.ZIP list.MAP List.map];rewrite !FLOOKUP_FUPDATE_LIST;auto).
destruct S as(Qe & Re & Me & Ne).
destruct(N.eq_dec (w2n n) 1) as[One|Many].
- assert(Eq:n=n2w 1) by(rewrite <-One,n2w_w2n;reflexivity).
rewrite Eq in Ne;exact(single_digit_workspace_frame en mid q r m addr ret C Ne Qe Re Me Fit Sep Body).
- apply(Multi en mid ret);try assumption;[eapply reached_child;[apply reached_root|eapply called_run;exact E]|lia].
Qed.
Theorem workspace_division_tail16 {F}(s t:state 64 F) q r m n addr ret:
mapped s ->division_tail_layout s q r m n ->0<w2n n<=w2n m ->w2n m<=16 ->
w2n q+8*w2n m<=w2n addr ->w2n r+64<=w2n addr ->
(forall en out rv,reached division_tail s (function_body guestFn_divmnu) en ->
has_word en(strlit "q")q ->has_word en(strlit "r")r ->has_word en(strlit "m")m ->has_word en(strlit "n")n ->2<=w2n n ->
evaluate(function_body guestFn_divmnu,en)=(Some(panSem.Return rv),out) ->memory out addr=memory en addr) ->
evaluate(division_tail,s)=(Some(panSem.Return ret),t) ->memory t addr=memory s addr.
Proof.
intros M Layout Bound Cap Qroom Rroom Multi Run.
destruct(returning_sequence reset_i _ s t ret eq_refl Run) as(a & Reset & Rest).
assert(L1:division_tail_layout a q r m n) by(eapply(unaffected_division_slots reset_i s a q r m n);[intros key [<-|[<-|[<-|[<-|[]]]]];reflexivity|exact Reset|exact Layout]).
pose proof(arithmetic_body_sound _ (arithmetic_functions_sound 4) reset_i eq_refl s a _ (proj1 M) Reset) as Ga.
assert(Ma:mapped a) by exact(mapped_preserved _ _ _ _ Reset M).
destruct(returning_clear (strlit "r") 8 _ a t r addr ret ltac:(discriminate) ltac:(vm_compute;reflexivity) (proj1(proj2 L1)) Rroom Rest) as(b & Clear & Body & W).
assert(L2:division_tail_layout b q r m n) by(eapply(unaffected_division_slots clear_r a b q r m n);[intros key [<-|[<-|[<-|[<-|[]]]]];reflexivity|exact Clear|exact L1]).
destruct(L2) as(Qb & Rb & Mb & Nb);pose proof(mapped_preserved _ _ _ _ Clear Ma) as MapB.
destruct(returning_sequence divide_call finish_digits b t ret eq_refl Body) as(v & Divide & Finish).
assert(Reach:reached division_tail s divide_call b).
{ eapply reached_child;[eapply reached_child;[eapply reached_child;[apply reached_root|exact(seq_right_run _ _ _ _ Reset)]|exact(seq_right_run _ _ _ _ Clear)]|apply seq_left_run]. }
pose proof(divider_call_above16 b v q r m n addr (proj1 MapB) Qb Rb Mb Nb Bound Cap Qroom ltac:(intro Eq;rewrite Eq in Rroom;lia)
(fun en out rv R=>Multi en out rv (reached_trans _ _ _ _ _ _ Reach R)) Divide) as D.
pose proof(arithmetic_body_sound _ (arithmetic_functions_sound 4) finish_digits ltac:(vm_compute;reflexivity) v t _ (eq_trans(evaluate_code_invariant _ _ _ _ Divide)(proj1 MapB)) Finish) as Gt.
rewrite(f_equal fst Gt:memory t=memory v),D,W,(f_equal fst Ga:memory a=memory s);reflexivity.
Qed.
Theorem scanned_division_frame16 {F}(s t:state 64 F) q r m n addr ret:
mapped s ->division_tail_layout s q r m n ->0<w2n n ->w2n m<=16 ->
w2n q+128<=w2n addr ->w2n r+64<=w2n addr ->
(forall en out rv,reached scan_suffix s (function_body guestFn_divmnu) en ->
has_word en(strlit "q")q ->has_word en(strlit "r")r ->has_word en(strlit "m")m ->has_word en(strlit "n")n ->
2<=w2n n<=w2n m ->evaluate(function_body guestFn_divmnu,en)=(Some(panSem.Return rv),out) ->memory out addr=memory en addr) ->
evaluate(scan_suffix,s)=(Some(panSem.Return ret),t) ->memory t addr=memory s addr.
Proof.
intros M Layout Pos Cap Qroom Rroom Multi Run;rewrite Qz4c4.scan_blocks in Run.
destruct(returned_decl _ _ _ _ _ _ _ Run) as(i & last & [= <-] & Body & ->).
lazymatch type of Body with evaluate(_,?st)=_=>set(h:=st) in * end.
assert(Lh:division_tail_layout h q r m n) by(unfold h,division_tail_layout,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Layout).
destruct(returning_clear (strlit "q") 16 _ h last q addr ret ltac:(discriminate) ltac:(vm_compute;reflexivity) (proj1 Lh) Qroom Body) as(g & Clear & GE & ClearMem).
assert(Lg:division_tail_layout g q r m n) by(eapply(unaffected_division_slots clear_q h g q r m n);[intros key [<-|[<-|[<-|[<-|[]]]]];reflexivity|exact Clear|exact Lh]).
pose proof(mapped_preserved _ h g _ Clear M) as Mg.
change(evaluate(Seq shorter division_tail,g)=(Some(panSem.Return ret),last)) in GE.
rewrite(evaluate_eqn(Seq _ _)) in GE;cbn [evaluate_body] in GE;rewrite fix_clock_evaluate in GE.
destruct(evaluate(shorter,g)) as[[exit|]u] eqn:Guard.
- injection GE as -> ->;pose proof(arithmetic_body_sound _ (arithmetic_functions_sound 4) shorter ltac:(vm_compute;reflexivity) g last _ (proj1 Mg) Guard) as Obs.
change(memory last addr=memory s addr);rewrite(f_equal fst Obs:memory last=memory g),ClearMem;reflexivity.
- destruct(shorter_falls g u m n (conj Mg(conj(proj1(proj2(proj2 Lg)))(proj2(proj2(proj2 Lg))))) Guard) as(-> & Le).
assert(Reach:reached scan_suffix s division_tail g).
{ rewrite Qz4c4.scan_blocks;eapply reached_child;[eapply reached_child;[eapply reached_child;[apply reached_root|eapply dec_run;reflexivity]|exact(seq_right_run _ _ _ _ Clear)]|exact(seq_right_run _ _ _ _ Guard)]. }
change(memory last addr=memory s addr);rewrite(workspace_division_tail16 g last q r m n addr ret Mg Lg (conj Pos Le) Cap ltac:(lia) Rroom);[exact ClearMem| |exact GE].
intros en out rv R Q Rem Mm Nn Big;apply(Multi en out rv (reached_trans _ _ _ _ _ _ Reach R) Q Rem Mm Nn);lia || assumption.
Qed.
(* The m<=16 divmnu premise discharged by divmnu_keeps. *)
Theorem scanned_division_keeps16 {F}(s t:state 64 F) q r m n ws addr ret:
mapped s ->division_tail_layout s q r m n ->0<w2n n ->w2n n<=8 ->w2n m<=16 ->
w2n q+128<=w2n addr ->w2n r+64<=w2n addr ->
FLOOKUP(globals s)(strlit "u256_ws")=Some(ValWord ws) ->w2n ws+216<=w2n addr ->
evaluate(scan_suffix,s)=(Some(panSem.Return ret),t) ->memory t addr=memory s addr.
Proof.
intros M L Pn N8 Mm Bq Br Gw Bw E.
refine(scanned_division_frame16 s t q r m n addr ret M L Pn Mm Bq Br _ E).
intros en out rv Re Hq Hr Hm Hn Nm Ev.
assert(Cl:forallb(entry_ok(strlit "u256_ws")(sallow(strlit "u256_ws")))(functions guestAst)=true)by exact(stat_closed_g _ 640(or_introl eq_refl)).
pose proof(proj2(reached_keeps_key _ _ Cl scan_suffix s _ en(proj1 M)scan_keeps_ws Re))as Gen.
rewrite Gw in Gen.
exact(divmnu_keeps en out rv q r m n ws addr(path_code _ _(proj1 M)_ _ Re)Hq Hr Hm Hn ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)Bq Br Gen Bw Ev).
Qed.
End Qz13bd.

Module Qz13be.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzd Qzf Qzb Qz2da Qz258 Qz256 Qzfa Qz9f4 Qzd9e Qz3c6 Qz1037 Qz136 Qz96 Qz12c Qzd9f Qzda2 Qz275 Qz2c4 Qz200 Qz206 Qz1d0 Qza0.
Open Scope N_scope.
Import Parameters.
Import Qzd80 Qzd8c Qzdfe Qz1e ProtectedGlobal Qz1a0 Qz1e3.
Import Qze74 Qz361.
Import Qzee8 Qz4d0 Qz4c7 Qz12c Qz96.
Import Qzee9 Qzeeb Qze14 Qz489 Qz30f Qze0d Qze13 Qz1dd.
Import Qzeec Qz2e8 Qz2d0 Qz200 Qzee7 Qzeb Qz6f Qz487.
Import Qzef3 Qzef0.
Import Qzfe0 Qz4d4 Qz4d6 Qzef4 Qze04 Qz2da Qz258 Qzef2 Qzeed Qzf36 Qz788 Qzfec RunInvCont Qzfe5 Qzfc1 Qzfaa Qzfb3.
Import SiteEm Qzfed Qzfea Qz469 Qz468 Qz46c Qzefe Qz248 Qz957 Qzfef PlacedSites Qzf0a HandlerFam3 Qzf09 Qzff0 Qzfe1 CoreSites2 Qzfb5 Qzfdc Qzef6 Qzefa Qzef9 Qz1ff Qzfe2 Qzfe3 Qz959 Qz483 Qz9b Qzaf Qzb0 Qz2e9 Qz509 Qzfcf Qzfce Qz15e Qzfbd Qzc4 Qz1e6 Qz1e8 Qz160 Qz505 Qzfd6 Qzfd7 Qzfc9 Qzfd5 Qz1e2 Qza1 Qzfb1 Qz135 Qz133 Qzfb0 Qzfbb Qz190 Qz36b Qz956 Qzb4 Qz102a Qz1032 Qz1033 Qz1034 Qz1036 Qz426 Qz424 Qz422 Qz11 Qz3c6 Qzfd8 Qz1031 Qz1e4 Qzd5 Qz1027 Qz1028 Qzfee Qzfe8 CoreSites3 Qz99 Qz2c1 Qz1026 Qz8ee Qz1252 Qz1253 Qz1254 Qz953 Qz958 Qz1255 Qz1256 Qz1257 Qz1037 Qz257 Qz1258 Qz1259 Qz125a Qz1038 Qz125b Qz1029 Qz125c Qz256 Qz255 Qz13bb Qzcd2 Qz2ee Qzcd1 Qzcca Qz2ef.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import Qz13bc Qzc7 Qz2c1 Qzcc5 Qz2ee Qz4c4 Qzccf Qzcd0 Qz163 Qz1e Qz99 Qzcd1 Qzcd2.
Import extra.
Import Qz13bd Qzccb Qzccc Qz351 Qz8e Qz509 Qz8cd Qz15 Qz3b1 Qz8e0 Qz2ef Qz8a Qz22.
Local Opaque guest_table guestAst evaluate dispatcher.
(* Zero guards of u256_divmod (b) and u256_mulmod (m) -> divisor_nonzero at the digits_divmod entry (d). *)
Definition key_limb(key:mlstring) i:exp 64:=RField i(Var Local key).
Definition zero_guard(key:mlstring)(ret:exp 64):prog 64:=
If(Cmp asm.Equal(Op asm.Or[key_limb key 0;key_limb key 1;key_limb key 2;key_limb key 3])(panLang.Const(n2w 0)))
(panLang.Return ret)panLang.Skip.
Lemma zero_guard_passed {F}key ret(s t:state 64 F):evaluate(zero_guard key ret,s)=(None,t) ->divisor_nonzero s key.
Proof.
unfold zero_guard;intro E;rewrite evaluate_eqn in E;cbn [evaluate_body eval OPT_MMAP] in E.
destruct(eval s(key_limb key 0)) as[a|] eqn:A;[|discriminate E].
destruct(eval s(key_limb key 1)) as[b|] eqn:B;[|discriminate E].
destruct(eval s(key_limb key 2)) as[c|] eqn:C;[|discriminate E].
destruct(eval s(key_limb key 3)) as[d|] eqn:D;[|discriminate E].
destruct a as[[x]| |],b as[[y]| |],c as[[z]| |],d as[[w]| |];try discriminate E.
destruct(decide(x=n2w 0)) as[->|X];[|exists 0,x;split;[lia|unfold key_limb in A;auto]].
destruct(decide(y=n2w 0)) as[->|Y];[|exists 1,y;split;[lia|unfold key_limb in B;auto]].
destruct(decide(z=n2w 0)) as[->|Z];[|exists 2,z;split;[lia|unfold key_limb in C;auto]].
destruct(decide(w=n2w 0)) as[->|W];[|exists 3,w;split;[lia|unfold key_limb in D;auto]].
change(evaluate(panLang.Return ret,s)=(None,t)) in E.
rewrite evaluate_eqn in E;cbn [evaluate_body] in E;destruct(eval s ret);[lazymatch type of E with context[if ?b then _ else _]=>destruct b end|];discriminate E.
Qed.
(* framed extended with branches that cannot fall through (tail calls / returns): the u256_mulmod routes step over
   [if p.1==0 {return u256_mod(..)}] and over the small-product branch, both of which end in TailCall. *)
Fixpoint never_normal(p:prog 64):bool:=match p with
|Call None _ _|panLang.Return _=>true |Seq _ b|Dec _ _ _ b|DecCall _ _ _ _ b=>never_normal b |_=>false end.
Lemma never_normal_sound {F} p:never_normal p=true ->forall s t:state 64 F,evaluate(p,s)<>(None,t).
Proof.
induction p;try discriminate;intros Ck st fin E.
- destruct(normal_decl _ _ _ _ _ _ E) as(val & u & _ & Body & _);exact(IHp Ck _ _ Body).
- destruct(seq_done _ _ _ _ E) as(u & _ & Body);exact(IHp2 Ck _ _ Body).
- destruct o;[discriminate Ck|exact(tail_never_normal _ _ _ _ E)].
- destruct(normal_binding_route _ _ _ _ _ _ _ E) as(en & last & _ & Body & _);exact(IHp Ck _ _ Body).
- exact(ends_with_return_sound(panLang.Return e) eq_refl st fin E).
Qed.
Fixpoint framed_t key(p:prog 64):bool:=never_normal p ||framed key p ||match p with
|If _ a b|Seq a b=>framed_t key a &&framed_t key b |_=>false end.
Lemma framed_t_unfold key p:framed_t key p=(never_normal p ||framed key p ||match p with
|If _ a b|Seq a b=>framed_t key a &&framed_t key b |_=>false end).
Proof. destruct p;reflexivity. Qed.
Lemma framed_t_sound {F} key p:framed_t key p=true ->forall s t:state 64 F,evaluate(p,s)=(None,t) ->FLOOKUP(locals t)key=FLOOKUP(locals s)key.
Proof.
induction p;intros Ck st fin E;rewrite framed_t_unfold in Ck;
(destruct(never_normal _) eqn:Nn;[destruct(never_normal_sound _ Nn _ _ E)|]);
(destruct(framed key _) eqn:Fr;[exact(framed_sound key _ Fr st fin None E Logic.I)|]);
cbn [orb] in Ck;try discriminate Ck;apply andb_true_iff in Ck as(A & B).
- destruct(seq_done _ _ _ _ E) as(u & Ea & Eb);rewrite(IHp2 B _ _ Eb);exact(IHp1 A _ _ Ea).
- rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite ?fix_clock_evaluate in E.
destruct(eval st e) as[[[w]| |]|];try discriminate E;
lazymatch type of E with context[if ?c then _ else _]=>destruct c end;[exact(IHp1 A _ _ E)|exact(IHp2 B _ _ E)].
Qed.
Fixpoint slot_t(key:mlstring) ds(p:prog 64):bool:=match ds,p with
|[],_=>true|seq_second::rest,Seq a b=>framed_t key a &&slot_t key rest b
|declaration_tail::rest,Dec k _ _ b|binding_tail::rest,DecCall k _ _ _ b=>negb(bool_decide(key=k)) &&slot_t key rest b
|conditional_yes::rest,If _ a _=>slot_t key rest a
|conditional_no::rest,If _ _ b=>slot_t key rest b
|seq_first::rest,Seq a b=>framed_t key b &&slot_t key rest a
|_,_=>false end.
Theorem slot_t_sound {F} ds mark p goal key(s t:state 64 F):unique_route ds mark p goal ->
slot_t key ds p=true ->code s=guest_table ->follows_route ds p s goal t ->
FLOOKUP(locals t) key=FLOOKUP(locals s)key.
Proof.
revert p s;induction ds as[|d rest IH];intros p s Unique Frame C Path.
- destruct Path as(_ & <-);reflexivity.
- destruct Path as(b & u & Child & Edge & Steps).
assert(Tail:unique_route rest mark b goal) by(cbn [unique_route] in Unique;rewrite Child in Unique;exact(proj2 Unique)).
assert(Cu:code u=guest_table) by(exact(child_code _ _ _ _ C Edge)).
destruct d,p;try discriminate Frame;injection Child as <-;first [apply andb_true_iff in Frame as(Safe & Next)|rename Frame into Next];
rewrite(IH _ _ Tail Next Cu Steps).
+ inversion Edge;subst;[reflexivity|];exact(framed_t_sound _ _ Safe _ _ ltac:(eassumption)).
+ inversion Edge;subst;[reflexivity|];exact(framed_t_sound _ _ Safe _ _ ltac:(eassumption)).
+ inversion Edge;subst;reflexivity.
+ inversion Edge;subst;reflexivity.
+ inversion Edge;subst;cbn [set_var set_locals locals];apply slot_update_unequal;exact Safe.
+ destruct(installed_binding_edge _ _ _ _ _ _ _ _ _ _ Unique C Edge) as(pc & ls & rt & val & z & _ & _ & ->).
cbn [set_var set_locals locals];apply slot_update_unequal;exact Safe.
Qed.
Definition mulmod_body:=function_body guestFn_u256_mulmod.
Example mulmod_guard_shape:exists x sh e rest,mulmod_body=Seq(zero_guard(strlit "m")(panLang.RStruct[panLang.Const(n2w 0);panLang.Const(n2w 0);panLang.Const(n2w 0);panLang.Const(n2w 0)]))(Dec x sh e rest).
Proof. do 4 eexists;vm_compute;reflexivity. Qed.
Definition digits_site(k:word 64):prog 64:=TailCall(strlit "digits_divmod")[Var Local(strlit "u");panLang.Const k;Var Local(strlit "m")].
Definition digits_marker k(p:prog 64):=match p with Call None f [Var Local u;panLang.Const w;Var Local b]=>
bool_decide(f=strlit "digits_divmod") &&bool_decide(u=strlit "u") &&bool_decide(b=strlit "m") &&bool_decide(w=k)|_=>false end.
Definition small_route:=[seq_second;declaration_tail;seq_first;conditional_yes;binding_tail;seq_second;seq_second].
Definition full_route:=[seq_second;declaration_tail;seq_second;binding_tail;seq_second;seq_second].
Example small_site_route:unique_route small_route(digits_marker(n2w 4))mulmod_body(digits_site(n2w 4)) /\
slot_t(strlit "m")small_route mulmod_body=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Example full_site_route:unique_route full_route(digits_marker(n2w 16))mulmod_body(digits_site(n2w 16)) /\
slot_t(strlit "m")full_route mulmod_body=true.
Proof. vm_compute;repeat split;reflexivity. Qed.






(* Call site -> digits_divmod entry: the callee body is scan_body, m is the literal, d inherits the nonzero limb. *)
Lemma digits_entry {F}(call:state 64 F) key k pc ls sh:code call=guest_table ->divisor_nonzero call key ->
Qz1d0.entry_call call(strlit "digits_divmod")[Var Local(strlit "u");panLang.Const k;Var Local key]pc ls sh ->
pc=scan_body /\has_word(set_locals ls(dec_clock call))(strlit "m")k /\divisor_nonzero(set_locals ls(dec_clock call))(strlit "d").
Proof.
intros Cc(j & limb & J & Read & Nz)(vs & Args & Lookup & Cl).
cbn [OPT_MMAP eval] in Args;destruct(FLOOKUP(locals call)(strlit "u")) as[inp|] eqn:Inp;[|discriminate Args].
destruct(FLOOKUP(locals call)key) as[b|] eqn:B;[injection Args as <-|discriminate Args].
assert(Fn:FLOOKUP guest_table(strlit "digits_divmod")=Some([(strlit "u",One);(strlit "m",One);(strlit "d",Comb[One;One;One;One])],(scan_body,Comb[One;One;One;One]))) by(vm_compute;reflexivity).
rewrite Cc in Lookup;destruct(point_dispatch _ _ _ _ Fn _ _ _ _ Lookup) as(-> & ->).
split;[reflexivity|split].
- unfold has_word;cbn [set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity.
- exists j,limb;split;[exact J|split;[|exact Nz]];cbn [eval] in Read;rewrite B in Read.
cbn [eval set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;exact Read.
Qed.
(* From a nonzero call-site argument to the digits_divmod suffix frame, m<=16 (DivisionFrame16). *)


(* The three digits_divmod sites on the signature path. *)
End Qz13be.

Module Qz13bf.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzd Qzf Qzb Qz2da Qz258 Qz256 Qzfa Qz9f4 Qzd9e Qz3c6 Qz1037 Qz136 Qz96 Qz12c Qzd9f Qzda2 Qz275 Qz2c4 Qz200 Qz206 Qz1d0 Qza0.
Open Scope N_scope.
Import Parameters.
Import Qzd80 Qzd8c Qzdfe Qz1e ProtectedGlobal Qz1a0 Qz1e3.
Import Qze74 Qz361.
Import Qzee8 Qz4d0 Qz4c7 Qz12c Qz96.
Import Qzee9 Qzeeb Qze14 Qz489 Qz30f Qze0d Qze13 Qz1dd.
Import Qzeec Qz2e8 Qz2d0 Qz200 Qzee7 Qzeb Qz6f Qz487.
Import Qzef3 Qzef0.
Import Qzfe0 Qz4d4 Qz4d6 Qzef4 Qze04 Qz2da Qz258 Qzef2 Qzeed Qzf36 Qz788 Qzfec RunInvCont Qzfe5 Qzfc1 Qzfaa Qzfb3.
Import SiteEm Qzfed Qzfea Qz469 Qz468 Qz46c Qzefe Qz248 Qz957 Qzfef PlacedSites Qzf0a HandlerFam3 Qzf09 Qzff0 Qzfe1 CoreSites2 Qzfb5 Qzfdc Qzef6 Qzefa Qzef9 Qz1ff Qzfe2 Qzfe3 Qz959 Qz483 Qz9b Qzaf Qzb0 Qz2e9 Qz509 Qzfcf Qzfce Qz15e Qzfbd Qzc4 Qz1e6 Qz1e8 Qz160 Qz505 Qzfd6 Qzfd7 Qzfc9 Qzfd5 Qz1e2 Qza1 Qzfb1 Qz135 Qz133 Qzfb0 Qzfbb Qz190 Qz36b Qz956 Qzb4 Qz102a Qz1032 Qz1033 Qz1034 Qz1036 Qz426 Qz424 Qz422 Qz11 Qz3c6 Qzfd8 Qz1031 Qz1e4 Qzd5 Qz1027 Qz1028 Qzfee Qzfe8 CoreSites3 Qz99 Qz2c1 Qz1026 Qz8ee Qz1252 Qz1253 Qz1254 Qz953 Qz958 Qz1255 Qz1256 Qz1257 Qz1037 Qz257 Qz1258 Qz1259 Qz125a Qz1038 Qz125b Qz1029 Qz125c Qz256 Qz255 Qz13bb Qzcd2 Qz2ee Qzcd1 Qzcca Qz2ef.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import Qz13bc Qzc7 Qz2c1 Qzcc5 Qz2ee Qz4c4 Qzccf Qzcd0 Qz163 Qz1e Qz99 Qzcd1 Qzcd2.
Import extra.
Import Qz13bd Qzcd3 Qzdea Qzcca Qzcc6 Qz11 Qz1e3 Qz1d1 Qzccb Qzccc Qz15 Qz13be.
Local Opaque guest_table guestAst evaluate dispatcher.
(* One memory frame for the whole digits_divmod body (prefix: three workspace declarations, the u256_to_digits packing
   of d into v=u256_ws+560, the two read-only digits_len bindings; suffix: clears plus divmnu). Every cell at or above
   u256_ws+624 is kept, for m<=16. *)
Lemma decl_mem {F} k sh e p root(start s t:state 64 F) ret:
reached root start(Dec k sh e p)s ->evaluate(Dec k sh e p,s)=(Some(panSem.Return ret),t) ->
exists v last,eval s e=Some v /\reached root start p(set_var k v s) /\evaluate(p,set_var k v s)=(Some(panSem.Return ret),last) /\memory t=memory last.
Proof.
intros Site Run;destruct(returning_declaration _ _ _ _ _ _ _ _ _ Site Run)as(v & last & Read & _ & At & Tail).
destruct(returned_decl _ _ _ _ _ _ _ Run)as(w & z & R & E & Final);rewrite Read in R;injection R as <-;rewrite Tail in E;injection E as <-.
exists v,last;split;[exact Read|split;[exact At|split;[exact Tail|rewrite Final;reflexivity]]].
Qed.
Theorem digits_divmod_frame {F}(s t:state 64 F) ws m up addr ret:mapped s ->has_word s(strlit "u")up ->
FLOOKUP(globals s)(strlit "u256_ws")=Some(ValWord ws) ->has_word s(strlit "m")m ->w2n m<=16 ->divisor_nonzero s(strlit "d") ->
w2n ws+640<=dimword 64 ->w2n ws+624<=w2n addr ->evaluate(scan_body,s)=(Some(panSem.Return ret),t) ->memory t addr=memory s addr.
Proof.
intros M Hu Ws Hm Mb Nz Room Above E.
destruct(decl_mem _ _ _ _ _ _ _ _ _ (reached_root scan_body s) E) as(q & z1 & Q & R1 & T1 & F1).
change(eval s(workspace_address 216)=Some q) in Q;rewrite(workspace_address_eval s ws 216 Ws) in Q;injection Q as <-.
destruct(decl_mem _ _ _ _ _ _ _ _ _ R1 T1) as(r & z2 & Rr & R2 & T2 & F2).
lazymatch type of Rr with eval ?st _=_=>change(eval st(workspace_address 352)=Some r) in Rr;rewrite(workspace_address_eval st ws 352 Ws) in Rr end;injection Rr as <-.
destruct(decl_mem _ _ _ _ _ _ _ _ _ R2 T2) as(v & z3 & Pv & R3 & T3 & F3).
lazymatch type of Pv with eval ?st _=_=>change(eval st(workspace_address 560)=Some v) in Pv;rewrite(workspace_address_eval st ws 560 Ws) in Pv end;injection Pv as <-.
lazymatch type of T3 with evaluate(_,?st)=_=>set(head:=st) in * end.
assert(Lh:has_word head(strlit "v")(ws+n2w 560)%w /\has_word head(strlit "m")m /\has_word head(strlit "q")(ws+n2w 216)%w /\
has_word head(strlit "r")(ws+n2w 352)%w /\FLOOKUP(locals head)(strlit "d")=FLOOKUP(locals s)(strlit "d")).
{ unfold head,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto. }
destruct Lh as(Vh & Mh & Qh & Rh & Dh).
assert(Nh:divisor_nonzero head(strlit "d")) by(destruct Nz as(j & limb & J & Read & Nz);exists j,limb;split;[exact J|split;[cbn [eval] in Read |- *;rewrite Dh;exact Read|exact Nz]]).
assert(Memh:memory head=memory s) by reflexivity.
assert(Ch:code head=guest_table) by exact(proj1 M).
assert(W560:w2n(ws+n2w 560)%w=w2n ws+560) by(apply frame_slot_offset;lia).
destruct(returning_sequence pack_digits _ head z3 ret eq_refl T3) as(a & Pack & Pair).
destruct(packed_denominator_frame head a _ addr Ch Vh Nh ltac:(rewrite W560;lia) Pack) as(Ka & i & dg & I & Dom & Cell & Dnz).
pose proof(discard_call_locals _ _ _ _ Pack) as La.
assert(Ca:code a=guest_table) by exact(eq_trans(evaluate_code_invariant _ _ _ _ Pack) Ch).
assert(Ra:reached scan_body s scan_pair a) by(eapply reached_trans;[exact R3|eapply reached_child;[apply reached_root|exact(seq_right_run _ _ _ _ Pack)]]).
assert(Va:has_word a(strlit "v")(ws+n2w 560)%w) by(unfold has_word;rewrite La;exact Vh).
destruct(scanned_length_binding a z3 "n" "v" (panLang.Const(n2w 8)) _ _ (n2w 8) ret Ca Va eq_refl Pair) as(n & mid & last & Nb & MG & Clause & Rb & Eb & Mt).
pose proof(Clause i dg eq_refl I Dom Cell Dnz) as Npos.
lazymatch type of Eb with evaluate(_,?st)=_=>set(b:=st) in * end.
assert(Cb:code b=guest_table) by(rewrite<-(path_code _ _ Ca _ _ Rb);reflexivity).
assert(Mmb:eval b(local_arg "m")=Some(ValWord m)) by(unfold b;cbn [eval local_arg set_var set_locals locals];rewrite FLOOKUP_UPDATE,La,Mh;reflexivity).
assert(Ub:has_word b(strlit "u")up) by(unfold b,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE,La;
unfold head;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Hu).
destruct(scanned_length_binding b last "mm" "u" (local_arg "m") scan_suffix up m ret Cb Ub Mmb Eb) as(mm & mid2 & last2 & Mb2 & MG2 & _ & Ru & Eu & Mt2).
lazymatch type of Eu with evaluate(_,?st)=_=>set(u:=st) in * end.
assert(Ru':reached scan_body s scan_suffix u) by(eapply reached_trans;[eapply reached_trans;[exact Ra|exact Rb]|exact Ru]).
assert(Lu:division_tail_layout u(ws+n2w 216)%w(ws+n2w 352)%w mm n).
{ unfold division_tail_layout;repeat split;unfold has_word,u,b;cbn [set_var set_locals locals];rewrite ?FLOOKUP_UPDATE,?La;
try reflexivity;first[exact Qh|exact Rh]. }
assert(Mu:mapped u) by exact(path_mapped _ _ _ _ M Ru').
assert(Cl:forallb(entry_ok(strlit "u256_ws")(sallow(strlit "u256_ws")))(functions guestAst)=true)by exact(stat_closed_g _ 640(or_introl eq_refl)).
pose proof(proj2(reached_keeps_key _ _ Cl scan_body s scan_suffix u(proj1 M)body_keeps_ws Ru'))as Gu;rewrite Ws in Gu.
assert(Wq:w2n(ws+n2w 216)%w=w2n ws+216)by(apply frame_slot_offset;lia).
assert(Wr:w2n(ws+n2w 352)%w=w2n ws+352)by(apply frame_slot_offset;lia).
change(w2n(n2w 8:word 64))with 8 in Nb.
pose proof(scanned_division_keeps16 u last2 _ _ mm n ws addr ret Mu Lu ltac:(lia) ltac:(lia) ltac:(lia)
ltac:(rewrite Wq;lia) ltac:(rewrite Wr;lia) Gu ltac:(lia) Eu) as K.
rewrite F1,F2,F3,Mt,Mt2,K.
change(memory u)with(memory mid2);rewrite(f_equal fst MG2:memory mid2=memory b).
change(memory b)with(memory mid);rewrite(f_equal fst MG:memory mid=memory a);exact Ka.
Qed.
(* Call-site form: a digits_divmod(u,k,key) call with nonzero key and k<=16 keeps every cell at or above u256_ws+624. *)
End Qz13bf.

Module Qz13c0.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzd Qzf Qzb Qz2da Qz258 Qz256 Qzfa Qz9f4 Qzd9e Qz3c6 Qz1037 Qz136 Qz96 Qz12c Qzd9f Qzda2 Qz275 Qz2c4 Qz200 Qz206 Qz1d0 Qza0.
Open Scope N_scope.
Import Parameters.
Import Qzd80 Qzd8c Qzdfe Qz1e ProtectedGlobal Qz1a0 Qz1e3.
Import Qze74 Qz361.
Import Qzee8 Qz4d0 Qz4c7 Qz12c Qz96.
Import Qzee9 Qzeeb Qze14 Qz489 Qz30f Qze0d Qze13 Qz2ef Qz1dd.
Import Qzeec Qz2e8 Qz2d0 Qz200 Qzee7 Qzeb Qz6f Qz487.
Import Qzef3 Qzef0.
Import Qzfe0 Qz4d4 Qz4d6 Qzef4 Qze04 Qz2da Qz258 Qzef2 Qzeed Qzf36 Qz788 Qzfec RunInvCont Qzfe5 Qzfc1 Qzfaa Qzfb3.
Import SiteEm Qzfed Qzfea Qz469 Qz468 Qz46c Qzefe Qz248 Qz957 Qzfef PlacedSites Qzf0a HandlerFam3 Qzf09 Qzff0 Qzfe1 CoreSites2 Qzfb5 Qzfdc Qzef6 Qzefa Qzef9 Qz1ff Qzfe2 Qzfe3 Qz959 Qz483 Qz9b Qzaf Qzb0 Qz2e9 Qz509 Qz1029 Qzfcf Qzfce Qz15e Qzfbd Qzc4 Qz1e6 Qz1e8 Qz160 Qz505 Qzfd6 Qzfd7 Qzfc9 Qzfd5 Qz1e2 Qza1 Qzfb1 Qz135 Qz133 Qzfb0 Qzfbb Qz190 Qz36b Qz956 Qzb4 Qz102a Qz1032 Qz1033 Qz1034 Qz1036 Qz426 Qz424 Qz422 Qz11 Qz3c6 Qz1037 Qzfd8 Qz1031 Qz1e4 Qzd5 Qz1027 Qz1028 Qzfee Qzfe8 CoreSites3 Qz99 Qz2c1 Qz1026 Qz256 Qz1038 Qz255 Qz8ee Qz1252 Qz1253 Qz1254 Qz953 Qz958 Qz1255 Qz1257 Qz1264 Qz257 Qz1258 Qz1259 Qz13ba.
Import alignment.
Import lemmas.
Import list.
Import alist.
Local Opaque guest_table guestAst evaluate dispatcher.
(* Second batch: roots that need the static table (StaticKeep.statT) and the divmnu summary.
   divmnu is a summarized call (isW1) with destination requirements q+128 and r+64 (wreq1); its own footprint
   (writes within [q,q+128), [r,r+64) and u256_ws[0,216)) is the explicit residual obligation. *)
Definition rootok2(r:funname):bool:=
let calleesHere:=rootS r in
chk isW1 wreq1 spT(fun g=>memb g calleesHere)statT [] [] [] (bodyof r) &&
forallb(fcheck isW1 wreq1 spT(fun g=>memb g calleesHere)statT) calleesHere && root_keeps(bodyof r).
Definition closed2:=map strlit["pre_ecrecover";"pre_p256verify"].
Example closed2_ok:forallb rootok2 closed2=true.
Proof. vm_compute;reflexivity. Qed.
Section Closed2.
Context {F:Type}(r:funname)(H:N)(start:state 64 F).
Hypothesis Ir:In r closed2.
Hypothesis C:code start=guest_table.
Hypothesis Hd:H<dimword 64.
Hypothesis HS:scratchStart<=H.
Hypothesis HAall:forall y sh args tl(s:state 64 F),reached(bodyof r)start(DecCall y sh(strlit "alloc")args tl)s ->
exists hp,FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) /\w2n hp<=scratchStart.
(* Startup obligation: every static holds an address with its room below H. *)
Hypothesis Start:okG H statT start.
Lemma c2_root:rootok2 r=true.
Proof. pose proof closed2_ok as A;rewrite forallb_forall in A;exact(A r Ir). Qed.
Lemma c2_fall f:memb f(rootS r)=true ->fcheck isW1 wreq1 spT(fun g=>memb g(rootS r))statT f=true.
Proof. intro M;pose proof c2_root as A;apply andb_true_iff in A as(A & _);apply andb_true_iff in A as(_ & A);rewrite forallb_forall in A;exact(A f(memb_in f _ M)). Qed.
Lemma c2_chk:chk isW1 wreq1 spT(fun g=>memb g(rootS r))statT [] [] [] (bodyof r)=true.
Proof. pose proof c2_root as A;apply andb_true_iff in A as(A & _);apply andb_true_iff in A;tauto. Qed.
Lemma c2_keeps:root_keeps(bodyof r)=true.
Proof. pose proof c2_root as A;apply andb_true_iff in A;tauto. Qed.
Lemma c2_HG q(u:state 64 F):reached(bodyof r)start q u ->okG H statT u.
Proof. exact(okG_reached H(bodyof r)start C c2_keeps Start q u). Qed.
Lemma okH2:okH H [] start.
Proof. intros x c p I;destruct I. Qed.
Lemma sok2:sok [] start.
Proof. intros x sh G;discriminate G. Qed.


Theorem closed2_byte b0 e0 de dv(s:state 64 F) dst:act isW1(bodyof r)start b0 e0(StoreByte de dv)s ->eval s de=Some(ValWord dst) ->w2n dst+1<=H.
Proof. exact(act_byte isW1 wreq1 spT _ statT H(bodyof r)start [] [] C Hd HS HAall c2_chk c2_HG okH2 sok2 c2_fall b0 e0 de dv s dst). Qed.
Theorem closed2_wcall b0 e0 q(s:state 64 F) f args:act isW1(bodyof r)start b0 e0 q s ->calls_here q f args ->isW1 f=true ->
exists rs,wreq1 f args=Some rs /\forall x n a,In(x,n)rs ->eval s x=Some(ValWord a) ->w2n a+n<=H.
Proof. exact(act_wcall isW1 wreq1 spT _ statT H(bodyof r)start [] [] C Hd HS HAall c2_chk c2_HG okH2 sok2 c2_fall b0 e0 q s f args). Qed.


End Closed2.
End Qz13c0.

Module Qz13c1.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzd Qzf Qzb Qz2da Qz258 Qz256 Qzfa Qz9f4 Qzd9e Qz3c6 Qz1037 Qz136 Qz96 Qz12c Qzd9f Qzda2 Qz275 Qz2c4 Qz200 Qz206 Qz1d0 Qza0.
Open Scope N_scope.
Import Parameters.
Import Qzd80 Qzd8c Qzdfe Qz1e ProtectedGlobal Qz1a0 Qz1e3.
Import Qze74 Qz361.
Import Qzee8 Qz4d0 Qz4c7 Qz12c Qz96.
Import Qzee9 Qzeeb Qze14 Qz489 Qz30f Qze0d Qze13 Qz2ef Qz1dd.
Import Qzeec Qz2e8 Qz2d0 Qz200 Qzee7 Qzeb Qz6f Qz487.
Import Qzef3 Qzef0.
Import Qzfe0 Qz4d4 Qz4d6 Qzef4 Qze04 Qz2da Qz258 Qzef2 Qzeed Qzf36 Qz788 Qzfec RunInvCont Qzfe5 Qzfc1 Qzfaa Qzfb3.
Import SiteEm Qzfed Qzfea Qz469 Qz468 Qz46c Qzefe Qz248 Qz957 Qzfef PlacedSites Qzf0a HandlerFam3 Qzf09 Qzff0 Qzfe1 CoreSites2 Qzfb5 Qzfdc Qzef6 Qzefa Qzef9 Qz1ff Qzfe2 Qzfe3 Qz959 Qz483 Qz9b Qzaf Qzb0 Qz2e9 Qz509 Qz1029 Qzfcf Qzfce Qz15e Qzfbd Qzc4 Qz1e6 Qz1e8 Qz160 Qz505 Qzfd6 Qzfd7 Qzfc9 Qzfd5 Qz1e2 Qza1 Qzfb1 Qz135 Qz133 Qzfb0 Qzfbb Qz190 Qz36b Qz956 Qzb4 Qz102a Qz1032 Qz1033 Qz1034 Qz1036 Qz426 Qz424 Qz422 Qz11 Qz3c6 Qz1037 Qzfd8 Qz1031 Qz1e4 Qzd5 Qz1027 Qz1028 Qzfee Qzfe8 CoreSites3 Qz99 Qz2c1 Qz1026 Qz256 Qz1038 Qz255 Qz8ee Qz1252 Qz1253 Qz1254 Qz953 Qz958 Qz1255 Qz1257 Qz1264 Qz257 Qz1258 Qz1259 Qz13ba.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import Qz13be Qz13bf Qzccb Qzccc Qz351 Qz509 Qz310 Qz342 Qz248 Qz34e Qz33f Qz15 Qz13c0 Qzcca Qz2ee Qz4c4 Qz13bd Qzcc6 Qzcd3 Qzcc7 Qz2ed Qz11 Qz1e Qzcc9 Qz8e Qzcc5 Qz2ef Qz125a Qz125b Qz125c.
Local Opaque guest_table guestAst evaluate dispatcher.
(* Signature roots, divmnu residual. Part A: route recovery under an arbitrary root (the lead's recover_route is stated
   for SourceEntry.entry_call; root_ok adds the per-root site checks). *)
Definition root_ok(root:prog 64)(mark:prog 64->bool):bool:=
match collect_sites(immediate_mark mark)root with []=>true|_=>false end &&
excludes_site(disallowed_parent mark(immediate_mark mark))(fun _=>true)root &&negb(mark root).
Lemma recover_sole_parent_at {F} root mark parent(start s:state 64 F) q:
sole_parent mark parent ->root_ok root mark=true ->code start=guest_table ->reached root start q s ->mark q=true ->
exists x,reached root start parent x /\child_run parent x q s.
Proof.
intros((D & P) & Only & _ & _) Ro C At M.
unfold root_ok in Ro;apply andb_true_iff in Ro as(Ro & Off);apply andb_true_iff in Ro as(Cs & Initial);apply negb_true_iff in Off.
destruct(reached_incoming mark _ _ D P root start s q C Initial Off At M) as(p & x & R & Edge & [Matched|(f & args & ls & rt & Bad & _)]);[|discriminate Bad].
pose proof(reached_selected _ _ _ _ _ C R Matched) as I.
assert(G:guest_sites(immediate_mark mark)root=[parent]).
{ unfold guest_sites in *;destruct(collect_sites _ root);[exact Only|discriminate Cs]. }
rewrite G in I;destruct I as[<-|[]];exists x;auto.
Qed.
Fixpoint route_root_ok(root:prog 64)(ds:list lexical_edge)(mark:prog 64->bool)(p:prog 64):bool:=match ds with
|[]=>true|d::rest=>match descend d p with Some q=>root_ok root(path_mark rest mark) &&route_root_ok root rest mark q|None=>false end end.
Theorem recover_route_at {F} root ds mark body goal(start last:state 64 F):
unique_route ds mark body goal ->route_root_ok root ds mark body=true ->code start=guest_table ->reached root start goal last ->
exists entry,reached root start body entry /\follows_route ds body entry goal last.
Proof.
revert body;induction ds as[|d rest IH];intros p H Ro C R.
- destruct H as[-> _];exists last;split;[exact R|split;reflexivity].
- cbn [unique_route route_root_ok] in H,Ro;destruct(descend d p) as[b|] eqn:Child;[|contradiction].
destruct H as(Parents & Tail);apply andb_true_iff in Ro as(Ro1 & Ro2).
destruct(IH b Tail Ro2 C R) as(u & At & Steps).
destruct(recover_sole_parent_at _ _ _ _ _ _ Parents Ro1 C At(unique_mark _ _ _ _ Tail)) as(s & Site & Run).
exists s;split;[exact Site|exists b,u;auto].
Qed.
Lemma entry_sok {F}(s:state 64 F) f args bd ls rt:code s=guest_table ->Qz1d0.entry_call s f args bd ls rt ->sok(params f)(set_locals ls(dec_clock s)).
Proof.
intros C(vs & Av & L & _);unfold lookup_code in L;rewrite C in L;unfold params.
destruct(FLOOKUP guest_table f)as[[ps[bd0 rt0]]|]eqn:D;[|discriminate L].
destruct(ALL_DISTINCT _ && _)%bool eqn:Acc in L;[injection L as <- <- <-|discriminate L].
apply andb_true_iff in Acc as(Dist & Rel);apply bool_decide_spec in Rel;apply ALL_DISTINCT_NoDup_list in Dist.
assert(Ln:length(MAP fst ps)=length vs)by(rewrite length_map;exact(rel_len _ _ Rel)).
assert(Look:forall j x sh,nth_error ps j=Some(x,sh) ->FLOOKUP(FEMPTY |++ ZIP(MAP fst ps,vs))x=nth_error vs j).
{ intros j x sh Nj;apply zip_nth;[exact Dist|exact Ln|rewrite nth_error_map,Nj;reflexivity]. }
intros x sh G;destruct(sget_nth ps x sh G)as(j & Nj).
destruct(nth_error vs j)as[v|]eqn:Nv.
- exists v;split;[change(FLOOKUP(FEMPTY |++ ZIP(MAP fst ps,vs))x=Some v);rewrite(Look j x sh Nj);exact Nv|exact(eq_sym(rel_nth _ _ j _ _ Rel Nj Nv))].
- apply nth_error_None in Nv;assert(Lp:(j<length ps)%nat)by(apply nth_error_Some;rewrite Nj;discriminate);pose proof(rel_len _ _ Rel);lia.
Qed.
(* Part B: the zero guards at the four digits_divmod sites, under the root of a signature precompile. *)
Definition is_if(p:prog 64):bool:=match p with If _ _ _=>true|_=>false end.
Lemma seq_second_child {F} a b(s u:state 64 F):child_run(Seq a b)s b u ->is_if a=true ->is_if b=false ->evaluate(a,s)=(None,u).
Proof. intros E Ia Nb;inversion E;subst;[congruence|assumption]. Qed.
Lemma guarded_site {F} root body key ret rest ds mark goal(start s:state 64 F):code start=guest_table ->
body=Seq(zero_guard key ret)rest ->is_if rest=false ->unique_route ds mark body goal ->route_root_ok root ds mark body=true ->
slot_t key ds body=true ->hd_error ds=Some seq_second ->reached root start goal s ->divisor_nonzero s key.
Proof.
intros C Shape NI U Ro Slot Hd At.
destruct(recover_route_at _ _ _ _ _ _ _ U Ro C At) as(v & V & Path).
pose proof(slot_t_sound _ _ _ _ _ _ _ U Slot(path_code _ _ C _ _ V)Path) as Same.
destruct ds as[|d ds];[discriminate Hd|injection Hd as ->].
destruct Path as(q & u & Desc & Edge & _).
rewrite Shape in Edge,Desc;injection Desc as <-.
pose proof(seq_second_child _ _ _ _ Edge eq_refl NI) as Selected.
destruct(zero_guard_passed _ _ _ _ Selected) as(j & x & J & D & X).
exists j,x;split;[exact J|split;[cbn [eval] in D |- *;rewrite Same;exact D|exact X]].
Qed.
Definition addmod_body:=function_body guestFn_u256_addmod.
Definition addmod_route:=[seq_second;binding_tail;declaration_tail;seq_second;declaration_tail;seq_second;seq_second;seq_second].
Example addmod_site_route:unique_route addmod_route(digits_marker(n2w 10))addmod_body(digits_site(n2w 10)) /\
slot_t(strlit "m")addmod_route addmod_body=true /\slot_t(strlit "b")wrapper_route divisor_wrapper=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Example wrapper_shape:exists x sh f a t,divisor_wrapper=Seq(zero_guard(strlit "b")(panLang.RStruct(repeat(panLang.Const(n2w 0))8)))(DecCall x sh f a t).
Proof. do 5 eexists;vm_compute;reflexivity. Qed.
Example addmod_shape:exists x sh f a t,addmod_body=Seq(zero_guard(strlit "m")(panLang.RStruct(repeat(panLang.Const(n2w 0))4)))(DecCall x sh f a t).
Proof. do 5 eexists;vm_compute;reflexivity. Qed.
Example sites_root_ok:forallb(fun r=>route_root_ok(bodyof r)wrapper_route packed_call_marker divisor_wrapper &&
route_root_ok(bodyof r)addmod_route(digits_marker(n2w 10))addmod_body &&
route_root_ok(bodyof r)small_route(digits_marker(n2w 4))mulmod_body &&route_root_ok(bodyof r)full_route(digits_marker(n2w 16))mulmod_body)closed2=true.
Proof. vm_compute;reflexivity. Qed.
Section Sites.
Context {F:Type}(r:funname)(start:state 64 F).
Hypothesis Ir:In r closed2.
Hypothesis C:code start=guest_table.
Lemma site_roots:route_root_ok(bodyof r)wrapper_route packed_call_marker divisor_wrapper=true /\
route_root_ok(bodyof r)addmod_route(digits_marker(n2w 10))addmod_body=true /\
route_root_ok(bodyof r)small_route(digits_marker(n2w 4))mulmod_body=true /\route_root_ok(bodyof r)full_route(digits_marker(n2w 16))mulmod_body=true.
Proof. pose proof sites_root_ok as A;rewrite forallb_forall in A;pose proof(A r Ir) as B;repeat rewrite andb_true_iff in B;tauto. Qed.
Lemma divmod_guarded s:reached(bodyof r)start packed_call_site s ->divisor_nonzero s(strlit "b").
Proof.
destruct wrapper_shape as(x & sh & f & a & t & Sh).
exact(guarded_site _ _ _ _ _ _ _ _ start s C Sh eq_refl(proj1 reached_pack_route)(proj1 site_roots)(proj2(proj2 addmod_site_route))eq_refl).
Qed.
Lemma addmod_guarded s:reached(bodyof r)start(digits_site(n2w 10))s ->divisor_nonzero s(strlit "m").
Proof.
destruct addmod_shape as(x & sh & f & a & t & Sh).
exact(guarded_site _ _ _ _ _ _ _ _ start s C Sh eq_refl(proj1 addmod_site_route)(proj1(proj2 site_roots))(proj1(proj2 addmod_site_route))eq_refl).
Qed.
Lemma mulmod_guarded k s:(k=n2w 4 \/k=n2w 16) ->reached(bodyof r)start(digits_site k)s ->divisor_nonzero s(strlit "m").
Proof.
destruct mulmod_guard_shape as(x & sh & e & t & Sh).
intros[->| ->].
- exact(guarded_site _ _ _ _ _ _ _ _ start s C Sh eq_refl(proj1 small_site_route)(proj1(proj2(proj2 site_roots)))(proj2 small_site_route)eq_refl).
- exact(guarded_site _ _ _ _ _ _ _ _ start s C Sh eq_refl(proj1 full_site_route)(proj2(proj2(proj2 site_roots)))(proj2 full_site_route)eq_refl).
Qed.
End Sites.
(* Part C: every digits_divmod activation under a signature root comes from one of the four guarded sites. *)
Definition dd_call(p:prog 64):bool:=match p with Call _ f _|DecCall _ _ f _ _=>bool_decide(f=strlit "digits_divmod")|_=>false end.
Definition dd_allowed(f:funname):bool:=bool_decide(f=strlit "digits_divmod").
Definition sb_mark(p:prog 64):bool:=match p with Dec k _ (Op asm.Add[Var Global g;panLang.Const c]) _=>
bool_decide(k=strlit "q") &&bool_decide(g=strlit "u256_ws") &&bool_decide(c=n2w 216)|_=>false end.
Example sb_origin:forallb(declaration_origin sb_mark dd_allowed)(functions guestAst)=true /\
forallb(excluded_entry(disallowed_parent sb_mark no_origin)(fun _=>true))(functions guestAst)=true /\sb_mark Qz2ee.scan_body=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Example sb_roots:forallb(fun r=>excludes_site(disallowed_parent sb_mark no_origin)(fun _=>true)(bodyof r) &&negb(sb_mark(bodyof r)) &&
match collect_sites dd_call(bodyof r) with []=>true|_=>false end)closed2=true.
Proof. vm_compute;reflexivity. Qed.
Example dd_sites_eq:List.flat_map(collect_decl dd_call)(functions guestAst)=[packed_call_site;digits_site(n2w 10);digits_site(n2w 4);digits_site(n2w 16)].
Proof. vm_compute;reflexivity. Qed.
Example pcs_shape:exists t,packed_call_site=DecCall(strlit "r")(Comb[One;One;One;One])(strlit "digits_divmod")
[Var Local(strlit "u");panLang.Const(n2w 8);Var Local(strlit "b")]t.
Proof. eexists;vm_compute;reflexivity. Qed.
Theorem dd_entry {F} r(start en:state 64 F):In r closed2 ->code start=guest_table ->reached(bodyof r)start Qz2ee.scan_body en ->
exists k,(k=n2w 8 \/k=n2w 10 \/k=n2w 4 \/k=n2w 16) /\has_word en(strlit "m")k /\divisor_nonzero en(strlit "d").
Proof.
intros Ir C R.
destruct sb_origin as(D & P & Mk).
pose proof sb_roots as A;rewrite forallb_forall in A;pose proof(A r Ir) as B;repeat rewrite andb_true_iff in B;destruct B as((Initial & Off) & Cs);apply negb_true_iff in Off.
destruct(reached_incoming sb_mark no_origin dd_allowed D P(bodyof r)start en _ C Initial Off R Mk)
as(p & u & Rp & Edge & [Bad|(f & args & ls & rt & Al & Here & En & ->)]);[discriminate Bad|].
apply bool_decide_spec in Al;subst f.
assert(Sel:dd_call p=true) by(destruct p;cbn [calls_here] in Here;try contradiction;destruct Here as[-> _];cbn [dd_call];apply bool_decide_spec;reflexivity).
pose proof(reached_selected dd_call _ _ _ _ C Rp Sel) as I.
assert(G:guest_sites dd_call(bodyof r)=[packed_call_site;digits_site(n2w 10);digits_site(n2w 4);digits_site(n2w 16)]).
{ unfold guest_sites;destruct(collect_sites dd_call(bodyof r));[exact dd_sites_eq|discriminate Cs]. }
pose proof(path_code _ _ C _ _ Rp) as Cu.
rewrite G in I;destruct I as[<-|[<-|[<-|[<-|[]]]]].
- pose proof(divmod_guarded r start Ir C u Rp) as Nz.
destruct pcs_shape as(t & Sh);rewrite Sh in Here;destruct Here as(_ & <-).
destruct(digits_entry u(strlit "b")(n2w 8)_ ls rt Cu Nz En) as(_ & Hm & Dn);exists(n2w 8);auto.
- pose proof(addmod_guarded r start Ir C u Rp) as Nz.
destruct Here as(_ & <-);destruct(digits_entry u(strlit "m")(n2w 10)_ ls rt Cu Nz En) as(_ & Hm & Dn);exists(n2w 10);auto.
- pose proof(mulmod_guarded r start Ir C(n2w 4)u(or_introl eq_refl)Rp) as Nz.
destruct Here as(_ & <-);destruct(digits_entry u(strlit "m")(n2w 4)_ ls rt Cu Nz En) as(_ & Hm & Dn);exists(n2w 4);auto 6.
- pose proof(mulmod_guarded r start Ir C(n2w 16)u(or_intror eq_refl)Rp) as Nz.
destruct Here as(_ & <-);destruct(digits_entry u(strlit "m")(n2w 16)_ ls rt Cu Nz En) as(_ & Hm & Dn);exists(n2w 16);auto 6.
Qed.
(* Part D: from a digits_divmod entry (m=k<=16, d nonzero) to its divmnu call: 1<=n<=8 and n<=mm<=k. *)
Definition div_route:=[declaration_tail;declaration_tail;declaration_tail;seq_second;binding_tail;binding_tail;declaration_tail;
seq_second;seq_second;seq_second;seq_second;seq_first].
Definition dv_call(p:prog 64):bool:=match p with Call _ f _|DecCall _ _ f _ _=>bool_decide(f=strlit "divmnu")|_=>false end.
Example div_route_ok:unique_route div_route dv_call Qz2ee.scan_body divide_call /\
forallb(fun r=>route_root_ok(bodyof r)div_route dv_call Qz2ee.scan_body)closed2=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Example sb_shape:Qz2ee.scan_body=Dec(strlit "q")One(workspace_address 216)(Dec(strlit "r")One(workspace_address 352)
(Dec(strlit "v")One(workspace_address 560)(Seq pack_digits scan_pair))).
Proof. vm_compute;reflexivity. Qed.


Definition ptag(p:prog 64):nat:=match p with Seq _ _=>1|If _ _ _=>2|While _ _=>3|Call _ _ _=>4|DecCall _ _ _ _ _=>5|Dec _ _ _ _=>6|_=>0 end.
Lemma seq2_child {F} a b(s u:state 64 F):child_run(Seq a b)s b u ->ptag a<>ptag b ->evaluate(a,s)=(None,u).
Proof. intros E N;inversion E;subst;[exfalso;apply N;reflexivity|assumption]. Qed.
Definition pargs(p:prog 64):nat:=match p with Call _ _ a=>length a|_=>0 end.
Lemma seq1_child {F} a b(s u:state 64 F):child_run(Seq a b)s a u ->pargs a<>pargs b ->u=s.
Proof. intros E N;inversion E;subst;[reflexivity|exfalso;apply N;reflexivity]. Qed.
Lemma dec_child {F} x sh e p(s u:state 64 F):child_run(Dec x sh e p)s p u ->exists v,eval s e=Some v /\u=set_var x v s.
Proof. intro E;inversion E;subst;eauto. Qed.
Lemma hw_other {F}(s:state 64 F) k x v w:has_word s k w ->x<>k ->has_word(set_var x v s)k w.
Proof. unfold has_word;intros H N;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide(x=k)) as[E|_];[contradiction|exact H]. Qed.
Lemma hw_same {F}(s:state 64 F) x w:has_word(set_var x(ValWord w)s)x w.
Proof. unfold has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide(x=x)) as[_|E];[reflexivity|contradiction E;reflexivity]. Qed.
Lemma mapped_set {F}(s:state 64 F) x v:mapped s ->mapped(set_var x v s).
Proof. intros(Cm & Dm);split;[exact Cm|exact Dm]. Qed.
Lemma ws_eval_inv {F}(s:state 64 F) off v:eval s(workspace_address off)=Some v ->
exists ws,FLOOKUP(globals s)(strlit "u256_ws")=Some(ValWord ws) /\v=ValWord(ws+n2w off)%w.
Proof.
intro E;destruct(FLOOKUP(globals s)(strlit "u256_ws")) as[g|] eqn:G.
- destruct g as[[w]|vs|nm fs].
+ exists w;split;[reflexivity|];rewrite(workspace_address_eval s w off G) in E;injection E as <-;reflexivity.
+ cbn [workspace_address eval extra.OPT_MMAP] in E;rewrite G in E;discriminate E.
+ cbn [workspace_address eval extra.OPT_MMAP] in E;rewrite G in E;discriminate E.
- cbn [workspace_address eval extra.OPT_MMAP] in E;rewrite G in E;discriminate E.
Qed.
Theorem divmnu_site_lengths {F} root(start en s:state 64 F) k:code start=guest_table ->mapped en ->
reached root start Qz2ee.scan_body en ->(forall ws,FLOOKUP(globals en)(strlit "u256_ws")=Some(ValWord ws) ->w2n ws+640<=dimword 64) ->
has_word en(strlit "m")k ->w2n k<=16 ->divisor_nonzero en(strlit "d") ->follows_route div_route Qz2ee.scan_body en divide_call s ->
exists mm n,has_word s(strlit "mm")mm /\has_word s(strlit "n")n /\1<=w2n n<=8 /\w2n n<=w2n mm /\w2n mm<=16.
Proof.
intros C M R Room Hm K16 Nz Fol.
pose proof(proj1 div_route_ok) as U.
rewrite sb_shape in Fol,U.
unfold scan_pair,length_bind in Fol,U.
rewrite Qz4c4.scan_blocks in Fol.
rewrite Qz4c4.scan_blocks in U.
cbn [follows_route descend div_route] in Fol.
destruct Fol as(b1 & u1 & D1 & E1 & b2 & u2 & D2 & E2 & b3 & u3 & D3 & E3 & b4 & u4 & D4 & E4 & b5 & u5 & D5 & E5 &
b6 & u6 & D6 & E6 & b7 & u7 & D7 & E7 & b8 & u8 & D8 & E8 & b9 & u9 & D9 & E9 & b10 & u10 & D10 & E10 & b11 & u11 & D11 & E11 &
b12 & u12 & D12 & E12 & -> & ->).
injection D1 as <-;injection D2 as <-;injection D3 as <-;injection D4 as <-;injection D5 as <-;injection D6 as <-;
injection D7 as <-;injection D8 as <-;injection D9 as <-;injection D10 as <-;injection D11 as <-;clear D12.
(* declarations q, r, v *)
destruct(dec_child _ _ _ _ _ _ E1) as(v1 & V1 & ->);destruct(ws_eval_inv _ _ _ V1) as(ws & Ws & ->).
destruct(dec_child _ _ _ _ _ _ E2) as(v2 & V2 & ->).
destruct(dec_child _ _ _ _ _ _ E3) as(v3 & V3 & ->).
pose proof(Room ws Ws) as Rws.
lazymatch type of V3 with eval ?st _=_=>rewrite(workspace_address_eval st ws 560 Ws) in V3 end;injection V3 as <-.
lazymatch type of E4 with child_run _ ?st _ _=>set(h:=st) in * end.
assert(Mh:mapped h) by(unfold h;repeat apply mapped_set;exact M).
assert(Vh:has_word h(strlit "v")(ws+n2w 560)%w) by exact(hw_same _ _ _).
assert(Dh:FLOOKUP(locals h)(strlit "d")=FLOOKUP(locals en)(strlit "d")).
{ unfold h;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat(destruct(decide _) as[E|_];[discriminate E|]);reflexivity. }
assert(Mmh:has_word h(strlit "m")k) by(unfold h;repeat apply hw_other;first[exact Hm|discriminate]).
assert(Nh:divisor_nonzero h(strlit "d")) by(destruct Nz as(j & limb & J & Read & Nz);exists j,limb;split;[exact J|split;[cbn [eval] in Read |- *;rewrite Dh;exact Read|exact Nz]]).
(* packing *)
pose proof(seq2_child _ _ _ _ E4 ltac:(discriminate)) as Pack.
assert(W624:w2n(ws+n2w 624)%w=w2n ws+624) by(apply frame_slot_offset;lia).
assert(W560:w2n(ws+n2w 560)%w=w2n ws+560) by(apply frame_slot_offset;lia).
destruct(packed_denominator_frame h u4 _ (ws+n2w 624)%w(proj1 Mh)Vh Nh ltac:(rewrite W560,W624;lia) Pack) as(_ & i & dg & I & Dom & Cell & Dnz).
pose proof(discard_call_locals _ _ _ _ Pack) as L4.
assert(M4:mapped u4) by exact(mapped_preserved _ _ _ _ Pack Mh).
(* digits_len(v,8) *)
destruct U as(_ & _ & _ & _ & U5).
destruct(installed_binding_edge _ _ _ _ _ _ _ _ _ _ U5(proj1 M4)E5) as(bd5 & ls5 & rt5 & val5 & z5 & En5 & Run5 & ->).
destruct En5 as(vs5 & Args5 & L5 & _).
unfold Qz2ee.local_arg in Args5;cbn [extra.OPT_MMAP eval] in Args5;rewrite L4 in Args5;unfold has_word in Vh;rewrite Vh in Args5;injection Args5 as <-.
assert(Dl:FLOOKUP guest_table(strlit "digits_len")=Some([(strlit "p",One);(strlit "n",One)],(function_body guestFn_digits_len,One))) by(vm_compute;reflexivity).
rewrite(proj1 M4) in L5;destruct(point_dispatch _ _ _ _ Dl _ _ _ _ L5) as(-> & ->).
lazymatch type of Run5 with evaluate(_,?st)=_=>set(c5:=st) in * end.
assert(P5:has_word c5(strlit "p")(ws+n2w 560)%w /\has_word c5(strlit "n")(n2w 8)) by
(split;unfold c5,has_word;cbn [set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct P5 as(P5 & N5).
destruct(nonzero_packed_length c5 z5 _ i dg val5(proj1 M4)I P5 N5 Dom Cell Dnz Run5) as(n & -> & Npos & N8).
assert(Mz5:mapped z5) by exact(mapped_preserved _ _ _ _ Run5(conj(proj1 M4)(proj2 M4))).
(* digits_len(u,m) *)
destruct U5 as(_ & U6).
lazymatch type of E6 with child_run _ ?st _ _=>set(h6:=st) in * end.
assert(M6:mapped h6) by(unfold h6;apply mapped_set;destruct Mz5 as(Cz & Dz);split;[exact Cz|exact Dz]).
assert(Hm6:has_word h6(strlit "m")k) by(unfold h6;apply hw_other;[unfold has_word;cbn [set_locals locals];rewrite L4;exact Mmh|discriminate]).
assert(Hn6:has_word h6(strlit "n")n) by exact(hw_same _ _ _).
destruct(installed_binding_edge _ _ _ _ _ _ _ _ _ _ U6(proj1 M6)E6) as(bd6 & ls6 & rt6 & val6 & z6 & En6 & Run6 & ->).
destruct En6 as(vs6 & Args6 & L6 & _).
unfold Qz2ee.local_arg in Args6;cbn [extra.OPT_MMAP eval] in Args6;unfold has_word in Hm6;rewrite Hm6 in Args6.
destruct(FLOOKUP(locals h6)(strlit "u")) as[uv|];[injection Args6 as <-|discriminate Args6].
rewrite(proj1 M6) in L6;destruct(point_dispatch _ _ _ _ Dl _ _ _ _ L6) as(-> & ->).
lazymatch type of Run6 with evaluate(_,?st)=_=>set(c6:=st) in * end.
assert(N6:has_word c6(strlit "n")k) by(unfold c6,has_word;cbn [set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(digits_length_result c6 z6 k val6 N6 Run6) as(mm & -> & Mmk).
assert(Mz6:mapped z6) by exact(mapped_preserved _ _ _ _ Run6(conj(proj1 M6)(proj2 M6))).
(* i, clear_q, shorter, reset_i, clear_r *)
destruct(dec_child _ _ _ _ _ _ E7) as(v7 & _ & ->).
assert(Fq1:framed(strlit "mm")clear_q=true) by(vm_compute;reflexivity).
assert(Fq2:framed(strlit "n")clear_q=true) by(vm_compute;reflexivity).
assert(Fi1:framed(strlit "mm")reset_i=true) by(vm_compute;reflexivity).
assert(Fi2:framed(strlit "n")reset_i=true) by(vm_compute;reflexivity).
assert(Fr1:framed(strlit "mm")clear_r=true) by(vm_compute;reflexivity).
assert(Fr2:framed(strlit "n")clear_r=true) by(vm_compute;reflexivity).
lazymatch type of E8 with child_run _ ?st _ _=>set(h8:=st) in * end.
assert(CL8:compare_lengths h8 mm n).
{ split;[unfold h8;apply mapped_set;apply mapped_set;destruct Mz6 as(Cz & Dz);split;[exact Cz|exact Dz]|split].
- unfold h8;apply hw_other;[exact(hw_same _ _ _)|discriminate].
- unfold h8;apply hw_other;[|discriminate];apply hw_other;[|discriminate];unfold has_word;cbn [set_locals locals];exact Hn6. }
pose proof(seq2_child _ _ _ _ E8 ltac:(discriminate)) as Q8.
pose proof(same_lengths _ _ _ _ _ Fq1 Fq2 CL8 Q8) as CL9.
pose proof(seq2_child _ _ _ _ E9 ltac:(discriminate)) as Q9.
destruct(shorter_falls _ _ _ _ CL9 Q9) as(-> & Le).
pose proof(seq2_child _ _ _ _ E10 ltac:(discriminate)) as Q10.
pose proof(same_lengths _ _ _ _ _ Fi1 Fi2 CL9 Q10) as CL10.
pose proof(seq2_child _ _ _ _ E11 ltac:(discriminate)) as Q11.
pose proof(same_lengths _ _ _ _ _ Fr1 Fr2 CL10 Q11) as CL11.
pose proof(seq1_child _ _ _ _ E12 ltac:(vm_compute;discriminate)) as ->.
destruct CL11 as(_ & Hmm & Hnn).
exists mm,n;repeat split;try assumption;lia.
Qed.
(* Part E: the divmnu residual of PrecompileBatch2 closed for pre_ecrecover and pre_p256verify. *)
Example dv_sites_eq:List.flat_map(collect_decl dv_call)(functions guestAst)=[divide_call] /\
forallb(fun r=>match collect_sites dv_call(bodyof r) with []=>true|_=>false end)closed2=true.
Proof. vm_compute;split;reflexivity. Qed.
Example divmnu_req:wreq1(strlit "divmnu")division_args=Some[(local_arg "q",128);(local_arg "r",64)].
Proof. vm_compute;reflexivity. Qed.
Section Closed2Divmnu.
Context {F:Type}(r:funname)(H:N)(start:state 64 F).
Hypothesis Ir:In r closed2.
Hypothesis C:code start=guest_table.
Hypothesis Hd:H<dimword 64.
Hypothesis HS:scratchStart<=H.
Hypothesis HAall:forall y sh args tl(s:state 64 F),reached(bodyof r)start(DecCall y sh(strlit "alloc")args tl)s ->
exists hp,FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) /\w2n hp<=scratchStart.
Hypothesis Start:okG H statT start.
Hypothesis Mst:mapped start.
Lemma divmnu_call_site b0 e0 p(s:state 64 F) args:act isW1(bodyof r)start b0 e0 p s ->calls_here p(strlit "divmnu")args ->
p=divide_call /\args=division_args /\exists mm n,has_word s(strlit "mm")mm /\has_word s(strlit "n")n /\1<=w2n n<=8 /\w2n n<=w2n mm /\w2n mm<=16.
Proof.
intros A Here.
pose proof(act_reached isW1 _ _ _ _ _ _ A) as Rp.
assert(Sel:dv_call p=true) by(destruct p;cbn [calls_here] in Here;try contradiction;destruct Here as[-> _];cbn [dv_call];apply bool_decide_spec;reflexivity).
pose proof(reached_selected dv_call _ _ _ _ C Rp Sel) as I.
destruct dv_sites_eq as(Sites & Roots);rewrite forallb_forall in Roots;pose proof(Roots r Ir) as Cs.
assert(G:guest_sites dv_call(bodyof r)=[divide_call]) by(unfold guest_sites;destruct(collect_sites dv_call(bodyof r));[exact Sites|discriminate Cs]).
rewrite G in I;destruct I as[<-|[]].
split;[reflexivity|split;[destruct Here as(_ & <-);reflexivity|]].
destruct div_route_ok as(U & RO);rewrite forallb_forall in RO.
destruct(recover_route_at _ _ _ _ _ _ _ U(RO r Ir)C Rp) as(en & Ren & Fol).
destruct(dd_entry r start en Ir C Ren) as(k & Ks & Hm & Nz).
assert(Men:mapped en) by exact(path_mapped _ _ _ _ Mst Ren).
assert(Room:forall ws,FLOOKUP(globals en)(strlit "u256_ws")=Some(ValWord ws) ->w2n ws+640<=dimword 64).
{ intros ws W;pose proof(okG_reached H(bodyof r)start C(c2_keeps r Ir)Start _ _ Ren(strlit "u256_ws")640 ws(or_introl eq_refl)W);lia. }
assert(K16:w2n k<=16) by(destruct Ks as[->|[->|[->| ->]]];vm_compute;discriminate).
exact(divmnu_site_lengths _ start en s k C Men Ren Room Hm K16 Nz Fol).
Qed.
Theorem closed2_divmnu_stores b0 e0 p(s:state 64 F) args bd ls rt de dv(u:state 64 F) dst v:
act isW1(bodyof r)start b0 e0 p s ->calls_here p(strlit "divmnu")args ->Qz1d0.entry_call s(strlit "divmnu")args bd ls rt ->
reached bd(set_locals ls(dec_clock s))(panLang.Store de dv)u ->ev_offset de=None ->eval u de=Some(ValWord dst) ->eval u dv=Some v ->
w2n dst+8*LENGTH(flatten v)<=H.
Proof.
intros A Here En Rs K D V.
destruct(divmnu_call_site _ _ _ _ _ A Here) as(-> & -> & mm & n & Hmm & Hn & N18 & Nm & M16).
pose proof(act_reached isW1 _ _ _ _ _ _ A) as Rp.
pose proof(path_code _ _ C _ _ Rp) as Cs.
destruct(closed2_wcall r H start Ir C Hd HS HAall Start _ _ _ _ _ _ A Here eq_refl) as(rs & Req & Rooms).
rewrite divmnu_req in Req;injection Req as <-.
pose proof(entry_sok _ _ _ _ _ _ Cs En) as So.
destruct En as(vs & Args & L & Cl).
unfold division_args in Args;cbn [List.map Qz2ee.local_arg extra.OPT_MMAP eval] in Args.
unfold has_word in Hmm,Hn;rewrite Hmm,Hn in Args.
destruct(FLOOKUP(locals s)(strlit "q")) as[vq|] eqn:Q;[|discriminate Args].
destruct(FLOOKUP(locals s)(strlit "r")) as[vr|] eqn:Rr;[|discriminate Args].
destruct(FLOOKUP(locals s)(strlit "u")) as[vu|] eqn:Uu;[|discriminate Args].
destruct(FLOOKUP(locals s)(strlit "v")) as[vv|] eqn:Vv;[|discriminate Args].
injection Args as <-.
assert(Dd:FLOOKUP guest_table(strlit "divmnu")=Some(div_params,(function_body guestFn_divmnu,One))) by(vm_compute;reflexivity).
rewrite Cs in L;destruct(point_dispatch _ _ _ _ Dd _ _ _ _ L) as(-> & ->).
lazymatch type of Rs with reached _ ?st _ _=>set(e:=st) in * end.
assert(Le:forall x,FLOOKUP(locals e)x=FLOOKUP(FEMPTY |++ ZIP(MAP fst div_params,[vq;vr;vu;ValWord mm;vv;ValWord n]))x) by reflexivity.
assert(O:okH H dv_env e).
{ intros x c p0[Eq|[Eq|[]]] Lx;injection Eq as <- <-;rewrite Le in Lx;cbn [div_params List.map list.MAP list.ZIP] in Lx;rewrite FLOOKUP_FUPDATE_LIST in Lx;cbn in Lx.
- injection Lx as ->;exact(Rooms _ _ _(or_introl eq_refl)Q).
- injection Lx as ->;exact(Rooms _ _ _(or_intror(or_introl eq_refl))Rr). }
assert(Lm:FLOOKUP(locals e)(strlit "m")=Some(ValWord mm)) by(rewrite Le;cbn [div_params List.map list.MAP list.ZIP];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Ln:FLOOKUP(locals e)(strlit "n")=Some(ValWord n)) by(rewrite Le;cbn [div_params List.map list.MAP list.ZIP];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Oi:iok dv_ie e).
{ intros x lo hi[Eq|[Eq|[]]];injection Eq as <- <- <-;[exists mm;split;[exact Lm|lia]|exists n;split;[exact Ln|lia]]. }
assert(Rl:rok dv_rl e).
{ intros a b wa wb[Eq|[]]La Lb;injection Eq as <- <-;rewrite Lm in La;rewrite Ln in Lb;injection La as <-;injection Lb as <-;exact Nm. }
assert(G:okG H statT e) by exact(okG_reached H(bodyof r)start C(c2_keeps r Ir)Start _ _ Rp).
exact(divmnu_call_stores e u H de dv dst v Cs Hd O Oi Rl So G Rs K D V).
Qed.
(* Root form: every raw store reached in a pre_ecrecover / pre_p256verify run, inside a checked activation or inside a
   divmnu call, ends at or below H (stores inside the other summarized W calls are their own footprints). *)


End Closed2Divmnu.
End Qz13c1.

Module Qz13c2.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz257 Qz37d Qz489 Qz785 Qz10b3 Qz248 Qz483 Qz487 Qza1 Qza0 Qz1d0 Qz1dd Qz15 Qz1e Qzf Qzd Qz1e3 Qz30f Qz12dc Qz1e2 Qzfa Qzb Qz2ef Qz200.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.


Import Qz13b4 Qz955 Qz33d Qz47c Qz206.
Import Qz13b9 Qzf5f Qzf5e Qz477 Qz351 Qz13c1 Qz18f Qz7ad Qz12c Qz8a Qz209 Qz314 Qz200 Qz203 Qzc4.













Import Qz47d Qz47b Qz47a Qz459 Qz202 Qz275 Qz207 Qzd9f.
Lemma finish_entry_current_key {F}(s fin:state 64 F) key:
(key=strlit "ev" \/key=strlit "cur_cont") ->
code s=guest_table ->reached frame_iteration s Qz33d.finish_body fin ->
FLOOKUP(globals fin)key=FLOOKUP(globals s)key.
Proof.
intros Key C Inside.
change(reached(Dec(strlit "done")One(panLang.Const(n2w 0))(Seq frame_step_select frame_finish_select))s Qz33d.finish_body fin) in Inside.
destruct(reach_first _ _ _ _ Inside) as [(Bad & _)|(q & en & Edge & More)];[discriminate Bad|];inversion Edge;subst.
match goal with R:eval s (panLang.Const _) =Some _ |- _=>injection R as <- end.
change(reached(Seq frame_step_select frame_finish_select)(before_selection s) Qz33d.finish_body fin) in More.
destruct(reach_first _ _ _ _ More) as [(Bad & _)|(q & v & Next & Tail)];[discriminate Bad|];inversion Next;subst.
- exact(False_rect _ (frame_step_no_finish (before_selection s) fin C Tail)).
- match type of Tail with reached _ ?m _ _=>rename m into mid end.
match goal with P:evaluate(_,_)=(None,mid) |- _=>rename P into Selected end.
pose proof(selection_before_finish _ _ _ C Selected Tail)as Frame.
assert(Cm:code mid=guest_table)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Selected) C).
destruct(cleanup_reaches_epilogue mid fin Cm Tail)as(ep & Run & Child).
pose proof(f_equal snd(choose_child_data ep fin (eq_trans(evaluate_code_invariant _ _ _ _ Run) Cm) Child))as Eq.
change(globals fin=globals ep)in Eq;rewrite Eq.
assert(Same:FLOOKUP(globals ep)key=FLOOKUP(globals mid)key).
{ destruct Key as[->| ->];[exact(run_keeps_key _ _ (proj1 active_writer_table)(epilogue_call,mid) Cm eq_refl _ _ Run)|exact(run_keeps_key _ _ (proj2 active_writer_table)(epilogue_call,mid) Cm eq_refl _ _ Run)]. }
rewrite Same.
change(FLOOKUP(globals(state_frame mid))key=FLOOKUP(globals s)key);now rewrite Frame.
Qed.
Lemma finish_entry_current_record {F}(s fin:state 64 F):
code s=guest_table ->reached frame_iteration s Qz33d.finish_body fin ->
FLOOKUP(globals fin)(strlit "cur_cont")=FLOOKUP(globals s)(strlit "cur_cont").
Proof. apply finish_entry_current_key;auto. Qed.

Import Qzf63 Qz256 Qz255.
End Qz13c2.

Module Qz13c3.
Import Base.
Import words.
Import lemmas.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Parameters.
Import Qz970 Qz97a Qz1d0 Qz136 Qz2e6 Qzb0 Qzf Qzd Qz12c Qzb.

Open Scope N_scope.
Local Opaque evaluate.

Definition fresh_logs_above {F}(s:state 64 F)ev(a:word 64):Prop:=
exists l data,
w2n a<w2n data /\w2n data+32<=w2n l /\w2n l+24<=w2n ev /\
gas_cell s ev 88=panSem.Word l /\gas_cell s l 0=panSem.Word data /\
gas_cell s l 8=panSem.Word(n2w 0) /\gas_cell s l 16=panSem.Word(n2w 4).

Lemma fresh_logs_separate_cell {F}(s:state 64 F)ev a:
fresh_frame_logs s ev ->
(forall l data,gas_cell s ev 88=panSem.Word l ->gas_cell s l 0=panSem.Word data ->w2n a<w2n data) ->
fresh_logs_above s ev a.
Proof.
intros(l & data & _ & Buf & Header & List & Data & Count & Capacity)Earlier.
exists l,data;exact(conj(Earlier l data List Data)(conj Buf(conj Header(conj List(conj Data(conj Count Capacity)))))).
Qed.

Local Example append_decl:
FLOOKUP guest_table(strlit "log_append")=
Some([(strlit "e",One);(strlit "log",One)],(function_body guestFn_log_append,One)).
Proof. vm_compute;reflexivity. Qed.

Local Opaque guest_table.

Theorem first_log_append_keeps_cell {F}(s t:state 64 F)args body ls rt ev a ret:
code s=guest_table ->Qz1d0.entry_call s(strlit "log_append")args body ls rt ->
(exists owner value,args=[owner;value] /\eval s owner=Some(ValWord ev)) ->
frame_record ev ->fresh_logs_above s ev a ->
evaluate(body,set_locals ls(dec_clock s))=(Some(panSem.Return ret),t) ->
memory t a=memory s a.
Proof.
intros Code Entry (owner & value & -> & Owner)Record
(l & data & Below & Buffer & Header & List & Data & Count & Capacity)Run.
destruct Entry as(vs & Args & Lookup & Tick).
cbn[extra.OPT_MMAP]in Args;rewrite Owner in Args.
destruct(eval s value)as[val|]eqn:Read;[|discriminate Args].
injection Args as <-.
unfold lookup_code in Lookup;rewrite Code,append_decl in Lookup.
destruct(_&&_)%bool eqn:Valid in Lookup;[injection Lookup as <- <- <-|discriminate Lookup].
apply andb_true_iff in Valid as(_ & Shapes);apply bool_decide_spec in Shapes.
assert (Scalar:One=shape_of val).
{ inversion Shapes as[|? ? ? ? ? Tail];subst.
inversion Tail;subst;assumption. }
destruct val as[[log]|fields|name fields];cbn[shape_of]in Scalar;try discriminate Scalar.
lazymatch type of Run with evaluate(_,?en)=_=>set(callee:=en)in Run end.
assert(E:has_word callee(strlit "e")ev).
{ unfold callee,has_word;cbn[set_locals locals list.ZIP list.MAP List.map].
rewrite FLOOKUP_FUPDATE_LIST;reflexivity. }
assert(Log:has_word callee(strlit "log")log).
{ unfold callee,has_word;cbn[set_locals locals list.ZIP list.MAP List.map].
rewrite FLOOKUP_FUPDATE_LIST;reflexivity. }
assert(Spare:w2n(n2w 0:word 64)<w2n(n2w 4:word 64))by(change (0<4);lia).
refine(append_with_spare_slot callee t ev log l data(n2w 0)(n2w 4)ret
Code E Log List Data Count Capacity Spare Run a _ _).
- intro Eq;apply(f_equal w2n)in Eq.
rewrite frame_address in Eq by (destruct Record as(_ & Room & _);
unfold scratchEnd in Room;change(dimword 64)with 18446744073709551616;lia).
lia.
- change((n2w 0*n2w 8:word 64)%w)with(n2w 0:word 64).
rewrite(proj1 WORD_ADD_0);intro Eq;subst a;lia.
Qed.
End Qz13c3.

Module Qz13c4.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import Parameters.
Import Qz13c3 Qz97a Qz340 Qz312 Qz136 Qz2e6 Qz12c Qzb0 Qzf Qzd.

Open Scope N_scope.




Lemma fresh_log_fields_memory_frame {F}(s t:state 64 F)ev a:
frame_record ev ->fresh_logs_above s ev a ->
(forall cell,w2n a < w2n cell ->memory t cell=memory s cell) ->
fresh_logs_above t ev a.
Proof.
intros Record (l & data & Below & Buffer & Header & List & Data & Count & Capacity) Keep.
assert(Fit:w2n ev+280<=dimword 64).
{ destruct Record as(_ & Room & _);unfold scratchEnd in Room.
change(dimword 64)with 18446744073709551616;lia. }
exists l,data;split;[exact Below|split;[exact Buffer|split;[exact Header|]]].
unfold gas_cell in *;repeat rewrite Keep by (rewrite frame_address by lia;lia);auto.
Qed.

Definition fresh_log_field_region (ev cell:word 64):Prop:=
w2n cell<w2n ev \/cell=(ev+n2w 88)%w.

Lemma fresh_log_fields_memory_frame_bounded {F}(s t:state 64 F)ev a:
frame_record ev ->fresh_logs_above s ev a ->
(forall cell,w2n a < w2n cell ->fresh_log_field_region ev cell ->memory t cell=memory s cell) ->
fresh_logs_above t ev a.
Proof.
intros Record (l & data & Below & Buffer & Header & List & Data & Count & Capacity) Keep.
assert(Fit:w2n ev+280<=dimword 64).
{ destruct Record as(_ & Room & _);unfold scratchEnd in Room.
change(dimword 64)with 18446744073709551616;lia. }
exists l,data;split;[exact Below|split;[exact Buffer|split;[exact Header|]]].
unfold gas_cell in *;repeat rewrite Keep by
first[rewrite frame_address by lia;lia|right;reflexivity|left;rewrite frame_address by lia;lia];auto.
Qed.
End Qz13c4.

Module Qz13c5.
Import Base.
Import words.
Import panSem.
Import Qz3ba Qz868 Qz13c3 Qz13c4 Qz136 Qz1d0 Qz1e Qza1 Qz6f Qzeb Qz2c4 Qzf Qzd.

Open Scope N_scope.

Theorem returning_preparation_keeps_fresh_logs {F}(u s:state 64 F)ev a:
code u=guest_table ->frame_record ev ->fresh_logs_above u ev a ->
(forall en z value,reached preparation u depth_prepare en ->
memory_globals en=memory_globals u ->evaluate(depth_prepare,en)=(Some(panSem.Return value),z) ->
forall cell,w2n a<w2n cell ->fresh_log_field_region ev cell ->memory z cell=memory en cell) ->
evaluate(preparation,u)=(None,s) ->fresh_logs_above s ev a.
Proof.
intros Code Record Logs Depth Run.
destruct(Qzeb.source_work_total statement_steps preparation u)as(cost & Work).
destruct(normal_preparation_mapped_trace u s cost Code Run Work)
as[(Same & _)|(en & z & value & i & Ce & In & Call & W & Out & Cost & _ & Visit)].
- exact(fresh_log_fields_memory_frame u s ev a Record Logs
(fun cell _=>f_equal(fun m=>m cell)(f_equal fst Same))).
- apply(fresh_log_fields_memory_frame_bounded u s ev a Record Logs).
intros cell Later Region.
rewrite(f_equal fst Out:memory s=memory z),<-(f_equal fst In:memory en=memory u).
exact(Depth en z value Visit In Call cell Later Region).
Qed.
End Qz13c5.

Module Qz13c6.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz793 Qz483 Qz859 Qz85b Qz78f Qz505 Qza1 Qza2 Qz3ba Qz791 Qz785 Qz489 Qz864 Qz487 Qz4f8 Qz136 Qz2e6 Qz9c Qz9d Qzc4 Qz12c Qzb Qz37d Qz257 Qz1d0 Qz30f Qz1dd Qz2ef Qz1e Qz256 Qz15 Qzf Qzd Qz255 Qzc0 Qz190 Qz1e2.

Open Scope N_scope.
Local Opaque evaluate.

Local Example gas_used_decl:
FLOOKUP guest_table(strlit "frame_state_gas_used")=
Some([(strlit "e",One)],(function_body guestFn_frame_state_gas_used,One)).
Proof. vm_compute;reflexivity. Qed.

Local Opaque guest_table.




Definition depth_prepare_outcome_cells {F}(en:state 64 F)a:Prop:=
forall site f args s body ls rt result z,
depth_helper f=true ->calls_here site f args ->
reached depth_prepare en site s ->Qz1d0.entry_call s f args body ls rt ->
evaluate(body,set_locals ls(dec_clock s))=(result,z) ->finish_or_error result ->
memory z a=memory s a.




Local Lemma active_store_keeps_lower {F}(s t:state 64 F)ev a off value:
mapped s ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->
handler_frame_cells ev ->off<=216 ->w2n a<w2n ev+off ->
evaluate(Store(gas_addr(strlit "ev")off)value,s)=(None,t) ->
memory t a=memory s a.
Proof.
intros Map Current (Room & Cells) Off Below Run.
assert(Later:w2n ev+off<=w2n(ev+n2w off)%w)by(rewrite frame_address by lia;lia).
exact(store_above s t _ _ _ (w2n ev+off)Map(gas_address_eval s _ ev off Current)Later Run a Below).
Qed.

Theorem depth_prepare_outcome_keeps_log_cell {F}(en t:state 64 F)ev msg ret a:
mapped en ->FLOOKUP(globals en)(strlit "ev")=Some(ValWord ev) ->
gas_cell en ev 112=panSem.Word msg ->handler_frame_cells ev ->
w2n msg+176<=scratchStart ->scratchStart<=w2n a ->w2n a<w2n ev+192 ->
depth_prepare_outcome_cells en a ->
evaluate(depth_prepare,en)=(Some(panSem.Return ret),t) ->
memory t a=memory en a.
Proof.
intros Map Active Message Cells MsgFit Above Below Calls Run.
set(P:=@tracked_word F a(memory en a)).
assert(Plan:preserves_phrase depth_prepare en P depth_prepare).
{ refine(invariant_check_sound depth_prepare en P(tracked_word_frame a(memory en a))
direct_prepare preparation_callee _ _ depth_prepare direct_prepare_plan).
- intros p Checked s outcome z Visit Prior Eval Flow.
pose proof(path_mapped _ _ _ _ Map Visit)as Ms.
unfold direct_prepare in Checked;apply orb_true_iff in Checked as[Pure|Stores].
+ apply(tracked_word_frame _ _ s z);[|exact Prior].
exact(arithmetic_read_only_sound no_reads no_reads_sound p Pure s z outcome(proj1 Ms)Eval).
+ apply prepare_store_exact in Stores;unfold P,tracked_word in *.
pose proof(proj2(reached_keeps_key _ _(proj1 active_writer_table)depth_prepare en p s
(proj1 Map)depth_keeps_active Visit))as Current.
rewrite Active in Current.
destruct Stores as[->|[->| ->]];pose proof(normal_store_flow _ _ _ _ _ Eval Flow)as ->.
* rewrite(active_store_keeps_lower s z ev a 200 _ Ms Current Cells ltac:(lia)ltac:(lia)Eval);exact Prior.
* rewrite(active_store_keeps_lower s z ev a 192 _ Ms Current Cells ltac:(lia)ltac:(lia)Eval);exact Prior.
* assert(EnSlot:memaddrs en(ev+n2w 112)%w).
{ rewrite(proj2 Map);apply(proj2 Cells);try lia;reflexivity. }
pose proof(reservoir_message_read en s ev msg(proj1 Map)Active EnSlot Message Visit)as LocalMsg.
destruct(gas_cell s ev 72)as[w]eqn:Read.
assert(Slot:memaddrs s(ev+n2w 72)%w).
{ rewrite(proj2 Ms);apply(proj2 Cells);try lia;reflexivity. }
pose proof(frame_slot_read s ev 72 w Current Slot Read)as Value.
destruct(stored_word s z _ _ _ _(increment_eval s _ msg(n2w 48)LocalMsg)Value Eval)as(_ & _ & Keep).
rewrite Keep;[exact Prior|].
intro Eq;apply(f_equal w2n)in Eq;rewrite frame_address in Eq by
(unfold scratchStart in MsgFit;change(dimword 64)with 18446744073709551616;lia);lia.
- intros p f args Checked Here s body ls rt outcome z Visit Prior Enter Eval Flow.
pose proof(path_code _ _ (proj1 Map) _ _ Visit)as Code.
apply orb_true_iff in Checked as[Helper|Reader].
+ unfold P,tracked_word in *.
rewrite(Calls p f args s body ls rt outcome z Helper Here Visit Enter Eval Flow);exact Prior.
+ apply bool_decide_spec in Reader;subst f;pose proof Enter as(vs & Args & Lookup & Tick).
pose proof(mapped_body s _ _ _ _ _ _ _ _ Code gas_used_decl Lookup)as ->.
apply(tracked_word_frame _ _ s z);[|exact Prior].
exact(arithmetic_read_only_sound _ no_reads_sound (function_body guestFn_frame_state_gas_used)
eq_refl (set_locals ls(dec_clock s))z outcome Code Eval). }
exact(Plan en _ t(reached_root _ _)eq_refl Run Logic.I).
Qed.




Import Qz13c4 Qz13c3.
End Qz13c6.

Module Qz13c7.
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
Import Qz2e5 Qz2dd Qz2da Qz2e4 Qz2d6.
Open Scope N_scope.
Import Qz2e6 Qz165 Qz164 Qzc4 Qz12c Qzf Qzd Qzb Qz203 Qzfa Qz6f Qz8a.
Import Qz356 Qz2e5 Qz206 Qz275 Qz2e4.
Import Qz18e Qz2d3 Qz190.
Import Qzb4 Qz352 Qz358.
Import Qz359.
Import Qz207 Qz2e7 Qz35a Qz35b Qz2db Qz1d0 Qz2dc.
Import Qz258 ProtectedGlobal Qz202 Qz35d Qz360 Qz35c.
Import Qz361 Qz362 Qz363 Qz357.
Import Qz36a Qz36b Qz1e Qz366 Qz2c6 Qz2d0 Qz96.
Import Qz36c Qz376 Qz374 Qz375 Qz2e8 Qz200 Qza1 Qza0 Qz377.
Import Qz378 Qz37a.
Local Opaque evaluate.
Import Qz33f Qz37b Qz2c4 Qz312 Qzc7 Qz33e Qz209 Qz1dd Qz15.
Import SourceSemantics.
Import Qz26 Qz1e2.
Import Qz257 Qz37d Qz256 Qz255 Qz489 Qz30f Qz483.
Import Qz782 Qz786 Qz37b Qz377 Qz33f Qz781 Qz479.
Import Qz787 Qz34e Qz341 Qz4af Qz18e Qz2ef.
Import Qz789 Qz4f8 Qz78a.
Import Qz793 Qz3ba Qz9d Qz9c Qzeb.
Import Parameters.
Import Qz1e3 Qz9ea Qz9d6 Qzec1 Qzda4 Qz859 Qz5dd Qz87a Qz7ca Qz7cd Qz45f Qzaf Qz87e.
Import Qz868 Qzecf Qz34c.
Import Qz869 Qz788 Qzc1 Qz97d Qz97a Qz13c3 Qz13c4 Qz13c5 Qz13c6 Qz12c Qz136 Qz2e6.







Local Example depth_prepare_keeps_active_pair:
keeps_key(strlit "ev")leaves_active depth_prepare=true /\
keeps_key(strlit "cur_cont")leaves_active depth_prepare=true.
Proof. vm_compute;split;reflexivity. Qed.

Local Lemma preparation_keeps_key_when_returning {F}(u s:state 64 F)key:
code u=guest_table ->
forallb(Qz257.entry_ok key leaves_active)(functions guestAst)=true ->
keeps_key key leaves_active depth_prepare=true ->
evaluate(preparation,u)=(None,s) ->FLOOKUP(globals s)key=FLOOKUP(globals u)key.
Proof.
intros Code Closed Keep Run.
destruct(Qzeb.source_work_total statement_steps preparation u)as(cost & Work).
destruct(normal_preparation_mapped_trace u s cost Code Run Work)
as[(Same & _)|(en & z & value & i & Ce & In & Call & W & Out & Cost & _ & Visit)].
- rewrite(f_equal snd Same:globals s=globals u);reflexivity.
- rewrite(f_equal snd Out:globals s=globals z).
rewrite(run_keeps_key key leaves_active Closed(depth_prepare,en)Ce Keep _ _ Call).
change(FLOOKUP(globals en)key=FLOOKUP(globals u)key).
rewrite(f_equal snd In:globals en=globals u);reflexivity.
Qed.










Import Qz873 Qz872 Qz46c.

Local Lemma returning_depth_scratch_cap {F}(en z:state 64 F)value cap:
code en=guest_table ->scratch_order cap(globals en) ->
evaluate(depth_prepare,en)=(Some(panSem.Return value),z) ->scratch_order cap(globals z).
Proof.
intros Code Order Run.
assert(Marks:before_depth_marks en cap 0).
{ intros s sh tail Path _;exact(depth_reached_order en s cap _ Code Order Path eq_refl). }
exact(depth_post en cap 0 Code Marks (depth_prepare,en)(reached_root _ _)
depth_locally_safe _ _ Run Logic.I (N.le_0_l _) Order).
Qed.

Local Lemma returning_preparation_scratch_cap {F}(s t:state 64 F) cap:
code s=guest_table ->scratch_order cap(globals s) ->
evaluate(preparation,s)=(None,t) ->scratch_order cap(globals t).
Proof.
intros Code Order Run.
destruct(Qzeb.source_work_total statement_steps preparation s)as(cost & Work).
destruct(normal_preparation_mapped_trace s t cost Code Run Work)
as[(Same & _)|(en & z & value & i & Ce & In & Call & W & Out & Cost & _ & Visit)].
- rewrite(f_equal snd Same:globals t=globals s);exact Order.
- rewrite(f_equal snd Out:globals t=globals z).
apply(returning_depth_scratch_cap en z value cap Ce);[rewrite(f_equal snd In:globals en=globals s);exact Order|exact Call].
Qed.

Theorem timed_prepared_scratch_cap {F}(start x:state 64 F):
code start=guest_table ->reached Qz15.entry_call start process_launch_tail x ->
exists rec,FLOOKUP(globals x)(strlit "cur_cont")=Some(ValWord rec) /\
scratch_order(w2n rec)(globals x).
Proof.
intros Code At.
destruct(timed_snapshot start x Code At)as(s & z & Clock & Site & Store & Same & w & Snapshot).
destruct(timed_preparation_origin start s Code Site)
as(opening & u & frame & done_ & ret & Earlier & Open & Enter & Run & Kind & Msg & InData & OutData & Path & Prep).
pose proof(path_code _ _ Code _ _ Enter)as Cf.
destruct(frame_open_record_order frame done_ ret Cf Run)as(_ & rec & Cur & Cap).
pose proof(path_code _ _ Code _ _ Path)as Cu.
assert(U:globals u=globals done_)by exact(f_equal snd OutData).
assert(P:scratch_order(w2n rec)(globals s)).
{ exact(returning_preparation_scratch_cap u s _ Cu ltac:(rewrite U;exact Cap)Prep). }
pose proof(preparation_keeps_key_when_returning u s (strlit "cur_cont") Cu
(proj2 active_writer_table)(proj2 depth_prepare_keeps_active_pair)Prep)as Current.
assert(G:globals x=globals s).
{ destruct(store_keeps_bindings _ _ _ _ Store)as(_ & SameStore).
exact(eq_trans SameStore(f_equal snd Same)). }
exists rec;rewrite G;split;[rewrite Current,U;exact Cur|exact P].
Qed.
End Qz13c7.

Module Qz13c8.
Import Qza14.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz13b6 Qzf61 Qzf5c Qz33d Qz47d Qzf62 Qz15 Qz351 Qz1d0 Qz1dd Qz2ef Qz1e Qzf Qzd Qz206 Qz203 Qzb Qz12c Qz9b Qza0 Qz202 Qz200 Qz96 Qz350 Qz50f Qzf58 Qz2df Qz70 Qz207 Qzd9f Qz377 Qz26 Qz2d0 Qzf5b Qz13b7 Qz257 Qz37d Qzf63 Qz1e3 Qz2c4.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import Qz13b8 Qz36a Qz364 Qz777 Qz352 Qz775 Qz357 Qzd9f Qz36b.
Import Qz13c2 Qz475 Qz30c Qz7ca Qz95f Qz33b Qz18e Qz111c Qz7d9 Qz255 Qz477.

Import Qz47a Qz47b Qz459 Qz30f Qz47c Qz13b4 Qz18f Qz13b9 Qz47d Qz468 Qz248 Qz46c Qz1192 Qz869 Qz788 Qzefe Qz957 Qz203 Qzc4 Qz45e Qz2df Qz1d0 Qz6de Qz13c7 Qz95c Qz312 Qz136 Qz99 Qz258.
Local Example root_start_cap:
excludes_site sp_unsafe neutral Qz312.start_call=true /\check_live false Qz312.start_call=true /\directly_safe Qz312.start_call.
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Example epilogue_cursor_keys:
forallb(fun k=>call_global_check k(preserves_key k 18)Qz47d.epilogue_call)
[strlit "scratch_ptr";strlit "frame_mem_ptr";strlit "cur_cont"]=true.
Proof. vm_compute;reflexivity. Qed.
Theorem driver_initial_cursor {F}(start head:state 64 F):
code start=guest_table ->reached Qz15.entry_call start driver head ->ordered_record_globals(globals head).
Proof.
intros C At;destruct(timed_driver_startup_cutoff _ _ C At)as(x & y & _ & _ & Xt & Run & End).
destruct(timed_prepared_scratch_cap start x C Xt)as(rec & Cur & Order).
pose proof(path_code _ _ C _ _ Xt)as Cx;destruct root_start_cap as(Ex & Live & Safe).
rewrite(f_equal snd End:globals head=globals y);exists rec;split.
- rewrite(run_keeps_key _ _ (proj2 active_writer_table)(Qz312.start_call,x) Cx eq_refl _ _ Run);exact Cur.
- exact(cap_run Qz312.start_call x y (w2n rec) None Cx Ex Live Safe Order Run I).
Qed.

Lemma finish_entry_cursor_key {F}(s fin:state 64 F) key:
List.In key [strlit "scratch_ptr";strlit "frame_mem_ptr";strlit "cur_cont"] ->
code s=guest_table ->reached frame_iteration s Qz33d.finish_body fin ->
FLOOKUP(globals fin)key=FLOOKUP(globals s)key.
Proof.
intros Key C Inside.
change(reached(Dec(strlit "done")One(panLang.Const(n2w 0))(Seq frame_step_select frame_finish_select))s Qz33d.finish_body fin) in Inside.
destruct(reach_first _ _ _ _ Inside) as [(Bad & _)|(q & en & Edge & More)];[discriminate Bad|];inversion Edge;subst.
match goal with R:eval s (panLang.Const _) =Some _ |- _=>injection R as <- end.
change(reached(Seq frame_step_select frame_finish_select)(before_selection s) Qz33d.finish_body fin) in More.
destruct(reach_first _ _ _ _ More) as [(Bad & _)|(q & v & Next & Tail)];[discriminate Bad|];inversion Next;subst.
- exact(False_rect _ (frame_step_no_finish (before_selection s) fin C Tail)).
- match type of Tail with reached _ ?m _ _=>rename m into mid end.
match goal with P:evaluate(_,_)=(None,mid) |- _=>rename P into Selected end.
pose proof(selection_before_finish _ _ _ C Selected Tail)as Frame.
assert(Cm:code mid=guest_table)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Selected) C).
destruct(cleanup_reaches_epilogue mid fin Cm Tail)as(ep & Run & Child).
pose proof(f_equal snd(choose_child_data ep fin (eq_trans(evaluate_code_invariant _ _ _ _ Run) Cm) Child))as Eq.
change(globals fin=globals ep)in Eq;rewrite Eq.
assert(Same:FLOOKUP(globals ep)key=FLOOKUP(globals mid)key).
{ pose proof epilogue_cursor_keys as All;rewrite forallb_forall in All.
exact(full_globals_sound key _ (preserves_key_sound key 18)Qz47d.epilogue_call(All key Key)mid ep None Cm Run). }
rewrite Same.
change(FLOOKUP(globals(state_frame mid))key=FLOOKUP(globals s)key);now rewrite Frame.
Qed.
End Qz13c8.

Module Qz13c9.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz484 Qz485 Qz257 Qz37d Qz200 Qz275 Qz365 Qz274 Qz203 Qz206 Qzf Qzd Qz1d0 Qz1dd Qza0 Qzfa Qz6f Qzeb Qzb.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import Qz788 Qz869 Qz259 Qz468 Qzefe Qz957 Qz30a Qz466 Qz46c Qz248 Qzfa Qz313 Qz306 Qz13b5.
Definition cursor_route_ok n:=match dispatch_route(n2w(N.of_nat n))dispatcher with
|Some(_,Some p)=>excludes_site sp_unsafe neutral p &&check_live false p &&forallb(fun key=>keeps_key key(fun _=>true)p)arena_fields
|_=>false end.
Example classified_cursor_routes:
forallb(fun n=>activation_opcode(N.of_nat n)||cursor_route_ok n)opcode_bytes=true.
Proof. vm_compute;reflexivity. Qed.

Theorem ordinary_dispatch_cursor {F}(s t:state 64 F)(b:word 8)r:
code s=guest_table ->has_word s(strlit "op")(w2w b:word 64) ->activation_opcode(w2n b)=false ->
ordered_record_globals(globals s) ->evaluate(dispatcher,s)=(r,t) ->heap_resumes r ->ordered_record_globals(globals t).
Proof.
intros C Op Ordinary (rec & Cur & Order) Run Res.
assert(Lim:w2n b<256)by exact(w2n_lt b).
assert(Ok:cursor_route_ok(N.to_nat(w2n b))=true).
{ assert(In:List.In(N.to_nat(w2n b))opcode_bytes)by(apply List.in_seq;lia).
pose proof((proj1(forallb_forall _ _))classified_cursor_routes _ In)as Q;change(activation_opcode(N.of_nat(N.to_nat(w2n b)))||cursor_route_ok(N.to_nat(w2n b))=true)in Q;now rewrite N2Nat.id,Ordinary in Q. }
unfold cursor_route_ok in Ok;rewrite N2Nat.id in Ok.
destruct(dispatch_launch_leaf s(w2n b)Lim Op)as(n & body & Path & Same & _);rewrite Path in Ok.
apply andb_true_iff in Ok as[Both Keys];apply andb_true_iff in Both as[Ex Live].
exists rec;split;[rewrite(ordinary_dispatch_pointer s t b r C Op Ordinary Run);exact Cur|].
rewrite Same in Run;exact(cap_run body s t(w2n rec)r C Ex Live ((proj1(forallb_forall _ _))Keys) Order Run Res).
Qed.

Import Qz70 Qz207 Qz30f Qz1e3 Qz13c8 Qzf58 Qz2df Qz6de Qz2c4.
End Qz13c9.

Module Qz13ca.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz257 Qz37d Qz489 Qz785 Qz10b3 Qz248 Qz483 Qz487 Qza1 Qza0 Qz1d0 Qz1dd Qz15 Qz1e Qzf Qzd Qz1e3 Qz30f Qz12dc Qz1e2 Qzfa Qzb Qz2ef Qz200.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import Qz13b4 Qz869 Qz788 Qz466 Qz468 Qz259 Qz957 Qzefe Qz46c Qz30a Qz258.
Definition cursor_leaf p:=cont_stable p &&excludes_site sp_unsafe neutral p &&check_live false p &&forallb(fun key=>keeps_key key(fun _=>true)p)arena_fields.
Fixpoint cursor_callee fuel f:bool:=if bool_decide(f=strlit "frame_open" \/ f=strlit "alloc") then true else
match FLOOKUP guest_table f with Some(_,(p,_))=>
match fuel with O=>cursor_leaf p |S d=>invariant_check cursor_leaf(cursor_callee d)p end|None=>false end.



Section Activation.
Context {F:Type}(root:prog 64)(start:state 64 F).
Hypothesis Code:code start=guest_table.
Let P(s:state 64 F):=ordered_record_globals(globals s).










End Activation.

Import Qz206 Qz275 Qz13c9 Qz13c8 Qz274 Qz365 Qz200 Qz203 Qz6f Qzeb Qz207 Qz70 Qz2df Qz6de Qz30f Qzf58 Qz2c4.
End Qz13ca.

Module Qz13cb.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz13ca Qz37d Qz1dd Qzf4f Qz13c8 Qz869 Qza14 Qz47c Qz2dc Qz70 Qz207 Qz2df Qz206 Qza0 Qzf Qz1d0 Qz30f Qzf58 Qz6de Qz2c4 Qz15 Qz33d Qz259 Qz468 Qzefe Qz257 Qz957 Qz248 Qz46c Qzb Qz466.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import Qzd Qzfb9 Qz955 Qz489 Qz487 Qz483 Qz337 Qz339 Qz257 Qza14 Qzfe9 Qz953 Qz959 Qz869 Qz788 Qz30a Qz258 Qz8a Qzc4 Qzb0 Qza1 Qz99 Qz96.
Import lemmas.



Local Definition frame_call:=release_call(strlit "frame_mem_release")(frame_operand continuation_pair).



Section Writes.
Context {F:Type}(en:state 64 F).
Let P(s:state 64 F):=ordered_record_globals(globals s).
Let keeps:=preserves_phrase finish_body en P.
Hypothesis C:code en=guest_table.








Definition pop_order_at:=forall s old v,
reached finish_body en finish_pop_cont s ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord old) ->
eval s (panLang.Load One(increment(strlit "rec")(n2w 8)))=Some v ->
exists prev,v=ValWord prev /\w2n old<=w2n prev.



Local Lemma ordered_pop:pop_order_at ->keeps finish_pop_cont.
Proof.
intros Pop s r t At (old & Cur & fp & sp & Fp & Sp & Range) Run Flow.
rewrite evaluate_eqn in Run;cbn [finish_pop_cont evaluate_body] in Run.
destruct(eval s _)as[v|]eqn:V in Run;[|injection Run as <- <-;contradiction].
destruct(Pop s old v At Cur V)as(prev & -> & Bound).
destruct(is_valid_value _ _ _ _)in Run;[|injection Run as <- <-;contradiction];injection Run as <- <-;exists prev;split.
- cbn [set_global set_globals globals];rewrite FLOOKUP_UPDATE;reflexivity.
- exists fp,sp;cbn [set_global set_globals globals];rewrite !FLOOKUP_UPDATE;
repeat(destruct(decide _)as[Eq|_];[discriminate Eq|]);split;[exact Fp|split;[exact Sp|lia]].
Qed.









End Writes.

Import Qz7ca Qz25e Qz6de Qz7d9 Qzf58 Qz2df Qz1e3 Qz2c4.
End Qz13cb.

Module Qz13cc.
Import Base Classical.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit.
Import Submission.
Import Qz15 Qz11d Qz11c Qz139 Qz876 Qz479 Qz95f Qz8e2 Qz757 Qz0 Qz94f.
Open Scope N_scope.

Import Qz999.
Import Qz99b Qz45f Qz87a Qz7cd Qzaf Qz207 Qz932 Qz89b Qz8b6 Qz8d4 Qz885 Qz8c0 Qz8ca.

Import Qz1239 Qz1238 Qz111c Qz774 Qz777 Qz7ca Qz1e3 Qz2c4 Qz377.
Import Qz780 Qz36a Qz275 Qz352.
Import Qz1e Qz15 Qzd Qzf Qz1d0 Qz26 Qz11c Qz11d Qz139 Qz87e Qz37a Qz8e2 Qz10f1 Qz1057 Qze73 Qz77f Qz94f Qz71c Qz0 Qz751 Qz746 Qz73f.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qz13b3 Qz1308 Qz130b Qz12f2 Qzcf0.

Local Opaque capped_header_block_score baselineSubmission with_budget.
Import Qz13ca Qz13cb.
Import Qz95e Qz782.
Definition timed_credit_bound {F}(start:state 64 F) credit:=forall lower,
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
forall h,lower<=clock h+1 ->reached Qz15.entry_call start driver h ->
exists n,reflected_potential 1 h=Some n /\n<=credit.

Lemma structural_credit_bound {F}(start:state 64 F):timed_root_structure start ->timed_credit_bound start word_root_cap.
Proof.
intros Roots lower U P h Time Head;pose proof(Roots lower U P h Time Head)as Root.
destruct(root_structure_potential h Root)as(n & Pot & Max);exists n;split;[|exact Max].
destruct Root as(ev & rec & E & R & K).
assert(Chain:spill_chain h ev rec [(ev,rec)])by(now constructor).
assert(Eq:chain_weight h [(ev,rec)]=n).
{ apply(potential_determined h);[exists ev,rec,[(ev,rec)];auto 8|exact Pot]. }
unfold reflected_potential,active_pointer;rewrite E,R;cbn [ValWord].
rewrite(read_frames_complete _ _ _ _ Chain 1 ltac:(reflexivity));cbn[option_map];now rewrite metered_value_eq,Eq.
Qed.
End Qz13cc.

Module Qz13cd.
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
Import Qz45f Qz12c Qzb Qzb0 Qzc4 Qz96 Qz45e Qz9fa.
Import Qza02 Qzcbc Qz7a6 Qz7a5 Qz9fb Qz342 Qz9f7 Qz34e Qz2c1.
Import Qzcff Qzcfe Qz9d3 Qz9d1 Qz5d1 Qz9d4 Qz9b0 Qzcac.
Local Opaque functions keeps_key Qz257.entry_ok after_fork_routine forallb.
Import Qzd01 Qz9f8 Qz8a5 Qzaff.
Import Qzd2d Qza02 Qz45e.
Import Qz9cc.
Local Definition witness_tail(p:prog 64):bool:=match p with
|DecCall k _ f _ (panLang.Return (Var Local x))=>bool_decide(k=strlit "a" /\f=strlit "ws_get_account_optional" /\x=k)
|_=>false end.
Definition before_witness_read:=outside_names(map strlit ["get_pre_tx_account";"idx_start_account";"incorporate_tx_into_block";"update_builder_from_tx";"account_deployable";"account_exists";"account_exists_and_is_empty";"calculate_delegation_cost";"check_transaction";"clear_account_preserving_balance";"create_ether";"create_finish";"depth0_prepare";"execute_block";"ext_code_of";"finish_child";"frame_prologue";"frame_start";"generic_call";"generic_create";"get_account";"get_account_optional";"get_pre_state_account";"get_pre_state_account_optional";"increment_nonce";"is_account_alive";"move_ether";"op_balance";"op_call";"op_callcode";"op_create";"op_create2";"op_delegatecall";"op_dispatch";"op_extcodecopy";"op_extcodehash";"op_extcodesize";"op_selfbalance";"op_selfdestruct";"op_sstore";"op_staticcall";"prepare_dispatch";"process_checked_system_transaction";"process_create_message";"process_general_purpose_requests";"process_message";"process_message_call";"process_transaction";"process_unchecked_system_transaction";"process_withdrawals";"run_frames";"set_account_balance";"set_code";"set_delegation";"set_storage";"start_child";"validate_authorization_checks"]).
Example witness_after_init_checked:
forallb(cut_entry tail_marker witness_tail before_witness_read)(functions guestAst)=true /\
before_cut tail_marker witness_tail before_witness_read Qz15.entry_call=true /\
before_cut tail_marker witness_tail before_witness_read after_block_read=false.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem initialized_witness_workspace_order input ctxt s0 k sys p u:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz15.entry_call start after_block_read sys ->
reached after_block_read sys p u ->exists bs ptr,FLOOKUP(globals u)(strlit "bs")=Some(ValWord bs) /\FLOOKUP(globals u)nibble_key=Some(ValWord ptr) /\w2n ptr+64<=w2n bs /\w2n sponge_frontier<=w2n bs.
Proof.
intros D start Root Later;assert(C:code start=guest_table)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct witness_after_init_checked as(Closed & Safe & Bad).
destruct(reached_cut _ _ _ Closed _ _ _ _ C Safe Bad Root)as(q & st & K & Visit & From).
pose proof(reached_selected tail_marker _ _ _ _ C Visit K)as In;rewrite unique_initialized_tail in In;destruct In as[<-|[]].
destruct(initialized_block_nibble input ctxt s0 k st D Visit)as(bs & ptr & B & P & Fit).
destruct(initialized_empty_sponge_table input ctxt s0 k st D Visit)as(hp & H & Hi & owner & tab & B' & Slot & Floor & _);rewrite B in B';injection B' as <-.
pose proof(reached_trans _ _ _ _ _ _ From Later)as Full;pose proof(path_code _ _ C _ _ Visit)as Cs.
assert(Stable:keeps_key nibble_key after_mpt_calls initialized_attempt_tail=true)by(vm_compute;reflexivity).
exists bs,ptr;split;[rewrite(proj2(reached_keeps_key _ _ (proj1 block_pointer_after_init) _ _ _ _ Cs (proj2 block_pointer_after_init) Full));exact B|split;[rewrite(proj2(reached_keeps_key _ _ (proj1 nibble_key_checked) _ _ _ _ Cs Stable Full));exact P|exact(conj Fit Floor)]].
Qed.
End Qz13cd.

Module Qz13ce.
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
Import Qz2e5 Qz2dd Qz2da Qz2e4 Qz2d6.
Open Scope N_scope.
Import Qz2e6 Qz165 Qz164 Qzc4 Qz12c Qzf Qzd Qzb Qz203 Qzfa Qz6f Qz8a.
Import Qz356 Qz2e5 Qz206 Qz275 Qz2e4.
Import Qz18e Qz2d3 Qz190.
Import Qzb4 Qz352 Qz358.
Import Qz359.
Import Qz207 Qz2e7 Qz35a Qz35b Qz2db Qz1d0 Qz2dc.
Import Qz258 ProtectedGlobal Qz202 Qz35d Qz360 Qz35c.
Import Qz361 Qz362 Qz363 Qz357.
Import Qz36a Qz36b Qz1e Qz366 Qz2c6 Qz2d0 Qz96.
Import Qz36c Qz376 Qz374 Qz375 Qz2e8 Qz200 Qza1 Qza0 Qz377.
Import Qz378 Qz37a.
Local Opaque evaluate.
Import Qz33f Qz37b Qz2c4 Qz312 Qzc7 Qz33e Qz209 Qz1dd Qz15.
Import SourceSemantics.
Import Qz26 Qz1e2.
Import Qz257 Qz37d Qz256 Qz255 Qz489 Qz30f Qz483.
Import Qz782 Qz786 Qz37b Qz377 Qz33f Qz781 Qz479.
Import Qz787 Qz34e Qz341 Qz4af Qz18e Qz2ef.
Import Qz78a.
Import Qz48a Qzc0 Qz78d Qz78f Qz790 Qz785 Qz78e Qz505 Qza2 Qz78b Qz487 Qz136 Qz9c Qz9d Qz791 Qz3ba Qz4f8.
Import Qz12b Qz793 Qz794 Qz795 Qz248 Qz459 Qz8e Qz509.
Import Qz96 Qz789 Qz796.
Import asm.
Import panLang.
Import Qz79a Qz79b Qz799.
Import Parameters.
Import Qz1df.
Import Qz79c Qz79d Qz7a1 Qz1e3.
Import Qz7a2 Qz7a3.
Import Qz7a4 Qz84f Qz850 Qz852 Qz377 Qz7a6 Qz26 Qz45f.
Import SourceSemantics Parameters.
Import Qz853.
Import Qz858.
Import Qz85a Qz85b.
Import Qz85e Qz85f Qz860 Qz85c.
Import Qz864.
Import Qz865 Qz988 Qz987 Qz989 Qz994 Qz1db Qz209 Qz990 Qz993 Qz998 Qz876 Qz991.
Import Qz9f8 Qzd2e Qzd22 Qz9cc Qz863 Qz3c6.
Import Qz7ad Qzb2e Qz1d1 Qz98a Qzd2a Qz248.
Section BeforeTarget.
Variable key:mlstring.
Variables (allow:funname->bool)(mark:prog 64->bool).
Hypothesis Closed:forallb(Qz257.entry_ok key allow)(functions guestAst)=true.
Fixpoint prefix_keeps_key(p:prog 64):bool:=if mark p then true else match p with
|Dec _ _ _ q=>prefix_keeps_key q
|Seq a q=>keeps_key key allow a &&prefix_keeps_key q
|DecCall _ _ f _ q=>allow f &&prefix_keeps_key q
|_=>false end.
Lemma caller_prefix_key {F} goal (u:state 64 F)p s:
caller_path mark goal u p s ->code s=guest_table ->prefix_keeps_key p=true ->
FLOOKUP(globals u)key=FLOOKUP(globals s)key.
Proof.
intros Path;induction Path;intros C Safe;[reflexivity| | |].
- cbn[prefix_keeps_key]in Safe;rewrite H in Safe;exact(IHPath C Safe).
- cbn[prefix_keeps_key]in Safe;rewrite H in Safe;apply andb_true_iff in Safe as[A B].
assert(Cm:code mid=guest_table)by(rewrite(evaluate_code_invariant _ _ _ _ H0);exact C).
rewrite(IHPath Cm B);exact(run_keeps_key key allow Closed (a,s) C A _ _ H0).
- cbn[prefix_keeps_key]in Safe;rewrite H in Safe;apply andb_true_iff in Safe as[A B].
assert(Cm:code mid=guest_table)by(rewrite(evaluate_code_invariant _ _ _ _ H1);exact C).
rewrite(IHPath Cm B);change(FLOOKUP(globals mid)key=FLOOKUP(globals s)key).
exact(run_keeps_key key allow Closed (pc,set_locals ls(dec_clock s)) C (allowed_callee key allow Closed _ _ _ _ _ _ C H0 A) _ _ H1).
Qed.
End BeforeTarget.
Definition predecode_names:=Eval vm_compute in grow_preparation 14 [strlit "ws_account_leaf";strlit "alloc"].
Definition predecode_member f:=existsb(fun g=>bool_decide(f=g))predecode_names.
Definition ws_optional:=function_body guestFn_ws_get_account_optional.
Example predecode_key_checks:
forallb(Qz257.entry_ok(strlit "scratch_ptr")predecode_member)(functions guestAst)=true /\
prefix_keeps_key(strlit "scratch_ptr")predecode_member decode_seq_mark ws_optional=true.
Proof. vm_compute;split;reflexivity. Qed.
Definition below_wrapper f:=ws_member f &&negb(bool_decide(f=strlit "ws_get_account_optional")).
Example decoder_spine_checks:
forallb(excluded_entry decode_seq_mark below_wrapper)(functions guestAst)=true /\
checked_spine decode_seq_mark below_wrapper ws_optional=true.
Proof. vm_compute;split;reflexivity. Qed.
Lemma witness_decoder_scratch_pointer {F}(s u:state 64 F):
code s=guest_table ->reached after_block_read s decode_call u ->
FLOOKUP(globals u)(strlit "scratch_ptr")=FLOOKUP(globals s)(strlit "scratch_ptr").
Proof.
intros C At.
destruct(witness_sole_parent decode_site decode_seq s u decode_call (proj1 decode_sources) eq_refl eq_refl eq_refl C At eq_refl)as(m & Visit & Ed).
destruct(seq_child_cases _ _ _ _ _ Ed)as[[_ ->]|[Bad _]];[|discriminate Bad].
destruct(reach_first _ _ _ _ Visit)as[(Bad & _)|(q & v & Edge & Tail)];[discriminate Bad|].
change(child_run(DecCall(strlit "a")One(strlit "ws_get_account_optional")[Var Local(strlit "addr")](panLang.Return(Var Local(strlit "a"))))s q v)in Edge.
inversion Edge;subst.
- match goal with E:Qz1d0.entry_call _ _ _ _ _ _ |- _=>destruct E as(vs & Args & Look & _)end.
assert(Fn:FLOOKUP guest_table(strlit "ws_get_account_optional")=Some([(strlit "addr",One)],(ws_optional,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite C,Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- _ _|discriminate Look].
exact(caller_prefix_key _ _ _ (proj1 predecode_key_checks) _ _ _ _ (spine_caller_path _ _ (proj1 decoder_spine_checks) _ (proj2 decoder_spine_checks) (set_locals ls(dec_clock s)) m decode_seq C Tail eq_refl) C (proj2 predecode_key_checks)).
- destruct(reach_first _ _ _ _ Tail)as[(Bad & _)|(q & z & Bad & _)];[discriminate Bad|inversion Bad].
Qed.
End Qz13ce.

Module Qz13cf.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import extra.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Parameters.
Import Qz862 Qz9cc Qz85d Qz248 Qz3c6 Qz483 Qz11 Qz422 Qz424 Qz1e Qzb0 Qz79a Qz1dd Qz30f Qz1d0 Qz4a1 Qzf Qz15 Qz647 Qz45e Qz1e3.

Open Scope N_scope.

Example only_witness_hash:excludes_site other_dispatch_hash dispatch_member after_block_read=true.
Proof. vm_compute;reflexivity. Qed.
Lemma witness_hash_site {F}(en s:state 64 F)p args:code en=guest_table ->reached after_block_read en p s ->
calls_here p(strlit "keccak256")args -> hash_site p=true.
Proof.
intros C At Here;pose proof(excluded_reach _ _ (proj1 only_dispatch_hash) _ _ _ _ C only_witness_hash At) as Good.
destruct p;cbn[calls_here] in Here;try contradiction;destruct Here as[-> _];lazymatch type of Good with other_dispatch_hash ?p=false=>change(negb(hash_site p)=false) in Good end;
exact(proj1(Bool.negb_false_iff _) Good).
Qed.

Example hash_avoids_evm_error:evm_safe_callee 6(strlit "keccak256")=true.
Proof. vm_compute;reflexivity. Qed.

Theorem witness_hash_invocation_frame {F}(start en s t:state 64 F)p args b ls rt r:
mapped start ->base_addr start=n2w sourceBase ->reached Qz15.entry_call start after_block_read en ->
reached after_block_read en p s ->calls_here p(strlit "keccak256")args ->Qz1d0.entry_call s(strlit "keccak256")args b ls rt ->
evaluate(b,set_locals ls(dec_clock s))=(r,t) ->finish_or_error r ->
forall frame,(forall a,cells frame a ->scratchStart<=w2n a) ->holds frame(memory s) ->holds frame(memory t).
Proof.
intros M Base Root At Here Enter Run Flow frame High Own.
pose proof(reached_trans _ _ _ _ _ _ Root At)as All.
pose proof(path_code _ _ (proj1 M) _ _ All)as C.
pose proof(witness_hash_site en s p args (path_code _ _ (proj1 M) _ _ Root) At Here)as Mark.
pose proof(marked_left_source _ _ _ _ _ _ (proj1 hash_sources) eq_refl (proj1 M) All Mark)as ->.
destruct Here as(_ & <-);destruct Enter as(vs & A & L & Tick);rewrite C in L.
destruct r as[[| | | |v|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr") in Flow;subst tag;exfalso;exact(evm_safe_callee_sound 6 _ hash_avoids_evm_error _ _ _ _ L (set_locals ls(dec_clock s)) t ex C Run). }
destruct(account_hash_destination start s M Base All)as(out & Out & Fit).
destruct(source_account_hash_workspace start s account_hash M Base eq_refl All)as(St & Pad & As & Ap & Sroom & Proom).
assert(Top:w2n sponge_frontier<=scratchStart) by(change(2701132496<=2952790016);lia).
assert(Limit:scratchStart<dimword 64) by(change(2952790016<18446744073709551616);lia).
change(extra.OPT_MMAP(eval s)account_hash_args=Some vs)in A;cbn[account_hash_args extra.OPT_MMAP eval]in A;
rewrite Out in A;destruct(FLOOKUP(locals s)(strlit "addr"))as[x|]in A;[injection A as <-|discriminate A].
assert(Fn:FLOOKUP guest_table(strlit "keccak256")=Some([(strlit "p",One);(strlit "n",One);(strlit "out",One)],(hash_body,One))) by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Run with evaluate(_,?entry)=_=>refine(word_keccak256_preserves_frame entry t sponge_state_address sponge_pad_address out 20 v C St Pad _ _ ltac:(change(20<18446744073709551616);lia) As Ap ltac:(lia) ltac:(lia) ltac:(lia) Run frame _ Own)end.
all:try exact Own;try reflexivity.
all:unfold hash_permissions,disjoint_cells,overlaps_bytes;repeat split;intros a Cell Over;specialize(High _ Cell);lia.
Qed.
End Qz13cf.

Module Qz13d0.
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
Import Qz98a Qz9cc Qz257 Qz990 Qz85d Qz45f Qz26 Qz3c6 Qz998 Qz993 Qz1e Qz864 Qz9f8 Qz7ca Qz13ce Qz1dd Qz7d9 Qz30f Qz1d0 Qz1e3 Qzf Qz1a0 Qz483 Qz991 Qz15 Qz1e2 Qzd22 Qzd2c Qz13cf Qz9b Qzd2e.

Open Scope N_scope.
Local Opaque guestAst guest_table evaluate.

Theorem reached_witness_high_cell input ctxt s0 k st last rv nib addr base sp lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz15.entry_call start after_block_read st ->
scratchStart<=w2n addr ->heap_ptr_at st base ->w2n base<=w2n heap_limit ->
FLOOKUP(globals st)(strlit "scratch_ptr")=Some(ValWord sp) ->w2n sp<=w2n addr ->
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->lower<=clock last ->FLOOKUP(globals st)nibble_key=Some(ValWord nib) ->w2n nib+64<=w2n addr ->
evaluate(after_block_read,st)=(Some(panSem.Return rv),last) ->memory last addr=memory st addr.
Proof.
intros D start Root Floor Hp Fit Sp Cap U Saved Cut Nib Below Run.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions (set_structs ctxt(sourceInitialState input)) guestAst s0 D)|exact(declaration_domain guestAst (set_structs ctxt(sourceInitialState input)) s0 D)]).
pose proof(declaration_base _ _ _ D)as Base.
pose proof(path_code _ _ (proj1 M) _ _ Root)as C.
apply(witness_word_kept st last addr rv C);[|exact Run];split.
- intros site f xs Sem Here;unfold witness_writer in Sem;apply Bool.orb_true_iff in Sem as[H|H];apply bool_decide_spec in H;subst f;intros u b ls rt r t At Prior Enter E Flow;pose proof At as Visit.
+ refine(witness_hash_invocation_frame start st u t site xs b ls rt r M Base Root Visit Here Enter E Flow (word_points_to addr (memory st addr)) _ Prior);intros a Eq;change(a=addr)in Eq;subst;exact Floor.
+ pose proof(reached_trans _ _ _ _ _ _ Root Visit)as All;assert(Lane:=initialized_lane_room start u site xs _ ls rt M Base All Here Enter).
assert(Mark:decode_site site=true)by(destruct site;cbn[calls_here]in Here;try contradiction;destruct Here as[-> _];reflexivity).
pose proof(marked_left_source _ _ _ _ _ _ (proj1 decode_sources) eq_refl (proj1 M) All Mark)as ->.
pose proof(reached_exit_clock _ _ _ _ At)as Time;rewrite Run in Time;cbn[snd]in Time.
destruct(witness_decoder_arenas start st u base lower M Base U Saved Root Hp Fit At ltac:(lia))as(hp & fp & sc & Ptr & Ord & _).
assert(Arenas:decoder_entry_room(set_locals ls(dec_clock u))addr).
{ exists hp,fp,sc;split;[exact Ptr|split;[exact Ord|]].
destruct(proj2 Ptr)as(_ & S);rewrite(witness_decoder_scratch_pointer st u C At),Sp in S;injection S as <-;exact Cap. }
assert(Fields:decoder_record_sites(set_locals ls(dec_clock u))).
{ split;[|exact Lane];intros i e field_state val In Seen Read.
assert(Cs:code u=guest_table) by exact(path_code _ _ (proj1 M) _ _ All).
pose proof Enter as(vs & Args & Look & Tick);pose proof(mapped_body _ _ _ _ _ _ _ _ _ Cs decoder_code Look)as Eq;subst b.
exact(initialized_decoder_field_width start u field_state decode_call xs _ ls rt i e val (proj1 M)
(installed_root_constants input ctxt s0 k D) All Here Enter Seen Read). }
unfold tracked_word in *;rewrite(decoder_entry_frame start u t decode_call xs b ls rt r addr M Base All Here Enter Floor Arenas Fields E Flow);exact Prior.
- intros site u f xs b ls rt At Here Fixed Enter;apply bool_decide_spec in Fixed;subst f.
pose proof(proj2(reached_keeps_key nibble_key ws_member (proj1 witness_nibble_key) _ _ _ _ C (proj2 witness_nibble_key) At))as G.
apply(witness_nibble_frame st u site xs b ls rt nib addr C At Here Enter);[rewrite G;exact Nib|exact Below].
Qed.
End Qz13d0.

Module Qz13d1.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import SourceSemantics Parameters.
Import Qz468 Qz9cc Qzd Qz788 Qz309 Qz248 Qz469 Qz306 Qz463 Qz459 Qz46c Qz462 Qz1e Qz957 Qzb0 Qz464 Qz375 Qz1dd Qz1d0 Qzf Qzefe Qz1192 Qz15 Qz45c Qz9b.

Open Scope N_scope.

Local Definition observe_account_witness(p:prog 64):bool:=
match p with DecCall k One f [Var Local addr] (panLang.Return(Var Local x)) =>
bool_decide(k=strlit "a")&&bool_decide(f=strlit "ws_get_account_optional")&&
bool_decide(addr=strlit "addr")&&bool_decide(x=strlit "a")
| _=>false end.

Local Example witness_observer_checked:
forallb(excluded_entry observe_account_witness arena_family)(functions guestAst)=true /\
forallb(excluded_entry observe_account_witness Qz463.writer_family)(functions guestAst)=true /\
forallb(excluded_entry observe_account_witness init_only)(functions guestAst)=true /\
excludes_site observe_account_witness init_only first_initializer=true /\
observe_account_witness after_block_read=true.
Proof. vm_compute;repeat split;reflexivity. Qed.

Local Example prologue_scratch_checker:
excludes_site sp_unsafe neutral prologue=true /\
check_live false prologue=true /\directly_safe prologue.
Proof. vm_compute;repeat split;reflexivity. Qed.

Local Opaque guest_table.

Theorem prologue_witness_scratch_cap {F}(en st:state 64 F) cap:
code en=guest_table ->scratch_order cap(globals en) ->
reached prologue en after_block_read st ->scratch_order cap(globals st).
Proof.
intros Code Order Visit.
destruct witness_observer_checked as(Closed & _ & _ & _ & Mark).
destruct prologue_scratch_checker as(Stable & Live & Safe).
exact(cap_reached_observer_order prologue en st cap after_block_read observe_account_witness
Closed Code Stable Live Safe Order Visit Mark).
Qed.

Theorem reached_account_witness_heap {F}(start st:state 64 F):
mapped start ->base_addr start=n2w sourceBase ->
reached Qz15.entry_call start after_block_read st ->heap_in_range st.
Proof.
intros Map Base Visit;destruct witness_observer_checked as(_ & Writers & Init & First & Mark).
exact(source_heap_region start st observe_account_witness after_block_read Map Base Writers Init
eq_refl eq_refl First Mark Visit).
Qed.
End Qz13d1.

Module Qz13d2.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz468 Qz9cc Qzd Qz788 Qz309 Qz248 Qz469 Qz306 Qz463 Qz459 Qz46c Qz462 Qz1e Qz957 Qzb0 Qz464 Qz375 Qz1dd Qz1d0 Qzf Qzefe Qz1192 Qz15 Qz45c Qz9b.

Open Scope N_scope.

Local Definition observe_account_witness(p:prog 64):bool:=
match p with DecCall k One f [Var Local addr] (panLang.Return(Var Local x)) =>
bool_decide(k=strlit "a")&&bool_decide(f=strlit "ws_get_account_optional")&&
bool_decide(addr=strlit "addr")&&bool_decide(x=strlit "a")
| _=>false end.

Local Example witness_observer_checked:
forallb(excluded_entry observe_account_witness arena_family)(functions guestAst)=true /\
forallb(excluded_entry observe_account_witness Qz463.writer_family)(functions guestAst)=true /\
forallb(excluded_entry observe_account_witness init_only)(functions guestAst)=true /\
excludes_site observe_account_witness init_only first_initializer=true /\
observe_account_witness after_block_read=true.
Proof. vm_compute;repeat split;reflexivity. Qed.

Import Qz9fa Qz257 Qz13cd Qz13d0 Qz13d1 Qz7ca Qz7ad Qzd81 Qz26 Qz45f Qz465 Qz15 Qz306 Qz45e Qzf Qz1e3.
End Qz13d2.

Module Qz13d3.
Import Qz87e.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz15 Qz7ca Qz95f Qz777 Qz111c Qz950 Qz87a Qz1d0 Qz1dd Qz1e3 Qzaf Qz26 Qz45f Qz207 Qz206 Qz2df Qzf58 Qz2dc Qzf5c Qz33d Qzf61 Qz475 Qz47d Qzf62 Qzf54 Qzf4f Qz350 Qz50f Qz7ad Qz339 Qz476 Qz479 Qza0 Qz1e Qz2ef Qzf Qzd Qz351 Qz37d Qz33b Qz2c4 Qz30c Qz473 Qz12c Qzb Qzc4 Qzd9f Qz70 Qza1 Qz257 Qz380.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import alignment.
Import Qz878 Qz25e Qz136 Qz769 Qz96 Qz2d0 Qz9b Qz13c2 Qz13d2 Qz7d9 Qz377 Qz13c8 Qzede Qz95c Qz312 Qz33b Qz950 Qz13c7 Qzda1.
(* The guard only asks about an allocated frame while run_frames is about to execute its body. *)
Definition saved_words_check (sp fp:word 64):=(w2n sp<=?scratchEnd)&&aligned 3 sp&&frame_order_check sp fp.
Definition executing_record {F}(s:state 64 F):=exists ev rec,
active_child s ev /\FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) /\
frame_record ev /\scratchStart<=w2n rec /\w2n rec+104<=w2n ev /\
(gas_cell s rec 16=Word(n2w 0) \/saved_words_check(load_table(memory s)rec 48)(load_table(memory s)rec 56)=true).
Definition executing_frame_records {F}(start:state 64 F):=forall lower,
unpaired_releases_from Qz15.entry_call start(lower+1) ->saved_pair_words Qz15.entry_call start(lower+1) ->
forall head pre,reached Qz15.entry_call start driver head ->Qzf58.driver_prefix head pre ->
enters_loop frame_guard pre=true ->lower+1<=clock pre ->executing_record pre.
Lemma saved_words_valid sp fp:saved_words_check sp fp=true ->
w2n sp<=scratchEnd /\aligned 3 sp /\safe_frame_mark sp fp.
Proof. unfold saved_words_check;rewrite !andb_true_iff,N.leb_le,frame_order_exact;tauto. Qed.
End Qz13d3.

Module Qz13d4.
Import Qz12c.
Import Base Classical.
Import panLang.
Import panSem panProps.
Import ffi.
Import Ast.
Import finite_map.
Import string.
Import mlstring.
Import words.
Import SourceSemantics Parameters.
Import Qz15 Qzede Qz95c Qz7ca Qz257 Qz37d Qz312 Qz2df Qz1d0 Qz1dd Qzd Qzf Qz26 Qz377 Qz45f Qz1e Qz136 Qz33e Qz2c4 Qzd9f Qz1e3 Qza0 Qz207 Qz206.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import Qz13d3 Qz111c Qz782 Qz70 Qzf58 Qz6de.
Theorem driver_record_geometry input ctxt s0 k lower head ev rec:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz15.entry_call start(lower+1) ->saved_pair_words Qz15.entry_call start(lower+1) ->
reached Qz15.entry_call start driver_body head ->lower<=clock head+1 ->
active_child head ev ->FLOOKUP(globals head)(strlit "cur_cont")=Some(ValWord rec) ->
frame_record ev /\scratchStart<=w2n rec /\w2n rec+104<=w2n ev.
Proof.
intros D start U P At Time Ev Cur.
assert(C:code start=guest_table)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct(timed_driver_startup_cutoff _ _ C At)as(x & y & Cl & _ & Xt & Call & End).
assert(Cx:=path_code _ _ C _ _ Xt).
assert(Eq:globals head=globals y)by exact(f_equal snd End).
unfold active_child in Ev;rewrite Eq in Ev,Cur.
rewrite(run_keeps_key _ _ (proj1 active_writer_table)(Qz312.start_call,x) Cx eq_refl _ _ Call)in Ev.
rewrite(run_keeps_key _ _ (proj2 active_writer_table)(Qz312.start_call,x) Cx eq_refl _ _ Call)in Cur.
destruct(initialized_launch_record input ctxt s0 k lower x ev D U P Xt ltac:(lia) Ev)as(r & Fr & Ptr & Low & Gap).
change(FLOOKUP(globals x)(strlit "cur_cont")=Some(ValWord rec))in Cur;rewrite Cur in Ptr;injection Ptr as <-;auto.
Qed.

Lemma executing_record_globals_memory {F}(s t:state 64 F):
memory t=memory s ->globals t=globals s ->executing_record s ->executing_record t.
Proof.
intros M G(ev & rec & E & R & Fr & Lo & Gap & Valid);exists ev,rec;unfold active_child,gas_cell in *;now rewrite M,G.
Qed.

Theorem executing_record_seed input ctxt s0 k lower head:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz15.entry_call start(lower+1) ->saved_pair_words Qz15.entry_call start(lower+1) ->
reached Qz15.entry_call start driver head ->lower<=clock head+1 ->root_structure head ->executing_record(initial_frames head).
Proof.
intros D start U P At Time(ev & rec & Ev & Cur & Tag).
destruct(driver_record_geometry input ctxt s0 k lower head ev rec D U P At Time Ev Cur)as(Fr & Lo & Gap).
apply(executing_record_globals_memory head _ eq_refl eq_refl).
exists ev,rec;exact(conj Ev(conj Cur(conj Fr(conj Lo(conj Gap(or_introl Tag)))))).
Qed.

Definition executing_record_steps {F}(start:state 64 F) lower:=forall head x y,
reached Qz15.entry_call start driver head ->Qzf58.driver_prefix head x ->
enters_loop frame_guard x=true ->evaluate(frame_iteration,dec_clock x)=(None,y) ->enters_loop frame_guard y=true ->
lower<=clock y ->executing_record x ->executing_record y.

Theorem seeded_executing_records input ctxt s0 k:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
timed_driver_meter start ->
(forall lower,unpaired_releases_from Qz15.entry_call start(lower+1) ->saved_pair_words Qz15.entry_call start(lower+1) ->
executing_record_steps start(lower+1)) ->executing_frame_records start.
Proof.
intros D start Roots Next lower U P head pre At Prefix;induction Prefix as[|x y Past IH On Step];intros Active Time.
- assert(T:lower+1<=clock head+1)by(change(lower+1<=clock head)in Time;lia).
destruct(Roots (lower+1) U P head T At)as(n & Credit).
exact(executing_record_seed input ctxt s0 k lower head D U P At ltac:(lia)(singleton_meter_structure head n Credit)).
- apply(Next lower U P head x y At Past On Step Active Time).
apply IH;[exact On|];pose proof(evaluate_clock _ _ _ _ Step)as T;change(clock y<=clock x-1)in T;lia.
Qed.
End Qz13d4.

Module Qz13d5.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz15 Qzf Qz1d0 Qza0 Qz206 Qz200 Qz207 Qz70 Qz2c4 Qzf58 Qz2df Qzf5b Qz351 Qz350 Qz7ad.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Definition dispatch_edges:=[declaration_tail;seq_first;conditional_no;conditional_no;declaration_tail;conditional_no;declaration_tail].
Example dispatch_iteration_route:unique_route dispatch_edges (invokes_name(strlit "op_dispatch")) frame_iteration frame_dispatch_call.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma first_frame_edge {F} p q (s u:state 64 F):
p<>q ->child_run(Seq p q)s p u ->state_frame u=state_frame s.
Proof. intros Ne Run;destruct(seq_child_cases _ _ _ _ _ Run)as[(_ & ->)|[Bad _]];[reflexivity|contradiction]. Qed.
Lemma decl_frame_edge {F}k sh e p(s u:state 64 F):
child_run(Dec k sh e p)s p u ->state_frame u=state_frame s.
Proof. intro H;inversion H;reflexivity. Qed.
Lemma if_frame_edge {F}g p q t(s u:state 64 F):
child_run(If g p q)s t u ->state_frame u=state_frame s.
Proof. intro H;inversion H;reflexivity. Qed.
Lemma dispatch_route_frame {F}(s t:state 64 F):
follows_route dispatch_edges frame_iteration s frame_dispatch_call t ->state_frame t=state_frame s.
Proof.
intros R.
repeat lazymatch type of R with
| _ => first[
lazymatch type of R with follows_route _ _ ?src _ _ => let q:=fresh "q" in let u:=fresh "u" in let Child:=fresh "Child" in let Edge:=fresh "Edge" in let E:=fresh "E" in
destruct R as(q & u & Child & Edge & R);injection Child as <-;
assert(E:state_frame u=state_frame src)by(first[eapply first_frame_edge;[|exact Edge];discriminate|eapply decl_frame_edge;exact Edge|eapply if_frame_edge;exact Edge])
end |fail 1]
end.
destruct R as(_ & ->);congruence.
Qed.
End Qz13d5.

Module Qz13d6.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz15 Qzd Qzf Qz1e Qz136 Qz96 Qz2d0 Qz12c Qz9f5 Qz9f4 Qz9f6 Qzd9f Qz312 Qz2c4 Qz1d0 Qz1dd Qz1e3 Qz9e8 Qz207 Qz206 Qz2df Qz6f Qzeb Qz70 Qz4f8 Qz36b Qzda1 Qz964 Qza0 Qz2c1 Qzc7 Qz1e2 Qzb.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qzd80.
Import Qzf15 Qz200 Qzef2 Qzeeb Qz136 Qz96 Qz2ef Qz482 Qz203 Qz206 Qz47f Qz8a Qzf16 Qza1 Qzfa Qzeec.
Import Parameters.
Import Qzf4d Qzf4f Qzf33 Qzf38 Qzf4b Qzf56 Qzf54 Qzf40 Qzf0e Qzd81.
Import Qzf57.
Import Qzf58 Qz11c0 Qz11be Qzef1 Qzc4.
Import Qz11c1 Qz11c3.
Import Qz11c5 Qz9b.
Import Qz11c6.
Import Qz7cd Qz7ca Qza14 Qzaf.
Lemma buffer_prefix_reached {F}(s x:state 64 F):driver_prefix s x ->reached driver s frame_loop x.
Proof.
intro P;induction P as[|u v Past Inside On Iter];[apply reaches_frame_loop|].
destruct(frame_loop_enter u On)as(w & Guard & NZ & Cl);eapply reached_child;[exact Inside|exact(while_next_run _ _ _ w None v Guard NZ Cl Iter (or_introl eq_refl))].
Qed.
End Qz13d6.

Module Qz13d7.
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
Import Qze74 Qzee7 Qz2e8 Qz2d0 Qz361 Qz6f Qzeb.
Import Qzc4 Qz1e8 Qz4d6 Qzee8 Qz4d0 Qz12c.
Import Qzee9 Qzeeb Qze14 Qz1e2 Qz489 Qz30f Qze0d Qze13 Qz483 Qz2ef Qz160 Qz133 Qz1dd.
Import Qzeec Qz4fb Qz4f9 Qz18e Qz4c7 Qzaf Qz2ce Qz96.
Import Qza1 Qz4d4 Qz4ce Qz4c9 Qzeee Qzeef Qz4cf Qz4cd Qz4cc Qz9c Qz9d Qz36b Qz190.
Import Qzef0 Qz122e Qzf0c.
Import Qz122f Qzef3 Qzf36 Qzf35 Qzf76.
Lemma suspended_location (parent child rec addr:word 64):frame_record parent ->w2n rec+104<=w2n child ->w2n child+280<=w2n parent ->
cells(suspended_output parent rec)addr ->w2n parent<=w2n addr \/w2n rec<=w2n addr<w2n rec+104.
Proof.
intros (_ & Roof & _) Gap Above [(i & [<-|[<-|[]]] & ->)|(i & [<-|[<-|[<-|[]]]] & ->)];
change(w2n parent+280<=2965299200)in Roof;rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
Theorem suspended_stack_push {F}(s t:state 64 F)child rec parent r:
mapped s ->frame_record child ->frame_record parent ->active_child s child ->placed_stack s child ->
w2n rec+104<=w2n child ->w2n child+280<=w2n parent ->bank_excludes_record s child rec ->
holds(suspended_output parent rec)(memory s) ->
(forall v,FLOOKUP(locals s)(strlit "v")=Some v ->N.of_nat(List.length(flatten v))<=4) ->
evaluate(function_body guestFn_stack_push,s)=(r,t) ->finish_or_error r ->
bank_excludes_record t child rec /\holds(suspended_output parent rec)(memory t).
Proof.
intros M Fc Fp Ev (base & sp & cap & fp & top & B & S & C & Size & Limit & Low & Gap & Hi & Lo & Floor & Ordered & Top)
Rec Parent (base' & cap' & top' & B' & C' & Hi' & Below & Apart) Packet Width Run Flow.
rewrite B in B';injection B' as <-;rewrite C in C';injection C' as <-;rewrite Hi in Hi';injection Hi' as <-.
assert(Loc:forall addr,cells(suspended_output parent rec)addr ->w2n parent<=w2n addr \/w2n rec<=w2n addr<w2n rec+104)by(intros addr;exact(suspended_location parent child rec addr Fp Rec Parent)).
assert(SeparatedRanges:forall addr,cells(suspended_output parent rec)addr ->away_stack_fields child addr).
{ intros addr In i I Eq;pose proof(Loc addr In)as Range;apply(f_equal w2n)in Eq;rewrite frame_slot_offset in Eq.
- destruct I as[<-|[<-|[<-|[]]]];lia.
- pose proof(proj1(proj2 Fc))as Roof;change(w2n child+280<=2965299200)in Roof;change(dimword 64)with 18446744073709551616;destruct I as[<-|[<-|[<-|[]]]];lia. }
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction Flow.
- destruct(N.lt_ge_cases(w2n sp)(w2n cap))as[Room|Full].
+ destruct(room_push_bank_fields s t child base sp cap fp top rv M Fc Ev B S C Room (proj2 Limit) Low Gap Hi Lo Floor Ordered Top Width Run)as(Gl & Bt & Ct).
split;[exists base,cap,top;rewrite Gl;auto 8|apply(holds_local _ (memory s)(memory t));[|exact Packet]].
intros addr In;apply(returning_stack_push_frame s t child base cap sp rv M Fc Ev B S C Room (proj2 Limit) ltac:(pose proof(w2n_lt child);lia)Width Run).
* specialize(Loc addr In);unfold outside_interval;lia.
* exact(SeparatedRanges addr In 16 ltac:(cbn;auto)).
+ destruct(N.lt_ge_cases(w2n cap)1024)as[Grow|Max].
* destruct(grown_push_above_and_fields s t child sp cap fp top rv M Fc Ev S C Hi Lo Floor Ordered ltac:(lia) ltac:(lia)Width Run)as(Keep & New).
destruct(New Top)as(ns & Bn & Height & Cn & NewLow & Span & Fpn & Topn & NewOrder).
assert(Sz:w2n(n2w(increase_capacity cap):word 64)=increase_capacity cap)by(rewrite w2n_n2w,N.mod_small;[reflexivity|unfold increase_capacity;change(dimword 64)with 18446744073709551616;lia]).
split;[exists ns,(n2w(increase_capacity cap)),ns;split;[exact Bn|split;[exact Cn|split;[exact Topn|rewrite Sz;split;[lia|left;lia]]]]|].
apply(holds_local _ (memory s)(memory t));[|exact Packet];intros addr In;apply Keep;[specialize(Loc addr In);lia|exact(SeparatedRanges addr In)].
* destruct(full_stack_exit s t child sp cap _ M Fc Ev S C Max Full Run)as([Bad|Bad] & _);discriminate Bad.
- change(tag=strlit "EvmErr")in Flow;subst tag;destruct(caught_stack_push s t child sp cap ex M Fc Ev S C Size (proj2 Limit) Run)as(_ & _ & Eq).
split;[apply(bank_exclusion_data s t child rec Eq);exists base,cap,top;auto 8|now rewrite(f_equal fst Eq:memory t=memory s)].
Qed.
End Qz13d7.

Module Qz13d8.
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
Import Qze74 Qzee7 Qz2e8 Qz2d0 Qz361 Qz6f Qzeb.
Import Qzc4 Qz1e8 Qz4d6 Qzee8 Qz4d0 Qz12c.
Import Qzee9 Qzeeb Qze14 Qz1e2 Qz489 Qze0d Qze13 Qz483 Qz2ef Qz160 Qz133 Qz1dd.
Import Qzeec Qz4fb Qz4f9 Qz18e Qz4c7 Qzaf Qz2ce Qz96.
Import Qza1 Qz4d4 Qz4ce Qz4c9 Qzeee Qzeef Qz4cf Qz4cd Qz4cc Qz9c Qz9d Qz36b Qz190.
Import Qzef0 Qz122e Qzf0c.
Import Qz122f Qzef3 Qzf36 Qzf35 Qzf76.
Import Qz13d7 Qzef4 Qze04 Qz30f Qzb4.
Lemma suspended_scalar_writes {F}(s t:state 64 F)child parent rec offsets:
frame_record child ->frame_record parent ->w2n rec+104<=w2n child ->w2n child+280<=w2n parent ->
(forall i,List.In i offsets ->i<280 /\i<>8 /\i<>232) ->
FLOOKUP(globals t)(strlit "scratch_ptr")=FLOOKUP(globals s)(strlit "scratch_ptr") ->
(forall addr,(forall i,List.In i offsets ->addr<>(child+n2w i)%w) ->memory t addr=memory s addr) ->
bank_excludes_record s child rec ->holds(suspended_output parent rec)(memory s) ->
bank_excludes_record t child rec /\holds(suspended_output parent rec)(memory t).
Proof.
intros Fc Fp Gap Above Fields Keys Keep (base & cap & top & Base & Cap & Top & Order) Packet.
assert(Header:forall j,List.In j [8;232] ->gas_cell t child j=gas_cell s child j).
{ intros j J;unfold gas_cell;apply Keep;intros i I Eq;destruct(Fields i I)as(B & I8 & I232).
apply offset_equal in Eq;destruct J as[<-|[<-|[]]];change(dimword 64)with 18446744073709551616 in *;lia. }
split;[exists base,cap,top;rewrite !Header by(cbn;auto);now rewrite Keys|].
apply(holds_local _ (memory s)(memory t));[|exact Packet];intros addr Own;apply Keep;intros i I Eq.
pose proof(suspended_location parent child rec addr Fp Gap Above Own)as Loc;pose proof(proj1(Fields i I))as Small;pose proof(proj1(proj2 Fc))as Roof;change(w2n child+280<=2965299200)in Roof.
apply(f_equal w2n)in Eq;rewrite frame_slot_offset in Eq by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
Lemma suspended_slot_helper {F}(s t:state 64 F)f args p ls rt child rec parent r:
member_name mark_slot_helpers f=true ->mapped s ->active_child s child ->frame_record child ->frame_record parent ->
w2n rec+104<=w2n child ->w2n child+280<=w2n parent ->
Qz1d0.entry_call s f args p ls rt ->evaluate(p,set_locals ls(dec_clock s))=(r,t) ->
bank_excludes_record s child rec ->holds(suspended_output parent rec)(memory s) ->
bank_excludes_record t child rec /\holds(suspended_output parent rec)(memory t).
Proof.
intros Name M Ev Fc Fp Gap Above Enter Run;apply(suspended_scalar_writes s t child parent rec mark_safe_slots Fc Fp Gap Above).
- intros i [<-|[<-|[<-|[<-|[]]]]];lia.
- destruct Enter as(vs & _ & L & _);rewrite(proj1 M)in L.
pose proof((proj1(forallb_forall _ _))placed_slot_keys (strlit "scratch_ptr") (or_introl eq_refl))as K.
exact(preserves_key_sound _ 5 f ((proj1(forallb_forall _ _))K f (member_name_in _ _ Name)) vs p ls rt L (set_locals ls(dec_clock s)) t r (proj1 M) Run).
- destruct mark_slot_programs as(Calls & Globals);pose proof Enter as(vs & _ & L & _);rewrite(proj1 M)in L.
pose proof(slot_calls_checked _ _ Calls f vs p ls rt Name L)as Check.
intros addr Away;set(en:=set_locals ls(dec_clock s))in *.
pose proof(frame_slots_separate p en child _ _ addr (proj1 M) Ev(slot_globals_checked _ _ Globals)(slot_calls_checked _ _ Calls)Check Away)as Foot.
exact(run_memory_cell p en addr (proj1 M) Foot (_,_) (reached_root _ _) (Qz256.checked_callee _ _ _ _ _ _ (proj1 M)Enter) r t Run).
Qed.
Lemma suspended_pop {F}(s t:state 64 F)child rec parent r:
mapped s ->active_child s child ->frame_record child ->frame_record parent ->w2n rec+104<=w2n child ->w2n child+280<=w2n parent ->
evaluate(function_body guestFn_stack_pop,s)=(r,t) ->finish_or_error r ->
bank_excludes_record s child rec ->holds(suspended_output parent rec)(memory s) ->
bank_excludes_record t child rec /\holds(suspended_output parent rec)(memory t).
Proof.
intros M Ev Fc Fp Gap Above Run Flow Bank Packet;destruct r as[[| | | |rv|tag ex|evt]|];try contradiction Flow.
- destruct(active_frame_read s child 16 M Fc Ev ltac:(lia) eq_refl)as(sp & Read).
destruct(stack_pop_frame s t child sp rv Ev Read Run)as(G & H & W).
apply(suspended_scalar_writes s t child parent rec [16] Fc Fp Gap Above);[intros i[<-|[]];lia|now rewrite G|intros a Away;apply W;apply Away;cbn;auto|exact Bank|exact Packet].
- pose proof(pop_exception_memory s t tag ex (proj1 M)Run)as Eq.
split;[exact(bank_exclusion_data s t child rec Eq Bank)|now rewrite(f_equal fst Eq:memory t=memory s)].
Qed.
End Qz13d8.

Module Qz13d9.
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
Import Qzf33 Qzf34 Qzf37 Qzf0e.
Import Qzf76 Qzf38.
Import Qz122e Qz122f Qz13d7 Qz13d8.
Lemma suspended_phrase_flow {F}stmt(s t:state 64 F)ev rec parent fuel r:
checked_effects(effect_function stack_effect fuel)stmt=true ->mapped s ->frame_record ev ->frame_record parent ->w2n rec+104<=w2n ev ->w2n ev+280<=w2n parent ->startup_stack s ev rec ->bank_excludes_record s ev rec ->holds(suspended_output parent rec)(memory s) ->
evaluate(stmt,s)=(r,t) ->launch_flow r ->startup_stack t ev rec /\bank_excludes_record t ev rec /\holds(suspended_output parent rec)(memory t).
Proof.
intros Static M Fr Fp Gap Above Live Bank Packet Run Flow;set(P:=fun x:state 64 F=>startup_stack x ev rec /\bank_excludes_record x ev rec /\holds(suspended_output parent rec)(memory x)).
assert(Transport:forall x y,memory_globals y=memory_globals x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y).
{ intros x y E D B(S & Bankx & Px);split;[exact(startup_stack_data x y ev rec E S)|split;[exact(bank_exclusion_data x y ev rec E Bankx)|now rewrite(f_equal fst E:memory y=memory x)]]. }
assert(Init:P s)by(exact(conj Live(conj Bank Packet))).
refine(checked_effects_sound stmt s P Transport _ (checked_function_invocation stmt s P Transport stack_effect _ M fuel) M stmt Static s r t (reached_root _ _) Init Run Flow).
intros site f args Check Here x p ls rt o z Visit ((Ex & Cur & Empty & St) & Bx & Px) Enter Body Good;pose proof(path_mapped _ _ _ _ M Visit)as Mx.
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
- exact(suspended_slot_helper x z f args p ls rt ev rec parent o Slot Mx Ex Fr Fp Gap Above Enter Body Bx Px).
- apply bool_decide_spec in Pop;subst f;assert(D:FLOOKUP guest_table(strlit "stack_pop")=Some([],(function_body guestFn_stack_pop,Comb[One;One;One;One])))by(vm_compute;reflexivity).
pose proof Enter as(vv & _ & Look & _);pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 Mx) D Look)as ->;exact(suspended_pop (set_locals ls(dec_clock x))z ev rec parent o Mx Ex Fr Fp Gap Above Body Good Bx Px).
- apply bool_decide_spec in Push;subst f;destruct(stack_push_entry_width x args p ls rt(proj1 Mx) Enter)as(-> & Width);exact(suspended_stack_push (set_locals ls(dec_clock x))z ev rec parent o Mx Fr Fp Ex St Gap Above Bx Px Width Body Good).
Qed.
End Qz13d9.

Module Qz13da.
Import Qzf.
Import Qz769.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import SourceSemantics Parameters.
Import Qz13d3 Qz2e6 Qz358 Qz275 Qz96 Qz136 Qzd9f Qz12c Qz2ef Qz1e.
Open Scope N_scope.

Lemma executing_inside_frame {F}(s t:state 64 F):
executing_record s ->(forall ev,active_child s ev ->frame_record ev ->inside_frame_effect s t ev) ->
executing_record t.
Proof.
intros (ev & rec & E & R & Fr & Lo & Gap & Valid) Eff.
destruct(Eff ev E Fr)as(Ev & Cur & Cells).
assert(K:forall off,off<104 ->gas_cell t rec off=gas_cell s rec off).
{ intros off Bound;apply Cells;left;rewrite frame_slot_offset by(pose proof(w2n_lt ev);lia);lia. }
exists ev,rec;unfold active_child in *;rewrite Ev,Cur.
split;[exact E|split;[exact R|split;[exact Fr|split;[exact Lo|split;[exact Gap|]]]]].
destruct Valid as[Tag|Safe].
- left;now rewrite K by lia.
- right;unfold load_table in *;change(saved_words_check(theWord(gas_cell t rec 48))(theWord(gas_cell t rec 56))=true).
now rewrite !K by lia.
Qed.




Import Classical.
Import panProps.
Import Qzee5 Qz13d4 Qz2e8 Qz2d0 Qz362 Qz361 Qzb Qz365 Qz2e7 Qz206 Qz203 Qz200 Qza0.
Local Opaque evaluate guest_table guestAst.
Lemma executing_exception_body {F}(s t:state 64 F) err rv:
mapped s ->empty_word s ->executing_record s ->has_word s(strlit "err")err ->
evaluate(exception_fn,s)=(Some(panSem.Return rv),t) ->executing_record t.
Proof.
intros M Empty (ev & rec & E & R & Fr & Lo & Gap & Valid) Err Run.
destruct(exception_frame_keys s t ev rec err rv [strlit "ev";strlit "cur_cont"] eq_refl
M Empty E R Fr Gap Err Run)as(Keys & Cells).
assert(K:forall off,off<104 ->off<>32 ->gas_cell t rec off=gas_cell s rec off).
{ intros off Bound Other;apply Cells;split.
- intros i I Eq;assert(Small:i<280)by(cbn [List.In] in I;intuition lia).
destruct Fr as(_ & Hi & _);change(w2n ev+280<=2965299200)in Hi.
apply(f_equal w2n)in Eq;rewrite !frame_slot_offset in Eq by(change(dimword 64)with 18446744073709551616;lia);lia.
- intro Eq;apply(f_equal w2n)in Eq;rewrite !frame_slot_offset in Eq by(pose proof(w2n_lt ev);lia);lia. }
exists ev,rec;unfold active_child in *;rewrite !Keys by(cbn;auto).
split;[exact E|split;[exact R|split;[exact Fr|split;[exact Lo|split;[exact Gap|]]]]].
destruct Valid as[Tag|Safe].
- left;now rewrite K by lia.
- right;unfold load_table in *;change(saved_words_check(theWord(gas_cell t rec 48))(theWord(gas_cell t rec 56))=true).
now rewrite !K by lia.
Qed.





Import Qz15 Qzf58 Qz6de Qz1d0 Qz1dd Qz1e3 Qz70 Qz377 Qz207 Qz2df Qz2c4 Qz26 Qzeb Qz6f.
End Qz13da.

Module Qz13db.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzf Qzd Qz257 Qz477.
Open Scope N_scope.
Definition preserves_empty_key (f:funname):=negb(bool_decide(f=strlit "main") || bool_decide(f=strlit "evm_init")).
Example empty_key_call_graph:List.forallb(entry_ok(strlit "evm_empty")preserves_empty_key)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma creation_prefix_empty {F}(s t:state 64 F) r:code s=guest_table ->evaluate(creation_finish_prefix,s)=(r,t) ->
FLOOKUP(globals t)(strlit "evm_empty")=FLOOKUP(globals s)(strlit "evm_empty").
Proof. intros Code Run;exact(run_keeps_key _ _ empty_key_call_graph (creation_finish_prefix,s) Code eq_refl r t Run). Qed.
End Qz13db.

Module Qz13dc.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz257 Qz37d Qz489 Qz785 Qz10b3 Qz248 Qz483 Qz487 Qza1 Qza0 Qz1d0 Qz1dd Qz15 Qz1e Qzf Qzd Qz1e3 Qz30f Qz12dc Qz1e2 Qzfa Qzb Qz2ef Qz200.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import Qz13b4 Qz869 Qz788 Qz466 Qz468 Qz259 Qz957 Qzefe Qz46c Qz30a Qz258.
Import Qz13da Qz13d4 Qz13d3 Qz2da Qz256 ProtectedGlobal Qz2e6 Qz358 Qz136 Qzd9f.
Definition record_offsets_ok:list N:=[0;8;16;24;32;40;48;56;64;72;80;88;96;104;112;120;128;136;144;152;160;168;176;184;192;200;208;216;224;232;240;248;256;264;272].
Definition record_leaf p:=frame_writes(fun _=>false)record_offsets_ok p &&Qz256.checked_writes p &&
globals_check(strlit "cur_cont")(fun _=>false)p.
Fixpoint record_callee fuel f:bool:=if bool_decide(f=strlit "stack_pop") then true else match FLOOKUP guest_table f with Some(_,(p,_))=>
match fuel with O=>record_leaf p |S d=>invariant_check record_leaf(record_callee d)p end|None=>false end.


Import Qz4c5 Qz1e8 Qz4d6 Qz36b Qz190 Qz12c.
Local Opaque dispatcher.
Section Sound.
Context {F:Type}(root:prog 64)(start:state 64 F).
Hypothesis Map:mapped start.
Let Code:=proj1 Map.
Local Lemma same_record (x y:state 64 F):memory_globals y=memory_globals x ->@executing_record F x ->executing_record y.
Proof. intro Eq;exact(executing_record_globals_memory x y (f_equal fst Eq)(f_equal snd Eq)). Qed.
Local Lemma record_leaf_sound p:record_leaf p=true ->preserves_phrase root start executing_record p.
Proof.
intros Check s r t At Rec Run Flow;unfold record_leaf in Check;rewrite !andb_true_iff in Check;destruct Check as((Wr & Valid) & Cur).
pose proof(path_code _ _ Code _ _ At)as C.
assert(NoG:forall key,@global_env key F (fun _=>false))by(intros key f H;discriminate H).
apply(executing_inside_frame s t Rec);intros ev Active Fr;split.
- exact(globals_check_sound _ _ (NoG _) p (writes_keep_pointer _ _ _ Wr) s t r C Run).
- split;[exact(globals_check_sound _ _ (NoG _) p Cur s t r C Run)|].
intros a Out;destruct Fr as(_ & Hi & _);change(w2n ev+280<=2965299200)in Hi.
assert(Sep:forall i,List.In i record_offsets_ok ->a<>(ev+n2w i)%w).
{ intros i I;apply separated_live_slot;[exact Out|change(dimword 64)with 18446744073709551616;lia|].
cbv [record_offsets_ok List.In] in I;intuition lia. }
pose proof(frame_slots_separate p s ev _ _ a C Active (NoG _) ltac:(intros f vs b ls rt H;discriminate H) Wr Sep)as Safe.
exact(run_memory_cell p s a C Safe (p,s)(reached_root _ _) Valid r t Run).
Qed.
Local Lemma pop_record site args:preserves_invocation root start executing_record site(strlit "stack_pop")args.
Proof.
intros s b ls rt r z At Rec Enter Run Flow;pose proof(path_mapped _ _ _ _ Map At)as M.
destruct Enter as(vs & _ & L & _);pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 M) stack_lookup L)as ->.
set(en:=set_locals ls(dec_clock s)) in *.
assert(Re:executing_record en)by(exact(executing_record_globals_memory s en eq_refl eq_refl Rec)).
destruct r as[[| | | |v|tag exn|evt]|];try contradiction.
- apply(executing_inside_frame en z Re);intros ev E Fr.
destruct(gas_cell en ev 16)as[sp]eqn:S.
pose proof(scalar_frame_access en ev 16 M Fr ltac:(vm_compute;reflexivity) eq_refl)as D.
destruct(stack_pop_frame en z ev sp v E (frame_slot_read en ev 16 sp E D S) Run)as(G & _ & Mem).
split;[now rewrite G|split;[now rewrite G|]];intros a Out;apply Mem;apply separated_live_slot;[exact Out| |lia].
destruct Fr as(_ & Hi & _);change(w2n ev+280<=2965299200)in Hi;change(dimword 64)with 18446744073709551616;lia.
- exact(same_record en z (pop_exception_memory en z tag exn (proj1 M) Run) Re).
Qed.
Local Lemma record_call fuel site f args:record_callee fuel f=true ->calls_here site f args ->
preserves_invocation root start executing_record site f args.
Proof.
revert site f args;induction fuel as[|fuel IH];intros site f args Good Here;cbn[record_callee]in Good;
destruct(bool_decide(f=strlit "stack_pop"))eqn:Pop in Good.
1,3:apply bool_decide_spec in Pop;subst f;apply pop_record.
all:destruct(FLOOKUP guest_table f)as[[ps [body sh]]|]eqn:Fn in Good;[|discriminate Good];
intros s b ls rt r z At Prior Enter Run Flow;pose proof(path_code _ _ Code _ _ At)as C;
pose proof(entry_reached _ _ _ _ _ _ _ _ _ At Here Enter)as Inside;
destruct Enter as(vs & _ & L & _);pose proof(mapped_body _ _ _ _ _ _ _ _ _ C Fn L)as ->.
- exact(record_leaf_sound body Good _ r z Inside Prior Run ltac:(destruct r;exact Flow || contradiction)).
- exact(invariant_check_sound root start executing_record same_record _ _ record_leaf_sound IH body Good _ r z Inside Prior Run ltac:(destruct r;exact Flow || contradiction)).
Qed.
End Sound.





Import Qz13db Qz275 Qz206 Qz203 Qz365 Qz2e8 Qz2d0.
End Qz13dc.

Module Qz13dd.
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
Import Qze74 Qzee7 Qz2e8 Qz2d0 Qz361 Qz6f Qzeb.
Import Qzc4 Qz1e8 Qz4d6 Qz483 Qzee8 Qz4d0 Qz4c7 Qz12c Qz96.
Import Qzeef Qzeee Qzee9 Qz4d4.
Import Qzf35 Qzf36 Qzf33 Qzef0 Qz136 Qzb4.
Import Qz36b Qzf34 Qzf39 Qzf75 Qz362 Qz4f8 Qzda1.
Import Qzfcb Qz13d3 Qz13d4 Qz769 Qzd9f Qz2e6 Qz37d.
Local Opaque evaluate guest_table guestAst.
Theorem push_continuation_cells {F}(s t:state 64 F) ev rec r:
mapped s ->frame_record ev ->active_child s ev ->w2n rec+104<=w2n ev ->placed_stack s ev ->
stack_beside_rec s ev rec ->
(forall top,FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord top) ->w2n top<=w2n rec) ->
(forall v,FLOOKUP(locals s)(strlit "v")=Some v ->N.of_nat(List.length(flatten v))<=4) ->
evaluate(function_body guestFn_stack_push,s)=(r,t) ->finish_or_error r ->
forall off,off<64 ->gas_cell t rec off=gas_cell s rec off.
Proof.
intros M Fr Ev Gap (base & sp & cap & fp & top & B & Sp & Cap & Size & Limit & Low & High & Hptr & Bottom & Floor & Ordered & Top)
(b & c & B' & C' & Side) Cursor Width Run Flow off Small.
rewrite B in B';injection B' as <-;rewrite Cap in C';injection C' as <-.
assert(Ceiling:=Cursor top Hptr).
set(a:=(rec+n2w off)%w).
assert(A:w2n a=w2n rec+off)by(apply frame_slot_offset;pose proof(w2n_lt ev);lia).
destruct Fr as(Lo & Hi & Al);assert(Fr:frame_record ev)by(exact(conj Lo(conj Hi Al))).
change(w2n ev+280<=2965299200)in Hi.
assert(Free:away_stack_fields ev a).
{ intros i I Eq;assert(Sm:i<280)by(cbn[List.In]in I;intuition lia).
apply(f_equal w2n)in Eq;rewrite frame_slot_offset in Eq by(change(dimword 64)with 18446744073709551616;lia);lia. }
change(memory t a=memory s a).
destruct r as[[| | | |rv|tag exn|evt]|];try contradiction Flow.
- destruct(N.lt_ge_cases(w2n sp)(w2n cap))as[Room|Full].
+ apply(returning_stack_push_frame s t ev base cap sp rv M Fr Ev B Sp Cap Room (proj2 Limit) ltac:(pose proof(w2n_lt ev);lia) Width Run a).
* unfold outside_interval;destruct Side;[right|left];lia.
* apply Free;cbn;auto.
+ destruct(N.lt_ge_cases(w2n cap)1024)as[Grow|Max].
* exact(proj1(grown_push_above_and_fields s t ev sp cap fp top rv M Fr Ev Sp Cap Hptr Bottom Floor Ordered ltac:(lia) ltac:(lia) Width Run) a ltac:(lia) Free).
* destruct(full_stack_exit s t ev sp cap _ M Fr Ev Sp Cap Max Full Run)as([Bad|Bad] & _);discriminate Bad.
- change(tag=strlit "EvmErr")in Flow;subst tag.
destruct(caught_stack_push s t ev sp cap exn M Fr Ev Sp Cap Size (proj2 Limit) Run)as(_ & _ & Eq);now rewrite(f_equal fst Eq:memory t=memory s).
Qed.
Theorem push_executing_record {F}(s t:state 64 F)r:
mapped s ->executing_record s ->
(forall ev rec,active_child s ev ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->
placed_stack s ev /\stack_beside_rec s ev rec /\forall top,FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord top) ->w2n top<=w2n rec) ->
(forall v,FLOOKUP(locals s)(strlit "v")=Some v ->N.of_nat(List.length(flatten v))<=4) ->
evaluate(function_body guestFn_stack_push,s)=(r,t) ->finish_or_error r ->executing_record t.
Proof.
intros M (ev & rec & E & R & Fr & Lo & Gap & Valid) Sites Width Run Flow.
destruct(Sites ev rec E R)as(Stack & Beside & Cursor).
pose proof(push_continuation_cells s t ev rec r M Fr E Gap Stack Beside Cursor Width Run Flow)as K.
destruct active_writer_table as(EvKeys & CurKeys).
exists ev,rec;unfold active_child in *.
rewrite(run_keeps_key _ _ EvKeys (function_body guestFn_stack_push,s)(proj1 M) eq_refl _ _ Run),
(run_keeps_key _ _ CurKeys (function_body guestFn_stack_push,s)(proj1 M) eq_refl _ _ Run).
split;[exact E|split;[exact R|split;[exact Fr|split;[exact Lo|split;[exact Gap|]]]]].
destruct Valid as[Tag|Safe];[left;now rewrite K by lia|right].
unfold load_table in *;change(saved_words_check(theWord(gas_cell t rec 48))(theWord(gas_cell t rec 56))=true).
now rewrite !K by lia.
Qed.
End Qz13dd.

Module Qz13de.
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
Import Qze74 Qzee7 Qz2e8 Qz2d0 Qz361 Qz6f Qzeb.
Import Qzc4 Qz1e8 Qz4d6 Qzee8 Qz4d0 Qz12c.
Import Qzee9 Qzeeb Qze14 Qz1e2 Qz489 Qz30f Qze0d Qze13 Qz483 Qz2ef Qz160 Qz133 Qz1dd.
Import Qzeec Qz4fb Qz4f9 Qz18e Qz4c7 Qzaf Qz2ce Qz96.
Import Qza1 Qz4d4 Qz4ce Qz4c9 Qzeee Qzeef Qz4cf Qz4cd Qz4cc Qz9c Qz9d Qz36b Qz190.
Import Qzef0 Qz122e Qzf0c.
Import Qz122f Qzef3 Qzf36 Qzf35 Qzf76.
Import Qzfcb Qz13dd Qz13d3 Qz13d4.
Lemma push_preserves_bank {F}(s t:state 64 F)child rec r:
mapped s ->frame_record child ->active_child s child ->placed_stack s child ->bank_excludes_record s child rec ->
(forall v,FLOOKUP(locals s)(strlit "v")=Some v ->N.of_nat(List.length(flatten v))<=4) ->
evaluate(function_body guestFn_stack_push,s)=(r,t) ->finish_or_error r ->bank_excludes_record t child rec.
Proof.
intros M Fc Ev (base & sp & cap & fp & top & B & S & C & Size & Limit & Low & Gap & Hi & Lo & Floor & Ordered & Top)
(base' & cap' & top' & B' & C' & Hi' & Below & Apart) Width Run Flow.
rewrite B in B';injection B' as <-;rewrite C in C';injection C' as <-;rewrite Hi in Hi';injection Hi' as <-.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction Flow.
- destruct(N.lt_ge_cases(w2n sp)(w2n cap))as[Room|Full].
+ destruct(room_push_bank_fields s t child base sp cap fp top rv M Fc Ev B S C Room (proj2 Limit) Low Gap Hi Lo Floor Ordered Top Width Run)as(Gl & Bt & Ct).
exists base,cap,top;rewrite Gl;auto 8.
+ destruct(N.lt_ge_cases(w2n cap)1024)as[Grow|Max].
* destruct(grown_push_above_and_fields s t child sp cap fp top rv M Fc Ev S C Hi Lo Floor Ordered ltac:(lia) ltac:(lia) Width Run)as(_ & New).
destruct(New Top)as(ns & Bn & Height & Cn & NewLow & Span & Fpn & Topn & NewOrder).
assert(Sz:w2n(n2w(increase_capacity cap):word 64)=increase_capacity cap)by(rewrite w2n_n2w,N.mod_small;[reflexivity|unfold increase_capacity;change(dimword 64)with 18446744073709551616;lia]).
exists ns,(n2w(increase_capacity cap)),ns;split;[exact Bn|split;[exact Cn|split;[exact Topn|rewrite Sz;split;[lia|left;lia]]]].
* destruct(full_stack_exit s t child sp cap _ M Fc Ev S C Max Full Run)as([Bad|Bad] & _);discriminate Bad.
- change(tag=strlit "EvmErr")in Flow;subst tag;destruct(caught_stack_push s t child sp cap ex M Fc Ev S C Size (proj2 Limit) Run)as(_ & _ & Eq).
apply(bank_exclusion_data s t child rec Eq);exists base,cap,top;auto 8.
Qed.

Lemma bank_supplies_push {F}(s:state 64 F)ev rec:bank_excludes_record s ev rec ->
stack_beside_rec s ev rec /\forall top,FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord top) ->w2n top<=w2n rec.
Proof.
intros(base & cap & top & B & C & T & Cursor & Side);split.
- exists base,cap;split;[exact B|split;[exact C|lia]].
- intros actual A;rewrite T in A;now injection A as <-.
Qed.
End Qz13de.

Module Qz13df.
Import Qzb4 Qz4f8.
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
Import Qzf33 Qzf34 Qzf37 Qzf0e.
Import Qzf76 Qzf38.
Import Qz122e Qz122f Qz13d7 Qz13d8.
Import Qz13de Qz13dd Qz13d3 Qz13d4 Qz13dc.
Local Lemma scalar_keeps_bank {F}(s t:state 64 F) ev rec offsets:
(forall i,List.In i offsets ->i<280 /\i<>8 /\i<>232) ->
FLOOKUP(globals t)(strlit "scratch_ptr")=FLOOKUP(globals s)(strlit "scratch_ptr") ->
(forall a,(forall i,List.In i offsets ->a<>(ev+n2w i)%w) ->memory t a=memory s a) ->
bank_excludes_record s ev rec ->bank_excludes_record t ev rec.
Proof.
intros Off Key Cells (base & cap & top & B & C & T & Rest).
assert(H:forall j,List.In j [8;232] ->gas_cell t ev j=gas_cell s ev j).
{ intros j J;unfold gas_cell;apply Cells;intros i I Eq;destruct(Off i I)as(L & I8 & I232).
apply offset_equal in Eq;destruct J as[<-|[<-|[]]];change(dimword 64)with 18446744073709551616 in *;lia. }
exists base,cap,top;rewrite !H by(cbn;auto);now rewrite Key.
Qed.
Lemma slot_bank {F}(s t:state 64 F)f args p ls rt ev rec r:
member_name mark_slot_helpers f=true ->mapped s ->active_child s ev ->Qz1d0.entry_call s f args p ls rt ->
evaluate(p,set_locals ls(dec_clock s))=(r,t) ->bank_excludes_record s ev rec ->bank_excludes_record t ev rec.
Proof.
intros Name M Ev Enter Run;apply(scalar_keeps_bank s t ev rec mark_safe_slots).
- intros i [<-|[<-|[<-|[<-|[]]]]];lia.
- destruct Enter as(vs & _ & L & _);rewrite(proj1 M)in L.
pose proof((proj1(forallb_forall _ _))placed_slot_keys (strlit "scratch_ptr") (or_introl eq_refl))as K.
exact(preserves_key_sound _ 5 f ((proj1(forallb_forall _ _))K f (member_name_in _ _ Name)) vs p ls rt L (set_locals ls(dec_clock s)) t r (proj1 M) Run).
- destruct mark_slot_programs as(Calls & Globals);pose proof Enter as(vs & _ & L & _);rewrite(proj1 M)in L.
pose proof(slot_calls_checked _ _ Calls f vs p ls rt Name L)as Check.
intros addr Away;set(en:=set_locals ls(dec_clock s))in *.
pose proof(frame_slots_separate p en ev _ _ addr (proj1 M) Ev(slot_globals_checked _ _ Globals)(slot_calls_checked _ _ Calls)Check Away)as Foot.
exact(run_memory_cell p en addr (proj1 M) Foot (_,_) (reached_root _ _) (Qz256.checked_callee _ _ _ _ _ _ (proj1 M)Enter) r t Run).
Qed.
Lemma pop_bank {F}(s t:state 64 F)ev rec r:
mapped s ->active_child s ev ->frame_record ev ->evaluate(function_body guestFn_stack_pop,s)=(r,t) ->
finish_or_error r ->bank_excludes_record s ev rec ->bank_excludes_record t ev rec.
Proof.
intros M E Fr Run Flow B;destruct r as[[| | | |rv|tag ex|evt]|];try contradiction Flow.
- destruct(active_frame_read s ev 16 M Fr E ltac:(lia) eq_refl)as(sp & Read).
destruct(stack_pop_frame s t ev sp rv E Read Run)as(G & _ & Cells).
apply(scalar_keeps_bank s t ev rec [16]);[intros i[<-|[]];lia|now rewrite G|intros a Away;apply Cells;apply Away;cbn;auto|exact B].
- exact(bank_exclusion_data s t ev rec (pop_exception_memory s t tag ex (proj1 M)Run) B).
Qed.
End Qz13df.

Module Qz13e0.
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
Import Qzf33 Qzf34 Qzf37 Qzf0e.
Import Qzf76 Qzf38.
Import Qz122e Qz122f Qz13d7 Qz13d8.
Import Qz13de Qz13df Qz13dd Qz13d3 Qz13d4 Qz13dc.
Local Example scalar_helpers_checked:forallb(record_callee 4)mark_slot_helpers=true.
Proof. vm_compute;reflexivity. Qed.
Definition executing_stack_words {F}(s:state 64 F) ev rec:=startup_stack s ev rec /\bank_excludes_record s ev rec /\executing_record s.
Lemma executing_stack_writer {F} stmt (s:state 64 F) ev rec:
mapped s ->frame_record ev ->forall site f args,stack_effect f=true ->calls_here site f args ->
preserves_invocation stmt s (fun x=>executing_stack_words x ev rec) site f args.
Proof.
intros M Fr.
intros site f args Check Here x p ls rt o z Visit ((Ex & Cur & Empty & St) & Bx & Px) Enter Body Good;pose proof(path_mapped _ _ _ _ M Visit)as Mx.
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
- split;[exact(slot_bank x z f args p ls rt ev rec o Slot Mx Ex Enter Body Bx)|].
exact(Qz13dc.record_call stmt s M 4 site f args
((proj1(forallb_forall _ _))scalar_helpers_checked f (member_name_in _ _ Slot)) Here x p ls rt o z Visit Px Enter Body Good).
- apply bool_decide_spec in Pop;subst f;split.
+ assert(D:FLOOKUP guest_table(strlit "stack_pop")=Some([],(function_body guestFn_stack_pop,Comb[One;One;One;One])))by(vm_compute;reflexivity).
pose proof Enter as(vv & _ & Look & _);pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 Mx) D Look)as ->.
exact(pop_bank (set_locals ls(dec_clock x)) z ev rec o Mx Ex Fr Body Good Bx).
+ exact(Qz13dc.record_call stmt s M 0 site (strlit "stack_pop") args eq_refl Here x p ls rt o z Visit Px Enter Body Good).
- apply bool_decide_spec in Push;subst f;destruct(stack_push_entry_width x args p ls rt(proj1 Mx) Enter)as(-> & Width).
set(en:=set_locals ls(dec_clock x))in *;split.
+ exact(push_preserves_bank en z ev rec o Mx Fr Ex St Bx Width Body Good).
+ refine(push_executing_record en z o Mx (Qz13dc.same_record x en eq_refl Px) _ Width Body Good). intros child used E' R';change(active_child x child)in E';unfold active_child in Ex,E';rewrite Ex in E';injection E' as <-.
change(FLOOKUP(globals x)(strlit "cur_cont")=Some(ValWord used))in R';rewrite Cur in R';injection R' as <-.
exact(conj St (bank_supplies_push en ev rec Bx)).
Qed.

Theorem executing_stack_phrase {F}stmt(s t:state 64 F)ev rec fuel r:
checked_effects(effect_function stack_effect fuel)stmt=true ->mapped s ->frame_record ev ->
startup_stack s ev rec ->bank_excludes_record s ev rec ->executing_record s ->
evaluate(stmt,s)=(r,t) ->launch_flow r ->startup_stack t ev rec /\bank_excludes_record t ev rec /\executing_record t.
Proof.
intros Static M Fr Live Bank Record Run Flow;set(P:=fun x:state 64 F=>startup_stack x ev rec /\bank_excludes_record x ev rec /\executing_record x).
assert(Transport:forall x y,memory_globals y=memory_globals x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y).
{ intros x y E D B(S & Bankx & Px);split;[exact(startup_stack_data x y ev rec E S)|split;[exact(bank_exclusion_data x y ev rec E Bankx)|exact(Qz13dc.same_record x y E Px)]]. }
assert(Init:P s)by(exact(conj Live(conj Bank Record))).
exact(checked_effects_sound stmt s P Transport _ (checked_function_invocation stmt s P Transport stack_effect
(executing_stack_writer stmt s ev rec M Fr) M fuel) M stmt Static s r t (reached_root _ _) Init Run Flow).
Qed.
End Qz13e0.

Module Qz13e1.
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
Import Qzf33 Qzf34 Qzf37 Qzf0e.
Import Qzf76 Qzf38.
Import Qz122e Qz122f Qz13d7 Qz13d8.
Import Qz13de Qz13df Qz13dd Qz13d3 Qz13d4 Qz13dc.
Import Qz13e0 Qz363 Qz357 Qz13b8 Qz4c6 Qz352 Qz2e6 Qz36b.
Definition record_observation(ev rec a:word 64):=(exists off,off<64 /\ a=(rec+n2w off)%w) \/w2n ev+280<=w2n a.
Lemma observation_outside ev rec a:w2n rec+104<=w2n ev ->record_observation ev rec a ->outside_live_frame ev a.
Proof.
intros Gap [(off & L & ->)|Hi];[left;rewrite frame_slot_offset by(pose proof(w2n_lt ev);lia);lia|now right].
Qed.
Lemma stack_writer_cell {F} stmt (s:state 64 F) ev rec a value:
mapped s ->frame_record ev ->w2n rec+104<=w2n ev ->record_observation ev rec a ->
forall site f args,stack_effect f=true ->calls_here site f args ->
preserves_invocation stmt s (fun x=>executing_stack_words x ev rec /\memory x a=value) site f args.
Proof.
intros M Fr Gap Watch site f args Check Here x p ls rt o z At (Words & Old) Enter Body Good.
split;[exact(executing_stack_writer stmt s ev rec M Fr site f args Check Here x p ls rt o z At Words Enter Body Good)|].
rewrite <-Old;destruct Words as((Ex & Cur & Empty & St) & Bank & Rx).
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof(proj1(proj2 Fr))as Hi;change(w2n ev+280<=2965299200)in Hi.
assert(Away:forall i,i<280 ->a<>(ev+n2w i)%w).
{ intros i Small;apply separated_live_slot;[exact(observation_outside ev rec a Gap Watch)|change(dimword 64)with 18446744073709551616;lia|exact Small]. }
unfold stack_effect in Check;repeat rewrite orb_true_iff in Check;destruct Check as[[Slot|Pop]|Push].
- destruct mark_slot_programs as(Calls & Globals);pose proof Enter as(vs & _ & L & _);rewrite(proj1 Mx)in L.
pose proof(slot_calls_checked _ _ Calls f vs p ls rt Slot L)as Foot.
set(en:=set_locals ls(dec_clock x))in *.
pose proof(frame_slots_separate p en ev _ _ a (proj1 Mx) Ex (slot_globals_checked _ _ Globals)
(slot_calls_checked _ _ Calls) Foot ltac:(intros i I;apply Away;destruct I as[<-|[<-|[<-|[<-|[]]]]];lia))as Safe.
exact(run_memory_cell p en a (proj1 Mx) Safe (p,en)(reached_root _ _)(Qz256.checked_callee _ _ _ _ _ _ (proj1 Mx) Enter) o z Body).
- apply bool_decide_spec in Pop;subst f;pose proof Enter as(vs & _ & L & _).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 Mx) Qz4c5.stack_lookup L)as ->.
set(en:=set_locals ls(dec_clock x))in *;destruct o as[[| | | |rv|tag ex|evt]|];try contradiction Good.
+ destruct(active_frame_read en ev 16 Mx Fr Ex ltac:(lia) eq_refl)as(sp & Read).
destruct(stack_pop_frame en z ev sp rv Ex Read Body)as(_ & _ & K);exact(K a (Away 16 ltac:(lia))).
+ exact(f_equal (fun d=>fst d a)(pop_exception_memory en z tag ex (proj1 Mx) Body)).
- apply bool_decide_spec in Push;subst f;destruct(stack_push_entry_width x args p ls rt(proj1 Mx) Enter)as(-> & Width).
set(en:=set_locals ls(dec_clock x))in *;destruct Watch as[(off & Small & ->)|High].
+ destruct(bank_supplies_push en ev rec Bank)as(Beside & Cursor).
exact(push_continuation_cells en z ev rec o Mx Fr Ex Gap St Beside Cursor Width Body Good off Small).
+ exact(push_above_frame en z ev o Mx Fr Ex St Width Body Good a High).
Qed.

Theorem stack_phrase_cells {F}stmt(s t:state 64 F)ev rec fuel r:
checked_effects(effect_function stack_effect fuel)stmt=true ->mapped s ->frame_record ev ->w2n rec+104<=w2n ev ->
executing_stack_words s ev rec ->evaluate(stmt,s)=(r,t) ->launch_flow r ->
forall a,record_observation ev rec a ->memory t a=memory s a.
Proof.
intros Check M Fr Gap Live Run Flow a Watch.
set(P:=fun x:state 64 F=>executing_stack_words x ev rec /\memory x a=memory s a).
assert(Transfer:forall x y,memory_globals y=memory_globals x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y).
{ intros x y Eq D B ((Stack & Bank & Record) & Old);split;[split;[exact(startup_stack_data x y ev rec Eq Stack)|split;[exact(bank_exclusion_data x y ev rec Eq Bank)|exact(Qz13dc.same_record x y Eq Record)]]|now rewrite(f_equal fst Eq:memory y=memory x)]. }
exact(proj2(checked_effects_sound stmt s P Transfer _ (checked_function_invocation stmt s P Transfer stack_effect
(stack_writer_cell stmt s ev rec a (memory s a) M Fr Gap Watch) M fuel) M stmt Check s r t (reached_root _ _) (conj Live eq_refl) Run Flow)).
Qed.
End Qz13e1.

Module Qz13e2.
Import Qzb4.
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
Import Qzf33 Qzf34 Qzf37 Qzf0e.
Import Qzf76 Qzf38.
Import Qz122e Qz122f Qz13d7 Qz13d8.
Import Qz13de Qz13df Qz13dd Qz13d3 Qz13d4 Qz13dc.
Import Qz13e0 Qz363 Qz357 Qz13b8 Qz4c6 Qz352 Qz2e6 Qz36b.
Import Qz13e1 Qz965 Qz476 Qz207.
Definition observed_link ev rec a:=record_observation ev rec a /\a<>(rec+n2w 32)%w.
Lemma band_observes_link ev rec p off:
w2n rec+104<=w2n ev ->record_band ev rec p ->off<64 ->off<>32 ->observed_link ev rec(p+n2w off)%w.
Proof.
intros Gap [->|(High & Roof)] Small Diff;split.
- left;exists off;auto.
- intros Eq;apply offset_equal in Eq;change(dimword 64)with 18446744073709551616 in *;lia.
- right;rewrite frame_slot_offset by lia;lia.
- intro Eq;apply(f_equal w2n)in Eq;rewrite !frame_slot_offset in Eq by(pose proof(w2n_lt ev);lia);lia.
Qed.
Lemma nested_link_cells root stack ev rec tail:
nested_frames root stack ((ev,rec)::tail) ->
(forall f,List.In f ((ev,rec)::tail) ->protected_offsets(snd f)link_offsets(observed_link ev rec)) /\
launch_cells root stack (observed_link ev rec).
Proof.
intro Nest;destruct(nested_frame_geometry _ _ _ Nest)as((Fr & Gap & Rest) & Root & Older).
split.
- intros f [<-|In] i I.
+ apply band_observes_link;[exact Gap|left;reflexivity| |];cbv [link_offsets List.In]in I;intuition lia.
+ assert(H:chain_footprint tail(fun a=>w2n ev+280<=w2n a)).
{ inversion Nest;subst;[contradiction|].
match goal with Old:nested_frames _ _ ((?parent,?prev)::?older) |- _ =>
destruct(nested_frame_geometry _ _ _ Old)as(G & _);
exact(parent_cells_above parent prev older (w2n ev+280) G ltac:(lia))end. }
assert(High:w2n ev+280<=w2n(snd f+n2w i)%w).
{ apply(proj2(H f In));cbv[record_offsets List.In link_offsets]in *;tauto. }
split;[now right|];intro Eq;rewrite Eq in High;rewrite frame_slot_offset in High by(pose proof(w2n_lt ev);lia);lia.
- split;[apply band_observes_link;try assumption;lia|].
intros p In off I;apply band_observes_link;[exact Gap|exact(Older p In)| |];cbn[List.In]in I;intuition lia.
Qed.

Theorem preserve_driver_chains {F}(start s t:state 64 F)root stack ev rec tail:
nested_frames root stack ((ev,rec)::tail) ->spill_chain s ev rec ((ev,rec)::tail) ->launch_chain start s root rec stack ->
clock t<=clock s ->(forall a,observed_link ev rec a ->memory t a=memory s a) ->
spill_chain t ev rec ((ev,rec)::tail) /\launch_chain start t root rec stack.
Proof.
intros Nest Spill Launch Time Mem;destruct(nested_link_cells _ _ _ _ _ Nest)as(Links & Root & Others);split.
- exact(transport_spill_links s t ev rec _ _ Spill Links Mem).
- apply(transport_launch_chain start s t root rec stack Launch Time);split;[exact(Mem _ Root)|].
intros p In i I;exact(Mem _ (Others p In i I)).
Qed.
End Qz13e2.

Module Qz13e3.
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
Import Qzf0d.
Import Qzf1a Qzf15.
Import Qzf1d Qzf56 Qzf55.
Import Qz122e Qz377 Qz9c Qz362 Qz37d Qzda1 Qzf0e Qz965 Qz4f8 Qz36b.
Import Qz122f Qz13d9 Qz274 Qz203 Qzb4.
Import Qz13da Qz13dc Qz13e0 Qz13d3.
Definition executing_stack_state {F}(s:state 64 F) child rec:=
startup_stack s child rec /\bank_excludes_record s child rec /\executing_record s.
Lemma executing_stack_data {F}(s t:state 64 F) child rec:
memory_globals t=memory_globals s ->executing_stack_state s child rec ->executing_stack_state t child rec.
Proof.
intros Eq (Stack & Bank & P);split;[exact(startup_stack_data s t child rec Eq Stack)|split;[exact(bank_exclusion_data s t child rec Eq Bank)|exact(Qz13dc.same_record s t Eq P)]].
Qed.
Lemma executing_stack_exception {F}(s t:state 64 F)child rec err rv:
mapped s ->frame_record child ->w2n rec+104<=w2n child ->
executing_stack_state s child rec ->has_word s(strlit "err")err ->
evaluate(exception_fn,s)=(Some(panSem.Return rv),t) ->executing_stack_state t child rec.
Proof.
intros M Fc Gap ((Ev & Cur & Empty & Pl) & (base & cap & top & B & C & T & Geo) & P) Err Run.
assert(Cells:handler_frame_cells child)by(apply constructor_cells;rewrite <-(proj2 M);apply(scalar_frame_access s child _ M Fc);[lia|reflexivity|lia|reflexivity]).
assert(Keep:forall addr,handler_outside child rec addr ->memory t addr=memory s addr)by(intros addr Away;exact(proj2(proj2(mapped_handler_cell s t child rec err rv addr (memory s addr) M Empty (conj Ev(conj Cur eq_refl)) Gap Cells Away Err Run)))).
split;[exact(exception_stack_placement s t child rec err rv M Empty Ev Fc Cur Gap Pl Err Run)|split;[|exact(executing_exception_body s t err rv M Empty P Err Run)]].
assert(H:forall i,List.In i [8;232] ->gas_cell t child i=gas_cell s child i).
{ intros i I;apply Keep;split.
- intros j J Eq;apply offset_equal in Eq;destruct I as[<-|[<-|[]]], J as[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]];try discriminate Eq;reflexivity.
- pose proof(proj1 Cells)as Roof;intro Eq;apply(f_equal w2n)in Eq;destruct I as[<-|[<-|[]]];rewrite !frame_slot_offset in Eq by lia;lia. }
assert(Key:FLOOKUP(globals t)(strlit "scratch_ptr")=FLOOKUP(globals s)(strlit "scratch_ptr")).
{ refine(run_keeps_key _ (fun f=>bool_decide(f=strlit "refill_frame_state_gas")||bool_decide(f=strlit "frame_halt")) _ (exception_fn,s)(proj1 M) _ _ _ Run);vm_compute;reflexivity. }
exists base,cap,top;rewrite !H by(cbn;auto);now rewrite Key.
Qed.
Theorem executing_stack_frame_call {F}(s t:state 64 F)child rec op fuel:
opcode_effect_check stack_effect fuel op=true ->eval s frame_opcode_fetch=Some(ValWord op) ->
mapped s ->frame_record child ->w2n rec+104<=w2n child ->
executing_stack_state s child rec ->evaluate(frame_dispatch_call,s)=(None,t) ->executing_stack_state t child rec.
Proof.
intros Check Fetch M Fc Gap (Stack & Bank & P) Call;set(en:=dispatch_entry s op).
assert(Action:forall z r,evaluate(dispatcher,en)=(r,z) ->finish_or_error r ->executing_stack_state z child rec).
{ intros z r Run Flow;unfold opcode_effect_check in Check;destruct(dispatch_route op dispatcher)as[[cost[leaf|]]|]eqn:R;try discriminate Check.
destruct(dispatch_route_sound _ _ _ R en eq_refl)as(_ & Same & _);rewrite Same in Run.
apply(executing_stack_phrase leaf en z child rec fuel r Check M Fc Stack Bank P Run);destruct r as[[| | | |rv|tag ex|evt]|];exact Flow ||contradiction. }
destruct(source_work_total statement_steps frame_dispatch_call s)as(k & W).
destruct(frame_call_execution s t op k (proj1 M) Fetch Call W)as(z & j & J & [(rv & Run & -> & _)|(exn & h & Run & Handler & H & _)]).
- exact(Action z _ Run Logic.I).
- pose proof(Action z _ Run eq_refl)as Live;pose proof(mapped_preserved _ en _ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in * end.
destruct(caught_handler_body caught t exn (proj1 Mz) eq_refl Handler)as(err & ls & u & v & _ & Arg & Body & End).
set(entry:=set_locals ls(dec_clock caught))in *;apply(executing_stack_data u t child rec (f_equal (@memory_globals _)End)).
exact(executing_stack_exception entry u child rec err v Mz Fc Gap Live Arg Body).
Qed.
End Qz13e3.

Module Qz13e4.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qz13b8 Qz4fc Qz36b Qz357 Qz4c6 Qz136 Qz769 Qz775 Qz980 Qz981 Qz12c Qz352 Qz1e Qzb Qzd Qz2d0 Qz4fb Qzaf Qz2c6 Qz2ce.
Open Scope N_scope.

Lemma older_cells_above_frame root stack ev rec tail :
nested_frames root stack ((ev,rec)::tail) ->chain_footprint tail(fun a=>w2n ev<=w2n a).
Proof.
intros Fm;inversion Fm;subst.
- intros f I;contradiction.
- match goal with H:nested_frames _ _ ((?parent,?prev)::?older) |- _ =>
destruct(nested_frame_geometry _ _ _ H)as(Geo & _);
refine(footprint_implies _ _ _ _ (parent_cells_above parent prev older (w2n prev) Geo (N.le_refl _)))
end;intros a High;lia.
Qed.

Theorem active_bank_from_fields {F}(s:state 64 F) root stack ev rec tail base height cap scratch :
nested_frames root stack ((ev,rec)::tail) ->gas_cell s ev 8=panSem.Word base ->
gas_cell s ev 16=panSem.Word height ->gas_cell s ev 232=panSem.Word cap ->
w2n base+32*w2n cap<=w2n ev ->
(w2n base+32*w2n cap<=w2n rec \/w2n rec+104<=w2n base) ->
w2n height<=w2n cap ->0<w2n cap<=1024 ->w2n scratch<=w2n rec ->
parent_result_bank s ev rec tail /\stack_check(memory s)scratch ev rec tail=true /\
(w2n height<w2n cap ->suspended_bank_check(memory s)ev rec tail=true).
Proof.
intros Frames B H C High Side Sp Limit Order.
destruct(nested_frame_geometry _ _ _ Frames)as(Geo & _).
pose proof(operand_region_below ev rec tail base (w2n cap) Geo (older_cells_above_frame _ _ _ _ _ Frames) High Side)as Region.
assert(Bank:parent_result_bank s ev rec tail)by(exists base,height,cap;auto 8).
split;[exact Bank|split].
- assert(Read:forall i,gas_cell s ev i=panSem.Word(load_table(memory s)ev i))by(intros;apply loaded_word).
rewrite Read in B,H,C;injection B as B;injection H as H;injection C as C.
unfold stack_check;rewrite B,H,C,!Bool.andb_true_iff,stack_region_exact,!N.leb_le,N.ltb_lt;intuition.
- intro Room;apply suspended_bank_exact;split;[exact Bank|unfold parent_push_fits,cell_nat;rewrite H,C;cbn;lia].
Qed.
End Qz13e4.

Module Qz13e5.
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
Import Qza1 Qz2d2 Qz1e Qz2c6.
Import Qz2d0 Qz2d4 Qz373.
Import Qz375 Qz202 Qza0 Qz378 Qz36a Qz352.
Import Qz4b9 Qz4bc Qz285.
Import Qz180.
Import Qz4bf Qz4be Qz4c0 Qz4c1.
Import Qz4c5 Qz1e8 Qz48a Qz4bd Qz48b Qz164 Qz273 Qz1e0 Qza2 Qz166 Qz190.
Import Qz4c8 Qz364 Qz275 Qz206 Qz203 Qz200 Qz2dc Qz207 Qz368 Qz165 Qz357 Qz37a Qz1d0.
Import Qz4d7 Qz6dd Qz36c Qz377 Qz2e8 Qz365.
Import Qz6f Qz274 Qz6de Qz369 Qz2e7 Qz36b Qz367 Qz35b.
Import SourceSemantics.
Import Qz6df Qz6e7.
Import Qz6e8 Qz6f0 Qz6ef Qz6ee Qz6f6.
Import Qz6f7 Qz36a Qz357.
Lemma local_frame_debit {F}(s t:state 64 F)n:
mapped s ->empty_word s ->frame_chain_layout s ->
(forall e,event_step(dec_clock s)t e ->push_event e=true ->active_operands s) ->
(forall e,event_step(dec_clock s)t e ->immediate_event e=true ->active_operands s /\Qzaf.guest_arenas s) ->
(forall e,event_step(dec_clock s)t e ->needs_transition_proof e ->push_event e=false ->immediate_event e=false ->
gas_potential s n ->exists m,gas_potential t m /\m<n) ->
evaluate(frame_iteration,dec_clock s)=(None,t) ->gas_potential s n ->exists m,gas_potential t m /\m<n.
Proof.
intros M Em Geo Operands Immediate Other Run Pot.
destruct(Qzeb.source_work_total statement_steps frame_iteration (dec_clock s)) as (j & W).
assert(Cleanup:cleanup_step(dec_clock s)t j ->exists m,gas_potential t m /\m<n).
{ intro Step;apply(Other (frame_cleanup j) Step);[split;exact Logic.I|reflexivity|reflexivity|exact Pot]. }
destruct(runnable_or_cleanup (dec_clock s)t j Run W) as [Clean|Live];[exact(Cleanup Clean)|].
destruct(detailed_frame_row (dec_clock s)t j (proj1 M) Run W) as [Clean|[(b & z & Ret)|(b & z & h & Failed & Path)]];[exact(Cleanup Clean)| |].
- destruct(positive_quote b) eqn:Quoted.
+ unfold positive_quote in Quoted;destruct(paid_opcode b) as [w|] eqn:Q;[apply N.ltb_lt in Quoted|discriminate].
destruct(paid_returned_event s t b w z n M Geo Q Pot Ret) as (m & P & B);exists m;split;[exact P|lia].
+ destruct(push_positive b) eqn:Push.
{ pose proof(Operands _ Ret Push) as Layout;unfold push_positive in Push;destruct(reflected_push_opcode b) as [w|] eqn:Q;[apply N.ltb_lt in Push|discriminate].
destruct(push_returned_event s t b w z n M Geo Layout Q Pot Ret) as (m & P & B);exists m;split;[exact P|lia]. }
destruct(immediate_byte b) eqn:Imm.
{ destruct(Immediate _ Ret Imm) as (Lay & Ar).
destruct(immediate_returned_event s t b z n M Geo Lay Ar (immediate_byte_range b Imm) Pot Ret) as (m & P & B);exists m;split;[exact P|unfold push_byte_price in B;destruct(_=?_) in B;lia]. }
destruct(classical_dec(b=n2w 0 \/b=n2w 91)) as [Known|No].
* apply(basic_event_debit s t b z n (proj1 M) Known (basic_geometry_active s Live (fun ev rec tail Ch=>placed_basic _ _ _ (Geo ev rec tail Ch))) Pot Ret).
* apply(Other (opcode_returned b z) Ret);[split;[exact Quoted|split;[exact(returned_byte_valid (dec_clock s)t b z Ret)|tauto]]|exact Push|exact Imm|exact Pot].
- destruct(positive_quote b) eqn:Quoted.
+ unfold positive_quote in Quoted;destruct(paid_opcode b) as [w|] eqn:Q;[apply N.ltb_lt in Quoted|discriminate].
exact(caught_paid_debit s t b w n M Em Geo Live Q Quoted Pot Path).
+ destruct(push_positive b) eqn:Push.
{ pose proof(Operands _ Failed Push) as Layout;unfold push_positive in Push;destruct(reflected_push_opcode b) as [w|] eqn:Q;[apply N.ltb_lt in Push|discriminate].
exact(caught_push_debit s t b w n M Em Geo Layout Live Q Push Pot Path). }
destruct(immediate_byte b) eqn:Imm.
{ destruct(Immediate _ Failed Imm) as (Lay & Ar).
exact(caught_immediate_debit s t b n M Em Geo Lay Live Ar (immediate_byte_range b Imm) Pot Path). }
destruct(raises_directly b) eqn:B.
* assert(G:frame_chain_layout(state_frame s)).
{ intros ev rec tail Ch;apply(Geo ev rec tail);exact(proj1(same_memory_chain (state_frame s) s _ _ _ eq_refl Ch)). }
exact(invalid_opcode_pays (dec_clock s)t b n (proj1 M) (exception_geometry_active (state_frame s) Live (placed_exception (state_frame s) M Em G)) (potential_memory s (dec_clock s) n eq_refl eq_refl Pot) B Path).
* exact(Other (opcode_failed b z h) Failed (conj Quoted B) Push Imm Pot).
Qed.
End Qz13e5.

Module Qz13e6.
Import Qz6df.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz15 Qz7ca Qz7cd Qz95f Qz777 Qz6e7 Qz275 Qz6f7 Qz774 Qz352 Qz35b Qz2dc Qz207 Qz206 Qz36a Qz36b Qzaf Qz13e5 Qz377 Qz6e8 Qz1e Qz26 Qz45f Qz1d0 Qz1dd Qz1e3 Qzf Qzd Qzb Qz6de Qza0 Qz2df Qzf58 Qz70 Qz2d0 Qzef0 Qz2c4 Qz2ef Qz775 Qz367 Qz37a.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import Qz87e Qz87a Qz6ef.
Import Qz13e3 Qz13d3 Qz13e4 Qz122f Qz13b8 Qzd9f Qzf0e Qz12c Qz980.
Definition executing_allocated_head {F}(s:state 64 F):=exists ev rec tail root stack,
executing_stack_state s ev rec /\spill_chain s ev rec ((ev,rec)::tail) /\nested_frames root stack ((ev,rec)::tail).
Theorem executing_allocated_checks {F}(s:state 64 F)d ev rec tail:
executing_allocated_head s ->frame_inputs s d ev rec tail ->
located_frame_check ev rec tail=true /\forall hp fp scratch,arena_pointers s hp fp scratch ->
parent_result_bank s ev rec tail /\stack_check(memory s)scratch ev rec tail=true.
Proof.
intros (child & cur & rest & root & stack & ((E & R & Empty & Placed) & Bank & Record) & Chain & Nest) (Active & Cur & Read).
unfold active_child in E;unfold active_pointer in Active,Cur;rewrite E in Active;injection Active as <-;rewrite R in Cur;injection Cur as <-.
pose proof(chain_determined s _ _ _ Chain _ (read_frames_sound d s _ _ _ Read))as Eq;injection Eq as <-.
split;[apply located_frame_exact;exact(proj1(nested_frame_geometry _ _ _ Nest))|].
intros hp fp scratch (_ & _ & S).
destruct Bank as(base & cap & top & B & C & T & Order & Side).
destruct Placed as(b & h & c & f & sp & B' & H & C' & Size & Limit & Low & Gap & Rest).
rewrite B in B';injection B' as <-;rewrite C in C';injection C' as <-;rewrite S in T;injection T as <-.
destruct(active_bank_from_fields s root stack child cur rest base h cap scratch Nest B H C Gap Side Size Limit Order)
as(P & Check & _);exact(conj P Check).
Qed.
End Qz13e6.

Module Qz13e7.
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
Import Qzf0d.
Import Qzf1a Qzf15.
Import Qzf1d Qzf56 Qzf55.
Import Qz122e Qz377 Qz9c Qz362 Qz37d Qzda1 Qzf0e Qz965 Qz4f8 Qz36b.
Import Qz122f Qz13d9 Qz274 Qz203 Qzb4.
Import Qz13da Qz13dc Qz13d3.
Import Qz13e2 Qz13e1 Qz13e3 Qz13e0 Qz476 Qz352 Qz13b8 Qzee5 Qz2e6 Qz13e4 Qz13e6.
Definition observed_equal {F}(s t:state 64 F)ev rec:=forall a,observed_link ev rec a ->memory t a=memory s a.
Lemma caught_observed {F}(s t:state 64 F)ev rec err rv:
mapped s ->frame_record ev ->w2n rec+104<=w2n ev ->startup_stack s ev rec ->has_word s(strlit "err")err ->
evaluate(exception_fn,s)=(Some(panSem.Return rv),t) ->observed_equal s t ev rec.
Proof.
intros M Fr Gap (Ev & R & Empty & _) Err Run a (Watch & Done).
destruct(exception_frame_keys s t ev rec err rv [] eq_refl M Empty Ev R Fr Gap Err Run)as(_ & Keep).
apply Keep;split;[|exact Done]. intros i I;apply separated_live_slot;[exact(observation_outside ev rec a Gap Watch)| |].
- destruct Fr as(_ & Hi & _);change(w2n ev+280<=2965299200)in Hi;change(dimword 64)with 18446744073709551616;lia.
- cbn[List.In]in I;intuition lia.
Qed.

Lemma checked_frame_observed {F}(s t:state 64 F)ev rec op fuel:
opcode_effect_check stack_effect fuel op=true ->eval s frame_opcode_fetch=Some(ValWord op) ->
mapped s ->frame_record ev ->w2n rec+104<=w2n ev ->executing_stack_state s ev rec ->
evaluate(frame_dispatch_call,s)=(None,t) ->observed_equal s t ev rec.
Proof.
intros Check Fetch M Fr Gap Live Call;set(en:=dispatch_entry s op).
assert(Action:forall z r,evaluate(dispatcher,en)=(r,z) ->finish_or_error r ->
executing_stack_state z ev rec /\observed_equal s z ev rec).
{ intros z r Run Good;unfold opcode_effect_check in Check;destruct(dispatch_route op dispatcher)as[[cost[leaf|]]|]eqn:R;try discriminate Check.
destruct(dispatch_route_sound _ _ _ R en eq_refl)as(_ & Same & _);rewrite Same in Run.
assert(Flow:launch_flow r)by(destruct r;exact Good ||contradiction).
destruct Live as(Stack & Bank & Record);split.
- exact(executing_stack_phrase leaf en z ev rec fuel r Check M Fr Stack Bank Record Run Flow).
- intros a (Observe & _);exact(stack_phrase_cells leaf en z ev rec fuel r Check M Fr Gap (conj Stack(conj Bank Record)) Run Flow a Observe). }
destruct(source_work_total statement_steps frame_dispatch_call s)as(k & W).
destruct(frame_call_execution s t op k (proj1 M) Fetch Call W)as(z & j & J & [(rv & Run & -> & _)|(exn & h & Run & Handler & H & _)]).
- exact(proj2(Action z _ Run Logic.I)).
- destruct(Action z _ Run eq_refl)as(Lz & Before);pose proof(mapped_preserved _ en _ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in * end.
destruct(caught_handler_body caught t exn (proj1 Mz) eq_refl Handler)as(err & ls & u & v & _ & Arg & Body & End).
set(entry:=set_locals ls(dec_clock caught))in *;intros a Watch;rewrite(f_equal (@memory 64 F) End:memory t=memory u).
exact(eq_trans(caught_observed entry u ev rec err v Mz Fr Gap (proj1 Lz) Arg Body a Watch)(Before a Watch)).
Qed.

Definition allocated_launch_head {F}(start s:state 64 F):=exists ev rec tail root stack,
executing_stack_state s ev rec /\nested_frames root stack ((ev,rec)::tail) /\
spill_chain s ev rec ((ev,rec)::tail) /\launch_chain start s root rec stack.
End Qz13e7.

Module Qz13e8.
Import Qz12c.
Import Base Classical.
Import panLang.
Import panSem panProps.
Import ffi.
Import Ast.
Import finite_map.
Import string.
Import mlstring.
Import words.
Import SourceSemantics Parameters.
Import Qz15 Qzede Qz95c Qz7ca Qz257 Qz37d Qz312 Qz2df Qz1d0 Qz1dd Qzd Qzf Qz26 Qz377 Qz45f Qz1e Qz136 Qz33e Qz2c4 Qzd9f Qz1e3 Qza0 Qz207 Qz206.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import Qz13d3 Qz111c Qz782 Qz70 Qzf58 Qz6de.
Import Qz13d4 Qz13e3 Qz13e7 Qzef0 Qz122f Qzf0e Qz2d0 Qz13b8 Qz476 Qz352.

Definition root_operand_placement {F}(s:state 64 F):=forall ev rec,
active_child s ev ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->
placed_stack s ev /\bank_excludes_record s ev rec.

Lemma allocated_root_seed input ctxt s0 k lower head:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz15.entry_call start(lower+1) ->saved_pair_words Qz15.entry_call start(lower+1) ->
reached Qz15.entry_call start driver head ->lower<=clock head+1 ->root_structure head ->
root_operand_placement head ->allocated_launch_head start(initial_frames head).
Proof.
intros D start U P At Time Root Place;pose proof(executing_record_seed input ctxt s0 k lower head D U P At Time Root)as Record.
destruct Root as(ev & rec & E & C & Tag).
destruct(driver_record_geometry input ctxt s0 k lower head ev rec D U P At Time E C)as(Fr & Floor & Gap).
destruct(Place ev rec E C)as(Stack & Bank).
pose proof(installed_frame_words input ctxt s0 k Qz15.entry_call driver head (strlit "evm_empty") D At (or_introl eq_refl))as Empty.
exists ev,rec,[],rec,[];split.
- split;[exact(conj E(conj C(conj Empty Stack)))|exact(conj Bank Record)].
- split;[now constructor|split;constructor;exact Tag].
Qed.




Definition allocated_driver_prefixes {F}(start:state 64 F):=forall lower,
unpaired_releases_from Qz15.entry_call start(lower+1) ->saved_pair_words Qz15.entry_call start(lower+1) ->
forall head x,reached Qz15.entry_call start driver head ->Qzf58.driver_prefix head x ->
enters_loop frame_guard x=true ->lower+1<=clock x ->allocated_launch_head start x.




Lemma allocated_prefix_records {F}(start:state 64 F):allocated_driver_prefixes start ->
forall lower,unpaired_releases_from Qz15.entry_call start(lower+1) ->saved_pair_words Qz15.entry_call start(lower+1) ->
executing_record_steps start(lower+1).
Proof.
intros All lower U P head x y At Past On Step Active Time _.
destruct(All lower U P head y At (prefix_next head x y Past On Step) Active Time)
as(ev & rec & tail & root & stack & (_ & _ & Record) & _);exact Record.
Qed.
End Qz13e8.

Module Qz13e9.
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
Import Qzf0d.
Import Qzf1a Qzf15.
Import Qzf1d Qzf56 Qzf55.
Import Qz122e Qz377 Qz9c Qz362 Qz37d Qzda1 Qzf0e Qz965 Qz4f8 Qz36b.
Import Qz122f Qz13d9 Qz274 Qz203 Qzb4.
Definition suspended_stack_state {F}(s:state 64 F) child rec parent:=
startup_stack s child rec /\bank_excludes_record s child rec /\holds(suspended_output parent rec)(memory s).
Lemma stack_state_data {F}(s t:state 64 F) child rec parent:
memory_globals t=memory_globals s ->suspended_stack_state s child rec parent ->suspended_stack_state t child rec parent.
Proof.
intros Eq (Stack & Bank & P);split;[exact(startup_stack_data s t child rec Eq Stack)|split;[exact(bank_exclusion_data s t child rec Eq Bank)|now rewrite(f_equal fst Eq:memory t=memory s)]].
Qed.
Lemma suspended_exception {F}(s t:state 64 F)child rec parent err rv:
mapped s ->frame_record child ->frame_record parent ->w2n rec+104<=w2n child ->w2n child+280<=w2n parent ->
suspended_stack_state s child rec parent ->has_word s(strlit "err")err ->
evaluate(exception_fn,s)=(Some(panSem.Return rv),t) ->suspended_stack_state t child rec parent.
Proof.
intros M Fc Fp Gap Above ((Ev & Cur & Empty & Pl) & (base & cap & top & B & C & T & Geo) & P) Err Run.
assert(Cells:handler_frame_cells child)by(apply constructor_cells;rewrite <-(proj2 M);apply(scalar_frame_access s child _ M Fc);[lia|reflexivity|lia|reflexivity]).
assert(Keep:forall addr,handler_outside child rec addr ->memory t addr=memory s addr)by(intros addr Away;exact(proj2(proj2(mapped_handler_cell s t child rec err rv addr (memory s addr) M Empty (conj Ev(conj Cur eq_refl)) Gap Cells Away Err Run)))).
split;[exact(exception_stack_placement s t child rec err rv M Empty Ev Fc Cur Gap Pl Err Run)|split;[|exact(suspended_output_frame s t child parent rec Fp Fc Gap Above Keep P)]].
assert(H:forall i,List.In i [8;232] ->gas_cell t child i=gas_cell s child i).
{ intros i I;apply Keep;split.
- intros j J Eq;apply offset_equal in Eq;destruct I as[<-|[<-|[]]], J as[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]];try discriminate Eq;reflexivity.
- pose proof(proj1 Cells)as Roof;intro Eq;apply(f_equal w2n)in Eq;destruct I as[<-|[<-|[]]];rewrite !frame_slot_offset in Eq by lia;lia. }
assert(Key:FLOOKUP(globals t)(strlit "scratch_ptr")=FLOOKUP(globals s)(strlit "scratch_ptr")).
{ refine(run_keeps_key _ (fun f=>bool_decide(f=strlit "refill_frame_state_gas")||bool_decide(f=strlit "frame_halt")) _ (exception_fn,s)(proj1 M) _ _ _ Run);vm_compute;reflexivity. }
exists base,cap,top;rewrite !H by(cbn;auto);now rewrite Key.
Qed.
Theorem suspended_stack_frame_call {F}(s t:state 64 F)child rec parent op fuel:
opcode_effect_check stack_effect fuel op=true ->eval s frame_opcode_fetch=Some(ValWord op) ->
mapped s ->frame_record child ->frame_record parent ->w2n rec+104<=w2n child ->w2n child+280<=w2n parent ->
suspended_stack_state s child rec parent ->evaluate(frame_dispatch_call,s)=(None,t) ->suspended_stack_state t child rec parent.
Proof.
intros Check Fetch M Fc Fp Gap Above (Stack & Bank & P) Call;set(en:=dispatch_entry s op).
assert(Action:forall z r,evaluate(dispatcher,en)=(r,z) ->finish_or_error r ->suspended_stack_state z child rec parent).
{ intros z r Run Flow;unfold opcode_effect_check in Check;destruct(dispatch_route op dispatcher)as[[cost[leaf|]]|]eqn:R;try discriminate Check.
destruct(dispatch_route_sound _ _ _ R en eq_refl)as(_ & Same & _);rewrite Same in Run.
apply(suspended_phrase_flow leaf en z child rec parent fuel r Check M Fc Fp Gap Above Stack Bank P Run);destruct r as[[| | | |rv|tag ex|evt]|];exact Flow ||contradiction. }
destruct(source_work_total statement_steps frame_dispatch_call s)as(k & W).
destruct(frame_call_execution s t op k (proj1 M) Fetch Call W)as(z & j & J & [(rv & Run & -> & _)|(exn & h & Run & Handler & H & _)]).
- exact(Action z _ Run Logic.I).
- pose proof(Action z _ Run eq_refl)as Live;pose proof(mapped_preserved _ en _ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in * end.
destruct(caught_handler_body caught t exn (proj1 Mz) eq_refl Handler)as(err & ls & u & v & _ & Arg & Body & End).
set(entry:=set_locals ls(dec_clock caught))in *;apply(stack_state_data u t child rec parent (f_equal (@memory_globals _)End)).
exact(suspended_exception entry u child rec parent err v Mz Fc Fp Gap Above Live Arg Body).
Qed.
End Qz13e9.

Module Qz13ea.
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
Import Qzf15.
Import Qzf17 Qz504 Qz500 Qz6f3 Qz502 Qz1ee Qzd5 Qzf18 Qzb4 Qz506.
Import Qz13e9 Qz13d9 Qz122e Qzf0e Qz122f.
Lemma suspended_stack_high_data {F}(s t:state 64 F)ev rec parent:
frame_record ev ->frame_record parent ->w2n rec+104<=w2n ev ->w2n ev+280<=w2n parent ->
globals t=globals s ->(forall addr,w2n rec<=w2n addr ->memory t addr=memory s addr) ->
suspended_stack_state s ev rec parent ->suspended_stack_state t ev rec parent.
Proof.
intros (Lo & Roof & _) (_ & RoofP & _) Gap Above Gl Mem ((V & C & B & Stack) & Bank & Packet).
change(w2n ev+280<=2965299200)in Roof;change(w2n parent+280<=2965299200)in RoofP.
assert(Upper:forall i,i<=232 ->gas_cell t ev i=gas_cell s ev i).
{ intros i Small;unfold gas_cell;apply Mem;rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia. }
split;[|split].
- split;[unfold active_child;now rewrite Gl|split;[now rewrite Gl|split;[unfold empty_word in *;now rewrite Gl|]]].
destruct Stack as(base & h & cap & fp & top & Facts);exists base,h,cap,fp,top;rewrite !Upper by lia;now rewrite Gl.
- destruct Bank as(base & cap & top & Facts);exists base,cap,top;rewrite (Upper 8 ltac:(lia)),(Upper 232 ltac:(lia)),Gl;exact Facts.
- eapply holds_local;[|exact Packet].
intros addr [(i & I & ->)|(i & I & ->)];apply Mem;destruct I as[<-|[<-|I]];try destruct I as[<-|[]];try contradiction;rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
Theorem suspended_immediate_suffix {F}(s t:state 64 F)ev rec parent hp nbytes r:
mapped s ->frame_record ev ->frame_record parent ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->w2n ev+280<=w2n parent ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=w2n heap_limit ->has_word s(strlit "nbytes")nbytes ->w2n nbytes<=32 ->
suspended_stack_state s ev rec parent ->evaluate(immediate_suffix,s)=(r,t) ->finish_or_error r ->
suspended_stack_state t ev rec parent.
Proof.
intros M Fr Fp Low Gap Above Hp Hi Arg Size Live Run Good.
assert(Buf:exists (x last:state 64 F),be x=be s /\mapped x /\memory x=memory s /\globals x=globals s |+ (strlit "heap_ptr",ValWord(heap_next hp(n2w 32))) /\
has_word x(strlit "mark")hp /\has_word x(strlit "tmp")hp /\has_word x(strlit "nbytes")nbytes /\
w2n hp+32<=w2n heap_limit /\evaluate(immediate_buffer,x)=(r,last) /\memory_globals t=memory_globals last).
{ destruct r as[[| | | |v|tag ex|evt]|];try contradiction;[exact(immediate_buffer_allocated_order s t hp nbytes v M Hp Hi Arg Run)|change(tag=strlit "EvmErr")in Good;subst tag;exact(immediate_alloc_exception_order s t hp nbytes ex M Hp Hi Arg Run)]. }
destruct Buf as(x & last & Bx & Mx & Mem & Gx & Mk & Tmp & Nbytes & Fit & Buf & End).
assert(Tail:exists u z,be u=be x /\mapped u /\globals u=globals x |+ (strlit "heap_ptr",ValWord hp) /\unchanged_around_bytes x u(w2n hp)(w2n nbytes) /\evaluate(immediate_push_end,u)=(r,z) /\memory_globals last=memory_globals z).
{ destruct r as[[| | | |v|tag ex|evt]|];try contradiction;[exact(immediate_buffer_return_order x last hp nbytes hp v Mx Tmp Nbytes Mk Size ltac:(pose proof(w2n_lt heap_limit);lia) Buf)|change(tag=strlit "EvmErr")in Good;subst tag;exact(immediate_buffer_exception_order x last hp nbytes hp ex Mx Tmp Nbytes Mk Size ltac:(pose proof(w2n_lt heap_limit);lia) Buf)]. }
destruct Tail as(u & z & Bu & Mu & Gu & Outside & Tail & Last).
assert(Gl:globals u=globals s)by(rewrite Gu,Gx,FUPDATE_EQ;apply fmap_eq_flookup;intro key;rewrite FLOOKUP_UPDATE;destruct(decide _)as[E|];[subst key;symmetry;exact Hp|reflexivity]).
assert(Lu:suspended_stack_state u ev rec parent).
{ apply(suspended_stack_high_data s u ev rec parent Fr Fp Gap Above Gl);[|exact Live].
intros addr High;rewrite Outside;[now rewrite Mem|right;change(w2n heap_limit)with scratchStart in Fit;lia]. }
destruct Lu as(Stack & Bank & Packet);apply(stack_state_data z t ev rec parent (eq_trans End Last)).
apply(suspended_phrase_flow immediate_push_end u z ev rec parent 2 r immediate_tail_checked Mu Fr Fp Gap Above Stack Bank Packet Tail).
destruct r;exact Good ||exact Logic.I.
Qed.
End Qz13ea.

Module Qz13eb.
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
Import Qzf15.
Import Qzf17 Qz504 Qz500 Qz6f3 Qz502 Qz1ee Qzd5 Qzf18 Qzb4 Qz506.
Import Qz13e9 Qz13d9 Qz122e Qzf0e Qz122f.
Import Qz13e3 Qz13e0 Qz13d3 Qz769.
Lemma executing_stack_high_data {F}(s t:state 64 F)ev rec:
frame_record ev ->w2n rec+104<=w2n ev ->
globals t=globals s ->(forall addr,w2n rec<=w2n addr ->memory t addr=memory s addr) ->
executing_stack_state s ev rec ->executing_stack_state t ev rec.
Proof.
intros (Lo & Roof & _) Gap Gl Mem ((V & C & B & Stack) & Bank & Packet).
change(w2n ev+280<=2965299200)in Roof.
assert(Upper:forall i,i<=232 ->gas_cell t ev i=gas_cell s ev i).
{ intros i Small;unfold gas_cell;apply Mem;rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia. }
split;[|split].
- split;[unfold active_child;now rewrite Gl|split;[now rewrite Gl|split;[unfold empty_word in *;now rewrite Gl|]]].
destruct Stack as(base & h & cap & fp & top & Facts);exists base,h,cap,fp,top;rewrite !Upper by lia;now rewrite Gl.
- destruct Bank as(base & cap & top & Facts);exists base,cap,top;rewrite (Upper 8 ltac:(lia)),(Upper 232 ltac:(lia)),Gl;exact Facts.
- destruct Packet as(ev' & rec' & E & R & Fr & Bound & G & Valid).
unfold active_child in V,E;rewrite V in E;injection E as <-;rewrite C in R;injection R as <-.
exists ev,rec;unfold active_child;rewrite Gl;split;[exact V|split;[exact C|split;[exact Fr|split;[exact Bound|split;[exact G|]]]]].
assert(K:forall off,off<64 ->gas_cell t rec off=gas_cell s rec off).
{ intros off Small;apply Mem;rewrite frame_slot_offset by(pose proof(w2n_lt ev);lia);lia. }
destruct Valid as[Tag|Safe];[left;now rewrite K by lia|right];unfold load_table in *.
change(saved_words_check(theWord(gas_cell t rec 48))(theWord(gas_cell t rec 56))=true);now rewrite !K by lia.
Qed.
Import Qz13e7 Qz13e1 Qz13e2.
Theorem executing_immediate_suffix {F}(s t:state 64 F)ev rec hp nbytes r:
mapped s ->frame_record ev ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=w2n heap_limit ->has_word s(strlit "nbytes")nbytes ->w2n nbytes<=32 ->
executing_stack_state s ev rec ->evaluate(immediate_suffix,s)=(r,t) ->finish_or_error r ->
executing_stack_state t ev rec /\observed_equal s t ev rec.
Proof.
intros M Fr Low Gap Hp Hi Arg Size Live Run Good.
assert(Buf:exists (x last:state 64 F),be x=be s /\mapped x /\memory x=memory s /\globals x=globals s |+ (strlit "heap_ptr",ValWord(heap_next hp(n2w 32))) /\
has_word x(strlit "mark")hp /\has_word x(strlit "tmp")hp /\has_word x(strlit "nbytes")nbytes /\
w2n hp+32<=w2n heap_limit /\evaluate(immediate_buffer,x)=(r,last) /\memory_globals t=memory_globals last).
{ destruct r as[[| | | |v|tag ex|evt]|];try contradiction;[exact(immediate_buffer_allocated_order s t hp nbytes v M Hp Hi Arg Run)|change(tag=strlit "EvmErr")in Good;subst tag;exact(immediate_alloc_exception_order s t hp nbytes ex M Hp Hi Arg Run)]. }
destruct Buf as(x & last & Bx & Mx & Mem & Gx & Mk & Tmp & Nbytes & Fit & Buf & End).
assert(Tail:exists u z,be u=be x /\mapped u /\globals u=globals x |+ (strlit "heap_ptr",ValWord hp) /\unchanged_around_bytes x u(w2n hp)(w2n nbytes) /\evaluate(immediate_push_end,u)=(r,z) /\memory_globals last=memory_globals z).
{ destruct r as[[| | | |v|tag ex|evt]|];try contradiction;[exact(immediate_buffer_return_order x last hp nbytes hp v Mx Tmp Nbytes Mk Size ltac:(pose proof(w2n_lt heap_limit);lia) Buf)|change(tag=strlit "EvmErr")in Good;subst tag;exact(immediate_buffer_exception_order x last hp nbytes hp ex Mx Tmp Nbytes Mk Size ltac:(pose proof(w2n_lt heap_limit);lia) Buf)]. }
destruct Tail as(u & z & Bu & Mu & Gu & Outside & Tail & Last).
assert(Gl:globals u=globals s)by(rewrite Gu,Gx,FUPDATE_EQ;apply fmap_eq_flookup;intro key;rewrite FLOOKUP_UPDATE;destruct(decide _)as[E|];[subst key;symmetry;exact Hp|reflexivity]).
assert(Lu:executing_stack_state u ev rec).
{ apply(executing_stack_high_data s u ev rec Fr Gap Gl);[|exact Live].
intros addr High;rewrite Outside;[now rewrite Mem|right;change(w2n heap_limit)with scratchStart in Fit;lia]. }
assert(Flow:launch_flow r)by(destruct r;exact Good ||exact Logic.I).
pose proof(stack_phrase_cells immediate_push_end u z ev rec 2 r immediate_tail_checked Mu Fr Gap Lu Tail Flow)as Cells.
destruct Lu as(Stack & Bank & Packet);split.
- apply(executing_stack_data z t ev rec (eq_trans End Last)).
exact(executing_stack_phrase immediate_push_end u z ev rec 2 r immediate_tail_checked Mu Fr Stack Bank Packet Tail Flow).
- intros addr (Watch & _);rewrite(f_equal fst (eq_trans End Last):memory t=memory z), (Cells addr Watch).
rewrite Outside;[now rewrite Mem|right];change(w2n heap_limit)with scratchStart in Fit.
destruct Watch as[(off & Small & ->)|HiAddr];[rewrite frame_slot_offset by(pose proof(w2n_lt ev);lia)|];lia.
Qed.

Import Qz11 Qz166 Qz6eb Qz6ec Qz6f5.
Import Qz257 Qzf0e Qz13e9 Qz13d9 Qz13ea Qzf1a Qzf1d Qz274 Qz203.
Lemma executing_immediate_body {F}(s t:state 64 F)ev rec hp nbytes r:
mapped s ->frame_record ev ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->
FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=w2n heap_limit ->has_word s(strlit "nbytes")nbytes ->w2n nbytes<=32 ->
executing_stack_state s ev rec ->evaluate(function_body guestFn_op_push,s)=(r,t) ->finish_or_error r ->executing_stack_state t ev rec /\observed_equal s t ev rec.
Proof.
intros M Fr Low Gap Hp Hi Arg Size (Stack & Bank & Packet) Run Good;rewrite(immediate_charge_selected s nbytes Arg)in Run.
change(evaluate(Seq(push_charge nbytes)immediate_suffix,s)=(r,t))in Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(push_charge nbytes,s))as[[ex|]u]eqn:E in Run.
- injection Run as <- <-;split.
+ exact(executing_stack_phrase (push_charge nbytes) s u ev rec 1 _ (push_charge_checked nbytes) M Fr Stack Bank Packet E Good).
+ intros addr (W & _);exact(stack_phrase_cells _ s u ev rec 1 _ (push_charge_checked nbytes) M Fr Gap (conj Stack(conj Bank Packet)) E Good addr W).
- pose proof(executing_stack_phrase (push_charge nbytes) s u ev rec 1 _ (push_charge_checked nbytes) M Fr Stack Bank Packet E Logic.I)as Lu.
pose proof(stack_phrase_cells _ s u ev rec 1 _ (push_charge_checked nbytes) M Fr Gap (conj Stack(conj Bank Packet)) E Logic.I)as Before.
assert(A:has_word u(strlit "nbytes")nbytes)by(unfold has_word;rewrite(discard_call_locals s u _ _ E);exact Arg).
assert(Ptr:FLOOKUP(globals u)(strlit "heap_ptr")=FLOOKUP(globals s)(strlit "heap_ptr")).
{ refine(run_keeps_key _ (fun f=>bool_decide(f=strlit "charge_gas")) _ (push_charge nbytes,s)(proj1 M) _ _ _ E);vm_compute;reflexivity. }
destruct(executing_immediate_suffix u t ev rec hp nbytes r (mapped_preserved _ _ _ _ E M) Fr Low Gap (eq_trans Ptr Hp) Hi A Size Lu Run Good)as(Next & After);split;[exact Next|].
intros addr W;exact(eq_trans(After addr W)(Before addr(proj1 W))).
Qed.
Theorem executing_immediate_dispatch {F} b (s t:state 64 F)ev rec hp r:
95<=b<=127 ->has_word s(strlit "op")(n2w b) ->mapped s ->frame_record ev ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=w2n heap_limit ->
executing_stack_state s ev rec ->evaluate(dispatcher,s)=(r,t) ->finish_or_error r ->
executing_stack_state t ev rec /\observed_equal s t ev rec.
Proof.
intros Range O M Fr Low Gap Hp Hi Live Run Good;pose proof(push_byte_route b Range)as L.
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
destruct(executing_immediate_body en u ev rec hp _ result M Fr Low Gap Hp Hi A Size Live Body G)as(Next & Keep).
split;[exact(executing_stack_data u t ev rec End Next)|intros addr W;rewrite(f_equal fst End:memory t=memory u);exact(Keep addr W)].
Qed.
Theorem executing_placed_byte_frame {F}(s t:state 64 F)ev rec hp b:
placed_byte_check b=true ->eval s frame_opcode_fetch=Some(ValWord(n2w b)) ->mapped s ->frame_record ev ->
scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=w2n heap_limit ->executing_stack_state s ev rec ->
evaluate(frame_dispatch_call,s)=(None,t) ->executing_stack_state t ev rec /\observed_equal s t ev rec.
Proof.
intros Test Fetch M Fr Low Gap Hp Hi Live Call;apply Bool.orb_true_iff in Test as[Imm|Static].
2:{ exact(conj(executing_stack_frame_call s t ev rec _ 3 Static Fetch M Fr Gap Live Call)(checked_frame_observed s t ev rec _ 3 Static Fetch M Fr Gap Live Call)). }
apply Bool.andb_true_iff in Imm as(A & B);apply N.leb_le in A,B.
set(en:=dispatch_entry s (n2w b)).
assert(Transfer:forall z r,evaluate(dispatcher,en)=(r,z) ->finish_or_error r ->executing_stack_state z ev rec /\observed_equal s z ev rec).
{ intros z r Run Good;exact(executing_immediate_dispatch b en z ev rec hp r (conj A B) eq_refl M Fr Low Gap Hp Hi Live Run Good). }
destruct(source_work_total statement_steps frame_dispatch_call s)as(k & W).
destruct(frame_call_execution s t (n2w b) k (proj1 M) Fetch Call W)as(z & j & J & [(rv & Run & -> & _)|(exn & h & Run & Handler & H & _)]).
- exact(Transfer z _ Run Logic.I).
- destruct(Transfer z _ Run eq_refl)as(Lz & Before);pose proof(mapped_preserved _ en _ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in * end.
destruct(caught_handler_body caught t exn (proj1 Mz) eq_refl Handler)as(err & ls & u & v & _ & Arg & Body & End).
set(entry:=set_locals ls(dec_clock caught))in *;split.
+ apply(executing_stack_data u t ev rec (f_equal (@memory_globals _)End));exact(executing_stack_exception entry u ev rec err v Mz Fr Gap Lz Arg Body).
+ intros addr Watch;rewrite(f_equal (@memory 64 F)End:memory t=memory u);exact(eq_trans(caught_observed entry u ev rec err v Mz Fr Gap (proj1 Lz) Arg Body addr Watch)(Before addr Watch)).
Qed.
Lemma executing_stack_floor {F}(s:state 64 F) ev rec:
executing_stack_state s ev rec ->scratchStart<=w2n rec.
Proof.
intros((_ & _ & _ & base & height & cap & fp & top & _ & _ & _ & _ & _ & _ & _ & T & _ & Low & Gap & _) & (b & c & top' & _ & _ & T' & Below & _) & _).
rewrite T in T';injection T' as <-;lia.
Qed.
End Qz13eb.

Module Qz13ec.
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

Import Qz7da Qz7d9 Qz7b1.
Import Qz1e3 Qz7db Qz7ee Qz7ef Qz7e9 Qz5bd Qz19f Qz1c0 Qz1b6 Qz1a0.
Import Qz7f0 Qz7f2 Qz7f1 Qza0.
Import Qz7f3 Qz51e Qz5da Qz432.
Import Qz5bf Qz5be Qz55b.
Import alignment.
Import Qz7f4 Qz7f5 Qz382.
Import Qz5c9.
Import Qz7f6 Qz525 Qz5c7.

Import Qz7fc Qz7fb.

Import Qz7fd Qz802.
Local Abbreviation union_body := (function_body guestFn_htab_union_into).
Local Abbreviation setter := (function_body guestFn_htab_set).
Import Qz803 Qz81b Qz819 Qz818.
Import Qz81c Qz19a Qz1bd Qz80b.
Import Qz81d Qz195 Qz531 Qz198 Qz537 Qz570 Qz595 Qz559 Qz545 Qz591 Qz52e Qz12c.
Import Qz81e Qz9a4 Qz839.
Import Qz817 Qz81a.
Import Qz9a5.

Import Qz83c Qz525 Qz81f.


Import Qz9a7 Qz822.
Import Qz9a8 Qz2c1.
Import Qz9aa Qz829 Qz82b.
Local Abbreviation optional_tail:=(after_account_mark(function_body guestFn_get_account_optional)).
Local Abbreviation pre:=(function_body guestFn_get_pre_state_account_optional).
Import Qz9a9 Qz1e2.
Import Qz9cc Qz1d1.
Local Abbreviation record_call:=(Call(Some(None,None))(strlit "record_pre_state_read")[Var Local(strlit "addr")]:prog 64).
Import Qz7f8 Qz7b2.
Local Abbreviation storage_get := (function_body guestFn_get_pre_tx_storage).
Definition after_storage_mark := match storage_get with DecCall _ _ _ _ (Seq _ (Seq _ q)) => q | _ => Skip end.
Lemma storage_lookup_return_frame {F}(s t:state 64 F) v:code s=guest_table ->
evaluate(function_body guestFn_stor_lookup,s)=(Some(panSem.Return v),t) ->state_frame t=state_frame s.
Proof.
intros C Run;set (p:=function_body guestFn_stor_lookup) in *.
refine(checked_normal_frame_control p s (fun st=>st=state_frame s) C (fun _=>false)
(fun f=>bool_decide(f=strlit "htab_get")) _ ltac:(intros q H;discriminate H) p eq_refl s t _ (reached_root _ _) Run I eq_refl).
intros f vs q ls rt H L entry finish r At E Initial;apply bool_decide_spec in H;subst f.
lookup_merge_table_body L (function_body guestFn_htab_get).
rewrite(get_return_frame entry finish r (path_code _ _ C _ _ At) E);exact Initial.
Qed.
Theorem storage_lookup_frame_reached_read {F} root (start s t:state 64 F) addr val:
reached root start storage_get s ->code s=guest_table ->has_word s(strlit "addr")addr ->
evaluate(storage_get,s)=(Some(panSem.Return val),t) ->
state_frame t=state_frame s \/exists en fin before last rv,
reached root start (function_body guestFn_record_pre_state_read) en /\state_frame en=state_frame s /\has_word en(strlit "addr")addr /\
evaluate(function_body guestFn_record_pre_state_read,en)=(Some(panSem.Return rv),fin) /\
state_frame before=state_frame fin /\has_word before(strlit "addr")addr /\
reached root start after_storage_mark before /\evaluate(after_storage_mark,before)=(Some(panSem.Return val),last) /\state_frame t=state_frame last.
Proof.
intros At C Key Run.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Run)as(vs & p & ls & rt & v & mid & last & A & L & Get & Tail & ->).
destruct(returning_binding _ _ _ _ _ _ _ _ _ _ At Run)as(vs1 & b1 & ls1 & rt1 & v1 & mid1 & last1 & A1 & L1 & ReachEntry & Get1 & Post & Tail1).
rewrite A in A1;injection A1 as <-;rewrite L in L1;injection L1 as <- <- <-;rewrite Get in Get1;injection Get1 as <- <-.
assert(D:FLOOKUP guest_table(strlit "stor_lookup")=Some([(strlit "outer",One);(strlit "addr",One);(strlit "key",One)],(function_body guestFn_stor_lookup,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ C D L)as ->.
lazymatch type of Get with evaluate(_,?st)=_=>pose proof(storage_lookup_return_frame st mid v C Get)as Frame end.
lazymatch type of Tail with evaluate(_,?st)=_=>set(after:=st)in * end.
assert(K:has_word after(strlit "addr")addr)by(unfold after,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Key).
change(evaluate(Seq(If(Cmp NotEqual(RField 0(Var Local(strlit "v")))(Const(n2w 0)))(panLang.Return(panLang.Load (Comb[One;One;One;One])(RField 1(Var Local(strlit "v")))))Skip)(Seq record_call after_storage_mark),after)=(Some(panSem.Return val),last))in Tail.
rewrite evaluate_eqn in Tail;cbn[evaluate_body]in Tail;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in Tail;cbn[evaluate_body]in Tail.
destruct(eval after (Cmp NotEqual(RField 0(Var Local(strlit "v")))(Const(n2w 0))))as[[[w]| |]|]eqn:W;try discriminate Tail.
destruct(negb _)eqn:Zero in Tail.
- rewrite(evaluate_eqn(panLang.Return _))in Tail;cbn[evaluate_body]in Tail;destruct(eval after _)as[x|]in Tail;try discriminate Tail;destruct(_ <=? 32)in Tail;try discriminate Tail;injection Tail as _ <-;left;exact Frame.
- change(evaluate(Seq record_call after_storage_mark,after)=(Some(panSem.Return val),last))in Tail.
destruct(returning_sequence record_call _ _ _ _ eq_refl Tail)as(before & Mark & End).
assert(SeqVisit:reached root start (Seq record_call after_storage_mark) after).
{ eapply reached_child;[exact Post|apply seq_right_run;rewrite evaluate_eqn;cbn[evaluate_body];rewrite W,Zero;reflexivity]. }
assert(Visit:reached root start after_storage_mark before)by(eapply reached_child;[exact SeqVisit|apply seq_right_run;exact Mark]).
destruct(returning_local_call after before None _ _ Mark)as(pc & l & sh & rv & fin & (vs' & Args & Lookup & Tick) & Body & Exit & Loc).
assert(Enter:Qz1d0.entry_call after (strlit "record_pre_state_read") [Var Local(strlit "addr")] pc l sh)by(exists vs';auto).
cbn[extra.OPT_MMAP eval]in Args;rewrite K in Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "record_pre_state_read")=Some([(strlit "addr",One)],(function_body guestFn_record_pre_state_read,One)))by(vm_compute;reflexivity).
assert(Ca:code after=guest_table)by(change(code mid=guest_table);rewrite(evaluate_code_invariant _ _ _ _ Get);exact C).
unfold lookup_code in Lookup;rewrite Ca,Fn in Lookup;destruct(_ && _)%bool in Lookup;[injection Lookup as <- <- <-|discriminate Lookup].
lazymatch type of Body with evaluate(_,?en)=_=>right;exists en,fin,before,last,rv end.
split;[eapply reached_child;[eapply reached_child;[exact SeqVisit|apply seq_left_run]|eapply called_run;exact Enter]|].
split;[exact Frame|split;[reflexivity|split;[exact Body|split;[exact Exit|split;[unfold has_word;rewrite Loc;exact K|auto]]]]].
Qed.
End Qz13ec.

Module Qz13ed.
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
Import Qz33b Qz82 Qz8a Qz12c.
Import Qz33c Qz1d6 Qz1e2.
Import Qz33d Qzc4.
Import Qz248.
Import Qz7f2 Qz795 Qz13ec.
Definition storage_reader_names:=Eval vm_compute in grow_preparation 18 [strlit "ws_get_storage"].
Definition storage_reader f:=negb(bool_decide(f=strlit "htab_set")) && existsb(fun k=>bool_decide(f=k))storage_reader_names.
Definition cache_free_body:=excludes_site setter_header storage_reader.
Definition cache_body:=function_body guestFn_ws_storage_trie.
Definition cache_call_check(d:funname*(list(varname*shape)*(prog 64*shape))):=bool_decide(fst d=strlit "ws_storage_trie")||excluded_entry setter_header storage_reader d.
Example closed_cache_call_check:forallb cache_call_check(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Example cache_decl:FLOOKUP guest_table(strlit "ws_storage_trie")=Some([(strlit "root",One)],(cache_body,One)).
Proof. vm_compute;reflexivity. Qed.
Lemma cache_table_entry fs f ps b sh:FLOOKUP(FUPDATE_LIST FEMPTY fs)f=Some(ps,(b,sh)) ->forallb cache_call_check fs=true ->
f<>strlit "ws_storage_trie" ->storage_reader f=true ->cache_free_body b=true.
Proof.
intros L T N A;rewrite FLOOKUP_FUPDATE_LIST in L;destruct(ALOOKUP _ _) as [v|] eqn:V;[|discriminate L];injection L as ->.
apply ALOOKUP_In in V;apply List.in_rev in V;rewrite forallb_forall in T;specialize(T _ V).
unfold cache_call_check,excluded_entry in T;cbn [fst snd] in T;rewrite A in T;destruct(bool_decide _) eqn:B;[apply bool_decide_spec in B;contradiction|exact T].
Qed.
Local Opaque guestAst.
Lemma enter_cache_or_safe {F}(s:state 64 F) f args b ls rt:code s=guest_table ->Qz1d0.entry_call s f args b ls rt ->storage_reader f=true ->cache_free_body b=true \/b=cache_body.
Proof.
intros C (vs & _ & L & _) A;destruct(decide(f=strlit "ws_storage_trie")) as [->|N];[right;exact(mapped_body _ _ _ _ _ _ _ _ _ C cache_decl L)|left].
unfold lookup_code in L;rewrite C in L;destruct(FLOOKUP guest_table f) as [[ps [q sh]]|] eqn:D;[|discriminate L];destruct(_ && _)%bool in L;[injection L as <- _ _|discriminate L].
exact(cache_table_entry _ _ _ _ _ D closed_cache_call_check N A).
Qed.
Lemma cache_path_step {F} p (s:state 64 F) q u:code s=guest_table ->child_run p s q u ->cache_free_body p=true ->cache_free_body q=true \/q=cache_body.
Proof.
intros C Step;destruct Step;unfold cache_free_body;cbn [excludes_site];intros Q;try solve[left;exact Q];apply andb_true_iff in Q as [_ Q];try solve[left;exact Q].
- apply andb_true_iff in Q;tauto.
- apply andb_true_iff in Q;tauto.
- apply andb_true_iff in Q;destruct(negb _);tauto.
- apply(enter_cache_or_safe _ _ _ _ _ _ C H);destruct kind as [[dst [[tag [k h]]|]]|];try exact Q;apply andb_true_iff in Q;tauto.
- apply(enter_cache_or_safe _ _ _ _ _ _ C H);apply andb_true_iff in Q;tauto.
- apply andb_true_iff in Q;tauto.
- apply andb_true_iff in Q;tauto.
Qed.
Theorem storage_cache_dominates_setter {F}(start s:state 64 F):code start=guest_table ->
reached after_storage_mark start (function_body guestFn_htab_set) s ->exists en,reached after_storage_mark start cache_body en /\reached cache_body en (function_body guestFn_htab_set) s.
Proof.
intros C R;assert(All:forall p u,reached after_storage_mark start p u ->cache_free_body p=true \/exists en,reached after_storage_mark start cache_body en /\reached cache_body en p u).
{ intros p u Site;induction Site;[left;reflexivity|].
destruct IHSite as [Safe|(en & At & Within)].
- destruct(cache_path_step _ _ _ _ (path_code _ _ C _ _ Site) H Safe) as [S| ->];[left;exact S|right;eexists;split;[eapply reached_child;eassumption|apply reached_root]].
- right;exists en;split;[exact At|eapply reached_child;eassumption]. }
destruct(All _ _ R) as [Bad|Ok];[discriminate Bad|exact Ok].
Qed.
End Qz13ed.

Module Qz13ee.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qz7f1 Qz795 Qz1d5 Qzf Qzd Qz1d0 Qz1dd Qz248 Qz7fa Qzb Qz1e3 Qz12c Qz459.
Open Scope N_scope.
Local Abbreviation body:=(function_body guestFn_merge_tx_into_block).


Definition merge_helpers:=Eval vm_compute in grow_preparation 18 [strlit "htab_union_into";strlit "htab_new";strlit "htab_get";strlit "htab_item";strlit "htab_set"].
Definition merge_helper f:=existsb(fun k=>bool_decide(f=k))merge_helpers.
Definition after_outer:=match declaration_named(strlit "bouter")body with Some(Dec _ _ _ q)=>q|_=>Skip end.
End Qz13ee.

Module Qz13ef.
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
Import Qzf Qzd Qzb Qz1d5 Qz19d Qz96 Qz9d Qz99 Qz2c1 Qzc7 Qz9c Qz89a Qzd5 Qzb1.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Definition remove_last:=Op Sub [loc "n";Const(n2w 1)].
Definition remove_slot i:=Op Add[loc "p";Panop Mul[i;loc "esz"]].
Definition shuffle_last:=If(Cmp NotEqual(loc "i")remove_last)
(copy_call(remove_slot(loc "i"))(remove_slot remove_last)(loc "esz")) Skip.
Definition shorten_list:=Store(Op Add[loc "l";Const(n2w 8)])remove_last.
Definition remove_match:=Seq shuffle_last(Seq shorten_list(panLang.Return(Const(n2w 0)))).
Lemma shuffle_last_frame {F}(s t:state 64 F) data i n width:
code s=guest_table ->has_word s(strlit "p")data ->has_word s(strlit "i")(n2w i) ->has_word s(strlit "esz")(n2w width) ->
i<n ->0<width ->width+32<dimword 64 ->w2n data+n*width<=dimword 64 ->
evaluate(shuffle_last,s)=(None,t) ->
locals t=locals s /\unchanged_around_bytes s t (w2n data)(n*width).
Proof.
intros C P I W Less Pos Small Fit E.
unfold shuffle_last in E;rewrite evaluate_eqn in E;cbn [evaluate_body]in E.
destruct(eval s(Cmp NotEqual(loc "i")remove_last))as[[[test]| | ]|]in E;try discriminate E.
destruct(negb _)in E;[|rewrite(evaluate_eqn Skip)in E;injection E as <-;split;[reflexivity|intros a _;reflexivity]].
assert(D:eval s(remove_slot(loc "i"))=Some(ValWord(data+n2w(i*width))%w)).
{ unfold remove_slot;cbn [eval extra.OPT_MMAP loc];rewrite P,I,W.
change(Some(ValWord(data+((n2w i*n2w width)+n2w 0))%w)=Some(ValWord(data+n2w(i*width))%w));rewrite(proj1 WORD_ADD_0),word_mul_n2w;reflexivity. }
assert(End:(i+1)*width<=n*width)by(apply N.mul_le_mono_r;lia).
assert(Addr:w2n(data+n2w(i*width))%w=w2n data+i*width)by(apply frame_slot_offset;nia).
destruct(copy_call_range s t (remove_slot(loc "i")) (remove_slot remove_last) (loc "esz") _ width C D W Small ltac:(rewrite Addr;nia) E)as(L & Writes).
split;[exact L|intros a [Before|After];apply Writes;rewrite Addr;[left|right];nia].
Qed.
Theorem remove_match_frame {F}(s t:state 64 F) l data i n width ret:
code s=guest_table ->has_word s(strlit "l")l ->has_word s(strlit "p")data ->has_word s(strlit "i")(n2w i) ->
has_word s(strlit "n")(n2w n) ->has_word s(strlit "esz")(n2w width) ->
i<n ->0<width ->width+32<dimword 64 ->w2n data+n*width<=dimword 64 ->
evaluate(remove_match,s)=(Some(panSem.Return ret),t) ->
forall a,a<>(l+n2w 8)%w ->(w2n a+8<=w2n data \/w2n data+n*width<=w2n a) ->memory t a=memory s a.
Proof.
intros C L P I Nn W Less Pos Small Fit E a NotHeader Outside.
destruct(returning_sequence shuffle_last _ s t ret eq_refl E)as(u & Move & Tail).
destruct(shuffle_last_frame s u data i n width C P I W Less Pos Small Fit Move)as(Loc & Frame).
destruct(returning_sequence shorten_list _ u t ret eq_refl Tail)as(z & Store & Exit).
pose proof(return_state _ _ _ _ Exit)as ->.
assert(A:eval u(Op Add[loc "l";Const(n2w 8)])=Some(ValWord(l+n2w 8)%w)).
{ cbn [eval extra.OPT_MMAP loc];rewrite Loc,L;reflexivity. }
assert(V:eval u remove_last=Some(ValWord(n2w n-n2w 1)%w)).
{ unfold remove_last;cbn [eval extra.OPT_MMAP loc];rewrite Loc,Nn;reflexivity. }
destruct(stored_word u z _ _ _ _ A V Store)as(_ & _ & Other).
change(memory z a=memory s a);rewrite Other by exact NotHeader;exact(Frame a Outside).
Qed.
End Qz13ef.

Module Qz13f0.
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
Import Qzf Qzd Qzb Qz1d5 Qz19d Qz96 Qz9d Qz99 Qz2c1 Qzc7 Qz9c Qz89a Qzd5 Qzb1.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qz13ef Qz171 Qzbf Qz22.
Definition row_matches:=Cmp Equal(panLang.Load One(remove_slot(loc "i")))(loc "idx").
Definition remove_step:=Seq(If row_matches remove_match Skip)(Assign Local(strlit "i")(increment(strlit "i")(n2w 1))).
Definition remove_guard:=Cmp Less(loc "i")(loc "n").
Lemma remove_match_exit {F}(s t:state 64 F) r:evaluate(remove_match,s)=(r,t) ->
match r with None|Some panSem.Break|Some panSem.Continue=>False|_=>True end.
Proof.
unfold remove_match;rewrite evaluate_eqn;cbn [evaluate_body];rewrite fix_clock_evaluate.
destruct(evaluate(shuffle_last,s))as[[z|]u]eqn:A.
- intros [= <- <-];pose proof(falls_through_sound shuffle_last eq_refl _ _ _ A)as E;destruct z;simpl in *;auto.
- rewrite evaluate_eqn;cbn [evaluate_body];rewrite fix_clock_evaluate.
destruct(evaluate(shorten_list,u))as[[z|]v]eqn:B.
+ intros [= <- <-];pose proof(falls_through_sound shorten_list eq_refl _ _ _ B)as E;destruct z;simpl in *;auto.
+ rewrite evaluate_eqn;cbn [evaluate_body];intros[= <- <-];exact I.
Qed.
Lemma remove_step_cases {F}(s t:state 64 F)i r:has_word s(strlit "i")(n2w i) ->evaluate(remove_step,s)=(r,t) ->
match r with None=>t=set_var(strlit "i")(ValWord(n2w(i+1)))s
|Some(panSem.Return rv)=>evaluate(remove_match,s)=(Some(panSem.Return rv),t)
|Some panSem.Break|Some panSem.Continue=>False|_=>True end.
Proof.
intros Id E;unfold remove_step in E;rewrite evaluate_eqn in E;cbn [evaluate_body]in E;rewrite fix_clock_evaluate in E.
rewrite(evaluate_eqn(If _ _ _))in E;cbn [evaluate_body]in E.
destruct(eval s row_matches)as[[[w]| | ]|]in E;try solve[injection E as <- <-;exact I].
destruct(negb _)in E.
- destruct(evaluate(remove_match,s))as[[res|]u]eqn:R in E;[|contradiction(remove_match_exit _ _ _ R)].
injection E as <- <-;pose proof(remove_match_exit _ _ _ R)as X;destruct res;cbn in *;auto.
- rewrite(evaluate_eqn Skip)in E;cbn in E.
rewrite evaluate_eqn in E;cbn [evaluate_body]in E;rewrite(increment_eval _ _ _ _ Id)in E.
destruct(is_valid_value _ _ _ _)in E;injection E as <- <-;[rewrite word_add_n2w;reflexivity|exact I].
Qed.

Theorem remove_loop_frame {F}(l data:word 64)n width a:
0<width ->width+32<dimword 64 ->w2n data+n*width<=dimword 64 ->
a<>(l+n2w 8)%w ->(w2n a+8<=w2n data \/w2n data+n*width<=w2n a) ->
forall i(s t:state 64 F)r,i<=n ->code s=guest_table ->has_word s(strlit "l")l ->has_word s(strlit "p")data ->
has_word s(strlit "i")(n2w i) ->has_word s(strlit "n")(n2w n) ->has_word s(strlit "esz")(n2w width) ->
evaluate(While remove_guard remove_step,s)=(r,t) ->(r=None \/ exists rv,r=Some(panSem.Return rv)) ->memory t a=memory s a.
Proof.
intros Pos Small Fit Head Away i s;remember(clock s)as fuel;revert i s Heqfuel;induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0).
intros i s -> t r Le C L P Id Nn W E G.
rewrite evaluate_eqn in E;cbn [evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(eval s remove_guard)as[[[test]| | ]|]eqn:Guard in E;try solve[injection E as <- <-;destruct G as[H|[rv H]];discriminate H].
destruct(negb _)eqn:On in E;[|injection E as <- <-;reflexivity].
assert(Lt:i<n).
{ destruct(N.eq_dec i n)as[->|Ne];[|lia];cbn [remove_guard loc eval]in Guard;rewrite Id,Nn in Guard.
cbn [ValWord word_cmp]in Guard;rewrite word_lt_Zs,Z.ltb_irrefl in Guard;injection Guard as <-;discriminate On. }
destruct(clock s=?0)eqn:Tick in E;[injection E as <- <-;destruct G as[H|[rv H]];discriminate H|apply N.eqb_neq in Tick].
destruct(evaluate(remove_step,dec_clock s))as[[res|]u]eqn:Row in E;
pose proof(remove_step_cases (dec_clock s)u i _ Id Row)as Case.
- destruct res;try contradiction;try solve[injection E as <- <-;destruct G as[H|[rv H]];discriminate H].
injection E as <- <-;eapply(remove_match_frame (dec_clock s)u l data i n width);eassumption.
- pose proof(evaluate_clock _ _ _ _ Row)as Less;change(clock u<=clock s-1)in Less.
change(u=set_var(strlit "i")(ValWord(n2w(i+1)))(dec_clock s)) in Case.
specialize(IH (clock u) ltac:(lia) (i+1) u eq_refl t r ltac:(lia));rewrite Case in IH,E;apply(IH C);try exact E;try exact G;
unfold has_word in *;cbn [set_var set_locals locals dec_clock set_clock];rewrite FLOOKUP_UPDATE;try reflexivity;assumption.
Qed.

Import Qz12c Qzc4 Qz2c0 Qz2bf Qz3b0.
Lemma returning_list_field {F}(s:state 64 F)l off value v:
has_word s(strlit "l")l ->gas_cell s l off=panSem.Word value ->
eval s(header_load(strlit "l")off)=Some v ->v=ValWord value.
Proof.
intros L H E;destruct(scalar_load_word _ _ _ E)as(w & ->).
destruct(local_field_pointer s _ _ w E)as(p & P & Cell);unfold has_word in P;rewrite L in P;injection P as <-;congruence.
Qed.
Theorem builder_remove_list_frame {F}(s t:state 64 F)l data n width ret:
code s=guest_table ->has_word s(strlit "l")l ->has_word s(strlit "esz")(n2w width) ->
gas_cell s l 0=panSem.Word data ->gas_cell s l 8=panSem.Word(n2w n) ->
0<width ->width+32<dimword 64 ->w2n data+n*width<=dimword 64 ->
evaluate(function_body guestFn_bal_list_remove_idx,s)=(Some(panSem.Return ret),t) ->
forall a,a<>(l+n2w 8)%w ->(w2n a+8<=w2n data \/w2n data+n*width<=w2n a) ->memory t a=memory s a.
Proof.
intros C L W D Nn Pos Small Fit E a Head Away.
destruct(returned_decl _ _ _ _ _ _ _ E)as(count & u & Read & Tail & ->).
pose proof(returning_list_field s l 8 (n2w n) count L Nn Read)as ->.
destruct(returned_decl _ _ _ _ _ _ _ Tail)as(p & v & ReadP & Rest & ->).
assert(L1:has_word(set_var(strlit "n")(ValWord(n2w n))s)(strlit "l")l)by(unfold has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact L).
pose proof(returning_list_field _ l 0 data p L1 D ReadP)as ->.
destruct(returned_decl _ _ _ _ _ _ _ Rest)as(i & z & ReadI & Final & ->);injection ReadI as <-.
lazymatch type of Final with evaluate(_,?st)=_=>set(start:=st)in * end.
change(evaluate(Seq(While remove_guard remove_step)(panLang.Return(Const(n2w 0))),start)=(Some(panSem.Return ret),z))in Final.
assert(H:forall u r,evaluate(While remove_guard remove_step,start)=(r,u) ->(r=None \/exists v,r=Some(panSem.Return v)) ->memory u a=memory s a).
{ intros q r Run Flow;apply(remove_loop_frame l data n width a Pos Small Fit Head Away 0 start q r ltac:(lia) C);try assumption;
unfold start,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;try reflexivity;assumption. }
rewrite evaluate_eqn in Final;cbn [evaluate_body]in Final;rewrite fix_clock_evaluate in Final.
destruct(evaluate(While remove_guard remove_step,start))as[[res|]q]eqn:R in Final.
- injection Final as -> ->;apply(H z _ R);right;eauto.
- pose proof(return_state _ _ _ _ Final)as ->;apply(H q _ R);auto.
Qed.
End Qz13f0.

Module Qz13f1.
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
Import Qzf Qzd Qzb Qzc4 Qz12c Qz99 Qz9c Qz9d Qz1c6 Qzb4 Qz129.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import Qz970 Qza2d Qzb0 Qz1e Qz1a0 Qz9b Qz19d Qzd5 Qz13b Qz96 Qzc7 Qz8a.
Import Qz10c1 Qz22.
Theorem growing_builder_list {F}(s t:state 64 F) l hp count width:
mapped s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->width*count*2<dimword 64 ->
has_word s(strlit "esz")(n2w width) ->has_word s(strlit "cap")(n2w count) ->
has_word s(strlit "n")(n2w count) ->has_word s(strlit "l")l ->
evaluate(list_growth,s)=(None,t) ->
gas_cell t l 0=panSem.Word hp /\gas_cell t l 16=panSem.Word(n2w(count*2)) /\
(forall key,FLOOKUP(locals t)key=FLOOKUP(locals s)key) /\w2n hp+width*count*2<=w2n heap_limit /\
forall a,(w2n a+8<=w2n hp \/w2n hp+width*count<=w2n a) ->a<>(l+n2w 0)%w ->a<>(l+n2w 16)%w ->memory t a=memory s a.
Proof.
intros M Hp Limit Size Es Cap N L Run.
cbv[list_growth function_body guestFn_lst_push body]in Run.
lazymatch type of Run with evaluate(DecCall _ _ _ [?e] ?tail,_)=_ =>
assert(A:eval s e=Some(ValWord(n2w(width*count*2))))by(cbn[eval extra.OPT_MMAP];rewrite Es,Cap;change(Some(ValWord((((n2w width:word 64)*n2w count)*n2w 2)%w))=Some(ValWord(n2w(width*count*2))));now rewrite !word_mul_n2w);
destruct(normal_allocate_binding s t _ e tail _ hp M Hp Limit A Run)as(b & fin & Mb & Lb & Mem & H & Room & Hi & Tail & Mt & _ & _ & End)
end.
rewrite w2n_n2w in Room;rewrite N.mod_small in Room by exact Size.
destruct(seq_done _ _ _ _ Tail)as(u & Copy & Stores);destruct(seq_done _ _ _ _ Stores)as(v & Put & SetCap).
assert(B:has_word b(strlit "np")hp /\has_word b(strlit "esz")(n2w width) /\has_word b(strlit "n")(n2w count) /\has_word b(strlit "cap")(n2w count) /\has_word b(strlit "l")l)by(unfold has_word;rewrite Lb,!FLOOKUP_UPDATE;auto).
destruct B as(Np & Esb & Nb & Cb & Lb').
lazymatch type of Copy with evaluate(Call _ _ [?dst;?src;?len],_)=_ =>
assert(Len:eval b len=Some(ValWord(n2w(width*count))))by(cbn[eval extra.OPT_MMAP];rewrite Esb,Nb;change(Some(ValWord(((n2w width:word 64)*n2w count)%w))=Some(ValWord(n2w(width*count))));now rewrite word_mul_n2w);
destruct(copy_call_range b u dst src len hp (width*count) (proj1 Mb) Np Len ltac:(change(w2n(heap_next hp(n2w(width*count*2)))<=2952790016)in Hi;change(dimword 64)with 18446744073709551616;lia) ltac:(pose proof(w2n_lt heap_limit);lia) Copy)as(Loc & Keep)
end.
assert(Lu:has_word u(strlit "l")l)by(unfold has_word;now rewrite Loc).
assert(Npu:has_word u(strlit "np")hp)by(unfold has_word;now rewrite Loc).
destruct(stored_word u v _ (Var Local(strlit "np")) _ hp (increment_eval u _ l (n2w 0) Lu) Npu Put)as(_ & Base & Other).
pose proof(proj1(store_keeps_bindings _ _ _ _ Put))as Lv.
assert(Lv':has_word v(strlit "l")l)by(unfold has_word;now rewrite Lv,Loc).
assert(Cv:has_word v(strlit "cap")(n2w count))by(unfold has_word;now rewrite Lv,Loc).
lazymatch type of SetCap with evaluate(Store _ ?e,_)=_ =>
assert(Val:eval v e=Some(ValWord(n2w(count*2))))by(cbn[eval extra.OPT_MMAP];rewrite Cv;change(Some(ValWord(((n2w count:word 64)*n2w 2)%w))=Some(ValWord(n2w(count*2))));now rewrite word_mul_n2w);
destruct(stored_word _ _ _ _ _ _ (increment_eval v _ l (n2w 16) Lv') Val SetCap)as(_ & NewCap & OtherCap)end.
split;[unfold gas_cell;rewrite Mt,OtherCap;[exact Base|intro Eq;apply WORD_EQ_ADD_LCANCEL in Eq;discriminate]|split;[unfold gas_cell;now rewrite Mt|]].
split.
- intro key;rewrite End;unfold leave_local;cbn[locals set_locals];rewrite FLOOKUP_pan_res_var_thm,(proj1(store_keeps_bindings _ _ _ _ SetCap)),Lv,Loc,Lb,FLOOKUP_UPDATE;repeat destruct(decide _);congruence.
- split;[lia|intros a Side NotBase NotCap;rewrite Mt,OtherCap,Other by assumption;rewrite Keep by exact Side;now rewrite Mem].
Qed.
End Qz13f1.

Module Qz13f2.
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
Import Qzf Qzd Qzb Qzc4 Qz12c Qz99 Qz9c Qz9d Qz1c6 Qzb4 Qz129.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import Qz970 Qza2d Qzb0 Qz1e Qz1a0 Qz9b Qz19d Qzd5 Qz13b Qz96 Qzc7 Qz8a.
Import Qz10c1 Qz2c1.
Import Qz13f1.
Theorem full_builder_slot {F}(s t:state 64 F) l hp count width rv:
mapped s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->width*count*2<dimword 64 ->
has_word s(strlit "l")l ->has_word s(strlit "esz")(n2w width) ->
gas_cell s l 8=panSem.Word(n2w count) ->gas_cell s l 16=panSem.Word(n2w count) ->
evaluate(function_body guestFn_lst_push,s)=(Some(panSem.Return rv),t) ->
rv=ValWord(hp+n2w count*n2w width)%w /\gas_cell t l 0=panSem.Word hp /\gas_cell t l 8=panSem.Word(n2w(count+1)) /\gas_cell t l 16=panSem.Word(n2w(count*2)) /\w2n hp+width*count*2<=w2n heap_limit /\
forall a,(w2n a+8<=w2n hp \/w2n hp+width*count<=w2n a) ->
(forall i,List.In i [0;8;16] ->a<>(l+n2w i)%w) ->memory t a=memory s a.
Proof.
intros M H Lim Room List Size N Cap Run.
set(n:=n2w count:word 64)in *;set(esz:=n2w width:word 64)in *.
destruct(returned_decl _ _ _ _ _ _ _ Run)as(v & z & Read & B & ->).
pose proof(list_field_value s _ l 8 _ _ List N Read)as ->.
set(one:=set_var(strlit "n")(ValWord n)s)in *.
assert(L:has_word one(strlit "l")l)by(unfold one,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact List).
destruct(returned_decl _ _ _ _ _ _ _ B)as(v & last & ReadCap & SeqRun & ->).
pose proof(list_field_value one _ l 16 _ _ L Cap ReadCap)as ->.
lazymatch type of SeqRun with evaluate(_,?en)=_=>set(entry:=en)in SeqRun end.
assert(Bind:has_word entry(strlit "l")l /\has_word entry(strlit "n")n /\has_word entry(strlit "cap")n /\has_word entry(strlit "esz")esz).
{ unfold entry,one,has_word;cbn [locals set_var set_locals];rewrite !FLOOKUP_UPDATE;auto. }
destruct Bind as(Le & Ne & Ce & Se).
lazymatch type of SeqRun with evaluate(Seq ?p ?q,_)=_=>destruct(returning_sequence p q _ _ _ eq_refl SeqRun)as(g & Guard & Tail)end.
rewrite evaluate_eqn in Guard;cbn[evaluate_body eval]in Guard;rewrite Ne,Ce in Guard;cbn[ValWord word_cmp]in Guard.
assert(Low:(n<+n)%w=false)by(rewrite word_lo_w2n,N.ltb_irrefl;reflexivity).
rewrite Low in Guard;cbn iota in Guard.
destruct(growing_builder_list entry g l hp count width M H Lim Room Se Ce Ne Le Guard)as(Data & Cap' & Bindings & Span & Keep).
assert(Lg:has_word g(strlit "l")l /\has_word g(strlit "n")n /\has_word g(strlit "esz")esz)by(unfold has_word;rewrite !Bindings;auto).
destruct Lg as(Lg & Ng & Sg).
destruct(return_after_store _ _ _ _ _ _ Tail)as(u & Put & End).
destruct(stored_word _ _ _ _ _ _ (increment_eval g _ l (n2w 8) Lg) (increment_eval g _ n (n2w 1) Ng) Put)as(_ & New & Other).
pose proof(proj1(store_keeps_bindings _ _ _ _ Put))as Loc.
assert(Lu:has_word u(strlit "l")l /\has_word u(strlit "n")n /\has_word u(strlit "esz")esz)by(unfold has_word;rewrite Loc;auto).
destruct Lu as(Lu & Nu & Su).
assert(Du:gas_cell u l 0=panSem.Word hp).
{ unfold gas_cell;rewrite Other;[exact Data|intro Eq;apply WORD_EQ_ADD_LCANCEL in Eq;discriminate]. }
rewrite evaluate_eqn in End;cbn[evaluate_body]in End.
lazymatch type of End with context[eval u (Op Add [?a;?b])]=>set(addr:=a)in End;set(scale:=b)in End end.
assert(Bs:eval u scale=Some(ValWord(n*esz)%w)).
{ unfold scale;cbn [eval extra.OPT_MMAP];rewrite Nu,Su;reflexivity. }
cbn [eval extra.OPT_MMAP]in End;destruct(eval u addr)as[base|]eqn:R;[|discriminate End].
pose proof(list_field_value u _ l 0 _ _ Lu Du R)as ->.
rewrite Bs in End;cbn in End;rewrite(proj1 WORD_ADD_0)in End.
injection End as <- <-;split;[reflexivity|split;[exact Du|split]].
- change(memory u (l+n2w 8)%w=panSem.Word(n2w(count+1)));rewrite New;unfold n;now rewrite word_add_n2w.
- split;[change(memory u (l+n2w 16)%w=panSem.Word(n2w(count*2)));rewrite Other;[exact Cap'|intro Eq;apply WORD_EQ_ADD_LCANCEL in Eq;discriminate]|split;[exact Span|]].
intros a Side Apart;change(memory u a=memory entry a);rewrite Other by(apply Apart;cbn;auto);apply Keep;[exact Side|apply Apart;cbn;auto|apply Apart;cbn;auto].
Qed.
End Qz13f2.

Module Qz13f3.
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
Import Qzf Qzd Qzb Qzc4 Qz12c Qz99 Qz9c Qz9d Qz1c6 Qzb4 Qz129.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import Qz970 Qza2d Qzb0 Qz1e Qz1a0 Qz9b Qz19d Qzd5 Qz13b Qz96 Qzc7 Qz8a.
Import Qz10c1 Qz2c1.
Import Qz13f1.
Import Qz13f2 Qz3c6 Qz10c4.
Definition outside_bytes(a ptr:word 64)(bytes:N):=w2n a+8<=w2n ptr \/w2n ptr+bytes<=w2n a.
Definition builder_list_layout {F}(s:state 64 F) l data (hp:word 64) count cap width frame:=
vector_words s l data count cap /\count<=cap /\0<cap /\0<width /\w2n data+cap*width<=w2n heap_limit /\
forall a,cells frame a ->w2n a+8<=w2n hp /\outside_bytes a data(cap*width) /\forall off,List.In off[0;8;16] ->a<>(l+n2w off)%w.
Theorem pushed_builder_slot {F}(s t:state 64 F)l data hp count cap width frame rv:
mapped s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->has_word s(strlit "l")l ->has_word s(strlit "esz")(n2w width) ->
builder_list_layout s l data hp count cap width frame ->
evaluate(function_body guestFn_lst_push,s)=(Some(panSem.Return rv),t) ->
exists ptr,rv=ValWord ptr /\w2n ptr+width<=w2n heap_limit /\
forall a,cells frame a ->outside_bytes a ptr width /\memory t a=memory s a.
Proof.
intros M H Limit L W ((D & Nn & K) & Size & Cap & Width & Span & Apart) Run.
assert(Fit:cap<dimword 64 /\width*cap*2<dimword 64).
{ change(w2n heap_limit)with 2952790016 in Span;change(dimword 64)with 18446744073709551616;nia. }
destruct(N.lt_ge_cases count cap)as[Spare|Full].
- assert(Lt:w2n(n2w count:word 64)<w2n(n2w cap:word 64))by(rewrite !w2n_n2w,!N.mod_small by lia;exact Spare).
destruct(spare_list_slot s t l data (n2w count)(n2w cap)(n2w width) rv L W D Nn K Lt Run)as(-> & New & Keep).
exists(data+n2w count*n2w width)%w;split;[reflexivity|].
assert(R:count*width+width<=cap*width)by nia.
rewrite word_mul_n2w;assert(Index:w2n(data+n2w(count*width))%w=w2n data+count*width)by(apply frame_slot_offset;pose proof(w2n_lt heap_limit);lia).
split;[rewrite Index;lia|intros a Own;destruct(Apart a Own)as(Old & Away & Head);split;[unfold outside_bytes in *;rewrite Index;lia|apply Keep,Head;cbn;auto]].
- assert(Eq:count=cap)by lia;subst cap.
destruct(full_builder_slot s t l hp count width rv M H Limit (proj2 Fit) L W Nn K Run)as(-> & _ & _ & _ & Room & Keep).
exists(hp+n2w count*n2w width)%w;split;[reflexivity|];rewrite word_mul_n2w.
assert(End:count*width+width<=width*count*2)by nia.
assert(Index:w2n(hp+n2w(count*width))%w=w2n hp+count*width)by(apply frame_slot_offset;pose proof(w2n_lt heap_limit);nia).
split;[rewrite Index;nia|intros a Own;destruct(Apart a Own)as(Old & Away & Head);split;[left;rewrite Index;lia|apply Keep;[left;exact Old|exact Head]]].
Qed.
End Qz13f3.

Module Qz13f4.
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
Import Qzf Qzd Qzb Qz1d5 Qz19d Qz96 Qz9d Qz99 Qz2c1 Qzc7 Qz9c Qz89a Qzd5 Qzb1.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qz13ef Qz171 Qzbf Qz22.
Import Qz13f0 Qz8e Qza0 Qz192 Qz76.
Definition upsert_hit:=panLang.Return(remove_slot(loc "i")).
Definition upsert_step:=Seq(If row_matches upsert_hit Skip)(Assign Local(strlit "i")(increment(strlit "i")(n2w 1))).
Definition upsert_search:=While remove_guard upsert_step.
Lemma upsert_step_cases {F}(s t:state 64 F)data i width r:has_word s(strlit "i")(n2w i) ->
has_word s(strlit "p")data ->has_word s(strlit "esz")(n2w width) ->evaluate(upsert_step,s)=(r,t) ->
match r with None=>t=set_var(strlit "i")(ValWord(n2w(i+1)))s
|Some(panSem.Return rv)=>rv=ValWord(data+n2w(i*width))%w
|Some panSem.Break|Some panSem.Continue=>False|_=>True end.
Proof.
intros Id P W E;unfold upsert_step in E;rewrite evaluate_eqn in E;cbn [evaluate_body]in E;rewrite fix_clock_evaluate in E.
rewrite(evaluate_eqn(If _ _ _))in E;cbn [evaluate_body]in E.
destruct(eval s row_matches)as[[[test]| | ]|]in E;try solve[injection E as <- <-;exact I].
destruct(negb _)in E.
- unfold upsert_hit in E;rewrite(evaluate_eqn(panLang.Return _))in E;cbn [evaluate_body remove_slot loc eval extra.OPT_MMAP]in E;rewrite P,Id,W in E.
injection E as <- <-;change(ValWord(data+((n2w i*n2w width)+n2w 0))%w=ValWord(data+n2w(i*width))%w);rewrite(proj1 WORD_ADD_0),word_mul_n2w;reflexivity.
- rewrite(evaluate_eqn Skip)in E;cbn in E.
rewrite evaluate_eqn in E;cbn [evaluate_body]in E;rewrite(increment_eval _ _ _ _ Id)in E.
destruct(is_valid_value _ _ _ _)in E;injection E as <- <-;[rewrite word_add_n2w;reflexivity|exact I].
Qed.
Theorem upsert_found_slot {F}data n width i(s t:state 64 F)rv:
i<=n ->has_word s(strlit "p")data ->has_word s(strlit "i")(n2w i) ->has_word s(strlit "n")(n2w n) ->has_word s(strlit "esz")(n2w width) ->
evaluate(upsert_search,s)=(Some(panSem.Return rv),t) ->
exists j,j<n /\rv=ValWord(data+n2w(j*width))%w.
Proof.
remember(clock s)as fuel;revert i s Heqfuel;induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0).
intros i s -> Le P Id Nn W E.
unfold upsert_search in E;rewrite evaluate_eqn in E;cbn [evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(eval s remove_guard)as[[[test]| | ]|]eqn:Guard in E;try discriminate E.
destruct(negb _)eqn:On in E;[|discriminate E].
assert(Lt:i<n).
{ destruct(N.eq_dec i n)as[->|Ne];[|lia];cbn [remove_guard loc eval]in Guard;rewrite Id,Nn in Guard.
cbn [ValWord word_cmp]in Guard;rewrite word_lt_Zs,Z.ltb_irrefl in Guard;injection Guard as <-;discriminate On. }
destruct(clock s=?0)eqn:Tick in E;[discriminate E|apply N.eqb_neq in Tick].
destruct(evaluate(upsert_step,dec_clock s))as[[res|]u]eqn:Row in E;
pose proof(upsert_step_cases (dec_clock s)u data i width _ Id P W Row)as Case.
- destruct res;try discriminate E;try contradiction;injection E as <- <-;exists i;auto.
- pose proof(evaluate_clock _ _ _ _ Row)as Less;change(clock u<=clock s-1)in Less.
change(u=set_var(strlit "i")(ValWord(n2w(i+1)))(dec_clock s)) in Case.
specialize(IH (clock u) ltac:(lia) (i+1) u eq_refl ltac:(lia));rewrite Case in IH,E;apply IH;try exact E;
unfold has_word in *;cbn [set_var set_locals locals dec_clock set_clock];rewrite FLOOKUP_UPDATE;try reflexivity;assumption.
Qed.
End Qz13f4.

Module Qz13f5.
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
Import Qzf Qzd Qzb Qz1d5 Qz19d Qz96 Qz9d Qz99 Qz2c1 Qzc7 Qz9c Qz89a Qzd5 Qzb1.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qz13ef Qz171 Qzbf Qz22.
Import Qz13f0 Qz8e Qza0 Qz192 Qz76.
Import Qz13f3 Qz13f4 Qzc4 Qz12c Qz1c6 Qz970 Qz3c6 Qz10c4 Qz1e Qz9b Qz822 Qz1e3 Qz1a0 Qz9c Qzb0.
Definition upsert_append:=DecCall(strlit "e")One(strlit "lst_push")[loc "l";loc "esz"]
(Seq(Store(loc "e")(loc "idx"))(panLang.Return(loc "e"))).
Lemma append_indexed_slot {F}(s t:state 64 F)l data hp count cap width frame idx rv:
mapped s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->has_word s(strlit "l")l ->has_word s(strlit "esz")(n2w width) ->has_word s(strlit "idx")idx ->
builder_list_layout s l data hp count cap width frame ->
evaluate(upsert_append,s)=(Some(panSem.Return rv),t) ->
exists ptr,rv=ValWord ptr /\w2n ptr+width<=w2n heap_limit /\forall a,cells frame a ->outside_bytes a ptr width /\memory t a=memory s a.
Proof.
intros M H High L W Id Layout E.
destruct(returned_bind_state _ _ _ _ _ _ _ _ E)as(vs & body & ls & rt & slot & z & last & Args & Look & Call & Tail & ->).
cbn [extra.OPT_MMAP loc eval]in Args;rewrite L,W in Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "lst_push")=Some([(strlit "l",One);(strlit "esz",One)],(function_body guestFn_lst_push,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?en)=_=>set(entry:=en)in * end.
assert(En:builder_list_layout entry l data hp count cap width frame)by exact Layout.
destruct(pushed_builder_slot entry z l data hp count cap width frame slot M H High eq_refl eq_refl En Call)as(ptr & -> & End & Keep).
destruct(return_after_store _ _ _ _ _ _ Tail)as(u & Put & Back).
lazymatch type of Put with evaluate(_,?st)=_=>set(writer:=st)in * end.
assert(S:has_word writer(strlit "e")ptr)by(unfold writer,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Ix:has_word writer(strlit "idx")idx)by(unfold writer,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Id).
destruct(stored_word writer u (loc "e")(loc "idx") ptr idx S Ix Put)as(_ & _ & Cells).
pose proof(proj1(store_keeps_bindings _ _ _ _ Put))as LU.
rewrite evaluate_eqn in Back;cbn [evaluate_body loc eval]in Back;rewrite LU,S in Back;injection Back as <- <-.
exists ptr;split;[reflexivity|split;[exact End|]].
intros a Owned;destruct(Keep a Owned)as(Away & Before);split;[exact Away|change(memory u a=memory s a);rewrite Cells;[exact Before|]].
intros ->;destruct Layout as(_ & _ & _ & Pos & _);unfold outside_bytes in Away;lia.
Qed.
End Qz13f5.

Module Qz13f6.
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
Import Qzf Qzd Qzb Qz1d5 Qz19d Qz96 Qz9d Qz99 Qz2c1 Qzc7 Qz9c Qz89a Qzd5 Qzb1.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qz13ef Qz171 Qzbf Qz22.
Import Qz13f0 Qz8e Qza0 Qz192 Qz76.
Import Qz13f3 Qz13f4 Qzc4 Qz12c Qz1c6 Qz970 Qz3c6 Qz10c4 Qz1e Qz9b Qz822 Qz1e3 Qz1a0 Qz9c Qzb0.
Import Qz13f5 Qz89a.
Theorem builder_upsert_slot {F}(s t:state 64 F)l data hp count cap width frame idx rv:
mapped s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->has_word s(strlit "l")l ->has_word s(strlit "esz")(n2w width) ->has_word s(strlit "idx")idx ->
builder_list_layout s l data hp count cap width frame ->
evaluate(function_body guestFn_lst_upsert_idx,s)=(Some(panSem.Return rv),t) ->
exists ptr,rv=ValWord ptr /\w2n ptr+width<=w2n heap_limit /\forall a,cells frame a ->outside_bytes a ptr width /\memory t a=memory s a.
Proof.
intros M H High L W Id Layout Run;pose proof Layout as((D & Nn & K) & Count & Cap & Width & Span & Apart).
destruct(returned_decl _ _ _ _ _ _ _ Run)as(v & u & Read & Tail & ->).
pose proof(list_field_value s _ l 8 _ _ L Nn Read)as ->.
destruct(returned_decl _ _ _ _ _ _ _ Tail)as(p & v & ReadP & Rest & ->).
assert(L1:has_word(set_var(strlit "n")(ValWord(n2w count))s)(strlit "l")l)by(unfold has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact L).
pose proof(list_field_value _ _ l 0 _ _ L1 D ReadP)as ->.
destruct(returned_decl _ _ _ _ _ _ _ Rest)as(i & z & ReadI & Final & ->);injection ReadI as <-.
lazymatch type of Final with evaluate(_,?st)=_=>set(start:=st)in * end.
change(evaluate(Seq upsert_search upsert_append,start)=(Some(panSem.Return rv),z))in Final.
assert(At:has_word start(strlit "p")data /\has_word start(strlit "i")(n2w 0) /\has_word start(strlit "n")(n2w count) /\has_word start(strlit "esz")(n2w width) /\has_word start(strlit "l")l /\has_word start(strlit "idx")idx).
{ unfold start,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto 8. }
destruct At as(P & J & N & Sz & Ll & Ix).
rewrite evaluate_eqn in Final;cbn [evaluate_body]in Final;rewrite fix_clock_evaluate in Final.
destruct(evaluate(upsert_search,start))as[[res|]q]eqn:R in Final.
- injection Final as -> ->.
destruct(upsert_found_slot data count width 0 start z rv ltac:(lia) P J N Sz R)as(j & Lt & ->).
pose proof(pure_frame upsert_search eq_refl start z _ (proj1 M) R)as Fr.
assert(End:j*width+width<=cap*width)by nia.
assert(Addr:w2n(data+n2w(j*width))%w=w2n data+j*width)by(apply frame_slot_offset;pose proof(w2n_lt heap_limit);lia).
exists(data+n2w(j*width))%w;split;[reflexivity|split;[rewrite Addr;lia|]].
intros a A;destruct(Apart a A)as(_ & Away & _);split;[unfold outside_bytes in *;rewrite Addr;lia|exact(f_equal(fun x=>memory x a)Fr)].
- pose proof(pure_frame upsert_search eq_refl start q _ (proj1 M) R)as Fr.
assert(Mem:memory q=memory s)by exact(f_equal (@memory 64 F) Fr).
assert(G:globals q=globals s)by exact(f_equal (@globals 64 F) Fr).
assert(Lq:has_word q(strlit "l")l)by(unfold has_word;rewrite(framed_sound(strlit "l")upsert_search eq_refl _ _ _ R Logic.I);exact Ll).
assert(Wq:has_word q(strlit "esz")(n2w width))by(unfold has_word;rewrite(framed_sound(strlit "esz")upsert_search eq_refl _ _ _ R Logic.I);exact Sz).
assert(Iq:has_word q(strlit "idx")idx)by(unfold has_word;rewrite(framed_sound(strlit "idx")upsert_search eq_refl _ _ _ R Logic.I);exact Ix).
assert(Hq:heap_ptr_at q hp)by(unfold heap_ptr_at;rewrite G;exact H).
assert(Aq:builder_list_layout q l data hp count cap width frame)by(unfold builder_list_layout,vector_words,gas_cell;rewrite Mem;exact Layout).
destruct(append_indexed_slot q z l data hp count cap width frame idx rv (mapped_preserved _ _ _ _ R M) Hq High Lq Wq Iq Aq Final)as(ptr & V & End & Keep).
exists ptr;split;[exact V|split;[exact End|]];intros a Own;destruct(Keep a Own)as(SlotAway & E);split;[exact SlotAway|change(memory z a=memory s a);now rewrite E,Mem].
Qed.
End Qz13f6.

Module Qz13f7.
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
Import Qzf Qzd Qzb Qz1d5 Qz19d Qz96 Qz9d Qz99 Qz2c1 Qzc7 Qz9c Qz89a Qzd5 Qzb1.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qz13ef Qz171 Qzbf Qz22.
Import Qz13f0 Qz8e Qza0 Qz192 Qz76.
Import Qz13f3 Qz13f4 Qzc4 Qz12c Qz1c6 Qz970 Qz3c6 Qz10c4 Qz1e Qz9b Qz822 Qz1e3 Qz1a0 Qz9c Qzb0.
Import Qz197 Qz13f6 Qzc41 Qz1e2 Qz1d0 Qz1dd.
Import Qz665.
Definition index_tag:=scalar_writer(strlit "st_le64")(loc "kb")(Var Global(strlit "bal_index")).
Definition index_part src off len:=copy_call(increment(strlit "kb")(n2w off))(Var Local src)(Const(n2w len)).
Definition index_key_piece p:=p=index_tag \/p=index_part(strlit "addr")8 20 \/p=index_part(strlit "key")28 32.
Lemma builder_key_piece_frame {F}(s t:state 64 F) buf p:
index_key_piece p ->code s=guest_table ->has_word s(strlit "kb")buf ->w2n buf+64<=dimword 64 ->
evaluate(p,s)=(None,t) ->locals t=locals s /\unchanged_around_bytes s t(w2n buf)64.
Proof.
intros Piece C K Fit Run.
assert(Part:forall src off len,0<len ->off+len<=64 ->evaluate(index_part src off len,s)=(None,t) ->
locals t=locals s /\unchanged_around_bytes s t(w2n buf)64).
{ intros src off len Pos Room E;assert(A:w2n(buf+n2w off)%w=w2n buf+off)by(apply frame_slot_offset;lia).
destruct(Qz19d.copy_call_range s t _ (Var Local src) (Const(n2w len)) _ len C (increment_eval s _ _ (n2w off) K) eq_refl ltac:(change(dimword 64)with 18446744073709551616;lia) ltac:(rewrite A;lia) E)as(L & W).
split;[exact L|intros a Away;apply W;rewrite A;lia]. }
destruct Piece as[->|[->| ->]];[|apply(Part _ 8 20 ltac:(lia) ltac:(lia) Run)|apply(Part _ 28 32 ltac:(lia) ltac:(lia) Run)].
assert(Fn:FLOOKUP guest_table(strlit "st_le64")=Some([(strlit "p",One);(strlit "v",One)],(function_body guestFn_st_le64,One)))by(vm_compute;reflexivity).
destruct(scalar_writer_range _ _ _ _ _ Fn ltac:(discriminate) st_le64_range F s t (loc "kb") _ buf C K ltac:(lia) Run)as(L & W).
split;[exact L|intros a Away;apply W;lia].
Qed.
End Qz13f7.

Module Qz13f8.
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
Import Qzf Qzd Qzb Qz1d5 Qz19d Qz96 Qz9d Qz99 Qz2c1 Qzc7 Qz9c Qz89a Qzd5 Qzb1.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qz13ef Qz171 Qzbf Qz22.
Import Qz13f0 Qza0 Qz192 Qz76.
Import Qz13f3 Qz13f4 Qzc4 Qz12c Qz1c6 Qz970 Qz3c6 Qz10c4 Qz1e Qz9b Qz822 Qz1e3 Qz1a0 Qz9c Qzb0.
Import Qz197 Qz13f6 Qzc41 Qz1e2 Qz1d0 Qz1dd.
Import Qzc0 Qz13f7 Qz8e Qzd9 Qz256 Qzf08.
Definition index_record_dst off:exp 64:=match off with 0=>loc "rec"|_=>increment(strlit "rec")(n2w off) end.
Lemma index_record_address {F}(s:state 64 F) rec off:
has_word s(strlit "rec")rec ->eval s(index_record_dst off)=Some(ValWord(rec+n2w off)%w).
Proof. intros R;destruct off;[rewrite(proj1 WORD_ADD_0);exact R|apply increment_eval;exact R]. Qed.
Lemma index_record_store {F}(s t:state 64 F) rec width off value a:
mapped s ->has_word s(strlit "rec")rec ->off<width ->w2n rec+width<=dimword 64 ->w2n a+8<=w2n rec ->
evaluate(Store(index_record_dst off)value,s)=(None,t) ->memory t a=memory s a.
Proof.
intros M R Off Fit Old Put.
eapply(store_above s t _ _ _ (w2n rec) M (index_record_address s rec off R));[rewrite frame_slot_offset by lia;lia|exact Put|lia].
Qed.
Lemma index_record_copy {F}(s t:state 64 F)rec src a:code s=guest_table ->has_word s(strlit "rec")rec ->
w2n rec+80<=dimword 64 ->w2n a+8<=w2n rec ->
evaluate(copy_call(increment(strlit "rec")(n2w 48))src(Const(n2w 32)),s)=(None,t) ->memory t a=memory s a.
Proof.
intros C R Fit Old E;assert(A:w2n(rec+n2w 48)%w=w2n rec+48)by(apply frame_slot_offset;lia).
destruct(Qz19d.copy_call_range s t _ src (Const(n2w 32)) _ 32 C (increment_eval s _ _ (n2w 48) R) eq_refl ltac:(vm_compute;reflexivity) ltac:(rewrite A;lia) E)as(_ & W).
apply W;left;rewrite A;lia.
Qed.
Definition zero_index_record:prog 64:=Call(Some(None,None))(strlit "memzero")[loc "rec";Const(n2w 80)].
Lemma index_record_zero {F}(s t:state 64 F)rec a:code s=guest_table ->has_word s(strlit "rec")rec ->
w2n rec+80<=dimword 64 ->w2n a+8<=w2n rec ->evaluate(zero_index_record,s)=(None,t) ->memory t a=memory s a.
Proof.
intros C R Fit Old E.
destruct(ordinary_call_exit _ _ _ _ _ E Logic.I)as(vs & b & ls & rt & val & u & Args & Look & Run & _ & ->).
cbn [extra.OPT_MMAP eval loc]in Args;rewrite R in Args;injection Args as <-.
unfold lookup_code in Look;rewrite C,memzero_lookup_region in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Run with evaluate(_,?st)=_=>set(entry:=st)in * end.
pose proof(memzero_separate_range entry rec 80 a eq_refl eq_refl ltac:(vm_compute;reflexivity) Fit (or_introl Old))as Sep.
exact(run_memory_cell (function_body guestFn_memzero) entry a C Sep (_,entry) (reached_root _ _) eq_refl _ _ Run).
Qed.
End Qz13f8.

Module Qz13f9.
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
Import Qzf Qzd Qzb Qz1d5 Qz19d Qz96 Qz9d Qz99 Qz2c1 Qzc7 Qz9c Qz89a Qzd5 Qzb1.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qz13ef Qz171 Qzbf Qz22.
Import Qz13f0 Qza0 Qz192 Qz76.
Import Qz13f3 Qz13f4 Qzc4 Qz12c Qz1c6 Qz970 Qz3c6 Qz10c4 Qz1e Qz9b Qz1e3 Qz1a0 Qz9c Qzb0.
Import Qz197 Qz13f6 Qzc41 Qz1e2 Qz1d0 Qz1dd.
Import Qzc0 Qz13f7 Qz8e Qzd9 Qz256 Qzf08.
Import Qz13f8 Qz481 Qz822 Qz2ef.
Section Fill.
Context {F:Type}(root:prog 64)(start:state 64 F)(a buf rec:word 64)(width:N).
Hypothesis M:mapped start.
Hypothesis Key:w2n buf+64<=w2n a.
Hypothesis Old:w2n a+8<=w2n rec.
Hypothesis Fit:w2n rec+width<=dimword 64.
Hypothesis Setter:forall (vs:list(panSem.v 64)) body ls rt en u val,
lookup_code guest_table(strlit "htab_set")vs=Some(body,(ls,rt)) ->reached root start body en ->
evaluate(body,en)=(Some(panSem.Return val),u) ->memory u a=memory en a.
Definition index_norm p:=forall(s t:state 64 F),reached root start p s ->has_word s(strlit "kb")buf ->
has_word s(strlit "rec")rec ->evaluate(p,s)=(None,t) ->memory t a=memory s a.


Lemma index_norm_store off value:off<width ->index_norm(Store(index_record_dst off)value).
Proof. intros Off s t At K R E;exact(index_record_store s t rec width off value a (path_mapped _ _ _ _ M At) R Off Fit Old E). Qed.
Lemma index_norm_copy src:80<=width ->index_norm(copy_call(increment(strlit "rec")(n2w 48))src(Const(n2w 32))).
Proof. intros Size s t At K R E;apply(index_record_copy s t rec src a (path_code _ _ (proj1 M) _ _ At) R ltac:(lia) Old E). Qed.
Lemma index_norm_zero:80<=width ->index_norm zero_index_record.
Proof. intros Size s t At K R E;exact(index_record_zero s t rec a (path_code _ _ (proj1 M) _ _ At) R ltac:(lia) Old E). Qed.
Lemma index_norm_set args:index_norm(Call(Some(None,None))(strlit "htab_set")args).
Proof.
intros s t At K R E;destruct(returning_local_call s t None _ _ E)as(b & ls & rt & val & u & Entry & Run & End & Loc).
assert(Enter:reached root start b(set_locals ls(dec_clock s)))by(eapply reached_child;[exact At|eapply called_run;exact Entry]).
destruct Entry as(vs & A & Look & Tick);rewrite(path_code _ _ (proj1 M) _ _ At)in Look.
exact(eq_trans(f_equal(fun x=>memory x a)End)(Setter vs b ls rt _ u val Look Enter Run)).
Qed.
Lemma index_norm_seq p q:framed(strlit "kb")p=true ->framed(strlit "rec")p=true ->index_norm p ->index_norm q ->index_norm(Seq p q).
Proof.
intros Fk Fr P Q s t At K R E;destruct(seq_done _ _ _ _ E)as(u & A & B).
pose proof(P _ _ (reached_child _ _ _ _ _ _ At (seq_left_run _ _ _)) K R A)as First.
rewrite <-First;apply(Q _ _ (reached_child _ _ _ _ _ _ At (seq_right_run _ _ _ _ A)));[unfold has_word;rewrite(framed_sound _ _ Fk _ _ _ A Logic.I)|unfold has_word;rewrite(framed_sound _ _ Fr _ _ _ A Logic.I)|];assumption.
Qed.
Lemma index_norm_if g p:index_norm p ->index_norm(If g p Skip).
Proof.
intros P s t At K R E;destruct(normal_branch_reach _ _ _ _ _ _ _ At E)as[(Sub & A)|(_ & SkipE)];[exact(P _ _ Sub K R A)|rewrite evaluate_eqn in SkipE;now injection SkipE as <-].
Qed.
Definition index_ret p:=forall(s t:state 64 F)rv,reached root start p s ->has_word s(strlit "kb")buf ->
has_word s(strlit "rec")rec ->evaluate(p,s)=(Some(panSem.Return rv),t) ->memory t a=memory s a.
Lemma index_ret_seq p q:falls_through p=true ->framed(strlit "kb")p=true ->framed(strlit "rec")p=true ->index_norm p ->index_ret q ->index_ret(Seq p q).
Proof.
intros Fall Fk Fr P Q s t rv At K R E;destruct(returning_sequence _ _ _ _ _ Fall E)as(u & A & B).
pose proof(P _ _ (reached_child _ _ _ _ _ _ At (seq_left_run _ _ _)) K R A)as First.
rewrite <-First;apply(Q _ _ rv (reached_child _ _ _ _ _ _ At (seq_right_run _ _ _ _ A)));[unfold has_word;rewrite(framed_sound _ _ Fk _ _ _ A Logic.I)|unfold has_word;rewrite(framed_sound _ _ Fr _ _ _ A Logic.I)|];assumption.
Qed.
Lemma index_return e:index_ret(panLang.Return e).
Proof. intros s t rv At K R E;now rewrite(return_state _ _ _ _ E). Qed.
End Fill.
Definition allocated_index_fields (p:prog 64):=match p with
|Dec _ _ _ (Seq _ (Seq _ (DecCall _ _ _ _ (Seq _ (DecCall _ _ _ _ (DecCall _ _ _ _ q))))))=>q
|Dec _ _ _ (Seq _ (Seq _ (Seq _ (DecCall _ _ _ _ (Seq _ (DecCall _ _ _ _ (DecCall _ _ _ _ q)))))))=>q
|_=>Skip end.
Definition index_fields (storage:bool):=allocated_index_fields(function_body(if storage then guestFn_idx_start_storage else guestFn_idx_start_account)).
Definition index_width(storage:bool):N:=if storage then 32 else 80.
End Qz13f9.

Module Qz13fa.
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
Import Qzff3 Qz7cd Qz7ca Qz33b Qz25e Qzc96 Qzaf Qz9b Qz1e Qz5d4 Qz5d6 Qz1db Qz248 Qz30f Qza14 Qz2ef Qz509 Qz30c Qz459 Qz469 Qz464 Qz1002 Qz10c4 Qzb0 Qzb Qz1a0.
Import lemmas.
Import panProps.
Import Parameters.
Open Scope N_scope.
Import Qz10db Qzc93 Qzc92 Qz1d4 Qz9c Qz12c Qzc4 Qz8e Qz8a Qz257 Qz197.
Import Qz10dc Qzce6 Qz432 Qz3c6 Qz1e3 Qz2c1 Qzc0 Qz96 Qz9d.
Local Opaque guestAst guest_table message_wrapper.
Import Qz10f7 Qz350 Qza1 Qzc7 Qz8a Qz1c6.
Import Qz10f8 Qz257 Qz34b Qz7ce Qz5d5 Qz1e.


Definition builder_key:=strlit "bal_key_buf".
Definition after_builder_name:=fun f=>outside_block_callers f &&negb(bool_decide(f=strlit "bal_init")).


Example builder_key_checks:
forallb(Qz257.entry_ok builder_key after_builder_name)(functions guestAst)=true /\
keeps_key builder_key after_builder_name (Seq Skip first_system_site)=true /\
output_tail_floor_check(Seq Skip first_system_site)=true /\
keeps_key builder_key after_builder_name message_wrapper=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Import Qzced Qz822 Qz1e3 Qz7d9 Qz99 Qz34b Qz7ce.




Import Qz9c9 Qz1e2.
End Qz13fa.

Module Qz13fb.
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
Import Qzf Qzd Qzb Qz1d5 Qz19d Qz96 Qz9d Qz99 Qz2c1 Qzc7 Qz9c Qz89a Qzd5 Qzb1.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qz13ef Qz171 Qzbf Qz22.
Import Qz13f0 Qza0 Qz192 Qz76.
Import Qz13f3 Qz13f4 Qzc4 Qz12c Qz1c6 Qz970 Qz3c6 Qz10c4 Qz1e Qz9b Qz1e3 Qz1a0 Qz9c Qzb0.
Import Qz197 Qz13f6 Qzc41 Qz1e2 Qz1d0 Qz1dd.
Import Qzc0 Qz13f7 Qz8e Qzd9 Qz256 Qzf08.
Import Qz13f8 Qz481 Qz822 Qz2ef.
Import Qz13f9 Qz13fa Qz7b2 Qz498.
Definition index_pre_reader f:=List.In f [strlit "htab_get";strlit "get_pre_tx_account";strlit "get_pre_tx_storage"].
Definition index_record_alloc storage:=DecCall(strlit "rec")One(strlit "alloc")[Const(n2w(index_width storage))](index_fields storage).
Section Index.
Context {F:Type}(root:prog 64)(start:state 64 F)(a buf:word 64).
Hypothesis M:mapped start.
Hypothesis Low:w2n buf+64<=w2n a.
Hypothesis Writers:forall f (vs:list(panSem.v 64)) body ls rt en u val,
(index_pre_reader f \/f=strlit "htab_set") ->lookup_code guest_table f vs=Some(body,(ls,rt)) ->
reached root start body en ->evaluate(body,en)=(Some(panSem.Return val),u) ->memory u a=memory en a.
Hypothesis Floor:forall storage u,reached root start(index_record_alloc storage)u ->
exists hp,heap_ptr_at u hp /\w2n a+8<=w2n hp<=w2n heap_limit.
Definition pending_index p:=forall(s t:state 64 F)rv,reached root start p s ->has_word s(strlit "kb")buf ->
evaluate(p,s)=(Some(panSem.Return rv),t) ->memory t a=memory s a.










End Index.
End Qz13fb.

Module Qz13fc.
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
Import Qz33b Qz82 Qz8a Qz12c.
Import Qz33c Qz1d6 Qz1e2.
Import Qz33d Qzc4.
Import Qz248.
Import Qz795 Qz13ec.
Import Qz13ed Qz7fa Qz13ee Qz310 Qz34e Qz7f2 Qzb Qz1e3 Qz459.
Import extra.
Import Qz13fb Qz7b2 Qz2e3.
Definition builder_index_name(storage:bool):=if storage then strlit "bal_idx_stor" else strlit "bal_idx_accts".
Definition builder_fill_names:=Eval vm_compute in grow_preparation 18 [strlit "alloc";strlit "memzero";strlit "memcpy";strlit "st_le64";strlit "htab_set"].
Definition builder_fill_member f:=existsb(fun k=>bool_decide(f=k))builder_fill_names.
Definition builder_operand storage (args:list(exp 64)):=match args with Var Global k::_=>bool_decide(k=builder_index_name storage)|_=>false end.
Definition other_builder_operand storage(p:prog 64):=match p with panLang.Call _ f args|DecCall _ _ f args _=>named_setter f &&negb(builder_operand storage args)|_=>false end.
Example builder_fill_targets storage:
forallb(excluded_entry(other_builder_operand storage)builder_fill_member)(functions guestAst)=true /\
excludes_site(other_builder_operand storage)builder_fill_member(index_record_alloc storage)=true.
Proof. destruct storage;vm_compute;split;reflexivity. Qed.

Theorem builder_fill_setter_source {F}storage (s en:state 64 F):
code s=guest_table ->reached(index_record_alloc storage)s (function_body guestFn_htab_set)en ->
exists tab key value,FLOOKUP(globals en)(builder_index_name storage)=Some(ValWord tab) /\
has_word en(strlit "t")tab /\has_word en(strlit "key")key /\has_word en(strlit "value")value.
Proof.
intros C At;destruct setter_incoming_checked as(Decl & Parent).
destruct(reached_incoming setter_header (fun _=>false) named_setter Decl Parent (index_record_alloc storage) s en (function_body guestFn_htab_set)
C ltac:(destruct storage;reflexivity) ltac:(destruct storage;reflexivity) At eq_refl)
as(site & caller & Site & _ & [Bad|(fn & args & ls & rt & Name & Here & (vals & Args & Look & Tick) & ->)]);[discriminate|].
unfold named_setter in Name;apply bool_decide_spec in Name;subst fn.
destruct(builder_fill_targets storage)as(Safe & Root).
pose proof(excluded_reach _ _ Safe _ _ _ _ C Root Site)as Ok.
assert(Arg:builder_operand storage args=true).
{ destruct site;cbn[calls_here]in Here;try contradiction;destruct Here as[-> ->];
cbn[other_builder_operand named_setter]in Ok;apply Bool.negb_false_iff;exact Ok. }
rewrite(path_code _ _ C _ _ Site)in Look.
destruct(setter_lookup_words _ _ _ Look)as(tab & key & value & -> & T & K & V).
exists tab,key,value;split;[|auto].
destruct args as[|e es];[discriminate Arg|];destruct e;try discriminate Arg;destruct v;try discriminate Arg.
cbn[builder_operand]in Arg;apply bool_decide_spec in Arg;subst.
cbn[extra.OPT_MMAP]in Args;destruct(eval caller _)eqn:E;[|discriminate Args];destruct(extra.OPT_MMAP _ _)in Args;[injection Args as -> _|discriminate Args];exact E.
Qed.
End Qz13fc.

Module Qz13fd.
Import Qz324.
Import Qze8c.
Import Qzd80.
Import Qz9f4 Qz2c4 Qz7b0.
Import Qze85 Qzd02.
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
Import Qzd97.
Import Qza27 Qz1d6 Qze75 Qz9aa Qz9cb Qz9d5 Qz9d3 Qzd1a Qz822.
Import Qze76 Qzafb Qzd0e Qz9cc Qz9ca.
Import Qze77 Qze7a Qzdfc Qze7b.
Import Qze7c Qze8d Qzd71 Qzd5b Qzcfb Qzcf9 Qzcf0.
Import Qz34c Qz9f5 Qz9f6 Qzdde.

Import Qze92 Qzde9 Qze8f Qze13 Qzdea Qze94.
Import Qze9e.
Import Qz2c4.
Import Qzedc Qzede Qzedf Qzedd Qz312 Qzdaa Qzb05 Qzda3 Qzee6 Qz1bd.
Import Qz36b Qz361 Qz136 Qzda1 Qz362 Qz4f8 Qz2d0 Qz202 Qzdfe Qz257 Qzd9f.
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
Import Qze74 Qzee7 Qz2e8 Qz2d0 Qz361 Qz6f Qzeb.
Import Qzeed Qz13fc.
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
End Qz13fd.

Module Qz13fe.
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
Import Qz13fd Qzeef Qz4d4 Qzf0e Qz256 Qzef0 ProtectedGlobal Qz2d0.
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
Qz1d0.entry_call s f args p ls rt ->evaluate(p,set_locals ls(dec_clock s))=(r,t) ->
forall a,w2n a+8<=scratchStart ->memory t a=memory s a.
Proof.
intros Name M Ev Fr Enter Run;set(en:=set_locals ls(dec_clock s))in *.
destruct mark_slot_programs as(Calls & Globals).
pose proof Enter as(vs & A & L & _);rewrite(proj1 M)in L.
pose proof(slot_calls_checked _ _ Calls f vs p ls rt Name L)as Check.
intros a Low;assert(Away:forall i,List.In i mark_safe_slots ->a<>(ev+n2w i)%w).
{ intros i [<-|[<-|[<-|[<-|[]]]]];apply scratch_frame_slot_disjoint;try exact Fr;lia. }
pose proof(frame_slots_separate p en ev _ _ a (proj1 M) Ev (slot_globals_checked _ _ Globals) (slot_calls_checked _ _ Calls) Check Away)as Safe.
exact(run_memory_cell p en a (proj1 M) Safe (p,en)(reached_root _ _) (Qz256.checked_callee _ _ _ _ _ _ (proj1 M) Enter) r t Run).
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
End Qz13fe.

Module Qz13ff.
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
Import Qzf15.
Import Qzf17 Qz504 Qz500 Qz6f3 Qz502 Qz1ee Qzf18 Qzb4 Qz506.
Import Qz4c7 Qz4cc Qz129 Qz135 Qz4c9 Qzef0 Qz9d Qz8a Qzd5.
Import asm.
Import lemmas.
Import Qzf19 Qz9db Qz99 Qz197 Qz190 Qz36b.
Import Qzf3b Qzf38.
Import Qzf0e.
Import Qz13fd Qz13fe.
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
End Qz13ff.
