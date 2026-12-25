From Candidate Require Import ProofBatch0000 ProofBatch0022 ProofBatch0030 ProofBatch0043 ProofBatch0003 ProofBatch0004 ProofBatch0006 ProofBatch0038 ProofBatch0044 ProofBatch0057 ProofBatch0053 ProofBatch0040 ProofBatch0002 ProofBatch0007 ProofBatch0021 ProofBatch0001 ProofBatch0083 ProofBatch0056 ProofBatch0055 ProofBatch0077 ProofBatch0027 ProofBatch0039 ProofBatch0063 ProofBatch0035 ProofBatch0024 ProofBatch0029 ProofBatch0010 ProofBatch0048 ProofBatch0034 ProofBatch0082 ProofBatch0011 ProofBatch0059 ProofBatch0062 ProofBatch0036 ProofBatch0032 ProofBatch0023 ProofBatch0025 ProofBatch0008 ProofBatch0016 ProofBatch0028 ProofBatch0026 ProofBatch0014 ProofBatch0031 ProofBatch0041 ProofBatch0042 ProofBatch0012 ProofBatch0051 ProofBatch0013 ProofBatch0054 ProofBatch0009 ProofBatch0058 ProofBatch0045 ProofBatch0080 ProofBatch0050 ProofBatch0069 ProofBatch0052 ProofBatch0066 ProofBatch0081 ProofBatch0065 ProofBatch0064 ProofBatch0049 ProofBatch0075 ProofBatch0037 ProofBatch0046 ProofBatch0071 ProofBatch0005 ProofBatch0076 ProofBatch0073 ProofBatch0070 ProofBatch0067 ProofBatch0078 ProofBatch0074 ProofBatch0060 ProofBatch0033 ProofBatch0068 ProofBatch0015 ProofBatch0061 ProofBatch0072.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.pancake Require panLang.
From Galette.cakeml.pancake.semantics Require panSem panProps.
From Galette.cakeml.compiler.encoders.asm Require asm.
From InitE.Guest Require Ast HostMemory.
From InitE.InitE Require SourceSemantics Parameters SourceAllocation Challenge NatE Observations SubmissionModel.
From Galette.HOL.src.list.src Require list.
From Galette.HOL.src.list.src.list Require extra.
From Stdlib Require ZArith.
From Galette.cakeml.semantics.ffi Require ffi.
From Galette.HOL.src.coretypes Require option.
From InitE.Baseline Require Submission.

Module Qz1c80.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.

Import Ast.
Import alignment.
Import SourceSemantics Parameters.
Import Qz3 Qz5 Qz2c0 Qz3d2 Qz86c Qz63 Qz1e Qz81 Qzd4 Qzde.
Open Scope N_scope.
Import Qz5d5 Qz8b1 Qzf21 Qzf0c Qzf62 Qzd7b Qz6f5.
Import Qz54 Qzf57.
Import Qzf68 Qze3 Qz55 Qz2ac Qz18 Qz23 Qz1c78 Qze93 Qzf26 Qze97 Qze5f.

Import Qz1c79 Qz195f Qz378 Qz616 Qz1210 Qz1232 Qz473 Qz31e Qz1212 Qz1213 Qz3ab Qze1 Qz159 Qz1218.


Import Qzafb Qz1246 Qzaf9 Qzafc Qz44f Qz1c7a Qz1bc7 Qze89 Qz1 Qz4f Qz17b Qz1010 Qz1233 Qz1024 Qz1239 Qze7a Qz123b Qz4a Qz8c.
Local Opaque evaluate guest_table.

Import Qz1244 Qz1c7e Qz1c7f Qze8d.
Local Example quiet_rmd:evm_quiet_fn(strlit "ripemd160")=true.
Proof. vm_compute;reflexivity. Qed.


Theorem rmd_older_invocation {F}(s:state 64 F) src len dst body ls rt out a h x pad:
code s=guest_table ->rmd_globals s h x pad ->
Qz81.entry_call s(strlit "ripemd160")[src;len;dst]body ls rt ->
eval s dst=Some(ValWord out) ->w2n out+20<=dimword 64 ->
w2n h+40<=w2n a ->w2n x+128<=w2n a ->w2n pad+128<=w2n a ->w2n a+8<=w2n out ->
invocation_cell_post a s body ls.
Proof.
intros M G Call D Fit H X P Below r t Run Flow.
pose proof(quiet_callee _ _ _ _ _ _ M Call quiet_rmd)as Free.
destruct r as[[| | | |ret|tag payload|event]|];cbn[finish_or_error]in Flow;try contradiction.
2:{ subst tag;exfalso;exact(evm_free_sound (body,set_locals ls(dec_clock s))M Free _ _ Run payload eq_refl). }
pose proof Call as(vs & Args & _).
destruct(Qz1bc7.entry3 s _ _ _ _ _ _ _ _ _ _ M r_decl Args Call)
as(p & n & o & -> & -> & ->).
cbn[extra.OPT_MMAP]in Args;rewrite D in Args.
destruct(eval s src)in Args;[|discriminate Args];destruct(eval s len)in Args;[|discriminate Args].
injection Args as _ _ Eq;subst o.
lazymatch type of Run with evaluate(_,?st)=_=>set(en:=st)in Run end.
assert(L:has_word en(strlit "n")n)by reflexivity.
assert(N:has_word en(strlit "n")(n2w(w2n n)))by(rewrite n2w_w2n;exact L).
refine(ripemd160_outside en t h x pad out(w2n n)ret M G eq_refl N (w2n_lt n)
_ _ Fit Run a _);[lia|lia|].
unfold rmd_separate;auto.
Qed.

Lemma zero_digest_prefix {F}(s:state 64 F) body ls rt out a:
code s=guest_table ->has_word s(strlit "out")out ->
Qz81.entry_call s(strlit "memzero")[Var Local(strlit "out");panLang.Const(n2w 12)]body ls rt ->
w2n out+32<=dimword 64 ->w2n a+8<=w2n out ->invocation_cell_post a s body ls.
Proof.
intros C O Entry Fit Before r t Run _.
pose proof(checked_callee _ _ _ _ _ _ C Entry)as Ch.
destruct Entry as(vs & Args & Look & _).
cbn[extra.OPT_MMAP eval]in Args;unfold has_word in O;rewrite O in Args;injection Args as <-.
assert(D:FLOOKUP guest_table(strlit "memzero")=Some([(strlit "dst",One);(strlit "n",One)],(function_body guestFn_memzero,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite C,D in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Run with evaluate(_,?st)=_=>set(en:=st)in Run end.
exact(run_memory_cell _ en a C
(memzero_separate_range en out 12 a eq_refl eq_refl ltac:(vm_compute;reflexivity) ltac:(lia)(or_introl Before))
(_,en)(reached_root _ _) Ch r t Run).
Qed.
End Qz1c80.

Module Qz1c81.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.

Import Ast.
Import alignment.
Import SourceSemantics Parameters.
Import Qz3 Qz5 Qz2c0 Qz3d2 Qz86c Qz63 Qz1e Qz81 Qzd4 Qzde.
Open Scope N_scope.
Import Qz5d5 Qz8b1 Qzf21 Qzf0c Qzf62 Qzd7b Qz6f5.
Import Qz54 Qzf57.
Import Qzf68 Qze3 Qz55 Qz2ac Qz18 Qz23 Qz1c78 Qze93 Qzf26 Qze97 Qze5f.

Import Qz1c79 Qz195f Qz378 Qz616 Qz1210 Qz1232 Qz473 Qz31e Qz1212 Qz1213 Qz3ab Qze1 Qz159 Qz1218.


Import Qzafb Qz1246 Qzaf9 Qzafc Qz44f Qz1c7a Qz1bc7 Qze89 Qz1 Qz4f Qz17b Qz1010 Qz1233 Qz1024 Qz1239 Qze7a Qz123b Qz4a Qz8c.
Local Opaque evaluate guest_table.

Import Qz11fb Qz11fd Qz101e Qz101d Qz4f5 Qz1c7b Qz1c7c.
Import Qz1244 Qz1c80.
Local Definition pre_rmd:=function_body guestFn_pre_ripemd160.

Definition rmd_alloc_floor {F}(en:state 64 F) low:Prop:=
forall z y sh xs tail,
reached pre_rmd en (DecCall y sh(strlit "alloc")xs tail) z ->
exists hp,heap_ptr_at z hp /\ low<=w2n hp<=scratchStart.

Theorem rmd_output_at {F}(en s:state 64 F) low site args name:
code en=guest_table ->rmd_alloc_floor en low ->lreach pre_rmd en site s ->
calls_here site name args ->(name=strlit "memzero" \/ name=strlit "ripemd160") ->
exists out,has_word s(strlit "out")out /\low<=w2n out /\w2n out+32<=dimword 64.
Proof.
intros C Floor R Here Kind.
destruct(lreach_dec_inv _ _ _ _ _ _ _ R)as[(-> & _)|(v & E & Sh & A)];[contradiction|].
destruct(lreach_dec_inv _ _ _ _ _ _ _ A)as[(-> & _)|(v1 & E1 & Sh1 & B)];[contradiction|].
destruct(lreach_deccall_inv _ _ _ _ _ _ _ _ B)as[(-> & _)|(bd & ls & rt & val & u & Enter & Run & Sv & Sr & SeqAt)];[destruct Here as[Bad _];destruct Kind;congruence|].
destruct(lreach_seq_inv _ _ _ _ _ SeqAt)as[(-> & _)|[Left|(m & Pay & Alloc)]];[contradiction| |].
{ pose proof(lreach_sub _ _ _ _ Left)as[<-|[]];destruct Here as[Bad _];destruct Kind;congruence. }
assert(Seen:reached pre_rmd en (DecCall(strlit "out")One(strlit "alloc")[panLang.Const(n2w 32)]
(match function_body guestFn_pre_ripemd160 with Dec _ _ _ (Dec _ _ _ (DecCall _ _ _ _ (Seq _ (DecCall _ _ _ _ rest))))=>rest|_=>panLang.Skip end)) m).
{ apply lreach_reached;eapply lrs;[|apply l_seqr;exact Pay].
eapply lrs;[|eapply l_cont;[exact Enter|exact Run|exact Sv|exact Sr]].
eapply lrs;[|eapply l_dec;[exact E1|exact Sh1]].
eapply lrs;[apply lr0|eapply l_dec;[exact E|exact Sh]]. }
destruct(Floor _ _ _ _ _ Seen)as(hp & Ptr & Low & High).
destruct(lreach_deccall_inv _ _ _ _ _ _ _ _ Alloc)as[(-> & _)|(ab & al & ar & ret & fin & Ent & Eval & _ & _ & Tail)].
{ destruct Here as[Bad _];destruct Kind;congruence. }
destruct(sha_alloc_result m fin ab al ar ret hp (path_code _ _ C _ _ Seen) Ptr High Ent Eval)as(-> & Fit).
exists hp;split;[|auto].
unfold has_word;lazymatch type of Tail with lreach ?root _ _ _=>rewrite(lreach_lkeep(strlit "out") root _ _ _ ltac:(vm_compute;reflexivity) Tail)end;reflexivity.
Qed.
Local Lemma direct {F} root (start:state 64 F) b en p s:
act (fun _=>true) root start b en p s ->lreach root start p s.
Proof. induction 1;[assumption|discriminate]. Qed.

Theorem pre_rmd_older {F}(caller:state 64 F) args ls rt ev a low h x pad:
code caller=guest_table ->rmd_globals caller h x pad ->
Qz81.entry_call caller(strlit "pre_ripemd160")args pre_rmd ls rt ->
active_child caller ev ->frame_record ev ->w2n a<w2n ev ->
w2n h+40<=w2n a ->w2n x+128<=w2n a ->w2n pad+128<=w2n a ->w2n a+8<=low ->
rmd_alloc_floor (set_locals ls(dec_clock caller)) low ->
invocation_cell_post a caller pre_rmd ls.
Proof.
intros C G Enter Active Fr Below H X P Bound Floor r t Run Flow.

assert(Name:portable_precompile(strlit "pre_ripemd160")=true)by(vm_compute;reflexivity).
set(en:=set_locals ls(dec_clock caller))in *.
refine(activation_keeps_cell (fun _=>true) pre_rmd en a C
(checked_callee _ _ _ _ _ _ C Enter)
(portable_precompile_handlers _ _ _ _ _ _ C Name Enter) _ _ r t Run _).
- intros b be p s At.
pose proof(lreach_sub _ _ _ _(direct _ _ _ _ _ _ At))as I.
cbn[pre_rmd function_body guestFn_pre_ripemd160 body subs app]in I.
repeat(destruct I as[<-|I];[try exact Logic.I|]);[..|destruct I].
all:intros dst v Addr Value;refine(portable_precompile_ev_store caller s _ _ _ _ _ _ _ _ dst v ev a
C Name Enter Active (act_reached _ _ _ _ _ _ _ At) Fr (or_introl Below) _ Addr Value);reflexivity.
- intros b be p s f actual bd als art At Called _ Invoke.
pose proof(direct _ _ _ _ _ _ At)as R.
pose proof(lreach_code pre_rmd en _ _ C R)as Cs.
pose proof(lreach_sub _ _ _ _ R)as I.
cbn[pre_rmd function_body guestFn_pre_ripemd160 body subs app]in I.
repeat(destruct I as[<-|I];[cbn[calls_here]in Called;try contradiction|]);[..|destruct I].
all:pose proof Called as Site;destruct Called as[<- <-].
+ intros res last Eval _;destruct Invoke as(vs & _ & L & _);rewrite Cs in L.
exact(f_equal(fun x=>fst x a)(arithmetic_reader_sound 3 (strlit "words_of")
ltac:(vm_compute;reflexivity) _ _ _ _ L (set_locals als(dec_clock s)) last res Cs Eval)).
+ pose proof(portable_precompile_keeps_active _ _ _ _ _ _ ev C Name Enter Active _ _
(act_reached _ _ _ _ _ _ _ At))as Current.
intros res last Eval Kind.
refine(charge_gas_keeps_cell s last _ bd als art res ev Cs Current Invoke Eval Kind a _ _).
all:intro Eq;apply(f_equal w2n)in Eq;rewrite frame_slot_offset in Eq
by(destruct Fr as(_ & Roof & _);unfold scratchEnd in Roof;change(dimword 64)with 18446744073709551616;lia);lia.
+ intros res last Eval _;exact(heap_helper_keeps_cell s last (strlit "alloc") _ _ _ _ _ Cs
ltac:(vm_compute;reflexivity) Invoke Eval a).
+ destruct(rmd_output_at en s low _ _ (strlit "memzero") C Floor R (conj eq_refl eq_refl)(or_introl eq_refl))as(out & L & Low & Fit).
exact(zero_digest_prefix s bd als art out a Cs L Invoke Fit ltac:(lia)).
+ destruct(rmd_output_at en s low _ _ (strlit "ripemd160") C Floor R (conj eq_refl eq_refl)(or_intror eq_refl))as(out & L & Low & Fit).
assert(Add:w2n(out+n2w 12)%w=w2n out+12)by(apply frame_slot_offset;lia).
refine(rmd_older_invocation s _ _ _ bd als art (out+n2w 12)%w a h x pad Cs _ Invoke _ ltac:(lia) H X P ltac:(lia)).
* destruct G as(Gh & Gx & Gp);split;[|split].
-- rewrite(lreach_gkeep(strlit "rmd_h")12 pre_rmd en _ _ C ltac:(vm_compute;reflexivity) R);exact Gh.
-- rewrite(lreach_gkeep(strlit "rmd_x")12 pre_rmd en _ _ C ltac:(vm_compute;reflexivity) R);exact Gx.
-- rewrite(lreach_gkeep(strlit "rmd_pad")12 pre_rmd en _ _ C ltac:(vm_compute;reflexivity) R);exact Gp.
* unfold has_word in L;cbn[eval extra.OPT_MMAP];rewrite L;cbn;rewrite(proj1 WORD_ADD_0);reflexivity.
- destruct r as[[| | | |ret|tag payload|event]|];first[exact Flow|exact Logic.I].
Qed.
End Qz1c81.

Module Qz1c82.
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
Import alignment.
Import SourceSemantics Parameters.
Import Qz3 Qz5 Qz2c0 Qz3d2 Qz86c Qz63 Qz1e Qz81 Qzd4 Qzde.
Open Scope N_scope.
Import Qz5d5 Qz8b1 Qzf21 Qzf0c Qzf62 Qzd7b Qz6f5 Qz4a.
Import Qz54 Qzf57.
Import Qzf68 Qze3 Qz55 Qz2ac Qz18 Qz23 Qz1c78 Qze93 Qzf26 Qze97 Qze5f.

Import Qz1c79 Qz195f Qz378 Qz616 Qz1210 Qz1232 Qz473 Qz31e Qz1212 Qz1213 Qz3ab Qze1 Qz159 Qz1218.


Import Qz1c7d Qz44f Qz1024 Qz1244 Qz1c81 Qz1245.
Local Opaque evaluate.
Import Qz120d Qz17c.

(* Only the late work buffers need a new placement fact. In particular,
   the SHA state and padding already have a fixed layout. *)
Definition late_rooms {F}(s:state 64 F)(limit:N):Prop:=
forall g c v,List.In (g,c)
[(strlit "rmd_x",128);(strlit "rmd_h",40);(strlit "rmd_pad",128);(strlit "b2_v",128)] ->
FLOOKUP(globals s)g=Some(ValWord v) ->w2n v+c<=limit.

Local Lemma static_member g c:
List.In (g,c)[(strlit "rmd_x",128);(strlit "rmd_h",40);(strlit "rmd_pad",128);(strlit "b2_v",128)] ->
List.In (g,c) statT.
Proof. unfold statT;cbn[List.In];tauto. Qed.

Theorem late_rooms_reached {F} root (start:state 64 F) p s lo hi:
code start=guest_table ->root_keeps root=true ->reached root start p s ->
late_rooms start lo ->lo<=hi ->late_rooms s hi.
Proof.
intros C Keeps R Buffers Le g c v I G.
pose proof(static_member g c I)as Member.
unfold root_keeps in Keeps;rewrite forallb_forall in Keeps.
rewrite(proj2(reached_keeps_key _ _ (stat_closed_g g c Member) _ _ _ _ C
(Keeps (g,c) Member) R))in G.
exact(N.le_trans _ _ _ (Buffers g c v I G) Le).
Qed.










Lemma late_rooms_rmd {F}(s:state 64 F) (a:word 64) h x pad:
late_rooms s (w2n a) ->rmd_globals s h x pad ->
w2n h+40<=w2n a /\ w2n x+128<=w2n a /\ w2n pad+128<=w2n a.
Proof.
intros Rooms (H & X & P);split;[|split].
- exact(Rooms _ 40 _ (or_intror(or_introl eq_refl)) H).
- exact(Rooms _ 128 _ (or_introl eq_refl) X).
- exact(Rooms _ 128 _ (or_intror(or_intror(or_introl eq_refl))) P).
Qed.
End Qz1c82.

Module Qz1c83.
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
Import Qz120d Qz11f1 Qz1024 Qz17c Qz60c Qz479 Qz55 Qz477 Qz31e Qz81 Qze1 Qz5 Qz3 Qz41a Qz3ab Qz4f Qz159 Qze89 Qz473.

Open Scope N_scope.
Local Opaque evaluate guest_table.

Local Lemma allocated_statement_has_no_return {F}(s t:state 64 F) key span value:
evaluate(allocate_global_bytes key span,s)<>(Some(panSem.Return value),t).
Proof.
intro Run;unfold allocate_global_bytes in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
destruct(OPT_MMAP _ _)in Run;[|discriminate Run].
destruct(lookup_code _ _ _)as[[pc[ls rt]]|]in Run;[|discriminate Run].
destruct(clock s=?0);[discriminate Run|];rewrite fix_clock_evaluate in Run.
destruct(evaluate(pc,_))as[[out|]z]in Run;[destruct out|];try discriminate Run.
destruct(negb _);[discriminate Run|];destruct(is_valid_value _ _ _ _);discriminate Run.
Qed.


(* Unlike the heap-limit check, this invariant follows the current allocation
   cursor. It also retains any lower bound at entry, even on an early return. *)
Definition room_under_cursor {F}(s:state 64 F) key span floor:Prop:=
exists hp,heap_ptr_at s hp /\floor<=w2n hp<=w2n heap_limit /\
forall v,FLOOKUP(globals s)key=Some(ValWord v) ->w2n v+span<=w2n hp.

Local Definition no_calls (_:funname):=false.
Local Lemma no_calls_closed key:forallb(entry_ok key no_calls)(functions guestAst)=true.
Proof. apply forallb_forall;intros x _;reflexivity. Qed.

Definition cursor_leaf key span (q:prog 64):bool:=
(keeps_key key no_calls q && keeps_key(strlit "heap_ptr")no_calls q) ||
match gapat q with
|Some(g,Const n)=>bool_decide(g<>strlit "heap_ptr") &&
(bool_decide(g<>key) || (span<=?w2n n))
|_=>false end.

Theorem cursor_init_sound {F} p(s t:state 64 F) key span floor ret:
key<>strlit "heap_ptr" ->code s=guest_table ->
invariant_check(cursor_leaf key span)no_calls p=true ->
room_under_cursor s key span floor ->
evaluate(p,s)=(Some(panSem.Return ret),t) ->
room_under_cursor t key span floor.
Proof.
intros Diff C Check Init Run.
assert(Same:forall (x y:state 64 F),memory_globals y=memory_globals x ->
room_under_cursor x key span floor ->room_under_cursor y key span floor).
{ intros x y Eq;unfold room_under_cursor,heap_ptr_at;rewrite(f_equal snd Eq:globals y=globals x);auto. }
refine(invariant_check_sound p s (fun st=>room_under_cursor st key span floor) Same
(cursor_leaf key span)no_calls _ _ p Check s _ t (reached_root _ _) Init Run Logic.I).
2:{ intros q f args Bad;discriminate Bad. }
intros q Leaf x o y At (hp & Ptr & (Low & High) & Old) E Flow.
pose proof(path_code _ _ C _ _ At)as Cx.
unfold cursor_leaf in Leaf;apply orb_true_iff in Leaf as[Keep|Alloc].
- apply andb_true_iff in Keep as(K & H).
exists hp;unfold heap_ptr_at;rewrite(run_keeps_key _ _ (no_calls_closed _) (q,x) Cx H _ _ E),
(run_keeps_key _ _ (no_calls_closed _) (q,x) Cx K _ _ E);auto.
- destruct(gapat q)as[[g arg]|]eqn:A;[|discriminate Alloc].
destruct arg;try discriminate Alloc.
apply andb_true_iff in Alloc as(Fresh & Size);apply bool_decide_spec in Fresh.
pose proof(gapat_sound q g (Const w) A)as ->.
replace w with (n2w(w2n w):word 64)in E by apply n2w_w2n.
destruct o as[[| | | |value|tag exc|evt]|];cbn[launch_flow Qz473.finish_or_error]in Flow;try contradiction.
+ exact(False_rect _(allocated_statement_has_no_return x y g (w2n w) value E)).
+ subst tag;exfalso;exact(evm_free_sound (allocate_global_bytes g (w2n w),x) Cx
ltac:(vm_compute;reflexivity) _ _ E exc eq_refl).
+ destruct(allocate_global_layout x y g (w2n w) hp Cx Ptr High (w2n_lt w) E)
as(Grow & Max & _ & G).
exists (heap_next hp(n2w(w2n w)));split.
* unfold heap_ptr_at;rewrite G,!FLOOKUP_UPDATE;repeat destruct(decide _);congruence.
* split;[lia|];intros v Bind;rewrite G,!FLOOKUP_UPDATE in Bind.
destruct(decide(g=key))as[Eq|Ne].
-- injection Bind as <-;apply orb_true_iff in Size as[Bad|Fits].
++ apply bool_decide_spec in Bad;congruence.
++ apply N.leb_le in Fits;lia.
-- destruct(decide _);[congruence|];specialize(Old v Bind);lia.
Qed.
End Qz1c83.

Module Qz1c84.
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
Import Qz120d Qz11f1 Qz1024 Qz17c Qz60c Qz479 Qz55 Qz477 Qz31e Qz81 Qze1 Qz5 Qz3 Qz41a Qz3ab Qz4f Qz159 Qze89 Qz473.

Open Scope N_scope.
Local Opaque evaluate guest_table.


Import Qz1c83 Qz1c82 Qz8f.

Definition late_sizes:=
[(strlit "rmd_x",128);(strlit "rmd_h",40);(strlit "rmd_pad",128);(strlit "b2_v",128)].
Definition ripe_start:prog 64:=Call(Some(None,None))(strlit "ripemd160_init")[].
Definition blake_start:prog 64:=Call(Some(None,None))(strlit "blake2_init")[].

Local Definition checks p:=forallb(fun gc=>bool_decide(fst gc<>strlit "heap_ptr") &&
invariant_check(cursor_leaf(fst gc)(snd gc))(fun _=>false)p)late_sizes.

Local Example init_checks:
checks(function_body guestFn_ripemd160_init)=true /\
checks(function_body guestFn_blake2_init)=true /\
FLOOKUP guest_table(strlit "ripemd160_init")=Some([],(function_body guestFn_ripemd160_init,One)) /\
FLOOKUP guest_table(strlit "blake2_init")=Some([],(function_body guestFn_blake2_init,One)).
Proof. vm_compute;repeat split;reflexivity. Qed.

Definition buffers_at_cursor {F}(s:state 64 F) floor:Prop:=
exists hp,heap_ptr_at s hp /\floor<=w2n hp<=w2n heap_limit /\late_rooms s (w2n hp).

Lemma cursor_for_all {F}(s:state 64 F) floor:
(forall key span,In(key,span)late_sizes ->room_under_cursor s key span floor) ->
buffers_at_cursor s floor.
Proof.
intros All.
destruct(All _ _ (or_introl eq_refl))as(hp & Ptr & Bound & _).
exists hp;split;[exact Ptr|split;[exact Bound|]].
intros key span v I G;destruct(All key span I)as(q & Hq & _ & Keep).
unfold heap_ptr_at in Ptr,Hq;rewrite Ptr in Hq;injection Hq as <-;exact(Keep v G).
Qed.

Local Lemma init_call {F}(s t:state 64 F) f p floor:
code s=guest_table ->checks p=true ->FLOOKUP guest_table f=Some([],(p,One)) ->
buffers_at_cursor s floor ->evaluate(Call(Some(None,None))f [],s)=(None,t) ->
buffers_at_cursor t floor.
Proof.
intros C Check D (hp & Ptr & Bound & Rooms) Run.
destruct(ordinary_call_exit _ _ _ _ _ Run Logic.I)as(vs & pc & ls & rt & ret & u & [= <-] & Look & Body & _ & ->).
unfold lookup_code in Look;rewrite C,D in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
apply cursor_for_all;intros key span I.
pose proof(proj1(forallb_forall _ _) Check (key,span) I)as Checked.
cbn[fst snd]in Checked;apply andb_true_iff in Checked as(Diff & K);apply bool_decide_spec in Diff.
lazymatch type of Body with evaluate(_,?entry)=_=>refine(cursor_init_sound p entry u key span floor ret Diff C K _ Body)end.
exists hp;split;[exact Ptr|split;[exact Bound|intros v;exact(Rooms key span v I)]].
Qed.

Theorem late_init_install {F}(s u t:state 64 F) hp:
code s=guest_table ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->
late_rooms s (w2n hp) ->
evaluate(ripe_start,s)=(None,u) ->evaluate(blake_start,u)=(None,t) ->
buffers_at_cursor t (w2n hp).
Proof.
intros C Ptr High Old R B;destruct init_checks as(Cr & Cb & Dr & Db).
refine(init_call u t _ _ _ (eq_trans(evaluate_code_invariant _ _ _ _ R) C) Cb Db _ B).
refine(init_call s u _ _ _ C Cr Dr _ R).
exists hp;split;[exact Ptr|split;[split;[apply N.le_refl|exact High]|exact Old]].
Qed.
End Qz1c84.

Module Qz1c85.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qz4f Qz67 Qz5 Qz1.
Open Scope N_scope.
Import panLang.
Import Qz87 Qz4d Qz4e Qz2ef Qz334 Qz76 Qz18.
Import Qz3.
Import Qz335 Qz40 Qz88 Qz11c Qz7b.
Import Qz336 Qz337 Qz81 Qz369 Qz7e Qz2d7 Qz2b0 Qz7c Qz2b1 Qz207 Qzc Qz7f.
Local Opaque evaluate.
Import Qz365 Qz8f Qz175.
Import Ast.
Import Qzd0 Qzdf Qz393.
Import lemmas.
Import Qz42.
Import alist.
Import panProps.
Import Qz64 Qz35d Qz364 Qz51 Qz65 Qz2.
Import asm.
Import Qz394 Qz8c Qz50 Qzde Qz9d.
Import Qz395 Qz396.
Import Qz82 Qz1c Qz7 Qz7b Qz26 Qz1c5 Qz38b Qz55 Qz30a.
Import Qz68 Qz4a.
Import Qzc3 Qz399 Qz79 Qz398.
Import Parameters.
Import Qz39a Qz39c Qz39b Qz39d Qz39e.
Import Qz39f.
Local Opaque guest_table.
Import Qz3a0 Qz3a1 Qz3a2.
Import Qz3a3.
Local Opaque guest_table.
Import Qz3a4 Qz3a5 Qz35c Qz2b5.
Import Qz3a6 Qz3a9 Qz93.
Import Qz3e9 Qz3e8 Qz3ea Qz3eb Qze0 Qz30f Qz309 Qz63.
Import Qz3ec Qz443 Qz446 Qz447.
Import Qz448 Qz449 Qz411 Qz440.
Import Qz318 Qz44a Qz44f Qz44e Qz41a Qz44d Qz44b Qz1e Qz453 Qz23 Qz450.
Import Qz2db Qz2f0 Qz2f1.
Import Qz332 Qz31e Qz31b Qz2f2 Qz319.
Import Qz455 Qz454 Qz5f9 Qz382.
Import Qz5 Qz81 Qz17a Qze1 Qz17b ProtectedGlobal.
Import string.
Open Scope N_scope.


Import Qz17c Qz2f2.
Import Parameters.
Import Qz319 Qz31a Qz31b Qz31c Qz31d.
Import Qz31e Qz2db Qz2f0 Qz2f1 Qz318.
Import Qze3 Qz159 Qz4f Qz601 Qz602 Qz607 Qz5be Qz606 Qz5bc.
Import alignment.
Import Qz608 Qz44f Qz44e Qz453.
Import Qz77f Qz173 Qz3ab Qz41a Qz3ae Qz3ac.
Import Qz7c1 Qz8d4.

Import Qz8df Qz1c84 Qz1c82 Qz5bd Qz120d Qz4 Qz8b9 Qz625 Qz1210.
Local Definition before_ripe:=fst(split_sequence 6 after_sponge_startup).
Local Definition from_ripe:=snd(split_sequence 6 after_sponge_startup).
Local Definition after_blake:=snd(split_sequence 2 from_ripe).
Local Definition ripe_mark(p:prog 64):bool:=
match p with Seq (panLang.Call _ f _) _=>bool_decide(f=strlit "ripemd160_init")|_=>false end.

Local Example late_checks:
forallb(excluded_entry block_allocation_mark fork_startup)(functions guestAst)=true /\
init_spine block_allocation_mark fork_startup 6 after_sponge_startup=true /\
init_spine block_allocation_mark fork_startup 2 from_ripe=true /\
forallb(excluded_entry ripe_mark writer_family)(functions guestAst)=true /\
forallb(fun gc=>keeps_key(fst gc)(sallow(fst gc))after_blake)late_sizes=true /\
excludes_site mem_init_mark after_memory_init after_blake=true /\
check_marks [] after_blake=true /\writes_other_heap after_blake=true /\
forallb(fun gc=>keeps_key(fst gc)(sallow(fst gc))(fst(split_sequence 9 main_body)) &&
(snd gc<=?w2n sponge_frontier))late_sizes=true.
Proof. vm_compute;repeat split;reflexivity. Qed.

Import Qz1c.
Local Opaque evaluate guest_table guestAst.
Local Lemma join_none {F} p q(s u t:state 64 F):
evaluate(p,s)=(None,u) ->evaluate(q,u)=(None,t) ->evaluate(Seq p q,s)=(None,t).
Proof. intros A B;rewrite evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate,A;exact B. Qed.

Theorem late_at_block {F}(s u:state 64 F) p:
mapped s ->base_addr s=n2w sourceBase ->
(forall key span,In(key,span)late_sizes ->FLOOKUP(globals s)key=Some(ValWord(n2w 0))) ->
block_allocation_mark p=true ->reached main_body s p u ->
exists hp,heap_ptr_at u hp /\late_rooms u (w2n hp).
Proof.
intros M Base Zero Mark Path.
destruct late_checks as(Closed & First & Next & Ripe & Keeps & NoInit & Marks & Pure & Old).
change(reached(function_body guestFn_main)s p u)in Path;rewrite main_scratch_prefix in Path.
destruct(before_block_record first_initializer _ s u p (proj1 M) eq_refl eq_refl Mark Path)as(a & Mem & T1).
pose proof(mapped_preserved _ _ _ _ Mem M)as Ma.
destruct(before_block_record sha_start _ a u p (proj1 Ma) eq_refl eq_refl Mark T1)as(b & Sha & T2).
pose proof(mapped_preserved _ _ _ _ Sha Ma)as Mb.
destruct(before_block_record sponge_start _ b u p (proj1 Mb) eq_refl eq_refl Mark T2)as(c & Sponge & T3).
pose proof(post_sponge_cursor s a b c M Base Mem Sha Sponge)as Floor.
pose proof(proj1(mapped_preserved _ _ _ _ Sponge Mb))as Cc.
destruct(skipped_init_spine _ _ _ _ _ _ _ Closed Cc First Mark T3)as(d & Before & T4).
change(evaluate(before_ripe,c)=(None,d))in Before.
pose proof(split_sequence_tail 6 after_sponge_startup c d Before)as ToD.
pose proof(path_code _ _ Cc _ _ ToD)as CodeD.
destruct permanent_sponge_checks as(NoMem & Early & Mk & Wr).
assert(Heap:allocated_through(w2n sponge_frontier)(globals d)).
{ refine(runtime_heap_floor after_sponge_startup c (w2n sponge_frontier) Cc _ ripe_mark Ripe Mk Wr Floor from_ripe d ToD eq_refl).
intros q y args Visit Here;pose proof(excluded_reach _ _ NoMem _ _ _ _ Cc Early Visit)as Ex.
destruct q;cbn[calls_here]in Here;try contradiction;destruct Here as[-> _];discriminate Ex. }
destruct Heap as(hd & Ptr & Low & High).
assert(Members:forall key span,In(key,span)late_sizes ->In(key,span)statT).
{ unfold late_sizes,statT;cbn[In];tauto. }
assert(Initial:late_rooms d (w2n hd)).
{ intros key span v I G.
pose proof(proj1(forallb_forall _ _)Old(key,span)I)as Check.
cbn[fst snd]in Check;apply andb_true_iff in Check as(K & Size);apply N.leb_le in Size.
assert(Run:evaluate(fst(split_sequence 9 main_body),s)=(None,d))by
exact(join_none _ _ _ _ _ Mem (join_none _ _ _ _ _ Sha (join_none _ _ _ _ _ Sponge Before))).
rewrite(run_keeps_key _ _ (stat_closed_g _ _ (Members _ _ I)) (fst(split_sequence 9 main_body),s) (proj1 M) K _ _ Run)in G;cbn[snd]in G;rewrite (Zero _ _ I)in G.
injection G as <-;change(w2n(n2w 0:word 64))with 0;lia. }
destruct(skipped_init_spine _ _ _ _ _ _ _ Closed CodeD Next Mark T4)as(e & Both & Tail).
change(evaluate(Seq ripe_start(Seq blake_start panLang.Skip),d)=(None,e))in Both.
destruct(seq_done _ _ _ _ Both)as(mid & R & Rest).
destruct(seq_done _ _ _ _ Rest)as(last & B & Stop).
rewrite evaluate_eqn in Stop;injection Stop as <-.
destruct(late_init_install d mid last hd CodeD Ptr High Initial R B)as(he & Pe & (_ & Max) & Rooms).
pose proof(path_code from_ripe d CodeD _ _ (split_sequence_tail 2 from_ripe d last Both))as Ce.
assert(End:allocated_through(w2n he)(globals u)).
{ refine(runtime_heap_floor after_blake last (w2n he) Ce _ block_allocation_mark
(proj2 block_record_floor_checks) Marks Pure _ p u Tail Mark).
- intros q y args Visit Here;pose proof(excluded_reach _ _ NoMem _ _ _ _ Ce NoInit Visit)as Ex.
destruct q;cbn[calls_here]in Here;try contradiction;destruct Here as[-> _];discriminate Ex.
- exists he;split;[exact Pe|split;[apply N.le_refl|exact Max]]. }
destruct End as(hp & Q & Le & _);exists hp;split;[exact Q|].
intros key span v I G.
rewrite(proj2(reached_keeps_key _ _ (stat_closed_g _ _ (Members _ _ I)) after_blake last p u Ce
(proj1(forallb_forall _ _)Keeps(key,span)I) Tail))in G.
exact(N.le_trans _ _ _ (Rooms key span v I G) Le).
Qed.
End Qz1c85.

Module Qz1c86.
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

Import Qz1c85 Qz1c84 Qz1c82 Qz120d Qz1210 Qz625 Qz450 Qz4 Qz8df Qz41a Qz44f Qzc74 Qz1c6 Qz320 Qz6a3 Qz2e9 Qz199 Qz4fa Qzfc.
Local Opaque guestAst guest_table evaluate.
Theorem initialized_creation_late input ctxt s0 k u:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->
reached Qz1e.entry_call (set_clock k s0) block_creation u ->
exists hp,heap_ptr_at u hp /\w2n sponge_frontier<=w2n hp<=w2n heap_limit /\late_rooms u (w2n hp).
Proof.
intros D Path;set(s:=set_clock k s0)in *.
assert(M:mapped s)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
assert(Base:base_addr s=n2w sourceBase)by exact(declaration_base _ _ _ D).
pose proof(block_record_permanent_floor s u block_creation M Base eq_refl Path)as(hp & Ptr & Bound).
destruct(reach_first _ _ _ _ Path)as[(Bad & _)|(q & t & Edge & Tail)];[discriminate Bad|].
inversion Edge;subst.
match goal with E:Qz81.entry_call _ _ _ _ _ _ |- _=>destruct E as (vs & Args & L & _);
unfold lookup_code in L;rewrite(proj1 M),entry_declaration in L;destruct(_ && _)%bool in L;[injection L as <- _ _|discriminate] end.
lazymatch type of Tail with reached _ ?x _ _=>set(entry:=x)in Tail end.
assert(Zero:forall key span,List.In(key,span)late_sizes ->FLOOKUP(globals entry)key=Some(ValWord(n2w 0))).
{ intros key span I.
assert(Member:List.In(key,span)statT)by(unfold late_sizes in I;unfold statT;cbn[List.In]in *;tauto).
pose proof(proj1(forallb_forall _ _)precompile_rooms_declared_zero(key,span)Member)as Check.
exact(declared_literal_sound key (n2w 0)guestAst _ _ false
(fun Bad=>False_rect _(Bool.diff_false_true Bad)) D (proj1(proj1(andb_true_iff _ _ )Check))). }
destruct(late_at_block entry u block_creation M Base Zero eq_refl Tail)as(q & Hq & Room).
unfold heap_ptr_at in Hq;change(FLOOKUP(globals u)(strlit "heap_ptr")=Some(ValWord hp))in Ptr.
rewrite Ptr in Hq;injection Hq as <-;exists hp;auto.
Qed.

Theorem initialized_tail_late input ctxt s0 k st:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->
reached Qz1e.entry_call (set_clock k s0) initialized_attempt_tail st ->
exists bs,FLOOKUP(globals st)(strlit "bs")=Some(ValWord bs) /\
w2n sponge_frontier<=w2n bs /\late_rooms st (w2n bs).
Proof.
intros D Site;set(start:=set_clock k s0)in *.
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
set(root:=function_body guestFn_state_init)in *.
destruct(checked_prefix_path _ _ _ _ block_factory_position root _ _ last v (reached_root _ _) Run)
as(u & stop & Path & At & _ & Whole).
pose proof(reached_trans _ _ _ _ _ _ E At)as Creation.
destruct(initialized_creation_late input ctxt s0 k u D Creation)as(bs & Ptr & (Low & High) & Rooms).
pose proof(path_code _ _ (proj1 M) _ _ Creation)as Cu.
destruct(returning_sequence (allocate_global_bytes(strlit "bs")80) block_state_fields u stop v eq_refl Whole)
as(mid & Alloc & Init).
destruct(allocate_global_layout u mid _ 80 bs Cu Ptr High eq_refl Alloc)as(_ & _ & _ & Gl).
destruct(caller_path_exit_memory _ _ _ _ _ Path _ _ Whole)as(z & All & Keep).
change(evaluate(root,set_locals ls(dec_clock pre))=(Some(panSem.Return v),z))in All;rewrite Run in All;injection All as <-.
pose proof(f_equal snd Keep)as G;change(globals last=globals stop)in G.
exists bs;change(globals(set_locals(locals pre)last))with(globals last);rewrite G.
split.
- assert(Cm:code mid=guest_table)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Alloc)Cu).
rewrite(run_keeps_key _ _ (proj1 Qzc74.block_pointer_after_init)
(block_state_fields,mid) Cm ltac:(vm_compute;reflexivity) _ _ Init).
cbn[snd];rewrite Gl,FLOOKUP_UPDATE;reflexivity.
- split;[exact Low|].
intros key span ptr I K;change(FLOOKUP(globals last)key=Some(ValWord ptr))in K;rewrite G in K.
assert(Member:List.In(key,span)statT)by(unfold statT;cbn[List.In]in I|-*;tauto).
assert(Checked:root_keeps block_creation=true)by(vm_compute;reflexivity).
unfold root_keeps in Checked;rewrite forallb_forall in Checked.
rewrite(run_keeps_key _ _ (stat_closed_g _ _ Member)(block_creation,u) Cu
(Checked(key,span)Member) _ _ Whole)in K.
exact(Rooms key span ptr I K).
Qed.
End Qz1c86.

Module Qz1c87.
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
Import alignment.
Import SourceSemantics Parameters.
Import Qz3 Qz5 Qz2c0 Qz3d2 Qz86c Qz63 Qz1e Qz81 Qzd4 Qzde.
Open Scope N_scope.
Import Qz5d5 Qz8b1 Qzf21 Qzf0c Qzf62 Qzd7b Qz6f5 Qz4a.
Import Qz54 Qzf57.
Import Qzf68 Qze3 Qz55 Qz2ac Qz18 Qz23 Qz1c78 Qze93 Qzf26 Qze97 Qze5f.

Import Qz1c79 Qz195f Qz378 Qz616 Qz1210 Qz1232 Qz473 Qz31e Qz1212 Qz1213 Qz3ab Qze1 Qz159 Qz1218.


Import Qz1c7d Qz44f Qz1024 Qz1244 Qz1c81 Qz1245.
Local Opaque evaluate.
Import Qz120d Qz17c.
Import Qz1c82.

Import Qz1c86 Qz876 Qz6ad Qzc74 Qz32a.
Local Definition gas_pop (p:prog 64):bool:=
match p with DecCall k _ f _ _=>bool_decide(k=strlit "gasv" /\ f=strlit "stack_pop")|_=>false end.
Local Definition before_gas:=outside_names(List.map strlit
["execute_block";"op_call";"op_callcode";"op_delegatecall";"op_dispatch";"op_staticcall";
"process_checked_system_transaction";"process_create_message";"process_general_purpose_requests";
"process_message";"process_message_call";"process_transaction";"process_unchecked_system_transaction";"run_frames"]).
Local Example quiet_after_init:
forallb(cut_entry tail_marker gas_pop before_gas)(functions guestAst)=true /\
before_cut tail_marker gas_pop before_gas Qz1e.entry_call=true /\
before_cut tail_marker gas_pop before_gas (function_body guestFn_op_staticcall)=false /\
before_cut tail_marker gas_pop before_gas (function_body guestFn_op_delegatecall)=false /\
root_keeps initialized_attempt_tail=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
End Qz1c87.

Module Qz1c88.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz3 Qz5 Qz1 Qz2c8 Qz2b5 Qz17b Qz2c Qz899 Qz8b0 Qz378 Qz101d Qzde Qz4a Qzd4 Qz8b1 Qz8b5 Qz1bd Qz1da Qz1a9 Qz1b3 Qz81 Qz54.
Open Scope N_scope.
Import Parameters.
Import Qzd65 Qzd66 Qzddd Qz18 ProtectedGlobal Qz159 Qze3.
Import Qzdde Qz3c8.
Import Qze66 Qz4c0 Qz4b7 Qzd4 Qz4a.
Import Qze67 Qze6a Qze68 Qz479 Qz31e Qze50 Qzdf7 Qz2ac Qze1.
Import Qze6b Qz2ee Qz2c2 Qz1a9 Qze65 Qz10 Qzc Qz477.
Import Qze72 Qze6f.
Import Qzfc7 Qz4c4 Qz4c6 Qze73 Qz8b6 Qz2c8 Qz2b5 Qze71 Qze6c Qzf24 Qz60f Qzfd3 RunInvCont Qzfcc Qzfaf Qzf98 Qzfa1.
Import SiteEm Qzfd4 Qzfd1 Qz459 Qz458 Qz45c Qze82 Qz318 Qze78 Qzfd6 PlacedSites Qze8f HandlerFam3 Qze8e Qzfd7 Qzfc8 CoreSites2 Qzfa3 Qzfc3 Qze7a Qze7e Qze7d Qz1a8 Qzfc9 Qzfca Qze89 Qz473 Qz4f Qz63 Qz67 Qz2ef Qz4f9 Qz1010 Qzfb5 Qzfb4 Qzea Qzfab Qz8c Qz18e Qz190 Qz120 Qz4f5 Qzfbd Qzfbe Qzfbb Qzfbc Qz173 Qz55 Qzf9f Qzdd Qzdb Qzf9e Qzfa9 Qz149 Qz3d2 Qze77 Qz68 Qz1011 Qz1018 Qz1019 Qz101a Qz101c Qz418 Qz416 Qz414 Qz7 Qz378 Qzfbf Qz1017 Qz17d Qz9d Qz100e Qz100f Qzfd5 Qzfcf CoreSites3 Qz4d Qz1c6 Qz100d Qz17b Qz101e Qz17a Qz97d Qz101f Qz1020 Qz1021 Qzc14 Qze79 Qz1022 Qz1023 Qz1024 Qz101d Qz17c Qz11f1.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import Qz1024 Qz1216.
Import Qz1220 Qz2ef Qz67 Qz4f.
Local Opaque guest_table guestAst evaluate dispatcher.

(* Keep the original checker and its certificates. Strengthen the interpretation
   of each span so subranges cannot cross the protected memory word. *)
Section Separated.
Variable cell:word 64.
Definition apart_span (H:N)(p:word 64)(n:N):Prop:=
w2n p+n<=H /\ (w2n p+n<=w2n cell \/ w2n cell+8<=w2n p).


Definition sepH {F}(H:N)(env:renv)(s:state 64 F):=forall x c p,In(x,c)env ->FLOOKUP(locals s)x=Some(ValWord p) ->apart_span H p c.
Definition sepG {F}(H:N)(stat:renv)(s:state 64 F):=forall g c p,In(g,c)stat ->FLOOKUP(globals s)g=Some(ValWord p) ->apart_span H p c.
Lemma sep_keep {F} H env pr(s u:state 64 F):sepH H env s ->(forall k,pr k=true ->FLOOKUP(locals u)k=FLOOKUP(locals s)k) ->sepH H(ck pr env)u.
Proof. intros O K x c p I L;destruct(ck_sub pr env x c I)as(I' & Px);rewrite(K x Px)in L;exact(O x c p I' L). Qed.
Lemma ptr_apart {F} H env(s:state 64 F) e n a:H<dimword 64 ->sepH H env s ->ptr_ok env e n=true ->eval s e=Some(ValWord a) ->apart_span H a n.
Proof.
intros Hd O P E;unfold ptr_ok in P;destruct(pform e)as[[x c]|]eqn:Pf;[|discriminate P].
destruct(cmem_in _ _ _ P)as(r & I & Le);destruct(pform_sound s e x c a Pf E)as(p & Lp & Wa).
pose proof(O _ _ _ I Lp)as Bd;unfold apart_span in *;rewrite Wa by lia;lia.
Qed.
Lemma gptr_apart {F} H stat(s:state 64 F) e n a:H<dimword 64 ->sepG H stat s ->gptr_ok stat e n=true ->eval s e=Some(ValWord a) ->apart_span H a n.
Proof.
intros Hd O P E;unfold gptr_ok in P;destruct(gform e)as[[x c]|]eqn:Pf;[|discriminate P].
destruct(cmem_in _ _ _ P)as(r & I & Le);destruct(gform_sound s e x c a Pf E)as(p & Lp & Wa).
pose proof(O _ _ _ I Lp)as Bd;unfold apart_span in *;rewrite Wa by lia;lia.
Qed.
Theorem idx_apart {F}(s:state 64 F) x i(p iv k a:word 64) b n H:H<dimword 64 ->
FLOOKUP(locals s)x=Some(ValWord p) ->FLOOKUP(locals s)i=Some(ValWord iv) ->w2n iv<b ->n<=w2n k ->apart_span H p (b*w2n k) ->
(eval s(Op asm.Add[Var Local x;Panop Mul[Var Local i;Const k]])=Some(ValWord a) \/
eval s(Op asm.Add[Var Local x;Panop Mul[Const k;Var Local i]])=Some(ValWord a)) ->apart_span H a n.
Proof.
intros Hd Lx Li Lt Ln Room E;unfold apart_span in *;destruct(mul_word_eval s i iv k Li)as(M1 & M2).
assert(Mk:w2n iv*w2n k<dimword 64)by nia.
destruct E as[E|E];destruct(add_inputs _ _ _ _ E)as(aa & bb & A1 & B1 & Ed);injection Ed as ->;
cbn[eval]in A1;rewrite Lx in A1;injection A1 as <-;[rewrite M1 in B1|rewrite M2 in B1];injection B1 as <-.
- rewrite wadd by(rewrite wmul_small by exact Mk;nia);rewrite wmul_small by exact Mk;nia.
- rewrite(WORD_MULT_COMM k iv).
rewrite wadd by(rewrite wmul_small by exact Mk;nia);rewrite wmul_small by exact Mk;nia.
Qed.
Lemma idx_room_apart {F}(s:state 64 F) H b E k ie val lo hi r pb:H<dimword 64 ->iok ie s ->aev ie [] E=Some(lo,hi) ->hi*w2n k<=r ->
eval s b=Some(ValWord pb) ->apart_span H pb r ->eval s(Op asm.Add[b;Panop Mul[E;Const k]])=Some val ->
exists w,val=ValWord w /\apart_span H w (r-hi*w2n k).
Proof.
intros Hd Ii Ae Le Eb Rb Ev;unfold apart_span in *.
destruct(add_inputs _ _ _ _ Ev)as(pa & mb & Ea & Mb & ->);rewrite Eb in Ea;injection Ea as <-.
cbn[eval extra.OPT_MMAP]in Mb;destruct(eval s E)as[ve|]eqn:Ee;[|discriminate Mb].
destruct(aev_sound ie [] s Ii(rok_nil s)E lo hi ve Ae Ee)as(xe & -> & Bx);cbn in Mb;injection Mb as <-.
exists(pb+xe*k)%w;split;[reflexivity|].
assert(Mk:w2n xe*w2n k<=hi*w2n k)by(apply N.mul_le_mono_r;lia).
assert(Mk':w2n xe*w2n k<dimword 64)by lia.
rewrite wadd by(rewrite wmul_small by exact Mk';lia);rewrite wmul_small by exact Mk';lia.
Qed.
Theorem alloc_apart {F}(x z:state 64 F) args b ls rt(nv:word 64) v:code x=guest_table ->
entry_call x(strlit "alloc")args b ls rt ->extra.OPT_MMAP(eval x)args=Some[ValWord nv] ->
(exists hp,FLOOKUP(globals x)(strlit "heap_ptr")=Some(ValWord hp) /\w2n cell+8<=w2n hp<=scratchStart) ->
evaluate(b,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->exists p,v=ValWord p /\apart_span scratchStart p (w2n nv).
Proof.
intros C(vs & A' & L & _)A(hp & Hp & Low & Hle)E;rewrite A in A';injection A' as <-.
rewrite C in L;destruct(unary_entry_value _ _ _ _ _ _ _ _ alloc_lookup_fields L)as(m & Eq & Arg & ->).
injection Eq as <-.
assert(Ce:code(set_locals ls(dec_clock x))=guest_table)by exact C.
destruct(heap_alloc_return(set_locals ls(dec_clock x))z nv v Ce Arg E)as(p & Hp' & Room & Upper & -> & _ & _).
change(FLOOKUP(globals x)(strlit "heap_ptr")=Some(ValWord p))in Hp';rewrite Hp in Hp';injection Hp' as <-.
exists hp;split;[reflexivity|].
unfold apart_span;change(w2n heap_limit)with 2952790016 in *;change scratchStart with 2952790016 in *;specialize(Room Hle);lia.
Qed.
End Separated.
End Qz1c88.

Module Qz1c89.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz3 Qz5 Qz1 Qz2c8 Qz2b5 Qz17b Qz2c Qz899 Qz8b0 Qz378 Qz101d Qzde Qz4a Qzd4 Qz8b1 Qz8b5 Qz1bd Qz1da Qz1a9 Qz1b3 Qz81 Qz54.
Open Scope N_scope.
Import Parameters.
Import Qzd65 Qzd66 Qzddd Qz18 ProtectedGlobal Qz159 Qze3.
Import Qzdde Qz3c8.
Import Qze66 Qz4c0 Qz4b7 Qzd4 Qz4a.
Import Qze67 Qze6a Qze68 Qz479 Qz31e Qze50 Qzdf7 Qz2ac Qze1.
Import Qze6b Qz2ee Qz2c2 Qz1a9 Qze65 Qz10 Qzc Qz477.
Import Qze72 Qze6f.
Import Qzfc7 Qz4c4 Qz4c6 Qze73 Qz8b6 Qz2c8 Qz2b5 Qze71 Qze6c Qzf24 Qz60f Qzfd3 RunInvCont Qzfcc Qzfaf Qzf98 Qzfa1.
Import SiteEm Qzfd4 Qzfd1 Qz459 Qz458 Qz45c Qze82 Qz318 Qze78 Qzfd6 PlacedSites Qze8f HandlerFam3 Qze8e Qzfd7 Qzfc8 CoreSites2 Qzfa3 Qzfc3 Qze7a Qze7e Qze7d Qz1a8 Qzfc9 Qzfca Qze89 Qz473 Qz4f Qz63 Qz67 Qz2ef Qz4f9 Qz1010 Qzfb5 Qzfb4 Qzea Qzfab Qz8c Qz18e Qz190 Qz120 Qz4f5 Qzfbd Qzfbe Qzfbb Qzfbc Qz173 Qz55 Qzf9f Qzdd Qzdb Qzf9e Qzfa9 Qz149 Qz3d2 Qze77 Qz68 Qz1011 Qz1018 Qz1019 Qz101a Qz101c Qz418 Qz416 Qz414 Qz7 Qz378 Qzfbf Qz1017 Qz17d Qz9d Qz100e Qz100f Qzfd5 Qzfcf CoreSites3 Qz4d Qz1c6 Qz100d Qz17b Qz101e Qz17a Qz97d Qz101f Qz1020 Qz1021 Qzc14 Qze79 Qz1022 Qz1023 Qz1024 Qz101d Qz17c Qz11f1.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import Qz1024 Qz1216.
Import Qz1220 Qz2ef Qz67 Qz4f.
Local Opaque guest_table guestAst evaluate dispatcher.
Import Qz1c88.

(* The interval and shape checks are unchanged. Interpret every checked
   pointer contract as a span separated from one fixed word. *)
Section SepI.
Variable cell:word 64.
Variable isW:funname->bool.
Variable wreq:funname->list(exp 64)->option(list(exp 64*N)).
Variable spec:funname->list(nat*N).
Variable inS:funname->bool.
Variable stat:renv.
(* Parameter interval contracts: (j,(lo,hi)) means argument j is a word in [lo,hi]; checked at every non-summarized call. *)
Variable ispec:funname->list(nat*(N*N)).
Lemma sep_ptr2_sound {F} H env ix(s:state 64 F) e n a:H<dimword 64 ->sepH cell H env s ->okIx ix s ->sepG cell H stat s ->ptr_ok2 stat env ix e n=true ->
eval s e=Some(ValWord a) ->apart_span cell H a n.
Proof.
intros Hd O Oi Og P E;apply orb_true_iff in P as[P|P];[|exact(gptr_apart cell H stat s e n a Hd Og P E)].
apply orb_true_iff in P as[P|P];[exact(ptr_apart cell H env s e n a Hd O P E)|].
unfold iptr_ok in P;destruct(ipat e)as[[[[x i]k]o]|]eqn:Ip;[|discriminate P].
apply andb_true_iff in P as(Ln & Ex);apply N.leb_le in Ln.
apply existsb_exists in Ex as([i' bnd] & Ib & Q);apply andb_true_iff in Q as(Q1 & Q2);apply bool_decide_spec in Q1;cbn in Q1,Q2;subst i'.
destruct(cmem_in _ _ _ Q2)as(r & Ir & Le).
pose proof(ipat_sound e x i k o Ip)as ->.
assert(Lk:exists p iv,FLOOKUP(locals s)x=Some(ValWord p) /\FLOOKUP(locals s)i=Some(ValWord iv)).
{ destruct o;destruct(add_inputs _ _ _ _ E)as(aa & bb & A1 & B1 & _);cbn[eval]in A1;
cbn[eval extra.OPT_MMAP]in B1;destruct(FLOOKUP(locals s)i)as[[[iv]| |]|];cbn in B1;try discriminate B1;exists aa,iv;auto. }
destruct Lk as(p & iv & Lx & Li).
pose proof(O _ _ _ Ir Lx)as Rm;pose proof(Oi _ _ _ Ib Li)as Lt.
refine(idx_apart cell s x i p iv k a bnd n H Hd Lx Li Lt Ln ltac:(unfold apart_span in *;nia)_).
destruct o;[left|right];exact E.
Qed.
Lemma sep_decenv_ok {F} H env(s:state 64 F) x e0 val:H<dimword 64 ->sepH cell H env s ->sepG cell H stat s ->eval s e0=Some val ->sepH cell H(decenv stat x e0 env)(set_var x val s).
Proof.
intros Hd O Og Ev.
assert(Kp:sepH cell H(ck(neqv x)env)(set_var x val s))by(apply(sep_keep cell H env _ s _ O);intros k K;apply set_var_key;exact(neqv_true x k K)).
unfold decenv;destruct(pform e0)as[[y c]|]eqn:Pf.
- destruct(aget env y)as[r|]eqn:Ag;[|exact Kp];destruct(c<=?r)eqn:Lr;[|exact Kp];apply N.leb_le in Lr.
intros z c' p0[Eq|I];[|exact(Kp z c' p0 I)].
injection Eq as <- <-;rewrite setv_here;intro Q;injection Q as ->.
destruct(pform_sound s e0 y c p0 Pf Ev)as(p & Lp & Wa);pose proof(O _ _ _(aget_in _ _ _ Ag)Lp)as Bd.
unfold apart_span in *;rewrite Wa by lia;lia.
- destruct(gform e0)as[[g c]|]eqn:Gf;[|exact Kp];destruct(aget stat g)as[r|]eqn:Ag;[|exact Kp];destruct(c<=?r)eqn:Lr;[|exact Kp];apply N.leb_le in Lr.
intros z c' p0[Eq|I];[|exact(Kp z c' p0 I)].
injection Eq as <- <-;rewrite setv_here;intro Q;injection Q as ->.
destruct(gform_sound s e0 g c p0 Gf Ev)as(p & Lp & Wa);pose proof(Og _ _ _(aget_in _ _ _ Ag)Lp)as Bd.
unfold apart_span in *;rewrite Wa by lia;lia.
Qed.
Lemma sep_decI_ok {F} H env ie(s:state 64 F) y e0 val:H<dimword 64 ->sepH cell H env s ->sepG cell H stat s ->iok ie s ->eval s e0=Some val ->sepH cell H(decI stat y e0 env ie)(set_var y val s).
Proof.
intros Hd O Og Ii Ev.
assert(Kp:sepH cell H(ck(neqv y)env)(set_var y val s))by(apply(sep_keep cell H env _ s _ O);intros k K;apply set_var_key;exact(neqv_true y k K)).
pose proof(sep_decenv_ok H env s y e0 val Hd O Og Ev)as Df.
unfold decI;destruct(dpat e0)as[[[[gl x]E]k]|]eqn:Dp;[|exact Df].
pose proof(dpat_sound e0 gl x E k Dp)as Sh.
destruct(if gl then aget stat x else aget env x)as[r|]eqn:Ag;[|exact Df];destruct(aev ie [] E)as[[lo hi]|]eqn:Ae;[|exact Df].
destruct(hi*w2n k<=?r)eqn:Le;[|exact Df];apply N.leb_le in Le.
intros z c' p0[Eq|I];[|exact(Kp z c' p0 I)].
injection Eq as <- <-;rewrite setv_here;intro Q;injection Q as ->.
rewrite Sh in Ev;destruct(add_inputs _ _ _ _ Ev)as(pa & mb & Ea & _ & _).
assert(Rb:apart_span cell H pa r).
{ destruct gl;cbn[eval]in Ea;[exact(Og _ _ _(aget_in _ _ _ Ag)Ea)|exact(O _ _ _(aget_in _ _ _ Ag)Ea)]. }
destruct(idx_room_apart cell s H _ E k ie(ValWord p0)lo hi r pa Hd Ii Ae Le Ea Rb Ev)as(w & Q & B);injection Q as ->;exact B.
Qed.
Lemma sep_wcall_site {F} H env ix f args(s:state 64 F):H<dimword 64 ->callok isW wreq spec inS stat env ix f args=true ->isW f=true ->sepH cell H env s ->okIx ix s ->sepG cell H stat s ->
exists rs,wreq f args=Some rs /\forall x n a,In(x,n)rs ->eval s x=Some(ValWord a) ->apart_span cell H a n.
Proof.
intros Hd A Wf O Oi Og;unfold callok in A;rewrite Wf in A;destruct(wreq f args)as[rs|];[|discriminate A].
exists rs;split;[reflexivity|];intros x n a I E;rewrite forallb_forall in A;exact(sep_ptr2_sound H env ix s x n a Hd O Oi Og(A(x,n)I)E).
Qed.
Lemma sep_scall_site {F} H env ix f args(s:state 64 F):H<dimword 64 ->callok isW wreq spec inS stat env ix f args=true ->isW f=false ->sepH cell H env s ->okIx ix s ->sepG cell H stat s ->
inS f=true /\forall j r x a,In(j,r)(spec f) ->nth_error args j=Some x ->eval s x=Some(ValWord a) ->apart_span cell H a r.
Proof.
intros Hd A Wf O Oi Og;unfold callok in A;rewrite Wf in A;apply andb_true_iff in A as(Si & A);split;[exact Si|].
intros j r x a I N E;rewrite forallb_forall in A;pose proof(A(j,r)I)as P;cbn[fst snd]in P;rewrite N in P.
exact(sep_ptr2_sound H env ix s x r a Hd O Oi Og P E).
Qed.
Section ActI.
Context {F:Type}(H:N)(b:prog 64)(e:state 64 F).
Hypothesis C:code e=guest_table.
Hypothesis Hd:H<dimword 64.
Hypothesis HS:scratchStart<=H.
Hypothesis HA:forall y sh args tl(s:state 64 F),lreach b e(DecCall y sh(strlit "alloc")args tl)s ->
exists hp,FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) /\w2n cell+8<=w2n hp<=scratchStart.
Hypothesis HG:forall p(s:state 64 F),lreach b e p s ->sepG cell H stat s.
Lemma sep_chkI_step se env ix ie p(s:state 64 F) q u:lreach b e p s ->chkI isW wreq spec inS stat ispec se env ix ie p=true ->sepH cell H env s ->okIx ix s ->iok ie s ->sok se s ->lchild p s q u ->
exists se' env' ix' ie',chkI isW wreq spec inS stat ispec se' env' ix' ie' q=true /\sepH cell H env' u /\okIx ix' u /\iok ie' u /\sok se' u.
Proof.
intros At A O Oi Ii So L;pose proof(lreach_code b e p s C At)as Cs.
destruct L;cbn[chkI]in A;repeat rewrite andb_true_iff in A.
- exists((x,sh)::se),(decI stat x e0 env ie),(ck(neqv x)ix),(iassign ie [] x e0);split;[exact A|split;[|split;[|split]]].
+ exact(sep_decI_ok H env ie s x e0 val Hd O(HG _ _ At)Ii H0).
+ apply(okIx_keep ix _ s _ Oi);intros k K;apply set_var_key;exact(neqv_true x k K).
+ exact(iassign_ok [] s x e0 val ie Ii(rok_nil s)H0).
+ exact(sok_cons se s x sh val So(eq_sym H1)).
- exists se,env,ix,ie;split;[tauto|split;[|split;[|split]];assumption].
- exists se,(ck(fun k=>keeps_local k p)env),(ck(fun k=>keeps_local k p)ix),(post [] p ie);split;[tauto|split;[|split;[|split]]].
+ apply(sep_keep cell H env _ s u O);intros k K;exact(keeps_local_sound k(p,s)K None u H0(or_introl eq_refl)).
+ apply(okIx_keep ix _ s u Oi);intros k K;exact(keeps_local_sound k(p,s)K None u H0(or_introl eq_refl)).
+ exact(post_sound [](p,s)ie None u eq_refl Ii(rok_nil s)H0(or_introl eq_refl)).
+ exact(sok_SP se s u So(run_keeps_shapes(p,s)None u H0(or_introl eq_refl))).
- destruct(negb(bool_decide(w=n2w 0)))eqn:Z.
+ exists se,env,ix,(refT [] g ie);split;[tauto|split;[exact O|split;[exact Oi|split;[|exact So]]]].
apply negb_true_iff in Z;exact(refT_ok [] g ie s w Ii(rok_nil s)H0(fun Q=>ltac:(rewrite(proj2(bool_decide_spec _)Q)in Z;discriminate Z))).
+ exists se,env,ix,(refF g ie);split;[tauto|split;[exact O|split;[exact Oi|split;[|exact So]]]].
apply negb_false_iff in Z;apply bool_decide_spec in Z;subst w;exact(refF_ok g ie s Ii H0).
- destruct(ifix(fun J0=>post [] p(refT [] g J0))8 ie)as[J|]eqn:Fx;[|discriminate A].
destruct(ifix_spec(F:=F)_ _ _ _ Fx)as(Cl & Mono).
exists se,(ck(fun k=>keeps_local k p)env),(ixadd g(ck(fun k=>keeps_local k p)ix)),(refT [] g J);split;[exact A|split;[|split;[|split]]].
+ apply(sep_keep cell H env _ s _ O);intros k K;reflexivity.
+ exact(ixadd_ok g _ s w(okIx_keep ix _ s s Oi(fun k _=>eq_refl))H0 H1:okIx _(dec_clock s)).
+ exact(refT_ok [] g J s w(Mono s Ii)(rok_nil s)H0 H1:iok _(dec_clock s)).
+ intros x sh G;exact(So x sh G).
- destruct(ifix(fun J0=>post [] p(refT [] g J0))8 ie)as[J|]eqn:Fx;[|discriminate A].
destruct(ifix_spec(F:=F)_ _ _ _ Fx)as(Cl & Mono).
lazymatch goal with Hr:r=None \/r=Some Continue,Ev:evaluate(p,dec_clock s)=(r,u),G:eval s g=Some(ValWord w),Nz:w<>n2w 0 |- _=>
assert(NE:normal_end r)by(destruct Hr as[-> | ->];[left|right;right];reflexivity);
exists se,(ck(fun k=>keeps_local k p)env),(ck(fun k=>keeps_local k p)ix),J;split;[cbn[chkI];rewrite(ifix_closed _ 7 J Cl),!ck_idem;exact A|split;[|split;[|split]]];
[apply(sep_keep cell H env _ s u O);intros k K;exact(keeps_local_sound k(p,dec_clock s)K r u Ev NE)
|apply(okIx_keep ix _ s u Oi);intros k K;exact(keeps_local_sound k(p,dec_clock s)K r u Ev NE)
|refine(iok_sub _ _ u Cl(post_sound [](p,dec_clock s)(refT [] g J)r u eq_refl _(rok_nil _)Ev NE));exact(refT_ok [] g J s w(Mono s Ii)(rok_nil s)G Nz:iok _(dec_clock s))
|exact(sok_SP se(dec_clock s)u So(run_keeps_shapes(p,dec_clock s)r u Ev NE))] end.
- destruct A as(_ & A);exists(srem key se),(ck(neqv key)env),(ck(neqv key)ix),(ikill key ie);split;[exact A|split;[|split;[|split]]].
+ apply(sep_keep cell H env _ s _ O);intros k K;rewrite set_var_key by exact(neqv_true key k K);reflexivity.
+ apply(okIx_keep ix _ s _ Oi);intros k K;rewrite set_var_key by exact(neqv_true key k K);reflexivity.
+ apply(iok_kill key ie s _ Ii);intros k Nk;rewrite set_var_key by(intro Q;exact(Nk(eq_sym Q)));reflexivity.
+ apply(sok_rem se s _ key So);intros x N;rewrite set_var_key by(intro Q;exact(N(eq_sym Q)));reflexivity.
- destruct A as(_ & A);exists((key,sh)::se),(cbdc2 key f args env),(ck(neqv key)ix),(ikill key ie);split;[exact A|split;[|split;[|split]]].
4:{ assert(So':sok se(set_locals(locals s)u))by(intros x sh' G;exact(So x sh' G)).
lazymatch goal with Hs:shape_of val=sh |- _=>exact(sok_cons se _ key sh val So' Hs) end. }
3:{ apply(iok_kill key ie s _ Ii);intros k Nk;rewrite set_var_key by(intro Q;exact(Nk(eq_sym Q)));reflexivity. }
2:{ apply(okIx_keep ix _ s _ Oi);intros k K;rewrite set_var_key by exact(neqv_true key k K);reflexivity. }
assert(Keep:sepH cell H(ck(neqv key)env)(set_var key val(set_locals(locals s)u))).
{ apply(sep_keep cell H env _ s _ O);intros k K;rewrite set_var_key by exact(neqv_true key k K);reflexivity. }
destruct(bool_decide(f=strlit "alloc"))eqn:Fa;[|unfold cbdc2;rewrite Fa;exact Keep].
apply bool_decide_spec in Fa;subst f;unfold cbdc2;rewrite(proj2(bool_decide_spec _)eq_refl).
destruct args as[|a0[|a1 rest]];try exact Keep;destruct(cval a0)as[w|]eqn:Cw;[|exact Keep].
assert(Ar':extra.OPT_MMAP(eval s)[a0]=Some[ValWord w])by(cbn[extra.OPT_MMAP];rewrite(cval_sound s a0 w Cw);reflexivity).
lazymatch goal with En:entry_call s _ _ body ls rt,Ev:evaluate(body,_)=(Some(panSem.Return val),u)|- _=>
destruct(alloc_apart cell s u _ body ls rt w val Cs En Ar'(HA key sh _ q s At)Ev)as(pp & -> & Bd) end.
intros x0 c0 p0[Eq|I];[|exact(Keep x0 c0 p0 I)].
injection Eq as <- <-;rewrite setv_here;intro Q;injection Q as <-;unfold apart_span in *;lia.
Qed.
Theorem sep_chkI_sound se env ix ie q(u:state 64 F):chkI isW wreq spec inS stat ispec se env ix ie b=true ->sepH cell H env e ->okIx ix e ->iok ie e ->sok se e ->lreach b e q u ->
exists se' env' ix' ie',chkI isW wreq spec inS stat ispec se' env' ix' ie' q=true /\sepH cell H env' u /\okIx ix' u /\iok ie' u /\sok se' u.
Proof.
intros A O Oi Ii So R;induction R as[|p s q u R IH L];[exists se,env,ix,ie;auto|].
destruct IH as(se' & env' & ix' & ie' & A' & O' & Oi' & Ii' & S');exact(sep_chkI_step se' env' ix' ie' p s q u R A' O' Oi' Ii' S' L).
Qed.
End ActI.
Lemma sep_storeI_site {F} H se env ix ie de dv(s:state 64 F) dst v:H<dimword 64 ->chkI isW wreq spec inS stat ispec se env ix ie(panLang.Store de dv)=true ->ev_offset de=None ->
sepH cell H env s ->okIx ix s ->iok ie s ->sepG cell H stat s ->sok se s ->eval s de=Some(ValWord dst) ->eval s dv=Some v ->apart_span cell H dst (8*LENGTH(flatten v)).
Proof.
intros Hd A K O Oi Ii Og So D V;cbn[chkI]in A;rewrite K in A;destruct(vsize se dv)as[n|]eqn:Vs;[|discriminate A].
rewrite(vsize_sound se s dv v n So V Vs);exact(sep_ptr2_sound H env _ s de(8*n)dst Hd O(okIx_app _ _ s(okIx_ixi ie s Ii)Oi)Og A D).
Qed.
Lemma sep_byteI_site {F} H se env ix ie de dv(s:state 64 F) dst:H<dimword 64 ->chkI isW wreq spec inS stat ispec se env ix ie(StoreByte de dv)=true ->
sepH cell H env s ->okIx ix s ->iok ie s ->sepG cell H stat s ->eval s de=Some(ValWord dst) ->apart_span cell H dst 1.
Proof. intros Hd A O Oi Ii Og D;cbn[chkI]in A;exact(sep_ptr2_sound H env _ s de 1 dst Hd O(okIx_app _ _ s(okIx_ixi ie s Ii)Oi)Og A D). Qed.
Lemma sep_entry_okI {F} H(s:state 64 F) f args bd ls rt:H<dimword 64 ->code s=guest_table ->entry_call s f args bd ls rt ->
fcheckI isW wreq spec inS stat ispec f=true ->
(forall j r x a,In(j,r)(spec f) ->nth_error args j=Some x ->eval s x=Some(ValWord a) ->apart_span cell H a r) ->
(forall j lo hi x,In(j,(lo,hi))(ispec f) ->nth_error args j=Some x ->exists w,eval s x=Some(ValWord w) /\lo<=w2n w<=hi) ->
chkI isW wreq spec inS stat ispec (params f)(env0 spec f)[] (ie0 ispec f)bd=true /\sepH cell H(env0 spec f)(set_locals ls(dec_clock s)) /\sok(params f)(set_locals ls(dec_clock s)) /\
iok(ie0 ispec f)(set_locals ls(dec_clock s)).
Proof.
intros Hd C(vs & Av & L & _)Fc Sp Ip;unfold lookup_code in L;rewrite C in L.
unfold fcheckI,ie0,env0,pname,params in *;destruct(FLOOKUP guest_table f)as[[ps[bd0 rt0]]|]eqn:D;[|discriminate L].
destruct(ALL_DISTINCT _ && _)%bool eqn:Acc in L;[injection L as <- <- <-|discriminate L].
apply andb_true_iff in Acc as(Dist & Rel);apply bool_decide_spec in Rel;apply ALL_DISTINCT_NoDup_list in Dist.
apply andb_true_iff in Fc as(Idx & Ck);apply andb_true_iff in Idx as(Idx & Idx2);split;[exact Ck|].
assert(Ln:length(MAP fst ps)=length vs)by(rewrite length_map;exact(rel_len _ _ Rel)).
assert(Look:forall j x sh,nth_error ps j=Some(x,sh) ->FLOOKUP(FEMPTY |++ ZIP(MAP fst ps,vs))x=nth_error vs j).
{ intros j x sh Nj;apply zip_nth;[exact Dist|exact Ln|rewrite nth_error_map,Nj;reflexivity]. }
split;[|split].
- intros x c p I Lk;apply in_map_iff in I as([j r] & Eq & I);injection Eq as <- <-;cbn[fst snd].
rewrite forallb_forall in Idx;pose proof(Idx(j,r)I)as Lj;apply Nat.ltb_lt in Lj;cbn[fst]in Lj.
destruct(nth_error ps j)as[[x sh]|]eqn:Nj;[|apply nth_error_None in Nj;lia].
change(FLOOKUP(FEMPTY |++ ZIP(MAP fst ps,vs))x=Some(ValWord p))in Lk;rewrite(Look j x sh Nj)in Lk.
destruct(mmap_nth_rev _ _ _ j _ Av Lk)as(xe & Nx & Ex);exact(Sp j r xe p I Nx Ex).
- intros x sh G;destruct(sget_nth ps x sh G)as(j & Nj).
destruct(nth_error vs j)as[v|]eqn:Nv.
+ exists v;split;[change(FLOOKUP(FEMPTY |++ ZIP(MAP fst ps,vs))x=Some v);rewrite(Look j x sh Nj);exact Nv|exact(eq_sym(rel_nth _ _ j _ _ Rel Nj Nv))].
+ apply nth_error_None in Nv;assert(Lp:(j<length ps)%nat)by(apply nth_error_Some;rewrite Nj;discriminate);
pose proof(rel_len _ _ Rel);lia.
- intros x lo hi I;apply in_map_iff in I as([j[lo' hi']] & Eq & I);cbn in Eq;injection Eq as <- <- <-.
rewrite forallb_forall in Idx2;pose proof(Idx2(j,(lo',hi'))I)as Lj;apply Nat.ltb_lt in Lj;cbn[fst]in Lj.
destruct(nth_error ps j)as[[x sh]|]eqn:Nj;[|apply nth_error_None in Nj;lia].
pose proof(rel_len _ _ Rel)as RL.
destruct(nth_error vs j)as[v|]eqn:Nv;[|apply nth_error_None in Nv;lia].
destruct(mmap_nth_rev _ _ _ j _ Av Nv)as(xe & Nx & Ex).
destruct(Ip j lo' hi' xe I Nx)as(w & Ew & Bw);rewrite Ex in Ew;injection Ew as ->.
exists w;split;[change(FLOOKUP(FEMPTY |++ ZIP(MAP fst ps,vs))x=Some(ValWord w));rewrite(Look j x sh Nj);exact Nv|exact Bw].
Qed.
Section GlobalI.
Context {F:Type}(H:N)(rb:prog 64)(start:state 64 F)(se0:senv)(en0:renv).
Hypothesis C:code start=guest_table.
Hypothesis Hd:H<dimword 64.
Hypothesis HS:scratchStart<=H.
Hypothesis HAall:forall y sh args tl(s:state 64 F),reached rb start(DecCall y sh(strlit "alloc")args tl)s ->
exists hp,FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) /\w2n cell+8<=w2n hp<=scratchStart.
Hypothesis Root:chkI isW wreq spec inS stat ispec se0 en0 [] [] rb=true.
Hypothesis HGall:forall q(u:state 64 F),reached rb start q u ->sepG cell H stat u.
Hypothesis Ro:sepH cell H en0 start.
Hypothesis Rs:sok se0 start.
Hypothesis Fall:forall f,inS f=true ->fcheckI isW wreq spec inS stat ispec f=true.
Lemma sep_iok_nil {G}(x:state 64 G):iok [] x.
Proof. intros y lo hi[]. Qed.
Theorem sep_actI_sound b0 e0 q(u:state 64 F):act isW rb start b0 e0 q u ->exists se env ix ie,chkI isW wreq spec inS stat ispec se env ix ie q=true /\sepH cell H env u /\okIx ix u /\iok ie u /\sok se u.
Proof.
induction 1 as[q u R|b0 e0 p s f args bd ls rt q u A IH Here Wf En R].
- refine(sep_chkI_sound H rb start C Hd HS _ _ se0 en0 [] [] q u Root Ro(okIx_nil _)(sep_iok_nil _)Rs R).
+ intros y sh args tl s Ry;exact(HAall y sh args tl s(reached_lreach rb start rb start _ _(reached_root _ _)Ry)).
+ intros p s Ry;exact(HGall p s(reached_lreach rb start rb start _ _(reached_root _ _)Ry)).
- destruct IH as(se & env & ix & ie & Ap & Op & Oip & Iip & Sp).
pose proof(cokI_of isW wreq spec inS stat ispec se env ix ie p f args Ap Here)as Cok;unfold cokI in Cok;apply andb_true_iff in Cok as(Cok & Ci);rewrite Wf in Ci;cbn[orb]in Ci.
assert(Iarg:forall j lo hi x,In(j,(lo,hi))(ispec f) ->nth_error args j=Some x ->exists w,eval s x=Some(ValWord w) /\lo<=w2n w<=hi).
{ intros j lo hi x I N;rewrite forallb_forall in Ci;pose proof(Ci _ I)as P;unfold iarg_ok in P;cbn[fst snd]in P;rewrite N in P.
destruct(aev ie [] x)as[[l h]|]eqn:Ae;[|discriminate P];apply andb_true_iff in P as(P1 & P2);apply N.leb_le in P1,P2.
destruct(eval s x)as[v|]eqn:Ev.
- destruct(aev_sound ie [] s Iip(rok_nil s)x l h v Ae Ev)as(w & -> & Bw);exists w;split;[reflexivity|lia].
- exfalso;destruct En as(vs & Av & _);clear -Av N Ev;revert j vs Av N;induction args as[|a0 rest IHa];intros j vs Av N;[destruct j;discriminate N|].
cbn[extra.OPT_MMAP]in Av;destruct j as[|j];cbn in N;[injection N as ->;rewrite Ev in Av;discriminate Av|].
destruct(eval s a0);[|discriminate Av];destruct(extra.OPT_MMAP(eval s)rest)as[vs'|]eqn:R in Av;[|discriminate Av];exact(IHa j vs' R N). }
assert(Oix:okIx(ixi ie++ix)s) by exact(okIx_app _ _ s(okIx_ixi ie s Iip)Oip).
destruct(sep_scall_site H env _ f args s Hd Cok Wf Op Oix(HGall p s(act_reached isW rb start _ _ _ _ A)))as(Si & Bds).
pose proof(path_code _ _ C _ _(act_reached isW rb start _ _ _ _ A))as Cs.
destruct(sep_entry_okI H s f args bd ls rt Hd Cs En(Fall f Si)Bds Iarg)as(Ab & Ob & Sb & Ib).
refine(sep_chkI_sound H bd(set_locals ls(dec_clock s))(Cs:code(set_locals ls(dec_clock s))=guest_table)Hd HS _ _ _ _ [] _ q u Ab Ob(okIx_nil _)Ib Sb R).
+ intros y sh args0 tl s0 Ry;exact(HAall y sh args0 tl s0(act_reached isW rb start _ _ _ _(act1 isW rb start _ _ _ _ _ _ _ _ _ _ _ A Here Wf En Ry))).
+ intros p0 s0 Ry;exact(HGall p0 s0(act_reached isW rb start _ _ _ _(act1 isW rb start _ _ _ _ _ _ _ _ _ _ _ A Here Wf En Ry))).
Qed.
Theorem sep_actI_store b0 e0 de dv(s:state 64 F) dst v:act isW rb start b0 e0(panLang.Store de dv)s ->ev_offset de=None ->
eval s de=Some(ValWord dst) ->eval s dv=Some v ->apart_span cell H dst (8*LENGTH(flatten v)).
Proof.
intros A K D V;destruct(sep_actI_sound _ _ _ _ A)as(se & env & ix & ie & Ap & Op & Oip & Iip & Sp).
exact(sep_storeI_site H se env ix ie de dv s dst v Hd Ap K Op Oip Iip(HGall _ _(act_reached isW rb start _ _ _ _ A))Sp D V).
Qed.
Theorem sep_actI_byte b0 e0 de dv(s:state 64 F) dst:act isW rb start b0 e0(StoreByte de dv)s ->eval s de=Some(ValWord dst) ->apart_span cell H dst 1.
Proof.
intros A D;destruct(sep_actI_sound _ _ _ _ A)as(se & env & ix & ie & Ap & Op & Oip & Iip & Sp).
exact(sep_byteI_site H se env ix ie de dv s dst Hd Ap Op Oip Iip(HGall _ _(act_reached isW rb start _ _ _ _ A))D).
Qed.
Theorem sep_actI_wcall b0 e0 q(s:state 64 F) f args:act isW rb start b0 e0 q s ->calls_here q f args ->isW f=true ->
exists rs,wreq f args=Some rs /\forall x n a,In(x,n)rs ->eval s x=Some(ValWord a) ->apart_span cell H a n.
Proof.
intros A Here Wf;destruct(sep_actI_sound _ _ _ _ A)as(se & env & ix & ie & Ap & Op & Oip & Iip & Sp).
exact(sep_wcall_site H env _ f args s Hd(proj1(proj1(andb_true_iff _ _)(cokI_of isW wreq spec inS stat ispec se env ix ie q f args Ap Here)))Wf Op(okIx_app _ _ s(okIx_ixi ie s Iip)Oip)(HGall _ _(act_reached isW rb start _ _ _ _ A))).
Qed.
End GlobalI.
End SepI.
End Qz1c89.

Module Qz1c8a.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz3 Qz5 Qz1 Qz2c8 Qz2b5 Qz17b Qz2c Qz899 Qz8b0 Qz378 Qz101d Qzde Qz4a Qzd4 Qz8b1 Qz8b5 Qz1bd Qz1da Qz1a9 Qz1b3 Qz81 Qz54.
Open Scope N_scope.
Import Parameters.
Import Qzd65 Qzd66 Qzddd Qz18 ProtectedGlobal Qz159 Qze3.
Import Qzdde Qz3c8.
Import Qze66 Qz4c0 Qz4b7 Qzd4 Qz4a.
Import Qze67 Qze6a Qze68 Qz479 Qz31e Qze50 Qzdf7 Qz2ac Qze1.
Import Qze6b Qz2ee Qz2c2 Qz1a9 Qze65 Qz10 Qzc Qz477.
Import Qze72 Qze6f.
Import Qzfc7 Qz4c4 Qz4c6 Qze73 Qz8b6 Qz2c8 Qz2b5 Qze71 Qze6c Qzf24 Qz60f Qzfd3 RunInvCont Qzfcc Qzfaf Qzf98 Qzfa1.
Import SiteEm Qzfd4 Qzfd1 Qz459 Qz458 Qz45c Qze82 Qz318 Qze78 Qzfd6 PlacedSites Qze8f HandlerFam3 Qze8e Qzfd7 Qz17c Qzfc8 CoreSites2 Qzfa3 Qzfc3 Qze7a Qze7e Qze7d Qz1a8 Qzfc9 Qzfca Qze89 Qz473 Qz4f Qz63 Qz67 Qz2ef Qz4f9 Qz1010 Qzfb5 Qzfb4 Qzea Qzfab Qz8c Qz18e Qz190 Qz120 Qz4f5 Qzfbd Qzfbe Qzfbb Qzfbc Qz173 Qz55 Qzf9f Qzdd Qzdb Qzf9e Qzfa9 Qz149 Qz3d2 Qze77 Qz68 Qz1011 Qz1018 Qz1019 Qz101a Qz101c Qz418 Qz416 Qz414 Qz7 Qz378 Qz101d Qzfbf Qz1017 Qz17d Qz9d Qz100e Qz100f Qzfd5 Qzfcf CoreSites3 Qz4d Qz1c6 Qz100d Qz17b Qz101e Qz17a Qz97d Qz101f Qz1020 Qz1021 Qzc14 Qze79 Qz1022 Qz1024 Qz1211.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import Qze7d Qze83.
Import Qze7a Qz1bbf Qz123d Qzbcd Qz623.
Import Qz1bc0 Qz1bc1 Qz122d Qz1960 Qz1220 Qz120d Qz18 Qz1210 Qz1239 Qz123b Qz1024 Qz1adb Qz1203 Qzfc0 Qz318 Qz1211 Qz1212.
Open Scope N_scope.
(* pre_blake2f (batch 4) in the marked-cell layer. *)
Definition hard4_call(p:prog 64):bool:=match p with
| panLang.Call _ f _|DecCall _ _ f _ _=>isW3 f && negb(mid_helper f) |_=>false end.
Definition hc_table4:=filter(fun it=>negb(mid_helper(fst it)))hc_table.
Fixpoint hc_grow4(n:nat)(bad:list funname):=match n with O=>bad
|S n=>hc_grow4 n(bad++map fst(filter(fun it=>negb(hc_memb(fst it)bad) &&existsb(fun g=>hc_memb g bad)(snd it))hc_table4)) end.
Definition hard4_reachers:=Eval vm_compute in hc_grow4 40(filter(fun f=>isW3 f && negb(mid_helper f))(map fst(functions guestAst))).
Definition hard4_allowed f:=negb(hc_memb f hard4_reachers).
Local Example b4_marked_ok:forallb(excluded_entry hard4_call hard4_allowed)(functions guestAst)=true /\
excludes_site hard4_call hard4_allowed(bodyof b2R)=true /\portable_precompile b2R=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma wreq3_memcpy args:wreq3(strlit "memcpy")args=wreq1(strlit "memcpy")args.
Proof.
assert(B1:bool_decide(strlit "memcpy"=strlit "sha256")=false)by(vm_compute;reflexivity).
assert(B2:bool_decide(strlit "memcpy"=strlit "ripemd160")=false)by(vm_compute;reflexivity).
unfold wreq3;rewrite B1,B2;reflexivity.
Qed.
Lemma wreq3_memzero args:wreq3(strlit "memzero")args=wreq1(strlit "memzero")args.
Proof.
assert(B1:bool_decide(strlit "memzero"=strlit "sha256")=false)by(vm_compute;reflexivity).
assert(B2:bool_decide(strlit "memzero"=strlit "ripemd160")=false)by(vm_compute;reflexivity).
unfold wreq3;rewrite B1,B2;reflexivity.
Qed.
Lemma wreq3_other f args:bool_decide(f=strlit "sha256")=false ->bool_decide(f=strlit "ripemd160")=false ->wreq3 f args=wreq1 f args.
Proof. intros B1 B2;unfold wreq3;rewrite B1,B2;reflexivity. Qed.
Local Opaque guest_table guestAst evaluate dispatcher.
End Qz1c8a.

Module Qz1c8b.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz3 Qz5 Qz1 Qz2c8 Qz2b5 Qz17b Qz2c Qz899 Qz8b0 Qz378 Qz101d Qzde Qz4a Qzd4 Qz8b1 Qz8b5 Qz1bd Qz1da Qz1a9 Qz1b3 Qz81 Qz54.
Open Scope N_scope.
Import Parameters.
Import Qzd65 Qzd66 Qzddd Qz18 ProtectedGlobal Qz159 Qze3.
Import Qzdde Qz3c8.
Import Qze66 Qz4c0 Qz4b7 Qzd4 Qz4a.
Import Qze67 Qze6a Qze68 Qz479 Qz31e Qze50 Qzdf7 Qz2ac Qze1.
Import Qze6b Qz2ee Qz2c2 Qz1a9 Qze65 Qz10 Qzc Qz477.
Import Qze72 Qze6f.
Import Qzfc7 Qz4c4 Qz4c6 Qze73 Qz8b6 Qz2c8 Qz2b5 Qze71 Qze6c Qzf24 Qz60f Qzfd3 RunInvCont Qzfcc Qzfaf Qzf98 Qzfa1.
Import SiteEm Qzfd4 Qzfd1 Qz459 Qz458 Qz45c Qze82 Qz318 Qze78 Qzfd6 PlacedSites Qze8f HandlerFam3 Qze8e Qzfd7 Qz17c Qzfc8 CoreSites2 Qzfa3 Qzfc3 Qze7a Qze7e Qze7d Qz1a8 Qzfc9 Qzfca Qze89 Qz473 Qz4f Qz63 Qz67 Qz2ef Qz4f9 Qz1010 Qzfb5 Qzfb4 Qzea Qzfab Qz8c Qz18e Qz190 Qz120 Qz4f5 Qzfbd Qzfbe Qzfbb Qzfbc Qz173 Qz55 Qzf9f Qzdd Qzdb Qzf9e Qzfa9 Qz149 Qz3d2 Qze77 Qz68 Qz1011 Qz1018 Qz1019 Qz101a Qz101c Qz418 Qz416 Qz414 Qz7 Qz378 Qz101d Qzfbf Qz1017 Qz17d Qz9d Qz100e Qz100f Qzfd5 Qzfcf CoreSites3 Qz4d Qz1c6 Qz100d Qz17b Qz101e Qz17a Qz97d Qz101f Qz1020 Qz1021 Qzc14 Qze79 Qz1022 Qz1024 Qz1211.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import Qze7d Qze83.
Import Qze7a Qz1bbf Qz123d Qzbcd Qz623.
Import Qz1bc0 Qz1bc1 Qz122d Qz1960 Qz1220 Qz120d Qz18 Qz1210 Qz1239 Qz123b Qz1024 Qz1adb Qz1203 Qzfc0 Qz318 Qz1211 Qz1212.
Open Scope N_scope.
Import Qz1c88 Qz1c89 Qz102a Qz1c82.
Definition blake_static:renv:=[(strlit "b2_v",128)].
Import Qz100c Qz1c8a.
Lemma copy_separated {F}(s:state 64 F) args bd ls rt rs c:code s=guest_table ->Qz81.entry_call s(strlit "memcpy")args bd ls rt ->
wreq1(strlit "memcpy")args=Some rs ->(forall x n a,In(x,n)rs ->eval s x=Some(ValWord a) ->apart_span c scratchStart a n) ->
table_writes_separate bd(set_locals ls(dec_clock s))c.
Proof.
intros C En W Rg;destruct(wreq_memcpy args rs W)as(d & sr & n & w & -> & Cv & ->);destruct ProofBatch0082.Qz1bc0.helper_decls as(_ & _ & Dc).
destruct(checked_scalar_call_argument s _ [d;sr;n] bd ls rt _ _ _ 0%nat(strlit "dst")d C En Dc eq_refl eq_refl)as(base & -> & Eb & Hb).
destruct(checked_scalar_call_argument s _ [d;sr;n] _ ls rt _ _ _ 2%nat(strlit "n")n C En Dc eq_refl eq_refl)as(len & _ & El & Hl).
rewrite(cval_sound s n w Cv)in El;injection El as <-.
pose proof(Rg d(w2n w)base(or_introl eq_refl)Eb)as Le.
destruct Le as(Fit & Gap);pose proof ProofBatch0082.Qz1bc0.scratch_room2.
refine(memcpy_separate_range _ base(w2n w)c Hb _ _ _ _);[rewrite n2w_w2n;exact Hl|lia|lia|tauto].
Qed.

Definition blake_helper f:=easy_helper f ||bool_decide(f=strlit "memcpy").
Definition hard4_allowed f:=existsb(fun k=>bool_decide(f=strlit k)) ["pre_blake2f";"blake2b_f";"blake2_g";"alloc";"heap_mark";"heap_release";"trap_with";"charge_gas";"memcpy";"st_le64";"st_le32"].
Definition hard4_call(p:prog 64):bool:=match p with
| panLang.Call _ f _|DecCall _ _ f _ _=>isW3 f && negb(blake_helper f) |_=>false end.
Local Example separated_blake_checks:
chkI isW3 wreq3 b2sp inB blake_static b2isp [] [] [] [] (bodyof b2R)=true /\
forallb(fcheckI isW3 wreq3 b2sp inB blake_static b2isp)b2S=true /\
root_keeps(bodyof b2R)=true /\portable_precompile b2R=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Example b4_marked_ok:forallb(excluded_entry hard4_call hard4_allowed)(functions guestAst)=true /\
excludes_site hard4_call hard4_allowed(bodyof b2R)=true /\portable_precompile b2R=true.

Proof. vm_compute;repeat split;reflexivity. Qed.
Local Lemma b2HG {F}(en:state 64 F) cell: code en=guest_table ->late_rooms en(w2n cell) ->w2n cell<=scratchStart ->forall q s,reached(bodyof b2R)en q s ->sepG cell scratchStart blake_static s.
Proof.
intros C Rooms Low q s At g c v [Eq|[]] G;injection Eq as <- <-.
assert(Member:List.In(strlit "b2_v",128)statT)by(unfold statT;cbn[List.In];tauto).
pose proof(proj2(proj2 b2_ok))as K;unfold root_keeps in K;rewrite forallb_forall in K.
rewrite(proj2(reached_keeps_key _ _ (stat_closed_g _ _ Member) _ _ _ _ C (K _ Member) At))in G.
pose proof(Rooms (strlit "b2_v") 128 v (or_intror(or_intror(or_intror(or_introl eq_refl))))G)as Bound;unfold apart_span;lia.
Qed.
Local Lemma b2fall f:inB f=true ->fcheckI isW3 wreq3 b2sp inB blake_static b2isp f=true.
Proof. intro M;pose proof(proj1(proj2 separated_blake_checks))as A;rewrite forallb_forall in A;exact(A f(memb_in f _ M)). Qed.

Theorem blake_separated {F}(caller:state 64 F) args ls rt ev c:
code caller=guest_table ->
Qz81.entry_call caller b2R args (bodyof b2R) ls rt ->
FLOOKUP(globals caller)(strlit "ev")=Some(ValWord ev) ->
frame_record ev ->w2n c<w2n ev ->w2n c<=scratchStart ->
let en:=set_locals ls(dec_clock caller)in late_rooms en (w2n c) ->
(forall y sh args' tl(s:state 64 F),reached(bodyof b2R)en(DecCall y sh(strlit "alloc")args' tl)s ->
exists hp,FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) /\w2n c+8<=w2n hp<=scratchStart) ->
table_writes_separate(bodyof b2R)en c.
Proof.
intros C Entry Ev Fr Below Low en Rooms HAall;destruct b4_marked_ok as(Cl & X & Port).
assert(Ce:code en=guest_table)by exact C.
assert(Out:w2n c<w2n ev \/w2n ev+280<=w2n c)by now left.
assert(Empty:sepH c scratchStart [] en)by(intros x k p I;destruct I).
pose proof(proj1 separated_blake_checks)as Root.
pose proof ProofBatch0082.Qz1bc0.scratch_room2 as Hd0;assert(Hd:scratchStart<dimword 64)by lia.
apply(act_writes_separate isW3(bodyof b2R)en c).
- intros b0 e0 de dv s dst v A D V.
destruct(ev_offset de)as[k|]eqn:K.
+ exact(portable_precompile_ev_store caller s b2R args(bodyof b2R)ls rt de dv k dst v ev c C Port Entry Ev
(act_reached _ _ _ _ _ _ _ A)Fr Out K D V).
+ pose proof(sep_actI_store c isW3 wreq3 b2sp inB blake_static b2isp scratchStart(bodyof b2R)en [] [] Ce Hd(N.le_refl _)HAall Root
(b2HG en c Ce Rooms Low) Empty (sok4 en)b2fall b0 e0 de dv s dst v A K D V)as Le.
destruct Le as(Fit & [Under|Over]);[apply misses_below;exact Under|apply misses_above;lia].
- intros b0 e0 de dv s dst A D E.
pose proof(sep_actI_byte c isW3 wreq3 b2sp inB blake_static b2isp scratchStart(bodyof b2R)en [] [] Ce Hd(N.le_refl _)HAall Root
(b2HG en c Ce Rooms Low) Empty (sok4 en)b2fall b0 e0 de dv s dst A D)as Le.
destruct Le as(_ & [Under|Over]);[subst c;pose proof(byte_align_le dst);lia|exact(byte_above c dst Over E)].
- intros b0 e0 p s f args' bd ls' rt' A Here Wf En.
pose proof(path_code _ _ Ce _ _(act_reached _ _ _ _ _ _ _ A))as Cs.
destruct(easy_helper f)eqn:Ez.
+ apply orb_true_iff in Ez as[Cg|Hh].
* apply bool_decide_spec in Cg;subst f.
pose proof(portable_precompile_keeps_active caller b2R args(bodyof b2R)ls rt ev C Port Entry Ev _ _(act_reached _ _ _ _ _ _ _ A))as Evs.
exact(charge_gas_writes s args' bd ls' rt' ev c Cs Evs En Fr Out).
* exact(heap_helper_stores s f args' bd ls' rt' Cs Hh En c).
+ destruct(bool_decide(f=strlit "memcpy"))eqn:Copy.
* apply bool_decide_spec in Copy;subst f.
destruct(sep_actI_wcall c isW3 wreq3 b2sp inB blake_static b2isp scratchStart(bodyof b2R)en [] [] Ce Hd(N.le_refl _)HAall Root
(b2HG en c Ce Rooms Low) Empty (sok4 en)b2fall b0 e0 p s _ args' A Here Wf)as(rs & Wq & Rg).
rewrite wreq3_memcpy in Wq;exact(copy_separated s args' bd ls' rt' rs c Cs En Wq Rg).
* exfalso;pose proof(excluded_reach hard4_call hard4_allowed Cl _ _ _ _ Ce X(act_reached _ _ _ _ _ _ _ A))as M.
destruct p;cbn[calls_here]in Here;try contradiction;destruct Here as[-> ->];cbn[hard4_call]in M;unfold blake_helper in M;rewrite Wf,Ez,Copy in M;discriminate M.
Qed.
End Qz1c8b.

Module Qz1c8c.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz3 Qz5 Qz1 Qz2c8 Qz2b5 Qz17b Qz2c Qz899 Qz8b0 Qz378 Qz101d Qzde Qz4a Qzd4 Qz8b1 Qz8b5 Qz1bd Qz1da Qz1a9 Qz1b3 Qz81 Qz54.
Open Scope N_scope.
Import Parameters.
Import Qzd65 Qzd66 Qzddd Qz18 ProtectedGlobal Qz159 Qze3.
Import Qzdde Qz3c8.
Import Qze66 Qz4c0 Qz4b7 Qzd4 Qz4a.
Import Qze67 Qze6a Qze68 Qz479 Qz31e Qze50 Qzdf7 Qz2ac Qze1.
Import Qze6b Qz2ee Qz2c2 Qz1a9 Qze65 Qz10 Qzc Qz477.
Import Qze72 Qze6f.
Import Qzfc7 Qz4c4 Qz4c6 Qze73 Qz8b6 Qz2c8 Qz2b5 Qze71 Qze6c Qzf24 Qz60f Qzfd3 RunInvCont Qzfcc Qzfaf Qzf98 Qzfa1.
Import SiteEm Qzfd4 Qzfd1 Qz459 Qz458 Qz45c Qze82 Qz318 Qze78 Qzfd6 PlacedSites Qze8f HandlerFam3 Qze8e Qzfd7 Qz17c Qzfc8 CoreSites2 Qzfa3 Qzfc3 Qze7a Qze7e Qze7d Qz1a8 Qzfc9 Qzfca Qze89 Qz473 Qz4f Qz63 Qz67 Qz2ef Qz4f9 Qz1010 Qzfb5 Qzfb4 Qzea Qzfab Qz8c Qz18e Qz190 Qz120 Qz4f5 Qzfbd Qzfbe Qzfbb Qzfbc Qz173 Qz55 Qzf9f Qzdd Qzdb Qzf9e Qzfa9 Qz149 Qz3d2 Qze77 Qz68 Qz1011 Qz1018 Qz1019 Qz101a Qz101c Qz418 Qz416 Qz414 Qz7 Qz378 Qz101d Qzfbf Qz1017 Qz17d Qz9d Qz100e Qz100f Qzfd5 Qzfcf CoreSites3 Qz4d Qz1c6 Qz100d Qz17b Qz101e Qz17a Qz97d Qz101f Qz1020 Qz1021 Qzc14 Qze79 Qz1022 Qz1024 Qz1211.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import Qze7d Qze83.
Import Qze7a Qz1bbf Qz123d Qzbcd Qz623.
Import Qz1bc0 Qz1bc1 Qz122d Qz1960 Qz1220 Qz120d Qz18 Qz1210 Qz1239 Qz123b Qz1024 Qz1adb Qz1203 Qzfc0 Qz318 Qz1211 Qz1212.
Open Scope N_scope.
Import Qz1c88 Qz1c89 Qz102a Qz1c82.
Import Qz100c Qz1c8a.
Import Qz1c8b Qze8d.
Lemma zero_separated {F}(s:state 64 F) args bd ls rt rs c:code s=guest_table ->Qz81.entry_call s(strlit "memzero")args bd ls rt ->
wreq1(strlit "memzero")args=Some rs ->(forall x n a,In(x,n)rs ->eval s x=Some(ValWord a) ->apart_span c scratchStart a n) ->
table_writes_separate bd(set_locals ls(dec_clock s))c.
Proof.
intros C En W Rg;destruct(wreq_memzero args rs W)as(d & n & w & -> & Cv & ->);destruct ProofBatch0082.Qz1bc0.helper_decls as(_ & Dz & _).
destruct(checked_scalar_call_argument s _ [d;n] bd ls rt _ _ _ 0%nat(strlit "dst")d C En Dz eq_refl eq_refl)as(base & -> & Eb & Hb).
destruct(checked_scalar_call_argument s _ [d;n] _ ls rt _ _ _ 1%nat(strlit "n")n C En Dz eq_refl eq_refl)as(len & _ & El & Hl).
rewrite(cval_sound s n w Cv)in El;injection El as <-.
pose proof(Rg d(w2n w)base(or_introl eq_refl)Eb)as Le.
destruct Le as(Fit & Gap);pose proof ProofBatch0082.Qz1bc0.scratch_room2.
refine(memzero_separate_range _ base(w2n w)c Hb _ _ _ _);[rewrite n2w_w2n;exact Hl|lia|lia|tauto].
Qed.
Theorem st_be64_above {F}(s:state 64 F) args bd ls rt c:code s=guest_table ->Qz81.entry_call s(strlit "st_be64")args bd ls rt ->
forall d e0,nth_error args 0=Some d ->eval s d=Some(ValWord e0) ->w2n e0+8<=scratchStart ->w2n c+8<=w2n e0 ->
table_writes_separate bd(set_locals ls(dec_clock s))c.
Proof.
intros C En d e0 Nd Ed Room Hc;destruct ProofBatch0082.Qz1bc0.sb_ok as(Root & Fl & Cl & X);destruct ProofBatch0082.Qz1bc0.helper_decls as(Ds & _).
destruct(checked_scalar_call_argument s _ args bd ls rt _ _ _ 0%nat(strlit "p")d C En Ds eq_refl Nd)as(p & -> & Ep & Hp).
rewrite Ed in Ep;injection Ep as <-.
set(en:=set_locals ls(dec_clock s))in *.
assert(Ce:code en=guest_table)by exact C.
pose proof ProofBatch0082.Qz1bc0.scratch_room2 as Hd0.
assert(Hd:scratchStart<dimword 64)by lia.
assert(HAall:forall y sh args' tl(u:state 64 F),reached(bodyof(strlit "st_be64"))en(DecCall y sh(strlit "alloc")args' tl)u ->
exists hp,FLOOKUP(globals u)(strlit "heap_ptr")=Some(ValWord hp) /\w2n c+8<=w2n hp /\w2n hp<=scratchStart).
{ intros y sh args' tl u R;exfalso;pose proof(excluded_reach sb_mark sbS Cl _ _ _ _ Ce X R)as M;
cbn[sb_mark]in M;rewrite(proj2(bool_decide_spec _)eq_refl)in M;discriminate M. }
assert(HG:forall q(u:state 64 F),reached(bodyof(strlit "st_be64"))en q u ->okG scratchStart [] u)by(intros q u _ g c0 p0[]).
assert(Ro:okH scratchStart [(strlit "p",8)] en).
{ intros x c0 p0[Eq|[]] L;injection Eq as <- <-;unfold has_word in Hp;rewrite Hp in L;injection L as <-;exact Room. }
assert(GL:forall q(u:state 64 F),reached(bodyof(strlit "st_be64"))en q u ->okGLo (w2n c+8) [] u)by(intros q u _ g c0 p0[]).
assert(Rl:okLo (w2n c+8) [(strlit "p",8)] en).
{ intros x c0 p0[Eq|[]] L;injection Eq as <- <-;unfold has_word in Hp;rewrite Hp in L;injection L as <-;exact Hc. }
assert(Rs:sok [] en)by(intros x sh G;discriminate G).
assert(Fall:forall f,sbS f=true ->fcheck sbW sbreq sbspec sbS [] f=true).
{ intros f M;apply existsb_exists in M as(g & I & E);apply bool_decide_spec in E;subst g;exact(proj1(forallb_forall _ _)Fl f I). }
apply(act_writes_separate sbW(bodyof(strlit "st_be64"))en c).
- intros b0 e1 de dv u dst v A D V.
destruct(ev_offset de)as[k|]eqn:K.
+ exfalso;pose proof(excluded_reach sb_mark sbS Cl _ _ _ _ Ce X(act_reached _ _ _ _ _ _ _ A))as M;cbn[sb_mark]in M;rewrite K in M;discriminate M.
+ exact(act_store_misses_low sbW sbreq sbspec sbS [] scratchStart (w2n c+8) _ en [] [(strlit "p",8)] Ce Hd(N.le_refl _)HAall Root HG GL Ro Rl Rs Fall b0 e1 de dv u dst v A K D V c (N.le_refl _)).
- intros b0 e1 de dv u dst A D E.
exact(act_byte_misses_low sbW sbreq sbspec sbS [] scratchStart (w2n c+8) _ en [] [(strlit "p",8)] Ce Hd(N.le_refl _)HAall Root HG GL Ro Rl Rs Fall b0 e1 de dv u dst A D c (N.le_refl _) E).
- intros b0 e1 p s0 f args' bd' ls' rt' _ _ Wf;discriminate Wf.
Qed.
Theorem st_be32_above {F}(s:state 64 F) args bd ls rt c:code s=guest_table ->Qz81.entry_call s(strlit "st_be32")args bd ls rt ->
forall d e0,nth_error args 0=Some d ->eval s d=Some(ValWord e0) ->w2n e0+4<=scratchStart ->w2n c+8<=w2n e0 ->
table_writes_separate bd(set_locals ls(dec_clock s))c.
Proof.
intros C En d e0 Nd Ed Room Hc;destruct ProofBatch0082.Qz1bc0.sb32_ok as(Root & Fl & Cl & X);pose proof ProofBatch0082.Qz1bc0.sb32_decl as Ds.
destruct(checked_scalar_call_argument s _ args bd ls rt _ _ _ 0%nat(strlit "p")d C En Ds eq_refl Nd)as(p & -> & Ep & Hp).
rewrite Ed in Ep;injection Ep as <-.
set(en:=set_locals ls(dec_clock s))in *.
assert(Ce:code en=guest_table)by exact C.
pose proof ProofBatch0082.Qz1bc0.scratch_room2 as Hd0.
assert(Hd:scratchStart<dimword 64)by lia.
assert(HAall:forall y sh args' tl(u:state 64 F),reached(bodyof(strlit "st_be32"))en(DecCall y sh(strlit "alloc")args' tl)u ->
exists hp,FLOOKUP(globals u)(strlit "heap_ptr")=Some(ValWord hp) /\w2n c+8<=w2n hp /\w2n hp<=scratchStart).
{ intros y sh args' tl u R;exfalso;pose proof(excluded_reach sb_mark sbS32 Cl _ _ _ _ Ce X R)as M;
cbn[sb_mark]in M;rewrite(proj2(bool_decide_spec _)eq_refl)in M;discriminate M. }
assert(HG:forall q(u:state 64 F),reached(bodyof(strlit "st_be32"))en q u ->okG scratchStart [] u)by(intros q u _ g c0 p0[]).
assert(Ro:okH scratchStart [(strlit "p",4)] en).
{ intros x c0 p0[Eq|[]] L;injection Eq as <- <-;unfold has_word in Hp;rewrite Hp in L;injection L as <-;exact Room. }
assert(GL:forall q(u:state 64 F),reached(bodyof(strlit "st_be32"))en q u ->okGLo (w2n c+8) [] u)by(intros q u _ g c0 p0[]).
assert(Rl:okLo (w2n c+8) [(strlit "p",4)] en).
{ intros x c0 p0[Eq|[]] L;injection Eq as <- <-;unfold has_word in Hp;rewrite Hp in L;injection L as <-;exact Hc. }
assert(Rs:sok [] en)by(intros x sh G;discriminate G).
assert(Fall:forall f,sbS32 f=true ->fcheck sbW sbreq sbspec sbS32 [] f=true).
{ intros f M;apply existsb_exists in M as(g & I & E);apply bool_decide_spec in E;subst g;exact(proj1(forallb_forall _ _)Fl f I). }
apply(act_writes_separate sbW(bodyof(strlit "st_be32"))en c).
- intros b0 e1 de dv u dst v A D V.
destruct(ev_offset de)as[k|]eqn:K.
+ exfalso;pose proof(excluded_reach sb_mark sbS32 Cl _ _ _ _ Ce X(act_reached _ _ _ _ _ _ _ A))as M;cbn[sb_mark]in M;rewrite K in M;discriminate M.
+ exact(act_store_misses_low sbW sbreq sbspec sbS32 [] scratchStart (w2n c+8) _ en [] [(strlit "p",4)] Ce Hd(N.le_refl _)HAall Root HG GL Ro Rl Rs Fall b0 e1 de dv u dst v A K D V c (N.le_refl _)).
- intros b0 e1 de dv u dst A D E.
exact(act_byte_misses_low sbW sbreq sbspec sbS32 [] scratchStart (w2n c+8) _ en [] [(strlit "p",4)] Ce Hd(N.le_refl _)HAall Root HG GL Ro Rl Rs Fall b0 e1 de dv u dst A D c (N.le_refl _) E).
- intros b0 e1 p s0 f args' bd' ls' rt' _ _ Wf;discriminate Wf.
Qed.
End Qz1c8c.

Module Qz1c8d.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz3 Qz5 Qz1 Qz2c8 Qz2b5 Qz17b Qz2c Qz899 Qz8b0 Qz378 Qz101d Qzde Qz4a Qzd4 Qz8b1 Qz8b5 Qz1bd Qz1da Qz1a9 Qz1b3 Qz81 Qz54.
Open Scope N_scope.
Import Parameters.
Import Qzd65 Qzd66 Qzddd Qz18 ProtectedGlobal Qz159 Qze3.
Import Qzdde Qz3c8.
Import Qze66 Qz4c0 Qz4b7 Qzd4 Qz4a.
Import Qze67 Qze6a Qze68 Qz479 Qz31e Qze50 Qzdf7 Qz2ac Qze1.
Import Qze6b Qz2ee Qz2c2 Qz1a9 Qze65 Qz10 Qzc Qz477.
Import Qze72 Qze6f.
Import Qzfc7 Qz4c4 Qz4c6 Qze73 Qz8b6 Qz2c8 Qz2b5 Qze71 Qze6c Qzf24 Qz60f Qzfd3 RunInvCont Qzfcc Qzfaf Qzf98 Qzfa1.
Import SiteEm Qzfd4 Qzfd1 Qz459 Qz458 Qz45c Qze82 Qz318 Qze78 Qzfd6 PlacedSites Qze8f HandlerFam3 Qze8e Qzfd7 Qz17c Qzfc8 CoreSites2 Qzfa3 Qzfc3 Qze7a Qze7e Qze7d Qz1a8 Qzfc9 Qzfca Qze89 Qz473 Qz4f Qz63 Qz67 Qz2ef Qz4f9 Qz1010 Qzfb5 Qzfb4 Qzea Qzfab Qz8c Qz18e Qz190 Qz120 Qz4f5 Qzfbd Qzfbe Qzfbb Qzfbc Qz173 Qz55 Qzf9f Qzdd Qzdb Qzf9e Qzfa9 Qz149 Qz3d2 Qze77 Qz68 Qz1011 Qz1018 Qz1019 Qz101a Qz101c Qz418 Qz416 Qz414 Qz7 Qz378 Qz101d Qzfbf Qz1017 Qz17d Qz9d Qz100e Qz100f Qzfd5 Qzfcf CoreSites3 Qz4d Qz1c6 Qz100d Qz17b Qz101e Qz17a Qz97d Qz101f Qz1020 Qz1021 Qzc14 Qze79 Qz1022 Qz1024 Qz1211.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import Qze7d Qze83.
Import Qze7a Qz1bbf Qz123d Qzbcd Qz623.
Import Qz1bc0 Qz1bc1 Qz122d Qz1960 Qz1220 Qz120d Qz18 Qz1210 Qz1239 Qz123b Qz1024 Qz1adb Qz1203 Qzfc0 Qz318 Qz1211 Qz1212.
Open Scope N_scope.
Import Qz1c88 Qz1c89 Qz102a Qz1c82.
Import Qz100c Qz1c8a.
Import Qz1c8b Qze8d.
Section BGlobal.
Variable isW:funname->bool.
Variable wreq:funname->list(exp 64)->option(list(exp 64*N)).
Variable spec:funname->list(nat*N).
Variable inS:funname->bool.
Variable stat:renv.
Context {F:Type}(H L:N)(rb:prog 64)(start:state 64 F)(se0:senv)(en0:renv).
Hypothesis C:code start=guest_table.
Hypothesis Hd:H<dimword 64.
Hypothesis HS:scratchStart<=H.
Hypothesis HAall:forall y sh args tl(s:state 64 F),reached rb start(DecCall y sh(strlit "alloc")args tl)s ->
exists hp,FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) /\L<=w2n hp /\w2n hp<=scratchStart.
Hypothesis Root:chk isW wreq spec inS stat se0 en0 [] rb=true.
Hypothesis HGall:forall q(u:state 64 F),reached rb start q u ->okG H stat u.
Hypothesis HGlall:forall q(u:state 64 F),reached rb start q u ->okGLo L stat u.
Hypothesis Ro:okH H en0 start.
Hypothesis Rl:okLo L en0 start.
Hypothesis Rs:sok se0 start.
Hypothesis Fall:forall f,inS f=true ->fcheck isW wreq spec inS stat f=true.
Theorem band_writer_arguments b0 e0 q(s:state 64 F) f args:
act isW rb start b0 e0 q s ->calls_here q f args ->isW f=true ->
exists rs,wreq f args=Some rs /\forall x n a,In(x,n)rs ->eval s x=Some(ValWord a) ->L<=w2n a /\w2n a+n<=H.
Proof.
intros A Here Wf.
destruct(act_sound_band isW wreq spec inS stat H L rb start se0 en0 C Hd HS HAall Root HGall HGlall Ro Rl Rs Fall _ _ _ _ A)
as(se & env & ix & Ap & Op & Olp & Oip & Sp).
pose proof(callok_of isW wreq spec inS stat se env ix q f args Ap Here)as Check.
unfold callok in Check;rewrite Wf in Check;destruct(wreq f args)as[rs|];[|discriminate Check].
exists rs;split;[reflexivity|];intros x n a Member E;rewrite forallb_forall in Check.
pose proof(act_reached isW rb start _ _ _ _ A)as R.
split.
- exact(ptr2_low stat H L env ix s x n a Hd Op Olp Oip(HGall _ _ R)(HGlall _ _ R)(Check(x,n)Member)E).
- exact(ptr2_sound isW wreq spec inS stat H env ix s x n a Hd Op Oip(HGall _ _ R)(Check(x,n)Member)E).
Qed.
End BGlobal.
End Qz1c8d.

Module Qz1c8e.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz3 Qz5 Qz1 Qz2c8 Qz2b5 Qz17b Qz2c Qz899 Qz8b0 Qz378 Qz101d Qzde Qz4a Qzd4 Qz8b1 Qz8b5 Qz1bd Qz1da Qz1a9 Qz1b3 Qz81 Qz54.
Open Scope N_scope.
Import Parameters.
Import Qzd65 Qzd66 Qzddd Qz18 ProtectedGlobal Qz159 Qze3.
Import Qzdde Qz3c8.
Import Qze66 Qz4c0 Qz4b7 Qzd4 Qz4a.
Import Qze67 Qze6a Qze68 Qz479 Qz31e Qze50 Qzdf7 Qz2ac Qze1.
Import Qze6b Qz2ee Qz2c2 Qz1a9 Qze65 Qz10 Qzc Qz477.
Import Qze72 Qze6f.
Import Qzfc7 Qz4c4 Qz4c6 Qze73 Qz8b6 Qz2c8 Qz2b5 Qze71 Qze6c Qzf24 Qz60f Qzfd3 RunInvCont Qzfcc Qzfaf Qzf98 Qzfa1.
Import SiteEm Qzfd4 Qzfd1 Qz459 Qz458 Qz45c Qze82 Qz318 Qze78 Qzfd6 PlacedSites Qze8f HandlerFam3 Qze8e Qzfd7 Qz17c Qzfc8 CoreSites2 Qzfa3 Qzfc3 Qze7a Qze7e Qze7d Qz1a8 Qzfc9 Qzfca Qze89 Qz473 Qz4f Qz63 Qz67 Qz2ef Qz4f9 Qz1010 Qzfb5 Qzfb4 Qzea Qzfab Qz8c Qz18e Qz190 Qz120 Qz4f5 Qzfbd Qzfbe Qzfbb Qzfbc Qz173 Qz55 Qzf9f Qzdd Qzdb Qzf9e Qzfa9 Qz149 Qz3d2 Qze77 Qz68 Qz1011 Qz1018 Qz1019 Qz101a Qz101c Qz418 Qz416 Qz414 Qz7 Qz378 Qz101d Qzfbf Qz1017 Qz17d Qz9d Qz100e Qz100f Qzfd5 Qzfcf CoreSites3 Qz4d Qz1c6 Qz100d Qz17b Qz101e Qz17a Qz97d Qz101f Qz1020 Qz1021 Qzc14 Qze79 Qz1022 Qz1024 Qz1211.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import Qze7d Qze83.
Import Qze7a Qz1bbf Qz123d Qzbcd Qz623.
Import Qz1bc0 Qz1bc1 Qz122d Qz1960 Qz1220 Qz120d Qz18 Qz1210 Qz1239 Qz123b Qz1024 Qz1adb Qz1203 Qzfc0 Qz318 Qz1211 Qz1212.
Open Scope N_scope.
Import Qz1c88 Qz1c89 Qz102a Qz1c82.
Import Qz100c Qz1c8a.
Import Qz1c8b Qze8d.
Import Qz1c8c Qz1c8d.

(* An older message slot lies below every allocation made by a closed handler. *)
Theorem closed_above {F}(caller:state 64 F) r args ls rt ev c:
In r closed ->portable_precompile r=true ->code caller=guest_table ->
Qz81.entry_call caller r args (bodyof r) ls rt ->
FLOOKUP(globals caller)(strlit "ev")=Some(ValWord ev) ->
frame_record ev ->w2n c<w2n ev ->
let en:=set_locals ls(dec_clock caller)in
(forall y sh args' tl(s:state 64 F),reached(bodyof r)en(DecCall y sh(strlit "alloc")args' tl)s ->
exists hp,FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) /\w2n c+8<=w2n hp<=scratchStart) ->
table_writes_separate(bodyof r)en c.
Proof.
intros Ir Port C Entry Ev Fr Below en HAall.
destruct ProofBatch0082.Qz1bc0.hard2_closed as(Hc2 & Xs).
assert(Ce:code en=guest_table)by exact C.
assert(Out:w2n c<w2n ev \/w2n ev+280<=w2n c)by now left.
assert(GL:forall q(u:state 64 F),reached(bodyof r)en q u ->okGLo (w2n c+8) [] u)by(intros q u _ g k p[]).
assert(Rl:okLo (w2n c+8) [] en)by(intros g k p[]).
pose proof ProofBatch0082.Qz1bc0.scratch_room2 as Hd0;assert(Hd:scratchStart<dimword 64)by lia.
apply(act_writes_separate isW1(bodyof r)en c).
- intros b0 e0 de dv s dst v A D V.
destruct(ev_offset de)as[k|]eqn:K.
+ exact(portable_precompile_ev_store caller s r args(bodyof r)ls rt de dv k dst v ev c C Port Entry Ev
(act_reached _ _ _ _ _ _ _ A)Fr Out K D V).
+ exact(act_store_misses_low isW1 wreq1 spT (fun g=>memb g(rootS r)) [] scratchStart (w2n c+8) (bodyof r) en [] [] Ce Hd (N.le_refl _) HAall (closed_chk r Ir)
(okG0 r scratchStart en) GL (okH0 scratchStart en) Rl (sok0 en) (closed_fall r Ir) b0 e0 de dv s dst v A K D V c (N.le_refl _)).
- intros b0 e0 de dv s dst A D E.
exact(act_byte_misses_low isW1 wreq1 spT (fun g=>memb g(rootS r)) [] scratchStart (w2n c+8) (bodyof r) en [] [] Ce Hd (N.le_refl _) HAall (closed_chk r Ir)
(okG0 r scratchStart en) GL (okH0 scratchStart en) Rl (sok0 en) (closed_fall r Ir) b0 e0 de dv s dst A D c (N.le_refl _) E).
- intros b0 e0 p s f args' bd ls' rt' A Here Wf En.
pose proof(path_code _ _ Ce _ _(act_reached _ _ _ _ _ _ _ A))as Cs.
destruct(easy_helper f)eqn:Ez.
{ apply orb_true_iff in Ez as[Cg|Hh].
- apply bool_decide_spec in Cg;subst f.
pose proof(portable_precompile_keeps_active caller r args(bodyof r)ls rt ev C Port Entry Ev _ _(act_reached _ _ _ _ _ _ _ A))as Evs.
exact(charge_gas_writes s args' bd ls' rt' ev c Cs Evs En Fr Out).
- exact(heap_helper_stores s f args' bd ls' rt' Cs Hh En c). }
destruct(band_writer_arguments isW1 wreq1 spT (fun g=>memb g(rootS r)) [] scratchStart (w2n c+8) (bodyof r) en [] [] Ce Hd (N.le_refl _) HAall (closed_chk r Ir)
(okG0 r scratchStart en) GL (okH0 scratchStart en) Rl (sok0 en) (closed_fall r Ir) b0 e0 p s f args' A Here Wf)as(rs & Wq & Rg).
assert(Sep:forall x n a,In(x,n)rs ->eval s x=Some(ValWord a) ->apart_span c scratchStart a n).
{ intros x n a I E;destruct(Rg x n a I E);unfold apart_span;auto. }
destruct(bool_decide(f=strlit "memzero"))eqn:Bz;[apply bool_decide_spec in Bz;subst f;exact(zero_separated s args' bd ls' rt' rs c Cs En Wq Sep)|].
destruct(bool_decide(f=strlit "memcpy"))eqn:Bc;[apply bool_decide_spec in Bc;subst f;exact(copy_separated s args' bd ls' rt' rs c Cs En Wq Sep)|].
destruct(bool_decide(f=strlit "st_be32"))eqn:B4.
{ apply bool_decide_spec in B4;subst f.
destruct(wreq_st_be32 args' rs Wq)as(d & v & -> & ->);pose proof ProofBatch0082.Qz1bc0.sb32_decl as Ds.
destruct(checked_scalar_call_argument s _ [d;v] bd ls' rt' _ _ _ 0%nat(strlit "p")d Cs En Ds eq_refl eq_refl)as(w & _ & Ew & _).
exact(st_be32_above s _ bd ls' rt' c Cs En d w eq_refl Ew(proj2(Rg d 4 w(or_introl eq_refl)Ew))(proj1(Rg d 4 w(or_introl eq_refl)Ew))). }
destruct(bool_decide(f=strlit "st_be64"))eqn:Bs.
+ apply bool_decide_spec in Bs;subst f.
destruct(wreq_st_be64 args' rs Wq)as(d & v & -> & ->);destruct ProofBatch0082.Qz1bc0.helper_decls as(Ds & _).
destruct(checked_scalar_call_argument s _ [d;v] bd ls' rt' _ _ _ 0%nat(strlit "p")d Cs En Ds eq_refl eq_refl)as(w & _ & Ew & _).
exact(st_be64_above s _ bd ls' rt' c Cs En d w eq_refl Ew(proj2(Rg d 8 w(or_introl eq_refl)Ew))(proj1(Rg d 8 w(or_introl eq_refl)Ew))).
+ exfalso.
pose proof(proj1(forallb_forall _ _)Xs r Ir)as X.
pose proof(excluded_reach hard2_call hard2_allowed Hc2 _ _ _ _ Ce X(act_reached _ _ _ _ _ _ _ A))as M.
destruct p;cbn[calls_here]in Here;try contradiction;destruct Here as[-> ->];cbn[hard2_call]in M;
unfold mid_helper in M;rewrite Wf,Ez,Bz,Bc,Bs,B4 in M;discriminate M.
Qed.
End Qz1c8e.

Module Qz1c8f.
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
Import alignment.
Import SourceSemantics Parameters.
Import Qz3 Qz5 Qz2c0 Qz3d2 Qz86c Qz63 Qz1e Qz81 Qzd4 Qzde.
Open Scope N_scope.
Import Qz5d5 Qz8b1 Qzf21 Qzf0c Qzf62 Qzd7b Qz6f5 Qz4a.
Import Qz54 Qzf57.
Import Qzf68 Qze3 Qz55 Qz2ac Qz18 Qz23 Qz1c78 Qze93 Qzf26 Qze97 Qze5f.

Import Qz1c79 Qz195f Qz378 Qz616 Qz1210 Qz1232 Qz473 Qz31e Qz1212 Qz1213 Qz3ab Qze1 Qz159 Qz1218.


Import Qz1c7d Qz44f Qz1024 Qz1244 Qz1c81 Qz1245.
Local Opaque evaluate.
Import Qz120d Qz17c.
Import Qz1c82.

Import Qz1c86 Qz876 Qz6ad Qzc74 Qz32a.
Import Qz1c87 Qz1c8b Qz1960 Qz17a.
Import Qz1c8e.
Definition after_bls:=List.map strlit
["pre_ecrecover";"pre_modexp";"pre_alt_bn128_add";"pre_alt_bn128_mul";
"pre_alt_bn128_pairing_check";"pre_kzg_point_evaluation";"pre_p256verify"].
Local Example classify_handlers:forallb
(fun f=>existsb(fun k=>bool_decide(f=k))
(Qz1212.closed ++ after_bls ++ List.map strlit ["pre_blake2f";"pre_ripemd160";"pre_sha256"]))
portable_precompile_names=true.
Proof. vm_compute;reflexivity. Qed.

Lemma after_hash_cases f:portable_precompile f=true ->
f<>strlit "pre_blake2f" ->f<>strlit "pre_ripemd160" ->f<>strlit "pre_sha256" ->
List.In f Qz1212.closed \/ List.In f after_bls.
Proof.
intros P B R S;apply existsb_exists in P as(k & I & E);apply bool_decide_spec in E;subst k.
pose proof(proj1(forallb_forall _ _)classify_handlers f I)as H.
apply existsb_exists in H as(k & J & E);apply bool_decide_spec in E;subst k.
rewrite !in_app_iff in J;cbn[List.map List.In]in J;destruct J as[J|[J|J]];[now left|now right|];destruct J as[J|[J|[J|[]]]];congruence.
Qed.
End Qz1c8f.

Module Qz1c90.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz3 Qz5 Qz1 Qz2c8 Qz2b5 Qz17b Qz2c Qz899 Qz8b0 Qz378 Qz101d Qzde Qz4a Qzd4 Qz8b1 Qz8b5 Qz1bd Qz1da Qz1a9 Qz1b3 Qz81 Qz54.
Open Scope N_scope.
Import Parameters.
Import Qzd65 Qzd66 Qzddd Qz18 ProtectedGlobal Qz159 Qze3.
Import Qzdde Qz3c8.
Import Qze66 Qz4c0 Qz4b7 Qzd4 Qz4a.
Import Qze67 Qze6a Qze68 Qz479 Qz31e Qze50 Qzdf7 Qz2ac Qze1.
Import Qze6b Qz2ee Qz2c2 Qz1a9 Qze65 Qz10 Qzc Qz477.
Import Qze72 Qze6f.
Import Qzfc7 Qz4c4 Qz4c6 Qze73 Qz8b6 Qz2c8 Qz2b5 Qze71 Qze6c Qzf24 Qz60f Qzfd3 RunInvCont Qzfcc Qzfaf Qzf98 Qzfa1.
Import SiteEm Qzfd4 Qzfd1 Qz459 Qz458 Qz45c Qze82 Qz318 Qze78 Qzfd6 PlacedSites Qze8f HandlerFam3 Qze8e Qzfd7 Qz17c Qzfc8 CoreSites2 Qzfa3 Qzfc3 Qze7a Qze7e Qze7d Qz1a8 Qzfc9 Qzfca Qze89 Qz473 Qz4f Qz63 Qz67 Qz2ef Qz4f9 Qz1010 Qzfb5 Qzfb4 Qzea Qzfab Qz8c Qz18e Qz190 Qz120 Qz4f5 Qzfbd Qzfbe Qzfbb Qzfbc Qz173 Qz55 Qzf9f Qzdd Qzdb Qzf9e Qzfa9 Qz149 Qz3d2 Qze77 Qz68 Qz1011 Qz1018 Qz1019 Qz101a Qz101c Qz418 Qz416 Qz414 Qz7 Qz378 Qz101d Qzfbf Qz1017 Qz17d Qz9d Qz100e Qz100f Qzfd5 Qzfcf CoreSites3 Qz4d Qz1c6 Qz100d Qz17b Qz101e Qz17a Qz97d Qz101f Qz1020 Qz1021 Qzc14 Qze79 Qz1022 Qz1024 Qz1211.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import Qze7d Qze83.
Import Qze7a Qz1bbf Qz123d Qzbcd Qz623.
Import Qz1bc0 Qz1bc1 Qz122c Qz1238 Qz1217 Qz1218 Qz120d Qz18 Qz1210 Qz1239 Qz123b Qz1024 Qz1adb Qz1203 Qzfc0 Qz318 Qz1211 Qz1212.
Open Scope N_scope.
(* Batch-2 roots (pre_ecrecover, pre_p256verify) in the marked-cell layer. *)






Definition mid2(f:funname):bool:=mid_helper f ||bool_decide(f=strlit "divmnu") ||bool_decide(f=strlit "u256_to_be32").


Definition hc_table3:=filter(fun it=>negb(mid2(fst it)))hc_table.
Fixpoint hc_grow3(n:nat)(bad:list funname):=match n with O=>bad
|S n=>hc_grow3 n(bad++map fst(filter(fun it=>negb(hc_memb(fst it)bad) &&existsb(fun g=>hc_memb g bad)(snd it))hc_table3)) end.








Local Example u256_decl:FLOOKUP guest_table(strlit "u256_to_be32")=Some([(strlit "a",Comb[One;One;One;One]);(strlit "out",One)],(bodyof(strlit "u256_to_be32"),One)).
Proof. vm_compute;reflexivity. Qed.
Lemma wreq_u256 args rs:wreq1(strlit "u256_to_be32")args=Some rs ->exists a d,args=[a;d] /\rs=[(d,32)].
Proof.
assert(B1:bool_decide(strlit "u256_to_be32"=strlit "memzero")=false)by(vm_compute;reflexivity).
assert(B2:bool_decide(strlit "u256_to_be32"=strlit "memcpy")=false)by(vm_compute;reflexivity).
assert(B3:bool_decide(strlit "u256_to_be32"=strlit "st_be64")=false)by(vm_compute;reflexivity).
assert(B4:bool_decide(strlit "u256_to_be32"=strlit "st_be32")=false)by(vm_compute;reflexivity).
unfold wreq1;rewrite B1,B2,B3,B4,(proj2(bool_decide_spec _)eq_refl);destruct args as[|a[|d[|x l]]];try discriminate.
intros[= <-];exists a,d;auto.
Qed.
Local Opaque guest_table guestAst evaluate dispatcher.

Section B2.
Context {F:Type}(caller:state 64 F)(r:funname)(args:list(exp 64))(body:prog 64)(ls:fmap varname(panSem.v 64))(rt:shape)(ev rec c:word 64).
Hypothesis Ir:In r closed2.
Hypothesis C:code caller=guest_table.
Hypothesis Entry:Qz81.entry_call caller r args body ls rt.
Hypothesis Ev:FLOOKUP(globals caller)(strlit "ev")=Some(ValWord ev).
Hypothesis Fr:frame_record ev.
Hypothesis B:w2n rec+104<=w2n ev.
Hypothesis Hr:scratchStart<=w2n rec.
Hypothesis Mc:marked_cells rec ev c.
Hypothesis HAall:forall y sh args' tl(s:state 64 F),reached(bodyof r)(set_locals ls(dec_clock caller))(DecCall y sh(strlit "alloc")args' tl)s ->
exists hp,FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) /\w2n hp<=scratchStart.
Hypothesis Start:okG scratchStart statT(set_locals ls(dec_clock caller)).
Hypothesis Mst:mapped(set_locals ls(dec_clock caller)).



End B2.

(* pre_p256verify, complete: it reaches no summarized helper beyond the handled set (reflected exclusion). *)
End Qz1c90.

Module Qz1c91.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz3 Qz5 Qz1 Qz2c8 Qz2b5 Qz17b Qz2c Qz899 Qz8b0 Qz378 Qz101d Qzde Qz4a Qzd4 Qz8b1 Qz8b5 Qz1bd Qz1da Qz1a9 Qz1b3 Qz81 Qz54.
Open Scope N_scope.
Import Parameters.
Import Qzd65 Qzd66 Qzddd Qz18 ProtectedGlobal Qz159 Qze3.
Import Qzdde Qz3c8.
Import Qze66 Qz4c0 Qz4b7 Qzd4 Qz4a.
Import Qze67 Qze6a Qze68 Qz479 Qz31e Qze50 Qzdf7 Qz2ac Qze1.
Import Qze6b Qz2ee Qz2c2 Qz1a9 Qze65 Qz10 Qzc Qz477.
Import Qze72 Qze6f.
Import Qzfc7 Qz4c4 Qz4c6 Qze73 Qz8b6 Qz2c8 Qz2b5 Qze71 Qze6c Qzf24 Qz60f Qzfd3 RunInvCont Qzfcc Qzfaf Qzf98 Qzfa1.
Import SiteEm Qzfd4 Qzfd1 Qz459 Qz458 Qz45c Qze82 Qz318 Qze78 Qzfd6 PlacedSites Qze8f HandlerFam3 Qze8e Qzfd7 Qz17c Qzfc8 CoreSites2 Qzfa3 Qzfc3 Qze7a Qze7e Qze7d Qz1a8 Qzfc9 Qzfca Qze89 Qz473 Qz4f Qz63 Qz67 Qz2ef Qz4f9 Qz1010 Qzfb5 Qzfb4 Qzea Qzfab Qz8c Qz18e Qz190 Qz120 Qz4f5 Qzfbd Qzfbe Qzfbb Qzfbc Qz173 Qz55 Qzf9f Qzdd Qzdb Qzf9e Qzfa9 Qz149 Qz3d2 Qze77 Qz68 Qz1011 Qz1018 Qz1019 Qz101a Qz101c Qz418 Qz416 Qz414 Qz7 Qz378 Qz101d Qzfbf Qz1017 Qz17d Qz9d Qz100e Qz100f Qzfd5 Qzfcf CoreSites3 Qz4d Qz1c6 Qz100d Qz17b Qz101e Qz17a Qz97d Qz101f Qz1020 Qz1021 Qzc14 Qze79 Qz1022 Qz1024 Qz1211.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import Qze7d Qze83.
Import Qze7a Qz1bbf Qz123d Qzbcd Qz623.
Import Qz1bc0 Qz1bc1 Qz1960 Qz1220 Qz120d Qz18 Qz1210 Qz1239 Qz123b Qz1024 Qz1adb Qz1203 Qzfc0 Qz318 Qz1211 Qz1212.
Import Qz122d Qz1c8a Qz1c90 Qz1c7a Qz1bc7 Qz101e.
Open Scope N_scope.
(* Batch-3 roots in the marked-cell layer. closed3_marked handles every summarized helper but those outside handled3
   (ripemd160), which stay a premise; pre_sha256 and pre_kzg_point_evaluation are complete (reflected exclusion).
   sha256 needs its static buffers below scratchStart (explicit premise ShaSt). *)
Definition handled3(f:funname):bool:=mid_helper f ||bool_decide(f=strlit "sha256") ||bool_decide(f=strlit "u256_to_be32").
Definition hard3b_call(p:prog 64):bool:=match p with
| panLang.Call _ f _|DecCall _ _ f _ _=>isW3 f && negb(handled3 f) |_=>false end.
Definition hc_table3b:=filter(fun it=>negb(handled3(fst it)))hc_table.
Fixpoint hc_grow3b(n:nat)(bad:list funname):=match n with O=>bad
|S n=>hc_grow3b n(bad++map fst(filter(fun it=>negb(hc_memb(fst it)bad) &&existsb(fun g=>hc_memb g bad)(snd it))hc_table3b)) end.
Definition hard3b_reachers:=Eval vm_compute in hc_grow3b 40(filter(fun f=>isW3 f && negb(handled3 f))(map fst(functions guestAst))).
Definition hard3b_allowed f:=negb(hc_memb f hard3b_reachers).
Definition sha_kzg:=map strlit["pre_sha256";"pre_kzg_point_evaluation"].
Local Example b3m_ok:forallb portable_precompile closed3=true /\forallb(excluded_entry hard3b_call hard3b_allowed)(functions guestAst)=true /\
forallb(fun r=>excludes_site hard3b_call hard3b_allowed(bodyof r))sha_kzg=true /\(forall r,In r sha_kzg ->In r closed3).
Proof. split;[vm_compute;reflexivity|split;[vm_compute;reflexivity|split;[vm_compute;reflexivity|intros r I;vm_compute in I|-*;tauto]]]. Qed.
Lemma wreq3_sha args rs:wreq3(strlit "sha256")args=Some rs ->exists a b d,args=[a;b;d] /\rs=[(d,32)].
Proof.
unfold wreq3;rewrite(proj2(bool_decide_spec _)eq_refl).
destruct args as[|a[|b[|d[|x r]]]];try discriminate;intros[= <-];exists a,b,d;auto.
Qed.
Lemma u256_wreq3 args:wreq3(strlit "u256_to_be32")args=wreq1(strlit "u256_to_be32")args.
Proof. exact(wreq3_other(strlit "u256_to_be32")args ltac:(vm_compute;reflexivity)ltac:(vm_compute;reflexivity)). Qed.
Local Opaque guest_table guestAst evaluate dispatcher.

Section B3.
Context {F:Type}(caller:state 64 F)(r:funname)(args:list(exp 64))(body:prog 64)(ls:fmap varname(panSem.v 64))(rt:shape)(ev rec c:word 64).
Hypothesis Ir:In r closed3.
Hypothesis C:code caller=guest_table.
Hypothesis Entry:Qz81.entry_call caller r args body ls rt.
Hypothesis Ev:FLOOKUP(globals caller)(strlit "ev")=Some(ValWord ev).
Hypothesis Fr:frame_record ev.
Hypothesis B:w2n rec+104<=w2n ev.
Hypothesis Hr:scratchStart<=w2n rec.
Hypothesis Mc:marked_cells rec ev c.
Hypothesis HAall:forall y sh args' tl(s:state 64 F),reached(bodyof r)(set_locals ls(dec_clock caller))(DecCall y sh(strlit "alloc")args' tl)s ->
exists hp,FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) /\w2n hp<=scratchStart.
Hypothesis Start:okG scratchStart statT(set_locals ls(dec_clock caller)).
Hypothesis ShaSt:forall q(u:state 64 F),reached(bodyof r)(set_locals ls(dec_clock caller))q u ->
exists st pad,FLOOKUP(globals u)(strlit "sha_st")=Some(ValWord st) /\FLOOKUP(globals u)(strlit "sha_pad")=Some(ValWord pad) /\
w2n st+64<=scratchStart /\w2n pad+128<=scratchStart.



End B3.

(* pre_sha256 and pre_kzg_point_evaluation, complete. *)
End Qz1c91.

Module Qz1c92.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz3 Qz5 Qz1 Qz2c8 Qz2b5 Qz17b Qz2c Qz899 Qz8b0 Qz378 Qz101d Qzde Qz4a Qzd4 Qz8b1 Qz8b5 Qz1bd Qz1da Qz1a9 Qz1b3 Qz81 Qz54.
Open Scope N_scope.
Import Parameters.
Import Qzd65 Qzd66 Qzddd Qz18 ProtectedGlobal Qz159 Qze3.
Import Qzdde Qz3c8.
Import Qze66 Qz4c0 Qz4b7 Qzd4 Qz4a.
Import Qze67 Qze6a Qze68 Qz479 Qz31e Qze50 Qzdf7 Qz2ac Qze1.
Import Qze6b Qz2ee Qz2c2 Qz1a9 Qze65 Qz10 Qzc Qz477.
Import Qze72 Qze6f.
Import Qzfc7 Qz4c4 Qz4c6 Qze73 Qz8b6 Qz2c8 Qz2b5 Qze71 Qze6c Qzf24 Qz60f Qzfd3 RunInvCont Qzfcc Qzfaf Qzf98 Qzfa1.
Import SiteEm Qzfd4 Qzfd1 Qz459 Qz458 Qz45c Qze82 Qz318 Qze78 Qzfd6 PlacedSites Qze8f HandlerFam3 Qze8e Qzfd7 Qz17c Qzfc8 CoreSites2 Qzfa3 Qzfc3 Qze7a Qze7e Qze7d Qz1a8 Qzfc9 Qzfca Qze89 Qz473 Qz4f Qz63 Qz67 Qz2ef Qz4f9 Qz1010 Qzfb5 Qzfb4 Qzea Qzfab Qz8c Qz18e Qz190 Qz120 Qz4f5 Qzfbd Qzfbe Qzfbb Qzfbc Qz173 Qz55 Qzf9f Qzdd Qzdb Qzf9e Qzfa9 Qz149 Qz3d2 Qze77 Qz68 Qz1011 Qz1018 Qz1019 Qz101a Qz101c Qz418 Qz416 Qz414 Qz7 Qz378 Qz101d Qzfbf Qz1017 Qz17d Qz9d Qz100e Qz100f Qzfd5 Qzfcf CoreSites3 Qz4d Qz1c6 Qz100d Qz17b Qz101e Qz17a Qz97d Qz101f Qz1020 Qz1021 Qzc14 Qze79 Qz1022 Qz1024 Qz1211.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import Qze7d Qze83.
Import Qze7a Qz1bbf Qz123d Qzbcd Qz623.
Import Qz1bc0 Qz1bc1 Qz122d Qz1960 Qz1220 Qz120d Qz18 Qz1210 Qz1239 Qz123b Qz1024 Qz1adb Qz1203 Qzfc0 Qz318 Qz1211 Qz1212.
Open Scope N_scope.
Import Qz1c88 Qz1c89 Qz102a Qz1c82.
Import Qz100c Qz1c8a.
Import Qz1c8b Qze8d.
Import Qz1c8c Qz1c8d.
Theorem checked_helper_above {F} isW wreq spec inS(rb:prog 64)(en:state 64 F) en0 c:
code en=guest_table ->chk isW wreq spec inS [] [] en0 [] rb=true ->(forall f,inS f=true ->fcheck isW wreq spec inS [] f=true) ->
okH scratchStart en0 en ->okLo (w2n c+8) en0 en ->
(forall y sh args tl(u:state 64 F),reached rb en(DecCall y sh(strlit "alloc")args tl)u ->
exists hp,FLOOKUP(globals u)(strlit "heap_ptr")=Some(ValWord hp) /\w2n c+8<=w2n hp<=scratchStart) ->
(forall de dv(u:state 64 F),reached rb en(panLang.Store de dv)u ->ev_offset de=None) ->
(forall b0 e0 p s f args bd ls rt,act isW rb en b0 e0 p s ->calls_here p f args ->isW f=true ->Qz81.entry_call s f args bd ls rt ->
(exists rs,wreq f args=Some rs /\forall x n a,In(x,n)rs ->eval s x=Some(ValWord a) ->w2n c+8<=w2n a /\w2n a+n<=scratchStart) ->
table_writes_separate bd(set_locals ls(dec_clock s))c) ->
table_writes_separate rb en c.
Proof.
intros Ce Root Fall Ro Rl HAall NoEv Calls.
pose proof ProofBatch0082.Qz1bc0.scratch_room2 as Hd0;assert(Hd:scratchStart<dimword 64)by lia.
assert(HG:forall q(u:state 64 F),reached rb en q u ->okG scratchStart [] u)by(intros q u _ g c0 p0[]).
assert(GL:forall q(u:state 64 F),reached rb en q u ->okGLo (w2n c+8) [] u)by(intros q u _ g k p[]).
assert(Rs:sok [] en)by(intros x sh G;discriminate G).
apply(act_writes_separate isW rb en c).
- intros b0 e1 de dv u dst v A D V.
pose proof(NoEv de dv u(act_reached _ _ _ _ _ _ _ A))as K.
exact(act_store_misses_low isW wreq spec inS [] scratchStart (w2n c+8) rb en [] en0 Ce Hd(N.le_refl _)HAall Root HG GL Ro Rl Rs Fall b0 e1 de dv u dst v A K D V c (N.le_refl _)).
- intros b0 e1 de dv u dst A D E.
exact(act_byte_misses_low isW wreq spec inS [] scratchStart (w2n c+8) rb en [] en0 Ce Hd(N.le_refl _)HAall Root HG GL Ro Rl Rs Fall b0 e1 de dv u dst A D c (N.le_refl _) E).
- intros b0 e1 p s f args bd ls rt A Here Wf En.
exact(Calls b0 e1 p s f args bd ls rt A Here Wf En
(band_writer_arguments isW wreq spec inS [] scratchStart (w2n c+8) rb en [] en0 Ce Hd(N.le_refl _)HAall Root HG GL Ro Rl Rs Fall b0 e1 p s f args A Here Wf)).
Qed.

Theorem u256_to_be32_above {F}(s:state 64 F) args bd ls rt c:code s=guest_table ->Qz81.entry_call s(strlit "u256_to_be32")args bd ls rt ->
forall d e0,nth_error args 1=Some d ->eval s d=Some(ValWord e0) ->w2n e0+32<=scratchStart ->w2n c+8<=w2n e0 ->
table_writes_separate bd(set_locals ls(dec_clock s))c.
Proof.
intros C En d e0 Nd Ed Room Hc;destruct ProofBatch0082.Qz1bc1.u_ok as(Root & Fl & Cl & X & Du).
destruct(checked_scalar_call_argument s _ args bd ls rt _ _ _ 1%nat(strlit "out")d C En Du eq_refl Nd)as(p & -> & Ep & Hp).
rewrite Ed in Ep;injection Ep as <-.
set(en:=set_locals ls(dec_clock s))in *.
assert(Ce:code en=guest_table)by exact C.
apply(checked_helper_above isWu wreq1(fun _=>[])inSu _ en [(strlit "out",32)] c Ce Root).
- intros f M;apply existsb_exists in M as(g & I & E);apply bool_decide_spec in E;subst g;exact(proj1(forallb_forall _ _)Fl f I).
- intros x c0 p0[Eq|[]] L;injection Eq as <- <-;unfold has_word in Hp;rewrite Hp in L;injection L as <-;exact Room.
- intros x c0 p0[Eq|[]] L;injection Eq as <- <-;unfold has_word in Hp;rewrite Hp in L;injection L as <-;exact Hc.
- intros y sh args' tl u R;exfalso;pose proof(excluded_reach sb_mark u_allowed Cl _ _ _ _ Ce X R)as M;
cbn[sb_mark]in M;rewrite(proj2(bool_decide_spec _)eq_refl)in M;discriminate M.
- intros de dv u R;pose proof(excluded_reach sb_mark u_allowed Cl _ _ _ _ Ce X R)as M;cbn[sb_mark]in M;
destruct(ev_offset de);[discriminate M|reflexivity].
- intros b0 e1 p0 s0 f args' bd' ls' rt' A Here Wf En'(rs & Wq & Rg).
unfold isWu in Wf;apply bool_decide_spec in Wf;subst f.
pose proof(path_code _ _ Ce _ _(act_reached _ _ _ _ _ _ _ A))as Cs.
destruct(wreq_st_be64 args' rs Wq)as(d' & v & -> & ->).
destruct(checked_scalar_call_argument s0 _ [d';v] bd' ls' rt' _ _ _ 0%nat(strlit "p")d' Cs En'(proj1 ProofBatch0082.Qz1bc0.helper_decls)eq_refl eq_refl)as(w & _ & Ew & _).
exact(st_be64_above s0 _ bd' ls' rt' c Cs En' d' w eq_refl Ew(proj2(Rg d' 8 w(or_introl eq_refl)Ew))(proj1(Rg d' 8 w(or_introl eq_refl)Ew))).
Qed.
End Qz1c92.

Module Qz1c93.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz3 Qz5 Qz1 Qz2c8 Qz2b5 Qz17b Qz2c Qz899 Qz8b0 Qz378 Qz101d Qzde Qz4a Qzd4 Qz8b1 Qz8b5 Qz1bd Qz1da Qz1a9 Qz1b3 Qz81 Qz54.
Open Scope N_scope.
Import Parameters.
Import Qzd65 Qzd66 Qzddd Qz18 ProtectedGlobal Qz159 Qze3.
Import Qzdde Qz3c8.
Import Qze66 Qz4c0 Qz4b7 Qzd4 Qz4a.
Import Qze67 Qze6a Qze68 Qz479 Qz31e Qze50 Qzdf7 Qz2ac Qze1.
Import Qze6b Qz2ee Qz2c2 Qz1a9 Qze65 Qz10 Qzc Qz477.
Import Qze72 Qze6f.
Import Qzfc7 Qz4c4 Qz4c6 Qze73 Qz8b6 Qz2c8 Qz2b5 Qze71 Qze6c Qzf24 Qz60f Qzfd3 RunInvCont Qzfcc Qzfaf Qzf98 Qzfa1.
Import SiteEm Qzfd4 Qzfd1 Qz459 Qz458 Qz45c Qze82 Qz318 Qze78 Qzfd6 PlacedSites Qze8f HandlerFam3 Qze8e Qzfd7 Qz17c Qzfc8 CoreSites2 Qzfa3 Qzfc3 Qze7a Qze7e Qze7d Qz1a8 Qzfc9 Qzfca Qze89 Qz473 Qz4f Qz63 Qz67 Qz2ef Qz4f9 Qz1010 Qzfb5 Qzfb4 Qzea Qzfab Qz8c Qz18e Qz190 Qz120 Qz4f5 Qzfbd Qzfbe Qzfbb Qzfbc Qz173 Qz55 Qzf9f Qzdd Qzdb Qzf9e Qzfa9 Qz149 Qz3d2 Qze77 Qz68 Qz1011 Qz1018 Qz1019 Qz101a Qz101c Qz418 Qz416 Qz414 Qz7 Qz378 Qz101d Qzfbf Qz1017 Qz17d Qz9d Qz100e Qz100f Qzfd5 Qzfcf CoreSites3 Qz4d Qz1c6 Qz100d Qz17b Qz101e Qz17a Qz97d Qz101f Qz1020 Qz1021 Qzc14 Qze79 Qz1022 Qz1024 Qz1211.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import Qze7d Qze83.
Import Qze7a Qz1bbf Qz123d Qzbcd Qz623.
Import Qz1bc0 Qz1bc1 Qz122d Qz1960 Qz1220 Qz120d Qz18 Qz1210 Qz1239 Qz123b Qz1024 Qz1adb Qz1203 Qzfc0 Qz318 Qz1211 Qz1212.
Open Scope N_scope.
Import Qz1c88 Qz1c89 Qz102a Qz1c82.
Import Qz100c Qz1c8a.
Import Qz1c8b Qze8d.
Import Qz1c91 Qz1c90 Qz1c7a Qz1bc7 Qz101e Qz1c92 Qz1c8c Qz1c8d Qz1232 Qz1233 Qz1c7b Qzaf9 Qzafb Qzafc Qz44f Qz1c7d.

Theorem kzg_helper_frame {F}(s:state 64 F) f args' bd ls' rt' c:
mapped s ->sha_globals s sha_state_address sha_pad_address ->w2n sponge_frontier<=w2n c ->
Qz81.entry_call s f args' bd ls' rt' ->handled3 f=true ->easy_helper f=false ->
forall rs,wreq3 f args'=Some rs ->
(forall x n a,In(x,n)rs ->eval s x=Some(ValWord a) ->w2n c+8<=w2n a /\w2n a+n<=scratchStart) ->
invocation_cell_post c s bd ls'.
Proof.
intros M G Front En H3 Ez rs Wq Rg.
pose proof(proj1 M)as Cs.
pose proof ProofBatch0082.Qz1bc0.scratch_room2 as Hd.
assert(Sep:forall x n a,In(x,n)rs ->eval s x=Some(ValWord a) ->apart_span c scratchStart a n).
{ intros x n a I E;destruct(Rg x n a I E);unfold apart_span;auto. }
assert(Whole:table_writes_separate bd(set_locals ls'(dec_clock s))c ->invocation_cell_post c s bd ls').
{ intros Writes r t Run _;exact(run_memory_cell bd (set_locals ls'(dec_clock s)) c Cs Writes (bd,set_locals ls'(dec_clock s)) (reached_root _ _)
(checked_callee _ _ _ _ _ _ Cs En) r t Run). }
pose proof H3 as Hf';unfold handled3,mid_helper in Hf';rewrite Ez in Hf';cbn[orb]in Hf'.
repeat rewrite orb_true_iff in Hf';destruct Hf' as[[[[[Bz|Bc]|Bs]|Bs]|Bh]|Bu].
* apply bool_decide_spec in Bz;subst f;rewrite wreq3_memzero in Wq;apply Whole;exact(zero_separated s args' bd ls' rt' rs c Cs En Wq Sep).
* apply bool_decide_spec in Bc;subst f;rewrite wreq3_memcpy in Wq;apply Whole;exact(copy_separated s args' bd ls' rt' rs c Cs En Wq Sep).
* apply bool_decide_spec in Bs;subst f.
rewrite(wreq3_other(strlit "st_be64")args' ltac:(vm_compute;reflexivity)ltac:(vm_compute;reflexivity))in Wq.
destruct(wreq_st_be64 args' rs Wq)as(d & v & -> & ->).
destruct(checked_scalar_call_argument s _ [d;v] bd ls' rt' _ _ _ 0%nat(strlit "p")d Cs En(proj1 ProofBatch0082.Qz1bc0.helper_decls)eq_refl eq_refl)as(w & _ & Ew & _).
apply Whole;exact(st_be64_above s _ bd ls' rt' c Cs En d w eq_refl Ew(proj2(Rg d 8 w(or_introl eq_refl)Ew))(proj1(Rg d 8 w(or_introl eq_refl)Ew))).
* apply bool_decide_spec in Bs;subst f.
rewrite(wreq3_other(strlit "st_be32")args' ltac:(vm_compute;reflexivity)ltac:(vm_compute;reflexivity))in Wq.
destruct(wreq_st_be32 args' rs Wq)as(d & v & -> & ->).
destruct(checked_scalar_call_argument s _ [d;v] bd ls' rt' _ _ _ 0%nat(strlit "p")d Cs En ProofBatch0082.Qz1bc0.sb32_decl eq_refl eq_refl)as(w & _ & Ew & _).
apply Whole;exact(st_be32_above s _ bd ls' rt' c Cs En d w eq_refl Ew(proj2(Rg d 4 w(or_introl eq_refl)Ew))(proj1(Rg d 4 w(or_introl eq_refl)Ew))).
* apply bool_decide_spec in Bh;subst f.
destruct(wreq3_sha args' rs Wq)as(a & b & d & -> & ->).
destruct(checked_scalar_call_argument s _ _ bd ls' rt' _ _ _ 2%nat(strlit "out")d Cs En s_decl eq_refl eq_refl)as(o & _ & Eo & _).
destruct(Rg d 32 o(or_introl eq_refl)Eo)as(Lo & Hi).
exact(sha_older_invocation s a b d bd ls' rt' o c M G En Eo ltac:(lia) Front Lo).
* apply bool_decide_spec in Bu;subst f;rewrite u256_wreq3 in Wq.
destruct(wreq_u256 args' rs Wq)as(a0 & d & -> & ->).
destruct(checked_scalar_call_argument s _ [a0;d] bd ls' rt' _ _ _ 1%nat(strlit "out")d Cs En Qz1c90.u256_decl eq_refl eq_refl)as(w & _ & Ew & _).
apply Whole;exact(u256_to_be32_above s _ bd ls' rt' c Cs En d w eq_refl Ew(proj2(Rg d 32 w(or_introl eq_refl)Ew))(proj1(Rg d 32 w(or_introl eq_refl)Ew))).
Qed.
End Qz1c93.

Module Qz1c94.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz3 Qz5 Qz1 Qz2c8 Qz2b5 Qz17b Qz2c Qz899 Qz8b0 Qz378 Qz101d Qzde Qz4a Qzd4 Qz8b1 Qz8b5 Qz1bd Qz1da Qz1a9 Qz1b3 Qz81 Qz54.
Open Scope N_scope.
Import Parameters.
Import Qzd65 Qzd66 Qzddd Qz18 ProtectedGlobal Qz159 Qze3.
Import Qzdde Qz3c8.
Import Qze66 Qz4c0 Qz4b7 Qzd4 Qz4a.
Import Qze67 Qze6a Qze68 Qz479 Qz31e Qze50 Qzdf7 Qz2ac Qze1.
Import Qze6b Qz2ee Qz2c2 Qz1a9 Qze65 Qz10 Qzc Qz477.
Import Qze72 Qze6f.
Import Qzfc7 Qz4c4 Qz4c6 Qze73 Qz8b6 Qz2c8 Qz2b5 Qze71 Qze6c Qzf24 Qz60f Qzfd3 RunInvCont Qzfcc Qzfaf Qzf98 Qzfa1.
Import SiteEm Qzfd4 Qzfd1 Qz459 Qz458 Qz45c Qze82 Qz318 Qze78 Qzfd6 PlacedSites Qze8f HandlerFam3 Qze8e Qzfd7 Qz17c Qzfc8 CoreSites2 Qzfa3 Qzfc3 Qze7a Qze7e Qze7d Qz1a8 Qzfc9 Qzfca Qze89 Qz473 Qz4f Qz63 Qz67 Qz2ef Qz4f9 Qz1010 Qzfb5 Qzfb4 Qzea Qzfab Qz8c Qz18e Qz190 Qz120 Qz4f5 Qzfbd Qzfbe Qzfbb Qzfbc Qz173 Qz55 Qzf9f Qzdd Qzdb Qzf9e Qzfa9 Qz149 Qz3d2 Qze77 Qz68 Qz1011 Qz1018 Qz1019 Qz101a Qz101c Qz418 Qz416 Qz414 Qz7 Qz378 Qz101d Qzfbf Qz1017 Qz17d Qz9d Qz100e Qz100f Qzfd5 Qzfcf CoreSites3 Qz4d Qz1c6 Qz100d Qz17b Qz101e Qz17a Qz97d Qz101f Qz1020 Qz1021 Qzc14 Qze79 Qz1022 Qz1024 Qz1211.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import Qze7d Qze83.
Import Qze7a Qz1bbf Qz123d Qzbcd Qz623.
Import Qz1bc0 Qz1bc1 Qz122d Qz1960 Qz1220 Qz120d Qz18 Qz1210 Qz1239 Qz123b Qz1024 Qz1adb Qz1203 Qzfc0 Qz318 Qz1211 Qz1212.
Open Scope N_scope.
Import Qz1c88 Qz1c89 Qz102a Qz1c82.
Import Qz100c Qz1c8a.
Import Qz1c8b Qze8d.
Import Qz1c91 Qz1c90 Qz1c7a Qz1bc7 Qz101e Qz1c92 Qz1c8c Qz1c8d Qz1232 Qz1233 Qz1c7b Qzaf9 Qzafb Qzafc Qz44f Qz1c7d.
Import Qz1c93.
Local Definition kr:=strlit "pre_kzg_point_evaluation".
Local Example sha_kept:
keeps_key(strlit "sha_st")after_sha_init(bodyof kr)=true /\
keeps_key(strlit "sha_pad")after_sha_init(bodyof kr)=true.
Proof. vm_compute;split;reflexivity. Qed.

Theorem kzg_older_checked {F} (contracts:funname->list(nat*N)) (inside:funname->bool)(caller:state 64 F) args ls rt ev c:
chk isW3 wreq3 contracts inside [] [] [] [] (bodyof kr)=true ->
(forall f,inside f=true ->fcheck isW3 wreq3 contracts inside [] f=true) ->
mapped caller ->sha_globals caller sha_state_address sha_pad_address ->
w2n sponge_frontier<=w2n c ->
Qz81.entry_call caller kr args (bodyof kr) ls rt ->
FLOOKUP(globals caller)(strlit "ev")=Some(ValWord ev) ->
frame_record ev ->w2n c<w2n ev ->
let en:=set_locals ls(dec_clock caller)in
(forall y sh args' tl(s:state 64 F),reached(bodyof kr)en(DecCall y sh(strlit "alloc")args' tl)s ->
exists hp,FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) /\w2n c+8<=w2n hp<=scratchStart) ->
invocation_cell_post c caller (bodyof kr) ls.
Proof.
intros Root Fall M G Front Entry Ev Fr Below en HAall res last Run Flow.
pose proof(proj1 M)as C.
assert(Port:portable_precompile kr=true)by(vm_compute;reflexivity).
assert(Ce:code en=guest_table)by exact C.
assert(Out:w2n c<w2n ev \/w2n ev+280<=w2n c)by now left.
assert(GL:forall q(u:state 64 F),reached(bodyof kr)en q u ->okGLo (w2n c+8) [] u)by(intros q u _ g k p[]).
assert(Rl:okLo (w2n c+8) [] en)by(intros g k p[]).
pose proof ProofBatch0082.Qz1bc0.scratch_room2 as Hd0;assert(Hd:scratchStart<dimword 64)by lia.
refine(activation_keeps_cell isW3 (bodyof kr) en c Ce
(checked_callee _ _ _ _ _ _ C Entry)
(portable_precompile_handlers _ _ _ _ _ _ C Port Entry) _ _ res last Run _).
- intros b0 e0 p s A.
destruct p;cbn[local_store_frame];try exact Logic.I.
+ intros dst v D V.
match type of A with context[panLang.Store ?de ?dv]=>destruct(ev_offset de)as[k|]eqn:K end.
* exact(portable_precompile_ev_store caller s kr args(bodyof kr)ls rt _ _ k dst v ev c C Port Entry Ev
(act_reached _ _ _ _ _ _ _ A)Fr Out K D V).
* exact(act_store_misses_low isW3 wreq3 contracts inside [] scratchStart (w2n c+8) (bodyof kr) en [] [] Ce Hd (N.le_refl _) HAall Root
(okG0 kr scratchStart en) GL (okH0 scratchStart en) Rl (sok0 en) Fall b0 e0 _ _ s dst v A K D V c (N.le_refl _)).
+ intros dst D;exact(act_byte_misses_low isW3 wreq3 contracts inside [] scratchStart (w2n c+8) (bodyof kr) en [] [] Ce Hd (N.le_refl _) HAall Root
(okG0 kr scratchStart en) GL (okH0 scratchStart en) Rl (sok0 en) Fall b0 e0 _ _ s dst A D c (N.le_refl _)).
- intros b0 e0 p s f actual bd als art A Here Wf En.
pose proof(act_reached _ _ _ _ _ _ _ A)as R.
pose proof(path_code _ _ Ce _ _ R)as Cs.
destruct(easy_helper f)eqn:Ez.
{ assert(Writes:table_writes_separate bd(set_locals als(dec_clock s))c).
{ apply orb_true_iff in Ez as[Cg|Hh].
- apply bool_decide_spec in Cg;subst f.
pose proof(portable_precompile_keeps_active caller kr args(bodyof kr)ls rt ev C Port Entry Ev _ _ R)as Evs.
exact(charge_gas_writes s actual bd als art ev c Cs Evs En Fr Out).
- exact(heap_helper_stores s f actual bd als art Cs Hh En c). }
intros r t Eval _;exact(run_memory_cell bd (set_locals als(dec_clock s)) c Cs Writes (bd,set_locals als(dec_clock s))
(reached_root _ _)(checked_callee _ _ _ _ _ _ Cs En) r t Eval). }
assert(H3:handled3 f=true).
{ destruct(handled3 f)eqn:H3;[reflexivity|].
destruct Qz1c91.b3m_ok as(_ & Cl & Xs & _).
pose proof(proj1(forallb_forall _ _)Xs kr (or_intror(or_introl eq_refl)))as X.
pose proof(excluded_reach hard3b_call hard3b_allowed Cl _ _ _ _ Ce X R)as Bad.
destruct p;cbn[calls_here]in Here;try contradiction;destruct Here as[-> ->];cbn[hard3b_call]in Bad;rewrite Wf,H3 in Bad;discriminate Bad. }
destruct(band_writer_arguments isW3 wreq3 contracts inside [] scratchStart (w2n c+8) (bodyof kr) en [] [] Ce Hd (N.le_refl _) HAall Root
(okG0 kr scratchStart en) GL (okH0 scratchStart en) Rl (sok0 en) Fall b0 e0 p s f actual A Here Wf)as(rs & Wq & Rg).
refine(kzg_helper_frame s f actual bd als art c (path_mapped _ en _ _ M R) _ Front En H3 Ez rs Wq Rg).
destruct sha_runtime_checks as(S & P & _).
unfold sha_globals;rewrite(proj2(reached_keeps_key _ _ S _ _ _ _ Ce (proj1 sha_kept) R)),
(proj2(reached_keeps_key _ _ P _ _ _ _ Ce (proj2 sha_kept) R));exact G.
- destruct res as[[| | | |ret|tag payload|event]|];first[exact Flow|exact Logic.I].
Qed.
End Qz1c94.

Module Qz1c95.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz3 Qz5 Qz1 Qz2c8 Qz2b5 Qz17b Qz2c Qz899 Qz8b0 Qz378 Qz101d Qzde Qz4a Qzd4 Qz8b1 Qz8b5 Qz1bd Qz1da Qz1a9 Qz1b3 Qz81 Qz54.
Open Scope N_scope.
Import Parameters.
Import Qzd65 Qzd66 Qzddd Qz18 ProtectedGlobal Qz159 Qze3.
Import Qzdde Qz3c8.
Import Qze66 Qz4c0 Qz4b7 Qzd4 Qz4a.
Import Qze67 Qze6a Qze68 Qz479 Qz31e Qze50 Qzdf7 Qz2ac Qze1.
Import Qze6b Qz2ee Qz2c2 Qz1a9 Qze65 Qz10 Qzc Qz477.
Import Qze72 Qze6f.
Import Qzfc7 Qz4c4 Qz4c6 Qze73 Qz8b6 Qz2c8 Qz2b5 Qze71 Qze6c Qzf24 Qz60f Qzfd3 RunInvCont Qzfcc Qzfaf Qzf98 Qzfa1.
Import SiteEm Qzfd4 Qzfd1 Qz459 Qz458 Qz45c Qze82 Qz318 Qze78 Qzfd6 PlacedSites Qze8f HandlerFam3 Qze8e Qzfd7 Qz17c Qzfc8 CoreSites2 Qzfa3 Qzfc3 Qze7a Qze7e Qze7d Qz1a8 Qzfc9 Qzfca Qze89 Qz473 Qz4f Qz63 Qz67 Qz2ef Qz4f9 Qz1010 Qzfb5 Qzfb4 Qzea Qzfab Qz8c Qz18e Qz190 Qz120 Qz4f5 Qzfbd Qzfbe Qzfbb Qzfbc Qz173 Qz55 Qzf9f Qzdd Qzdb Qzf9e Qzfa9 Qz149 Qz3d2 Qze77 Qz68 Qz1011 Qz1018 Qz1019 Qz101a Qz101c Qz418 Qz416 Qz414 Qz7 Qz378 Qz101d Qzfbf Qz1017 Qz17d Qz9d Qz100e Qz100f Qzfd5 Qzfcf CoreSites3 Qz4d Qz1c6 Qz100d Qz17b Qz101e Qz17a Qz97d Qz101f Qz1020 Qz1021 Qzc14 Qze79 Qz1022 Qz1024 Qz1211.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import Qze7d Qze83.
Import Qze7a Qz1bbf Qz123d Qzbcd Qz623.
Import Qz1bc0 Qz1bc1 Qz122d Qz1960 Qz1220 Qz120d Qz18 Qz1210 Qz1239 Qz123b Qz1024 Qz1adb Qz1203 Qzfc0 Qz318 Qz1211 Qz1212.
Open Scope N_scope.
Import Qz1c88 Qz1c89 Qz102a Qz1c82.
Import Qz100c Qz1c8a.
Import Qz1c8b Qze8d.
Import Qz1c91.
Definition kzg_root:=strlit "pre_kzg_point_evaluation".
Definition kzg_functions:=Eval vm_compute in rootS3 kzg_root.
Definition kzg_specs:=Eval vm_compute in iter3 16 kzg_functions [].
Definition kzg_contract:=tlook kzg_specs.
Definition kzg_in f:=memb f(kzg_functions).
Example kzg_check:chk isW3 wreq3 kzg_contract kzg_in [] [] [] [] (bodyof kzg_root)=true /\
forallb(fcheck isW3 wreq3 kzg_contract kzg_in [])(kzg_functions)=true.
Proof. vm_compute;split;reflexivity. Qed.
Lemma kzg_fall f:kzg_in f=true ->fcheck isW3 wreq3 kzg_contract kzg_in [] f=true.
Proof. intro M;pose proof(proj2 kzg_check)as A;rewrite forallb_forall in A;exact(A f(memb_in f _ M)). Qed.
End Qz1c95.

Module Qz1c96.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz3 Qz5 Qz1 Qz2c8 Qz2b5 Qz17b Qz2c Qz899 Qz8b0 Qz378 Qz101d Qzde Qz4a Qzd4 Qz8b1 Qz8b5 Qz1bd Qz1da Qz1a9 Qz1b3 Qz81 Qz54.
Open Scope N_scope.
Import Parameters.
Import Qzd65 Qzd66 Qzddd Qz18 ProtectedGlobal Qz159 Qze3.
Import Qzdde Qz3c8.
Import Qze66 Qz4c0 Qz4b7 Qzd4 Qz4a.
Import Qze67 Qze6a Qze68 Qz479 Qz31e Qze50 Qzdf7 Qz2ac Qze1.
Import Qze6b Qz2ee Qz2c2 Qz1a9 Qze65 Qz10 Qzc Qz477.
Import Qze72 Qze6f.
Import Qzfc7 Qz4c4 Qz4c6 Qze73 Qz8b6 Qz2c8 Qz2b5 Qze71 Qze6c Qzf24 Qz60f Qzfd3 RunInvCont Qzfcc Qzfaf Qzf98 Qzfa1.
Import SiteEm Qzfd4 Qzfd1 Qz459 Qz458 Qz45c Qze82 Qz318 Qze78 Qzfd6 PlacedSites Qze8f HandlerFam3 Qze8e Qzfd7 Qz17c Qzfc8 CoreSites2 Qzfa3 Qzfc3 Qze7a Qze7e Qze7d Qz1a8 Qzfc9 Qzfca Qze89 Qz473 Qz4f Qz63 Qz67 Qz2ef Qz4f9 Qz1010 Qzfb5 Qzfb4 Qzea Qzfab Qz8c Qz18e Qz190 Qz120 Qz4f5 Qzfbd Qzfbe Qzfbb Qzfbc Qz173 Qz55 Qzf9f Qzdd Qzdb Qzf9e Qzfa9 Qz149 Qz3d2 Qze77 Qz68 Qz1011 Qz1018 Qz1019 Qz101a Qz101c Qz418 Qz416 Qz414 Qz7 Qz378 Qz101d Qzfbf Qz1017 Qz17d Qz9d Qz100e Qz100f Qzfd5 Qzfcf CoreSites3 Qz4d Qz1c6 Qz100d Qz17b Qz101e Qz17a Qz97d Qz101f Qz1020 Qz1021 Qzc14 Qze79 Qz1022 Qz1024 Qz1211.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import Qze7d Qze83.
Import Qze7a Qz1bbf Qz123d Qzbcd Qz623.
Import Qz1bc0 Qz1bc1 Qz122d Qz1960 Qz1220 Qz120d Qz18 Qz1210 Qz1239 Qz123b Qz1024 Qz1adb Qz1203 Qzfc0 Qz318 Qz1211 Qz1212.
Open Scope N_scope.
Import Qz1c88 Qz1c89 Qz102a Qz1c82.
Import Qz100c Qz1c8a.
Import Qz1c8b Qze8d.
Import Qz1221 Qz1961.
Definition bn_roots:=List.map strlit ["pre_alt_bn128_add";"pre_alt_bn128_mul"].
Definition bn_functions:=Eval vm_compute in flat_map rootS3 bn_roots.
Definition bn_specs:=Eval vm_compute in iter3 16 bn_functions [].
Definition bn_req(f:funname):list(nat*N):=if bool_decide(f=strlit "fq12_reduce") then[(0%nat,544)] else
if bool_decide(f=strlit "fq12_frob") then[(0%nat,384)] else tlook bn_specs f.
Definition bn_contract(f:funname):list(list(nat*N)*list(nat*(N*N))):=if hasfld f then map(falt f)[1;2;12] else [(bn_req f,[])].

Definition bn_in f:=memb f bn_functions.
Example bn_check:forallb(fun r=>chkA isW3 wreq3 bn_contract bn_in [] [] [] [] [] (bodyof r))bn_roots=true /\
forallb(fcheckA isW3 wreq3 bn_contract bn_in [])bn_functions=true.
Proof. vm_compute;split;reflexivity. Qed.
Lemma bn_fall f:bn_in f=true ->fcheckA isW3 wreq3 bn_contract bn_in [] f=true.
Proof. intro M;pose proof(proj2 bn_check)as A;rewrite forallb_forall in A;exact(A f(memb_in f _ M)). Qed.
End Qz1c96.

Module Qz1c97.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz3 Qz5 Qz1 Qz2c8 Qz2b5 Qz17b Qz2c Qz899 Qz8b0 Qz378 Qz101d Qzde Qz4a Qzd4 Qz8b1 Qz8b5 Qz1bd Qz1da Qz1a9 Qz1b3 Qz81 Qz54.
Open Scope N_scope.
Import Parameters.
Import Qzd65 Qzd66 Qzddd Qz18 ProtectedGlobal Qz159 Qze3.
Import Qzdde Qz3c8.
Import Qze66 Qz4c0 Qz4b7 Qzd4 Qz4a.
Import Qze67 Qze6a Qze68 Qz479 Qz31e Qze50 Qzdf7 Qz2ac Qze1.
Import Qze6b Qz2ee Qz2c2 Qz1a9 Qze65 Qz10 Qzc Qz477.
Import Qze72 Qze6f.
Import Qzfc7 Qz4c4 Qz4c6 Qze73 Qz8b6 Qz2c8 Qz2b5 Qze71 Qze6c Qzf24 Qz60f Qzfd3 RunInvCont Qzfcc Qzfaf Qzf98 Qzfa1.
Import SiteEm Qzfd4 Qzfd1 Qz459 Qz458 Qz45c Qze82 Qz318 Qze78 Qzfd6 PlacedSites Qze8f HandlerFam3 Qze8e Qzfd7 Qzfc8 CoreSites2 Qzfa3 Qzfc3 Qze7a Qze7e Qze7d Qz1a8 Qzfc9 Qzfca Qze89 Qz473 Qz4f Qz63 Qz67 Qz2ef Qz4f9 Qz1010 Qzfb5 Qzfb4 Qzea Qzfab Qz8c Qz18e Qz190 Qz120 Qz4f5 Qzfbd Qzfbe Qzfbb Qzfbc Qz173 Qz55 Qzf9f Qzdd Qzdb Qzf9e Qzfa9 Qz149 Qz3d2 Qze77 Qz68 Qz1011 Qz1018 Qz1019 Qz101a Qz101c Qz418 Qz416 Qz414 Qz7 Qz378 Qzfbf Qz1017 Qz17d Qz9d Qz100e Qz100f Qzfd5 Qzfcf CoreSites3 Qz4d Qz1c6 Qz100d Qz17b Qz101e Qz17a Qz97d Qz101f Qz1020 Qz1021 Qzc14 Qze79 Qz1022 Qz1023 Qz1024 Qz101d Qz17c Qz11f1.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import Qz1024 Qz1216 Qz1220 Qz2ac Qz40 Qz363 Qz1c.
Local Opaque guest_table guestAst evaluate.
(* ProvCheckI with contract alternatives: each non-summarized function f has a list alts f of (spans, parameter
   intervals); a call site must satisfy one alternative, and the body is checked under every alternative. Arguments of
   summarized calls whose interval is a single value are replaced by that constant before computing wreq. *)
Import Qz1221 Qz1c89 Qz1c88.
Section SepA.
Variable cell:word 64.
Variable isW:funname->bool.
Variable wreq:funname->list(exp 64)->option(list(exp 64*N)).
Variable alts:funname->list(list(nat*N)*list(nat*(N*N))).
Variable inS:funname->bool.
Variable stat:renv.
Lemma sep_iptr_sound rl {F} H env ie(s:state 64 F) e n a:H<dimword 64 ->sepH cell H env s ->sepG cell H stat s ->iok ie s ->rok rl s ->iptr rl stat env ie e n=true ->eval s e=Some(ValWord a) ->apart_span cell H a n.
Proof.
intros Hd O G Oi R P E;unfold iptr in P.
destruct(ipat2 e)as[[[b E0]k]|]eqn:Ip.
2:{ destruct(gpat2 e)as[[[g E0]k]|]eqn:Gp;[|exact(ptr_apart cell H env s _ n a Hd O P E)].
destruct(aev ie rl E0)as[[lo h]|]eqn:Ae;[|exact(ptr_apart cell H env s _ n a Hd O P E)].
destruct(aget stat g)as[r|]eqn:Ag;[|exact(ptr_apart cell H env s _ n a Hd O P E)].
apply N.leb_le in P;pose proof(gpat2_sound e g E0 k Gp)as ->.
destruct(add_inputs _ _ _ _ E)as(pa & mb & Ea & Mb & Ed);injection Ed as ->;cbn[eval]in Ea.
pose proof(G _ _ _(aget_in _ _ _ Ag)Ea)as Rm;unfold apart_span in Rm|-*.
cbn[eval extra.OPT_MMAP]in Mb;destruct(eval s E0)as[ve|]eqn:Ee;[|discriminate Mb].
destruct(aev_sound ie rl s Oi R E0 lo h ve Ae Ee)as(xe & -> & Bx);cbn in Mb;injection Mb as <-.
assert(Mk:w2n xe*w2n k<=h*w2n k)by(apply N.mul_le_mono_r;lia).
assert(Mk':w2n xe*w2n k<dimword 64)by lia.
rewrite wadd by(rewrite wmul_small by exact Mk';lia);rewrite wmul_small by exact Mk';lia. }
destruct(aev ie rl E0)as[[lo h]|]eqn:Ae;[|exact(ptr_apart cell H env s _ n a Hd O P E)].
pose proof(ipat2_sound e b E0 k Ip)as ->.
destruct(cmem_in _ _ _ P)as(r & Ir & Le).
destruct(add_inputs _ _ _ _ E)as(pa & mb & Ea & Mb & Ed);injection Ed as ->;cbn[eval]in Ea.
pose proof(O _ _ _ Ir Ea)as Rm;unfold apart_span in Rm|-*.
cbn[eval extra.OPT_MMAP]in Mb;destruct(eval s E0)as[ve|]eqn:Ee;[|discriminate Mb].
destruct(aev_sound ie rl s Oi R E0 lo h ve Ae Ee)as(xe & -> & Bx);cbn in Mb;injection Mb as <-.
assert(Mk:w2n xe*w2n k<=h*w2n k)by(apply N.mul_le_mono_r;lia).
assert(Mk':w2n xe*w2n k<dimword 64)by lia.
rewrite wadd by(rewrite wmul_small by exact Mk';lia);rewrite wmul_small by exact Mk';lia.
Qed.
Section ActA.
Context {F:Type}(H:N)(b:prog 64)(e:state 64 F).
Hypothesis C:code e=guest_table.
Hypothesis Hd:H<dimword 64.
Hypothesis HS:scratchStart<=H.
Hypothesis HA:forall y sh args tl(s:state 64 F),lreach b e(DecCall y sh(strlit "alloc")args tl)s ->
exists hp,FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) /\w2n cell+8<=w2n hp<=scratchStart.
Hypothesis HG:forall p(s:state 64 F),lreach b e p s ->sepG cell H stat s.
Lemma sep_chkA_step se env ix ie p(s:state 64 F) q u:lreach b e p s ->chkA isW wreq alts inS stat se env ix ie p=true ->sepH cell H env s ->okIx ix s ->iok ie s ->sok se s ->lchild p s q u ->
exists se' env' ix' ie',chkA isW wreq alts inS stat se' env' ix' ie' q=true /\sepH cell H env' u /\okIx ix' u /\iok ie' u /\sok se' u.
Proof.
intros At A O Oi Ii So L;pose proof(lreach_code b e p s C At)as Cs.
destruct L;cbn[chkA]in A;repeat rewrite andb_true_iff in A.
- exists((x,sh)::se),(decI stat x e0 env ie),(ck(neqv x)ix),(iassignA ie x e0);split;[exact A|split;[|split;[|split]]].
+ exact(sep_decI_ok cell isW wreq (fun _=>[]) inS stat (fun _=>[]) H env ie s x e0 val Hd O(HG _ _ At)Ii H0).
+ apply(okIx_keep ix _ s _ Oi);intros k K;apply set_var_key;exact(neqv_true x k K).
+ exact(iassignA_ok isW wreq alts inS s x e0 val ie Ii H0).
+ exact(sok_cons se s x sh val So(eq_sym H1)).
- exists se,env,ix,ie;split;[tauto|split;[|split;[|split]];assumption].
- destruct A as(_ & A);apply orb_true_iff in A as[X|A];[exfalso;exact(exits_sound p ie s u X Ii H0)|].
exists se,(ck(fun k=>keeps_local k p)env),(ck(fun k=>keeps_local k p)ix),(post [] p ie);split;[exact A|split;[|split;[|split]]].
+ apply(sep_keep cell H env _ s u O);intros k K;exact(keeps_local_sound k(p,s)K None u H0(or_introl eq_refl)).
+ apply(okIx_keep ix _ s u Oi);intros k K;exact(keeps_local_sound k(p,s)K None u H0(or_introl eq_refl)).
+ exact(post_sound [](p,s)ie None u eq_refl Ii(rok_nil s)H0(or_introl eq_refl)).
+ exact(sok_SP se s u So(run_keeps_shapes(p,s)None u H0(or_introl eq_refl))).
- destruct(gdec ie g)as[[|]|]eqn:Gd.
+ pose proof(gdec_sound ie g s w true Gd Ii H0)as Gs;cbn in Gs.
destruct(negb(bool_decide(w=n2w 0)))eqn:Z.
* exists se,env,ix,(refT [] g ie);split;[exact A|split;[exact O|split;[exact Oi|split;[|exact So]]]].
exact(refT_ok [] g ie s w Ii(rok_nil s)H0 Gs).
* exfalso;apply negb_false_iff in Z;apply bool_decide_spec in Z;exact(Gs Z).
+ pose proof(gdec_sound ie g s w false Gd Ii H0)as Gs;cbn in Gs.
destruct(negb(bool_decide(w=n2w 0)))eqn:Z.
* exfalso;apply negb_true_iff in Z;rewrite(proj2(bool_decide_spec _)Gs)in Z;discriminate Z.
* exists se,env,ix,(refF g ie);split;[exact A|split;[exact O|split;[exact Oi|split;[|exact So]]]].
subst w;exact(refF_ok g ie s Ii H0).
+ apply andb_true_iff in A.
destruct(negb(bool_decide(w=n2w 0)))eqn:Z.
* exists se,env,ix,(refT [] g ie);split;[tauto|split;[exact O|split;[exact Oi|split;[|exact So]]]].
apply negb_true_iff in Z;exact(refT_ok [] g ie s w Ii(rok_nil s)H0(fun Q=>ltac:(rewrite(proj2(bool_decide_spec _)Q)in Z;discriminate Z))).
* exists se,env,ix,(refF g ie);split;[tauto|split;[exact O|split;[exact Oi|split;[|exact So]]]].
apply negb_false_iff in Z;apply bool_decide_spec in Z;subst w;exact(refF_ok g ie s Ii H0).
- destruct(ifix(fun J0=>post [] p(refT [] g J0))8 ie)as[J|]eqn:Fx;[|discriminate A].
destruct(ifix_spec(F:=F)_ _ _ _ Fx)as(Cl & Mono).
exists se,(ck(fun k=>keeps_local k p)env),(ixadd g(ck(fun k=>keeps_local k p)ix)),(refT [] g J);split;[exact A|split;[|split;[|split]]].
+ apply(sep_keep cell H env _ s _ O);intros k K;reflexivity.
+ exact(ixadd_ok g _ s w(okIx_keep ix _ s s Oi(fun k _=>eq_refl))H0 H1:okIx _(dec_clock s)).
+ exact(refT_ok [] g J s w(Mono s Ii)(rok_nil s)H0 H1:iok _(dec_clock s)).
+ intros x sh G;exact(So x sh G).
- destruct(ifix(fun J0=>post [] p(refT [] g J0))8 ie)as[J|]eqn:Fx;[|discriminate A].
destruct(ifix_spec(F:=F)_ _ _ _ Fx)as(Cl & Mono).
lazymatch goal with Hr:r=None \/r=Some Continue,Ev:evaluate(p,dec_clock s)=(r,u),G:eval s g=Some(ValWord w),Nz:w<>n2w 0 |- _=>
assert(NE:normal_end r)by(destruct Hr as[-> | ->];[left|right;right];reflexivity);
exists se,(ck(fun k=>keeps_local k p)env),(ck(fun k=>keeps_local k p)ix),J;split;[cbn[chkA];rewrite(ifix_closed _ 7 J Cl),!ck_idem;exact A|split;[|split;[|split]]];
[apply(sep_keep cell H env _ s u O);intros k K;exact(keeps_local_sound k(p,dec_clock s)K r u Ev NE)
|apply(okIx_keep ix _ s u Oi);intros k K;exact(keeps_local_sound k(p,dec_clock s)K r u Ev NE)
|refine(iok_sub _ _ u Cl(post_sound [](p,dec_clock s)(refT [] g J)r u eq_refl _(rok_nil _)Ev NE));exact(refT_ok [] g J s w(Mono s Ii)(rok_nil s)G Nz:iok _(dec_clock s))
|exact(sok_SP se(dec_clock s)u So(run_keeps_shapes(p,dec_clock s)r u Ev NE))] end.
- destruct A as(_ & A);exists(srem key se),(ck(neqv key)env),(ck(neqv key)ix),(ikill key ie);split;[exact A|split;[|split;[|split]]].
+ apply(sep_keep cell H env _ s _ O);intros k K;rewrite set_var_key by exact(neqv_true key k K);reflexivity.
+ apply(okIx_keep ix _ s _ Oi);intros k K;rewrite set_var_key by exact(neqv_true key k K);reflexivity.
+ apply(iok_kill key ie s _ Ii);intros k Nk;rewrite set_var_key by(intro Q;exact(Nk(eq_sym Q)));reflexivity.
+ apply(sok_rem se s _ key So);intros x N;rewrite set_var_key by(intro Q;exact(N(eq_sym Q)));reflexivity.
- destruct A as(_ & A);exists((key,sh)::se),(cbdcA key f args env ie),(ck(neqv key)ix),(ikill key ie);split;[exact A|split;[|split;[|split]]].
4:{ assert(So':sok se(set_locals(locals s)u))by(intros x sh' G;exact(So x sh' G)).
lazymatch goal with Hs:shape_of val=sh |- _=>exact(sok_cons se _ key sh val So' Hs) end. }
3:{ apply(iok_kill key ie s _ Ii);intros k Nk;rewrite set_var_key by(intro Q;exact(Nk(eq_sym Q)));reflexivity. }
2:{ apply(okIx_keep ix _ s _ Oi);intros k K;rewrite set_var_key by exact(neqv_true key k K);reflexivity. }
assert(Keep:sepH cell H(ck(neqv key)env)(set_var key val(set_locals(locals s)u))).
{ apply(sep_keep cell H env _ s _ O);intros k K;rewrite set_var_key by exact(neqv_true key k K);reflexivity. }
destruct(bool_decide(f=strlit "alloc"))eqn:Fa;[|unfold cbdcA;rewrite Fa;exact Keep].
apply bool_decide_spec in Fa;subst f;unfold cbdcA;rewrite(proj2(bool_decide_spec _)eq_refl).
destruct args as[|a0[|a1 rest]];try exact Keep;destruct(aconst ie a0)as[w|]eqn:Cw;[|exact Keep].
assert(Ar':extra.OPT_MMAP(eval s)[a0]=Some[ValWord w]).
{ lazymatch goal with En:entry_call s _ _ _ _ _ |- _=>destruct En as(vs0 & Av0 & _) end.
cbn[extra.OPT_MMAP]in Av0|-*;destruct(eval s a0)as[v0|]eqn:Ev0;[|discriminate Av0].
rewrite(aconst_eval ie s a0 w v0 Ii Cw Ev0);reflexivity. }
lazymatch goal with En:entry_call s _ _ body ls rt,Ev:evaluate(body,_)=(Some(panSem.Return val),u)|- _=>
destruct(alloc_apart cell s u _ body ls rt w val Cs En Ar'(HA key sh _ q s At)Ev)as(pp & -> & Bd) end.
intros x0 c0 p0[Eq|I];[|exact(Keep x0 c0 p0 I)].
injection Eq as <- <-;rewrite setv_here;intro Q;injection Q as <-;unfold apart_span in *;lia.
Qed.
Theorem sep_chkA_sound se env ix ie q(u:state 64 F):chkA isW wreq alts inS stat se env ix ie b=true ->sepH cell H env e ->okIx ix e ->iok ie e ->sok se e ->lreach b e q u ->
exists se' env' ix' ie',chkA isW wreq alts inS stat se' env' ix' ie' q=true /\sepH cell H env' u /\okIx ix' u /\iok ie' u /\sok se' u.
Proof.
intros A O Oi Ii So R;induction R as[|p s q u R IH L];[exists se,env,ix,ie;auto|].
destruct IH as(se' & env' & ix' & ie' & A' & O' & Oi' & Ii' & S');exact(sep_chkA_step se' env' ix' ie' p s q u R A' O' Oi' Ii' S' L).
Qed.
End ActA.
Lemma sep_storeA_site {F} H se env ix ie de dv(s:state 64 F) dst v:H<dimword 64 ->chkA isW wreq alts inS stat se env ix ie(panLang.Store de dv)=true ->ev_offset de=None ->
sepH cell H env s ->okIx ix s ->iok ie s ->sepG cell H stat s ->sok se s ->eval s de=Some(ValWord dst) ->eval s dv=Some v ->apart_span cell H dst (8*LENGTH(flatten v)).
Proof.
intros Hd A K O Oi Ii Og So D V;cbn[chkA]in A;rewrite K in A;destruct(vsize se dv)as[n|]eqn:Vs;[|discriminate A].
rewrite(vsize_sound se s dv v n So V Vs);unfold pokA in A;apply orb_true_iff in A as[A|A];
[exact(sep_ptr2_sound cell isW wreq (fun _=>[]) inS stat (fun _=>[]) H env _ s de(8*n)dst Hd O(okIx_app _ _ s(okIx_ixi ie s Ii)Oi)Og A D)|exact(sep_iptr_sound [] H env ie s de(8*n)dst Hd O Og Ii(rok_nil s)A D)].
Qed.
Lemma sep_byteA_site {F} H se env ix ie de dv(s:state 64 F) dst:H<dimword 64 ->chkA isW wreq alts inS stat se env ix ie(StoreByte de dv)=true ->
sepH cell H env s ->okIx ix s ->iok ie s ->sepG cell H stat s ->eval s de=Some(ValWord dst) ->apart_span cell H dst 1.
Proof.
intros Hd A O Oi Ii Og D;cbn[chkA]in A;unfold pokA in A;apply orb_true_iff in A as[A|A];
[exact(sep_ptr2_sound cell isW wreq (fun _=>[]) inS stat (fun _=>[]) H env _ s de 1 dst Hd O(okIx_app _ _ s(okIx_ixi ie s Ii)Oi)Og A D)|exact(sep_iptr_sound [] H env ie s de 1 dst Hd O Og Ii(rok_nil s)A D)].
Qed.
Lemma sep_wcallA_site {F} H env ix ie f args(s:state 64 F):H<dimword 64 ->cokA isW wreq alts inS stat env ix ie f args=true ->isW f=true ->sepH cell H env s ->okIx ix s ->iok ie s ->sepG cell H stat s ->
exists rs,wreq f(map(csub ie)args)=Some rs /\forall x n a,In(x,n)rs ->eval s x=Some(ValWord a) ->apart_span cell H a n.
Proof.
intros Hd A Wf O Oi Ii Og;unfold cokA in A;rewrite Wf in A;destruct(wreq f(map(csub ie)args))as[rs|];[|discriminate A].
exists rs;split;[reflexivity|];intros x n a I E;rewrite forallb_forall in A.
exact(sep_ptr2_sound cell isW wreq (fun _=>[]) inS stat (fun _=>[]) H env _ s x n a Hd O(okIx_app _ _ s(okIx_ixi ie s Ii)Oi)Og(A(x,n)I)E).
Qed.
Lemma sep_entry_okA {F} H(s:state 64 F) f args bd ls rt al:In al(alts f) ->H<dimword 64 ->code s=guest_table ->entry_call s f args bd ls rt ->
fcheckA isW wreq alts inS stat f=true ->
(forall j r x a,In(j,r)(fst al) ->nth_error args j=Some x ->eval s x=Some(ValWord a) ->apart_span cell H a r) ->
(forall j lo hi x,In(j,(lo,hi))(snd al) ->nth_error args j=Some x ->exists w,eval s x=Some(ValWord w) /\lo<=w2n w<=hi) ->
chkA isW wreq alts inS stat(params f)(env0(fun _=>fst al)f)[] (ie0A al f)bd=true /\sepH cell H(env0(fun _=>fst al)f)(set_locals ls(dec_clock s)) /\sok(params f)(set_locals ls(dec_clock s)) /\
iok(ie0A al f)(set_locals ls(dec_clock s)).
Proof.
intros Ial Hd C(vs & Av & L & _)Fc Sp Ip;unfold lookup_code in L;rewrite C in L.
unfold fcheckA,ie0A,env0,pname,params in *;destruct(FLOOKUP guest_table f)as[[ps[bd0 rt0]]|]eqn:D;[|discriminate L].
rewrite forallb_forall in Fc;specialize(Fc al Ial).
destruct(ALL_DISTINCT _ && _)%bool eqn:Acc in L;[injection L as <- <- <-|discriminate L].
apply andb_true_iff in Acc as(Dist & Rel);apply bool_decide_spec in Rel;apply ALL_DISTINCT_NoDup_list in Dist.
apply andb_true_iff in Fc as(Idx & Ck);apply andb_true_iff in Idx as(Idx & Idx2);split;[exact Ck|].
assert(Ln:length(MAP fst ps)=length vs)by(rewrite length_map;exact(rel_len _ _ Rel)).
assert(Look:forall j x sh,nth_error ps j=Some(x,sh) ->FLOOKUP(FEMPTY |++ ZIP(MAP fst ps,vs))x=nth_error vs j).
{ intros j x sh Nj;apply zip_nth;[exact Dist|exact Ln|rewrite nth_error_map,Nj;reflexivity]. }
split;[|split].
- intros x c p I Lk;apply in_map_iff in I as([j r] & Eq & I);injection Eq as <- <-;cbn[fst snd].
rewrite forallb_forall in Idx;pose proof(Idx(j,r)I)as Lj;apply Nat.ltb_lt in Lj;cbn[fst]in Lj.
destruct(nth_error ps j)as[[x sh]|]eqn:Nj;[|apply nth_error_None in Nj;lia].
change(FLOOKUP(FEMPTY |++ ZIP(MAP fst ps,vs))x=Some(ValWord p))in Lk;rewrite(Look j x sh Nj)in Lk.
destruct(mmap_nth_rev _ _ _ j _ Av Lk)as(xe & Nx & Ex);exact(Sp j r xe p I Nx Ex).
- intros x sh G;destruct(sget_nth ps x sh G)as(j & Nj).
destruct(nth_error vs j)as[v|]eqn:Nv.
+ exists v;split;[change(FLOOKUP(FEMPTY |++ ZIP(MAP fst ps,vs))x=Some v);rewrite(Look j x sh Nj);exact Nv|exact(eq_sym(rel_nth _ _ j _ _ Rel Nj Nv))].
+ apply nth_error_None in Nv;assert(Lp:(j<length ps)%nat)by(apply nth_error_Some;rewrite Nj;discriminate);
pose proof(rel_len _ _ Rel);lia.
- intros x lo hi I;apply in_map_iff in I as([j[lo' hi']] & Eq & I);cbn in Eq;injection Eq as <- <- <-.
rewrite forallb_forall in Idx2;pose proof(Idx2(j,(lo',hi'))I)as Lj;apply Nat.ltb_lt in Lj;cbn[fst]in Lj.
destruct(nth_error ps j)as[[x sh]|]eqn:Nj;[|apply nth_error_None in Nj;lia].
pose proof(rel_len _ _ Rel)as RL.
destruct(nth_error vs j)as[v|]eqn:Nv;[|apply nth_error_None in Nv;lia].
destruct(mmap_nth_rev _ _ _ j _ Av Nv)as(xe & Nx & Ex).
destruct(Ip j lo' hi' xe I Nx)as(w & Ew & Bw);rewrite Ex in Ew;injection Ew as ->.
exists w;split;[change(FLOOKUP(FEMPTY |++ ZIP(MAP fst ps,vs))x=Some(ValWord w));rewrite(Look j x sh Nj);exact Nv|exact Bw].
Qed.
Section GlobalA.
Context {F:Type}(H:N)(rb:prog 64)(start:state 64 F)(se0:senv)(en0:renv).
Hypothesis C:code start=guest_table.
Hypothesis Hd:H<dimword 64.
Hypothesis HS:scratchStart<=H.
Hypothesis HAall:forall y sh args tl(s:state 64 F),reached rb start(DecCall y sh(strlit "alloc")args tl)s ->
exists hp,FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) /\w2n cell+8<=w2n hp<=scratchStart.
Hypothesis Root:chkA isW wreq alts inS stat se0 en0 [] [] rb=true.
Hypothesis HGall:forall q(u:state 64 F),reached rb start q u ->sepG cell H stat u.
Hypothesis Ro:sepH cell H en0 start.
Hypothesis Rs:sok se0 start.
Hypothesis Fall:forall f,inS f=true ->fcheckA isW wreq alts inS stat f=true.
Theorem sep_actA_sound b0 e0 q(u:state 64 F):act isW rb start b0 e0 q u ->exists se env ix ie,chkA isW wreq alts inS stat se env ix ie q=true /\sepH cell H env u /\okIx ix u /\iok ie u /\sok se u.
Proof.
induction 1 as[q u R|b0 e0 p s f args bd ls rt q u A IH Here Wf En R].
- refine(sep_chkA_sound H rb start C Hd HS _ _ se0 en0 [] [] q u Root Ro(okIx_nil _)(iok_nil _)Rs R).
+ intros y sh args tl s Ry;exact(HAall y sh args tl s(reached_lreach rb start rb start _ _(reached_root _ _)Ry)).
+ intros p s Ry;exact(HGall p s(reached_lreach rb start rb start _ _(reached_root _ _)Ry)).
- destruct IH as(se & env & ix & ie & Ap & Op & Oip & Iip & Sp).
pose proof(cokA_of isW wreq alts inS stat se env ix ie p f args Ap Here)as Cok;unfold cokA in Cok;rewrite Wf in Cok.
apply andb_true_iff in Cok as(Si & Ex);apply existsb_exists in Ex as(al & Ial & Alok);unfold altok in Alok;apply andb_true_iff in Alok as(Rooms & Ci).
assert(Oix:okIx(ixi ie++ix)s) by exact(okIx_app _ _ s(okIx_ixi ie s Iip)Oip).
pose proof(HGall p s(act_reached isW rb start _ _ _ _ A))as Og.
assert(Bds:forall j r x a,In(j,r)(fst al) ->nth_error args j=Some x ->eval s x=Some(ValWord a) ->apart_span cell H a r).
{ intros j r x a I N E;rewrite forallb_forall in Rooms;pose proof(Rooms(j,r)I)as P;cbn[fst snd]in P;rewrite N in P.
exact(sep_ptr2_sound cell isW wreq (fun _=>[]) inS stat (fun _=>[]) H env _ s _ r a Hd Op Oix Og P(csub_eval ie s x _ Iip E)). }
assert(Iarg:forall j lo hi x,In(j,(lo,hi))(snd al) ->nth_error args j=Some x ->exists w,eval s x=Some(ValWord w) /\lo<=w2n w<=hi).
{ intros j lo hi x I N;rewrite forallb_forall in Ci;pose proof(Ci _ I)as P;unfold iarg_ok in P;cbn[fst snd]in P;rewrite N in P.
destruct(aev ie [] x)as[[l h]|]eqn:Ae;[|discriminate P];apply andb_true_iff in P as(P1 & P2);apply N.leb_le in P1,P2.
destruct(eval s x)as[v|]eqn:Ev.
- destruct(aev_sound ie [] s Iip(rok_nil s)x l h v Ae Ev)as(w & -> & Bw);exists w;split;[reflexivity|lia].
- exfalso;destruct En as(vs & Av & _);clear -Av N Ev;revert j vs Av N;induction args as[|a0 rest IHa];intros j vs Av N;[destruct j;discriminate N|].
cbn[extra.OPT_MMAP]in Av;destruct j as[|j];cbn in N;[injection N as ->;rewrite Ev in Av;discriminate Av|].
destruct(eval s a0);[|discriminate Av];destruct(extra.OPT_MMAP(eval s)rest)as[vs'|]eqn:R in Av;[|discriminate Av];exact(IHa j vs' R N). }
pose proof(path_code _ _ C _ _(act_reached isW rb start _ _ _ _ A))as Cs.
destruct(sep_entry_okA H s f args bd ls rt al Ial Hd Cs En(Fall f Si)Bds Iarg)as(Ab & Ob & Sb & Ib).
refine(sep_chkA_sound H bd(set_locals ls(dec_clock s))(Cs:code(set_locals ls(dec_clock s))=guest_table)Hd HS _ _ _ _ [] _ q u Ab Ob(okIx_nil _)Ib Sb R).
+ intros y sh args0 tl s0 Ry;exact(HAall y sh args0 tl s0(act_reached isW rb start _ _ _ _(act1 isW rb start _ _ _ _ _ _ _ _ _ _ _ A Here Wf En Ry))).
+ intros p0 s0 Ry;exact(HGall p0 s0(act_reached isW rb start _ _ _ _(act1 isW rb start _ _ _ _ _ _ _ _ _ _ _ A Here Wf En Ry))).
Qed.
Theorem sep_actA_store b0 e0 de dv(s:state 64 F) dst v:act isW rb start b0 e0(panLang.Store de dv)s ->ev_offset de=None ->
eval s de=Some(ValWord dst) ->eval s dv=Some v ->apart_span cell H dst (8*LENGTH(flatten v)).
Proof.
intros A K D V;destruct(sep_actA_sound _ _ _ _ A)as(se & env & ix & ie & Ap & Op & Oip & Iip & Sp).
exact(sep_storeA_site H se env ix ie de dv s dst v Hd Ap K Op Oip Iip(HGall _ _(act_reached isW rb start _ _ _ _ A))Sp D V).
Qed.
Theorem sep_actA_byte b0 e0 de dv(s:state 64 F) dst:act isW rb start b0 e0(StoreByte de dv)s ->eval s de=Some(ValWord dst) ->apart_span cell H dst 1.
Proof.
intros A D;destruct(sep_actA_sound _ _ _ _ A)as(se & env & ix & ie & Ap & Op & Oip & Iip & Sp).
exact(sep_byteA_site H se env ix ie de dv s dst Hd Ap Op Oip Iip(HGall _ _(act_reached isW rb start _ _ _ _ A))D).
Qed.
(* Summarized calls: the requirements of wreq on the constant-substituted arguments, which evaluate as the originals. *)
Theorem sep_actA_wcall b0 e0 q(s:state 64 F) f args:act isW rb start b0 e0 q s ->calls_here q f args ->isW f=true ->
exists ie rs,iok ie s /\wreq f(map(csub ie)args)=Some rs /\(forall x n a,In(x,n)rs ->eval s x=Some(ValWord a) ->apart_span cell H a n) /\
forall e v,eval s e=Some v ->eval s(csub ie e)=Some v.
Proof.
intros A Here Wf;destruct(sep_actA_sound _ _ _ _ A)as(se & env & ix & ie & Ap & Op & Oip & Iip & Sp).
destruct(sep_wcallA_site H env ix ie f args s Hd(cokA_of isW wreq alts inS stat se env ix ie q f args Ap Here)Wf Op Oip Iip(HGall _ _(act_reached isW rb start _ _ _ _ A)))as(rs & Rq & Bd).
exists ie,rs;split;[exact Iip|split;[exact Rq|split;[exact Bd|]]].
intros e v E;exact(csub_eval ie s e v Iip E).
Qed.
End GlobalA.
End SepA.
End Qz1c97.

Module Qz1c98.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz3 Qz5 Qz1 Qz2c8 Qz2b5 Qz17b Qz2c Qz899 Qz8b0 Qz378 Qz101d Qzde Qz4a Qzd4 Qz8b1 Qz8b5 Qz1bd Qz1da Qz1a9 Qz1b3 Qz81 Qz54.
Open Scope N_scope.
Import Parameters.
Import Qzd65 Qzd66 Qzddd Qz18 ProtectedGlobal Qz159 Qze3.
Import Qzdde Qz3c8.
Import Qze66 Qz4c0 Qz4b7 Qzd4 Qz4a.
Import Qze67 Qze6a Qze68 Qz479 Qz31e Qze50 Qzdf7 Qz2ac Qze1.
Import Qze6b Qz2ee Qz2c2 Qz1a9 Qze65 Qz10 Qzc Qz477.
Import Qze72 Qze6f.
Import Qzfc7 Qz4c4 Qz4c6 Qze73 Qz8b6 Qz2c8 Qz2b5 Qze71 Qze6c Qzf24 Qz60f Qzfd3 RunInvCont Qzfcc Qzfaf Qzf98 Qzfa1.
Import SiteEm Qzfd4 Qzfd1 Qz459 Qz458 Qz45c Qze82 Qz318 Qze78 Qzfd6 PlacedSites Qze8f HandlerFam3 Qze8e Qzfd7 Qz17c Qzfc8 CoreSites2 Qzfa3 Qzfc3 Qze7a Qze7e Qze7d Qz1a8 Qzfc9 Qzfca Qze89 Qz473 Qz4f Qz63 Qz67 Qz2ef Qz4f9 Qz1010 Qzfb5 Qzfb4 Qzea Qzfab Qz8c Qz18e Qz190 Qz120 Qz4f5 Qzfbd Qzfbe Qzfbb Qzfbc Qz173 Qz55 Qzf9f Qzdd Qzdb Qzf9e Qzfa9 Qz149 Qz3d2 Qze77 Qz68 Qz1011 Qz1018 Qz1019 Qz101a Qz101c Qz418 Qz416 Qz414 Qz7 Qz378 Qz101d Qzfbf Qz1017 Qz17d Qz9d Qz100e Qz100f Qzfd5 Qzfcf CoreSites3 Qz4d Qz1c6 Qz100d Qz17b Qz101e Qz17a Qz97d Qz101f Qz1020 Qz1021 Qzc14 Qze79 Qz1022 Qz1024 Qz1211.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import Qze7d Qze83.
Import Qze7a Qz1bbf Qz123d Qzbcd Qz623.
Import Qz1bc0 Qz1bc1 Qz122d Qz1960 Qz1220 Qz120d Qz18 Qz1210 Qz1239 Qz123b Qz1024 Qz1adb Qz1203 Qzfc0 Qz318 Qz1211 Qz1212.
Import Qz1961 Qz1221 Qz1bc6 Qz1c8a Qz1c90.
Open Scope N_scope.
(* pre_alt_bn128_add and pre_alt_bn128_mul (batch 5) in the marked-cell layer: the batch-5 checker instance passes with
   the installed statics statT alone for these roots, buffer_read and u256_to_be32 are closed by their write summaries,
   and every other summarized helper (bn254_init, fq12_inv, keccak256, sha256, ...) is unreachable (reflected exclusion). *)
Definition handled5(f:funname):bool:=mid_helper f ||bool_decide(f=strlit "buffer_read") ||bool_decide(f=strlit "u256_to_be32").
Definition hard5_call(p:prog 64):bool:=match p with
| panLang.Call _ f _|DecCall _ _ f _ _=>isWB f && negb(handled5 f) |_=>false end.
Definition hc_table5:=filter(fun it=>negb(handled5(fst it)))hc_table.
Fixpoint hc_grow5(n:nat)(bad:list funname):=match n with O=>bad
|S n=>hc_grow5 n(bad++map fst(filter(fun it=>negb(hc_memb(fst it)bad) &&existsb(fun g=>hc_memb g bad)(snd it))hc_table5)) end.
Definition hard5_reachers:=Eval vm_compute in hc_grow5 40(filter(fun f=>isWB f && negb(handled5 f))(map fst(functions guestAst))).
Definition hard5_allowed f:=negb(hc_memb f hard5_reachers).
Definition closed5m:=map strlit["pre_alt_bn128_add";"pre_alt_bn128_mul"].
Local Example b5m_ok:forallb(fun r=>chkA isWB wreqB nalts(fun g=>memb g nSB)statT [] [] [] [] (bodyof r))closed5m=true /\
forallb(fcheckA isWB wreqB nalts(fun g=>memb g nSB)statT)nSB=true /\
forallb(fun r=>root_keeps(bodyof r) && portable_precompile r && excludes_site hard5_call hard5_allowed(bodyof r))closed5m=true /\
forallb(excluded_entry hard5_call hard5_allowed)(functions guestAst)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma wreqB_handled f a:handled5 f=true ->easy_helper f=false ->wreqB f a=wreq1 f a.
Proof.
intros Hf Ez;unfold handled5,mid_helper in Hf;rewrite Ez in Hf;cbn[orb]in Hf.
repeat rewrite orb_true_iff in Hf;repeat destruct Hf as[Hf|Hf];apply bool_decide_spec in Hf;subst f;reflexivity.
Qed.
Lemma mmap_same {F}(s:state 64 F) g args vs:(forall e v,eval s e=Some v ->eval s(g e)=Some v) ->
extra.OPT_MMAP(eval s)args=Some vs ->extra.OPT_MMAP(eval s)(map g args)=Some vs.
Proof.
intros Same;revert vs;induction args as[|a r IH];intros vs E;[exact E|].
cbn[map extra.OPT_MMAP]in E|-*.
destruct(eval s a)as[va|]eqn:Ea;[|discriminate E];destruct(extra.OPT_MMAP(eval s)r)as[vr|]eqn:Er;[|discriminate E].
rewrite(Same a va Ea),(IH vr eq_refl);exact E.
Qed.
Lemma entry_same {F}(s:state 64 F) g f args bd ls rt:(forall e v,eval s e=Some v ->eval s(g e)=Some v) ->
Qz81.entry_call s f args bd ls rt ->Qz81.entry_call s f(map g args)bd ls rt.
Proof. intros Same(vs & Av & L & Ck);exists vs;split;[exact(mmap_same s g args vs Same Av)|split;[exact L|exact Ck]]. Qed.
Local Opaque guest_table guestAst evaluate dispatcher.
End Qz1c98.

Module Qz1c99.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz3 Qz5 Qz1 Qz2c8 Qz2b5 Qz17b Qz2c Qz899 Qz8b0 Qz378 Qz101d Qzde Qz4a Qzd4 Qz8b1 Qz8b5 Qz1bd Qz1da Qz1a9 Qz1b3 Qz81 Qz54.
Open Scope N_scope.
Import Parameters.
Import Qzd65 Qzd66 Qzddd Qz18 ProtectedGlobal Qz159 Qze3.
Import Qzdde Qz3c8.
Import Qze66 Qz4c0 Qz4b7 Qzd4 Qz4a.
Import Qze67 Qze6a Qze68 Qz479 Qz31e Qze50 Qzdf7 Qz2ac Qze1.
Import Qze6b Qz2ee Qz2c2 Qz1a9 Qze65 Qz10 Qzc Qz477.
Import Qze72 Qze6f.
Import Qzfc7 Qz4c4 Qz4c6 Qze73 Qz8b6 Qz2c8 Qz2b5 Qze71 Qze6c Qzf24 Qz60f Qzfd3 RunInvCont Qzfcc Qzfaf Qzf98 Qzfa1.
Import SiteEm Qzfd4 Qzfd1 Qz459 Qz458 Qz45c Qze82 Qz318 Qze78 Qzfd6 PlacedSites Qze8f HandlerFam3 Qze8e Qzfd7 Qz17c Qzfc8 CoreSites2 Qzfa3 Qzfc3 Qze7a Qze7e Qze7d Qz1a8 Qzfc9 Qzfca Qze89 Qz473 Qz4f Qz63 Qz67 Qz2ef Qz4f9 Qz1010 Qzfb5 Qzfb4 Qzea Qzfab Qz8c Qz18e Qz190 Qz120 Qz4f5 Qzfbd Qzfbe Qzfbb Qzfbc Qz173 Qz55 Qzf9f Qzdd Qzdb Qzf9e Qzfa9 Qz149 Qz3d2 Qze77 Qz68 Qz1011 Qz1018 Qz1019 Qz101a Qz101c Qz418 Qz416 Qz414 Qz7 Qz378 Qz101d Qzfbf Qz1017 Qz17d Qz9d Qz100e Qz100f Qzfd5 Qzfcf CoreSites3 Qz4d Qz1c6 Qz100d Qz17b Qz101e Qz17a Qz97d Qz101f Qz1020 Qz1021 Qzc14 Qze79 Qz1022 Qz1024 Qz1211.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import Qze7d Qze83.
Import Qze7a Qz1bbf Qz123d Qzbcd Qz623.
Import Qz1bc0 Qz1bc1 Qz122d Qz1960 Qz1220 Qz120d Qz18 Qz1210 Qz1239 Qz123b Qz1024 Qz1adb Qz1203 Qzfc0 Qz318 Qz1211 Qz1212.
Open Scope N_scope.
Import Qz1c88 Qz1c89 Qz102a Qz1c82.
Import Qz100c Qz1c8a.
Import Qz1c8b Qze8d.
Import Qz1c91 Qz1c90 Qz1c7a Qz1bc7 Qz101e Qz1c92 Qz1c8c Qz1c8d Qz1232 Qz1233 Qz1c7b Qzaf9 Qzafb Qzafc Qz44f Qz1c7d.
Import Qz1218 Qz1bc6.
Import asm.
Theorem buffer_read_body_apart {F}(en:state 64 F)(o sz c:word 64):code en=guest_table ->
FLOOKUP(locals en)(strlit "out")=Some(ValWord o) ->FLOOKUP(locals en)(strlit "size")=Some(ValWord sz) ->
w2n sz+32<dimword 64 ->apart_span c scratchStart o (w2n sz) ->table_writes_separate(function_body guestFn_buffer_read)en c.
Proof.
intros Ce Lo Ls Fit (Room & Gap);rewrite brB_eq.
pose proof ProofBatch0082.Qz1bc0.scratch_room2 as Cl.
apply(act_writes_separate brW brB en c).
- intros b0 e0 de dv s dst v A;exfalso;pose proof(lreach_sub _ _ _ _(br_act en _ _ _ _ A))as I;
cbv[brB brI1 brI2 brA1 brMc brMz Qz1218.subs app]in I;repeat(destruct I as[I|I];[discriminate I|]);destruct I.
- intros b0 e0 de dv s dst A;exfalso;pose proof(lreach_sub _ _ _ _(br_act en _ _ _ _ A))as I;
cbv[brB brI1 brI2 brA1 brMc brMz Qz1218.subs app]in I;repeat(destruct I as[I|I];[discriminate I|]);destruct I.
- intros b0 e0 p s f args bd ls rt A Here Wf En.
pose proof(br_act en _ _ _ _ A)as R.
pose proof(path_code _ _ Ce _ _(act_reached _ _ _ _ _ _ _ A))as Cs.
pose proof(br_keep(strlit "out")en p s ltac:(vm_compute;reflexivity)R)as Los;rewrite Lo in Los.
pose proof(br_keep(strlit "size")en p s ltac:(vm_compute;reflexivity)R)as Lss;rewrite Ls in Lss.
pose proof(lreach_sub _ _ _ _ R)as I.
assert(Nd:br_needs p=true)by(destruct p;cbn[calls_here]in Here;try contradiction;reflexivity).
destruct(br_inv en sz p s Ls R Nd)as(av & La & Lav).
cbv[brB brI1 brI2 brA1 brMc brMz Qz1218.subs app]in I.
repeat(destruct I as[<-|I];[cbn[calls_here]in Here;try contradiction|]);[| |destruct I];destruct Here as[<- <-].
+ destruct(ProofBatch0082.Qz1bc0.helper_decls)as(_ & _ & Dc).
destruct(checked_scalar_call_argument s _ _ bd ls rt _ _ _ 0%nat(strlit "dst")(Var Local(strlit "out"))Cs En Dc eq_refl eq_refl)as(base & -> & Eb & Hb).
cbn[eval]in Eb;rewrite Los in Eb;injection Eb as <-.
destruct(checked_scalar_call_argument s _ _ _ ls rt _ _ _ 2%nat(strlit "n")(Var Local(strlit "avail"))Cs En Dc eq_refl eq_refl)as(len & _ & El & Hl).
cbn[eval]in El;rewrite La in El;injection El as <-.
refine(memcpy_separate_range _ o(w2n av)c Hb _ _ _ _);[rewrite n2w_w2n;exact Hl|lia|lia|lia].
+ destruct(ProofBatch0082.Qz1bc0.helper_decls)as(_ & Dz & _).
assert(Ea:eval s(Op asm.Add[Var Local(strlit "out");Var Local(strlit "avail")])=Some(ValWord(o+av)%w)).
{ cbn[eval extra.OPT_MMAP];rewrite Los,La;cbn;rewrite ?(proj1 WORD_ADD_0);reflexivity. }
assert(Es:eval s(Op asm.Sub[Var Local(strlit "size");Var Local(strlit "avail")])=Some(ValWord(sz-av)%w)).
{ cbn[eval extra.OPT_MMAP];rewrite Lss,La;cbn;reflexivity. }
destruct(checked_scalar_call_argument s _ _ bd ls rt _ _ _ 0%nat(strlit "dst")_ Cs En Dz eq_refl eq_refl)as(base & -> & Eb & Hb).
rewrite Ea in Eb;injection Eb as <-.
destruct(checked_scalar_call_argument s _ _ _ ls rt _ _ _ 1%nat(strlit "n")_ Cs En Dz eq_refl eq_refl)as(len & _ & El & Hl).
rewrite Es in El;injection El as <-.
assert(Sub:w2n(sz-av)%w=w2n sz-w2n av)by(rewrite word_sub_w2n;[reflexivity|apply WORD_LS;exact Lav]).
assert(Add:w2n(o+av)%w=w2n o+w2n av)by(apply wadd;lia).
refine(memzero_separate_range _(o+av)%w(w2n(sz-av)%w)c Hb _ _ _ _);[rewrite n2w_w2n;exact Hl|rewrite Sub;lia|rewrite Sub,Add;lia|rewrite Sub,Add;lia].
Qed.
(* At a call site: the out argument (index 4) and the size argument (index 3) bound the written span. *)
Theorem buffer_read_apart {F}(s:state 64 F) args bd ls rt c:code s=guest_table ->Qz81.entry_call s(strlit "buffer_read")args bd ls rt ->
forall n d o sz,nth_error args 3=Some n ->nth_error args 4=Some d ->eval s n=Some(ValWord sz) ->eval s d=Some(ValWord o) ->
apart_span c scratchStart o (w2n sz) ->table_writes_separate bd(set_locals ls(dec_clock s))c.
Proof.
intros C En n d o sz Nn Nd En' Ed Room.
destruct(checked_scalar_call_argument s _ args bd ls rt _ _ _ 4%nat(strlit "out")d C En br_decl eq_refl Nd)as(p & -> & Ep & Hp).
rewrite Ed in Ep;injection Ep as <-.
destruct(checked_scalar_call_argument s _ args _ ls rt _ _ _ 3%nat(strlit "size")n C En br_decl eq_refl Nn)as(q & _ & Eq & Hq).
rewrite En' in Eq;injection Eq as <-.
pose proof ProofBatch0082.Qz1bc0.scratch_room2 as R2.
exact(buffer_read_body_apart(set_locals ls(dec_clock s))o sz c(C:code(set_locals ls(dec_clock s))=guest_table)Hp Hq ltac:(destruct Room;lia) Room).
Qed.
Lemma buffer_read_wcall_apart {F}(s:state 64 F) args bd ls rt rs c:code s=guest_table ->Qz81.entry_call s(strlit "buffer_read")args bd ls rt ->
wreq1(strlit "buffer_read")args=Some rs ->(forall x n a,In(x,n)rs ->eval s x=Some(ValWord a) ->apart_span c scratchStart a n) ->
table_writes_separate bd(set_locals ls(dec_clock s))c.
Proof.
intros C En W Rg;destruct(wreq_buffer_read args rs W)as(b & l & st & n & d & w & -> & Cv & ->).
destruct(checked_scalar_call_argument s _ _ bd ls rt _ _ _ 4%nat(strlit "out")d C En br_decl eq_refl eq_refl)as(o & _ & Eo & _).
exact(buffer_read_apart s _ bd ls rt c C En n d o w eq_refl eq_refl(cval_sound s n w Cv)Eo(Rg d(w2n w)o(or_introl eq_refl)Eo)).
Qed.
End Qz1c99.

Module Qz1c9a.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz3 Qz5 Qz1 Qz2c8 Qz2b5 Qz17b Qz2c Qz899 Qz8b0 Qz378 Qz101d Qzde Qz4a Qzd4 Qz8b1 Qz8b5 Qz1bd Qz1da Qz1a9 Qz1b3 Qz81 Qz54.
Open Scope N_scope.
Import Parameters.
Import Qzd65 Qzd66 Qzddd Qz18 ProtectedGlobal Qz159 Qze3.
Import Qzdde Qz3c8.
Import Qze66 Qz4c0 Qz4b7 Qzd4 Qz4a.
Import Qze67 Qze6a Qze68 Qz479 Qz31e Qze50 Qzdf7 Qz2ac Qze1.
Import Qze6b Qz2ee Qz2c2 Qz1a9 Qze65 Qz10 Qzc Qz477.
Import Qze72 Qze6f.
Import Qzfc7 Qz4c4 Qz4c6 Qze73 Qz8b6 Qz2c8 Qz2b5 Qze71 Qze6c Qzf24 Qz60f Qzfd3 RunInvCont Qzfcc Qzfaf Qzf98 Qzfa1.
Import SiteEm Qzfd4 Qzfd1 Qz459 Qz458 Qz45c Qze82 Qz318 Qze78 Qzfd6 PlacedSites Qze8f HandlerFam3 Qze8e Qzfd7 Qz17c Qzfc8 CoreSites2 Qzfa3 Qzfc3 Qze7a Qze7e Qze7d Qz1a8 Qzfc9 Qzfca Qze89 Qz473 Qz4f Qz63 Qz67 Qz2ef Qz4f9 Qz1010 Qzfb5 Qzfb4 Qzea Qzfab Qz8c Qz18e Qz190 Qz120 Qz4f5 Qzfbd Qzfbe Qzfbb Qzfbc Qz173 Qz55 Qzf9f Qzdd Qzdb Qzf9e Qzfa9 Qz149 Qz3d2 Qze77 Qz68 Qz1011 Qz1018 Qz1019 Qz101a Qz101c Qz418 Qz416 Qz414 Qz7 Qz378 Qz101d Qzfbf Qz1017 Qz17d Qz9d Qz100e Qz100f Qzfd5 Qzfcf CoreSites3 Qz4d Qz1c6 Qz100d Qz17b Qz101e Qz17a Qz97d Qz101f Qz1020 Qz1021 Qzc14 Qze79 Qz1022 Qz1024 Qz1211.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import Qze7d Qze83.
Import Qze7a Qz1bbf Qz123d Qzbcd Qz623.
Import Qz1bc0 Qz1bc1 Qz122d Qz1960 Qz1220 Qz120d Qz18 Qz1210 Qz1239 Qz123b Qz1024 Qz1adb Qz1203 Qzfc0 Qz318 Qz1211 Qz1212.
Open Scope N_scope.
Import Qz1c88 Qz1c89 Qz102a Qz1c82.
Import Qz100c Qz1c8a.
Import Qz1c8b Qze8d.
Import Qz1c91 Qz1c90 Qz1c7a Qz1bc7 Qz101e Qz1c92 Qz1c8c Qz1c8d Qz1232 Qz1233 Qz1c7b Qzaf9 Qzafb Qzafc Qz44f Qz1c7d.
Import Qz1221 Qz1c97 Qz1c98 Qz1c99.
Definition serial_names:=List.map strlit ["st_be64";"st_be32";"bswap64"].
Definition serial_in f:=memb f serial_names.
Definition serial_alts f:=[(sbspec f,[]:list(nat*(N*N)))].
Definition serial_check f x n:=chkA sbW sbreq serial_alts serial_in [] [] [(strlit x,n)] [] [] (bodyof(strlit f)) &&
excludes_site sb_mark serial_in (bodyof(strlit f)).
Example serial_ok:
forallb(fcheckA sbW sbreq serial_alts serial_in [])serial_names=true /\
forallb(excluded_entry sb_mark serial_in)(functions guestAst)=true /\
serial_check "st_be64" "p" 8=true /\serial_check "st_be32" "p" 4=true /\
serial_check "u256_to_be32" "out" 32=true.
Proof. vm_compute;repeat split;reflexivity. Qed.

Lemma serial_body {F}(en:state 64 F) (rb:prog 64) x n p c:code en=guest_table ->
chkA sbW sbreq serial_alts serial_in [] [] [(strlit x,n)] [] [] rb=true ->
excludes_site sb_mark serial_in rb=true ->has_word en(strlit x)p ->apart_span c scratchStart p n ->
table_writes_separate rb en c.
Proof.
intros Ce Root X Hp Room.
pose proof(proj1 serial_ok)as Fl;pose proof(proj1(proj2 serial_ok))as Cl.
pose proof ProofBatch0082.Qz1bc0.scratch_room2 as Hd0;assert(Hd:scratchStart<dimword 64)by lia.
assert(HA:forall y sh args tl(u:state 64 F),reached rb en(DecCall y sh(strlit "alloc")args tl)u ->
exists hp,FLOOKUP(globals u)(strlit "heap_ptr")=Some(ValWord hp) /\w2n c+8<=w2n hp<=scratchStart).
{ intros y sh args tl u R;exfalso;pose proof(excluded_reach sb_mark serial_in Cl _ _ _ _ Ce X R)as M;
cbn[sb_mark]in M;rewrite(proj2(bool_decide_spec _)eq_refl)in M;discriminate M. }
assert(HG:forall q(u:state 64 F),reached rb en q u ->sepG c scratchStart [] u)by(intros q u _ g k v[]).
assert(Ro:sepH c scratchStart [(strlit x,n)] en).
{ intros y k v[Eq|[]] L;injection Eq as <- <-;unfold has_word in Hp;rewrite Hp in L;injection L as <-;exact Room. }
assert(Fall:forall g,serial_in g=true ->fcheckA sbW sbreq serial_alts serial_in [] g=true).
{ intros g I;rewrite forallb_forall in Fl;exact(Fl g(memb_in _ _ I)). }
apply(act_writes_separate sbW rb en c).
- intros b e de dv s dst v A D V.
destruct(ev_offset de)as[k|]eqn:K.
+ exfalso;pose proof(excluded_reach sb_mark serial_in Cl _ _ _ _ Ce X(act_reached _ _ _ _ _ _ _ A))as M;cbn[sb_mark]in M;rewrite K in M;discriminate M.
+ destruct(sep_actA_store c sbW sbreq serial_alts serial_in [] scratchStart _ en [] [(strlit x,n)] Ce Hd(N.le_refl _)HA Root HG Ro(sok0 en)Fall b e de dv s dst v A K D V)as(Fit & [Under|Over]);[apply misses_below;exact Under|apply misses_above;lia].
- intros b e de dv s dst A D E.
destruct(sep_actA_byte c sbW sbreq serial_alts serial_in [] scratchStart _ en [] [(strlit x,n)] Ce Hd(N.le_refl _)HA Root HG Ro(sok0 en)Fall b e de dv s dst A D)as(_ & [Under|Over]);[subst c;pose proof(byte_align_le dst);lia|exact(byte_above c dst Over E)].
- intros b e q s g args bd ls rt _ _ W;discriminate W.
Qed.
End Qz1c9a.

Module Qz1c9b.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz3 Qz5 Qz1 Qz2c8 Qz2b5 Qz17b Qz2c Qz899 Qz8b0 Qz378 Qz101d Qzde Qz4a Qzd4 Qz8b1 Qz8b5 Qz1bd Qz1da Qz1a9 Qz1b3 Qz81 Qz54.
Open Scope N_scope.
Import Parameters.
Import Qzd65 Qzd66 Qzddd Qz18 ProtectedGlobal Qz159 Qze3.
Import Qzdde Qz3c8.
Import Qze66 Qz4c0 Qz4b7 Qzd4 Qz4a.
Import Qze67 Qze6a Qze68 Qz479 Qz31e Qze50 Qzdf7 Qz2ac Qze1.
Import Qze6b Qz2ee Qz2c2 Qz1a9 Qze65 Qz10 Qzc Qz477.
Import Qze72 Qze6f.
Import Qzfc7 Qz4c4 Qz4c6 Qze73 Qz8b6 Qz2c8 Qz2b5 Qze71 Qze6c Qzf24 Qz60f Qzfd3 RunInvCont Qzfcc Qzfaf Qzf98 Qzfa1.
Import SiteEm Qzfd4 Qzfd1 Qz459 Qz458 Qz45c Qze82 Qz318 Qze78 Qzfd6 PlacedSites Qze8f HandlerFam3 Qze8e Qzfd7 Qz17c Qzfc8 CoreSites2 Qzfa3 Qzfc3 Qze7a Qze7e Qze7d Qz1a8 Qzfc9 Qzfca Qze89 Qz473 Qz4f Qz63 Qz67 Qz2ef Qz4f9 Qz1010 Qzfb5 Qzfb4 Qzea Qzfab Qz8c Qz18e Qz190 Qz120 Qz4f5 Qzfbd Qzfbe Qzfbb Qzfbc Qz173 Qz55 Qzf9f Qzdd Qzdb Qzf9e Qzfa9 Qz149 Qz3d2 Qze77 Qz68 Qz1011 Qz1018 Qz1019 Qz101a Qz101c Qz418 Qz416 Qz414 Qz7 Qz378 Qz101d Qzfbf Qz1017 Qz17d Qz9d Qz100e Qz100f Qzfd5 Qzfcf CoreSites3 Qz4d Qz1c6 Qz100d Qz17b Qz101e Qz17a Qz97d Qz101f Qz1020 Qz1021 Qzc14 Qze79 Qz1022 Qz1024 Qz1211.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import Qze7d Qze83.
Import Qze7a Qz1bbf Qz123d Qzbcd Qz623.
Import Qz1bc0 Qz1bc1 Qz122d Qz1960 Qz1220 Qz120d Qz18 Qz1210 Qz1239 Qz123b Qz1024 Qz1adb Qz1203 Qzfc0 Qz318 Qz1211 Qz1212.
Open Scope N_scope.
Import Qz1c88 Qz1c89 Qz102a Qz1c82.
Import Qz100c Qz1c8a.
Import Qz1c8b Qze8d.
Import Qz1c91 Qz1c90 Qz1c7a Qz1bc7 Qz101e Qz1c92 Qz1c8c Qz1c8d Qz1232 Qz1233 Qz1c7b Qzaf9 Qzafb Qzafc Qz44f Qz1c7d.
Import Qz1221 Qz1c97 Qz1c98 Qz1c99 Qz1c9a Qz1c96 Qz1961.
Lemma bn_req_handled f a:handled5 f=true ->easy_helper f=false ->wreq3 f a=wreq1 f a.
Proof.
intros Hf Ez;unfold handled5,mid_helper in Hf;rewrite Ez in Hf;cbn[orb]in Hf.
repeat rewrite orb_true_iff in Hf;repeat destruct Hf as[Hf|Hf];apply bool_decide_spec in Hf;subst f;reflexivity.
Qed.
Theorem bn_addmul_apart {F}(caller:state 64 F) r args ls rt ev c:
In r bn_roots ->code caller=guest_table ->
Qz81.entry_call caller r args (bodyof r) ls rt ->
FLOOKUP(globals caller)(strlit "ev")=Some(ValWord ev) ->
frame_record ev ->w2n c<w2n ev ->
let en:=set_locals ls(dec_clock caller)in
(forall y sh args' tl(s:state 64 F),reached(bodyof r)en(DecCall y sh(strlit "alloc")args' tl)s ->
exists hp,FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) /\w2n c+8<=w2n hp<=scratchStart) ->
table_writes_separate(bodyof r)en c.
Proof.
intros Ir C Entry Ev Fr Below en HAall.
destruct Qz1c98.b5m_ok as(_ & _ & Rk & Cl).
pose proof(proj1(forallb_forall _ _)(proj1 bn_check) r Ir)as Root;cbv beta in Root.
pose proof(proj1(forallb_forall _ _)Rk r Ir)as Kp;cbv beta in Kp.
apply andb_true_iff in Kp as(Kp & X);apply andb_true_iff in Kp as(Keep & Port).
assert(Ce:code en=guest_table)by exact C.
assert(Out:w2n c<w2n ev \/w2n ev+280<=w2n c)by now left.
pose proof ProofBatch0082.Qz1bc0.scratch_room2 as Hd0;assert(Hd:scratchStart<dimword 64)by lia.
assert(HG:forall q(u:state 64 F),reached(bodyof r)en q u ->sepG c scratchStart [] u)by(intros q u _ g k v[]).
assert(Ro:sepH c scratchStart [] en)by(intros x c0 p0 I;destruct I).
assert(Rs:sok [] en)by(intros x sh G;discriminate G).
destruct Qz1c9a.serial_ok as(_ & _ & S64 & S32 & U256).
apply(act_writes_separate isW3(bodyof r)en c).
- intros b0 e0 de dv s dst v A D V.
destruct(ev_offset de)as[k|]eqn:K.
+ exact(portable_precompile_ev_store caller s r args(bodyof r)ls rt de dv k dst v ev c C Port Entry Ev
(act_reached _ _ _ _ _ _ _ A)Fr Out K D V).
+ pose proof(sep_actA_store c isW3 wreq3 bn_contract bn_in [] scratchStart(bodyof r)en [] [] Ce Hd(N.le_refl _)HAall Root
HG Ro Rs bn_fall b0 e0 de dv s dst v A K D V)as Le.
destruct Le as(Fit & [Under|Over]);[apply misses_below;exact Under|apply misses_above;lia].
- intros b0 e0 de dv s dst A D E.
pose proof(sep_actA_byte c isW3 wreq3 bn_contract bn_in [] scratchStart(bodyof r)en [] [] Ce Hd(N.le_refl _)HAall Root
HG Ro Rs bn_fall b0 e0 de dv s dst A D)as Le.
destruct Le as(_ & [Under|Over]);[subst c;pose proof(byte_align_le dst);lia|exact(byte_above c dst Over E)].
- intros b0 e0 p s f args' bd ls' rt' A Here Wf En.
pose proof(path_code _ _ Ce _ _(act_reached _ _ _ _ _ _ _ A))as Cs.
destruct(sep_actA_wcall c isW3 wreq3 bn_contract bn_in [] scratchStart(bodyof r)en [] [] Ce Hd(N.le_refl _)HAall Root
HG Ro Rs bn_fall b0 e0 p s f args' A Here Wf)as(ie & rs & Ii & Wq & Rg & Same).
pose proof(entry_same s(csub ie)f args' bd ls' rt' Same En)as En2.
destruct(easy_helper f)eqn:Ez.
+ apply orb_true_iff in Ez as[Cg|Hh].
* apply bool_decide_spec in Cg;subst f.
pose proof(portable_precompile_keeps_active caller r args(bodyof r)ls rt ev C Port Entry Ev _ _(act_reached _ _ _ _ _ _ _ A))as Evs.
exact(charge_gas_writes s args' bd ls' rt' ev c Cs Evs En Fr Out).
* exact(heap_helper_stores s f args' bd ls' rt' Cs Hh En c).
+ destruct(handled5 f)eqn:Hf.
2:{ exfalso;pose proof(excluded_reach hard5_call hard5_allowed Cl _ _ _ _ Ce X(act_reached _ _ _ _ _ _ _ A))as M.
destruct p;cbn[calls_here]in Here;try contradiction;destruct Here as[-> ->];cbn[hard5_call]in M;unfold isWB in M;rewrite Wf,Hf in M;discriminate M. }
rewrite(bn_req_handled f _ Hf Ez)in Wq.
set(a2:=map(csub ie)args')in *;clearbody a2.
pose proof Hf as Hf';unfold handled5,mid_helper in Hf';rewrite Ez in Hf';cbn[orb]in Hf'.
repeat rewrite orb_true_iff in Hf';destruct Hf' as[[[[[Bz|Bc]|Bs]|Bs]|Bb]|Bu].
{ apply bool_decide_spec in Bz;subst f;exact(zero_separated s a2 bd ls' rt' rs c Cs En2 Wq Rg). }
{ apply bool_decide_spec in Bc;subst f;exact(copy_separated s a2 bd ls' rt' rs c Cs En2 Wq Rg). }
{ apply bool_decide_spec in Bs;subst f.
destruct(wreq_st_be64 a2 rs Wq)as(d & v & -> & ->).
destruct(checked_scalar_call_argument s _ [d;v] bd ls' rt' _ _ _ 0%nat(strlit "p")d Cs En2(proj1 ProofBatch0082.Qz1bc0.helper_decls)eq_refl eq_refl)as(w & -> & Ew & Hw).
unfold serial_check in S64;apply andb_true_iff in S64 as(Rt & Xs).
exact(serial_body (set_locals ls'(dec_clock s)) (bodyof(strlit "st_be64")) "p" 8 w c Cs Rt Xs Hw (Rg d 8 w(or_introl eq_refl)Ew)). }
{ apply bool_decide_spec in Bs;subst f.
destruct(wreq_st_be32 a2 rs Wq)as(d & v & -> & ->).
destruct(checked_scalar_call_argument s _ [d;v] bd ls' rt' _ _ _ 0%nat(strlit "p")d Cs En2 ProofBatch0082.Qz1bc0.sb32_decl eq_refl eq_refl)as(w & -> & Ew & Hw).
unfold serial_check in S32;apply andb_true_iff in S32 as(Rt & Xs).
exact(serial_body (set_locals ls'(dec_clock s)) (bodyof(strlit "st_be32")) "p" 4 w c Cs Rt Xs Hw (Rg d 4 w(or_introl eq_refl)Ew)). }
{ apply bool_decide_spec in Bb;subst f;exact(buffer_read_wcall_apart s a2 bd ls' rt' rs c Cs En2 Wq Rg). }
apply bool_decide_spec in Bu;subst f.
destruct(wreq_u256 a2 rs Wq)as(a0 & d & -> & ->).
destruct(checked_scalar_call_argument s _ [a0;d] bd ls' rt' _ _ _ 1%nat(strlit "out")d Cs En2 Qz1c90.u256_decl eq_refl eq_refl)as(w & -> & Ew & Hw).
unfold serial_check in U256;apply andb_true_iff in U256 as(Rt & Xs).
exact(serial_body (set_locals ls'(dec_clock s)) (bodyof(strlit "u256_to_be32")) "out" 32 w c Cs Rt Xs Hw (Rg d 32 w(or_introl eq_refl)Ew)).
Qed.
End Qz1c9b.

Module Qz1c9c.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz3 Qz5 Qz1 Qz2c8 Qz2b5 Qz17b Qz2c Qz899 Qz8b0 Qz378 Qz101d Qzde Qz4a Qzd4 Qz8b1 Qz8b5 Qz1bd Qz1da Qz1a9 Qz1b3 Qz81 Qz54.
Open Scope N_scope.
Import Parameters.
Import Qzd65 Qzd66 Qzddd Qz18 ProtectedGlobal Qz159 Qze3.
Import Qzdde Qz3c8.
Import Qze66 Qz4c0 Qz4b7 Qzd4 Qz4a.
Import Qze67 Qze6a Qze68 Qz479 Qz31e Qze50 Qzdf7 Qz2ac Qze1.
Import Qze6b Qz2ee Qz2c2 Qz1a9 Qze65 Qz10 Qzc Qz477.
Import Qze72 Qze6f.
Import Qzfc7 Qz4c4 Qz4c6 Qze73 Qz8b6 Qz2c8 Qz2b5 Qze71 Qze6c Qzf24 Qz60f Qzfd3 RunInvCont Qzfcc Qzfaf Qzf98 Qzfa1.
Import SiteEm Qzfd4 Qzfd1 Qz459 Qz458 Qz45c Qze82 Qz318 Qze78 Qzfd6 PlacedSites Qze8f HandlerFam3 Qze8e Qzfd7 Qz17c Qzfc8 CoreSites2 Qzfa3 Qzfc3 Qze7a Qze7e Qze7d Qz1a8 Qzfc9 Qzfca Qze89 Qz473 Qz4f Qz63 Qz67 Qz2ef Qz4f9 Qz1010 Qzfb5 Qzfb4 Qzea Qzfab Qz8c Qz18e Qz190 Qz120 Qz4f5 Qzfbd Qzfbe Qzfbb Qzfbc Qz173 Qz55 Qzf9f Qzdd Qzdb Qzf9e Qzfa9 Qz149 Qz3d2 Qze77 Qz68 Qz1011 Qz1018 Qz1019 Qz101a Qz101c Qz418 Qz416 Qz414 Qz7 Qz378 Qz101d Qzfbf Qz1017 Qz17d Qz9d Qz100e Qz100f Qzfd5 Qzfcf CoreSites3 Qz4d Qz1c6 Qz100d Qz17b Qz101e Qz17a Qz97d Qz101f Qz1020 Qz1021 Qzc14 Qze79 Qz1022 Qz1024 Qz1211.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import Qze7d Qze83.
Import Qze7a Qz1bbf Qz123d Qzbcd Qz623.
Import Qz1bc0 Qz1bc1 Qz122d Qz1960 Qz1220 Qz120d Qz18 Qz1210 Qz1239 Qz123b Qz1024 Qz1adb Qz1203 Qzfc0 Qz318 Qz1211 Qz1212.
Open Scope N_scope.
Import Qz1c88 Qz1c89 Qz102a Qz1c82.
Import Qz100c Qz1c8a.
Import Qz1c8b Qze8d.
Import Qz1c91 Qz1c90 Qz1c7a Qz1bc7 Qz101e Qz1c92 Qz1c8c Qz1c8d Qz1232 Qz1233 Qz1c7b Qzaf9 Qzafb Qzafc Qz44f Qz1c7d.
Import Qz122c Qz1218.
Definition p256_root:=strlit "pre_p256verify".
Definition p256_summary f:=isW1 f ||bool_decide(f=strlit "digits_divmod").
Definition p256_req (f:funname)(args:list(exp 64)):option(list(exp 64*N)):=
if bool_decide(f=strlit "digits_divmod") ||easy_helper f then Some []
else if bool_decide(f=strlit "memzero") then wreq1 f args else None.
Definition p256_static:renv:=[(strlit "u256_ws",640)].
Definition p256_names:=Eval vm_compute in filter(fun f=>negb(p256_summary f))(rootS p256_root).
Definition p256_specs:=Eval vm_compute in iter 16 (rootS p256_root) [].
Definition p256_spec:=tlook p256_specs.
Definition p256_in f:=memb f p256_names.
Definition no_limits (_:funname):list(nat*(N*N)):=[].
Example p256_checks:
chkI p256_summary p256_req p256_spec p256_in p256_static no_limits [] [] [] [] (Qz1212.bodyof p256_root)=true /\
forallb(fcheckI p256_summary p256_req p256_spec p256_in p256_static no_limits)p256_names=true.
Proof. vm_compute;split;reflexivity. Qed.
Lemma p256_fall f:p256_in f=true ->fcheckI p256_summary p256_req p256_spec p256_in p256_static no_limits f=true.
Proof. intro M;pose proof(proj2 p256_checks)as A;rewrite forallb_forall in A;exact(A f(memb_in f _ M)). Qed.
End Qz1c9c.

Module Qz1c9d.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz3 Qz5 Qz1 Qz2c8 Qz2b5 Qz17b Qz2c Qz899 Qz8b0 Qz378 Qz101d Qzde Qz4a Qzd4 Qz8b1 Qz8b5 Qz1bd Qz1da Qz1a9 Qz1b3 Qz81 Qz54.
Open Scope N_scope.
Import Parameters.
Import Qzd65 Qzd66 Qzddd Qz18 ProtectedGlobal Qz159 Qze3.
Import Qzdde Qz3c8.
Import Qze66 Qz4c0 Qz4b7 Qzd4 Qz4a.
Import Qze67 Qze6a Qze68 Qz479 Qz31e Qze50 Qzdf7 Qz2ac Qze1.
Import Qze6b Qz2ee Qz2c2 Qz1a9 Qze65 Qz10 Qzc Qz477.
Import Qze72 Qze6f.
Import Qzfc7 Qz4c4 Qz4c6 Qze73 Qz8b6 Qz2c8 Qz2b5 Qze71 Qze6c Qzf24 Qz60f Qzfd3 RunInvCont Qzfcc Qzfaf Qzf98 Qzfa1.
Import SiteEm Qzfd4 Qzfd1 Qz459 Qz458 Qz45c Qze82 Qz318 Qze78 Qzfd6 PlacedSites Qze8f HandlerFam3 Qze8e Qzfd7 Qz17c Qzfc8 CoreSites2 Qzfa3 Qzfc3 Qze7a Qze7e Qze7d Qz1a8 Qzfc9 Qzfca Qze89 Qz473 Qz4f Qz63 Qz67 Qz2ef Qz4f9 Qz1010 Qzfb5 Qzfb4 Qzea Qzfab Qz8c Qz18e Qz190 Qz120 Qz4f5 Qzfbd Qzfbe Qzfbb Qzfbc Qz173 Qz55 Qzf9f Qzdd Qzdb Qzf9e Qzfa9 Qz149 Qz3d2 Qze77 Qz68 Qz1011 Qz1018 Qz1019 Qz101a Qz101c Qz418 Qz416 Qz414 Qz7 Qz378 Qz101d Qzfbf Qz1017 Qz17d Qz9d Qz100e Qz100f Qzfd5 Qzfcf CoreSites3 Qz4d Qz1c6 Qz100d Qz17b Qz101e Qz17a Qz97d Qz101f Qz1020 Qz1021 Qzc14 Qze79 Qz1022 Qz1024 Qz1211.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import Qze7d Qze83.
Import Qze7a Qz1bbf Qz123d Qzbcd Qz623.
Import Qz1bc0 Qz1bc1 Qz122d Qz1960 Qz1220 Qz120d Qz18 Qz1210 Qz1239 Qz123b Qz1024 Qz1adb Qz1203 Qzfc0 Qz318 Qz1211 Qz1212.
Open Scope N_scope.
Import Qz1c88 Qz1c89 Qz102a Qz1c82.
Import Qz100c Qz1c8a.
Import Qz1c8b Qze8d.
Import Qz1c91 Qz1c90 Qz1c7a Qz1bc7 Qz101e Qz1c92 Qz1c8c Qz1c8d Qz1232 Qz1233 Qz1c7b Qzaf9 Qzafb Qzafc Qz44f Qz1c7d.
Import Qzef Qz122c Qz1237 Qz1238 Qz2ab Qz121c Qz11ff.
Local Opaque guest_table guestAst evaluate.
Local Example digit_facts:
sget (Qz1024.params(strlit "digits_divmod")) (strlit "u")=Some One /\
evm_quiet_fn(strlit "digits_divmod")=true.
Proof. vm_compute;split;reflexivity. Qed.

Theorem sig_digits_frame {F} root (start s:state 64 F) args bd ls rt ws c:
In root closed2 ->mapped s ->
Qz81.entry_call s(strlit "digits_divmod")args bd ls rt ->
reached (Qz1212.bodyof root) start bd (set_locals ls(dec_clock s)) ->
code start=guest_table ->
FLOOKUP(globals s)(strlit "u256_ws")=Some(ValWord ws) ->w2n ws+640<=w2n c ->
invocation_cell_post c s bd ls.
Proof.
intros Ir M En At C Ws Fit res last Run Kind.
pose proof(proj1 M)as Cs.
destruct res as[[| | | |ret|tag payload|event]|];cbn[finish_or_error]in Kind;try contradiction.
2:{ subst tag;exfalso;exact(evm_free_sound (bd,set_locals ls(dec_clock s)) Cs
(quiet_callee _ _ _ _ _ _ Cs En (proj2 digit_facts)) _ _ Run payload eq_refl). }
destruct Qz121c.dd_lookup as(ps & Lk).
pose proof(Qz11ff.lookup_body s _ _ _ _ _ _ _ _ Cs En Lk)as Body;rewrite Body in At,Run.
destruct(Qz1238.dd_entry root start _ Ir C At)as(k & Ks & Hm & Nz).
assert(K16:w2n k<=16)by(destruct Ks as[->|[->|[->| ->]]];vm_compute;discriminate).
destruct(Qz1238.entry_sok _ _ _ _ _ _ Cs En _ _ (proj1 digit_facts))as(vu & U & Sh);destruct(shaped_one vu Sh)as(up & ->).
exact(digits_divmod_frame (set_locals ls(dec_clock s)) last ws k up c ret M U Ws Hm K16 Nz
ltac:(pose proof(w2n_lt c);lia) ltac:(lia) Run).
Qed.
End Qz1c9d.

Module Qz1c9e.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz3 Qz5 Qz1 Qz2c8 Qz2b5 Qz17b Qz2c Qz899 Qz8b0 Qz378 Qz101d Qzde Qz4a Qzd4 Qz8b1 Qz8b5 Qz1bd Qz1da Qz1a9 Qz1b3 Qz81 Qz54.
Open Scope N_scope.
Import Parameters.
Import Qzd65 Qzd66 Qzddd Qz18 ProtectedGlobal Qz159 Qze3.
Import Qzdde Qz3c8.
Import Qze66 Qz4c0 Qz4b7 Qzd4 Qz4a.
Import Qze67 Qze6a Qze68 Qz479 Qz31e Qze50 Qzdf7 Qz2ac Qze1.
Import Qze6b Qz2ee Qz2c2 Qz1a9 Qze65 Qz10 Qzc Qz477.
Import Qze72 Qze6f.
Import Qzfc7 Qz4c4 Qz4c6 Qze73 Qz8b6 Qz2c8 Qz2b5 Qze71 Qze6c Qzf24 Qz60f Qzfd3 RunInvCont Qzfcc Qzfaf Qzf98 Qzfa1.
Import SiteEm Qzfd4 Qzfd1 Qz459 Qz458 Qz45c Qze82 Qz318 Qze78 Qzfd6 PlacedSites Qze8f HandlerFam3 Qze8e Qzfd7 Qz17c Qzfc8 CoreSites2 Qzfa3 Qzfc3 Qze7a Qze7e Qze7d Qz1a8 Qzfc9 Qzfca Qze89 Qz473 Qz4f Qz63 Qz67 Qz2ef Qz4f9 Qz1010 Qzfb5 Qzfb4 Qzea Qzfab Qz8c Qz18e Qz190 Qz120 Qz4f5 Qzfbd Qzfbe Qzfbb Qzfbc Qz173 Qz55 Qzf9f Qzdd Qzdb Qzf9e Qzfa9 Qz149 Qz3d2 Qze77 Qz68 Qz1011 Qz1018 Qz1019 Qz101a Qz101c Qz418 Qz416 Qz414 Qz7 Qz378 Qz101d Qzfbf Qz1017 Qz17d Qz9d Qz100e Qz100f Qzfd5 Qzfcf CoreSites3 Qz4d Qz1c6 Qz100d Qz17b Qz101e Qz17a Qz97d Qz101f Qz1020 Qz1021 Qzc14 Qze79 Qz1022 Qz1024 Qz1211.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import Qze7d Qze83.
Import Qze7a Qz1bbf Qz123d Qzbcd Qz623.
Import Qz1bc0 Qz1bc1 Qz122d Qz1960 Qz1220 Qz120d Qz18 Qz1210 Qz1239 Qz123b Qz1024 Qz1adb Qz1203 Qzfc0 Qz318 Qz1211 Qz1212.
Open Scope N_scope.
Import Qz1c88 Qz1c89 Qz102a Qz1c82.
Import Qz100c Qz1c8a.
Import Qz1c8b Qze8d.
Import Qz1c91 Qz1c90 Qz1c7a Qz1bc7 Qz101e Qz1c92 Qz1c8c Qz1c8d Qz1232 Qz1233 Qz1c7b Qzaf9 Qzafb Qzafc Qz44f Qz1c7d.
Import Qz1c9c Qz1c9d Qz122c.
Local Opaque guest_table guestAst evaluate.
Local Lemma p256_member:In p256_root closed2.
Proof. right;left;reflexivity. Qed.

Theorem p256_older {F}(caller:state 64 F) args ls rt ev c ws:
mapped caller ->FLOOKUP(globals caller)(strlit "u256_ws")=Some(ValWord ws) ->
w2n ws+640<=w2n c ->w2n c<=scratchStart ->
Qz81.entry_call caller p256_root args (bodyof p256_root) ls rt ->
FLOOKUP(globals caller)(strlit "ev")=Some(ValWord ev) ->
frame_record ev ->w2n c<w2n ev ->
let en:=set_locals ls(dec_clock caller)in
(forall y sh args' tl(s:state 64 F),reached(bodyof p256_root)en(DecCall y sh(strlit "alloc")args' tl)s ->
exists hp,FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) /\w2n c+8<=w2n hp<=scratchStart) ->
invocation_cell_post c caller (bodyof p256_root) ls.
Proof.
intros M Ws Fit Low Entry Ev Fr Below en HAall res last Run Flow.
pose proof(proj1 M)as C.
assert(Port:portable_precompile p256_root=true)by(vm_compute;reflexivity).
assert(Ce:code en=guest_table)by exact C.
assert(Out:w2n c<w2n ev \/w2n ev+280<=w2n c)by now left.
assert(Keep:forall p s,reached(bodyof p256_root)en p s ->FLOOKUP(globals s)(strlit "u256_ws")=Some(ValWord ws)).
{ intros p s R;pose proof(c2_keeps p256_root p256_member)as K;unfold root_keeps in K;rewrite forallb_forall in K.
assert(I:In(strlit "u256_ws",640)statT)by(left;reflexivity).
rewrite(proj2(reached_keeps_key _ _ (stat_closed_g _ _ I) _ _ _ _ Ce (K _ I) R));exact Ws. }
assert(HG:forall p s,reached(bodyof p256_root)en p s ->sepG c scratchStart p256_static s).
{ intros p s R g k v [E|[]] V;injection E as <- <-;rewrite(Keep _ _ R)in V;injection V as <-;unfold apart_span;lia. }
assert(Ro:sepH c scratchStart [] en)by(intros g k p[]).
pose proof ProofBatch0082.Qz1bc0.scratch_room2 as Hd0;assert(Hd:scratchStart<dimword 64)by lia.
refine(activation_keeps_cell p256_summary (bodyof p256_root) en c Ce
(checked_callee _ _ _ _ _ _ C Entry)
(portable_precompile_handlers _ _ _ _ _ _ C Port Entry) _ _ res last Run _).
- intros b0 e0 p s A.
destruct p;cbn[local_store_frame];try exact Logic.I.
+ intros dst v D V.
match type of A with context[panLang.Store ?de ?dv]=>destruct(ev_offset de)as[k|]eqn:K end.
* exact(portable_precompile_ev_store caller s p256_root args(bodyof p256_root)ls rt _ _ k dst v ev c C Port Entry Ev
(act_reached _ _ _ _ _ _ _ A)Fr Out K D V).
* destruct(sep_actI_store c p256_summary p256_req p256_spec p256_in p256_static no_limits scratchStart (bodyof p256_root) en [] [] Ce Hd (N.le_refl _) HAall (proj1 p256_checks) HG Ro (sok0 en) p256_fall b0 e0 _ _ s dst v A K D V)as(FitD & [Under|Over]);[apply misses_below;exact Under|apply misses_above;lia].
+ intros dst D;destruct(sep_actI_byte c p256_summary p256_req p256_spec p256_in p256_static no_limits scratchStart (bodyof p256_root) en [] [] Ce Hd (N.le_refl _) HAall (proj1 p256_checks) HG Ro (sok0 en) p256_fall b0 e0 _ _ s dst A D)as(_ & [Under|Over]);[intro E;subst c;pose proof(byte_align_le dst);lia|exact(byte_above c dst Over)].
- intros b0 e0 p s f actual bd als art A Here Wf En.
pose proof(act_reached _ _ _ _ _ _ _ A)as R.
pose proof(path_code _ _ Ce _ _ R)as Cs.
destruct(easy_helper f)eqn:Ez.
{ assert(Writes:table_writes_separate bd(set_locals als(dec_clock s))c).
{ apply orb_true_iff in Ez as[Cg|Hh].
- apply bool_decide_spec in Cg;subst f.
pose proof(portable_precompile_keeps_active caller p256_root args(bodyof p256_root)ls rt ev C Port Entry Ev _ _ R)as Evs.
exact(charge_gas_writes s actual bd als art ev c Cs Evs En Fr Out).
- exact(heap_helper_stores s f actual bd als art Cs Hh En c). }
intros r t Eval _;exact(run_memory_cell bd (set_locals als(dec_clock s)) c Cs Writes (bd,set_locals als(dec_clock s))
(reached_root _ _)(checked_callee _ _ _ _ _ _ Cs En) r t Eval). }
destruct(bool_decide(f=strlit "digits_divmod"))eqn:Digit.
{ apply bool_decide_spec in Digit;subst f.
refine(sig_digits_frame p256_root en s actual bd als art ws c p256_member
(path_mapped _ en _ _ M R) En _ Ce (Keep _ _ R) Fit).
exact(reached_child _ _ _ _ _ _ R(call_child p s _ actual bd als art Here En)). }
destruct(sep_actI_wcall c p256_summary p256_req p256_spec p256_in p256_static no_limits scratchStart (bodyof p256_root) en [] [] Ce Hd (N.le_refl _) HAall (proj1 p256_checks) HG Ro (sok0 en) p256_fall b0 e0 p s f actual A Here Wf)as(rs & Req & Range).
unfold p256_req in Req;rewrite Digit,Ez in Req;cbn[orb]in Req.
destruct(bool_decide(f=strlit "memzero"))eqn:Zero;[|discriminate Req].
apply bool_decide_spec in Zero;subst f.
pose proof(zero_separated s actual bd als art rs c Cs En Req Range)as Writes.
intros r t Eval _;exact(run_memory_cell bd (set_locals als(dec_clock s)) c Cs Writes (bd,set_locals als(dec_clock s))
(reached_root _ _)(checked_callee _ _ _ _ _ _ Cs En) r t Eval).
- destruct res as[[| | | |ret|tag payload|event]|];first[exact Flow|exact Logic.I].
Qed.
End Qz1c9e.

Module Qz1c9f.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz3 Qz5 Qz1 Qz2c8 Qz2b5 Qz17b Qz2c Qz899 Qz8b0 Qz378 Qz101d Qzde Qz4a Qzd4 Qz8b1 Qz8b5 Qz1bd Qz1da Qz1a9 Qz1b3 Qz81 Qz54.
Open Scope N_scope.
Import Parameters.
Import Qzd65 Qzd66 Qzddd Qz18 ProtectedGlobal Qz159 Qze3.
Import Qzdde Qz3c8.
Import Qze66 Qz4c0 Qz4b7 Qzd4 Qz4a.
Import Qze67 Qze6a Qze68 Qz479 Qz31e Qze50 Qzdf7 Qz2ac Qze1.
Import Qze6b Qz2ee Qz2c2 Qz1a9 Qze65 Qz10 Qzc Qz477.
Import Qze72 Qze6f.
Import Qzfc7 Qz4c4 Qz4c6 Qze73 Qz8b6 Qz2c8 Qz2b5 Qze71 Qze6c Qzf24 Qz60f Qzfd3 RunInvCont Qzfcc Qzfaf Qzf98 Qzfa1.
Import SiteEm Qzfd4 Qzfd1 Qz459 Qz458 Qz45c Qze82 Qz318 Qze78 Qzfd6 PlacedSites Qze8f HandlerFam3 Qze8e Qzfd7 Qz17c Qzfc8 CoreSites2 Qzfa3 Qzfc3 Qze7a Qze7e Qze7d Qz1a8 Qzfc9 Qzfca Qze89 Qz473 Qz4f Qz63 Qz67 Qz2ef Qz4f9 Qz1010 Qzfb5 Qzfb4 Qzea Qzfab Qz8c Qz18e Qz190 Qz120 Qz4f5 Qzfbd Qzfbe Qzfbb Qzfbc Qz173 Qz55 Qzf9f Qzdd Qzdb Qzf9e Qzfa9 Qz149 Qz3d2 Qze77 Qz68 Qz1011 Qz1018 Qz1019 Qz101a Qz101c Qz418 Qz416 Qz414 Qz7 Qz378 Qz101d Qzfbf Qz1017 Qz17d Qz9d Qz100e Qz100f Qzfd5 Qzfcf CoreSites3 Qz4d Qz1c6 Qz100d Qz17b Qz101e Qz17a Qz97d Qz101f Qz1020 Qz1021 Qzc14 Qze79 Qz1022 Qz1024 Qz1211.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import Qze7d Qze83.
Import Qze7a Qz1bbf Qz123d Qzbcd Qz623.
Import Qz1bc0 Qz1bc1 Qz122d Qz1960 Qz1220 Qz120d Qz18 Qz1210 Qz1239 Qz123b Qz1024 Qz1adb Qz1203 Qzfc0 Qz318 Qz1211 Qz1212.
Open Scope N_scope.
Import Qz1c88 Qz1c89 Qz102a Qz1c82.
Import Qz100c Qz1c8a.
Import Qz1c8b Qze8d.
Import Qz1c91 Qz1c90 Qz1c7a Qz1bc7 Qz101e Qz1c92 Qz1c8c Qz1c8d Qz1232 Qz1233 Qz1c7b Qzaf9 Qzafb Qzafc Qz44f Qz1c7d.
Import Qz122c Qz1218.
Definition recovery_root:=strlit "pre_ecrecover".
Definition recovery_summary f:=isW1 f ||bool_decide(f=strlit "digits_divmod").
Definition recovery_req (f:funname)(args:list(exp 64)):option(list(exp 64*N)):=
if bool_decide(f=strlit "digits_divmod") ||easy_helper f then Some []
else if bool_decide(f=strlit "memzero") || bool_decide(f=strlit "memcpy") ||
bool_decide(f=strlit "buffer_read") || bool_decide(f=strlit "u256_to_be32") ||
bool_decide(f=strlit "keccak256") then wreq1 f args else None.
Definition recovery_static:renv:=[(strlit "u256_ws",640)].
Definition recovery_names:=Eval vm_compute in filter(fun f=>negb(recovery_summary f))(rootS recovery_root).
Definition recovery_specs:=Eval vm_compute in iter 16 (rootS recovery_root) [].
Definition recovery_spec:=tlook recovery_specs.
Definition recovery_in f:=memb f recovery_names.
Definition recovery_limits (_:funname):list(nat*(N*N)):=[].
Example recovery_checks:
chkI recovery_summary recovery_req recovery_spec recovery_in recovery_static recovery_limits [] [] [] [] (Qz1212.bodyof recovery_root)=true /\
forallb(fcheckI recovery_summary recovery_req recovery_spec recovery_in recovery_static recovery_limits)recovery_names=true.
Proof. vm_compute;split;reflexivity. Qed.
Lemma recovery_fall f:recovery_in f=true ->fcheckI recovery_summary recovery_req recovery_spec recovery_in recovery_static recovery_limits f=true.
Proof. intro M;pose proof(proj2 recovery_checks)as A;rewrite forallb_forall in A;exact(A f(memb_in f _ M)). Qed.
End Qz1c9f.

Module Qz1ca0.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz3 Qz5 Qz1 Qz2c8 Qz2b5 Qz17b Qz2c Qz899 Qz8b0 Qz378 Qz101d Qzde Qz4a Qzd4 Qz8b1 Qz8b5 Qz1bd Qz1da Qz1a9 Qz1b3 Qz81 Qz54.
Open Scope N_scope.
Import Parameters.
Import Qzd65 Qzd66 Qzddd Qz18 ProtectedGlobal Qz159 Qze3.
Import Qzdde Qz3c8.
Import Qze66 Qz4c0 Qz4b7 Qzd4 Qz4a.
Import Qze67 Qze6a Qze68 Qz479 Qz31e Qze50 Qzdf7 Qz2ac Qze1.
Import Qze6b Qz2ee Qz2c2 Qz1a9 Qze65 Qz10 Qzc Qz477.
Import Qze72 Qze6f.
Import Qzfc7 Qz4c4 Qz4c6 Qze73 Qz8b6 Qz2c8 Qz2b5 Qze71 Qze6c Qzf24 Qz60f Qzfd3 RunInvCont Qzfcc Qzfaf Qzf98 Qzfa1.
Import SiteEm Qzfd4 Qzfd1 Qz459 Qz458 Qz45c Qze82 Qz318 Qze78 Qzfd6 PlacedSites Qze8f HandlerFam3 Qze8e Qzfd7 Qz17c Qzfc8 CoreSites2 Qzfa3 Qzfc3 Qze7a Qze7e Qze7d Qz1a8 Qzfc9 Qzfca Qze89 Qz473 Qz4f Qz63 Qz67 Qz2ef Qz4f9 Qz1010 Qzfb5 Qzfb4 Qzea Qzfab Qz8c Qz18e Qz190 Qz120 Qz4f5 Qzfbd Qzfbe Qzfbb Qzfbc Qz173 Qz55 Qzf9f Qzdd Qzdb Qzf9e Qzfa9 Qz149 Qz3d2 Qze77 Qz68 Qz1011 Qz1018 Qz1019 Qz101a Qz101c Qz418 Qz416 Qz414 Qz7 Qz378 Qz101d Qzfbf Qz1017 Qz17d Qz9d Qz100e Qz100f Qzfd5 Qzfcf CoreSites3 Qz4d Qz1c6 Qz100d Qz17b Qz101e Qz17a Qz97d Qz101f Qz1020 Qz1021 Qzc14 Qze79 Qz1022 Qz1024 Qz1211.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import Qze7d Qze83.
Import Qze7a Qz1bbf Qz123d Qzbcd Qz623.
Import Qz1bc0 Qz1bc1 Qz122d Qz1960 Qz1220 Qz120d Qz18 Qz1210 Qz1239 Qz123b Qz1024 Qz1adb Qz1203 Qzfc0 Qz318 Qz1211 Qz1212.
Import Qz122c Qz1c90 Qz1bc7 Qz1bc6 Qz1218 Qz101e.
Open Scope N_scope.
(* pre_ecrecover in the marked-cell layer: buffer_read and keccak256 calls are closed by their write summaries. keccak256
   needs its static buffers below scratchStart (explicit premise) and a small constant length, which every reached call
   has (reflected mark); every other summarized helper outside the batch-2 handled set is unreachable. *)




Fixpoint hc_growE(n:nat)(bad:list funname):=match n with O=>bad
|S n=>hc_growE n(bad++map fst(filter(fun it=>negb(hc_memb(fst it)bad) &&existsb(fun g=>hc_memb g bad)(snd it))hc_table)) end.






Lemma wreq_keccak args rs:wreq1(strlit "keccak256")args=Some rs ->exists a b d,args=[a;b;d] /\rs=[(d,32)].
Proof.
unfold wreq1;rewrite !(proj2(bool_decide_spec _)eq_refl).
assert(B:forall g,In g[strlit "memzero";strlit "memcpy";strlit "st_be64";strlit "st_be32";strlit "u256_to_be32";strlit "buffer_read"] ->
bool_decide(strlit "keccak256"=g)=false)by(intros g I;repeat(destruct I as[<-|I];[vm_compute;reflexivity|]);destruct I).
rewrite !B by(cbn;tauto).
destruct args as[|a[|b[|d[|x r]]]];try discriminate;intros[= <-];exists a,b,d;auto.
Qed.
Local Opaque guest_table guestAst evaluate dispatcher.
End Qz1ca0.

Module Qz1ca1.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz3 Qz5 Qz1 Qz2c8 Qz2b5 Qz17b Qz2c Qz899 Qz8b0 Qz378 Qz101d Qzde Qz4a Qzd4 Qz8b1 Qz8b5 Qz1bd Qz1da Qz1a9 Qz1b3 Qz81 Qz54.
Open Scope N_scope.
Import Parameters.
Import Qzd65 Qzd66 Qzddd Qz18 ProtectedGlobal Qz159 Qze3.
Import Qzdde Qz3c8.
Import Qze66 Qz4c0 Qz4b7 Qzd4 Qz4a.
Import Qze67 Qze6a Qze68 Qz479 Qz31e Qze50 Qzdf7 Qz2ac Qze1.
Import Qze6b Qz2ee Qz2c2 Qz1a9 Qze65 Qz10 Qzc Qz477.
Import Qze72 Qze6f.
Import Qzfc7 Qz4c4 Qz4c6 Qze73 Qz8b6 Qz2c8 Qz2b5 Qze71 Qze6c Qzf24 Qz60f Qzfd3 RunInvCont Qzfcc Qzfaf Qzf98 Qzfa1.
Import SiteEm Qzfd4 Qzfd1 Qz459 Qz458 Qz45c Qze82 Qz318 Qze78 Qzfd6 PlacedSites Qze8f HandlerFam3 Qze8e Qzfd7 Qz17c Qzfc8 CoreSites2 Qzfa3 Qzfc3 Qze7a Qze7e Qze7d Qz1a8 Qzfc9 Qzfca Qze89 Qz473 Qz4f Qz63 Qz67 Qz2ef Qz4f9 Qz1010 Qzfb5 Qzfb4 Qzea Qzfab Qz8c Qz18e Qz190 Qz120 Qz4f5 Qzfbd Qzfbe Qzfbb Qzfbc Qz173 Qz55 Qzf9f Qzdd Qzdb Qzf9e Qzfa9 Qz149 Qz3d2 Qze77 Qz68 Qz1011 Qz1018 Qz1019 Qz101a Qz101c Qz418 Qz416 Qz414 Qz7 Qz378 Qz101d Qzfbf Qz1017 Qz17d Qz9d Qz100e Qz100f Qzfd5 Qzfcf CoreSites3 Qz4d Qz1c6 Qz100d Qz17b Qz101e Qz17a Qz97d Qz101f Qz1020 Qz1021 Qzc14 Qze79 Qz1022 Qz1024 Qz1211.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import Qze7d Qze83.
Import Qze7a Qz1bbf Qz123d Qzbcd Qz623.
Import Qz1bc0 Qz1bc1 Qz122d Qz1960 Qz1220 Qz120d Qz18 Qz1210 Qz1239 Qz123b Qz1024 Qz1adb Qz1203 Qzfc0 Qz318 Qz1211 Qz1212.
Open Scope N_scope.
Import Qz1c88 Qz1c89 Qz102a Qz1c82.
Import Qz100c Qz1c8a.
Import Qz1c8b Qze8d.
Import Qz1c91 Qz1c90 Qz1c7a Qz1bc7 Qz101e Qz1c92 Qz1c8c Qz1c8d Qz1232 Qz1233 Qz1c7b Qzaf9 Qzafb Qzafc Qz44f Qz1c7d.
Import Qz41a Qz1964 Qz697 Qz418 Qz416 Qz414 Qz7 Qz1ca0.
Local Opaque evaluate guest_table guestAst.

Theorem recovery_hash_frame {F}(s:state 64 F) args bd ls rt c rs:
code s=guest_table ->
keccak_scratch_layout s sponge_state_address sponge_pad_address sponge_frontier ->
w2n sponge_frontier<=w2n c ->
Qz81.entry_call s(strlit "keccak256")args bd ls rt ->
wreq1(strlit "keccak256")args=Some rs ->
(forall x n a,In(x,n)rs ->eval s x=Some(ValWord a) ->apart_span c scratchStart a n) ->
invocation_cell_post c s bd ls.
Proof.
intros C (St & Pad & As & Ap & Rs & Rp) Front Enter Req Range r t Run Flow.
destruct r as[[| | | |ret|tag payload|event]|];cbn[finish_or_error]in Flow;try contradiction.
2:{ subst tag;exfalso;exact(evm_free_sound (bd,set_locals ls(dec_clock s)) C
(quiet_callee _ _ _ _ _ _ C Enter ltac:(vm_compute;reflexivity)) _ _ Run payload eq_refl). }
destruct(wreq_keccak args rs Req)as(src & len & dst & -> & ->).
destruct(checked_scalar_call_argument s _ [src;len;dst] bd ls rt _ _ _ 2%nat(strlit "out")dst C Enter
ProofBatch0077.Qz1964.observed_keccak_decl eq_refl eq_refl)as(out & -> & Eout & Out).
destruct(checked_scalar_call_argument s _ [src;len;dst] _ ls rt _ _ _ 1%nat(strlit "n")len C Enter
ProofBatch0077.Qz1964.observed_keccak_decl eq_refl eq_refl)as(n & _ & _ & Len).
destruct(Range dst 32 out(or_introl eq_refl)Eout)as(Fit & Gap).
pose proof(w2n_lt c)as Limit;pose proof ProofBatch0082.Qz1bc0.scratch_room2 as Hd.
refine(word_keccak256_preserves_frame (set_locals ls(dec_clock s)) t sponge_state_address sponge_pad_address
out (w2n n) ret C St Pad Out _ (w2n_lt n) As Ap ltac:(lia) ltac:(lia) ltac:(lia) Run
(word_points_to c(memory s c)) _ _).
- rewrite n2w_w2n;exact Len.
- unfold hash_permissions,disjoint_cells,overlaps_bytes;cbn [word_points_to cells];destruct Gap;repeat split;intros x Eq Over;subst x;lia.
- reflexivity.
Qed.
End Qz1ca1.

Module Qz1ca2.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz3 Qz5 Qz1 Qz2c8 Qz2b5 Qz17b Qz2c Qz899 Qz8b0 Qz378 Qz101d Qzde Qz4a Qzd4 Qz8b1 Qz8b5 Qz1bd Qz1da Qz1a9 Qz1b3 Qz81 Qz54.
Open Scope N_scope.
Import Parameters.
Import Qzd65 Qzd66 Qzddd Qz18 ProtectedGlobal Qz159 Qze3.
Import Qzdde Qz3c8.
Import Qze66 Qz4c0 Qz4b7 Qzd4 Qz4a.
Import Qze67 Qze6a Qze68 Qz479 Qz31e Qze50 Qzdf7 Qz2ac Qze1.
Import Qze6b Qz2ee Qz2c2 Qz1a9 Qze65 Qz10 Qzc Qz477.
Import Qze72 Qze6f.
Import Qzfc7 Qz4c4 Qz4c6 Qze73 Qz8b6 Qz2c8 Qz2b5 Qze71 Qze6c Qzf24 Qz60f Qzfd3 RunInvCont Qzfcc Qzfaf Qzf98 Qzfa1.
Import SiteEm Qzfd4 Qzfd1 Qz459 Qz458 Qz45c Qze82 Qz318 Qze78 Qzfd6 PlacedSites Qze8f HandlerFam3 Qze8e Qzfd7 Qz17c Qzfc8 CoreSites2 Qzfa3 Qzfc3 Qze7a Qze7e Qze7d Qz1a8 Qzfc9 Qzfca Qze89 Qz473 Qz4f Qz63 Qz67 Qz2ef Qz4f9 Qz1010 Qzfb5 Qzfb4 Qzea Qzfab Qz8c Qz18e Qz190 Qz120 Qz4f5 Qzfbd Qzfbe Qzfbb Qzfbc Qz173 Qz55 Qzf9f Qzdd Qzdb Qzf9e Qzfa9 Qz149 Qz3d2 Qze77 Qz68 Qz1011 Qz1018 Qz1019 Qz101a Qz101c Qz418 Qz416 Qz414 Qz7 Qz378 Qz101d Qzfbf Qz1017 Qz17d Qz9d Qz100e Qz100f Qzfd5 Qzfcf CoreSites3 Qz4d Qz1c6 Qz100d Qz17b Qz101e Qz17a Qz97d Qz101f Qz1020 Qz1021 Qzc14 Qze79 Qz1022 Qz1024 Qz1211.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import Qze7d Qze83.
Import Qze7a Qz1bbf Qz123d Qzbcd Qz623.
Import Qz1bc0 Qz1bc1 Qz122d Qz1960 Qz1220 Qz120d Qz18 Qz1210 Qz1239 Qz123b Qz1024 Qz1adb Qz1203 Qzfc0 Qz318 Qz1211 Qz1212.
Open Scope N_scope.
Import Qz1c88 Qz1c89 Qz102a Qz1c82.
Import Qz100c Qz1c8a.
Import Qz1c8b Qze8d.
Import Qz1c91 Qz1c90 Qz1c7a Qz1bc7 Qz101e Qz1c92 Qz1c8c Qz1c8d Qz1232 Qz1233 Qz1c7b Qzaf9 Qzafb Qzafc Qz44f Qz1c7d.
Import Qz1c9f Qz1ca1 Qz41a Qz44e Qz1964 Qz1c9a Qz1c99 Qz1c9d Qz122c.
Local Opaque guest_table guestAst evaluate.
Local Lemma recovery_member:In recovery_root closed2.
Proof. left;reflexivity. Qed.

Theorem recovery_older {F}(caller:state 64 F) args ls rt ev c ws:
keccak_scratch_layout caller sponge_state_address sponge_pad_address sponge_frontier ->
w2n sponge_frontier<=w2n c ->
mapped caller ->FLOOKUP(globals caller)(strlit "u256_ws")=Some(ValWord ws) ->
w2n ws+640<=w2n c ->w2n c<=scratchStart ->
Qz81.entry_call caller recovery_root args (bodyof recovery_root) ls rt ->
FLOOKUP(globals caller)(strlit "ev")=Some(ValWord ev) ->
frame_record ev ->w2n c<w2n ev ->
let en:=set_locals ls(dec_clock caller)in
(forall y sh args' tl(s:state 64 F),reached(bodyof recovery_root)en(DecCall y sh(strlit "alloc")args' tl)s ->
exists hp,FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) /\w2n c+8<=w2n hp<=scratchStart) ->
invocation_cell_post c caller (bodyof recovery_root) ls.
Proof.
intros Layout Front M Ws Fit Low Entry Ev Fr Below en HAall res last Run Flow.
pose proof(proj1 M)as C.
assert(Port:portable_precompile recovery_root=true)by(vm_compute;reflexivity).
assert(Ce:code en=guest_table)by exact C.
assert(Out:w2n c<w2n ev \/w2n ev+280<=w2n c)by now left.
assert(Keep:forall p s,reached(bodyof recovery_root)en p s ->FLOOKUP(globals s)(strlit "u256_ws")=Some(ValWord ws)).
{ intros p s R;pose proof(c2_keeps recovery_root recovery_member)as K;unfold root_keeps in K;rewrite forallb_forall in K.
assert(I:In(strlit "u256_ws",640)statT)by(left;reflexivity).
rewrite(proj2(reached_keeps_key _ _ (stat_closed_g _ _ I) _ _ _ _ Ce (K _ I) R));exact Ws. }
assert(HG:forall p s,reached(bodyof recovery_root)en p s ->sepG c scratchStart recovery_static s).
{ intros p s R g k v [E|[]] V;injection E as <- <-;rewrite(Keep _ _ R)in V;injection V as <-;unfold apart_span;lia. }
assert(Ro:sepH c scratchStart [] en)by(intros g k p[]).
pose proof ProofBatch0082.Qz1bc0.scratch_room2 as Hd0;assert(Hd:scratchStart<dimword 64)by lia.
refine(activation_keeps_cell recovery_summary (bodyof recovery_root) en c Ce
(checked_callee _ _ _ _ _ _ C Entry)
(portable_precompile_handlers _ _ _ _ _ _ C Port Entry) _ _ res last Run _).
- intros b0 e0 p s A.
destruct p;cbn[local_store_frame];try exact Logic.I.
+ intros dst v D V.
match type of A with context[panLang.Store ?de ?dv]=>destruct(ev_offset de)as[k|]eqn:K end.
* exact(portable_precompile_ev_store caller s recovery_root args(bodyof recovery_root)ls rt _ _ k dst v ev c C Port Entry Ev
(act_reached _ _ _ _ _ _ _ A)Fr Out K D V).
* destruct(sep_actI_store c recovery_summary recovery_req recovery_spec recovery_in recovery_static recovery_limits scratchStart (bodyof recovery_root) en [] [] Ce Hd (N.le_refl _) HAall (proj1 recovery_checks) HG Ro (sok0 en) recovery_fall b0 e0 _ _ s dst v A K D V)as(FitD & [Under|Over]);[apply misses_below;exact Under|apply misses_above;lia].
+ intros dst D;destruct(sep_actI_byte c recovery_summary recovery_req recovery_spec recovery_in recovery_static recovery_limits scratchStart (bodyof recovery_root) en [] [] Ce Hd (N.le_refl _) HAall (proj1 recovery_checks) HG Ro (sok0 en) recovery_fall b0 e0 _ _ s dst A D)as(_ & [Under|Over]);[intro E;subst c;pose proof(byte_align_le dst);lia|exact(byte_above c dst Over)].
- intros b0 e0 p s f actual bd als art A Here Wf En.
pose proof(act_reached _ _ _ _ _ _ _ A)as R.
pose proof(path_code _ _ Ce _ _ R)as Cs.
destruct(easy_helper f)eqn:Ez.
{ assert(Writes:table_writes_separate bd(set_locals als(dec_clock s))c).
{ apply orb_true_iff in Ez as[Cg|Hh].
- apply bool_decide_spec in Cg;subst f.
pose proof(portable_precompile_keeps_active caller recovery_root args(bodyof recovery_root)ls rt ev C Port Entry Ev _ _ R)as Evs.
exact(charge_gas_writes s actual bd als art ev c Cs Evs En Fr Out).
- exact(heap_helper_stores s f actual bd als art Cs Hh En c). }
intros r t Eval _;exact(run_memory_cell bd (set_locals als(dec_clock s)) c Cs Writes (bd,set_locals als(dec_clock s))
(reached_root _ _)(checked_callee _ _ _ _ _ _ Cs En) r t Eval). }
destruct(bool_decide(f=strlit "digits_divmod"))eqn:Digit.
{ apply bool_decide_spec in Digit;subst f.
refine(sig_digits_frame recovery_root en s actual bd als art ws c recovery_member
(path_mapped _ en _ _ M R) En _ Ce (Keep _ _ R) Fit).
exact(reached_child _ _ _ _ _ _ R(call_child p s _ actual bd als art Here En)). }
destruct(sep_actI_wcall c recovery_summary recovery_req recovery_spec recovery_in recovery_static recovery_limits scratchStart (bodyof recovery_root) en [] [] Ce Hd (N.le_refl _) HAall (proj1 recovery_checks) HG Ro (sok0 en) recovery_fall b0 e0 p s f actual A Here Wf)as(rs & Req & Range).
unfold recovery_req in Req;rewrite Digit,Ez in Req;cbn[orb]in Req.
destruct(_ || _)%bool eqn:Cases in Req;[|discriminate Req].
repeat rewrite orb_true_iff in Cases.
destruct Cases as[NonHash|Hash].
2:{ apply bool_decide_spec in Hash;subst f.
refine(recovery_hash_frame s actual bd als art c rs Cs _ Front En Req Range).
pose proof(proj1(forallb_forall _ _)ProofBatch0077.Qz1964.signature_keccak_keys recovery_root recovery_member)as Keeps.
apply andb_true_iff in Keeps as(Ks & Kp).
destruct(proj1(andb_true_iff _ _)checked_scratch_keys)as(Sc & Pc).
unfold keccak_scratch_layout;rewrite(proj2(reached_keeps_key _ _ Sc _ en _ _ Ce Ks R)),
(proj2(reached_keeps_key _ _ Pc _ en _ _ Ce Kp R));exact Layout. }
assert(Writes:table_writes_separate bd(set_locals als(dec_clock s))c).
{ destruct NonHash as[[[Zero|Copy]|Read]|Serial].
- apply bool_decide_spec in Zero;subst f;exact(zero_separated s actual bd als art rs c Cs En Req Range).
- apply bool_decide_spec in Copy;subst f;exact(copy_separated s actual bd als art rs c Cs En Req Range).
- apply bool_decide_spec in Read;subst f;exact(buffer_read_wcall_apart s actual bd als art rs c Cs En Req Range).
- apply bool_decide_spec in Serial;subst f.
destruct(wreq_u256 actual rs Req)as(a0 & d & -> & ->).
destruct(checked_scalar_call_argument s _ [a0;d] bd als art _ _ _ 1%nat(strlit "out")d Cs En Qz1c90.u256_decl eq_refl eq_refl)as(w & -> & Ew & Hw).
destruct Qz1c9a.serial_ok as(_ & _ & _ & _ & U256).
unfold serial_check in U256;apply andb_true_iff in U256 as(Rt & Xs).
exact(serial_body (set_locals als(dec_clock s)) (bodyof(strlit "u256_to_be32")) "out" 32 w c Cs Rt Xs Hw (Range d 32 w(or_introl eq_refl)Ew)). }
intros r t Eval _;exact(run_memory_cell bd (set_locals als(dec_clock s)) c Cs Writes (bd,set_locals als(dec_clock s))
(reached_root _ _)(checked_callee _ _ _ _ _ _ Cs En) r t Eval).
- destruct res as[[| | | |ret|tag payload|event]|];first[exact Flow|exact Logic.I].
Qed.
End Qz1ca2.

Module Qz1ca3.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz3 Qz5 Qz1 Qz2c8 Qz2b5 Qz17b Qz2c Qz899 Qz8b0 Qz378 Qz101d Qzde Qz4a Qzd4 Qz8b1 Qz8b5 Qz1bd Qz1da Qz1a9 Qz1b3 Qz81 Qz54.
Open Scope N_scope.
Import Parameters.
Import Qzd65 Qzd66 Qzddd Qz18 ProtectedGlobal Qz159 Qze3.
Import Qzdde Qz3c8.
Import Qze66 Qz4c0 Qz4b7 Qzd4 Qz4a.
Import Qze67 Qze6a Qze68 Qz479 Qz31e Qze50 Qzdf7 Qz2ac Qze1.
Import Qze6b Qz2ee Qz2c2 Qz1a9 Qze65 Qz10 Qzc Qz477.
Import Qze72 Qze6f.
Import Qzfc7 Qz4c4 Qz4c6 Qze73 Qz8b6 Qz2c8 Qz2b5 Qze71 Qze6c Qzf24 Qz60f Qzfd3 RunInvCont Qzfcc Qzfaf Qzf98 Qzfa1.
Import SiteEm Qzfd4 Qzfd1 Qz459 Qz458 Qz45c Qze82 Qz318 Qze78 Qzfd6 PlacedSites Qze8f HandlerFam3 Qze8e Qzfd7 Qz17c Qzfc8 CoreSites2 Qzfa3 Qzfc3 Qze7a Qze7e Qze7d Qz1a8 Qzfc9 Qzfca Qze89 Qz473 Qz4f Qz63 Qz67 Qz2ef Qz4f9 Qz1010 Qzfb5 Qzfb4 Qzea Qzfab Qz8c Qz18e Qz190 Qz120 Qz4f5 Qzfbd Qzfbe Qzfbb Qzfbc Qz173 Qz55 Qzf9f Qzdd Qzdb Qzf9e Qzfa9 Qz149 Qz3d2 Qze77 Qz68 Qz1011 Qz1018 Qz1019 Qz101a Qz101c Qz418 Qz416 Qz414 Qz7 Qz378 Qz101d Qzfbf Qz1017 Qz17d Qz9d Qz100e Qz100f Qzfd5 Qzfcf CoreSites3 Qz4d Qz1c6 Qz100d Qz17b Qz101e Qz17a Qz97d Qz101f Qz1020 Qz1021 Qzc14 Qze79 Qz1022 Qz1024 Qz1211.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import Qze7d Qze83.
Import Qze7a Qz1bbf Qz123d Qzbcd Qz623.
Import Qz1bc0 Qz1bc1 Qz122d Qz1960 Qz1220 Qz120d Qz18 Qz1210 Qz1239 Qz123b Qz1024 Qz1adb Qz1203 Qzfc0 Qz318 Qz1211 Qz1212.
Open Scope N_scope.
Import Qz1c88 Qz1c89 Qz102a Qz1c82.
Import Qz100c Qz1c8a.
Import Qz1c8b Qze8d.
Import Qz1221 Qz1961.
Definition pair_roots:=List.map strlit ["pre_alt_bn128_pairing_check"].
Definition pair_functions:=Eval vm_compute in flat_map rootSB pair_roots.
Definition pair_specs:=Eval vm_compute in iter3 16 pair_functions [].
Definition pair_req(f:funname):list(nat*N):=if bool_decide(f=strlit "fq12_reduce") then[(0%nat,544)] else
if bool_decide(f=strlit "fq12_frob") then[(0%nat,384)] else tlook pair_specs f.
Definition pair_contract(f:funname):list(list(nat*N)*list(nat*(N*N))):=if hasfld f then map(falt f)[1;2;12] else [(pair_req f,[])].

Definition pair_in f:=memb f pair_functions.
Example pair_check:forallb(fun r=>chkA isWB wreqB pair_contract pair_in [] [] [] [] [] (bodyof r))pair_roots=true /\
forallb(fcheckA isWB wreqB pair_contract pair_in [])pair_functions=true.
Proof. vm_compute;split;reflexivity. Qed.
Lemma pair_fall f:pair_in f=true ->fcheckA isWB wreqB pair_contract pair_in [] f=true.
Proof. intro M;pose proof(proj2 pair_check)as A;rewrite forallb_forall in A;exact(A f(memb_in f _ M)). Qed.
End Qz1ca3.

Module Qz1ca4.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz3 Qz5 Qz1 Qz2c8 Qz2b5 Qz17b Qz2c Qz899 Qz8b0 Qz378 Qz101d Qzde Qz4a Qzd4 Qz8b1 Qz8b5 Qz1bd Qz1da Qz1a9 Qz1b3 Qz81 Qz54.
Open Scope N_scope.
Import Parameters.
Import Qzd65 Qzd66 Qzddd Qz18 ProtectedGlobal Qz159 Qze3.
Import Qzdde Qz3c8.
Import Qze66 Qz4c0 Qz4b7 Qzd4 Qz4a.
Import Qze67 Qze6a Qze68 Qz479 Qz31e Qze50 Qzdf7 Qz2ac Qze1.
Import Qze6b Qz2ee Qz2c2 Qz1a9 Qze65 Qz10 Qzc Qz477.
Import Qze72 Qze6f.
Import Qzfc7 Qz4c4 Qz4c6 Qze73 Qz8b6 Qz2c8 Qz2b5 Qze71 Qze6c Qzf24 Qz60f Qzfd3 RunInvCont Qzfcc Qzfaf Qzf98 Qzfa1.
Import SiteEm Qzfd4 Qzfd1 Qz459 Qz458 Qz45c Qze82 Qz318 Qze78 Qzfd6 PlacedSites Qze8f HandlerFam3 Qze8e Qzfd7 Qz17c Qzfc8 CoreSites2 Qzfa3 Qzfc3 Qze7a Qze7e Qze7d Qz1a8 Qzfc9 Qzfca Qze89 Qz473 Qz4f Qz63 Qz67 Qz2ef Qz4f9 Qz1010 Qzfb5 Qzfb4 Qzea Qzfab Qz8c Qz18e Qz190 Qz120 Qz4f5 Qzfbd Qzfbe Qzfbb Qzfbc Qz173 Qz55 Qzf9f Qzdd Qzdb Qzf9e Qzfa9 Qz149 Qz3d2 Qze77 Qz68 Qz1011 Qz1018 Qz1019 Qz101a Qz101c Qz418 Qz416 Qz414 Qz7 Qz378 Qz101d Qzfbf Qz1017 Qz17d Qz9d Qz100e Qz100f Qzfd5 Qzfcf CoreSites3 Qz4d Qz1c6 Qz100d Qz17b Qz101e Qz17a Qz97d Qz101f Qz1020 Qz1021 Qzc14 Qze79 Qz1022 Qz1024 Qz1211.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import Qze7d Qze83.
Import Qze7a Qz1bbf Qz123d Qzbcd Qz623.
Import Qz1bc0 Qz1bc1 Qz122d Qz1960 Qz1220 Qz18 Qz1210 Qz1239 Qz123b Qz1024 Qz1adb Qz1203 Qzfc0 Qz318 Qz1211 Qz1212.
Import Qz1961 Qz1230 Qz1221 Qz1225 LinRel Qz1218 Qz101e Qzfbb Qz1010 Qz101d Qz2b5 Qz122f Qz1bc7 Qz1c7a Qz120d Qz1bc6 Qz4d Qzc14 Qz389 Qz101f.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate dispatcher.
(* fq12_inv building blocks. fq_poly_deg(a,n) returns a word below n, or -1. *)
Lemma deccall_inv {F} k sh f args q(s t:state 64 F) r:evaluate(DecCall k sh f args q,s)=(r,t) ->
(r=None \/r=Some Continue \/exists v,r=Some(Return v)) ->
exists val u last,evaluate(q,set_var k val(set_locals(locals s)u))=(r,last) /\t=set_locals(res_var(locals last)(k,FLOOKUP(locals s)k))last.
Proof.
intros E Nr;rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
destruct(extra.OPT_MMAP _ _) as[vs|] eqn:A;[|injection E as <- _;destruct Nr as[D|[D|(v9 & D)]];discriminate D].
destruct(lookup_code _ _ _) as[[b [ls rt]]|] eqn:L;[|injection E as <- _;destruct Nr as[D|[D|(v9 & D)]];discriminate D].
destruct(clock s=?0) eqn:C;[injection E as <- _;destruct Nr as[D|[D|(v9 & D)]];discriminate D|];rewrite fix_clock_evaluate in E.
destruct(evaluate(b,_)) as[[r0|] z] eqn:Run;[destruct r0|];
try solve[injection E as <- _;destruct Nr as[D|[D|(v9 & D)]];discriminate D].
destruct(_ && _)%bool eqn:Sh;[|injection E as <- _;destruct Nr as[D|[D|(v' & D)]];discriminate D].
destruct(evaluate(q,_)) as[r' last] eqn:Body;injection E as <- <-.
exists v,z,last;split;[exact Body|reflexivity].
Qed.
Definition pdB:prog 64:=Seq(Assign Local(strlit "i")(Op asm.Sub[kv "i";panLang.Const(n2w 1)]))
(DecCall(strlit "z")One(strlit "is_zero_bytes")[Op asm.Add[kv "a";Panop Mul[kv "i";panLang.Const(n2w 32)]];panLang.Const(n2w 32)]
(If(Cmp asm.Equal(kv "z")(panLang.Const(n2w 0)))(panLang.Return(kv "i"))panLang.Skip)).
Definition pdW:prog 64:=While(Cmp asm.Lower(panLang.Const(n2w 0))(kv "i"))pdB.
Definition pdBody:prog 64:=Dec(strlit "i")One(kv "n")(Seq pdW(panLang.Return(Op asm.Sub[panLang.Const(n2w 0);panLang.Const(n2w 1)]))).
Lemma pd_eq:function_body guestFn_fq_poly_deg=pdBody.
Proof. reflexivity. Qed.
Lemma pdB_run {F}(s u:state 64 F) r iw:evaluate(pdB,s)=(r,u) ->FLOOKUP(locals s)(strlit "i")=Some(ValWord iw) ->
(r=None /\FLOOKUP(locals u)(strlit "i")=Some(ValWord(iw-n2w 1)%w)) \/r=Some(Return(ValWord(iw-n2w 1)%w)) \/
(r<>None /\r<>Some Continue /\forall v,r<>Some(Return v)).
Proof.
intros E Li;unfold pdB in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite ?fix_clock_evaluate in E.
destruct(evaluate(Assign _ _ _,s))as[[r1|]m]eqn:Ea.
- injection E as <- <-;right;right.
rewrite evaluate_eqn in Ea;cbn[evaluate_body]in Ea.
destruct(eval s _);[destruct(is_valid_value _ _ _ _);[discriminate Ea|]|];injection Ea as <- _;
(split;[discriminate|split;[discriminate|intros v9 D;discriminate D]]).
- destruct(assign_none _ _ _ _ Ea)as(v1 & Ev1 & ->).
unfold kv in Ev1;cbn[eval extra.OPT_MMAP]in Ev1;rewrite Li in Ev1;cbn in Ev1;injection Ev1 as <-.
set(m:=set_var(strlit "i")(ValWord(iw-n2w 1)%w)s)in E.
assert(Lm:FLOOKUP(locals m)(strlit "i")=Some(ValWord(iw-n2w 1)%w))by exact(setv_here _ _ _).
destruct r as[[| | | |v|tag exn|ev']|];
try(right;right;split;[discriminate|split;[discriminate|intros v' D;discriminate D]];fail).
+ exfalso;destruct(deccall_inv _ _ _ _ _ _ _ _ E(or_intror(or_introl eq_refl)))as(val & u0 & last & Eq & _).
destruct(if_cases _ _ _ _ _ _ Eq)as[(w & _ & Eb)|(Q & _)];[|discriminate Q].
destruct(negb _);rewrite evaluate_eqn in Eb;cbn[evaluate_body]in Eb;[destruct(eval _ _);[destruct(_<=?_)|]|];discriminate Eb.
+ right;left;destruct(deccall_inv _ _ _ _ _ _ _ _ E(or_intror(or_intror(ex_intro _ v eq_refl))))as(val & u0 & last & Eq & _).
destruct(if_cases _ _ _ _ _ _ Eq)as[(w & _ & Eb)|(Q & _)];[|discriminate Q].
destruct(negb _).
* assert(Ei:eval(set_var(strlit "z")val(set_locals(locals m)u0))(kv "i")=Some(ValWord(iw-n2w 1)%w)).
{ unfold kv;cbn[eval];rewrite setv_other by discriminate;exact Lm. }
destruct(encoding_return _ _ _ _ _ Ei Eb)as(-> & _);reflexivity.
* rewrite evaluate_eqn in Eb;cbn[evaluate_body]in Eb;discriminate Eb.
+ left;destruct(deccall_inv _ _ _ _ _ _ _ _ E(or_introl eq_refl))as(val & u0 & last & Eq & ->).
destruct(if_cases _ _ _ _ _ _ Eq)as[(w & _ & Eb)|(Q & _)];[|discriminate Q].
destruct(negb _).
* exfalso;rewrite evaluate_eqn in Eb;cbn[evaluate_body]in Eb;destruct(eval _ _);[destruct(_<=?_)|];discriminate Eb.
* rewrite evaluate_eqn in Eb;cbn[evaluate_body]in Eb;injection Eb as <-.
split;[reflexivity|cbn[set_locals locals];rewrite res_var_lookup;destruct(decide _)as[Q|_];[discriminate Q|]].
rewrite setv_other by discriminate;exact Lm.
Qed.
Lemma pdW_ret {F}(nw:word 64):forall(s t:state 64 F) iw r,FLOOKUP(locals s)(strlit "i")=Some(ValWord iw) ->w2n iw<=w2n nw ->evaluate(pdW,s)=(r,t) ->
r=None \/(exists w,r=Some(Return(ValWord w)) /\w2n w<w2n nw) \/(r<>None /\forall v,r<>Some(Return v)).
Proof.
assert(G:forall k(s t:state 64 F) iw r,clock s=k ->FLOOKUP(locals s)(strlit "i")=Some(ValWord iw) ->w2n iw<=w2n nw ->evaluate(pdW,s)=(r,t) ->
r=None \/(exists w,r=Some(Return(ValWord w)) /\w2n w<w2n nw) \/(r<>None /\forall v,r<>Some(Return v))).
{ intro k;induction k as[k IH]using(well_founded_induction N.lt_wf_0);intros s t iw r Ck Li Bi E.
destruct(while_step _ _ _ _ _ E)as[(w & Gv & W0 & -> & _)|[(w & Gv & Nz & Cl & r1 & u1 & B & Rest)|(Nn & Nr)]];[left;reflexivity| |right;right;exact(conj Nn Nr)].
unfold kv in Gv;cbn[eval]in Gv;rewrite Li in Gv;cbn in Gv;injection Gv as Gv.
pose proof(cmp_true asm.Lower(n2w 0)iw w Gv Nz)as Tr;cbn[asm.word_cmp]in Tr;apply WORD_LO in Tr;change(w2n(n2w 0:word 64))with 0 in Tr.
assert(Sub:w2n(iw-n2w 1)%w=w2n iw-1)by(rewrite word_sub_w2n;[reflexivity|apply WORD_LS;change(w2n(n2w 1:word 64))with 1;lia]).
destruct(pdB_run(dec_clock s)u1 r1 iw B Li)as[(-> & Lu)|[->|(N1 & N2 & N3)]].
- destruct Rest as[(_ & E1)|[(Rb & _)|(N1 & _)]];[|discriminate Rb|exfalso;exact(N1 eq_refl)].
assert(Lt:clock u1<k).
{ pose proof(panSem.evaluate_clock _ _ _ _ B)as Cb;change(clock(dec_clock s))with(clock s-1)in Cb;lia. }
exact(IH(clock u1)Lt u1 t _ r eq_refl Lu ltac:(lia) E1).
- destruct Rest as[([Q|Q] & _)|[(Rb & _)|(_ & _ & _ & Rr & _)]];try discriminate Q;[discriminate Rb|].
right;left;exists(iw-n2w 1)%w;split;[exact Rr|lia].
- destruct Rest as[([Q|Q] & _)|[(_ & -> & _)|(_ & _ & _ & Rr & _)]].
+ exfalso;exact(N1 Q).
+ exfalso;exact(N2 Q).
+ left;reflexivity.
+ right;right;subst r;split;[exact N1|exact N3]. }
intros s t iw r;exact(G(clock s)s t iw r eq_refl).
Qed.
(* fq_poly_deg returns a word below its length argument n, or -1. *)
Theorem fq_poly_deg_ret {F}(en t:state 64 F) nw v:FLOOKUP(locals en)(strlit "n")=Some(ValWord nw) ->
evaluate(function_body guestFn_fq_poly_deg,en)=(Some(Return v),t) ->exists w,v=ValWord w /\(w2n w<w2n nw \/w=(n2w 0-n2w 1)%w).
Proof.
intros Ln E;rewrite pd_eq in E;unfold pdBody in E.
destruct(returned_decl _ _ _ _ _ _ _ E)as(v0 & u1 & V0 & E1 & _);unfold kv in V0;cbn[eval]in V0;rewrite Ln in V0;injection V0 as <-.
destruct(seq_some _ _ _ _ _ E1)as[El|(m & El & Er)].
- destruct(pdW_ret nw _ _ nw _(setv_here _ _ _)(N.le_refl _)El)as[Q|[(w & Q & Bw)|(_ & N)]];[discriminate Q| |exfalso;exact(N v eq_refl)].
injection Q as ->;exists w;split;[reflexivity|left;exact Bw].
- assert(Ev:eval m(Op asm.Sub[panLang.Const(n2w 0);panLang.Const(n2w 1)])=Some(ValWord(n2w 0-n2w 1)%w))by reflexivity.
destruct(encoding_return _ _ _ _ _ Ev Er)as(-> & _);exists(n2w 0-n2w 1)%w;split;[reflexivity|right;reflexivity].
Qed.
(* Store-free helpers: no reached store at all from their bodies. *)
Definition nost(p:prog 64):bool:=match p with panLang.Store _ _|StoreByte _ _=>false |_=>true end.
Definition SF:=map strlit["fq_sub";"fq_mul";"u256_add";"mod_sub";"u256_sub";"u256_lt";"u256_add_carry";"mod_half";"u256_is_zero";"modinv_bin";
"fq_inv";"is_zero_bytes";"fq_poly_deg"].
Local Example SF_ok:forallb(fun h=>forallb(fun f=>memb f SF)(callees(bodyof h)))SF=true /\forallb(fun h=>forallb nost(subs(bodyof h)))SF=true.
Proof. vm_compute;split;reflexivity. Qed.
Lemma storefree_writes {F} g(en:state 64 F) c:code en=guest_table ->memb g SF=true ->table_writes_separate(bodyof g)en c.
Proof.
intros Code Ig;destruct SF_ok as(Cl & Ns).
assert(Ns':forall h p,In h SF ->In p(subs(bodyof h)) ->nost p=true)
by(intros h p Ih Ip;exact(proj1(forallb_forall _ _)(proj1(forallb_forall _ _)Ns h Ih)p Ip)).
assert(Cl':forall h f,In h SF ->In f(callees(bodyof h)) ->In f SF)
by(intros h f Ih If;exact(memb_in f SF(proj1(forallb_forall _ _)(proj1(forallb_forall _ _)Cl h Ih)f If))).
pose proof(memb_in g SF Ig)as Ig'.
assert(Scope:forall p(s:state 64 F),reached(bodyof g)en p s ->exists h,In h SF /\In p(subs(bodyof h))).
{ intros p s R;destruct(reached_closure(bodyof g)en SF Code(fun f I=>Cl' g f Ig' I)Cl' p s R)as[L|X];[exists g;split;[exact Ig'|exact(lreach_sub _ _ _ _ L)]|exact X]. }
split.
- intros de dv s dst v R;destruct(Scope _ _ R)as(h & Ih & Ip);pose proof(Ns' h _ Ih Ip)as N;discriminate N.
- intros de dv s dst R;destruct(Scope _ _ R)as(h & Ih & Ip);pose proof(Ns' h _ Ih Ip)as N;discriminate N.
Qed.
Lemma storefree_call {F}(s:state 64 F) f args bd ls rt c:code s=guest_table ->Qz81.entry_call s f args bd ls rt ->memb f SF=true ->
table_writes_separate bd(set_locals ls(dec_clock s))c.
Proof. intros C En M;rewrite(entry_body s f args bd ls rt C En);exact(storefree_writes f(set_locals ls(dec_clock s))c C M). Qed.
Lemma call_ret_none {F} k f args(s u:state 64 F):evaluate(panLang.Call(Some(Some(Local,k),None))f args,s)=(None,u) ->
exists v z,is_valid_value s Local k v=true /\u=set_var k v(set_locals(locals s)z).
Proof.
intro E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
destruct(extra.OPT_MMAP _ _)as[vs|];[|discriminate E].
destruct(lookup_code _ _ _)as[[b[ls rt]]|];[|discriminate E].
destruct(clock s=?0);[discriminate E|];rewrite fix_clock_evaluate in E.
destruct(evaluate(b,_))as[o z].
destruct o as[[| | | |v|tag exn|ev']|];try discriminate E.
destruct(negb _)in E;[discriminate E|].
destruct(is_valid_value _ _ _ _)eqn:Vv;[injection E as <-;exists v,z;split;[exact Vv|reflexivity]|discriminate E].
Qed.
Lemma comb4_len(v:panSem.v 64):shape_of v=Comb[One;One;One;One] ->length(flatten v)=4%nat.
Proof.
destruct v as[wl|vs|nm vs];cbn;try discriminate;intro Q;injection Q as Q.
destruct vs as[|a[|b[|c[|d[|e r]]]]];cbn in Q;try discriminate Q;injection Q as Qa Qb Qc Qd.
cbn;rewrite !length_app,(one_flatten a Qa),(one_flatten b Qb),(one_flatten c Qc),(one_flatten d Qd);reflexivity.
Qed.
Lemma w2n_mul_small(a b:word 64):w2n a*w2n b<dimword 64 ->w2n(a*b)%w=w2n a*w2n b.
Proof. intro B;unfold word_mul;rewrite w2n_n2w;apply N.mod_small,B. Qed.
(* fq_poly_submul(a,b,q,s,db): a[(s+i)] -= q*b[i] for i<=db; with s+db<=12 every store stays in [a,a+416). *)
Definition c4:shape:=Comb[One;One;One;One].
Definition smAddr:exp 64:=Op asm.Add[kv "a";Panop Mul[Op asm.Add[kv "s";kv "i"];panLang.Const(n2w 32)]].
Definition smWB:prog 64:=Dec(strlit "bi")c4(panLang.Load c4(Op asm.Add[kv "b";Panop Mul[kv "i";panLang.Const(n2w 32)]]))
(DecCall(strlit "p")c4(strlit "fq_mul")[kv "q";kv "bi"]
(Dec(strlit "ai")c4(panLang.Load c4 smAddr)
(Seq(panLang.Call(Some(Some(Local,strlit "ai"),None))(strlit "fq_sub")[kv "ai";kv "p"])
(Seq(panLang.Store smAddr(kv "ai"))(Assign Local(strlit "i")(Op asm.Add[kv "i";panLang.Const(n2w 1)])))))).
Definition smW:prog 64:=While(Cmp asm.NotLower(kv "db")(kv "i"))smWB.
Definition smB:prog 64:=Dec(strlit "i")One(panLang.Const(n2w 0))(Seq smW(panLang.Return(panLang.Const(n2w 0)))).
Lemma sm_eq:function_body guestFn_fq_poly_submul=smB.
Proof. reflexivity. Qed.
Definition inbody(q:prog 64):bool:=match q with While _ _|panLang.Return _=>false |Dec x _ _ _=>negb(bool_decide(x=strlit "i")) |Seq(While _ _)_=>false |_=>true end.
Definition inai(q:prog 64):bool:=match q with Seq(panLang.Call _ _ _)_|panLang.Call _ _ _|Seq(panLang.Store _ _)_|panLang.Store _ _|Assign _ _ _=>true |_=>false end.
Definition SMI {F}(dbw:word 64)(q:prog 64)(u:state 64 F):=
(inbody q=true ->exists iw,FLOOKUP(locals u)(strlit "i")=Some(ValWord iw) /\w2n iw<=w2n dbw) /\
(inai q=true ->forall v,FLOOKUP(locals u)(strlit "ai")=Some v ->shape_of v=c4).
Lemma SMI_tr {F} dbw p q(s u:state 64 F):implb(inbody q)(inbody p)=true ->implb(inai q)(inai p)=true ->
FLOOKUP(locals u)(strlit "i")=FLOOKUP(locals s)(strlit "i") ->FLOOKUP(locals u)(strlit "ai")=FLOOKUP(locals s)(strlit "ai") ->SMI dbw p s ->SMI dbw q u.
Proof.
intros B1 B2 Ei Ea(H1 & H2);split.
- intro Q;rewrite Q in B1;cbn in B1;rewrite Ei;exact(H1 B1).
- intro Q;rewrite Q in B2;cbn in B2;rewrite Ea;exact(H2 B2).
Qed.
Lemma SMI_vac {F} dbw q(u:state 64 F):inbody q=false ->inai q=false ->SMI dbw q u.
Proof. intros B1 B2;split;intro Q;congruence. Qed.
Lemma SMI_wbody {F} dbw q(s:state 64 F) w:eval s(Cmp asm.NotLower(kv "db")(kv "i"))=Some(ValWord w) ->w<>n2w 0 ->
FLOOKUP(locals s)(strlit "db")=Some(ValWord dbw) ->inai q=false ->SMI dbw q(dec_clock s).
Proof.
intros Gv Nz Ld Ai;split;[|intro Q;congruence];intros _.
destruct(cmp_words _ _ _ _ _ Gv)as(a & b & La & Lb);rewrite Ld in La;injection La as <-.
rewrite(cmp_eval _ _ _ _ dbw b Ld Lb)in Gv;injection Gv as Gv.
pose proof(cmp_true asm.NotLower dbw b w Gv Nz)as Tr;cbn[asm.word_cmp]in Tr;apply negb_true_iff in Tr.
exists b;split;[exact Lb|].
destruct(N.le_gt_cases(w2n b)(w2n dbw))as[L|L];[exact L|apply(proj2(WORD_LO dbw b))in L;rewrite L in Tr;discriminate Tr].
Qed.
Lemma SMI_decai {F} dbw p q(s:state 64 F) val:c4=shape_of val ->implb(inbody q)(inbody p)=true ->SMI dbw p s ->SMI dbw q(set_var(strlit "ai")val s).
Proof.
intros Sh B1(H1 & _);split.
- intro Q;rewrite Q in B1;cbn in B1;rewrite setv_other by discriminate;exact(H1 B1).
- intros _;rewrite setv_here;intros v E;injection E as <-;symmetry;exact Sh.
Qed.
Lemma SMI_subret {F} dbw p q(s u:state 64 F) f args:evaluate(panLang.Call(Some(Some(Local,strlit "ai"),None))f args,s)=(None,u) ->
implb(inbody q)(inbody p)=true ->implb(inai q)(inai p)=true ->SMI dbw p s ->SMI dbw q u.
Proof.
intros E B1 B2(H1 & H2);destruct(call_ret_none _ _ _ _ _ E)as(v & z & Vv & ->);split.
- intro Q;rewrite Q in B1;cbn in B1;rewrite setv_other by discriminate;exact(H1 B1).
- intro Q;rewrite Q in B2;cbn in B2;rewrite setv_here;intros v' E';injection E' as <-.
unfold is_valid_value,lookup_kvar in Vv;destruct(FLOOKUP(locals s)(strlit "ai"))as[w|]eqn:La;[|discriminate Vv].
apply bool_decide_spec in Vv;rewrite Vv;exact(H2 B2 w eq_refl).
Qed.
Lemma sm_inv {F}(en:state 64 F) dbw q u:FLOOKUP(locals en)(strlit "db")=Some(ValWord dbw) ->lreach smB en q u ->SMI dbw q u.
Proof.
intros Ld R;induction R as[|p s q u R IH L];[exact(SMI_vac dbw smB en ltac:(vm_compute;reflexivity)ltac:(vm_compute;reflexivity))|].
pose proof(lreach_lkeep(strlit "db")smB en p s ltac:(vm_compute;reflexivity)R)as Lds;rewrite Ld in Lds.
pose proof(lreach_sub _ _ _ _ R)as I;cbv[smB smW smWB smAddr c4 kv Qz1218.subs app]in I.
repeat(destruct I as[<-|I];[inversion L;subst|]);[..|destruct I].
all:first[
refine(SMI_vac dbw _ _ _ _);vm_compute;reflexivity
|match goal with Hx:evaluate(panLang.Call(Some(Some _,None))_ _,_)=(None,_) |- _=>refine(SMI_subret dbw _ _ _ _ _ _ Hx _ _ IH);vm_compute;reflexivity end
|match goal with Gx:eval _(Cmp asm.NotLower _ _)=Some(ValWord _),Nx:_<>n2w 0 |- _=>refine(SMI_wbody dbw _ _ _ Gx Nx Lds _);vm_compute;reflexivity end
|match goal with Sx:Comb _=shape_of _ |- SMI _ _(set_var(strlit "ai")_ _)=>refine(SMI_decai dbw _ _ _ _ Sx _ IH);vm_compute;reflexivity end
|match goal with Hx:evaluate(?pp,_)=(None,_) |- _=>
pose proof(keeps_local_sound(strlit "i")(pp,_)eq_refl None _ Hx(or_introl eq_refl))as K1;
pose proof(keeps_local_sound(strlit "ai")(pp,_)eq_refl None _ Hx(or_introl eq_refl))as K2;
refine(SMI_tr dbw _ _ _ _ _ _ K1 K2 IH);vm_compute;reflexivity end
|refine(SMI_tr dbw _ _ _ _ _ _ _ _ IH);[vm_compute;reflexivity|vm_compute;reflexivity|
first[reflexivity|rewrite setv_other by discriminate;reflexivity]|first[reflexivity|rewrite setv_other by discriminate;reflexivity]]].
Qed.
Definition isWsm(f:funname):bool:=bool_decide(f=strlit "fq_mul") ||bool_decide(f=strlit "fq_sub").
Lemma sm_act {F}(en:state 64 F) b0 e0 q u:act isWsm smB en b0 e0 q u ->lreach smB en q u.
Proof.
induction 1 as[q u R|b0 e0 p s f args bd ls rt q u A IH Here Wf En R];[exact R|exfalso].
pose proof(calls_callees _ _ _ _(lreach_sub _ _ _ _ IH)Here)as Ic.
assert(Cl:forallb isWsm(Qz1218.callees smB)=true)by(vm_compute;reflexivity).
rewrite forallb_forall in Cl;rewrite(Cl f Ic)in Wf;discriminate Wf.
Qed.
Theorem submul_body_writes {F}(en:state 64 F)(aw sw dbw c:word 64):code en=guest_table ->
FLOOKUP(locals en)(strlit "a")=Some(ValWord aw) ->FLOOKUP(locals en)(strlit "s")=Some(ValWord sw) ->FLOOKUP(locals en)(strlit "db")=Some(ValWord dbw) ->
w2n sw+w2n dbw<=12 ->w2n aw+416<=scratchStart ->scratchStart<=w2n c ->table_writes_separate(function_body guestFn_fq_poly_submul)en c.
Proof.
intros Ce La Ls Ld B12 Ra Hc;rewrite sm_eq.
pose proof ProofBatch0082.Qz1bc0.scratch_room2 as Hd0.
apply(act_writes_separate isWsm smB en c).
- intros b0 e0 de dv s dst v A D V;pose proof(sm_act en _ _ _ _ A)as R.
pose proof(sm_inv en dbw _ _ Ld R)as(H1 & H2).
pose proof(lreach_lkeep(strlit "a")smB en _ s ltac:(vm_compute;reflexivity)R)as Las;rewrite La in Las.
pose proof(lreach_lkeep(strlit "s")smB en _ s ltac:(vm_compute;reflexivity)R)as Lss;rewrite Ls in Lss.
pose proof(lreach_sub _ _ _ _ R)as I;cbv[smB smW smWB smAddr c4 kv Qz1218.subs app]in I.
repeat(destruct I as[E|I];[first[discriminate E|injection E as <- <-]|]);[..|destruct I].
destruct(H1 eq_refl)as(iw & Li & Bi).
cbn[eval]in V;pose proof(comb4_len v(H2 eq_refl v V))as Lv.
cbn[eval extra.OPT_MMAP]in D;rewrite Las,Lss,Li in D;cbn in D;rewrite ?(proj1 WORD_ADD_0)in D;injection D as <-.
assert(A1:w2n(sw+iw)%w=w2n sw+w2n iw)by(rewrite wadd;[reflexivity|unfold scratchStart in *;change(dimword 64)with 18446744073709551616;lia]).
assert(A2:w2n((sw+iw)*n2w 32)%w=(w2n sw+w2n iw)*32)by(rewrite w2n_mul_small;rewrite A1;change(w2n(n2w 32:word 64))with 32;
[reflexivity|change(dimword 64)with 18446744073709551616;lia]).
apply outside_misses;rewrite Lv;(rewrite wadd;[rewrite A2|rewrite A2;unfold scratchStart in *;change(dimword 64)with 18446744073709551616;lia]);
[unfold scratchStart in *;change(dimword 64)with 18446744073709551616;lia|right;lia].
- intros b0 e0 de dv s dst A D;exfalso;pose proof(lreach_sub _ _ _ _(sm_act en _ _ _ _ A))as I;
cbv[smB smW smWB smAddr c4 kv Qz1218.subs app]in I;repeat(destruct I as[I|I];[discriminate I|]);destruct I.
- intros b0 e0 p s f args bd ls rt A Here Wf En.
pose proof(path_code _ _ Ce _ _(act_reached _ _ _ _ _ _ _ A))as Cs.
refine(storefree_call s f args bd ls rt c Cs En _).
unfold isWsm in Wf;apply orb_true_iff in Wf as[Q|Q];apply bool_decide_spec in Q;subst f;vm_compute;reflexivity.
Qed.
Example sm_decl:FLOOKUP guest_table(strlit "fq_poly_submul")=Some([(strlit "a",One);(strlit "b",One);(strlit "q",c4);(strlit "s",One);(strlit "db",One)],
(function_body guestFn_fq_poly_submul,One)).
Proof. vm_compute;reflexivity. Qed.
(* At a call site fq_poly_submul(a,b,q,s,db): a+416 at or below scratchStart and s+db<=12. *)
Theorem submul_writes {F}(s:state 64 F) args bd ls rt c:code s=guest_table ->Qz81.entry_call s(strlit "fq_poly_submul")args bd ls rt ->
forall ea es edb aw sw dbw,nth_error args 0=Some ea ->nth_error args 3=Some es ->nth_error args 4=Some edb ->
eval s ea=Some(ValWord aw) ->eval s es=Some(ValWord sw) ->eval s edb=Some(ValWord dbw) ->
w2n sw+w2n dbw<=12 ->w2n aw+416<=scratchStart ->scratchStart<=w2n c ->table_writes_separate bd(set_locals ls(dec_clock s))c.
Proof.
intros C En ea es edb aw sw dbw N0 N3 N4 Ea Es Ed B12 Ra Hc.
destruct(checked_scalar_call_argument s _ args bd ls rt _ _ _ 0%nat(strlit "a")ea C En sm_decl eq_refl N0)as(p & -> & Ep & Hp).
rewrite Ea in Ep;injection Ep as <-.
destruct(checked_scalar_call_argument s _ args _ ls rt _ _ _ 3%nat(strlit "s")es C En sm_decl eq_refl N3)as(p3 & _ & Ep3 & Hp3).
rewrite Es in Ep3;injection Ep3 as <-.
destruct(checked_scalar_call_argument s _ args _ ls rt _ _ _ 4%nat(strlit "db")edb C En sm_decl eq_refl N4)as(p4 & _ & Ep4 & Hp4).
rewrite Ed in Ep4;injection Ep4 as <-.
exact(submul_body_writes(set_locals ls(dec_clock s))aw sw dbw c(C:code(set_locals ls(dec_clock s))=guest_table)Hp Hp3 Hp4 B12 Ra Hc).
Qed.
End Qz1ca4.

Module Qz1ca5.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz3 Qz5 Qz1 Qz2c8 Qz2b5 Qz17b Qz2c Qz899 Qz8b0 Qz378 Qz101d Qzde Qz4a Qzd4 Qz8b1 Qz8b5 Qz1bd Qz1da Qz1a9 Qz1b3 Qz81 Qz54.
Open Scope N_scope.
Import Parameters.
Import Qzd65 Qzd66 Qzddd Qz18 ProtectedGlobal Qz159 Qze3.
Import Qzdde Qz3c8.
Import Qze66 Qz4c0 Qz4b7 Qzd4 Qz4a.
Import Qze67 Qze6a Qze68 Qz479 Qz31e Qze50 Qzdf7 Qz2ac Qze1.
Import Qze6b Qz2ee Qz2c2 Qz1a9 Qze65 Qz10 Qzc Qz477.
Import Qze72 Qze6f.
Import Qzfc7 Qz4c4 Qz4c6 Qze73 Qz8b6 Qz2c8 Qz2b5 Qze71 Qze6c Qzf24 Qz60f Qzfd3 RunInvCont Qzfcc Qzfaf Qzf98 Qzfa1.
Import SiteEm Qzfd4 Qzfd1 Qz459 Qz458 Qz45c Qze82 Qz318 Qze78 Qzfd6 PlacedSites Qze8f HandlerFam3 Qze8e Qzfd7 Qz17c Qzfc8 CoreSites2 Qzfa3 Qzfc3 Qze7a Qze7e Qze7d Qz1a8 Qzfc9 Qzfca Qze89 Qz473 Qz4f Qz63 Qz67 Qz2ef Qz4f9 Qz1010 Qzfb5 Qzfb4 Qzea Qzfab Qz8c Qz18e Qz190 Qz120 Qz4f5 Qzfbd Qzfbe Qzfbb Qzfbc Qz173 Qz55 Qzf9f Qzdd Qzdb Qzf9e Qzfa9 Qz149 Qz3d2 Qze77 Qz68 Qz1011 Qz1018 Qz1019 Qz101a Qz101c Qz418 Qz416 Qz414 Qz7 Qz378 Qz101d Qzfbf Qz1017 Qz17d Qz9d Qz100e Qz100f Qzfd5 Qzfcf CoreSites3 Qz4d Qz1c6 Qz100d Qz17b Qz101e Qz17a Qz97d Qz101f Qz1020 Qz1021 Qzc14 Qze79 Qz1022 Qz1024 Qz1211.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import Qze7d Qze83.
Import Qze7a Qz1bbf Qz123d Qzbcd Qz623.
Import Qz1bc0 Qz1bc1 Qz122d Qz1960 Qz1220 Qz18 Qz1210 Qz1239 Qz123b Qz1024 Qz1adb Qz1203 Qzfc0 Qz318 Qz1211 Qz1212.
Import Qz1961 Qz1230 Qz1221 Qz1218 Qz101e Qzfbb Qz1010 Qz101d Qz2b5 Qz122f Qz1bc7 Qz120d Qz4d Qzc14 Qz389 Qz101f Qz42 Qz1ca4 Qz1bc6 Qz100f.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate dispatcher.
Import Qz1c88.
Theorem submul_body_apart {F}(en:state 64 F)(aw sw dbw c:word 64):code en=guest_table ->
FLOOKUP(locals en)(strlit "a")=Some(ValWord aw) ->FLOOKUP(locals en)(strlit "s")=Some(ValWord sw) ->FLOOKUP(locals en)(strlit "db")=Some(ValWord dbw) ->
w2n sw+w2n dbw<=12 ->apart_span c scratchStart aw 416 ->table_writes_separate(function_body guestFn_fq_poly_submul)en c.
Proof.
intros Ce La Ls Ld B12 (Ra & Gap);rewrite sm_eq.
pose proof ProofBatch0082.Qz1bc0.scratch_room2 as Hd0.
apply(act_writes_separate isWsm smB en c).
- intros b0 e0 de dv s dst v A D V;pose proof(sm_act en _ _ _ _ A)as R.
pose proof(sm_inv en dbw _ _ Ld R)as(H1 & H2).
pose proof(lreach_lkeep(strlit "a")smB en _ s ltac:(vm_compute;reflexivity)R)as Las;rewrite La in Las.
pose proof(lreach_lkeep(strlit "s")smB en _ s ltac:(vm_compute;reflexivity)R)as Lss;rewrite Ls in Lss.
pose proof(lreach_sub _ _ _ _ R)as I;cbv[smB smW smWB smAddr c4 kv Qz1218.subs app]in I.
repeat(destruct I as[E|I];[first[discriminate E|injection E as <- <-]|]);[..|destruct I].
destruct(H1 eq_refl)as(iw & Li & Bi).
cbn[eval]in V;pose proof(comb4_len v(H2 eq_refl v V))as Lv.
cbn[eval extra.OPT_MMAP]in D;rewrite Las,Lss,Li in D;cbn in D;rewrite ?(proj1 WORD_ADD_0)in D;injection D as <-.
assert(A1:w2n(sw+iw)%w=w2n sw+w2n iw)by(rewrite wadd;[reflexivity|unfold scratchStart in *;change(dimword 64)with 18446744073709551616;lia]).
assert(A2:w2n((sw+iw)*n2w 32)%w=(w2n sw+w2n iw)*32)by(rewrite w2n_mul_small;rewrite A1;change(w2n(n2w 32:word 64))with 32;
[reflexivity|change(dimword 64)with 18446744073709551616;lia]).
apply outside_misses;rewrite Lv;(rewrite wadd;[rewrite A2|rewrite A2;unfold scratchStart in *;change(dimword 64)with 18446744073709551616;lia]);
[unfold scratchStart in *;change(dimword 64)with 18446744073709551616;lia|lia].
- intros b0 e0 de dv s dst A D;exfalso;pose proof(lreach_sub _ _ _ _(sm_act en _ _ _ _ A))as I;
cbv[smB smW smWB smAddr c4 kv Qz1218.subs app]in I;repeat(destruct I as[I|I];[discriminate I|]);destruct I.
- intros b0 e0 p s f args bd ls rt A Here Wf En.
pose proof(path_code _ _ Ce _ _(act_reached _ _ _ _ _ _ _ A))as Cs.
refine(storefree_call s f args bd ls rt c Cs En _).
unfold isWsm in Wf;apply orb_true_iff in Wf as[Q|Q];apply bool_decide_spec in Q;subst f;vm_compute;reflexivity.
Qed.
Example sm_decl:FLOOKUP guest_table(strlit "fq_poly_submul")=Some([(strlit "a",One);(strlit "b",One);(strlit "q",c4);(strlit "s",One);(strlit "db",One)],
(function_body guestFn_fq_poly_submul,One)).
Proof. vm_compute;reflexivity. Qed.
(* At a call site fq_poly_submul(a,b,q,s,db): a+416 at or below scratchStart and s+db<=12. *)
Theorem submul_apart {F}(s:state 64 F) args bd ls rt c:code s=guest_table ->Qz81.entry_call s(strlit "fq_poly_submul")args bd ls rt ->
forall ea es edb aw sw dbw,nth_error args 0=Some ea ->nth_error args 3=Some es ->nth_error args 4=Some edb ->
eval s ea=Some(ValWord aw) ->eval s es=Some(ValWord sw) ->eval s edb=Some(ValWord dbw) ->
w2n sw+w2n dbw<=12 ->apart_span c scratchStart aw 416 ->table_writes_separate bd(set_locals ls(dec_clock s))c.
Proof.
intros C En ea es edb aw sw dbw N0 N3 N4 Ea Es Ed B12 Ra.
destruct(checked_scalar_call_argument s _ args bd ls rt _ _ _ 0%nat(strlit "a")ea C En sm_decl eq_refl N0)as(p & -> & Ep & Hp).
rewrite Ea in Ep;injection Ep as <-.
destruct(checked_scalar_call_argument s _ args _ ls rt _ _ _ 3%nat(strlit "s")es C En sm_decl eq_refl N3)as(p3 & _ & Ep3 & Hp3).
rewrite Es in Ep3;injection Ep3 as <-.
destruct(checked_scalar_call_argument s _ args _ ls rt _ _ _ 4%nat(strlit "db")edb C En sm_decl eq_refl N4)as(p4 & _ & Ep4 & Hp4).
rewrite Ed in Ep4;injection Ep4 as <-.
exact(submul_body_apart(set_locals ls(dec_clock s))aw sw dbw c(C:code(set_locals ls(dec_clock s))=guest_table)Hp Hp3 Hp4 B12 Ra).
Qed.
End Qz1ca5.

Module Qz1ca6.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz3 Qz5 Qz1 Qz2c8 Qz2b5 Qz17b Qz2c Qz899 Qz8b0 Qz378 Qz101d Qzde Qz4a Qzd4 Qz8b1 Qz8b5 Qz1bd Qz1da Qz1a9 Qz1b3 Qz81 Qz54.
Open Scope N_scope.
Import Parameters.
Import Qzd65 Qzd66 Qzddd Qz18 ProtectedGlobal Qz159 Qze3.
Import Qzdde Qz3c8.
Import Qze66 Qz4c0 Qz4b7 Qzd4 Qz4a.
Import Qze67 Qze6a Qze68 Qz479 Qz31e Qze50 Qzdf7 Qz2ac Qze1.
Import Qze6b Qz2ee Qz2c2 Qz1a9 Qze65 Qz10 Qzc Qz477.
Import Qze72 Qze6f.
Import Qzfc7 Qz4c4 Qz4c6 Qze73 Qz8b6 Qz2c8 Qz2b5 Qze71 Qze6c Qzf24 Qz60f Qzfd3 RunInvCont Qzfcc Qzfaf Qzf98 Qzfa1.
Import SiteEm Qzfd4 Qzfd1 Qz459 Qz458 Qz45c Qze82 Qz318 Qze78 Qzfd6 PlacedSites Qze8f HandlerFam3 Qze8e Qzfd7 Qz17c Qzfc8 CoreSites2 Qzfa3 Qzfc3 Qze7a Qze7e Qze7d Qz1a8 Qzfc9 Qzfca Qze89 Qz473 Qz4f Qz63 Qz67 Qz2ef Qz4f9 Qz1010 Qzfb5 Qzfb4 Qzea Qzfab Qz8c Qz18e Qz190 Qz120 Qz4f5 Qzfbd Qzfbe Qzfbb Qzfbc Qz173 Qz55 Qzf9f Qzdd Qzdb Qzf9e Qzfa9 Qz149 Qz3d2 Qze77 Qz68 Qz1011 Qz1018 Qz1019 Qz101a Qz101c Qz418 Qz416 Qz414 Qz7 Qz378 Qz101d Qzfbf Qz1017 Qz17d Qz9d Qz100e Qz100f Qzfd5 Qzfcf CoreSites3 Qz4d Qz1c6 Qz100d Qz17b Qz101e Qz17a Qz97d Qz101f Qz1020 Qz1021 Qzc14 Qze79 Qz1022 Qz1024 Qz1211.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import Qze7d Qze83.
Import Qze7a Qz1bbf Qz123d Qzbcd Qz623.
Import Qz1bc0 Qz1bc1 Qz122d Qz1960 Qz1220 Qz18 Qz1210 Qz1239 Qz123b Qz1024 Qz1adb Qz1203 Qzfc0 Qz318 Qz1211 Qz1212.
Import Qz1961 Qz1230 Qz1221 Qz1218 Qz101e Qzfbb Qz1010 Qz101d Qz2b5 Qz122f Qz1bc7 Qz120d Qz4d Qzc14 Qz389 Qz101f Qz42 Qz1ca4 Qz1bc6 Qz100f.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate dispatcher.
Import Qz1c88 Qz1ca5 Qz100c Qze8d.
Section Protected.
Variable c:word 64.
(* The pointer group carries a separated span at every swap and allocation.
   The caller supplies the same guarantee for the result destination. *)
(* fq12_inv's loop-carried locals: the swapped polynomial pointers keep room 416, the degrees d0/d1 stay in [0,12] or -1.
   vframed checks that a program assigns these locals only by copies within the pointer group or from fq_poly_deg(_,13). *)
Definition Gv:=map strlit["r0";"r1";"s0";"s1";"q";"tmp";"t"].
Definition Dv:=map strlit["d0";"d1"].
Definition inG(x:varname):bool:=existsb(fun g=>bool_decide(g=x))Gv.
Definition inD(x:varname):bool:=existsb(fun g=>bool_decide(g=x))Dv.
Definition Cv:=map strlit["cf";"ri"].
Definition inC(x:varname):bool:=existsb(fun g=>bool_decide(g=x))Cv.
Definition is_c4(sh:shape):bool:=match sh with Comb[One;One;One;One]=>true |_=>false end.
Definition degv(v:panSem.v 64):=exists w,v=ValWord w /\(w2n w<=12 \/w=(n2w 0-n2w 1)%w).
Definition roomv(v:panSem.v 64):=exists p,v=ValWord p /\apart_span c scratchStart p 416.
Definition good(x:varname)(v:panSem.v 64):=(inG x=true ->roomv v) /\(inD x=true ->degv v) /\(inC x=true ->shape_of v=Comb[One;One;One;One]).
Definition VInv {F}(s:state 64 F):=forall x v,FLOOKUP(locals s)x=Some v ->good x v.
Definition vcons(x:varname):bool:=inG x||inD x||inC x.
Definition degcall(f:funname)(args:list(exp 64)):bool:=bool_decide(f=strlit "fq_poly_deg") &&
match args with [_;panLang.Const k]=>w2n k=?13 |_=>false end.
Definition copyok(x:varname)(e:exp 64):bool:=match e with Var Local y=>inG x && inG y |_=>false end.
Fixpoint vframed(p:prog 64):bool:=match p with
| Assign Local x e=>if vcons x then copyok x e else true
| Dec x _ e b=>(if vcons x then copyok x e else true) && vframed b
| DecCall x sh f args b=>(if vcons x then(inD x && degcall f args) ||(inC x && is_c4 sh) else true) && vframed b
| While _ b=>vframed b
| Seq a b|If _ a b=>vframed a && vframed b
| panLang.Call(Some(None,None))_ _=>true
| panLang.Call(Some(Some(Local,x),None))f args=>if vcons x then inD x && degcall f args else true
| panLang.Return _|panLang.Skip|panLang.Store _ _|StoreByte _ _|panLang.Break|panLang.Continue=>true
| _=>false end.
Lemma good_free x v:vcons x=false ->good x v.
Proof. unfold vcons;intro N;apply orb_false_iff in N as(N & N3);apply orb_false_iff in N as(N1 & N2);split;[|split];intro Q;congruence. Qed.
Lemma VInv_set {F}(s:state 64 F) x v:VInv s ->good x v ->VInv(set_var x v s).
Proof.
intros I G y w;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[<-|N];[intros[= <-];exact G|exact(I y w)].
Qed.
Lemma VInv_restore {F}(s u:state 64 F) x:VInv s ->VInv u ->VInv(set_locals(res_var(locals u)(x,FLOOKUP(locals s)x))u).
Proof.
intros Is Iu y w;cbn[set_locals locals];rewrite FLOOKUP_pan_res_var_thm;destruct(decide _)as[Ex|N];[subst;exact(Is _ w)|exact(Iu y w)].
Qed.
Example pd_decl:FLOOKUP guest_table(strlit "fq_poly_deg")=Some([(strlit "a",One);(strlit "n",One)],(function_body guestFn_fq_poly_deg,One)).
Proof. vm_compute;reflexivity. Qed.
Lemma degcall_ret {F}(s:state 64 F) f args vs b ls sh v z:code s=guest_table ->degcall f args=true ->extra.OPT_MMAP(eval s)args=Some vs ->
lookup_code(code s)f vs=Some(b,(ls,sh)) ->clock s<>0 ->evaluate(b,set_locals ls(dec_clock s))=(Some(Return v),z) ->degv v.
Proof.
intros C D Av L Ck E;unfold degcall in D;apply andb_true_iff in D as(Df & Dk);apply bool_decide_spec in Df;subst f.
destruct args as[|a0[|k0[|x r]]];try discriminate Dk;destruct k0;try discriminate Dk;apply N.eqb_eq in Dk.
assert(En:Qz81.entry_call s(strlit "fq_poly_deg")[a0;panLang.Const w]b ls sh)by(exists vs;auto).
destruct(entry2 s _ _ _ _ _ vs b ls sh C pd_decl Av En)as(wa & wb & -> & -> & ->).
cbn in Av;destruct(eval s a0);[|discriminate Av];injection Av as _ <-.
assert(Ln:FLOOKUP(locals(set_locals(FEMPTY |++ list.ZIP([strlit "a";strlit "n"],[ValWord wa;ValWord w]))(dec_clock s)))(strlit "n")=Some(ValWord w))
by(cbn[set_locals locals];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(fq_poly_deg_ret _ _ w v Ln E)as(w' & -> & B);exists w';split;[reflexivity|destruct B as[B|B];[left;lia|right;exact B]].
Qed.
Definition vkeeps {F}(p:prog 64):=forall(s t:state 64 F) r,code s=guest_table ->evaluate(p,s)=(r,t) ->resumes r ->VInv s ->VInv t.
Lemma while_vkeeps {F} g b:@vkeeps F b ->@vkeeps F(While g b).
Proof.
intros body s;remember(clock s)as k;revert s Heqk;induction k as[k IH]using(well_founded_induction N.lt_wf_0).
intros s -> t r Cs E ok I0;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(eval s g)as[[[w]|xs|nm xs]|];try solve[injection E as <- <-;exact I0].
destruct(negb _);[|injection E as <- <-;exact I0].
destruct(clock s=?0)eqn:Ck;[injection E as <- <-;contradiction|apply N.eqb_neq in Ck].
destruct(evaluate(b,dec_clock s))as[o u]eqn:B;pose proof(panSem.evaluate_clock _ _ _ _ B)as spent;cbn[clock set_clock dec_clock]in spent.
assert(Cu:code u=guest_table)by(rewrite(evaluate_code_invariant _ _ _ _ B);exact Cs).
destruct o as[res|];[destruct res|];try solve[injection E as <- <-;contradiction].
all:first[injection E as <- <-;exact(body(dec_clock s)_ _ Cs B Logic.I I0)|
exact(IH(clock u)ltac:(lia)u eq_refl t r Cu E ok(body(dec_clock s)_ _ Cs B Logic.I I0))].
Qed.
Lemma GD_disj x:inG x=true ->inD x=false /\inC x=false.
Proof. unfold inG,inD,inC;intro G;apply existsb_exists in G as(g & I & E);apply bool_decide_spec in E;subst x;repeat(destruct I as[<-|I];[split;vm_compute;reflexivity|]);destruct I. Qed.
Lemma D_disj x:inD x=true ->inG x=false /\inC x=false.
Proof. unfold inG,inD,inC;intro G;apply existsb_exists in G as(g & I & E);apply bool_decide_spec in E;subst x;repeat(destruct I as[<-|I];[split;vm_compute;reflexivity|]);destruct I. Qed.
Lemma C_disj x:inC x=true ->inG x=false /\inD x=false.
Proof. unfold inG,inD,inC;intro G;apply existsb_exists in G as(g & I & E);apply bool_decide_spec in E;subst x;repeat(destruct I as[<-|I];[split;vm_compute;reflexivity|]);destruct I. Qed.
Lemma copy_good {F}(st:state 64 F) x e val:VInv st ->copyok x e=true ->eval st e=Some val ->good x val.
Proof.
intros I C E;destruct e;try discriminate C;destruct v;try discriminate C;apply andb_true_iff in C as(Gx & Gy).
cbn[eval]in E;destruct(I _ _ E)as(R & _);destruct(GD_disj _ Gx)as(Dx & Cx);split;[intros _;exact(R Gy)|split;intro D;congruence].
Qed.
Lemma assign_good {F}(st:state 64 F) x e val:VInv st ->(if vcons x then copyok x e else true)=true ->eval st e=Some val ->good x val.
Proof. intros I C E;destruct(vcons x)eqn:V;[exact(copy_good st x e val I C E)|exact(good_free x val V)]. Qed.
Lemma ret_good {F}(st:state 64 F) x f args vs b ls sh v z:code st=guest_table ->(if vcons x then inD x && degcall f args else true)=true ->
extra.OPT_MMAP(eval st)args=Some vs ->lookup_code(code st)f vs=Some(b,(ls,sh)) ->clock st<>0 ->
evaluate(b,set_locals ls(dec_clock st))=(Some(Return v),z) ->good x v.
Proof.
intros Cs C Av L Ck E;destruct(vcons x)eqn:V;[|exact(good_free x v V)].
apply andb_true_iff in C as(Dx & Dc);destruct(D_disj _ Dx)as(Gx & Cx).
split;[intro G;congruence|split;[intros _;exact(degcall_ret st f args vs b ls sh v z Cs Dc Av L Ck E)|intro Q;congruence]].
Qed.
Lemma c4_eq sh:is_c4 sh=true ->sh=Comb[One;One;One;One].
Proof. unfold is_c4;intro S;repeat match type of S with context[match ?y with _=>_ end]=>destruct y end;try discriminate S;reflexivity. Qed.
Lemma dret_good {F}(st:state 64 F) x shd f args vs b ls sh v z:code st=guest_table ->
(if vcons x then(inD x && degcall f args) ||(inC x && is_c4 shd) else true)=true ->shape_of v=shd ->
extra.OPT_MMAP(eval st)args=Some vs ->lookup_code(code st)f vs=Some(b,(ls,sh)) ->clock st<>0 ->
evaluate(b,set_locals ls(dec_clock st))=(Some(Return v),z) ->good x v.
Proof.
intros Cs C Sh Av L Ck E;destruct(vcons x)eqn:V;[|exact(good_free x v V)].
apply orb_true_iff in C as[C|C].
- apply(ret_good st x f args vs b ls sh v z Cs);[rewrite V;exact C|exact Av|exact L|exact Ck|exact E].
- apply andb_true_iff in C as(Cx & S4);destruct(C_disj _ Cx)as(Gx & Dx).
split;[intro G;congruence|split;[intro D;congruence|intros _;rewrite Sh;exact(c4_eq shd S4)]].
Qed.
Lemma vframed_sound {F} p:vframed p=true ->@vkeeps F p.
Proof.
induction p;intro Cv;try discriminate Cv;try solve[apply while_vkeeps,IHp,Cv].
all:intros st t r Cs E ok I0;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite ?fix_clock_evaluate in E.
all:try solve[repeat match type of E with context[match ?y with _=>_ end]=>destruct y in E end;injection E as <- <-;first[exact I0|contradiction]].
- (* Dec *) cbn[vframed]in Cv;apply andb_true_iff in Cv as(Ce & Cb).
destruct(eval st e)as[val|]eqn:V;[|injection E as <- <-;contradiction];destruct(bool_decide _);[|injection E as <- <-;contradiction].
destruct(evaluate(p,_))as[res u]eqn:B;injection E as <- <-.
apply(VInv_restore st u m I0).
exact(IHp Cb(set_var m val st)u res Cs B ok(VInv_set st m val I0(assign_good st m e val I0 Ce V))).
- (* Assign *) destruct(eval st e)as[val|]eqn:V;[|injection E as <- <-;contradiction];destruct(is_valid_value _ _ _ _);[|injection E as <- <-;contradiction].
injection E as <- <-;destruct v;[|discriminate Cv];cbn[set_kvar].
exact(VInv_set st m val I0(assign_good st m e val I0 Cv V)).
- (* Seq *) cbn[vframed]in Cv;apply andb_true_iff in Cv as(A & B);destruct(evaluate(p1,st))as[[res|]u]eqn:U.
+ injection E as <- <-;exact(IHp1 A _ _ _ Cs U ok I0).
+ assert(Cu:code u=guest_table)by(rewrite(evaluate_code_invariant _ _ _ _ U);exact Cs).
exact(IHp2 B _ _ _ Cu E ok(IHp1 A _ _ _ Cs U Logic.I I0)).
- (* If *) cbn[vframed]in Cv;apply andb_true_iff in Cv as(A & B);destruct(eval st e)as[[[w]|xs|nm xs]|];try solve[injection E as <- <-;contradiction].
destruct(negb _);[exact(IHp1 A _ _ _ Cs E ok I0)|exact(IHp2 B _ _ _ Cs E ok I0)].
- (* Call *) destruct o as[[[[kind x]|][handler|]]|];try destruct kind;try discriminate Cv.
all:destruct(extra.OPT_MMAP _ _)as[vs|]eqn:Av;[|injection E as <- <-;contradiction];destruct(lookup_code _ _ _)as[[b[ls sh]]|]eqn:L;[|injection E as <- <-;contradiction];
destruct(clock st=?0)eqn:Ck;[injection E as <- <-;contradiction|apply N.eqb_neq in Ck];rewrite fix_clock_evaluate in E;
destruct(evaluate(b,_))as[[res|]z]eqn:Rb;[destruct res|];try solve[injection E as <- <-;contradiction];
destruct(negb _);[injection E as <- <-;contradiction|].
+ destruct(is_valid_value _ _ _ _);[|injection E as <- <-;contradiction];injection E as <- <-;cbn[set_kvar].
exact(VInv_set _ _ _(I0:VInv(set_locals(locals st)z))(ret_good st _ _ _ vs b ls sh _ z Cs Cv Av L Ck Rb)).
+ injection E as <- <-;exact I0.
- (* DecCall *) cbn[vframed]in Cv;apply andb_true_iff in Cv as(Cx & Cb).
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:Av;[|injection E as <- <-;contradiction];destruct(lookup_code _ _ _)as[[b[ls sh]]|]eqn:L;[|injection E as <- <-;contradiction].
destruct(clock st=?0)eqn:Ck;[injection E as <- <-;contradiction|apply N.eqb_neq in Ck];rewrite fix_clock_evaluate in E.
destruct(evaluate(b,_))as[[res|]z]eqn:Rb;[destruct res|];try solve[injection E as <- <-;contradiction].
match type of E with context[if ?cc then _ else _]=>destruct cc eqn:Shc end;[|injection E as <- <-;contradiction];
assert(ShE:shape_of v=s)by(apply andb_true_iff in Shc as(S1 & _);apply bool_decide_spec in S1;exact S1);destruct(evaluate(p,_))as[o u]eqn:U;cbv beta iota zeta in E;injection E as <- <-.
assert(Cz:code z=guest_table)by(rewrite(evaluate_code_invariant _ _ _ _ Rb);exact Cs).
apply(VInv_restore st u _ I0).
refine(IHp Cb _ u o _ U ok _);[exact Cz|].
exact(VInv_set _ _ _(I0:VInv(set_locals(locals st)z))(dret_good st _ _ _ _ vs b ls sh _ z Cs Cx ShE Av L Ck Rb)).
Qed.
(* Signed comparisons on degrees. *)
Lemma msb_small(w:word 64):w2n w<=12 ->word_msb w=false.
Proof. intro B;rewrite word_msb_w2n;apply N.leb_gt;change(INT_MIN 64)with 9223372036854775808;lia. Qed.
Lemma lt_small(a b:word 64):w2n a<=12 ->w2n b<=12 ->(word_lt a b=true <->w2n a<w2n b).
Proof.
intros Ba Bb;rewrite(WORD_LT a b),(msb_small a Ba),(msb_small b Bb);split;[intros[(_ & L)|(Q & _)];[exact L|discriminate Q]|intro L;left;split;[reflexivity|exact L]].
Qed.
Lemma lt_m1_small(b:word 64):w2n b<=12 ->word_lt(n2w 0-n2w 1)b=true.
Proof. intro Bb;apply WORD_LT;right;rewrite(msb_small b Bb);split;[vm_compute;reflexivity|discriminate]. Qed.
Lemma nlt_small_m1(a:word 64):w2n a<=12 ->word_lt a(n2w 0-n2w 1)=false.
Proof.
intro Ba;destruct(word_lt a(n2w 0-n2w 1))eqn:L;[|reflexivity];exfalso.
apply WORD_LT in L;rewrite(msb_small a Ba)in L;destruct L as[(Q & _)|(Q & _)];[vm_compute in Q;discriminate Q|discriminate Q].
Qed.
(* d1 after the Break check (0 <s d1) lies in [1,12]. *)
Lemma deg_pos(w:word 64):degv(ValWord w) ->word_lt(n2w 0)w=true ->1<=w2n w<=12.
Proof.
intros(w' & Q & [B|M]) L;injection Q as <-.
- apply(lt_small(n2w 0)w ltac:(change(w2n(n2w 0:word 64))with 0;lia) B)in L;change(w2n(n2w 0:word 64))with 0 in L;lia.
- subst w;rewrite nlt_small_m1 in L;[discriminate L|change(w2n(n2w 0:word 64))with 0;lia].
Qed.
(* Inner loop guard d0 >=s d1 with d1 in [1,12]: d0 in [d1,12]. *)
Lemma deg_ge(w0 w1:word 64):degv(ValWord w0) ->1<=w2n w1<=12 ->word_lt w0 w1=false ->w2n w1<=w2n w0<=12.
Proof.
intros(w' & Q & [B|M]) B1 L;injection Q as <-.
- destruct(N.le_gt_cases(w2n w1)(w2n w0))as[G|G];[lia|apply(lt_small w0 w1 B ltac:(lia))in G;rewrite G in L;discriminate L].
- subst w0;rewrite(lt_m1_small w1 ltac:(lia))in L;discriminate L.
Qed.
(* fq12_inv's body and its node regions: A (after the Break test, d1 in [1,12]), B (inner loop body, d1<=d0<=12, cf a 4-word value),
   C (j loop body, j<=12), D (final loop body, i<12, ri a 4-word value). *)
Definition fqB:prog 64:=Eval cbv[function_body guestFn_fq12_inv] in function_body guestFn_fq12_inv.
Lemma fqB_eq:function_body guestFn_fq12_inv=fqB.
Proof. reflexivity. Qed.
Definition isv(e:exp 64)(x:string):bool:=match e with Var Local y=>bool_decide(y=strlit x) |_=>false end.
Definition baseis(e:exp 64)(x:string):bool:=match e with Op asm.Add(b::_)=>isv b x |_=>false end.
Definition callhead(f:funname)(args:list(exp 64))(g x:string):bool:=bool_decide(f=strlit g) &&match args with a::_=>isv a x |[]=>false end.
Definition fcls(q:prog 64):nat:=match q with
| DecCall x _ _ _ _=>if bool_decide(x=strlit "d0") then 1 else if bool_decide(x=strlit "linv") then 1 else
if bool_decide(x=strlit "cf") then 2 else if bool_decide(x=strlit "qz") then 3 else if bool_decide(x=strlit "ri") then 4 else 0
| Dec x _ _ _=>if bool_decide(x=strlit "lead") then 1 else if bool_decide(x=strlit "top") then 2 else
if bool_decide(x=strlit "qj") then 3 else if bool_decide(x=strlit "si") then 4 else 0
| Seq(panLang.Call _ f args)_=>if callhead f args "memzero" "q" then 1 else if callhead f args "fq_poly_submul" "r0" then 2 else 0
| panLang.Call _ f args=>if callhead f args "memzero" "q" then 1 else if callhead f args "fq_poly_submul" "r0" then 2 else
if callhead f args "fq_poly_submul" "tmp" then 3 else 0
| Seq(While(Cmp asm.NotLess _ _)_)_|While(Cmp asm.NotLess _ _)_=>1
| Seq(panLang.Store e _)_|panLang.Store e _=>if baseis e "q" then 2 else if baseis e "d" then 4 else 0
| Seq(If(Cmp asm.Equal(Var Local x)_)_ _)_|If(Cmp asm.Equal(Var Local x)_)_ _=>if bool_decide(x=strlit "qz") then 3 else 0
| _=>0 end.
Definition FA {F}(u:state 64 F):=exists w,FLOOKUP(locals u)(strlit "d1")=Some(ValWord w) /\1<=w2n w<=12.
Definition FB {F}(u:state 64 F):=exists w0 w1,FLOOKUP(locals u)(strlit "d0")=Some(ValWord w0) /\FLOOKUP(locals u)(strlit "d1")=Some(ValWord w1) /\
1<=w2n w1 /\w2n w1<=w2n w0 /\w2n w0<=12.
Definition FC {F}(u:state 64 F):=exists j,FLOOKUP(locals u)(strlit "j")=Some(ValWord j) /\w2n j<=12.
Definition FD {F}(u:state 64 F):=exists i,FLOOKUP(locals u)(strlit "i")=Some(ValWord i) /\w2n i<12.
Definition NI {F}(q:prog 64)(u:state 64 F):=VInv u /\(fcls q=1%nat ->FA u) /\(fcls q=2%nat ->FB u) /\(fcls q=3%nat ->FC u) /\(fcls q=4%nat ->FD u).
Definition ckeys(n:nat):list varname:=match n with 1%nat=>[strlit "d1"] |2%nat=>[strlit "d0";strlit "d1"] |3%nat=>[strlit "j"] |4%nat=>[strlit "i"] |_=>[] end.
Lemma NI_zero {F} q(u:state 64 F):fcls q=0%nat ->VInv u ->NI q u.
Proof. intros Z Iu;split;[exact Iu|rewrite Z;split;[intro N;discriminate N|split;[intro N;discriminate N|split;intro N;discriminate N]]]. Qed.
Lemma NI_same {F} p q(s u:state 64 F):fcls q=fcls p ->
(forall k,In k(ckeys(fcls q)) ->FLOOKUP(locals u)k=FLOOKUP(locals s)k) ->VInv u ->NI p s ->NI q u.
Proof.
intros Eq K Iu(_ & HA & HB & HC & HD);unfold NI;rewrite Eq in K|-*.
split;[exact Iu|split;[|split;[|split]]];intro N;rewrite N in K;cbn[ckeys]in K.
- destruct(HA N)as(w & L & B);exists w;rewrite(K _ ltac:(cbn;tauto));auto.
- destruct(HB N)as(w0 & w1 & L0 & L1 & B);exists w0,w1;rewrite(K(strlit "d0")ltac:(cbn;tauto)),(K(strlit "d1")ltac:(cbn;tauto));auto.
- destruct(HC N)as(w & L & B);exists w;rewrite(K _ ltac:(cbn;tauto));auto.
- destruct(HD N)as(w & L & B);exists w;rewrite(K _ ltac:(cbn;tauto));auto.
Qed.
Lemma NI_tr {F} p q(s u:state 64 F)(kk:bool):((fcls q=?0)%nat ||((fcls q=?fcls p)%nat && kk))=true ->
(kk=true ->forall k,In k(ckeys(fcls q)) ->FLOOKUP(locals u)k=FLOOKUP(locals s)k) ->VInv u ->NI p s ->NI q u.
Proof.
intros C K Iu H;apply orb_true_iff in C as[Z|C];[apply Nat.eqb_eq in Z;exact(NI_zero q u Z Iu)|].
apply andb_true_iff in C as(Eq & Kt);apply Nat.eqb_eq in Eq;exact(NI_same p q s u Eq(K Kt)Iu H).
Qed.
Lemma keys_kept_r {F} a(s u:state 64 F) r ks:forallb(fun k=>keeps_local k a)ks=true ->evaluate(a,s)=(r,u) ->(r=None \/r=Some Continue) ->
forall k,In k ks ->FLOOKUP(locals u)k=FLOOKUP(locals s)k.
Proof.
intros A E R k I;rewrite forallb_forall in A.
exact(keeps_local_sound k(a,s)(A k I)r u E ltac:(destruct R as[->| ->];[left|right;right];reflexivity)).
Qed.
Lemma NI_seqr {F} a p q(s u:state 64 F):vframed a=true ->code s=guest_table ->evaluate(a,s)=(None,u) ->
((fcls q=?0)%nat ||((fcls q=?fcls p)%nat && forallb(fun k=>keeps_local k a)(ckeys(fcls q))))=true ->NI p s ->NI q u.
Proof.
intros V Cs E C H;pose proof(vframed_sound(F:=F)a V s u None Cs E Logic.I(proj1 H))as Iu.
exact(NI_tr p q s u _ C(fun Kp=>keys_kept_r a s u None _ Kp E(or_introl eq_refl))Iu H).
Qed.
Lemma NI_wnext {F} b p q(s u:state 64 F) r:vframed b=true ->code s=guest_table ->evaluate(b,dec_clock s)=(r,u) ->(r=None \/r=Some Continue) ->
((fcls q=?0)%nat ||((fcls q=?fcls p)%nat && forallb(fun k=>keeps_local k b)(ckeys(fcls q))))=true ->NI p s ->NI q u.
Proof.
intros V Cs E R C H.
pose proof(vframed_sound(F:=F)b V(dec_clock s)u r Cs E ltac:(destruct R as[->| ->];exact Logic.I)(proj1 H:VInv(dec_clock s)))as Iu.
refine(NI_tr p q s u _ C _ Iu H);intros Kp k I;rewrite(keys_kept_r b(dec_clock s)u r _ Kp E R k I);reflexivity.
Qed.
Lemma NI_set {F} p q(s:state 64 F) x v:good x v ->((fcls q=?0)%nat ||((fcls q=?fcls p)%nat && negb(existsb(fun k=>bool_decide(k=x))(ckeys(fcls q)))))=true ->
NI p s ->NI q(set_var x v s).
Proof.
intros G C H;refine(NI_tr p q s _ _ C _(VInv_set s x v(proj1 H)G)H).
intros Nk k I.
assert(T:x<>k).
{ intro Q;subst k;apply negb_true_iff in Nk.
assert(T:existsb(fun k=>bool_decide(k=x))(ckeys(fcls q))=true)by(apply existsb_exists;exists x;split;[exact I|apply bool_decide_spec;reflexivity]);congruence. }
rewrite setv_other by exact T;reflexivity.
Qed.
Lemma VInv_deg {F}(s:state 64 F) x w:VInv s ->inD x=true ->FLOOKUP(locals s)x=Some(ValWord w) ->degv(ValWord w).
Proof. intros I D L;exact(proj1(proj2(I x _ L))D). Qed.
Lemma NI_break {F} p q(s u:state 64 F):evaluate(If(Cmp asm.NotLess(panLang.Const(n2w 0))(Var Local(strlit "d1")))panLang.Break panLang.Skip,s)=(None,u) ->
NI p s ->fcls q=1%nat ->NI q u.
Proof.
intros E H Cq;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s _)as[[[w]| |]|]eqn:G;try discriminate E.
destruct(negb _)eqn:Z;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;[discriminate E|injection E as <-].
apply negb_false_iff,bool_decide_spec in Z;subst w.
cbn[eval]in G;destruct(FLOOKUP(locals s)(strlit "d1"))as[[[d1]| |]|]eqn:L1;cbn in G;try discriminate G;injection G as G.
pose proof(cmp_false asm.NotLess(n2w 0)d1(n2w 0)G eq_refl)as Fl;cbn[asm.word_cmp]in Fl;apply negb_false_iff in Fl.
pose proof(deg_pos d1(VInv_deg s(strlit "d1")d1(proj1 H)eq_refl L1)Fl)as B.
unfold NI;rewrite Cq;split;[exact(proj1 H)|split;[intros _;exists d1;split;[exact L1|exact B]|split;[intro N;discriminate N|split;intro N;discriminate N]]].
Qed.
Lemma NI_inner {F} p q(s:state 64 F) w:eval s(Cmp asm.NotLess(Var Local(strlit "d0"))(Var Local(strlit "d1")))=Some(ValWord w) ->w<>n2w 0 ->
NI p s ->fcls p=1%nat ->fcls q=2%nat ->NI q(dec_clock s).
Proof.
intros G Nz H Cp Cq;destruct H as(I & HA & _).
destruct(HA Cp)as(w1 & L1 & B1).
destruct(cmp_words _ _ _ _ _ G)as(w0 & w1' & L0 & L1');rewrite L1 in L1';injection L1' as <-.
rewrite(cmp_eval _ _ _ _ w0 w1 L0 L1)in G;injection G as G.
pose proof(cmp_true asm.NotLess w0 w1 w G Nz)as Tr;cbn[asm.word_cmp]in Tr;apply negb_true_iff in Tr.
pose proof(deg_ge w0 w1(VInv_deg s(strlit "d0")w0 I eq_refl L0)B1 Tr)as B.
unfold NI;rewrite Cq;split;[exact I|split;[intro N;discriminate N|split;[intros _;exists w0,w1;split;[exact L0|split;[exact L1|lia]]|split;intro N;discriminate N]]].
Qed.
Lemma lower_const {F}(s:state 64 F) x k w:eval s(Cmp asm.Lower(Var Local x)(panLang.Const k))=Some(ValWord w) ->w<>n2w 0 ->
exists v,FLOOKUP(locals s)x=Some(ValWord v) /\w2n v<w2n k.
Proof.
intros G Nz;cbn[eval]in G;destruct(FLOOKUP(locals s)x)as[[[v]| |]|]eqn:L;cbn in G;try discriminate G;injection G as G.
pose proof(cmp_true asm.Lower v k w G Nz)as Tr;cbn[asm.word_cmp]in Tr;apply WORD_LO in Tr;exists v;auto.
Qed.
Lemma NI_jl {F} q(s:state 64 F) w:eval s(Cmp asm.Lower(Var Local(strlit "j"))(panLang.Const(n2w 13)))=Some(ValWord w) ->w<>n2w 0 ->
VInv s ->fcls q=3%nat ->NI q(dec_clock s).
Proof.
intros G Nz I Cq;destruct(lower_const s _ _ w G Nz)as(v & L & B);change(w2n(n2w 13:word 64))with 13 in B.
unfold NI;rewrite Cq;split;[exact I|split;[intro N;discriminate N|split;[intro N;discriminate N|split;[intros _;exists v;split;[exact L|lia]|intro N;discriminate N]]]].
Qed.
Lemma NI_il {F} q(s:state 64 F) w:eval s(Cmp asm.Lower(Var Local(strlit "i"))(panLang.Const(n2w 12)))=Some(ValWord w) ->w<>n2w 0 ->
VInv s ->fcls q=4%nat ->NI q(dec_clock s).
Proof.
intros G Nz I Cq;destruct(lower_const s _ _ w G Nz)as(v & L & B);change(w2n(n2w 12:word 64))with 12 in B.
unfold NI;rewrite Cq;split;[exact I|split;[intro N;discriminate N|split;[intro N;discriminate N|split;[intro N;discriminate N|intros _;exists v;split;[exact L|lia]]]]].
Qed.
Lemma cont_good {F}(s:state 64 F) x sh f args q body ls rt val u0:code s=guest_table ->vframed(DecCall x sh f args q)=true ->
Qz81.entry_call s f args body ls rt ->evaluate(body,set_locals ls(dec_clock s))=(Some(Return val),u0) ->shape_of val=sh ->good x val.
Proof.
intros C V(vs & Av & L & Ck)E Sh;cbn[vframed]in V;apply andb_true_iff in V as(V & _).
exact(dret_good s x sh f args vs body ls rt val u0 C V Sh Av L Ck E).
Qed.
Lemma alloc_good {F}(s:state 64 F) x k body ls rt val u0:inG x=true ->code s=guest_table ->
Qz81.entry_call s(strlit "alloc")[panLang.Const k]body ls rt ->416<=w2n k ->
(exists hp,FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) /\w2n c+8<=w2n hp<=scratchStart) ->
evaluate(body,set_locals ls(dec_clock s))=(Some(Return val),u0) ->good x val.
Proof.
intros Gx C En K HA E;destruct(alloc_apart c s u0 _ body ls rt k val C En eq_refl HA E)as(p & -> & B);unfold apart_span in B.
destruct(GD_disj _ Gx)as(Dx & Cx);split;[intros _;exists p;split;[reflexivity|unfold apart_span;lia]|split;intro Q;congruence].
Qed.
Lemma f_inv {F}(en:state 64 F) q u:code en=guest_table ->VInv en ->
(forall y sh args tl(s:state 64 F),lreach fqB en(DecCall y sh(strlit "alloc")args tl)s ->
exists hp,FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) /\w2n c+8<=w2n hp<=scratchStart) ->
lreach fqB en q u ->NI q u.
Proof.
intros Ce I0 HA R;induction R as[|p s q u R IH L];[exact(NI_zero fqB en ltac:(vm_compute;reflexivity)I0)|].
pose proof(lreach_code _ _ _ _ Ce R)as Cs.
pose proof(lreach_sub _ _ _ _ R)as I;cbv[fqB Qz1218.subs app]in I.
repeat(destruct I as[<-|I];[inversion L;subst|]);[..|destruct I].
all:first[
match goal with Hx:eval _ ?e=Some ?v |- NI _(set_var ?x ?v _)=>
refine(NI_set _ _ _ x v(assign_good _ x e v(proj1 IH)_ Hx)_ IH);vm_compute;reflexivity end
|match goal with En:Qz81.entry_call _ ?f ?args ?bd _ _,Ev:evaluate(?bd,_)=(Some(Return ?val),_),Sh:shape_of ?val = ?sh
|- NI ?qq(set_var ?x ?val(set_locals _ _))=>
first[refine(NI_set _ _ _ x val(cont_good _ x sh f args qq bd _ _ val _ Cs _ En Ev Sh)_ IH);vm_compute;reflexivity
|refine(NI_set _ _ _ x val(good_free x val _)_ IH);vm_compute;reflexivity
|refine(NI_set _ _ _ x val(alloc_good _ x _ bd _ _ val _ _ Cs En _(HA _ _ _ _ _ R)Ev)_ IH);vm_compute;first[reflexivity|discriminate]] end
|match goal with Hx:evaluate(?a,_)=(None,_) |- _=>
first[refine(NI_break _ _ _ _ Hx IH _);vm_compute;reflexivity|refine(NI_seqr a _ _ _ _ _ Cs Hx _ IH);vm_compute;reflexivity] end
|match goal with Hx:evaluate(?b,dec_clock _)=(_,_),Rx:_=None \/_=Some Continue |- _=>refine(NI_wnext b _ _ _ _ _ _ Cs Hx Rx _ IH);vm_compute;reflexivity end
|match goal with Gx:eval _ _=Some(ValWord _),Nx:_<>n2w 0 |- NI _(dec_clock _)=>
first[refine(NI_inner _ _ _ _ Gx Nx IH _ _);vm_compute;reflexivity
|refine(NI_jl _ _ _ Gx Nx(proj1 IH)_);vm_compute;reflexivity
|refine(NI_il _ _ _ Gx Nx(proj1 IH)_);vm_compute;reflexivity
|refine(NI_tr _ _ _ _ true _(fun _ k _=>eq_refl)(proj1 IH)IH);vm_compute;reflexivity] end
|refine(NI_tr _ _ _ _ true _(fun _ k _=>eq_refl)(proj1 IH)IH);vm_compute;reflexivity
|destruct(negb _);refine(NI_tr _ _ _ _ true _(fun _ k _=>eq_refl)(proj1 IH)IH);vm_compute;reflexivity].
Qed.
Definition isWF(f:funname):bool:=bool_decide(f=strlit "memzero") ||bool_decide(f=strlit "memcpy") ||bool_decide(f=strlit "alloc") ||
bool_decide(f=strlit "heap_mark") ||bool_decide(f=strlit "heap_release") ||bool_decide(f=strlit "fq_poly_submul") ||memb f SF.
Lemma f_act {F}(en:state 64 F) b0 e0 q u:act isWF fqB en b0 e0 q u ->lreach fqB en q u.
Proof.
induction 1 as[q u R|b0 e0 p s f args bd ls rt q u A IH Here Wf En R];[exact R|exfalso].
pose proof(calls_callees _ _ _ _(lreach_sub _ _ _ _ IH)Here)as Ic.
assert(Cl:forallb isWF(Qz1218.callees fqB)=true)by(vm_compute;reflexivity).
rewrite forallb_forall in Cl;rewrite(Cl f Ic)in Wf;discriminate Wf.
Qed.
Lemma group_room {F}(s:state 64 F) x v:VInv s ->inG x=true ->FLOOKUP(locals s)x=Some v ->exists p,v=ValWord p /\apart_span c scratchStart p 416.
Proof. intros I G L;exact(proj1(I x v L)G). Qed.
(* A memzero/memcpy call whose destination is a local with room R>=size. *)
Lemma mem_call {F}(s:state 64 F) f args bd ls rt x p k:code s=guest_table ->Qz81.entry_call s f args bd ls rt ->
(f=strlit "memzero" /\args=[Var Local x;panLang.Const k] \/exists sr,f=strlit "memcpy" /\args=[Var Local x;sr;panLang.Const k]) ->
FLOOKUP(locals s)x=Some(ValWord p) ->apart_span c scratchStart p (w2n k) ->table_writes_separate bd(set_locals ls(dec_clock s))c.
Proof.
intros C En Cs Lx Room;unfold apart_span in Room;pose proof ProofBatch0082.Qz1bc0.scratch_room2 as Hd0.
destruct(ProofBatch0082.Qz1bc0.helper_decls)as(_ & Dz & Dc).
destruct Cs as[(-> & ->)|(sr & -> & ->)].
- destruct(checked_scalar_call_argument s _ _ bd ls rt _ _ _ 0%nat(strlit "dst")_ C En Dz eq_refl eq_refl)as(base & -> & Eb & Hb).
cbn[eval]in Eb;rewrite Lx in Eb;injection Eb as <-.
destruct(checked_scalar_call_argument s _ _ _ ls rt _ _ _ 1%nat(strlit "n")_ C En Dz eq_refl eq_refl)as(len & _ & El & Hl).
cbn[eval]in El;injection El as <-.
refine(memzero_separate_range _ p(w2n k)c Hb _ _ _ _);[rewrite n2w_w2n;exact Hl|lia|lia|lia].
- destruct(checked_scalar_call_argument s _ _ bd ls rt _ _ _ 0%nat(strlit "dst")_ C En Dc eq_refl eq_refl)as(base & -> & Eb & Hb).
cbn[eval]in Eb;rewrite Lx in Eb;injection Eb as <-.
destruct(checked_scalar_call_argument s _ _ _ ls rt _ _ _ 2%nat(strlit "n")_ C En Dc eq_refl eq_refl)as(len & _ & El & Hl).
cbn[eval]in El;injection El as <-.
refine(memcpy_separate_range _ p(w2n k)c Hb _ _ _ _);[rewrite n2w_w2n;exact Hl|lia|lia|lia].
Qed.
Definition roomok(x:varname)(k:word 64):bool:=(inG x && (w2n k<=?416)) ||(bool_decide(x=strlit "d") && (w2n k<=?384)).
Definition memok(f:funname)(args:list(exp 64)):bool:=match args with
| [Var Local x;panLang.Const k]=>bool_decide(f=strlit "memzero") && roomok x k
| [Var Local x;_;panLang.Const k]=>bool_decide(f=strlit "memcpy") && roomok x k
| _=>false end.
Lemma mem_site {F}(s:state 64 F) f args bd ls rt dw:code s=guest_table ->VInv s ->FLOOKUP(locals s)(strlit "d")=Some(ValWord dw) ->
apart_span c scratchStart dw 384 ->Qz81.entry_call s f args bd ls rt ->memok f args=true ->
table_writes_separate bd(set_locals ls(dec_clock s))c.
Proof.
intros C I Ld Rd En M;destruct(ProofBatch0082.Qz1bc0.helper_decls)as(_ & Dz & Dc).
assert(Gen:forall x k,roomok x k=true ->(f=strlit "memzero" /\args=[Var Local x;panLang.Const k] \/exists sr,f=strlit "memcpy" /\args=[Var Local x;sr;panLang.Const k]) ->
table_writes_separate bd(set_locals ls(dec_clock s))c).
{ intros x k Rk Cs.
assert(Ex:exists p,FLOOKUP(locals s)x=Some(ValWord p)).
{ destruct Cs as[(-> & ->)|(sr & -> & ->)];
[destruct(checked_scalar_call_argument s _ _ bd ls rt _ _ _ 0%nat(strlit "dst")_ C En Dz eq_refl eq_refl)as(base & _ & Eb & _)
|destruct(checked_scalar_call_argument s _ _ bd ls rt _ _ _ 0%nat(strlit "dst")_ C En Dc eq_refl eq_refl)as(base & _ & Eb & _)];
cbn[eval]in Eb;exists base;exact Eb. }
destruct Ex as(p & Lx).
unfold roomok in Rk;apply orb_true_iff in Rk as[Rk|Rk];apply andb_true_iff in Rk as(Rx & Kk);apply N.leb_le in Kk.
- destruct(group_room s x _ I Rx Lx)as(p' & Q & Rp);injection Q as <-.
exact(mem_call s f args bd ls rt x p k C En Cs Lx ltac:(unfold apart_span in *;lia)).
- apply bool_decide_spec in Rx;subst x;rewrite Ld in Lx;injection Lx as <-.
exact(mem_call s f args bd ls rt _ dw k C En Cs Ld ltac:(unfold apart_span in *;lia)). }
unfold memok in M;
repeat match type of M with context[match ?y with _=>_ end]=>destruct y end;try discriminate M;
apply andb_true_iff in M as(Fz & Rk);apply bool_decide_spec in Fz;
first[exact(Gen _ _ Rk(or_introl(conj Fz eq_refl)))|exact(Gen _ _ Rk(or_intror(ex_intro _ _(conj Fz eq_refl))))].
Qed.
Lemma sub_B {F}(s:state 64 F) bd ls rt p:code s=guest_table ->NI p s ->fcls p=2%nat ->
Qz81.entry_call s(strlit "fq_poly_submul")[Var Local(strlit "r0");Var Local(strlit "r1");Var Local(strlit "cf");
Op asm.Sub[Var Local(strlit "d0");Var Local(strlit "d1")];Var Local(strlit "d1")]bd ls rt ->
table_writes_separate bd(set_locals ls(dec_clock s))c.
Proof.
intros C(I & _ & HB & _) Cp En;destruct(HB Cp)as(w0 & w1 & L0 & L1 & B1 & B01 & B0).
destruct(checked_scalar_call_argument s _ _ bd ls rt _ _ _ 0%nat(strlit "a")_ C En sm_decl eq_refl eq_refl)as(ar & _ & Ea & _).
pose proof Ea as Ea';cbn[eval]in Ea';destruct(group_room s(strlit "r0")_ I ltac:(vm_compute;reflexivity)Ea')as(p' & Q & Rp);injection Q as <-.
assert(Es:eval s(Op asm.Sub[Var Local(strlit "d0");Var Local(strlit "d1")])=Some(ValWord(w0-w1)%w))
by(cbn[eval extra.OPT_MMAP];rewrite L0,L1;cbn;reflexivity).
assert(Ed:eval s(Var Local(strlit "d1"))=Some(ValWord w1))by exact L1.
assert(Sub:w2n(w0-w1)%w=w2n w0-w2n w1)by(rewrite word_sub_w2n;[reflexivity|apply WORD_LS;exact B01]).
exact(submul_apart s _ bd ls rt c C En _ _ _ ar(w0-w1)%w w1 eq_refl eq_refl eq_refl Ea Es Ed ltac:(rewrite Sub;lia)Rp).
Qed.
Lemma sub_C {F}(s:state 64 F) bd ls rt p:code s=guest_table ->NI p s ->fcls p=3%nat ->
Qz81.entry_call s(strlit "fq_poly_submul")[Var Local(strlit "tmp");Var Local(strlit "s1");Var Local(strlit "qj");
Var Local(strlit "j");Op asm.Sub[panLang.Const(n2w 12);Var Local(strlit "j")]]bd ls rt ->
table_writes_separate bd(set_locals ls(dec_clock s))c.
Proof.
intros C(I & _ & _ & HC & _) Cp En;destruct(HC Cp)as(j & Lj & Bj).
destruct(checked_scalar_call_argument s _ _ bd ls rt _ _ _ 0%nat(strlit "a")_ C En sm_decl eq_refl eq_refl)as(ar & _ & Ea & _).
pose proof Ea as Ea';cbn[eval]in Ea';destruct(group_room s(strlit "tmp")_ I ltac:(vm_compute;reflexivity)Ea')as(p' & Q & Rp);injection Q as <-.
assert(Es:eval s(Op asm.Sub[panLang.Const(n2w 12);Var Local(strlit "j")])=Some(ValWord(n2w 12-j)%w))
by(cbn[eval extra.OPT_MMAP];rewrite Lj;cbn;reflexivity).
assert(Sub:w2n(n2w 12-j)%w=12-w2n j)by(rewrite word_sub_w2n;[reflexivity|apply WORD_LS;change(w2n(n2w 12:word 64))with 12;exact Bj]).
exact(submul_apart s _ bd ls rt c C En _ _ _ ar j(n2w 12-j)%w eq_refl eq_refl eq_refl Ea Lj Es ltac:(rewrite Sub;lia)Rp).
Qed.
Theorem fq12_body_apart {F}(en:state 64 F)(dw:word 64):code en=guest_table ->
FLOOKUP(locals en)(strlit "d")=Some(ValWord dw) ->apart_span c scratchStart dw 384 ->VInv en ->
(forall y sh args tl(s:state 64 F),lreach fqB en(DecCall y sh(strlit "alloc")args tl)s ->
exists hp,FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) /\w2n c+8<=w2n hp<=scratchStart) ->
table_writes_separate(function_body guestFn_fq12_inv)en c.
Proof.
intros Ce Ld Rd I0 HA;rewrite fqB_eq.
pose proof ProofBatch0082.Qz1bc0.scratch_room2 as Hd0.
assert(Site:forall p(s:state 64 F),lreach fqB en p s ->code s=guest_table /\FLOOKUP(locals s)(strlit "d")=Some(ValWord dw) /\NI p s).
{ intros p s R;split;[exact(lreach_code _ _ _ _ Ce R)|split;[rewrite(lreach_lkeep(strlit "d")fqB en p s ltac:(vm_compute;reflexivity)R);exact Ld|exact(f_inv en p s Ce I0 HA R)]]. }
assert(W:forall dst v,apart_span c scratchStart dst (8*N.of_nat(length(flatten v))) ->misses_words c dst(flatten v)).
{ intros dst v B;unfold apart_span in B;apply outside_misses;lia. }
apply(act_writes_separate isWF fqB en c).
- intros b0 e0 de dv s dst v A D V;pose proof(f_act en _ _ _ _ A)as R.
destruct(Site _ _ R)as(Cs & Lds & H);pose proof H as(I & _ & HB & _ & HD).
pose proof(lreach_sub _ _ _ _ R)as I1;cbv[fqB Qz1218.subs app]in I1.
apply W;unfold apart_span in Rd|-*.
repeat(destruct I1 as[E|I1];[first[discriminate E|injection E as <- <-]|]);[..|destruct I1].
+ cbn[eval]in D;destruct(group_room s(strlit "r0")_ I ltac:(vm_compute;reflexivity)D)as(p & Q & Rp);unfold apart_span in Rp;injection Q as <-.
cbn in V;injection V as <-;cbn;lia.
+ cbn[eval extra.OPT_MMAP]in D;destruct(FLOOKUP(locals s)(strlit "r0"))as[vr|]eqn:Lr;[|discriminate D].
destruct(group_room s(strlit "r0")_ I ltac:(vm_compute;reflexivity)Lr)as(p & -> & Rp);unfold apart_span in Rp.
cbn in D;rewrite ?(proj1 WORD_ADD_0)in D;injection D as <-;cbn in V;injection V as <-;cbn.
rewrite N.mod_small;unfold scratchStart in *;lia.
+ cbn[eval extra.OPT_MMAP]in D;destruct(FLOOKUP(locals s)(strlit "r0"))as[vr|]eqn:Lr;[|discriminate D].
destruct(group_room s(strlit "r0")_ I ltac:(vm_compute;reflexivity)Lr)as(p & -> & Rp);unfold apart_span in Rp.
cbn in D;rewrite ?(proj1 WORD_ADD_0)in D;injection D as <-;cbn in V;injection V as <-;cbn.
rewrite N.mod_small;unfold scratchStart in *;lia.
+ cbn[eval]in D;destruct(group_room s(strlit "s1")_ I ltac:(vm_compute;reflexivity)D)as(p & Q & Rp);unfold apart_span in Rp;injection Q as <-.
cbn in V;injection V as <-;cbn;lia.
+ destruct(HB eq_refl)as(w0 & w1 & L0 & L1 & B1 & B01 & B0).
cbn[eval]in V;pose proof(comb4_len v(proj2(proj2(I _ _ V))eq_refl))as Lv;rewrite Lv.
cbn[eval extra.OPT_MMAP]in D;destruct(FLOOKUP(locals s)(strlit "q"))as[vq|]eqn:Lq;[|discriminate D].
destruct(group_room s(strlit "q")_ I ltac:(vm_compute;reflexivity)Lq)as(p & -> & Rp);unfold apart_span in Rp.
rewrite L0,L1 in D;cbn in D;rewrite ?(proj1 WORD_ADD_0)in D;injection D as <-.
assert(Sub:w2n(w0-w1)%w=w2n w0-w2n w1)by(rewrite word_sub_w2n;[reflexivity|apply WORD_LS;exact B01]).
assert(Mu:w2n((w0-w1)*n2w 32)%w=(w2n w0-w2n w1)*32)
by(rewrite w2n_mul_small;rewrite Sub;change(w2n(n2w 32:word 64))with 32;[reflexivity|change(dimword 64)with 18446744073709551616;lia]).
rewrite wadd,Mu;[change(N.of_nat 4)with 4;lia|rewrite Mu;unfold scratchStart in *;change(dimword 64)with 18446744073709551616;lia].
+ destruct(HD eq_refl)as(iw & Li & Bi).
cbn[eval]in V;pose proof(comb4_len v(proj2(proj2(I _ _ V))eq_refl))as Lv;rewrite Lv.
cbn[eval extra.OPT_MMAP]in D;rewrite Lds,Li in D;cbn in D;rewrite ?(proj1 WORD_ADD_0)in D;injection D as <-.
assert(Mu:w2n(iw*n2w 32)%w=w2n iw*32)
by(rewrite w2n_mul_small;change(w2n(n2w 32:word 64))with 32;[reflexivity|change(dimword 64)with 18446744073709551616;lia]).
rewrite wadd,Mu;[change(N.of_nat 4)with 4;lia|rewrite Mu;unfold scratchStart in *;change(dimword 64)with 18446744073709551616;lia].
- intros b0 e0 de dv s dst A D;exfalso;pose proof(lreach_sub _ _ _ _(f_act en _ _ _ _ A))as I1;
cbv[fqB Qz1218.subs app]in I1;repeat(destruct I1 as[I1|I1];[discriminate I1|]);destruct I1.
- intros b0 e0 p s f args bd ls rt A Here Wf En;pose proof(f_act en _ _ _ _ A)as R.
destruct(Site _ _ R)as(Cs & Lds & H);pose proof H as(I & _).
pose proof(lreach_sub _ _ _ _ R)as I1;cbv[fqB Qz1218.subs app]in I1.
repeat(destruct I1 as[<-|I1];[cbn[calls_here]in Here;try contradiction|]);[..|destruct I1];destruct Here as[<- <-].
all:first[
exact(storefree_call s _ _ bd ls rt c Cs En ltac:(vm_compute;reflexivity))
|match goal with En:Qz81.entry_call _ ?f _ _ _ _ |- _=>exact(heap_helper_stores s f _ bd ls rt Cs ltac:(vm_compute;reflexivity)En c) end
|exact(mem_site s _ _ bd ls rt dw Cs I Lds Rd En ltac:(vm_compute;reflexivity))
|exact(sub_B s bd ls rt _ Cs H ltac:(vm_compute;reflexivity)En)
|exact(sub_C s bd ls rt _ Cs H ltac:(vm_compute;reflexivity)En)].
Qed.
Example fq_decl:FLOOKUP guest_table(strlit "fq12_inv")=Some([(strlit "d",One);(strlit "a",One)],(function_body guestFn_fq12_inv,One)).
Proof. vm_compute;reflexivity. Qed.
(* At a call site fq12_inv(d,a): d+384 at or below scratchStart and the heap ceiling at the reached allocations. *)
Theorem fq12_apart {F}(s:state 64 F) args bd ls rt d dw:code s=guest_table ->Qz81.entry_call s(strlit "fq12_inv")args bd ls rt ->
nth_error args 0=Some d ->eval s d=Some(ValWord dw) ->apart_span c scratchStart dw 384 ->
(forall y sh a tl(u:state 64 F),reached bd(set_locals ls(dec_clock s))(DecCall y sh(strlit "alloc")a tl)u ->
exists hp,FLOOKUP(globals u)(strlit "heap_ptr")=Some(ValWord hp) /\w2n c+8<=w2n hp<=scratchStart) ->
table_writes_separate bd(set_locals ls(dec_clock s))c.
Proof.
intros C En Nd Ed Rd HA;pose proof En as(vs & Av & _).
destruct(entry2 s _ _ _ _ args vs bd ls rt C fq_decl Av En)as(wd & wa & -> & -> & ->).
destruct(mmap_nth _ _ _ 0 _ Av Nd)as(y & Ny & Ey);rewrite Ed in Ey;injection Ey as <-;cbn in Ny;injection Ny as <-.
match goal with |- table_writes_separate _ ?en c=>refine(fq12_body_apart en _ C _ Rd _ _) end;
[cbn[set_locals locals];rewrite FLOOKUP_FUPDATE_LIST;reflexivity| |intros y sh a tl u R;exact(HA y sh a tl u(lreach_reached _ _ _ _ R))].
intros x v L;destruct(vcons x)eqn:V;[exfalso|exact(good_free x v V)].
cbn[set_locals locals]in L;rewrite FLOOKUP_FUPDATE_LIST in L.
unfold vcons,inG,inD,inC in V;repeat rewrite orb_true_iff in V;destruct V as[[V|V]|V];apply existsb_exists in V as(g & Ig & Eg);apply bool_decide_spec in Eg;subst g;
repeat(destruct Ig as[<-|Ig];[vm_compute in L;discriminate L|]);destruct Ig.
Qed.

End Protected.
End Qz1ca6.

Module Qz1ca7.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz3 Qz5 Qz1 Qz2c8 Qz2b5 Qz17b Qz2c Qz899 Qz8b0 Qz378 Qz101d Qzde Qz4a Qzd4 Qz8b1 Qz8b5 Qz1bd Qz1da Qz1a9 Qz1b3 Qz81 Qz54.
Open Scope N_scope.
Import Parameters.
Import Qzd65 Qzd66 Qzddd Qz18 ProtectedGlobal Qz159 Qze3.
Import Qzdde Qz3c8.
Import Qze66 Qz4c0 Qz4b7 Qzd4 Qz4a.
Import Qze67 Qze6a Qze68 Qz479 Qz31e Qze50 Qzdf7 Qz2ac Qze1.
Import Qze6b Qz2ee Qz2c2 Qz1a9 Qze65 Qz10 Qzc Qz477.
Import Qze72 Qze6f.
Import Qzfc7 Qz4c4 Qz4c6 Qze73 Qz8b6 Qz2c8 Qz2b5 Qze71 Qze6c Qzf24 Qz60f Qzfd3 RunInvCont Qzfcc Qzfaf Qzf98 Qzfa1.
Import SiteEm Qzfd4 Qzfd1 Qz459 Qz458 Qz45c Qze82 Qz318 Qze78 Qzfd6 PlacedSites Qze8f HandlerFam3 Qze8e Qzfd7 Qz17c Qzfc8 CoreSites2 Qzfa3 Qzfc3 Qze7a Qze7e Qze7d Qz1a8 Qzfc9 Qzfca Qze89 Qz473 Qz4f Qz63 Qz67 Qz2ef Qz4f9 Qz1010 Qzfb5 Qzfb4 Qzea Qzfab Qz8c Qz18e Qz190 Qz120 Qz4f5 Qzfbd Qzfbe Qzfbb Qzfbc Qz173 Qz55 Qzf9f Qzdd Qzdb Qzf9e Qzfa9 Qz149 Qz3d2 Qze77 Qz68 Qz1011 Qz1018 Qz1019 Qz101a Qz101c Qz418 Qz416 Qz414 Qz7 Qz378 Qz101d Qzfbf Qz1017 Qz17d Qz9d Qz100e Qz100f Qzfd5 Qzfcf CoreSites3 Qz4d Qz1c6 Qz100d Qz17b Qz101e Qz17a Qz97d Qz101f Qz1020 Qz1021 Qzc14 Qze79 Qz1022 Qz1024 Qz1211.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import Qze7d Qze83.
Import Qze7a Qz1bbf Qz123d Qzbcd Qz623.
Import Qz1bc0 Qz1bc1 Qz122d Qz1960 Qz1220 Qz18 Qz1210 Qz1239 Qz123b Qz1024 Qz1adb Qz1203 Qzfc0 Qz318 Qz1211 Qz1212.
Import Qz1961 Qz1230 Qz1221 Qz1218 Qz101e Qzfbb Qz1010 Qz101d Qz2b5 Qz122f Qz1bc7 Qz120d Qz4d Qzc14 Qz389 Qz101f Qz42 Qz1ca4 Qz1bc6 Qz100f.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate dispatcher.
(* fq12_inv's loop-carried locals: the swapped polynomial pointers keep room 416, the degrees d0/d1 stay in [0,12] or -1.
   vframed checks that a program assigns these locals only by copies within the pointer group or from fq_poly_deg(_,13). *)
Definition Gv:=map strlit["r0";"r1";"s0";"s1";"q";"tmp";"t"].
Definition Dv:=map strlit["d0";"d1"].
Definition inG(x:varname):bool:=existsb(fun g=>bool_decide(g=x))Gv.
Definition inD(x:varname):bool:=existsb(fun g=>bool_decide(g=x))Dv.
Definition Cv:=map strlit["cf";"ri"].
Definition inC(x:varname):bool:=existsb(fun g=>bool_decide(g=x))Cv.
Definition is_c4(sh:shape):bool:=match sh with Comb[One;One;One;One]=>true |_=>false end.
Definition degv(v:panSem.v 64):=exists w,v=ValWord w /\(w2n w<=12 \/w=(n2w 0-n2w 1)%w).
Definition roomv(v:panSem.v 64):=exists p,v=ValWord p /\w2n p+416<=scratchStart.
Definition good(x:varname)(v:panSem.v 64):=(inG x=true ->roomv v) /\(inD x=true ->degv v) /\(inC x=true ->shape_of v=Comb[One;One;One;One]).
Definition VInv {F}(s:state 64 F):=forall x v,FLOOKUP(locals s)x=Some v ->good x v.
Definition vcons(x:varname):bool:=inG x||inD x||inC x.
Definition degcall(f:funname)(args:list(exp 64)):bool:=bool_decide(f=strlit "fq_poly_deg") &&
match args with [_;panLang.Const k]=>w2n k=?13 |_=>false end.
Definition copyok(x:varname)(e:exp 64):bool:=match e with Var Local y=>inG x && inG y |_=>false end.
Fixpoint vframed(p:prog 64):bool:=match p with
| Assign Local x e=>if vcons x then copyok x e else true
| Dec x _ e b=>(if vcons x then copyok x e else true) && vframed b
| DecCall x sh f args b=>(if vcons x then(inD x && degcall f args) ||(inC x && is_c4 sh) else true) && vframed b
| While _ b=>vframed b
| Seq a b|If _ a b=>vframed a && vframed b
| panLang.Call(Some(None,None))_ _=>true
| panLang.Call(Some(Some(Local,x),None))f args=>if vcons x then inD x && degcall f args else true
| panLang.Return _|panLang.Skip|panLang.Store _ _|StoreByte _ _|panLang.Break|panLang.Continue=>true
| _=>false end.
Lemma good_free x v:vcons x=false ->good x v.
Proof. unfold vcons;intro N;apply orb_false_iff in N as(N & N3);apply orb_false_iff in N as(N1 & N2);split;[|split];intro Q;congruence. Qed.
Lemma VInv_set {F}(s:state 64 F) x v:VInv s ->good x v ->VInv(set_var x v s).
Proof.
intros I G y w;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[<-|N];[intros[= <-];exact G|exact(I y w)].
Qed.
Lemma VInv_restore {F}(s u:state 64 F) x:VInv s ->VInv u ->VInv(set_locals(res_var(locals u)(x,FLOOKUP(locals s)x))u).
Proof.
intros Is Iu y w;cbn[set_locals locals];rewrite FLOOKUP_pan_res_var_thm;destruct(decide _)as[Ex|N];[subst;exact(Is _ w)|exact(Iu y w)].
Qed.
Example pd_decl:FLOOKUP guest_table(strlit "fq_poly_deg")=Some([(strlit "a",One);(strlit "n",One)],(function_body guestFn_fq_poly_deg,One)).
Proof. vm_compute;reflexivity. Qed.
Lemma degcall_ret {F}(s:state 64 F) f args vs b ls sh v z:code s=guest_table ->degcall f args=true ->extra.OPT_MMAP(eval s)args=Some vs ->
lookup_code(code s)f vs=Some(b,(ls,sh)) ->clock s<>0 ->evaluate(b,set_locals ls(dec_clock s))=(Some(Return v),z) ->degv v.
Proof.
intros C D Av L Ck E;unfold degcall in D;apply andb_true_iff in D as(Df & Dk);apply bool_decide_spec in Df;subst f.
destruct args as[|a0[|k0[|x r]]];try discriminate Dk;destruct k0;try discriminate Dk;apply N.eqb_eq in Dk.
assert(En:Qz81.entry_call s(strlit "fq_poly_deg")[a0;panLang.Const w]b ls sh)by(exists vs;auto).
destruct(entry2 s _ _ _ _ _ vs b ls sh C pd_decl Av En)as(wa & wb & -> & -> & ->).
cbn in Av;destruct(eval s a0);[|discriminate Av];injection Av as _ <-.
assert(Ln:FLOOKUP(locals(set_locals(FEMPTY |++ list.ZIP([strlit "a";strlit "n"],[ValWord wa;ValWord w]))(dec_clock s)))(strlit "n")=Some(ValWord w))
by(cbn[set_locals locals];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(fq_poly_deg_ret _ _ w v Ln E)as(w' & -> & B);exists w';split;[reflexivity|destruct B as[B|B];[left;lia|right;exact B]].
Qed.
Definition vkeeps {F}(p:prog 64):=forall(s t:state 64 F) r,code s=guest_table ->evaluate(p,s)=(r,t) ->resumes r ->VInv s ->VInv t.
Lemma while_vkeeps {F} g b:@vkeeps F b ->@vkeeps F(While g b).
Proof.
intros body s;remember(clock s)as k;revert s Heqk;induction k as[k IH]using(well_founded_induction N.lt_wf_0).
intros s -> t r Cs E ok I0;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(eval s g)as[[[w]|xs|nm xs]|];try solve[injection E as <- <-;exact I0].
destruct(negb _);[|injection E as <- <-;exact I0].
destruct(clock s=?0)eqn:Ck;[injection E as <- <-;contradiction|apply N.eqb_neq in Ck].
destruct(evaluate(b,dec_clock s))as[o u]eqn:B;pose proof(panSem.evaluate_clock _ _ _ _ B)as spent;cbn[clock set_clock dec_clock]in spent.
assert(Cu:code u=guest_table)by(rewrite(evaluate_code_invariant _ _ _ _ B);exact Cs).
destruct o as[res|];[destruct res|];try solve[injection E as <- <-;contradiction].
all:first[injection E as <- <-;exact(body(dec_clock s)_ _ Cs B Logic.I I0)|
exact(IH(clock u)ltac:(lia)u eq_refl t r Cu E ok(body(dec_clock s)_ _ Cs B Logic.I I0))].
Qed.
Lemma GD_disj x:inG x=true ->inD x=false /\inC x=false.
Proof. unfold inG,inD,inC;intro G;apply existsb_exists in G as(g & I & E);apply bool_decide_spec in E;subst x;repeat(destruct I as[<-|I];[split;vm_compute;reflexivity|]);destruct I. Qed.
Lemma D_disj x:inD x=true ->inG x=false /\inC x=false.
Proof. unfold inG,inD,inC;intro G;apply existsb_exists in G as(g & I & E);apply bool_decide_spec in E;subst x;repeat(destruct I as[<-|I];[split;vm_compute;reflexivity|]);destruct I. Qed.
Lemma C_disj x:inC x=true ->inG x=false /\inD x=false.
Proof. unfold inG,inD,inC;intro G;apply existsb_exists in G as(g & I & E);apply bool_decide_spec in E;subst x;repeat(destruct I as[<-|I];[split;vm_compute;reflexivity|]);destruct I. Qed.
Lemma copy_good {F}(st:state 64 F) x e val:VInv st ->copyok x e=true ->eval st e=Some val ->good x val.
Proof.
intros I C E;destruct e;try discriminate C;destruct v;try discriminate C;apply andb_true_iff in C as(Gx & Gy).
cbn[eval]in E;destruct(I _ _ E)as(R & _);destruct(GD_disj _ Gx)as(Dx & Cx);split;[intros _;exact(R Gy)|split;intro D;congruence].
Qed.
Lemma assign_good {F}(st:state 64 F) x e val:VInv st ->(if vcons x then copyok x e else true)=true ->eval st e=Some val ->good x val.
Proof. intros I C E;destruct(vcons x)eqn:V;[exact(copy_good st x e val I C E)|exact(good_free x val V)]. Qed.
Lemma ret_good {F}(st:state 64 F) x f args vs b ls sh v z:code st=guest_table ->(if vcons x then inD x && degcall f args else true)=true ->
extra.OPT_MMAP(eval st)args=Some vs ->lookup_code(code st)f vs=Some(b,(ls,sh)) ->clock st<>0 ->
evaluate(b,set_locals ls(dec_clock st))=(Some(Return v),z) ->good x v.
Proof.
intros Cs C Av L Ck E;destruct(vcons x)eqn:V;[|exact(good_free x v V)].
apply andb_true_iff in C as(Dx & Dc);destruct(D_disj _ Dx)as(Gx & Cx).
split;[intro G;congruence|split;[intros _;exact(degcall_ret st f args vs b ls sh v z Cs Dc Av L Ck E)|intro Q;congruence]].
Qed.
Lemma c4_eq sh:is_c4 sh=true ->sh=Comb[One;One;One;One].
Proof. unfold is_c4;intro S;repeat match type of S with context[match ?y with _=>_ end]=>destruct y end;try discriminate S;reflexivity. Qed.
Lemma dret_good {F}(st:state 64 F) x shd f args vs b ls sh v z:code st=guest_table ->
(if vcons x then(inD x && degcall f args) ||(inC x && is_c4 shd) else true)=true ->shape_of v=shd ->
extra.OPT_MMAP(eval st)args=Some vs ->lookup_code(code st)f vs=Some(b,(ls,sh)) ->clock st<>0 ->
evaluate(b,set_locals ls(dec_clock st))=(Some(Return v),z) ->good x v.
Proof.
intros Cs C Sh Av L Ck E;destruct(vcons x)eqn:V;[|exact(good_free x v V)].
apply orb_true_iff in C as[C|C].
- apply(ret_good st x f args vs b ls sh v z Cs);[rewrite V;exact C|exact Av|exact L|exact Ck|exact E].
- apply andb_true_iff in C as(Cx & S4);destruct(C_disj _ Cx)as(Gx & Dx).
split;[intro G;congruence|split;[intro D;congruence|intros _;rewrite Sh;exact(c4_eq shd S4)]].
Qed.
Lemma vframed_sound {F} p:vframed p=true ->@vkeeps F p.
Proof.
induction p;intro Cv;try discriminate Cv;try solve[apply while_vkeeps,IHp,Cv].
all:intros st t r Cs E ok I0;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite ?fix_clock_evaluate in E.
all:try solve[repeat match type of E with context[match ?y with _=>_ end]=>destruct y in E end;injection E as <- <-;first[exact I0|contradiction]].
- (* Dec *) cbn[vframed]in Cv;apply andb_true_iff in Cv as(Ce & Cb).
destruct(eval st e)as[val|]eqn:V;[|injection E as <- <-;contradiction];destruct(bool_decide _);[|injection E as <- <-;contradiction].
destruct(evaluate(p,_))as[res u]eqn:B;injection E as <- <-.
apply(VInv_restore st u m I0).
exact(IHp Cb(set_var m val st)u res Cs B ok(VInv_set st m val I0(assign_good st m e val I0 Ce V))).
- (* Assign *) destruct(eval st e)as[val|]eqn:V;[|injection E as <- <-;contradiction];destruct(is_valid_value _ _ _ _);[|injection E as <- <-;contradiction].
injection E as <- <-;destruct v;[|discriminate Cv];cbn[set_kvar].
exact(VInv_set st m val I0(assign_good st m e val I0 Cv V)).
- (* Seq *) cbn[vframed]in Cv;apply andb_true_iff in Cv as(A & B);destruct(evaluate(p1,st))as[[res|]u]eqn:U.
+ injection E as <- <-;exact(IHp1 A _ _ _ Cs U ok I0).
+ assert(Cu:code u=guest_table)by(rewrite(evaluate_code_invariant _ _ _ _ U);exact Cs).
exact(IHp2 B _ _ _ Cu E ok(IHp1 A _ _ _ Cs U Logic.I I0)).
- (* If *) cbn[vframed]in Cv;apply andb_true_iff in Cv as(A & B);destruct(eval st e)as[[[w]|xs|nm xs]|];try solve[injection E as <- <-;contradiction].
destruct(negb _);[exact(IHp1 A _ _ _ Cs E ok I0)|exact(IHp2 B _ _ _ Cs E ok I0)].
- (* Call *) destruct o as[[[[kind x]|][handler|]]|];try destruct kind;try discriminate Cv.
all:destruct(extra.OPT_MMAP _ _)as[vs|]eqn:Av;[|injection E as <- <-;contradiction];destruct(lookup_code _ _ _)as[[b[ls sh]]|]eqn:L;[|injection E as <- <-;contradiction];
destruct(clock st=?0)eqn:Ck;[injection E as <- <-;contradiction|apply N.eqb_neq in Ck];rewrite fix_clock_evaluate in E;
destruct(evaluate(b,_))as[[res|]z]eqn:Rb;[destruct res|];try solve[injection E as <- <-;contradiction];
destruct(negb _);[injection E as <- <-;contradiction|].
+ destruct(is_valid_value _ _ _ _);[|injection E as <- <-;contradiction];injection E as <- <-;cbn[set_kvar].
exact(VInv_set _ _ _(I0:VInv(set_locals(locals st)z))(ret_good st _ _ _ vs b ls sh _ z Cs Cv Av L Ck Rb)).
+ injection E as <- <-;exact I0.
- (* DecCall *) cbn[vframed]in Cv;apply andb_true_iff in Cv as(Cx & Cb).
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:Av;[|injection E as <- <-;contradiction];destruct(lookup_code _ _ _)as[[b[ls sh]]|]eqn:L;[|injection E as <- <-;contradiction].
destruct(clock st=?0)eqn:Ck;[injection E as <- <-;contradiction|apply N.eqb_neq in Ck];rewrite fix_clock_evaluate in E.
destruct(evaluate(b,_))as[[res|]z]eqn:Rb;[destruct res|];try solve[injection E as <- <-;contradiction].
match type of E with context[if ?cc then _ else _]=>destruct cc eqn:Shc end;[|injection E as <- <-;contradiction];
assert(ShE:shape_of v=s)by(apply andb_true_iff in Shc as(S1 & _);apply bool_decide_spec in S1;exact S1);destruct(evaluate(p,_))as[o u]eqn:U;cbv beta iota zeta in E;injection E as <- <-.
assert(Cz:code z=guest_table)by(rewrite(evaluate_code_invariant _ _ _ _ Rb);exact Cs).
apply(VInv_restore st u _ I0).
refine(IHp Cb _ u o _ U ok _);[exact Cz|].
exact(VInv_set _ _ _(I0:VInv(set_locals(locals st)z))(dret_good st _ _ _ _ vs b ls sh _ z Cs Cx ShE Av L Ck Rb)).
Qed.
(* Signed comparisons on degrees. *)
Lemma msb_small(w:word 64):w2n w<=12 ->word_msb w=false.
Proof. intro B;rewrite word_msb_w2n;apply N.leb_gt;change(INT_MIN 64)with 9223372036854775808;lia. Qed.
Lemma lt_small(a b:word 64):w2n a<=12 ->w2n b<=12 ->(word_lt a b=true <->w2n a<w2n b).
Proof.
intros Ba Bb;rewrite(WORD_LT a b),(msb_small a Ba),(msb_small b Bb);split;[intros[(_ & L)|(Q & _)];[exact L|discriminate Q]|intro L;left;split;[reflexivity|exact L]].
Qed.
Lemma lt_m1_small(b:word 64):w2n b<=12 ->word_lt(n2w 0-n2w 1)b=true.
Proof. intro Bb;apply WORD_LT;right;rewrite(msb_small b Bb);split;[vm_compute;reflexivity|discriminate]. Qed.
Lemma nlt_small_m1(a:word 64):w2n a<=12 ->word_lt a(n2w 0-n2w 1)=false.
Proof.
intro Ba;destruct(word_lt a(n2w 0-n2w 1))eqn:L;[|reflexivity];exfalso.
apply WORD_LT in L;rewrite(msb_small a Ba)in L;destruct L as[(Q & _)|(Q & _)];[vm_compute in Q;discriminate Q|discriminate Q].
Qed.
(* d1 after the Break check (0 <s d1) lies in [1,12]. *)
Lemma deg_pos(w:word 64):degv(ValWord w) ->word_lt(n2w 0)w=true ->1<=w2n w<=12.
Proof.
intros(w' & Q & [B|M]) L;injection Q as <-.
- apply(lt_small(n2w 0)w ltac:(change(w2n(n2w 0:word 64))with 0;lia) B)in L;change(w2n(n2w 0:word 64))with 0 in L;lia.
- subst w;rewrite nlt_small_m1 in L;[discriminate L|change(w2n(n2w 0:word 64))with 0;lia].
Qed.
(* Inner loop guard d0 >=s d1 with d1 in [1,12]: d0 in [d1,12]. *)
Lemma deg_ge(w0 w1:word 64):degv(ValWord w0) ->1<=w2n w1<=12 ->word_lt w0 w1=false ->w2n w1<=w2n w0<=12.
Proof.
intros(w' & Q & [B|M]) B1 L;injection Q as <-.
- destruct(N.le_gt_cases(w2n w1)(w2n w0))as[G|G];[lia|apply(lt_small w0 w1 B ltac:(lia))in G;rewrite G in L;discriminate L].
- subst w0;rewrite(lt_m1_small w1 ltac:(lia))in L;discriminate L.
Qed.
(* fq12_inv's body and its node regions: A (after the Break test, d1 in [1,12]), B (inner loop body, d1<=d0<=12, cf a 4-word value),
   C (j loop body, j<=12), D (final loop body, i<12, ri a 4-word value). *)
Definition fqB:prog 64:=Eval cbv[function_body guestFn_fq12_inv] in function_body guestFn_fq12_inv.
Lemma fqB_eq:function_body guestFn_fq12_inv=fqB.
Proof. reflexivity. Qed.
Definition isv(e:exp 64)(x:string):bool:=match e with Var Local y=>bool_decide(y=strlit x) |_=>false end.
Definition baseis(e:exp 64)(x:string):bool:=match e with Op asm.Add(b::_)=>isv b x |_=>false end.
Definition callhead(f:funname)(args:list(exp 64))(g x:string):bool:=bool_decide(f=strlit g) &&match args with a::_=>isv a x |[]=>false end.
Definition fcls(q:prog 64):nat:=match q with
| DecCall x _ _ _ _=>if bool_decide(x=strlit "d0") then 1 else if bool_decide(x=strlit "linv") then 1 else
if bool_decide(x=strlit "cf") then 2 else if bool_decide(x=strlit "qz") then 3 else if bool_decide(x=strlit "ri") then 4 else 0
| Dec x _ _ _=>if bool_decide(x=strlit "lead") then 1 else if bool_decide(x=strlit "top") then 2 else
if bool_decide(x=strlit "qj") then 3 else if bool_decide(x=strlit "si") then 4 else 0
| Seq(panLang.Call _ f args)_=>if callhead f args "memzero" "q" then 1 else if callhead f args "fq_poly_submul" "r0" then 2 else 0
| panLang.Call _ f args=>if callhead f args "memzero" "q" then 1 else if callhead f args "fq_poly_submul" "r0" then 2 else
if callhead f args "fq_poly_submul" "tmp" then 3 else 0
| Seq(While(Cmp asm.NotLess _ _)_)_|While(Cmp asm.NotLess _ _)_=>1
| Seq(panLang.Store e _)_|panLang.Store e _=>if baseis e "q" then 2 else if baseis e "d" then 4 else 0
| Seq(If(Cmp asm.Equal(Var Local x)_)_ _)_|If(Cmp asm.Equal(Var Local x)_)_ _=>if bool_decide(x=strlit "qz") then 3 else 0
| _=>0 end.
Definition FA {F}(u:state 64 F):=exists w,FLOOKUP(locals u)(strlit "d1")=Some(ValWord w) /\1<=w2n w<=12.
Definition FB {F}(u:state 64 F):=exists w0 w1,FLOOKUP(locals u)(strlit "d0")=Some(ValWord w0) /\FLOOKUP(locals u)(strlit "d1")=Some(ValWord w1) /\
1<=w2n w1 /\w2n w1<=w2n w0 /\w2n w0<=12.
Definition FC {F}(u:state 64 F):=exists j,FLOOKUP(locals u)(strlit "j")=Some(ValWord j) /\w2n j<=12.
Definition FD {F}(u:state 64 F):=exists i,FLOOKUP(locals u)(strlit "i")=Some(ValWord i) /\w2n i<12.
Definition NI {F}(q:prog 64)(u:state 64 F):=VInv u /\(fcls q=1%nat ->FA u) /\(fcls q=2%nat ->FB u) /\(fcls q=3%nat ->FC u) /\(fcls q=4%nat ->FD u).
Definition ckeys(n:nat):list varname:=match n with 1%nat=>[strlit "d1"] |2%nat=>[strlit "d0";strlit "d1"] |3%nat=>[strlit "j"] |4%nat=>[strlit "i"] |_=>[] end.
Lemma NI_zero {F} q(u:state 64 F):fcls q=0%nat ->VInv u ->NI q u.
Proof. intros Z Iu;split;[exact Iu|rewrite Z;split;[intro N;discriminate N|split;[intro N;discriminate N|split;intro N;discriminate N]]]. Qed.
Lemma NI_same {F} p q(s u:state 64 F):fcls q=fcls p ->
(forall k,In k(ckeys(fcls q)) ->FLOOKUP(locals u)k=FLOOKUP(locals s)k) ->VInv u ->NI p s ->NI q u.
Proof.
intros Eq K Iu(_ & HA & HB & HC & HD);unfold NI;rewrite Eq in K|-*.
split;[exact Iu|split;[|split;[|split]]];intro N;rewrite N in K;cbn[ckeys]in K.
- destruct(HA N)as(w & L & B);exists w;rewrite(K _ ltac:(cbn;tauto));auto.
- destruct(HB N)as(w0 & w1 & L0 & L1 & B);exists w0,w1;rewrite(K(strlit "d0")ltac:(cbn;tauto)),(K(strlit "d1")ltac:(cbn;tauto));auto.
- destruct(HC N)as(w & L & B);exists w;rewrite(K _ ltac:(cbn;tauto));auto.
- destruct(HD N)as(w & L & B);exists w;rewrite(K _ ltac:(cbn;tauto));auto.
Qed.
Lemma NI_tr {F} p q(s u:state 64 F)(kk:bool):((fcls q=?0)%nat ||((fcls q=?fcls p)%nat && kk))=true ->
(kk=true ->forall k,In k(ckeys(fcls q)) ->FLOOKUP(locals u)k=FLOOKUP(locals s)k) ->VInv u ->NI p s ->NI q u.
Proof.
intros C K Iu H;apply orb_true_iff in C as[Z|C];[apply Nat.eqb_eq in Z;exact(NI_zero q u Z Iu)|].
apply andb_true_iff in C as(Eq & Kt);apply Nat.eqb_eq in Eq;exact(NI_same p q s u Eq(K Kt)Iu H).
Qed.
Lemma keys_kept_r {F} a(s u:state 64 F) r ks:forallb(fun k=>keeps_local k a)ks=true ->evaluate(a,s)=(r,u) ->(r=None \/r=Some Continue) ->
forall k,In k ks ->FLOOKUP(locals u)k=FLOOKUP(locals s)k.
Proof.
intros A E R k I;rewrite forallb_forall in A.
exact(keeps_local_sound k(a,s)(A k I)r u E ltac:(destruct R as[->| ->];[left|right;right];reflexivity)).
Qed.
Lemma NI_seqr {F} a p q(s u:state 64 F):vframed a=true ->code s=guest_table ->evaluate(a,s)=(None,u) ->
((fcls q=?0)%nat ||((fcls q=?fcls p)%nat && forallb(fun k=>keeps_local k a)(ckeys(fcls q))))=true ->NI p s ->NI q u.
Proof.
intros V Cs E C H;pose proof(vframed_sound(F:=F)a V s u None Cs E Logic.I(proj1 H))as Iu.
exact(NI_tr p q s u _ C(fun Kp=>keys_kept_r a s u None _ Kp E(or_introl eq_refl))Iu H).
Qed.
Lemma NI_wnext {F} b p q(s u:state 64 F) r:vframed b=true ->code s=guest_table ->evaluate(b,dec_clock s)=(r,u) ->(r=None \/r=Some Continue) ->
((fcls q=?0)%nat ||((fcls q=?fcls p)%nat && forallb(fun k=>keeps_local k b)(ckeys(fcls q))))=true ->NI p s ->NI q u.
Proof.
intros V Cs E R C H.
pose proof(vframed_sound(F:=F)b V(dec_clock s)u r Cs E ltac:(destruct R as[->| ->];exact Logic.I)(proj1 H:VInv(dec_clock s)))as Iu.
refine(NI_tr p q s u _ C _ Iu H);intros Kp k I;rewrite(keys_kept_r b(dec_clock s)u r _ Kp E R k I);reflexivity.
Qed.
Lemma NI_set {F} p q(s:state 64 F) x v:good x v ->((fcls q=?0)%nat ||((fcls q=?fcls p)%nat && negb(existsb(fun k=>bool_decide(k=x))(ckeys(fcls q)))))=true ->
NI p s ->NI q(set_var x v s).
Proof.
intros G C H;refine(NI_tr p q s _ _ C _(VInv_set s x v(proj1 H)G)H).
intros Nk k I.
assert(T:x<>k).
{ intro Q;subst k;apply negb_true_iff in Nk.
assert(T:existsb(fun k=>bool_decide(k=x))(ckeys(fcls q))=true)by(apply existsb_exists;exists x;split;[exact I|apply bool_decide_spec;reflexivity]);congruence. }
rewrite setv_other by exact T;reflexivity.
Qed.
Lemma VInv_deg {F}(s:state 64 F) x w:VInv s ->inD x=true ->FLOOKUP(locals s)x=Some(ValWord w) ->degv(ValWord w).
Proof. intros I D L;exact(proj1(proj2(I x _ L))D). Qed.
Lemma NI_break {F} p q(s u:state 64 F):evaluate(If(Cmp asm.NotLess(panLang.Const(n2w 0))(Var Local(strlit "d1")))panLang.Break panLang.Skip,s)=(None,u) ->
NI p s ->fcls q=1%nat ->NI q u.
Proof.
intros E H Cq;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s _)as[[[w]| |]|]eqn:G;try discriminate E.
destruct(negb _)eqn:Z;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;[discriminate E|injection E as <-].
apply negb_false_iff,bool_decide_spec in Z;subst w.
cbn[eval]in G;destruct(FLOOKUP(locals s)(strlit "d1"))as[[[d1]| |]|]eqn:L1;cbn in G;try discriminate G;injection G as G.
pose proof(cmp_false asm.NotLess(n2w 0)d1(n2w 0)G eq_refl)as Fl;cbn[asm.word_cmp]in Fl;apply negb_false_iff in Fl.
pose proof(deg_pos d1(VInv_deg s(strlit "d1")d1(proj1 H)eq_refl L1)Fl)as B.
unfold NI;rewrite Cq;split;[exact(proj1 H)|split;[intros _;exists d1;split;[exact L1|exact B]|split;[intro N;discriminate N|split;intro N;discriminate N]]].
Qed.
Lemma NI_inner {F} p q(s:state 64 F) w:eval s(Cmp asm.NotLess(Var Local(strlit "d0"))(Var Local(strlit "d1")))=Some(ValWord w) ->w<>n2w 0 ->
NI p s ->fcls p=1%nat ->fcls q=2%nat ->NI q(dec_clock s).
Proof.
intros G Nz H Cp Cq;destruct H as(I & HA & _).
destruct(HA Cp)as(w1 & L1 & B1).
destruct(cmp_words _ _ _ _ _ G)as(w0 & w1' & L0 & L1');rewrite L1 in L1';injection L1' as <-.
rewrite(cmp_eval _ _ _ _ w0 w1 L0 L1)in G;injection G as G.
pose proof(cmp_true asm.NotLess w0 w1 w G Nz)as Tr;cbn[asm.word_cmp]in Tr;apply negb_true_iff in Tr.
pose proof(deg_ge w0 w1(VInv_deg s(strlit "d0")w0 I eq_refl L0)B1 Tr)as B.
unfold NI;rewrite Cq;split;[exact I|split;[intro N;discriminate N|split;[intros _;exists w0,w1;split;[exact L0|split;[exact L1|lia]]|split;intro N;discriminate N]]].
Qed.
Lemma lower_const {F}(s:state 64 F) x k w:eval s(Cmp asm.Lower(Var Local x)(panLang.Const k))=Some(ValWord w) ->w<>n2w 0 ->
exists v,FLOOKUP(locals s)x=Some(ValWord v) /\w2n v<w2n k.
Proof.
intros G Nz;cbn[eval]in G;destruct(FLOOKUP(locals s)x)as[[[v]| |]|]eqn:L;cbn in G;try discriminate G;injection G as G.
pose proof(cmp_true asm.Lower v k w G Nz)as Tr;cbn[asm.word_cmp]in Tr;apply WORD_LO in Tr;exists v;auto.
Qed.
Lemma NI_jl {F} q(s:state 64 F) w:eval s(Cmp asm.Lower(Var Local(strlit "j"))(panLang.Const(n2w 13)))=Some(ValWord w) ->w<>n2w 0 ->
VInv s ->fcls q=3%nat ->NI q(dec_clock s).
Proof.
intros G Nz I Cq;destruct(lower_const s _ _ w G Nz)as(v & L & B);change(w2n(n2w 13:word 64))with 13 in B.
unfold NI;rewrite Cq;split;[exact I|split;[intro N;discriminate N|split;[intro N;discriminate N|split;[intros _;exists v;split;[exact L|lia]|intro N;discriminate N]]]].
Qed.
Lemma NI_il {F} q(s:state 64 F) w:eval s(Cmp asm.Lower(Var Local(strlit "i"))(panLang.Const(n2w 12)))=Some(ValWord w) ->w<>n2w 0 ->
VInv s ->fcls q=4%nat ->NI q(dec_clock s).
Proof.
intros G Nz I Cq;destruct(lower_const s _ _ w G Nz)as(v & L & B);change(w2n(n2w 12:word 64))with 12 in B.
unfold NI;rewrite Cq;split;[exact I|split;[intro N;discriminate N|split;[intro N;discriminate N|split;[intro N;discriminate N|intros _;exists v;split;[exact L|lia]]]]].
Qed.
Lemma cont_good {F}(s:state 64 F) x sh f args q body ls rt val u0:code s=guest_table ->vframed(DecCall x sh f args q)=true ->
Qz81.entry_call s f args body ls rt ->evaluate(body,set_locals ls(dec_clock s))=(Some(Return val),u0) ->shape_of val=sh ->good x val.
Proof.
intros C V(vs & Av & L & Ck)E Sh;cbn[vframed]in V;apply andb_true_iff in V as(V & _).
exact(dret_good s x sh f args vs body ls rt val u0 C V Sh Av L Ck E).
Qed.
Lemma alloc_good {F}(s:state 64 F) x k body ls rt val u0:inG x=true ->code s=guest_table ->
Qz81.entry_call s(strlit "alloc")[panLang.Const k]body ls rt ->416<=w2n k ->
(exists hp,FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) /\w2n hp<=scratchStart) ->
evaluate(body,set_locals ls(dec_clock s))=(Some(Return val),u0) ->good x val.
Proof.
intros Gx C En K HA E;destruct(alloc_dest s u0 _ body ls rt k val C En eq_refl HA E)as(p & -> & B).
destruct(GD_disj _ Gx)as(Dx & Cx);split;[intros _;exists p;split;[reflexivity|lia]|split;intro Q;congruence].
Qed.
Lemma f_inv {F}(en:state 64 F) q u:code en=guest_table ->VInv en ->
(forall y sh args tl(s:state 64 F),lreach fqB en(DecCall y sh(strlit "alloc")args tl)s ->
exists hp,FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) /\w2n hp<=scratchStart) ->
lreach fqB en q u ->NI q u.
Proof.
intros Ce I0 HA R;induction R as[|p s q u R IH L];[exact(NI_zero fqB en ltac:(vm_compute;reflexivity)I0)|].
pose proof(lreach_code _ _ _ _ Ce R)as Cs.
pose proof(lreach_sub _ _ _ _ R)as I;cbv[fqB Qz1218.subs app]in I.
repeat(destruct I as[<-|I];[inversion L;subst|]);[..|destruct I].
all:first[
match goal with Hx:eval _ ?e=Some ?v |- NI _(set_var ?x ?v _)=>
refine(NI_set _ _ _ x v(assign_good _ x e v(proj1 IH)_ Hx)_ IH);vm_compute;reflexivity end
|match goal with En:Qz81.entry_call _ ?f ?args ?bd _ _,Ev:evaluate(?bd,_)=(Some(Return ?val),_),Sh:shape_of ?val = ?sh
|- NI ?qq(set_var ?x ?val(set_locals _ _))=>
first[refine(NI_set _ _ _ x val(cont_good _ x sh f args qq bd _ _ val _ Cs _ En Ev Sh)_ IH);vm_compute;reflexivity
|refine(NI_set _ _ _ x val(good_free x val _)_ IH);vm_compute;reflexivity
|refine(NI_set _ _ _ x val(alloc_good _ x _ bd _ _ val _ _ Cs En _(HA _ _ _ _ _ R)Ev)_ IH);vm_compute;first[reflexivity|discriminate]] end
|match goal with Hx:evaluate(?a,_)=(None,_) |- _=>
first[refine(NI_break _ _ _ _ Hx IH _);vm_compute;reflexivity|refine(NI_seqr a _ _ _ _ _ Cs Hx _ IH);vm_compute;reflexivity] end
|match goal with Hx:evaluate(?b,dec_clock _)=(_,_),Rx:_=None \/_=Some Continue |- _=>refine(NI_wnext b _ _ _ _ _ _ Cs Hx Rx _ IH);vm_compute;reflexivity end
|match goal with Gx:eval _ _=Some(ValWord _),Nx:_<>n2w 0 |- NI _(dec_clock _)=>
first[refine(NI_inner _ _ _ _ Gx Nx IH _ _);vm_compute;reflexivity
|refine(NI_jl _ _ _ Gx Nx(proj1 IH)_);vm_compute;reflexivity
|refine(NI_il _ _ _ Gx Nx(proj1 IH)_);vm_compute;reflexivity
|refine(NI_tr _ _ _ _ true _(fun _ k _=>eq_refl)(proj1 IH)IH);vm_compute;reflexivity] end
|refine(NI_tr _ _ _ _ true _(fun _ k _=>eq_refl)(proj1 IH)IH);vm_compute;reflexivity
|destruct(negb _);refine(NI_tr _ _ _ _ true _(fun _ k _=>eq_refl)(proj1 IH)IH);vm_compute;reflexivity].
Qed.
Definition isWF(f:funname):bool:=bool_decide(f=strlit "memzero") ||bool_decide(f=strlit "memcpy") ||bool_decide(f=strlit "alloc") ||
bool_decide(f=strlit "heap_mark") ||bool_decide(f=strlit "heap_release") ||bool_decide(f=strlit "fq_poly_submul") ||memb f SF.
Lemma f_act {F}(en:state 64 F) b0 e0 q u:act isWF fqB en b0 e0 q u ->lreach fqB en q u.
Proof.
induction 1 as[q u R|b0 e0 p s f args bd ls rt q u A IH Here Wf En R];[exact R|exfalso].
pose proof(calls_callees _ _ _ _(lreach_sub _ _ _ _ IH)Here)as Ic.
assert(Cl:forallb isWF(Qz1218.callees fqB)=true)by(vm_compute;reflexivity).
rewrite forallb_forall in Cl;rewrite(Cl f Ic)in Wf;discriminate Wf.
Qed.
Lemma group_room {F}(s:state 64 F) x v:VInv s ->inG x=true ->FLOOKUP(locals s)x=Some v ->exists p,v=ValWord p /\w2n p+416<=scratchStart.
Proof. intros I G L;exact(proj1(I x v L)G). Qed.
(* A memzero/memcpy call whose destination is a local with room R>=size. *)
Lemma mem_call {F}(s:state 64 F) f args bd ls rt c x p k:code s=guest_table ->Qz81.entry_call s f args bd ls rt ->
(f=strlit "memzero" /\args=[Var Local x;panLang.Const k] \/exists sr,f=strlit "memcpy" /\args=[Var Local x;sr;panLang.Const k]) ->
FLOOKUP(locals s)x=Some(ValWord p) ->w2n p+w2n k<=scratchStart ->scratchStart<=w2n c ->table_writes_separate bd(set_locals ls(dec_clock s))c.
Proof.
intros C En Cs Lx Room Hc;pose proof ProofBatch0082.Qz1bc0.scratch_room2 as Hd0.
destruct(ProofBatch0082.Qz1bc0.helper_decls)as(_ & Dz & Dc).
destruct Cs as[(-> & ->)|(sr & -> & ->)].
- destruct(checked_scalar_call_argument s _ _ bd ls rt _ _ _ 0%nat(strlit "dst")_ C En Dz eq_refl eq_refl)as(base & -> & Eb & Hb).
cbn[eval]in Eb;rewrite Lx in Eb;injection Eb as <-.
destruct(checked_scalar_call_argument s _ _ _ ls rt _ _ _ 1%nat(strlit "n")_ C En Dz eq_refl eq_refl)as(len & _ & El & Hl).
cbn[eval]in El;injection El as <-.
refine(memzero_reached_writes _ p(w2n k)c Hb _ _ _);[rewrite n2w_w2n;exact Hl|lia|lia].
- destruct(checked_scalar_call_argument s _ _ bd ls rt _ _ _ 0%nat(strlit "dst")_ C En Dc eq_refl eq_refl)as(base & -> & Eb & Hb).
cbn[eval]in Eb;rewrite Lx in Eb;injection Eb as <-.
destruct(checked_scalar_call_argument s _ _ _ ls rt _ _ _ 2%nat(strlit "n")_ C En Dc eq_refl eq_refl)as(len & _ & El & Hl).
cbn[eval]in El;injection El as <-.
refine(memcpy_reached_writes _ p(w2n k)c Hb _ _ _);[rewrite n2w_w2n;exact Hl|lia|lia].
Qed.
Definition roomok(x:varname)(k:word 64):bool:=(inG x && (w2n k<=?416)) ||(bool_decide(x=strlit "d") && (w2n k<=?384)).
Definition memok(f:funname)(args:list(exp 64)):bool:=match args with
| [Var Local x;panLang.Const k]=>bool_decide(f=strlit "memzero") && roomok x k
| [Var Local x;_;panLang.Const k]=>bool_decide(f=strlit "memcpy") && roomok x k
| _=>false end.
Lemma mem_site {F}(s:state 64 F) f args bd ls rt c dw:code s=guest_table ->VInv s ->FLOOKUP(locals s)(strlit "d")=Some(ValWord dw) ->
w2n dw+384<=scratchStart ->Qz81.entry_call s f args bd ls rt ->memok f args=true ->scratchStart<=w2n c ->
table_writes_separate bd(set_locals ls(dec_clock s))c.
Proof.
intros C I Ld Rd En M Hc;destruct(ProofBatch0082.Qz1bc0.helper_decls)as(_ & Dz & Dc).
assert(Gen:forall x k,roomok x k=true ->(f=strlit "memzero" /\args=[Var Local x;panLang.Const k] \/exists sr,f=strlit "memcpy" /\args=[Var Local x;sr;panLang.Const k]) ->
table_writes_separate bd(set_locals ls(dec_clock s))c).
{ intros x k Rk Cs.
assert(Ex:exists p,FLOOKUP(locals s)x=Some(ValWord p)).
{ destruct Cs as[(-> & ->)|(sr & -> & ->)];
[destruct(checked_scalar_call_argument s _ _ bd ls rt _ _ _ 0%nat(strlit "dst")_ C En Dz eq_refl eq_refl)as(base & _ & Eb & _)
|destruct(checked_scalar_call_argument s _ _ bd ls rt _ _ _ 0%nat(strlit "dst")_ C En Dc eq_refl eq_refl)as(base & _ & Eb & _)];
cbn[eval]in Eb;exists base;exact Eb. }
destruct Ex as(p & Lx).
unfold roomok in Rk;apply orb_true_iff in Rk as[Rk|Rk];apply andb_true_iff in Rk as(Rx & Kk);apply N.leb_le in Kk.
- destruct(group_room s x _ I Rx Lx)as(p' & Q & Rp);injection Q as <-.
exact(mem_call s f args bd ls rt c x p k C En Cs Lx ltac:(lia)Hc).
- apply bool_decide_spec in Rx;subst x;rewrite Ld in Lx;injection Lx as <-.
exact(mem_call s f args bd ls rt c _ dw k C En Cs Ld ltac:(lia)Hc). }
unfold memok in M;
repeat match type of M with context[match ?y with _=>_ end]=>destruct y end;try discriminate M;
apply andb_true_iff in M as(Fz & Rk);apply bool_decide_spec in Fz;
first[exact(Gen _ _ Rk(or_introl(conj Fz eq_refl)))|exact(Gen _ _ Rk(or_intror(ex_intro _ _(conj Fz eq_refl))))].
Qed.
Lemma sub_B {F}(s:state 64 F) bd ls rt c p:code s=guest_table ->NI p s ->fcls p=2%nat ->
Qz81.entry_call s(strlit "fq_poly_submul")[Var Local(strlit "r0");Var Local(strlit "r1");Var Local(strlit "cf");
Op asm.Sub[Var Local(strlit "d0");Var Local(strlit "d1")];Var Local(strlit "d1")]bd ls rt ->scratchStart<=w2n c ->
table_writes_separate bd(set_locals ls(dec_clock s))c.
Proof.
intros C(I & _ & HB & _) Cp En Hc;destruct(HB Cp)as(w0 & w1 & L0 & L1 & B1 & B01 & B0).
destruct(checked_scalar_call_argument s _ _ bd ls rt _ _ _ 0%nat(strlit "a")_ C En sm_decl eq_refl eq_refl)as(ar & _ & Ea & _).
pose proof Ea as Ea';cbn[eval]in Ea';destruct(group_room s(strlit "r0")_ I ltac:(vm_compute;reflexivity)Ea')as(p' & Q & Rp);injection Q as <-.
assert(Es:eval s(Op asm.Sub[Var Local(strlit "d0");Var Local(strlit "d1")])=Some(ValWord(w0-w1)%w))
by(cbn[eval extra.OPT_MMAP];rewrite L0,L1;cbn;reflexivity).
assert(Ed:eval s(Var Local(strlit "d1"))=Some(ValWord w1))by exact L1.
assert(Sub:w2n(w0-w1)%w=w2n w0-w2n w1)by(rewrite word_sub_w2n;[reflexivity|apply WORD_LS;exact B01]).
exact(submul_writes s _ bd ls rt c C En _ _ _ ar(w0-w1)%w w1 eq_refl eq_refl eq_refl Ea Es Ed ltac:(rewrite Sub;lia)Rp Hc).
Qed.
Lemma sub_C {F}(s:state 64 F) bd ls rt c p:code s=guest_table ->NI p s ->fcls p=3%nat ->
Qz81.entry_call s(strlit "fq_poly_submul")[Var Local(strlit "tmp");Var Local(strlit "s1");Var Local(strlit "qj");
Var Local(strlit "j");Op asm.Sub[panLang.Const(n2w 12);Var Local(strlit "j")]]bd ls rt ->scratchStart<=w2n c ->
table_writes_separate bd(set_locals ls(dec_clock s))c.
Proof.
intros C(I & _ & _ & HC & _) Cp En Hc;destruct(HC Cp)as(j & Lj & Bj).
destruct(checked_scalar_call_argument s _ _ bd ls rt _ _ _ 0%nat(strlit "a")_ C En sm_decl eq_refl eq_refl)as(ar & _ & Ea & _).
pose proof Ea as Ea';cbn[eval]in Ea';destruct(group_room s(strlit "tmp")_ I ltac:(vm_compute;reflexivity)Ea')as(p' & Q & Rp);injection Q as <-.
assert(Es:eval s(Op asm.Sub[panLang.Const(n2w 12);Var Local(strlit "j")])=Some(ValWord(n2w 12-j)%w))
by(cbn[eval extra.OPT_MMAP];rewrite Lj;cbn;reflexivity).
assert(Sub:w2n(n2w 12-j)%w=12-w2n j)by(rewrite word_sub_w2n;[reflexivity|apply WORD_LS;change(w2n(n2w 12:word 64))with 12;exact Bj]).
exact(submul_writes s _ bd ls rt c C En _ _ _ ar j(n2w 12-j)%w eq_refl eq_refl eq_refl Ea Lj Es ltac:(rewrite Sub;lia)Rp Hc).
Qed.


Example fq_decl:FLOOKUP guest_table(strlit "fq12_inv")=Some([(strlit "d",One);(strlit "a",One)],(function_body guestFn_fq12_inv,One)).
Proof. vm_compute;reflexivity. Qed.
(* At a call site fq12_inv(d,a): d+384 at or below scratchStart and the heap ceiling at the reached allocations. *)
End Qz1ca7.

Module Qz1ca8.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz3 Qz5 Qz1 Qz2c8 Qz2b5 Qz17b Qz2c Qz899 Qz8b0 Qz378 Qz101d Qzde Qz4a Qzd4 Qz8b1 Qz8b5 Qz1bd Qz1da Qz1a9 Qz1b3 Qz81 Qz54.
Open Scope N_scope.
Import Parameters.
Import Qzd65 Qzd66 Qzddd Qz18 ProtectedGlobal Qz159 Qze3.
Import Qzdde Qz3c8.
Import Qze66 Qz4c0 Qz4b7 Qzd4 Qz4a.
Import Qze67 Qze6a Qze68 Qz479 Qz31e Qze50 Qzdf7 Qz2ac Qze1.
Import Qze6b Qz2ee Qz2c2 Qz1a9 Qze65 Qz10 Qzc Qz477.
Import Qze72 Qze6f.
Import Qzfc7 Qz4c4 Qz4c6 Qze73 Qz8b6 Qz2c8 Qz2b5 Qze71 Qze6c Qzf24 Qz60f Qzfd3 RunInvCont Qzfcc Qzfaf Qzf98 Qzfa1.
Import SiteEm Qzfd4 Qzfd1 Qz459 Qz458 Qz45c Qze82 Qz318 Qze78 Qzfd6 PlacedSites Qze8f HandlerFam3 Qze8e Qzfd7 Qz17c Qzfc8 CoreSites2 Qzfa3 Qzfc3 Qze7a Qze7e Qze7d Qz1a8 Qzfc9 Qzfca Qze89 Qz473 Qz4f Qz63 Qz67 Qz2ef Qz4f9 Qz1010 Qzfb5 Qzfb4 Qzea Qzfab Qz8c Qz18e Qz190 Qz120 Qz4f5 Qzfbd Qzfbe Qzfbb Qzfbc Qz173 Qz55 Qzf9f Qzdd Qzdb Qzf9e Qzfa9 Qz149 Qz3d2 Qze77 Qz68 Qz1011 Qz1018 Qz1019 Qz101a Qz101c Qz418 Qz416 Qz414 Qz7 Qz378 Qz101d Qzfbf Qz1017 Qz17d Qz9d Qz100e Qz100f Qzfd5 Qzfcf CoreSites3 Qz4d Qz1c6 Qz100d Qz17b Qz101e Qz17a Qz97d Qz101f Qz1020 Qz1021 Qzc14 Qze79 Qz1022 Qz1024 Qz1211.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import Qze7d Qze83.
Import Qze7a Qz1bbf Qz123d Qzbcd Qz623.
Import Qz1bc0 Qz1bc1 Qz122d Qz1960 Qz1220 Qz120d Qz18 Qz1210 Qz1239 Qz123b Qz1024 Qz1adb Qz1203 Qzfc0 Qz318 Qz1211 Qz1212.
Import Qz1961 Qz1221 Qz1c98 Qz150a Qze3 Qz1bc6 Qz1c90.

Open Scope N_scope.
(* pre_alt_bn128_pairing_check in the marked-cell layer, with the batch-5 checker at statB (okG statB at every reached state
   is the startup premise HGB, as in PrecompileBatch5). bn254_init is closed by its own ProvCheckA instance; fq12_inv calls
   are closed by the premise Fq12 (its write summary at d+384<=scratchStart). *)
Definition pR:=strlit "pre_alt_bn128_pairing_check".
Definition handledP(f:funname):bool:=handled5 f ||bool_decide(f=strlit "bn254_init") ||bool_decide(f=strlit "fq12_inv").
Definition hardP_call(p:prog 64):bool:=match p with
| panLang.Call _ f _|DecCall _ _ f _ _=>isWB f && negb(handledP f) |_=>false end.
Definition hc_tableP:=filter(fun it=>negb(handledP(fst it)))hc_table.
Fixpoint hc_growP(n:nat)(bad:list funname):=match n with O=>bad
|S n=>hc_growP n(bad++map fst(filter(fun it=>negb(hc_memb(fst it)bad) &&existsb(fun g=>hc_memb g bad)(snd it))hc_tableP)) end.
Definition hardP_reachers:=Eval vm_compute in hc_growP 40(filter(fun f=>isWB f && negb(handledP f))(map fst(functions guestAst))).
Definition hardP_allowed f:=negb(hc_memb f hardP_reachers).
Definition bnI:=strlit "bn254_init".
Local Example pm_ok:forallb(excluded_entry hardP_call hardP_allowed)(functions guestAst)=true /\excludes_site hardP_call hardP_allowed(bodyof pR)=true /\
In pR closed5 /\portable_precompile pR=true /\
chkA isW1 wreq1 nalts(fun g=>memb g [])statB [] [] [] [] (bodyof bnI)=true /\
forallb(fun f=>isW1 f)(Qz1218.callees(bodyof bnI))=true /\
forallb(fun p=>match p with panLang.Store de _=>match ev_offset de with Some _=>false |None=>true end |_=>true end)(Qz1218.subs(bodyof bnI))=true /\
wreqB(strlit "fq12_inv")=fun args=>match args with [d;_]=>Some[(d,384)] |_=>None end.
Proof. split;[vm_compute;reflexivity|split;[vm_compute;reflexivity|split;[vm_compute;auto 10|split;[vm_compute;reflexivity|split;[vm_compute;reflexivity|split;[vm_compute;reflexivity|split;[vm_compute;reflexivity|reflexivity]]]]]]]. Qed.
Import Qz1ca7.
Local Opaque guest_table guestAst evaluate dispatcher.

Section Pairing.
Context {F:Type}(caller:state 64 F)(args:list(exp 64))(body:prog 64)(ls:fmap varname(panSem.v 64))(rt:shape)(ev rec c:word 64).
Hypothesis C:code caller=guest_table.
Hypothesis Entry:Qz81.entry_call caller pR args body ls rt.
Hypothesis Ev:FLOOKUP(globals caller)(strlit "ev")=Some(ValWord ev).
Hypothesis Fr:frame_record ev.
Hypothesis B:w2n rec+104<=w2n ev.
Hypothesis Hr:scratchStart<=w2n rec.
Hypothesis Mc:marked_cells rec ev c.
Hypothesis HAall:forall y sh args' tl(s:state 64 F),reached(bodyof pR)(set_locals ls(dec_clock caller))(DecCall y sh(strlit "alloc")args' tl)s ->
exists hp,FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) /\w2n hp<=scratchStart.
(* Startup obligation (PrecompileBatch5): statT and the bn254 workspaces hold rooms at every reached state. *)
Hypothesis HGB:forall q(u:state 64 F),reached(bodyof pR)(set_locals ls(dec_clock caller))q u ->okG scratchStart statB u.




End Pairing.
End Qz1ca8.

Module Qz1ca9.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz3 Qz5 Qz1 Qz2c8 Qz2b5 Qz17b Qz2c Qz899 Qz8b0 Qz378 Qz101d Qzde Qz4a Qzd4 Qz8b1 Qz8b5 Qz1bd Qz1da Qz1a9 Qz1b3 Qz81 Qz54.
Open Scope N_scope.
Import Parameters.
Import Qzd65 Qzd66 Qzddd Qz18 ProtectedGlobal Qz159 Qze3.
Import Qzdde Qz3c8.
Import Qze66 Qz4c0 Qz4b7 Qzd4 Qz4a.
Import Qze67 Qze6a Qze68 Qz479 Qz31e Qze50 Qzdf7 Qz2ac Qze1.
Import Qze6b Qz2ee Qz2c2 Qz1a9 Qze65 Qz10 Qzc Qz477.
Import Qze72 Qze6f.
Import Qzfc7 Qz4c4 Qz4c6 Qze73 Qz8b6 Qz2c8 Qz2b5 Qze71 Qze6c Qzf24 Qz60f Qzfd3 RunInvCont Qzfcc Qzfaf Qzf98 Qzfa1.
Import SiteEm Qzfd4 Qzfd1 Qz459 Qz458 Qz45c Qze82 Qz318 Qze78 Qzfd6 PlacedSites Qze8f HandlerFam3 Qze8e Qzfd7 Qz17c Qzfc8 CoreSites2 Qzfa3 Qzfc3 Qze7a Qze7e Qze7d Qz1a8 Qzfc9 Qzfca Qze89 Qz473 Qz4f Qz63 Qz67 Qz2ef Qz4f9 Qz1010 Qzfb5 Qzfb4 Qzea Qzfab Qz8c Qz18e Qz190 Qz120 Qz4f5 Qzfbd Qzfbe Qzfbb Qzfbc Qz173 Qz55 Qzf9f Qzdd Qzdb Qzf9e Qzfa9 Qz149 Qz3d2 Qze77 Qz68 Qz1011 Qz1018 Qz1019 Qz101a Qz101c Qz418 Qz416 Qz414 Qz7 Qz378 Qz101d Qzfbf Qz1017 Qz17d Qz9d Qz100e Qz100f Qzfd5 Qzfcf CoreSites3 Qz4d Qz1c6 Qz100d Qz17b Qz101e Qz17a Qz97d Qz101f Qz1020 Qz1021 Qzc14 Qze79 Qz1022 Qz1024 Qz1211.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import Qze7d Qze83.
Import Qze7a Qz1bbf Qz123d Qzbcd Qz623.
Import Qz1bc0 Qz1bc1 Qz122d Qz1960 Qz1220 Qz120d Qz18 Qz1210 Qz1239 Qz123b Qz1024 Qz1adb Qz1203 Qzfc0 Qz318 Qz1211 Qz1212.
Open Scope N_scope.
Import Qz1c88 Qz1c89 Qz102a Qz1c82.
Import Qz100c Qz1c8a.
Import Qz1c8b Qze8d.
Import Qz1c91 Qz1c90 Qz1c7a Qz1bc7 Qz101e Qz1c92 Qz1c8c Qz1c8d Qz1232 Qz1233 Qz1c7b Qzaf9 Qzafb Qzafc Qz44f Qz1c7d.
Import Qz1221 Qz1c97 Qz1c98 Qz1c99 Qz1c9a Qz1c96 Qz1961.
Import Qz1ca3 Qz1ca6 Qz1ca8 Qz1966 Qz1968 Qz1218.
Local Opaque guest_table guestAst evaluate dispatcher.
Theorem pairing_older {F}(caller:state 64 F) args ls rt ev c:
code caller=guest_table ->
Qz81.entry_call caller pR args (bodyof pR) ls rt ->
FLOOKUP(globals caller)(strlit "ev")=Some(ValWord ev) ->
frame_record ev ->w2n c<w2n ev ->
let en:=set_locals ls(dec_clock caller)in
(forall y sh args' tl(s:state 64 F),reached(bodyof pR)en(DecCall y sh(strlit "alloc")args' tl)s ->
exists hp,FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) /\w2n c+8<=w2n hp<=scratchStart) ->
(forall q u,reached(bodyof pR)en q u ->bn_workspace_rooms u) ->
invocation_cell_post c caller (bodyof pR) ls.
Proof.
intros C Entry Ev Fr Below en HAall Warm res last Run Flow.
destruct Qz1ca8.pm_ok as(Cl & X & _ & Port & _ & _ & _ & Wfq).
pose proof(proj1(forallb_forall _ _)(proj1 pair_check) pR (or_introl eq_refl))as Root;cbv beta in Root.
assert(Ce:code en=guest_table)by exact C.
assert(Out:w2n c<w2n ev \/w2n ev+280<=w2n c)by now left.
pose proof ProofBatch0082.Qz1bc0.scratch_room2 as Hd0;assert(Hd:scratchStart<dimword 64)by lia.
assert(HG:forall q(u:state 64 F),reached(bodyof pR)en q u ->sepG c scratchStart [] u)by(intros q u _ g k v[]).
assert(Ro:sepH c scratchStart [] en)by(intros x c0 p0 I;destruct I).
assert(Rs:sok [] en)by(intros x sh G;discriminate G).
destruct Qz1c9a.serial_ok as(_ & _ & S64 & S32 & U256).
refine(activation_keeps_cell isWB (bodyof pR) en c Ce
(checked_callee _ _ _ _ _ _ C Entry)
(portable_precompile_handlers _ _ _ _ _ _ C Port Entry) _ _ res last Run _).
- intros b0 e0 p s A.
destruct p;cbn[local_store_frame];try exact Logic.I.
+ intros dst v D V.
match type of A with context[panLang.Store ?de ?dv]=>destruct(ev_offset de)as[k|]eqn:K end.
* exact(portable_precompile_ev_store caller s pR args(bodyof pR)ls rt _ _ k dst v ev c C Port Entry Ev
(act_reached _ _ _ _ _ _ _ A)Fr Out K D V).
* pose proof(sep_actA_store c isWB wreqB pair_contract pair_in [] scratchStart(bodyof pR)en [] [] Ce Hd(N.le_refl _)HAall Root
HG Ro Rs pair_fall b0 e0 _ _ s dst v A K D V)as Le.
destruct Le as(Fit & [Under|Over]);[apply misses_below;exact Under|apply misses_above;lia].
+ intros dst D E.
pose proof(sep_actA_byte c isWB wreqB pair_contract pair_in [] scratchStart(bodyof pR)en [] [] Ce Hd(N.le_refl _)HAall Root
HG Ro Rs pair_fall b0 e0 _ _ s dst A D)as Le.
destruct Le as(_ & [Under|Over]);[subst c;pose proof(byte_align_le dst);lia|exact(byte_above c dst Over E)].
- intros b0 e0 p s f args' bd ls' rt' A Here Wf En.
pose proof(path_code _ _ Ce _ _(act_reached _ _ _ _ _ _ _ A))as Cs.
destruct(sep_actA_wcall c isWB wreqB pair_contract pair_in [] scratchStart(bodyof pR)en [] [] Ce Hd(N.le_refl _)HAall Root
HG Ro Rs pair_fall b0 e0 p s f args' A Here Wf)as(ie & rs & Ii & Wq & Rg & Same).
pose proof(entry_same s(csub ie)f args' bd ls' rt' Same En)as En2.
destruct(handledP f)eqn:Hp.
2:{ exfalso;pose proof(excluded_reach hardP_call hardP_allowed Cl _ _ _ _ Ce X(act_reached _ _ _ _ _ _ _ A))as M.
destruct p;cbn[calls_here]in Here;try contradiction;destruct Here as[-> ->];cbn[hardP_call]in M;rewrite Wf,Hp in M;discriminate M. }
unfold handledP in Hp;apply orb_true_iff in Hp as[Hp|Bf];[apply orb_true_iff in Hp as[H5|Bb]|].
2:{ apply bool_decide_spec in Bb;subst f.
pose proof(Qz1218.entry_body s _ args' bd ls' rt' Cs En)as Eb.
assert(Eb':bd=bodyof bnI)by(rewrite Eb;reflexivity);clear Eb;subst bd.
intros rr t Eval _.
pose proof(bn_warm_return (set_locals ls'(dec_clock s)) (Warm _ _ (act_reached _ _ _ _ _ _ _ A)))as G.
change(evaluate(bodyof bnI,set_locals ls'(dec_clock s))=(Some(panSem.Return(ValWord(n2w 0))), empty_locals(set_locals ls'(dec_clock s))))in G.
rewrite G in Eval;injection Eval as <- <-;reflexivity. }
all: assert(Whole:table_writes_separate bd(set_locals ls'(dec_clock s))c ->invocation_cell_post c s bd ls')
by(intros Writes rr t Eval _;exact(run_memory_cell bd (set_locals ls'(dec_clock s)) c Cs Writes (bd,set_locals ls'(dec_clock s))
(reached_root _ _)(checked_callee _ _ _ _ _ _ Cs En) rr t Eval)).
all: apply Whole.
2:{ apply bool_decide_spec in Bf;subst f;rewrite Wfq in Wq.
destruct args' as[|d[|a[|x r]]];cbn in Wq;try discriminate Wq;injection Wq as <-.
destruct(checked_scalar_call_argument s _ _ bd ls' rt' _ _ _ 0%nat(strlit "d")d Cs En ltac:(vm_compute;reflexivity) eq_refl eq_refl)as(dw & _ & Ed & _).
refine(fq12_apart c s _ bd ls' rt' d dw Cs En eq_refl Ed
(Rg _ 384 dw(or_introl eq_refl)(Same _ _ Ed))_).
intros y sh a2 tl u R1;apply HAall with(y:=y)(sh:=sh)(args':=a2)(tl:=tl).
exact(reached_trans _ _ _ _ _ _(reached_child _ _ _ _ _ _ (act_reached _ _ _ _ _ _ _ A)(call_child p s _ _ _ _ _ Here En))R1).
}
destruct(easy_helper f)eqn:Ez.
+ apply orb_true_iff in Ez as[Cg|Hh].
* apply bool_decide_spec in Cg;subst f.
pose proof(portable_precompile_keeps_active caller pR args(bodyof pR)ls rt ev C Port Entry Ev _ _(act_reached _ _ _ _ _ _ _ A))as Evs.
exact(charge_gas_writes s args' bd ls' rt' ev c Cs Evs En Fr Out).
* exact(heap_helper_stores s f args' bd ls' rt' Cs Hh En c).
+ rewrite(wreqB_handled f _ H5 Ez)in Wq.
set(a2:=map(csub ie)args')in *;clearbody a2.
pose proof H5 as Hf';unfold handled5,mid_helper in Hf';rewrite Ez in Hf';cbn[orb]in Hf'.
repeat rewrite orb_true_iff in Hf';destruct Hf' as[[[[[Bz|Bc]|Bs]|Bs]|Bb]|Bu].
{ apply bool_decide_spec in Bz;subst f;exact(zero_separated s a2 bd ls' rt' rs c Cs En2 Wq Rg). }
{ apply bool_decide_spec in Bc;subst f;exact(copy_separated s a2 bd ls' rt' rs c Cs En2 Wq Rg). }
{ apply bool_decide_spec in Bs;subst f.
destruct(wreq_st_be64 a2 rs Wq)as(d & v & -> & ->).
destruct(checked_scalar_call_argument s _ [d;v] bd ls' rt' _ _ _ 0%nat(strlit "p")d Cs En2(proj1 ProofBatch0082.Qz1bc0.helper_decls)eq_refl eq_refl)as(w & -> & Ew & Hw).
unfold serial_check in S64;apply andb_true_iff in S64 as(Rt & Xs).
exact(serial_body (set_locals ls'(dec_clock s)) (bodyof(strlit "st_be64")) "p" 8 w c Cs Rt Xs Hw (Rg d 8 w(or_introl eq_refl)Ew)). }
{ apply bool_decide_spec in Bs;subst f.
destruct(wreq_st_be32 a2 rs Wq)as(d & v & -> & ->).
destruct(checked_scalar_call_argument s _ [d;v] bd ls' rt' _ _ _ 0%nat(strlit "p")d Cs En2 ProofBatch0082.Qz1bc0.sb32_decl eq_refl eq_refl)as(w & -> & Ew & Hw).
unfold serial_check in S32;apply andb_true_iff in S32 as(Rt & Xs).
exact(serial_body (set_locals ls'(dec_clock s)) (bodyof(strlit "st_be32")) "p" 4 w c Cs Rt Xs Hw (Rg d 4 w(or_introl eq_refl)Ew)). }
{ apply bool_decide_spec in Bb;subst f;exact(buffer_read_wcall_apart s a2 bd ls' rt' rs c Cs En2 Wq Rg). }
apply bool_decide_spec in Bu;subst f.
destruct(wreq_u256 a2 rs Wq)as(a0 & d & -> & ->).
destruct(checked_scalar_call_argument s _ [a0;d] bd ls' rt' _ _ _ 1%nat(strlit "out")d Cs En2 Qz1c90.u256_decl eq_refl eq_refl)as(w & -> & Ew & Hw).
unfold serial_check in U256;apply andb_true_iff in U256 as(Rt & Xs).
exact(serial_body (set_locals ls'(dec_clock s)) (bodyof(strlit "u256_to_be32")) "out" 32 w c Cs Rt Xs Hw (Rg d 32 w(or_introl eq_refl)Ew)).
- destruct res as[[| | | |ret|tag payload|event]|];first[exact Flow|exact Logic.I].
Qed.
End Qz1ca9.

Module Qz1caa.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz3 Qz5 Qz1 Qz2c8 Qz2b5 Qz17b Qz2c Qz899 Qz8b0 Qz378 Qz101d Qzde Qz4a Qzd4 Qz8b1 Qz8b5 Qz1bd Qz1da Qz1a9 Qz1b3 Qz81 Qz54.
Open Scope N_scope.
Import Parameters.
Import Qzd65 Qzd66 Qzddd Qz18 ProtectedGlobal Qz159 Qze3.
Import Qzdde Qz3c8.
Import Qze66 Qz4c0 Qz4b7 Qzd4 Qz4a.
Import Qze67 Qze6a Qze68 Qz479 Qz31e Qze50 Qzdf7 Qz2ac Qze1.
Import Qze6b Qz2ee Qz2c2 Qz1a9 Qze65 Qz10 Qzc Qz477.
Import Qze72 Qze6f.
Import Qzfc7 Qz4c4 Qz4c6 Qze73 Qz8b6 Qz2c8 Qz2b5 Qze71 Qze6c Qzf24 Qz60f Qzfd3 RunInvCont Qzfcc Qzfaf Qzf98 Qzfa1.
Import SiteEm Qzfd4 Qzfd1 Qz459 Qz458 Qz45c Qze82 Qz318 Qze78 Qzfd6 PlacedSites Qze8f HandlerFam3 Qze8e Qzfd7 Qzfc8 CoreSites2 Qzfa3 Qzfc3 Qze7a Qze7e Qze7d Qz1a8 Qzfc9 Qzfca Qze89 Qz473 Qz4f Qz63 Qz67 Qz2ef Qz4f9 Qz1010 Qzfb5 Qzfb4 Qzea Qzfab Qz8c Qz18e Qz190 Qz120 Qz4f5 Qzfbd Qzfbe Qzfbb Qzfbc Qz173 Qz55 Qzf9f Qzdd Qzdb Qzf9e Qzfa9 Qz149 Qz3d2 Qze77 Qz68 Qz1011 Qz1018 Qz1019 Qz101a Qz101c Qz418 Qz416 Qz414 Qz7 Qz378 Qzfbf Qz1017 Qz17d Qz9d Qz100e Qz100f Qzfd5 Qzfcf CoreSites3 Qz4d Qz1c6 Qz100d Qz17b Qz101e Qz17a Qz97d Qz101f Qz1020 Qz1021 Qzc14 Qze79 Qz1022 Qz1023 Qz1024 Qz101d Qz17c Qz11f1.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import Qz1024 Qz1216 Qz1220 Qz1221 Qz1222 LinDom Qzfbb Qz1023 Qz101e.
Local Opaque guest_table guestAst evaluate.
Import LinRel Qz1c88.
Section SeparatedLinearRooms.
Variable cell:word 64.
(* Signed bounds can be negative. Retain the original upper bound and
   track which side of the protected word contains the usable prefix. *)
Definition signed_span (H:N)(p:word 64)(n:Z):Prop:=
(Z.of_N(w2n p)+n<=Z.of_N H /\
(Z.of_N(w2n p)+n<=Z.of_N(w2n cell) \/ Z.of_N(w2n cell)+8<=Z.of_N(w2n p)))%Z.
Lemma signed_span_nat H p n:signed_span H p (Z.of_N n) <->apart_span cell H p n.
Proof. unfold signed_span,apart_span;lia. Qed.
Definition sepRm {F} H(rm:rmE)(s:state 64 F):=forall x L px,In(x,L)rm ->FLOOKUP(locals s)x=Some(ValWord px) ->
exists v,leval s L=Some v /\signed_span H px v.
Lemma rooms_of_apart {F} H env rm(s:state 64 F) x L px:sepH cell H env s ->sepRm H rm s ->In L(rooms_of env rm x) ->FLOOKUP(locals s)x=Some(ValWord px) ->
exists v,leval s L=Some v /\signed_span H px v.
Proof.
intros O Om I Lx;unfold rooms_of in I;apply in_app_or in I as[I|I];apply in_map_iff in I as([x' c] & <- & I);apply filter_In in I as(I & B);
apply bool_decide_spec in B;cbn in B;subst x'.
- exists(Z.of_N c);rewrite leval_const;split;[reflexivity|];apply signed_span_nat;exact(O x c px I Lx).
- exact(Om x c px I Lx).
Qed.
Section Rooms.
Variable env:renv.
Variable rm:rmE.
Variable ie:ienv.
Variable R:list lin.
Lemma pokR_apart {F} H(s:state 64 F) de n d:H<dimword 64 ->sepH cell H env s ->sepRm H rm s ->iok ie s ->rok_lin R s ->pokR env rm ie R de n=true ->(0<=n)%Z ->
eval s de=Some(ValWord d) ->signed_span H d n.
Proof.
intros Hd O Om Ii Rk P Np E;unfold pokR in P;destruct(pdec de)as[[x o]|]eqn:Pd;[|discriminate P].
destruct(lb ie R o)as[[Lo Uo]|]eqn:Lb;[|discriminate P];apply existsb_exists in P as(Lx & I & En).
destruct(pdec_eval s de x o d Pd E)as(px & ov & Lx' & Eo & ->).
destruct(rooms_of_apart H env rm s x Lx px O Om I Lx')as(vx & Ex & Bx).
destruct(lb_sound ie R s Ii Rk o _ _ Lb Eo)as(w & Q & a & b & _ & Ub & Bo);injection Q as <-;cbn[fst snd]in Ub.
pose proof(ent_sound ie R s _ _ Ii Rk En(leval_add s _ _ _ _(leval_sub s _ _ _ _ Ub Ex)(leval_const s n)))as W.
destruct(fit_add px ov H vx b n Hd (proj1 Bx)(proj2 Bo)ltac:(lia)Np)as(Ad & _);unfold signed_span in *;rewrite Ad;lia.
Qed.
Lemma drm_apart {F} H(s:state 64 F) y e val:H<dimword 64 ->sepH cell H env s ->sepRm H rm s ->iok ie s ->rok_lin R s ->eval s e=Some val ->
sepRm H(drm env rm ie R y e)(set_var y val s).
Proof.
intros Hd O Om Ii Rk E x L px I Lx;unfold drm in I;destruct(pdec e)as[[x0 o]|]eqn:Pd;[|destruct I].
destruct(bool_decide(x0=y))eqn:Xy;[destruct I|];assert(Nxy:x0<>y) by(intro Q;rewrite(proj2(bool_decide_spec _)Q)in Xy;discriminate Xy).
destruct(lb ie R o)as[[Lo Uo]|]eqn:Lb;[|destruct I];destruct(memv y Uo)eqn:My;[destruct I|].
apply in_flat_map in I as(L0 & I0 & I);destruct(negb(memv y L0) && ent ie R(lsub Uo L0))eqn:C;[|destruct I].
destruct I as[Eq|[]];injection Eq as <- <-;apply andb_true_iff in C as(M0 & En);apply negb_true_iff in M0.
rewrite setv_here in Lx;injection Lx as ->.
destruct(pdec_eval s e x0 o px Pd E)as(p0 & ov & Lx0 & Eo & Qd).
destruct(rooms_of_apart H env rm s x0 L0 p0 O Om I0 Lx0)as(vx & Ex & Bx).
destruct(lb_sound ie R s Ii Rk o _ _ Lb Eo)as(w & Q & a & b & _ & Ub & Bo);injection Q as <-;cbn[fst snd]in Ub.
pose proof(ent_sound ie R s _ _ Ii Rk En(leval_sub s _ _ _ _ Ub Ex))as W.
destruct(fit_add p0 ov H vx b 0 Hd (proj1 Bx)(proj2 Bo)ltac:(lia)ltac:(lia))as(Ad & _).
exists(vx-b)%Z;split;[|unfold signed_span in *;rewrite Qd,Ad;lia].
assert(Ml:memv y(lsub L0 Uo)=false) by exact(memv_sub y L0 Uo M0 My).
rewrite(leval_set s y _ _ Ml);exact(leval_sub s _ _ _ _ Ex Ub).
Qed.
End Rooms.
Definition sep_prel(H:N)(jp:nat*plin)(vs:list(panSem.v 64)):=forall p,nth_error vs(fst jp)=Some(ValWord p) ->
exists pv,pval(snd jp)vs=Some pv /\signed_span H p pv.
Lemma prelok_apart {F} H env rm ie R(s:state 64 F) args vs jp:H<dimword 64 ->sepH cell H env s ->sepRm H rm s ->iok ie s ->rok_lin R s ->
extra.OPT_MMAP(eval s)args=Some vs ->prelok env rm ie R args jp=true ->sep_prel H jp vs.
Proof.
intros Hd O Om Ii Rk Av P p Np;unfold prelok in P;destruct(nth_error args(fst jp))as[e|]eqn:Ne;[|discriminate P].
destruct(pdec e)as[[x o]|]eqn:Pd;[|discriminate P];destruct(psub ie R args true(snd jp))as[U|]eqn:Ps;[|discriminate P].
destruct(lb ie R o)as[[Lo Uo]|]eqn:Lb;[|discriminate P];apply existsb_exists in P as(Lx & I & C);apply andb_true_iff in C as(E1 & E2).
destruct(mmap_nth _ _ _ _ e Av Ne)as(v & Nv & Ev);rewrite Np in Nv;injection Nv as <-.
destruct(pdec_eval s e x o p Pd Ev)as(px & ov & Lx' & Eo & ->).
destruct(rooms_of_apart H env rm s x Lx px O Om I Lx')as(vx & Ex & Bx).
destruct(lb_sound ie R s Ii Rk o _ _ Lb Eo)as(w & Q & a & b & _ & Ub & Bo);injection Q as <-;cbn[fst snd]in Ub.
destruct(psub_sound ie R args s vs true _ U Ii Rk Av Ps)as(pv & u & Pv & Eu & Bu).
pose proof(ent_sound ie R s _ _ Ii Rk E1(leval_sub s _ _ _ _ Ub Ex))as W1.
pose proof(ent_sound ie R s _ _ Ii Rk E2(leval_sub s _ _ _ _(leval_add s _ _ _ _ Ub Eu)Ex))as W2.
destruct(fit_add px ov H vx b 0 Hd (proj1 Bx)(proj2 Bo)ltac:(lia)ltac:(lia))as(Ad & _).
exists pv;split;[exact Pv|unfold signed_span in *;rewrite Ad;lia].
Qed.
End SeparatedLinearRooms.
End Qz1caa.

Module Qz1cab.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz3 Qz5 Qz1 Qz2c8 Qz2b5 Qz17b Qz2c Qz899 Qz8b0 Qz378 Qz101d Qzde Qz4a Qzd4 Qz8b1 Qz8b5 Qz1bd Qz1da Qz1a9 Qz1b3 Qz81 Qz54.
Open Scope N_scope.
Import Parameters.
Import Qzd65 Qzd66 Qzddd Qz18 ProtectedGlobal Qz159 Qze3.
Import Qzdde Qz3c8.
Import Qze66 Qz4c0 Qz4b7 Qzd4 Qz4a.
Import Qze67 Qze6a Qze68 Qz479 Qz31e Qze50 Qzdf7 Qz2ac Qze1.
Import Qze6b Qz2ee Qz2c2 Qz1a9 Qze65 Qz10 Qzc Qz477.
Import Qze72 Qze6f.
Import Qzfc7 Qz4c4 Qz4c6 Qze73 Qz8b6 Qz2c8 Qz2b5 Qze71 Qze6c Qzf24 Qz60f Qzfd3 RunInvCont Qzfcc Qzfaf Qzf98 Qzfa1.
Import SiteEm Qzfd4 Qzfd1 Qz459 Qz458 Qz45c Qze82 Qz318 Qze78 Qzfd6 PlacedSites Qze8f HandlerFam3 Qze8e Qzfd7 Qzfc8 CoreSites2 Qzfa3 Qzfc3 Qze7a Qze7e Qze7d Qz1a8 Qzfc9 Qzfca Qze89 Qz473 Qz4f Qz63 Qz67 Qz2ef Qz4f9 Qz1010 Qzfb5 Qzfb4 Qzea Qzfab Qz8c Qz18e Qz190 Qz120 Qz4f5 Qzfbd Qzfbe Qzfbb Qzfbc Qz173 Qz55 Qzf9f Qzdd Qzdb Qzf9e Qzfa9 Qz149 Qz3d2 Qze77 Qz68 Qz1011 Qz1018 Qz1019 Qz101a Qz101c Qz418 Qz416 Qz414 Qz7 Qz378 Qzfbf Qz1017 Qz17d Qz9d Qz100e Qz100f Qzfd5 Qzfcf CoreSites3 Qz4d Qz1c6 Qz100d Qz17b Qz101e Qz17a Qz97d Qz101f Qz1020 Qz1021 Qzc14 Qze79 Qz1022 Qz1023 Qz1024 Qz101d Qz17c Qz11f1.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import Qz1024 Qz1216 Qz1220 Qz1221 Qz1222 LinDom LinRel Qz2ac Qz40 Qz363 Qz1c Qz100f Qz101e.
Local Opaque guest_table guestAst evaluate.
Import Qz1225 Qz1c88 Qz1c89 Qz1c97 Qz1caa.
Section SeparatedR.
Variable cell:word 64.
Definition sepR {F} H(lr:lrE)(s:state 64 F):=sepRm cell H(fst lr)s /\rok_lin(snd lr)s.
Lemma sepR_keep {F} H lr pr(s u:state 64 F):sepR H lr s ->(forall k,pr k=true ->FLOOKUP(locals u)k=FLOOKUP(locals s)k) ->sepR H(ckR pr lr)u.
Proof.
intros(Om & Rk)K;split.
- intros x L px I Lx;cbn[fst ckR]in I;apply filter_In in I as(I & P);apply andb_true_iff in P as(Px & PL).
rewrite(K x Px)in Lx;destruct(Om x L px I Lx)as(v & Ev & B);exists v;split;[rewrite(leval_keep s u pr L PL K);exact Ev|exact B].
- intros L I;cbn[snd ckR]in I;apply filter_In in I as(I & P);destruct(Rk L I)as(v & Ev & B);exists v;split;[rewrite(leval_keep s u pr L P K);exact Ev|exact B].
Qed.
Lemma sepR_same {F} H lr(s u:state 64 F):locals u=locals s ->sepR H lr s ->sepR H lr u.
Proof.
intros Q(Om & Rk);split.
- intros x L px I Lx;rewrite Q in Lx;destruct(Om x L px I Lx)as(v & Ev & B);exists v;split;[rewrite(leval_agree s u L(fun k _=>ltac:(rewrite Q;reflexivity)));exact Ev|exact B].
- intros L I;destruct(Rk L I)as(v & Ev & B);exists v;split;[rewrite(leval_agree s u L(fun k _=>ltac:(rewrite Q;reflexivity)));exact Ev|exact B].
Qed.
Lemma sepR_nil {F} H(s:state 64 F):sepR H([],[])s.
Proof. split;[intros x L px[]|intros L[]]. Qed.
Lemma sep_gaddR_ok {F} H ie lr(s:state 64 F) pos g w:iok ie s ->sepR H lr s ->eval s g=Some(ValWord w) ->pos=negb(bool_decide(w=n2w 0)) ->sepR H(gaddR pos ie g lr)s.
Proof. intros Ii(Om & Rk)G P;split;[exact Om|exact(rok_app _ _ s(grel_sound ie(snd lr)s pos g w Ii Rk G P)Rk)]. Qed.
Lemma sepRm_app {F} H A B(s:state 64 F):sepRm cell H A s ->sepRm cell H B s ->sepRm cell H(A++B)s.
Proof. intros RA RB x L px I;apply in_app_or in I as[I|I];[exact(RA x L px I)|exact(RB x L px I)]. Qed.
Lemma sep_decR_ok {F} H env ie lr(s:state 64 F) y e val:H<dimword 64 ->sepH cell H env s ->iok ie s ->sepR H lr s ->eval s e=Some val ->
sepR H(decR y e env ie lr)(set_var y val s).
Proof.
intros Hd O Ii(Om & Rk)E;pose proof(sepR_keep H lr(neqv y)s(set_var y val s)(conj Om Rk)(fun k K=>set_var_key s y val k(neqv_true y k K)))as(Om' & Rk').
split;[exact(sepRm_app H _ _ _(drm_apart cell env(fst lr)ie(snd lr)H s y e val Hd O Om Ii Rk E)Om')|exact(rok_app _ _ _(drel_sound ie(snd lr)s y e val Ii Rk E)Rk')].
Qed.
Lemma sep_postR_ok {F} H ie lr p(s t:state 64 F):iok ie s ->sepR H lr s ->evaluate(p,s)=(None,t) ->sepR H(postR ie p lr)t.
Proof.
intros Ii OR E;assert(Kp:forall k,keeps_local k p=true ->FLOOKUP(locals t)k=FLOOKUP(locals s)k) by(intros k K;exact(keeps_local_sound k(p,s)K None t E(or_introl eq_refl))).
pose proof(sepR_keep H lr _ s t OR Kp)as Df.
destruct p;try exact Df;cbn[postR].
destruct(exitsS(refT [] e ie)p1)eqn:X;[|exact Df].
assert(G0:eval s e=Some(ValWord(n2w 0))).
{ pose proof E as E';rewrite evaluate_eqn in E';cbn[evaluate_body]in E';rewrite ?fix_clock_evaluate in E'.
destruct(eval s e)as[[[w]| | ]|]eqn:G;try discriminate E'.
destruct(negb(bool_decide(w=n2w 0)))eqn:Z.
- apply negb_true_iff in Z;assert(Nz:w<>n2w 0)by(intro Q;rewrite(proj2(bool_decide_spec _)Q)in Z;discriminate Z).
exfalso;exact(exitsS_sound p1 _ s t X(refT_ok [] e ie s w Ii(rok_nil s)G Nz)E').
- apply negb_false_iff in Z;apply bool_decide_spec in Z;subst w;reflexivity. }
destruct OR as(Om & Rk);destruct Df as(Om' & Rk');split;[exact Om'|].
apply rok_app;[|exact Rk'].
pose proof(grel_sound ie(snd lr)s false e(n2w 0)Ii Rk G0 ltac:(rewrite(proj2(bool_decide_spec _)eq_refl);reflexivity))as Gr.
intros L I;apply filter_In in I as(I & Pk);destruct(Gr L I)as(v & Ev & B);exists v;split;[rewrite(leval_keep s t _ L Pk Kp);exact Ev|exact B].
Qed.
Section ProvR2.
Variable isW:funname->bool.
Variable alts:funname->list(list(nat*N)*list(nat*(N*N))).
Variable inS:funname->bool.
Variable stat:renv.
Variable rets:funname->list(exp 64)->ienv->option(N*N).
Variable prel:funname->list(nat*plin).
Variable prr:funname->list plin.
Variable rrel:funname->list(plin*Z).
Lemma sep_prelokS_sound {F} H env ix ie R(s:state 64 F) args vs jp:H<dimword 64 ->sepH cell H env s ->okIx ix s ->iok ie s ->rok_lin R s ->sepG cell H stat s ->
extra.OPT_MMAP(eval s)args=Some vs ->prelokS stat env ix ie R args jp=true ->sep_prel cell H jp vs.
Proof.
intros Hd O Oi Ii Rk Og Av P p Np;unfold prelokS in P.
destruct(nth_error args(fst jp))as[e|]eqn:Ne;[|discriminate P];destruct(psub ie R args true(snd jp))as[U|]eqn:Ps;[|discriminate P].
destruct(lmax ie U)as[c|]eqn:Mx;[|discriminate P].
destruct(mmap_nth _ _ _ _ e Av Ne)as(v & Nv & Ev);rewrite Np in Nv;injection Nv as <-.
pose proof(sep_ptr2_sound cell isW(fun _ _=>None)(fun _=>[])inS stat (fun _=>[]) H env(ixi ie++ix)s(csub ie e)(Z.to_N c)p Hd O
(okIx_app _ _ s(okIx_ixi ie s Ii)Oi)Og P(csub_eval ie s e _ Ii Ev))as B.
destruct(psub_sound ie R args s vs true _ U Ii Rk Av Ps)as(pv & t & Pv & Et & Bt).
destruct(lmax_sound ie s U c Ii Mx)as(t' & Et' & Bc);rewrite Et in Et';injection Et' as <-.
exists pv;split;[exact Pv|unfold signed_span,apart_span in *;lia].
Qed.
Lemma sep_cokR_req {F} H env lr ix ie(s:state 64 F) f args vs:H<dimword 64 ->sepH cell H env s ->sepR H lr s ->okIx ix s ->iok ie s ->sepG cell H stat s ->
cokR isW alts inS stat prel prr env lr ix ie f args=true ->extra.OPT_MMAP(eval s)args=Some vs ->
(forall jp,In jp(prel f) ->sep_prel cell H jp vs) /\(forall P,In P(prr f) ->prr_holds P vs).
Proof.
intros Hd O(Om & Rk)Oi Ii Og C Av;unfold cokR in C;apply andb_true_iff in C as(C & Cr);apply andb_true_iff in C as(_ & Cp).
rewrite forallb_forall in Cp,Cr;split.
- intros jp I;pose proof(Cp jp I)as P0;apply orb_true_iff in P0 as[P|P].
+ exact(prelok_apart cell H env(fst lr)ie(snd lr)s args vs jp Hd O Om Ii Rk Av P).
+ exact(sep_prelokS_sound H env ix ie(snd lr)s args vs jp Hd O Oi Ii Rk Og Av P).
- intros P I;exact(prrok_sound ie(snd lr)s args vs P Ii Rk Av(Cr P I)).
Qed.
Section ActR.
Context {F:Type}(H:N)(b:prog 64)(e:state 64 F).
Hypothesis C:code e=guest_table.
Hypothesis Hd:H<dimword 64.
Hypothesis HS:scratchStart<=H.
Hypothesis HA:forall y sh args tl(s:state 64 F),lreach b e(DecCall y sh(strlit "alloc")args tl)s ->
exists hp,FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) /\w2n cell+8<=w2n hp<=scratchStart.
Hypothesis HG:forall p(s:state 64 F),lreach b e p s ->sepG cell H stat s.
Hypothesis HR:forall(s:state 64 F) f args body ls rt val u ie lo hi,code s=guest_table ->iok ie s ->rets f args ie=Some(lo,hi) ->entry_call s f args body ls rt ->
evaluate(body,set_locals ls(dec_clock s))=(Some(panSem.Return val),u) ->exists w,val=ValWord w /\lo<=w2n w<=hi.
Hypothesis HRR:forall(s:state 64 F) f args vs body ls rt val u,code s=guest_table ->extra.OPT_MMAP(eval s)args=Some vs ->entry_call s f args body ls rt ->
evaluate(body,set_locals ls(dec_clock s))=(Some(panSem.Return val),u) ->
forall pb,In pb(rrel f) ->exists w pv,val=ValWord w /\pval(fst pb)vs=Some pv /\(pv+snd pb*Z.of_N(w2n w)<=0)%Z.
Lemma sep_chkR_step se env lr ix ie p(s:state 64 F) q u:lreach b e p s ->chkR isW alts inS stat rets prel prr rrel se env lr ix ie p=true ->
sepH cell H env s ->sepR H lr s ->okIx ix s ->iok ie s ->sok se s ->lchild p s q u ->
exists se' env' lr' ix' ie',chkR isW alts inS stat rets prel prr rrel se' env' lr' ix' ie' q=true /\sepH cell H env' u /\sepR H lr' u /\okIx ix' u /\iok ie' u /\sok se' u.
Proof.
intros At A O OR Oi Ii So L;pose proof(lreach_code b e p s C At)as Cs.
destruct L;cbn[chkR]in A;repeat rewrite andb_true_iff in A.
- exists((x,sh)::se),(decI stat x e0 env ie),(decR x e0 env ie lr),(ck(neqv x)ix),(iassignR ie(snd lr)x e0);split;[exact A|split;[|split;[|split;[|split]]]].
+ exact(sep_decI_ok cell isW(fun _ _=>None)(fun _=>[])inS stat (fun _=>[]) H env ie s x e0 val Hd O(HG _ _ At)Ii H0).
+ exact(sep_decR_ok H env ie lr s x e0 val Hd O Ii OR H0).
+ apply(okIx_keep ix _ s _ Oi);intros k K;apply set_var_key;exact(neqv_true x k K).
+ exact(iassignR_ok s x e0 val ie(snd lr)Ii(proj2 OR)H0).
+ exact(sok_cons se s x sh val So(eq_sym H1)).
- exists se,env,lr,ix,ie;split;[tauto|split;[|split;[|split;[|split]]];assumption].
- destruct A as(_ & A);apply orb_true_iff in A as[X|A];[exfalso;exact(exitsS_sound p ie s u X Ii H0)|].
exists se,(ck(fun k=>keeps_local k p)env),(postR ie p lr),(ck(fun k=>keeps_local k p)ix),(postS ie p);split;[exact A|split;[|split;[|split;[|split]]]].
+ apply(sep_keep cell H env _ s u O);intros k K;exact(keeps_local_sound k(p,s)K None u H0(or_introl eq_refl)).
+ exact(sep_postR_ok H ie lr p s u Ii OR H0).
+ apply(okIx_keep ix _ s u Oi);intros k K;exact(keeps_local_sound k(p,s)K None u H0(or_introl eq_refl)).
+ exact(postS_sound ie p s u Ii H0).
+ exact(sok_SP se s u So(run_keeps_shapes(p,s)None u H0(or_introl eq_refl))).
- destruct(gdec ie g)as[[|]|]eqn:Gd.
+ pose proof(gdec_sound ie g s w true Gd Ii H0)as Gs;cbn in Gs.
destruct(negb(bool_decide(w=n2w 0)))eqn:Z.
* exists se,env,(gaddR true ie g lr),ix,(refT [] g ie);split;[exact A|split;[exact O|split;[|split;[exact Oi|split;[|exact So]]]]].
-- exact(sep_gaddR_ok H ie lr s true g w Ii OR H0(eq_sym Z)).
-- exact(refT_ok [] g ie s w Ii(rok_nil s)H0 Gs).
* exfalso;apply negb_false_iff in Z;apply bool_decide_spec in Z;exact(Gs Z).
+ pose proof(gdec_sound ie g s w false Gd Ii H0)as Gs;cbn in Gs.
destruct(negb(bool_decide(w=n2w 0)))eqn:Z.
* exfalso;apply negb_true_iff in Z;rewrite(proj2(bool_decide_spec _)Gs)in Z;discriminate Z.
* exists se,env,(gaddR false ie g lr),ix,(refFS g ie);split;[exact A|split;[exact O|split;[|split;[exact Oi|split;[|exact So]]]]].
-- exact(sep_gaddR_ok H ie lr s false g w Ii OR H0(eq_sym Z)).
-- subst w;exact(refFS_ok g ie s Ii H0).
+ apply andb_true_iff in A.
destruct(negb(bool_decide(w=n2w 0)))eqn:Z.
* exists se,env,(gaddR true ie g lr),ix,(refT [] g ie);split;[tauto|split;[exact O|split;[|split;[exact Oi|split;[|exact So]]]]].
-- exact(sep_gaddR_ok H ie lr s true g w Ii OR H0(eq_sym Z)).
-- apply negb_true_iff in Z;exact(refT_ok [] g ie s w Ii(rok_nil s)H0(fun Q=>ltac:(rewrite(proj2(bool_decide_spec _)Q)in Z;discriminate Z))).
* exists se,env,(gaddR false ie g lr),ix,(refFS g ie);split;[tauto|split;[exact O|split;[|split;[exact Oi|split;[|exact So]]]]].
-- exact(sep_gaddR_ok H ie lr s false g w Ii OR H0(eq_sym Z)).
-- apply negb_false_iff in Z;apply bool_decide_spec in Z;subst w;exact(refFS_ok g ie s Ii H0).
- destruct(ifix(fun J0=>post [] p(refT [] g J0))8 ie)as[J|]eqn:Fx;[|discriminate A].
destruct(ifix_spec(F:=F)_ _ _ _ Fx)as(Cl & Mono).
assert(Pw:true=negb(bool_decide(w=n2w 0))) by(destruct(bool_decide(w=n2w 0))eqn:Q;[apply bool_decide_spec in Q;contradiction|reflexivity]).
exists se,(ck(fun k=>keeps_local k p)env),(gaddR true J g(ckR(fun k=>keeps_local k p)lr)),(ixadd g(ck(fun k=>keeps_local k p)ix)),(refT [] g J);split;[exact A|split;[|split;[|split;[|split]]]].
+ apply(sep_keep cell H env _ s _ O);intros k K;reflexivity.
+ exact(sepR_same H _ s(dec_clock s)eq_refl(sep_gaddR_ok H J _ s true g w(Mono s Ii)(sepR_keep H lr _ s s OR(fun k _=>eq_refl))H0 Pw)).
+ exact(ixadd_ok g _ s w(okIx_keep ix _ s s Oi(fun k _=>eq_refl))H0 H1:okIx _(dec_clock s)).
+ exact(refT_ok [] g J s w(Mono s Ii)(rok_nil s)H0 H1:iok _(dec_clock s)).
+ intros x sh G;exact(So x sh G).
- destruct(ifix(fun J0=>post [] p(refT [] g J0))8 ie)as[J|]eqn:Fx;[|discriminate A].
destruct(ifix_spec(F:=F)_ _ _ _ Fx)as(Cl & Mono).
lazymatch goal with Hr:r=None \/r=Some Continue,Ev:evaluate(p,dec_clock s)=(r,u),G:eval s g=Some(ValWord w),Nz:w<>n2w 0 |- _=>
assert(NE:normal_end r)by(destruct Hr as[-> | ->];[left|right;right];reflexivity);
exists se,(ck(fun k=>keeps_local k p)env),(ckR(fun k=>keeps_local k p)lr),(ck(fun k=>keeps_local k p)ix),J;
split;[cbn[chkR];rewrite(ifix_closed _ 7 J Cl),!ck_idem,ckR_idem;exact A|split;[|split;[|split;[|split]]]];
[apply(sep_keep cell H env _ s u O);intros k K;exact(keeps_local_sound k(p,dec_clock s)K r u Ev NE)
|apply(sepR_keep H lr _ s u OR);intros k K;exact(keeps_local_sound k(p,dec_clock s)K r u Ev NE)
|apply(okIx_keep ix _ s u Oi);intros k K;exact(keeps_local_sound k(p,dec_clock s)K r u Ev NE)
|refine(iok_sub _ _ u Cl(post_sound [](p,dec_clock s)(refT [] g J)r u eq_refl _(rok_nil _)Ev NE));exact(refT_ok [] g J s w(Mono s Ii)(rok_nil s)G Nz:iok _(dec_clock s))
|exact(sok_SP se(dec_clock s)u So(run_keeps_shapes(p,dec_clock s)r u Ev NE))] end.
- destruct A as(_ & A);exists(srem key se),(ck(neqv key)env),(ckR(neqv key)lr),(ck(neqv key)ix),(ikill key ie);split;[exact A|split;[|split;[|split;[|split]]]].
+ apply(sep_keep cell H env _ s _ O);intros k K;rewrite set_var_key by exact(neqv_true key k K);reflexivity.
+ apply(sepR_keep H lr _ s _ OR);intros k K;rewrite set_var_key by exact(neqv_true key k K);reflexivity.
+ apply(okIx_keep ix _ s _ Oi);intros k K;rewrite set_var_key by exact(neqv_true key k K);reflexivity.
+ apply(iok_kill key ie s _ Ii);intros k Nk;rewrite set_var_key by(intro Q;exact(Nk(eq_sym Q)));reflexivity.
+ apply(sok_rem se s _ key So);intros x N;rewrite set_var_key by(intro Q;exact(N(eq_sym Q)));reflexivity.
- destruct A as(_ & A);exists((key,sh)::se),(cbdcA key f args env ie),(cbdcR rrel key f args env ie lr),(ck(neqv key)ix),(match rets f args ie with Some bd=>iset ie key bd |None=>ikill key ie end);split;[exact A|split;[|split;[|split;[|split]]]].
+ assert(Keep:sepH cell H(ck(neqv key)env)(set_var key val(set_locals(locals s)u))).
{ apply(sep_keep cell H env _ s _ O);intros k K;rewrite set_var_key by exact(neqv_true key k K);reflexivity. }
destruct(bool_decide(f=strlit "alloc"))eqn:Fa;[|unfold cbdcA;rewrite Fa;exact Keep].
apply bool_decide_spec in Fa;subst f;unfold cbdcA;rewrite(proj2(bool_decide_spec _)eq_refl).
destruct args as[|a0[|a1 rest]];try exact Keep;destruct(aconst ie a0)as[w|]eqn:Cw;[|exact Keep].
assert(Ar':extra.OPT_MMAP(eval s)[a0]=Some[ValWord w]).
{ lazymatch goal with En:entry_call s _ _ _ _ _ |- _=>destruct En as(vs0 & Av0 & _) end.
cbn[extra.OPT_MMAP]in Av0|-*;destruct(eval s a0)as[v0|]eqn:Ev0;[|discriminate Av0].
rewrite(aconst_eval ie s a0 w v0 Ii Cw Ev0);reflexivity. }
lazymatch goal with En:entry_call s _ _ body ls rt,Ev:evaluate(body,_)=(Some(panSem.Return val),u)|- _=>
destruct(alloc_apart cell s u _ body ls rt w val Cs En Ar'(HA key sh _ q s At)Ev)as(pp & -> & Bd) end.
intros x0 c0 p0[Eq|I];[|exact(Keep x0 c0 p0 I)].
injection Eq as <- <-;rewrite setv_here;intro Q;injection Q as <-;unfold apart_span in *;lia.
+ assert(Kk:forall k,k<>key ->FLOOKUP(locals(set_var key val(set_locals(locals s)u)))k=FLOOKUP(locals s)k)
by(intros k Nk;rewrite set_var_key by(intro Q;exact(Nk(eq_sym Q)));reflexivity).
destruct(sepR_keep H lr(neqv key)s _ OR(fun k K=>Kk k(fun Q=>neqv_true key k K(eq_sym Q))))as(Om' & Rk').
destruct OR as(Om & Rk).
lazymatch goal with En:entry_call s _ _ body ls rt,Ev:evaluate(body,_)=(Some(panSem.Return val),u)|- _=>
pose proof En as En0;destruct En0 as(vs & Av & _);pose proof(HRR s f args vs body ls rt val u Cs Av En Ev)as Hr end.
unfold cbdcR;cbn[fst snd];split.
* apply sepRm_app;[|exact Om'].
destruct(bool_decide(f=strlit "alloc"))eqn:Fa;[|intros ? ? ? []].
apply bool_decide_spec in Fa;subst f.
destruct args as[|a0[|a1 rest]];try(intros ? ? ? []).
destruct(lb ie(snd lr)a0)as[[La Ua]|]eqn:Lb;[|intros ? ? ? []];destruct(memv key La)eqn:M;[intros ? ? ? []|].
cbn in Av;destruct(eval s a0)as[v0|]eqn:Ev0;[|discriminate Av];injection Av as <-.
destruct(lb_sound ie(snd lr)s Ii Rk a0 _ _ Lb Ev0)as(nv & -> & l0 & h0 & El & _ & Bl);cbn[fst]in El.
lazymatch goal with En:entry_call s _ _ body ls rt,Ev:evaluate(body,_)=(Some(panSem.Return _),u)|- _=>
destruct(alloc_apart cell s u _ body ls rt nv val Cs En ltac:(cbn;rewrite Ev0;reflexivity)(HA key sh _ q s At)Ev)as(pp & -> & Bd) end.
intros x L px[Eq|[]];injection Eq as <- <-;rewrite setv_here;intro Q;injection Q as <-.
exists l0;split;[rewrite(leval_agree s _ La(fun k I=>Kk k(fun Q=>memv_false key La k M I(eq_sym Q))));exact El|unfold signed_span,apart_span in *;lia].
* apply rok_app;[|exact Rk'].
refine(rrel_sound ie(snd lr)s args vs key(rrel f)_ Ii Rk Av _ Kk).
intros pb I;destruct(Hr pb I)as(w & pv & -> & Pv & B);exists w,pv;split;[apply setv_here|split;assumption].
+ apply(okIx_keep ix _ s _ Oi);intros k K;rewrite set_var_key by exact(neqv_true key k K);reflexivity.
+ destruct(rets f args ie)as[[lo hi]|]eqn:Rt.
* lazymatch goal with En:entry_call s _ _ body ls rt,Ev:evaluate(body,_)=(Some(panSem.Return val),u)|- _=>
destruct(HR s f args body ls rt val u ie lo hi Cs Ii Rt En Ev)as(w & -> & Bw) end.
assert(Ii':iok ie(set_locals(locals s)u)) by(intros y lo' hi' I;exact(Ii y lo' hi' I)).
exact(iok_set key(lo,hi)ie _ w Ii' Bw).
* apply(iok_kill key ie s _ Ii);intros k Nk;rewrite set_var_key by(intro Q;exact(Nk(eq_sym Q)));reflexivity.
+ assert(So':sok se(set_locals(locals s)u))by(intros x sh' G;exact(So x sh' G)).
lazymatch goal with Hs:shape_of val=sh |- _=>exact(sok_cons se _ key sh val So' Hs) end.
Qed.
Theorem sep_chkR_sound se env lr ix ie q(u:state 64 F):chkR isW alts inS stat rets prel prr rrel se env lr ix ie b=true ->sepH cell H env e ->sepR H lr e ->okIx ix e ->iok ie e ->sok se e ->lreach b e q u ->
exists se' env' lr' ix' ie',chkR isW alts inS stat rets prel prr rrel se' env' lr' ix' ie' q=true /\sepH cell H env' u /\sepR H lr' u /\okIx ix' u /\iok ie' u /\sok se' u.
Proof.
intros A O OR Oi Ii So R;induction R as[|p s q u R IH L];[exists se,env,lr,ix,ie;exact(conj A(conj O(conj OR(conj Oi(conj Ii So)))))|].
destruct IH as(se' & env' & lr' & ix' & ie' & A' & O' & OR' & Oi' & Ii' & S');exact(sep_chkR_step se' env' lr' ix' ie' p s q u R A' O' OR' Oi' Ii' S' L).
Qed.
End ActR.
Lemma sep_storeR_site {F} H se env lr ix ie de dv(s:state 64 F) dst v:H<dimword 64 ->chkR isW alts inS stat rets prel prr rrel se env lr ix ie(panLang.Store de dv)=true ->ev_offset de=None ->
sepH cell H env s ->sepR H lr s ->okIx ix s ->iok ie s ->sepG cell H stat s ->sok se s ->eval s de=Some(ValWord dst) ->eval s dv=Some v ->apart_span cell H dst (8*LENGTH(flatten v)).
Proof.
intros Hd A K O(Om & Rk)Oi Ii Og So D V;cbn[chkR]in A;rewrite K in A;destruct(vsize se dv)as[n|]eqn:Vs;[|discriminate A].
rewrite(vsize_sound se s dv v n So V Vs);apply orb_true_iff in A as[A|A].
- unfold pokA in A;apply orb_true_iff in A as[A|A];
[exact(sep_ptr2_sound cell isW(fun _ _=>None)(fun _=>[])inS stat (fun _=>[]) H env _ s de(8*n)dst Hd O(okIx_app _ _ s(okIx_ixi ie s Ii)Oi)Og A D)|exact(sep_iptr_sound cell isW (fun _ _=>None) alts inS stat [] H env ie s de(8*n)dst Hd O Og Ii(rok_nil s)A D)].
- pose proof(pokR_apart cell env(fst lr)ie(snd lr)H s de _ dst Hd O Om Ii Rk A ltac:(lia) D);unfold signed_span,apart_span in *;lia.
Qed.
Lemma sep_byteR_site {F} H se env lr ix ie de dv(s:state 64 F) dst:H<dimword 64 ->chkR isW alts inS stat rets prel prr rrel se env lr ix ie(StoreByte de dv)=true ->
sepH cell H env s ->sepR H lr s ->okIx ix s ->iok ie s ->sepG cell H stat s ->eval s de=Some(ValWord dst) ->apart_span cell H dst 1.
Proof.
intros Hd A O(Om & Rk)Oi Ii Og D;cbn[chkR]in A;apply orb_true_iff in A as[A|A].
- unfold pokA in A;apply orb_true_iff in A as[A|A];
[exact(sep_ptr2_sound cell isW(fun _ _=>None)(fun _=>[])inS stat (fun _=>[]) H env _ s de 1 dst Hd O(okIx_app _ _ s(okIx_ixi ie s Ii)Oi)Og A D)|exact(sep_iptr_sound cell isW (fun _ _=>None) alts inS stat [] H env ie s de 1 dst Hd O Og Ii(rok_nil s)A D)].
- pose proof(pokR_apart cell env(fst lr)ie(snd lr)H s de 1 dst Hd O Om Ii Rk A ltac:(lia) D);unfold signed_span,apart_span in *;lia.
Qed.
Lemma entry_sepR {F} H(s:state 64 F) f args vs bd ls rt al:In al(alts f) ->H<dimword 64 ->code s=guest_table ->entry_call s f args bd ls rt ->
extra.OPT_MMAP(eval s)args=Some vs ->fcheckR isW alts inS stat rets prel prr rrel f=true ->
(forall j r x a,In(j,r)(fst al) ->nth_error args j=Some x ->eval s x=Some(ValWord a) ->apart_span cell H a r) ->
(forall j lo hi x,In(j,(lo,hi))(snd al) ->nth_error args j=Some x ->exists w,eval s x=Some(ValWord w) /\lo<=w2n w<=hi) ->
(forall jp,In jp(prel f) ->sep_prel cell H jp vs) ->(forall P,In P(prr f) ->prr_holds P vs) ->
chkR isW alts inS stat rets prel prr rrel(params f)(env0(fun _=>fst al)f)(lr0 prel prr f)[] (ie0A al f)bd=true /\sepH cell H(env0(fun _=>fst al)f)(set_locals ls(dec_clock s)) /\sok(params f)(set_locals ls(dec_clock s)) /\iok(ie0A al f)(set_locals ls(dec_clock s)) /\sepR H(lr0 prel prr f)(set_locals ls(dec_clock s)).
Proof.
intros Ial Hd C En Av Fc Sp Ip Pr Pq.
assert(LR:sepR H(lr0 prel prr f)(set_locals ls(dec_clock s))).
{ unfold fcheckR in Fc;destruct En as(vs' & Av' & L & _);rewrite Av in Av';injection Av' as <-;unfold lookup_code in L;rewrite C in L.
destruct(FLOOKUP guest_table f)as[[ps[bd0 rt0]]|]eqn:D;[|discriminate L].
destruct(ALL_DISTINCT _ && _)%bool eqn:Acc in L;[injection L as <- <- <-|discriminate L].
apply andb_true_iff in Acc as(Dist & Rel);apply bool_decide_spec in Rel;apply ALL_DISTINCT_NoDup_list in Dist.
assert(Ln:length(MAP fst ps)=length vs)by(rewrite length_map;exact(rel_len _ _ Rel)).
set(x0:=set_locals(FEMPTY |++ ZIP(MAP fst ps,vs))(dec_clock s)).
assert(PN:forall i,(i<length ps)%nat ->FLOOKUP(locals x0)(pname f i)=nth_error vs i).
{ intros i Li;unfold x0,pname,params;cbn[locals set_locals];rewrite D;destruct(nth_error ps i)as[[x sh]|]eqn:Ni;[|apply nth_error_None in Ni;lia].
apply zip_nth;[exact Dist|exact Ln|rewrite nth_error_map,Ni;reflexivity]. }
assert(PNx:forall P:plin,forallb(fun t=>Nat.ltb(fst t)(length ps))(snd P)=true ->forall i,In i(map fst(snd P)) ->FLOOKUP(locals x0)(pname f i)=nth_error vs i).
{ intros P Fb i I;apply in_map_iff in I as([i' a] & <- & I);rewrite forallb_forall in Fb;pose proof(Fb _ I)as Li;apply Nat.ltb_lt in Li;exact(PN i' Li). }
apply andb_true_iff in Fc as(Fc & _);apply andb_true_iff in Fc as(Fp & Fq).
rewrite forallb_forall in Fp,Fq;split.
- intros x L px I Lx;unfold lr0 in I;cbn[fst]in I;apply in_map_iff in I as([j P] & Eq & I);injection Eq as <- <-;cbn[fst snd]in Lx|-*.
pose proof(Fp _ I)as Fj;cbn[fst snd]in Fj;apply andb_true_iff in Fj as(Lj & Ft);apply Nat.ltb_lt in Lj.
change(FLOOKUP(locals x0)(pname f j)=Some(ValWord px))in Lx;rewrite(PN j Lj)in Lx;destruct(Pr _ I px Lx)as(pv & Pv & B).
exists pv;split;[|exact B];change(leval x0(ptrans f P)=Some pv);rewrite(leval_ptrans x0 f P vs(PNx P Ft));exact Pv.
- intros L I;unfold lr0 in I;cbn[snd]in I;apply in_map_iff in I as(P & <- & I).
destruct(Pq _ I)as(pv & Pv & B);exists pv;split;[|exact B];change(leval x0(ptrans f P)=Some pv);rewrite(leval_ptrans x0 f P vs(PNx P(Fq _ I)));exact Pv. }
destruct En as(vs' & Av' & L & _);rewrite Av in Av';injection Av' as <-;unfold lookup_code in L;rewrite C in L.
unfold fcheckR,ie0A,env0,pname,params in Fc,Sp,Ip|-*;destruct(FLOOKUP guest_table f)as[[ps[bd0 rt0]]|]eqn:D;[|discriminate L].
apply andb_true_iff in Fc as(_ & Fa).
rewrite forallb_forall in Fa;specialize(Fa al Ial).
destruct(ALL_DISTINCT _ && _)%bool eqn:Acc in L;[injection L as <- <- <-|discriminate L].
apply andb_true_iff in Acc as(Dist & Rel);apply bool_decide_spec in Rel;apply ALL_DISTINCT_NoDup_list in Dist.
apply andb_true_iff in Fa as(Idx & Ck);apply andb_true_iff in Idx as(Idx & Idx2);split;[exact Ck|].
assert(Ln:length(MAP fst ps)=length vs)by(rewrite length_map;exact(rel_len _ _ Rel)).
assert(Look:forall j x sh,nth_error ps j=Some(x,sh) ->FLOOKUP(FEMPTY |++ ZIP(MAP fst ps,vs))x=nth_error vs j).
{ intros j x sh Nj;apply zip_nth;[exact Dist|exact Ln|rewrite nth_error_map,Nj;reflexivity]. }
split;[|split;[|split;[|exact LR]]].
- intros x c p I Lk;apply in_map_iff in I as([j r] & Eq & I);injection Eq as <- <-;cbn[fst snd].
rewrite forallb_forall in Idx;pose proof(Idx(j,r)I)as Lj;apply Nat.ltb_lt in Lj;cbn[fst]in Lj.
destruct(nth_error ps j)as[[x sh]|]eqn:Nj;[|apply nth_error_None in Nj;lia].
change(FLOOKUP(FEMPTY |++ ZIP(MAP fst ps,vs))x=Some(ValWord p))in Lk;rewrite(Look j x sh Nj)in Lk.
destruct(mmap_nth_rev _ _ _ j _ Av Lk)as(xe & Nx & Ex);exact(Sp j r xe p I Nx Ex).
- intros x sh G;destruct(sget_nth ps x sh G)as(j & Nj).
destruct(nth_error vs j)as[v|]eqn:Nv.
+ exists v;split;[change(FLOOKUP(FEMPTY |++ ZIP(MAP fst ps,vs))x=Some v);rewrite(Look j x sh Nj);exact Nv|exact(eq_sym(rel_nth _ _ j _ _ Rel Nj Nv))].
+ apply nth_error_None in Nv;assert(Lp:(j<length ps)%nat)by(apply nth_error_Some;rewrite Nj;discriminate);
pose proof(rel_len _ _ Rel);lia.
- intros x lo hi I;apply in_map_iff in I as([j[lo' hi']] & Eq & I);cbn in Eq;injection Eq as <- <- <-.
rewrite forallb_forall in Idx2;pose proof(Idx2(j,(lo',hi'))I)as Lj;apply Nat.ltb_lt in Lj;cbn[fst]in Lj.
destruct(nth_error ps j)as[[x sh]|]eqn:Nj;[|apply nth_error_None in Nj;lia].
pose proof(rel_len _ _ Rel)as RL.
destruct(nth_error vs j)as[v|]eqn:Nv;[|apply nth_error_None in Nv;lia].
destruct(mmap_nth_rev _ _ _ j _ Av Nv)as(xe & Nx & Ex).
destruct(Ip j lo' hi' xe I Nx)as(w & Ew & Bw);rewrite Ex in Ew;injection Ew as ->.
exists w;split;[change(FLOOKUP(FEMPTY |++ ZIP(MAP fst ps,vs))x=Some(ValWord w));rewrite(Look j x sh Nj);exact Nv|exact Bw].
Qed.
End ProvR2.
Section GlobalR.
Variable isW:funname->bool.
Variable alts:funname->list(list(nat*N)*list(nat*(N*N))).
Variable inS:funname->bool.
Variable stat:renv.
Variable rets:funname->list(exp 64)->ienv->option(N*N).
Variable prel:funname->list(nat*plin).
Variable prr:funname->list plin.
Variable rrel:funname->list(plin*Z).
Context {F:Type}(H:N)(rb:prog 64)(start:state 64 F)(se0:senv)(en0:renv)(lrs:lrE).
Hypothesis C:code start=guest_table.
Hypothesis Hd:H<dimword 64.
Hypothesis HS:scratchStart<=H.
Hypothesis HAall:forall y sh args tl(s:state 64 F),reached rb start(DecCall y sh(strlit "alloc")args tl)s ->
exists hp,FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) /\w2n cell+8<=w2n hp<=scratchStart.
Hypothesis Root:chkR isW alts inS stat rets prel prr rrel se0 en0 lrs [] [] rb=true.
Hypothesis HGall:forall q(u:state 64 F),reached rb start q u ->sepG cell H stat u.
Hypothesis Ro:sepH cell H en0 start.
Hypothesis Rl:sepR H lrs start.
Hypothesis Rs:sok se0 start.
Hypothesis Fall:forall f,inS f=true ->fcheckR isW alts inS stat rets prel prr rrel f=true.
Hypothesis HRall:forall(s:state 64 F) f args body ls rt val u ie lo hi,code s=guest_table ->iok ie s ->rets f args ie=Some(lo,hi) ->entry_call s f args body ls rt ->
evaluate(body,set_locals ls(dec_clock s))=(Some(panSem.Return val),u) ->exists w,val=ValWord w /\lo<=w2n w<=hi.
Hypothesis HRRall:forall(s:state 64 F) f args vs body ls rt val u,code s=guest_table ->extra.OPT_MMAP(eval s)args=Some vs ->entry_call s f args body ls rt ->
evaluate(body,set_locals ls(dec_clock s))=(Some(panSem.Return val),u) ->
forall pb,In pb(rrel f) ->exists w pv,val=ValWord w /\pval(fst pb)vs=Some pv /\(pv+snd pb*Z.of_N(w2n w)<=0)%Z.
Theorem sep_actR_sound b0 e0 q(u:state 64 F):act isW rb start b0 e0 q u ->
exists se env lr ix ie,chkR isW alts inS stat rets prel prr rrel se env lr ix ie q=true /\sepH cell H env u /\sepR H lr u /\okIx ix u /\iok ie u /\sok se u.
Proof.
induction 1 as[q u R|b0 e0 p s f args bd ls rt q u A IH Here Wf En R].
- refine(sep_chkR_sound isW alts inS stat rets prel prr rrel H rb start C Hd HS _ _ HRall HRRall se0 en0 lrs [] [] q u Root Ro Rl(okIx_nil _)(iok_nil _)Rs R).
+ intros y sh args tl s Ry;exact(HAall y sh args tl s(reached_lreach rb start rb start _ _(reached_root _ _)Ry)).
+ intros p s Ry;exact(HGall p s(reached_lreach rb start rb start _ _(reached_root _ _)Ry)).
- destruct IH as(se & env & lr & ix & ie & Ap & Op & ORp & Oip & Iip & Sp).
pose proof(cokR_of isW alts inS stat rets prel prr rrel se env lr ix ie p f args Ap Here)as Cok.
pose proof En as En0;destruct En0 as(vs & Av & _).
pose proof(HGall p s(act_reached isW rb start _ _ _ _ A))as Og.
destruct(sep_cokR_req isW alts inS stat rets prel prr H env lr ix ie s f args vs Hd Op ORp Oip Iip Og Cok Av)as(Pr & Pq).
unfold cokR in Cok;rewrite Wf in Cok;apply andb_true_iff in Cok as(Cok & _);apply andb_true_iff in Cok as(Cok & _).
apply andb_true_iff in Cok as(Si & Ex);apply existsb_exists in Ex as(al & Ial & Alok);unfold altokR in Alok;apply andb_true_iff in Alok as(Rooms & Ci).
assert(Oix:okIx(ixi ie++ix)s) by exact(okIx_app _ _ s(okIx_ixi ie s Iip)Oip).
assert(Bds:forall j r x a,In(j,r)(fst al) ->nth_error args j=Some x ->eval s x=Some(ValWord a) ->apart_span cell H a r).
{ intros j r x a I N E;rewrite forallb_forall in Rooms;pose proof(Rooms(j,r)I)as P;cbn[fst snd]in P;rewrite N in P.
exact(sep_ptr2_sound cell isW(fun _ _=>None)(fun _=>[])inS stat (fun _=>[]) H env _ s _ r a Hd Op Oix Og P(csub_eval ie s x _ Iip E)). }
assert(Iarg:forall j lo hi x,In(j,(lo,hi))(snd al) ->nth_error args j=Some x ->exists w,eval s x=Some(ValWord w) /\lo<=w2n w<=hi).
{ intros j lo hi x I N;rewrite forallb_forall in Ci;pose proof(Ci _ I)as P;unfold iargR in P;cbn[fst snd]in P;rewrite N in P.
destruct(lbi ie(snd lr)x)as[[l h]|]eqn:Ae;[|discriminate P];apply andb_true_iff in P as(P1 & P2);apply N.leb_le in P1,P2.
destruct(mmap_nth _ _ _ j x Av N)as(v & _ & Ev).
destruct(lbi_sound ie(snd lr)s x l h v Iip(proj2 ORp)Ae Ev)as(w & -> & Bw);exists w;split;[exact Ev|lia]. }
pose proof(path_code _ _ C _ _(act_reached isW rb start _ _ _ _ A))as Cs.
destruct(entry_sepR isW alts inS stat rets prel prr rrel H s f args vs bd ls rt al Ial Hd Cs En Av(Fall f Si)Bds Iarg Pr Pq)as(Ab & Ob & Sb & Ib & Rb).
refine(sep_chkR_sound isW alts inS stat rets prel prr rrel H bd(set_locals ls(dec_clock s))(Cs:code(set_locals ls(dec_clock s))=guest_table)Hd HS _ _ HRall HRRall _ _ _ [] _ q u Ab Ob Rb(okIx_nil _)Ib Sb R).
+ intros y sh args0 tl s0 Ry;exact(HAall y sh args0 tl s0(act_reached _ _ _ _ _ _ _(act1 isW rb start _ _ _ _ _ _ _ _ _ _ _ A Here Wf En Ry))).
+ intros p0 s0 Ry;exact(HGall p0 s0(act_reached _ _ _ _ _ _ _(act1 isW rb start _ _ _ _ _ _ _ _ _ _ _ A Here Wf En Ry))).
Qed.
Theorem sep_actR_store b0 e0 de dv(s:state 64 F) dst v:act isW rb start b0 e0(panLang.Store de dv)s ->ev_offset de=None ->
eval s de=Some(ValWord dst) ->eval s dv=Some v ->apart_span cell H dst (8*LENGTH(flatten v)).
Proof.
intros A K D V;destruct(sep_actR_sound _ _ _ _ A)as(se & env & lr & ix & ie & Ap & Op & ORp & Oip & Iip & Sp).
exact(sep_storeR_site isW alts inS stat rets prel prr rrel H se env lr ix ie de dv s dst v Hd Ap K Op ORp Oip Iip(HGall _ _(act_reached isW rb start _ _ _ _ A))Sp D V).
Qed.
Theorem sep_actR_byte b0 e0 de dv(s:state 64 F) dst:act isW rb start b0 e0(StoreByte de dv)s ->eval s de=Some(ValWord dst) ->apart_span cell H dst 1.
Proof.
intros A D;destruct(sep_actR_sound _ _ _ _ A)as(se & env & lr & ix & ie & Ap & Op & ORp & Oip & Iip & Sp).
exact(sep_byteR_site isW alts inS stat rets prel prr rrel H se env lr ix ie de dv s dst Hd Ap Op ORp Oip Iip(HGall _ _(act_reached isW rb start _ _ _ _ A))D).
Qed.
(* Summarized calls: the argument-relative rooms prel and relations prr hold for the evaluated arguments. *)
Theorem sep_actR_wcall b0 e0 q(s:state 64 F) f args vs:act isW rb start b0 e0 q s ->calls_here q f args ->extra.OPT_MMAP(eval s)args=Some vs ->
(forall jp,In jp(prel f) ->sep_prel cell H jp vs) /\(forall P,In P(prr f) ->prr_holds P vs).
Proof.
intros A Here Av;destruct(sep_actR_sound _ _ _ _ A)as(se & env & lr & ix & ie & Ap & Op & ORp & Oip & Iip & Sp).
exact(sep_cokR_req isW alts inS stat rets prel prr H env lr ix ie s f args vs Hd Op ORp Oip Iip(HGall _ _(act_reached isW rb start _ _ _ _ A))(cokR_of isW alts inS stat rets prel prr rrel se env lr ix ie q f args Ap Here)Av).
Qed.
End GlobalR.
End SeparatedR.
End Qz1cab.

Module Qz1cac.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz3 Qz5 Qz1 Qz2c8 Qz2b5 Qz17b Qz2c Qz899 Qz8b0 Qz378 Qz101d Qzde Qz4a Qzd4 Qz8b1 Qz8b5 Qz1bd Qz1da Qz1a9 Qz1b3 Qz81 Qz54.
Open Scope N_scope.
Import Parameters.
Import Qzd65 Qzd66 Qzddd Qz18 ProtectedGlobal Qz159 Qze3.
Import Qzdde Qz3c8.
Import Qze66 Qz4c0 Qz4b7 Qzd4 Qz4a.
Import Qze67 Qze6a Qze68 Qz479 Qz31e Qze50 Qzdf7 Qz2ac Qze1.
Import Qze6b Qz2ee Qz2c2 Qz1a9 Qze65 Qz10 Qzc Qz477.
Import Qze72 Qze6f.
Import Qzfc7 Qz4c4 Qz4c6 Qze73 Qz8b6 Qz2c8 Qz2b5 Qze71 Qze6c Qzf24 Qz60f Qzfd3 RunInvCont Qzfcc Qzfaf Qzf98 Qzfa1.
Import SiteEm Qzfd4 Qzfd1 Qz459 Qz458 Qz45c Qze82 Qz318 Qze78 Qzfd6 PlacedSites Qze8f HandlerFam3 Qze8e Qzfd7 Qzfc8 CoreSites2 Qzfa3 Qzfc3 Qze7a Qze7e Qze7d Qz1a8 Qzfc9 Qzfca Qze89 Qz473 Qz4f Qz63 Qz67 Qz2ef Qz4f9 Qz1010 Qzfb5 Qzfb4 Qzea Qzfab Qz8c Qz18e Qz190 Qz120 Qz4f5 Qzfbd Qzfbe Qzfbb Qzfbc Qz173 Qz55 Qzf9f Qzdd Qzdb Qzf9e Qzfa9 Qz149 Qz3d2 Qze77 Qz68 Qz1011 Qz1018 Qz1019 Qz101a Qz101c Qz418 Qz416 Qz414 Qz7 Qz378 Qz101d Qzfbf Qz1017 Qz17d Qz9d Qz100e Qz100f Qzfd5 Qzfcf CoreSites3 Qz4d Qz1c6 Qz100d Qz17b Qz101e Qz17a Qz97d Qz101f Qz1020 Qz1021 Qzc14 Qze79 Qz1022 Qz1024 Qz1211 Qz17c Qz11f1 Qz120d Qz1212.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import Qz122d Qz122e Qz1216 Qz1220 Qz1221 Qz1222 LinDom LinRel Qz1225 Qz389 Qzc8d Qz122f.
Local Opaque guest_table guestAst evaluate dispatcher.
Import Qz1230 Qz1caa Qz1c88 Qz1cab.
Definition modexp_static:renv:=[(strlit "pre_hdr_buf",96)].
Example modexp_check:chkR isWR ralts(fun g=>memb g rS)modexp_static retsR prelR prrR rrelR [] [] ([],[]) [] [] (bodyof mR)=true /\
forallb(fcheckR isWR ralts(fun g=>memb g rS)modexp_static retsR prelR prrR rrelR)rS=true /\root_keeps(bodyof mR)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma modexp_fall f:memb f rS=true ->fcheckR isWR ralts(fun g=>memb g rS)modexp_static retsR prelR prrR rrelR f=true.
Proof. intro M;pose proof(proj1(proj2 modexp_check))as A;rewrite forallb_forall in A;exact(A f(memb_in f _ M)). Qed.
Section Apart7.
Variable cell:word 64.
Context {F:Type}(H:N)(start:state 64 F).
Hypothesis C:code start=guest_table.
Hypothesis Hd:H<dimword 64.
Hypothesis HS:scratchStart<=H.
Hypothesis HAall:forall y sh args tl(s:state 64 F),reached(bodyof mR)start(DecCall y sh(strlit "alloc")args tl)s ->
exists hp,FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) /\w2n cell+8<=w2n hp<=scratchStart.
Hypothesis Start:sepG cell H modexp_static start.
Lemma modexp_globals q(u:state 64 F):reached(bodyof mR)start q u ->sepG cell H modexp_static u.
Proof.
intros R g n p I L;assert(J:In(g,n)statT)by(destruct I as[<-|[]];right;right;left;reflexivity).
pose proof(proj2(proj2 modexp_check))as K;unfold root_keeps in K;rewrite forallb_forall in K.
rewrite(proj2(reached_keeps_key _ _ (stat_closed_g _ _ J) _ _ _ _ C (K _ J) R))in L.
exact(Start g n p I L).
Qed.
Lemma modexp_locals:sepH cell H [] start.
Proof. intros x c p []. Qed.
Theorem apart7_wcall b0 e0 q(s:state 64 F) f args vs:act isWR(bodyof mR)start b0 e0 q s ->calls_here q f args ->extra.OPT_MMAP(eval s)args=Some vs ->
(forall jp,In jp(prelR f) ->sep_prel cell H jp vs) /\(forall P,In P(prrR f) ->prr_holds P vs).
Proof.
exact(sep_actR_wcall cell isWR ralts _ modexp_static retsR prelR prrR rrelR H(bodyof mR)start [] [] ([],[])C Hd HS HAall(proj1 modexp_check)modexp_globals modexp_locals(sepR_nil cell H start)(sok7 start)
modexp_fall(retsR_sound(F:=F))(rrelR_sound(F:=F))b0 e0 q s f args vs).
Qed.
Ltac pvs Q:=cbv beta iota delta[pval fst snd]in Q;repeat(erewrite pvt_cons in Q by reflexivity);rewrite pvt_nil in Q;cbv beta iota delta[option_map fst snd]in Q;apply(f_equal(fun o=>match o with Some z=>z |None=>0%Z end))in Q;cbv beta iota in Q;rewrite<-Q in *.
(* The summarized bn_divmnu(q,r,u,m,v,n,un,vn) contract at every reached call under pre_modexp. *)
Theorem apart7_divmnu b0 e0 q(s:state 64 F) args vq vr vu vm vv vn vun vvn:act isWR(bodyof mR)start b0 e0 q s ->calls_here q(strlit "bn_divmnu")args ->
extra.OPT_MMAP(eval s)args=Some[vq;vr;vu;vm;vv;vn;vun;vvn] ->
exists m n,vm=ValWord m /\vn=ValWord n /\w2n n<=w2n m /\1<=w2n n /\w2n m<=4096 /\
(forall p,vq=ValWord p ->apart_span cell H p (8*w2n m)) /\(forall p,vr=ValWord p ->apart_span cell H p (8*w2n n)) /\
(forall p,vun=ValWord p ->apart_span cell H p (8*w2n m+8)) /\(forall p,vvn=ValWord p ->apart_span cell H p (8*w2n n)).
Proof.
intros A Here Av;destruct(apart7_wcall b0 e0 q s _ args _ A Here Av)as(Pr & Pq);rewrite prelR_divmnu in Pr;rewrite prrR_divmnu in Pq.
destruct(Pq _(or_introl eq_refl))as(pv & Pv & B).
destruct vm as[[m]| |],vn as[[n]| |];try(cbn in Pv;discriminate Pv).
pvs Pv.
destruct(Pq _(or_intror(or_introl eq_refl)))as(pv1 & Pv1 & B1);pvs Pv1.
destruct(Pq _(or_intror(or_intror(or_introl eq_refl))))as(pv2 & Pv2 & B2);pvs Pv2.
exists m,n;split;[reflexivity|split;[reflexivity|]];split;[lia|split;[lia|split;[lia|]]].
split;[|split;[|split]];intros p ->.
- destruct(Pr _(or_introl eq_refl)p eq_refl)as(pv3 & Pw & Bp);pvs Pw;unfold signed_span,apart_span in *;lia.
- destruct(Pr _(or_intror(or_introl eq_refl))p eq_refl)as(pv3 & Pw & Bp);pvs Pw;unfold signed_span,apart_span in *;lia.
- destruct(Pr _(or_intror(or_intror(or_introl eq_refl)))p eq_refl)as(pv3 & Pw & Bp);pvs Pw;unfold signed_span,apart_span in *;lia.
- destruct(Pr _(or_intror(or_intror(or_intror(or_introl eq_refl))))p eq_refl)as(pv3 & Pw & Bp);pvs Pw;unfold signed_span,apart_span in *;lia.
Qed.
End Apart7.
End Qz1cac.

Module Qz1cad.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz3 Qz5 Qz1 Qz2c8 Qz2b5 Qz17b Qz2c Qz899 Qz8b0 Qz378 Qz101d Qzde Qz4a Qzd4 Qz8b1 Qz8b5 Qz1bd Qz1da Qz1a9 Qz1b3 Qz81 Qz54.
Open Scope N_scope.
Import Parameters.
Import Qzd65 Qzd66 Qzddd Qz18 ProtectedGlobal Qz159 Qze3.
Import Qzdde Qz3c8.
Import Qze66 Qz4c0 Qz4b7 Qzd4 Qz4a.
Import Qze67 Qze6a Qze68 Qz479 Qz31e Qze50 Qzdf7 Qz2ac Qze1.
Import Qze6b Qz2ee Qz2c2 Qz1a9 Qze65 Qz10 Qzc Qz477.
Import Qze72 Qze6f.
Import Qzfc7 Qz4c4 Qz4c6 Qze73 Qz8b6 Qz2c8 Qz2b5 Qze71 Qze6c Qzf24 Qz60f Qzfd3 RunInvCont Qzfcc Qzfaf Qzf98 Qzfa1.
Import SiteEm Qzfd4 Qzfd1 Qz459 Qz458 Qz45c Qze82 Qz318 Qze78 Qzfd6 PlacedSites Qze8f HandlerFam3 Qze8e Qzfd7 Qzfc8 CoreSites2 Qzfa3 Qzfc3 Qze7a Qze7e Qze7d Qz1a8 Qzfc9 Qzfca Qze89 Qz473 Qz4f Qz63 Qz67 Qz2ef Qz4f9 Qz1010 Qzfb5 Qzfb4 Qzea Qzfab Qz8c Qz18e Qz190 Qz120 Qz4f5 Qzfbd Qzfbe Qzfbb Qzfbc Qz173 Qz55 Qzf9f Qzdd Qzdb Qzf9e Qzfa9 Qz149 Qz3d2 Qze77 Qz68 Qz1011 Qz1018 Qz1019 Qz101a Qz101c Qz418 Qz416 Qz414 Qz7 Qz378 Qzfbf Qz1017 Qz17d Qz9d Qz100e Qz100f Qzfd5 Qzfcf CoreSites3 Qz4d Qz1c6 Qz100d Qz17b Qz101e Qz17a Qz97d Qz101f Qz1020 Qz1021 Qzc14 Qze79 Qz1022 Qz1023 Qz1024 Qz101d Qz17c Qz11f1.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import Qz1024 Qz1216 Qz1220 Qz1221 Qz1222 LinDom LinRel Qz1225 Qz2ac Qz40 Qz363 Qz1c Qz100f Qz101e Qz42 Qzc9 Qz13 Qzfd0.
Local Opaque guest_table guestAst evaluate.
Import Qz1226 Qz1c88 Qz1c89 Qz1c97 Qz1caa Qz1cab.
(* Countdown loops preserve separation because decreasing a room length
   cannot move its base or extend its upper endpoint. *)
Section SeparatedL.
Variable cell:word 64.
Lemma sep_asgR_ok {F} H env ie lr(s:state 64 F) y e val:H<dimword 64 ->sepH cell H env s ->iok ie s ->sepR cell H lr s ->eval s e=Some val ->
sepR cell H(asgR y e env ie lr)(set_var y val s).
Proof.
intros Hd O Ii OR E;unfold asgR;destruct(subpat y e)as[c|]eqn:Sp;[|exact(sep_decR_ok cell H env ie lr s y e val Hd O Ii OR E)].
pose proof(subpat_sound y e c Sp)as ->.
destruct(ent ie(snd lr)_)eqn:En;[|exact(sepR_keep cell H lr(neqv y)s _ OR(fun k K=>set_var_key s y val k(neqv_true y k K)))].
destruct(sub_inputs s _ _ _ E)as(w & c' & Ew & Ec & ->);cbn[eval]in Ew,Ec;injection Ec as <-.
destruct OR as(Om & Rk).
pose proof(ent_sound ie(snd lr)s _ _ Ii Rk En(leval_sub s _ _ _ _(leval_const s _)(leval_lx s y w Ew)))as Le.
split.
- intros x L px I Lx;apply in_map_iff in I as([x0 L0] & Eq & I);injection Eq as <- <-;apply filter_In in I as(I & Nx);cbn[fst snd]in *.
apply negb_true_iff in Nx;assert(Nxy:x0<>y) by(intro Q;rewrite(proj2(bool_decide_spec _)Q)in Nx;discriminate Nx).
rewrite set_var_key in Lx by(intro Q;exact(Nxy(eq_sym Q))).
destruct(Om x0 L0 px I Lx)as(v & Ev & B);exists v;split;[exact(leval_shift s y w c L0 v Ew ltac:(lia) Ev)|exact B].
- intros L I;apply in_map_iff in I as(L0 & <- & I);destruct(Rk L0 I)as(v & Ev & B).
exists v;split;[exact(leval_shift s y w c L0 v Ew ltac:(lia) Ev)|exact B].
Qed.
Lemma sep_postL_ok {F} H env ie lr p(s t:state 64 F):H<dimword 64 ->sepH cell H env s ->iok ie s ->sepR cell H lr s ->evaluate(p,s)=(None,t) ->sepR cell H(postL env ie p lr)t.
Proof.
intros Hd O Ii OR E;destruct p;try exact(sep_postR_ok cell H ie lr _ s t Ii OR E).
destruct v;[|exact(sep_postR_ok cell H ie lr _ s t Ii OR E)].
destruct(assign_none _ _ _ _ E)as(val & Ev & ->);exact(sep_asgR_ok H env ie lr s _ _ val Hd O Ii OR Ev).
Qed.
(* Interval transfer through a local assignment, from linear bounds under the relations. *)
Lemma sep_cdkeep_ok {F} H j b lr(s u:state 64 F) wj wj':sepR cell H lr s ->(forall k,keeps_local k b=true ->FLOOKUP(locals u)k=FLOOKUP(locals s)k) ->
FLOOKUP(locals s)j=Some(ValWord wj) ->FLOOKUP(locals u)j=Some(ValWord wj') ->w2n wj'<=w2n wj ->sepR cell H(cdkeep j b lr)u.
Proof.
intros(Om & Rk)K Ls Lu Le.
assert(T:forall L v,lkeep(fun k=>keeps_local k b || bool_decide(k=j))L=true ->(0<=?coefv j L)%Z=true ->leval s L=Some v ->
exists v',leval u L=Some v' /\(v'<=v)%Z).
{ intros L v Kp Cn Ev;apply Z.leb_le in Cn.
assert(Kk:forall k,In k(map fst(snd L)) ->k<>j ->FLOOKUP(locals u)k=FLOOKUP(locals s)k).
{ intros k I N;unfold lkeep in Kp;rewrite forallb_forall in Kp;pose proof(Kp k I)as P;apply orb_true_iff in P as[P|P];
[exact(K k P)|apply bool_decide_spec in P;contradiction]. }
rewrite(leval_j s u j wj wj' L v Kk Ls Lu Ev);eexists;split;[reflexivity|nia]. }
split.
- intros x L px I Lx;cbn[fst cdkeep]in I;apply filter_In in I as(I & P);repeat rewrite andb_true_iff in P;destruct P as((Px & PL) & Pc).
rewrite(K x Px)in Lx;destruct(Om x L px I Lx)as(v & Ev & B);destruct(T L v PL Pc Ev)as(v' & Ev' & B');exists v';split;[exact Ev'|unfold signed_span in *;lia].
- intros L I;cbn[snd cdkeep]in I;apply filter_In in I as(I & P);apply andb_true_iff in P as(PL & Pc).
destruct(Rk L I)as(v & Ev & B);destruct(T L v PL Pc Ev)as(v' & Ev' & B');exists v';split;[exact Ev'|lia].
Qed.
Lemma sep_lkeepW_same {F} H g b lr(s:state 64 F):sepR cell H lr s ->sepR cell H(lkeepW g b lr)s.
Proof.
intro OR;unfold lkeepW;destruct(cdpat g b)as[j|];[|exact(sepR_keep cell H lr _ s s OR(fun k _=>eq_refl))].
destruct(FLOOKUP(locals s)j)as[[[wj]| |]|]eqn:Lj.
- exact(sep_cdkeep_ok H j b lr s s wj wj OR(fun k _=>eq_refl)Lj Lj(N.le_refl _)).
- destruct OR as(Om & Rk);split.
+ intros x L px I Lx;cbn[fst cdkeep]in I;apply filter_In in I as(I & _);exact(Om x L px I Lx).
+ intros L I;cbn[snd cdkeep]in I;apply filter_In in I as(I & _);exact(Rk L I).
- destruct OR as(Om & Rk);split.
+ intros x L px I Lx;cbn[fst cdkeep]in I;apply filter_In in I as(I & _);exact(Om x L px I Lx).
+ intros L I;cbn[snd cdkeep]in I;apply filter_In in I as(I & _);exact(Rk L I).
- destruct OR as(Om & Rk);split.
+ intros x L px I Lx;cbn[fst cdkeep]in I;apply filter_In in I as(I & _);exact(Om x L px I Lx).
+ intros L I;cbn[snd cdkeep]in I;apply filter_In in I as(I & _);exact(Rk L I).
Qed.
Section ProvL2.
Variable isW:funname->bool.
Variable alts:funname->list(list(nat*N)*list(nat*(N*N))).
Variable inS:funname->bool.
Variable stat:renv.
Variable rets:funname->list(exp 64)->ienv->option(N*N).
Variable prel:funname->list(nat*plin).
Variable prr:funname->list plin.
Variable rrel:funname->list(plin*Z).
Section ActL.
Context {F:Type}(H:N)(b:prog 64)(e:state 64 F).
Hypothesis C:code e=guest_table.
Hypothesis Hd:H<dimword 64.
Hypothesis HA:forall y sh args tl(s:state 64 F),lreach b e(DecCall y sh(strlit "alloc")args tl)s ->
scratchStart<=H /\exists hp,FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) /\w2n cell+8<=w2n hp<=scratchStart.
Hypothesis HG:forall p(s:state 64 F),lreach b e p s ->sepG cell H stat s.
Hypothesis HR:forall(s:state 64 F) f args body ls rt val u ie lo hi,code s=guest_table ->iok ie s ->rets f args ie=Some(lo,hi) ->entry_call s f args body ls rt ->
evaluate(body,set_locals ls(dec_clock s))=(Some(panSem.Return val),u) ->exists w,val=ValWord w /\lo<=w2n w<=hi.
Hypothesis HRR:forall(s:state 64 F) f args vs body ls rt val u,code s=guest_table ->extra.OPT_MMAP(eval s)args=Some vs ->entry_call s f args body ls rt ->
evaluate(body,set_locals ls(dec_clock s))=(Some(panSem.Return val),u) ->
forall pb,In pb(rrel f) ->exists w pv,val=ValWord w /\pval(fst pb)vs=Some pv /\(pv+snd pb*Z.of_N(w2n w)<=0)%Z.
Lemma sep_chkL_step se env lr ix ie p(s:state 64 F) q u:lreach b e p s ->chkL isW alts inS stat rets prel prr rrel se env lr ix ie p=true ->
sepH cell H env s ->sepR cell H lr s ->okIx ix s ->iok ie s ->sok se s ->lchild p s q u ->
exists se' env' lr' ix' ie',chkL isW alts inS stat rets prel prr rrel se' env' lr' ix' ie' q=true /\sepH cell H env' u /\sepR cell H lr' u /\okIx ix' u /\iok ie' u /\sok se' u.
Proof.
intros At A O OR Oi Ii So L;pose proof(lreach_code b e p s C At)as Cs.
destruct L;cbn[chkL]in A;repeat rewrite andb_true_iff in A.
- exists((x,sh)::se),(decI stat x e0 env ie),(decR x e0 env ie lr),(ck(neqv x)ix),(iassignR ie(snd lr)x e0);split;[exact A|split;[|split;[|split;[|split]]]].
+ exact(sep_decI_ok cell isW(fun _ _=>None)(fun _=>[])inS stat (fun _=>[]) H env ie s x e0 val Hd O(HG _ _ At)Ii H0).
+ exact(sep_decR_ok cell H env ie lr s x e0 val Hd O Ii OR H0).
+ apply(okIx_keep ix _ s _ Oi);intros k K;apply set_var_key;exact(neqv_true x k K).
+ exact(iassignR_ok s x e0 val ie(snd lr)Ii(proj2 OR)H0).
+ exact(sok_cons se s x sh val So(eq_sym H1)).
- exists se,env,lr,ix,ie;split;[tauto|split;[|split;[|split;[|split]]];assumption].
- destruct A as(_ & A);apply orb_true_iff in A as[X|A];[exfalso;exact(exitsS_sound p ie s u X Ii H0)|].
exists se,(ck(fun k=>keeps_local k p)env),(postL env ie p lr),(ck(fun k=>keeps_local k p)ix),(postSL ie(snd lr)p);split;[exact A|split;[|split;[|split;[|split]]]].
+ apply(sep_keep cell H env _ s u O);intros k K;exact(keeps_local_sound k(p,s)K None u H0(or_introl eq_refl)).
+ exact(sep_postL_ok H env ie lr p s u Hd O Ii OR H0).
+ apply(okIx_keep ix _ s u Oi);intros k K;exact(keeps_local_sound k(p,s)K None u H0(or_introl eq_refl)).
+ exact(postSL_ok ie(snd lr)p s u Ii(proj2 OR)H0).
+ exact(sok_SP se s u So(run_keeps_shapes(p,s)None u H0(or_introl eq_refl))).
- destruct(gdec ie g)as[[|]|]eqn:Gd.
+ pose proof(gdec_sound ie g s w true Gd Ii H0)as Gs;cbn in Gs.
destruct(negb(bool_decide(w=n2w 0)))eqn:Z.
* exists se,env,(gaddR true ie g lr),ix,(refT [] g ie);split;[exact A|split;[exact O|split;[|split;[exact Oi|split;[|exact So]]]]].
-- exact(sep_gaddR_ok cell H ie lr s true g w Ii OR H0(eq_sym Z)).
-- exact(refT_ok [] g ie s w Ii(rok_nil s)H0 Gs).
* exfalso;apply negb_false_iff in Z;apply bool_decide_spec in Z;exact(Gs Z).
+ pose proof(gdec_sound ie g s w false Gd Ii H0)as Gs;cbn in Gs.
destruct(negb(bool_decide(w=n2w 0)))eqn:Z.
* exfalso;apply negb_true_iff in Z;rewrite(proj2(bool_decide_spec _)Gs)in Z;discriminate Z.
* exists se,env,(gaddR false ie g lr),ix,(refFS g ie);split;[exact A|split;[exact O|split;[|split;[exact Oi|split;[|exact So]]]]].
-- exact(sep_gaddR_ok cell H ie lr s false g w Ii OR H0(eq_sym Z)).
-- subst w;exact(refFS_ok g ie s Ii H0).
+ apply andb_true_iff in A.
destruct(negb(bool_decide(w=n2w 0)))eqn:Z.
* exists se,env,(gaddR true ie g lr),ix,(refT [] g ie);split;[tauto|split;[exact O|split;[|split;[exact Oi|split;[|exact So]]]]].
-- exact(sep_gaddR_ok cell H ie lr s true g w Ii OR H0(eq_sym Z)).
-- apply negb_true_iff in Z;exact(refT_ok [] g ie s w Ii(rok_nil s)H0(fun Q=>ltac:(rewrite(proj2(bool_decide_spec _)Q)in Z;discriminate Z))).
* exists se,env,(gaddR false ie g lr),ix,(refFS g ie);split;[tauto|split;[exact O|split;[|split;[exact Oi|split;[|exact So]]]]].
-- exact(sep_gaddR_ok cell H ie lr s false g w Ii OR H0(eq_sym Z)).
-- apply negb_false_iff in Z;apply bool_decide_spec in Z;subst w;exact(refFS_ok g ie s Ii H0).
- destruct(ifix(fun J0=>post [] p(refT [] g J0))8 ie)as[J|]eqn:Fx;[|discriminate A].
destruct(ifix_spec(F:=F)_ _ _ _ Fx)as(Cl & Mono).
assert(Pw:true=negb(bool_decide(w=n2w 0))) by(destruct(bool_decide(w=n2w 0))eqn:Q;[apply bool_decide_spec in Q;contradiction|reflexivity]).
exists se,(ck(fun k=>keeps_local k p)env),(gaddR true J g(lkeepW g p lr)),(ixadd g(ck(fun k=>keeps_local k p)ix)),(refT [] g J);split;[exact A|split;[|split;[|split;[|split]]]].
+ apply(sep_keep cell H env _ s _ O);intros k K;reflexivity.
+ exact(sepR_same cell H _ s(dec_clock s)eq_refl(sep_gaddR_ok cell H J _ s true g w(Mono s Ii)(sep_lkeepW_same H g p lr s OR)H0 Pw)).
+ exact(ixadd_ok g _ s w(okIx_keep ix _ s s Oi(fun k _=>eq_refl))H0 H1:okIx _(dec_clock s)).
+ exact(refT_ok [] g J s w(Mono s Ii)(rok_nil s)H0 H1:iok _(dec_clock s)).
+ intros x sh G;exact(So x sh G).
- destruct(ifix(fun J0=>post [] p(refT [] g J0))8 ie)as[J|]eqn:Fx;[|discriminate A].
destruct(ifix_spec(F:=F)_ _ _ _ Fx)as(Cl & Mono).
lazymatch goal with Hr:r=None \/r=Some Continue,Ev:evaluate(p,dec_clock s)=(r,u),G:eval s g=Some(ValWord w),Nz:w<>n2w 0 |- _=>
assert(NE:normal_end r)by(destruct Hr as[-> | ->];[left|right;right];reflexivity);
exists se,(ck(fun k=>keeps_local k p)env),(lkeepW g p lr),(ck(fun k=>keeps_local k p)ix),J;
split;[cbn[chkL];rewrite(ifix_closed _ 7 J Cl),!ck_idem,lkeepW_idem;exact A|split;[|split;[|split;[|split]]]];
[apply(sep_keep cell H env _ s u O);intros k K;exact(keeps_local_sound k(p,dec_clock s)K r u Ev NE)
|unfold lkeepW;destruct(cdpat g p)as[j|]eqn:Cp;
[destruct(cd_step g p j s u w r Cp G Nz Ev Hr)as(wj & wj' & Lj & Lj' & Le);
exact(sep_cdkeep_ok H j p lr s u wj wj' OR(fun k K=>keeps_local_sound k(p,dec_clock s)K r u Ev NE)Lj Lj' Le)
|apply(sepR_keep cell H lr _ s u OR);intros k K;exact(keeps_local_sound k(p,dec_clock s)K r u Ev NE)]
|apply(okIx_keep ix _ s u Oi);intros k K;exact(keeps_local_sound k(p,dec_clock s)K r u Ev NE)
|refine(iok_sub _ _ u Cl(post_sound [](p,dec_clock s)(refT [] g J)r u eq_refl _(rok_nil _)Ev NE));exact(refT_ok [] g J s w(Mono s Ii)(rok_nil s)G Nz:iok _(dec_clock s))
|exact(sok_SP se(dec_clock s)u So(run_keeps_shapes(p,dec_clock s)r u Ev NE))] end.
- destruct A as(_ & A);exists(srem key se),(ck(neqv key)env),(ckR(neqv key)lr),(ck(neqv key)ix),(ikill key ie);split;[exact A|split;[|split;[|split;[|split]]]].
+ apply(sep_keep cell H env _ s _ O);intros k K;rewrite set_var_key by exact(neqv_true key k K);reflexivity.
+ apply(sepR_keep cell H lr _ s _ OR);intros k K;rewrite set_var_key by exact(neqv_true key k K);reflexivity.
+ apply(okIx_keep ix _ s _ Oi);intros k K;rewrite set_var_key by exact(neqv_true key k K);reflexivity.
+ apply(iok_kill key ie s _ Ii);intros k Nk;rewrite set_var_key by(intro Q;exact(Nk(eq_sym Q)));reflexivity.
+ apply(sok_rem se s _ key So);intros x N;rewrite set_var_key by(intro Q;exact(N(eq_sym Q)));reflexivity.
- destruct A as(_ & A);exists((key,sh)::se),(cbdcA key f args env ie),(cbdcR rrel key f args env ie lr),(ck(neqv key)ix),(match rets f args ie with Some bd=>iset ie key bd |None=>ikill key ie end);split;[exact A|split;[|split;[|split;[|split]]]].
+ assert(Keep:sepH cell H(ck(neqv key)env)(set_var key val(set_locals(locals s)u))).
{ apply(sep_keep cell H env _ s _ O);intros k K;rewrite set_var_key by exact(neqv_true key k K);reflexivity. }
destruct(bool_decide(f=strlit "alloc"))eqn:Fa;[|unfold cbdcA;rewrite Fa;exact Keep].
apply bool_decide_spec in Fa;subst f;pose proof(proj1(HA key sh _ q s At))as HS;unfold cbdcA;rewrite(proj2(bool_decide_spec _)eq_refl).
destruct args as[|a0[|a1 rest]];try exact Keep;destruct(aconst ie a0)as[w|]eqn:Cw;[|exact Keep].
assert(Ar':extra.OPT_MMAP(eval s)[a0]=Some[ValWord w]).
{ lazymatch goal with En:entry_call s _ _ _ _ _ |- _=>destruct En as(vs0 & Av0 & _) end.
cbn[extra.OPT_MMAP]in Av0|-*;destruct(eval s a0)as[v0|]eqn:Ev0;[|discriminate Av0].
rewrite(aconst_eval ie s a0 w v0 Ii Cw Ev0);reflexivity. }
lazymatch goal with En:entry_call s _ _ body ls rt,Ev:evaluate(body,_)=(Some(panSem.Return val),u)|- _=>
destruct(alloc_apart cell s u _ body ls rt w val Cs En Ar'(proj2(HA key sh _ q s At))Ev)as(pp & -> & Bd) end.
intros x0 c0 p0[Eq|I];[|exact(Keep x0 c0 p0 I)].
injection Eq as <- <-;rewrite setv_here;intro Q;injection Q as <-;unfold apart_span in *;lia.
+ assert(Kk:forall k,k<>key ->FLOOKUP(locals(set_var key val(set_locals(locals s)u)))k=FLOOKUP(locals s)k)
by(intros k Nk;rewrite set_var_key by(intro Q;exact(Nk(eq_sym Q)));reflexivity).
destruct(sepR_keep cell H lr(neqv key)s _ OR(fun k K=>Kk k(fun Q=>neqv_true key k K(eq_sym Q))))as(Om' & Rk').
destruct OR as(Om & Rk).
lazymatch goal with En:entry_call s _ _ body ls rt,Ev:evaluate(body,_)=(Some(panSem.Return val),u)|- _=>
pose proof En as En0;destruct En0 as(vs & Av & _);pose proof(HRR s f args vs body ls rt val u Cs Av En Ev)as Hr end.
unfold cbdcR;cbn[fst snd];split.
* apply (sepRm_app cell);[|exact Om'].
destruct(bool_decide(f=strlit "alloc"))eqn:Fa;[|intros ? ? ? []].
apply bool_decide_spec in Fa;subst f;pose proof(proj1(HA key sh _ q s At))as HS.
destruct args as[|a0[|a1 rest]];try(intros ? ? ? []).
destruct(lb ie(snd lr)a0)as[[La Ua]|]eqn:Lb;[|intros ? ? ? []];destruct(memv key La)eqn:M;[intros ? ? ? []|].
cbn in Av;destruct(eval s a0)as[v0|]eqn:Ev0;[|discriminate Av];injection Av as <-.
destruct(lb_sound ie(snd lr)s Ii Rk a0 _ _ Lb Ev0)as(nv & -> & l0 & h0 & El & _ & Bl);cbn[fst]in El.
lazymatch goal with En:entry_call s _ _ body ls rt,Ev:evaluate(body,_)=(Some(panSem.Return _),u)|- _=>
destruct(alloc_apart cell s u _ body ls rt nv val Cs En ltac:(cbn;rewrite Ev0;reflexivity)(proj2(HA key sh _ q s At))Ev)as(pp & -> & Bd) end.
intros x L px[Eq|[]];injection Eq as <- <-;rewrite setv_here;intro Q;injection Q as <-.
exists l0;split;[rewrite(leval_agree s _ La(fun k I=>Kk k(fun Q=>memv_false key La k M I(eq_sym Q))));exact El|unfold signed_span,apart_span in *;lia].
* apply rok_app;[|exact Rk'].
refine(rrel_sound ie(snd lr)s args vs key(rrel f)_ Ii Rk Av _ Kk).
intros pb I;destruct(Hr pb I)as(w & pv & -> & Pv & B);exists w,pv;split;[apply setv_here|split;assumption].
+ apply(okIx_keep ix _ s _ Oi);intros k K;rewrite set_var_key by exact(neqv_true key k K);reflexivity.
+ destruct(rets f args ie)as[[lo hi]|]eqn:Rt.
* lazymatch goal with En:entry_call s _ _ body ls rt,Ev:evaluate(body,_)=(Some(panSem.Return val),u)|- _=>
destruct(HR s f args body ls rt val u ie lo hi Cs Ii Rt En Ev)as(w & -> & Bw) end.
assert(Ii':iok ie(set_locals(locals s)u)) by(intros y lo' hi' I;exact(Ii y lo' hi' I)).
exact(iok_set key(lo,hi)ie _ w Ii' Bw).
* apply(iok_kill key ie s _ Ii);intros k Nk;rewrite set_var_key by(intro Q;exact(Nk(eq_sym Q)));reflexivity.
+ assert(So':sok se(set_locals(locals s)u))by(intros x sh' G;exact(So x sh' G)).
lazymatch goal with Hs:shape_of val=sh |- _=>exact(sok_cons se _ key sh val So' Hs) end.
Qed.
Theorem sep_chkL_sound se env lr ix ie q(u:state 64 F):chkL isW alts inS stat rets prel prr rrel se env lr ix ie b=true ->sepH cell H env e ->sepR cell H lr e ->okIx ix e ->iok ie e ->sok se e ->lreach b e q u ->
exists se' env' lr' ix' ie',chkL isW alts inS stat rets prel prr rrel se' env' lr' ix' ie' q=true /\sepH cell H env' u /\sepR cell H lr' u /\okIx ix' u /\iok ie' u /\sok se' u.
Proof.
intros A O OR Oi Ii So R;induction R as[|p s q u R IH L];[exists se,env,lr,ix,ie;exact(conj A(conj O(conj OR(conj Oi(conj Ii So)))))|].
destruct IH as(se' & env' & lr' & ix' & ie' & A' & O' & OR' & Oi' & Ii' & S');exact(sep_chkL_step se' env' lr' ix' ie' p s q u R A' O' OR' Oi' Ii' S' L).
Qed.
End ActL.
Lemma sep_storeL_site {F} H se env lr ix ie de dv(s:state 64 F) dst v:H<dimword 64 ->chkL isW alts inS stat rets prel prr rrel se env lr ix ie(panLang.Store de dv)=true ->ev_offset de=None ->
sepH cell H env s ->sepR cell H lr s ->okIx ix s ->iok ie s ->sepG cell H stat s ->sok se s ->eval s de=Some(ValWord dst) ->eval s dv=Some v ->apart_span cell H dst (8*LENGTH(flatten v)).
Proof.
intros Hd A K O(Om & Rk)Oi Ii Og So D V;cbn[chkL]in A;rewrite K in A;destruct(vsz se dv)as[n|]eqn:Vs;[|discriminate A].
rewrite(vsz_sound se s dv v n So V Vs);apply orb_true_iff in A as[A|A].
- unfold pokA in A;apply orb_true_iff in A as[A|A];
[exact(sep_ptr2_sound cell isW(fun _ _=>None)(fun _=>[])inS stat (fun _=>[]) H env _ s de(8*n)dst Hd O(okIx_app _ _ s(okIx_ixi ie s Ii)Oi)Og A D)|exact(sep_iptr_sound cell isW (fun _ _=>None) alts inS stat [] H env ie s de(8*n)dst Hd O Og Ii(rok_nil s)A D)].
- pose proof(pokR_apart cell env(fst lr)ie(snd lr)H s de _ dst Hd O Om Ii Rk A ltac:(lia) D);unfold signed_span,apart_span in *;lia.
Qed.
End ProvL2.

End SeparatedL.
End Qz1cad.

Module Qz1cae.
Import Base.
Import words.
Import finite_map.
Import list.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qz1218 Qz1024 Qz17b Qz81 Qz54 Qz17a Qz1010 Qzfcf SiteEm Qz5 Qz3.

Open Scope N_scope.

Import Qz1227 Qz1c88 Qz102a.
Local Opaque guest_table evaluate.
Definition division_separated_stores {F}(en:state 64 F)(a:word 64)(H:N):Prop:=
forall de dv s dst v,
lreach bn_division_body en (panLang.Store de dv) s ->
eval s de=Some(ValWord dst) ->eval s dv=Some v ->
apart_span a H dst (8*LENGTH(flatten v)).

Theorem division_preserves_apart {F}(en t:state 64 F)a r H:
code en=guest_table ->H<dimword 64 ->division_separated_stores en a H ->
evaluate(bn_division_body,en)=(r,t) ->memory t a=memory en a.
Proof.
intros Code Hd Bound Run.
destruct ProofBatch0063.Qz1227.bn_division_sites_checked as(Root & NoBytes & Checked).
destruct dvC_ok as(_ & Closed & Stores).
assert(Scope:forall p(s:state 64 F),reached bn_division_body en p s ->
lreach bn_division_body en p s \/exists g,In g dvC /\In p(subs(bodyof g))).
{ intros p s R;exact(reached_closure bn_division_body en dvC Code
(fun f I=>memb_in f dvC(proj1(forallb_forall _ _)Root f I))
(fun g f Ig I=>memb_in f dvC(proj1(forallb_forall _ _)
(proj1(forallb_forall _ _)Closed g Ig)f I))p s R). }
assert(Layout:table_writes_separate bn_division_body en a).
{ split.
- intros de dv s dst v R D V.
destruct(Scope _ _ R)as[L|(g & G & I)].
+ destruct(Bound _ _ _ _ _ L D V)as(Fit & [Low|High]);[apply misses_below;exact Low|apply misses_above;lia].
+ exfalso;pose proof(proj1(forallb_forall _ _)(proj1(forallb_forall _ _)Stores g G)_ I)as N;discriminate N.
- intros de dv s dst R D;exfalso.
destruct(Scope _ _ R)as[L|(g & G & I)].
+ pose proof(proj1(forallb_forall _ _)NoBytes _(lreach_sub _ _ _ _ L))as N;discriminate N.
+ pose proof(proj1(forallb_forall _ _)(proj1(forallb_forall _ _)Stores g G)_ I)as N;discriminate N. }
exact(run_memory_cell bn_division_body en a Code Layout(bn_division_body,en)
(reached_root _ _)Checked r t Run).
Qed.
End Qz1cae.

Module Qz1caf.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz3 Qz5 Qz1 Qz2c8 Qz2b5 Qz17b Qz2c Qz899 Qz8b0 Qz378 Qz101d Qzde Qz4a Qzd4 Qz8b1 Qz8b5 Qz1bd Qz1da Qz1a9 Qz1b3 Qz81 Qz54.
Open Scope N_scope.
Import Parameters.
Import Qzd65 Qzd66 Qzddd Qz18 ProtectedGlobal Qz159 Qze3.
Import Qzdde Qz3c8.
Import Qze66 Qz4c0 Qz4b7 Qzd4 Qz4a.
Import Qze67 Qze6a Qze68 Qz479 Qz31e Qze50 Qzdf7 Qz2ac Qze1.
Import Qze6b Qz2ee Qz2c2 Qz1a9 Qze65 Qz10 Qzc Qz477.
Import Qze72 Qze6f.
Import Qzfc7 Qz4c4 Qz4c6 Qze73 Qz8b6 Qz2c8 Qz2b5 Qze71 Qze6c Qzf24 Qz60f Qzfd3 RunInvCont Qzfcc Qzfaf Qzf98 Qzfa1.
Import SiteEm Qzfd4 Qzfd1 Qz459 Qz458 Qz45c Qze82 Qz318 Qze78 Qzfd6 PlacedSites Qze8f HandlerFam3 Qze8e Qzfd7 Qzfc8 CoreSites2 Qzfa3 Qzfc3 Qze7a Qze7e Qze7d Qz1a8 Qzfc9 Qzfca Qze89 Qz473 Qz4f Qz63 Qz67 Qz2ef Qz4f9 Qz1010 Qzfb5 Qzfb4 Qzea Qzfab Qz8c Qz18e Qz190 Qz120 Qz4f5 Qzfbd Qzfbe Qzfbb Qzfbc Qz173 Qz55 Qzf9f Qzdd Qzdb Qzf9e Qzfa9 Qz149 Qz3d2 Qze77 Qz68 Qz1011 Qz1018 Qz1019 Qz101a Qz101c Qz418 Qz416 Qz414 Qz7 Qz378 Qzfbf Qz1017 Qz17d Qz9d Qz100e Qz100f Qzfd5 Qzfcf CoreSites3 Qz4d Qz1c6 Qz100d Qz17b Qz101e Qz17a Qz97d Qz101f Qz1020 Qz1021 Qzc14 Qze79 Qz1022 Qz1023 Qz1024 Qz101d Qz17c Qz11f1.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import Qz1024 Qz1216 Qz1220 Qz1221 Qz1222 LinDom LinRel Qz1225 Qz2ac Qz40 Qz363 Qz1c Qz100f Qz101e Qz42 Qzc9 Qz13 Qzfd0.
Import Qz1226 Qz1218 Qz1227 Qz1228 Qz81.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.
Import Qz1979 Qz1caa Qz1cab Qz1cad Qz1c88 Qz1cae.
Theorem division_rooms_apart {F}(a:word 64)(en:state 64 F)(H:N) q r m n un vn:code en=guest_table ->H<dimword 64 ->
FLOOKUP(locals en)vq=Some q ->FLOOKUP(locals en)vr=Some r ->FLOOKUP(locals en)vm=Some(ValWord m) ->
FLOOKUP(locals en)vn'=Some(ValWord n) ->FLOOKUP(locals en)vun=Some un ->FLOOKUP(locals en)vvn=Some vn ->
w2n n<=w2n m ->1<=w2n n ->w2n m<=4096 ->
(forall p,q=ValWord p ->apart_span a H p (8*w2n m)) ->(forall p,r=ValWord p ->apart_span a H p (8*w2n n)) ->
(forall p,un=ValWord p ->apart_span a H p (8*w2n m+8)) ->(forall p,vn=ValWord p ->apart_span a H p (8*w2n n)) ->
division_separated_stores en a H.
Proof.
intros C Hd Lq Lr Lm Ln Lun Lvn Nm N1 M4 Bq Br Bun Bvn de dv s dst v R D V.
destruct dv_ok as(Ck & Na & No).
assert(HA:forall y sh args tl(s0:state 64 F),lreach bn_division_body en(DecCall y sh(strlit "alloc")args tl)s0 ->
scratchStart<=H /\exists hp,FLOOKUP(globals s0)(strlit "heap_ptr")=Some(ValWord hp) /\w2n a+8<=w2n hp<=scratchStart).
{ intros y sh args tl s0 R0;exfalso;pose proof(proj1(forallb_forall _ _)Na _(lreach_sub _ _ _ _ R0))as X.
unfold dv_noalloc in X;rewrite(proj2(bool_decide_spec _)eq_refl)in X;discriminate X. }
assert(HG:forall p(s0:state 64 F),lreach bn_division_body en p s0 ->sepG a H [] s0) by(intros p s0 _ g c p0[]).
assert(OR:sepR a H dv_lr en).
{ split.
- intros x L px I Lx;cbn[dv_lr fst In]in I.
destruct I as[Eq|[Eq|[Eq|[Eq|[]]]]];injection Eq as <- <-.
+ rewrite Lq in Lx;injection Lx as Eq;pose proof(Bq _ Eq);unfold apart_span in *;unfold signed_span;exists(8*Z.of_N(w2n m))%Z;split;[exact(leval_scale en 8(lx vm)_(leval_lx en vm m Lm))|lia].
+ rewrite Lr in Lx;injection Lx as Eq;pose proof(Br _ Eq);unfold apart_span in *;unfold signed_span;exists(8*Z.of_N(w2n n))%Z;split;[exact(leval_scale en 8(lx vn')_(leval_lx en vn' n Ln))|lia].
+ rewrite Lun in Lx;injection Lx as Eq;pose proof(Bun _ Eq);unfold apart_span in *;unfold signed_span;exists(8+8*Z.of_N(w2n m))%Z;split;
[exact(leval_add en(lconst 8)(lscale 8(lx vm))_ _(leval_const en 8)(leval_scale en 8(lx vm)_(leval_lx en vm m Lm)))|lia].
+ rewrite Lvn in Lx;injection Lx as Eq;pose proof(Bvn _ Eq);unfold apart_span in *;unfold signed_span;exists(8*Z.of_N(w2n n))%Z;split;[exact(leval_scale en 8(lx vn')_(leval_lx en vn' n Ln))|lia].
- intros L I;cbn[dv_lr snd In]in I;destruct I as[<-|[<-|[]]].
+ exists(Z.of_N(w2n n)-Z.of_N(w2n m))%Z;split;[exact(leval_sub en(lx vn')(lx vm)_ _(leval_lx en vn' n Ln)(leval_lx en vm m Lm))|lia].
+ exists(1-Z.of_N(w2n n))%Z;split;[exact(leval_sub en(lconst 1)(lx vn')_ _(leval_const en 1)(leval_lx en vn' n Ln))|lia]. }
assert(Ii:iok dv_ie en).
{ intros x lo hi[Eq|[Eq|[]]];injection Eq as <- <- <-;[exists m|exists n];split;try assumption;lia. }
destruct(sep_chkL_sound a (fun _=>true)dvA(fun _=>false)[] dvRets dvL dvP dvRR H bn_division_body en C Hd HA HG
(fun s0 f args body ls rt val u ie lo hi _ _ Rt=>ltac:(discriminate Rt))(fun s0 f args vs body ls rt val u _ _ _ _ pb I=>ltac:(destruct I))
[] [] dv_lr [] dv_ie _ _ Ck(fun x c p I=>ltac:(destruct I))OR(okIx_nil _)Ii(fun x sh G=>ltac:(discriminate G))R)
as(se & env & lr & ix & ie & A & O & ORs & Oi & Is & So).
assert(K:ev_offset de=None).
{ pose proof(proj1(forallb_forall _ _)No _(lreach_sub _ _ _ _ R))as X;cbn[dv_nooff]in X;destruct(ev_offset de);[discriminate X|reflexivity]. }
exact(sep_storeL_site a (fun _=>true)dvA(fun _=>false)[] dvRets dvL dvP dvRR H se env lr ix ie de dv s dst v Hd A K O ORs Oi Is(HG _ _ R)So D V).
Qed.
Theorem divmnu_entry_apart {F} a(s:state 64 F) args body ls rt q r u m v n un vn(H:N):
code s=guest_table ->H<dimword 64 ->Qz81.entry_call s(strlit "bn_divmnu")args body ls rt ->
extra.OPT_MMAP(eval s)args=Some[q;r;u;ValWord m;v;ValWord n;un;vn] ->
w2n n<=w2n m ->1<=w2n n ->w2n m<=4096 ->
(forall p,q=ValWord p ->apart_span a H p (8*w2n m)) ->(forall p,r=ValWord p ->apart_span a H p (8*w2n n)) ->
(forall p,un=ValWord p ->apart_span a H p (8*w2n m+8)) ->(forall p,vn=ValWord p ->apart_span a H p (8*w2n n)) ->
forall res t,evaluate(body,set_locals ls(dec_clock s))=(res,t) ->memory t a=memory s a.
Proof.
intros Code Ha(vs & Args & Look & _)Ops Nm N1 M4 Bq Br Bun Bvn res t Run.
rewrite Ops in Args;injection Args as <-;rewrite Code in Look.
destruct(division_lookup _ _ _ _ _ _ _ _ _ _ _ Look)as(-> & ->).
set(en:=set_locals _(dec_clock s)) in Run.
assert(Ce:code en=guest_table) by exact Code.
assert(Bd:division_separated_stores en a H).
{ apply(division_rooms_apart a en H q r m n un vn Ce Ha);try reflexivity;assumption. }
exact(division_preserves_apart en t a res H Ce Ha Bd Run).
Qed.
End Qz1caf.

Module Qz1cb0.
Import Qz1240.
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
Import Qz1230 Qz122e Qz1212 Qz122d Qz1024 Qz1225 LinRel Qz1239 Qz1233 Qz123f Qz1241 Qz123d Qz1232 Qzde Qz123b Qz123e Qze89 Qz4f2 Qz1249 Qz623 Qzbcd Qz81 Qz31e Qze1 Qz5 Qz3 Qz1e Qz18 Qzfcf SiteEm Qz1210 Qz1 Qz120d.

Open Scope N_scope.
Local Opaque evaluate.
Import Qz124a Qz1caa Qz1c88 Qz1cab Qz1cac Qz100c Qze8d Qz1c99 Qz1caf.
Local Opaque guest_table.
Local Lemma relative_argument_apart {F} (a:word 64)(s:state 64 F) args vs i j dx ex dst len:
extra.OPT_MMAP(eval s)args=Some vs ->
nth_error args i=Some dx ->nth_error args j=Some ex ->
eval s dx=Some(ValWord dst) ->eval s ex=Some(ValWord len) ->
sep_prel a scratchStart(i,(0%Z,[(j,1%Z)]))vs ->
apart_span a scratchStart dst (w2n len).
Proof.
intros Map D L EvalD EvalL Room.
pose proof(ProofBatch0063.Qz124a.evaluated_nth _ _ _ _ _ _ Map D EvalD)as AtD.
pose proof(ProofBatch0063.Qz124a.evaluated_nth _ _ _ _ _ _ Map L EvalL)as AtL.
destruct(Room dst AtD)as(pv & PV & Fit).
unfold pval in PV;cbn[fst snd]in PV;rewrite(pvt_cons vs j 1%Z [] len AtL),pvt_nil in PV.
cbn[option_map]in PV;injection PV as <-.
change(signed_span a scratchStart dst (0+(1*Z.of_N(w2n len)+0))%Z)in Fit.
apply signed_span_nat;rewrite Z.mul_1_l,!Z.add_0_r,Z.add_0_l in Fit;exact Fit.
Qed.
Local Lemma modular_copy_apart {F}(s:state 64 F)args vs body ls rt a:
code s=guest_table ->Qz81.entry_call s(strlit "memcpy")args body ls rt ->
extra.OPT_MMAP(eval s)args=Some vs ->
sep_prel a scratchStart(0%nat,(0%Z,[(2%nat,1%Z)]))vs ->
invocation_cell_post a s body ls.
Proof.
intros Code Enter Map Room.
pose proof(ProofBatch0063.Qz124a.entered_arguments_length s _ _ _ _ _ _ _ Code Enter(ex_intro _ _ ProofBatch0063.Qz124a.memcpy_decl))as Arity.
destruct args as[|dst[|src[|size[|extra remaining]]]];cbn[length]in Arity;try lia.
destruct(checked_scalar_call_argument s (strlit "memcpy")[dst;src;size] body ls rt
_ _ _ 0%nat(strlit "dst")dst Code Enter ProofBatch0063.Qz124a.memcpy_decl eq_refl eq_refl)
as(base & -> & EvalD & Base).
destruct(checked_scalar_call_argument s (strlit "memcpy")[dst;src;size] _ ls rt
_ _ _ 2%nat(strlit "n")size Code Enter ProofBatch0063.Qz124a.memcpy_decl eq_refl eq_refl)
as(len & _ & EvalL & Count).
pose proof(relative_argument_apart a s _ vs 0%nat 2%nat dst size base len
Map eq_refl eq_refl EvalD EvalL Room)as Fits;unfold apart_span in Fits.
apply(invocation_cell_from_stores s _ _ _ ls rt a Code Enter).
assert(Length:has_word (set_locals ls(dec_clock s))(strlit "n")(n2w(w2n len)))by(rewrite n2w_w2n;exact Count).
exact(memcpy_separate_range (set_locals ls(dec_clock s))base(w2n len)a Base Length
ltac:(pose proof ProofBatch0063.Qz124a.scratch_word;lia)ltac:(pose proof ProofBatch0063.Qz124a.scratch_word;lia)ltac:(lia)).
Qed.

Local Lemma modular_zero_apart {F}(s:state 64 F)args vs body ls rt a:
code s=guest_table ->Qz81.entry_call s(strlit "memzero")args body ls rt ->
extra.OPT_MMAP(eval s)args=Some vs ->
sep_prel a scratchStart(0%nat,(0%Z,[(1%nat,1%Z)]))vs ->
invocation_cell_post a s body ls.
Proof.
intros Code Enter Map Room.
pose proof(ProofBatch0063.Qz124a.entered_arguments_length s _ _ _ _ _ _ _ Code Enter(ex_intro _ _ ProofBatch0063.Qz124a.memzero_decl))as Count.
destruct args as[|dst[|size[|extra remaining]]];cbn[length]in Count;try lia.
destruct(checked_scalar_call_argument s (strlit "memzero")[dst;size] body ls rt
_ _ _ 0%nat(strlit "dst")dst Code Enter ProofBatch0063.Qz124a.memzero_decl eq_refl eq_refl)
as(base & -> & EvalD & Base).
destruct(checked_scalar_call_argument s (strlit "memzero")[dst;size] _ ls rt
_ _ _ 1%nat(strlit "n")size Code Enter ProofBatch0063.Qz124a.memzero_decl eq_refl eq_refl)
as(len & _ & EvalL & Length).
pose proof(relative_argument_apart a s _ vs 0%nat 1%nat dst size base len
Map eq_refl eq_refl EvalD EvalL Room)as Fits;unfold apart_span in Fits.
apply(invocation_cell_from_stores s _ _ _ ls rt a Code Enter).
refine(memzero_separate_range (set_locals ls(dec_clock s))base(w2n len)a Base _ _ _ _).
- rewrite n2w_w2n;exact Length.
- pose proof ProofBatch0063.Qz124a.scratch_word;lia.
- pose proof ProofBatch0063.Qz124a.scratch_word;lia.
- lia.
Qed.

Local Lemma modular_buffer_apart {F}(s:state 64 F)args vs body ls rt a:
code s=guest_table ->Qz81.entry_call s(strlit "buffer_read")args body ls rt ->
extra.OPT_MMAP(eval s)args=Some vs ->
sep_prel a scratchStart(4%nat,(0%Z,[(3%nat,1%Z)]))vs ->
invocation_cell_post a s body ls.
Proof.
intros Code Enter Map Room.
pose proof(ProofBatch0063.Qz124a.entered_arguments_length s _ _ _ _ _ _ _ Code Enter(ex_intro _ _ ProofBatch0063.Qz124a.buffer_decl))as Count.
destruct args as[|buf[|len[|start[|size[|out[|extra remaining]]]]]];
cbn[length]in Count;try lia.
destruct(checked_scalar_call_argument s (strlit "buffer_read")[buf;len;start;size;out] body ls rt
_ _ _ 4%nat(strlit "out")out Code Enter ProofBatch0063.Qz124a.buffer_decl eq_refl eq_refl)
as(dst & -> & EvalD & Dst).
destruct(checked_scalar_call_argument s (strlit "buffer_read")[buf;len;start;size;out] _ ls rt
_ _ _ 3%nat(strlit "size")size Code Enter ProofBatch0063.Qz124a.buffer_decl eq_refl eq_refl)
as(n & _ & EvalL & Size).
apply(invocation_cell_from_stores s _ _ _ ls rt a Code Enter).
exact(buffer_read_apart s _ _ ls rt a Code Enter size out dst n eq_refl eq_refl EvalL EvalD
(relative_argument_apart a s _ vs 4%nat 3%nat out size dst n Map eq_refl eq_refl EvalD EvalL Room)).
Qed.
Import Qz1203 Qz1bbf Qz17b Qz102a Qz1adb Qze7a.
Theorem modexp_older {F}(caller:state 64 F) args ls rt ev c:
code caller=guest_table ->
Qz81.entry_call caller mR args (bodyof mR) ls rt ->
FLOOKUP(globals caller)(strlit "ev")=Some(ValWord ev) ->
frame_record ev ->w2n c<w2n ev ->
let en:=set_locals ls(dec_clock caller)in
(forall y sh args' tl(s:state 64 F),reached(bodyof mR)en(DecCall y sh(strlit "alloc")args' tl)s ->
exists hp,FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) /\w2n c+8<=w2n hp<=scratchStart) ->
sepG c scratchStart modexp_static en ->
invocation_cell_post c caller (bodyof mR) ls.
Proof.
intros C Entry Ev Fr Below en HAall Statics res last RunAll Flow.
pose proof ProofBatch0063.Qz124a.modular_portable as Port.
pose proof ProofBatch0063.Qz124a.scratch_word as Hd0;assert(Hd:scratchStart<dimword 64)by lia.
assert(Ce:code en=guest_table)by exact C.
assert(Out:w2n c<w2n ev \/w2n ev+280<=w2n c)by now left.
refine(activation_keeps_cell isWR (bodyof mR) en c Ce
(checked_callee _ _ _ _ _ _ C Entry)
(portable_precompile_handlers _ _ _ _ _ _ C Port Entry) _ _ res last RunAll _).
- intros b0 e0 p s A.
destruct p;cbn[local_store_frame];try exact Logic.I.
+ intros dst v D V.
match type of A with context[panLang.Store ?de ?dv]=>destruct(ev_offset de)as[k|]eqn:K end.
* exact(portable_precompile_ev_store caller s mR args(bodyof mR)ls rt _ _ k dst v ev c C Port Entry Ev
(act_reached _ _ _ _ _ _ _ A)Fr Out K D V).
* destruct(sep_actR_store c isWR ralts _ modexp_static retsR prelR prrR rrelR scratchStart(bodyof mR)en [] [] ([],[])Ce Hd(N.le_refl _)HAall(proj1 modexp_check)
(modexp_globals c scratchStart en Ce Statics)(modexp_locals c scratchStart en)(sepR_nil c scratchStart en)(sok7 en)
modexp_fall(retsR_sound(F:=F))(rrelR_sound(F:=F)) b0 e0 _ _ s dst v A K D V)as(Fit & [Under|Over]);
[apply misses_below;exact Under|apply misses_above;lia].
+ intros dst D E;destruct(sep_actR_byte c isWR ralts _ modexp_static retsR prelR prrR rrelR scratchStart(bodyof mR)en [] [] ([],[])Ce Hd(N.le_refl _)HAall(proj1 modexp_check)
(modexp_globals c scratchStart en Ce Statics)(modexp_locals c scratchStart en)(sepR_nil c scratchStart en)(sok7 en)
modexp_fall(retsR_sound(F:=F))(rrelR_sound(F:=F)) b0 e0 _ _ s dst A D)as(_ & [Under|Over]);
[subst c;pose proof(byte_align_le dst);lia|exact(byte_above c dst Over E)].
- intros b be p s f actual bd als art At Called Summary Enter.
pose proof(act_reached isWR _ _ _ _ _ _ At)as AtSite.
pose proof(path_code _ en C _ _ AtSite)as Cs.
pose proof(activation_calls_sound isWR (Qz1212.bodyof mR)en rS
ProofBatch0063.Qz124a.modular_helpers b be p s f actual C ProofBatch0063.Qz124a.modular_helpers_checked At Called Summary)as Checked.
pose proof Enter as(vs & Operands & Lookup & Tick).
destruct(apart7_wcall c scratchStart en Ce Hd(N.le_refl _)HAall Statics
b be p s f actual vs At Called Operands)as(Relative & Relations).
unfold ProofBatch0063.Qz124a.modular_helpers in Checked;apply orb_true_iff in Checked as[Heap|Other].
+ intros r out Run _;exact(heap_helper_keeps_cell s out f actual bd als art r Cs Heap Enter Run c).
+ apply memb_in in Other;cbn[map In]in Other;destruct Other as[<-|[<-|[<-|[<-|[<-|[]]]]]].
* pose proof(portable_precompile_keeps_active caller mR args _ ls rt ev C Port Entry Ev
_ _ AtSite)as Current.
apply(invocation_cell_from_stores s _ _ _ als art c Cs Enter).
exact(charge_gas_writes s actual bd als art ev c Cs Current Enter Fr Out).
* exact(modular_buffer_apart s actual vs bd als art c Cs Enter Operands
(Relative _(or_introl eq_refl))).
* exact(modular_copy_apart s actual vs bd als art c Cs Enter Operands
(Relative _(or_introl eq_refl))).
* exact(modular_zero_apart s actual vs bd als art c Cs Enter Operands
(Relative _(or_introl eq_refl))).
*
pose proof(ProofBatch0063.Qz124a.entered_values_length s _ _ vs bd als art _ Cs Lookup(ex_intro _ _ ProofBatch0063.Qz124a.division_decl))as Arity.
destruct vs as[|q[|r[|u[|m[|v[|n[|un[|vn[|extra remaining]]]]]]]]];
cbn[length map]in Arity;try lia.
destruct(apart7_divmnu c scratchStart en Ce Hd(N.le_refl _)HAall Statics
b be p s actual q r u m v n un vn At Called Operands)
as(mw & nw & -> & -> & Order & Pos & Limit & Q & R & Un & Vn).
intros rr t Run _;exact(divmnu_entry_apart c s actual bd als art q r u mw v nw un vn scratchStart Cs Hd Enter Operands
Order Pos Limit Q R Un Vn rr t Run).
- destruct res as[[| | | |ret|tag payload|event]|];first[exact Flow|exact Logic.I].
Qed.
End Qz1cb0.

Module Qz1cb1.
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
Import Qz152a Qz120d Qze1 Qz2e9 Qz55 Qz199 Qz138c Qz37f Qzd7f Qzfc Qzd4.
Definition header_key:=strlit "pre_hdr_buf".
Local Example header_kept:keeps_key header_key(sallow header_key)after_key_startup=true.
Proof. vm_compute;reflexivity. Qed.
Local Opaque evaluate guest_table guestAst.
Theorem evm_initializer_header {F}(s t:state 64 F)ret:
mapped s ->guest_arenas s ->evaluate(function_body guestFn_evm_init,s)=(Some(panSem.Return ret),t) ->
exists hdr hp,FLOOKUP(globals t)header_key=Some(ValWord hdr) /\heap_ptr_at t hp /\
w2n hdr+96<=w2n hp<=w2n heap_limit.
Proof.
intros M A Run;destruct evm_key_prefix_checked as(Checked & Good).
destruct(normal_tail_path _ _ _ _ Checked _ s s t ret(reached_root _ s)Run)as(u & last & Path & At & _ & Tail).
destruct(caller_path_exit_frame _ _ _ _ _ Path _ _ Tail)as(z & Same & Exit);rewrite Run in Same;injection Same as <-.
destruct(before_mark_state _ _ _ _ _ Path)as(c & Prefix & SameGlobals).
destruct(marked_check_sound checkpoint_env checkpoint_env_sound _ [] Good s c None M A (fun k I=>False_rect _ I)Prefix Logic.I)
as(key & fp & sp & (H & _) & Base & Limit & _ & _ & _ & Al & _).
assert(Gu:globals c=globals u)by exact(f_equal snd SameGlobals);rewrite Gu in H.
pose proof(path_code _ _ (proj1 M) _ _ At)as C.
destruct(returning_sequence (allocate_global_bytes evm_key_name 32) _ u last ret eq_refl Tail)as(b & Key & Rest).
destruct(allocate_global_layout u b evm_key_name 32 key C H Limit eq_refl Key)as(Grow & High & _ & G).
set(next:=heap_next key(n2w 32))in *.
destruct(returning_sequence (allocate_global_bytes(strlit "pre_hdr_buf")96) _ b last ret eq_refl Rest)as(y & Header & End).
assert(P:heap_ptr_at b next)by(unfold heap_ptr_at;rewrite G,!FLOOKUP_UPDATE;reflexivity).
destruct(allocate_global_layout b y(strlit "pre_hdr_buf")96 next(eq_trans(evaluate_code_invariant _ _ _ _ Key)C)P High eq_refl Header)as(Grow' & High' & _ & G').
rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;injection End as _ <-.
exists next,(heap_next next(n2w 96));split;[|split].
- change(FLOOKUP(globals(state_frame t))header_key=Some(ValWord next));rewrite Exit;change(FLOOKUP(globals y)header_key=Some(ValWord next));unfold header_key;rewrite G',FLOOKUP_UPDATE;reflexivity.
- change(heap_ptr_at(state_frame t)(heap_next next(n2w 96)));rewrite Exit;change(heap_ptr_at y(heap_next next(n2w 96)));unfold heap_ptr_at;rewrite G',!FLOOKUP_UPDATE;reflexivity.
- lia.
Qed.
Lemma evm_header_global {F}(s t:state 64 F):
mapped s ->guest_arenas s ->evaluate(evm_start,s)=(None,t) ->
exists hdr hp,FLOOKUP(globals t)header_key=Some(ValWord hdr) /\heap_ptr_at t hp /\w2n hdr+96<=w2n hp<=w2n heap_limit.
Proof.
intros M A Run;destruct(ordinary_call_exit _ _ _ _ _ Run Logic.I)as(vs & pc & ls & sh & v & z & Args & Look & Ev & _ & ->).
assert(Fn:FLOOKUP guest_table(strlit "evm_init")=Some([],(function_body guestFn_evm_init,One)))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _(proj1 M)Fn Look)as ->.
exact(evm_initializer_header(set_locals ls(dec_clock s))z v M A Ev).
Qed.
Theorem evm_header_before_block {F}(s t u:state 64 F)p:
mapped s ->guest_arenas s ->evaluate(evm_start,s)=(None,t) ->
reached after_key_startup t p u ->allocates_bs p=true ->
exists hdr,FLOOKUP(globals u)header_key=Some(ValWord hdr) /\allocated_through(w2n hdr+96)(globals u).
Proof.
intros M A Run At Mark;destruct(evm_header_global s t M A Run)as(key & hp & K & H & Fit).
pose proof(eq_trans(evaluate_code_invariant _ _ _ _ Run)(proj1 M))as Ct.
destruct evm_startup_checks as(_ & Obs & Closed & Safe & Pure & Marks & Writes).
exists key;split.
- rewrite(proj2(reached_keeps_key _ _ (stat_closed_g header_key 96 (or_intror(or_intror(or_introl eq_refl)))) _ _ _ _ Ct header_kept At));exact K.
- refine(runtime_heap_floor after_key_startup t(w2n key+96)Ct _ allocates_bs (proj2 block_key_marks) Marks Writes _ p u At Mark).
+ intros q y args Visit Here;pose proof(excluded_reach _ _ (proj1(proj2(proj2 mpt_scratch_checks))) _ _ _ _ Ct Pure Visit)as No.
destruct q;cbn[calls_here]in Here;try contradiction;destruct Here as[-> _];discriminate No.
+ exists hp;exact(conj H Fit).
Qed.

Lemma block_header_spine {F} xs(e u:state 64 F)p:
forallb(fun a=>excludes_site allocates_bs key_startup_callees a && arena_check checkpoint_env a)xs=true ->
mapped e ->guest_arenas e ->allocates_bs p=true ->reached(key_spine xs)e p u ->
exists key,FLOOKUP(globals u)header_key=Some(ValWord key) /\allocated_through(w2n key+96)(globals u).
Proof.
revert e;induction xs as[|a rest IH];intros e Check M A Mark Path.
- destruct(block_key_action_before evm_start after_key_startup e u p(proj1 M)eq_refl Mark Path)as(t & Run & R).
exact(evm_header_before_block e t u p M A Run R Mark).
- cbn[forallb]in Check;apply andb_true_iff in Check as[H Rest];apply andb_true_iff in H as[No Good].
destruct(block_key_action_before a(key_spine rest)e u p(proj1 M)No Mark Path)as(mid & Run & R).
exact(IH mid Rest(mapped_preserved _ _ _ _ Run M)(arena_check_sound checkpoint_env checkpoint_env_sound _ Good e mid None M A Run Logic.I)Mark R).
Qed.
Theorem block_allocation_header {F}(start u:state 64 F)p:
mapped start ->base_addr start=n2w sourceBase ->allocates_bs p=true ->reached Qz1e.entry_call start p u ->
exists key,FLOOKUP(globals u)header_key=Some(ValWord key) /\allocated_through(w2n key+96)(globals u).
Proof.
intros M Base Mark Path;destruct(reach_first _ _ _ _ Path)as[(<- & <-)|(q & t & Edge & Tail)];[discriminate|].
inversion Edge;subst.
match goal with E:Qz81.entry_call _ _ _ _ _ _|-_=>destruct E as(vs & Args & Look & Fuel)end.
cbn[extra.OPT_MMAP]in Args;injection Args as <-.
unfold lookup_code in Look;rewrite(proj1 M),entry_declaration in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
set(en:=set_locals FEMPTY(dec_clock start));change(reached(Seq first_initializer(key_spine key_startup_actions))en p u)in Tail.
destruct(block_key_action_before first_initializer _ en u p(proj1 M)eq_refl Mark Tail)as(mid & Mem & Rest).
exact(block_header_spine key_startup_actions mid u p ltac:(vm_compute;reflexivity)(mapped_preserved _ _ _ _ Mem M)(first_initializer_arenas en mid M Base Mem)Mark Rest).
Qed.
End Qz1cb1.

Module Qz1cb2.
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

Import Qz1c85 Qz1c84 Qz1c82 Qz120d Qz1210 Qz625 Qz450 Qz4 Qz8df Qz41a Qz44f Qzc74 Qz1c6 Qz320 Qz6a3 Qz2e9 Qz199 Qz4fa Qzfc.
Local Opaque guestAst guest_table evaluate.
Import Qz1cb1 Qz152a Qz3ab.
Theorem initialized_tail_header input ctxt s0 k st:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->
reached Qz1e.entry_call (set_clock k s0) initialized_attempt_tail st ->
exists bs,FLOOKUP(globals st)(strlit "bs")=Some(ValWord bs) /\
exists hdr,FLOOKUP(globals st)header_key=Some(ValWord hdr) /\w2n hdr+96<=w2n bs.
Proof.
intros D Site;set(start:=set_clock k s0)in *.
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
set(root:=function_body guestFn_state_init)in *.
destruct(checked_prefix_path _ _ _ _ block_factory_position root _ _ last v (reached_root _ _) Run)
as(u & stop & Path & At & _ & Whole).
pose proof(reached_trans _ _ _ _ _ _ E At)as Creation.
assert(AllocAt:reached Qz1e.entry_call start (allocate_global_bytes(strlit "bs")80) u).
{ eapply reached_child;[exact Creation|apply seq_left_run]. }
destruct(block_allocation_header start u (allocate_global_bytes(strlit "bs")80) M (declaration_base _ _ _ D) eq_refl AllocAt)
as(hdr & Header & bs & Ptr & Low & High).
pose proof(path_code _ _ (proj1 M) _ _ Creation)as Cu.
destruct(returning_sequence (allocate_global_bytes(strlit "bs")80) block_state_fields u stop v eq_refl Whole)
as(mid & Alloc & Init).
destruct(allocate_global_layout u mid _ 80 bs Cu Ptr High eq_refl Alloc)as(_ & _ & _ & Gl).
destruct(caller_path_exit_memory _ _ _ _ _ Path _ _ Whole)as(z & All & Keep).
change(evaluate(root,set_locals ls(dec_clock pre))=(Some(panSem.Return v),z))in All;rewrite Run in All;injection All as <-.
pose proof(f_equal snd Keep)as G;change(globals last=globals stop)in G.
exists bs;change(globals(set_locals(locals pre)last))with(globals last);rewrite G.
split.
- assert(Cm:code mid=guest_table)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Alloc)Cu).
rewrite(run_keeps_key _ _ (proj1 Qzc74.block_pointer_after_init)
(block_state_fields,mid) Cm ltac:(vm_compute;reflexivity) _ _ Init).
cbn[snd];rewrite Gl,FLOOKUP_UPDATE;reflexivity.
- exists hdr;split;[|exact Low].
assert(Member:List.In(header_key,96)statT)by(right;right;left;reflexivity).
assert(Checked:root_keeps block_creation=true)by(vm_compute;reflexivity).
unfold root_keeps in Checked;rewrite forallb_forall in Checked.
rewrite(run_keeps_key _ _ (stat_closed_g _ _ Member)(block_creation,u) Cu
(Checked(header_key,96)Member) _ _ Whole).
exact Header.
Qed.
End Qz1cb2.

Module Qz1cb3.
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
Import alignment.
Import SourceSemantics Parameters.
Import Qz3 Qz5 Qz2c0 Qz3d2 Qz86c Qz63 Qz1e Qz81 Qzd4 Qzde.
Open Scope N_scope.
Import Qz5d5 Qz8b1 Qzf21 Qzf0c Qzf62 Qzd7b Qz6f5 Qz4a.
Import Qz54 Qzf57.
Import Qzf68 Qze3 Qz55 Qz2ac Qz18 Qz23 Qz1c78 Qze93 Qzf26 Qze97 Qze5f.

Import Qz1c79 Qz195f Qz378 Qz616 Qz1210 Qz1232 Qz473 Qz31e Qz1212 Qz1213 Qz3ab Qze1 Qz159 Qz1218.

Local Opaque evaluate guest_table.
Definition portable_interval_frame {F}(head:state 64 F)(floor a:word 64):Prop:=
forall site s args ls rt p f actual als art,
reached (function_body guestFn_frame_start) head site s ->
calls_here site (strlit "run_precompile") args ->
Qz81.entry_call s (strlit "run_precompile") args precompile_dispatch ls rt ->
let en:=set_locals ls(dec_clock s) in
reached precompile_dispatch en p en ->calls_here p f actual ->
portable_precompile f=true ->
Qz81.entry_call en f actual (Qz1212.bodyof f) als art ->
let entry:=set_locals als(dec_clock en) in
code entry=guest_table ->memory_globals entry=memory_globals head ->
(forall z y sh xs tail,
reached (Qz1212.bodyof f) entry (DecCall y sh(strlit "alloc")xs tail) z ->
exists hp,heap_ptr_at z hp /\ w2n floor<=w2n hp<=scratchStart) ->
invocation_cell_post a en (Qz1212.bodyof f) als.

Lemma portable_interval_word {F}(head:state 64 F)floor a:
code head=guest_table ->allocated_through (w2n floor)(globals head) ->
portable_interval_frame head floor a -> precompile_word_at head a.
Proof.
intros C Init Keep site s args ls rt r t Reach Here Call Same Run Flow.
pose proof(path_code _ _ C _ _ Reach)as Code.
set(en:=set_locals ls(dec_clock s))in *.
refine(dispatch_keeps_assertion en t r (word_points_to a(memory s a)) Code _ Run Flow _);[|reflexivity].
intros p z f actual bd als art _ At Called Name Enter addr Eq.
change(addr=a)in Eq;subst addr.
pose proof(portable_call_origin en z p f actual Code At Called Name)as Origin;subst z.
pose proof(Qz1218.entry_body en f actual bd als art Code Enter)as ->.
refine(Keep site s args ls rt p f actual als art Reach Here Call At Called Name Enter Code Same _).
intros z y sh xs tail Visit.
refine(reached_precompile_heap_fits (set_locals als(dec_clock en)) z f _ y sh xs tail Name Code _ Visit).
change(allocated_through (w2n floor)(globals s)).
assert(G:globals s=globals head)by exact(f_equal snd Same);rewrite G.
exact Init.
Qed.
End Qz1cb3.

Module Qz1cb4.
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
Import alignment.
Import SourceSemantics Parameters.
Import Qz3 Qz5 Qz2c0 Qz3d2 Qz86c Qz63 Qz1e Qz81 Qzd4 Qzde.
Open Scope N_scope.
Import Qz5d5 Qz8b1 Qzf21 Qzf0c Qzf62 Qzd7b Qz6f5 Qz4a.
Import Qz54 Qzf57.
Import Qzf68 Qze3 Qz55 Qz2ac Qz18 Qz23 Qz1c78 Qze93 Qzf26 Qze97 Qze5f.

Import Qz1c79 Qz195f Qz378 Qz616 Qz1210 Qz1232 Qz473 Qz31e Qz1212 Qz1213 Qz3ab Qze1 Qz159 Qz1218.


Import Qz1c7d Qz44f Qz1024 Qz1244 Qz1c81 Qz1245.
Local Opaque evaluate.
Import Qz120d Qz17c.
Import Qz1c82.

Import Qz1c86 Qz876 Qz6ad Qzc74 Qz32a.
Import Qz1c87 Qz1c8b Qz1960 Qz17a.
Import Qz1c8e.
Import Qz1c8f Qz17b Qzaf9 Qzafc.
Import Qz1c94 Qz1c95.
Import Qz1c96 Qz1c9b.
Import Qz1c9e Qz1c9c Qz121d.
Import Qz1c9f Qz1ca2 Qz1214.
Import Qz1ca9 Qz1ca8 Qz1968.
Import Qz1cb0 Qz122e Qz1cb2 Qz1cb1 Qz1c88 Qz1cac.
Import Qz1cb3.

Local Lemma remaining_cases name: List.In name after_bls ->
name=kzg_root \/ List.In name bn_roots \/ name=p256_root \/ name=recovery_root \/ name=pR \/ name=mR.
Proof.
unfold after_bls,kzg_root,bn_roots,p256_root,recovery_root,pR,mR.
cbn[List.map List.In];intuition congruence.
Qed.

(* This proof uses only the opcode's initialized prefix. The protected
   word may belong to any of the live tables, including their arrays. *)
Theorem initialized_interval_word input ctxt s0 k f s head child bs hp a:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->
let start:=set_clock k s0 in
reached Qz1e.entry_call start (function_body f) s ->
(f=guestFn_op_staticcall \/ f=guestFn_op_delegatecall) ->
reached (function_body f) s (function_body guestFn_frame_start) head ->
active_child head child -> frame_record child ->
FLOOKUP(globals head)(strlit "bs")=Some(ValWord bs) ->
heap_ptr_at head hp ->w2n hp<=scratchStart ->
w2n bs<=w2n a ->w2n a+8<=w2n hp ->precompile_word_at head a.
Proof.
intros D start Site Kind Reach ActiveHead Fr Name Ptr High Above Bound.
assert(C:code start=guest_table)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct Qz1c87.quiet_after_init as(Closed & Init & Static & Delegate & K).
assert(Bad:before_cut tail_marker Qz1c87.gas_pop Qz1c87.before_gas (function_body f)=false)
by(destruct Kind as[->| ->];assumption).
destruct(reached_cut _ _ _ Closed _ _ _ _ C Init Bad Site)as(q & st & Q & InitAt & Path).
pose proof(reached_selected tail_marker _ _ _ _ C InitAt Q)as Member.
rewrite unique_initialized_tail in Member;destruct Member as[<-|[]].
destruct(initialized_tail_late input ctxt s0 k st D InitAt)as(base & Bs & Front & Rooms).
pose proof(path_code _ _ C _ _ InitAt)as Cs.
pose proof(reached_trans _ _ _ _ _ _ Path Reach)as ToHead.
pose proof(reached_trans _ _ _ _ _ _ Site Reach)as Root.
rewrite(proj2(reached_keeps_key _ _ (proj1 block_pointer_after_init) _ _ _ _ Cs
(proj2 block_pointer_after_init)ToHead))in Name.
rewrite Bs in Name;injection Name as <-.
assert(HeadRooms:late_rooms head (w2n a)).
{ refine(late_rooms_reached _ _ _ head _ _ Cs K ToHead Rooms _);lia. }
refine(portable_interval_word head hp a (path_code _ _ C _ _ Root)
(ex_intro _ hp (conj Ptr (conj (N.le_refl _) High))) _).
intros site u args ls rt p name actual als art Visit Here Dispatch entry At Called Family Enter handler Code Same Floor.
assert(G:globals entry=globals head)by exact(f_equal snd Same).
assert(A:active_child entry child)by(unfold active_child;rewrite G;exact ActiveHead).
assert(Below:w2n a<w2n child)by(destruct Fr as(L & _);lia).
assert(HR:late_rooms handler (w2n a))by(unfold late_rooms;change(globals handler)with(globals entry);rewrite G;exact HeadRooms).
assert(Caller:reached Qz1e.entry_call start p entry).
{ eapply reached_trans;[exact Site|];eapply reached_trans;[exact Reach|].
exact(reached_trans _ _ _ _ _ _ (reached_child _ _ _ _ _ _ Visit
(call_child site u _ args _ ls rt Here Dispatch)) At). }
assert(Mark:portable_precompile_call p=true).
{ destruct p;cbn[calls_here]in Called;try contradiction;destruct Called as[-> _];exact Family. }
destruct(installed_precompile_caller_workspaces input ctxt s0 k p entry D Caller Mark)as(M & _ & Gsha).
destruct(decide(name=strlit "pre_sha256"))as[->|Different].
{ assert(B:Qz1212.bodyof(strlit "pre_sha256")=function_body guestFn_pre_sha256)by(vm_compute;reflexivity).
rewrite B in Enter,Floor |- *.
refine(pre_sha_older entry actual als art child _ (w2n hp) M Gsha Enter A Fr Below ltac:(lia) _ Floor).
all:lia. }
destruct(decide(name=strlit "pre_ripemd160"))as[->|OtherName].
{ assert(Actual:reached Qz1e.entry_call start (function_body guestFn_frame_start) head).
{ exact(reached_trans _ _ _ _ _ _ Site Reach). }
destruct(reached_ripe_workspace input ctxt s0 k _ head D Actual)as(h & x & pad & RG).
destruct(late_rooms_rmd head _ h x pad HeadRooms RG)as(H & X & Ppad).
assert(Ge:rmd_globals entry h x pad)by(unfold rmd_globals;rewrite G;exact RG).
assert(B:Qz1212.bodyof(strlit "pre_ripemd160")=function_body guestFn_pre_ripemd160)by(vm_compute;reflexivity).
rewrite B in Enter,Floor |- *.
refine(pre_rmd_older entry actual als art child _ (w2n hp) h x pad Code Ge Enter A Fr Below H X Ppad _ Floor).
lia. }
destruct(decide(name=strlit "pre_blake2f"))as[->|NoBlake].
{ assert(Full:table_writes_separate (Qz1212.bodyof b2R) handler a).
{ refine(blake_separated entry actual als art child a Code Enter A Fr Below ltac:(lia) HR _).
intros y sh xs tail' z VisitZ;destruct(Floor z y sh xs tail' VisitZ)as(ptr & Look & Range);exists ptr;split;[exact Look|lia]. }
intros res final Eval _;exact(run_memory_cell _ handler _ Code Full (Qz1212.bodyof b2R,handler)
(reached_root _ _)(checked_callee entry _ _ _ _ _ (proj1 M) Enter)res final Eval). }
destruct(after_hash_cases name Family NoBlake OtherName Different)as[ClosedCase|Remaining].
2: {
assert(FrontA:w2n sponge_frontier<=w2n a)by lia.
destruct(digit_order_in_attempt input ctxt s0 k st _ head D InitAt ToHead)as(ws & digitBase & Ws & Bs' & Fit).
rewrite (proj2(reached_keeps_key _ _ (proj1 block_pointer_after_init) _ _ _ _ Cs
(proj2 block_pointer_after_init)ToHead)) in Bs'.
rewrite Bs in Bs';injection Bs' as <-.
assert(W:FLOOKUP(globals entry)(strlit "u256_ws")=Some(ValWord ws))by(rewrite G;exact Ws).
assert(Alloc:forall y sh xs tail' z,
reached (Qz1212.bodyof name) handler (DecCall y sh(strlit "alloc")xs tail') z ->
exists ptr,heap_ptr_at z ptr /\w2n a+8<=w2n ptr<=scratchStart).
{ intros y sh xs tail' z VisitZ;destruct(Floor z y sh xs tail' VisitZ)as(ptr & Look & Range);exists ptr;split;[exact Look|lia]. }
destruct(remaining_cases name Remaining)as[->|[InBn|[->|[->|[->| ->]]]]].
- exact(kzg_older_checked kzg_contract kzg_in entry actual als art child a (proj1 kzg_check) kzg_fall M Gsha FrontA Enter A Fr Below Alloc).
- pose proof(bn_addmul_apart entry name actual als art child a InBn (proj1 M) Enter A Fr Below Alloc)as Full.
intros res final Eval _;exact(run_memory_cell _ handler _ Code Full (Qz1212.bodyof name,handler)
(reached_root _ _)(checked_callee entry _ _ _ _ _ (proj1 M) Enter)res final Eval).
- exact(p256_older entry actual als art child a ws M W ltac:(lia) ltac:(lia) Enter A Fr Below Alloc).
- destruct(initialized_precompile_heap_and_sponge input ctxt s0 k p entry D Caller Mark)as(_ & Layout).
exact(recovery_older entry actual als art child a ws Layout FrontA M W ltac:(lia) ltac:(lia) Enter A Fr Below Alloc).
- refine(pairing_older entry actual als art child a (proj1 M) Enter A Fr Below Alloc _).
intros sub z VisitZ;apply(initialized_bn_workspaces input ctxt s0 k p entry D Caller Mark sub z).
exact(reached_trans _ _ _ _ _ _ (reached_child _ _ _ _ _ _ (reached_root p entry)
(call_child p entry _ actual _ als art Called Enter)) VisitZ).
- destruct(initialized_tail_header input ctxt s0 k st D InitAt)as(headerBase & Bs' & hdr & Header & Limit).
rewrite Bs in Bs';injection Bs' as <-.
assert(MemberH:List.In(header_key,96)statT)by(right;right;left;reflexivity).
unfold root_keeps in K;rewrite forallb_forall in K.
assert(Hh:FLOOKUP(globals head)header_key=Some(ValWord hdr)).
{ rewrite(proj2(reached_keeps_key _ _ (stat_closed_g _ _ MemberH) _ _ _ _ Cs (K _ MemberH) ToHead));exact Header. }
refine(modexp_older entry actual als art child a (proj1 M) Enter A Fr Below Alloc _).
intros key span v [Eq|[]] V;injection Eq as <- <-.
change(FLOOKUP(globals handler)header_key=Some(ValWord v))in V.
assert(HG:globals handler=globals head)by exact(f_equal snd Same);rewrite HG in V.
rewrite Hh in V;injection V as <-;unfold apart_span;lia. }
assert(Full:table_writes_separate (Qz1212.bodyof name) handler a).
{ refine(closed_above entry name actual als art child a ClosedCase Family Code Enter A Fr Below _).
intros y sh xs tail' z VisitZ;destruct(Floor z y sh xs tail' VisitZ)as(ptr & Look & Range);exists ptr;split;[exact Look|lia]. }
intros res final Eval _;exact(run_memory_cell _ handler _ Code Full (Qz1212.bodyof name,handler)
(reached_root _ _)(checked_callee entry _ _ _ _ _ (proj1 M) Enter)res final Eval).
Qed.
End Qz1cb4.

Module Qz1cb5.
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
Import Qzc Qz10 Qz3 Qz5 Qz4bf Qz4c4 Qz8c Qz7.
Open Scope N_scope.
Import Qz1 Qz18 Qzd4 Qzd3 Qz149 Qzde Qz3b9 Qz6ff Qz4ef.
Import Qz415 Qz16d Qz51 Qz50 Qz68 Qz1c Qz42.
Import Qz712 Qz1ca Qz1d2 Qz4d Qz8f Qz81 Qz5c Qz1cb.
Import Qz86c Qze4a Qz1d1 Qze0 Qzfc Qz2e9 Qz55 Qz56 Qz4ee Qz2c0 Qz3d2 Qzf7 Qz1c7 Qz67 Qz175 Qz3b5 Qz320 Qze4b Qz173.
Import Qze4c.
Import alignment.
Import Qze4d Qzd81 Qzd80 Qze1 Qz2ac Qze3 Qz63 Qz6f5 Qzd7b Qz14a Qz23 Qz4a Qz2c4 Qz49e Qz2c2 Qze4a Qz1e Qz3de Qz81.
Import SourceSemantics Parameters.
Import Qze4e Qze49.
Import Qz4e7 Qze4f Qzdbb Qzdb3 Qz159 Qz4e8.
Import Qz2b5 Qzf2 Qze91 Qze43 Qze93 Qze99 Qze50 Qzf01 Qzf52 Qzf53 Qzf21 Qzef6 Qzf0c Qzdbc Qzf55 Qz17c ProtectedGlobal Qzc08 Qzc06 Qze96 Qzebc.
Import Qzf62 Qzf26 Qzf61 Qzf65 Qz2c5.
Import Qzf56 Qzf57 Qze5f.
Import Qz1b59 Qz1c6b Qz1310 Qz12fe.
Import Qz1c72 Qz1c73 Qz1300.
Import Qz1c75 Qz1c76 Qz44f Qz1c78 Qz3c9.
Theorem indexed_quiet_generic_interval input ctxt s0 k s t ev rec tail bs pl rows n bo arr tx log builder rootmsg fence first a b:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->
let start:=set_clock k s0 in reached Qz1e.entry_call start begin_generic s ->
FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->guest_arenas s ->child_arena s rec ->separated_records ev rec tail ->
lookup_handles s bs pl rows n bo arr tx log builder rootmsg fence first ->linked_driver_memory s bs pl rows n bo arr tx log builder rootmsg fence first ev a b ->
evaluate(begin_generic,s)=(Some(panSem.Return(ValWord(n2w 1))),t) ->
quiet_generic_arguments s ->
w2n sponge_frontier<=w2n bs ->
exists head child cr,
reached begin_generic s(function_body guestFn_frame_start)head /\
frame_record child /\scratchStart<=w2n cr /\w2n cr+104<=w2n child /\
lookup_handles head bs pl rows n bo arr tx log builder rootmsg fence first /\
linked_frame_state head child cr bs pl rows n bo arr tx log builder rootmsg fence first a b /\
((forall hp,heap_ptr_at head hp ->w2n hp<=scratchStart ->
forall addr,w2n bs<=w2n addr ->w2n addr+8<=w2n hp ->precompile_word_at head addr) ->
indexed_driver_live t bs pl rows n bo arr tx log builder rootmsg fence first).
Proof.
intros D start Site Ev Arenas Ar Geo Ix G Run Q Floor.
destruct(indexed_quiet_generic_stack input ctxt s0 k s t ev rec tail bs pl rows n bo arr tx log builder rootmsg fence first a b
D Site Ev Arenas Ar Geo Ix G Run Q)
as(head & last & out & child & cr & R & Fr & Sep & Low & Gap & Ih & Live & Quiet & Body & End & St & Finish).
exists head,child,cr;split;[exact R|split;[exact Fr|split;[exact Low|split;[exact Gap|split;[exact Ih|split;[exact Live|]]]]]].
intro Calls;apply Finish.
pose proof(reached_trans _ _ _ _ _ _ Site R)as At.
apply(start_interval_lookup input ctxt s0 k head last out bs pl rows n bo arr tx log builder rootmsg fence first
D At Ih Floor Body).
intros hp Ptr Roof addr Above Below.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
destruct(proj1 Live)as(Active & Cur & Empty & _).
refine(quiet_start_word_at head last child cr out addr (path_mapped _ _ _ _ M At)
Empty Active Cur Fr Gap _ Quiet (Calls hp Ptr Roof addr Above Below) Body).
destruct Fr as(Base & Fit & _);change(w2n child+280<=2965299200)in Fit.
split.
- intros i I Eq;assert(i<=192)by(destruct I as[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]];lia).
subst addr;rewrite frame_slot_offset in Below by(change(dimword 64)with 18446744073709551616;lia);lia.
- intro Eq;subst addr;rewrite frame_slot_offset in Below by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
End Qz1cb5.

Module Qz1cb6.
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
Import Qzc Qz10 Qz3 Qz5 Qz4bf Qz4c4 Qz8c Qz7.
Open Scope N_scope.
Import Qz1 Qz18 Qzd4 Qzd3 Qz149 Qzde Qz3b9 Qz6ff Qz4ef.
Import Qz415 Qz16d Qz51 Qz50 Qz68 Qz1c Qz42.
Import Qz712 Qz1ca Qz1d2 Qz4d Qz8f Qz81 Qz5c Qz1cb.
Import Qz86c Qze4a Qz1d1 Qze0 Qzfc Qz2e9 Qz55 Qz56 Qz4ee Qz2c0 Qz3d2 Qzf7 Qz1c7 Qz67 Qz175 Qz3b5 Qz320 Qze4b Qz173.
Import Qze4c.
Import alignment.
Import Qze4d Qzd81 Qzd80 Qze1 Qz2ac Qze3 Qz63 Qz6f5 Qzd7b Qz14a Qz23 Qz4a Qz2c4 Qz49e Qz2c2 Qze4a Qz1e Qz3de Qz81.
Import SourceSemantics Parameters.
Import Qze4e Qze49.
Import Qz4e7 Qze4f Qzdbb Qzdb3 Qz159 Qz4e8.
Import Qz2b5 Qzf2 Qze91 Qze43 Qze93 Qze99 Qze50 Qzf01 Qzf52 Qzf53 Qzf21 Qzef6 Qzf0c Qzdbc Qzf55 Qz17c ProtectedGlobal Qzc08 Qzc06 Qze96 Qzebc.
Import Qzf62 Qzf26 Qzf61 Qzf65 Qz2c5.
Import Qzf56 Qzf57 Qze5f.
Import Qz1b59 Qz1c6b Qz1310 Qz12fe.
Import Qz1c72 Qz1c73 Qz1300.
Import Qz1c75 Qz1c76 Qz44f Qz1c78 Qz3c9.
Import Qz1cb4 Qz1cb5.

(* Covers both an immediately stopped child and a continuing child. *)
Theorem indexed_quiet_generic_live input ctxt s0 k f caller s t ev rec tail bs pl rows n bo arr tx log builder rootmsg fence first a b:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->
let start:=set_clock k s0 in reached Qz1e.entry_call start (function_body f) caller ->
(f=guestFn_op_staticcall \/ f=guestFn_op_delegatecall) ->
reached (function_body f) caller begin_generic s ->
FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->guest_arenas s ->child_arena s rec ->separated_records ev rec tail ->
lookup_handles s bs pl rows n bo arr tx log builder rootmsg fence first ->linked_driver_memory s bs pl rows n bo arr tx log builder rootmsg fence first ev a b ->
evaluate(begin_generic,s)=(Some(panSem.Return(ValWord(n2w 1))),t) ->
quiet_generic_arguments s ->
w2n sponge_frontier<=w2n bs ->
indexed_driver_live t bs pl rows n bo arr tx log builder rootmsg fence first.
Proof.
intros D start Site Kind Into Ev Arenas Ar Geo Ix G Run Q Floor.
destruct(indexed_quiet_generic_interval input ctxt s0 k s t ev rec tail bs pl rows n bo arr tx log builder rootmsg fence first a b
D (reached_trans _ _ _ _ _ _ Site Into) Ev Arenas Ar Geo Ix G Run Q Floor)
as(head & child & cr & R & Fr & Low & Gap & Ih & Live & Finish).
apply Finish;intros hp Ptr High addr Above Below.
destruct Live as((Active & _) & Tables & _).
destruct Tables as(h & old & fresh & warm & _ & _ & _ & _ & _ & _ & _ & _ & Name & _).
exact(initialized_interval_word input ctxt s0 k f caller head child bs hp addr D Site Kind
(reached_trans _ _ _ _ _ _ Into R) Active Fr Name Ptr High Above Below).
Qed.
End Qz1cb6.

Module Qz1cb7.
Import Qzdf5 Qze19 Qzd65.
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
Import Qzdda Qz455 Qz31e Qz319 Qz2f2 Qz197 Qzc54 Qzcee Qzd14 Qz8e9 Qz8d7 Qzd13.
Import alignment.
Import Qzddb.
Import Qzde3 Qzde4 Qzcdb.
Import Qzd66.
Import Qze1b Qzdf5 Qzcee Qzd14 Qze2c Qzd0e Qz621 Qz670.
Import Qzef6 Qzeed Qz6f5 Qze99 Qzebc Qzde Qze31.
Import Qz1c54.
Import Qz187b.
Theorem reached_witness_scratch_child_rows {scope:prog 64} input ctxt s0 k sys dispatch en last lower bs child hp sp a b rv:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start(function_body guestFn_process_unchecked_system_transaction)sys ->
reached(function_body guestFn_process_unchecked_system_transaction)sys scope dispatch ->reached scope dispatch after_block_read en ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
FLOOKUP(globals en)(strlit "bs")=Some(ValWord bs) ->heap_ptr_at en hp ->w2n hp<=w2n heap_limit ->w2n sponge_frontier<=w2n bs ->
w2n bs<=w2n(table_address a) ->w2n bs<=w2n(table_address b) ->frame_record child ->
FLOOKUP(globals en)(strlit "scratch_ptr")=Some(ValWord sp) ->w2n sp<=w2n child ->
child_access_rows en hp child a b ->evaluate(after_block_read,en)=(Some(panSem.Return rv),last) ->lower<=clock last ->
child_access_rows last hp child a b.
Proof.
intros D start Sys Active Site U P Bs Heap Limit Floor LA LB Fr Sp Cap (Pa & Pb & Wa & Wb & Ra & Rb & Apart & Ca & Cb) Run Time.
pose proof(reached_trans _ _ _ _ _ _ Active Site)as W;pose proof(reached_trans _ _ _ _ _ _ Sys W)as Root.
destruct(initialized_system_nibble_order input ctxt s0 k sys after_block_read en D Sys W)as(owner & nib & B & Nib & Nlo);rewrite Bs in B;injection B as <-.
assert(C:code start=guest_table)by exact(evaluate_decls_functions _ guestAst s0 D).
assert(Preserve:forall r,w2n bs<=w2n(table_address r) ->truncate_row en hp r ->truncate_row last hp r).
{ intros r Low R;apply(truncate_row_segments en last hp r R(proj1(evaluate_invariants _ _ _ _ Run))(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Run))))).
pose proof R as((Base & Width & Wide & Rep) & _).
pose proof Rep as(_ & _ & _ & _ & _ & pos & next & live & slots & Lay & _).
pose proof Lay as((HR & NR & OR) & KL & KN & _).
intros base len addr Seg (Lo & Hi);pose proof(reusable_table_contents_segments en hp _ _ _ _ Rep Base Wide base len Seg)as(_ & _ & End).
assert(BsLo:w2n bs<=w2n addr)by(destruct Seg as[(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]];lia).
apply(witness_word_kept en last addr rv (path_code _ _ C _ _ Root));[|exact Run].
exact(initialized_witness_word input ctxt s0 k en last hp nib addr lower rv D Root Heap Limit ltac:(lia) Nib ltac:(lia)ltac:(lia) U P Run Time). }
assert(Slots:forall f,f=168 \/f=176 ->load_table(memory last)child f=load_table(memory en)child f).
{ intros f Fld;unfold load_table;f_equal.
assert(High:scratchStart<=w2n(child+n2w f)%w)by(destruct Fr as(Low & End & _);change(w2n child+280<=2965299200)in End;rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;destruct Fld as[->| ->];lia);lia).
pose proof Ra as((Base & Width & Wide & Rep) & _).
destruct(reusable_table_contents_segments en hp _ _ _ _ Rep Base Wide (table_address a)88 (or_introl(conj eq_refl eq_refl)))as(_ & _ & Fit).
apply(reached_witness_high_cell input ctxt s0 k en last rv nib _ hp sp lower D Root High Heap Limit Sp);[|exact U|exact P|exact Time|exact Nib|change(w2n hp<=scratchStart)in Limit;lia|exact Run].
destruct Fr as(Low & End & _);change(w2n child+280<=2965299200)in End;rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;destruct Fld as[->| ->];lia);lia. }
unfold child_access_rows;rewrite !Slots by auto;exact(conj Pa(conj Pb(conj Wa(conj Wb(conj(Preserve a LA Ra)(conj(Preserve b LB Rb)(conj Apart(conj Ca Cb)))))))).
Qed.
End Qz1cb7.

Module Qz1cb8.
Import Qzdf5 Qze19 Qzd65.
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
Import Qzdda Qz455 Qz31e Qz319 Qz2f2 Qz197 Qzc54 Qzcee Qzd14 Qz8e9 Qz8d7 Qzd13.
Import alignment.
Import Qzddb.
Import Qzde3 Qzde4 Qzcdb.
Import Qzd66.
Import Qze1b Qzdf5 Qzcee Qzd14 Qze2c Qzd0e Qz621 Qz670.
Import Qz12ad Qze97 Qz1281 Qz1280 Qz127e Qzf19.
Import Qz1282 Qz129a Qz12af Qz12b2.
Import Qz1c54 Qz185d Qz1c55 Qzf79.
Local Opaque guestAst guest_table evaluate.
Import Qz4f8 Qz334 Qz3ab Qz1c52.
Import Qzf18 Qz12cb Qzf01 Qzef6 Qzf0c Qzde.
Import Qz187b Qz1cb7.
Theorem reached_initialized_block_access_rows {scope:prog 64} input ctxt s0 k sys dispatch st last target rv child floor a b sp lower bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start(function_body guestFn_process_unchecked_system_transaction)sys ->
reached(function_body guestFn_process_unchecked_system_transaction)sys scope dispatch ->reached scope dispatch block_lookup_tail st ->
runtime_message_tables st bs pl rows n bo arr tx log builder msg fence first ->has_word st(strlit "addr")target ->
FLOOKUP(globals st)(strlit "scratch_ptr")=Some(ValWord sp) ->w2n sp<=w2n child ->
frame_record child ->child_access_rows st floor child a b ->child_message_links st child msg ->
w2n bs<=w2n(table_address a) ->w2n bs<=w2n(table_address b) ->w2n sponge_frontier<=w2n bs ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
lower<=clock(snd(evaluate(function_body guestFn_process_unchecked_system_transaction,sys))) ->
evaluate(block_lookup_tail,st)=(Some(panSem.Return rv),last) ->exists next,child_access_rows last next child a b.
Proof.
intros D start Sys Active Site Tables Key Sp Cap Fr Rows Links LA LB Floor U P Cut Run.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions (set_structs ctxt(sourceInitialState input)) guestAst s0 D)|exact(declaration_domain guestAst (set_structs ctxt(sourceInitialState input)) s0 D)]).
pose proof(path_mapped _ _ _ _ (path_mapped _ _ _ _ (path_mapped _ _ _ _ M Sys) Active) Site)as Ms.
destruct(block_lookup_frame_reached_read _ _ st last target rv Site (proj1 Ms) Key Run)as[Eq|(en & fin & before & done_ & v & AtMark & Entry & K & Mark & Next & _ & AtW & Read & Exit)].
- exists floor;exact(child_access_rows_frame st last _ _ _ _ Eq Rows).
- pose proof(runtime_msg_state_frame st en _ _ _ _ _ _ _ _ _ _ _ _ Entry Tables)as Re.
assert(Me:mapped en)by(change(mapped(state_frame en));rewrite Entry;exact Ms).
pose proof(child_message_links_frame st en _ _ (f_equal (@memory _ _) Entry) Links)as Le.
destruct(rebase_child_rows en bs pl rows n bo arr tx log builder msg fence first child floor a b Re (child_access_rows_frame st en _ _ _ _ Entry Rows)(proj1 Le)(proj2 Le))as(hp & Hp & Al & Hi & Reb).
pose proof(block_read_mark_child_rows en fin bs pl rows n bo arr tx log builder msg fence first hp child a b target v Me Re Hp Fr Reb (proj1 Le)(proj2 Le) K Mark)as Rf.
assert(Initial:allocated_through(w2n hp)(globals en))by(exists hp;exact(conj Hp(conj(N.le_refl _)Hi))).
destruct(credit_check_sound _ (unrelated_heap_floor (w2n hp)) _ (floor_reads_sound (w2n hp)) (function_body guestFn_record_pre_state_read) ltac:(vm_compute;reflexivity) en fin _ Me Initial Mark Logic.I)as(h & H & Bound & Fit).
assert(Hb:heap_ptr_at before h)by(change(heap_ptr_at(state_frame before)h);rewrite Next;exact H).
destruct(block_read_mark_layout en fin bs pl rows n bo arr tx log builder msg fence first v Re Me Mark)as(Gl & _).
assert(G:forall k,List.In k setter_layout_keys ->FLOOKUP(globals before)k=FLOOKUP(globals st)k).
{ intros key In;change(FLOOKUP(globals(state_frame before))key=FLOOKUP(globals(state_frame st))key);rewrite Next,<-Entry;exact(Gl key In). }
pose proof Tables as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & BG & _).
assert(S:FLOOKUP(globals before)(strlit "scratch_ptr")=Some(ValWord sp))by(rewrite G;[exact Sp|unfold setter_layout_keys;cbn[List.map List.In];tauto]).
pose proof(reached_return_time _ _ _ _ (reached_trans _ _ _ _ _ _ Active AtW))as Time;rewrite Read in Time;cbn[snd]in Time.
pose proof(reached_witness_scratch_child_rows input ctxt s0 k sys dispatch before done_ lower bs child h sp a b rv D Sys Active AtW U P (eq_trans(G _ (or_introl eq_refl)) BG) Hb Fit Floor LA LB Fr S Cap (child_access_rows_frame fin before _ _ _ _ Next (child_rows_raise_bound fin hp h child a b Rf Bound)) Read ltac:(lia))as Done.
exists h;exact(child_access_rows_frame done_ last _ _ _ _ Exit Done).
Qed.
End Qz1cb8.

Module Qz1cb9.
Import Qzdf5 Qze19 Qzd65.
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
Import Qzdda Qz455 Qz31e Qz319 Qz2f2 Qz197 Qzc54 Qzcee Qzd14 Qz8e9 Qz8d7 Qzd13.
Import alignment.
Import Qzddb.
Import Qzde3 Qzde4 Qzcdb.
Import Qze1a Qze1b Qzddc Qzdf7 Qzcda Qzcbf Qzcca Qzde6 Qzdef.
Import Qz679.
Import Qzd66.
Import Qze31 Qzdf5 Qze32 Qze3f Qz621.
Import Qze41 Qzd0e Qzde Qzef6 Qzf0c Qz1283 Qz1284 Qzf01 Qz1285 Qzf1c Qz1286 Qzf18.
Import Qze97 Qze99 Qz8f2 Qz1287 Qz1280 Qz127e Qzf19.
Import Qz1282 Qze1c.
Import Qz1281 Qz1295.
Import Qz1296 Qz1297 Qz1299.
Import Qz12b4 Qz129a Qz12b3 Qz12b8.
Import Qz12ba Qz12bb Qz128a.
Import Qz12bc Qz1288 Qz12be Qzf79.
Local Opaque guestAst guest_table evaluate.
Import Qz12bf Qzf18 Qz12cb Qzf01 Qzef6 Qzf0c Qzde.
Import Qz187b Qz1cb8.
Theorem reached_optional_account_access_rows {scope:prog 64} input ctxt s0 k sys en mark after result target rv child floor a b sp lower bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start(function_body guestFn_process_unchecked_system_transaction)sys ->
reached(function_body guestFn_process_unchecked_system_transaction)sys scope en ->
reached scope en (after_account_mark(function_body guestFn_get_account_optional))after ->
runtime_message_tables mark bs pl rows n bo arr tx log builder msg fence first ->account_key_phase true mark tx target ->
mapped mark ->has_word mark(strlit "addr")target ->evaluate(mark_read_call 8 "addr",mark)=(None,after) ->
FLOOKUP(globals mark)(strlit "scratch_ptr")=Some(ValWord sp) ->w2n sp<=w2n child ->frame_record child ->child_message_links mark child msg ->child_access_rows mark floor child a b ->w2n bs<=w2n(table_address a) ->w2n bs<=w2n(table_address b) ->w2n sponge_frontier<=w2n bs ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
lower<=clock(snd(evaluate(function_body guestFn_process_unchecked_system_transaction,sys))) ->
evaluate(after_account_mark(function_body guestFn_get_account_optional),after)=(Some(panSem.Return rv),result) ->
exists next,child_access_rows result next child a b.
Proof.
intros D start Sys Active After R Phase M Key Mark Sp Cap Fr Links Rows LA LB Floor U P Time Tail.
pose proof(account_mark_step true mark after bs pl rows n bo arr tx log builder msg fence first target R Phase M Key Mark)as(Ra & Next).
destruct(rebase_child_rows mark bs pl rows n bo arr tx log builder msg fence first child floor a b R Rows (proj1 Links)(proj2 Links))as(h & H & Al & Lim & Rm0).
set(row:=Build_record_table 8 20 24 32).
pose proof(transaction_read_mark_child_rows mark after bs pl rows n bo arr tx log builder msg fence first h child a b row target "addr" M R H Fr Rm0 (proj1 Links)(proj2 Links)(or_introl eq_refl) Key Mark)as RowA.
pose proof(transaction_mark_links mark after bs pl rows n bo arr tx log builder msg fence first row "addr" target child R (or_introl eq_refl) M Key Mark Fr Links)as LinkA.
pose proof(transaction_read_mark_layout mark after bs pl rows n bo arr tx log builder msg fence first (Build_record_table 8 20 24 32) "addr" target R (or_introl eq_refl) M Key Mark)as G1.
assert(Slot:List.In(strlit "scratch_ptr")setter_layout_keys)by(unfold setter_layout_keys;cbn[List.map List.In];tauto).
assert(Ka:has_word after(strlit "addr")target)by(destruct(returning_local_call mark after None _ _ Mark)as(pc & ls & sh & v & fin & En & Ev & Eq & Names);unfold has_word;rewrite Names;exact Key).
assert(Ms:mapped start)by(split;[exact(evaluate_decls_functions (set_structs ctxt(sourceInitialState input)) guestAst s0 D)|exact(Qz23.declaration_domain guestAst (set_structs ctxt(sourceInitialState input)) s0 D)]).
pose proof(path_mapped _ _ _ _ (path_mapped _ _ _ _ (path_mapped _ _ _ _ Ms Sys) Active) After)as Ma.
destruct(optional_mark_branches _ _ after result target rv After (proj1 Ma) Ka Tail)as[Hit|(m & z & last & v & K2 & Fm & Write & Where & Read & Final)].
- exists h;exact(child_access_rows_frame after result _ _ _ _ Hit RowA).
- assert(M2:mapped m)by(change(mapped(state_frame m));rewrite Fm;exact Ma).
pose proof(runtime_msg_state_frame after m _ _ _ _ _ _ _ _ _ _ _ _ Fm Ra)as Rm.
destruct(account_mark_step false m z bs pl rows n bo arr tx log builder msg fence first target Rm (account_key_phase_frame false after m tx target Fm (Next eq_refl)) M2 K2 Write)as(Rz & _).
pose proof(child_message_links_frame after m _ _ (f_equal (@memory _ _) Fm) LinkA)as Lm.
destruct(rebase_child_rows m bs pl rows n bo arr tx log builder msg fence first child h a b Rm (child_access_rows_frame after m _ _ _ _ Fm RowA) (proj1 Lm)(proj2 Lm))as(hm & Hm & Am & Fitm & Rm').
pose proof(transaction_read_mark_child_rows m z bs pl rows n bo arr tx log builder msg fence first hm child a b row target "addr" M2 Rm Hm Fr Rm' (proj1 Lm)(proj2 Lm)(or_introl eq_refl) K2 Write)as RowZ.
pose proof(transaction_mark_links m z bs pl rows n bo arr tx log builder msg fence first row "addr" target child Rm (or_introl eq_refl) M2 K2 Write Fr Lm)as Lz.
pose proof(transaction_read_mark_layout m z bs pl rows n bo arr tx log builder msg fence first (Build_record_table 8 20 24 32) "addr" target Rm (or_introl eq_refl) M2 K2 Write)as G2.
assert(Sz:FLOOKUP(globals z)(strlit "scratch_ptr")=Some(ValWord sp)).
{ rewrite G2 by exact Slot;change(FLOOKUP(globals(state_frame m))(strlit "scratch_ptr")=Some(ValWord sp));rewrite Fm;change(FLOOKUP(globals after)(strlit "scratch_ptr")=Some(ValWord sp));rewrite G1 by exact Slot;exact Sp. }
assert(K3:has_word z(strlit "addr")target)by(destruct(returning_local_call m z None _ _ Write)as(pc & ls & sh & w & fin & En & Ev & Eq & Names);unfold has_word;rewrite Names;exact K2).
destruct(reached_initialized_block_access_rows input ctxt s0 k sys en z last target v child hm a b sp lower bs pl rows n bo arr tx log builder msg fence first D Sys Active Where Rz K3 Sz Cap Fr RowZ Lz LA LB Floor U P Time Read)as(next & RowsT).
exists next;exact(child_access_rows_frame last result _ _ _ _ Final RowsT).
Qed.
End Qz1cb9.

Module Qz1cba.
Import Qzdf5 Qze19 Qzd65.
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
Import Qzdda Qz455 Qz31e Qz319 Qz2f2 Qz197 Qzc54 Qzcee Qzd14 Qz8e9 Qz8d7 Qzd13.
Import alignment.
Import Qzddb.
Import Qzde3 Qzde4 Qzcdb.
Import Qzd66.
Import Qze1b Qzdf5 Qzcee Qzd14 Qze2c Qzd0e Qz621 Qz670.
Import Qz12ad Qze97 Qz1281 Qz1280 Qz127e Qzf19.
Import Qz1282 Qz129a Qz12af Qz12b2.
Import Qz1c54 Qz185d Qz1c55 Qzf79.
Local Opaque guestAst guest_table evaluate.
Import Qz4f8 Qz334 Qz3ab Qz1c52.
Import Qz187b.
Theorem reached_initialized_block_lookup_fenced_cell {scope:prog 64} input ctxt s0 k sys en st last target rv addr lower bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start (function_body guestFn_process_unchecked_system_transaction)sys ->
reached(function_body guestFn_process_unchecked_system_transaction)sys scope en ->reached scope en block_lookup_tail st ->
runtime_message_tables st bs pl rows n bo arr tx log builder msg fence first ->has_word st(strlit "addr")target ->
w2n fence<=w2n addr ->w2n addr+8<=w2n first ->w2n sponge_frontier<=w2n bs ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
lower<=clock(snd(evaluate(function_body guestFn_process_unchecked_system_transaction,sys))) ->
evaluate(block_lookup_tail,st)=(Some(panSem.Return rv),last) ->memory last addr=memory st addr.
Proof.
intros D start Sys Active Site Tables Key Low End Floor U P Cut Run.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions (set_structs ctxt(sourceInitialState input)) guestAst s0 D)|exact(declaration_domain guestAst (set_structs ctxt(sourceInitialState input)) s0 D)]).
pose proof(reached_trans _ _ _ _ _ _ Sys Active)as Root.
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Root Site))as Ms.
destruct(block_lookup_frame_reached_read _ _ st last target rv Site (proj1 Ms) Key Run)
as[Eq|(m & fin & before & done_ & v & AtMark & Entry & K & Mark & Next & _ & AtW & Read & Exit)].
- exact(f_equal(fun s=>memory s addr)Eq).
- pose proof(runtime_msg_state_frame st m _ _ _ _ _ _ _ _ _ _ _ _ Entry Tables)as Re.
assert(Me:mapped m)by(change(mapped(state_frame m));rewrite Entry;exact Ms).
pose proof(block_read_mark_owned m fin bs pl rows n bo arr tx log builder msg fence first v Re Me Mark fence (w2n first-w2n fence) addr (or_intror(conj eq_refl eq_refl)) ltac:(unfold contained_word;lia))as MarkHigh.
destruct(block_read_mark_layout m fin bs pl rows n bo arr tx log builder msg fence first v Re Me Mark)as(Gl & _).
assert(G:forall k,List.In k setter_layout_keys ->FLOOKUP(globals before)k=FLOOKUP(globals st)k).
{ intros key In;change(FLOOKUP(globals(state_frame before))key=FLOOKUP(globals(state_frame st))key);rewrite Next,<-Entry;exact(Gl key In). }
pose proof(reached_trans _ _ _ _ _ _ Active AtW)as Wsys.
destruct(initialized_system_nibble_order input ctxt s0 k sys after_block_read before D Sys Wsys)as(owner & nib & B & Nib & Nlo).
pose proof Tables as(hp & old & fresh & warm & Hp & Al & Lim & BsFit & TxFit & F0 & F1 & First & BG & _).
rewrite(G (strlit "bs") (or_introl eq_refl)),BG in B;injection B as <-.
pose proof(reached_return_time _ _ _ _ Wsys)as Time;rewrite Read in Time;cbn[snd]in Time.
assert(Initial:allocated_through(w2n first)(globals m)).
{ exists hp;split;[change(heap_ptr_at(state_frame m)hp);rewrite Entry;exact Hp|lia]. }
destruct(credit_check_sound _ (unrelated_heap_floor (w2n first)) _ (floor_reads_sound (w2n first)) (function_body guestFn_record_pre_state_read) ltac:(vm_compute;reflexivity) m fin _ Me Initial Mark Logic.I)as(h & H & Bound & Fit).
assert(Hb:heap_ptr_at before h)by(change(heap_ptr_at(state_frame before)h);rewrite Next;exact H).
pose proof(reached_trans _ _ _ _ _ _ Root AtW)as All.
assert(W:memory done_ addr=memory before addr).
{ apply(witness_word_kept before done_ addr rv (path_code _ _ (proj1 M) _ _ All));[|exact Read].
apply(initialized_witness_word input ctxt s0 k before done_ h nib addr lower rv D All Hb Fit);assumption || lia. }
change(memory(state_frame last)addr=memory(state_frame st)addr);rewrite Exit,<-Entry;change(memory done_ addr=memory m addr).
rewrite W;change(memory(state_frame before)addr=memory m addr);rewrite Next;exact MarkHigh.
Qed.
End Qz1cba.

Module Qz1cbb.
Import Qzdf5 Qze19 Qzd65.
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
Import Qzdda Qz455 Qz31e Qz319 Qz2f2 Qz197 Qzc54 Qzcee Qzd14 Qz8e9 Qz8d7 Qzd13.
Import alignment.
Import Qzddb.
Import Qzde3 Qzde4 Qzcdb.
Import Qze1a Qze1b Qzddc Qzdf7 Qzcda Qzcbf Qzcca Qzde6 Qzdef.
Import Qz679.
Import Qzd66.
Import Qze31 Qzdf5 Qze32 Qze3f Qz621.
Import Qze41 Qzd0e Qzde Qzef6 Qzf0c Qz1283 Qz1284 Qzf01 Qz1285 Qzf1c Qz1286 Qzf18.
Import Qze97 Qze99 Qz8f2 Qz1287 Qz1280 Qz127e Qzf19.
Import Qz1282 Qze1c.
Import Qz1281 Qz1295.
Import Qz1296 Qz1297 Qz1299.
Import Qz12b4 Qz129a Qz12b3 Qz12b8.
Import Qz12ba Qz12bb Qz128a.
Import Qz12bc Qz1288 Qz12be Qzf79.
Local Opaque guestAst guest_table evaluate.
Import Qz12bf Qz12ca.
Import Qz187b Qz1cba.
Theorem reached_optional_account_fenced_cell {scope:prog 64} input ctxt s0 k sys en mark after result target rv addr lower bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start(function_body guestFn_process_unchecked_system_transaction)sys ->
reached(function_body guestFn_process_unchecked_system_transaction)sys scope en ->
reached scope en (after_account_mark(function_body guestFn_get_account_optional))after ->
runtime_message_tables mark bs pl rows n bo arr tx log builder msg fence first ->account_key_phase true mark tx target ->
mapped mark ->has_word mark(strlit "addr")target ->evaluate(mark_read_call 8 "addr",mark)=(None,after) ->
w2n fence<=w2n addr ->w2n addr+8<=w2n first ->w2n sponge_frontier<=w2n bs ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
lower<=clock(snd(evaluate(function_body guestFn_process_unchecked_system_transaction,sys))) ->
evaluate(after_account_mark(function_body guestFn_get_account_optional),after)=(Some(panSem.Return rv),result) ->
memory result addr=memory mark addr.
Proof.
intros D start Sys Active After R Phase M Key Mark Low End Floor U P Time Tail.
pose proof(account_mark_step true mark after bs pl rows n bo arr tx log builder msg fence first target R Phase M Key Mark)as(Ra & Next).
pose proof(transaction_read_mark_owned mark after bs pl rows n bo arr tx log builder msg fence first (Build_record_table 8 20 24 32) "addr" target R (or_introl eq_refl) M Key Mark fence (w2n first-w2n fence) addr (or_intror(conj eq_refl eq_refl)) ltac:(unfold contained_word;lia))as H1.
assert(Ka:has_word after(strlit "addr")target)by(destruct(returning_local_call mark after None _ _ Mark)as(pc & ls & sh & v & fin & En & Ev & Eq & Names);unfold has_word;rewrite Names;exact Key).
assert(Ms:mapped start)by(split;[exact(evaluate_decls_functions (set_structs ctxt(sourceInitialState input)) guestAst s0 D)|exact(Qz23.declaration_domain guestAst (set_structs ctxt(sourceInitialState input)) s0 D)]).
pose proof(path_mapped _ _ _ _ (path_mapped _ _ _ _ (path_mapped _ _ _ _ Ms Sys) Active) After)as Ma.
destruct(optional_mark_branches _ _ after result target rv After (proj1 Ma) Ka Tail)as[Hit|(m & z & last & v & K2 & Fm & Write & Where & Read & Final)].
- rewrite <-H1;exact(f_equal(fun s=>memory s addr)Hit).
- assert(M2:mapped m)by(change(mapped(state_frame m));rewrite Fm;exact Ma).
pose proof(runtime_msg_state_frame after m _ _ _ _ _ _ _ _ _ _ _ _ Fm Ra)as Rm.
destruct(account_mark_step false m z bs pl rows n bo arr tx log builder msg fence first target Rm (account_key_phase_frame false after m tx target Fm (Next eq_refl)) M2 K2 Write)as(Rz & _).
pose proof(transaction_read_mark_owned m z bs pl rows n bo arr tx log builder msg fence first (Build_record_table 8 20 24 32) "addr" target Rm (or_introl eq_refl) M2 K2 Write fence (w2n first-w2n fence) addr (or_intror(conj eq_refl eq_refl)) ltac:(unfold contained_word;lia))as H2.
assert(K3:has_word z(strlit "addr")target)by(destruct(returning_local_call m z None _ _ Write)as(pc & ls & sh & w & fin & En & Ev & Eq & Names);unfold has_word;rewrite Names;exact K2).
pose proof(reached_initialized_block_lookup_fenced_cell input ctxt s0 k sys en z last target v addr lower bs pl rows n bo arr tx log builder msg fence first D Sys Active Where Rz K3 Low End Floor U P Time Read)as Hb.
rewrite <-H1;change(memory(state_frame result)addr=memory(state_frame after)addr);rewrite Final,<-Fm;change(memory last addr=memory m addr);now rewrite Hb,H2.
Qed.
End Qz1cbb.

Module Qz1cbc.
Import Qzdf5 Qze19 Qzd65.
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
Import Qzdda Qz455 Qz31e Qz319 Qz2f2 Qz197 Qzc54 Qzcee Qzd14 Qz8e9 Qz8d7 Qzd13.
Import alignment.
Import Qzddb.
Import Qzde3 Qzde4 Qzcdb.
Import Qze1a Qze1b Qzddc Qzdf7 Qzcda Qzcbf Qzcca Qzde6 Qzdef.
Import Qz679.
Import Qzd66.
Import Qze31 Qzdf5 Qze32 Qze3f Qz621.
Import Qze41 Qzd0e Qzde Qzef6 Qzf0c Qz1283 Qz1284 Qzf01 Qz1285 Qzf1c Qz1286 Qzf18.
Import Qze97 Qze99 Qz8f2 Qz1287 Qz1280 Qz127e Qzf19.
Import Qz1282 Qze1c.
Import Qz1281 Qz1295.
Import Qz1296 Qz1297 Qz1299.
Import Qz12b4 Qz129a Qz12b3 Qz12b8.
Import Qz12ba Qz12bb Qz128a.
Import Qz12bc Qz1288 Qz12be Qzf79.
Local Opaque guestAst guest_table evaluate.
Import Qz12bf Qz12c0 Qz12c2 Qze3f.
Import Qzef6 Qzf0c Qz12c9 Qz12cb Qzf01 Qz6f5 Qzde Qz1285 Qzf18.
Lemma ordered_region_links {F}(s t:state 64 F)child msg (fence first:word 64):
frame_record child ->w2n fence<=w2n msg ->w2n msg+176<=w2n first ->
(forall a,w2n child<=w2n a ->memory t a=memory s a) ->
(forall a,w2n fence<=w2n a ->w2n a+8<=w2n first ->memory t a=memory s a) ->
child_message_links s child msg ->child_message_links t child msg.
Proof.
intros(Hi & Fit & Al) Lo End Above Below Links.
assert(C:forall i,i<280 ->load_table(memory t)child i=load_table(memory s)child i).
{ intros i Small;unfold load_table;f_equal;apply Above;rewrite frame_slot_offset by(change(w2n child+280<=2965299200)in Fit;change(dimword 64)with 18446744073709551616;lia);lia. }
assert(B:forall i,i+8<=176 ->load_table(memory t)msg i=load_table(memory s)msg i).
{ intros i Small;unfold load_table;f_equal;apply Below;rewrite frame_slot_offset by(pose proof(w2n_lt first);lia);lia. }
unfold child_message_links in *;rewrite !C,!B by lia;exact Links.
Qed.
Import Qz187b Qz1cb9 Qz1c57 Qz1cbb.
Theorem reached_initialized_ext_access_rows {scope:prog 64} input ctxt s0 k sys en ex ef target value child floor a b sp lower bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
reached Qz1e.entry_call start main sys ->reached main sys scope en ->reached scope en(function_body guestFn_ext_code_of)ex ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n bs ->
lookup_indexes ex bs pl rows n bo arr tx log builder msg fence first ->storage_key_order bs tx ->has_word ex(strlit "addr")target ->lookup_key ex bs tx target ->
FLOOKUP(globals ex)(strlit "scratch_ptr")=Some(ValWord sp) ->w2n sp<=w2n child ->frame_record child ->child_message_links ex child msg ->child_access_rows ex floor child a b ->w2n bs<=w2n(table_address a) ->w2n bs<=w2n(table_address b) ->
evaluate(function_body guestFn_ext_code_of,ex)=(Some(panSem.Return value),ef) ->exists next,child_access_rows ef next child a b.
Proof.
intros D start main Sys Active Sub U P Time Floor Ix Order Key Mode Sp Cap Fr Links Rows LA LB Run.
set(buf:=block_key_address bs).
pose proof(reached_trans _ _ _ _ _ _ Active Sub)as Site.
pose proof Ix as(Tables & C & A & Bidx).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions (set_structs ctxt(sourceInitialState input)) guestAst s0 D)|exact(Qz23.declaration_domain guestAst (set_structs ctxt(sourceInitialState input)) s0 D)]).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys Site))as Me.
destruct(ext_return_code_link _ _ ex ef target value (reached_root _ _) (proj1 Me) Key Run)
as(mark & after & result & rv & lookup & codefin & cv & Addr & Entry & Mark & After & Tail & Visit & Code & CodeAddr & Exit & Matched & _ & _ & Memory & _).
assert(Rm:runtime_message_tables mark bs pl rows n bo arr tx log builder msg fence first)by(eapply runtime_msg_state_frame;[exact Entry|exact Tables]).
assert(Mm:mapped mark)by(change(mapped(state_frame mark));rewrite Entry;exact Me).
pose proof(account_read_mark_keeps_code_cache mark after bs pl rows n bo arr tx log builder msg fence first buf (Build_record_table 8 20 24 32) "addr" target Rm (linked_cache_state_frame ex mark _ _ Entry C) (or_introl eq_refl) eq_refl Mm Addr Mark)as Ca.
pose proof(optional_account_indexes input ctxt s0 k sys ex mark after result rv target lower bs pl rows n bo arr tx log builder msg fence first D Sys Site U P Time Floor Ix Order Mode Entry Addr Mark Ca After Tail)as(Rr & Cr & Ir).
assert(Phase:account_key_phase true mark tx target).
{ apply(account_key_phase_frame true ex mark tx target Entry);destruct Mode as[(Hi & Fit)|(H & _)];[left;auto|right;exact H]. }
assert(Sm:FLOOKUP(globals mark)(strlit "scratch_ptr")=Some(ValWord sp))by(change(FLOOKUP(globals(state_frame mark))(strlit "scratch_ptr")=Some(ValWord sp));now rewrite Entry).
pose proof(child_message_links_frame ex mark _ _ (f_equal (@memory _ _)Entry)Links)as Lm.
destruct(reached_optional_account_access_rows input ctxt s0 k sys en mark after result target rv child floor a b sp lower bs pl rows n bo arr tx log builder msg fence first D Sys Active (reached_trans _ _ _ _ _ _ Sub After) Rm Phase Mm Addr Mark Sm Cap Fr Lm (child_access_rows_frame ex mark _ _ _ _ Entry Rows) LA LB Floor U P Time Tail)as(hr & RowR).
pose proof Rr as(hp & old & fresh & warm & H & Al & Hi & BsFit & TxFit & Fence & Msg & First & BG & _).
destruct(Memory hp Me H Hi)as(next & Hn & Span & Ts & Dom & Byte & Old).
pose proof(reached_trans _ _ _ _ _ _ Site Visit)as Lookup;pose proof(reached_trans _ _ _ _ _ _ Sys Lookup)as Root.
pose proof(reached_code_heap_alignment start lookup next M (declaration_base _ _ _ D) Root Hn)as An.
destruct(initialized_system_key_address input ctxt s0 k sys _ lookup D Sys Lookup)as(owner & BsL & Buf).
pose proof Tables as(h0 & o & f & w & _ & _ & _ & _ & _ & _ & _ & _ & B0 & _).
assert(B:FLOOKUP(globals lookup)(strlit "bs")=FLOOKUP(globals ex)(strlit "bs"))by(exact(proj2(reached_keeps_key _ _ (proj1 Qz8eb.block_pointer_after_init) (function_body guestFn_ext_code_of) ex _ lookup (proj1 Me) eq_refl Visit))).
rewrite B,B0 in BsL;injection BsL as <-.
assert(Rk:runtime_message_tables lookup bs pl rows n bo arr tx log builder msg fence first)by(eapply(runtime_message_frame result lookup _ _ _ _ _ _ _ _ _ _ _ _ hp next Rr H Hn An Span);try assumption;now rewrite B,B0,BG).
assert(Lr:child_message_links result child msg).
{ apply(ordered_region_links mark result child msg fence first Fr Fence Msg);[| |exact Lm].
- intros cell Bound;apply(reached_optional_account_high_cell input ctxt s0 k sys en mark after result target rv cell sp lower bs pl rows n bo arr tx log builder msg fence first D Sys Active (reached_trans _ _ _ _ _ _ Sub After) Rm Phase Mm Addr Mark Sm ltac:(lia) ltac:(pose proof(proj1 Fr);lia) U P Time Tail).
- intros cell Lo End;exact(reached_optional_account_fenced_cell input ctxt s0 k sys en mark after result target rv cell lower bs pl rows n bo arr tx log builder msg fence first D Sys Active (reached_trans _ _ _ _ _ _ Sub After) Rm Phase Mm Addr Mark Lo End Floor U P Time Tail). }
destruct(rebase_child_rows result bs pl rows n bo arr tx log builder msg fence first child hr a b Rr RowR(proj1 Lr)(proj2 Lr))as(h' & H' & _ & _ & Reb).
assert(Eq:hp=h')by(unfold heap_ptr_at in H,H';rewrite H in H';now injection H');subst h'.
assert(Above:forall cell,scratchStart<=w2n cell ->memory lookup cell=memory result cell)by(intros cell High;exact(matched_account_return_mark input ctxt s0 k _ ex result lookup cell D (reached_trans _ _ _ _ _ _ Sys Site) Matched High)).
pose proof(child_rows_heap_scratch_frame result lookup hp child a b Reb Fr Dom Byte Old Above)as RowsK.
assert(Lk:child_message_links lookup child msg).
{ apply(ordered_region_links result lookup child msg fence first Fr Fence Msg);[| |exact Lr];intros;[apply Above;pose proof(proj1 Fr);lia|apply Old;lia]. }
destruct(runtime_code_child_rows lookup codefin bs pl rows n bo arr tx log builder msg fence first cv hp child a b (path_mapped _ _ _ _ M Root) Rk Buf (proj1 Order)(proj2 Order)Fr RowsK Lk Code)as(stop & RowsF).
exists stop;exact(child_access_rows_frame codefin ef _ _ _ _ Exit RowsF).
Qed.
End Qz1cbc.

Module Qz1cbd.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz81 Qz1e Qz18 Qz8c3 Qz6a4 Qz6a5 Qz676 Qz515 Qz159 Qz4f Qz54 Qz184 Qz1 Qz670 Qz672 Qz4a Qzd4.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz64a Qz5ae Qz50e Qz66f Qz5b7 Qz640 Qz63e Qz5ad.
Import Qz16b Qz158 Qz873 Qz874 Qz50 Qz5b2 Qz5b6 Qz5b0 Qz189 Qz54b.
Import lemmas.
Import Qz679 Qz1c6 Qz384 Qz67 Qz15a Qz5b0.
Import panLang.
Import Qz8d5 Qz672 Qz662 Qz17c Qz8d6.
Import Parameters.
Import alignment.
Import Qz3ba Qz3b8 Qz8cc Qz8d7 Qz8d8 Qz3b7 Qz8c5.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import Qz8dd Qz670 Qz66f.
Import Qz150 Qz173 Qzcde Qzaa1 Qz4f5 Qz55 Qze1 Qz2ac Qz16a Qza9f Qz3b5 Qzef Qz906.
Local Abbreviation getcode:=(function_body guestFn_get_code).
Import Qzcdf Qzc01 Qz9d.
Import Qzceb Qzce5.
Import Qzded Qzad2.
Import Qzdee.
Import Qzddb Qzdef Qzdf0 Qzd64 Qz8f2.
Import Qzdf1 Qzd5d.
Import Qz127b Qz3e3 Qz5f8.
Import Qze99 Qz127d Qzf19 Qz1288 Qze97.
Import Qz12ca Qzd65.
Theorem runtime_get_code_fenced {F}(s t:state 64 F) bs pl rows n bo arr tx log builder msg fence first ret:
let buf:=block_key_address bs in let R:=fun u=>runtime_message_tables u bs pl rows n bo arr tx log builder msg fence first in
R s ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->
mapped s ->FLOOKUP(globals s)(strlit "sk_buf")=Some(ValWord buf) ->
evaluate(getcode,s)=(Some(panSem.Return ret),t) ->
forall a,w2n fence<=w2n a ->w2n a+8<=w2n first ->memory t a=memory s a.
Proof.
intros buf R Tables Lo Floor M Buf Run a Low End.
pose proof Tables as(hp & old & fresh & warm & Ptr & Al & Lim & BsFit & TxFit & Fence & Msg & First & _).
assert(Bound:w2n buf+64<=w2n heap_limit)by lia.
destruct(reached_read_prefix _ (arithmetic_reader_sound 8) _ _ _ (proj1 get_code_read_prefix) s t ret (proj1 M) Run)
as[Data|(en & last & At & Body & Before & Final)].
- exact(f_equal(fun pair=>fst pair a) Data).
- pose proof(path_mapped _ _ _ _ M At)as Me.
assert(Ge:globals en=globals s)by exact(f_equal snd Before).
assert(Re:R en).
{ refine(runtime_message_frame s en _ _ _ _ _ _ _ _ _ _ _ _ hp hp Tables Ptr _ Al (conj (N.le_refl _) Lim) _ _ _ _ _).
- unfold heap_ptr_at;now rewrite Ge.
- now rewrite Ge.
- now rewrite Ge.
- rewrite(proj2 Me);exact(eq_sym(proj2 M)).
- exact(reached_byte_order _ _ _ _ At).
- intros x _;exact(f_equal(fun pair=>fst pair x)Before). }
rewrite(proj1 code_insert_suffix)in Body.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Body)as(vs & b & ls & rt & val & z & last' & A & L & Make & Tail & Close).
destruct(shaped_one val (returning_bind_shape _ _ _ _ _ _ _ _ _ _ _ _ _ Body A L Make))as[key ->].
assert(Fn:FLOOKUP guest_table(strlit "sk_make")=Some([(strlit "addr",One);(strlit "key",One)],(function_body guestFn_sk_make,One)))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 Me) Fn L)as ->.

lazymatch type of Make with evaluate(_,?entry)=_=>
assert(Sk:FLOOKUP(globals entry)(strlit "sk_buf")=Some(ValWord buf))by(change(FLOOKUP(globals en)(strlit "sk_buf")=Some(ValWord buf));rewrite Ge;exact Buf);
pose proof(storage_key_result entry z buf (ValWord key)(proj1 Me) Sk ltac:(pose proof(w2n_lt heap_limit);lia) Make)as Id;assert(EqualKey:key=buf)by(now injection Id);
destruct(storage_key_range entry z buf (ValWord key)(proj1 Me) Sk ltac:(pose proof(w2n_lt heap_limit);lia) Make)as(Gz & Around);
assert(Rentry:R entry)by(eapply (runtime_msg_state_frame en entry);[reflexivity|exact Re]);
pose proof(runtime_storage_key_frame entry z bs pl rows n bo arr tx log builder msg fence first Rentry Lo Floor Gz (proj1(evaluate_invariants _ _ _ _ Make)) (proj1(proj2(proj2(evaluate_invariants _ _ _ _ Make)))) Around)as Rz end.

lazymatch type of Tail with evaluate(_,?bound)=_=>set(u:=bound)in * end.
destruct(returning_sequence (mark_read_call 40 "k") _ _ _ _ eq_refl Tail)as(mid & Write & Last).
assert(Mu:mapped u)by exact(mapped_preserved _ _ _ _ Make Me).
assert(Key:has_word u(strlit "k")buf)by(rewrite <-EqualKey;unfold u;apply bind_same).
pose proof(mapped_preserved _ _ _ _ Write Mu)as Mm;pose proof(mapped_preserved _ _ _ _ Run M)as Mt.
pose proof(arithmetic_read_only_sound _ (arithmetic_reader_sound 8) after_code_insert (proj2 code_insert_suffix) _ _ _ (proj1 Mm) Last)as LastData.
assert(All:memory_globals t=memory_globals mid)by(rewrite Final,Close;exact LastData).
pose proof(f_equal fst All:memory t=memory mid)as Mem;pose proof(f_equal snd All:globals t=globals mid)as Gl.
assert(Ru:R u)by(eapply (runtime_msg_state_frame z u);[unfold u;reflexivity|exact Rz]).
assert(Member:List.In code_row tx_rows)by(unfold tx_rows;cbn[List.In];tauto).
rewrite Mem,(transaction_read_mark_owned u mid bs pl rows n bo arr tx log builder msg fence first code_row "k" buf Ru Member Mu Key Write fence (w2n first-w2n fence) a (or_intror(conj eq_refl eq_refl)) ltac:(unfold contained_word;lia)).
change(memory z a=memory s a);rewrite(Around a ltac:(right;lia));exact(f_equal(fun pair=>fst pair a)Before).
Qed.
End Qz1cbd.

Module Qz1cbe.
Import Qzdf5 Qze19 Qzd65.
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
Import Qzdda Qz455 Qz31e Qz319 Qz2f2 Qz197 Qzc54 Qzcee Qzd14 Qz8e9 Qz8d7 Qzd13.
Import alignment.
Import Qzddb.
Import Qzde3 Qzde4 Qzcdb.
Import Qze1a Qze1b Qzddc Qzdf7 Qzcda Qzcbf Qzcca Qzde6 Qzdef.
Import Qz679.
Import Qzd66.
Import Qze31 Qzdf5 Qze32 Qze3f Qz621.
Import Qze41 Qzd0e Qzde Qzef6 Qzf0c Qz1283 Qz1284 Qzf01 Qz1285 Qzf1c Qz1286 Qzf18.
Import Qze97 Qze99 Qz8f2 Qz1287 Qz1280 Qz127e Qzf19.
Import Qz1282 Qze1c.
Import Qz1281 Qz1295.
Import Qz1296 Qz1297 Qz1299.
Import Qz12b4 Qz129a Qz12b3 Qz12b8.
Import Qz12ba Qz12bb Qz128a.
Import Qz12bc Qz1288 Qz12be Qzf79.
Local Opaque guestAst guest_table evaluate.
Import Qz12bf Qz12c0 Qz12c2 Qze3f.
Import Qz1cbd.
Import Qz187b Qz1cbb.
Theorem reached_initialized_ext_fenced_cell {scope:prog 64} input ctxt s0 k sys en ex ef target value addr lower bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
reached Qz1e.entry_call start main sys ->reached main sys scope en ->reached scope en(function_body guestFn_ext_code_of)ex ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n bs ->
lookup_indexes ex bs pl rows n bo arr tx log builder msg fence first ->storage_key_order bs tx ->has_word ex(strlit "addr")target ->lookup_key ex bs tx target ->
w2n fence<=w2n addr ->w2n addr+8<=w2n first ->
evaluate(function_body guestFn_ext_code_of,ex)=(Some(panSem.Return value),ef) ->memory ef addr=memory ex addr.
Proof.
intros D start main Sys Active Sub U P Time Floor Ix Order Key Mode Low End Run.
set(buf:=block_key_address bs).
pose proof(reached_trans _ _ _ _ _ _ Active Sub)as Site.
pose proof Ix as(Tables & C & A & Bidx).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions (set_structs ctxt(sourceInitialState input)) guestAst s0 D)|exact(Qz23.declaration_domain guestAst (set_structs ctxt(sourceInitialState input)) s0 D)]).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys Site))as Me.
destruct(ext_return_code_link _ _ ex ef target value (reached_root _ _) (proj1 Me) Key Run)
as(mark & after & result & rv & lookup & codefin & cv & Addr & Entry & Mark & After & Tail & Visit & Code & CodeAddr & Exit & Matched & _ & _ & Memory & _).
assert(Rm:runtime_message_tables mark bs pl rows n bo arr tx log builder msg fence first)by(eapply runtime_msg_state_frame;[exact Entry|exact Tables]).
assert(Mm:mapped mark)by(change(mapped(state_frame mark));rewrite Entry;exact Me).
pose proof(account_read_mark_keeps_code_cache mark after bs pl rows n bo arr tx log builder msg fence first buf (Build_record_table 8 20 24 32) "addr" target Rm (linked_cache_state_frame ex mark _ _ Entry C) (or_introl eq_refl) eq_refl Mm Addr Mark)as Ca.
pose proof(optional_account_indexes input ctxt s0 k sys ex mark after result rv target lower bs pl rows n bo arr tx log builder msg fence first D Sys Site U P Time Floor Ix Order Mode Entry Addr Mark Ca After Tail)as(Rr & Cr & Ir).
assert(Phase:account_key_phase true mark tx target).
{ apply(account_key_phase_frame true ex mark tx target Entry);destruct Mode as[(Hi & Fit)|(H & _)];[left;auto|right;exact H]. }
pose proof(reached_optional_account_fenced_cell input ctxt s0 k sys en mark after result target rv addr lower bs pl rows n bo arr tx log builder msg fence first D Sys Active (reached_trans _ _ _ _ _ _ Sub After) Rm Phase Mm Addr Mark Low End Floor U P Time Tail)as Hr.
pose proof Rr as(hp & old & fresh & warm & H & Al & Hi & BsFit & TxFit & Fence & Msg & First & BG & _).
destruct(Memory hp Me H Hi)as(next & Hn & Span & Ts & Dom & Byte & Old).
assert(Hk:memory lookup addr=memory result addr)by(apply Old;lia).
pose proof(reached_trans _ _ _ _ _ _ Site Visit)as Lookup;pose proof(reached_trans _ _ _ _ _ _ Sys Lookup)as Root.
pose proof(reached_code_heap_alignment start lookup next M (declaration_base _ _ _ D) Root Hn)as An.
destruct(initialized_system_key_address input ctxt s0 k sys _ lookup D Sys Lookup)as(owner & BsL & Buf).
pose proof Tables as(h & o & f & w & _ & _ & _ & _ & _ & _ & _ & _ & B0 & _).
assert(B:FLOOKUP(globals lookup)(strlit "bs")=FLOOKUP(globals ex)(strlit "bs"))by(exact(proj2(reached_keeps_key _ _ (proj1 Qz8eb.block_pointer_after_init) (function_body guestFn_ext_code_of) ex _ lookup (proj1 Me) eq_refl Visit))).
rewrite B,B0 in BsL;injection BsL as <-.
assert(Rk:runtime_message_tables lookup bs pl rows n bo arr tx log builder msg fence first)by(eapply(runtime_message_frame result lookup _ _ _ _ _ _ _ _ _ _ _ _ hp next Rr H Hn An Span);try assumption;now rewrite B,B0,BG).
pose proof(runtime_get_code_fenced lookup codefin bs pl rows n bo arr tx log builder msg fence first cv Rk (proj1 Order)(proj2 Order)(path_mapped _ _ _ _ M Root) Buf Code addr Low End)as Hf.
change(memory(state_frame ef)addr=memory(state_frame ex)addr);rewrite Exit,<-Entry;change(memory codefin addr=memory mark addr);now rewrite Hf,Hk,Hr.
Qed.
End Qz1cbe.

Module Qz1cbf.
Import Qzdf5 Qze19 Qzd65.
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
Import Qzdda Qz455 Qz31e Qz319 Qz2f2 Qz197 Qzc54 Qzcee Qzd14 Qz8e9 Qz8d7 Qzd13.
Import alignment.
Import Qzddb.
Import Qzde3 Qzde4 Qzcdb.
Import Qze1a Qze1b Qzddc Qzdf7 Qzcda Qzcbf Qzcca Qzde6 Qzdef.
Import Qz679.
Import Qzd66.
Import Qze31 Qzdf5 Qze32 Qze3f Qz621.
Import Qze41 Qzd0e Qzde Qzef6 Qzf0c Qz1283 Qz1284 Qzf01 Qz1285 Qzf1c Qz1286 Qzf18.
Import Qze97 Qze99 Qz8f2 Qz1287 Qz1280 Qz127e Qzf19.
Import Qz1282 Qze1c.
Import Qz1281 Qz1295.
Import Qz1296 Qz1297 Qz1299.
Import Qz12b4 Qz129a Qz12b3 Qz12b8.
Import Qz12ba Qz12bb Qz128a.
Import Qz12bc Qz1288 Qz12be Qzf79.
Local Opaque guestAst guest_table evaluate.
Import Qz12bf Qz12c0 Qz12c2 Qze3f.
Import Qz187b Qz1c57.
Theorem reached_initialized_ext_high_cell {scope:prog 64} input ctxt s0 k sys en ex ef target value addr sp lower bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
reached Qz1e.entry_call start main sys ->reached main sys scope en ->reached scope en(function_body guestFn_ext_code_of)ex ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n bs ->
lookup_indexes ex bs pl rows n bo arr tx log builder msg fence first ->storage_key_order bs tx ->has_word ex(strlit "addr")target ->lookup_key ex bs tx target ->
FLOOKUP(globals ex)(strlit "scratch_ptr")=Some(ValWord sp) ->w2n sp<=w2n addr ->scratchStart<=w2n addr ->
evaluate(function_body guestFn_ext_code_of,ex)=(Some(panSem.Return value),ef) ->memory ef addr=memory ex addr.
Proof.
intros D start main Sys Active Sub U P Time Floor Ix Order Key Mode Sp Cap High Run.
set(buf:=block_key_address bs).
pose proof(reached_trans _ _ _ _ _ _ Active Sub)as Site.
pose proof Ix as(Tables & C & A & Bidx).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions (set_structs ctxt(sourceInitialState input)) guestAst s0 D)|exact(Qz23.declaration_domain guestAst (set_structs ctxt(sourceInitialState input)) s0 D)]).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys Site))as Me.
destruct(ext_return_code_link _ _ ex ef target value (reached_root _ _) (proj1 Me) Key Run)
as(mark & after & result & rv & lookup & codefin & cv & Addr & Entry & Mark & After & Tail & Visit & Code & CodeAddr & Exit & Matched & _ & _ & Memory & _).
assert(Rm:runtime_message_tables mark bs pl rows n bo arr tx log builder msg fence first)by(eapply runtime_msg_state_frame;[exact Entry|exact Tables]).
assert(Mm:mapped mark)by(change(mapped(state_frame mark));rewrite Entry;exact Me).
pose proof(account_read_mark_keeps_code_cache mark after bs pl rows n bo arr tx log builder msg fence first buf (Build_record_table 8 20 24 32) "addr" target Rm (linked_cache_state_frame ex mark _ _ Entry C) (or_introl eq_refl) eq_refl Mm Addr Mark)as Ca.
pose proof(optional_account_indexes input ctxt s0 k sys ex mark after result rv target lower bs pl rows n bo arr tx log builder msg fence first D Sys Site U P Time Floor Ix Order Mode Entry Addr Mark Ca After Tail)as(Rr & Cr & Ir).
assert(Phase:account_key_phase true mark tx target).
{ apply(account_key_phase_frame true ex mark tx target Entry);destruct Mode as[(Hi & Fit)|(H & _)];[left;auto|right;exact H]. }
assert(Sm:FLOOKUP(globals mark)(strlit "scratch_ptr")=Some(ValWord sp))by(change(FLOOKUP(globals(state_frame mark))(strlit "scratch_ptr")=Some(ValWord sp));now rewrite Entry).
pose proof(reached_optional_account_high_cell input ctxt s0 k sys en mark after result target rv addr sp lower bs pl rows n bo arr tx log builder msg fence first D Sys Active (reached_trans _ _ _ _ _ _ Sub After) Rm Phase Mm Addr Mark Sm Cap High U P Time Tail)as Hr.
pose proof(matched_account_return_mark input ctxt s0 k _ ex result lookup addr D (reached_trans _ _ _ _ _ _ Sys Site) Matched High)as Hk.
pose proof Rr as(hp & old & fresh & warm & H & Al & Hi & BsFit & TxFit & Fence & Msg & First & BG & _).
destruct(Memory hp Me H Hi)as(next & Hn & Span & Ts & Dom & Byte & Old).
pose proof(reached_trans _ _ _ _ _ _ Site Visit)as Lookup;pose proof(reached_trans _ _ _ _ _ _ Sys Lookup)as Root.
pose proof(reached_code_heap_alignment start lookup next M (declaration_base _ _ _ D) Root Hn)as An.
destruct(initialized_system_key_address input ctxt s0 k sys _ lookup D Sys Lookup)as(owner & BsL & Buf).
pose proof Tables as(h & o & f & w & _ & _ & _ & _ & _ & _ & _ & _ & B0 & _).
assert(B:FLOOKUP(globals lookup)(strlit "bs")=FLOOKUP(globals ex)(strlit "bs"))by(exact(proj2(reached_keeps_key _ _ (proj1 Qz8eb.block_pointer_after_init) (function_body guestFn_ext_code_of) ex _ lookup (proj1 Me) eq_refl Visit))).
rewrite B,B0 in BsL;injection BsL as <-.
assert(Rk:runtime_message_tables lookup bs pl rows n bo arr tx log builder msg fence first)by(eapply(runtime_message_frame result lookup _ _ _ _ _ _ _ _ _ _ _ _ hp next Rr H Hn An Span);try assumption;now rewrite B,B0,BG).
pose proof(runtime_get_code_high lookup codefin bs pl rows n bo arr tx log builder msg fence first cv Rk (proj1 Order)(proj2 Order)(path_mapped _ _ _ _ M Root) Buf Code addr High)as Hf.
change(memory(state_frame ef)addr=memory(state_frame ex)addr);rewrite Exit,<-Entry;change(memory codefin addr=memory mark addr);now rewrite Hf,Hk,Hr.
Qed.
End Qz1cbf.

Module Qz1cc0.
Import Qzdf5 Qze19 Qzd65.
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
Import Qzdda Qz455 Qz31e Qz319 Qz2f2 Qz197 Qzc54 Qzcee Qzd14 Qz8e9 Qz8d7 Qzd13.
Import alignment.
Import Qzddb.
Import Qzde3 Qzde4 Qzcdb.
Import Qze1a Qze1b Qzddc Qzdf7 Qzcda Qzcbf Qzcca Qzde6 Qzdef.
Import Qz679.
Import Qzd66.
Import Qze31 Qzdf5 Qze32 Qze3f Qz621.
Import Qze41 Qzd0e Qzde Qzef6 Qzf0c Qz1283 Qz1284 Qzf01 Qz1285 Qzf1c Qz1286 Qzf18.
Import Qze97 Qze99 Qz8f2 Qz1287 Qz1280 Qz127e Qzf19.
Import Qz1282 Qze1c.
Import Qz1281 Qz1295.
Import Qz1296 Qz1297 Qz1299.
Import Qz12b4 Qz129a Qz12b3 Qz12b8.
Import Qz12ba Qz12bb Qz128a.
Import Qz12bc Qz1288 Qz12be Qzf79.
Local Opaque guestAst guest_table evaluate.
Import Qz12bf Qz12c0 Qz12c2 Qze3f.
Import Qz12c1 Qz127b Qze6f Qzde Qz3e3.
Import Qz6f5 Qzf0c.
Import Qz187b Qz1cbf Qz1cbe.
Theorem reached_initialized_ext_links {scope:prog 64} input ctxt s0 k sys en ex ef target value (ev:word 64) child sp lower bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
reached Qz1e.entry_call start main sys ->reached main sys scope en ->reached scope en(function_body guestFn_ext_code_of)ex ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n bs ->
lookup_indexes ex bs pl rows n bo arr tx log builder msg fence first ->storage_key_order bs tx ->has_word ex(strlit "addr")target ->lookup_key ex bs tx target ->
FLOOKUP(globals ex)(strlit "scratch_ptr")=Some(ValWord sp) ->w2n sp<=w2n ev ->w2n ev<=w2n child ->frame_record child ->child_message_links ex child msg ->
evaluate(function_body guestFn_ext_code_of,ex)=(Some(panSem.Return value),ef) ->child_message_links ef child msg.
Proof.
intros D start main Sys Active Sub U P Time Floor Ix Order Key Mode Sp Cap Below (Hi & Roof & Al) Links Run.
pose proof Ix as((hp & old & fresh & warm & H & A & Lim & Bs & Tx & Fence & Msg & First & _) & _).
assert(High:forall i,i<280 ->load_table(memory ef)child i=load_table(memory ex)child i).
{ intros i Small;unfold load_table;f_equal.
apply(reached_initialized_ext_high_cell input ctxt s0 k sys en ex ef target value _ sp lower bs pl rows n bo arr tx log builder msg fence first D Sys Active Sub U P Time Floor Ix Order Key Mode Sp);[| |exact Run].
all:rewrite frame_slot_offset by(change(w2n child+280<=2965299200)in Roof;change(dimword 64)with 18446744073709551616;lia);lia. }
assert(Low:forall i,i+8<=176 ->load_table(memory ef)msg i=load_table(memory ex)msg i).
{ intros i Small;unfold load_table;f_equal.
apply(reached_initialized_ext_fenced_cell input ctxt s0 k sys en ex ef target value _ lower bs pl rows n bo arr tx log builder msg fence first D Sys Active Sub U P Time Floor Ix Order Key Mode);[| |exact Run].
all:rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia. }
unfold child_message_links in *;rewrite !High,!Low by lia;exact Links.
Qed.
End Qz1cc0.

Module Qz1cc1.
Import Qzdf5 Qze19 Qzd65.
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
Import Qzdda Qz455 Qz31e Qz319 Qz2f2 Qz197 Qzc54 Qzcee Qzd14 Qz8e9 Qz8d7 Qzd13.
Import alignment.
Import Qzddb.
Import Qzde3 Qzde4 Qzcdb.
Import Qze1a Qze1b Qzddc Qzdf7 Qzcda Qzcbf Qzcca Qzde6 Qzdef.
Import Qz679.
Import Qzd66.
Import Qze31 Qzdf5 Qze32 Qze3f Qz621.
Import Qze41 Qzd0e Qzde Qzef6 Qzf0c Qz1283 Qz1284 Qzf01 Qz1285 Qzf1c Qz1286 Qzf18.
Import Qze97 Qze99 Qz8f2 Qz1287 Qz1280 Qz127e Qzf19.
Import Qz1282 Qze1c.
Import Qz1281 Qz1295.
Import Qz1296 Qz1297 Qz1299.
Import Qz12b4 Qz129a Qz12b3 Qz12b8.
Import Qz12ba Qz12bb Qz128a.
Import Qz12bc Qz1288 Qz12be Qzf79.
Local Opaque guestAst guest_table evaluate.
Import Qz12bf Qz12c0 Qz12c2 Qze3f.
Import Qz12c1 Qz127b Qze6f Qzde Qz3e3.
Example ext_keeps_frame_pointer:keeps_key frame_ptr_key leaves_frame_ptr(function_body guestFn_ext_code_of)=true.
Proof. vm_compute;reflexivity. Qed.
Import Qz187b Qz1cbf.
Theorem reached_initialized_ext_frame_fields {scope:prog 64} input ctxt s0 k sys en ex ef target value ev lower bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
reached Qz1e.entry_call start main sys ->reached main sys scope en ->reached scope en(function_body guestFn_ext_code_of)ex ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n bs ->
lookup_indexes ex bs pl rows n bo arr tx log builder msg fence first ->storage_key_order bs tx ->has_word ex(strlit "addr")target ->lookup_key ex bs tx target ->
placed_stack ex ev ->frame_record ev ->
evaluate(function_body guestFn_ext_code_of,ex)=(Some(panSem.Return value),ef) ->(forall i,i<280 ->gas_cell ef ev i=gas_cell ex ev i) /\(placed_frame_buffer ex ev ->placed_frame_buffer ef ev).
Proof.
intros D start main Sys Active Sub U P Time Floor Ix Order Key Mode Stack Fr Run.
destruct Stack as(base & height & cap & fp & sp & _ & _ & _ & _ & _ & _ & _ & Sp & _ & _ & _ & Below).
destruct Fr as(High & End & Al).
assert(Cells:forall i,i<280 ->gas_cell ef ev i=gas_cell ex ev i).
{ intros i Small;unfold gas_cell.
apply(reached_initialized_ext_high_cell input ctxt s0 k sys en ex ef target value _ sp lower bs pl rows n bo arr tx log builder msg fence first D Sys Active Sub U P Time Floor Ix Order Key Mode Sp);[| |exact Run].
all:rewrite frame_slot_offset by(change(w2n ev+280<=2965299200)in End;change(dimword 64)with 18446744073709551616;lia);lia. }
split;[exact Cells|apply buffer_fields_transfer].
- assert(Code:code start=guest_table)by exact(evaluate_decls_functions (set_structs ctxt(sourceInitialState input)) guestAst s0 D).
exact(unchanged_frame_pointer _ ex ef _ (path_code _ _ (path_code _ _ (path_code _ _ Code _ _ Sys) _ _ Active) _ _ Sub) ext_keeps_frame_pointer Run).
- intros i Off;apply Cells;destruct Off as[->|[->| ->]];lia.
Qed.
End Qz1cc1.

Module Qz1cc2.
Import Qzdf5 Qze19 Qzd65.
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
Import Qzdda Qz455 Qz31e Qz319 Qz2f2 Qz197 Qzc54 Qzcee Qzd14 Qz8e9 Qz8d7 Qzd13.
Import alignment.
Import Qzddb.
Import Qzde3 Qzde4 Qzcdb.
Import Qze1a Qze1b Qzddc Qzdf7 Qzcda Qzcbf Qzcca Qzde6 Qzdef.
Import Qz679.
Import Qzd66.
Import Qze31 Qzdf5 Qze32 Qze3f Qz621.
Import Qze41 Qzd0e Qzde Qzef6 Qzf0c Qz1283 Qz1284 Qzf01 Qz1285 Qzf1c Qz1286 Qzf18.
Import Qze97 Qze99 Qz8f2 Qz1287 Qz1280 Qz127e Qzf19.
Import Qz1282 Qze1c.
Import Qz1281 Qz1295.
Import Qz1296 Qz1297 Qz1299.
Import Qz12b4 Qz129a Qz12b3 Qz12b8.
Import Qz12ba Qz12bb Qz128a.
Import Qz12bc Qz1288 Qz12be Qzf79.
Local Opaque guestAst guest_table evaluate.
Import Qz12bf Qz12c0 Qz12c2 Qze3f.
Import Qz12c1 Qz127b Qze6f Qzde Qz3e3.
Import Qz12c8 Qz12c3 Qz12c7 Qze93 Qz2c0.
Import Qz187b Qz1cc1.
Theorem reached_initialized_ext_setup_placement {scope:prog 64} input ctxt s0 k sys en ex ef target value ev rec lower bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
reached Qz1e.entry_call start main sys ->reached main sys scope en ->reached scope en(function_body guestFn_ext_code_of)ex ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n bs ->
lookup_indexes ex bs pl rows n bo arr tx log builder msg fence first ->storage_key_order bs tx ->has_word ex(strlit "addr")target ->lookup_key ex bs tx target ->
guest_arenas ex ->startup_stack ex ev rec ->child_arena ex rec ->frame_record ev ->
evaluate(function_body guestFn_ext_code_of,ex)=(Some(panSem.Return value),ef) ->guest_arenas ef /\startup_stack ef ev rec /\child_arena ef rec /\(placed_frame_buffer ex ev ->placed_frame_buffer ef ev).
Proof.
intros D start main Sys Active Sub U P Time Floor Ix Order Key Mode Arenas Stack Child Fr Run.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions (set_structs ctxt(sourceInitialState input)) guestAst s0 D)|exact(Qz23.declaration_domain guestAst (set_structs ctxt(sourceInitialState input)) s0 D)]).
pose proof(path_mapped _ _ _ _ (path_mapped _ _ _ _ (path_mapped _ _ _ _ M Sys)Active)Sub)as Me.
destruct(reached_initialized_ext_frame_fields input ctxt s0 k sys en ex ef target value ev lower bs pl rows n bo arr tx log builder msg fence first D Sys Active Sub U P Time Floor Ix Order Key Mode (proj2(proj2(proj2 Stack))) Fr Run)as(Fields & Buffer).
destruct(ext_returns_placement ex ef ev rec value Me Stack Child Fields Run)as(St & Ch).
split;[|exact(conj St(conj Ch Buffer))].
destruct(initialized_lookup_indexes input ctxt s0 k sys ex ef lower target value bs pl rows n bo arr tx log builder msg fence first D Sys (reached_trans _ _ _ _ _ _ Active Sub) U P Time Floor Ix Order Key Mode Run)as((next & old & fresh & warm & H & Al & Lim & BsFit & TxFit & Fence & Msg & First & _) & _).
destruct Arenas as(hp & fp & top & (Hp & Fp & Sp) & (_ & _ & A & B & C & _ & Af & As_)).
exists next,fp,top;split.
- split;[exact H|split;[|exact(ext_returns_scratch ex ef top value Me Sp Run)]].
change(FLOOKUP(globals ef)frame_ptr_key=Some(ValWord fp));rewrite(unchanged_frame_pointer _ ex ef _ (proj1 Me) ext_keeps_frame_pointer Run);exact Fp.
- assert(Low:sourceBase<=w2n sponge_frontier)by(vm_compute;discriminate).
unfold ordered_arenas;change(w2n heap_limit)with scratchStart in Lim;repeat split;assumption || lia.
Qed.
End Qz1cc2.

Module Qz1cc3.
Import Qzdf5 Qze19 Qzd65.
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
Import Qzdda Qz455 Qz31e Qz319 Qz2f2 Qz197 Qzc54 Qzcee Qzd14 Qz8e9 Qz8d7 Qzd13.
Import alignment.
Import Qzddb.
Import Qzde3 Qzde4 Qzcdb.
Import Qze1a Qze1b Qzddc Qzdf7 Qzcda Qzcbf Qzcca Qzde6 Qzdef.
Import Qz679.
Import Qzd66.
Import Qze31 Qzdf5 Qze32 Qze3f Qz621.
Import Qze41 Qzd0e Qzde Qzef6 Qzf0c Qz1283 Qz1284 Qzf01 Qz1285 Qzf1c Qz1286 Qzf18.
Import Qze97 Qze99 Qz8f2 Qz1287 Qz1280 Qz127e Qzf19.
Import Qz1282 Qze1c.
Import Qz1281 Qz1295.
Import Qz1296 Qz1297 Qz1299.
Import Qz12b4 Qz129a Qz12b3 Qz12b8.
Import Qz12ba Qz12bb Qz128a.
Import Qz12bc Qz1288 Qz12be Qzf79.
Local Opaque guestAst guest_table evaluate.
Import Qz12bf Qz12c0 Qz12c2 Qze3f.
Import Qz12c1 Qz127b Qze6f Qzde Qz3e3.
Import Qz12c8 Qz12c3 Qz12c7 Qze93 Qz2c0.
Import Qzf6f Qzf45 Qzf21 Qzef6.
Import Qz187b Qz1cc0 Qz1cc2.
Theorem reached_initialized_ext_setup_rows {scope:prog 64} input ctxt s0 k sys en ex ef target value ev rec root lower bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
reached Qz1e.entry_call start main sys ->reached main sys scope en ->reached scope en(function_body guestFn_ext_code_of)ex ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n bs ->
lookup_indexes ex bs pl rows n bo arr tx log builder msg fence first ->storage_key_order bs tx ->has_word ex(strlit "addr")target ->lookup_key ex bs tx target ->
frame_record ev ->frame_record root ->w2n ev<=w2n root ->
message_setup_state ex ev rec root bs pl rows n bo arr tx log builder msg fence first ->
(forall hp a b,child_access_rows ex hp root a b ->exists next,child_access_rows ef next root a b) ->
evaluate(function_body guestFn_ext_code_of,ex)=(Some(panSem.Return value),ef) ->message_setup_state ef ev rec root bs pl rows n bo arr tx log builder msg fence first /\(placed_frame_buffer ex ev ->placed_frame_buffer ef ev).
Proof.
intros D start main Sys Active Sub U P Time Floor Ix Order Key Mode Fr Root Geo (A & Ch & St & Links & a & b & G & (hp & Rows) & RL) RowsAfter Run.
destruct(reached_initialized_ext_setup_placement input ctxt s0 k sys en ex ef target value ev rec lower bs pl rows n bo arr tx log builder msg fence first D Sys Active Sub U P Time Floor Ix Order Key Mode A St Ch Fr Run)as(Ae & Se & Ce & Buffer).
destruct(initialized_lookup_indexes input ctxt s0 k sys ex ef lower target value bs pl rows n bo arr tx log builder msg fence first D Sys (reached_trans _ _ _ _ _ _ Active Sub) U P Time Floor Ix Order Key Mode Run)as(Re & _).
destruct(proj2(proj2(proj2 St)))as(base & height & cap & fp & sp & _ & _ & _ & _ & _ & _ & _ & Sp & _ & _ & _ & Cap).
pose proof(reached_initialized_ext_links input ctxt s0 k sys en ex ef target value ev ev sp lower bs pl rows n bo arr tx log builder msg fence first D Sys Active Sub U P Time Floor Ix Order Key Mode Sp Cap (N.le_refl _) Fr Links Run)as L.
pose proof(reached_initialized_ext_links input ctxt s0 k sys en ex ef target value ev root sp lower bs pl rows n bo arr tx log builder msg fence first D Sys Active Sub U P Time Floor Ix Order Key Mode Sp Cap Geo Root RL Run)as Rl.
split;[|exact Buffer];split;[exact Ae|split;[exact Ce|split;[exact Se|split;[exact L|]]]].
exists a,b;exact(conj Re(conj(RowsAfter hp a b Rows)Rl)).
Qed.
End Qz1cc3.

Module Qz1cc4.
Import Qzdf5 Qze19 Qzd65.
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
Import Qzdda Qz455 Qz31e Qz319 Qz2f2 Qz197 Qzc54 Qzcee Qzd14 Qz8e9 Qz8d7 Qzd13.
Import alignment.
Import Qzddb.
Import Qzde3 Qzde4 Qzcdb.
Import Qze1a Qze1b Qzddc Qzdf7 Qzcda Qzcbf Qzcca Qzde6 Qzdef.
Import Qz679.
Import Qzd66.
Import Qze31 Qzdf5 Qze32 Qze3f Qz621.
Import Qze41 Qzd0e Qzde Qzef6 Qzf0c Qz1283 Qz1284 Qzf01 Qz1285 Qzf1c Qz1286 Qzf18.
Import Qze97 Qze99 Qz8f2 Qz1287 Qz1280 Qz127e Qzf19.
Import Qz1282 Qze1c.
Import Qz1281 Qz1295.
Import Qz1296 Qz1297 Qz1299.
Import Qz12b4 Qz129a Qz12b3 Qz12b8.
Import Qz12ba Qz12bb Qz128a.
Import Qz12bc Qz1288 Qz12be Qzf79.
Local Opaque guestAst guest_table evaluate.
Import Qz12bf Qz12c0 Qz12c2 Qze3f.
Import Qz12c1 Qz127b Qze6f Qz3e3.
Import Qz12c8 Qz12c3 Qz12c7 Qze93 Qz2c0.
Import Qzf6f Qzf45 Qzf21 Qzef6.
Import Qz12cc Qz6f5 Qzde.
Definition ordered_message_handles {F}(s:state 64 F)(bs msg:word 64):=
w2n bs<=w2n(load_table(memory s)msg 152) /\w2n bs<=w2n(load_table(memory s)msg 160).
Import Qz187b Qz1cbc Qz1cbe Qz1cc3.
Theorem reached_initialized_ext_setup {scope:prog 64} input ctxt s0 k sys en ex ef target value ev rec root lower bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
reached Qz1e.entry_call start main sys ->reached main sys scope en ->reached scope en(function_body guestFn_ext_code_of)ex ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n bs ->
lookup_indexes ex bs pl rows n bo arr tx log builder msg fence first ->storage_key_order bs tx ->has_word ex(strlit "addr")target ->lookup_key ex bs tx target ->
frame_record ev ->frame_record root ->w2n ev<=w2n root ->
message_setup_state ex ev rec root bs pl rows n bo arr tx log builder msg fence first ->
ordered_message_handles ex bs msg ->
evaluate(function_body guestFn_ext_code_of,ex)=(Some(panSem.Return value),ef) ->message_setup_state ef ev rec root bs pl rows n bo arr tx log builder msg fence first /\ordered_message_handles ef bs msg /\(placed_frame_buffer ex ev ->placed_frame_buffer ef ev).
Proof.
intros D start main Sys Active Sub U P Time Floor Ix Order Key Mode Fr Root Geo Setup Handles Run.
pose proof Setup as(_ & _ & St & _ & a & b & R & _ & RootLinks).
pose proof(proj2(proj2(proj2 St)))as(base & height & cap & fp & sp & _ & _ & _ & _ & _ & _ & _ & Sp & _ & _ & _ & Cap).
assert(Rows:forall hp a b,child_access_rows ex hp root a b ->exists next,child_access_rows ef next root a b).
{ intros hp ra rb Rows;pose proof Rows as(A & B & _);destruct Handles as(La & Lb);destruct RootLinks as(L & S).
apply(reached_initialized_ext_access_rows input ctxt s0 k sys en ex ef target value root hp ra rb sp lower bs pl rows n bo arr tx log builder msg fence first D Sys Active Sub U P Time Floor Ix Order Key Mode Sp ltac:(lia) Root (conj L S) Rows);[rewrite A,L;exact La|rewrite B,S;exact Lb|exact Run]. }
destruct(reached_initialized_ext_setup_rows input ctxt s0 k sys en ex ef target value ev rec root lower bs pl rows n bo arr tx log builder msg fence first D Sys Active Sub U P Time Floor Ix Order Key Mode Fr Root Geo Setup Rows Run)as(SetupT & Buffer).
split;[exact SetupT|split;[|exact Buffer]].
destruct R as(h & old & fresh & warm & H & Al & Lim & Bs & Tx & Fence & Msg & First & _).
assert(Keep:forall i,i+8<=176 ->load_table(memory ef)msg i=load_table(memory ex)msg i).
{ intros i Small;unfold load_table;f_equal;apply(reached_initialized_ext_fenced_cell input ctxt s0 k sys en ex ef target value _ lower bs pl rows n bo arr tx log builder msg fence first D Sys Active Sub U P Time Floor Ix Order Key Mode);[| |exact Run];rewrite frame_slot_offset by(pose proof(w2n_lt h);lia);lia. }
unfold ordered_message_handles in *;rewrite !Keep by lia;exact Handles.
Qed.
End Qz1cc4.

Module Qz1cc5.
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
Import Qzc Qz10 Qz3 Qz5 Qz4bf Qz4c4 Qz8c Qz7.
Open Scope N_scope.
Import Qz1 Qz18 Qzd4 Qzd3 Qz149 Qzde Qz3b9 Qz6ff Qz4ef.
Import Qz415 Qz16d Qz51 Qz50 Qz68 Qz1c Qz42.
Import Qz712 Qz1ca Qz1d2 Qz4d Qz8f Qz81 Qz5c Qz1cb.
Import Qz86c Qze4a Qz1d1 Qze0 Qzfc Qz2e9 Qz55 Qz56 Qz4ee Qz2c0 Qz3d2 Qzf7 Qz1c7 Qz67 Qz175 Qz3b5 Qz320 Qze4b Qz173.
Import Qze4c.
Import alignment.
Import Qze4d Qzd81 Qzd80 Qze1 Qz2ac Qze3 Qz63 Qz6f5 Qzd7b Qz14a Qz23 Qz4a Qz2c4 Qz49e Qz2c2 Qze4a Qz1e Qz3de Qz81.
Import SourceSemantics Parameters.
Import Qze4e Qze49.
Import Qz4e7 Qze4f Qzdbb Qzdb3 Qz159.
Import Qz2b5 Qzf2 Qze91 Qze43 Qze93 Qze50 Qzf01 Qzf52 Qzf53 Qzf21 Qzef6 Qzf0c Qzdbc Qzf55 Qz17c ProtectedGlobal Qze96 Qzebc.
Import Qzf62 Qzf26 Qzf61 Qzf65 Qz2c5.
Import Qzf66 Qzd78.
Import Qzf64 Qzf63 Qzf45.
Import Qzf69.
Import Qz54 Qz55.
Import Qzf6d Qz872 Qz480.
Import Qzf6b Qzf57 Qz1cc Qze0 Qzfc Qzf68.
Import Qz2c8 Qzf6f Qzf71 Qz31e Qz479.
Import Qzebd Qzec2 Qzf76 Qzdf2 Qzeed Qzd65 Qz6a5 Qz158 Qzc08 Qz670 Qzd62 Qz4e8 Qz8b1.
Import Qzf78 Qzf15 Qz54b Qz54a Qzf79 Qzf7b Qze97 Qzef0 Qz4f Qze99 Qzc06.
Import Qz189 Qz184 Qz16b.
Import Qzf13 Qzf14 Qzf84 Qzf16.
Import Qzf83 Qzf85.
Import Qzddd Qzf1e.
Import Qz1c6 Qzf8d Qze0d Qzfd Qz9d Qz16a Qz679 Qzde.
Import Qz4f5 Qzf8f Qz150 Qzf6e.
Import Qzf91 Qzf90 Qzf86.
Import Qz12da Qz127b Qz12c1.
Import Qz12ff Qz12cd Qz3ab.
Theorem delegation_price_handles {F}(s t:state 64 F)bs msg ret:
mapped s ->evaluate(cost_program,s)=(Some(panSem.Return ret),t) ->
(forall b ls rt val z,Qz81.entry_call s(strlit "ext_code_of")[Var Local(strlit "addr")]b ls rt ->
evaluate(b,set_locals ls(dec_clock s))=(Some(panSem.Return val),z) ->ordered_message_handles z bs msg /\allocated_through(w2n msg+176)(globals z)) ->ordered_message_handles t bs msg.
Proof.
intros M Run Code.
change(evaluate(DecCall(strlit "code")(Comb[One;One])(strlit "ext_code_of")[Var Local(strlit "addr")]cost_validate,s)=(Some(panSem.Return ret),t))in Run.
pose proof(returned_bind_has_clock _ _ _ _ _ _ _ _ Run)as Tick.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Run)as(vs & b & ls & rt & val & z & last & Args & Look & Call & Tail & Exit).
destruct(Code b ls rt val z ltac:(exists vs;auto) Call)as(Bz & Hz).
apply(handles_data last t bs msg);[now rewrite Exit|].
lazymatch type of Tail with evaluate(_,?st)=_=>set(mid:=st)in * end.
assert(Mm:mapped mid)by exact(mapped_preserved _ _ _ _ Call M).
change(evaluate(DecCall(strlit "v")One(strlit "is_valid_delegation")[RField 0(Var Local(strlit "code"));RField 1(Var Local(strlit "code"))]cost_decision,mid)=(Some(panSem.Return ret),last))in Tail.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Tail)as(ws & pc & l & ty & v & y & fin & A & L & Validate & Decision & End).
rewrite(proj1 Mm)in L.
pose proof(arithmetic_reader_sound 12 _ (proj1 delegation_readers) ws pc l ty L (set_locals l(dec_clock mid)) y _ (proj1 Mm) Validate)as Ec.
apply(handles_data fin last bs msg);[now rewrite End|].
lazymatch type of Decision with evaluate(_,?st)=_=>set(gate:=st)in * end.
assert(Mg:mapped gate)by exact(mapped_preserved _ _ _ _ Validate Mm).
assert(Bg:ordered_message_handles gate bs msg)by exact(handles_data z gate bs msg Ec Bz).
assert(Hg:allocated_through(w2n msg+176)(globals gate))by(destruct Hz as(h & Hp & Hi);exists h;split;[change(FLOOKUP(globals y)(strlit "heap_ptr")=Some(ValWord h));rewrite(f_equal snd Ec:globals y=globals mid);exact Hp|exact Hi]).
change(evaluate(Seq cost_guard cost_buffer,gate)=(Some(panSem.Return ret),fin))in Decision.
rewrite evaluate_eqn in Decision;cbn[evaluate_body]in Decision;rewrite fix_clock_evaluate in Decision.
destruct(evaluate(cost_guard,gate))as[[r|]after]eqn:Guard in Decision.
- injection Decision as -> <-;exact(handles_data gate after bs msg (arithmetic_read_only_sound _ (arithmetic_reader_sound 12) cost_guard (proj1(proj2 delegation_readers)) gate after _ (proj1 Mg) Guard) Bg).
- pose proof(arithmetic_read_only_sound _ (arithmetic_reader_sound 12) cost_guard (proj1(proj2 delegation_readers)) gate after _ (proj1 Mg) Guard)as Data.
assert(Ha:allocated_through(w2n msg+176)(globals after))by(destruct Hg as(h & Hp & Hi);exists h;split;[rewrite(f_equal snd Data:globals after=globals gate);exact Hp|exact Hi]).
rewrite cost_buffer_shape in Decision;destruct(allocated_copy_handles after fin (strlit "da") cost_src cost_query bs msg ret (mapped_preserved _ _ _ _ Guard Mg) Ha (handles_data gate after bs msg Data Bg) Decision)as(u & out & Mu & Bu & Q & Eq).
apply(handles_data out fin bs msg(f_equal (@memory_globals _)Eq)).
exact(handles_data u out bs msg (arithmetic_read_only_sound _ (arithmetic_reader_sound 12) cost_query (proj2(proj2 delegation_readers)) u out _ (proj1 Mu) Q) Bu).
Qed.
End Qz1cc5.

Module Qz1cc6.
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
Import Qzc Qz10 Qz3 Qz5 Qz4bf Qz4c4 Qz8c Qz7.
Open Scope N_scope.
Import Qz1 Qz18 Qzd4 Qzd3 Qz149 Qzde Qz3b9 Qz6ff Qz4ef.
Import Qz415 Qz16d Qz51 Qz50 Qz68 Qz1c Qz42.
Import Qz712 Qz1ca Qz1d2 Qz4d Qz8f Qz81 Qz5c Qz1cb.
Import Qz86c Qze4a Qz1d1 Qze0 Qzfc Qz2e9 Qz55 Qz56 Qz4ee Qz2c0 Qz3d2 Qzf7 Qz1c7 Qz67 Qz175 Qz3b5 Qz320 Qze4b Qz173.
Import Qze4c.
Import alignment.
Import Qze4d Qzd81 Qzd80 Qze1 Qz2ac Qze3 Qz63 Qz6f5 Qzd7b Qz14a Qz23 Qz4a Qz2c4 Qz49e Qz2c2 Qze4a Qz1e Qz3de Qz81.
Import SourceSemantics Parameters.
Import Qze4e Qze49.
Import Qz4e7 Qze4f Qzdbb Qzdb3 Qz159 Qz4e8.
Import Qz2b5 Qzf2 Qze91 Qze43 Qze93 Qze99 Qze50 Qzf01 Qzf52 Qzf53 Qzf21 Qzef6 Qzf0c Qzdbc Qzf55 Qz17c ProtectedGlobal Qzc08 Qzc06 Qze96 Qzebc.
Import Qzf62 Qzf26 Qzf61 Qzf65 Qz2c5.
Import Qzf66 Qzd78.
Import Qzf64 Qzf63 Qzf45.
Import Qzf69.
Import Qz54 Qz55.
Import Qzf6d Qz872 Qz480.
Import Qzf6b Qzf57 Qze0 Qzfc Qzf68.
Import Qzf6f Qz31e Qz479.
Import Qz17a Qzf74 Qz871 Qzf71 Qzf70 Qz17b Qz2c8 Qz8c.
Import Qzf6e Qzf75 Qz4f5 Qz1cc.
Import Qzf88 Qzf89 Qz158.
Import Qzf73 Qzf8a.
Import Qzf90 Qzf8b.
Import Qz679 Qze67 Qzf92 Qzf86 Qz150 Qz68.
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
{ unfold load_table;rewrite Mem;[reflexivity|]. intros i [<-|[<-|[]]] E;apply Qz68.offset_equal in E;change(dimword 64)with 18446744073709551616 in *;lia. }
assert(Word:forall i,i<=80 ->load_table(memory t)(table_address a)i=load_table(memory s)(table_address a)i).
{ intros i Small;unfold load_table;rewrite Mem;[reflexivity|]. intros j J;apply scratch_frame_slot_disjoint;[exact Fr|cbn in J;intuition lia|rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);change(w2n hp<=scratchStart)in Limit;lia]. }
exists hp;split;[unfold heap_ptr_at;now rewrite Gl|]. rewrite Hd,Tab in *;now rewrite !Word by lia.
Qed.
Definition delegation_charge:prog 64:=panLang.Call(Some(None,None))(strlit "charge_gas")[RField 2(Var Local(strlit "dl"))].
Import Qz12bd Qz12bc.
Import Qz12cd Qz6f5.
Theorem charge_handle_order {F}(s t:state 64 F)ev rec root bs pl rows n bo arr tx log builder msg fence first:
mapped s ->frame_record ev ->message_setup_state s ev rec root bs pl rows n bo arr tx log builder msg fence first ->
ordered_message_handles s bs msg ->evaluate(delegation_charge,s)=(None,t) ->ordered_message_handles t bs msg.
Proof.
intros M Fr Live Handles E;destruct(returning_local_call s t None _ _ E)as(p & ls & rt & rv & z & Enter & Run & Frame & Loc).
pose proof Enter as(vs & _ & Look & _).
assert(Fn:FLOOKUP guest_table(strlit "charge_gas")=Some([(strlit "amount",One)],(function_body guestFn_charge_gas,One)))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 M) Fn Look)as ->.
set(en:=set_locals ls(dec_clock s))in *.
assert(Gl:globals t=globals s)by(change(globals(state_frame t)=globals s);rewrite Frame;exact(setup_helper_globals en z _ _ (or_intror eq_refl)(proj1 M) Run)).
assert(Mem:forall addr,(forall i,List.In i [64;184] ->addr<>(ev+n2w i)%w) ->memory t addr=memory s addr).
{ intros addr Away;change(memory(state_frame t)addr=memory s addr);rewrite Frame.
assert(Safe:table_writes_separate (function_body guestFn_charge_gas) en addr).
{ apply(frame_slots_separate (function_body guestFn_charge_gas) en ev (member_name []) [64;184] addr (proj1 M) (proj1(proj1(proj2(proj2 Live)))) (slot_globals_checked [] 0 eq_refl) (slot_calls_checked [] _ eq_refl) eq_refl Away). }
exact(run_memory_cell (function_body guestFn_charge_gas) en addr (proj1 M) Safe (_,en)(reached_root _ _) (Qz17b.checked_callee _ _ _ _ _ _ (proj1 M) Enter) _ z Run). }
pose proof Live as(_ & _ & _ & _ & a & b & (hp & old & fresh & warm & H & Al & Lim & Bs & Tx & Fence & Msg & First & _) & _).
assert(Keep:forall j,j+8<=176 ->load_table(memory t)msg j=load_table(memory s)msg j).
{ intros j Small;unfold load_table;f_equal;apply Mem;intros i In Eq.
destruct Fr as(Low & Roof & _);change(w2n ev+280<=2965299200)in Roof;apply(f_equal w2n)in Eq.
destruct In as[<-|[<-|[]]];rewrite !frame_slot_offset in Eq by(pose proof(w2n_lt hp);change(dimword 64)with 18446744073709551616 in *;lia);change(w2n hp<=scratchStart)in Lim;lia. }
unfold ordered_message_handles in *;rewrite !Keep by lia;exact Handles.
Qed.
End Qz1cc6.

Module Qz1cc7.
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
Import Qzc Qz10 Qz3 Qz5 Qz4bf Qz4c4 Qz8c Qz7.
Open Scope N_scope.
Import Qz1 Qz18 Qzd4 Qzd3 Qz149 Qzde Qz3b9 Qz6ff Qz4ef.
Import Qz415 Qz16d Qz51 Qz50 Qz68 Qz1c Qz42.
Import Qz712 Qz1ca Qz1d2 Qz4d Qz8f Qz81 Qz5c Qz1cb.
Import Qz86c Qze4a Qz1d1 Qze0 Qzfc Qz2e9 Qz55 Qz56 Qz4ee Qz2c0 Qz3d2 Qzf7 Qz1c7 Qz67 Qz175 Qz3b5 Qz320 Qze4b Qz173.
Import Qze4c.
Import alignment.
Import Qze4d Qzd81 Qzd80 Qze1 Qz2ac Qze3 Qz63 Qz6f5 Qzd7b Qz14a Qz23 Qz4a Qz2c4 Qz49e Qz2c2 Qze4a Qz1e Qz3de Qz81.
Import SourceSemantics Parameters.
Import Qze4e Qze49.
Import Qz4e7 Qze4f Qzdbb Qzdb3 Qz159 Qz4e8.
Import Qz2b5 Qzf2 Qze91 Qze43 Qze93 Qze99 Qze50 Qzf01 Qzf52 Qzf53 Qzf21 Qzef6 Qzf0c Qzdbc Qzf55 Qz17c ProtectedGlobal Qzc08 Qzc06 Qze96 Qzebc.
Import Qzf62 Qzf26 Qzf61 Qzf65 Qz2c5.
Import Qzf66 Qzd78.
Import Qzf64 Qzf63 Qzf45.
Import Qzf69.
Import Qz54 Qz55.
Import Qzf6d Qz872 Qz480.
Import Qzf6b Qzf57 Qze0 Qzfc Qzf68.
Import Qzf6f Qz31e Qz479.
Import Qz17a Qzf74 Qz871 Qzf71 Qzf70 Qz17b Qz2c8 Qz8c.
Import Qzf6e Qzf75 Qz4f5 Qz1cc.
Import Qzf88 Qzf89 Qz158.
Import Qzf73 Qzf8a.
Import Qzf90 Qzf8b.
Import Qz679 Qze67 Qzf92 Qzf86 Qz150 Qz68.
Import Qzf93 Qzf91.
Import Qzf94 Qz12d0 Qz12c1 Qz127b Qz8b6.
Import Qz12bc Qz12de Qz12e3 Qz12e6.
Import Qz1c61 Qz1cc6 Qz12cd Qz12ff.
Lemma delegated_warm_handles {F}(s t:state 64 F)ev rec root bs pl rows n bo arr tx log builder msg fence first key:
mapped s ->frame_record ev ->frame_record root ->message_setup_state s ev rec root bs pl rows n bo arr tx log builder msg fence first ->
ordered_message_handles s bs msg ->
has_word s(strlit "code_address")key ->warm_relative_key s(load_table(memory s)ev 168)key ->
evaluate(delegated_warm,s)=(None,t) ->ordered_message_handles t bs msg.
Proof.
intros M Fr Root Live Handles Word Key E;destruct(returning_local_call s t None _ _ E)as(p & ls & rt & rv & z & Enter & Run & Frame & Loc).
pose proof(warm_actual_operand s _ _ _ _ _ M Word Enter)as Addr.
pose proof Enter as(vs & _ & Look & _).
assert(Fn:FLOOKUP guest_table(strlit "warm_address")=Some([(strlit "addr",One)],(function_body guestFn_warm_address,One)))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 M) Fn Look)as ->.
set(en:=set_locals ls(dec_clock s))in *.
apply(handles_data z t bs msg(f_equal (@memory_globals _)Frame)).
exact(warm_address_handle_order en z ev rec root bs pl rows n bo arr tx log builder msg fence first key rv Fr Root M (message_setup_same s en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ eq_refl eq_refl eq_refl Live) Handles Addr ltac:(right;right;exists key;auto) Run).
Qed.
Theorem priced_gate_handles {F}(s t:state 64 F)ev rec root bs pl rows n bo arr tx log builder msg fence first ret:
mapped s ->frame_record ev ->frame_record root ->(root=ev \/w2n ev+280<=w2n root) ->
message_setup_state s ev rec root bs pl rows n bo arr tx log builder msg fence first ->
ordered_message_handles s bs msg ->
priced_address s ev ret ->FLOOKUP(locals s)(strlit "dl")=Some ret ->
(forall key fee,ret=panSem.RStruct[ValWord(n2w 1);ValWord key;ValWord(n2w fee)] ->has_word s(strlit "code_address")key) ->
evaluate(delegation_gate,s)=(None,t) ->ordered_message_handles t bs msg.
Proof.
intros M Fr Root Geo Live Handles Priced Dl Project E.
change(evaluate(If (Cmp NotEqual(RField 0(Var Local(strlit "dl")))(panLang.Const(n2w 0))) (Seq delegation_charge delegated_warm) panLang.Skip,s)=(None,t))in E.
rewrite evaluate_eqn in E;cbn[evaluate_body eval]in E;rewrite Dl in E.
destruct Priced as[(other & ->)|(key & fee & R & Placed)].
- change(evaluate(panLang.Skip,s)=(None,t))in E;rewrite evaluate_eqn in E;injection E as <-;exact Handles.
- pose proof(Project key fee R)as Word;subst ret.
change(evaluate(Seq delegation_charge delegated_warm,s)=(None,t))in E.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E;destruct(evaluate(delegation_charge,s))as[[r|]mid]eqn:C in E;[discriminate|].
destruct(delegation_charge_key s mid ev rec root bs pl rows n bo arr tx log builder msg fence first key M Fr Root Geo Live Placed C)as(Pm & At & L).
pose proof(charge_handle_order s mid ev rec root bs pl rows n bo arr tx log builder msg fence first M Fr Live Handles C)as Keep.
assert(Wm:has_word mid(strlit "code_address")key)by(unfold has_word;now rewrite L).
exact(delegated_warm_handles mid t ev rec root bs pl rows n bo arr tx log builder msg fence first key (mapped_preserved _ _ _ _ C M) Fr Root Pm Keep Wm At E).
Qed.
End Qz1cc7.

Module Qz1cc8.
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
Import SourceSemantics Parameters.


Import Qzdf5 Qze19 Qzd65 Qz8b8 Qz957 Qz5d5 Qzaff Qz4a Qzb00 Qzaea Qz5 Qz3.
Import Qz81 Qze1 Qze0 Qz5bf Qz17c Qz3ad Qz5c0 Qz317 Qz600 Qz5fa Qz5ff Qz382.
Import Qz3b3 Qz1 Qz3ab Qz333 Qz3ac ProtectedGlobal Qz6ac Qz628 Qz318 Qz6ad Qz876 Qz877.
Import Qz1e Qz32b Qz330 Qz88f Qz8f Qz18 Qz173 Qz7 Qz55 Qz8c Qze3 Qz4ff.
Import Qz32a Qz890 Qz8b9 Qz8d0 Qz4a6 Qz4a5 Qz4f9 Qz3b8 Qzf7 Qz159 Qz4f Qz31e.
Import Qz2db Qz2ac Qz23 Qz453 Qz8d4 Qz6aa Qz6a4 Qz6a6 Qz6a5 Qz184 Qz64a.
Import Qz44a Qz874 Qz8cb Qz8dd Qz676 Qz8de Qz450 Qzd4 Qz67 Qz8ec Qz44f Qz8eb.
Import Qz8f3 Qz8ea Qz8e6 Qz7c5 Qz8f4 Qz362 Qz883 Qze6 Qz8f5 Qz8fd Qz8fe Qz8ff.
Import Qz908 Qz8f6 Qzae4 Qzae5 Qzb01 Qzae6 Qzb02 Qzb03 Qzb1d Qzb5f Qzb9c Qzb1e.
Import Qzb5c Qzb5b Qz82c Qzb9d Qzba0 Qz31b Qzc4a Qzc53 Qzc54 Qz63 Qzc55 Qzc7f.
Import Qzc80 Qzc75 Qz1c6 Qzc49 Qzc81 Qzc87 Qzc85 Qzc88 Qz624 Qzcab Qzcac Qzc77.
Import Qzc63 Qzc60 Qzfc Qz2e9 Qz4fa Qzcad Qz1c2 Qzcb0 Qzcaf Qz1c3 Qzcb3 Qzcb8.
Import Qzcb9 Qzd1f Qzd20 Qzd21 Qzd22 Qzd23 Qzd45 Qzd43 Qzd41 Qzd46 Qzd57 Qzd58.
Import Qzcc1 Qzcc3 Qzcc2 Qz54 Qz8f2 Qzc0b Qzd59 Qzc0c Qzc08 Qzcca Qzcb7 Qzd5a.
Import Qzd4f Qzd52 Qzc09 Qz8c5 Qzd5b Qz5ad Qzc06 Qz663 Qzc07 Qz662 Qz670 Qzd5e.
Import Qzd5d Qzd5f Qz8c3 Qzd60 Qzd64 Qzd6f Qz6a8 Qzd71 Qzdda Qz455 Qz319 Qz2f2.
Import Qz197 Qzcee Qzd14 Qz8e9 Qz8d7 Qzd13 Qzddb Qzde3 Qzde4 Qzcdb Qze1a Qze1b.
Import Qzddc Qzdf7 Qze1c Qzcda Qzcbf Qzde6 Qzdef Qz679 Qzd66 Qze31 Qze32.
Import Qze3f Qz621 Qze41 Qzd0e Qzde Qzef6 Qzf0c Qz1283 Qz1284 Qzf01 Qz1285 Qzf1c.
Import Qz1286 Qzf18 Qze97 Qze99 Qz1287 Qz128a Qz1280 Qz127e Qzf19 Qz1282.
Import Qz1281 Qz1295 Qz1296 Qz1297 Qz1299 Qz12b4 Qz129a Qz12b3 Qz12b8 Qz12ba Qz12bb.
Import Qzc Qz10 Qz4bf Qz4c4 Qzd3 Qz149 Qz3d2 Qz3b9 Qz6ff Qz4ef Qz415.
Import Qz16d Qz51 Qz50 Qz68 Qz1c Qz42 Qz712 Qz1ca Qz1d2 Qz4d Qz5c.
Import Qz1cb Qz86c Qze4a Qz1d1 Qz56 Qz4ee Qz2c0 Qz1c7 Qz175 Qz3b5 Qz320 Qze4b.
Import Qze4c Qze4d Qzd81 Qzd80 Qz6f5 Qzd7b Qz14a Qz2c4 Qz49e Qz2c2 Qz3de.
Import Qze4e Qze49 Qz4e7 Qze4f Qzdbb Qzdb3 Qz4e8 Qz2b5 Qzf2 Qze91.
Import Qze43 Qze93 Qze50 Qzf52 Qzf53 Qzf21 Qzdbc Qzf55 Qze96 Qzebc Qzf62 Qzf26.
Import Qzf61 Qzf65 Qz2c5 Qzf66 Qzd78 Qzf64 Qzf63 Qzf45 Qzf69.
Import Qzf6b Qzf68 Qzf6d Qz872 Qz480 Qzf57 Qz1cc Qz2c8 Qzf6f Qzf71 Qz479.
Import Qz17a Qzf74 Qz871 Qzf70 Qz17b Qzf6e Qzf75 Qz4f5 Qzf88 Qzf89 Qz158 Qzf73.
Import Qzf8a Qzf90 Qzf8b Qze67 Qzf92 Qzf86 Qz150 Qzf93 Qzf91 Qzf94 Qzf95.
Import Qz9a6 Qz12d1 Qz12dd Qz12da Qz127b Qz12c1 Qz12e2 Qz12bc Qz12de Qz12e7.
Import Qz12e8.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qz12cd.
Import Qz1cc5 Qz1cc7 Qz12ff Qz3ab.
Import Qz105f Qz2d2.
Import Qz187b Qz1cc4.
Theorem reached_local_dispatch_price_and_warm {scope:prog 64} input ctxt s0 k sys dispatch anchor origin s t lower name rest orig ev rec root bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in reached Qz1e.entry_call start main sys ->reached main sys scope dispatch ->mapped origin ->call_origins scope dispatch anchor origin ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n bs ->storage_key_order bs tx ->
frame_record ev ->frame_record root ->(root=ev \/w2n ev+280<=w2n root) ->
let P:=fun u=>message_setup_state u ev rec root bs pl rows n bo arr tx log builder msg fence first in
let Ready:=fun u=>lookup_indexes u bs pl rows n bo arr tx log builder msg fence first in
ordered_message_handles s bs msg ->
reached anchor origin(price_and_warm name rest)s ->P s ->Ready s ->has_word s name orig ->w2n heap_limit<=w2n orig ->w2n orig+20<=dimword 64 ->
evaluate(price_and_warm name rest,s)=(None,t) ->
exists u last key,reached anchor origin rest u /\P u /\(placed_frame_buffer s ev ->placed_frame_buffer u ev) /\Ready u /\ordered_message_handles u bs msg /\has_word u(strlit "code_address")key /\lookup_key u bs tx key /\evaluate(rest,u)=(None,last) /\state_frame t=state_frame last.
Proof.
intros D start main Sys Active M Origins U Saved Time Floor Order Fr Root Geo P Ready Handles At Live Ix Original High Fit Run.
assert(Mstart:mapped start).
{ split.
- exact(evaluate_decls_functions (set_structs ctxt(sourceInitialState input)) guestAst s0 D).
- exact(Qz23.declaration_domain guestAst (set_structs ctxt(sourceInitialState input)) s0 D). }
pose proof(path_mapped _ _ _ _ M At)as Ms.
unfold price_and_warm in At,Run.
destruct(binding_exit_view _ _ _ _ _ _ _ _ _ At Run)as(vs & b & ls & rt & val & z & last & Args & L & CallAt & Call & Shape & BodyAt & Body & ->).
set(en:=set_locals ls(dec_clock s))in *.
assert(Fd:FLOOKUP guest_table(strlit "calculate_delegation_cost")=Some([(strlit "addr",One)],(cost_program,Comb[One;One;One])))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 Ms) Fd L)as ->.
assert(RealPrice:reached scope dispatch cost_program en).
{ apply(Origins _ _ (strlit "calculate_delegation_cost") [Var Local name] cost_program ls rt At (conj eq_refl eq_refl));exists vs;split;[exact Args|split;[exact L|exact(normal_bind_clock _ _ _ _ _ _ _ Run)]]. }
assert(Same:forall x y:state 64 _,state_frame y=state_frame x ->P x ->P y).
{ intros x y E;apply(message_setup_same x y ev rec root bs pl rows n bo arr tx log builder msg fence first);[exact(f_equal (@memory_globals _) E)|exact(f_equal (@memaddrs _ _) E)|exact(f_equal (@be _ _) E)]. }
assert(Aen:has_word en(strlit "addr")orig).
{ cbn[extra.OPT_MMAP eval]in Args;rewrite Original in Args;injection Args as <-.
unfold lookup_code in L;rewrite(proj1 Ms),Fd in L;destruct(_ && _)%bool in L;[injection L as <- <-|discriminate L];reflexivity. }
assert(PriceEntry:forall pc l sh v z,Qz81.entry_call en(strlit "ext_code_of")[Var Local(strlit "addr")]pc l sh ->
evaluate(pc,set_locals l(dec_clock en))=(Some(panSem.Return v),z) ->P z /\(placed_frame_buffer s ev ->placed_frame_buffer z ev) /\ordered_message_handles z bs msg /\allocated_through(w2n msg+176)(globals z)).
{ intros pc l sh v y Entry E;pose proof Entry as(ws & Arg & Look & _).
assert(Fc:FLOOKUP guest_table(strlit "ext_code_of")=Some([(strlit "addr",One)],(function_body guestFn_ext_code_of,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 Ms:code en=guest_table) Fc Look)as ->.
assert(R:reached anchor origin(function_body guestFn_ext_code_of)(set_locals l(dec_clock en)))by(eapply reached_child;[exact CallAt|eapply bound_run;exact Entry]).
cbn[extra.OPT_MMAP eval]in Arg;rewrite Aen in Arg;injection Arg as <-.
unfold lookup_code in Look;rewrite(proj1 Ms:code en=guest_table),Fc in Look;destruct(_ && _)%bool in Look;[injection Look as Loc _|discriminate Look].
assert(Arg0:has_word(set_locals l(dec_clock en))(strlit "addr")orig)by(subst l;reflexivity).
destruct(reached_initialized_ext_setup input ctxt s0 k sys dispatch (set_locals l(dec_clock en)) y orig v ev rec root lower bs pl rows n bo arr tx log builder msg fence first D Sys Active ltac:(eapply reached_child;[exact RealPrice|eapply bound_run;exact Entry]) U Saved Time Floor (lookup_indexes_data s (set_locals l(dec_clock en)) _ _ _ _ _ _ _ _ _ _ _ _ Ix eq_refl eq_refl eq_refl) Order Arg0 (or_introl(conj High Fit)) Fr Root ltac:(destruct Geo as[->|G];lia) (Same s (set_locals l(dec_clock en)) eq_refl Live) Handles E)as(Py & Hy & By).
split;[exact Py|split;[exact By|split;[exact Hy|]]].
destruct Py as(_ & _ & _ & _ & a & b & (h & old & fresh & warm & H & Al & Lim & Bs & Tx & Fence & Msg & First & _) & _);exists h;split;[exact H|lia]. }
assert(Inner:forall pc l sh v z,Qz81.entry_call en(strlit "ext_code_of")[Var Local(strlit "addr")]pc l sh ->evaluate(pc,set_locals l(dec_clock en))=(Some(panSem.Return v),z) ->P z)by(intros;apply(proj1(PriceEntry _ _ _ _ _ H H0))).
assert(Hz:ordered_message_handles z bs msg)by(apply(delegation_price_handles en z bs msg val Ms Call);intros pc l sh v y Entry E;exact(proj2(proj2(PriceEntry pc l sh v y Entry E)))).
pose proof(delegation_from_code en z ev rec root bs pl rows n bo arr tx log builder msg fence first val Ms Fr Root (Same s en eq_refl Live)Call Inner)as Pz.
pose proof(delegation_returns_placed_address en z ev rec root bs pl rows n bo arr tx log builder msg fence first val Ms Fr Root (Same s en eq_refl Live)Call Inner)as Placed.
destruct(initialized_priced_lookup input ctxt s0 k sys en z lower orig val bs pl rows n bo arr tx log builder msg fence first D Sys (reached_trans _ _ _ _ _ _ Active RealPrice) U Saved Time Floor (lookup_indexes_data s en _ _ _ _ _ _ _ _ _ _ _ _ Ix eq_refl eq_refl eq_refl) Order Aen High Fit Call)as(Iz & Pr).
lazymatch type of Body with evaluate(_,?st)=_=>set(mid:=st)in * end.
assert(Dl:FLOOKUP(locals mid)(strlit "dl")=Some val)by(unfold mid;cbn[set_var locals set_locals];rewrite FLOOKUP_UPDATE;reflexivity).
unfold after_price in Body;rewrite evaluate_eqn in Body;cbn[evaluate_body]in Body.
destruct(eval mid(RField 1(Var Local(strlit "dl"))))as[code_addr|]eqn:Addr in Body;[|discriminate Body].
destruct(bool_decide _)eqn:Sh in Body;[apply bool_decide_spec in Sh|discriminate Body].
lazymatch type of Body with context[evaluate(_,?st)]=>set(g:=st)in * end.
destruct(evaluate(Seq delegation_gate rest,g))as[r out]eqn:Tail in Body;injection Body as E1 E2;subst r last.
assert(G:reached anchor origin(Seq delegation_gate rest)g)by(eapply reached_child;[exact BodyAt|apply dec_run;assumption]).
rewrite evaluate_eqn in Tail;cbn[evaluate_body]in Tail;rewrite fix_clock_evaluate in Tail;destruct(evaluate(delegation_gate,g))as[[res|]u]eqn:Gate in Tail;[discriminate Tail|].
assert(Project:forall key fee,val=panSem.RStruct[ValWord(n2w 1);ValWord key;ValWord(n2w fee)] ->has_word g(strlit "code_address")key).
{ intros key fee R;cbn[eval]in Addr;rewrite Dl,R in Addr;injection Addr as <-;apply bind_same. }
destruct(priced_gate_lookup_indexes g u ev rec root bs pl rows n bo arr tx log builder msg fence first val (path_mapped _ _ _ _ M G) Fr Root Geo (Same z g eq_refl Pz) (lookup_indexes_data z g _ _ _ _ _ _ _ _ _ _ _ _ Iz eq_refl eq_refl eq_refl) (priced_lookup_key_data z g _ _ _ Pr eq_refl eq_refl eq_refl) (priced_address_data z g ev val eq_refl Placed) Dl Project Gate)as(Iu & (flag & key & fee & Form & Ku) & Loc).
assert(Kg:has_word g(strlit "code_address")key).
{ cbn[eval]in Addr;rewrite Dl,Form in Addr;injection Addr as <-;apply bind_same. }
exists u,out,key;split;[eapply reached_child;[exact G|apply seq_right_run;exact Gate]|split].
- exact(priced_gate_setup g u ev rec root bs pl rows n bo arr tx log builder msg fence first val (path_mapped _ _ _ _ M G) Fr Root Geo (Same z g eq_refl Pz) (priced_address_data z g ev val eq_refl Placed) Dl Project Gate).
- split.
+ intros Buf;apply(priced_gate_buffer g u ev rec root bs pl rows n bo arr tx log builder msg fence first val (path_mapped _ _ _ _ M G) Fr Root Geo (Same z g eq_refl Pz) (priced_address_data z g ev val eq_refl Placed) Dl Project Gate).
apply(delegation_price_buffer en z ev val Ms Fr Call);intros pc l sh v y Entry E;destruct(PriceEntry pc l sh v y Entry E)as(Py & By & _);destruct(proj1 Py)as(h & fp & sp & (Hp & _) & _ & Hi & _);split;[exact(By Buf)|exists h;exact(conj Hp Hi)].
+ split;[exact Iu|split;[|split;[unfold has_word;now rewrite Loc|exact(conj Ku(conj Tail eq_refl))]]].
exact(priced_gate_handles g u ev rec root bs pl rows n bo arr tx log builder msg fence first val (path_mapped _ _ _ _ M G) Fr Root Geo (Same z g eq_refl Pz) Hz (priced_address_data z g ev val eq_refl Placed) Dl Project Gate).
Qed.
End Qz1cc8.

Module Qz1cc9.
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
Import SourceSemantics Parameters.


Import Qzdf5 Qze19 Qzd65 Qz8b8 Qz957 Qz5d5 Qzaff Qz4a Qzb00 Qzaea Qz5 Qz3.
Import Qz81 Qze1 Qze0 Qz5bf Qz17c Qz3ad Qz5c0 Qz317 Qz600 Qz5fa Qz5ff Qz382.
Import Qz3b3 Qz1 Qz3ab Qz333 Qz3ac ProtectedGlobal Qz6ac Qz628 Qz318 Qz6ad Qz876 Qz877.
Import Qz1e Qz32b Qz330 Qz88f Qz8f Qz18 Qz173 Qz7 Qz55 Qz8c Qze3 Qz4ff.
Import Qz32a Qz890 Qz8b9 Qz8d0 Qz4a6 Qz4a5 Qz4f9 Qz3b8 Qzf7 Qz159 Qz4f Qz31e.
Import Qz2db Qz2ac Qz23 Qz453 Qz8d4 Qz6aa Qz6a4 Qz6a6 Qz6a5 Qz184 Qz64a.
Import Qz44a Qz874 Qz8cb Qz8dd Qz676 Qz8de Qz450 Qzd4 Qz67 Qz8ec Qz44f Qz8eb.
Import Qz8f3 Qz8ea Qz8e6 Qz7c5 Qz8f4 Qz362 Qz883 Qze6 Qz8f5 Qz8fd Qz8fe Qz8ff.
Import Qz908 Qz8f6 Qzae4 Qzae5 Qzb01 Qzae6 Qzb02 Qzb03 Qzb1d Qzb5f Qzb9c Qzb1e.
Import Qzb5c Qzb5b Qz82c Qzb9d Qzba0 Qz31b Qzc4a Qzc53 Qzc54 Qz63 Qzc55 Qzc7f.
Import Qzc80 Qzc75 Qz1c6 Qzc49 Qzc81 Qzc87 Qzc85 Qzc88 Qz624 Qzcab Qzcac Qzc77.
Import Qzc63 Qzc60 Qzfc Qz2e9 Qz4fa Qzcad Qz1c2 Qzcb0 Qzcaf Qz1c3 Qzcb3 Qzcb8.
Import Qzcb9 Qzd1f Qzd20 Qzd21 Qzd22 Qzd23 Qzd45 Qzd43 Qzd41 Qzd46 Qzd57 Qzd58.
Import Qzcc1 Qzcc3 Qzcc2 Qz54 Qz8f2 Qzc0b Qzd59 Qzc0c Qzc08 Qzcca Qzcb7 Qzd5a.
Import Qzd4f Qzd52 Qzc09 Qz8c5 Qzd5b Qz5ad Qzc06 Qz663 Qzc07 Qz662 Qz670 Qzd5e.
Import Qzd5d Qzd5f Qz8c3 Qzd60 Qzd64 Qzd6f Qz6a8 Qzd71 Qzdda Qz455 Qz319 Qz2f2.
Import Qz197 Qzcee Qzd14 Qz8e9 Qz8d7 Qzd13 Qzddb Qzde3 Qzde4 Qzcdb Qze1a Qze1b.
Import Qzddc Qzdf7 Qze1c Qzcda Qzcbf Qzde6 Qzdef Qz679 Qzd66 Qze31 Qze32.
Import Qze3f Qz621 Qze41 Qzd0e Qzde Qzef6 Qzf0c Qz1283 Qz1284 Qzf01 Qz1285 Qzf1c.
Import Qz1286 Qzf18 Qze97 Qze99 Qz1287 Qz128a Qz1280 Qz127e Qzf19 Qz1282.
Import Qz1281 Qz1295 Qz1296 Qz1297 Qz1299 Qz12b4 Qz129a Qz12b3 Qz12b8 Qz12ba Qz12bb.
Import Qzc Qz10 Qz4bf Qz4c4 Qzd3 Qz149 Qz3d2 Qz3b9 Qz6ff Qz4ef Qz415.
Import Qz16d Qz51 Qz50 Qz68 Qz1c Qz42 Qz712 Qz1ca Qz1d2 Qz4d Qz5c.
Import Qz1cb Qz86c Qze4a Qz1d1 Qz56 Qz4ee Qz2c0 Qz1c7 Qz175 Qz3b5 Qz320 Qze4b.
Import Qze4c Qze4d Qzd81 Qzd80 Qz6f5 Qzd7b Qz14a Qz2c4 Qz49e Qz2c2 Qz3de.
Import Qze4e Qze49 Qz4e7 Qze4f Qzdbb Qzdb3 Qz4e8 Qz2b5 Qzf2 Qze91.
Import Qze43 Qze93 Qze50 Qzf52 Qzf53 Qzf21 Qzdbc Qzf55 Qze96 Qzebc Qzf62 Qzf26.
Import Qzf61 Qzf65 Qz2c5 Qzf66 Qzd78 Qzf64 Qzf63 Qzf45 Qzf69.
Import Qzf6b Qzf68 Qzf6d Qz872 Qz480 Qzf57 Qz1cc Qz2c8 Qzf6f Qzf71 Qz479.
Import Qz17a Qzf74 Qz871 Qzf70 Qz17b Qzf6e Qzf75 Qz4f5 Qzf88 Qzf89 Qz158 Qzf73.
Import Qzf8a Qzf90 Qzf8b Qze67 Qzf92 Qzf86 Qz150 Qzf93 Qzf91 Qzf94 Qzf95.
Import Qz9a6 Qz12d1 Qz12dd Qz12da Qz127b Qz12c1 Qz12e2 Qz12bc Qz12de Qz12e7.
Import Qz12e8.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qzf97.
Import Qz12e9 Qz12cd.
Import Qz105f Qz2d2.
Import Qz187b Qz1cc4 Qz1cc8.
Theorem reached_local_dispatch_two_lookups {scope:prog 64} input ctxt s0 k sys dispatch anchor origin s t lower name rest orig ev rec root bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in reached Qz1e.entry_call start main sys ->reached main sys scope dispatch ->mapped origin ->call_origins scope dispatch anchor origin ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n bs ->storage_key_order bs tx ->
frame_record ev ->frame_record root ->(root=ev \/w2n ev+280<=w2n root) ->
let P:=fun u=>message_setup_state u ev rec root bs pl rows n bo arr tx log builder msg fence first in
let Ready:=fun u=>lookup_indexes u bs pl rows n bo arr tx log builder msg fence first in
ordered_message_handles s bs msg ->
reached anchor origin(price_and_warm name (actual_code_binding rest))s ->P s ->Ready s ->has_word s name orig ->w2n heap_limit<=w2n orig ->w2n orig+20<=dimword 64 ->
evaluate(price_and_warm name (actual_code_binding rest),s)=(None,t) ->
exists u last,reached anchor origin rest u /\P u /\(placed_frame_buffer s ev ->placed_frame_buffer u ev) /\Ready u /\ordered_message_handles u bs msg /\evaluate(rest,u)=(None,last) /\state_frame t=state_frame last.
Proof.
intros D start main Sys Active M Origins U Saved Time Floor Order Fr Root Geo P Ready Handles Site Live Ix Original High Fit Run.
destruct(reached_local_dispatch_price_and_warm input ctxt s0 k sys dispatch anchor origin s t lower name (actual_code_binding rest)orig ev rec root bs pl rows n bo arr tx log builder msg fence first D Sys Active M Origins U Saved Time Floor Order Fr Root Geo Handles Site Live Ix Original High Fit Run)
as(u & last & key & Bind & Pu & Bu & Iu & Hu & Key & Mode & Body & Exit).
unfold actual_code_binding in Bind,Body.
destruct(binding_exit_view _ _ _ _ _ _ _ _ _ Bind Body)as(vs & b & ls & rt & val & z & fin & Args & L & At & Call & Shape & RestAt & Tail & E).
assert(Mstart:mapped start)by(split;[exact(evaluate_decls_functions (set_structs ctxt(sourceInitialState input)) guestAst s0 D)|exact(Qz23.declaration_domain guestAst (set_structs ctxt(sourceInitialState input)) s0 D)]).
pose proof(path_mapped _ _ _ _ M Bind)as Mu.
assert(Real:reached scope dispatch b(set_locals ls(dec_clock u))).
{ apply(Origins _ _ (strlit "ext_code_of")[Var Local(strlit "code_address")] b ls rt Bind (conj eq_refl eq_refl));exists vs;split;[exact Args|split;[exact L|exact(normal_bind_clock _ _ _ _ _ _ _ Body)]]. }
cbn[extra.OPT_MMAP eval]in Args;rewrite Key in Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "ext_code_of")=Some([(strlit "addr",One)],(function_body guestFn_ext_code_of,Comb[One;One])))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mu),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Call with evaluate(_,?st)=_=>set(en:=st)in * end.
destruct(reached_initialized_ext_setup input ctxt s0 k sys dispatch en z key val ev rec root lower bs pl rows n bo arr tx log builder msg fence first D Sys Active Real U Saved Time Floor (lookup_indexes_data u en _ _ _ _ _ _ _ _ _ _ _ _ Iu eq_refl eq_refl eq_refl) Order eq_refl (lookup_key_data u en _ _ _ Mode eq_refl eq_refl eq_refl) Fr Root ltac:(destruct Geo as[->|G];lia) (message_setup_same u en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ eq_refl eq_refl eq_refl Pu) Hu Call)as(Pz & Hz & Bz).
pose proof(initialized_lookup_indexes input ctxt s0 k sys en z lower key val bs pl rows n bo arr tx log builder msg fence first D Sys (reached_trans _ _ _ _ _ _ Active Real) U Saved Time Floor (lookup_indexes_data u en _ _ _ _ _ _ _ _ _ _ _ _ Iu eq_refl eq_refl eq_refl) Order eq_refl(lookup_key_data u en _ _ _ Mode eq_refl eq_refl eq_refl) Call)as Iz.
lazymatch type of Tail with evaluate(_,?st)=_=>set(v:=st)in * end.
exists v,fin;split;[exact RestAt|split;[exact(message_setup_same z v _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ eq_refl eq_refl eq_refl Pz)|split;[intros Buf;exact(Bz(Bu Buf))|split;[exact(lookup_indexes_data z v _ _ _ _ _ _ _ _ _ _ _ _ Iz eq_refl eq_refl eq_refl)|split;[exact Hz|split;[exact Tail|rewrite Exit,E;reflexivity]]]]]].
Qed.
End Qz1cc9.

Module Qz1cca.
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
Import Qzc Qz10 Qz3 Qz5 Qz4bf Qz4c4 Qz8c Qz7.
Open Scope N_scope.
Import Qz1 Qz18 Qzd4 Qzd3 Qz149 Qzde Qz3b9 Qz6ff Qz4ef.
Import Qz415 Qz16d Qz51 Qz50 Qz68 Qz1c Qz42.
Import Qz712 Qz1ca Qz1d2 Qz4d Qz8f Qz81 Qz5c Qz1cb.
Import Qz86c Qze4a Qz1d1 Qze0 Qzfc Qz2e9 Qz55 Qz56 Qz4ee Qz2c0 Qz3d2 Qzf7 Qz1c7 Qz67 Qz175 Qz3b5 Qz320 Qze4b Qz173.
Import Qze4c.
Import alignment.
Import Qze4d Qzd81 Qzd80 Qze1 Qz2ac Qze3 Qz63 Qz6f5 Qzd7b Qz14a Qz23 Qz4a Qz2c4 Qz49e Qz2c2 Qze4a Qz1e Qz3de Qz81.
Import SourceSemantics Parameters.
Import Qze4e Qze49.
Import Qz4e7 Qze4f Qzdbb Qzdb3 Qz159 Qz4e8.
Import Qz2b5 Qzf2 Qze91 Qze43 Qze93 Qze99 Qze50 Qzf01 Qzf52 Qzf53 Qzf21 Qzef6 Qzf0c Qzdbc Qzf55 Qz17c ProtectedGlobal Qzc08 Qzc06 Qze96 Qzebc.
Import Qzf62 Qzf26 Qzf61 Qzf65 Qz2c5.
Import Qzf66 Qzd78.
Import Qzf64 Qzf63 Qzf45.
Import Qzf69.
Import Qz54 Qz55.
Import Qzf6d Qz872 Qz480.
Import Qzf6b Qzf57 Qze0 Qzfc Qzf68.
Import Qzf6f Qz31e Qz479.
Import Qz17a Qzf74 Qz871 Qzf71 Qzf70 Qz17b Qz2c8 Qz8c.
Import Qzf6e Qzf75 Qz4f5 Qz1cc.
Import Qzf88 Qzf89 Qz158.
Import Qzf73 Qzf8a.
Import Qzf90 Qzf8b.
Import Qz679 Qze67 Qzf92 Qzf86 Qz150 Qz68.
Import Qz8b1 Qz3bc Qz76 Qz2e1 Qz2ef Qzddd.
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
Import Qzf99 Qzf70 Qz1303 Qz1300 Qz12fe.
Definition indexed_message_setup {F}(s:state 64 F)ev rec root bs pl rows n bo arr tx log builder msg fence first:=
message_setup_state s ev rec root bs pl rows n bo arr tx log builder msg fence first /\lookup_handles s bs pl rows n bo arr tx log builder msg fence first.
Lemma indexed_setup_same {F}(s t:state 64 F)ev rec root bs pl rows n bo arr tx log builder msg fence first:
memory_globals t=memory_globals s ->memaddrs t=memaddrs s ->be t=be s ->indexed_message_setup s ev rec root bs pl rows n bo arr tx log builder msg fence first ->indexed_message_setup t ev rec root bs pl rows n bo arr tx log builder msg fence first.
Proof. intros E D B (P & Ix);exact(conj(message_setup_same s t ev rec root bs pl rows n bo arr tx log builder msg fence first E D B P)(lookup_handles_data s t bs pl rows n bo arr tx log builder msg fence first Ix E D B)). Qed.
Theorem indexed_expansion_frame {F}(s t:state 64 F)ev rec root bs pl rows n bo arr tx log builder msg fence first:
frame_record ev ->frame_record root ->(root=ev \/w2n ev+280<=w2n root) ->
guest_arenas t ->
(forall k,List.In k expansion_global_keys ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->
memaddrs t=memaddrs s ->be t=be s ->expansion_memory s t ev ->
indexed_message_setup s ev rec root bs pl rows n bo arr tx log builder msg fence first ->
indexed_message_setup t ev rec root bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros Fr Root Geo Arenas Keys D B Mem (Live & Ix);split;[exact(expanded_setup_frame s t ev rec root bs pl rows n bo arr tx log builder msg fence first Fr Root Geo Arenas Keys D B Mem Live)|].
apply(lookup_handles_heap_words s t bs pl rows n bo arr tx log builder msg fence first Ix);try assumption;[intros k In;apply Keys;cbn in In|-*;tauto|exact(proj1 Mem)].
Qed.
Theorem indexed_setup_slot_frame {F}(s t:state 64 F)ev rec root bs pl rows n bo arr tx log builder msg fence first:
frame_record ev ->frame_record root ->(root=ev \/w2n ev+280<=w2n root) ->
globals t=globals s ->memaddrs t=memaddrs s ->be t=be s ->
(forall addr,(forall i,List.In i [32;64;72;184] ->addr<>(ev+n2w i)%w) ->memory t addr=memory s addr) ->
indexed_message_setup s ev rec root bs pl rows n bo arr tx log builder msg fence first ->
indexed_message_setup t ev rec root bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros Fr Root Geo Gl D B Mem (Live & Ix);split;[exact(message_setup_slot_frame s t ev rec root bs pl rows n bo arr tx log builder msg fence first Fr Root Geo Gl D B Mem Live)|].
apply(lookup_handles_heap_words s t bs pl rows n bo arr tx log builder msg fence first Ix);try assumption;[intros;now rewrite Gl|].
intros addr H;apply Mem;intros i In;apply scratch_frame_slot_disjoint;try exact Fr;cbn in In;intuition lia.
Qed.
End Qz1cca.

Module Qz1ccb.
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
Import Qzc Qz10 Qz3 Qz5 Qz4bf Qz4c4 Qz8c Qz7.
Open Scope N_scope.
Import Qz1 Qz18 Qzd4 Qzd3 Qz149 Qzde Qz3b9 Qz6ff Qz4ef.
Import Qz415 Qz16d Qz51 Qz50 Qz68 Qz1c Qz42.
Import Qz712 Qz1ca Qz1d2 Qz4d Qz8f Qz81 Qz5c Qz1cb.
Import Qz86c Qze4a Qz1d1 Qze0 Qzfc Qz2e9 Qz55 Qz56 Qz4ee Qz2c0 Qz3d2 Qzf7 Qz1c7 Qz67 Qz175 Qz3b5 Qz320 Qze4b Qz173.
Import Qze4c.
Import alignment.
Import Qze4d Qzd81 Qzd80 Qze1 Qz2ac Qze3 Qz63 Qz6f5 Qzd7b Qz14a Qz23 Qz4a Qz2c4 Qz49e Qz2c2 Qze4a Qz1e Qz3de Qz81.
Import SourceSemantics Parameters.
Import Qze4e Qze49.
Import Qz4e7 Qze4f Qzdbb Qzdb3 Qz159 Qz4e8.
Import Qz2b5 Qzf2 Qze91 Qze43 Qze93 Qze99 Qze50 Qzf01 Qzf52 Qzf53 Qzf21 Qzef6 Qzf0c Qzdbc Qzf55 Qz17c ProtectedGlobal Qzc08 Qzc06 Qze96 Qzebc.
Import Qzf62 Qzf26 Qzf61 Qzf65 Qz2c5.
Import Qzf66 Qzd78.
Import Qzf64 Qzf63 Qzf45.
Import Qzf69.
Import Qz54 Qz55.
Import Qzf6d Qz872 Qz480.
Import Qzf6b Qzf57 Qze0 Qzfc Qzf68.
Import Qzf6f Qz31e Qz479.
Import Qz17a Qzf74 Qz871 Qzf71 Qzf70 Qz17b Qz8c.
Import Qzf6e Qzf75 Qz4f5 Qz1cc.
Import Qzf88 Qzf89 Qz158.

Import Qzf90 Qzf8b.
Import Qz679 Qze67 Qzf92 Qzf86 Qz150.
Import Qzf93 Qzf91.
Import Qzf73 Qzf8a Qzf8c Qzf96.
Import Qzf97 Qz51 Qz50 Qz2c8 Qz68 Qz8b1 Qz12c1 Qz127b Qz12d0.
Definition buffer_setup_leaf (p:prog 64):=(match p with panLang.Store a e=>slot_write [64;72;184] a e|_=>false end)||arithmetic_read_only(arithmetic_reader 5)p.
Definition buffer_warm_leaf op(p:prog 64):bool:=buffer_setup_leaf p || match p with
|panLang.Call _ f _=>bool_decide(f=strlit "warm_address") &&bool_decide(p=original_warm(masked_operand_name op))
|DecCall _ _ f _ _=>bool_decide(f=strlit "calculate_delegation_cost") &&bool_decide(p=price_and_warm(masked_operand_name op)(lookup_tail op))
|_=>false end.
Lemma buffer_warm_leaf_cases op p:buffer_warm_leaf op p=true ->buffer_setup_leaf p=true \/p=original_warm(masked_operand_name op) \/p=price_and_warm(masked_operand_name op)(lookup_tail op).
Proof.
unfold buffer_warm_leaf;rewrite orb_true_iff;intros[L|C];[left;exact L|right];destruct p;try discriminate C;apply andb_true_iff in C as[_ Eq];apply bool_decide_spec in Eq;auto.
Qed.
Example buffer_warm_sites op:op=244 \/op=250 ->
fallthrough_check(buffer_warm_leaf op)post_price_allow(setup_prefix op)=true /\
keeps_operand_on_descent(masked_operand_name op)(buffer_warm_leaf op)(setup_prefix op)=true /\
fallthrough_check buffer_setup_leaf post_price_allow(lookup_tail op)=true.
Proof. intros[->| ->];vm_compute;repeat match goal with |-context[excluded_middle_informative ?P]=>let yes:=fresh in let No:=fresh in destruct(excluded_middle_informative P)as[yes|No];[|exfalso;apply No;reflexivity] end;auto. Qed.
Import Qz12ea Qz1cca Qz1303 Qz1300 Qz12fe.
Lemma indexed_normal_buffer_setup_leaf {F}op(s:state 64 F)ev rec root bs pl rows n bo arr tx log builder msg fence first q:
mapped s ->frame_record ev ->frame_record root ->(root=ev \/w2n ev+280<=w2n root) ->buffer_setup_leaf q=true ->
fallthrough_preserves(setup_prefix op)s(fun u=>indexed_message_setup u ev rec root bs pl rows n bo arr tx log builder msg fence first /\placed_frame_buffer u ev)q.
Proof.
intros M Fr Root Order Q x y R ((P & Ix) & Buf) Run.
destruct(normal_buffer_setup_leaf op s ev rec root bs pl rows n bo arr tx log builder msg fence first q M Fr Root Order Q x y R (conj P Buf) Run)as(Py & By).
split;[split;[exact Py|]|exact By].
pose proof(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
assert(Ex:active_child x ev)by exact(proj1(proj1(proj2(proj2 P)))).
apply orb_true_iff in Q as[Store|Read].
- destruct q;try discriminate Store;pose proof Run as E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
lazymatch type of Run with evaluate(panLang.Store ?a ?e,_) = _=>destruct(eval x a)as[[[dst]| |]|]eqn:A,(eval x e)as[v|]eqn:V;try discriminate E end.
destruct(mem_stores _ _ _ _)eqn:St in E;try discriminate E.
destruct(checked_slot_word _ _ _ x ev dst v Store Ex A V)as(i & scalar & J & -> & ->).
apply(lookup_handles_heap_words x y bs pl rows n bo arr tx log builder msg fence first Ix);try assumption.
+ intros;now rewrite(proj2(store_keeps_bindings _ _ _ _ Run)).
+ intros addr Small;apply(proj2(proj2(stored_word _ _ _ _ _ _ A V Run)));apply scratch_frame_slot_disjoint;try exact Fr;cbn in J;intuition lia.
- apply(lookup_handles_data x y bs pl rows n bo arr tx log builder msg fence first Ix);[exact(arithmetic_read_only_sound _ (arithmetic_reader_sound 5) q Read x y None (path_code _ _ (proj1 M) _ _ R) Run)|exact Dom|exact Byte].
Qed.
End Qz1ccb.

Module Qz1ccc.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Qzf99 Qz3bc Qzf6f Qz18 Qz51 Qzf70 Qz50 Qz8c Qzde Qz63 Qzc Qz55 Qz1e Qz479 Qz1c6 Qz2c8 Qzf71.
Import string.
Import mlstring.
Open Scope N_scope.

Import Qz1 Qzf9b Qz1cca.
Lemma indexed_clear_inside_frame_buffer {F}(s t:state 64 F) dst len base size
ev rec root bs pl rows n bo arr tx log builder msg fence first:
mapped s ->frame_record ev ->frame_record root ->(root=ev \/w2n ev+280<=w2n root) ->
eval s dst=Some(ValWord base) ->eval s len=Some(ValWord(n2w size)) ->
scratchStart<=w2n base ->w2n base+size<=w2n ev ->
evaluate(dynamic_clear dst len,s)=(None,t) ->
let P:=fun u=>indexed_message_setup u ev rec root bs pl rows n bo arr tx log builder msg fence first in
P s ->locals t=locals s /\ P t.
Proof.
intros M Fr Root Order D N Low High Run P Live.
pose proof(proj1(proj2 Fr))as Roof;change(w2n ev+280<=2965299200)in Roof.
destruct(dynamic_clear_range s t dst len base size (proj1 M) D N
ltac:(change(size+32<18446744073709551616);lia) ltac:(pose proof(w2n_lt ev);lia) Run)as(L & G & W).
pose proof(evaluate_invariants _ _ _ _ Run)as(Dom & _ & End & _).
split;[exact L|]. apply(indexed_expansion_frame s t ev rec root bs pl rows n bo arr tx log builder msg fence first Fr Root Order);try assumption.
- destruct(proj1(proj1 Live))as(h & fp & top & Ptr & Ord);exists h,fp,top;split;[unfold arena_pointers in *;now rewrite G|exact Ord].
- intros k _;now rewrite G.
- split;[intros a A;apply W;left;lia|intros a A _ _;apply W;right;lia].
Qed.

Lemma indexed_store_expansion_length {F}(s t:state 64 F) e w
ev rec root bs pl rows n bo arr tx log builder msg fence first:
frame_record ev ->frame_record root ->(root=ev \/w2n ev+280<=w2n root) ->
eval s e=Some(ValWord w) ->evaluate(panLang.Store (gas_addr(strlit "ev")32) e,s)=(None,t) ->
let P:=fun u=>indexed_message_setup u ev rec root bs pl rows n bo arr tx log builder msg fence first in
P s ->P t.
Proof.
intros Fr Root Order V Run P Live.
pose proof(gas_address_eval s _ ev 32 (proj1(proj1(proj2(proj2(proj1 Live))))))as Addr.
pose proof(evaluate_invariants _ _ _ _ Run)as(Dom & _ & End & _).
apply(indexed_setup_slot_frame s t ev rec root bs pl rows n bo arr tx log builder msg fence first Fr Root Order (proj2(store_keeps_bindings _ _ _ _ Run)) Dom End);[|exact Live].
intros a H;apply(proj2(proj2(stored_word _ _ _ _ _ _ Addr V Run)));apply H;cbn;auto.
Qed.

Lemma indexed_expansion_tail_setup {F}(s t:state 64 F) dst len base size newlen rv
ev rec root bs pl rows n bo arr tx log builder msg fence first:
mapped s ->frame_record ev ->frame_record root ->(root=ev \/w2n ev+280<=w2n root) ->
eval s dst=Some(ValWord base) ->eval s len=Some(ValWord(n2w size)) ->
scratchStart<=w2n base ->w2n base+size<=w2n ev ->has_word s(strlit "nlen")newlen ->
evaluate(expansion_tail dst len,s)=(Some(panSem.Return rv),t) ->
let P:=fun u=>indexed_message_setup u ev rec root bs pl rows n bo arr tx log builder msg fence first in
P s ->P t.
Proof.
intros M Fr Root Order D N Low High New Run P Live.
destruct(returning_sequence (dynamic_clear dst len) _ _ _ _ eq_refl Run)as(u & Clear & Rest).
destruct(returning_sequence (panLang.Store (gas_addr(strlit "ev")32) (Var Local(strlit "nlen"))) _ _ _ _ eq_refl Rest)as(v & Store & End).
destruct(indexed_clear_inside_frame_buffer s u dst len base size ev rec root bs pl rows n bo arr tx log builder msg fence first M Fr Root Order D N Low High Clear Live)as(Loc & Pu).
assert(V:eval u(Var Local(strlit "nlen"))=Some(ValWord newlen))by(change(has_word u(strlit "nlen")newlen);unfold has_word in *;now rewrite Loc).
pose proof(indexed_store_expansion_length u v _ newlen ev rec root bs pl rows n bo arr tx log builder msg fence first Fr Root Order V Store Pu)as Pv.
rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;destruct(_<=?_)in End;injection End as _ <-;first[exact Pv|exact(indexed_setup_same v (empty_locals v) ev rec root bs pl rows n bo arr tx log builder msg fence first eq_refl eq_refl eq_refl Pv)].
Qed.
End Qz1ccc.

Module Qz1ccd.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Qzf99 Qz3bc Qzf6f Qz18 Qz51 Qzf70 Qz50 Qz8c Qzde Qz63 Qzc Qz55 Qz1e Qz479 Qz1c6 Qz2c8 Qzf71.
Import string.
Import mlstring.
Open Scope N_scope.

Import Ast.
Import asm.
Import Qzf9b Qz1 Qz3 Qz4d Qz150 Qzd4 Qz3d2 Qz149 Qzd3 Qzd7b Qz35d Qz544 Qzf98 Qze93 Qz5.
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

Import Qzf9c Qz1cca Qz1ccc.
Theorem indexed_expansion_within_capacity {F}(s t:state 64 F) ev rec root bs pl rows n bo arr tx log builder msg fence first
(base len cap size:N) rv:
mapped s ->frame_record ev ->frame_record root ->(root=ev \/w2n ev+280<=w2n root) ->
gas_cell s ev 24=Word(n2w base) ->gas_cell s ev 32=Word(n2w len) ->gas_cell s ev 40=Word(n2w cap) ->
has_word s(strlit "expand_by")(n2w size) ->n2w size<>(n2w 0:word 64) ->
scratchStart<=base ->len+size<=cap ->base+cap<=w2n ev ->
evaluate(expand_body,s)=(Some(panSem.Return rv),t) ->
let P:=fun u=>indexed_message_setup u ev rec root bs pl rows n bo arr tx log builder msg fence first in
P s ->P t.
Proof.
intros M Fr Root Order Base Len Cap Size NZ Floor Enough Limit Run P Live.
pose proof(proj1(proj1(proj2(proj2(proj1 Live)))))as Ev.
assert(Guard:eval s(Cmp Equal expand_quantity(panLang.Const(n2w 0)))=Some(ValWord(n2w 0))).
{ cbn[expand_quantity eval];rewrite Size;cbn[word_cmp];change(Some(ValWord(if bool_decide(n2w size=n2w 0:>word 64) then n2w 1 else n2w 0))=Some(ValWord(n2w 0:word 64)));destruct(bool_decide(n2w size=n2w 0:>word 64))eqn:E;[apply bool_decide_spec in E;contradiction|reflexivity]. }
rewrite expansion_split,seq_from_skip in Run by(rewrite if_zero by exact Guard;rewrite evaluate_eqn;reflexivity).
unfold expansion_decls in Run.
destruct(returned_decl _ _ _ _ _ _ _ Run)as(v1 & u1 & R1 & B1 & ->).
rewrite(frame_slot_read s ev 32 _ Ev (scalar_frame_access s ev 32 M Fr ltac:(lia) eq_refl) Len)in R1;injection R1 as <-.
destruct(returned_decl _ _ _ _ _ _ _ B1)as(v2 & u2 & R2 & B2 & ->).
change(eval s(frame_slot 40)=Some v2)in R2.
rewrite(frame_slot_read s ev 40 _ Ev (scalar_frame_access s ev 40 M Fr ltac:(lia) eq_refl) Cap)in R2;injection R2 as <-.
destruct(returned_decl _ _ _ _ _ _ _ B2)as(v3 & u3 & R3 & B3 & ->).
lazymatch type of R3 with eval ?st _=_=>set(cstate:=st)in R3 end.
assert(CL:has_word cstate(strlit "len")(n2w len))by(apply bind_other;[discriminate|apply bind_same]).
assert(CS:has_word cstate(strlit "expand_by")(n2w size))by(apply bind_other;[discriminate|apply bind_other;[discriminate|exact Size]]).
change(eval cstate(add_locals "len" "expand_by")=Some v3)in R3.
rewrite(add_locals_eval _ _ _ _ _ CL CS),word_add_n2w in R3;injection R3 as <-.
lazymatch type of B3 with evaluate(_,?v)=_=>set(entry:=v)in B3 end.
assert(L:has_word entry(strlit "len")(n2w len))by(apply bind_other;[discriminate|apply bind_other;[discriminate|apply bind_same]]).
assert(C:has_word entry(strlit "cap")(n2w cap))by(apply bind_other;[discriminate|apply bind_same]).
assert(New:has_word entry(strlit "nlen")(n2w(len+size)))by apply bind_same.
assert(Sz:has_word entry(strlit "expand_by")(n2w size))by(repeat(apply bind_other;[discriminate|]);exact Size).
pose proof(w2n_lt ev)as Fit.
assert(Test:eval entry expansion_cond=Some(ValWord(n2w 0))).
{ cbn[expansion_cond eval];rewrite C,New;change(Some(ValWord(if ((n2w cap:word 64) <+ n2w(len+size))%w then n2w 1 else n2w 0))=Some(ValWord(n2w 0:word 64)));rewrite (@word_lo_w2n 64),!w2n_n2w;rewrite !N.mod_small by lia;destruct(_ <? _)eqn:H;[apply N.ltb_lt in H;lia|reflexivity]. }
unfold capacity_body in B3;rewrite seq_from_skip in B3 by(rewrite if_zero by exact Test;rewrite evaluate_eqn;reflexivity).
assert(A:eval entry clear_address=Some(ValWord(n2w(base+len)))).
{ pose proof(frame_slot_read entry ev 24 _ Ev (scalar_frame_access s ev 24 M Fr ltac:(lia) eq_refl) Base)as Slot.
remember(frame_slot 24)as expr in Slot |-;unfold clear_address;fold expr || idtac;rewrite <-Heqexpr;cbn[eval extra.OPT_MMAP];rewrite Slot,L.
change(Some(ValWord(n2w base+(n2w len+n2w 0))%w)=Some(ValWord(n2w(base+len):word 64)));rewrite(proj1 WORD_ADD_0),word_add_n2w;reflexivity. }
assert(Pe:P entry)by exact(indexed_setup_same s entry ev rec root bs pl rows n bo arr tx log builder msg fence first eq_refl eq_refl eq_refl Live).
pose proof(indexed_expansion_tail_setup entry u3 clear_address expand_quantity (n2w(base+len)) size (n2w(len+size)) rv ev rec root bs pl rows n bo arr tx log builder msg fence first M Fr Root Order A Sz
ltac:(rewrite w2n_n2w,N.mod_small by lia;lia) ltac:(rewrite w2n_n2w,N.mod_small by lia;lia) New B3 Pe)as Pu.
unfold P;apply(indexed_setup_same u3);[reflexivity|reflexivity|reflexivity|exact Pu].
Qed.
End Qz1ccd.

Module Qz1cce.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Qzf99 Qz3bc Qzf6f Qz18 Qz51 Qzf70 Qz50 Qz8c Qzde Qz63 Qzc Qz55 Qz1e Qz479 Qz1c6 Qz2c8 Qzf71.
Import string.
Import mlstring.
Open Scope N_scope.

Import Ast.
Import asm.
Import Qzf9b Qz1 Qz3 Qz4d Qz150 Qzd4 Qz3d2 Qz149 Qzd3 Qzd7b Qz35d Qz544 Qzf98 Qze93 Qz5.
Local Opaque evaluate.
Import Qz12f1 Qzf9c Qz1c Qz3bc Qze67 Qz4a Qze8d Qzf9a.
Definition capacity_delta:=Op Sub [Var Local(strlit "ncap");Var Local(strlit "cap")]:exp 64.
Definition slack_start:=Op Add [frame_slot 24;Var Local(strlit "cap")]:exp 64.
Definition install_capacity:=panLang.Store(gas_addr(strlit "ev")40)(Var Local(strlit "ncap")).
Definition reserve_and_clear:=Seq(reserve_frame capacity_delta)(Seq(dynamic_clear slack_start capacity_delta)install_capacity).


Lemma eval_capacity_delta {F}(s:state 64 F) cap nc:has_word s(strlit "cap")cap ->has_word s(strlit "ncap")nc ->
eval s capacity_delta=Some(ValWord(nc-cap)%w).
Proof. intros C N;cbn[capacity_delta eval extra.OPT_MMAP];rewrite N,C;reflexivity. Qed.

Import Qz12f4 Qz1cca.
Lemma indexed_reserve_and_clear_setup {F}(s t:state 64 F) ev rec root bs pl rows n bo arr tx log builder msg fence first
(fp sp base cap nc:word 64):
mapped s ->frame_record ev ->frame_record root ->(root=ev \/w2n ev+280<=w2n root) ->
FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) ->FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) ->
w2n fp<=w2n sp ->w2n sp<=w2n ev ->scratchStart<=w2n base ->w2n base+w2n cap<=w2n fp ->w2n cap<=w2n nc ->
gas_cell s ev 24=Word base ->has_word s(strlit "cap")cap ->has_word s(strlit "ncap")nc ->
evaluate(reserve_and_clear,s)=(None,t) ->
let P:=fun u=>indexed_message_setup u ev rec root bs pl rows n bo arr tx log builder msg fence first in
P s ->P t /\locals t=locals s /\gas_cell t ev 24=Word base /\w2n base+w2n nc<=w2n ev.
Proof.
intros M Fr Root Order Fp Sp Ord Below Floor Covered Grow Base Cap New Run P Live.
destruct(seq_done _ _ _ _ Run)as(u & Alloc & Rest);destruct(seq_done _ _ _ _ Rest)as(v & Clear & Store).
destruct(reserve_frame_effect s u _ fp sp (nc-cap)%w (proj1 M)(proj1(proj1 Live)) Fp Sp Ord
(eval_capacity_delta s cap nc Cap New) Alloc)as(Room & Au & Lu & Mu & ptr & Gu).
pose proof(w2n_lt ev)as Fit;pose proof(proj1(proj2 Fr))as Roof;change(w2n ev+280<=2965299200)in Roof.
rewrite word_sub_w2n in Room by(apply WORD_LS;exact Grow).
assert(Keys:forall k,List.In k expansion_global_keys ->FLOOKUP(globals u)k=FLOOKUP(globals s)k).
{ intros k I;rewrite Gu,FLOOKUP_UPDATE;destruct(decide _)as[Eq|];[subst k;cbn in I;intuition discriminate|reflexivity]. }
assert(Ev:FLOOKUP(globals u)(strlit "ev")=Some(ValWord ev))by(rewrite Keys by(cbn;auto 9);exact(proj1(proj1(proj2(proj2(proj1 Live)))))).
assert(Cu:has_word u(strlit "cap")cap)by(unfold has_word;now rewrite Lu).
assert(Nu:has_word u(strlit "ncap")nc)by(unfold has_word;now rewrite Lu).
pose proof(mapped_preserved _ _ _ _ Alloc M)as Mapped.
assert(D:eval u slack_start=Some(ValWord(base+cap)%w)).
{ assert(Slot:eval u(frame_slot 24)=Some(ValWord base)).
{ apply(frame_slot_read u ev);[exact Ev|apply(scalar_frame_access u ev 24 Mapped Fr ltac:(lia) eq_refl)|unfold gas_cell;rewrite Mu;exact Base]. }
unfold slack_start;remember(frame_slot 24)as expr in Slot |- *;cbn[eval extra.OPT_MMAP];rewrite Slot,Cu.
change(Some(ValWord(base+(cap+n2w 0))%w)=Some(ValWord(base+cap)%w));rewrite(proj1 WORD_ADD_0);reflexivity. }
set(amount:=w2n(nc-cap)%w).
assert(Count:eval u capacity_delta=Some(ValWord(n2w amount)))by(unfold amount;rewrite n2w_w2n;exact(eval_capacity_delta u cap nc Cu Nu)).
assert(Bytes:amount=w2n nc-w2n cap)by(unfold amount;rewrite word_sub_w2n by(apply WORD_LS;exact Grow);reflexivity).
assert(Start:w2n(base+cap)%w=w2n base+w2n cap)by(unfold word_add;rewrite w2n_n2w,N.mod_small by lia;reflexivity).
destruct(dynamic_clear_range u v slack_start capacity_delta (base+cap)%w amount (proj1 Mapped) D Count
ltac:(change(amount+32<18446744073709551616);lia) ltac:(lia) Clear)as(Lv & Gv & W).
pose proof(proj1(store_keeps_bindings _ _ _ _ Store))as Lt;pose proof(proj2(store_keeps_bindings _ _ _ _ Store))as Gt.
assert(Addr:eval v(gas_addr(strlit "ev")40)=Some(ValWord(ev+n2w 40)%w))by(apply gas_address_eval;now rewrite Gv).
assert(Nv:eval v(Var Local(strlit "ncap"))=Some(ValWord nc))by(change(has_word v(strlit "ncap")nc);unfold has_word;now rewrite Lv).
pose proof(proj2(proj2(stored_word _ _ _ _ _ _ Addr Nv Store)))as Wt.
assert(At:guest_arenas t).
{ destruct Au as(h & f & top & Ptr & Good);exists h,f,top;split;[unfold arena_pointers;rewrite Gt,Gv;exact Ptr|exact Good]. }
assert(High:forall a,w2n ev<=w2n a ->a<>(ev+n2w 40)%w ->memory t a=memory s a).
{ intros a H Diff;rewrite Wt by exact Diff;rewrite W by(right;lia);now rewrite Mu. }
split;[|split;[congruence|split;[|lia]]].
- pose proof(evaluate_invariants _ _ _ _ Run)as(Dom & _ & End & _).
apply(indexed_expansion_frame s t ev rec root bs pl rows n bo arr tx log builder msg fence first Fr Root Order At);try assumption.
+ intros k I;rewrite Gt,Gv;apply Keys;exact I.
+ split;[intros a H;rewrite Wt by(apply scratch_frame_slot_disjoint;try exact Fr;lia);rewrite W by(left;lia);now rewrite Mu|intros a H _ Dif;exact(High a H Dif)].
- unfold gas_cell;rewrite High;[exact Base|rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia|intro E;apply(proj1(Qz68.offset_equal ev 24 40 eq_refl eq_refl))in E;discriminate E].
Qed.
End Qz1cce.

Module Qz1ccf.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Qzf99 Qz3bc Qzf6f Qz18 Qz51 Qzf70 Qz50 Qz8c Qzde Qz63 Qzc Qz55 Qz1e Qz479 Qz1c6 Qz2c8 Qzf71.
Import string.
Import mlstring.
Open Scope N_scope.

Import Ast.
Import asm.
Import Qzf9b Qz1 Qz3 Qz4d Qz150 Qzd4 Qz3d2 Qz149 Qzd3 Qzd7b Qz35d Qz544 Qzf98 Qze93 Qz5.
Local Opaque evaluate.
Import Qz12f1 Qzf9c Qz1c Qz3bc Qze67 Qz4a Qze8d Qzf9a.
Import Qz12f4 Qz40.
Definition cap_name:=strlit "ncap".
Definition growth_choice:=match growth_arm with Dec _ _ _ (Seq p _)=>p|_=>panLang.Skip end.
Definition initial_capacity:=match growth_arm with Dec _ _ e _=>e|_=>panLang.Const(n2w 0) end.
Definition proposed_capacity (c len:word 64):=if w2n c <? w2n len then (len+n2w 1024)%w else c.
Definition choice_state {F}(s:state 64 F)(c len:word 64):=
if w2n c <? w2n len then set_var cap_name(ValWord(len+n2w 1024)%w)s else s.
Lemma doubled_capacity {F}(s:state 64 F) cap:has_word s(strlit "cap")cap ->
eval s initial_capacity=Some(ValWord(cap*n2w 2)%w).
Proof. intro C;cbn[initial_capacity growth_arm expand_body function_body guestFn_extend_memory body eval extra.OPT_MMAP];rewrite C;reflexivity. Qed.
Lemma capacity_choice_run {F}(s t:state 64 F)c len:
has_word s cap_name c ->has_word s(strlit "nlen")len ->evaluate(growth_choice,s)=(None,t) ->
t=choice_state s c len.
Proof.
intros C L E.
change(evaluate(If(Cmp Lower (Var Local cap_name)(Var Local(strlit "nlen")))
(Assign Local cap_name(Op Add[Var Local(strlit "nlen");panLang.Const(n2w 1024)]))panLang.Skip,s)=(None,t))in E.
rewrite evaluate_eqn in E;cbn[evaluate_body eval]in E;rewrite C,L in E.
cbn[ValWord]in E;change(word_cmp Lower c len)with(c <+ len)%w in E;rewrite word_lo_w2n in E;unfold choice_state.
destruct(w2n c <? w2n len);cbn[ValWord]in E.
- change(bool_decide(n2w 1=n2w 0:>word 64))with false in E;cbn iota in E.
rewrite evaluate_eqn in E;cbn[evaluate_body eval extra.OPT_MMAP]in E;rewrite L in E;cbn in E;destruct(is_valid_value _ _ _ _)in E;[|discriminate E].
change(n2w 1024+n2w 0:word 64)%w with(n2w 1024:word 64)in E;injection E as <-;reflexivity.
- change(bool_decide(n2w 0=n2w 0:>word 64))with true in E;cbn iota in E;rewrite evaluate_eqn in E;injection E as <-;reflexivity.
Qed.
Lemma proposed_room c len:w2n len+1024<dimword 64 ->w2n len<=w2n(proposed_capacity c len).
Proof.
intros Fit;unfold proposed_capacity;destruct(w2n c <? w2n len)eqn:Small;[|apply N.ltb_ge in Small;exact Small].
unfold word_add;rewrite w2n_n2w;change(w2n(n2w 1024:word 64))with 1024;rewrite N.mod_small by lia;lia.
Qed.

Import Qz12f7 Qz1cca Qz1cce.
Theorem indexed_growth_arm_setup {F}(s t:state 64 F) ev rec root bs pl rows n bo arr tx log builder msg fence first
(fp sp base cap newlen:word 64):
mapped s ->frame_record ev ->frame_record root ->(root=ev \/w2n ev+280<=w2n root) ->
FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) ->FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) ->
w2n fp<=w2n sp ->w2n sp<=w2n ev ->scratchStart<=w2n base ->w2n base+w2n cap<=w2n fp ->
w2n cap<=w2n newlen ->w2n newlen+1024<dimword 64 ->
gas_cell s ev 24=Word base ->has_word s(strlit "cap")cap ->has_word s(strlit "nlen")newlen ->
evaluate(growth_arm,s)=(None,t) ->
let P:=fun u=>indexed_message_setup u ev rec root bs pl rows n bo arr tx log builder msg fence first in
P s ->P t /\gas_cell t ev 24=Word base /\w2n base+w2n newlen<=w2n ev /\
(forall k w,k<>cap_name ->has_word s k w ->has_word t k w).
Proof.
intros M Fr Root Order Fp Sp Ord Below Floor Covered Increase Safe Base Cap New Run P Live.
change(evaluate(Dec cap_name One initial_capacity(Seq growth_choice reserve_and_clear),s)=(None,t))in Run.
destruct(normal_decl _ _ _ _ _ _ Run)as(v & u & Calc & Body & ->).
rewrite(doubled_capacity s cap Cap)in Calc;injection Calc as <-.
set(d:=(cap*n2w 2)%w);set(en:=set_var cap_name(ValWord d)s).
change(evaluate(Seq growth_choice reserve_and_clear,en)=(None,u))in Body.
destruct(seq_done _ _ _ _ Body)as(mid & Choose & Rest).
assert(L:has_word en(strlit "nlen")newlen)by(apply bind_other;[discriminate|exact New]).
pose proof(capacity_choice_run en mid d newlen (bind_same _ _ _) L Choose)as Eq;subst mid.
set(after:=choice_state en d newlen)in *;set(nc:=proposed_capacity d newlen).
assert(Cover:w2n newlen<=w2n nc)by apply(proposed_room _ _ Safe).
assert(Keep:forall k w,k<>cap_name ->has_word s k w ->has_word after k w).
{ intros k w Dif H;unfold after,choice_state;destruct(_ <? _);repeat(apply bind_other;[congruence|]);exact H. }
assert(Nc:has_word after cap_name nc)by(unfold after,choice_state,nc,proposed_capacity;destruct(_ <? _);apply bind_same).
assert(Ca:has_word after(strlit "cap")cap)by(apply Keep;[discriminate|exact Cap]).
assert(Same:memory_globals after=memory_globals s)by(unfold after,choice_state;destruct(_ <? _);reflexivity).
assert(Dom:memaddrs after=memaddrs s)by(unfold after,choice_state;destruct(_ <? _);reflexivity).
assert(Endian:be after=be s)by(unfold after,choice_state;destruct(_ <? _);reflexivity).
assert(Ma:mapped after)by(unfold after,choice_state;destruct(_ <? _);exact M).
pose proof(indexed_setup_same s after ev rec root bs pl rows n bo arr tx log builder msg fence first Same Dom Endian Live)as Pa.
assert(Gl:globals after=globals s)by exact(f_equal snd Same).
assert(Ba:gas_cell after ev 24=Word base)by(unfold gas_cell;rewrite(f_equal fst Same:memory after=memory s);exact Base).
destruct(indexed_reserve_and_clear_setup after u ev rec root bs pl rows n bo arr tx log builder msg fence first fp sp base cap nc
Ma Fr Root Order ltac:(now rewrite Gl) ltac:(now rewrite Gl) Ord Below Floor Covered ltac:(lia) Ba Ca Nc Rest Pa)as(Pu & Lu & Bu & Room).
split;[unfold P;apply(indexed_setup_same u);[reflexivity|reflexivity|reflexivity|exact Pu]|].
split;[exact Bu|split;[lia|]].
intros k w Dif H;apply leave_word;[congruence|unfold has_word;rewrite Lu;apply Keep;assumption].
Qed.
End Qz1ccf.

Module Qz1cd0.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Qzf99 Qz3bc Qzf6f Qz18 Qz51 Qzf70 Qz50 Qz8c Qzde Qz63 Qzc Qz55 Qz1e Qz479 Qz1c6 Qz2c8 Qzf71.
Import string.
Import mlstring.
Open Scope N_scope.

Import Ast.
Import asm.
Import Qzf9b Qz1 Qz3 Qz4d Qz150 Qzd4 Qz3d2 Qz149 Qzd3 Qzd7b Qz35d Qz544 Qzf98 Qze93 Qz5.
Local Opaque evaluate.
Import Qzf9c Qz12f7 Qz8b1.
Import Qz1cca Qz1ccc Qz1ccf.
Theorem indexed_expansion_with_growth {F}(s t:state 64 F) ev rec root bs pl rows n bo arr tx log builder msg fence first
(base len cap size:N)(fp sp:word 64) rv:
mapped s ->frame_record ev ->frame_record root ->(root=ev \/w2n ev+280<=w2n root) ->
gas_cell s ev 24=Word(n2w base) ->gas_cell s ev 32=Word(n2w len) ->gas_cell s ev 40=Word(n2w cap) ->
has_word s(strlit "expand_by")(n2w size) ->n2w size<>(n2w 0:word 64) ->
FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) ->FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) ->
w2n fp<=w2n sp ->w2n sp<=w2n ev ->scratchStart<=base ->base+cap<=w2n fp ->
cap<len+size ->len+size+1024<dimword 64 ->
evaluate(expand_body,s)=(Some(panSem.Return rv),t) ->
let P:=fun u=>indexed_message_setup u ev rec root bs pl rows n bo arr tx log builder msg fence first in
P s ->P t.
Proof.
intros M Fr Root Order Base Len Cap Size NZ Fp Sp Ord Below Floor Limit Growing Safe Run P Live.
pose proof(proj1(proj1(proj2(proj2(proj1 Live)))))as Ev.
assert(Guard:eval s(Cmp Equal expand_quantity(panLang.Const(n2w 0)))=Some(ValWord(n2w 0))).
{ cbn[expand_quantity eval];rewrite Size;cbn[word_cmp];change(Some(ValWord(if bool_decide(n2w size=n2w 0:>word 64) then n2w 1 else n2w 0))=Some(ValWord(n2w 0:word 64)));destruct(bool_decide(n2w size=n2w 0:>word 64))eqn:E;[apply bool_decide_spec in E;contradiction|reflexivity]. }
rewrite expansion_split,seq_from_skip in Run by(rewrite if_zero by exact Guard;rewrite evaluate_eqn;reflexivity).
unfold expansion_decls in Run.
destruct(returned_decl _ _ _ _ _ _ _ Run)as(v1 & u1 & R1 & B1 & ->).
rewrite(frame_slot_read s ev 32 _ Ev (scalar_frame_access s ev 32 M Fr ltac:(lia) eq_refl) Len)in R1;injection R1 as <-.
destruct(returned_decl _ _ _ _ _ _ _ B1)as(v2 & u2 & R2 & B2 & ->).
change(eval s(frame_slot 40)=Some v2)in R2.
rewrite(frame_slot_read s ev 40 _ Ev (scalar_frame_access s ev 40 M Fr ltac:(lia) eq_refl) Cap)in R2;injection R2 as <-.
destruct(returned_decl _ _ _ _ _ _ _ B2)as(v3 & u3 & R3 & B3 & ->).
lazymatch type of R3 with eval ?st _=_=>set(cstate:=st)in R3 end.
assert(CL:has_word cstate(strlit "len")(n2w len))by(apply bind_other;[discriminate|apply bind_same]).
assert(CS:has_word cstate(strlit "expand_by")(n2w size))by(apply bind_other;[discriminate|apply bind_other;[discriminate|exact Size]]).
change(eval cstate(add_locals "len" "expand_by")=Some v3)in R3.
rewrite(add_locals_eval _ _ _ _ _ CL CS),word_add_n2w in R3;injection R3 as <-.
lazymatch type of B3 with evaluate(_,?v)=_=>set(entry:=v)in B3 end.
assert(L:has_word entry(strlit "len")(n2w len))by(apply bind_other;[discriminate|apply bind_other;[discriminate|apply bind_same]]).
assert(C:has_word entry(strlit "cap")(n2w cap))by(apply bind_other;[discriminate|apply bind_same]).
assert(New:has_word entry(strlit "nlen")(n2w(len+size)))by apply bind_same.
assert(Sz:has_word entry(strlit "expand_by")(n2w size))by(repeat(apply bind_other;[discriminate|]);exact Size).
pose proof(w2n_lt ev)as Fit.
assert(Test:eval entry expansion_cond=Some(ValWord(n2w 1))).
{ cbn[expansion_cond eval];rewrite C,New;change(Some(ValWord(if ((n2w cap:word 64) <+ n2w(len+size))%w then n2w 1 else n2w 0))=Some(ValWord(n2w 1:word 64)));rewrite (@word_lo_w2n 64),!w2n_n2w;rewrite !N.mod_small by lia;destruct(_ <? _)eqn:H;[reflexivity|apply N.ltb_ge in H;lia]. }
unfold capacity_body in B3.
destruct(returning_sequence (If expansion_cond growth_arm panLang.Skip) _ _ _ _ eq_refl B3)as(mid & Branch & Tail).
rewrite(evaluate_eqn(If _ _ _))in Branch;cbn[evaluate_body]in Branch;rewrite Test in Branch.
change(bool_decide(n2w 1=n2w 0:>word 64))with false in Branch;cbn iota in Branch.
assert(Pe:P entry)by exact(indexed_setup_same s entry ev rec root bs pl rows n bo arr tx log builder msg fence first eq_refl eq_refl eq_refl Live).
destruct(indexed_growth_arm_setup entry mid ev rec root bs pl rows n bo arr tx log builder msg fence first fp sp (n2w base)(n2w cap)(n2w(len+size)) M Fr Root Order Fp Sp Ord Below
ltac:(rewrite w2n_n2w,N.mod_small by lia;lia) ltac:(rewrite !w2n_n2w,!N.mod_small by lia;lia)
ltac:(rewrite !w2n_n2w,!N.mod_small by lia;lia) ltac:(rewrite w2n_n2w,N.mod_small by lia;lia) Base C New Branch Pe)as(Pm & Bm & Room & Keep).
rewrite !w2n_n2w,!N.mod_small in Room by lia.
assert(Mm:mapped mid)by exact(mapped_preserved _ _ _ _ Branch (M:mapped entry)).
assert(Lm:has_word mid(strlit "len")(n2w len))by(apply Keep;[discriminate|exact L]).
assert(A:eval mid clear_address=Some(ValWord(n2w(base+len)))).
{ pose proof(frame_slot_read mid ev 24 _ (proj1(proj1(proj2(proj2(proj1 Pm))))) (scalar_frame_access mid ev 24 Mm Fr ltac:(lia) eq_refl) Bm)as Slot.
unfold clear_address;remember(frame_slot 24)as expr in Slot |- *;cbn[eval extra.OPT_MMAP];rewrite Slot,Lm.
change(Some(ValWord(n2w base+(n2w len+n2w 0))%w)=Some(ValWord(n2w(base+len):word 64)));rewrite(proj1 WORD_ADD_0),word_add_n2w;reflexivity. }
pose proof(indexed_expansion_tail_setup mid u3 clear_address expand_quantity (n2w(base+len)) size (n2w(len+size)) rv ev rec root bs pl rows n bo arr tx log builder msg fence first Mm Fr Root Order A (Keep (strlit "expand_by")(n2w size) ltac:(discriminate) Sz)
ltac:(rewrite w2n_n2w,N.mod_small by lia;lia) ltac:(rewrite w2n_n2w,N.mod_small by lia;lia) (Keep (strlit "nlen")(n2w(len+size)) ltac:(discriminate) New) Tail Pm)as Pu.
unfold P;apply(indexed_setup_same u3);[reflexivity|reflexivity|reflexivity|exact Pu].
Qed.
End Qz1cd0.

Module Qz1cd1.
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
Import Qzc Qz10 Qz3 Qz5 Qz4bf Qz4c4 Qz8c Qz7.
Open Scope N_scope.
Import Qz1 Qz18 Qzd4 Qzd3 Qz149 Qzde Qz3b9 Qz6ff Qz4ef.
Import Qz415 Qz16d Qz51 Qz50 Qz68 Qz1c Qz42.
Import Qz712 Qz1ca Qz1d2 Qz4d Qz8f Qz81 Qz5c Qz1cb.
Import Qz86c Qze4a Qz1d1 Qze0 Qzfc Qz2e9 Qz55 Qz56 Qz4ee Qz2c0 Qz3d2 Qzf7 Qz1c7 Qz67 Qz175 Qz3b5 Qz320 Qze4b Qz173.
Import Qze4c.
Import alignment.
Import Qze4d Qzd81 Qzd80 Qze1 Qz2ac Qze3 Qz63 Qz6f5 Qzd7b Qz14a Qz23 Qz4a Qz2c4 Qz49e Qz2c2 Qze4a Qz1e Qz3de Qz81.
Import SourceSemantics Parameters.
Import Qze4e Qze49.
Import Qz4e7 Qze4f Qzdbb Qzdb3 Qz159 Qz4e8.
Import Qz2b5 Qzf2 Qze91 Qze43 Qze93 Qze99 Qze50 Qzf01 Qzf52 Qzf53 Qzf21 Qzef6 Qzf0c Qzdbc Qzf55 Qz17c ProtectedGlobal Qzc08 Qzc06 Qze96 Qzebc.
Import Qzf62 Qzf26 Qzf61 Qzf65 Qz2c5.
Import Qzf66 Qzd78.
Import Qzf64 Qzf63 Qzf45.
Import Qzf69.
Import Qz54 Qz55.
Import Qzf6d Qz872 Qz480.
Import Qzf6b Qzf57 Qz1cc Qze0 Qzfc Qzf68.
Import Qzf6e Qz2c8 Qzf6f Qzf71 Qz31e Qz479.
Import Qzf73 Qzf8b.
Import Qzf8c Qzf97.
Import Qzf9a Qzf98.
Import Qzf9c.

Import Qzfa2.
Import Qz127b.
Import Qz1cca Qz1ccd Qz1cd0.
Lemma indexed_placed_expansion_returns {F} op(u v out:state 64 F) ev rec root bs pl rows n bo arr tx log builder msg fence first val:
(op=244 \/op=250) ->mapped u ->frame_record ev ->w2n rec+104<=w2n ev ->frame_record root ->(root=ev \/w2n ev+280<=w2n root) ->
reached(setup_prefix op)u expand_body v ->indexed_message_setup v ev rec root bs pl rows n bo arr tx log builder msg fence first ->
FLOOKUP(locals v)(strlit "expand_by")<>Some(ValWord(n2w 0:word 64)) ->evaluate(expand_body,v)=(Some(panSem.Return val),out) ->
placed_frame_buffer v ev ->indexed_message_setup out ev rec root bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros Op Mu Ev Gap Fr Order R Pv Nonzero Expand (fp & Fp & Floor & Len & Cap).
pose proof(path_mapped _ _ _ _ Mu R)as Mv;destruct(handler_request_bound op u v Op (proj1 Mu) R)as(amount & Sz & Bound).
destruct(proj1(proj2(proj1 Pv)))as(f & sp & Fp' & Sp & Ord & Below);rewrite Fp in Fp';injection Fp' as <-.
pose proof(proj1(proj2 Ev))as Roof;change(w2n ev+280<=2965299200)in Roof.
assert(Safe:w2n(load_table(memory v)ev 32)+w2n amount+1024<dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
set(base:=load_table(memory v)ev 24)in *;set(len:=load_table(memory v)ev 32)in *;set(cap:=load_table(memory v)ev 40)in *.
assert(B:gas_cell v ev 24=Word(n2w(w2n base)))by(rewrite n2w_w2n;apply load_cell_word).
assert(L:gas_cell v ev 32=Word(n2w(w2n len)))by(rewrite n2w_w2n;apply load_cell_word).
assert(C:gas_cell v ev 40=Word(n2w(w2n cap)))by(rewrite n2w_w2n;apply load_cell_word).
assert(Sz':has_word v(strlit "expand_by")(n2w(w2n amount)))by(now rewrite n2w_w2n).
assert(NZ:n2w(w2n amount)<>(n2w 0:word 64))by(intro E;apply Nonzero;rewrite <-E;exact Sz').
destruct(N.le_gt_cases (w2n len+w2n amount)(w2n cap))as[Within|Grow].
- exact(indexed_expansion_within_capacity v out ev rec root bs pl rows n bo arr tx log builder msg fence first
(w2n base)(w2n len)(w2n cap)(w2n amount) val Mv Ev Fr Order B L C Sz' NZ Floor Within ltac:(lia) Expand Pv).
- exact(indexed_expansion_with_growth v out ev rec root bs pl rows n bo arr tx log builder msg fence first
(w2n base)(w2n len)(w2n cap)(w2n amount)fp sp val Mv Ev Fr Order B L C Sz' NZ Fp Sp Ord ltac:(lia) Floor Cap Grow Safe Expand Pv).
Qed.
End Qz1cd1.

Module Qz1cd2.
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
Import Qzc Qz10 Qz3 Qz5 Qz4bf Qz4c4 Qz8c Qz7.
Open Scope N_scope.
Import Qz1 Qz18 Qzd4 Qzd3 Qz149 Qzde Qz3b9 Qz6ff Qz4ef.
Import Qz415 Qz16d Qz51 Qz50 Qz68 Qz1c Qz42.
Import Qz712 Qz1ca Qz1d2 Qz4d Qz8f Qz81 Qz5c Qz1cb.
Import Qz86c Qze4a Qz1d1 Qze0 Qzfc Qz2e9 Qz55 Qz56 Qz4ee Qz2c0 Qz3d2 Qzf7 Qz1c7 Qz67 Qz175 Qz3b5 Qz320 Qze4b Qz173.
Import Qze4c.
Import alignment.
Import Qze4d Qzd81 Qzd80 Qze1 Qz2ac Qze3 Qz63 Qz6f5 Qzd7b Qz14a Qz23 Qz4a Qz2c4 Qz49e Qz2c2 Qze4a Qz1e Qz3de Qz81.
Import SourceSemantics Parameters.
Import Qze4e Qze49.
Import Qz4e7 Qze4f Qzdbb Qzdb3 Qz159 Qz4e8.
Import Qz2b5 Qzf2 Qze91 Qze43 Qze93 Qze99 Qze50 Qzf01 Qzf52 Qzf53 Qzf21 Qzef6 Qzf0c Qzdbc Qzf55 Qz17c ProtectedGlobal Qzc08 Qzc06 Qze96 Qzebc.
Import Qzf62 Qzf26 Qzf61 Qzf65 Qz2c5.
Import Qzf66 Qzd78.
Import Qzf64 Qzf63 Qzf45.
Import Qzf69.
Import Qz54 Qz55.
Import Qzf6d Qz872 Qz480.
Import Qzf6b Qzf57 Qz1cc Qze0 Qzfc Qzf68.
Import Qzf6e Qz2c8 Qzf6f Qzf71 Qz31e Qz479.
Import Qzf73 Qzf8b.
Import Qzf8c Qzf97.
Import Qzf9a Qzf98.
Import Qzf9c.

Import Qz4f9 Qz61c Qz318 Qz415 Qz44a.
Import Qzfa1 Qzfa0 Qzf8a.
Import Qzfa2 Qz4f5.
Import Qz8b1 Qz18 Qz871 Qz12c1 Qz127b Qz8b6 Qz68 Qz51 Qz50 Qz3e4.
Import Qzf95 Qzf90 Qz12dd Qz12d0 Qzf88 Qz12da.
Import Qz12ec Qz12ef Qzf75.
Import Qz12fb Qzf89.
Import Qz12e9 Qz12ea.
Definition remaining_setup_call f:=post_price_allow f &&negb(bool_decide(f=strlit "ext_code_of")).
Example remaining_setup_checks op:op=244 \/op=250 ->
fallthrough_check(buffer_warm_leaf op)remaining_setup_call(setup_prefix op)=true /\
fallthrough_check buffer_setup_leaf remaining_setup_call(after_code_lookup op)=true.
Proof. intros[->| ->];vm_compute;repeat match goal with |-context[excluded_middle_informative ?P]=>let yes:=fresh in let No:=fresh in destruct(excluded_middle_informative P)as[yes|No];[|exfalso;apply No;reflexivity] end;auto. Qed.
Import Qz12fc Qz1cca Qz1cd1 Qz12fd.
Theorem indexed_remaining_setup_invocation {F} op(s:state 64 F)ev rec root bs pl rows n bo arr tx log builder msg fence first:
(op=244 \/op=250) ->mapped s ->frame_record ev ->w2n rec+104<=w2n ev ->frame_record root ->(root=ev \/w2n ev+280<=w2n root) ->
let P:=fun v=>indexed_message_setup v ev rec root bs pl rows n bo arr tx log builder msg fence first in
forall q f args,remaining_setup_call f=true ->calls_here q f args ->returned_invocation(setup_prefix op)s(fun v=>P v /\placed_frame_buffer v ev)q f args.
Proof.
intros Op M Fr Gap Root Order P q f args Allow Here x p ls rt rv z R (Px & B) Entry Run.
assert(Same:forall x y:state 64 F,state_frame y=state_frame x ->P x ->P y).
{ intros u v E;exact(indexed_setup_same u v ev rec root bs pl rows n bo arr tx log builder msg fence first (f_equal (@memory_globals _) E) (f_equal (@memaddrs _ _) E) (f_equal (@be _ _) E)). }
apply andb_true_iff in Allow as[Allow NotExt];apply andb_true_iff in Allow as[Allowed Exclude];pose proof(path_mapped _ _ _ _ M R)as Mx;pose proof(entered_setup_site _ _ _ _ _ _ _ _ _ R Here Entry)as Site.
set(en:=set_locals ls(dec_clock x))in *;assert(Pen:P en)by exact(Same x en eq_refl Px).
assert(Be:placed_frame_buffer en ev)by exact(buffer_data_transfer x en ev eq_refl B).
pose proof Entry as(vs & _ & L & _);assert(Ev:active_child x ev)by exact(proj1(proj1(proj2(proj2(proj1 Px))))).
apply orb_true_iff in Allowed as[Named|Read].
2:{ rewrite(proj1 Mx)in L;pose proof(arithmetic_reader_sound 12 f Read vs p ls rt L en z _ (proj1 Mx) Run)as Data.
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & Byte & _);split;[exact(indexed_setup_same en z ev rec root bs pl rows n bo arr tx log builder msg fence first Data D Byte Pen)|exact(buffer_data_transfer en z ev Data Be)]. }
unfold setup_effect_names in Named;apply member_name_in in Named;destruct Named as[<-|[<-|Names]].
+ split;[exact(gas_price_entry x z ev rec root bs pl rows n bo arr tx log builder msg fence first _ args p ls rt _ Mx Fr Root Order (or_introl eq_refl) Px Entry Run)|exact(slot_buffer x z (strlit "charge_gas") args p ls rt ev _ eq_refl Mx Ev Entry Run B)].
+ split;[exact(gas_price_entry x z ev rec root bs pl rows n bo arr tx log builder msg fence first _ args p ls rt _ Mx Fr Root Order (or_intror eq_refl) Px Entry Run)|].
assert(Fn:FLOOKUP guest_table(strlit "extend_memory_cost2")=Some([(strlit "s1",Comb[One;One;One;One]);(strlit "n1",Comb[One;One;One;One]);(strlit "s2",Comb[One;One;One;One]);(strlit "n2",Comb[One;One;One;One])],(expansion_cost,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 Mx) Fn L)as ->.
exact(buffer_data_transfer x z ev (combined_quote_data en z ev rv Mx Fr Ev Run) B).
+ destruct Names as[<-|[<-|[<-|[<-|[]]]]];try discriminate Exclude.
* discriminate NotExt.
* assert(Fe:FLOOKUP guest_table(strlit "extend_memory")=Some([(strlit "expand_by",One)],(expand_body,One)))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 Mx) Fe L)as ->.
destruct(classical_dec(FLOOKUP(locals en)(strlit "expand_by")=Some(ValWord(n2w 0:word 64))))as[Zero|NZ].
-- pose proof(empty_expansion_returns en z rv Zero Run)as Eq;split;[exact(Same en z Eq Pen)|exact(buffer_data_transfer en z ev (f_equal (@memory_globals _) Eq) Be)].
-- split;[exact(indexed_placed_expansion_returns op s en z ev rec root bs pl rows n bo arr tx log builder msg fence first rv Op M Fr Gap Root Order Site Pen NZ Run Be)|exact(placed_expansion_buffer_after op s en z ev rec root bs pl rows n bo arr tx log builder msg fence first rv Op M Fr Gap Root Order Site (proj1 Pen) NZ Run Be)].
Qed.
End Qz1cd2.

Module Qz1cd3.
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
Import SourceSemantics Parameters.


Import Qzdf5 Qze19 Qzd65 Qz8b8 Qz957 Qz5d5 Qzaff Qz4a Qzb00 Qzaea Qz5 Qz3.
Import Qz81 Qze1 Qze0 Qz5bf Qz17c Qz3ad Qz5c0 Qz317 Qz600 Qz5fa Qz5ff Qz382.
Import Qz3b3 Qz1 Qz3ab Qz333 Qz3ac ProtectedGlobal Qz6ac Qz628 Qz318 Qz6ad Qz876 Qz877.
Import Qz1e Qz32b Qz330 Qz88f Qz8f Qz18 Qz173 Qz7 Qz55 Qz8c Qze3 Qz4ff.
Import Qz32a Qz890 Qz8b9 Qz8d0 Qz4a6 Qz4a5 Qz4f9 Qz3b8 Qzf7 Qz159 Qz4f Qz31e.
Import Qz2db Qz2ac Qz23 Qz453 Qz8d4 Qz6aa Qz6a4 Qz6a6 Qz6a5 Qz184 Qz64a.
Import Qz44a Qz874 Qz8cb Qz8dd Qz676 Qz8de Qz450 Qzd4 Qz67 Qz8ec Qz44f Qz8eb.
Import Qz8f3 Qz8ea Qz8e6 Qz7c5 Qz8f4 Qz362 Qz883 Qze6 Qz8f5 Qz8fd Qz8fe Qz8ff.
Import Qz908 Qz8f6 Qzae4 Qzae5 Qzb01 Qzae6 Qzb02 Qzb03 Qzb1d Qzb5f Qzb9c Qzb1e.
Import Qzb5c Qzb5b Qz82c Qzb9d Qzba0 Qz31b Qzc4a Qzc53 Qzc54 Qz63 Qzc55 Qzc7f.
Import Qzc80 Qzc75 Qz1c6 Qzc49 Qzc81 Qzc87 Qzc85 Qzc88 Qz624 Qzcab Qzcac Qzc77.
Import Qzc63 Qzc60 Qzfc Qz2e9 Qz4fa Qzcad Qz1c2 Qzcb0 Qzcaf Qz1c3 Qzcb3 Qzcb8.
Import Qzcb9 Qzd1f Qzd20 Qzd21 Qzd22 Qzd23 Qzd45 Qzd43 Qzd41 Qzd46 Qzd57 Qzd58.
Import Qzcc1 Qzcc3 Qzcc2 Qz54 Qz8f2 Qzc0b Qzd59 Qzc0c Qzc08 Qzcca Qzcb7 Qzd5a.
Import Qzd4f Qzd52 Qzc09 Qz8c5 Qzd5b Qz5ad Qzc06 Qz663 Qzc07 Qz662 Qz670 Qzd5e.
Import Qzd5d Qzd5f Qz8c3 Qzd60 Qzd64 Qzd6f Qz6a8 Qzd71 Qzdda Qz455 Qz319 Qz2f2.
Import Qz197 Qzcee Qzd14 Qz8e9 Qz8d7 Qzd13 Qzddb Qzde3 Qzde4 Qzcdb Qze1a Qze1b.
Import Qzddc Qzdf7 Qze1c Qzcda Qzcbf Qzde6 Qzdef Qz679 Qzd66 Qze31 Qze32.
Import Qze3f Qz621 Qze41 Qzd0e Qzde Qzef6 Qzf0c Qz1283 Qz1284 Qzf01 Qz1285 Qzf1c.
Import Qz1286 Qzf18 Qze97 Qze99 Qz1287 Qz128a Qz1280 Qz127e Qzf19 Qz1282.
Import Qz1281 Qz1295 Qz1296 Qz1297 Qz1299 Qz12b4 Qz129a Qz12b3 Qz12b8 Qz12ba Qz12bb.
Import Qzc Qz10 Qz4bf Qz4c4 Qzd3 Qz149 Qz3d2 Qz3b9 Qz6ff Qz4ef Qz415.
Import Qz16d Qz51 Qz50 Qz68 Qz1c Qz42 Qz712 Qz1ca Qz1d2 Qz4d Qz5c.
Import Qz1cb Qz86c Qze4a Qz1d1 Qz56 Qz4ee Qz2c0 Qz1c7 Qz175 Qz3b5 Qz320 Qze4b.
Import Qze4c Qze4d Qzd81 Qzd80 Qz6f5 Qzd7b Qz14a Qz2c4 Qz49e Qz2c2 Qz3de.
Import Qze4e Qze49 Qz4e7 Qze4f Qzdbb Qzdb3 Qz4e8 Qz2b5 Qzf2 Qze91.
Import Qze43 Qze93 Qze50 Qzf52 Qzf53 Qzf21 Qzdbc Qzf55 Qze96 Qzebc Qzf62 Qzf26.
Import Qzf61 Qzf65 Qz2c5 Qzf66 Qzd78 Qzf64 Qzf63 Qzf45 Qzf69.
Import Qzf6b Qzf68 Qzf6d Qz872 Qz480 Qzf57 Qz1cc Qz2c8 Qzf6f Qzf71 Qz479.
Import Qz17a Qzf74 Qz871 Qzf70 Qz17b Qzf6e Qzf75 Qz4f5 Qzf88 Qzf89 Qz158 Qzf73.
Import Qzf8a Qzf90 Qzf8b Qze67 Qzf92 Qzf86 Qz150 Qzf93 Qzf91 Qzf94 Qzf95.
Import Qz9a6 Qz12d1 Qz12dd Qz12da Qz127b Qz12c1 Qz12e2 Qz12bc Qz12de Qz12e7.
Import Qz12e8.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import Qz12e9 Qz12cd.

Import Qze4c.
Import Qze4e Qze49.
Import Qz2b5 Qzf2 Qze91 Qze43 Qze93 Qze99 Qze50 Qzf01 Qzf52 Qzf53 Qzf21 Qzef6 Qzf0c Qzdbc Qzf55 Qz17c ProtectedGlobal Qzc08 Qzc06 Qze96 Qzebc.
Import Qzf62 Qzf26 Qzf61 Qzf65 Qz2c5.
Import Qzf66 Qzd78.
Import Qzf64 Qzf63 Qzf45.
Import Qzf69.
Import Qz54 Qz55.
Import Qzf6d Qz872 Qz480.
Import Qzf6b Qzf57 Qze0 Qzfc Qzf68.
Import Qzf6f Qz31e Qz479.
Import Qz17a Qzf74 Qz871 Qzf71 Qzf70 Qz17b Qz2c8 Qz8c.
Import Qzf6e Qzf75 Qz4f5 Qz1cc.
Import Qzf88 Qzf89 Qz158.

Import Qzf90 Qzf8b.
Import Qz679 Qze67 Qzf92 Qzf86 Qz150 Qz68.
Import Qzf93 Qzf91.
Import Qzf73 Qzf8a Qzf8c Qzf96.
Import Qzf97 Qz12eb Qz12e8 Qz12c1 Qz127b.
Import Qz105f Qz12fc Qz12ea.
Import Qz187b Qz1cc9.
Import Qz1ccb Qz1cd2 Qz1cca Qz1c62.
Theorem indexed_handler_setup {scope:prog 64} input ctxt s0 k sys dispatch op s t lower ev rec root bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in reached Qz1e.entry_call start main sys ->
reached main sys scope dispatch ->reached scope dispatch (operand_suffix op)s ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n bs ->storage_key_order bs tx ->
(op=244 \/op=250) ->frame_record ev ->w2n rec+104<=w2n ev ->frame_record root ->(root=ev \/w2n ev+280<=w2n root) ->
let name:=masked_operand_name op in let P:=fun u=>indexed_message_setup u ev rec root bs pl rows n bo arr tx log builder msg fence first in
P s ->placed_frame_buffer s ev ->has_word s name(ev+n2w 240)%w ->evaluate(setup_prefix op,s)=(None,t) ->
P t /\placed_frame_buffer t ev.
Proof.
intros D start main Sys Active Parent U Saved Time Floor Order Op Fr Gap Root Geo name P Ps Buf Key Run.
assert(Mstart:mapped start)by(split;[exact(evaluate_decls_functions (set_structs ctxt(sourceInitialState input)) guestAst s0 D)|exact(Qz23.declaration_domain guestAst (set_structs ctxt(sourceInitialState input)) s0 D)]).
pose proof(path_mapped _ _ _ _ (path_mapped _ _ _ _ (path_mapped _ _ _ _ Mstart Sys)Active)Parent)as M.
assert(Origins:call_origins scope dispatch(setup_prefix op)s).
{ intros q x f args b ls rt At Here Enter;eapply reached_trans;[exact Parent|exact(before_mark_call_origins started_mark (operand_suffix op)s q x f args b ls rt At Here Enter)]. }
set(J:=fun u=>P u /\placed_frame_buffer u ev).
assert(Same:forall x y:state 64 _,state_frame y=state_frame x ->J x ->J y).
{ intros x y E (Px & B);split;[apply(indexed_setup_same x y ev rec root bs pl rows n bo arr tx log builder msg fence first);[exact(f_equal (@memory_globals _) E)|exact(f_equal (@memaddrs _ _) E)|exact(f_equal (@be _ _) E)|exact Px]|exact(buffer_data_transfer x y ev(f_equal (@memory_globals _)E)B)]. }
pose proof(indexed_normal_buffer_setup_leaf op s ev rec root bs pl rows n bo arr tx log builder msg fence first)as Leaf.
pose proof(indexed_remaining_setup_invocation op s ev rec root bs pl rows n bo arr tx log builder msg fence first Op M Fr Gap Root Geo)as Call.
destruct(buffer_warm_sites op Op)as(_ & Keeps & _);destruct(remaining_setup_checks op Op)as(Checked & Tail).
refine(operand_leaf_check_sound (setup_prefix op)s J (masked_operand_name op)(ev+n2w 240)%w Same (buffer_warm_leaf op)remaining_setup_call _ _ _ Checked Keeps s t(reached_root _ _) (conj Ps Buf) Key Run).
- intros q Allow x y R (Px & B) Word E;destruct(buffer_warm_leaf_cases _ _ Allow)as[L|[Orig|Priced]].
+ exact(Leaf q M Fr Root Geo L x y R (conj Px B) E).
+ subst q;split;[exact(original_warm_price_entry x y (masked_operand_name op)ev rec root bs pl rows n bo arr tx log builder msg fence first(path_mapped _ _ _ _ M R) Fr Root Px Word E)|exact(original_warm_buffer x y (masked_operand_name op)ev rec root bs pl rows n bo arr tx log builder msg fence first(path_mapped _ _ _ _ M R) Fr Root (proj1 Px) Word E B)].
+ subst q;destruct(proj2 Px)as(Ix & Handles).
pose proof(handler_code_binding op Op)as Hb;rewrite Hb in R,E.
assert(Room:w2n(ev+n2w 240)%w=w2n ev+240)by(rewrite frame_slot_offset;[reflexivity|pose proof(proj1(proj2 Fr))as End;change(w2n ev+280<=2965299200)in End;change(dimword 64)with 18446744073709551616;lia]).
destruct(reached_local_dispatch_two_lookups input ctxt s0 k sys dispatch (setup_prefix op)s x y lower (masked_operand_name op)(after_code_lookup op)(ev+n2w 240)%w ev rec root bs pl rows n bo arr tx log builder msg fence first D Sys Active M Origins U Saved Time Floor Order Fr Root Geo Handles R (proj1 Px) Ix Word ltac:(change(w2n heap_limit)with scratchStart;pose proof(proj1 Fr);lia) ltac:(pose proof(proj1(proj2 Fr))as End;change(w2n ev+280<=2965299200)in End;change(dimword 64)with 18446744073709551616;lia) E)as(u & last & At & Pu & Bu & Iu & Hu & Rest & Eq).
apply(Same last y Eq);exact(fallthrough_check_sound (setup_prefix op)s J Same buffer_setup_leaf remaining_setup_call (fun q C=>Leaf q M Fr Root Geo C) Call _ Tail u last At (conj (conj Pu(conj Iu Hu))(Bu B)) Rest).
- intros site f args Allow Here x b ls rt rv y R Px _ Enter E;exact(Call site f args Allow Here x b ls rt rv y R Px Enter E).
Qed.
End Qz1cd3.

Module Qz1cd4.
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
Import Qzc Qz10 Qz3 Qz5 Qz4bf Qz4c4 Qz8c Qz7.
Open Scope N_scope.
Import Qz1 Qz18 Qzd4 Qzd3 Qz149 Qzde Qz3b9 Qz6ff Qz4ef.
Import Qz415 Qz16d Qz51 Qz50 Qz68 Qz1c Qz42.
Import Qz712 Qz1ca Qz1d2 Qz4d Qz8f Qz81 Qz5c Qz1cb.
Import Qz86c Qze4a Qz1d1 Qze0 Qzfc Qz2e9 Qz55 Qz56 Qz4ee Qz2c0 Qz3d2 Qzf7 Qz1c7 Qz67 Qz175 Qz3b5 Qz320 Qze4b Qz173.
Import Qze4c.
Import alignment.
Import Qze4d Qzd81 Qzd80 Qze1 Qz2ac Qze3 Qz63 Qz6f5 Qzd7b Qz14a Qz23 Qz4a Qz2c4 Qz49e Qz2c2 Qze4a Qz1e Qz3de Qz81.
Import SourceSemantics Parameters.
Import Qze4e Qze49.
Import Qz4e7 Qze4f Qzdbb Qzdb3 Qz159 Qz4e8.
Import Qz2b5 Qzf2 Qze91 Qze43 Qze99 Qze50 Qzf01 Qzf53 Qzf21 Qzef6 Qzf0c Qzdbc Qzf55 Qz17c ProtectedGlobal Qzc08 Qzc06 Qze96 Qzebc.
Import Qzf62 Qzf26 Qzf61 Qzf65 Qz2c5.
Import Qzf66 Qzd78.
Import Qzf64 Qzf63 Qzf45.
Import Qzf69.
Import Qz54 Qz55.
Import Qzf6d Qz872 Qz480.
Import Qzf6b Qzf57 Qz1cc Qze0 Qzfc Qzf68.
Import Qzf73 Qzf6f.
Import Qz127b.
Import Qz12fe Qz1c6a.
Import Qz1300.
Import Qz1b4b Qz1b48 Qz1305.
Import Qz1cb6 Qz1310 Qz1cd3 Qz5d5 Qz44f Qzdf7 Qzf52 Qze93.
Theorem indexed_quiet_handler_live {scope:prog 64} input ctxt s0 k sys dispatch op s t ret lower ev rec tail root bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in reached Qz1e.entry_call start main sys ->
reached main sys scope dispatch ->reached scope dispatch (function_body(opcode_decl op))s ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n bs ->storage_key_order bs tx ->
(op=244 \/op=250) ->separated_records ev rec tail ->frame_record root ->(root=ev \/w2n ev+280<=w2n root) ->
let P:=fun u=>message_setup_state u ev rec root bs pl rows n bo arr tx log builder msg fence first in
lookup_handles s bs pl rows n bo arr tx log builder msg fence first ->
P s ->placed_frame_buffer s ev ->evaluate(function_body(opcode_decl op),s)=(Some(panSem.Return ret),t) ->
indexed_driver_live t bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros D start main Sys Active Handler U Saved Time Floor Order Op Geo Fr SeparatedRanges ready Entries Live Buf Run.
pose proof(reached_trans _ _ _ _ _ _ Sys(reached_trans _ _ _ _ _ _ Active Handler))as Site.
pose proof Live as(Ars & Ar & Stack & Links & a & b & G).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M Site)as Ms.
destruct(tracked_lookup_root_live op s t ev rec tail root ret bs pl rows n bo arr tx log builder msg fence first a b ltac:(tauto) Ms Ars Ar Geo Fr SeparatedRanges Stack (conj Buf Entries) Links G Run)
as(u & last & Suffix & Body & End & Key & Bu & ArsU & ArU & StU & LinkU & GU).
assert(Cut:prefix_target started_mark [] (operand_suffix op)=Some(DecCall(strlit "started")One(strlit "generic_call")(fst(started_parts(operand_suffix op)))after_started))by(destruct Op as[->| ->];reflexivity).
destruct(indexed_checked_call op _ u last ret Op eq_refl Cut (path_mapped _ _ _ _ Ms Suffix) Body)as(pre & en & mid & flag & Prefix & Data & Inner & Call & Args & Exit & SuffixTransfer).
pose proof(reached_trans _ _ _ _ _ _ Site(reached_trans _ _ _ _ _ _ Suffix Inner))as At.
assert(AtU:ready u)by(exact(conj ArsU(conj ArU(conj StU(conj LinkU(ex_intro _ a(ex_intro _ b GU))))))).
destruct Bu as(Bu & Iu).
destruct(indexed_handler_setup input ctxt s0 k sys dispatch op u pre lower ev rec root bs pl rows n bo arr tx log builder msg fence first D Sys Active (reached_trans _ _ _ _ _ _ Handler Suffix) U Saved Time Floor Order Op (proj1 Geo)(proj1(proj2 Geo))Fr SeparatedRanges (conj AtU Iu) Bu Key Prefix)as((Pre & Ipre) & Bpre).
assert(En:ready en).
{ apply(message_setup_same pre en ev rec root bs pl rows n bo arr tx log builder msg fence first(eq_sym Data));[rewrite(reached_domain _ _ _ _ Inner),(proj1(evaluate_invariants _ _ _ _ Prefix));reflexivity|rewrite(reached_byte_order _ _ _ _ Inner),(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Prefix))));reflexivity|exact Pre]. }
assert(Ien:lookup_handles en bs pl rows n bo arr tx log builder msg fence first).
{ apply(lookup_handles_data pre en bs pl rows n bo arr tx log builder msg fence first Ipre(eq_sym Data));[rewrite(reached_domain _ _ _ _ Inner),(proj1(evaluate_invariants _ _ _ _ Prefix));reflexivity|rewrite(reached_byte_order _ _ _ _ Inner),(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Prefix))));reflexivity]. }
destruct En as(ArsE & ArE & StE & LinkE & ac & sk & GE).
destruct(classic(flag=ValWord(n2w 1)))as[One|Zero].
2: { assert(Rejected:indexed_stack_state t ev rec bs pl rows n bo arr tx log builder msg fence first).
{ pose proof(rejected_generic_indexes en mid ev rec flag bs pl rows n bo arr tx log builder msg fence first (path_mapped _ _ _ _ M At)(proj1 Geo)(conj StE Ien) Call Zero)as(_ & Im).
exact(indexed_stack_transfer last t ev rec bs pl rows n bo arr tx log builder msg fence first End (SuffixTransfer ev rec bs pl rows n bo arr tx log builder msg fence first (proj1 Geo) Im)). }
destruct Rejected as(S & It);split;[exact It|exists ev,rec;split;[exact(proj1 Geo)|split;[|exact(conj(proj1(proj2 Geo)) S)]]].
destruct Live as((hp & fp & sp & (_ & Fp & Sp) & _ & _ & Low & Ord & _) & (f & top & Fp' & Sp' & Inside) & _).
rewrite Sp in Sp';injection Sp' as <-;lia.
}
pose proof(eq_trans End(Exit One))as Eq;subst flag.
assert(Kind:opcode_decl op=guestFn_op_staticcall \/opcode_decl op=guestFn_op_delegatecall)
by(destruct Op as[->| ->];[right|left];reflexivity).
pose proof(indexed_quiet_generic_live input ctxt s0 k _ s en mid ev rec tail bs pl rows n bo arr tx log builder msg fence first ac sk
D Site Kind (reached_trans _ _ _ _ _ _ Suffix Inner) (proj1 StE) ArsE ArE Geo Ien
(linked_memory_shared_child en bs pl rows n bo arr tx log builder msg fence first root ev ac sk GE (proj1 Geo) LinkE)
Call Args Floor)as(Im & child & cr & Fc & Low & Gap & St).
split;[exact(indexed_handles_frame mid t bs pl rows n bo arr tx log builder msg fence first Eq Im)|].
exists child,cr;split;[exact Fc|split;[exact Low|split;[exact Gap|]]].
exact(startup_stack_data mid t child cr (f_equal (@memory_globals _)Eq) St).
Qed.
End Qz1cd4.

Module Qz1cd5.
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
Import SourceSemantics Parameters.


Import Qzdf5 Qze19 Qzd65 Qz8b8 Qz957 Qz5d5 Qzaff Qz4a Qzb00 Qzaea Qz5 Qz3.
Import Qz81 Qze1 Qze0 Qz5bf Qz17c Qz3ad Qz5c0 Qz317 Qz600 Qz5fa Qz5ff Qz382.
Import Qz3b3 Qz1 Qz3ab Qz333 Qz3ac ProtectedGlobal Qz6ac Qz628 Qz318 Qz6ad Qz876 Qz877.
Import Qz1e Qz32b Qz330 Qz88f Qz8f Qz18 Qz173 Qz7 Qz55 Qz8c Qze3 Qz4ff.
Import Qz32a Qz890 Qz8b9 Qz8d0 Qz4a6 Qz4a5 Qz4f9 Qz3b8 Qzf7 Qz159 Qz4f Qz31e.
Import Qz2db Qz2ac Qz23 Qz453 Qz8d4 Qz6aa Qz6a4 Qz6a6 Qz6a5 Qz184 Qz64a.
Import Qz44a Qz874 Qz8cb Qz8dd Qz676 Qz8de Qz450 Qzd4 Qz67 Qz8ec Qz44f Qz8eb.
Import Qz8f3 Qz8ea Qz8e6 Qz7c5 Qz8f4 Qz362 Qz883 Qze6 Qz8f5 Qz8fd Qz8fe Qz8ff.
Import Qz908 Qz8f6 Qzae4 Qzae5 Qzb01 Qzae6 Qzb02 Qzb03 Qzb1d Qzb5f Qzb9c Qzb1e.
Import Qzb5c Qzb5b Qz82c Qzb9d Qzba0 Qz31b Qzc4a Qzc53 Qzc54 Qz63 Qzc55 Qzc7f.
Import Qzc80 Qzc75 Qz1c6 Qzc49 Qzc81 Qzc87 Qzc85 Qzc88 Qz624 Qzcab Qzcac Qzc77.
Import Qzc63 Qzc60 Qzfc Qz2e9 Qz4fa Qzcad Qz1c2 Qzcb0 Qzcaf Qz1c3 Qzcb3 Qzcb8.
Import Qzcb9 Qzd1f Qzd20 Qzd21 Qzd22 Qzd23 Qzd45 Qzd43 Qzd41 Qzd46 Qzd57 Qzd58.
Import Qzcc1 Qzcc3 Qzcc2 Qz54 Qz8f2 Qzc0b Qzd59 Qzc0c Qzc08 Qzcca Qzcb7 Qzd5a.
Import Qzd4f Qzd52 Qzc09 Qz8c5 Qzd5b Qz5ad Qzc06 Qz663 Qzc07 Qz662 Qz670 Qzd5e.
Import Qzd5d Qzd5f Qz8c3 Qzd60 Qzd64 Qzd6f Qz6a8 Qzd71 Qzdda Qz455 Qz319 Qz2f2.
Import Qz197 Qzcee Qzd14 Qz8e9 Qz8d7 Qzd13 Qzddb Qzde3 Qzde4 Qzcdb Qze1a Qze1b.
Import Qzddc Qzdf7 Qze1c Qzcda Qzcbf Qzde6 Qzdef Qz679 Qzd66 Qze31 Qze32.
Import Qze3f Qz621 Qze41 Qzd0e Qzde Qzef6 Qzf0c Qz1283 Qz1284 Qzf01 Qz1285 Qzf1c.
Import Qz1286 Qzf18 Qze97 Qze99 Qz1287 Qz128a Qz1280 Qz127e Qzf19 Qz1282.
Import Qz1281 Qz1295 Qz1296 Qz1297 Qz1299 Qz12b4 Qz129a Qz12b3 Qz12b8 Qz12ba Qz12bb.
Import Qzc Qz10 Qz4bf Qz4c4 Qzd3 Qz149 Qz3d2 Qz3b9 Qz6ff Qz4ef Qz415.
Import Qz16d Qz51 Qz50 Qz68 Qz1c Qz42 Qz712 Qz1ca Qz1d2 Qz4d Qz5c.
Import Qz1cb Qz86c Qze4a Qz1d1 Qz56 Qz4ee Qz2c0 Qz1c7 Qz175 Qz3b5 Qz320 Qze4b.
Import Qze4c Qze4d Qzd81 Qzd80 Qz6f5 Qzd7b Qz14a Qz2c4 Qz49e Qz2c2 Qz3de.
Import Qze4e Qze49 Qz4e7 Qze4f Qzdbb Qzdb3 Qz4e8 Qz2b5 Qzf2 Qze91.
Import Qze43 Qze93 Qze50 Qzf52 Qzf53 Qzf21 Qzdbc Qzf55 Qze96 Qzebc Qzf62 Qzf26.
Import Qzf61 Qzf65 Qz2c5 Qzf66 Qzd78 Qzf64 Qzf63 Qzf45 Qzf69.
Import Qzf6b Qzf68 Qzf6d Qz872 Qz480 Qzf57 Qz1cc Qz2c8 Qzf6f Qzf71 Qz479.
Import Qz17a Qzf74 Qz871 Qzf70 Qz17b Qzf6e Qzf75 Qz4f5 Qzf88 Qzf89 Qz158 Qzf73.
Import Qzf8a Qzf90 Qzf8b Qze67 Qzf92 Qzf86 Qz150 Qzf93 Qzf91 Qzf94 Qzf95.
Import Qz9a6 Qz12d1 Qz12dd Qz12da Qz127b Qz12c1 Qz12e2 Qz12bc Qz12de Qz12e7.
Import Qz12e8.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import Qz12e9 Qz12cd.

Import Qze4c.
Import Qze4e Qze49.
Import Qz2b5 Qzf2 Qze91 Qze43 Qze99 Qze50 Qzf01 Qzf52 Qzf53 Qzf21 Qzef6 Qzf0c Qzdbc Qzf55 Qz17c ProtectedGlobal Qzc08 Qzc06 Qze96 Qzebc.
Import Qzf62 Qzf26 Qzf61 Qzf65 Qz2c5.
Import Qzf66 Qzd78.
Import Qzf64 Qzf63.
Import Qzf69.
Import Qz54 Qz55.
Import Qzf6d Qz872 Qz480.
Import Qzf6b Qzf57 Qze0 Qzfc Qzf68.
Import Qzf6f Qz31e Qz479.
Import Qz17a Qzf74 Qz871 Qzf71 Qzf70 Qz17b Qz2c8 Qz8c.
Import Qzf6e Qzf75 Qz4f5 Qz1cc.
Import Qzf88 Qzf89 Qz158.

Import Qzf90 Qzf8b.
Import Qz679 Qze67 Qzf92 Qzf86 Qz150 Qz68.
Import Qzf93 Qzf91.
Import Qzf73 Qzf8a Qzf8c Qzf96.
Import Qzf97 Qz12eb Qz12e8 Qz127b.
Import Qz105f Qz12fc Qz12ea.

Import Qz1c65 Qz12fd.
Import Qz12fe.
Import Qz187b.
Import Qz1da Qz10 Qzc Qz2c Qz1b0 Qze93 Qz1310 Qz165f Qz1a9 Qz1b3 Qz12c1 Qzf45.

Import Qz1cd4.
Theorem indexed_quiet_dispatch_live input ctxt s0 k sys head op s t lower ev rec tail root bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in reached Qz1e.entry_call start main sys ->
reached main sys driver head ->reached driver head frame_dispatch_call s ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n bs ->storage_key_order bs tx ->
(op=244 \/op=250) ->separated_records ev rec tail ->frame_record root ->(root=ev \/w2n ev+280<=w2n root) ->
eval s frame_opcode_fetch=Some(ValWord(n2w op)) ->lookup_handles s bs pl rows n bo arr tx log builder msg fence first ->
message_setup_state s ev rec root bs pl rows n bo arr tx log builder msg fence first ->placed_frame_buffer s ev ->evaluate(frame_dispatch_call,s)=(None,t) ->
indexed_driver_live t bs pl rows n bo arr tx log builder msg fence first \/
(exists exn z,evaluate(dispatcher,dispatch_entry s(n2w op))=(Some(Exception(strlit "EvmErr")exn),z)).
Proof.
intros D start main Sys Drive Site U P Time Floor Order Op Sep Fr Geo Fetch Ix Live Buf Call.
assert(Cs:code start=guest_table)by exact(evaluate_decls_functions _ guestAst s0 D).
assert(C:code s=guest_table)by(exact(path_code _ _ Cs _ _ (reached_trans _ _ _ _ _ _ Sys(reached_trans _ _ _ _ _ _ Drive Site)))).
pose proof(reached_dispatch_entry driver head s t (n2w op) C Site Fetch Call)as Ds.
destruct(source_work_total statement_steps frame_dispatch_call s)as(j & W).
destruct(frame_call_execution s t (n2w op) j C Fetch Call W)as(z & cost & Price & [(rv & Run & -> & _)|(exn & h & Fail & _)]).
2:{ right;exists exn,z;exact Fail. }
destruct(call_handler_return driver head (dispatch_entry s(n2w op)) z op rv Op C eq_refl Ds Run)as(en & last & ret & Hen & Entry & Body & End).
pose proof(f_equal (@memory_globals _) Entry:memory_globals en=memory_globals s)as Data.
pose proof(indexed_quiet_handler_live input ctxt s0 k sys head op en last ret lower ev rec tail root bs pl rows n bo arr tx log builder msg fence first D Sys Drive Hen U P Time Floor Order Op Sep Fr Geo (indexed_handles_frame s en bs pl rows n bo arr tx log builder msg fence first Entry Ix) (message_setup_same s en ev rec root bs pl rows n bo arr tx log builder msg fence first Data (f_equal (@memaddrs _ _) Entry)(f_equal (@be _ _) Entry) Live)(buffer_data_transfer s en ev Data Buf) Body)as Good.
assert(Same:state_frame(set_locals(locals s)z)=state_frame last)by exact End.
assert(Transfer:indexed_driver_live last bs pl rows n bo arr tx log builder msg fence first ->indexed_driver_live(set_locals(locals s)z) bs pl rows n bo arr tx log builder msg fence first).
{ intros(I & active & ptr & F & Low & Gap & St);split;[exact(indexed_handles_frame last _ bs pl rows n bo arr tx log builder msg fence first Same I)|exists active,ptr;split;[exact F|split;[exact Low|split;[exact Gap|change(startup_stack(state_frame(set_locals(locals s)z))active ptr);now rewrite Same]]]]. }
left;exact(Transfer Good).
Qed.
End Qz1cd5.

Module Qz1cd6.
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
Import Qz173 Qz1 Qz81 Qz3 Qz5 Qz40 Qz18 Qz54 Qz476 Qz47f Qze75 Qza1 Qz2c Qz1a9 Qz1b3 Qz480 Qz470 Qze3 Qz899 Qz1b0.
Local Opaque evaluate guest_table.
Import Qz1310 Qz1305 Qz130b Qze92 Qz2ee Qze93.

(* The frame to recover is the one live at the throw. It need not be
   identified with the frame that fetched the opcode. *)
Lemma indexed_dispatch_catch {F}(s z t:state 64 F) exn bs pl rows n bo arr tx log builder msg fence first:
mapped z ->indexed_driver_live z bs pl rows n bo arr tx log builder msg fence first ->
evaluate(frame_error_call,set_var(strlit "err")exn(set_locals(locals s)z))=(None,t) ->
indexed_driver_live t bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros M (Ix & ev & rec & Fr & Low & Gap & Stack) Catch.
set(caught:=set_var(strlit "err")exn(set_locals(locals s)z))in *.
destruct(caught_handler_body caught t exn (proj1 M) eq_refl Catch)
as(err & ls & u & v & _ & Arg & Body & End).
set(entry:=set_locals ls(dec_clock caught))in *.
destruct(indexed_stack_transfer z entry ev rec bs pl rows n bo arr tx log builder msg fence first
eq_refl (conj Stack Ix))as((Ev & Cur & Empty & Placed) & G).
pose proof(exception_stack_placement entry u ev rec err v M Empty Ev Fr Cur Gap Placed Arg Body)as St.
pose proof(exception_lookup_handles entry u ev rec err v bs pl rows n bo arr tx log builder msg fence first
M G Empty Ev Fr Cur Low Gap Arg Body)as Iu.
destruct(indexed_stack_transfer u t ev rec bs pl rows n bo arr tx log builder msg fence first
End (conj St Iu))as(S & I).
split;[exact I|exists ev,rec;auto].
Qed.
End Qz1cd6.

Module Qz1cd7.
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
Import SourceSemantics Parameters.


Import Qzdf5 Qze19 Qzd65 Qz8b8 Qz957 Qz5d5 Qzaff Qz4a Qzb00 Qzaea Qz5 Qz3.
Import Qz81 Qze1 Qze0 Qz5bf Qz17c Qz3ad Qz5c0 Qz317 Qz600 Qz5fa Qz5ff Qz382.
Import Qz3b3 Qz1 Qz3ab Qz333 Qz3ac ProtectedGlobal Qz6ac Qz628 Qz318 Qz6ad Qz876 Qz877.
Import Qz1e Qz32b Qz330 Qz88f Qz8f Qz18 Qz173 Qz7 Qz55 Qz8c Qze3 Qz4ff.
Import Qz32a Qz890 Qz8b9 Qz8d0 Qz4a6 Qz4a5 Qz4f9 Qz3b8 Qzf7 Qz159 Qz4f Qz31e.
Import Qz2db Qz2ac Qz23 Qz453 Qz8d4 Qz6aa Qz6a4 Qz6a6 Qz6a5 Qz184 Qz64a.
Import Qz44a Qz874 Qz8cb Qz8dd Qz676 Qz8de Qz450 Qzd4 Qz67 Qz8ec Qz44f Qz8eb.
Import Qz8f3 Qz8ea Qz8e6 Qz7c5 Qz8f4 Qz362 Qz883 Qze6 Qz8f5 Qz8fd Qz8fe Qz8ff.
Import Qz908 Qz8f6 Qzae4 Qzae5 Qzb01 Qzae6 Qzb02 Qzb03 Qzb1d Qzb5f Qzb9c Qzb1e.
Import Qzb5c Qzb5b Qz82c Qzb9d Qzba0 Qz31b Qzc4a Qzc53 Qzc54 Qz63 Qzc55 Qzc7f.
Import Qzc80 Qzc75 Qz1c6 Qzc49 Qzc81 Qzc87 Qzc85 Qzc88 Qz624 Qzcab Qzcac Qzc77.
Import Qzc63 Qzc60 Qzfc Qz2e9 Qz4fa Qzcad Qz1c2 Qzcb0 Qzcaf Qz1c3 Qzcb3 Qzcb8.
Import Qzcb9 Qzd1f Qzd20 Qzd21 Qzd22 Qzd23 Qzd45 Qzd43 Qzd41 Qzd46 Qzd57 Qzd58.
Import Qzcc1 Qzcc3 Qzcc2 Qz54 Qz8f2 Qzc0b Qzd59 Qzc0c Qzc08 Qzcca Qzcb7 Qzd5a.
Import Qzd4f Qzd52 Qzc09 Qz8c5 Qzd5b Qz5ad Qzc06 Qz663 Qzc07 Qz662 Qz670 Qzd5e.
Import Qzd5d Qzd5f Qz8c3 Qzd60 Qzd64 Qzd6f Qz6a8 Qzd71 Qzdda Qz455 Qz319 Qz2f2.
Import Qz197 Qzcee Qzd14 Qz8e9 Qz8d7 Qzd13 Qzddb Qzde3 Qzde4 Qzcdb Qze1a Qze1b.
Import Qzddc Qzdf7 Qze1c Qzcda Qzcbf Qzde6 Qzdef Qz679 Qzd66 Qze31 Qze32.
Import Qze3f Qz621 Qze41 Qzd0e Qzde Qzef6 Qzf0c Qz1283 Qz1284 Qzf01 Qz1285 Qzf1c.
Import Qz1286 Qzf18 Qze97 Qze99 Qz1287 Qz128a Qz1280 Qz127e Qzf19 Qz1282.
Import Qz1281 Qz1295 Qz1296 Qz1297 Qz1299 Qz12b4 Qz129a Qz12b3 Qz12b8 Qz12ba Qz12bb.
Import Qzc Qz10 Qz4bf Qz4c4 Qzd3 Qz149 Qz3d2 Qz3b9 Qz6ff Qz4ef Qz415.
Import Qz16d Qz51 Qz50 Qz68 Qz1c Qz42 Qz712 Qz1ca Qz1d2 Qz4d Qz5c.
Import Qz1cb Qz86c Qze4a Qz1d1 Qz56 Qz4ee Qz2c0 Qz1c7 Qz175 Qz3b5 Qz320 Qze4b.
Import Qze4c Qze4d Qzd81 Qzd80 Qz6f5 Qzd7b Qz14a Qz2c4 Qz49e Qz2c2 Qz3de.
Import Qze4e Qze49 Qz4e7 Qze4f Qzdbb Qzdb3 Qz4e8 Qz2b5 Qzf2 Qze91.
Import Qze43 Qze93 Qze50 Qzf52 Qzf53 Qzf21 Qzdbc Qzf55 Qze96 Qzebc Qzf62 Qzf26.
Import Qzf61 Qzf65 Qz2c5 Qzf66 Qzd78 Qzf64 Qzf63 Qzf45 Qzf69.
Import Qzf6b Qzf68 Qzf6d Qz872 Qz480 Qzf57 Qz1cc Qz2c8 Qzf6f Qzf71 Qz479.
Import Qz17a Qzf74 Qz871 Qzf70 Qz17b Qzf6e Qzf75 Qz4f5 Qzf88 Qzf89 Qz158 Qzf73.
Import Qzf8a Qzf90 Qzf8b Qze67 Qzf92 Qzf86 Qz150 Qzf93 Qzf91 Qzf94 Qzf95.
Import Qz9a6 Qz12d1 Qz12dd Qz12da Qz127b Qz12c1 Qz12e2 Qz12bc Qz12de Qz12e7.
Import Qz12e8.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import Qz12e9 Qz12cd.

Import Qze4c.
Import Qze4e Qze49.
Import Qz2b5 Qzf2 Qze91 Qze43 Qze99 Qze50 Qzf01 Qzf52 Qzf53 Qzf21 Qzef6 Qzf0c Qzdbc Qzf55 Qz17c ProtectedGlobal Qzc08 Qzc06 Qze96 Qzebc.
Import Qzf62 Qzf26 Qzf61 Qzf65 Qz2c5.
Import Qzf66 Qzd78.
Import Qzf64 Qzf63.
Import Qzf69.
Import Qz54 Qz55.
Import Qzf6d Qz872 Qz480.
Import Qzf6b Qzf57 Qze0 Qzfc Qzf68.
Import Qzf6f Qz31e Qz479.
Import Qz17a Qzf74 Qz871 Qzf71 Qzf70 Qz17b Qz2c8 Qz8c.
Import Qzf6e Qzf75 Qz4f5 Qz1cc.
Import Qzf88 Qzf89 Qz158.

Import Qzf90 Qzf8b.
Import Qz679 Qze67 Qzf92 Qzf86 Qz150 Qz68.
Import Qzf93 Qzf91.
Import Qzf73 Qzf8a Qzf8c Qzf96.
Import Qzf97 Qz12eb Qz12e8 Qz127b.
Import Qz105f Qz12fc Qz12ea.

Import Qz1c65 Qz12fd.
Import Qz12fe.
Import Qz187b.
Import Qz1da Qz10 Qzc Qz2c Qz1b0 Qze93 Qz1310 Qz165f Qz1a9 Qz1b3 Qz12c1.
Import Qzf44 Qzf Qz1b4 Qz1c66 Qzf46 Qz130e Qzf3d Qzf45.
Import Qz1cd5.
Import Qz1c17 Qz1cd6 Qz1305 Qze1 Qze3 Qz186f.
Theorem caught_quiet_prefix input ctxt s0 k sys head ended rv lower bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in reached Qz1e.entry_call start main sys ->reached main sys driver head ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->
w2n sponge_frontier<=w2n bs ->storage_key_order bs tx ->
let L:=fun st=>indexed_driver_live st bs pl rows n bo arr tx log builder msg fence first in L head ->
(forall a b,reached driver head frame_finish_select a ->has_word a(strlit "done")(n2w 1) ->evaluate(frame_finish_select,a)=(None,b) ->lower<=clock b ->~unmodified_root a ->L a -> lookup_handles b bs pl rows n bo arr tx log builder msg fence first /\(has_word b(strlit "go")(n2w 0) \/L b)) ->
(forall a b (op:word 8),reached driver head frame_dispatch_call a ->eval a frame_opcode_fetch=Some(ValWord(w2w op)) ->~indexed_opcode_case a op ->evaluate(frame_dispatch_call,a)=(None,b) ->lower<=clock b ->L a ->
((w2n op<>244 /\w2n op<>250) ->L b) /\
((w2n op=244 \/w2n op=250) ->exists ev rec tail root,separated_records ev rec tail /\frame_record root /\(root=ev \/w2n ev+280<=w2n root) /\message_setup_state a ev rec root bs pl rows n bo arr tx log builder msg fence first /\placed_frame_buffer a ev) /\
((w2n op=244 \/w2n op=250) ->forall ev rec tail root en last exn,
separated_records ev rec tail ->frame_record root ->(root=ev \/w2n ev+280<=w2n root) ->
reached driver head (function_body(opcode_decl(w2n op))) en ->
message_setup_state en ev rec root bs pl rows n bo arr tx log builder msg fence first ->
placed_frame_buffer en ev ->lookup_handles en bs pl rows n bo arr tx log builder msg fence first ->
evaluate(function_body(opcode_decl(w2n op)),en)=(Some(Exception(strlit "EvmErr")exn),last) ->
lower<=clock last -> L last)) ->
evaluate(driver,head)=(Some(panSem.Return rv),ended) ->lower<=clock ended ->
forall x,driver_prefix head x ->reached driver head frame_loop x /\lookup_handles x bs pl rows n bo arr tx log builder msg fence first /\(enters_loop frame_guard x=true ->L(dec_clock x)).
Proof.
intros D start main Sys Hd U P Cut Floor Order L Live Finish Residual Run Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qz23.declaration_domain guestAst _ s0 D)]).
apply(indexed_driver_prefix head ended rv lower bs pl rows n bo arr tx log builder msg fence first (path_mapped _ _ _ _ M (reached_trans _ _ _ _ _ _ Sys Hd)) Live Finish);try assumption.
intros a b op At Fetch Other Step Bound La.
destruct(Residual a b op At Fetch Other Step Bound La)as(Ordinary & Layout & Exit).
destruct(classic(w2n op=244 \/w2n op=250))as[Call|Different];[|apply Ordinary;tauto].
destruct(Layout Call)as(ev & rec & tail & root & Sep & Fr & Geo & Ready & Buf).
destruct(indexed_quiet_dispatch_live input ctxt s0 k sys head (w2n op) a b lower ev rec tail root bs pl rows n bo arr tx log builder msg fence first D Sys Hd At U P Cut Floor Order Call Sep Fr Geo Fetch (proj1 La) Ready Buf Step)as[Done|[exn [z Fail]]];[exact Done|].
assert(Ma:mapped a)by(exact(path_mapped _ _ _ _ M (reached_trans _ _ _ _ _ _ Sys (reached_trans _ _ _ _ _ _ Hd At)))).
pose proof(reached_dispatch_entry frame_dispatch_call a a b (n2w(w2n op)) (proj1 Ma) (reached_root _ _) Fetch Step)as Ds.
destruct(call_handler_exception frame_dispatch_call a (dispatch_entry a(n2w(w2n op))) z (w2n op) exn Call
(proj1 Ma) eq_refl Ds Fail)as(en & last & Hen & Entry & Body & End).
pose proof(f_equal (@memory_globals _) Entry:memory_globals en=memory_globals a)as Data.
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ Hen Step Body)as TimeLast.
pose proof(Exit Call ev rec tail root en last exn Sep Fr Geo (reached_trans _ _ _ _ _ _ At Hen)
(message_setup_same a en ev rec root bs pl rows n bo arr tx log builder msg fence first Data
(f_equal (@memaddrs _ _) Entry)(f_equal (@be _ _) Entry) Ready)
(buffer_data_transfer a en ev Data Buf)
(indexed_handles_frame a en bs pl rows n bo arr tx log builder msg fence first Entry (proj1 La))
Body (N.le_trans _ _ _ Bound TimeLast))as(I & child & ptr & F & Low & Gap & Stack).
destruct(source_work_total statement_steps frame_dispatch_call a)as(j & W).
destruct(frame_call_execution a b (n2w(w2n op)) j (proj1 Ma) Fetch Step W)
as(z' & cost & Price & [(val & Run' & _)|(err & h & Run' & Catch & _)]).
- rewrite Fail in Run';discriminate Run'.
- rewrite Fail in Run';injection Run' as <- <-.
refine(indexed_dispatch_catch a z b exn bs pl rows n bo arr tx log builder msg fence first
(mapped_preserved _ (dispatch_entry a(n2w(w2n op))) _ _ Fail Ma) _ Catch).
destruct(indexed_stack_transfer last z child ptr bs pl rows n bo arr tx log builder msg fence first
End (conj Stack I))as(Sz & Iz).
split;[exact Iz|exists child,ptr;auto].
Qed.
End Qz1cd7.

Module Qz1cd8.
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
Import Qzf21 Qzf25 Qze93.
Import Qzf64 Qzf26.
Import Qz480 Qz872 Qz2e9 Qzfc Qze0 Qzd7f.
Import Qz1a8 Qze4a Qz190 Qzf22 Qz18 Qz701 Qz702 Qz185 Qz8c Qz50.
Import Qzf6c Qz67 Qz175.
Import Qz4e8 Qzf72 Qz150.
Import Qzf73 Qz1c67 Qz127b.
Import Qz12fe.
Import Qz4c6 Qze89 Qz40.
Import extra.

Local Example masked_quiet:evm_quiet_fn(strlit "to_address_masked")=true.
Proof. vm_compute;reflexivity. Qed.

(* An operand helper can throw only at stack_pop, before the pop writes.
   Otherwise the continuation has the effects of a successful binding. *)
Lemma throwing_operand_binding {F} key sh f args q root (start s t:state 64 F) err price:
operand_binding_price f=Some price ->code s=guest_table ->
reached root start (DecCall key sh f args q) s ->
evaluate(DecCall key sh f args q,s)=(Some(Exception(strlit "EvmErr")err),t) ->
memory_globals t=memory_globals s \/
exists mid last,binding_reaches s mid key f args /\reached root start q mid /\
evaluate(q,mid)=(Some(Exception(strlit "EvmErr")err),last) /\state_frame t=state_frame last.
Proof.
intros Price C Site E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A;[|discriminate E].
destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:L;[|discriminate E].
destruct(clock s=?0)eqn:Tick;[discriminate E|apply N.eqb_neq in Tick];rewrite fix_clock_evaluate in E.
assert(Entry:Qz81.entry_call s f args b ls rt)by(exists vs;auto).
destruct(evaluate(b,_))as[[r|]z]eqn:Call;[destruct r|];try discriminate E.
- destruct(_ && _)%bool eqn:Sh;[|discriminate E];apply Bool.andb_true_iff in Sh as[S T];apply bool_decide_spec in S,T.
destruct(evaluate(q,_))as[r last]eqn:Tail;injection E as -> <-.
right;exists(set_var key v(set_locals(locals s)z)),last;split.
+ exists vs,b,ls,rt,v,z;exact(conj A(conj L(conj Call eq_refl))).
+ split;[eapply reached_child;[exact Site|eapply continuation_run;eassumption]|exact(conj Tail eq_refl)].
- injection E as -> -> <-.
unfold operand_binding_price in Price;destruct(bool_decide(f=strlit "stack_pop"))eqn:Pop.
+ apply bool_decide_spec in Pop;subst f.
assert(Fn:FLOOKUP guest_table(strlit "stack_pop")=Some([],(function_body guestFn_stack_pop,Comb[One;One;One;One])))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ C Fn L)as Eq;subst b.
left;exact(pop_exception_memory (set_locals ls(dec_clock s)) z _ _ C Call).
+ destruct(bool_decide(f=strlit "to_address_masked"))eqn:Mask;[apply bool_decide_spec in Mask;subst f|discriminate Price].
exfalso;exact(evm_free_sound (b,set_locals ls(dec_clock s)) C
(quiet_callee _ _ _ _ _ _ C Entry masked_quiet) _ _ Call err eq_refl).
Qed.
End Qz1cd8.

Module Qz1cd9.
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
Import Qzf21 Qzf25 Qze93.
Import Qzf64 Qzf26.
Import Qz480 Qz872 Qz2e9 Qzfc Qze0 Qzd7f.
Import Qz1a8 Qze4a Qz190 Qzf22 Qz18 Qz701 Qz702 Qz185 Qz8c Qz50.
Import Qzf6c Qz67 Qz175.
Import Qz4e8 Qzf72 Qz150.
Import Qzf73 Qz1c67 Qz127b.
Import Qz12fe.
Import Qz1cd8 Qz1305 Qz1300.
Section BufferedTracking.
Variable operand_name:mlstring.
Theorem scanned_throwing_operands {F} fuel p root(start s t:state 64 F) ev rec ret tail n (bound:bool) bs pl rows count bo arr tx log builder msg fence first a b:
scan_message_operands fuel p=(tail,n) ->mapped s ->frame_record ev ->
(placed_frame_buffer s ev /\lookup_handles s bs pl rows count bo arr tx log builder msg fence first) ->linked_frame_state s ev rec bs pl rows count bo arr tx log builder msg fence first a b ->reached root start p s ->
(bound=true ->has_word s operand_name(ev+n2w 240)%w) ->
evaluate(p,s)=(Some(Exception(strlit "EvmErr")ret),t) ->
indexed_stack_state t ev rec bs pl rows count bo arr tx log builder msg fence first \/
exists u last,reached root start tail u /\evaluate(tail,u)=(Some(Exception(strlit "EvmErr")ret),last) /\state_frame t=state_frame last /\
(placed_frame_buffer u ev /\lookup_handles u bs pl rows count bo arr tx log builder msg fence first) /\linked_frame_state u ev rec bs pl rows count bo arr tx log builder msg fence first a b /\above_active_frame s u ev /\globals u=globals s /\(scanned_to operand_name fuel p bound=true ->has_word u operand_name(ev+n2w 240)%w).
Proof.
revert p s t tail n bound;induction fuel as[|k IH];intros p s t tail n bound Scan M Fr Buf Live Site Prev Run.
Ltac same_operands Scan s t:=right;injection Scan as <- <-;exists s,t;split;[assumption|split;[assumption|split;[reflexivity|split;[assumption|split;[assumption|split;[intros addr _;reflexivity|split;[reflexivity|assumption]]]]]]].
- same_operands Scan s t.
- destruct p;try solve[same_operands Scan s t].
lazymatch type of Scan with context[scan_message_operands _ (DecCall _ _ ?name _ ?q)]=>set(f:=name)in *;set(rest:=q)in * end.
cbn [scanned_to];cbn [scan_message_operands]in Scan;destruct(operand_binding_price f)as[cost|]eqn:Price;[|same_operands Scan s t].
destruct(scan_message_operands k rest)as[q consumed]eqn:Next;injection Scan as <- <-.
destruct(throwing_operand_binding _ _ _ _ _ _ _ _ _ _ _ Price (proj1 M) Site Run)
as[Same|(mid & last & Bind & At & Body & End)].
{ left;destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _);split.
- exact(startup_stack_data s t ev rec Same (proj1 Live)).
- exact(lookup_handles_data s t _ _ _ _ _ _ _ _ _ _ _ _ (proj2 Buf) Same D B). }
destruct(linked_operand_binding s mid _ f _ ev rec cost bs pl rows count bo arr tx log builder msg fence first a b Price M Fr Live Bind)as(New & Hi & Gl).
assert(Mid:mapped mid)by(destruct Bind as(vs & body & ls & rt & val & z & _ & _ & Call & ->);exact(mapped_preserved _ _ _ _ Call M)).
pose proof(binding_tracks_to operand_name s mid ev bound _ f _ M (proj1(proj1 Live)) Bind Prev)as NextTo.
pose proof(operand_binding_buffer s mid _ f _ ev cost Price M Fr (proj1(proj1 Live)) Bind (proj1 Buf))as Bmid.
pose proof(operand_binding_lookup_handles s mid _ f _ ev cost bs pl rows count bo arr tx log builder msg fence first Price M Fr (proj1(proj1 Live)) Bind (proj2 Buf))as Hmid.
destruct(IH rest mid last q consumed _ Next Mid Fr (conj Bmid Hmid) New At NextTo Body)as[Early|(u & fin & Reach & Eval & Data & Bu & Group & High & Gend & To)].
{ left;exact(indexed_stack_transfer last t ev rec _ _ _ _ _ _ _ _ _ _ _ _ End Early). }
right.
exists u,fin;split;[exact Reach|split;[exact Eval|split;[rewrite End;exact Data|split;[exact Bu|split;[exact Group|]]]]].
split;[intros addr H;rewrite(High addr H);exact(Hi addr H)|split;[exact(eq_trans Gend Gl)|exact To]].
Qed.

End BufferedTracking.
Theorem throwing_lookup_operand_prefix {F} op(s t:state 64 F)ev rec ret bs pl rows n bo arr tx log builder msg fence first a b:
(op=241 \/op=242 \/op=244 \/op=250) ->mapped s ->frame_record ev ->(placed_frame_buffer s ev /\lookup_handles s bs pl rows n bo arr tx log builder msg fence first) ->linked_frame_state s ev rec bs pl rows n bo arr tx log builder msg fence first a b ->
evaluate(function_body(opcode_decl op),s)=(Some(Exception(strlit "EvmErr")ret),t) ->
indexed_stack_state t ev rec bs pl rows n bo arr tx log builder msg fence first \/
exists u last,reached(function_body(opcode_decl op))s(operand_suffix op)u /\
evaluate(operand_suffix op,u)=(Some(Exception(strlit "EvmErr")ret),last) /\state_frame t=state_frame last /\
(placed_frame_buffer u ev /\lookup_handles u bs pl rows n bo arr tx log builder msg fence first) /\linked_frame_state u ev rec bs pl rows n bo arr tx log builder msg fence first a b /\above_active_frame s u ev /\globals u=globals s /\has_word u(masked_operand_name op)(ev+n2w 240)%w.
Proof.
intros Op M Fr Buf Live Run;unfold operand_suffix,message_operands.
destruct(scan_message_operands 8(function_body(opcode_decl op)))as[q price]eqn:Cut;cbn.
destruct(scanned_throwing_operands (masked_operand_name op) 8 _ _ s s t ev rec ret q price false bs pl rows n bo arr tx log builder msg fence first a b Cut M Fr Buf Live (reached_root _ s) ltac:(discriminate) Run)as[Early|(u & last & R & E & Frame & Bu & G & Hi & Gl & Key)];[left;exact Early|right].
exists u,last;exact(conj R(conj E(conj Frame(conj Bu(conj G(conj Hi(conj Gl(Key(call_operands_track_to op Op))))))))).
Qed.
End Qz1cd9.

Module Qz1cda.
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
Import Qzc Qz10 Qz3 Qz5 Qz4bf Qz4c4 Qz8c Qz7.
Open Scope N_scope.
Import Qz1 Qz18 Qzd4 Qzd3 Qz149 Qzde Qz3b9 Qz6ff Qz4ef.
Import Qz415 Qz16d Qz51 Qz50 Qz68 Qz1c Qz42.
Import Qz712 Qz1ca Qz1d2 Qz4d Qz8f Qz81 Qz5c Qz1cb.
Import Qz86c Qze4a Qz1d1 Qze0 Qzfc Qz2e9 Qz55 Qz56 Qz4ee Qz2c0 Qz3d2 Qzf7 Qz1c7 Qz67 Qz175 Qz3b5 Qz320 Qze4b Qz173.
Import Qze4c.
Import alignment.
Import Qze4d Qzd81 Qzd80 Qze1 Qz2ac Qze3 Qz63 Qz6f5 Qzd7b Qz14a Qz23 Qz4a Qz2c4 Qz49e Qz2c2 Qze4a Qz1e Qz3de Qz81.
Import SourceSemantics Parameters.
Import Qze4e Qze49.
Import Qz4e7 Qze4f Qzdbb Qzdb3 Qz159 Qz4e8.
Import Qz2b5 Qzf2 Qze91 Qze43 Qze93 Qze99 Qze50 Qzf01 Qzf52 Qzf53 Qzf21 Qzef6 Qzf0c Qzdbc Qzf55 Qz17c ProtectedGlobal Qzc08 Qzc06 Qze96 Qzebc.
Import Qzf62 Qzf26 Qzf61 Qzf65 Qz2c5.
Import Qzf66 Qzd78.
Import Qzf64 Qzf63 Qzf45.
Import Qzf69.
Import Qz54 Qz55 Qzf68.
Import Qzf6d Qz872 Qz480.
Import Qzf73.
Import Qz1c68 Qz127b.
Import Qz12fe Qz1c69.
Import Qz1cd9 Qz1305.
Theorem throwing_lookup_root_live {F} op(s t:state 64 F) ev rec tail root ret bs pl rows n bo arr tx log builder msg fence first a b:
(op=241 \/op=242 \/op=244 \/op=250) ->mapped s ->guest_arenas s ->child_arena s rec ->separated_records ev rec tail ->frame_record root ->
(root=ev \/w2n ev+280<=w2n root) ->startup_stack s ev rec ->(placed_frame_buffer s ev /\lookup_handles s bs pl rows n bo arr tx log builder msg fence first) ->child_message_links s ev msg ->
linked_driver_memory s bs pl rows n bo arr tx log builder msg fence first root a b ->
evaluate(function_body(opcode_decl op),s)=(Some(Exception(strlit "EvmErr")ret),t) ->
indexed_stack_state t ev rec bs pl rows n bo arr tx log builder msg fence first \/
exists u last,reached(function_body(opcode_decl op))s(operand_suffix op)u /\
evaluate(operand_suffix op,u)=(Some(Exception(strlit "EvmErr")ret),last) /\state_frame t=state_frame last /\
has_word u(masked_operand_name op)(ev+n2w 240)%w /\(placed_frame_buffer u ev /\lookup_handles u bs pl rows n bo arr tx log builder msg fence first) /\guest_arenas u /\child_arena u rec /\startup_stack u ev rec /\child_message_links u ev msg /\
linked_driver_memory u bs pl rows n bo arr tx log builder msg fence first root a b.
Proof.
intros Op M Arenas Ar Geo Fr Place Stack Buf Links G Run.
pose proof(linked_memory_shared_child s bs pl rows n bo arr tx log builder msg fence first root ev a b G (proj1 Geo) Links)as Child.
destruct(throwing_lookup_operand_prefix op s t ev rec ret bs pl rows n bo arr tx log builder msg fence first a b Op M (proj1 Geo) Buf (conj Stack Child) Run)
as[Done|(u & last & R & Body & Eq & Bu & (St & New) & High & Gl & Key)];[left;exact Done|right].
exists u,last;split;[exact R|split;[exact Body|split;[exact Eq|]]].
split;[exact Key|split;[exact Bu|]].
split;[destruct Arenas as(h & f & top & Ptr & Ord);exists h,f,top;split;[unfold arena_pointers in *;now rewrite Gl|exact Ord]|].
split;[unfold child_arena in *;now rewrite Gl|split;[exact St|split;[exact(proj2(proj2 New))|]]].
destruct Place as[->|Above];[exact New|].
destruct(above_frame_keeps_handles s u ev root High Fr Above)as(KeepA & KeepB).
assert(Share:child_message_links u root msg).
{ destruct G as(_ & (floor & A & B & _) & _);destruct New as(_ & (hp & Pa & Pb & _) & (At & Bt));unfold child_message_links;split;congruence. }
exact(linked_memory_shared_child u bs pl rows n bo arr tx log builder msg fence first ev root a b New Fr Share).
Qed.
End Qz1cda.

Module Qz1cdb.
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
Import SourceSemantics Parameters.


Import Qzdf5 Qze19 Qzd65 Qz8b8 Qz957 Qz5d5 Qzaff Qz4a Qzb00 Qzaea Qz5 Qz3.
Import Qz81 Qze1 Qze0 Qz5bf Qz17c Qz3ad Qz5c0 Qz317 Qz600 Qz5fa Qz5ff Qz382.
Import Qz3b3 Qz1 Qz3ab Qz333 Qz3ac ProtectedGlobal Qz6ac Qz628 Qz318 Qz6ad Qz876 Qz877.
Import Qz1e Qz32b Qz330 Qz88f Qz8f Qz18 Qz173 Qz7 Qz55 Qz8c Qze3 Qz4ff.
Import Qz32a Qz890 Qz8b9 Qz8d0 Qz4a6 Qz4a5 Qz4f9 Qz3b8 Qzf7 Qz159 Qz4f Qz31e.
Import Qz2db Qz2ac Qz23 Qz453 Qz8d4 Qz6aa Qz6a4 Qz6a6 Qz6a5 Qz184 Qz64a.
Import Qz44a Qz874 Qz8cb Qz8dd Qz676 Qz8de Qz450 Qzd4 Qz67 Qz8ec Qz44f Qz8eb.
Import Qz8f3 Qz8ea Qz8e6 Qz7c5 Qz8f4 Qz362 Qz883 Qze6 Qz8f5 Qz8fd Qz8fe Qz8ff.
Import Qz908 Qz8f6 Qzae4 Qzae5 Qzb01 Qzae6 Qzb02 Qzb03 Qzb1d Qzb5f Qzb9c Qzb1e.
Import Qzb5c Qzb5b Qz82c Qzb9d Qzba0 Qz31b Qzc4a Qzc53 Qzc54 Qz63 Qzc55 Qzc7f.
Import Qzc80 Qzc75 Qz1c6 Qzc49 Qzc81 Qzc87 Qzc85 Qzc88 Qz624 Qzcab Qzcac Qzc77.
Import Qzc63 Qzc60 Qzfc Qz2e9 Qz4fa Qzcad Qz1c2 Qzcb0 Qzcaf Qz1c3 Qzcb3 Qzcb8.
Import Qzcb9 Qzd1f Qzd20 Qzd21 Qzd22 Qzd23 Qzd45 Qzd43 Qzd41 Qzd46 Qzd57 Qzd58.
Import Qzcc1 Qzcc3 Qzcc2 Qz54 Qz8f2 Qzc0b Qzd59 Qzc0c Qzc08 Qzcca Qzcb7 Qzd5a.
Import Qzd4f Qzd52 Qzc09 Qz8c5 Qzd5b Qz5ad Qzc06 Qz663 Qzc07 Qz662 Qz670 Qzd5e.
Import Qzd5d Qzd5f Qz8c3 Qzd60 Qzd64 Qzd6f Qz6a8 Qzd71 Qzdda Qz455 Qz319 Qz2f2.
Import Qz197 Qzcee Qzd14 Qz8e9 Qz8d7 Qzd13 Qzddb Qzde3 Qzde4 Qzcdb Qze1a Qze1b.
Import Qzddc Qzdf7 Qze1c Qzcda Qzcbf Qzde6 Qzdef Qz679 Qzd66 Qze31 Qze32.
Import Qze3f Qz621 Qze41 Qzd0e Qzde Qzef6 Qzf0c Qz1283 Qz1284 Qzf01 Qz1285 Qzf1c.
Import Qz1286 Qzf18 Qze97 Qze99 Qz1287 Qz128a Qz1280 Qz127e Qzf19 Qz1282.
Import Qz1281 Qz1295 Qz1296 Qz1297 Qz1299 Qz12b4 Qz129a Qz12b3 Qz12b8 Qz12ba Qz12bb.
Import Qzc Qz10 Qz4bf Qz4c4 Qzd3 Qz149 Qz3d2 Qz3b9 Qz6ff Qz4ef Qz415.
Import Qz16d Qz51 Qz50 Qz68 Qz1c Qz42 Qz712 Qz1ca Qz1d2 Qz4d Qz5c.
Import Qz1cb Qz86c Qze4a Qz1d1 Qz56 Qz4ee Qz2c0 Qz1c7 Qz175 Qz3b5 Qz320 Qze4b.
Import Qze4c Qze4d Qzd81 Qzd80 Qz6f5 Qzd7b Qz14a Qz2c4 Qz49e Qz2c2 Qz3de.
Import Qze4e Qze49 Qz4e7 Qze4f Qzdbb Qzdb3 Qz4e8 Qz2b5 Qzf2 Qze91.
Import Qze43 Qze93 Qze50 Qzf52 Qzf53 Qzf21 Qzdbc Qzf55 Qze96 Qzebc Qzf62 Qzf26.
Import Qzf61 Qzf65 Qz2c5 Qzf66 Qzd78 Qzf64 Qzf63 Qzf45 Qzf69.
Import Qzf6b Qzf68 Qzf6d Qz872 Qz480 Qzf57 Qz1cc Qz2c8 Qzf6f Qzf71 Qz479.
Import Qz17a Qzf74 Qz871 Qzf70 Qz17b Qzf6e Qzf75 Qz4f5 Qzf88 Qzf89 Qz158 Qzf73.
Import Qzf8a Qzf90 Qzf8b Qze67 Qzf92 Qzf86 Qz150 Qzf93 Qzf91 Qzf94 Qzf95.
Import Qz9a6 Qz12d1 Qz12dd Qz12da Qz127b Qz12c1 Qz12e2 Qz12bc Qz12de Qz12e7.
Import Qz12e8.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import Qz12e9 Qz12cd.

Import Qze4c.
Import Qze4e Qze49.
Import Qz2b5 Qzf2 Qze91 Qze43 Qze99 Qze50 Qzf01 Qzf52 Qzf53 Qzf21 Qzef6 Qzf0c Qzdbc Qzf55 Qz17c ProtectedGlobal Qzc08 Qzc06 Qze96 Qzebc.
Import Qzf62 Qzf26 Qzf61 Qzf65 Qz2c5.
Import Qzf66 Qzd78.
Import Qzf64 Qzf63.
Import Qzf69.
Import Qz54 Qz55.
Import Qzf6d Qz872.
Import Qzf6b Qzf57 Qze0 Qzf68.
Import Qzf6f Qz31e Qz479.
Import Qz17a Qzf74 Qz871 Qzf71 Qzf70 Qz17b Qz2c8 Qz8c.
Import Qzf6e Qzf75 Qz4f5 Qz1cc.
Import Qzf88 Qzf89 Qz158.

Import Qzf90 Qzf8b.
Import Qz679 Qze67 Qzf92 Qzf86 Qz150 Qz68.
Import Qzf93 Qzf91.
Import Qzf8a Qzf8c Qzf96.
Import Qzf97 Qz12eb Qz12e8 Qz127b.
Import Qz105f Qz12fc Qz12ea.

Import Qz1c65 Qz12fd.
Import Qz12fe.
Import Qz187b.
Import Qz1da Qz10 Qzc Qz2c Qz1b0 Qze93 Qz1310 Qz165f Qz1a9 Qz1b3 Qz12c1.
Import Qzf44 Qzf Qz1b4 Qz1c66 Qzf46 Qz130e Qzf3d Qzf45.
Import Qz1cd5.
Import Qz1c17 Qz1cd6 Qz1305 Qze1 Qze3 Qz186f.
Import Qz1cd7 Qz1cda Qz702 Qzf73 Qz480 Qzfc.
Theorem operand_quiet_prefix input ctxt s0 k sys head ended rv lower bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in reached Qz1e.entry_call start main sys ->reached main sys driver head ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->
w2n sponge_frontier<=w2n bs ->storage_key_order bs tx ->
let L:=fun st=>indexed_driver_live st bs pl rows n bo arr tx log builder msg fence first in L head ->
(forall a b,reached driver head frame_finish_select a ->has_word a(strlit "done")(n2w 1) ->evaluate(frame_finish_select,a)=(None,b) ->lower<=clock b ->~unmodified_root a ->L a -> lookup_handles b bs pl rows n bo arr tx log builder msg fence first /\(has_word b(strlit "go")(n2w 0) \/L b)) ->
(forall a b (op:word 8),reached driver head frame_dispatch_call a ->eval a frame_opcode_fetch=Some(ValWord(w2w op)) ->~indexed_opcode_case a op ->evaluate(frame_dispatch_call,a)=(None,b) ->lower<=clock b ->L a ->
((w2n op<>244 /\w2n op<>250) ->L b) /\
((w2n op=244 \/w2n op=250) ->exists ev rec tail root,separated_records ev rec tail /\frame_record root /\(root=ev \/w2n ev+280<=w2n root) /\message_setup_state a ev rec root bs pl rows n bo arr tx log builder msg fence first /\placed_frame_buffer a ev) /\
((w2n op=244 \/w2n op=250) ->forall ev rec tail root en last exn,
separated_records ev rec tail ->frame_record root ->(root=ev \/w2n ev+280<=w2n root) ->
reached driver head (operand_suffix(w2n op)) en ->
has_word en (masked_operand_name(w2n op))(ev+n2w 240)%w ->
message_setup_state en ev rec root bs pl rows n bo arr tx log builder msg fence first ->
placed_frame_buffer en ev ->lookup_handles en bs pl rows n bo arr tx log builder msg fence first ->
evaluate(operand_suffix(w2n op),en)=(Some(Exception(strlit "EvmErr")exn),last) ->
lower<=clock last -> L last)) ->
evaluate(driver,head)=(Some(panSem.Return rv),ended) ->lower<=clock ended ->
forall x,driver_prefix head x ->reached driver head frame_loop x /\lookup_handles x bs pl rows n bo arr tx log builder msg fence first /\(enters_loop frame_guard x=true ->L(dec_clock x)).
Proof.
intros D start main Sys Hd U P Cut Floor Order L Live Finish Residual Run Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qz23.declaration_domain guestAst _ s0 D)]).
apply(caught_quiet_prefix input ctxt s0 k sys head ended rv lower bs pl rows n bo arr tx log builder msg fence first
D Sys Hd U P Cut Floor Order Live Finish);try assumption.
intros a b op At Fetch Other Step Bound La.
destruct(Residual a b op At Fetch Other Step Bound La)as(Ordinary & Layout & Exit).
split;[exact Ordinary|split;[exact Layout|]].
intros Call ev rec tail root en last exn Geo Fr Place Site Ready Buf Ix Body TimeLast.
pose proof(path_mapped _ _ _ _ M (reached_trans _ _ _ _ _ _ Sys (reached_trans _ _ _ _ _ _ Hd Site)))as Me.
pose proof Ready as(Ars & Ar & Stack & Links & ac & sk & G).
destruct(throwing_lookup_root_live (w2n op) en last ev rec tail root exn bs pl rows n bo arr tx log builder msg fence first ac sk
ltac:(tauto) Me Ars Ar Geo Fr Place Stack (conj Buf Ix) Links G Body)
as[(S & I)|(u & z & Reach & Eval & End & Key & (Bu & Iu) & Au & Cu & Su & Lu & Gu)].
- split;[exact I|exists ev,rec;split;[exact(proj1 Geo)|split;[|exact(conj(proj1(proj2 Geo)) S)]]].
destruct Ready as((hp & fp & sp & (_ & Fp & Sp) & _ & _ & Low & Ord & _) & (f & top & Fp' & Sp' & Inside) & _).
rewrite Sp in Sp';injection Sp' as <-;lia.
- pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ Reach Body Eval)as Tz.
destruct(Exit Call ev rec tail root u z exn Geo Fr Place
(reached_trans _ _ _ _ _ _ Site Reach) Key
(conj Au(conj Cu(conj Su(conj Lu(ex_intro _ ac(ex_intro _ sk Gu)))))) Bu Iu Eval (N.le_trans _ _ _ TimeLast Tz))
as(I & child & ptr & F & Low & Gap & St).
destruct(indexed_stack_transfer z last child ptr bs pl rows n bo arr tx log builder msg fence first
End (conj St I))as(S & J).
split;[exact J|exists child,ptr;auto].
Qed.
End Qz1cdb.

Module Qz1cdc.
Import Base.
Import string.
Import words.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1cb Qz178 Qzf9 Qz177 Qz176 Qzfc Qz3 Qze0 Qzc Qz10 Qz11 Qz18 Qzc7 Qz80 Qzcf Qz106.
Open Scope N_scope.
Import finite_map.
Import Qz5 Qz1cc Qz81 Qzf7 Qz1c7.
Local Opaque evaluate source_work guest_table function_body.
Import asm.
Import Qz1cd Qzd7f Qz67 Qz54 Qz3b5 Qz1.
Import Qzf6a Qzdb Qze5e Qze9.
Import Qzf57.
Import Qz2e9 Qz872 Qz55.
Import Qz2ac Qzde Qz1305 Qze6a Qze68 Qze6b Qz477 Qze3.
Import Qze89 Qz1b4b Qz1b4c.
Local Example tail_quiet:evm_free evm_quiet_fn after_started=true.
Proof. vm_compute;reflexivity. Qed.

Theorem throwing_checked_call {F} op(s t:state 64 F)err:
(op=244 \/op=250) ->mapped s ->
evaluate(operand_suffix op,s)=(Some(Exception(strlit "EvmErr")err),t) ->
evaluate(setup_prefix op,s)=(Some(Exception(strlit "EvmErr")err),t) \/
exists pre en mid,evaluate(setup_prefix op,s)=(None,pre) /\memory_globals pre=memory_globals en /\
reached (operand_suffix op) s (function_body guestFn_generic_call) en /\
quiet_generic_arguments en /\
evaluate(function_body guestFn_generic_call,en)=(Some(Exception(strlit "EvmErr")err),mid) /\
state_frame t=state_frame mid.
Proof.
intros Kind M Run.
assert(Cut:prefix_target started_mark [] (operand_suffix op)=Some(DecCall(strlit "started")One(strlit "generic_call")(fst(started_parts(operand_suffix op)))after_started))by(destruct Kind as[->| ->];reflexivity).
destruct(throwing_prefix_path _ _ _ Cut _ _ _ _ _ _ (reached_root _ s) Run)
as[Early|(site & last & Path & Site & Bind)];[left;exact Early|right].
destruct(caller_path_exit_frame _ _ _ _ _ Path _ _ Bind)as(z & Back & Exit);rewrite Run in Back;injection Back as <-.
destruct(before_mark_state _ _ _ _ _ Path)as(pre & Exec & Data).
rewrite evaluate_eqn in Bind;cbn[evaluate_body]in Bind.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:Args;[|discriminate Bind].
destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:Look;[|discriminate Bind].
destruct(clock site=?0)eqn:Tick;[discriminate Bind|apply N.eqb_neq in Tick].
rewrite fix_clock_evaluate in Bind.
assert(Q:quiet_generic_arguments(set_locals ls(dec_clock site))).
{ assert(Installed:lookup_code guest_table(strlit "generic_call")vs=Some(b,(ls,rt)))by(now rewrite <-(proj1 M),<-(reached_code _ _ _ _ Site)).
pose proof(handler_generic_arguments op site vs b ls rt Kind Args Installed)as T;destruct T as(tr & addr & a & c & d & e & size & Tr & Ca & V & _ & Z);exists tr,addr,a,c,d,e;auto 6. }
pose proof Look as Fn;rewrite(reached_code _ _ _ _ Site),(proj1 M)in Fn;apply generic_body_lookup in Fn;subst b.
assert(Entry:Qz81.entry_call site(strlit "generic_call")(fst(started_parts(operand_suffix op)))(function_body guestFn_generic_call)ls rt)by(exists vs;auto).
pose proof(reached_child _ _ _ _ _ _ Site (bound_run _ _ _ _ _ _ _ _ _ Entry))as At.
destruct(evaluate(function_body guestFn_generic_call,_))as[[r|]mid]eqn:Body;[destruct r|];try discriminate Bind.
- destruct(_ && _)%bool;[|discriminate Bind].
destruct(evaluate(after_started,_))as[r fin]eqn:Tail;injection Bind as -> _.
exfalso;refine(evm_free_sound (after_started,_) _ tail_quiet _ _ Tail err eq_refl).
exact(proj1(mapped_preserved _ _ _ _ Body (path_mapped _ _ _ _ M At))).
- injection Bind as -> -> <-.
exists pre,(set_locals ls(dec_clock site)),mid;exact(conj Exec(conj Data(conj At(conj Q(conj Body Exit))))).
Qed.
End Qz1cdc.

Module Qz1cdd.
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
Import SourceSemantics Parameters.


Import Qzdf5 Qze19 Qzd65 Qz8b8 Qz957 Qz5d5 Qzaff Qz4a Qzb00 Qzaea Qz5 Qz3.
Import Qz81 Qze1 Qze0 Qz5bf Qz17c Qz3ad Qz5c0 Qz317 Qz600 Qz5fa Qz5ff Qz382.
Import Qz3b3 Qz1 Qz3ab Qz333 Qz3ac ProtectedGlobal Qz6ac Qz628 Qz318 Qz6ad Qz876 Qz877.
Import Qz1e Qz32b Qz330 Qz88f Qz8f Qz18 Qz173 Qz7 Qz55 Qz8c Qze3 Qz4ff.
Import Qz32a Qz890 Qz8b9 Qz8d0 Qz4a6 Qz4a5 Qz4f9 Qz3b8 Qzf7 Qz159 Qz4f Qz31e.
Import Qz2db Qz2ac Qz23 Qz453 Qz8d4 Qz6aa Qz6a4 Qz6a6 Qz6a5 Qz184 Qz64a.
Import Qz44a Qz874 Qz8cb Qz8dd Qz676 Qz8de Qz450 Qzd4 Qz67 Qz8ec Qz44f Qz8eb.
Import Qz8f3 Qz8ea Qz8e6 Qz7c5 Qz8f4 Qz362 Qz883 Qze6 Qz8f5 Qz8fd Qz8fe Qz8ff.
Import Qz908 Qz8f6 Qzae4 Qzae5 Qzb01 Qzae6 Qzb02 Qzb03 Qzb1d Qzb5f Qzb9c Qzb1e.
Import Qzb5c Qzb5b Qz82c Qzb9d Qzba0 Qz31b Qzc4a Qzc53 Qzc54 Qz63 Qzc55 Qzc7f.
Import Qzc80 Qzc75 Qz1c6 Qzc49 Qzc81 Qzc87 Qzc85 Qzc88 Qz624 Qzcab Qzcac Qzc77.
Import Qzc63 Qzc60 Qzfc Qz2e9 Qz4fa Qzcad Qz1c2 Qzcb0 Qzcaf Qz1c3 Qzcb3 Qzcb8.
Import Qzcb9 Qzd1f Qzd20 Qzd21 Qzd22 Qzd23 Qzd45 Qzd43 Qzd41 Qzd46 Qzd57 Qzd58.
Import Qzcc1 Qzcc3 Qzcc2 Qz54 Qz8f2 Qzc0b Qzd59 Qzc0c Qzc08 Qzcca Qzcb7 Qzd5a.
Import Qzd4f Qzd52 Qzc09 Qz8c5 Qzd5b Qz5ad Qzc06 Qz663 Qzc07 Qz662 Qz670 Qzd5e.
Import Qzd5d Qzd5f Qz8c3 Qzd60 Qzd64 Qzd6f Qz6a8 Qzd71 Qzdda Qz455 Qz319 Qz2f2.
Import Qz197 Qzcee Qzd14 Qz8e9 Qz8d7 Qzd13 Qzddb Qzde3 Qzde4 Qzcdb Qze1a Qze1b.
Import Qzddc Qzdf7 Qze1c Qzcda Qzcbf Qzde6 Qzdef Qz679 Qzd66 Qze31 Qze32.
Import Qze3f Qz621 Qze41 Qzd0e Qzde Qzef6 Qzf0c Qz1283 Qz1284 Qzf01 Qz1285 Qzf1c.
Import Qz1286 Qzf18 Qze97 Qze99 Qz1287 Qz128a Qz1280 Qz127e Qzf19 Qz1282.
Import Qz1281 Qz1295 Qz1296 Qz1297 Qz1299 Qz12b4 Qz129a Qz12b3 Qz12b8 Qz12ba Qz12bb.
Import Qzc Qz10 Qz4bf Qz4c4 Qzd3 Qz149 Qz3d2 Qz3b9 Qz6ff Qz4ef Qz415.
Import Qz16d Qz51 Qz50 Qz68 Qz1c Qz42 Qz712 Qz1ca Qz1d2 Qz4d Qz5c.
Import Qz1cb Qz86c Qze4a Qz1d1 Qz56 Qz4ee Qz2c0 Qz1c7 Qz175 Qz3b5 Qz320 Qze4b.
Import Qze4c Qze4d Qzd81 Qzd80 Qz6f5 Qzd7b Qz14a Qz2c4 Qz49e Qz2c2 Qz3de.
Import Qze4e Qze49 Qz4e7 Qze4f Qzdbb Qzdb3 Qz4e8 Qz2b5 Qzf2 Qze91.
Import Qze43 Qze93 Qze50 Qzf52 Qzf53 Qzf21 Qzdbc Qzf55 Qze96 Qzebc Qzf62 Qzf26.
Import Qzf61 Qzf65 Qz2c5 Qzf66 Qzd78 Qzf64 Qzf63 Qzf45 Qzf69.
Import Qzf6b Qzf68 Qzf6d Qz872 Qz480 Qzf57 Qz1cc Qz2c8 Qzf6f Qzf71 Qz479.
Import Qz17a Qzf74 Qz871 Qzf70 Qz17b Qzf6e Qzf75 Qz4f5 Qzf88 Qzf89 Qz158 Qzf73.
Import Qzf8a Qzf90 Qzf8b Qze67 Qzf92 Qzf86 Qz150 Qzf93 Qzf91 Qzf94 Qzf95.
Import Qz9a6 Qz12d1 Qz12dd Qz12da Qz127b Qz12c1 Qz12e2 Qz12bc Qz12de Qz12e7.
Import Qz12e8.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import Qz12e9 Qz12cd.

Import Qze4c.
Import Qze4e Qze49.
Import Qz2b5 Qzf2 Qze91 Qze43 Qze99 Qze50 Qzf01 Qzf52 Qzf53 Qzf21 Qzef6 Qzf0c Qzdbc Qzf55 Qz17c ProtectedGlobal Qzc08 Qzc06 Qze96 Qzebc.
Import Qzf62 Qzf26 Qzf61 Qzf65 Qz2c5.
Import Qzf66 Qzd78.
Import Qzf64 Qzf63.
Import Qzf69.
Import Qz54 Qz55.
Import Qzf6d Qz872.
Import Qzf6b Qze0 Qzf68.
Import Qzf6f Qz31e Qz479.
Import Qz17a Qzf74 Qz871 Qzf71 Qzf70 Qz17b Qz2c8 Qz8c.
Import Qzf6e Qzf75 Qz4f5 Qz1cc.
Import Qzf88 Qzf89 Qz158.

Import Qzf90 Qzf8b.
Import Qz679 Qze67 Qzf92 Qzf86 Qz150 Qz68.
Import Qzf93 Qzf91.
Import Qzf8a Qzf8c Qzf96.
Import Qzf97 Qz12eb Qz12e8 Qz127b.
Import Qz105f Qz12fc Qz12ea.

Import Qz1c65 Qz12fd.
Import Qz12fe.
Import Qz187b.
Import Qz1da Qz10 Qzc Qz2c Qz1b0 Qze93 Qz1310 Qz165f Qz1a9 Qz1b3 Qz12c1.
Import Qzf44 Qzf Qz1b4 Qz1c66 Qzf46 Qz130e Qzf3d Qzf45.
Import Qz1cd5.
Import Qz1c17 Qz1cd6 Qz1305 Qze1 Qze3 Qz186f.
Import Qz1cd7 Qz1cda Qz702 Qzf73 Qz480 Qzfc.
Import Qz1cdb Qz1cdc Qz1cd3 Qzf57 Qz1300.
Theorem split_quiet_prefix input ctxt s0 k sys head ended rv lower bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in reached Qz1e.entry_call start main sys ->reached main sys driver head ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->
w2n sponge_frontier<=w2n bs ->storage_key_order bs tx ->
let L:=fun st=>indexed_driver_live st bs pl rows n bo arr tx log builder msg fence first in L head ->
(forall a b,reached driver head frame_finish_select a ->has_word a(strlit "done")(n2w 1) ->evaluate(frame_finish_select,a)=(None,b) ->lower<=clock b ->~unmodified_root a ->L a -> lookup_handles b bs pl rows n bo arr tx log builder msg fence first /\(has_word b(strlit "go")(n2w 0) \/L b)) ->
(forall a b (op:word 8),reached driver head frame_dispatch_call a ->eval a frame_opcode_fetch=Some(ValWord(w2w op)) ->~indexed_opcode_case a op ->evaluate(frame_dispatch_call,a)=(None,b) ->lower<=clock b ->L a ->
((w2n op<>244 /\w2n op<>250) ->L b) /\
((w2n op=244 \/w2n op=250) ->exists ev rec tail root,separated_records ev rec tail /\frame_record root /\(root=ev \/w2n ev+280<=w2n root) /\message_setup_state a ev rec root bs pl rows n bo arr tx log builder msg fence first /\placed_frame_buffer a ev) /\
((w2n op=244 \/w2n op=250) ->forall ev rec tail root en last exn,
separated_records ev rec tail ->frame_record root ->(root=ev \/w2n ev+280<=w2n root) ->
reached driver head (operand_suffix(w2n op)) en ->
has_word en (masked_operand_name(w2n op))(ev+n2w 240)%w ->
message_setup_state en ev rec root bs pl rows n bo arr tx log builder msg fence first ->
placed_frame_buffer en ev ->lookup_handles en bs pl rows n bo arr tx log builder msg fence first ->
(evaluate(setup_prefix(w2n op),en)=(Some(Exception(strlit "EvmErr")exn),last) ->
lower<=clock last -> L last) /\
(forall g, reached (operand_suffix(w2n op)) en begin_generic g ->
message_setup_state g ev rec root bs pl rows n bo arr tx log builder msg fence first ->
placed_frame_buffer g ev ->lookup_handles g bs pl rows n bo arr tx log builder msg fence first ->
quiet_generic_arguments g ->evaluate(begin_generic,g)=(Some(Exception(strlit "EvmErr")exn),last) ->
lower<=clock last -> L last))) ->
evaluate(driver,head)=(Some(panSem.Return rv),ended) ->lower<=clock ended ->
forall x,driver_prefix head x ->reached driver head frame_loop x /\lookup_handles x bs pl rows n bo arr tx log builder msg fence first /\(enters_loop frame_guard x=true ->L(dec_clock x)).
Proof.
intros D start main Sys Hd U P Cut Floor Order L Live Finish Residual Run Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qz23.declaration_domain guestAst _ s0 D)]).
apply(operand_quiet_prefix input ctxt s0 k sys head ended rv lower bs pl rows n bo arr tx log builder msg fence first
D Sys Hd U P Cut Floor Order Live Finish);try assumption.
intros a b op At Fetch Other Step Bound La.
destruct(Residual a b op At Fetch Other Step Bound La)as(Ordinary & Layout & Exit).
split;[exact Ordinary|split;[exact Layout|]].
intros Call ev rec tail root en last exn Geo Fr Place Site Key Ready Buf Ix Body TimeLast.
pose proof(path_mapped _ _ _ _ M (reached_trans _ _ _ _ _ _ Sys (reached_trans _ _ _ _ _ _ Hd Site)))as Me.
destruct(throwing_checked_call (w2n op) en last exn Call Me Body)
as[Early|(pre & g & mid & Prefix & Data & Reach & Quiet & Throw & End)].
- exact(proj1(Exit Call ev rec tail root en last exn Geo Fr Place Site Key Ready Buf Ix) Early TimeLast).
- destruct(indexed_handler_setup input ctxt s0 k sys head (w2n op) en pre lower ev rec root bs pl rows n bo arr tx log builder msg fence first
D Sys Hd Site U P Cut Floor Order Call (proj1 Geo)(proj1(proj2 Geo)) Fr Place (conj Ready Ix) Buf Key Prefix)
as((Pre & Ipre) & Bpre).
assert(Dom:memaddrs g=memaddrs pre)by(rewrite(reached_domain _ _ _ _ Reach),(proj1(evaluate_invariants _ _ _ _ Prefix));reflexivity).
assert(Byte:be g=be pre)by(rewrite(reached_byte_order _ _ _ _ Reach),(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Prefix))));reflexivity).
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ Reach Body Throw)as Tmid.
destruct(proj2(Exit Call ev rec tail root en mid exn Geo Fr Place Site Key Ready Buf Ix)
g Reach (message_setup_same pre g ev rec root bs pl rows n bo arr tx log builder msg fence first (eq_sym Data) Dom Byte Pre)
(buffer_data_transfer pre g ev (eq_sym Data) Bpre)
(lookup_handles_data pre g bs pl rows n bo arr tx log builder msg fence first Ipre (eq_sym Data) Dom Byte)
Quiet Throw (N.le_trans _ _ _ TimeLast Tmid))as(I & child & ptr & F & Low & Gap & St).
destruct(indexed_stack_transfer mid last child ptr bs pl rows n bo arr tx log builder msg fence first
End (conj St I))as(S & J).
split;[exact J|exists child,ptr;auto].
Qed.
End Qz1cdd.

Module Qz1cde.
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
Import Qzf26 Qzf21 Qzf06.
Import Qz1303.
Import Qz1b44 Qz1b45 Qz1b46 Qz1ca Qz1cb Qz48c Qz1c6 Qz1305.
Import Qz1b47 Qz1b4e Qze89.
Local Example refund_quiet:evm_free evm_quiet_fn refund_if_charged=true.
Proof. vm_compute;reflexivity. Qed.
Lemma indexed_throwing_reject_branch {F}(s t:state 64 F)ev rec rv bs pl rows n bo arr tx log builder msg fence first:
mapped s ->frame_record ev ->indexed_stack_state s ev rec bs pl rows n bo arr tx log builder msg fence first ->
evaluate(reject_branch,s)=(Some(Exception evm_tag rv),t) ->indexed_stack_state t ev rec bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros M Fr I Run;rewrite reject_refund_shape in Run.
destruct(quiet_before_throw (refund_slot 64 "gas") _ s t rv (proj1 M) eq_refl Run)as(u & A & Rest).
destruct(quiet_before_throw (refund_slot 72 "reservoir") _ u t rv (proj1 (mapped_preserved _ _ _ _ A M)) eq_refl Rest)as(v & B & End).
destruct(quiet_before_throw refund_if_charged _ v t rv (proj1 (mapped_preserved _ _ _ _ B (mapped_preserved _ _ _ _ A M))) refund_quiet End)as(w & Cond & Push).
pose proof(indexed_refund_store s u ev rec (gas_addr(strlit "ev")64)(Op Add [gas_load(strlit "ev")64;Var Local(strlit "gas")]) bs pl rows n bo arr tx log builder msg fence first eq_refl Fr I A)as Iu.
pose proof(indexed_refund_store u v ev rec (gas_addr(strlit "ev")72)(Op Add [gas_load(strlit "ev")72;Var Local(strlit "reservoir")]) bs pl rows n bo arr tx log builder msg fence first eq_refl Fr Iu B)as Iv.
pose proof(mapped_preserved _ _ _ _ B(mapped_preserved _ _ _ _ A M))as Mv.
pose proof(indexed_optional_refund v w ev rec bs pl rows n bo arr tx log builder msg fence first Mv Fr Iv Cond)as Iw.
exact(indexed_stack_phrase_flow reject_push_tail w t ev rec 2 _ bs pl rows n bo arr tx log builder msg fence first reject_push_effect (mapped_preserved _ _ _ _ Cond Mv) Fr Iw Push eq_refl).
Qed.
End Qz1cde.

Module Qz1cdf.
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
Import Qzc Qz10 Qz3 Qz5 Qz4bf Qz4c4 Qz8c Qz7.
Open Scope N_scope.
Import Qz1 Qz18 Qzd4 Qzd3 Qz149 Qzde Qz3b9 Qz6ff Qz4ef.
Import Qz415 Qz16d Qz51 Qz50 Qz68 Qz1c Qz42.
Import Qz712 Qz1ca Qz1d2 Qz4d Qz8f Qz81 Qz5c Qz1cb.
Import Qz86c Qze4a Qz1d1 Qze0 Qzfc Qz2e9 Qz55 Qz56 Qz4ee Qz2c0 Qz3d2 Qzf7 Qz1c7 Qz67 Qz175 Qz3b5 Qz320 Qze4b Qz173.
Import Qze4c.
Import alignment.
Import Qze4d Qzd81 Qzd80 Qze1 Qz2ac Qze3 Qz63 Qz6f5 Qzd7b Qz14a Qz23 Qz4a Qz2c4 Qz49e Qz2c2 Qze4a Qz1e Qz3de Qz81.
Import SourceSemantics Parameters.
Import Qze4e Qze49.
Import MessageFields Qz1305 Qz1303 Qzdde Qz18a4 Qz171a Qze6f Qz8b1 Qze93.
Local Opaque evaluate guest_table.
Lemma indexed_child_allocation {F}(s t:state 64 F) ev rec gas bank val bs pl rows n bo arr tx log builder msg fence first:
code s=guest_table ->frame_record ev ->
indexed_stack_state s ev rec bs pl rows n bo arr tx log builder msg fence first ->
message_arguments s gas bank ->
evaluate(function_body guestFn_child_message,s)=(Some(panSem.Return val),t) ->
(exists m,val=ValWord m) /\ indexed_stack_state t ev rec bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros C Fr ((Ev & Cur & (empty & Empty) & Stack) & Ix) Args Run.
pose proof Stack as(base & height & cap & fp & sp & _ & _ & _ & _ & _ & _ & _ & Sp & Fp & Floor & Ord & Top).
destruct(child_message_globals s t fp sp val C Sp Fp Ord Run)as(m & V & Low & High & Globals).
destruct(constructed_child_message_footprint s t fp sp gas bank val C Sp Fp Ord Args Run)
as(region & Above & End & Keep).
assert(Key:forall k,k<>strlit "scratch_ptr" ->FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros k Ne;rewrite Globals,FLOOKUP_UPDATE;match goal with |-context[if ?b then _ else _]=>destruct b eqn:E end;[congruence|reflexivity]. }
split;[now exists m|split].
- unfold startup_stack,active_child;rewrite Key by discriminate;split;[exact Ev|].
rewrite Key by discriminate;split;[exact Cur|split].
+ exists empty;rewrite Key by discriminate;exact Empty.
+ apply(placed_stack_from_fields s t ev Stack).
* intros a (i & In & ->);apply Keep;right.
pose proof(proj1(proj2 Fr))as Fit;change(w2n ev+280<=2965299200)in Fit.
assert(i<=232)by(destruct In as[<-|[<-|[<-|[]]]];lia).
rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia.
* exists fp,m;split;[rewrite Key by discriminate;exact Fp|].
rewrite Globals,FLOOKUP_UPDATE;split;[reflexivity|lia].
- destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
refine(lookup_handles_heap_words s t bs pl rows n bo arr tx log builder msg fence first Ix _ D B _).
+ intros k In;apply Key;destruct In as[<-|[<-|[<-|[]]]];discriminate.
+ intros a H;apply Keep;left;lia.
Qed.
End Qz1cdf.

Module Qz1ce0.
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
Import Qzc Qz10 Qz3 Qz5 Qz4bf Qz4c4 Qz8c Qz7.
Open Scope N_scope.
Import Qz1 Qz18 Qzd4 Qzd3 Qz149 Qzde Qz3b9 Qz6ff Qz4ef.
Import Qz415 Qz16d Qz51 Qz50 Qz68 Qz1c Qz42.
Import Qz712 Qz1ca Qz1d2 Qz4d Qz8f Qz81 Qz5c Qz1cb.
Import Qz86c Qze4a Qz1d1 Qze0 Qzfc Qz2e9 Qz55 Qz56 Qz4ee Qz2c0 Qz3d2 Qzf7 Qz1c7 Qz67 Qz175 Qz3b5 Qz320 Qze4b Qz173.
Import Qze4c.
Import alignment.
Import Qze4d Qzd81 Qzd80 Qze1 Qz2ac Qze3 Qz63 Qz6f5 Qzd7b Qz14a Qz23 Qz4a Qz2c4 Qz49e Qz2c2 Qze4a Qz1e Qz3de Qz81.
Import SourceSemantics Parameters.
Import Qze4e Qze49.
Import MessageFields Qz1305 Qz1303 Qzdde Qz18a4 Qz171a Qze6f Qz8b1 Qze93.
Local Opaque evaluate guest_table.
Import Qz1cdf Qz1b4c Qze01 Qz48f Qze89 Qz1b50 Qzd7f Qze50.
Lemma indexed_throwing_launch {F}(s t:state 64 F)ev rec err bs pl rows n bo arr tx log builder msg fence first:
mapped s ->frame_record ev ->indexed_stack_state s ev rec bs pl rows n bo arr tx log builder msg fence first ->
evaluate(snd depth_parts,s)=(Some(Exception evm_tag err),t) ->
indexed_stack_state t ev rec bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros M Fr I Run.
destruct(throwing_prefix_path _ _ _ Qze4e.child_binding_cut _ _ _ _ _ _ (reached_root _ s) Run)
as[Early|(v & last & Path & Here & Bind)].
{ destruct(evaluate_invariants _ _ _ _ Early)as(D & _ & B & _).
exact(indexed_stack_same_data s t ev rec bs pl rows n bo arr tx log builder msg fence first
(read_only_sound _ (@mark_readers_sound F) _ child_prefix_is_read_only s t _ (proj1 M) Early) D B I). }
destruct(caller_path_exit_frame _ _ _ _ _ Path _ _ Bind)as(z & Back & Exit);rewrite Run in Back;injection Back as <-.
destruct(before_mark_state _ _ _ _ _ Path)as(w & Prefix & Data).
pose proof(read_only_sound _ (@mark_readers_sound F) _ child_prefix_is_read_only s w None (proj1 M) Prefix)as Keep.
pose proof(indexed_stack_same_data s v ev rec bs pl rows n bo arr tx log builder msg fence first
(eq_trans(eq_sym Data)Keep)(reached_domain _ _ _ _ Here)(Qze50.reached_byte_order _ _ _ _ Here) I)as Iv.
assert(Cv:code v=guest_table)by(rewrite(reached_code _ _ _ _ Here);exact(proj1 M)).
unfold child_msg_site,begin_generic in Bind,Here;rewrite actual_child_binding in Bind,Here.
assert(Avoid:@callee_avoids F(strlit "child_message")).
{ intros vs p ls rt Look x y ex Code Bad;destruct(child_entry_arguments x vs p ls rt Look)as(-> & _).
exact(evm_free_sound (function_body guestFn_child_message,x) Code ltac:(vm_compute;reflexivity) _ _ Bad ex eq_refl). }
destruct(finished_bind_to_frame true _ _ _ _ (strlit "cm") One (strlit "child_message") binding_actuals launch_tail err Cv Avoid Here Bind)
as(vs & b & ls & rt & val & mid & fin & Args & Look & R & Body & Launch & Tail & End).
rewrite Cv in Look;destruct(child_entry_arguments(dec_clock v)vs b ls rt Look)as(-> & gas & bank & Typed).
destruct(indexed_child_allocation (set_locals ls(dec_clock v)) mid ev rec gas bank val bs pl rows n bo arr tx log builder msg fence first Cv Fr
(indexed_stack_transfer v (set_locals ls(dec_clock v)) ev rec bs pl rows n bo arr tx log builder msg fence first eq_refl Iv) Typed Body)as([m ->] & Im).
lazymatch type of Tail with evaluate(_,?u)=_=>set(site:=u)in * end.
assert(Cm:has_word site(strlit "cm")m)by(unfold site,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Cs:code site=guest_table)by(rewrite(reached_code _ _ _ _ Launch);exact(proj1 M)).
pose proof(launch_tail_throw site fin m err Cs Cm Tail)as Same.
apply(indexed_stack_transfer fin t ev rec bs pl rows n bo arr tx log builder msg fence first (eq_trans Exit End)).
destruct(evaluate_invariants _ _ _ _ Tail)as(D & _ & B & _).
exact(indexed_stack_same_data site fin ev rec bs pl rows n bo arr tx log builder msg fence first Same D B
(indexed_stack_transfer mid site ev rec bs pl rows n bo arr tx log builder msg fence first eq_refl Im)).
Qed.
End Qz1ce0.

Module Qz1ce1.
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
Import Qzf26 Qzf21 Qzf06.
Import Qz1303.
Import Qz1b44 Qz1b45 Qz1b46 Qz1cb Qz48c Qz1c6 Qz1305.
Import Qz1b43 Qz1b47 Qze50 Qz86c.
Import Qz1b4e Qz1cde Qz1ce0 Qze89 Qz1ca.
Theorem indexed_throwing_generic {F}(s t:state 64 F)ev rec err bs pl rows n bo arr tx log builder msg fence first:
mapped s ->frame_record ev ->indexed_stack_state s ev rec bs pl rows n bo arr tx log builder msg fence first ->
evaluate(begin_generic,s)=(Some(Exception evm_tag err),t) ->
indexed_stack_state t ev rec bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros M Fr I Run;pose proof(proj1 I)as(Ev & Cur & (empty & Empty) & Placed).
destruct(throwing_call_before_message s t ev empty err (proj1 M) Ev Empty Run)as(u & last & branch & Cases & At & Branch & End & Gl & Mem).
pose proof(path_mapped _ _ _ _ M At)as Mu.
assert(Iu:indexed_stack_state u ev rec bs pl rows n bo arr tx log builder msg fence first).
{ apply(indexed_refund_fields s u ev rec bs pl rows n bo arr tx log builder msg fence first Fr Gl);[now rewrite(proj2 Mu),(proj2 M)|exact(Qze50.reached_byte_order _ _ _ _ At)| |exact I].
intros addr Away;apply Mem;intros i In;apply Away;cbn[refund_frame_fields List.In]in *;tauto. }
apply(indexed_stack_transfer last t ev rec bs pl rows n bo arr tx log builder msg fence first End).
destruct Cases as[->| ->].
- exact(indexed_throwing_reject_branch u last ev rec err bs pl rows n bo arr tx log builder msg fence first Mu Fr Iu Branch).
- exact(indexed_throwing_launch u last ev rec err bs pl rows n bo arr tx log builder msg fence first Mu Fr Iu Branch).
Qed.
End Qz1ce1.

Module Qz1ce2.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Qz5 Qz3 Qz81 Qz55 Qz473 Qz477 Qz478.
Open Scope N_scope.
Local Opaque evaluate.
Import Qz54 Qz31e Qz67.
Import Qz1 Qzf6e Qz42 Qz150.
Import Qzf8a Qze89.
Section exceptional.
Context {F:Type}(root:prog 64)(start:state 64 F)(P Q:state 64 F->Prop)(key:mlstring)(w:word 64).
Variable transfer:forall x y,state_frame y=state_frame x ->P x ->P y.
Variable exit_frame:forall x y,state_frame y=state_frame x ->Q x ->Q y.
Variables (leaf:prog 64->bool)(allow:funname->bool).
Hypothesis normal:forall p,fallthrough_check leaf allow p=true ->keeps_operand_on_descent key leaf p=true ->
forall x t,reached root start p x ->P x ->has_word x key w ->evaluate(p,x)=(None,t) ->P t.
Hypothesis calls:forall site f args,allow f=true ->calls_here site f args ->operand_invocation root start P key w site f args.
Hypothesis leaves:forall q,leaf q=true ->forall x t err,reached root start q x ->P x ->has_word x key w ->
evaluate(q,x)=(Some(Exception evm_tag err),t) ->Q t.
Hypothesis throws:forall site f args,allow f=true ->calls_here site f args ->
forall x b ls rt err t,reached root start site x ->P x ->has_word x key w ->
Qz81.entry_call x f args b ls rt ->evaluate(b,set_locals ls(dec_clock x))=(Some(Exception evm_tag err),t) ->Q t.
Theorem operand_throw_sound p:fallthrough_check leaf allow p=true ->keeps_operand_on_descent key leaf p=true ->
forall x t err,reached root start p x ->P x ->has_word x key w ->evaluate(p,x)=(Some(Exception evm_tag err),t) ->Q t.
Proof.
induction p;cbn [fallthrough_check keeps_operand_on_descent];lazymatch goal with |-context[if leaf ?q then _ else _]=>destruct(leaf q)eqn:H;[intros _ _ x t err R Px Key E;exact(leaves q H x t err R Px Key E)|]end;try discriminate.
- intros Check Keep x t err R Px Key E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;destruct(eval x e)as[v|]eqn:V;[|discriminate].
destruct(bool_decide _)eqn:S in E;[apply bool_decide_spec in S|discriminate].
lazymatch type of E with context[evaluate(p,?st)]=>set(en:=st)in E end.
destruct(evaluate(p,en))as[r z]eqn:B in E;injection E as -> <-.
eapply(exit_frame z);[reflexivity|];apply andb_true_iff in Keep as[No Sh];eapply(IHp Check Sh en z err);[eapply reached_child;[exact R|eapply dec_run;eassumption]|exact(transfer x en eq_refl Px)|apply bind_other;[apply distinct_operand;exact No|exact Key]|exact B].
- intros Check Keep x t err R Px Key E;apply andb_true_iff in Check as[A B];rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(p1,x))as[[r|]z]eqn:L in E;
apply andb_true_iff in Keep as[Frame AB];apply andb_true_iff in AB as[KA KB].
{ injection E as -> <-;exact(IHp1 A KA x z err (reached_child _ _ _ _ _ _ R (seq_left_run _ _ _)) Px Key L). }
apply(IHp2 B KB z t err);[exact(reached_child _ _ _ _ _ _ R(seq_right_run _ _ _ _ L))|apply(normal p1 A KA x z);[eapply reached_child;[exact R|constructor]|exact Px|exact Key|exact L]|unfold has_word;rewrite(framed_sound key p1 Frame x z None L Logic.I);exact Key|exact E].
- intros Check Keep x t err R Px Key E;apply andb_true_iff in Check as[A B];rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval x e)as[[[cond]| |]|]eqn:V in E;try discriminate.
apply andb_true_iff in Keep as[KA KB];pose proof(branch_run e p1 p2 x cond V)as Path;destruct(negb _)in E,Path;[exact(IHp1 A KA x t err(reached_child _ _ _ _ _ _ R Path)Px Key E)|exact(IHp2 B KB x t err(reached_child _ _ _ _ _ _ R Path)Px Key E)].
- destruct o as[[dst handler]|];try discriminate;destruct dst,handler;try discriminate.
intros Check Keep x t err R Px Key E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A in E;[|discriminate];destruct(lookup_code _ _ _)as[[b [ls rt]]|]eqn:L in E;[|discriminate].
destruct(clock x=?0)eqn:Tick in E;[discriminate|apply N.eqb_neq in Tick];rewrite fix_clock_evaluate in E.
destruct(evaluate(b,_))as[[r|]z]eqn:B in E;[destruct r|];try discriminate.
{ destruct(negb _)in E;discriminate. }
injection E as -> -> <-.
eapply(exit_frame z);[reflexivity|];lazymatch type of R with reached _ _ ?site _=>eapply(throws site _ _ Check (conj eq_refl eq_refl) x b ls rt err z R Px Key)end;[exists vs;auto|exact B].
- intros Check Keep x t err R Px Key E;apply andb_true_iff in Check as[Allow Check].
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A in E;[|discriminate].
destruct(lookup_code _ _ _)as[[b [ls rt]]|]eqn:L in E;[|discriminate];destruct(clock x=?0)eqn:Tick in E;[discriminate|apply N.eqb_neq in Tick];rewrite fix_clock_evaluate in E.
destruct(evaluate(b,_))as[[r|]z]eqn:B in E;[destruct r|];try discriminate.
2:{ injection E as -> -> <-.
eapply(exit_frame z);[reflexivity|];lazymatch type of R with reached _ _ ?site _=>eapply(throws site _ _ Allow (conj eq_refl eq_refl) x b ls rt err z R Px Key)end;[exists vs;auto|exact B]. }
destruct(_ && _)%bool eqn:Sh in E;[apply andb_true_iff in Sh as[S T];apply bool_decide_spec in S,T|discriminate].
lazymatch type of E with context[evaluate(p,?st)]=>set(en:=st)in E end;destruct(evaluate(p,en))as[o u]eqn:Body in E;injection E as -> <-.
lazymatch type of L with lookup_code _ ?f _=_=>lazymatch type of A with extra.OPT_MMAP _ ?args=_=>assert(Enter:Qz81.entry_call x f args b ls rt)by(exists vs;auto)end end.
assert(At:reached root start p en)by(eapply reached_child;[exact R|eapply continuation_run;[exact Enter|exact B|exact S|exact T]]).
eapply(exit_frame u);[reflexivity|];apply andb_true_iff in Keep as[No Shd];apply(IHp Check Shd en u err At);[apply(transfer z en eq_refl)|apply bind_other;[apply distinct_operand;exact No|exact Key]|exact Body].
lazymatch type of R with reached _ _ ?site _=>eapply(calls site _ _ Allow (conj eq_refl eq_refl) x b ls rt _ z R Px Key)end;[exists vs;auto|exact B].
Qed.
End exceptional.
End Qz1ce2.

Module Qz1ce3.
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
Import Qzc Qz10 Qz3 Qz5 Qz4bf Qz4c4 Qz8c Qz7.
Open Scope N_scope.
Import Qz1 Qz18 Qzd4 Qzd3 Qz149 Qzde Qz3b9 Qz6ff Qz4ef.
Import Qz415 Qz16d Qz51 Qz50 Qz68 Qz1c Qz42.
Import Qz712 Qz1ca Qz1d2 Qz4d Qz8f Qz81 Qz5c Qz1cb.
Import Qz86c Qze4a Qz1d1 Qze0 Qzfc Qz2e9 Qz55 Qz56 Qz4ee Qz2c0 Qz3d2 Qzf7 Qz1c7 Qz67 Qz175 Qz3b5 Qz320 Qze4b Qz173.
Import Qze4c.
Import alignment.
Import Qze4d Qzd81 Qzd80 Qze1 Qz2ac Qze3 Qz63 Qz6f5 Qzd7b Qz14a Qz23 Qz4a Qz2c4 Qz49e Qz2c2 Qze4a Qz1e Qz3de Qz81.
Import SourceSemantics Parameters.
Import Qze4e Qze49.
Import Qz4e7 Qze4f Qzdbb Qzdb3 Qz159 Qz4e8.
Import Qz2b5 Qzf2 Qze91 Qze43 Qze93 Qze99 Qze50 Qzf01 Qzf52 Qzf53 Qzf21 Qzef6 Qzf0c Qzdbc Qzf55 Qz17c ProtectedGlobal Qzc08 Qzc06 Qze96 Qzebc.
Import Qzf62 Qzf26 Qzf61 Qzf65 Qz2c5.
Import Qzf66 Qzd78.
Import Qzf64 Qzf63 Qzf45.
Import Qzf69.
Import Qz54 Qz55.
Import Qzf6d Qz872 Qz480.
Import Qzf6b Qzf57 Qz1cc Qze0 Qzfc Qzf68.
Import Qzf6e Qz2c8 Qzf6f Qzf71 Qz31e Qz479.
Import Qzf73 Qzf8b.
Import Qzf8c Qzf97.
Import Qzf9a Qzf98.
Import Qzf9c.

Import Qz4f9 Qz61c Qz318 Qz415 Qz44a.
Import Qzfa1 Qzfa0 Qzf8a.
Import Qzfa2 Qz4f5.
Import Qz8b1 Qz18 Qz871 Qz12c1 Qz127b Qz8b6 Qz68 Qz51 Qz50 Qz3e4.
Import Qzf95 Qzf90 Qz12dd Qz12d0 Qzf88 Qz12da.
Import Qz12ec Qz12ef Qzf75.
Import Qz12fb Qzf89.
Import Qz12e9 Qz12ea.
Import Qz1cd2 Qze89 Qz47a.
Lemma remaining_throw_data {F}(x t:state 64 F) f args b ls rt err:
mapped x ->remaining_setup_call f=true ->Qz81.entry_call x f args b ls rt ->
evaluate(b,set_locals ls(dec_clock x))=(Some(Exception evm_tag err),t) ->
memory_globals t=memory_globals x.
Proof.
intros M Allow Entry Run.
pose proof Entry as(vs & _ & L & _).
set(en:=set_locals ls(dec_clock x))in *.
assert(Quiet:evm_quiet_fn f=true ->False).
{ intro Q;exact(evm_free_sound (b,en) (proj1 M) (quiet_callee x f args b ls rt (proj1 M) Entry Q) _ _ Run err eq_refl). }
apply andb_true_iff in Allow as[Allow NotExt];apply andb_true_iff in Allow as[Allowed Exclude].
apply orb_true_iff in Allowed as[Named|Read].
2:{ rewrite(proj1 M)in L;exact(arithmetic_reader_sound 12 f Read vs b ls rt L en t _ (proj1 M) Run). }
unfold setup_effect_names in Named;apply member_name_in in Named;destruct Named as[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]];
try discriminate Exclude;try discriminate NotExt;try solve[exfalso;apply Quiet;vm_compute;reflexivity].
assert(Fn:FLOOKUP guest_table(strlit "charge_gas")=Some([(strlit "amount",One)],(function_body guestFn_charge_gas,One)))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 M) Fn L)as ->.
exact(charge_exception_unchanged en t _ err (proj1 M) Run).
Qed.
Lemma setup_leaf_throw_data {F}(x t:state 64 F) q err:
mapped x ->buffer_setup_leaf q=true ->
evaluate(q,x)=(Some(Exception evm_tag err),t) ->memory_globals t=memory_globals x.
Proof.
intros M Allow Run;apply orb_true_iff in Allow as[Store|Read].
- destruct q;try discriminate Store;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
repeat match type of Run with context[match ?v with _=>_ end]=>destruct v;try discriminate Run end.
- exact(arithmetic_read_only_sound _ (arithmetic_reader_sound 5) q Read x t _ (proj1 M) Run).
Qed.
End Qz1ce3.

Module Qz1ce4.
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
Import SourceSemantics Parameters.


Import Qzdf5 Qze19 Qzd65 Qz8b8 Qz957 Qz5d5 Qzaff Qz4a Qzb00 Qzaea Qz5 Qz3.
Import Qz81 Qze1 Qze0 Qz5bf Qz17c Qz3ad Qz5c0 Qz317 Qz600 Qz5fa Qz5ff Qz382.
Import Qz3b3 Qz1 Qz3ab Qz333 Qz3ac ProtectedGlobal Qz6ac Qz628 Qz318 Qz6ad Qz876 Qz877.
Import Qz1e Qz32b Qz330 Qz88f Qz8f Qz18 Qz173 Qz7 Qz55 Qz8c Qze3 Qz4ff.
Import Qz32a Qz890 Qz8b9 Qz8d0 Qz4a6 Qz4a5 Qz4f9 Qz3b8 Qzf7 Qz159 Qz4f Qz31e.
Import Qz2db Qz2ac Qz23 Qz453 Qz8d4 Qz6aa Qz6a4 Qz6a6 Qz6a5 Qz184 Qz64a.
Import Qz44a Qz874 Qz8cb Qz8dd Qz676 Qz8de Qz450 Qzd4 Qz67 Qz8ec Qz44f Qz8eb.
Import Qz8f3 Qz8ea Qz8e6 Qz7c5 Qz8f4 Qz362 Qz883 Qze6 Qz8f5 Qz8fd Qz8fe Qz8ff.
Import Qz908 Qz8f6 Qzae4 Qzae5 Qzb01 Qzae6 Qzb02 Qzb03 Qzb1d Qzb5f Qzb9c Qzb1e.
Import Qzb5c Qzb5b Qz82c Qzb9d Qzba0 Qz31b Qzc4a Qzc53 Qzc54 Qz63 Qzc55 Qzc7f.
Import Qzc80 Qzc75 Qz1c6 Qzc49 Qzc81 Qzc87 Qzc85 Qzc88 Qz624 Qzcab Qzcac Qzc77.
Import Qzc63 Qzc60 Qzfc Qz2e9 Qz4fa Qzcad Qz1c2 Qzcb0 Qzcaf Qz1c3 Qzcb3 Qzcb8.
Import Qzcb9 Qzd1f Qzd20 Qzd21 Qzd22 Qzd23 Qzd45 Qzd43 Qzd41 Qzd46 Qzd57 Qzd58.
Import Qzcc1 Qzcc3 Qzcc2 Qz54 Qz8f2 Qzc0b Qzd59 Qzc0c Qzc08 Qzcca Qzcb7 Qzd5a.
Import Qzd4f Qzd52 Qzc09 Qz8c5 Qzd5b Qz5ad Qzc06 Qz663 Qzc07 Qz662 Qz670 Qzd5e.
Import Qzd5d Qzd5f Qz8c3 Qzd60 Qzd64 Qzd6f Qz6a8 Qzd71 Qzdda Qz455 Qz319 Qz2f2.
Import Qz197 Qzcee Qzd14 Qz8e9 Qz8d7 Qzd13 Qzddb Qzde3 Qzde4 Qzcdb Qze1a Qze1b.
Import Qzddc Qzdf7 Qze1c Qzcda Qzcbf Qzde6 Qzdef Qz679 Qzd66 Qze31 Qze32.
Import Qze3f Qz621 Qze41 Qzd0e Qzde Qzef6 Qzf0c Qz1283 Qz1284 Qzf01 Qz1285 Qzf1c.
Import Qz1286 Qzf18 Qze97 Qze99 Qz1287 Qz128a Qz1280 Qz127e Qzf19 Qz1282.
Import Qz1281 Qz1295 Qz1296 Qz1297 Qz1299 Qz12b4 Qz129a Qz12b3 Qz12b8 Qz12ba Qz12bb.
Import Qzc Qz10 Qz4bf Qz4c4 Qzd3 Qz149 Qz3d2 Qz3b9 Qz6ff Qz4ef Qz415.
Import Qz16d Qz51 Qz50 Qz68 Qz1c Qz42 Qz712 Qz1ca Qz1d2 Qz4d Qz5c.
Import Qz1cb Qz86c Qze4a Qz1d1 Qz56 Qz4ee Qz2c0 Qz1c7 Qz175 Qz3b5 Qz320 Qze4b.
Import Qze4c Qze4d Qzd81 Qzd80 Qz6f5 Qzd7b Qz14a Qz2c4 Qz49e Qz2c2 Qz3de.
Import Qze4e Qze49 Qz4e7 Qze4f Qzdbb Qzdb3 Qz4e8 Qz2b5 Qzf2 Qze91.
Import Qze43 Qze93 Qze50 Qzf52 Qzf53 Qzf21 Qzdbc Qzf55 Qze96 Qzebc Qzf62 Qzf26.
Import Qzf61 Qzf65 Qz2c5 Qzf66 Qzd78 Qzf64 Qzf63 Qzf45 Qzf69.
Import Qzf6b Qzf68 Qzf6d Qz872 Qz480 Qzf57 Qz1cc Qz2c8 Qzf6f Qzf71 Qz479.
Import Qz17a Qzf74 Qz871 Qzf70 Qz17b Qzf6e Qzf75 Qz4f5 Qzf88 Qzf89 Qz158 Qzf73.
Import Qzf8a Qzf90 Qzf8b Qze67 Qzf92 Qzf86 Qz150 Qzf93 Qzf91 Qzf94 Qzf95.
Import Qz9a6 Qz12d1 Qz12dd Qz12da Qz127b Qz12c1 Qz12e2 Qz12bc Qz12de Qz12e7.
Import Qz12e8.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import Qz12e9 Qz12cd.

Import Qze4c.
Import Qze4e Qze49.
Import Qz2b5 Qzf2 Qze91 Qze43 Qze93 Qze99 Qze50 Qzf01 Qzf52 Qzf53 Qzf21 Qzef6 Qzf0c Qzdbc Qzf55 Qz17c ProtectedGlobal Qzc08 Qzc06 Qze96 Qzebc.
Import Qzf62 Qzf26 Qzf61 Qzf65 Qz2c5.
Import Qzf66 Qzd78.
Import Qzf64 Qzf63 Qzf45.
Import Qzf69.
Import Qz54 Qz55.
Import Qzf6d Qz872 Qz480.
Import Qzf6b Qzf57 Qze0 Qzfc Qzf68.
Import Qzf6f Qz31e Qz479.
Import Qz17a Qzf74 Qz871 Qzf71 Qzf70 Qz17b Qz2c8 Qz8c.
Import Qzf6e Qzf75 Qz4f5 Qz1cc.
Import Qzf88 Qzf89 Qz158.

Import Qzf90 Qzf8b.
Import Qz679 Qze67 Qzf92 Qzf86 Qz150 Qz68.
Import Qzf93 Qzf91.
Import Qzf73 Qzf8a Qzf8c Qzf96.
Import Qzf97 Qz12eb Qz12e8 Qz12c1 Qz127b.
Import Qz105f Qz12fc Qz12ea.
Import Qz187b Qz1cc9.
Import Qz1ccb Qz1cd2 Qz1cca Qz1c62.
Import Qz1ce2 Qz1ce3 Qze89.
Theorem indexed_handler_throw {scope:prog 64} input ctxt s0 k sys dispatch op s t err lower ev rec root bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in reached Qz1e.entry_call start main sys ->
reached main sys scope dispatch ->reached scope dispatch (operand_suffix op)s ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n bs ->storage_key_order bs tx ->
(op=244 \/op=250) ->frame_record ev ->w2n rec+104<=w2n ev ->frame_record root ->(root=ev \/w2n ev+280<=w2n root) ->
let name:=masked_operand_name op in let P:=fun u=>indexed_message_setup u ev rec root bs pl rows n bo arr tx log builder msg fence first in
P s ->placed_frame_buffer s ev ->has_word s name(ev+n2w 240)%w ->
(forall x y ex,reached(setup_prefix op)s(price_and_warm name(lookup_tail op))x ->
P x /\placed_frame_buffer x ev ->has_word x name(ev+n2w 240)%w ->
evaluate(price_and_warm name(lookup_tail op),x)=(Some(Exception evm_tag ex),y) ->
P y /\placed_frame_buffer y ev) ->
evaluate(setup_prefix op,s)=(Some(Exception evm_tag err),t) ->
P t /\placed_frame_buffer t ev.
Proof.
intros D start main Sys Active Parent U Saved Time Floor Order Op Fr Gap Root Geo name P Ps Buf Key Price Run.
assert(Mstart:mapped start)by(split;[exact(evaluate_decls_functions (set_structs ctxt(sourceInitialState input)) guestAst s0 D)|exact(Qz23.declaration_domain guestAst (set_structs ctxt(sourceInitialState input)) s0 D)]).
pose proof(path_mapped _ _ _ _ (path_mapped _ _ _ _ (path_mapped _ _ _ _ Mstart Sys)Active)Parent)as M.
assert(Origins:call_origins scope dispatch(setup_prefix op)s).
{ intros q x f args b ls rt At Here Enter;eapply reached_trans;[exact Parent|exact(before_mark_call_origins started_mark (operand_suffix op)s q x f args b ls rt At Here Enter)]. }
set(J:=fun u=>P u /\placed_frame_buffer u ev).
assert(Same:forall x y:state 64 _,state_frame y=state_frame x ->J x ->J y).
{ intros x y E (Px & B);split;[apply(indexed_setup_same x y ev rec root bs pl rows n bo arr tx log builder msg fence first);[exact(f_equal (@memory_globals _) E)|exact(f_equal (@memaddrs _ _) E)|exact(f_equal (@be _ _) E)|exact Px]|exact(buffer_data_transfer x y ev(f_equal (@memory_globals _)E)B)]. }
pose proof(indexed_normal_buffer_setup_leaf op s ev rec root bs pl rows n bo arr tx log builder msg fence first)as Leaf.
pose proof(indexed_remaining_setup_invocation op s ev rec root bs pl rows n bo arr tx log builder msg fence first Op M Fr Gap Root Geo)as Call.
destruct(buffer_warm_sites op Op)as(_ & Keeps & _);destruct(remaining_setup_checks op Op)as(Checked & Tail).
assert(Data:forall (x y:state 64 _) p r, J x ->evaluate(p,x)=(r,y) ->memory_globals y=memory_globals x ->J y).
{ intros a b p r (Pa & Ba) E Eq;destruct(evaluate_invariants _ _ _ _ E)as(Dom & _ & Byte & _).
split;[exact(indexed_setup_same a b ev rec root bs pl rows n bo arr tx log builder msg fence first Eq Dom Byte Pa)|exact(buffer_data_transfer a b ev Eq Ba)]. }
refine(operand_throw_sound (setup_prefix op)s J J (masked_operand_name op)(ev+n2w 240)%w Same Same
(buffer_warm_leaf op)remaining_setup_call _ _ _ _ _ Checked Keeps s t err(reached_root _ _) (conj Ps Buf) Key Run).
- apply(operand_leaf_check_sound (setup_prefix op)s J (masked_operand_name op)(ev+n2w 240)%w Same (buffer_warm_leaf op)remaining_setup_call).
+ intros q Allow x y R (Px & B) Word E;destruct(buffer_warm_leaf_cases _ _ Allow)as[L|[Orig|Priced]].
* exact(Leaf q M Fr Root Geo L x y R (conj Px B) E).
* subst q;split;[exact(original_warm_price_entry x y (masked_operand_name op)ev rec root bs pl rows n bo arr tx log builder msg fence first(path_mapped _ _ _ _ M R) Fr Root Px Word E)|exact(original_warm_buffer x y (masked_operand_name op)ev rec root bs pl rows n bo arr tx log builder msg fence first(path_mapped _ _ _ _ M R) Fr Root (proj1 Px) Word E B)].
* subst q;destruct(proj2 Px)as(Ix & Handles).
pose proof(handler_code_binding op Op)as Hb;rewrite Hb in R,E.
assert(Room:w2n(ev+n2w 240)%w=w2n ev+240)by(rewrite frame_slot_offset;[reflexivity|pose proof(proj1(proj2 Fr))as End;change(w2n ev+280<=2965299200)in End;change(dimword 64)with 18446744073709551616;lia]).
destruct(reached_local_dispatch_two_lookups input ctxt s0 k sys dispatch (setup_prefix op)s x y lower (masked_operand_name op)(after_code_lookup op)(ev+n2w 240)%w ev rec root bs pl rows n bo arr tx log builder msg fence first D Sys Active M Origins U Saved Time Floor Order Fr Root Geo Handles R (proj1 Px) Ix Word ltac:(change(w2n heap_limit)with scratchStart;pose proof(proj1 Fr);lia) ltac:(pose proof(proj1(proj2 Fr))as End;change(w2n ev+280<=2965299200)in End;change(dimword 64)with 18446744073709551616;lia) E)as(u & last & At & Pu & Bu & Iu & Hu & Rest & Eq).
apply(Same last y Eq);exact(fallthrough_check_sound (setup_prefix op)s J Same buffer_setup_leaf remaining_setup_call (fun q C=>Leaf q M Fr Root Geo C) Call _ Tail u last At (conj (conj Pu(conj Iu Hu))(Bu B)) Rest).
+ intros site f args Allow Here x b ls rt rv y R Px _ Enter E;exact(Call site f args Allow Here x b ls rt rv y R Px Enter E).
- intros site f args Allow Here x b ls rt rv y R Px _ Enter E;exact(Call site f args Allow Here x b ls rt rv y R Px Enter E).
- intros q Allow x y ex R Jx Word E;destruct(buffer_warm_leaf_cases _ _ Allow)as[L|[Orig|Priced]].
+ exact(Data x y _ _ Jx E (setup_leaf_throw_data x y q ex (path_mapped _ _ _ _ M R) L E)).
+ subst q;exfalso;exact(evm_free_sound (original_warm(masked_operand_name op),x) (path_code _ _ (proj1 M) _ _ R)
ltac:(vm_compute;reflexivity) _ _ E ex eq_refl).
+ subst q;exact(Price x y ex R Jx Word E).
- intros site f args Allow Here x b ls rt ex y R Jx Word Enter E.
exact(Data (set_locals ls(dec_clock x)) y _ _ (Same x (set_locals ls(dec_clock x)) eq_refl Jx) E
(remaining_throw_data x y f args b ls rt ex (path_mapped _ _ _ _ M R) Allow Enter E)).
Qed.
End Qz1ce4.

Module Qz1ce5.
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
Import SourceSemantics Parameters.


Import Qzdf5 Qze19 Qzd65 Qz8b8 Qz957 Qz5d5 Qzaff Qz4a Qzb00 Qzaea Qz5 Qz3.
Import Qz81 Qze1 Qze0 Qz5bf Qz17c Qz3ad Qz5c0 Qz317 Qz600 Qz5fa Qz5ff Qz382.
Import Qz3b3 Qz1 Qz3ab Qz333 Qz3ac ProtectedGlobal Qz6ac Qz628 Qz318 Qz6ad Qz876 Qz877.
Import Qz1e Qz32b Qz330 Qz88f Qz8f Qz18 Qz173 Qz7 Qz55 Qz8c Qze3 Qz4ff.
Import Qz32a Qz890 Qz8b9 Qz8d0 Qz4a6 Qz4a5 Qz4f9 Qz3b8 Qzf7 Qz159 Qz4f Qz31e.
Import Qz2db Qz2ac Qz23 Qz453 Qz8d4 Qz6aa Qz6a4 Qz6a6 Qz6a5 Qz184 Qz64a.
Import Qz44a Qz874 Qz8cb Qz8dd Qz676 Qz8de Qz450 Qzd4 Qz67 Qz8ec Qz44f Qz8eb.
Import Qz8f3 Qz8ea Qz8e6 Qz7c5 Qz8f4 Qz362 Qz883 Qze6 Qz8f5 Qz8fd Qz8fe Qz8ff.
Import Qz908 Qz8f6 Qzae4 Qzae5 Qzb01 Qzae6 Qzb02 Qzb03 Qzb1d Qzb5f Qzb9c Qzb1e.
Import Qzb5c Qzb5b Qz82c Qzb9d Qzba0 Qz31b Qzc4a Qzc53 Qzc54 Qz63 Qzc55 Qzc7f.
Import Qzc80 Qzc75 Qz1c6 Qzc49 Qzc81 Qzc87 Qzc85 Qzc88 Qz624 Qzcab Qzcac Qzc77.
Import Qzc63 Qzc60 Qzfc Qz2e9 Qz4fa Qzcad Qz1c2 Qzcb0 Qzcaf Qz1c3 Qzcb3 Qzcb8.
Import Qzcb9 Qzd1f Qzd20 Qzd21 Qzd22 Qzd23 Qzd45 Qzd43 Qzd41 Qzd46 Qzd57 Qzd58.
Import Qzcc1 Qzcc3 Qzcc2 Qz54 Qz8f2 Qzc0b Qzd59 Qzc0c Qzc08 Qzcca Qzcb7 Qzd5a.
Import Qzd4f Qzd52 Qzc09 Qz8c5 Qzd5b Qz5ad Qzc06 Qz663 Qzc07 Qz662 Qz670 Qzd5e.
Import Qzd5d Qzd5f Qz8c3 Qzd60 Qzd64 Qzd6f Qz6a8 Qzd71 Qzdda Qz455 Qz319 Qz2f2.
Import Qz197 Qzcee Qzd14 Qz8e9 Qz8d7 Qzd13 Qzddb Qzde3 Qzde4 Qzcdb Qze1a Qze1b.
Import Qzddc Qzdf7 Qze1c Qzcda Qzcbf Qzde6 Qzdef Qz679 Qzd66 Qze31 Qze32.
Import Qze3f Qz621 Qze41 Qzd0e Qzde Qzef6 Qzf0c Qz1283 Qz1284 Qzf01 Qz1285 Qzf1c.
Import Qz1286 Qzf18 Qze97 Qze99 Qz1287 Qz128a Qz1280 Qz127e Qzf19 Qz1282.
Import Qz1281 Qz1295 Qz1296 Qz1297 Qz1299 Qz12b4 Qz129a Qz12b3 Qz12b8 Qz12ba Qz12bb.
Import Qzc Qz10 Qz4bf Qz4c4 Qzd3 Qz149 Qz3d2 Qz3b9 Qz6ff Qz4ef Qz415.
Import Qz16d Qz51 Qz50 Qz68 Qz1c Qz42 Qz712 Qz1ca Qz1d2 Qz4d Qz5c.
Import Qz1cb Qz86c Qze4a Qz1d1 Qz56 Qz4ee Qz2c0 Qz1c7 Qz175 Qz3b5 Qz320 Qze4b.
Import Qze4c Qze4d Qzd81 Qzd80 Qz6f5 Qzd7b Qz14a Qz2c4 Qz49e Qz2c2 Qz3de.
Import Qze4e Qze49 Qz4e7 Qze4f Qzdbb Qzdb3 Qz4e8 Qz2b5 Qzf2 Qze91.
Import Qze43 Qze93 Qze50 Qzf52 Qzf53 Qzf21 Qzdbc Qzf55 Qze96 Qzebc Qzf62 Qzf26.
Import Qzf61 Qzf65 Qz2c5 Qzf66 Qzd78 Qzf64 Qzf63 Qzf45 Qzf69.
Import Qzf6b Qzf68 Qzf6d Qz872 Qz480 Qzf57 Qz1cc Qz2c8 Qzf6f Qzf71 Qz479.
Import Qz17a Qzf74 Qz871 Qzf70 Qz17b Qzf6e Qzf75 Qz4f5 Qzf88 Qzf89 Qz158 Qzf73.
Import Qzf8a Qzf90 Qzf8b Qze67 Qzf92 Qzf86 Qz150 Qzf93 Qzf91 Qzf94 Qzf95.
Import Qz9a6 Qz12d1 Qz12dd Qz12da Qz127b Qz12c1 Qz12e2 Qz12bc Qz12de Qz12e7.
Import Qz12e8.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qz12cd.
Import Qz1cc5 Qz1cc7 Qz12ff Qz3ab.
Import Qz105f Qz2d2.
Import Qz187b Qz1cc4.
Import Qze00 Qz48e Qz48f Qze89 Qz714 Qzf94 Qz1ce3 Qz1cd2.
Lemma throwing_bind_clock {F} k sh fn args p (s t:state 64 F) err:
evaluate(DecCall k sh fn args p,s)=(Some(Exception evm_tag err),t) ->clock s<>0.
Proof.
intro E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E;destruct(extra.OPT_MMAP _ _);[|discriminate];destruct(lookup_code _ _ _) as [[b [ls rt]]|];[|discriminate].
intros Z;rewrite Z in E;discriminate.
Qed.
Lemma priced_callees_quiet {F} f:f=strlit "calculate_delegation_cost" \/ f=strlit "ext_code_of" ->@callee_avoids F f.
Proof.
intros H vs p ls rt Look x y ex Code Bad.
assert(Quiet:evm_free evm_quiet_fn p=true).
{ destruct H as[->| ->].
- assert(Fd:FLOOKUP guest_table(strlit "calculate_delegation_cost")=Some([(strlit "addr",One)],(cost_program,Comb[One;One;One])))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite Fd in Look;destruct(_ && _)%bool in Look;[injection Look as <- _ _|discriminate Look];vm_compute;reflexivity.
- assert(Fc:FLOOKUP guest_table(strlit "ext_code_of")=Some([(strlit "addr",One)],(function_body guestFn_ext_code_of,Comb[One;One])))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite Fc in Look;destruct(_ && _)%bool in Look;[injection Look as <- _ _|discriminate Look];vm_compute;reflexivity. }
exact(evm_free_sound (p,x) Code Quiet _ _ Bad ex eq_refl).
Qed.
Lemma gate_throw_data {F}(s t:state 64 F) err:
mapped s ->evaluate(delegation_gate,s)=(Some(Exception evm_tag err),t) ->memory_globals t=memory_globals s.
Proof.
intros M Run;unfold delegation_gate in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
destruct(eval s _)as[[[w]| |]|]eqn:G in Run;try discriminate Run.
destruct(negb _)in Run;[|rewrite evaluate_eqn in Run;discriminate Run].
assert(Avoid:@avoids_evm_error F Qzf94.delegated_warm).
{ intros a b ex Code E;exact(evm_free_sound (Qzf94.delegated_warm,a) Code eq_refl _ _ E ex eq_refl). }
pose proof(raise_before_suffix _ _ s t err (proj1 M) Avoid Run)as E.
change(evaluate(panLang.Call(Some(None,None))(strlit "charge_gas")[RField 2(Var Local(strlit "dl"))],s)=(Some(Exception evm_tag err),t))in E.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A in E;[|discriminate];destruct(lookup_code _ _ _)as[[b [ls rt]]|]eqn:L in E;[|discriminate].
destruct(clock s=?0)eqn:Tick in E;[discriminate|apply N.eqb_neq in Tick];rewrite fix_clock_evaluate in E.
destruct(evaluate(b,_))as[[r|]z]eqn:B in E;[destruct r|];try discriminate E.
{ destruct(negb _)in E;discriminate. }
injection E as -> -> <-.
exact(remaining_throw_data s z (strlit "charge_gas") [RField 2(Var Local(strlit "dl"))] b ls rt err M eq_refl
(ex_intro _ vs (conj A(conj L Tick))) B).
Qed.
End Qz1ce5.

Module Qz1ce6.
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
Import SourceSemantics Parameters.


Import Qzdf5 Qze19 Qzd65 Qz8b8 Qz957 Qz5d5 Qzaff Qz4a Qzb00 Qzaea Qz5 Qz3.
Import Qz81 Qze1 Qze0 Qz5bf Qz17c Qz3ad Qz5c0 Qz317 Qz600 Qz5fa Qz5ff Qz382.
Import Qz3b3 Qz1 Qz3ab Qz333 Qz3ac ProtectedGlobal Qz6ac Qz628 Qz318 Qz6ad Qz876 Qz877.
Import Qz1e Qz32b Qz330 Qz88f Qz8f Qz18 Qz173 Qz7 Qz55 Qz8c Qze3 Qz4ff.
Import Qz32a Qz890 Qz8b9 Qz8d0 Qz4a6 Qz4a5 Qz4f9 Qz3b8 Qzf7 Qz159 Qz4f Qz31e.
Import Qz2db Qz2ac Qz23 Qz453 Qz8d4 Qz6aa Qz6a4 Qz6a6 Qz6a5 Qz184 Qz64a.
Import Qz44a Qz874 Qz8cb Qz8dd Qz676 Qz8de Qz450 Qzd4 Qz67 Qz8ec Qz44f Qz8eb.
Import Qz8f3 Qz8ea Qz8e6 Qz7c5 Qz8f4 Qz362 Qz883 Qze6 Qz8f5 Qz8fd Qz8fe Qz8ff.
Import Qz908 Qz8f6 Qzae4 Qzae5 Qzb01 Qzae6 Qzb02 Qzb03 Qzb1d Qzb5f Qzb9c Qzb1e.
Import Qzb5c Qzb5b Qz82c Qzb9d Qzba0 Qz31b Qzc4a Qzc53 Qzc54 Qz63 Qzc55 Qzc7f.
Import Qzc80 Qzc75 Qz1c6 Qzc49 Qzc81 Qzc87 Qzc85 Qzc88 Qz624 Qzcab Qzcac Qzc77.
Import Qzc63 Qzc60 Qzfc Qz2e9 Qz4fa Qzcad Qz1c2 Qzcb0 Qzcaf Qz1c3 Qzcb3 Qzcb8.
Import Qzcb9 Qzd1f Qzd20 Qzd21 Qzd22 Qzd23 Qzd45 Qzd43 Qzd41 Qzd46 Qzd57 Qzd58.
Import Qzcc1 Qzcc3 Qzcc2 Qz54 Qz8f2 Qzc0b Qzd59 Qzc0c Qzc08 Qzcca Qzcb7 Qzd5a.
Import Qzd4f Qzd52 Qzc09 Qz8c5 Qzd5b Qz5ad Qzc06 Qz663 Qzc07 Qz662 Qz670 Qzd5e.
Import Qzd5d Qzd5f Qz8c3 Qzd60 Qzd64 Qzd6f Qz6a8 Qzd71 Qzdda Qz455 Qz319 Qz2f2.
Import Qz197 Qzcee Qzd14 Qz8e9 Qz8d7 Qzd13 Qzddb Qzde3 Qzde4 Qzcdb Qze1a Qze1b.
Import Qzddc Qzdf7 Qze1c Qzcda Qzcbf Qzde6 Qzdef Qz679 Qzd66 Qze31 Qze32.
Import Qze3f Qz621 Qze41 Qzd0e Qzde Qzef6 Qzf0c Qz1283 Qz1284 Qzf01 Qz1285 Qzf1c.
Import Qz1286 Qzf18 Qze97 Qze99 Qz1287 Qz128a Qz1280 Qz127e Qzf19 Qz1282.
Import Qz1281 Qz1295 Qz1296 Qz1297 Qz1299 Qz12b4 Qz129a Qz12b3 Qz12b8 Qz12ba Qz12bb.
Import Qzc Qz10 Qz4bf Qz4c4 Qzd3 Qz149 Qz3d2 Qz3b9 Qz6ff Qz4ef Qz415.
Import Qz16d Qz51 Qz50 Qz68 Qz1c Qz42 Qz712 Qz1ca Qz1d2 Qz4d Qz5c.
Import Qz1cb Qz86c Qze4a Qz1d1 Qz56 Qz4ee Qz2c0 Qz1c7 Qz175 Qz3b5 Qz320 Qze4b.
Import Qze4c Qze4d Qzd81 Qzd80 Qz6f5 Qzd7b Qz14a Qz2c4 Qz49e Qz2c2 Qz3de.
Import Qze4e Qze49 Qz4e7 Qze4f Qzdbb Qzdb3 Qz4e8 Qz2b5 Qzf2 Qze91.
Import Qze43 Qze93 Qze50 Qzf52 Qzf53 Qzf21 Qzdbc Qzf55 Qze96 Qzebc Qzf62 Qzf26.
Import Qzf61 Qzf65 Qz2c5 Qzf66 Qzd78 Qzf64 Qzf63 Qzf45 Qzf69.
Import Qzf6b Qzf68 Qzf6d Qz872 Qz480 Qzf57 Qz1cc Qz2c8 Qzf6f Qzf71 Qz479.
Import Qz17a Qzf74 Qz871 Qzf70 Qz17b Qzf6e Qzf75 Qz4f5 Qzf88 Qzf89 Qz158 Qzf73.
Import Qzf8a Qzf90 Qzf8b Qze67 Qzf92 Qzf86 Qz150 Qzf93 Qzf91 Qzf94 Qzf95.
Import Qz9a6 Qz12d1 Qz12dd Qz12da Qz127b Qz12c1 Qz12e2 Qz12bc Qz12de Qz12e7.
Import Qz12e8.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qz12cd.
Import Qz1cc5 Qz1cc7 Qz12ff Qz3ab.
Import Qz105f Qz2d2.
Import Qz187b Qz1cc4.
Import Qze00 Qz1ce5 Qz1cca Qze89.
Theorem throwing_local_dispatch_price_and_warm {scope:prog 64} input ctxt s0 k sys dispatch anchor origin s t err lower name rest orig ev rec root bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in reached Qz1e.entry_call start main sys ->reached main sys scope dispatch ->mapped origin ->call_origins scope dispatch anchor origin ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n bs ->storage_key_order bs tx ->
frame_record ev ->frame_record root ->(root=ev \/w2n ev+280<=w2n root) ->
let P:=fun u=>message_setup_state u ev rec root bs pl rows n bo arr tx log builder msg fence first in
let Ready:=fun u=>lookup_indexes u bs pl rows n bo arr tx log builder msg fence first in
ordered_message_handles s bs msg ->
reached anchor origin(price_and_warm name rest)s ->P s ->Ready s ->has_word s name orig ->w2n heap_limit<=w2n orig ->w2n orig+20<=dimword 64 ->
evaluate(price_and_warm name rest,s)=(Some(Exception evm_tag err),t) ->
(indexed_message_setup t ev rec root bs pl rows n bo arr tx log builder msg fence first /\
(placed_frame_buffer s ev ->placed_frame_buffer t ev)) \/
exists u last key,reached anchor origin rest u /\P u /\(placed_frame_buffer s ev ->placed_frame_buffer u ev) /\Ready u /\ordered_message_handles u bs msg /\has_word u(strlit "code_address")key /\lookup_key u bs tx key /\evaluate(rest,u)=(Some(Exception evm_tag err),last) /\state_frame t=state_frame last.
Proof.
intros D start main Sys Active M Origins U Saved Time Floor Order Fr Root Geo P Ready Handles At Live Ix Original High Fit Run.
assert(Mstart:mapped start).
{ split.
- exact(evaluate_decls_functions (set_structs ctxt(sourceInitialState input)) guestAst s0 D).
- exact(Qz23.declaration_domain guestAst (set_structs ctxt(sourceInitialState input)) s0 D). }
pose proof(path_mapped _ _ _ _ M At)as Ms.
unfold price_and_warm in At,Run.
destruct(error_after_clean_bind _ _ _ _ _ _ _ _ _ _ (proj1 Ms) (priced_callees_quiet _ (or_introl eq_refl)) At Run)as(vs & b & ls & rt & val & z & last & Args & L & CallAt & Call & BodyAt & Body & Exit).
set(en:=set_locals ls(dec_clock s))in *.
assert(Fd:FLOOKUP guest_table(strlit "calculate_delegation_cost")=Some([(strlit "addr",One)],(cost_program,Comb[One;One;One])))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 Ms) Fd L)as ->.
assert(RealPrice:reached scope dispatch cost_program en).
{ apply(Origins _ _ (strlit "calculate_delegation_cost") [Var Local name] cost_program ls rt At (conj eq_refl eq_refl));exists vs;split;[exact Args|split;[exact L|exact(throwing_bind_clock _ _ _ _ _ _ _ _ Run)]]. }
assert(Same:forall x y:state 64 _,state_frame y=state_frame x ->P x ->P y).
{ intros x y E;apply(message_setup_same x y ev rec root bs pl rows n bo arr tx log builder msg fence first);[exact(f_equal (@memory_globals _) E)|exact(f_equal (@memaddrs _ _) E)|exact(f_equal (@be _ _) E)]. }
assert(Aen:has_word en(strlit "addr")orig).
{ cbn[extra.OPT_MMAP eval]in Args;rewrite Original in Args;injection Args as <-.
unfold lookup_code in L;rewrite(proj1 Ms),Fd in L;destruct(_ && _)%bool in L;[injection L as <- <-|discriminate L];reflexivity. }
assert(PriceEntry:forall pc l sh v z,Qz81.entry_call en(strlit "ext_code_of")[Var Local(strlit "addr")]pc l sh ->
evaluate(pc,set_locals l(dec_clock en))=(Some(panSem.Return v),z) ->P z /\(placed_frame_buffer s ev ->placed_frame_buffer z ev) /\ordered_message_handles z bs msg /\allocated_through(w2n msg+176)(globals z)).
{ intros pc l sh v y Entry E;pose proof Entry as(ws & Arg & Look & _).
assert(Fc:FLOOKUP guest_table(strlit "ext_code_of")=Some([(strlit "addr",One)],(function_body guestFn_ext_code_of,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 Ms:code en=guest_table) Fc Look)as ->.
assert(R:reached anchor origin(function_body guestFn_ext_code_of)(set_locals l(dec_clock en)))by(eapply reached_child;[exact CallAt|eapply bound_run;exact Entry]).
cbn[extra.OPT_MMAP eval]in Arg;rewrite Aen in Arg;injection Arg as <-.
unfold lookup_code in Look;rewrite(proj1 Ms:code en=guest_table),Fc in Look;destruct(_ && _)%bool in Look;[injection Look as Loc _|discriminate Look].
assert(Arg0:has_word(set_locals l(dec_clock en))(strlit "addr")orig)by(subst l;reflexivity).
destruct(reached_initialized_ext_setup input ctxt s0 k sys dispatch (set_locals l(dec_clock en)) y orig v ev rec root lower bs pl rows n bo arr tx log builder msg fence first D Sys Active ltac:(eapply reached_child;[exact RealPrice|eapply bound_run;exact Entry]) U Saved Time Floor (lookup_indexes_data s (set_locals l(dec_clock en)) _ _ _ _ _ _ _ _ _ _ _ _ Ix eq_refl eq_refl eq_refl) Order Arg0 (or_introl(conj High Fit)) Fr Root ltac:(destruct Geo as[->|G];lia) (Same s (set_locals l(dec_clock en)) eq_refl Live) Handles E)as(Py & Hy & By).
split;[exact Py|split;[exact By|split;[exact Hy|]]].
destruct Py as(_ & _ & _ & _ & a & b & (h & old & fresh & warm & H & Al & Lim & Bs & Tx & Fence & Msg & First & _) & _);exists h;split;[exact H|lia]. }
assert(Inner:forall pc l sh v z,Qz81.entry_call en(strlit "ext_code_of")[Var Local(strlit "addr")]pc l sh ->evaluate(pc,set_locals l(dec_clock en))=(Some(panSem.Return v),z) ->P z)by(intros;apply(proj1(PriceEntry _ _ _ _ _ H H0))).
assert(Hz:ordered_message_handles z bs msg)by(apply(delegation_price_handles en z bs msg val Ms Call);intros pc l sh v y Entry E;exact(proj2(proj2(PriceEntry pc l sh v y Entry E)))).
pose proof(delegation_from_code en z ev rec root bs pl rows n bo arr tx log builder msg fence first val Ms Fr Root (Same s en eq_refl Live)Call Inner)as Pz.
pose proof(delegation_returns_placed_address en z ev rec root bs pl rows n bo arr tx log builder msg fence first val Ms Fr Root (Same s en eq_refl Live)Call Inner)as Placed.
destruct(initialized_priced_lookup input ctxt s0 k sys en z lower orig val bs pl rows n bo arr tx log builder msg fence first D Sys (reached_trans _ _ _ _ _ _ Active RealPrice) U Saved Time Floor (lookup_indexes_data s en _ _ _ _ _ _ _ _ _ _ _ _ Ix eq_refl eq_refl eq_refl) Order Aen High Fit Call)as(Iz & Pr).
lazymatch type of Body with evaluate(_,?st)=_=>set(mid:=st)in * end.
assert(Dl:FLOOKUP(locals mid)(strlit "dl")=Some val)by(unfold mid;cbn[set_var locals set_locals];rewrite FLOOKUP_UPDATE;reflexivity).
unfold after_price in Body;rewrite evaluate_eqn in Body;cbn[evaluate_body]in Body.
destruct(eval mid(RField 1(Var Local(strlit "dl"))))as[code_addr|]eqn:Addr in Body;[|discriminate Body].
destruct(bool_decide _)eqn:Sh in Body;[apply bool_decide_spec in Sh|discriminate Body].
lazymatch type of Body with context[evaluate(_,?st)]=>set(g:=st)in * end.
destruct(evaluate(Seq delegation_gate rest,g))as[r out]eqn:Tail in Body;injection Body as E1 E2;subst r last.
assert(G:reached anchor origin(Seq delegation_gate rest)g)by(eapply reached_child;[exact BodyAt|apply dec_run;assumption]).
rewrite evaluate_eqn in Tail;cbn[evaluate_body]in Tail;rewrite fix_clock_evaluate in Tail;destruct(evaluate(delegation_gate,g))as[[res|]u]eqn:Gate in Tail.
{ injection Tail as -> <-;left.
pose proof(gate_throw_data g u err (path_mapped _ _ _ _ M G) Gate)as Mg.
destruct(evaluate_invariants _ _ _ _ Gate)as(Dg & _ & Bg & _).
assert(Eout:state_frame t=state_frame u)by exact Exit.
assert(Data:memory_globals t=memory_globals z)by(exact(eq_trans(f_equal (@memory_globals _) Eout) Mg)).
split.
- exact(indexed_setup_same z t ev rec root bs pl rows n bo arr tx log builder msg fence first
Data (eq_trans(f_equal (@memaddrs _ _) Eout) Dg) (eq_trans(f_equal (@be _ _) Eout) Bg)
(conj Pz(conj Iz Hz))).
- intros Buf;apply(buffer_data_transfer z t ev Data).
apply(delegation_price_buffer en z ev val Ms Fr Call);intros pc l sh v y Entry E;destruct(PriceEntry pc l sh v y Entry E)as(Py & By & _);destruct(proj1 Py)as(h & fp & sp & (Hp & _) & _ & Hi & _);split;[exact(By Buf)|exists h;exact(conj Hp Hi)]. }
right.
assert(Project:forall key fee,val=panSem.RStruct[ValWord(n2w 1);ValWord key;ValWord(n2w fee)] ->has_word g(strlit "code_address")key).
{ intros key fee R;cbn[eval]in Addr;rewrite Dl,R in Addr;injection Addr as <-;apply bind_same. }
destruct(priced_gate_lookup_indexes g u ev rec root bs pl rows n bo arr tx log builder msg fence first val (path_mapped _ _ _ _ M G) Fr Root Geo (Same z g eq_refl Pz) (lookup_indexes_data z g _ _ _ _ _ _ _ _ _ _ _ _ Iz eq_refl eq_refl eq_refl) (priced_lookup_key_data z g _ _ _ Pr eq_refl eq_refl eq_refl) (priced_address_data z g ev val eq_refl Placed) Dl Project Gate)as(Iu & (flag & key & fee & Form & Ku) & Loc).
assert(Kg:has_word g(strlit "code_address")key).
{ cbn[eval]in Addr;rewrite Dl,Form in Addr;injection Addr as <-;apply bind_same. }
exists u,out,key;split;[eapply reached_child;[exact G|apply seq_right_run;exact Gate]|split].
- exact(priced_gate_setup g u ev rec root bs pl rows n bo arr tx log builder msg fence first val (path_mapped _ _ _ _ M G) Fr Root Geo (Same z g eq_refl Pz) (priced_address_data z g ev val eq_refl Placed) Dl Project Gate).
- split.
+ intros Buf;apply(priced_gate_buffer g u ev rec root bs pl rows n bo arr tx log builder msg fence first val (path_mapped _ _ _ _ M G) Fr Root Geo (Same z g eq_refl Pz) (priced_address_data z g ev val eq_refl Placed) Dl Project Gate).
apply(delegation_price_buffer en z ev val Ms Fr Call);intros pc l sh v y Entry E;destruct(PriceEntry pc l sh v y Entry E)as(Py & By & _);destruct(proj1 Py)as(h & fp & sp & (Hp & _) & _ & Hi & _);split;[exact(By Buf)|exists h;exact(conj Hp Hi)].
+ split;[exact Iu|split;[|split;[unfold has_word;now rewrite Loc|exact(conj Ku(conj Tail Exit))]]].
exact(priced_gate_handles g u ev rec root bs pl rows n bo arr tx log builder msg fence first val (path_mapped _ _ _ _ M G) Fr Root Geo (Same z g eq_refl Pz) Hz (priced_address_data z g ev val eq_refl Placed) Dl Project Gate).
Qed.
End Qz1ce6.

Module Qz1ce7.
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
Import SourceSemantics Parameters.


Import Qzdf5 Qze19 Qzd65 Qz8b8 Qz957 Qz5d5 Qzaff Qz4a Qzb00 Qzaea Qz5 Qz3.
Import Qz81 Qze1 Qze0 Qz5bf Qz17c Qz3ad Qz5c0 Qz317 Qz600 Qz5fa Qz5ff Qz382.
Import Qz3b3 Qz1 Qz3ab Qz333 Qz3ac ProtectedGlobal Qz6ac Qz628 Qz318 Qz6ad Qz876 Qz877.
Import Qz1e Qz32b Qz330 Qz88f Qz8f Qz18 Qz173 Qz7 Qz55 Qz8c Qze3 Qz4ff.
Import Qz32a Qz890 Qz8b9 Qz8d0 Qz4a6 Qz4a5 Qz4f9 Qz3b8 Qzf7 Qz159 Qz4f Qz31e.
Import Qz2db Qz2ac Qz23 Qz453 Qz8d4 Qz6aa Qz6a4 Qz6a6 Qz6a5 Qz184 Qz64a.
Import Qz44a Qz874 Qz8cb Qz8dd Qz676 Qz8de Qz450 Qzd4 Qz67 Qz8ec Qz44f Qz8eb.
Import Qz8f3 Qz8ea Qz8e6 Qz7c5 Qz8f4 Qz362 Qz883 Qze6 Qz8f5 Qz8fd Qz8fe Qz8ff.
Import Qz908 Qz8f6 Qzae4 Qzae5 Qzb01 Qzae6 Qzb02 Qzb03 Qzb1d Qzb5f Qzb9c Qzb1e.
Import Qzb5c Qzb5b Qz82c Qzb9d Qzba0 Qz31b Qzc4a Qzc53 Qzc54 Qz63 Qzc55 Qzc7f.
Import Qzc80 Qzc75 Qz1c6 Qzc49 Qzc81 Qzc87 Qzc85 Qzc88 Qz624 Qzcab Qzcac Qzc77.
Import Qzc63 Qzc60 Qzfc Qz2e9 Qz4fa Qzcad Qz1c2 Qzcb0 Qzcaf Qz1c3 Qzcb3 Qzcb8.
Import Qzcb9 Qzd1f Qzd20 Qzd21 Qzd22 Qzd23 Qzd45 Qzd43 Qzd41 Qzd46 Qzd57 Qzd58.
Import Qzcc1 Qzcc3 Qzcc2 Qz54 Qz8f2 Qzc0b Qzd59 Qzc0c Qzc08 Qzcca Qzcb7 Qzd5a.
Import Qzd4f Qzd52 Qzc09 Qz8c5 Qzd5b Qz5ad Qzc06 Qz663 Qzc07 Qz662 Qz670 Qzd5e.
Import Qzd5d Qzd5f Qz8c3 Qzd60 Qzd64 Qzd6f Qz6a8 Qzd71 Qzdda Qz455 Qz319 Qz2f2.
Import Qz197 Qzcee Qzd14 Qz8e9 Qz8d7 Qzd13 Qzddb Qzde3 Qzde4 Qzcdb Qze1a Qze1b.
Import Qzddc Qzdf7 Qze1c Qzcda Qzcbf Qzde6 Qzdef Qz679 Qzd66 Qze31 Qze32.
Import Qze3f Qz621 Qze41 Qzd0e Qzde Qzef6 Qzf0c Qz1283 Qz1284 Qzf01 Qz1285 Qzf1c.
Import Qz1286 Qzf18 Qze97 Qze99 Qz1287 Qz128a Qz1280 Qz127e Qzf19 Qz1282.
Import Qz1281 Qz1295 Qz1296 Qz1297 Qz1299 Qz12b4 Qz129a Qz12b3 Qz12b8 Qz12ba Qz12bb.
Import Qzc Qz10 Qz4bf Qz4c4 Qzd3 Qz149 Qz3d2 Qz3b9 Qz6ff Qz4ef Qz415.
Import Qz16d Qz51 Qz50 Qz68 Qz1c Qz42 Qz712 Qz1ca Qz1d2 Qz4d Qz5c.
Import Qz1cb Qz86c Qze4a Qz1d1 Qz56 Qz4ee Qz2c0 Qz1c7 Qz175 Qz3b5 Qz320 Qze4b.
Import Qze4c Qze4d Qzd81 Qzd80 Qz6f5 Qzd7b Qz14a Qz2c4 Qz49e Qz2c2 Qz3de.
Import Qze4e Qze49 Qz4e7 Qze4f Qzdbb Qzdb3 Qz4e8 Qz2b5 Qzf2 Qze91.
Import Qze43 Qze93 Qze50 Qzf52 Qzf53 Qzf21 Qzdbc Qzf55 Qze96 Qzebc Qzf62 Qzf26.
Import Qzf61 Qzf65 Qz2c5 Qzf66 Qzd78 Qzf64 Qzf63 Qzf45 Qzf69.
Import Qzf6b Qzf68 Qzf6d Qz872 Qz480 Qzf57 Qz1cc Qz2c8 Qzf6f Qzf71 Qz479.
Import Qz17a Qzf74 Qz871 Qzf70 Qz17b Qzf6e Qzf75 Qz4f5 Qzf88 Qzf89 Qz158 Qzf73.
Import Qzf8a Qzf90 Qzf8b Qze67 Qzf92 Qzf86 Qz150 Qzf93 Qzf91 Qzf94 Qzf95.
Import Qz9a6 Qz12d1 Qz12dd Qz12da Qz127b Qz12c1 Qz12e2 Qz12bc Qz12de Qz12e7.
Import Qz12e8.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qzf97.
Import Qz12e9 Qz12cd.
Import Qz105f Qz2d2.
Import Qz187b Qz1cc4 Qz1cc8.
Import Qze00 Qz1ce5 Qz1cca Qze89 Qz1ce6.
Theorem throwing_local_dispatch_two_lookups {scope:prog 64} input ctxt s0 k sys dispatch anchor origin s t err lower name rest orig ev rec root bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in reached Qz1e.entry_call start main sys ->reached main sys scope dispatch ->mapped origin ->call_origins scope dispatch anchor origin ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n bs ->storage_key_order bs tx ->
frame_record ev ->frame_record root ->(root=ev \/w2n ev+280<=w2n root) ->
let P:=fun u=>message_setup_state u ev rec root bs pl rows n bo arr tx log builder msg fence first in
let Ready:=fun u=>lookup_indexes u bs pl rows n bo arr tx log builder msg fence first in
ordered_message_handles s bs msg ->
reached anchor origin(price_and_warm name (actual_code_binding rest))s ->P s ->Ready s ->has_word s name orig ->w2n heap_limit<=w2n orig ->w2n orig+20<=dimword 64 ->
evaluate(price_and_warm name (actual_code_binding rest),s)=(Some(Exception evm_tag err),t) ->
(indexed_message_setup t ev rec root bs pl rows n bo arr tx log builder msg fence first /\
(placed_frame_buffer s ev ->placed_frame_buffer t ev)) \/
exists u last,reached anchor origin rest u /\P u /\(placed_frame_buffer s ev ->placed_frame_buffer u ev) /\Ready u /\ordered_message_handles u bs msg /\evaluate(rest,u)=(Some(Exception evm_tag err),last) /\state_frame t=state_frame last.
Proof.
intros D start main Sys Active M Origins U Saved Time Floor Order Fr Root Geo P Ready Handles Site Live Ix Original High Fit Run.
destruct(throwing_local_dispatch_price_and_warm input ctxt s0 k sys dispatch anchor origin s t err lower name (actual_code_binding rest)orig ev rec root bs pl rows n bo arr tx log builder msg fence first D Sys Active M Origins U Saved Time Floor Order Fr Root Geo Handles Site Live Ix Original High Fit Run)
as[Early|(u & last & key & Bind & Pu & Bu & Iu & Hu & Key & Mode & Body & Exit)];[left;exact Early|right].
unfold actual_code_binding in Bind,Body.
destruct(error_after_clean_bind _ _ _ _ _ _ _ _ _ _ (proj1(path_mapped _ _ _ _ M Bind)) (priced_callees_quiet _ (or_intror eq_refl)) Bind Body)as(vs & b & ls & rt & val & z & fin & Args & L & At & Call & RestAt & Tail & E).
assert(Mstart:mapped start)by(split;[exact(evaluate_decls_functions (set_structs ctxt(sourceInitialState input)) guestAst s0 D)|exact(Qz23.declaration_domain guestAst (set_structs ctxt(sourceInitialState input)) s0 D)]).
pose proof(path_mapped _ _ _ _ M Bind)as Mu.
assert(Real:reached scope dispatch b(set_locals ls(dec_clock u))).
{ apply(Origins _ _ (strlit "ext_code_of")[Var Local(strlit "code_address")] b ls rt Bind (conj eq_refl eq_refl));exists vs;split;[exact Args|split;[exact L|exact(throwing_bind_clock _ _ _ _ _ _ _ _ Body)]]. }
cbn[extra.OPT_MMAP eval]in Args;rewrite Key in Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "ext_code_of")=Some([(strlit "addr",One)],(function_body guestFn_ext_code_of,Comb[One;One])))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mu),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Call with evaluate(_,?st)=_=>set(en:=st)in * end.
destruct(reached_initialized_ext_setup input ctxt s0 k sys dispatch en z key val ev rec root lower bs pl rows n bo arr tx log builder msg fence first D Sys Active Real U Saved Time Floor (lookup_indexes_data u en _ _ _ _ _ _ _ _ _ _ _ _ Iu eq_refl eq_refl eq_refl) Order eq_refl (lookup_key_data u en _ _ _ Mode eq_refl eq_refl eq_refl) Fr Root ltac:(destruct Geo as[->|G];lia) (message_setup_same u en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ eq_refl eq_refl eq_refl Pu) Hu Call)as(Pz & Hz & Bz).
pose proof(initialized_lookup_indexes input ctxt s0 k sys en z lower key val bs pl rows n bo arr tx log builder msg fence first D Sys (reached_trans _ _ _ _ _ _ Active Real) U Saved Time Floor (lookup_indexes_data u en _ _ _ _ _ _ _ _ _ _ _ _ Iu eq_refl eq_refl eq_refl) Order eq_refl(lookup_key_data u en _ _ _ Mode eq_refl eq_refl eq_refl) Call)as Iz.
lazymatch type of Tail with evaluate(_,?st)=_=>set(v:=st)in * end.
exists v,fin;split;[exact RestAt|split;[exact(message_setup_same z v _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ eq_refl eq_refl eq_refl Pz)|split;[intros Buf;exact(Bz(Bu Buf))|split;[exact(lookup_indexes_data z v _ _ _ _ _ _ _ _ _ _ _ _ Iz eq_refl eq_refl eq_refl)|split;[exact Hz|split;[exact Tail|rewrite Exit,E;reflexivity]]]]]].
Qed.
End Qz1ce7.

Module Qz1ce8.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Qz5 Qz3 Qz81 Qz55 Qz473 Qz477 Qz478.
Open Scope N_scope.
Local Opaque evaluate.
Import Qz54 Qz31e Qz67.
Import Qz1 Qzf6e Qz42 Qz150.
Import Qzf8a Qze89.
Section exceptional.
Context {F:Type}(root:prog 64)(start:state 64 F)(P Q:state 64 F->Prop).
Variable transfer:forall x y,state_frame y=state_frame x ->P x ->P y.
Variable exit_frame:forall x y,state_frame y=state_frame x ->Q x ->Q y.
Variables (leaf:prog 64->bool)(allow:funname->bool).
Hypothesis normal:forall p,fallthrough_check leaf allow p=true ->
forall x t,reached root start p x ->P x ->evaluate(p,x)=(None,t) ->P t.
Hypothesis calls:forall site f args,allow f=true ->calls_here site f args ->returned_invocation root start P site f args.
Hypothesis leaves:forall q,leaf q=true ->forall x t err,reached root start q x ->P x ->
evaluate(q,x)=(Some(Exception evm_tag err),t) ->Q t.
Hypothesis throws:forall site f args,allow f=true ->calls_here site f args ->
forall x b ls rt err t,reached root start site x ->P x ->
Qz81.entry_call x f args b ls rt ->evaluate(b,set_locals ls(dec_clock x))=(Some(Exception evm_tag err),t) ->Q t.
Theorem fallthrough_throw_sound p:fallthrough_check leaf allow p=true ->
forall x t err,reached root start p x ->P x ->evaluate(p,x)=(Some(Exception evm_tag err),t) ->Q t.
Proof.
induction p;cbn [fallthrough_check];lazymatch goal with |-context[if leaf ?q then _ else _]=>destruct(leaf q)eqn:H;[intros _ x t err R Px E;exact(leaves q H x t err R Px E)|]end;try discriminate.
- intros Check x t err R Px E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;destruct(eval x e)as[v|]eqn:V;[|discriminate].
destruct(bool_decide _)eqn:S in E;[apply bool_decide_spec in S|discriminate].
lazymatch type of E with context[evaluate(p,?st)]=>set(en:=st)in E end.
destruct(evaluate(p,en))as[r z]eqn:B in E;injection E as -> <-.
eapply(exit_frame z);[reflexivity|];eapply(IHp Check en z err);[eapply reached_child;[exact R|eapply dec_run;eassumption]|exact(transfer x en eq_refl Px)|exact B].
- intros Check x t err R Px E;apply andb_true_iff in Check as[A B];rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(p1,x))as[[r|]z]eqn:L in E.
{ injection E as -> <-;exact(IHp1 A x z err (reached_child _ _ _ _ _ _ R (seq_left_run _ _ _)) Px L). }
apply(IHp2 B z t err);[exact(reached_child _ _ _ _ _ _ R(seq_right_run _ _ _ _ L))|apply(normal p1 A x z);[eapply reached_child;[exact R|constructor]|exact Px|exact L]|exact E].
- intros Check x t err R Px E;apply andb_true_iff in Check as[A B];rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval x e)as[[[cond]| |]|]eqn:V in E;try discriminate.
pose proof(branch_run e p1 p2 x cond V)as Path;destruct(negb _)in E,Path;[exact(IHp1 A x t err(reached_child _ _ _ _ _ _ R Path)Px E)|exact(IHp2 B x t err(reached_child _ _ _ _ _ _ R Path)Px E)].
- destruct o as[[dst handler]|];try discriminate;destruct dst,handler;try discriminate.
intros Check x t err R Px E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A in E;[|discriminate];destruct(lookup_code _ _ _)as[[b [ls rt]]|]eqn:L in E;[|discriminate].
destruct(clock x=?0)eqn:Tick in E;[discriminate|apply N.eqb_neq in Tick];rewrite fix_clock_evaluate in E.
destruct(evaluate(b,_))as[[r|]z]eqn:B in E;[destruct r|];try discriminate.
{ destruct(negb _)in E;discriminate. }
injection E as -> -> <-.
eapply(exit_frame z);[reflexivity|];lazymatch type of R with reached _ _ ?site _=>eapply(throws site _ _ Check (conj eq_refl eq_refl) x b ls rt err z R Px)end;[exists vs;auto|exact B].
- intros Check x t err R Px E;apply andb_true_iff in Check as[Allow Check].
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A in E;[|discriminate].
destruct(lookup_code _ _ _)as[[b [ls rt]]|]eqn:L in E;[|discriminate];destruct(clock x=?0)eqn:Tick in E;[discriminate|apply N.eqb_neq in Tick];rewrite fix_clock_evaluate in E.
destruct(evaluate(b,_))as[[r|]z]eqn:B in E;[destruct r|];try discriminate.
2:{ injection E as -> -> <-.
eapply(exit_frame z);[reflexivity|];lazymatch type of R with reached _ _ ?site _=>eapply(throws site _ _ Allow (conj eq_refl eq_refl) x b ls rt err z R Px)end;[exists vs;auto|exact B]. }
destruct(_ && _)%bool eqn:Sh in E;[apply andb_true_iff in Sh as[S T];apply bool_decide_spec in S,T|discriminate].
lazymatch type of E with context[evaluate(p,?st)]=>set(en:=st)in E end;destruct(evaluate(p,en))as[o u]eqn:Body in E;injection E as -> <-.
lazymatch type of L with lookup_code _ ?f _=_=>lazymatch type of A with extra.OPT_MMAP _ ?args=_=>assert(Enter:Qz81.entry_call x f args b ls rt)by(exists vs;auto)end end.
assert(At:reached root start p en)by(eapply reached_child;[exact R|eapply continuation_run;[exact Enter|exact B|exact S|exact T]]).
eapply(exit_frame u);[reflexivity|];apply(IHp Check en u err At);[apply(transfer z en eq_refl)|exact Body].
lazymatch type of R with reached _ _ ?site _=>eapply(calls site _ _ Allow (conj eq_refl eq_refl) x b ls rt _ z R Px)end;[exists vs;auto|exact B].
Qed.
End exceptional.
End Qz1ce8.

Module Qz1ce9.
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
Import SourceSemantics Parameters.


Import Qzdf5 Qze19 Qzd65 Qz8b8 Qz957 Qz5d5 Qzaff Qz4a Qzb00 Qzaea Qz5 Qz3.
Import Qz81 Qze1 Qze0 Qz5bf Qz17c Qz3ad Qz5c0 Qz317 Qz600 Qz5fa Qz5ff Qz382.
Import Qz3b3 Qz1 Qz3ab Qz333 Qz3ac ProtectedGlobal Qz6ac Qz628 Qz318 Qz6ad Qz876 Qz877.
Import Qz1e Qz32b Qz330 Qz88f Qz8f Qz18 Qz173 Qz7 Qz55 Qz8c Qze3 Qz4ff.
Import Qz32a Qz890 Qz8b9 Qz8d0 Qz4a6 Qz4a5 Qz4f9 Qz3b8 Qzf7 Qz159 Qz4f Qz31e.
Import Qz2db Qz2ac Qz23 Qz453 Qz8d4 Qz6aa Qz6a4 Qz6a6 Qz6a5 Qz184 Qz64a.
Import Qz44a Qz874 Qz8cb Qz8dd Qz676 Qz8de Qz450 Qzd4 Qz67 Qz8ec Qz44f Qz8eb.
Import Qz8f3 Qz8ea Qz8e6 Qz7c5 Qz8f4 Qz362 Qz883 Qze6 Qz8f5 Qz8fd Qz8fe Qz8ff.
Import Qz908 Qz8f6 Qzae4 Qzae5 Qzb01 Qzae6 Qzb02 Qzb03 Qzb1d Qzb5f Qzb9c Qzb1e.
Import Qzb5c Qzb5b Qz82c Qzb9d Qzba0 Qz31b Qzc4a Qzc53 Qzc54 Qz63 Qzc55 Qzc7f.
Import Qzc80 Qzc75 Qz1c6 Qzc49 Qzc81 Qzc87 Qzc85 Qzc88 Qz624 Qzcab Qzcac Qzc77.
Import Qzc63 Qzc60 Qzfc Qz2e9 Qz4fa Qzcad Qz1c2 Qzcb0 Qzcaf Qz1c3 Qzcb3 Qzcb8.
Import Qzcb9 Qzd1f Qzd20 Qzd21 Qzd22 Qzd23 Qzd45 Qzd43 Qzd41 Qzd46 Qzd57 Qzd58.
Import Qzcc1 Qzcc3 Qzcc2 Qz54 Qz8f2 Qzc0b Qzd59 Qzc0c Qzc08 Qzcca Qzcb7 Qzd5a.
Import Qzd4f Qzd52 Qzc09 Qz8c5 Qzd5b Qz5ad Qzc06 Qz663 Qzc07 Qz662 Qz670 Qzd5e.
Import Qzd5d Qzd5f Qz8c3 Qzd60 Qzd64 Qzd6f Qz6a8 Qzd71 Qzdda Qz455 Qz319 Qz2f2.
Import Qz197 Qzcee Qzd14 Qz8e9 Qz8d7 Qzd13 Qzddb Qzde3 Qzde4 Qzcdb Qze1a Qze1b.
Import Qzddc Qzdf7 Qze1c Qzcda Qzcbf Qzde6 Qzdef Qz679 Qzd66 Qze31 Qze32.
Import Qze3f Qz621 Qze41 Qzd0e Qzde Qzef6 Qzf0c Qz1283 Qz1284 Qzf01 Qz1285 Qzf1c.
Import Qz1286 Qzf18 Qze97 Qze99 Qz1287 Qz128a Qz1280 Qz127e Qzf19 Qz1282.
Import Qz1281 Qz1295 Qz1296 Qz1297 Qz1299 Qz12b4 Qz129a Qz12b3 Qz12b8 Qz12ba Qz12bb.
Import Qzc Qz10 Qz4bf Qz4c4 Qzd3 Qz149 Qz3d2 Qz3b9 Qz6ff Qz4ef Qz415.
Import Qz16d Qz51 Qz50 Qz68 Qz1c Qz42 Qz712 Qz1ca Qz1d2 Qz4d Qz5c.
Import Qz1cb Qz86c Qze4a Qz1d1 Qz56 Qz4ee Qz2c0 Qz1c7 Qz175 Qz3b5 Qz320 Qze4b.
Import Qze4c Qze4d Qzd81 Qzd80 Qz6f5 Qzd7b Qz14a Qz2c4 Qz49e Qz2c2 Qz3de.
Import Qze4e Qze49 Qz4e7 Qze4f Qzdbb Qzdb3 Qz4e8 Qz2b5 Qzf2 Qze91.
Import Qze43 Qze93 Qze50 Qzf52 Qzf53 Qzf21 Qzdbc Qzf55 Qze96 Qzebc Qzf62 Qzf26.
Import Qzf61 Qzf65 Qz2c5 Qzf66 Qzd78 Qzf64 Qzf63 Qzf45 Qzf69.
Import Qzf6b Qzf68 Qzf6d Qz872 Qz480 Qzf57 Qz1cc Qz2c8 Qzf6f Qzf71 Qz479.
Import Qz17a Qzf74 Qz871 Qzf70 Qz17b Qzf6e Qzf75 Qz4f5 Qzf88 Qzf89 Qz158 Qzf73.
Import Qzf8a Qzf90 Qzf8b Qze67 Qzf92 Qzf86 Qz150 Qzf93 Qzf91 Qzf94 Qzf95.
Import Qz9a6 Qz12d1 Qz12dd Qz12da Qz127b Qz12c1 Qz12e2 Qz12bc Qz12de Qz12e7.
Import Qz12e8.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import Qz12e9 Qz12cd.

Import Qze4c.
Import Qze4e Qze49.
Import Qz2b5 Qzf2 Qze91 Qze43 Qze93 Qze99 Qze50 Qzf01 Qzf52 Qzf53 Qzf21 Qzef6 Qzf0c Qzdbc Qzf55 Qz17c ProtectedGlobal Qzc08 Qzc06 Qze96 Qzebc.
Import Qzf62 Qzf26 Qzf61 Qzf65 Qz2c5.
Import Qzf66 Qzd78.
Import Qzf64 Qzf63 Qzf45.
Import Qzf69.
Import Qz54 Qz55.
Import Qzf6d Qz872 Qz480.
Import Qzf6b Qzf57 Qze0 Qzfc Qzf68.
Import Qzf6f Qz31e Qz479.
Import Qz17a Qzf74 Qz871 Qzf71 Qzf70 Qz17b Qz2c8 Qz8c.
Import Qzf6e Qzf75 Qz4f5 Qz1cc.
Import Qzf88 Qzf89 Qz158.

Import Qzf90 Qzf8b.
Import Qz679 Qze67 Qzf92 Qzf86 Qz150 Qz68.
Import Qzf93 Qzf91.
Import Qzf73 Qzf8a Qzf8c Qzf96.
Import Qzf97 Qz12eb Qz12e8 Qz12c1 Qz127b.
Import Qz105f Qz12fc Qz12ea.
Import Qz187b Qz1cc9.
Import Qz1ccb Qz1cd2 Qz1cca Qz1c62.
Import Qz1ce2 Qz1ce3 Qze89.
Import Qz1ce4 Qz1ce7 Qz1ce8.
Theorem indexed_setup_exception {scope:prog 64} input ctxt s0 k sys dispatch op s t err lower ev rec root bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in reached Qz1e.entry_call start main sys ->
reached main sys scope dispatch ->reached scope dispatch (operand_suffix op)s ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n bs ->storage_key_order bs tx ->
(op=244 \/op=250) ->frame_record ev ->w2n rec+104<=w2n ev ->frame_record root ->(root=ev \/w2n ev+280<=w2n root) ->
let name:=masked_operand_name op in let P:=fun u=>indexed_message_setup u ev rec root bs pl rows n bo arr tx log builder msg fence first in
P s ->placed_frame_buffer s ev ->has_word s name(ev+n2w 240)%w ->
evaluate(setup_prefix op,s)=(Some(Exception evm_tag err),t) ->
P t /\placed_frame_buffer t ev.
Proof.
intros D start main Sys Active Parent U Saved Time Floor Order Op Fr Gap Root Geo name P Ps Buf Key Run.
assert(Mstart:mapped start)by(split;[exact(evaluate_decls_functions (set_structs ctxt(sourceInitialState input)) guestAst s0 D)|exact(Qz23.declaration_domain guestAst (set_structs ctxt(sourceInitialState input)) s0 D)]).
pose proof(path_mapped _ _ _ _ (path_mapped _ _ _ _ (path_mapped _ _ _ _ Mstart Sys)Active)Parent)as M.
assert(Origins:call_origins scope dispatch(setup_prefix op)s).
{ intros q x f args b ls rt At Here Enter;eapply reached_trans;[exact Parent|exact(before_mark_call_origins started_mark (operand_suffix op)s q x f args b ls rt At Here Enter)]. }
set(J:=fun u=>P u /\placed_frame_buffer u ev).
assert(Same:forall x y:state 64 _,state_frame y=state_frame x ->J x ->J y).
{ intros x y E (Px & B);split;[apply(indexed_setup_same x y ev rec root bs pl rows n bo arr tx log builder msg fence first);[exact(f_equal (@memory_globals _) E)|exact(f_equal (@memaddrs _ _) E)|exact(f_equal (@be _ _) E)|exact Px]|exact(buffer_data_transfer x y ev(f_equal (@memory_globals _)E)B)]. }
pose proof(indexed_normal_buffer_setup_leaf op s ev rec root bs pl rows n bo arr tx log builder msg fence first)as Leaf.
pose proof(indexed_remaining_setup_invocation op s ev rec root bs pl rows n bo arr tx log builder msg fence first Op M Fr Gap Root Geo)as Call.
destruct(buffer_warm_sites op Op)as(_ & Keeps & _);destruct(remaining_setup_checks op Op)as(Checked & Tail).
assert(Data:forall (x y:state 64 _) p r, J x ->evaluate(p,x)=(r,y) ->memory_globals y=memory_globals x ->J y).
{ intros a b p r (Pa & Ba) E Eq;destruct(evaluate_invariants _ _ _ _ E)as(Dom & _ & Byte & _).
split;[exact(indexed_setup_same a b ev rec root bs pl rows n bo arr tx log builder msg fence first Eq Dom Byte Pa)|exact(buffer_data_transfer a b ev Eq Ba)]. }
refine(indexed_handler_throw input ctxt s0 k sys dispatch op s t err lower ev rec root bs pl rows n bo arr tx log builder msg fence first
D Sys Active Parent U Saved Time Floor Order Op Fr Gap Root Geo Ps Buf Key _ Run).
intros x y ex R (Px & B) Word E;destruct(proj2 Px)as(Ix & Handles).
pose proof(handler_code_binding op Op)as Hb;rewrite Hb in R,E.
assert(Room:w2n(ev+n2w 240)%w=w2n ev+240)by(rewrite frame_slot_offset;[reflexivity|pose proof(proj1(proj2 Fr))as End;change(w2n ev+280<=2965299200)in End;change(dimword 64)with 18446744073709551616;lia]).
destruct(throwing_local_dispatch_two_lookups input ctxt s0 k sys dispatch (setup_prefix op)s x y ex lower (masked_operand_name op)(after_code_lookup op)(ev+n2w 240)%w ev rec root bs pl rows n bo arr tx log builder msg fence first D Sys Active M Origins U Saved Time Floor Order Fr Root Geo Handles R (proj1 Px) Ix Word ltac:(change(w2n heap_limit)with scratchStart;pose proof(proj1 Fr);lia) ltac:(pose proof(proj1(proj2 Fr))as End;change(w2n ev+280<=2965299200)in End;change(dimword 64)with 18446744073709551616;lia) E)as[(Done & Frame)|(u & last & At & Pu & Bu & Iu & Hu & Rest & Eq)];[exact(conj Done(Frame B))|].
apply(Same last y Eq).
refine(fallthrough_throw_sound (setup_prefix op)s J J Same Same buffer_setup_leaf remaining_setup_call
(fallthrough_check_sound (setup_prefix op)s J Same buffer_setup_leaf remaining_setup_call (fun q C=>Leaf q M Fr Root Geo C) Call)
Call _ _ _ Tail u last ex At (conj (conj Pu(conj Iu Hu))(Bu B)) Rest).
- intros q Allow a b rv Reach Ja Eval.
exact(Data a b _ _ Ja Eval (setup_leaf_throw_data a b q rv (path_mapped _ _ _ _ M Reach) Allow Eval)).
- intros site f args Allow Here a body ls rt rv b Reach Ja Enter Eval.
exact(Data (set_locals ls(dec_clock a)) b _ _ (Same a (set_locals ls(dec_clock a)) eq_refl Ja) Eval
(remaining_throw_data a b f args body ls rt rv (path_mapped _ _ _ _ M Reach) Allow Enter Eval)).
Qed.
End Qz1ce9.

Module Qz1cea.
Import Base.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Parameters.
Import Qz1e Qz5 Qz18 Qz81 Qz1a9 Qz6f8 Qz8ad Qz5f7 Qz63 Qz318 Qz459 Qz454 Qz2ef Qz44a Qz3.
Open Scope N_scope.
Import Qz5d5 Qz1bb1.
Theorem cut_dispatch_arenas {F}(start s:state 64 F)lower:
mapped start ->base_addr start=n2w sourceBase ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
reached Qz1e.entry_call start frame_dispatch_call s ->lower<=clock s ->guest_arenas s.
Proof.
intros M B U Pairs Site Bound.
refine(paired_source_arena dispatch_arena_observer start s frame_dispatch_call lower dispatch_external dispatch_after_init eq_refl eq_refl _ _ _ M B U Pairs eq_refl Site Bound).
- vm_compute;reflexivity.
- destruct tag;reflexivity.
- intros tag tail;destruct tag;reflexivity.
Qed.
End Qz1cea.

Module Qz1ceb.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1e Qz5 Qz81 Qz54 Qz1b3 Qz1a9 Qz1b4 Qzf Qz1da Qzf46 Qz2e5 Qzf49 Qz3b8 Qz3b7 Qz330.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1ae0 Qz31b Qz1959 Qz5d5 Qz6f8 Qze93 Qz188a Qz1597.
Lemma dispatch_cursor_cut {F}(start s:state 64 F)lower ev rec:
code start=guest_table ->banked_prefixes start ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
reached Qz1e.entry_call start frame_dispatch_call s ->lower<=clock s ->startup_stack s ev rec ->
exists sp,FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) /\w2n sp<=w2n rec.
Proof.
intros C Banks U P At Cut (_ & Cur & _).
destruct(recover_route _ _ _ _ start s dispatch_iteration_route C At)as(iter & I & R).
destruct(reached_iteration_prefix start iter C I)as(head & pre & H & Path & On & Iter);subst iter.
assert(Route:forall ds p (x:state 64 F) q y,follows_route ds p x q y ->clock y<=clock x).
{ induction ds as[|d rest IH];intros p x q y Run;[destruct Run as[_ ->];lia|].
destruct Run as(b & u & _ & Edge & Tail);pose proof(child_clock_bound _ _ _ _ Edge);pose proof(IH _ _ _ _ Tail);lia. }
assert(Tick:lower+1<=clock pre).
{ pose proof(Route _ _ _ _ _ R)as Time;change(clock s<=clock pre-1)in Time.
destruct(frame_loop_enter pre On)as(w & _ & _ & Nz);lia. }
destruct(narrow_pair_history Qz1e.entry_call start lower (lower+1) ltac:(lia) U P)as(U1 & P1).
destruct(Banks lower U1 P1 head pre H Path On Tick)
as(child & ptr & tail & root & stack & ((_ & Prev & _) & (base & cap & top & _ & _ & Top & Bound & _) & _) & _).
pose proof(f_equal (@globals 64 F) (dispatch_route_frame _ _ R):globals s=globals pre)as G.
rewrite G,Prev in Cur;injection Cur as <-.
exists top;rewrite G;exact(conj Top Bound).
Qed.
End Qz1ceb.

Module Qz1cec.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1e Qz5 Qz81 Qz54 Qz1b3 Qz1a9 Qz1b4 Qzf Qz1da Qzf46 Qz2e5 Qzf49 Qz3b8 Qz3b7 Qz330.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qze3 Qze1 Qz3 Qz1ae0 Qzf47 Qz13ae Qz142d Qz173 Qz31f Qz327.
Local Abbreviation system_body := (function_body guestFn_process_unchecked_system_transaction).
Theorem system_frame_prefix {F}(start sys x:state 64 F):
code start=guest_table ->reached Qz1e.entry_call start system_body sys ->reached system_body sys frame_loop x ->
exists head,reached system_body sys driver head /\driver_prefix head x.
Proof.
intros C Base At;assert(All:forall p s,reached system_body sys p s ->
(p=driver_sequence ->exists head,reached system_body sys driver head /\s=initial_frames head) /\
(p=frame_loop ->exists head,reached system_body sys driver head /\driver_prefix head s)).
{ intros p s Path;induction Path as[|p s q t Here IH Edge];[split;discriminate|split;intros ->].
- pose proof(concrete_parent sequence_header start s t p driver_sequence (proj2 internal_driver_sites) C (reached_trans _ _ _ _ _ _ Base Here) Edge eq_refl)as P;rewrite sequence_parents in P;destruct P as[<-|[]].
exists s;split;[exact Here|];inversion Edge;subst;match goal with H:eval _ _=Some ?v |- _=>change(Some(ValWord(n2w 1))=Some v)in H;injection H as <-;reflexivity end.
- pose proof(concrete_parent loop_header start s t p frame_loop (proj1 internal_driver_sites) C (reached_trans _ _ _ _ _ _ Base Here) Edge eq_refl)as P;rewrite loop_parents in P;destruct P as[<-|[<-|[]]].
+ destruct(seq_child_cases _ _ _ _ _ Edge)as[(_ & ->)|(Bad & _)];[|discriminate Bad].
destruct(proj1 IH eq_refl)as(head & H & ->);exists head;split;[exact H|constructor].
+ destruct(proj2 IH eq_refl)as(head & H & Seen);exists head;split;[exact H|exact(next_driver_prefix head s t Seen Edge)]. }
exact(proj2(All _ _ At)eq_refl).
Qed.

Theorem system_iteration_prefix {F}(start sys x:state 64 F):
code start=guest_table ->reached Qz1e.entry_call start system_body sys ->reached system_body sys frame_iteration x ->
exists head pre,reached system_body sys driver head /\driver_prefix head pre /\enters_loop frame_guard pre=true /\x=dec_clock pre.
Proof.
intros C Base At;inversion At as[|p s q u Here Edge];subst.
pose proof(concrete_parent frame_iteration_header start s x p frame_iteration (proj2 iteration_parent) C (reached_trans _ _ _ _ _ _ Base Here) Edge eq_refl)as P;rewrite(proj1 iteration_parent)in P;destruct P as[<-|[]].
destruct(system_frame_prefix start sys s C Base Here)as(head & Begin & Prefix);inversion Edge;subst.
exists head,s;split;[exact Begin|split;[exact Prefix|split;[|reflexivity]]].
unfold enters_loop;match goal with G:eval s frame_guard=Some(ValWord ?w), NZ:?w<>_,Cl:clock s<>_ |- _=>rewrite G;cbn[ValWord];destruct(bool_decide(w=n2w 0))eqn:Z;[apply bool_decide_spec in Z;contradiction|destruct(clock s=?0)eqn:Time;[apply N.eqb_eq in Time;contradiction|reflexivity]]end.
Qed.

Theorem system_dispatch_prefix {F}(start sys head a:state 64 F):
code start=guest_table ->reached Qz1e.entry_call start system_body sys ->
reached system_body sys driver head ->reached driver head frame_dispatch_call a ->
exists pre,driver_prefix head pre /\enters_loop frame_guard pre=true /\state_frame a=state_frame(dec_clock pre).
Proof.
intros C Base Hd At.
destruct(recover_relative_route _ _ _ _ system_body start sys a dispatch_iteration_route
ltac:(vm_compute;reflexivity) C Base (reached_trans _ _ _ _ _ _ Hd At))as(iter & I & R).
destruct(system_iteration_prefix start sys iter C Base I)as(h & pre & Visit & Past & On & Eq).
assert(h=head)by(exact(unique_system_driver sys h head (path_code _ _ C _ _ Base) Visit Hd)).
subst h iter;exists pre;exact(conj Past(conj On(dispatch_route_frame _ _ R))).
Qed.
End Qz1cec.

Module Qz1ced.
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
Import SourceSemantics Parameters.


Import Qzdf5 Qze19 Qzd65 Qz8b8 Qz957 Qz5d5 Qzaff Qz4a Qzb00 Qzaea Qz5 Qz3.
Import Qz81 Qze1 Qze0 Qz5bf Qz17c Qz3ad Qz5c0 Qz317 Qz600 Qz5fa Qz5ff Qz382.
Import Qz3b3 Qz1 Qz3ab Qz333 Qz3ac ProtectedGlobal Qz6ac Qz628 Qz318 Qz6ad Qz876 Qz877.
Import Qz1e Qz32b Qz330 Qz88f Qz8f Qz18 Qz173 Qz7 Qz55 Qz8c Qze3 Qz4ff.
Import Qz32a Qz890 Qz8b9 Qz8d0 Qz4a6 Qz4a5 Qz4f9 Qz3b8 Qzf7 Qz159 Qz4f Qz31e.
Import Qz2db Qz2ac Qz23 Qz453 Qz8d4 Qz6aa Qz6a4 Qz6a6 Qz6a5 Qz184 Qz64a.
Import Qz44a Qz874 Qz8cb Qz8dd Qz676 Qz8de Qz450 Qzd4 Qz67 Qz8ec Qz44f Qz8eb.
Import Qz8f3 Qz8ea Qz8e6 Qz7c5 Qz8f4 Qz362 Qz883 Qze6 Qz8f5 Qz8fd Qz8fe Qz8ff.
Import Qz908 Qz8f6 Qzae4 Qzae5 Qzb01 Qzae6 Qzb02 Qzb03 Qzb1d Qzb5f Qzb9c Qzb1e.
Import Qzb5c Qzb5b Qz82c Qzb9d Qzba0 Qz31b Qzc4a Qzc53 Qzc54 Qz63 Qzc55 Qzc7f.
Import Qzc80 Qzc75 Qz1c6 Qzc49 Qzc81 Qzc87 Qzc85 Qzc88 Qz624 Qzcab Qzcac Qzc77.
Import Qzc63 Qzc60 Qzfc Qz2e9 Qz4fa Qzcad Qz1c2 Qzcb0 Qzcaf Qz1c3 Qzcb3 Qzcb8.
Import Qzcb9 Qzd1f Qzd20 Qzd21 Qzd22 Qzd23 Qzd45 Qzd43 Qzd41 Qzd46 Qzd57 Qzd58.
Import Qzcc1 Qzcc3 Qzcc2 Qz54 Qz8f2 Qzc0b Qzd59 Qzc0c Qzc08 Qzcca Qzcb7 Qzd5a.
Import Qzd4f Qzd52 Qzc09 Qz8c5 Qzd5b Qz5ad Qzc06 Qz663 Qzc07 Qz662 Qz670 Qzd5e.
Import Qzd5d Qzd5f Qz8c3 Qzd60 Qzd64 Qzd6f Qz6a8 Qzd71 Qzdda Qz455 Qz319 Qz2f2.
Import Qz197 Qzcee Qzd14 Qz8e9 Qz8d7 Qzd13 Qzddb Qzde3 Qzde4 Qzcdb Qze1a Qze1b.
Import Qzddc Qzdf7 Qze1c Qzcda Qzcbf Qzde6 Qzdef Qz679 Qzd66 Qze31 Qze32.
Import Qze3f Qz621 Qze41 Qzd0e Qzde Qzef6 Qzf0c Qz1283 Qz1284 Qzf01 Qz1285 Qzf1c.
Import Qz1286 Qzf18 Qze97 Qze99 Qz1287 Qz128a Qz1280 Qz127e Qzf19 Qz1282.
Import Qz1281 Qz1295 Qz1296 Qz1297 Qz1299 Qz12b4 Qz129a Qz12b3 Qz12b8 Qz12ba Qz12bb.
Import Qzc Qz10 Qz4bf Qz4c4 Qzd3 Qz149 Qz3d2 Qz3b9 Qz6ff Qz4ef Qz415.
Import Qz16d Qz51 Qz50 Qz68 Qz1c Qz42 Qz712 Qz1ca Qz1d2 Qz4d Qz5c.
Import Qz1cb Qz86c Qze4a Qz1d1 Qz56 Qz4ee Qz2c0 Qz1c7 Qz175 Qz3b5 Qz320 Qze4b.
Import Qze4c Qze4d Qzd81 Qzd80 Qz6f5 Qzd7b Qz14a Qz2c4 Qz49e Qz2c2 Qz3de.
Import Qze4e Qze49 Qz4e7 Qze4f Qzdbb Qzdb3 Qz4e8 Qz2b5 Qzf2 Qze91.
Import Qze43 Qze93 Qze50 Qzf52 Qzf53 Qzf21 Qzdbc Qzf55 Qze96 Qzebc Qzf62 Qzf26.
Import Qzf61 Qzf65 Qz2c5 Qzf66 Qzd78 Qzf64 Qzf63 Qzf45 Qzf69.
Import Qzf6b Qzf68 Qzf6d Qz872 Qz480 Qzf57 Qz1cc Qz2c8 Qzf6f Qzf71 Qz479.
Import Qz17a Qzf74 Qz871 Qzf70 Qz17b Qzf6e Qzf75 Qz4f5 Qzf88 Qzf89 Qz158 Qzf73.
Import Qzf8a Qzf90 Qzf8b Qze67 Qzf92 Qzf86 Qz150 Qzf93 Qzf91 Qzf94 Qzf95.
Import Qz9a6 Qz12d1 Qz12dd Qz12da Qz127b Qz12c1 Qz12e2 Qz12bc Qz12de Qz12e7.
Import Qz12e8.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import Qz12e9 Qz12cd.

Import Qze4c.
Import Qze4e Qze49.
Import Qz2b5 Qzf2 Qze91 Qze43 Qze99 Qze50 Qzf01 Qzf52 Qzf53 Qzf21 Qzef6 Qzdbc Qzf55 Qz17c ProtectedGlobal Qzc08 Qzc06 Qze96 Qzebc.
Import Qzf62 Qzf26 Qzf61 Qzf65 Qz2c5.
Import Qzf66 Qzd78.
Import Qzf64 Qzf63.
Import Qzf69.
Import Qz54 Qz55.
Import Qzf6d Qz872.
Import Qzf6b Qze0 Qzf68.
Import Qzf6f Qz31e Qz479.
Import Qz17a Qzf74 Qz871 Qzf71 Qzf70 Qz17b Qz2c8 Qz8c.
Import Qzf6e Qzf75 Qz4f5 Qz1cc.
Import Qzf88 Qzf89 Qz158.

Import Qzf90 Qzf8b.
Import Qz679 Qze67 Qzf92 Qzf86 Qz150 Qz68.
Import Qzf93 Qzf91.
Import Qzf8a Qzf8c Qzf96.
Import Qz12eb Qz127b.
Import Qz105f Qz12fc Qz12ea.

Import Qz1c65 Qz12fd.
Import Qz12fe.
Import Qz187b.
Import Qz1da Qz10 Qzc Qz2c Qz1b0 Qze93 Qz1310 Qz165f Qz1a9 Qz1b3 Qz12c1.
Import Qzf44 Qzf Qz1b4 Qz1c66 Qzf46 Qz130e Qzf3d Qzf45.
Import Qz1cd5.
Import Qz1c17 Qz1cd6 Qz1305 Qze1 Qze3 Qz186f.
Import Qz1cd7 Qz1cda Qz702 Qzf73 Qz480 Qzfc.
Import Qz1cdb Qz1cdc Qz1cd3 Qzf57 Qz1300.
Import Qz1cdd Qz1ce1.
Import Qz1ce4 Qzf97 Qz12e8 Qz1cca.
Import Qz1ce9.
Import Qz1345 Qz1cea Qz450 Qzf0c Qz63 Qz3be.
Import Qz1959 Qz1ceb.
Lemma indexed_throwing_suffix input ctxt s0 k sys head (op:word 8) lower ev rec tail root en last exn bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in reached Qz1e.entry_call start main sys ->reached main sys driver head ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->
w2n sponge_frontier<=w2n bs ->storage_key_order bs tx ->
(w2n op=244 \/w2n op=250) ->
separated_records ev rec tail ->frame_record root ->(root=ev \/w2n ev+280<=w2n root) ->
reached driver head (operand_suffix(w2n op)) en ->
has_word en (masked_operand_name(w2n op))(ev+n2w 240)%w ->
message_setup_state en ev rec root bs pl rows n bo arr tx log builder msg fence first ->
placed_frame_buffer en ev ->lookup_handles en bs pl rows n bo arr tx log builder msg fence first ->
evaluate(operand_suffix(w2n op),en)=(Some(Exception(strlit "EvmErr")exn),last) ->
indexed_stack_state last ev rec bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros D start main Sys Hd U P Cut Floor Order Call Geo Fr Place Site Key Ready Buf Ix Body.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qz23.declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M (reached_trans _ _ _ _ _ _ Sys (reached_trans _ _ _ _ _ _ Hd Site)))as Me.
destruct(throwing_checked_call (w2n op) en last exn Call Me Body)
as[Early|(pre & g & mid & Prefix & Data & Reach & Quiet & Throw & End)].
- destruct(indexed_setup_exception input ctxt s0 k sys head (w2n op) en last exn lower ev rec root bs pl rows n bo arr tx log builder msg fence first
D Sys Hd Site U P Cut Floor Order Call (proj1 Geo)(proj1(proj2 Geo)) Fr Place (conj Ready Ix) Buf Key Early)
as(((_ & _ & S & _) & I) & _);exact(conj S I).
- destruct(indexed_handler_setup input ctxt s0 k sys head (w2n op) en pre lower ev rec root bs pl rows n bo arr tx log builder msg fence first
D Sys Hd Site U P Cut Floor Order Call (proj1 Geo)(proj1(proj2 Geo)) Fr Place (conj Ready Ix) Buf Key Prefix)
as((Pre & Ipre) & Bpre).
assert(Dom:memaddrs g=memaddrs pre)by(rewrite(reached_domain _ _ _ _ Reach),(proj1(evaluate_invariants _ _ _ _ Prefix));reflexivity).
assert(Byte:be g=be pre)by(rewrite(reached_byte_order _ _ _ _ Reach),(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Prefix))));reflexivity).
pose proof(message_setup_same pre g ev rec root bs pl rows n bo arr tx log builder msg fence first (eq_sym Data) Dom Byte Pre)as(_ & _ & Stack & _).
pose proof(lookup_handles_data pre g bs pl rows n bo arr tx log builder msg fence first Ipre (eq_sym Data) Dom Byte)as Ig.
exact(indexed_stack_transfer mid last ev rec bs pl rows n bo arr tx log builder msg fence first End
(indexed_throwing_generic g mid ev rec exn bs pl rows n bo arr tx log builder msg fence first
(path_mapped _ _ _ _ Me Reach) (proj1 Geo)(conj Stack Ig)Throw)).
Qed.
Theorem indexed_throwing_handler input ctxt s0 k sys head (op:word 8) lower ev rec tail root en last exn bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in reached Qz1e.entry_call start main sys ->reached main sys driver head ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->
w2n sponge_frontier<=w2n bs ->storage_key_order bs tx ->
(w2n op=244 \/w2n op=250) ->
separated_records ev rec tail ->frame_record root ->(root=ev \/w2n ev+280<=w2n root) ->
reached driver head (function_body(opcode_decl(w2n op))) en ->
message_setup_state en ev rec root bs pl rows n bo arr tx log builder msg fence first ->
placed_frame_buffer en ev ->lookup_handles en bs pl rows n bo arr tx log builder msg fence first ->
evaluate(function_body(opcode_decl(w2n op)),en)=(Some(Exception(strlit "EvmErr")exn),last) ->
indexed_stack_state last ev rec bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros D start main Sys Hd U P Cut Floor Order Call Geo Fr Place Site Ready Buf Ix Body.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qz23.declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M (reached_trans _ _ _ _ _ _ Sys (reached_trans _ _ _ _ _ _ Hd Site)))as Me.
pose proof Ready as(Ars & Ar & Stack & Links & ac & sk & G).
destruct(throwing_lookup_root_live (w2n op) en last ev rec tail root exn bs pl rows n bo arr tx log builder msg fence first ac sk
ltac:(tauto) Me Ars Ar Geo Fr Place Stack (conj Buf Ix) Links G Body)
as[(S & I)|(u & z & Reach & Eval & End & Key & (Bu & Iu) & Au & Cu & Su & Lu & Gu)].
- exact(conj S I).
- apply(indexed_stack_transfer z last ev rec bs pl rows n bo arr tx log builder msg fence first End).
exact(indexed_throwing_suffix input ctxt s0 k sys head op lower ev rec tail root u z exn bs pl rows n bo arr tx log builder msg fence first
D Sys Hd U P Cut Floor Order Call Geo Fr Place (reached_trans _ _ _ _ _ _ Site Reach) Key
(conj Au(conj Cu(conj Su(conj Lu(ex_intro _ ac(ex_intro _ sk Gu)))))) Bu Iu Eval).
Qed.
End Qz1ced.

Module Qz1cee.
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
Import SourceSemantics Parameters.


Import Qzdf5 Qze19 Qzd65 Qz8b8 Qz957 Qz5d5 Qzaff Qz4a Qzb00 Qzaea Qz5 Qz3.
Import Qz81 Qze1 Qze0 Qz5bf Qz17c Qz3ad Qz5c0 Qz317 Qz600 Qz5fa Qz5ff Qz382.
Import Qz3b3 Qz1 Qz3ab Qz333 Qz3ac ProtectedGlobal Qz6ac Qz628 Qz318 Qz6ad Qz876 Qz877.
Import Qz1e Qz32b Qz330 Qz88f Qz8f Qz18 Qz173 Qz7 Qz55 Qz8c Qze3 Qz4ff.
Import Qz32a Qz890 Qz8b9 Qz8d0 Qz4a6 Qz4a5 Qz4f9 Qz3b8 Qzf7 Qz159 Qz4f Qz31e.
Import Qz2db Qz2ac Qz23 Qz453 Qz8d4 Qz6aa Qz6a4 Qz6a6 Qz6a5 Qz184 Qz64a.
Import Qz44a Qz874 Qz8cb Qz8dd Qz676 Qz8de Qz450 Qzd4 Qz67 Qz8ec Qz44f Qz8eb.
Import Qz8f3 Qz8ea Qz8e6 Qz7c5 Qz8f4 Qz362 Qz883 Qze6 Qz8f5 Qz8fd Qz8fe Qz8ff.
Import Qz908 Qz8f6 Qzae4 Qzae5 Qzb01 Qzae6 Qzb02 Qzb03 Qzb1d Qzb5f Qzb9c Qzb1e.
Import Qzb5c Qzb5b Qz82c Qzb9d Qzba0 Qz31b Qzc4a Qzc53 Qzc54 Qz63 Qzc55 Qzc7f.
Import Qzc80 Qzc75 Qz1c6 Qzc49 Qzc81 Qzc87 Qzc85 Qzc88 Qz624 Qzcab Qzcac Qzc77.
Import Qzc63 Qzc60 Qzfc Qz2e9 Qz4fa Qzcad Qz1c2 Qzcb0 Qzcaf Qz1c3 Qzcb3 Qzcb8.
Import Qzcb9 Qzd1f Qzd20 Qzd21 Qzd22 Qzd23 Qzd45 Qzd43 Qzd41 Qzd46 Qzd57 Qzd58.
Import Qzcc1 Qzcc3 Qzcc2 Qz54 Qz8f2 Qzc0b Qzd59 Qzc0c Qzc08 Qzcca Qzcb7 Qzd5a.
Import Qzd4f Qzd52 Qzc09 Qz8c5 Qzd5b Qz5ad Qzc06 Qz663 Qzc07 Qz662 Qz670 Qzd5e.
Import Qzd5d Qzd5f Qz8c3 Qzd60 Qzd64 Qzd6f Qz6a8 Qzd71 Qzdda Qz455 Qz319 Qz2f2.
Import Qz197 Qzcee Qzd14 Qz8e9 Qz8d7 Qzd13 Qzddb Qzde3 Qzde4 Qzcdb Qze1a Qze1b.
Import Qzddc Qzdf7 Qze1c Qzcda Qzcbf Qzde6 Qzdef Qz679 Qzd66 Qze31 Qze32.
Import Qze3f Qz621 Qze41 Qzd0e Qzde Qzef6 Qzf0c Qz1283 Qz1284 Qzf01 Qz1285 Qzf1c.
Import Qz1286 Qzf18 Qze97 Qze99 Qz1287 Qz128a Qz1280 Qz127e Qzf19 Qz1282.
Import Qz1281 Qz1295 Qz1296 Qz1297 Qz1299 Qz12b4 Qz129a Qz12b3 Qz12b8 Qz12ba Qz12bb.
Import Qzc Qz10 Qz4bf Qz4c4 Qzd3 Qz149 Qz3d2 Qz3b9 Qz6ff Qz4ef Qz415.
Import Qz16d Qz51 Qz50 Qz68 Qz1c Qz42 Qz712 Qz1ca Qz1d2 Qz4d Qz5c.
Import Qz1cb Qz86c Qze4a Qz1d1 Qz56 Qz4ee Qz2c0 Qz1c7 Qz175 Qz3b5 Qz320 Qze4b.
Import Qze4c Qze4d Qzd81 Qzd80 Qz6f5 Qzd7b Qz14a Qz2c4 Qz49e Qz2c2 Qz3de.
Import Qze4e Qze49 Qz4e7 Qze4f Qzdbb Qzdb3 Qz4e8 Qz2b5 Qzf2 Qze91.
Import Qze43 Qze93 Qze50 Qzf52 Qzf53 Qzf21 Qzdbc Qzf55 Qze96 Qzebc Qzf62 Qzf26.
Import Qzf61 Qzf65 Qz2c5 Qzf66 Qzd78 Qzf64 Qzf63 Qzf45 Qzf69.
Import Qzf6b Qzf68 Qzf6d Qz872 Qz480 Qzf57 Qz1cc Qz2c8 Qzf6f Qzf71 Qz479.
Import Qz17a Qzf74 Qz871 Qzf70 Qz17b Qzf6e Qzf75 Qz4f5 Qzf88 Qzf89 Qz158 Qzf73.
Import Qzf8a Qzf90 Qzf8b Qze67 Qzf92 Qzf86 Qz150 Qzf93 Qzf91 Qzf94 Qzf95.
Import Qz9a6 Qz12d1 Qz12dd Qz12da Qz127b Qz12c1 Qz12e2 Qz12bc Qz12de Qz12e7.
Import Qz12e8.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import Qz12e9 Qz12cd.

Import Qze4c.
Import Qze4e Qze49.
Import Qz2b5 Qzf2 Qze91 Qze43 Qze99 Qze50 Qzf01 Qzf52 Qzf53 Qzf21 Qzef6 Qzdbc Qzf55 Qz17c ProtectedGlobal Qzc08 Qzc06 Qze96 Qzebc.
Import Qzf62 Qzf26 Qzf61 Qzf65 Qz2c5.
Import Qzf66 Qzd78.
Import Qzf64 Qzf63.
Import Qzf69.
Import Qz54 Qz55.
Import Qzf6d Qz872.
Import Qzf6b Qze0 Qzf68.
Import Qzf6f Qz31e Qz479.
Import Qz17a Qzf74 Qz871 Qzf71 Qzf70 Qz17b Qz2c8 Qz8c.
Import Qzf6e Qzf75 Qz4f5 Qz1cc.
Import Qzf88 Qzf89 Qz158.

Import Qzf90 Qzf8b.
Import Qz679 Qze67 Qzf92 Qzf86 Qz150 Qz68.
Import Qzf93 Qzf91.
Import Qzf8a Qzf8c Qzf96.
Import Qz12eb Qz127b.
Import Qz105f Qz12fc Qz12ea.

Import Qz1c65 Qz12fd.
Import Qz12fe.
Import Qz187b.
Import Qz1da Qz10 Qzc Qz2c Qz1b0 Qze93 Qz1310 Qz165f Qz1a9 Qz1b3 Qz12c1.
Import Qzf44 Qzf Qz1b4 Qz1c66 Qzf46 Qz130e Qzf3d Qzf45.
Import Qz1cd5.
Import Qz1c17 Qz1cd6 Qz1305 Qze1 Qze3 Qz186f.
Import Qz1cd7 Qz1cda Qz702 Qzf73 Qz480 Qzfc.
Import Qz1cdb Qz1cdc Qz1cd3 Qzf57 Qz1300.
Import Qz1cdd Qz1ce1.
Import Qz1ce4 Qzf97 Qz12e8 Qz1cca.
Import Qz1ce9.
Import Qz1345 Qz1cea Qz450 Qzf0c Qz63 Qz3be.
Import Qz1959 Qz1ceb.
Import Qz1cec Qz133c Qz12d5.
Import Qz133d.
Import Qz1ced Qz8b1.
Theorem quiet_dispatch_step input ctxt s0 k sys head a b (op:word 8) lower bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
banked_prefixes start ->let main:=function_body guestFn_process_unchecked_system_transaction in reached Qz1e.entry_call start main sys ->reached main sys driver head ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->
w2n sponge_frontier<=w2n bs ->storage_key_order bs tx ->
reached driver head frame_dispatch_call a ->eval a frame_opcode_fetch=Some(ValWord(w2w op)) ->
evaluate(frame_dispatch_call,a)=(None,b) ->lower<=clock b ->(w2n op=244 \/w2n op=250) ->
lookup_handles a bs pl rows n bo arr tx log builder msg fence first ->
warm_buffer_live bs pl rows n bo arr tx log builder msg fence first a ->
indexed_driver_live b bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros D start Banks main Sys Hd U P Cut Floor Order At Fetch Step Bound Call Ix
((ev & rec & acc & store & Fr & Lo & Gap & Stack & Memory) & v & r & _ & _ & (V & _) & Buf).
pose proof(proj1 Stack)as Ev;unfold active_child in V,Ev;rewrite Ev in V;injection V as <-.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qz23.declaration_domain guestAst _ s0 D)]).
pose proof(reached_trans _ _ _ _ _ _ Sys (reached_trans _ _ _ _ _ _ Hd At))as Site.
pose proof(path_mapped _ _ _ _ M Site)as Ma.
pose proof(N.le_trans _ _ _ Bound (evaluate_clock _ _ _ _ Step))as Time.
pose proof(cut_dispatch_arenas start a lower M (Qz450.declaration_base _ _ _ D) U P Site Time)as Arena.
destruct(dispatch_cursor_cut start a lower ev rec (proj1 M) Banks U P Site Time Stack)as(top & Top & Below).
assert(Ready:message_setup_state a ev rec ev bs pl rows n bo arr tx log builder msg fence first).
{ split;[exact Arena|split].
- destruct Arena as(hp & fp & sp & (_ & Fp & Sp) & _ & _ & _ & Ord & _).
rewrite Sp in Top;injection Top as <-;exists fp,sp;auto.
- split;[exact Stack|split;[exact(proj2(proj2 Memory))|exists acc,store;exact Memory]]. }
assert(Sep:separated_records ev rec [])by(split;[exact Fr|split;[exact Gap|intros f I;inversion I]]).
destruct(indexed_quiet_dispatch_live input ctxt s0 k sys head (w2n op) a b lower ev rec [] ev bs pl rows n bo arr tx log builder msg fence first D Sys Hd At U P Cut Floor Order Call Sep Fr (or_introl eq_refl) Fetch Ix Ready Buf Step)as[Done|[exn [z Fail]]];[exact Done|].
pose proof(reached_dispatch_entry frame_dispatch_call a a b (n2w(w2n op)) (proj1 Ma) (reached_root _ _) Fetch Step)as Ds.
destruct(call_handler_exception frame_dispatch_call a (dispatch_entry a(n2w(w2n op))) z (w2n op) exn Call
(proj1 Ma) eq_refl Ds Fail)as(en & last & Hen & Entry & Body & End).
pose proof(f_equal (@memory_globals _) Entry:memory_globals en=memory_globals a)as Data.
pose proof(indexed_throwing_handler input ctxt s0 k sys head op lower ev rec [] ev en last exn bs pl rows n bo arr tx log builder msg fence first
D Sys Hd U P Cut Floor Order Call Sep Fr (or_introl eq_refl) (reached_trans _ _ _ _ _ _ At Hen)
(message_setup_same a en ev rec ev bs pl rows n bo arr tx log builder msg fence first Data
(f_equal (@memaddrs _ _) Entry)(f_equal (@be _ _) Entry) Ready)
(buffer_data_transfer a en ev Data Buf)
(indexed_handles_frame a en bs pl rows n bo arr tx log builder msg fence first Entry Ix)
Body)as Thrown.
destruct(source_work_total statement_steps frame_dispatch_call a)as(j & W).
destruct(frame_call_execution a b (n2w(w2n op)) j (proj1 Ma) Fetch Step W)
as(z' & cost & Price & [(val & Run' & _)|(err & h & Run' & Catch & _)]).
- rewrite Fail in Run';discriminate Run'.
- rewrite Fail in Run';injection Run' as <- <-.
refine(indexed_dispatch_catch a z b exn bs pl rows n bo arr tx log builder msg fence first
(mapped_preserved _ (dispatch_entry a(n2w(w2n op))) _ _ Fail Ma) _ Catch).
destruct(indexed_stack_transfer last z ev rec bs pl rows n bo arr tx log builder msg fence first
End Thrown)as(Sz & Iz).
split;[exact Iz|exists ev,rec;auto].
Qed.
End Qz1cee.

Module Qz1cef.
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
Import Qz173 Qz1 Qz81 Qz3 Qz5 Qz40 Qz18 Qz54 Qz476 Qz47f Qze75 Qza1 Qz2c Qz1a9 Qz1b3 Qz480 Qz470 Qze3 Qz899 Qz1b0.
Local Opaque evaluate guest_table.
Import Qz1310 Qz1305 Qz130b Qze92 Qz2ee Qze93.

(* The frame to recover is the one live at the throw. It need not be
   identified with the frame that fetched the opcode. *)
Import Qz133c Qzf26 Qzf27.
Lemma warm_dispatch_catch {F}(s z t:state 64 F) exn bs pl rows n bo arr tx log builder msg fence first:
mapped z ->active_warm_driver bs pl rows n bo arr tx log builder msg fence first z ->
evaluate(frame_error_call,set_var(strlit "err")exn(set_locals(locals s)z))=(None,t) ->
active_warm_driver bs pl rows n bo arr tx log builder msg fence first t.
Proof.
intros M (ev & rec & a & b & Fr & Low & Gap & L) Catch.
set(caught:=set_var(strlit "err")exn(set_locals(locals s)z))in *.
destruct(caught_handler_body caught t exn (proj1 M) eq_refl Catch)
as(err & ls & u & v & _ & Arg & Body & End).
set(entry:=set_locals ls(dec_clock caught))in *.
destruct(linked_frame_transfer z entry ev rec bs pl rows n bo arr tx log builder msg fence first a b eq_refl L)as((Ev & Cur & Empty & Placed) & G).
pose proof(exception_stack_placement entry u ev rec err v M Empty Ev Fr Cur Gap Placed Arg Body)as St.
pose proof(exception_linked_memory entry u ev rec err v bs pl rows n bo arr tx log builder msg fence first a b M G Empty Ev Fr Cur Low Gap Arg Body)as Mem.
apply(active_warm_frame bs pl rows n bo arr tx log builder msg fence first u t End).
exists ev,rec,a,b;exact(conj Fr(conj Low(conj Gap(conj St Mem)))).
Qed.
End Qz1cef.

Module Qz1cf0.
Import Base.
Import string.
Import words.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1cb Qz178 Qzf9 Qz177 Qz176 Qzfc Qz3 Qze0 Qzc Qz10 Qz11 Qz18 Qzc7 Qz80 Qzcf Qz106.
Open Scope N_scope.
Import finite_map.
Import Qz5 Qz1cc Qz81 Qzf7 Qz1c7.
Local Opaque evaluate source_work guest_table function_body.
Import asm.
Import Qz1cd Qzd7f Qz67 Qz54 Qz3b5 Qz1.
Import Qz1b4b Qzf6a Qzdb Qze5e Qze9.
Import Qzf57.
Import Qz2e9 Qz872 Qz55.
Import Qz2ac Qzde Qz1305 Qze6a Qze68 Qze6b Qz477 Qze3.

Import Qzf26.
Import Qz12d2 Qz12d4 Qz12c1.
Theorem buffered_checked_call {F} op(p:prog 64)(s t:state 64 F)ret:
(op=244 \/op=250) ->fst(started_parts p)=fst(started_parts(operand_suffix op)) ->
prefix_target started_mark [] p=Some(DecCall(strlit "started")One(strlit "generic_call")(fst(started_parts p))after_started) ->
mapped s ->evaluate(p,s)=(Some(panSem.Return ret),t) ->
exists pre en mid flag,evaluate(started_prefix p,s)=(None,pre) /\memory_globals pre=memory_globals en /\
reached p s(function_body guestFn_generic_call)en /\evaluate(function_body guestFn_generic_call,en)=(Some(panSem.Return flag),mid) /\
quiet_generic_arguments en /\(flag=ValWord(n2w 1) ->state_frame t=state_frame mid) /\
(forall ev rec,frame_record ev ->buffered_stack mid ev rec ->buffered_stack t ev rec).
Proof.
intros Kind Actual Cut M Run.
destruct(checked_prefix_path _ _ _ _ Cut _ _ _ _ _ (reached_root p s) Run)as(site & last & Path & Site & _ & Bind).
destruct(caller_path_exit_frame _ _ _ _ _ Path _ _ Bind)as(z & Back & Exit);rewrite Run in Back;injection Back as <-.
destruct(returning_binding _ _ _ _ _ _ _ _ _ _ Site Bind)as(vs & b & ls & rt & flag & mid & fin & Args & Look & R & Body & Reach & Tail).
assert(Q:quiet_generic_arguments(set_locals ls(dec_clock site))).
{ assert(Installed:lookup_code guest_table(strlit "generic_call")vs=Some(b,(ls,rt)))by(now rewrite <-(proj1 M),<-(reached_code _ _ _ _ Site)).
rewrite Actual in Args;pose proof(handler_generic_arguments op site vs b ls rt Kind Args Installed)as T;destruct T as(tr & addr & a & c & d & e & size & Tr & Ca & V & _ & Z);exists tr,addr,a,c,d,e;auto 6. }
pose proof Look as Fn;rewrite(reached_code _ _ _ _ Site),(proj1 M)in Fn;apply generic_body_lookup in Fn;subst b.
destruct(before_mark_state _ _ _ _ _ Path)as(pre & Exec & Data).
exists pre,(set_locals ls(dec_clock site)),mid,flag;split;[exact Exec|split;[exact Data|split;[exact R|split;[exact Body|split;[exact Q|]]]]].
assert(End:state_frame t=state_frame fin).
{ destruct(returned_bind_state _ _ _ _ _ _ _ _ Bind)as(vs' & b' & ls' & rt' & val & z & u & A & L & B & T & E).
rewrite Args in A;injection A as <-;rewrite Look in L;injection L as <- <- <-;rewrite Body in B;injection B as <- <-;rewrite Tail in T;injection T as <-;rewrite Exit,E;reflexivity. }
split.
2:{ intros ev rec Fr Im.
set(post:=set_var(strlit "started")flag(set_locals(locals site)mid))in *.
pose proof(path_mapped _ _ _ _ M Reach)as Mp.
apply(buffered_frame_transfer fin t ev rec End).
exact(buffered_phrase after_started post fin ev rec 1 _ started_tail_checked Mp Fr (buffered_frame_transfer mid post ev rec eq_refl Im) Tail Logic.I). }
intros ->;assert(Same:fin=empty_locals(set_var(strlit "started")(ValWord(n2w 1))(set_locals(locals site)mid))).
{ apply(started_skip _ _ ret);[unfold has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity|exact Tail]. }
rewrite End,Same;reflexivity.
Qed.
End Qz1cf0.

Module Qz1cf1.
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
Import Qzc Qz10 Qz3 Qz5 Qz4bf Qz4c4 Qz8c Qz7.
Open Scope N_scope.
Import Qz1 Qz18 Qzd4 Qzd3 Qz149 Qzde Qz3b9 Qz6ff Qz4ef.
Import Qz415 Qz16d Qz51 Qz50 Qz68 Qz1c Qz42.
Import Qz712 Qz1ca Qz1d2 Qz4d Qz8f Qz81 Qz5c Qz1cb.
Import Qz86c Qze4a Qz1d1 Qze0 Qzfc Qz2e9 Qz55 Qz56 Qz4ee Qz2c0 Qz3d2 Qzf7 Qz1c7 Qz67 Qz175 Qz3b5 Qz320 Qze4b Qz173.
Import Qze4c.
Import alignment.
Import Qze4d Qzd81 Qzd80 Qze1 Qz2ac Qze3 Qz63 Qz6f5 Qzd7b Qz14a Qz23 Qz4a Qz2c4 Qz49e Qz2c2 Qze4a Qz1e Qz3de Qz81.
Import SourceSemantics Parameters.
Import Qze4e Qze49.
Import Qz4e7 Qze4f Qzdbb Qzdb3 Qz159 Qz4e8.
Import Qz2b5 Qzf2 Qze91 Qze43 Qze99 Qze50 Qzf01 Qzf53 Qzf21 Qzef6 Qzf0c Qzdbc Qzf55 Qz17c ProtectedGlobal Qzc08 Qzc06 Qze96 Qzebc.
Import Qzf62 Qzf61 Qzf65 Qz2c5.
Import Qzf66 Qzd78.
Import Qzf64 Qzf63 Qzf45.
Import Qzf69.
Import Qz54 Qz55.
Import Qzf6d Qz872 Qz480.
Import Qzf6b Qzf57 Qz1cc Qze0 Qzfc Qzf68.
Import Qzf73 Qzf6f.
Import Qz127b.
Import Qz12fe Qz1c6a.
Import Qz1300.
Import Qz1b4b Qz1b48 Qz1305.
Import Qz1cb6 Qz1310 Qz1cd3 Qz5d5 Qz44f Qzdf7 Qzf52 Qze93.
Import Qzf26 Qz133c.
Import Qz1cf0 Qz1b4a Qz12d4 Qz12d2 Qz12d5 Qz12c1.
Definition quiet_launch_buffer {F}(start:state 64 F) bs pl rows n bo arr tx log builder rootmsg fence first :=
forall f caller s t ev rec tail a b, reached Qz1e.entry_call start (function_body f) caller ->
(f=guestFn_op_staticcall \/ f=guestFn_op_delegatecall) ->
reached (function_body f) caller begin_generic s ->
FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->guest_arenas s ->child_arena s rec ->separated_records ev rec tail ->
lookup_handles s bs pl rows n bo arr tx log builder rootmsg fence first ->linked_driver_memory s bs pl rows n bo arr tx log builder rootmsg fence first ev a b ->
evaluate(begin_generic,s)=(Some(panSem.Return(ValWord(n2w 1))),t) ->
quiet_generic_arguments s ->
w2n sponge_frontier<=w2n bs ->
placed_frame_buffer s ev ->active_buffered_frame t.
Theorem buffered_quiet_handler_live {scope:prog 64} input ctxt s0 k sys dispatch op s t ret lower ev rec tail root bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in reached Qz1e.entry_call start main sys ->
reached main sys scope dispatch ->reached scope dispatch (function_body(opcode_decl op))s ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n bs ->storage_key_order bs tx ->
(op=244 \/op=250) ->separated_records ev rec tail ->frame_record root ->(root=ev \/w2n ev+280<=w2n root) ->
let P:=fun u=>message_setup_state u ev rec root bs pl rows n bo arr tx log builder msg fence first in
lookup_handles s bs pl rows n bo arr tx log builder msg fence first ->
P s ->placed_frame_buffer s ev ->evaluate(function_body(opcode_decl op),s)=(Some(panSem.Return ret),t) ->
quiet_launch_buffer start bs pl rows n bo arr tx log builder msg fence first ->active_buffered_frame t.
Proof.
intros D start main Sys Active Handler U Saved Time Floor Order Op Geo Fr SeparatedRanges ready Entries Live Buf Run Launch.
pose proof(reached_trans _ _ _ _ _ _ Sys(reached_trans _ _ _ _ _ _ Active Handler))as Site.
pose proof Live as(Ars & Ar & Stack & Links & a & b & G).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M Site)as Ms.
destruct(tracked_lookup_root_live op s t ev rec tail root ret bs pl rows n bo arr tx log builder msg fence first a b ltac:(tauto) Ms Ars Ar Geo Fr SeparatedRanges Stack (conj Buf Entries) Links G Run)
as(u & last & Suffix & Body & End & Key & Bu & ArsU & ArU & StU & LinkU & GU).
assert(Cut:prefix_target started_mark [] (operand_suffix op)=Some(DecCall(strlit "started")One(strlit "generic_call")(fst(started_parts(operand_suffix op)))after_started))by(destruct Op as[->| ->];reflexivity).
destruct(buffered_checked_call op _ u last ret Op eq_refl Cut (path_mapped _ _ _ _ Ms Suffix) Body)as(pre & en & mid & flag & Prefix & Data & Inner & Call & Args & Exit & SuffixTransfer).
pose proof(reached_trans _ _ _ _ _ _ Site(reached_trans _ _ _ _ _ _ Suffix Inner))as At.
assert(AtU:ready u)by(exact(conj ArsU(conj ArU(conj StU(conj LinkU(ex_intro _ a(ex_intro _ b GU))))))).
destruct Bu as(Bu & Iu).
destruct(indexed_handler_setup input ctxt s0 k sys dispatch op u pre lower ev rec root bs pl rows n bo arr tx log builder msg fence first D Sys Active (reached_trans _ _ _ _ _ _ Handler Suffix) U Saved Time Floor Order Op (proj1 Geo)(proj1(proj2 Geo))Fr SeparatedRanges (conj AtU Iu) Bu Key Prefix)as((Pre & Ipre) & Bpre).
assert(En:ready en).
{ apply(message_setup_same pre en ev rec root bs pl rows n bo arr tx log builder msg fence first(eq_sym Data));[rewrite(reached_domain _ _ _ _ Inner),(proj1(evaluate_invariants _ _ _ _ Prefix));reflexivity|rewrite(reached_byte_order _ _ _ _ Inner),(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Prefix))));reflexivity|exact Pre]. }
assert(Ien:lookup_handles en bs pl rows n bo arr tx log builder msg fence first).
{ apply(lookup_handles_data pre en bs pl rows n bo arr tx log builder msg fence first Ipre(eq_sym Data));[rewrite(reached_domain _ _ _ _ Inner),(proj1(evaluate_invariants _ _ _ _ Prefix));reflexivity|rewrite(reached_byte_order _ _ _ _ Inner),(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Prefix))));reflexivity]. }
destruct En as(ArsE & ArE & StE & LinkE & ac & sk & GE).
pose proof(buffer_data_transfer pre en ev (eq_sym Data) Bpre)as Ben.
destruct(classic(flag=ValWord(n2w 1)))as[One|Zero].
2:{ destruct(rejected_generic_buffer en mid ev rec flag
(path_mapped _ _ _ _ M At)(proj1 Geo)(conj StE Ben) Call Zero)as(_ & Lm).
exists ev,rec;split;[exact(proj1 Geo)|split;[exact(proj1(proj2 Geo))|]].
exact(buffered_frame_transfer last t ev rec End (SuffixTransfer ev rec (proj1 Geo) Lm)). }
pose proof(eq_trans End(Exit One))as Eq;subst flag.
assert(Kind:opcode_decl op=guestFn_op_staticcall \/opcode_decl op=guestFn_op_delegatecall)
by(destruct Op as[->| ->];[right|left];reflexivity).
apply(active_buffer_transfer mid t Eq).
exact(Launch _ s en mid ev rec tail ac sk Site Kind (reached_trans _ _ _ _ _ _ Suffix Inner) (proj1 StE) ArsE ArE Geo Ien
(linked_memory_shared_child en bs pl rows n bo arr tx log builder msg fence first root ev ac sk GE (proj1 Geo) LinkE)
Call Args Floor Ben).
Qed.
End Qz1cf1.

Module Qz1cf2.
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
Import SourceSemantics Parameters.


Import Qzdf5 Qze19 Qzd65 Qz8b8 Qz957 Qz5d5 Qzaff Qz4a Qzb00 Qzaea Qz5 Qz3.
Import Qz81 Qze1 Qze0 Qz5bf Qz17c Qz3ad Qz5c0 Qz317 Qz600 Qz5fa Qz5ff Qz382.
Import Qz3b3 Qz1 Qz3ab Qz333 Qz3ac ProtectedGlobal Qz6ac Qz628 Qz318 Qz6ad Qz876 Qz877.
Import Qz1e Qz32b Qz330 Qz88f Qz8f Qz18 Qz173 Qz7 Qz55 Qz8c Qze3 Qz4ff.
Import Qz32a Qz890 Qz8b9 Qz8d0 Qz4a6 Qz4a5 Qz4f9 Qz3b8 Qzf7 Qz159 Qz4f Qz31e.
Import Qz2db Qz2ac Qz23 Qz453 Qz8d4 Qz6aa Qz6a4 Qz6a6 Qz6a5 Qz184 Qz64a.
Import Qz44a Qz874 Qz8cb Qz8dd Qz676 Qz8de Qz450 Qzd4 Qz67 Qz8ec Qz44f Qz8eb.
Import Qz8f3 Qz8ea Qz8e6 Qz7c5 Qz8f4 Qz362 Qz883 Qze6 Qz8f5 Qz8fd Qz8fe Qz8ff.
Import Qz908 Qz8f6 Qzae4 Qzae5 Qzb01 Qzae6 Qzb02 Qzb03 Qzb1d Qzb5f Qzb9c Qzb1e.
Import Qzb5c Qzb5b Qz82c Qzb9d Qzba0 Qz31b Qzc4a Qzc53 Qzc54 Qz63 Qzc55 Qzc7f.
Import Qzc80 Qzc75 Qz1c6 Qzc49 Qzc81 Qzc87 Qzc85 Qzc88 Qz624 Qzcab Qzcac Qzc77.
Import Qzc63 Qzc60 Qzfc Qz2e9 Qz4fa Qzcad Qz1c2 Qzcb0 Qzcaf Qz1c3 Qzcb3 Qzcb8.
Import Qzcb9 Qzd1f Qzd20 Qzd21 Qzd22 Qzd23 Qzd45 Qzd43 Qzd41 Qzd46 Qzd57 Qzd58.
Import Qzcc1 Qzcc3 Qzcc2 Qz54 Qz8f2 Qzc0b Qzd59 Qzc0c Qzc08 Qzcca Qzcb7 Qzd5a.
Import Qzd4f Qzd52 Qzc09 Qz8c5 Qzd5b Qz5ad Qzc06 Qz663 Qzc07 Qz662 Qz670 Qzd5e.
Import Qzd5d Qzd5f Qz8c3 Qzd60 Qzd64 Qzd6f Qz6a8 Qzd71 Qzdda Qz455 Qz319 Qz2f2.
Import Qz197 Qzcee Qzd14 Qz8e9 Qz8d7 Qzd13 Qzddb Qzde3 Qzde4 Qzcdb Qze1a Qze1b.
Import Qzddc Qzdf7 Qze1c Qzcda Qzcbf Qzde6 Qzdef Qz679 Qzd66 Qze31 Qze32.
Import Qze3f Qz621 Qze41 Qzd0e Qzde Qzef6 Qzf0c Qz1283 Qz1284 Qzf01 Qz1285 Qzf1c.
Import Qz1286 Qzf18 Qze97 Qze99 Qz1287 Qz128a Qz1280 Qz127e Qzf19 Qz1282.
Import Qz1281 Qz1295 Qz1296 Qz1297 Qz1299 Qz12b4 Qz129a Qz12b3 Qz12b8 Qz12ba Qz12bb.
Import Qzc Qz10 Qz4bf Qz4c4 Qzd3 Qz149 Qz3d2 Qz3b9 Qz6ff Qz4ef Qz415.
Import Qz16d Qz51 Qz50 Qz68 Qz1c Qz42 Qz712 Qz1ca Qz1d2 Qz4d Qz5c.
Import Qz1cb Qz86c Qze4a Qz1d1 Qz56 Qz4ee Qz2c0 Qz1c7 Qz175 Qz3b5 Qz320 Qze4b.
Import Qze4c Qze4d Qzd81 Qzd80 Qz6f5 Qzd7b Qz14a Qz2c4 Qz49e Qz2c2 Qz3de.
Import Qze4e Qze49 Qz4e7 Qze4f Qzdbb Qzdb3 Qz4e8 Qz2b5 Qzf2 Qze91.
Import Qze43 Qze93 Qze50 Qzf52 Qzf53 Qzf21 Qzdbc Qzf55 Qze96 Qzebc Qzf62 Qzf26.
Import Qzf61 Qzf65 Qz2c5 Qzf66 Qzd78 Qzf64 Qzf63 Qzf45 Qzf69.
Import Qzf6b Qzf68 Qzf6d Qz872 Qz480 Qzf57 Qz1cc Qz2c8 Qzf6f Qzf71 Qz479.
Import Qz17a Qzf74 Qz871 Qzf70 Qz17b Qzf6e Qzf75 Qz4f5 Qzf88 Qzf89 Qz158 Qzf73.
Import Qzf8a Qzf90 Qzf8b Qze67 Qzf92 Qzf86 Qz150 Qzf93 Qzf91 Qzf94 Qzf95.
Import Qz9a6 Qz12d1 Qz12dd Qz12da Qz127b Qz12c1 Qz12e2 Qz12bc Qz12de Qz12e7.
Import Qz12e8.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import Qz12e9 Qz12cd.

Import Qze4c.
Import Qze4e Qze49.
Import Qz2b5 Qzf2 Qze91 Qze43 Qze99 Qze50 Qzf01 Qzf52 Qzf53 Qzf21 Qzef6 Qzf0c Qzdbc Qzf55 Qz17c ProtectedGlobal Qzc08 Qzc06 Qze96 Qzebc.
Import Qzf62 Qzf26 Qzf61 Qzf65 Qz2c5.
Import Qzf66 Qzd78.
Import Qzf64 Qzf63.
Import Qzf69.
Import Qz54 Qz55.
Import Qzf6d Qz872 Qz480.
Import Qzf6b Qzf57 Qze0 Qzfc Qzf68.
Import Qzf6f Qz31e Qz479.
Import Qz17a Qzf74 Qz871 Qzf71 Qzf70 Qz17b Qz2c8 Qz8c.
Import Qzf6e Qzf75 Qz4f5 Qz1cc.
Import Qzf88 Qzf89 Qz158.

Import Qzf90 Qzf8b.
Import Qz679 Qze67 Qzf92 Qzf86 Qz150 Qz68.
Import Qzf93 Qzf91.
Import Qzf73 Qzf8a Qzf8c Qzf96.
Import Qzf97 Qz12eb Qz12e8 Qz127b.
Import Qz105f Qz12fc Qz12ea.

Import Qz1c65 Qz12fd.
Import Qz12fe.
Import Qz187b.
Import Qz1da Qz10 Qzc Qz2c Qz1b0 Qze93 Qz1310 Qz165f Qz1a9 Qz1b3 Qz12c1 Qzf45.

Import Qz1cd4.
Import Qz133c.
Import Qz1cf1 Qz12d5.
Theorem buffered_quiet_dispatch_live input ctxt s0 k sys head op s t lower ev rec tail root bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in reached Qz1e.entry_call start main sys ->
reached main sys driver head ->reached driver head frame_dispatch_call s ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n bs ->storage_key_order bs tx ->
(op=244 \/op=250) ->separated_records ev rec tail ->frame_record root ->(root=ev \/w2n ev+280<=w2n root) ->
eval s frame_opcode_fetch=Some(ValWord(n2w op)) ->lookup_handles s bs pl rows n bo arr tx log builder msg fence first ->
message_setup_state s ev rec root bs pl rows n bo arr tx log builder msg fence first ->placed_frame_buffer s ev ->evaluate(frame_dispatch_call,s)=(None,t) ->
quiet_launch_buffer start bs pl rows n bo arr tx log builder msg fence first ->active_buffered_frame t \/
(exists exn z,evaluate(dispatcher,dispatch_entry s(n2w op))=(Some(Exception(strlit "EvmErr")exn),z)).
Proof.
intros D start main Sys Drive Site U P Time Floor Order Op Sep Fr Geo Fetch Ix Live Buf Call Launch.
assert(Cs:code start=guest_table)by exact(evaluate_decls_functions _ guestAst s0 D).
assert(C:code s=guest_table)by(exact(path_code _ _ Cs _ _ (reached_trans _ _ _ _ _ _ Sys(reached_trans _ _ _ _ _ _ Drive Site)))).
pose proof(reached_dispatch_entry driver head s t (n2w op) C Site Fetch Call)as Ds.
destruct(source_work_total statement_steps frame_dispatch_call s)as(j & W).
destruct(frame_call_execution s t (n2w op) j C Fetch Call W)as(z & cost & Price & [(rv & Run & -> & _)|(exn & h & Fail & _)]).
2:{ right;exists exn,z;exact Fail. }
destruct(call_handler_return driver head (dispatch_entry s(n2w op)) z op rv Op C eq_refl Ds Run)as(en & last & ret & Hen & Entry & Body & End).
pose proof(f_equal (@memory_globals _) Entry:memory_globals en=memory_globals s)as Data.
pose proof(buffered_quiet_handler_live input ctxt s0 k sys head op en last ret lower ev rec tail root bs pl rows n bo arr tx log builder msg fence first D Sys Drive Hen U P Time Floor Order Op Sep Fr Geo (indexed_handles_frame s en bs pl rows n bo arr tx log builder msg fence first Entry Ix) (message_setup_same s en ev rec root bs pl rows n bo arr tx log builder msg fence first Data (f_equal (@memaddrs _ _) Entry)(f_equal (@be _ _) Entry) Live)(buffer_data_transfer s en ev Data Buf) Body Launch)as Good.
assert(Same:state_frame(set_locals(locals s)z)=state_frame last)by exact End.
left;exact(active_buffer_transfer last _ Same Good).
Qed.
End Qz1cf2.

Module Qz1cf3.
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
Import Qzf21 Qzf25 Qze93.
Import Qzf64 Qzf26.
Import Qz480 Qz872 Qz2e9 Qzfc Qze0 Qzd7f.
Import Qz1a8 Qze4a Qz190 Qzf22 Qz18 Qz701 Qz702 Qz185 Qz8c Qz50.
Import Qzf6c Qz67 Qz175.
Import Qz4e8 Qzf72 Qz150.
Import Qzf73 Qz1c67 Qz127b.
Import Qz12fe.
Import Qz1cd8 Qz1305 Qz1300.
Import Qz12d2 Qz12d4.
Section BufferedTracking.
Variable operand_name:mlstring.
Theorem scanned_buffered_throws {F} fuel p root(start s t:state 64 F) ev rec ret tail n (bound:bool) bs pl rows count bo arr tx log builder msg fence first a b:
scan_message_operands fuel p=(tail,n) ->mapped s ->frame_record ev ->
(placed_frame_buffer s ev /\lookup_handles s bs pl rows count bo arr tx log builder msg fence first) ->linked_frame_state s ev rec bs pl rows count bo arr tx log builder msg fence first a b ->reached root start p s ->
(bound=true ->has_word s operand_name(ev+n2w 240)%w) ->
evaluate(p,s)=(Some(Exception(strlit "EvmErr")ret),t) ->
buffered_stack t ev rec \/
exists u last,reached root start tail u /\evaluate(tail,u)=(Some(Exception(strlit "EvmErr")ret),last) /\state_frame t=state_frame last /\
(placed_frame_buffer u ev /\lookup_handles u bs pl rows count bo arr tx log builder msg fence first) /\linked_frame_state u ev rec bs pl rows count bo arr tx log builder msg fence first a b /\above_active_frame s u ev /\globals u=globals s /\(scanned_to operand_name fuel p bound=true ->has_word u operand_name(ev+n2w 240)%w).
Proof.
revert p s t tail n bound;induction fuel as[|k IH];intros p s t tail n bound Scan M Fr Buf Live Site Prev Run.
Ltac same_operands Scan s t:=right;injection Scan as <- <-;exists s,t;split;[assumption|split;[assumption|split;[reflexivity|split;[assumption|split;[assumption|split;[intros addr _;reflexivity|split;[reflexivity|assumption]]]]]]].
- same_operands Scan s t.
- destruct p;try solve[same_operands Scan s t].
lazymatch type of Scan with context[scan_message_operands _ (DecCall _ _ ?name _ ?q)]=>set(f:=name)in *;set(rest:=q)in * end.
cbn [scanned_to];cbn [scan_message_operands]in Scan;destruct(operand_binding_price f)as[cost|]eqn:Price;[|same_operands Scan s t].
destruct(scan_message_operands k rest)as[q consumed]eqn:Next;injection Scan as <- <-.
destruct(throwing_operand_binding _ _ _ _ _ _ _ _ _ _ _ Price (proj1 M) Site Run)
as[Same|(mid & last & Bind & At & Body & End)].
{ left;exact(buffered_same_data s t ev rec Same (conj (proj1 Live)(proj1 Buf))). }
destruct(linked_operand_binding s mid _ f _ ev rec cost bs pl rows count bo arr tx log builder msg fence first a b Price M Fr Live Bind)as(New & Hi & Gl).
assert(Mid:mapped mid)by(destruct Bind as(vs & body & ls & rt & val & z & _ & _ & Call & ->);exact(mapped_preserved _ _ _ _ Call M)).
pose proof(binding_tracks_to operand_name s mid ev bound _ f _ M (proj1(proj1 Live)) Bind Prev)as NextTo.
pose proof(operand_binding_buffer s mid _ f _ ev cost Price M Fr (proj1(proj1 Live)) Bind (proj1 Buf))as Bmid.
pose proof(operand_binding_lookup_handles s mid _ f _ ev cost bs pl rows count bo arr tx log builder msg fence first Price M Fr (proj1(proj1 Live)) Bind (proj2 Buf))as Hmid.
destruct(IH rest mid last q consumed _ Next Mid Fr (conj Bmid Hmid) New At NextTo Body)as[Early|(u & fin & Reach & Eval & Data & Bu & Group & High & Gend & To)].
{ left;exact(buffered_frame_transfer last t ev rec End Early). }
right.
exists u,fin;split;[exact Reach|split;[exact Eval|split;[rewrite End;exact Data|split;[exact Bu|split;[exact Group|]]]]].
split;[intros addr H;rewrite(High addr H);exact(Hi addr H)|split;[exact(eq_trans Gend Gl)|exact To]].
Qed.

End BufferedTracking.
Theorem throwing_buffered_operand_prefix {F} op(s t:state 64 F)ev rec ret bs pl rows n bo arr tx log builder msg fence first a b:
(op=241 \/op=242 \/op=244 \/op=250) ->mapped s ->frame_record ev ->(placed_frame_buffer s ev /\lookup_handles s bs pl rows n bo arr tx log builder msg fence first) ->linked_frame_state s ev rec bs pl rows n bo arr tx log builder msg fence first a b ->
evaluate(function_body(opcode_decl op),s)=(Some(Exception(strlit "EvmErr")ret),t) ->
buffered_stack t ev rec \/
exists u last,reached(function_body(opcode_decl op))s(operand_suffix op)u /\
evaluate(operand_suffix op,u)=(Some(Exception(strlit "EvmErr")ret),last) /\state_frame t=state_frame last /\
(placed_frame_buffer u ev /\lookup_handles u bs pl rows n bo arr tx log builder msg fence first) /\linked_frame_state u ev rec bs pl rows n bo arr tx log builder msg fence first a b /\above_active_frame s u ev /\globals u=globals s /\has_word u(masked_operand_name op)(ev+n2w 240)%w.
Proof.
intros Op M Fr Buf Live Run;unfold operand_suffix,message_operands.
destruct(scan_message_operands 8(function_body(opcode_decl op)))as[q price]eqn:Cut;cbn.
destruct(scanned_buffered_throws (masked_operand_name op) 8 _ _ s s t ev rec ret q price false bs pl rows n bo arr tx log builder msg fence first a b Cut M Fr Buf Live (reached_root _ s) ltac:(discriminate) Run)as[Early|(u & last & R & E & Frame & Bu & G & Hi & Gl & Key)];[left;exact Early|right].
exists u,last;exact(conj R(conj E(conj Frame(conj Bu(conj G(conj Hi(conj Gl(Key(call_operands_track_to op Op))))))))).
Qed.
End Qz1cf3.

Module Qz1cf4.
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
Import Qzc Qz10 Qz3 Qz5 Qz4bf Qz4c4 Qz8c Qz7.
Open Scope N_scope.
Import Qz1 Qz18 Qzd4 Qzd3 Qz149 Qzde Qz3b9 Qz6ff Qz4ef.
Import Qz415 Qz16d Qz51 Qz50 Qz68 Qz1c Qz42.
Import Qz712 Qz1ca Qz1d2 Qz4d Qz8f Qz81 Qz5c Qz1cb.
Import Qz86c Qze4a Qz1d1 Qze0 Qzfc Qz2e9 Qz55 Qz56 Qz4ee Qz2c0 Qz3d2 Qzf7 Qz1c7 Qz67 Qz175 Qz3b5 Qz320 Qze4b Qz173.
Import Qze4c.
Import alignment.
Import Qze4d Qzd81 Qzd80 Qze1 Qz2ac Qze3 Qz63 Qz6f5 Qzd7b Qz14a Qz23 Qz4a Qz2c4 Qz49e Qz2c2 Qze4a Qz1e Qz3de Qz81.
Import SourceSemantics Parameters.
Import Qze4e Qze49.
Import Qz4e7 Qze4f Qzdbb Qzdb3 Qz159 Qz4e8.
Import Qz2b5 Qzf2 Qze91 Qze43 Qze93 Qze99 Qze50 Qzf01 Qzf52 Qzf53 Qzf21 Qzef6 Qzf0c Qzdbc Qzf55 Qz17c ProtectedGlobal Qzc08 Qzc06 Qze96 Qzebc.
Import Qzf62 Qzf26 Qzf61 Qzf65 Qz2c5.
Import Qzf66 Qzd78.
Import Qzf64 Qzf63 Qzf45.
Import Qzf69.
Import Qz54 Qz55 Qzf68.
Import Qzf6d Qz872 Qz480.
Import Qzf73.
Import Qz1c68 Qz127b.
Import Qz12fe Qz1c69.
Import Qz1cf3 Qz1305.
Import Qz12d2 Qz12d4.
Theorem throwing_buffered_root_live {F} op(s t:state 64 F) ev rec tail root ret bs pl rows n bo arr tx log builder msg fence first a b:
(op=241 \/op=242 \/op=244 \/op=250) ->mapped s ->guest_arenas s ->child_arena s rec ->separated_records ev rec tail ->frame_record root ->
(root=ev \/w2n ev+280<=w2n root) ->startup_stack s ev rec ->(placed_frame_buffer s ev /\lookup_handles s bs pl rows n bo arr tx log builder msg fence first) ->child_message_links s ev msg ->
linked_driver_memory s bs pl rows n bo arr tx log builder msg fence first root a b ->
evaluate(function_body(opcode_decl op),s)=(Some(Exception(strlit "EvmErr")ret),t) ->
buffered_stack t ev rec \/
exists u last,reached(function_body(opcode_decl op))s(operand_suffix op)u /\
evaluate(operand_suffix op,u)=(Some(Exception(strlit "EvmErr")ret),last) /\state_frame t=state_frame last /\
has_word u(masked_operand_name op)(ev+n2w 240)%w /\(placed_frame_buffer u ev /\lookup_handles u bs pl rows n bo arr tx log builder msg fence first) /\guest_arenas u /\child_arena u rec /\startup_stack u ev rec /\child_message_links u ev msg /\
linked_driver_memory u bs pl rows n bo arr tx log builder msg fence first root a b.
Proof.
intros Op M Arenas Ar Geo Fr Place Stack Buf Links G Run.
pose proof(linked_memory_shared_child s bs pl rows n bo arr tx log builder msg fence first root ev a b G (proj1 Geo) Links)as Child.
destruct(throwing_buffered_operand_prefix op s t ev rec ret bs pl rows n bo arr tx log builder msg fence first a b Op M (proj1 Geo) Buf (conj Stack Child) Run)
as[Done|(u & last & R & Body & Eq & Bu & (St & New) & High & Gl & Key)];[left;exact Done|right].
exists u,last;split;[exact R|split;[exact Body|split;[exact Eq|]]].
split;[exact Key|split;[exact Bu|]].
split;[destruct Arenas as(h & f & top & Ptr & Ord);exists h,f,top;split;[unfold arena_pointers in *;now rewrite Gl|exact Ord]|].
split;[unfold child_arena in *;now rewrite Gl|split;[exact St|split;[exact(proj2(proj2 New))|]]].
destruct Place as[->|Above];[exact New|].
destruct(above_frame_keeps_handles s u ev root High Fr Above)as(KeepA & KeepB).
assert(Share:child_message_links u root msg).
{ destruct G as(_ & (floor & A & B & _) & _);destruct New as(_ & (hp & Pa & Pb & _) & (At & Bt));unfold child_message_links;split;congruence. }
exact(linked_memory_shared_child u bs pl rows n bo arr tx log builder msg fence first ev root a b New Fr Share).
Qed.
End Qz1cf4.

Module Qz1cf5.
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
Import SourceSemantics Parameters.


Import Qzdf5 Qze19 Qzd65 Qz8b8 Qz957 Qz5d5 Qzaff Qz4a Qzb00 Qzaea Qz5 Qz3.
Import Qz81 Qze1 Qze0 Qz5bf Qz17c Qz3ad Qz5c0 Qz317 Qz600 Qz5fa Qz5ff Qz382.
Import Qz3b3 Qz1 Qz3ab Qz333 Qz3ac ProtectedGlobal Qz6ac Qz628 Qz318 Qz6ad Qz876 Qz877.
Import Qz1e Qz32b Qz330 Qz88f Qz8f Qz18 Qz173 Qz7 Qz55 Qz8c Qze3 Qz4ff.
Import Qz32a Qz890 Qz8b9 Qz8d0 Qz4a6 Qz4a5 Qz4f9 Qz3b8 Qzf7 Qz159 Qz4f Qz31e.
Import Qz2db Qz2ac Qz23 Qz453 Qz8d4 Qz6aa Qz6a4 Qz6a6 Qz6a5 Qz184 Qz64a.
Import Qz44a Qz874 Qz8cb Qz8dd Qz676 Qz8de Qz450 Qzd4 Qz67 Qz8ec Qz44f Qz8eb.
Import Qz8f3 Qz8ea Qz8e6 Qz7c5 Qz8f4 Qz362 Qz883 Qze6 Qz8f5 Qz8fd Qz8fe Qz8ff.
Import Qz908 Qz8f6 Qzae4 Qzae5 Qzb01 Qzae6 Qzb02 Qzb03 Qzb1d Qzb5f Qzb9c Qzb1e.
Import Qzb5c Qzb5b Qz82c Qzb9d Qzba0 Qz31b Qzc4a Qzc53 Qzc54 Qz63 Qzc55 Qzc7f.
Import Qzc80 Qzc75 Qz1c6 Qzc49 Qzc81 Qzc87 Qzc85 Qzc88 Qz624 Qzcab Qzcac Qzc77.
Import Qzc63 Qzc60 Qzfc Qz2e9 Qz4fa Qzcad Qz1c2 Qzcb0 Qzcaf Qz1c3 Qzcb3 Qzcb8.
Import Qzcb9 Qzd1f Qzd20 Qzd21 Qzd22 Qzd23 Qzd45 Qzd43 Qzd41 Qzd46 Qzd57 Qzd58.
Import Qzcc1 Qzcc3 Qzcc2 Qz54 Qz8f2 Qzc0b Qzd59 Qzc0c Qzc08 Qzcca Qzcb7 Qzd5a.
Import Qzd4f Qzd52 Qzc09 Qz8c5 Qzd5b Qz5ad Qzc06 Qz663 Qzc07 Qz662 Qz670 Qzd5e.
Import Qzd5d Qzd5f Qz8c3 Qzd60 Qzd64 Qzd6f Qz6a8 Qzd71 Qzdda Qz455 Qz319 Qz2f2.
Import Qz197 Qzcee Qzd14 Qz8e9 Qz8d7 Qzd13 Qzddb Qzde3 Qzde4 Qzcdb Qze1a Qze1b.
Import Qzddc Qzdf7 Qze1c Qzcda Qzcbf Qzde6 Qzdef Qz679 Qzd66 Qze31 Qze32.
Import Qze3f Qz621 Qze41 Qzd0e Qzde Qzef6 Qzf0c Qz1283 Qz1284 Qzf01 Qz1285 Qzf1c.
Import Qz1286 Qzf18 Qze97 Qze99 Qz1287 Qz128a Qz1280 Qz127e Qzf19 Qz1282.
Import Qz1281 Qz1295 Qz1296 Qz1297 Qz1299 Qz12b4 Qz129a Qz12b3 Qz12b8 Qz12ba Qz12bb.
Import Qzc Qz10 Qz4bf Qz4c4 Qzd3 Qz149 Qz3d2 Qz3b9 Qz6ff Qz4ef Qz415.
Import Qz16d Qz51 Qz50 Qz68 Qz1c Qz42 Qz712 Qz1ca Qz1d2 Qz4d Qz5c.
Import Qz1cb Qz86c Qze4a Qz1d1 Qz56 Qz4ee Qz2c0 Qz1c7 Qz175 Qz3b5 Qz320 Qze4b.
Import Qze4c Qze4d Qzd81 Qzd80 Qz6f5 Qzd7b Qz14a Qz2c4 Qz49e Qz2c2 Qz3de.
Import Qze4e Qze49 Qz4e7 Qze4f Qzdbb Qzdb3 Qz4e8 Qz2b5 Qzf2 Qze91.
Import Qze43 Qze93 Qze50 Qzf52 Qzf53 Qzf21 Qzdbc Qzf55 Qze96 Qzebc Qzf62 Qzf26.
Import Qzf61 Qzf65 Qz2c5 Qzf66 Qzd78 Qzf64 Qzf63 Qzf45 Qzf69.
Import Qzf6b Qzf68 Qzf6d Qz872 Qz480 Qzf57 Qz1cc Qz2c8 Qzf6f Qzf71 Qz479.
Import Qz17a Qzf74 Qz871 Qzf70 Qz17b Qzf6e Qzf75 Qz4f5 Qzf88 Qzf89 Qz158 Qzf73.
Import Qzf8a Qzf90 Qzf8b Qze67 Qzf92 Qzf86 Qz150 Qzf93 Qzf91 Qzf94 Qzf95.
Import Qz9a6 Qz12d1 Qz12dd Qz12da Qz127b Qz12c1 Qz12e2 Qz12bc Qz12de Qz12e7.
Import Qz12e8.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import Qz12e9 Qz12cd.

Import Qze4c.
Import Qze4e Qze49.
Import Qz2b5 Qzf2 Qze91 Qze43 Qze99 Qze50 Qzf01 Qzf53 Qzf21 Qzef6 Qzdbc Qzf55 Qz17c ProtectedGlobal Qzc08 Qzc06 Qze96 Qzebc.
Import Qzf62 Qzf61 Qzf65 Qz2c5.
Import Qzf66 Qzd78.
Import Qzf64 Qzf63.
Import Qzf69.
Import Qz54 Qz55.
Import Qzf6d Qz872.
Import Qzf6b Qze0 Qzf68.
Import Qzf6f Qz31e Qz479.
Import Qz17a Qzf74 Qz871 Qzf71 Qzf70 Qz17b Qz2c8 Qz8c.
Import Qzf6e Qzf75 Qz4f5 Qz1cc.
Import Qzf88 Qzf89 Qz158.

Import Qzf90 Qzf8b.
Import Qz679 Qze67 Qzf92 Qzf86 Qz150 Qz68.
Import Qzf93 Qzf91.
Import Qzf8a Qzf8c Qzf96.
Import Qz12eb Qz127b.
Import Qz105f Qz12fc Qz12ea.

Import Qz1c65 Qz12fd.
Import Qz12fe.
Import Qz187b.
Import Qz1da Qz10 Qzc Qz2c Qz1b0 Qze93 Qz1310 Qz165f Qz1a9 Qz1b3 Qz12c1.
Import Qzf44 Qzf Qz1b4 Qz1c66 Qzf46 Qz130e Qzf3d Qzf45.
Import Qz1cd5.
Import Qz1c17 Qz1cd6 Qz1305 Qze1 Qze3 Qz186f.
Import Qz1cd7 Qz1cda Qz702 Qzf73 Qz480 Qzfc.
Import Qz1cdb Qz1cdc Qz1cd3 Qzf57 Qz1300.
Import Qz1cdd Qz1ce1.
Import Qz1ce4 Qzf97 Qz12e8 Qz1cca.
Import Qz1ce9.
Import Qz1345 Qz1cea Qz450 Qzf0c Qz63 Qz3be.
Import Qz1959 Qz1ceb.
Import Qzf26 Qz12d2 Qz12d4 Qz1b54 Qz1cf4 Qzf52.
Lemma buffered_throwing_suffix input ctxt s0 k sys head (op:word 8) lower ev rec tail root en last exn bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in reached Qz1e.entry_call start main sys ->reached main sys driver head ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->
w2n sponge_frontier<=w2n bs ->storage_key_order bs tx ->
(w2n op=244 \/w2n op=250) ->
separated_records ev rec tail ->frame_record root ->(root=ev \/w2n ev+280<=w2n root) ->
reached driver head (operand_suffix(w2n op)) en ->
has_word en (masked_operand_name(w2n op))(ev+n2w 240)%w ->
message_setup_state en ev rec root bs pl rows n bo arr tx log builder msg fence first ->
placed_frame_buffer en ev ->lookup_handles en bs pl rows n bo arr tx log builder msg fence first ->
evaluate(operand_suffix(w2n op),en)=(Some(Exception(strlit "EvmErr")exn),last) ->
buffered_stack last ev rec.
Proof.
intros D start main Sys Hd U P Cut Floor Order Call Geo Fr Place Site Key Ready Buf Ix Body.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qz23.declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M (reached_trans _ _ _ _ _ _ Sys (reached_trans _ _ _ _ _ _ Hd Site)))as Me.
destruct(throwing_checked_call (w2n op) en last exn Call Me Body)
as[Early|(pre & g & mid & Prefix & Data & Reach & Quiet & Throw & End)].
- destruct(indexed_setup_exception input ctxt s0 k sys head (w2n op) en last exn lower ev rec root bs pl rows n bo arr tx log builder msg fence first
D Sys Hd Site U P Cut Floor Order Call (proj1 Geo)(proj1(proj2 Geo)) Fr Place (conj Ready Ix) Buf Key Early)
as(((_ & _ & S & _) & I) & Bt).
exact(conj S Bt).
- destruct(indexed_handler_setup input ctxt s0 k sys head (w2n op) en pre lower ev rec root bs pl rows n bo arr tx log builder msg fence first
D Sys Hd Site U P Cut Floor Order Call (proj1 Geo)(proj1(proj2 Geo)) Fr Place (conj Ready Ix) Buf Key Prefix)
as((Pre & Ipre) & Bpre).
destruct Pre as(_ & _ & Stack & _).
apply(buffered_frame_transfer mid last ev rec End).
exact(buffered_throwing_generic g mid ev rec exn
(path_mapped _ _ _ _ Me Reach) (proj1 Geo)
(buffered_same_data pre g ev rec (eq_sym Data) (conj Stack Bpre)) Throw).
Qed.
Theorem buffered_throwing_handler input ctxt s0 k sys head (op:word 8) lower ev rec tail root en last exn bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in reached Qz1e.entry_call start main sys ->reached main sys driver head ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->
w2n sponge_frontier<=w2n bs ->storage_key_order bs tx ->
(w2n op=244 \/w2n op=250) ->
separated_records ev rec tail ->frame_record root ->(root=ev \/w2n ev+280<=w2n root) ->
reached driver head (function_body(opcode_decl(w2n op))) en ->
message_setup_state en ev rec root bs pl rows n bo arr tx log builder msg fence first ->
placed_frame_buffer en ev ->lookup_handles en bs pl rows n bo arr tx log builder msg fence first ->
evaluate(function_body(opcode_decl(w2n op)),en)=(Some(Exception(strlit "EvmErr")exn),last) ->
buffered_stack last ev rec.
Proof.
intros D start main Sys Hd U P Cut Floor Order Call Geo Fr Place Site Ready Buf Ix Body.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qz23.declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M (reached_trans _ _ _ _ _ _ Sys (reached_trans _ _ _ _ _ _ Hd Site)))as Me.
pose proof Ready as(Ars & Ar & Stack & Links & ac & sk & G).
destruct(throwing_buffered_root_live (w2n op) en last ev rec tail root exn bs pl rows n bo arr tx log builder msg fence first ac sk
ltac:(tauto) Me Ars Ar Geo Fr Place Stack (conj Buf Ix) Links G Body)
as[(S & I)|(u & z & Reach & Eval & End & Key & (Bu & Iu) & Au & Cu & Su & Lu & Gu)].
- exact(conj S I).
- apply(buffered_frame_transfer z last ev rec End).
exact(buffered_throwing_suffix input ctxt s0 k sys head op lower ev rec tail root u z exn bs pl rows n bo arr tx log builder msg fence first
D Sys Hd U P Cut Floor Order Call Geo Fr Place (reached_trans _ _ _ _ _ _ Site Reach) Key
(conj Au(conj Cu(conj Su(conj Lu(ex_intro _ ac(ex_intro _ sk Gu)))))) Bu Iu Eval).
Qed.
End Qz1cf5.

Module Qz1cf6.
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
Import Qz173 Qz1 Qz81 Qz3 Qz5 Qz40 Qz18 Qz54 Qz476 Qz47f Qze75 Qza1 Qz2c Qz1a9 Qz1b3 Qz480 Qz470 Qze3 Qz899 Qz1b0.
Local Opaque evaluate guest_table.
Import Qz1310 Qz1305 Qz130b Qze92 Qz2ee Qze93.

(* The frame to recover is the one live at the throw. It need not be
   identified with the frame that fetched the opcode. *)
Import Qz12d2 Qz12d5 Qz12d4.
Lemma buffer_dispatch_catch {F}(s z t:state 64 F) exn:
mapped z ->active_buffered_frame z ->
evaluate(frame_error_call,set_var(strlit "err")exn(set_locals(locals s)z))=(None,t) ->
active_buffered_frame t.
Proof.
intros M (ev & rec & Fr & Gap & L) Catch.
set(caught:=set_var(strlit "err")exn(set_locals(locals s)z))in *.
destruct(caught_handler_body caught t exn (proj1 M) eq_refl Catch)
as(err & ls & u & v & _ & Arg & Body & End).
set(entry:=set_locals ls(dec_clock caught))in *.
destruct(buffered_frame_transfer z entry ev rec eq_refl L)as((Ev & Cur & Empty & Placed) & G).
pose proof(exception_stack_placement entry u ev rec err v M Empty Ev Fr Cur Gap Placed Arg Body)as St.
pose proof(exception_buffer entry u ev rec err v M Empty Ev Cur Fr Gap Arg Body G)as Mem.
apply(active_buffer_transfer u t End).
exists ev,rec;exact(conj Fr(conj Gap(conj St Mem))).
Qed.
End Qz1cf6.

Module Qz1cf7.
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
Import SourceSemantics Parameters.


Import Qzdf5 Qze19 Qzd65 Qz8b8 Qz957 Qz5d5 Qzaff Qz4a Qzb00 Qzaea Qz5 Qz3.
Import Qz81 Qze1 Qze0 Qz5bf Qz17c Qz3ad Qz5c0 Qz317 Qz600 Qz5fa Qz5ff Qz382.
Import Qz3b3 Qz1 Qz3ab Qz333 Qz3ac ProtectedGlobal Qz6ac Qz628 Qz318 Qz6ad Qz876 Qz877.
Import Qz1e Qz32b Qz330 Qz88f Qz8f Qz18 Qz173 Qz7 Qz55 Qz8c Qze3 Qz4ff.
Import Qz32a Qz890 Qz8b9 Qz8d0 Qz4a6 Qz4a5 Qz4f9 Qz3b8 Qzf7 Qz159 Qz4f Qz31e.
Import Qz2db Qz2ac Qz23 Qz453 Qz8d4 Qz6aa Qz6a4 Qz6a6 Qz6a5 Qz184 Qz64a.
Import Qz44a Qz874 Qz8cb Qz8dd Qz676 Qz8de Qz450 Qzd4 Qz67 Qz8ec Qz44f Qz8eb.
Import Qz8f3 Qz8ea Qz8e6 Qz7c5 Qz8f4 Qz362 Qz883 Qze6 Qz8f5 Qz8fd Qz8fe Qz8ff.
Import Qz908 Qz8f6 Qzae4 Qzae5 Qzb01 Qzae6 Qzb02 Qzb03 Qzb1d Qzb5f Qzb9c Qzb1e.
Import Qzb5c Qzb5b Qz82c Qzb9d Qzba0 Qz31b Qzc4a Qzc53 Qzc54 Qz63 Qzc55 Qzc7f.
Import Qzc80 Qzc75 Qz1c6 Qzc49 Qzc81 Qzc87 Qzc85 Qzc88 Qz624 Qzcab Qzcac Qzc77.
Import Qzc63 Qzc60 Qzfc Qz2e9 Qz4fa Qzcad Qz1c2 Qzcb0 Qzcaf Qz1c3 Qzcb3 Qzcb8.
Import Qzcb9 Qzd1f Qzd20 Qzd21 Qzd22 Qzd23 Qzd45 Qzd43 Qzd41 Qzd46 Qzd57 Qzd58.
Import Qzcc1 Qzcc3 Qzcc2 Qz54 Qz8f2 Qzc0b Qzd59 Qzc0c Qzc08 Qzcca Qzcb7 Qzd5a.
Import Qzd4f Qzd52 Qzc09 Qz8c5 Qzd5b Qz5ad Qzc06 Qz663 Qzc07 Qz662 Qz670 Qzd5e.
Import Qzd5d Qzd5f Qz8c3 Qzd60 Qzd64 Qzd6f Qz6a8 Qzd71 Qzdda Qz455 Qz319 Qz2f2.
Import Qz197 Qzcee Qzd14 Qz8e9 Qz8d7 Qzd13 Qzddb Qzde3 Qzde4 Qzcdb Qze1a Qze1b.
Import Qzddc Qzdf7 Qze1c Qzcda Qzcbf Qzde6 Qzdef Qz679 Qzd66 Qze31 Qze32.
Import Qze3f Qz621 Qze41 Qzd0e Qzde Qzef6 Qzf0c Qz1283 Qz1284 Qzf01 Qz1285 Qzf1c.
Import Qz1286 Qzf18 Qze97 Qze99 Qz1287 Qz128a Qz1280 Qz127e Qzf19 Qz1282.
Import Qz1281 Qz1295 Qz1296 Qz1297 Qz1299 Qz12b4 Qz129a Qz12b3 Qz12b8 Qz12ba Qz12bb.
Import Qzc Qz10 Qz4bf Qz4c4 Qzd3 Qz149 Qz3d2 Qz3b9 Qz6ff Qz4ef Qz415.
Import Qz16d Qz51 Qz50 Qz68 Qz1c Qz42 Qz712 Qz1ca Qz1d2 Qz4d Qz5c.
Import Qz1cb Qz86c Qze4a Qz1d1 Qz56 Qz4ee Qz2c0 Qz1c7 Qz175 Qz3b5 Qz320 Qze4b.
Import Qze4c Qze4d Qzd81 Qzd80 Qz6f5 Qzd7b Qz14a Qz2c4 Qz49e Qz2c2 Qz3de.
Import Qze4e Qze49 Qz4e7 Qze4f Qzdbb Qzdb3 Qz4e8 Qz2b5 Qzf2 Qze91.
Import Qze43 Qze93 Qze50 Qzf52 Qzf53 Qzf21 Qzdbc Qzf55 Qze96 Qzebc Qzf62 Qzf26.
Import Qzf61 Qzf65 Qz2c5 Qzf66 Qzd78 Qzf64 Qzf63 Qzf45 Qzf69.
Import Qzf6b Qzf68 Qzf6d Qz872 Qz480 Qzf57 Qz1cc Qz2c8 Qzf6f Qzf71 Qz479.
Import Qz17a Qzf74 Qz871 Qzf70 Qz17b Qzf6e Qzf75 Qz4f5 Qzf88 Qzf89 Qz158 Qzf73.
Import Qzf8a Qzf90 Qzf8b Qze67 Qzf92 Qzf86 Qz150 Qzf93 Qzf91 Qzf94 Qzf95.
Import Qz9a6 Qz12d1 Qz12dd Qz12da Qz127b Qz12c1 Qz12e2 Qz12bc Qz12de Qz12e7.
Import Qz12e8.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import Qz12e9 Qz12cd.

Import Qze4c.
Import Qze4e Qze49.
Import Qz2b5 Qzf2 Qze91 Qze43 Qze99 Qze50 Qzf01 Qzf52 Qzf53 Qzf21 Qzef6 Qzdbc Qzf55 Qz17c ProtectedGlobal Qzc08 Qzc06 Qze96 Qzebc.
Import Qzf62 Qzf61 Qzf65 Qz2c5.
Import Qzf66 Qzd78.
Import Qzf64 Qzf63.
Import Qzf69.
Import Qz54 Qz55.
Import Qzf6d Qz872.
Import Qzf6b Qze0 Qzf68.
Import Qzf6f Qz31e Qz479.
Import Qz17a Qzf74 Qz871 Qzf71 Qzf70 Qz17b Qz2c8 Qz8c.
Import Qzf6e Qzf75 Qz4f5 Qz1cc.
Import Qzf88 Qzf89 Qz158.

Import Qzf90 Qzf8b.
Import Qz679 Qze67 Qzf92 Qzf86 Qz150 Qz68.
Import Qzf93 Qzf91.
Import Qzf8a Qzf8c Qzf96.
Import Qz12eb Qz127b.
Import Qz105f Qz12fc Qz12ea.

Import Qz1c65 Qz12fd.
Import Qz12fe.
Import Qz187b.
Import Qz1da Qz10 Qzc Qz2c Qz1b0 Qze93 Qz1310 Qz165f Qz1a9 Qz1b3 Qz12c1.
Import Qzf44 Qzf Qz1b4 Qz1c66 Qzf46 Qz130e Qzf3d Qzf45.
Import Qz1cd5.
Import Qz1c17 Qz1cd6 Qz1305 Qze1 Qze3 Qz186f.
Import Qz1cd7 Qz1cda Qz702 Qzf73 Qz480 Qzfc.
Import Qz1cdb Qz1cdc Qz1cd3 Qzf57 Qz1300.
Import Qz1cdd Qz1ce1.
Import Qz1ce4 Qzf97 Qz12e8 Qz1cca.
Import Qz1ce9.
Import Qz1345 Qz1cea Qz450 Qzf0c Qz63 Qz3be.
Import Qz1959 Qz1ceb.
Import Qz1cec.
Import Qz133d.
Import Qz1ced Qz8b1.
Import Qz133c Qzf26 Qz1cef.
Import Qz1cf1 Qz1cf2 Qz1cf5 Qz1cf6 Qz12d4 Qz12d5.
Theorem quiet_dispatch_buffer input ctxt s0 k sys head a b (op:word 8) lower bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
banked_prefixes start ->let main:=function_body guestFn_process_unchecked_system_transaction in reached Qz1e.entry_call start main sys ->reached main sys driver head ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->
w2n sponge_frontier<=w2n bs ->storage_key_order bs tx ->
reached driver head frame_dispatch_call a ->eval a frame_opcode_fetch=Some(ValWord(w2w op)) ->
evaluate(frame_dispatch_call,a)=(None,b) ->lower<=clock b ->(w2n op=244 \/w2n op=250) ->
lookup_handles a bs pl rows n bo arr tx log builder msg fence first ->
warm_buffer_live bs pl rows n bo arr tx log builder msg fence first a ->
quiet_launch_buffer start bs pl rows n bo arr tx log builder msg fence first ->active_buffered_frame b.
Proof.
intros D start Banks main Sys Hd U P Cut Floor Order At Fetch Step Bound Call Ix
((ev & rec & acc & store & Fr & Lo & Gap & Stack & Memory) & v & r & _ & _ & (V & _) & Buf) Launch.
pose proof(proj1 Stack)as Ev;unfold active_child in V,Ev;rewrite Ev in V;injection V as <-.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qz23.declaration_domain guestAst _ s0 D)]).
pose proof(reached_trans _ _ _ _ _ _ Sys (reached_trans _ _ _ _ _ _ Hd At))as Site.
pose proof(path_mapped _ _ _ _ M Site)as Ma.
pose proof(N.le_trans _ _ _ Bound (evaluate_clock _ _ _ _ Step))as Time.
pose proof(cut_dispatch_arenas start a lower M (Qz450.declaration_base _ _ _ D) U P Site Time)as Arena.
destruct(dispatch_cursor_cut start a lower ev rec (proj1 M) Banks U P Site Time Stack)as(top & Top & Below).
assert(Ready:message_setup_state a ev rec ev bs pl rows n bo arr tx log builder msg fence first).
{ split;[exact Arena|split].
- destruct Arena as(hp & fp & sp & (_ & Fp & Sp) & _ & _ & _ & Ord & _).
rewrite Sp in Top;injection Top as <-;exists fp,sp;auto.
- split;[exact Stack|split;[exact(proj2(proj2 Memory))|exists acc,store;exact Memory]]. }
assert(Sep:separated_records ev rec [])by(split;[exact Fr|split;[exact Gap|intros f I;inversion I]]).
destruct(buffered_quiet_dispatch_live input ctxt s0 k sys head (w2n op) a b lower ev rec [] ev bs pl rows n bo arr tx log builder msg fence first D Sys Hd At U P Cut Floor Order Call Sep Fr (or_introl eq_refl) Fetch Ix Ready Buf Step Launch)as[Done|[exn [z Fail]]];[exact Done|].
pose proof(reached_dispatch_entry frame_dispatch_call a a b (n2w(w2n op)) (proj1 Ma) (reached_root _ _) Fetch Step)as Ds.
destruct(call_handler_exception frame_dispatch_call a (dispatch_entry a(n2w(w2n op))) z (w2n op) exn Call
(proj1 Ma) eq_refl Ds Fail)as(en & last & Hen & Entry & Body & End).
pose proof(f_equal (@memory_globals _) Entry:memory_globals en=memory_globals a)as Data.
pose proof(buffered_throwing_handler input ctxt s0 k sys head op lower ev rec [] ev en last exn bs pl rows n bo arr tx log builder msg fence first
D Sys Hd U P Cut Floor Order Call Sep Fr (or_introl eq_refl) (reached_trans _ _ _ _ _ _ At Hen)
(message_setup_same a en ev rec ev bs pl rows n bo arr tx log builder msg fence first Data
(f_equal (@memaddrs _ _) Entry)(f_equal (@be _ _) Entry) Ready)
(buffer_data_transfer a en ev Data Buf)
(indexed_handles_frame a en bs pl rows n bo arr tx log builder msg fence first Entry Ix)
Body)as Thrown.
destruct(source_work_total statement_steps frame_dispatch_call a)as(j & W).
destruct(frame_call_execution a b (n2w(w2n op)) j (proj1 Ma) Fetch Step W)
as(z' & cost & Price & [(val & Run' & _)|(err & h & Run' & Catch & _)]).
- rewrite Fail in Run';discriminate Run'.
- rewrite Fail in Run';injection Run' as <- <-.
refine(buffer_dispatch_catch a z b exn
(mapped_preserved _ (dispatch_entry a(n2w(w2n op))) _ _ Fail Ma) _ Catch).
exists ev,rec;exact(conj Fr(conj Gap(buffered_frame_transfer last z ev rec End Thrown))).
Qed.
End Qz1cf7.

Module Qz1cf8.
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
Import Qzf21 Qzf27 Qzf26 Qze93.
Import Qzed Qzf28 Qzec Qz4b5.
Import Qz1305.
Import Qz23 Qz1e Qz165f Qz1300 Qz130c Qz1af Qze05 Qz48f Qz1bf0 Qz3d2.
Import extra.
Import asm.
Import SourceSemantics.
Local Opaque guestAst.
Import Qz68 Qz44f Qz5d5 Qz330 Qz63 Qz1bf1.
(* The account read may grow the heap. Pass its resulting invariant to the
   actual stack-push tail, together with the address read from the message. *)
Theorem selfbalance_body_preserves {F} root (start s t:state 64 F) ev msg target r
(P:state 64 F->Prop):
reached root start (function_body guestFn_op_selfbalance) s ->mapped s ->frame_record ev ->
w2n msg+40<=scratchStart ->gas_cell s ev 112=Word msg ->gas_cell s msg 32=Word target ->
(forall x,P x ->active_child x ev) ->
(forall x y,state_frame y=state_frame x ->P x ->P y) ->
(forall stmt x y o fuel,checked_effects(effect_function stack_effect fuel)stmt=true ->
mapped x ->P x ->evaluate(stmt,x)=(o,y) ->launch_flow o ->P y) ->
(forall en z v,reached root start (function_body guestFn_get_account) en ->
has_word en (strlit "addr") target ->P en ->
evaluate(function_body guestFn_get_account,en)=(Some(Return v),z) ->P z) ->
P s ->evaluate(function_body guestFn_op_selfbalance,s)=(r,t) ->finish_or_error r ->P t.
Proof.
intros Site Ms Fr Lim Ptr Target Active Frame Phrase Getter Live Run Good.
rewrite balance_shape in Run,Site.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(balance_fee,s))as[[o|]mid]eqn:Fee in Run.
{ injection Run as <- <-;apply(Phrase balance_fee s mid _ 2%nat eq_refl Ms Live Fee);destruct o;exact Good || contradiction. }
pose proof(Phrase balance_fee s mid _ 2%nat eq_refl Ms Live Fee Logic.I)as Lmid.
assert(Mm:=mapped_preserved _ _ _ _ Fee Ms).
pose proof(Active s Live)as Ev;pose proof(Active mid Lmid)as Em.
assert(PtrM:gas_cell mid ev 112=Word msg).
{ unfold gas_cell;rewrite(balance_fee_word s mid ev None _ Ms Ev);[exact Ptr| |exact Fee].
intros j J Bad;assert(j<=184 /\j<>112)by(destruct J as[<-|[<-|[<-|[<-|[]]]]];lia).
apply(f_equal w2n)in Bad;pose proof(proj1(proj2 Fr))as Top;change(w2n ev+280<=2965299200)in Top;rewrite !frame_slot_offset in Bad by(change(dimword 64)with 18446744073709551616;lia);lia. }
assert(TM:gas_cell mid msg 32=Word target).
{ unfold gas_cell;rewrite(balance_fee_word s mid ev None _ Ms Ev);[exact Target| |exact Fee].
intros j J Bad;assert(j<=184)by(destruct J as[<-|[<-|[<-|[<-|[]]]]];lia).
apply(f_equal w2n)in Bad;pose proof(proj1(proj2 Fr))as Top;change(w2n ev+280<=2965299200)in Top;change(w2n msg+40<=2952790016)in Lim;pose proof(proj1 Fr)as BaseFr;change(2952790016<=w2n ev)in BaseFr;rewrite !frame_slot_offset in Bad by(change(dimword 64)with 18446744073709551616;lia);lia. }
set(q:=DecCall(strlit "a")One(strlit "get_account")[balance_target]balance_tail)in *.
assert(At:reached root start q mid)by(eapply reached_child;[exact Site|exact(seq_right_run _ _ _ _ Fee)]).
unfold q in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
destruct(extra.OPT_MMAP(eval mid)[balance_target])as[vs|]eqn:Args in Run;[|injection Run as <- <-;contradiction].
pose proof(balance_input mid ev msg target vs Mm Fr Em PtrM TM Args)as ->.
assert(Fn:FLOOKUP guest_table(strlit "get_account")=Some([(strlit "addr",One)],(function_body guestFn_get_account,One)))by(vm_compute;reflexivity).
assert(Look:lookup_code(code mid)(strlit "get_account")[ValWord target]=Some(function_body guestFn_get_account,((FEMPTY |+ (strlit "addr",ValWord target)),One)))by(rewrite(proj1 Mm);unfold lookup_code;rewrite Fn;match goal with |-context[bool_decide ?Q]=>assert(B:bool_decide Q=true)by(apply bool_decide_spec;repeat constructor);rewrite B end;reflexivity).
rewrite Look in Run;destruct(clock mid=?0)eqn:Tick;[injection Run as <- <-;contradiction|];apply N.eqb_neq in Tick;rewrite fix_clock_evaluate in Run.
set(en:=set_locals (FEMPTY |+ (strlit "addr",ValWord target))(dec_clock mid)).
assert(Enter:Qz81.entry_call mid(strlit "get_account")[balance_target](function_body guestFn_get_account)(FEMPTY |+ (strlit "addr",ValWord target))One)by(exists[ValWord target];auto).
assert(GetAt:reached root start(function_body guestFn_get_account)en)by(eapply reached_child;[exact At|exact(bound_run _ _ _ _ _ _ _ _ _ Enter)]).
change(evaluate(function_body guestFn_get_account,set_locals (FEMPTY |+ (strlit "addr",ValWord target))(dec_clock mid)))with(evaluate(function_body guestFn_get_account,en))in Run.
destruct(evaluate(function_body guestFn_get_account,en))as[[res|]z]eqn:Body in Run;[destruct res as[| | | |v|tag ex|evt]|];try solve[injection Run as <- <-;contradiction].
- destruct(_ && _)%bool in Run;[|injection Run as <- <-;contradiction].
pose proof(Getter en z v GetAt eq_refl (Frame mid en eq_refl Lmid) Body)as Lz.
lazymatch type of Run with context[evaluate(balance_tail,?st)]=>set(last:=st)in Run end.
destruct(evaluate(balance_tail,last))as[o fin]eqn:Tail in Run;injection Run as <- <-.
apply(Frame fin);[reflexivity|].
apply(Phrase balance_tail last fin o 3%nat eq_refl (mapped_preserved _ _ _ _ Body Mm) (Frame z last eq_refl Lz) Tail).
destruct o as[[| | | |val|tag ex|evt]|];exact Good || contradiction.
- injection Run as <- <-;change(tag=strlit "EvmErr")in Good;subst tag;exfalso.
rewrite(proj1 Mm)in Look;exact(no_dispatch_nonfee_error (strlit "get_account") eq_refl _ _ _ _ Look en z ex (proj1 Mm) Body).
Qed.
End Qz1cf8.

Module Qz1cf9.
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
Import Qz3 Qz5 Qz1 Qz2c8 Qz2b5 Qz17b Qz2c Qz899 Qz8b0 Qz378 Qzde Qz4a Qzd4 Qz8b1 Qz8b5 Qz1bd Qz1da Qz1a9 Qz1b3 Qz81 Qz54.
Import Parameters.
Import Qz8b6 Qzd65 Qzd66 Qzddd Qz17c ProtectedGlobal Qz17a Qz4f.
Import Qzdde.
Import Qz8c Qz190 Qz4c6 Qze66 Qz4c0 Qzd4 Qz4a.
Import Qze67 Qze6a Qze68 Qz173 Qz479 Qz31e Qze50 Qzdf7 Qz473 Qz2ac Qz120 Qzdb.
Import Qze6b Qze6c Qz2c2 Qze65 Qz477 Qz55.
Import Qze72 Qze73 Qze71.

Import Qzf21 Qzf22 Qzf25.
Import Qzf64 Qzf26.
Import Qz1598 Qz1599.
Import Qz1887 Qz1888 Qz1886 Qz1882.
Import Qz3ca Qz3be Qz4b6.
Import Qz4bd Qzf24 Qze6e Qzf23 Qze6d Qz4c4.
Import Qz1895 Qz1897 Qz1894 Qz1372 Qze6f Qz4b7.
Import Qze92.
Import Qzf07 Qzf02.
Import Qzf0a Qzf44 Qzf43.
Import Qz3de Qz50 Qz3e4 Qz8b4 Qz704 Qz4e8 Qz3d2.
Import Qz1b0.
Import Qz1883 Qz1885.
Import Qz466 Qz2ec Qz1890 Qz1892.
Import Qz1898 Qz189a Qze1 Qz450 Qzf Qz2e5 Qz1b4.
Import Qz157c Qz157e.
Import Qz189b Qz1591 Qz1582 Qz491 Qz48e Qz1593 Qzf2e.
Import Qz189c Qz189d Qz1587 Qz1594 Qz2ee Qz3c8 Qze63 Qz3c9 Qz1a9 Qzc.
Import Qzf04 Qz4f4 Qz4f0 Qz755 Qz4f2 Qz197 Qzf05 Qz68 Qz4f6.
Import Qz159b Qz159a Qz1596 Qze93 Qz1597.
Import Qz1889 Qz1881 Qz6f5.

Import Qz9d Qz1867 Qz3ab Qz159 Qz188a.
Import Qz18a0 Qz1b3 Qz1b9 Qz189e Qz1899 Qz1958 Qzf2.
Import Qz1b65 Qz1375 Qz1376 Qz188c Qz136f Qz1377 Qz670 Qz188e Qz1374 Qz189f.
Import Qz1b66 Qz1957 Qz1959 Qz1893 Qz63 Qz3d1 Qz3b9 Qz188f Qz188b Qzf46 Qz5f7 Qz5d5 Qz1e Qze3 Qz23 Qz18 Qz10.
Import Qz1b67 Qz1981 Qz1b42.
Import SourceSemantics.
Import Qzd0 Qza1 Qz54 Qz67 Qz20 Qz14a Qz42.
Import Qz14b Qz19 Qzf0.
Import Qz14c Qzf4 Qzd1.
Import Qz14d Qz41.


Import Qz160.
Import Qz14f Qz7f Qzf Qzc Qz10 Qz73.
Import Qz161 Qz81 Qz162.

Import Qzf2.
Import Qz562 Qz561 Qz51e Qz150.
Import Qz159 Qz5b8 Qz4f Qz167 Qz16c Qz6cd Qz156 Qz9d Qz50 Qz51 Qz8c Qz1 Qz8f Qzde Qz16a Qz86 Qz184 Qz670 Qzd4 Qz6c0 Qz68 Qz4a Qz152 Qz4d Qz40 Qz5 Qz3 Qz2f5 Qz1270 Qz18 Qz6c8 Qz151 Qz14e.
Import Parameters SourceSemantics.
Import Qz169 Qz155 Qz639 Qz17e Qz1c Qz6cc.
Import Qz63a Qz502 Qz594 Qz504 Qz6b7 Qz6b6 Qz6b8 Qz6be Qz183 Qz186 Qz6c3 Qz505 Qz150 Qz554 Qz16b Qz18 Qz153 Qz58c Qz584 Qz18c Qz17f Qz182 Qz53d Qz54 Qz6c9 Qz524 Qz14b Qz166 Qz6c7.
Import Qz1272 Qz1271 Qz5ba Qz3ab Qz6b9 Qz158 Qz6c0 Qz6cd Qz52d Qz653 Qz655 Qz2ac Qz6bc Qz6ba Qz6bb.
Import SourceAllocation.
Import Qz1273 Qz135e.
Import Qz135f Qz1362.
Import Qz1363 Qz1272 Qz1866.
Import Qz64c Qz6c0.
Import Qz3d1.

Import Qz157c.
Import Qz1576 Qzdde Qze6c.
Import Qze6b Qz4eb Qz4e9 Qzf2.
Import Qz4be Qz4b9 Qz4bd Qz4bc.
Import Qz1596 Qze91.
Import Qze72 Qzf64.
Import Qzfb1 Qz1886 Qz1881 Qz1882.
Import Qz1887 Qz1867 Qz136f Qz1374 Qz136c Qz670 Qze66 Qze6e Qzf23 Qze6d Qz3ab Qz159 Qz1369 Qz1372 Qz4b7 Qze93 Qze6f Qz1597 Qz4c0 Qzf24 Qz473.
Import Qz190 Qz4c6 Qz8b1.

Import Qz1894 Qz1377.
Import Qz1784 Qzf0d.
Import Qz6aa Qz8c5 Qzd65 Qzc0c Qze97 Qz1321 Qze99.
Import Qz1982 Qz1895 Qz1279.

Import Qz1b28 ProtectedGlobal Qz1b29 Qz1983 Qz1984 Qz1b27 Qz1b35 Qz1b36.
Import Qz75 Qz12c1 Qz188e Qz189f Qz188c Qz189c Qz1375 Qz1376.
Import Qz1b34 Qz1b2b Qz2b5 Qz2c8 Qz1577 Qz1b26 Qz165e Qz4f Qz2ef Qz19d2 Qz1011 Qz4f5 Qz479 Qz1b33 Qz1b2a Qz18b4 Qz1ac0 Qzfbb Qz123d Qz1010 Qz477 Qz1af7 Qz189e Qz188f Qz188b Qz1899 Qz1abc Qz1b1e Qz1b16 Qz49.
Import Qzf98 Qz127b Qze6a Qz4b5 Qz1b25 Qz1b1d Qz1889 Qz188a.
Import Qz1b38 Qz1a9 Qz165f Qz1b42 Qz2ee Qze63 Qz18a0 Qz1893 Qz3c9 Qz54 Qz15b0 Qz1981.
Import Qzc Qz10 Qz3 Qz5 Qz4bf Qz4c4 Qz8c Qz7.
Import Qz1 Qz18 Qzd4 Qzd3 Qz149 Qzde Qz3b9 Qz6ff Qz4ef.
Import Qz415 Qz16d Qz51 Qz50 Qz68 Qz1c Qz42.
Import Qz712 Qz1ca Qz1d2 Qz4d Qz8f Qz5c Qz1cb.
Import Qz86c Qz1d1 Qze0 Qzfc Qz2e9 Qz55 Qz56 Qz4ee Qz2c0 Qz3d2 Qzf7 Qz1c7 Qz67 Qz175 Qz3b5 Qz320 Qze4b Qz173.
Import Qze4c.
Import Qze4d Qzd81 Qzd80 Qze1 Qz2ac Qze3 Qz63 Qz6f5 Qzd7b Qz14a Qz23 Qz4a Qz2c4 Qz49e Qz2c2 Qze4a Qz1e Qz3de Qz81.
Import SourceSemantics Parameters.
Import Qze4e Qze49.
Import Qz4e7 Qze4f Qzdbb Qzdb3 Qz4e8.
Import Qzf01 Qzf52 Qzf53 Qzef6 Qzf55 Qzc06 Qze96 Qzebc.
Import Qz1b59 Qz132e.
Import Qzf61.
Import Qz12fe Qz15a6.
Import Qz1b5c Qzdbc.
Import Qz1b5d Qz1b62 Qz172f Qz197f Qz172e.
Import Qz1b63 Qz18bd.
Import Qz1b42 Qzf6b Qz2c0.


Import Qz1c18 Qz1c17.
Import Qz470 Qz899.
Import Qz10.
Import Qz2e5.
Import Qz1b6c Qz1b9 Qz133e Qzf0c Qz1349 Qz1364.
Import Qz1b6e Qz1311.
Import Qz1afe Qz188f.
Import Qz1aea Qz1ae9.

Import Qz1afc Qz1afa.
Import Qz1828.
Import Qz1b10 Qz1ab1.
Import Qz1b71 Qz1b70 Qz8f2.
Import Qz1b11 Qz1b0f Qz1b73 Qz5f7.
Import Qz1b1c Qz1b1b Qz1bb7.
Import Qz1ac2.
Import Qz1b25.
Import Qz1b24.
Import Qz1bbe.
Import Qz1be5 Qz1be4 Qz1be3.
Import Qz1b36 Qz1b35 Qz1b29 Qz1983.
Import Qzf59.
Import Qzf5c.
Import Qzf5d.
Import Qz136c Qz1369 Qz1279 Qz1980 Qz170f Qz10ff Qz18a0.

Import Qz1957 Qz60b Qz1874 Qz1882.
Import Qze86 Qz195a.

Import Qz18a5 Qz18ad Qz3e3 Qze82 Qz458 Qz45c Qz12a6 Qz321 Qze78 Qz3dc.
Import Qz195c.
Import Qz195b.

Import Qz18ac.
Import Qz6ed Qz86b Qz6b4 Qz60f.
Import Qz1958 Qze91 Qz49e Qz2c4 Qze43 Qz4b6 Qz378 Qz68 Qz704.

Import Qzd78 Qzf5e Qze75 Qza1 Qzf3 Qz4d.

Import Qzf56.
Import Qz88c.

Import Qz1d1 Qz1d2 Qz7.

Import Qz186f Qz31b Qz71b.
Import Qz1959 Qz1b68 Qz188e.

Import Qz6c0 Qz135f Qz6ba Qz1273 Qz1271 Qz6b7 Qz16b Qz184.

Import Qz1be7 Qz1b66 Qz1b64 Qz1be8.
Import Qz1bea Qz1240 Qze5f.


Import Qz1b67.
Import Qz1b43 Qz1b48 Qz1b4a Qz1b44 Qz86c Qz1cb.
Import Qz6f5.
Import Qz1b49 Qz48b Qz3c6 Qzd7b Qz1b47 Qz1ca Qz1984 Qz1af7.


Import Qz1b27 Qz63 Qz127b Qz1cc Qzfcc Qz1a8 Qz1197 Qz1abc Qz1b1e Qz17d Qzf98 Qz1010.
Import Qz1b4b Qzf57.
Import Qz1b4e Qz1b3f.

Import MessageFields Qz1305 Qz1303 Qzdde Qz18a4 Qz171a.
Import Qz1b4f Qze01 Qz1b50.
Import Qz12d2 Qz12d4 Qz12c1.
Import Qz1ac0 Qz872 Qze0.
Import Qz712 Qz8f Qze89.
Import Qz1011 Qz978 Qz1b58 Qz370.


Import Qz1b4c Qz48e Qz48f Qz490 Qz1cd Qz101f Qzd7f.
Import Qz1b56 Qzfc.
Import Qz1beb Qz1b51 Qz1b4d Qz1bed Qzf0 Qz1c6 Qz1c7 Qze50.


Import Qz2da.

Import Qz2db.
Import Qz2dd Qz197.
Import Qz2de Qz2f2.
Import Qz2f3.
Import Qz313 Qz314 Qz315.
Import Qz316 Qz2dc.
Import Qz323 Qzef Qz35.
Import Qzd0 Qz3e5.
Import Qz3e6 Qz2c5 Qz3de.
Import Qz3e7 Qz461 Qz2c2.
Import Qz325.
Import Qz148 Qzf2.
Import Qz463 Qz465.
Import Qz468 Qz467.
Import Qz326 Qz44a Qz1b4 Qz3e1.
Import Qz46d.
Import Qz471 Qz472 Qz46f Qz46c.


Import Qz17b Qz16f Qz17a Qz466.
Import Qz474 Qz469.
Import Qz475.

Import Qz477.
Import Qz478.
Import Qz47c.
Import Qz47d.
Import Qz47e Qz47f.
Import Qz480 Qz482.
Import Qz3b9 Qz2e2.
Import Qz3c3 Qzd2 Qz149 Qz3be Qz2ec Qz50.
Import Qz486 Qzd3.
Import Qz488 Qz489 Qz2b4 Qz2b2 Qz462.
Import Qz48a.
Import Qz48c.
Import Qz495 Qz3e4 Qz3df.
Import Qz496 Qz497 Qz3c0 Qz3c5 Qze4 Qz3bf Qz3d1 Qz2e3.

Import Qz1bec Qz498.
Import Qz1c1a Qz1c19 Qz1c1b.
Import Qz1c1c Qz1c20 Qz1c1e Qz1c1d.

Import Qz1c21 Qz1c22 Qz1c1f Qz1c5c.
Import Qz4b7 Qz4bc Qzd1 Qzdd Qz4b9 Qz51 Qz40 Qz9d.
Import Qzf26 Qzf21 Qzf06.
Import Qzf2f Qzf30 Qzf32 Qz60c Qz620 Qz318 Qz61f Qz2c8.
Import Qzf33 Qz157f.
Import Qz1889 Qz188b Qz189e Qz1893 Qz1881 Qz1597 Qzf31 Qz4f5 Qz6f8.
Import Qz1ab8 Qz1a9f Qz1ae7 Qz121d Qzcf2 Qz491 Qz3ab.

Import Qz1b6f Qz1af4.
Import Qz1aa2 Qz1aff Qz1895 Qz1aeb Qz3c9 Qze63 Qz1312 Qz188a Qz476.
Import Qz1af8 Qzc85 Qz152b Qzf0d Qz1981 Qz189f Qz1899 Qz1374 Qz1af5.
Import Qz121e Qz11c7 Qz624 Qz625 Qz927 Qzd2a Qz18 Qz1e Qz5 Qz3 Qz23 Qz450 Qz81 Qz159 Qz4f.
Import Qz1580 Qz1577 Qz157d Qze68 Qze6a Qze6b Qz1576 Qz165d Qze72 Qze6f Qze93 Qz2b5 Qz165e Qz165f Qzd4 Qzde Qz4a Qz3d2 Qz479 Qz2ac Qze3 Qz54 Qz55 Qz8c Qzc Qz173 Qz1 Qz17c ProtectedGlobal Qz8b1 Qz1a9 Qz1b3 Qze1 Qz473 Qz2c Qzc08 Qz1b0 Qz42 Qz4f9 Qz2e9 Qz31e.
Import Qz1660.
Import Qz1b08 Qz188c Qz189c Qz1375 Qz1376 Qz1867 Qz1372 Qz1377 Qz670 Qz136f.
Import Qz1784 Qz1659 Qz1b0b Qz17f8 Qze99.
Import Qz1c5d Qz1c5e.
Import Qz1c5f Qz1ba8.
Import Qz1be6.
Import ffi.
Import Qz2e3 Qz2c8 Qz2c7.
Import Qzec Qzeb Qz1 Qz2c Qz40.
Import Qz3bd Qz2eb Qz1bd Qz2ea.
Import Qz2c9 Qz149.
Import Qz68 Qz3bf.
Import Qz3c0.
Import Qz2ed Qz3c1 Qz3c2 Qz2ca Qz2e2.
Import Qz2b5 ProtectedGlobal Qz1af Qz3c4 Qz3c7 Qz3c3.
Import Qz3c8 Qz3c9 Qz3ca Qz3be.
Import Qz3d1 Qz3cd Qz2b6.
Import Qz3d3 Qz3dd Qz3db Qz2ee Qz1a9.
Import Qz3e1.
Import Qz1c7.

Import Qz17b Qz17a.
Import Qz3e2 Qz327 Qz60a Qz469.
Import Qz60e.
Import Qz610 Qz611.
Import Qz61a.
Import Qz89b Qz8ae Qze35 Qzd79 Qzaad Qz6f8 Qz8ad.
Import Qzd07 Qz3b4.
Import Qz75 Qz718 Qz6b1 Qz172e Qz172f Qz1730 Qz2ec.
Import Qzd0b Qzd0a Qz45c.
Import Qzd4.
Import Qz1e Qze5c Qz1870 Qz5d5 Qz17c Qz3e4 Qz321 Qz81 Qze1 Qz3 Qz5 Qz23 Qz3de Qz450 Qzde Qz326 Qz1da Qz8b1 Qze3 Qz54.
Import Qz1881 Qz740.
Import Qz18a2 Qz171a Qz18a4 Qz1597 Qz5f7 Qz63 Qz1880 Qz60f Qz189a Qz36e Qz329 Qz328 Qze6f Qz173 Qz4a Qz8c Qz18 Qz2c2 Qz3d2 Qze34 Qz2ac Qz32b Qz50 Qz51.
Import Qz4e8 Qz8b4 Qze63 Qz473 Qz3df Qz55 Qzd78 Qz8f Qz49f Qzf2 Qz186f.
Import Qz18ac Qz60d Qz60c Qz477 Qz4f5 Qz56 Qz31b Qz31e Qz479.
Import Qz1732 Qz18ad Qz18a5 Qz1c60 Qz1980 Qz1376 Qz136c Qz1b5d Qz188e Qz136f Qz771 Qz36d Qze43 Qz6b4 Qz10 Qz18b3 Qz1731.
Import Qz18bd Qz3dc Qz18a0 Qz165f.
Import Qz188c Qz189f Qz1959 Qz2e5 Qze93 Qz188a Qz60b.
Import Qz1874 Qz1898 Qzf46 Qz1b4 Qzf Qz1957 Qz1b3 Qz1b0 Qzc.
Import Qz1be6 Qz1981 Qz1b67 Qz3b9.
Import Qzd65 Qzd5d Qzd57 Qzd4f Qzcd0 Qzd62 Qzd5e Qz133e Qz12fe Qz12bc.
Import alignment.
Import Qzdf5 Qze19 Qzd65 Qz8b8 Qz957 Qz5d5 Qzaff Qz4a Qzb00 Qzaea Qz5 Qz3.
Import Qz81 Qz5bf Qz17c Qz3ad Qz5c0 Qz317 Qz600 Qz5fa Qz5ff Qz382.
Import Qz3b3 Qz1 Qz3ab Qz333 Qz3ac ProtectedGlobal Qz6ac Qz628 Qz318 Qz6ad Qz876 Qz877.
Import Qz1e Qz32b Qz330 Qz88f Qz8f Qz18 Qz173 Qz7 Qz4ff.
Import Qz32a Qz890 Qz8b9 Qz8d0 Qz4a6 Qz4a5 Qz4f9 Qz3b8 Qzf7 Qz159 Qz4f.
Import Qz2db Qz2ac Qz23 Qz453 Qz8d4 Qz6aa Qz6a4 Qz6a6 Qz6a5 Qz184 Qz64a.
Import Qz44a Qz874 Qz8cb Qz8dd Qz676 Qz8de Qzd4 Qz67 Qz8ec Qz44f Qz8eb.
Import Qz8f3 Qz8ea Qz8e6 Qz7c5 Qz8f4 Qz362 Qz883 Qze6 Qz8f5 Qz8fd Qz8fe Qz8ff.
Import Qz908 Qz8f6 Qzae4 Qzae5 Qzb01 Qzae6 Qzb02 Qzb03 Qzb1d Qzb5f Qzb9c Qzb1e.
Import Qzb5c Qzb5b Qz82c Qzb9d Qzba0 Qz31b Qzc4a Qzc53 Qzc54 Qzc55 Qzc7f.
Import Qzc80 Qzc75 Qz1c6 Qzc49 Qzc81 Qzc87 Qzc85 Qzc88 Qz624 Qzcab Qzcac Qzc77.
Import Qzc63 Qzc60 Qz2e9 Qz4fa Qzcad Qz1c2 Qzcb0 Qzcaf Qz1c3 Qzcb3 Qzcb8.
Import Qzcb9 Qzd1f Qzd20 Qzd21 Qzd22 Qzd23 Qzd45 Qzd43 Qzd41 Qzd46 Qzd57 Qzd58.
Import Qzcc1 Qzcc3 Qzcc2 Qz8f2 Qzc0b Qzd59 Qzc0c Qzc08 Qzcca Qzcb7 Qzd5a.
Import Qzd4f Qzd52 Qzc09 Qz8c5 Qzd5b Qz5ad Qzc06 Qz663 Qzc07 Qz662 Qz670 Qzd5e.
Import Qzd5d Qzd5f Qz8c3 Qzd60 Qzd64 Qzd6f Qz6a8 Qzd71 Qzdda Qz455 Qz319 Qz2f2.
Import Qz197 Qzcee Qzd14 Qz8e9 Qz8d7 Qzd13 Qzddb Qzde3 Qzde4 Qzcdb Qze1a Qze1b.
Import Qzddc Qzdf7 Qze1c Qzcda Qzcbf Qzde6 Qzdef Qzd66 Qze31 Qze32.
Import Qze3f Qz621 Qze41 Qzd0e Qzde Qzef6 Qz1283 Qz1284 Qzf01 Qz1285 Qzf1c.
Import Qz1286 Qzf18 Qze97 Qze99 Qz1287 Qz128a Qz1280 Qz127e Qzf19 Qz1282.
Import Qz1281 Qz1295 Qz1296 Qz1297 Qz1299 Qz12b4 Qz129a Qz12b3 Qz12b8 Qz12ba Qz12bb.
Import Qz4bf Qz4c4 Qzd3 Qz149 Qz3d2 Qz3b9 Qz6ff Qz4ef Qz415.
Import Qz16d Qz51 Qz50 Qz1c Qz42 Qz712 Qz1ca Qz1d2 Qz4d Qz5c.
Import Qz1cb Qz86c Qze4a Qz1d1 Qz56 Qz4ee Qz2c0 Qz1c7 Qz175 Qz3b5 Qz320 Qze4b.
Import Qze4c Qze4d Qzd81 Qzd80 Qz6f5 Qzd7b Qz14a Qz2c4 Qz49e Qz2c2 Qz3de.
Import Qze4e Qze49 Qz4e7 Qze4f Qzdbb Qzdb3 Qz4e8 Qz2b5 Qzf2 Qze91.
Import Qze43 Qze50 Qzf52 Qzf53 Qzf21 Qzdbc Qzf55 Qze96 Qzebc.



Import Qzf94 Qzf95.
Import Qz9a6 Qz12d1 Qz12dd Qz12da Qz12e2 Qz12bc Qz12de Qz12e7.


Import Qz12e9 Qz12cd.

Import Qzf62 Qzf26 Qzf61 Qzf65 Qz2c5.
Import Qzf66 Qzd78.
Import Qzf64 Qzf63.
Import Qzf69.
Import Qz54 Qz55.
Import Qzf6d Qz872.
Import Qzf6b Qze0 Qzf68.
Import Qzf6f Qz31e Qz479.
Import Qz17a Qzf74 Qz871 Qzf71 Qzf70 Qz17b Qz2c8 Qz8c.
Import Qzf6e Qzf75 Qz4f5 Qz1cc.
Import Qzf88 Qzf89 Qz158.

Import Qzf90 Qzf8b.
Import Qz679 Qze67 Qzf92 Qzf86 Qz150 Qz68.
Import Qzf93 Qzf91.
Import Qzf8a Qzf8c Qzf96.
Import Qz12eb Qz127b.
Import Qz105f Qz12fc Qz12ea.

Import Qz1c65 Qz12fd.
Import Qz12fe.
Import Qz187b.
Import Qz1da Qz10 Qzc Qz2c Qz1b0 Qze93 Qz1310 Qz165f Qz1a9 Qz1b3 Qz12c1.
Import Qzf44 Qzf Qz1b4 Qz1c66 Qzf46 Qz130e Qzf3d Qzf45.
Import Qz1cd5.
Import Qz1c17 Qz1cd6 Qz1305 Qze1 Qze3 Qz186f.
Import Qz1cd7 Qz1cda Qz702 Qzf73 Qz480 Qzfc.
Import Qz1cdb Qz1cdc Qz1cd3 Qzf57 Qz1300.
Import Qz1cdd Qz1ce1.
Import Qz1ce4 Qzf97 Qz12e8 Qz1cca.
Import Qz1ce9.
Import Qz1345 Qz1cea Qz450 Qzf0c Qz63 Qz3be.
Import Qz1959 Qz1ceb.
Import Qz1cec Qz133c Qz12d5.
Import Qz133d.
Import Qz1ced Qz8b1.
Import Qz133e Qz1cee Qz130f Qzf42 Qz895 Qz472 Qz2e5 Qz46f Qz40.
Import Qz1cf7.

Import Qz1c5c Qz1c5d Qz1c5f.
Import words alignment.
Import Ast HostMemory.
Import Qz1c49 Qz450 Qz44f Qz23 Qz12a0 Qz64 Qzbfc Qze3 Qz12ab Qzab5 Qzddd.

Import Qz5 Qz3 Qz81 Qz1e Qz18 Qz8c3 Qz6a4 Qz6a5 Qz676 Qz515 Qz159 Qz4f Qz54 Qz184 Qz1 Qz4a Qzd4.
Import Qz64a Qz5ae Qz50e Qz5b7 Qz640 Qz63e Qz5ad.
Import Qz16b Qz873 Qz874 Qz50 Qz5b2 Qz5b6 Qz189 Qz54b.
Import Qz679 Qz1c6 Qz384 Qz67 Qz15a Qz5b0.
Import Qz8d5 Qz672 Qz662 Qz17c Qz8d6.
Import Qz3ba Qz3b8 Qz8cc Qz8d7 Qz8d8 Qz3b7 Qz8c5.
Import Qz8dd Qz670 Qz66f.
Import Qz150 Qz173 Qzcde Qzaa1 Qz4f5 Qz55 Qze1 Qz2ac Qz16a Qza9f Qz3b5 Qzef Qz906.
Import Qzcdf Qzc01 Qz9d.
Import Qzceb Qzce5.
Import Qzded Qzad2.
Import Qzdee.
Import Qzddb Qzdef Qzdf0 Qzd64 Qz8f2.
Import Qzdf1 Qzd5d.
Import Qz127b Qz3e3 Qz5f8.
Import Qzf19 Qze97 Qzf76 Qzdf2 Qz158.
Import Qzc08 Qzd60 Qzeff Qze99.

Import Qzc06 Qzf83 Qzebc Qzd65.
Import Qz127c Qz127d.
Import Qz127e.
Import Qzef0 Qzed2 Qzefe Qzf79 Qzf84 Qzf7b Qzeed Qzc0c.
Import Qz1281 Qz6aa.
Import Qz1282.
Import Qz12ae.
Import Qz8b7.
Import Base.
Import panSem.

Import Qz12ac Qz129b Qz12ab.
Import Qzcc9 Qze78 Qz8e8 Qzc74 Qzab6.
Import Qz1c4a.


Import Qz8b8.
Import Qz957.
Import Qz5d5 Qzaff Qzb00 Qzaea.
Import Qze1 Qze0 Qz5bf Qz3ad Qz5c0 Qz317 Qz600 Qz5fa Qz5ff Qz382 Qz3b3 Qz3ab Qz333 Qz3ac ProtectedGlobal Qz6ac Qz628 Qz318.
Import Qz6ad Qz877 Qz330 Qz88f Qz7.
Import Qze3 Qz890 Qz8b9 Qz8d0 Qz4a6 Qz4a5 Qz4f9 Qz3b8 Qzf7 Qz2db.
Import Qz23 Qz453 Qz8d4 Qz6a4 Qz6a6 Qz64a Qz1e Qz874.
Import Qz8cb Qz8dd Qz676.
Import Qz8de.
Import Qz450 Qz8c Qz8ec Qz8eb.
Import Qz8f3 Qz8ea Qz32a Qz876 Qz8e6 Qz32b Qz7c5 Qz8f4 Qz362 Qz883 Qz44a Qz173 Qze6 Qz55.
Import Qz8fd Qz8fe Qz8ff Qz8f6.
Import Qzae4 Qzae5.
Import Qzb01 Qzae6.
Import Qzb02 Qzb03 Qzb1d Qzb5f Qzb9c Qzb1e Qzb5c Qzb5b Qz82c Qz908 Qz44f.
Import Qzb9d Qzba0.
Import Qz31b Qzc4a Qzc53.
Import Qzc55 Qzc7f Qzc80 Qzc75.
Import Qzc81 Qzc87 Qzc85 Qzc88 Qz624 Qz8f.
Import Qzcab Qzcac Qzc77 Qzc63 Qzc60 Qzfc Qz2e9 Qz4fa Qz4ff Qzc49 Qz63 Qz17c.
Import Qzcad Qz1c2 Qz8f5.
Import Qzcb0 Qzcaf Qz1c3 Qzcb3 Qzcb8.
Import Qzcb9 Qzd1f Qzd20 Qzd21 Qzd22 Qzd23.
Import Qzd45 Qzd43 Qzd41 Qzd46.
Import Qzd57 Qzd58 Qzcc1 Qzcc3 Qzcc2.
Import Qzc0b.
Import Qzd59 Qzcb7 Qzd5a Qzd4f Qzd52.
Import Qzc09 Qzd5b Qz5ad.
Import Qzd5c.
Import Qzd61.

Import Qzd66.


Import Qzf6e Qz2c8 Qzf6f Qzf71 Qz479.
Import Qzebd Qzec2 Qzf76 Qzeed Qz158 Qzd62 Qz4e8 Qz8b1.
Import Qzf7a Qzed2 Qze9c Qze96.
Import Qzed5 Qzf7c.
Import Qzef0 Qzf7d Qzf7b Qzf14 Qzf13 Qzf15 Qz54b.
Import Qzf83.


Import Qz67.

Import Qz1c6 Qz1 Qz18 Qz185e Qz2ac Qz81 Qz54.
Import Qz8d5.
Import Qz663 Qzc07 Qz662.
Import Qzd5e Qzd5d Qzd5f Qz8c3.
Import Qzd64 Qzd6f Qz6a8.
Import Qzd71.
Import Qzdf2 Qzd60.

Import Qzdf4.
Import Qzf0f Qz6f5.

Import Qzefe.
Import Qze19.
Import Qzdda Qz455 Qz31e Qz319 Qz2f2 Qz197 Qzc54 Qzcee Qzd14 Qz8e9 Qz8d7 Qzd13.
Import Qzddb.
Import Qzde3 Qzde4 Qzcdb.
Import Qze1a Qze1b Qzddc Qzdf7 Qzcda Qzcbf Qzcca Qzde6 Qzdef.
Import Qz679.
Import Qze31 Qzdf5 Qze32 Qze3f Qz621.
Import Qze41 Qzd0e Qzde Qzef6 Qzf0c Qz1283 Qz1284 Qzf01 Qz1285 Qzf1c Qz1286 Qzf18.
Import Qz8f2 Qz1287 Qz1280 Qz127e.
Import Qze1c.

Import Qz1296.
Import Qz12b4 Qz129a Qz12b3 Qz12b8.
Import Qz12ba Qz12bb Qz128a.
Import Qz12bc Qz1288 Qz12be Qzf79.
Import Qzeb2.
Import Qz5 Qz3 Qzf0d Qze98 Qz1710 Qz170f Qzc0c Qzd65 Qz8c5 Qz6aa Qz1270 Qz4a Qz184 Qzd4 Qze97 Qzc08 Qzc06 Qz6a5 Qz670 Qz159 Qz4f Qz675 Qz11ab.
Import Qz128b Qz128d Qz128c Qz1291 Qzebc.
Import Qz1299 Qz1298 Qz1282 Qz127c Qz12bf Qz1293 Qz1292 Qz1828 Qz1c4b Qz1c4c.
Import Qzf84 Qz1281 Qz1297 Qz185f Qz1295 Qzf19.
Import Qze99 Qzddd Qz1c4e Qz1c4f Qz1c4d.
Import extra.
Import Qz55 Qz56 Qz42 Qz378 Qz2ef Qz50 Qz4a Qz154 Qz384 Qz629 Qz74 Qz51.
Import Qz1c7 Qz600 Qz62f Qz5ff Qz62d Qz5d5 Qz330.
Import Qz631 Qz630 Qz628.
Import Qze3 Qz632 Qz645 Qz646 Qz640 Qz5ad Qz158 Qz189 Qz16b.
Import Qz647 Qz649 Qz648.
Import Qz64a Qz50e Qz607.
Import Qz5af Qz5ae Qz54b.
Import Qz64b.
Import Qz5b9.
Import Qz64d Qz515 Qz5b7.
Import Qz653 Qz652.
Import Qz654 Qz659.
Import Qz65a Qz672 Qz66f.
Import Qz673 Qz153 Qz662.
Import Qz674 Qz14e Qz521 Qz151 Qz527 Qz560 Qz585 Qz549 Qz535 Qz581 Qz51e.
Import Qz675 Qz676 Qz691 Qz68f Qz683 Qz68b.
Import Qz692 Qz679 Qz5ba Qz67a Qz693.
Import Qz6a4 Qz184.
Import Qz6a5.
Import Qz8c Qz6a6 Qz6a2 Qz6a3.
Import Qz6a7 Qz6a8 Qz6a9 Qz64c.
Import Qz6aa Qz677 Qzd4.
Import Qz8d1 Qz8d2.
Import Qz8d3 Qzfc Qz2e9 Qz88e Qz320 Qz41a Qz63 Qz76.
Import Qz8df Qz8eb Qz8d4 Qz6ad Qz44f Qz2ac Qz4a6.
Import Qz8ec Qzbe7 Qz624.
Import Qzcc5 Qz8bc Qz5bd Qz8db.
Import Qzcc6.
Import Qzcc7 Qz8e8 Qz8e9 Qzcc8 Qzab6.


Import Qzcc9 Qz129b.
Import Qz12ca Qz1c52 Qz1c53 Qz1c51 Qz1c4f Qz1c4d Qz185f Qz1c4e Qze99 Qzddd Qz1297 Qz1295.

Import Qze1b Qzdf5 Qzcee Qzd14 Qze2c Qzd0e Qz621 Qz670.
Import Qz12ad Qze97 Qz1281 Qz1280 Qz127e Qzf19.
Import Qz1282 Qz129a Qz12af Qz12b2.
Import Qz1c54 Qz185d Qz1c55 Qzf79.
Import Qz187b.
Import Qz5 Qz3 Qz4f Qz159 Qz150 Qz708 Qz5bb Qz389 Qz173.
Import Qz709 Qz4f8 Qze7 Qz64 Qz1c6 Qz3ab.
Import Qz17c Qzbfd Qzcbb Qzcbc Qzc49 Qz334.
Import Qzad2.
Import Qze1 Qz1e Qz450 Qz18 Qze3d Qz479.
Import Qz81 Qze0 Qz40 Qz67 Qz54 Qz1.
Import Qz1c57 Qz1c56 Qze3e Qz906 Qzab5 Qz1c50 Qz186f.
Import option.

Import Qz2b5 ProtectedGlobal Qz36d Qz1da Qz55 Qz10.
Import Qzbce Qz12c6 Qz12c5.
Import Qz4f Qz67 Qz5 Qz1.
Import Qz87 Qz4d Qz4e Qz2ef Qz334 Qz76 Qz18.
Import Qz3.
Import Qz335 Qz40 Qz88 Qz11c Qz7b.
Import Qz336 Qz337 Qz81 Qz369 Qz7e Qz2d7 Qz2b0 Qz7c Qz2b1 Qz207 Qzc Qz7f.
Import Qz365 Qz8f Qz175.
Import Qzd0 Qzdf Qz393.
Import alist.
Import panProps.
Import Qz64 Qz35d Qz364 Qz65 Qz2.
Import Qz394.
Import Qz395 Qz396.
Import Qz82 Qz7b Qz26 Qz1c5 Qz38b Qz55 Qz30a.

Import Qzc3 Qz399 Qz79 Qz398.
Import Qz39a Qz39c Qz39b Qz39d Qz39e.
Import Qz39f.
Import Qz3a0 Qz3a1 Qz3a2.
Import Qz3a3.
Import Qz3a4 Qz3a5 Qz35c Qz2b5.
Import Qz3a6 Qz3a9 Qz93.
Import Qz3e9 Qz3e8 Qz3ea Qz3eb Qze0 Qz30f Qz309.
Import Qz3ec Qz443 Qz446 Qz447.
Import Qz448 Qz449 Qz411 Qz440.
Import Qz44a Qz44d Qz44b Qz1e.


Import Qz455 Qz454 Qz5f9 Qz382.
Import Qz17a.
Import Qz2f2.
Import Qz319 Qz31a Qz31b Qz31c Qz31d.
Import Qz31e Qz2db Qz2f0 Qz2f1 Qz318.
Import Qz159 Qz601 Qz602 Qz607 Qz5be Qz606 Qz5bc.
Import Qz608 Qz44f Qz44e Qz453.
Import Qz77f Qz173 Qz3ab Qz41a Qz3ae Qz3ac.
Import Qz7c1 Qz8d4.
Import Qz8f6 Qz362 Qz170.
Import Qz3ad Qz333 Qz332 Qz8fe.
Import Qz1982 Qz189c Qz189f Qz1984.
Import Qz15b0 Qz1981 Qz1375 Qz1279 Qzf0d Qzddd.
Import Qz4f Qz2ef Qz19d2 Qz1b26.
Import Qz1011 Qz1b25.
Import Qz1b1d Qzf98 Qz1abc Qz1b1e Qze3 Qz49.

Import Qz7 Qz74d Qz74e Qz757.
Import Qz17c Qz159b Qz159a Qz159d Qzf07 Qzf0a Qz1b9.
Import Qz1b27 Qz1899 Qz188c Qz1b51.
Import Qz36e Qz12c7 Qzc54 Qz1c23.

Import Qzf34 Qzf36.
Import Qz11c7 Qz1ae7 Qz450 Qz23 Qz624 Qz625 Qz121d.
Import Qz1aef Qz4f5 Qz4bb Qz1c Qz1d2 Qz185 Qz1af2 Qz1af1.
Import Qz1892 Qze6a Qze68 Qz1af6.
Import Qzf33.
Import Qz1af5 Qz165f.
Import Qz1af8 Qz1afb Qz1595 Qz476.
Import Qz479.
Import Qz1afc Qz1aeb.
Import Qze6e Qz4c4 Qz17b ProtectedGlobal.
Import Qz1aec Qz1aed Qz4c6 Qz491.
Import Qz8c Qzed Qz744 Qzeb Qz1b3 Qz1b0 Qz1bd Qza1.
Import Qz1af0 Qz67 Qz4b5 Qzf09 Qzec.
Import Qz40.
Import Qz6e3.
Import Qz429 Qz1aee Qz190.
Import Qz1ae6 Qzf35 Qz1b07 Qz1ae8 Qz1af7 Qz60c.
Import Qz1b08 Qz1b09 Qz1b0a Qz1b06 Qz1b03 Qz1b05 Qz1895 Qz1aff Qz1889 Qz1577 Qz1576 Qz1580 Qz1582 Qze92.
Import Qz1b11 Qz1b16 Qz1b1a Qz1b1b Qz1ac0.
Import Qz5 Qz3 Qz1 Qzb Qzf99 Qz4a Qzd4 Qzde Qz18 Qze9 Qzea Qz127b Qze6f Qz6f5 Qz3c3 Qz63 Qze93 Qz2c2 Qz4d Qz68 Qz18e Qz50 Qz8b1.
Import Qz189e Qz1893 Qz188f Qz188b Qz1881 Qz188a Qz1597 Qz2ec.
Import Qz12c1 Qz9d Qz3b9.
Import Qz1b12 Qzfc1 Qz1ada Qzfc0 Qz81 Qze1 Qz2ac Qzd7b Qz51 Qz3d2 Qzd3 Qz149.
Import Qz1b13 Qz1b14.
Import Qz1b15 Qz165e Qz14f9.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Submission.
Import Qz1f0 Qz1f1 Qz1f7 Qz3e1 Qz14ef Qz19d6 Qz19ea Qz8a8 Qz186d Qz84c Qz208 Qz8a7 Qz85b Qz854.
Import Qz1a95 Qz19fb Qz19fe Qz1454 Qzcb8.
Import Qz1a97.

Import Qz1aa3.
Import Qz1e Qzd4 Qz8af Qz899 Qz8b2 Qz321 Qz1da Qze1 Qze3 Qz895 Qz1b4 Qz2e5 Qzc Qz10 Qzf Qz4e8 Qz8b4 Qz703 Qz54 Qz1c6 Qz8f Qz173.
Import Qzf02 Qz1a9 Qze6a Qz2ac Qz472 Qz1b3 Qz46f Qz40 Qzf03 Qz55 Qz2c Qze6b.
Import Qzf3b Qzf3d Qzf39 Qzf44 Qzf42 Qzf2e Qze93.
Import Qzf45.
Import Qz31f Qz32a Qz327 Qz330 Qzf46.
Import Qzf47.
Import Qz318 Qz3b8 Qz3b7 Qzf48 Qz325 Qz326 Qzf49 Qz4ff.
Import Qzf4a Qzf4b Qzef6 Qzef5.
Import Qz46d Qz1af Qz1b0.
Import Qzf51 Qzf4e Qz64f Qz64e Qz629 Qzf4f Qz17c Qz3e4.
Import Qz187f Qz499 Qz467 Qz1c7 Qze50.
Import Qzf50 Qz6f8 Qz8ad Qz45a Qz5d5.


Import Qz1aae.
Import Qz1ab1 Qz1ab2 Qz23 Qz450 Qzc85.
Import Qz1ab3 Qz152b.
Import Qz1ab5 Qz1ab9.
Import Qz1aba Qz1abb Qz1abe Qzf98 Qzfa2 Qz1abd Qz63 Qz2c0.
Import Qz1abf Qz1ac2.
Import Qz1ac3 Qz1ac7 Qz165e Qz473 Qz479 Qz31e.
Import Qz1aa2 Qz1ab4 Qz1ac9.
Import Qz4f5 Qz4f6 Qze6c Qze71 Qze73 Qze6f Qz2b5 Qze72 ProtectedGlobal Qz2c2.
Import Qz3 Qz5 Qz81 Qzde Qz4a Qz1 Qzf26 Qz17d Qz4f2 Qz127b Qzf21 Qz8b1 Qz18.
Import Qz165f Qzf28 Qz1aca Qz1acb Qz1ac1 Qz1ac0 Qz12d4 Qz12d2 Qz12c1.
Import Qz1acc Qz1017 Qz120 Qzdb Qz1acd Qz1ad9 Qzfbb Qz1c Qz1595 Qz8c Qz3d2 Qz149 Qzd7b Qzd3 Qz47f Qzed Qzec Qz4b5 Qz1593 Qz476 Qzfc1 Qz1ada Qzf9a Qz6f5 Qzfb0.
Import Qz1011 Qz1010 Qz61c.
Import Qz1b1c Qzfd Qz16a Qz1b1f Qz1ade Qz1adc.
Import Qz1abc Qz1b1d Qz1b16 Qz49 Qz18e Qz1ae2.
Import Qz1af8 Qz1af5 Qz1b08 Qz188c Qz189c Qz1375 Qz1376 Qz1867 Qz1372 Qz1377 Qz136f Qz1981 Qz189f Qz1899 Qz1374.
Import Qzd60 Qze97 Qzd65 Qze99 Qzdef Qz8f2 Qz9d Qzc01.
Import Qz165b.
Import Qz1aaf Qz670 Qz6a8 Qzf0d Qz1b11 Qz1b10.
Import Qz1b1e.
Import list.
Import Qz1b20 Qz4f2 Qz1b21 Qz1b22 Qz1b23 Qz1b24.
Import Qz1312 Qz188a Qz479.
Import Qz1afe Qz15af Qz189f Qz1899.

Import Qz188c Qz189c Qz1867.
Import Qza Qz1a Qz2e Qz2f Qz7 Qz9 Qz4 Qz19.
Import Qz77 Qz28 Qz20 Qz21 Qz27 Qz38 Qz37.
Import Qz83 Qz7f Qzc8.



Import Qzd2.


Import Qz9f Qz73.

Import Qz2c3 Qz2c0 Qz1bf.


Import Qz6b3 Qz6b4.

Import Qz6bd.
Import Qz2bd Qz6af Qz6b0.
Import Qz2be Qz1274 Qzd7a Qz6b2 Qz6ae Qz60f ProtectedGlobal.


Import Qz60e Qz717 Qz611.
Import Qzd3 Qz4e8 Qz706.
Import Qz6bc Qz6bb Qz6c4 Qz2bf Qz2b6.
Import Qz1276.
Import Qz1275 Qz1278 Qz1277.
Import Qz127a Qz136b Qz718 Qz6b1 Qz134e Qz1044.
Import Qz1368 Qz1352 Qz1350.
Import Qz76 Qz334 Qz335 Qz64c.
Import Qz1370 Qz1363 Qz6c0 Qz1270.

Import Qz710 Qz1371.
Import Qz1128.
Import Qz1372 Qz134f Qz1373.

Import Qz136e Qz1374.
Import Qzd57 Qzd52 Qzdcd Qz2ac Qzd5d Qzf19 Qzdd3.
Import Qze99 Qz6a8 Qzd5b Qzc06.
Import Qze96.
Import Qz1395 Qz1321.
Import Qz1896 Qz1323 Qz1273 Qz135f.
Import Qz1784 Qz148 Qz1b3 Qz3ab.
Import Qz136c Qz1279 Qz1369.
Import Qz133e.
Import Qz1828 Qz170f.
Import Qz136f.
Import Qzdbc Qz2c4 Qz2b5 Qz6f5 Qz2c2.
Import Qze86 Qz2c5 Qz10ff Qz18a0 Qz55.
Import Qz18a1 Qze63 Qz3c8 Qz3db Qz3c9 Qz3dc Qz473 Qz1980 Qz18ac Qz17c Qz8b3 Qz3e4.
Import Qz15b0 Qzddd.
Import Qz18ba Qz18b9 Qz3de.
Import Qz1866.
Import Qz1432 Qzf0d.
Import Qz157 Qz167 Qz12f Qz14a.
Import Qz154 Qz156 Qz152 Qz150 Qz1c Qz86 Qz9d.
Import Qz155 Qz9e Qz169 Qz16b Qz16c.
Import Qz16d.
Import Qz17e Qz183.
Import Qz14e.
Import Qz186.
Import Qz187 Qz188.
Import Qz189.
Import Qz500.
Import Qz501 Qz166 Qz16a Qz158 Qz14b.
Import Qz514.
Import Qz50f Qz5b1 Qz5b0.
Import Qz52d Qz153 Qz6b8 Qz6b7 Qz3b5.
Import Qz6b9 Qz6b6 Qz569 Qz378.
Import Qz1c5a Qz1c23 Qz1b08 Qz1377 Qz1375 Qz1981 Qz1b0b Qz1376 Qz6ba.
Import Qz1 Qz4d Qz67 Qzdd Qz8f Qzef Qzd0 Qza1 Qzf0 Qz2c.
Import Qzf1.
Import Qz4c Qz42 Qzf2.
Import Qzf3 Qz51 Qz50 Qzd1 Qzf4 Qz5c Qzf5 Qzde.
Import Qzf6 Qzdb Qz122.
Import MessageFields Qz4e Qz4a Qz40.
Import Qz1cf Qz1d0.
Import Qz2b7 Qz2b8.


Import Qz197.
Import Qz2df Qz2e0 Qz2e1.
Import Qz2ee.
Import Qzd65 Qz6aa Qzd4 Qzef0 Qz1282 Qz1281 Qz184 Qzc0c Qz54 Qzed2 Qz6a4 Qze97 Qz670 Qzc08 Qz6a5 Qz159 Qzd60 Qz8c5 Qzeed Qzebc.
Import Qz1c59 Qz1c4e Qz1c58 Qz2ef Qzbfc Qz129a Qz12bc.
Import Qzf27 Qze93.
Import Qzed Qzec Qz4b5.

Import Qz23 Qz1e Qz165f Qz130c Qz1af Qze05 Qz48f Qz1bf0 Qz3d2.
Import Qz68 Qz44f Qz5d5 Qz330 Qz63.
Import Qz1300 Qz1304.
Import Qz1cb Qz178 Qzf9 Qz177 Qz176 Qzfc Qz3 Qze0 Qzc Qz10 Qz11 Qz18 Qzc7 Qz80 Qzcf Qz106.
Import Qz5 Qz1cc Qz81 Qzf7 Qz1c7.

Import Qz1bec Qz1bed Qz1c19 Qz1c1b Qz1c1d Qz1c1e Qz1b26.
Import Qz1c5b Qz1cf8 Qz1305 Qz1bf1 Qz1b51 Qz1c1f Qz186f.
Import Qzf46 Qz12d4 Qz12d2 Qze70 Qz8c.
Import Qz12d5 Qz12d7.
Import Qz12d9 Qz4f.
Import Qz12da.
Import Qz133c Qzf28 Qzf26 Qz895 Qzf3b Qzf39 Qzf21.
Import Qz133d Qz1310 Qz130e Qz12fe Qz130f Qzf3d Qzf42.
Open Scope N_scope.
Import Qz133e.
Local Opaque guest_table guestAst evaluate dispatcher.

(* The SELFBALANCE entry facts kept visible, scoped to the actual handler entry. *)



(* simple_post at a joint-live iteration: SELFBALANCE by selfbalance_rj, the other simple ops by their writer callbacks. *)



(* The joint consumer with SELFBALANCE discharged end to end; the other simple ops keep their writer callbacks. *)



Import Qz1899 Qz1300.
(* The scratch pointer of an executing frame lies between scratchStart and the frame record. *)
Lemma executing_scratch_ptr {F}(s:state 64 F) ev rec:
executing_stack_state s ev rec ->exists sp,FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) /\scratchStart<=w2n sp /\w2n sp<=w2n rec.
Proof.
intros((_ & _ & _ & base & height & cap & fp & top & _ & _ & _ & _ & _ & _ & _ & T & _ & Low & Gap & _) & (b & c & top' & _ & _ & T' & Below & _) & _).
rewrite T in T';injection T' as <-.
exists top;split;[exact T|lia].
Qed.

(* SELFBALANCE end to end without a scratch-pointer premise; the target is low, high, or has a lookup_key at the getter entry. *)
Theorem selfbalance_rj2 input ctxt s0 k h t r lower root stack ev rec tail l bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qz8b7.builder_region)msg fence first cm target:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start(function_body guestFn_op_selfbalance)h ->
nested_frames root stack((ev,rec)::tail) ->
w2n cm+40<=scratchStart ->gas_cell h ev 112=Word cm ->gas_cell h cm 32=Word target ->
rj_inv h ev rec tail l bs tx msg fence first h ->
indexed_stack_state h ev rec bs pl rows n bo arr tx log builder msg fence first ->w2n sponge_frontier<=w2n bs ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
(w2n target+20<=w2n bs \/(w2n heap_limit<=w2n target /\w2n target+20<=dimword 64) \/
forall en,reached(function_body guestFn_op_selfbalance)h(function_body guestFn_get_account)en ->lookup_key en bs tx target) ->
evaluate(function_body guestFn_op_selfbalance,h)=(r,t) ->finish_or_error r ->lower<=clock t ->
rj_inv h ev rec tail l bs tx msg fence first t.
Proof.
intros D start Root N Lim Ptr Target Live IS Sponge U P TK Run Good Low.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 Root)as Ms.
destruct(nested_frame_geometry _ _ _ N)as((Fr & _ & _) & _).
pose proof Run as Run0.
rewrite balance_shape in Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(balance_fee,h))as[[o|]mid]eqn:Fee in Run.
{ injection Run as <- <-;apply(checked_stack_keep h mid h root stack ev rec tail l bs tx msg fence first balance_fee 2 _ eq_refl Ms N Live Fee);destruct o;exact Good || contradiction. }
pose proof(checked_stack_keep h mid h root stack ev rec tail l bs tx msg fence first balance_fee 2 _ eq_refl Ms N Live Fee Logic.I)as Lmid.
pose proof(indexed_stack_phrase_flow balance_fee h mid ev rec 2 None bs pl rows n bo arr tx log builder msg fence first eq_refl Ms Fr IS Fee Logic.I)as ISm.
assert(Mm:=mapped_preserved _ _ _ _ Fee Ms).
pose proof(proj1(proj1(proj1(proj1 Live))))as Ev.
pose proof(proj1(proj1(proj1(proj1 Lmid))))as Em.
assert(PtrM:gas_cell mid ev 112=Word cm).
{ unfold gas_cell;rewrite(balance_fee_word h mid ev None _ Ms Ev);[exact Ptr| |exact Fee].
intros j J Bad;assert(j<=184 /\j<>112)by(destruct J as[<-|[<-|[<-|[<-|[]]]]];lia).
apply(f_equal w2n)in Bad;pose proof(proj1(proj2 Fr))as Top;change(w2n ev+280<=2965299200)in Top;rewrite !frame_slot_offset in Bad by(change(dimword 64)with 18446744073709551616;lia);lia. }
assert(TM:gas_cell mid cm 32=Word target).
{ unfold gas_cell;rewrite(balance_fee_word h mid ev None _ Ms Ev);[exact Target| |exact Fee].
intros j J Bad;assert(j<=184)by(destruct J as[<-|[<-|[<-|[<-|[]]]]];lia).
apply(f_equal w2n)in Bad;pose proof(proj1(proj2 Fr))as Top;change(w2n ev+280<=2965299200)in Top;change(w2n cm+40<=2952790016)in Lim;pose proof(proj1 Fr)as BaseFr;change(2952790016<=w2n ev)in BaseFr;rewrite !frame_slot_offset in Bad by(change(dimword 64)with 18446744073709551616;lia);lia. }
set(q:=DecCall(strlit "a")One(strlit "get_account")[balance_target]balance_tail)in *.
assert(At:reached(function_body guestFn_op_selfbalance)h q mid)by(rewrite balance_shape;eapply reached_child;[exact(reached_root _ _)|exact(seq_right_run _ _ _ _ Fee)]).
unfold q in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
destruct(extra.OPT_MMAP(eval mid)[balance_target])as[vs|]eqn:Args in Run;[|injection Run as <- <-;contradiction].
pose proof(balance_input mid ev cm target vs Mm Fr Em PtrM TM Args)as ->.
assert(Fn:FLOOKUP guest_table(strlit "get_account")=Some([(strlit "addr",One)],(function_body guestFn_get_account,One)))by(vm_compute;reflexivity).
assert(Look:lookup_code(panSem.code mid)(strlit "get_account")[ValWord target]=Some(function_body guestFn_get_account,((FEMPTY |+ (strlit "addr",ValWord target)),One)))by(rewrite(proj1 Mm);unfold lookup_code;rewrite Fn;match goal with |-context[bool_decide ?Q]=>assert(B:bool_decide Q=true)by(apply bool_decide_spec;repeat constructor);rewrite B end;reflexivity).
rewrite Look in Run;destruct(clock mid=?0)eqn:Tick;[injection Run as <- <-;contradiction|];apply N.eqb_neq in Tick;rewrite fix_clock_evaluate in Run.
set(en:=set_locals (FEMPTY |+ (strlit "addr",ValWord target))(dec_clock mid)).
assert(Enter:Qz81.entry_call mid(strlit "get_account")[balance_target](function_body guestFn_get_account)(FEMPTY |+ (strlit "addr",ValWord target))One)by(exists[ValWord target];auto).
assert(GetAt:reached(function_body guestFn_op_selfbalance)h(function_body guestFn_get_account)en)by(eapply reached_child;[exact At|exact(bound_run _ _ _ _ _ _ _ _ _ Enter)]).
change(evaluate(function_body guestFn_get_account,set_locals (FEMPTY |+ (strlit "addr",ValWord target))(dec_clock mid)))with(evaluate(function_body guestFn_get_account,en))in Run.
destruct(evaluate(function_body guestFn_get_account,en))as[[res|]z]eqn:Body in Run;[destruct res as[| | | |v|tag ex|evt]|];try solve[injection Run as <- <-;contradiction].
- destruct(_ && _)%bool in Run;[|injection Run as <- <-;contradiction].
pose proof(indexed_stack_transfer mid en ev rec bs pl rows n bo arr tx log builder msg fence first eq_refl ISm)as ISe.
pose proof(rj_frame mid en h root stack ev rec tail l bs tx msg fence first N eq_refl Lmid)as Ien.
destruct(executing_scratch_ptr en ev rec(proj1(proj1 Ien)))as(sp & Spen & SpLo & SpRec).
assert(Key:lookup_key en bs tx target).
{ destruct TK as[Lo|[(Hi & Fit)|Gen]].
- exact(low_lookup_key en bs pl rows n bo arr tx log builder msg fence first target(proj1(proj2 ISe))Lo).
- left;exact(conj Hi Fit).
- exact(Gen en GetAt). }
destruct(key_facts_of_lookup en bs tx target(proj2(proj2(proj1(proj2 ISe))))Key)as(Kp & Kb).
assert(Ka:has_word en(strlit "addr")target)by(unfold has_word,en;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ GetAt Run0 Body)as Tz.
pose proof(get_account_rj_k input ctxt s0 k en z v lower h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first sp D
(Qze3.reached_trans _ _ _ _ _ _ Root GetAt) U P Body ltac:(lia) N Ien(proj1(proj1(proj2 ISe)))Sponge target Kp Kb Ka Spen SpLo SpRec)as Lz.
lazymatch type of Run with context[evaluate(balance_tail,?st)]=>set(last:=st)in Run end.
destruct(evaluate(balance_tail,last))as[o fin]eqn:Tl in Run;injection Run as <- <-.
refine(rj_frame fin _ h root stack ev rec tail l bs tx msg fence first N _ _);[reflexivity|].
apply(checked_stack_keep last fin h root stack ev rec tail l bs tx msg fence first balance_tail 3 o eq_refl(mapped_preserved _ _ _ _ Body Mm)N
(rj_frame z last h root stack ev rec tail l bs tx msg fence first N eq_refl Lz)Tl).
destruct o as[[| | | |val|tag ex|evt]|];exact Good || contradiction.
- injection Run as <- <-;change(tag=strlit "EvmErr")in Good;subst tag;exfalso.
rewrite(proj1 Mm)in Look;exact(no_dispatch_nonfee_error (strlit "get_account") eq_refl _ _ _ _ Look en z ex (proj1 Mm) Body).
Qed.

(* The shrunk SELFBALANCE entry facts: current message and target fields, and a low/high/lookup-key target. *)






(* The joint consumer with the shrunk SELFBALANCE entry. *)
End Qz1cf9.

Module Qz1cfa.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz81 Qz1e Qz18 Qz8c3 Qz6a4 Qz6a5 Qz676 Qz515 Qz159 Qz4f Qz54 Qz184 Qz1 Qz670 Qz672 Qz4a Qzd4.
Import Qz64a Qz5ae Qz50e Qz66f Qz5b7 Qz640 Qz63e Qz5ad.
Import Qz16b Qz158 Qz873 Qz874 Qz50 Qz5b2 Qz5b6 Qz5b0 Qz189 Qz54b.
Import lemmas.
Import Qz679 Qz1c6 Qz384 Qz67 Qz15a Qz5b0.
Import panLang.
Import Qz8d5 Qz672 Qz662 Qz17c Qz8d6.
Import Parameters.
Import alignment.
Import Qz3ba Qz3b8 Qz8cc Qz8d7 Qz8d8 Qz3b7 Qz8c5.
Import Qz8dd Qz670 Qz66f.
Import Qz150 Qz173 Qzcde Qzaa1 Qz4f5 Qz55 Qze1 Qz2ac Qz16a Qza9f Qz3b5 Qzef Qz906.
Import Qzcdf Qzc01 Qz9d.
Import Qzceb Qzce5.
Import Qzded Qzad2.
Import Qzdee.
Import Qzddb Qzdef Qzdf0 Qzd64 Qz8f2.
Import Qzdf1 Qzd5d.
Import Qz127b Qz3e3 Qz5f8.
Import Qzf19 Qze97 Qzf76 Qzdf2 Qz158.
Import Qzc08 Qzd60 Qzeff Qze99.

Import Qzc06 Qzf83 Qzebc Qzd65.
Import Qz127c Qz127d.
Import Qz127e.
Import Qzef0 Qzed2 Qzefe Qzf79 Qzf84 Qzf7b Qzeed Qzc0c.
Import Qz1281 Qz6aa.
Import Qz1282.
Import Qz12ae.
Import Qz8b7.
Import Base.
Import words alignment.
Import panSem.
Import Qzd65 Qz6aa Qz6a8 Qzd5d Qze99 Qze97 Qz670 Qzc08 Qz6a5 Qz159 Qzd60 Qz8c5 Qz4f.
Import SourceSemantics Parameters.
Import Qz8d7 Qz2f2 Qz17c Qz450 Qz44f Qz23 Qz197 Qz31b Qz12ac Qz455 Qz18 Qz8e9 Qz5d5 Qze1 Qz31e Qz81 Qzc54 Qz129b Qze97 Qz5 Qz12ab Qz1e Qz159 Qzd6f Qzdda Qzcee Qz4f Qzd14.
Import Qz670.
Import SourceSemantics.
Import Qzcc9 Qz8d7 Qzd13 Qz8e9 Qze78 Qz8e8 Qzc74 Qzab6.
Import Qz1c4a.
Import Qz6a8.
Import Qzd5d.
Import Qz8b8.
Import Qz957.
Import Qz5d5 Qzaff Qzb00 Qzaea.
Import Qz5 Qz3 Qz81 Qze1 Qze0 Qz5bf Qz3ad Qz5c0 Qz317 Qz600 Qz5fa Qz5ff Qz382 Qz3b3 Qz3ab Qz333 Qz3ac ProtectedGlobal Qz6ac Qz628 Qz318.
Import Qz6ad Qz877 Qz330 Qz88f Qz7 Qz18.
Import Qze3 Qz890 Qz8b9 Qz8d0 Qz4a6 Qz4a5 Qz4f9 Qz3b8 Qzf7 Qz159 Qz4f Qz31e Qz2db.
Import Qz23 Qz453 Qz8d4 Qz6aa Qz6a4 Qz6a6 Qz6a5 Qz184 Qz64a Qz1e Qz874.
Import Qz8cb Qz8dd Qz676.
Import Qz8de.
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
Import Qzd59 Qzc08 Qzcca Qzcb7 Qzd5a Qzd4f Qzd52.
Import Qzc09 Qz8c5 Qzd5b Qz5ad Qzc06.
Import Qzd5c Qzd5e Qzd60.
Import Qzd61 Qzd62 Qzc0c Qzd64.
Import Qzd65.
Import Qzd66.
Import Qz670 Qze97 Qze96 Qze98.
Import Qzddd.
Import Ast HostMemory.
Import Qz1c49 Qz1c6 Qz3 Qz1 Qz450 Qz44f Qz23 Qz12a0 Qz18 Qz2ac Qz64 Qzf19 Qz54 Qz55 Qz81 Qzbfc Qz906 Qze3 Qze99 Qze97 Qz5 Qz12ab Qzab5 Qz1e Qz159 Qzddd Qz4f Qz173.
Import asm.
Import Qzc Qz10 Qz4bf Qz4c4 Qz8c Qz7.
Import Qzd3 Qz149 Qz3b9 Qz6ff Qz4ef.
Import Qz415 Qz16d Qz51 Qz50 Qz68 Qz1c Qz42.
Import Qz712 Qz1ca Qz1d2 Qz4d Qz8f Qz5c Qz1cb.
Import Qz86c Qz1d1 Qz2e9 Qz56 Qz4ee Qz2c0 Qz3d2 Qzf7 Qz1c7 Qz175 Qz3b5 Qz320 Qze4b Qz173.
Import Qze4c.
Import Qze4d Qzd81 Qzd80 Qze1 Qze3 Qz63 Qzd7b Qz14a Qz23 Qz2c4 Qz49e Qz2c2 Qze4a Qz1e Qz3de.
Import Qze4e Qze49.
Import Qz4e7 Qze4f Qzdbb Qzdb3.
Import Qz2b5 Qzf2 Qze91 Qze43 Qze93 Qze50 Qzf52 Qzf53 Qzf21 Qzdbc Qzf55 Qz17c ProtectedGlobal.
Import Qzf62 Qzf26 Qzf61 Qzf65 Qz2c5.
Import Qzf66 Qzd78.
Import Qzf64 Qzf63 Qzf45.
Import Qzf69.
Import Qz55.
Import Qzf6d Qz872 Qz480.
Import Qzf6b Qzf57 Qz1cc Qze0 Qzfc Qzf68.
Import Qzf6e Qz2c8 Qzf6f Qzf71 Qz479.
Import Qzebd Qzec2 Qzf76 Qzeed Qz158 Qzd62 Qz4e8 Qz8b1.
Import Qzf7a Qzed2 Qze9c Qze96 Qzc0c.
Import Qzed5 Qzf7c.
Import Qzef0 Qzf7d Qzf7b Qzf14 Qzf13 Qzf15 Qz54b.
Import Qzf83.


Import Qz6aa Qzd4 Qz4a Qz184 Qz67 Qzc08 Qz159 Qz8c5 Qzebc.
Import Qzf84.
Import Qz1c6 Qz3 Qz1 Qz18 Qz185e Qz2ac Qz81 Qz54 Qz5 Qz6a5 Qz4f.
Import Qz8d5.
Import Qzc06 Qz663 Qzc07 Qz662 Qz670.
Import Qzd5e Qzd5d Qzd5f Qz8c3.
Import Qzd64 Qzd6f Qz6a8.
Import Qzd71.
Import Qzdf2 Qzd60.

Import Qzdf4.
Import Qzf0f Qz6f5.
Import Qz1298.
Import Qzefe Qz128d Qz1291.
Import Qze19 Qzd65.
Import Qzdda Qz455 Qz31e Qz319 Qz2f2 Qz197 Qzc54 Qzcee Qzd14 Qz8e9 Qz8d7 Qzd13.
Import Qzddb.
Import Qzde3 Qzde4 Qzcdb.
Import Qze1a Qze1b Qzddc Qzdf7 Qzcda Qzcbf Qzcca Qzde6 Qzdef.
Import Qz679.
Import Qze31 Qzdf5 Qze32 Qze3f Qz621.
Import Qze41 Qzd0e Qzde Qzef6 Qzf0c Qz1283 Qz1284 Qzf01 Qz1285 Qzf1c Qz1286 Qzf18.
Import Qze97 Qze99 Qz8f2 Qz1287 Qz1280 Qz127e Qzf19.
Import Qz1282 Qze1c.
Import Qz1281 Qz1295.
Import Qz1296 Qz1297 Qz1299.
Import Qz12b4 Qz129a Qz12b3 Qz12b8.
Import Qz12ba Qz12bb Qz128a.
Import Qz12bc Qz1288 Qz12be Qzf79.
Import Qz1293 Qz128c Qz128b Qzeb2.
Import Parameters SourceSemantics.
Import Qz5 Qz3 Qzf0d Qze98 Qz1710 Qz170f Qzc0c Qzd65 Qz8c5 Qz6aa Qz1270 Qz4a Qz184 Qzd4 Qze97 Qzc08 Qzc06 Qz6a5 Qz670 Qz159 Qz4f Qz675 Qz11ab.
Import Qz128b Qz128d Qz128c Qz1291 Qzebc.
Import Qz1299 Qz1298 Qz1282 Qz127c Qz12bf Qz1293 Qz1292 Qz1828 Qz1c4b Qz1c4c.
Import Qzf84 Qz1281 Qz1297 Qz185f Qz1295 Qzf19.
Import Qze99 Qzddd Qz1c4e Qz1c4f Qz1c4d.
Import extra.
Import Qz55 Qz56 Qz42 Qz378 Qz2ef Qz50 Qz4a Qz154 Qz384 Qz629 Qz74 Qz51.
Import Qz1c7 Qz600 Qz62f Qz5ff Qz62d Qz5d5 Qz330.
Import Qz631 Qz630 Qz628.
Import Qze3 Qz632 Qz645 Qz646 Qz640 Qz5ad Qz158 Qz189 Qz16b.
Import Qz647 Qz649 Qz648.
Import Qz64a Qz50e Qz607.
Import Qz5af Qz5ae Qz54b.
Import Qz64b.
Import Qz5b9.
Import Qz64d Qz515 Qz5b7.
Import Qz653 Qz652.
Import Qz654 Qz659.
Import Qz65a Qz672 Qz66f.
Import Qz673 Qz153 Qz662.
Import Qz674 Qz14e Qz521 Qz151 Qz527 Qz560 Qz585 Qz549 Qz535 Qz581 Qz51e.
Import Qz675 Qz676 Qz691 Qz68f Qz683 Qz68b.
Import Qz692 Qz679 Qz5ba Qz67a Qz693.
Import Qz6a4 Qz184.
Import Qz6a5.
Import Qz8c Qz6a6 Qz6a2 Qz6a3.
Import Qz6a7 Qz6a8 Qz6a9 Qz64c.
Import Qz6aa Qz677 Qzd4.
Import Qz8d1 Qz8d2.
Import Qz8d3 Qzfc Qz2e9 Qz88e Qz320 Qz41a Qz63 Qz76.
Import Qz8df Qz8eb Qz8d4 Qz6ad Qz44f Qz2ac Qz4a6.
Import Qz8ec Qzbe7 Qz624.
Import Qzcc5 Qz8bc Qz5bd Qz8db.
Import Qzcc6.
Import Qzcc7 Qz8e8 Qz8e9 Qzcc8 Qzab6.


Import Qzcc9 Qz129b.
Import Qz12ca Qz1c52 Qz1c53 Qz1c51 Qz1c4f Qz1c4d Qz185f Qz1c4e Qze99 Qzddd Qz1297 Qz1295.

Import Qze1b Qzdf5 Qzcee Qzd14 Qze2c Qzd0e Qz621 Qz670.
Import Qz12ad Qze97 Qz1281 Qz1280 Qz127e Qzf19.
Import Qz1282 Qz129a Qz12af Qz12b2.
Import Qz1c54 Qz185d Qz1c55 Qzf79.
Import Qz187b.
Import Qz5 Qz3 Qz4f Qz159 Qz150 Qz708 Qz5bb Qz389 Qz173.
Import Qz709 Qz4f8 Qze7 Qz64 Qz1c6 Qz3ab.
Import Qz17c Qzbfd Qzcbb Qzcbc Qzc49 Qz334.
Import Qzad2.
Import Qze1 Qz1e Qz450 Qz18 Qze3d Qz479.
Import Qz81 Qze0 Qz40 Qz67 Qz54 Qz1.
Import Qz1c57 Qz1c56 Qze3e Qz906 Qzab5 Qz1c50 Qz186f.
Import option.

Import Qz2b5 ProtectedGlobal Qz36d Qz1da Qz55 Qz10.
Import Qzbce Qz12c6 Qz12c5.
Import Qz4f Qz67 Qz5 Qz1.
Import Qz87 Qz4d Qz4e Qz2ef Qz334 Qz76 Qz18.
Import Qz3.
Import Qz335 Qz40 Qz88 Qz11c Qz7b.
Import Qz336 Qz337 Qz81 Qz369 Qz7e Qz2d7 Qz2b0 Qz7c Qz2b1 Qz207 Qzc Qz7f.
Import Qz365 Qz8f Qz175.
Import Qzd0 Qzdf Qz393.
Import Qz42.
Import alist.
Import panProps.
Import Qz64 Qz35d Qz364 Qz65 Qz2.
Import Qz394.
Import Qz395 Qz396.
Import Qz82 Qz7 Qz7b Qz26 Qz1c5 Qz38b Qz55 Qz30a.

Import Qzc3 Qz399 Qz79 Qz398.
Import Qz39a Qz39c Qz39b Qz39d Qz39e.
Import Qz39f.
Import Qz3a0 Qz3a1 Qz3a2.
Import Qz3a3.
Import Qz3a4 Qz3a5 Qz35c Qz2b5.
Import Qz3a6 Qz3a9 Qz93.
Import Qz3e9 Qz3e8 Qz3ea Qz3eb Qze0 Qz30f Qz309 Qz63.
Import Qz3ec Qz443 Qz446 Qz447.
Import Qz448 Qz449 Qz411 Qz440.
Import Qz44a Qz44d Qz44b Qz1e Qz23 Qz450.


Import Qz455 Qz454 Qz5f9 Qz382.
Import Qz17a Qze1 Qz17b ProtectedGlobal.
Import Qz17c Qz2f2.
Import Qz319 Qz31a Qz31b Qz31c Qz31d.
Import Qz31e Qz2db Qz2f0 Qz2f1 Qz318.
Import Qze3 Qz601 Qz602 Qz607 Qz5be Qz606 Qz5bc.
Import Qz608 Qz44f Qz44e Qz453.
Import Qz77f Qz173 Qz41a Qz3ae Qz3ac.
Import Qz7c1 Qz8d4.
Import Qz8f6 Qz362 Qz170.
Import Qz3ad Qz333 Qz332 Qz8fe.
Import Qzd0 Qza1 Qz67 Qz20 Qz14a Qz42.
Import Qz19 Qzf0.
Import Qz14c Qzf4 Qzd1.
Import Qz14d Qz41.


Import Qz160.
Import Qz14f Qz7f Qzf Qzc Qz10 Qz73.
Import Qz161 Qz81 Qz162.

Import Qzf2.
Import Qz562 Qz561 Qz51e.
Import Qz159 Qz5b8 Qz4f Qz167 Qz16c Qz156 Qz9d Qz50 Qz51 Qz8c Qz1 Qz8f Qzde Qz16a Qz86 Qz184 Qz670 Qzd4 Qz68 Qz4a Qz152 Qz4d Qz40 Qz5 Qz3 Qz2f5 Qz1270 Qz6c8 Qz151 Qz14e.
Import Qz169 Qz155 Qz639 Qz17e Qz1c Qz6cc.
Import Qz63a Qz502 Qz594 Qz504 Qz6b7 Qz6b6 Qz6b8 Qz6be Qz183 Qz186 Qz6c3 Qz505 Qz150 Qz554 Qz16b Qz18 Qz153 Qz58c Qz584 Qz18c Qz17f Qz182 Qz53d Qz54 Qz6c9 Qz524 Qz14b Qz166 Qz6c7.
Import Qz1272 Qz1271 Qz5ba Qz3ab Qz6b9 Qz158 Qz6c0 Qz6cd Qz52d Qz653 Qz655 Qz2ac Qz6bc Qz6ba Qz6bb.
Import SourceAllocation.
Import Qz135e.
Import Qz1362.
Import Qz1363 Qz1272 Qz1866.
Import Qz64c.



Import Qz8b0 Qz8b5 Qz1da.
Import Qz8b6 Qzd66.


Import Qze67 Qzdf7 Qz120 Qzdb.
Import Qze65.
Import Qze73 Qze71.

Import Qzf21 Qzf22 Qzf25.

Import Qz1598 Qz1599.
Import Qz1888.
Import Qz3ca.

Import Qze6c.
Import Qze6b Qz4eb Qz4e9.
Import Qz4be Qz4b9 Qz4bf Qz4bd Qz4bc.

Import Qzf64.
Import Qzfb1 Qz1886.
Import Qz1887 Qze66 Qzf23 Qze6d Qz4c0 Qzf24.




Import Qzddd.




Import Qzf04 Qz4f4 Qz4f0 Qz755 Qz4f2 Qzf05 Qz4f6.



Import Qz74d Qz74e Qz757.
Import Qz159b Qz159d.
Import Qz1784.
Import Qz6aa Qz8c5 Qzd65 Qzc0c Qze97 Qz1321 Qze99.
Import Qz1982.

Import Qz1b28.
Import Qz75.
Import Qz1b34 Qz1b2b Qz1b26 Qz2ef Qz19d2 Qz1b33 Qz1b2a Qz18b4 Qzfbb Qz123d Qz49.
Import Qz1b1d.
Import Qz1b38 Qz15b0.
Import Qz1b43 Qz1b48 Qz1b4a Qz1b44 Qz1cb.

Import Qz1b49 Qz48b Qz3c6 Qz1b47 Qz1ca Qz1984.


Import Qzfcc Qz1a8 Qz1197 Qz1abc Qz17d Qzf98.
Import Qz1b4b.
Import Qz1b4e.

Import Qz1305 Qz1303.
Import Qz1b4f Qze01 Qz1b50.
Import Qz12d2 Qz12d4.
Import Qz1897 Qz1894 Qz4b7.

Import Qzf07 Qzf02.
Import Qzf0a Qzf44 Qzf43.
Import Qz1596 Qz8b4 Qz4e8.
Import Qz159a.
Import Qz1883 Qz1885.
Import Qz1890.
Import Qz1898 Qz189a Qzf.
Import Qz157c Qz157e.
Import Qz189b Qz1591 Qz1593 Qzf2e.
Import Qz189c Qz189d Qz1587 Qz1594 Qz2ee Qz3c8 Qz3c9.


Import Qz1b65 Qz1377 Qz670.
Import Qzf46 Qz5d5.

Import Qz1b59 Qz132e.
Import Qzf61 Qzf26.
Import Qz12fe Qz15a6 Qzdde.
Import Qz1b3f Qz1b5c Qzdbc.
Import Qz1b5d Qz1b62 Qz172f Qz197f Qz172e.
Import Qz1b63 Qz18bd.
Import Qz1b42 Qzf6b Qz86c Qz2c0.


Import Qz1c18 Qz1c17.
Import Qz470 Qz899.
Import Qzc Qz10.
Import Qz2e5.
Import Qz1b6c Qz1b9 Qz133e Qzf0c Qz1349 Qz1364.
Import Qz1b6e Qz1311.
Import Qz1afe.
Import Qz1aea Qz1ae9.

Import Qz1afa.
Import Qz1b6f Qz1aa2 Qzf0d Qz1828.
Import Qz1b10 Qz1ab1.
Import Qz1b71 Qz1b70 Qz8f2.
Import Qz1b0f Qz1b73 Qz5f7.
Import Qz1b1c Qz1bb7.
Import Qz1b1e Qz1ac2.
Import Qz1b25.
Import Qz1b24.
Import Qz1bbe.
Import Qz1be5 Qz1be4 Qz1be3.
Import Qz1b36 Qz1b35 Qz1b29 Qz1983 Qz1010.
Import Qzf59.
Import Qzf57 Qzf5c.
Import Qzf5d.
Import Qz136f Qz136c Qz1369 Qz1279 Qz1372 Qz159 Qz1980 Qz1375 Qz170f Qz10ff Qz18a0.

Import Qz1957 Qz60b Qz1874 Qz1882.
Import Qz18a4 Qze86 Qz195a.
Import Qze63.
Import Qz18a5 Qz18ad Qz3e3 Qze82 Qz458 Qz318 Qz45c Qz12a6 Qz321 Qze78 Qz3dc.
Import Qz195c.
Import Qz195b.

Import Qz18ac.
Import Qz6ed Qz86b Qz6b4 Qz60f.
Import Qz1958 Qze91 Qz49e Qz2c4 Qze43 Qz4b6 Qz378 Qz704 Qze72.

Import Qzd78 Qzf5e Qze75 Qzf3.

Import Qzf56.
Import Qz88c.

Import Qz1d1 Qz7 MessageFields.

Import Qz186f Qz31b Qz71b.
Import Qz1376 Qz1959 Qz1b68 Qz188e.

Import Qz1867 Qz6c0 Qz135f Qz6ba Qz1273 Qz1271 Qz6b7 Qz16b Qz184 Qz3ab Qz4f.
Import Qz1374.
Import Qz1be7 Qz1b66 Qz1b64 Qz1be6 Qz1981 Qz1be8.
Import Qz1bea Qz1240 Qze5f Qz171a.
Import Qz1cc Qz189f.

Import Qz1b67.
Import Qz872 Qze0.
Import Qz712 Qz8f Qze89.
Import Qz1011 Qz978 Qz1b58 Qz370.


Import Qz1b4c Qz48e Qz48f Qz490 Qz1cd Qz101f Qz2e9 Qzd7f.
Import Qz1b56 Qzfc.
Import Qz1beb Qz1b4d Qz1bed Qzf0 Qz1c6 Qz1c7 Qze50.


Import Qz2da.
Import Qz2db.
Import Qz2dd Qz197.
Import Qz2de Qz2f2.
Import Qz2f3 Qz1e.
Import Qz313 Qz314 Qz315.
Import Qz316 Qz31e Qz2dc.
Import Qz323 Qzef Qz35.
Import Qzd0 Qz3e5 Qz173.
Import Qz3e6 Qz2c5 Qz3de.
Import Qz3e7 Qz461.
Import Qz325.
Import Qz148 Qzf2.
Import Qz463 Qz465.
Import Qz468 Qz467.
Import Qz326 Qz44a Qze3 Qz1b4 Qz3e1.
Import Qz46d.
Import Qz471 Qz472 Qz46f Qz46c Qz54.

Import Qz473.
Import Qz17c Qz16f Qz17a Qz466.
Import Qz474 Qz469 Qz2c Qz1a9.
Import Qz475.

Import Qz477.
Import Qz478.
Import Qz47c.
Import Qz47d.
Import Qz47e Qz47f.
Import Qz480 Qz482.
Import Qz2e2.
Import Qz2c8 Qzd2 Qz3be.
Import Qz486.
Import Qz488 Qz489 Qz2b4 Qz2b2 Qz462.
Import Qz48a.
Import Qz48c.
Import Qz495 Qz3e4 Qz3df.
Import Qz2b5 Qz496 Qz497 Qz3c0 Qz3c5 Qze4 Qz3bf Qz55 Qz3d1 Qz2e3.

Import Qz1bec Qz498.
Import Qz1c1a Qz1c19 Qz1c1b.
Import Qz1c1c Qz1c20 Qz1c1e Qz1c1d.
Import Qz1c21 Qz1c22 Qz1c1f.
Import Qz1b27 Qz1899 Qz188c Qz1b51.
Import Qz36e Qz12c7 Qzc54 Qz1c23.

Import Qzf34 Qzf36.
Import Qz11c7 Qz1ae7 Qz450 Qz23 Qz624 Qz625 Qz121d.
Import Qz1aef Qz4f5 Qz4bb Qz1c Qz1d2 Qz185 Qz1af2 Qz1af1.
Import Qz1892 Qze6a Qze68 Qz1af6.
Import Qzf33.
Import Qz1af5 Qz165f.
Import Qz1af8 Qz1afb Qz1595 Qz476.
Import Qz479.
Import Qz1afc Qz1aeb.
Import Qze6e Qz4c4 Qz17b ProtectedGlobal.
Import Qz1aec Qz1aed Qz4c6 Qz491.
Import Qz8c Qzed Qz744 Qzeb Qz1b3 Qz1b0 Qz1bd Qza1.
Import Qz1af0 Qz67 Qz4b5 Qzf09 Qzec.
Import Qz40.
Import Qz6e3.
Import Qz429 Qz1aee Qz190.
Import Qz1ae6 Qzf35 Qz1b07 Qz1ae8 Qz1af7 Qz60c.
Import Qz1b08 Qz1b09 Qz1b0a Qz1b06 Qz1b03 Qz1b05 Qz1895 Qz1aff Qz1889 Qz1577 Qz1576 Qz1580 Qz1582 Qze92.
Import Qz1b11 Qz1b16 Qz1b1a Qz1b1b Qz1ac0.
Import Qz5 Qz3 Qz1 Qzb Qzf99 Qz4a Qzd4 Qzde Qz18 Qze9 Qzea Qz127b Qze6f Qz6f5 Qz3c3 Qz63 Qze93 Qz2c2 Qz4d Qz68 Qz18e Qz50 Qz8b1.
Import Qz189e Qz1893 Qz188f Qz188b Qz1881 Qz188a Qz1597 Qz2ec.
Import Qz12c1 Qz9d Qz3b9.
Import Qz1b12 Qzfc1 Qz1ada Qzfc0 Qz81 Qze1 Qz2ac Qzd7b Qz51 Qz3d2 Qzd3 Qz149.
Import Qz1b13 Qz1b14.
Import Qz1b15 Qz165e Qz14f9.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Submission.
Import Qz1f0 Qz1f1 Qz1f7 Qz3e1 Qz14ef Qz19d6 Qz19ea Qz8a8 Qz186d Qz84c Qz208 Qz8a7 Qz85b Qz854.
Import Qz1a95 Qz19fb Qz19fe Qz1454 Qzcb8.
Import Qz1a97.

Import Qz1aa3.
Import Qz1e Qzd4 Qz8af Qz899 Qz8b2 Qz321 Qz1da Qze1 Qze3 Qz895 Qz1b4 Qz2e5 Qzc Qz10 Qzf Qz4e8 Qz8b4 Qz703 Qz54 Qz1c6 Qz8f Qz173.
Import Qzf02 Qz1a9 Qze6a Qz2ac Qz472 Qz1b3 Qz46f Qz40 Qzf03 Qz55 Qz2c Qze6b.
Import Qzf3b Qzf3d Qzf39 Qzf44 Qzf42 Qzf2e Qze93.
Import Qzf45.
Import Qz31f Qz32a Qz327 Qz330 Qzf46.
Import Qzf47.
Import Qz318 Qz3b8 Qz3b7 Qzf48 Qz325 Qz326 Qzf49 Qz4ff.
Import Qzf4a Qzf4b Qzef6 Qzef5.
Import Qz46d Qz1af Qz1b0.
Import Qzf51 Qzf4e Qz64f Qz64e Qz629 Qzf4f Qz17c Qz3e4.
Import Qz187f Qz499 Qz467 Qz1c7 Qze50.
Import Qzf50 Qz6f8 Qz8ad Qz45a Qz5d5.


Import Qz1aae.
Import Qz1ab1 Qz1ab2 Qz23 Qz450 Qzc85.
Import Qz1ab3 Qz152b.
Import Qz1ab5 Qz1ab9.
Import Qz1aba Qz1abb Qz1abe Qzf98 Qzfa2 Qz1abd Qz63 Qz2c0.
Import Qz1abf Qz1ac2.
Import Qz1ac3 Qz1ac7 Qz165e Qz473 Qz479 Qz31e.
Import Qz1aa2 Qz1ab4 Qz1ac9.
Import Qz4f5 Qz4f6 Qze6c Qze71 Qze73 Qze6f Qz2b5 Qze72 ProtectedGlobal Qz2c2.
Import Qz3 Qz5 Qz81 Qzde Qz4a Qz1 Qzf26 Qz17d Qz4f2 Qz127b Qzf21 Qz8b1 Qz18.
Import Qz165f Qzf28 Qz1aca Qz1acb Qz1ac1 Qz1ac0 Qz12d4 Qz12d2 Qz12c1.
Import Qz1acc Qz1017 Qz120 Qzdb Qz1acd Qz1ad9 Qzfbb Qz1c Qz1595 Qz8c Qz3d2 Qz149 Qzd7b Qzd3 Qz47f Qzed Qzec Qz4b5 Qz1593 Qz476 Qzfc1 Qz1ada Qzf9a Qz6f5 Qzfb0.
Import Qz1011 Qz1010 Qz61c.
Import Qz1b1c Qzfd Qz16a Qz1b1f Qz1ade Qz1adc.
Import Qz1abc Qz1b1d Qz1b16 Qz49 Qz18e Qz1ae2.
Import Qz1af8 Qz1af5 Qz1b08 Qz188c Qz189c Qz1375 Qz1376 Qz1867 Qz1372 Qz1377 Qz136f Qz1981 Qz189f Qz1899 Qz1374.
Import Qzd60 Qze97 Qzd65 Qze99 Qzdef Qz8f2 Qz9d Qzc01.
Import Qz165b.
Import Qz1aaf Qz670 Qz6a8 Qzf0d Qz1b11 Qz1b10.
Import Qz1b1e.
Import list.
Import Qz1b20 Qz4f2 Qz1b21 Qz1b22 Qz1b23 Qz1b24.
Import Qze63 Qz3c9 Qz1312 Qz188a Qz479.
Import Qz1afe Qz15af Qz1981 Qzf0d Qz189f Qz1374 Qz1899.
Import Qz1369 Qz136f Qz136c Qz1372.
Import Qz188c Qz189c Qz1375 Qz1376 Qz1867.
Import Qza Qz1a Qz2e Qz2f Qz1c Qz7 Qz9 Qz4 Qz19.
Import Qz77 Qz28 Qz20 Qz21 Qz27 Qz38 Qz37.
Import Qz83 Qz7f Qzcf Qzc8 Qzc7 Qzc Qz10 Qz80.
Import Qz4d Qz5c.

Import Qzd1.
Import Qzd2.

Import Qzd3.
Import Qz4e Qz63 Qz9f Qzdd Qz42 Qz73.

Import Qzf2 Qz2c3 Qz2c0 Qz1bf Qz2b7.
Import Qz2c4.
Import Qz40.
Import Qz6b3 Qz6b4 Qz6b1.

Import Qz6bd Qz3ab.
Import Qz3 Qz5 Qz1 Qzd4 Qz2bd Qz67 Qz2bf Qz6af Qz6b0 Qz50 Qz51 Qz2b6 Qz8c Qz18 Qz68 Qzde Qz4a.
Import Qz2be Qz1274 Qzd7a Qz2c2 Qz76 Qz4e8 Qz6b2 Qz6ae Qz60f ProtectedGlobal Qz2b5 Qz54.
Import Qz6bc Qz6bb Qz6ba.
Import Qz1275 Qz1273.
Import ffi.
Import Qz2e3 Qz2c7.
Import Qzeb.
Import Qz3bd Qz2eb Qz1bd Qz2ea.
Import Qz2c9.
Import Qz3bf.
Import Qz3c0.
Import Qz2ed Qz3c1 Qz3c2 Qz2ca Qz2e2.
Import Qz3c4 Qz3c7 Qz3c3.
Import Qz3ca.
Import Qz3d1 Qz3cd.
Import Qz3d3 Qz3dd.
Import Qz3e1.



Import Qz3e2 Qz327 Qz60a Qz469.
Import Qz717.
Import Qz706.
Import Qz6bc Qz6bb Qz6c4 Qz2bf Qz2b6.
Import Qz1276.
Import Qz1275 Qz1278 Qz1277.
Import Qz127a Qz136b Qz134e Qz1044.
Import Qz1368 Qz1352 Qz1350.
Import Qz76 Qz335.
Import Qz1370 Qz1363 Qz6c0 Qz1270.

Import Qz710 Qz1371.
Import Qz1128.
Import Qz134f Qz1373.

Import Qz136e.
Import Qzdcd Qzdd3.


Import Qz1395 Qz1321.
Import Qz1896 Qz1323 Qz1273 Qz135f.
Import Qz148.
Import Qz1279 Qz1369.

Import Qz1828 Qz170f.


Import Qze86 Qz10ff.
Import Qz18a1 Qz3c8 Qz3db Qz8b3.
Import Qz15b0 Qzddd.
Import Qz18ba Qz18b9.
Import Qz1866.
Import Qz1432.
Import Qz157 Qz167 Qz12f.
Import Qz154 Qz156 Qz152 Qz86.
Import Qz155 Qz9e Qz169 Qz16b Qz16c.

Import Qz17e Qz183.
Import Qz14e.
Import Qz186.
Import Qz187 Qz188.
Import Qz189.
Import Qz500.
Import Qz501 Qz166 Qz16a Qz14b.

Import Qz50f Qz5b1 Qz5b0.
Import Qz153 Qz6b8 Qz6b7.
Import Qz6b9 Qz6b6 Qz569 Qz378.
Import Qz1c5a Qz1c23 Qz6ba.
Import Qz509 Qz507 Qz165 Qz15a Qz50d Qz50c Qz164.
Import Qz50e Qz514 Qz163.
Import Qz151 Qz51c Qz505.
Import Qze9d Qze95.
Import Qze9e Qze9f Qz582 Qzea2 Qzdf2.
Import Qzd84 Qz52c Qz54d Qz521 Qzea3 Qzea4 Qzea5 Qze94 Qzea7 Qz52d Qz2f5 Qze9a Qzead Qz527.
Import Qzeae Qzeb5 Qzeb2 Qzea8.
Import Qzeb6 Qz515.
Import Qzeb7 Qzeb8 Qzeb3.
Import Qzebd Qz54b.
Import Qzed5 Qzee5 Qzee1 Qzee4 Qz66e.
Import Qzee9 Qzec2 Qz5ae Qzed4.
Import Qzcd5 Qze9c.
Import Qzef9.
Import Qzefd Qzefa.
Import Qz64c Qz334.
Import Qz1c21 Qz1c22.
Import Qz4b7 Qz4bc Qz4b9 Qz9d.
Import Qzf06.
Import Qzf2f Qzf30 Qzf32 Qz620 Qz61f.
Import Qzf33 Qz157f.
Import Qz1889 Qz188b Qz189e Qz1893 Qzf31.
Import Qz1ab8 Qz1a9f Qz1ae7 Qz121d Qzcf2 Qz491.

Import Qz1b6f Qz1af4.
Import Qz1aa2 Qz1aff Qz1895 Qz1aeb Qz3c9 Qz1312 Qz476.
Import Qz1af8 Qz152b Qzf0d Qz1374 Qz1af5.
Import Qz121e Qz11c7 Qz625 Qz927 Qzd2a.
Import Qz1580 Qz1577 Qz157d Qze68 Qze6a Qze6b Qz1576 Qz165d Qze72 Qz165e.
Import Qz1660.
Import Qz1b08 Qz189c Qz1375 Qz1867 Qz1372 Qz1377.
Import Qz1784 Qz1659 Qz1b0b Qz17f8.
Import Qz1c5e.
Import Qz1ba8.

Import Qz60e.
Import Qz610 Qz611.
Import Qz61a.
Import Qz89b Qz8ae Qze35 Qzd79 Qzaad Qz6f8 Qz8ad.
Import Qzd07 Qz3b4.
Import Qz75 Qz718 Qz6b1 Qz172e Qz172f Qz1730 Qz2ec.
Import Qzd0b Qzd0a Qz45c.

Import Qze5c Qz1870 Qz3e4 Qz321 Qz326.
Import Qz1881 Qz740.
Import Qz18a2 Qz171a Qz18a4 Qz1597 Qz5f7 Qz1880 Qz60f Qz189a Qz36e Qz329 Qz328 Qze6f Qze34.
Import Qz8b4 Qze63 Qz473 Qz3df Qz49f.
Import Qz18ac Qz60d Qz60c Qz477.
Import Qz1732 Qz18ad Qz18a5 Qz1c60 Qz1980 Qz1376 Qz136c Qz1b5d Qz188e Qz136f Qz771 Qz36d Qz6b4 Qz18b3 Qz1731.
Import Qz18bd Qz3dc Qz18a0.
Import Qz188c Qz189f Qz188a Qz60b.
Import Qz1874 Qz1898 Qz1957.
Import Qz1be6 Qz1981 Qz1b67.
Import Qzcd0 Qzd62.
Import Qzdf5 Qze19 Qz8b8 Qz957 Qzaff Qzb00 Qzaea.
Import Qz5bf Qz17c Qz3ad Qz5c0 Qz317 Qz600 Qz5fa Qz5ff Qz382.
Import Qz3b3 Qz3ab Qz333 Qz3ac ProtectedGlobal Qz6ac Qz628 Qz318 Qz6ad Qz876 Qz877.
Import Qz32b Qz88f Qz173 Qz7 Qz55 Qz4ff.
Import Qz32a Qz890 Qz8b9 Qz8d0 Qz4a6 Qz4a5 Qz4f9 Qz3b8.
Import Qz2db Qz2ac Qz453 Qz8d4 Qz6a6 Qz64a.
Import Qz44a Qz874 Qz8cb Qz8dd Qz676 Qz8de Qz8ec Qz8eb.
Import Qz8f3 Qz8ea Qz8e6 Qz7c5 Qz8f4 Qz362 Qz883 Qze6 Qz8f5 Qz8fd Qz8fe Qz8ff.
Import Qz908 Qz8f6 Qzae4 Qzae5 Qzb01 Qzae6 Qzb02 Qzb03 Qzb1d Qzb5f Qzb9c Qzb1e.
Import Qzb5c Qzb5b Qz82c Qzb9d Qzba0 Qz31b Qzc4a Qzc53 Qzc54 Qzc55 Qzc7f.
Import Qzc80 Qzc75 Qz1c6 Qzc49 Qzc81 Qzc87 Qzc85 Qzc88 Qz624 Qzcab Qzcac Qzc77.
Import Qzc63 Qzc60 Qz2e9 Qz4fa Qzcad Qz1c2 Qzcb0 Qzcaf Qz1c3 Qzcb3 Qzcb8.
Import Qzcb9 Qzd1f Qzd20 Qzd21 Qzd22 Qzd23 Qzd45 Qzd43 Qzd41 Qzd46 Qzd57 Qzd58.
Import Qzcc1 Qzcc3 Qzcc2 Qz8f2 Qzc0b Qzd59 Qzcca Qzcb7 Qzd5a.
Import Qzd4f Qzd52 Qzc09 Qzd5b Qz5ad Qzc06 Qz663 Qzc07 Qz662 Qzd5e.
Import Qzd5d Qzd5f Qz8c3 Qzd64 Qzd6f Qz6a8 Qzd71 Qzdda Qz455 Qz319 Qz2f2.
Import Qzcee Qzd14 Qz8e9 Qz8d7 Qzd13 Qzddb Qzde3 Qzde4 Qzcdb Qze1a Qze1b.
Import Qzddc Qzdf7 Qze1c Qzcda Qzcbf Qzde6 Qzdef Qzd66 Qze31 Qze32.
Import Qze3f Qz621 Qze41 Qzd0e Qzef6 Qz1283 Qz1284 Qzf01 Qz1285 Qzf1c.
Import Qz1286 Qzf18 Qze99 Qz1287 Qz128a Qz1280 Qz127e Qzf19.
Import Qz1295 Qz1296 Qz1297 Qz1299 Qz12b4 Qz12b3 Qz12b8 Qz12ba Qz12bb.
Import Qz4bf Qz4c4 Qzd3 Qz149 Qz3b9 Qz6ff Qz4ef Qz415.
Import Qz16d Qz1c Qz712 Qz1ca Qz1d2.
Import Qz86c Qze4a Qz1d1 Qz56 Qz4ee Qz2c0 Qz175 Qz3b5 Qz320 Qze4b.
Import Qze4c Qze4d Qzd81 Qzd80 Qz6f5 Qzd7b Qz14a Qz2c4 Qz49e Qz2c2 Qz3de.
Import Qze4e Qze49 Qz4e7 Qze4f Qzdbb Qzdb3 Qz4e8 Qz2b5 Qze91.
Import Qze43 Qze50 Qzf52 Qzf53 Qzdbc Qzf55 Qze96 Qzf62.
Import Qzf61 Qzf65 Qz2c5 Qzf66 Qzd78 Qzf64 Qzf63 Qzf69.
Import Qzf6b Qzf68 Qzf6d Qz872.

Import Qzf94 Qzf95.
Import Qz9a6 Qz12d1 Qz12dd Qz12e2 Qz12de Qz12e7.


Import Qz12e9 Qz12cd.

Import Qzf6f Qz31e Qz479.
Import Qz17a Qzf74 Qz871 Qzf71 Qzf70 Qz17b Qz2c8.
Import Qzf6e Qzf75 Qz4f5.
Import Qzf88 Qzf89 Qz158.

Import Qzf90 Qzf8b.
Import Qz679 Qze67 Qzf92 Qzf86 Qz150.
Import Qzf93 Qzf91.
Import Qzf8a Qzf8c Qzf96.
Import Qz12eb Qz127b.
Import Qz105f Qz12fc Qz12ea.

Import Qz1c65 Qz12fd.

Import Qz187b.
Import Qz1da Qz1b0 Qz1a9 Qz1b3 Qz12c1.
Import Qzf44 Qzf Qz1b4 Qz1c66 Qzf45.
Import Qz1cd5.
Import Qz1c17 Qz1cd6 Qze1 Qze3.
Import Qz1cd7 Qz1cda Qz702 Qzf73 Qz480.
Import Qz1cdb Qz1cdc Qz1cd3 Qzf57.
Import Qz1cdd Qz1ce1.
Import Qz1ce4 Qzf97 Qz12e8 Qz1cca.
Import Qz1ce9.
Import Qz1345 Qz1cea Qz450 Qzf0c Qz3be.
Import Qz1959 Qz1ceb.
Import Qz1cec.

Import Qz1ced Qz8b1.
Import Qz1cee Qz472 Qz2e5 Qz46f.
Import Qz1cf7.

Import Qz1c5c Qz1c5d Qz1c5f.
Import Qz1 Qz4d Qz67 Qzdd Qz8f Qzef Qzd0 Qza1 Qzf0 Qz2c.
Import Qzf1.
Import Qz4c Qz42 Qzf2.
Import Qzf3 Qz51 Qz50 Qzd1 Qzf4 Qz5c Qzf5 Qzde.
Import Qzf6 Qzdb Qz122.
Import MessageFields Qz4e Qz4a Qz40.
Import Qz1cf Qz1d0.
Import Qz2b7 Qz2b8.


Import Qz197.
Import Qz2df Qz2e0 Qz2e1.
Import Qz2ee.
Import Qzd65 Qz6aa Qzd4 Qzef0 Qz1282 Qz1281 Qz184 Qzc0c Qz54 Qzed2 Qz6a4 Qze97 Qz670 Qzc08 Qz6a5 Qz159 Qzd60 Qz8c5 Qzeed Qzebc.
Import Qz1c59 Qz1c4e Qz1c58 Qz2ef Qzbfc Qz129a Qz12bc.
Import Qzf27 Qze93.
Import Qzed Qzec Qz4b5.

Import Qz23 Qz1e Qz165f Qz130c Qz1af Qze05 Qz48f Qz1bf0 Qz3d2.
Import Qz68 Qz44f Qz5d5 Qz330 Qz63.
Import Qz1304.
Import Qz1cb Qz178 Qzf9 Qz177 Qz176 Qzfc Qz3 Qze0 Qzc Qz10 Qz11 Qz18 Qzc7 Qz80 Qzcf Qz106.
Import Qz5 Qz1cc Qz81 Qzf7 Qz1c7.

Import Qz1bec Qz1bed Qz1c19 Qz1c1b Qz1c1d Qz1c1e Qz1b26.
Import Qz1c5b Qz1cf8 Qz1305 Qz1bf1 Qz1b51 Qz1c1f Qz186f.
Import Qzf46 Qz12d4 Qz12d2 Qze70 Qz8c.
Import Qz12d5 Qz12d7.
Import Qz12d9 Qz4f.
Import Qz12da.
Import Qz133c Qzf28 Qzf26 Qz895 Qzf3b Qzf39 Qzf21.
Import Qz133d Qz1310 Qz130e Qz12fe Qz130f Qzf3d Qzf42.
Import Qz133e.
Import Qz1899 Qz1300.
Open Scope N_scope.
Import Qzeff Qzf79 Qz1c4d Qz1cf9.
Local Opaque guest_table guestAst evaluate.

(* A supported htab_set into a group-member table keeps rj_inv. *)
Theorem setter_rj {F}(en z o:state 64 F) root stack ev rec tail l bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qz8b7.builder_region)msg fence first owner row r hp key value ret:
nested_frames root stack((ev,rec)::tail) ->rj_inv o ev rec tail l bs tx msg fence first en ->
runtime_message_tables en bs pl rows n bo arr tx log builder msg fence first ->mapped en ->
List.In row(owner_rows owner) ->gas_cell en(owner_record owner bs tx msg)(record_offset row)=Word(table_address r) ->
truncate_row en hp r ->heap_ptr_at en hp ->aligned 3 hp ->w2n hp<=w2n heap_limit ->
supported_set_key(table_address r)(array_order(table_arrays_at r))(array_capacity(table_arrays_at r))key hp(table_bytes r) ->
has_word en(strlit "t")(table_address r) ->has_word en(strlit "key")key ->has_word en(strlit "value")value ->
evaluate(function_body guestFn_htab_set,en)=(Some(panSem.Return ret),z) ->
rj_inv o ev rec tail l bs tx msg fence first z.
Proof.
intros N(Lx & (owns & Rt & Res) & Ox) RM Men Member Field Row Hp Al Lim Sup T K V Run.
set(O:=fun b len=>owns b len \/message_table_regions bs pl rows n bo arr tx log builder fence first b len).
assert(RO:runtime_tables_owning en bs tx msg fence first O)by exact(combine_runtime_regions en bs tx msg fence first owns _ Rt RM).
assert(BsR:O bs 80)by(right;left;left;left;split;reflexivity).
assert(TxR:O tx 72)by(right;left;right;split;reflexivity).
assert(MsgR:O fence(w2n first-w2n fence))by(right;right;split;reflexivity).
destruct(owning_supported_set en z bs pl rows n bo arr tx log builder msg fence first O owner row r hp key value ret RO BsR TxR MsgR Member Field Row Hp Al Lim Sup Men T K V Run)
as(stop & target & Hs & Span & _ & _ & _ & ROz & KeepO).
pose proof(reusable_set_high en z hp r key value ret(proj1 Row)Hp Lim Men T K V Run)as HighL.
change(w2n heap_limit)with scratchStart in HighL.
destruct(setter_layout_globals en z hp ret Men Hp Al Lim Run)as(Gl & _).
pose proof Lx as(Sx & Px & _).
destruct(executing_scratch_ptr en ev rec Sx)as(sp & Sp & SpLo & SpRec).
assert(High:forall a,w2n sp<=w2n a ->memory z a=memory en a)by(intros a A;apply HighL;lia).
assert(Track:forall b len a,owns b len ->w2n msg+176<=w2n b ->contained_word b len a ->memory z a=memory en a)
by(intros b len a Ob _ Cw;exact(KeepO b len a(or_introl Ob)Cw)).
pose proof Px as(Act & Tl & _).
destruct(nested_frame_geometry _ _ _ N)as((Fe & Gap & _) & _).
assert(Frames:forall p r0,List.In(p,r0)((ev,rec)::tail) ->frame_record p /\w2n sp<=w2n r0 /\pair_packet en p r0).
{ intros p r0[E|I].
- injection E as <- <-;exact(conj Fe(conj SpRec(full_pair en ev rec Act))).
- destruct(nested_records_above _ _ _ _ _ N p r0 I)as(Hr & Fp);split;[exact Fp|split;[lia|exact(full_pair en p r0(Tl p r0 I))]]. }
assert(Hdr:forall p r0,List.In(p,r0)((ev,rec)::tail) ->forall tab,gas_cell en p 136=panSem.Word tab ->
w2n sp<=w2n tab /\w2n tab+88<=w2n p).
{ intros p r0 I tab Tb;destruct(Frames p r0 I)as(Fp & Sr & (tab' & keys & nodes & ord & cap & size & stride & P136 & D1 & Order & W1 & Rb & L1)).
rewrite Tb in P136;injection P136 as <-;pose proof Order as(O1 & O2 & O3 & O4 & O5);lia. }
destruct(packet_hp en ev rec tail Px)as(hp0 & Hp0).
assert(Gk:forall k0,List.In k0 frame_keys ->FLOOKUP(globals z)k0=FLOOKUP(globals en)k0).
{ intros k0 Ik;apply Gl;cbn[frame_keys setter_layout_keys List.map List.In]in Ik|-*;tauto. }
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Be & _).
split.
- apply(xinv_high_update en z root stack ev rec tail l sp N Dom Gk);[|exact SpRec|exact High| | |exact Lx].
+ intros low(h1 & H1 & L1);exists stop;split;[exact Hs|unfold heap_ptr_at in Hp,H1;rewrite Hp in H1;injection H1 as <-;lia].
+ intros a A;destruct(active_cell_shape_hp en ev rec hp0 a(full_pair en ev rec Act)Fe Hp0 A)as[Below|[Mid|[E|E]]].
* destruct(packet_heap_reserved en ev rec hp0 a(full_pair en ev rec Act)Fe Hp0 A Below)as(b & len & Rs & Cw).
destruct(Res ev rec(or_introl eq_refl)b len Rs)as(Ob & Mb);exact(Track b len a Ob Mb Cw).
* apply High;lia.
* subst a;apply High;pose proof Fe as(Lo & Ro & _);change scratchEnd with 2965299200 in Ro;rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia.
* subst a;apply High;pose proof Fe as(Lo & Ro & _);change scratchEnd with 2965299200 in Ro;rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia.
+ intros p r0 b len I Rs a Cw;destruct(Res p r0(or_intror I)b len Rs)as(Ob & Mb);exact(Track b len a Ob Mb Cw).
- split.
+ exists O;split;[exact ROz|].
intros p r0 I b len Rsz.
destruct(Frames p r0 I)as(Fp & Sr & Pp).
pose proof Fp as(Lp & Rp & _);change scratchEnd with 2965299200 in Rp.
pose proof Rsz as(tab & keys & nodes & ord & cap & T136 & _).
assert(K136:memory z(p+n2w 136)%w=memory en(p+n2w 136)%w).
{ apply High;rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia).
destruct Pp as(tab' & k1 & n1 & o1 & c1 & z1 & t1 & P136x & D1 & Order & W1 & Rb & L1);pose proof Order as(O1 & O2 & O3 & O4 & O5);lia. }
assert(P136:gas_cell en p 136=panSem.Word tab)by(unfold gas_cell in *;rewrite<-K136;exact T136).
destruct(Hdr p r0 I tab P136)as(Ht & Hp2).
assert(Kh:forall i,List.In i[32;40;48;80] ->memory z(tab+n2w i)%w=memory en(tab+n2w i)%w).
{ intros i Ii;apply High;rewrite frame_slot_offset by(cbn in Ii;change(dimword 64)with 18446744073709551616;intuition lia);cbn in Ii;intuition lia. }
pose proof(relocated_back_five en z p tab b len P136 K136 Kh Rsz)as Rse.
destruct(Res p r0 I b len Rse)as(Ob & Mb);exact(conj(or_introl Ob)Mb).
+ intros a A;rewrite<-(Ox a A);apply High.
destruct A as([(off & Off & ->)|Hh] & _);[rewrite frame_slot_offset by(pose proof Fe as(_ & Ro & _);change scratchEnd with 2965299200 in Ro;change(dimword 64)with 18446744073709551616;lia);lia|lia].
Qed.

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
Import Qzc Qz10 Qz3 Qz5 Qz4bf Qz4c4 Qz8c Qz7.
Import Qz1 Qz18 Qzd4 Qzd3 Qz149 Qzde Qz3b9 Qz6ff Qz4ef.
Import Qz415 Qz16d Qz51 Qz50 Qz68 Qz1c Qz42.
Import Qz712 Qz1ca Qz1d2 Qz4d Qz8f Qz81 Qz5c Qz1cb.
Import Qz86c Qze4a Qz1d1 Qze0 Qzfc Qz2e9 Qz55 Qz56 Qz4ee Qz2c0 Qz3d2 Qzf7 Qz1c7 Qz67 Qz175 Qz3b5 Qz320 Qze4b Qz173.
Import Qze4c.
Import alignment.
Import Qze4d Qzd81 Qzd80 Qze1 Qz2ac Qze3 Qz63 Qz6f5 Qzd7b Qz14a Qz23 Qz4a Qz2c4 Qz49e Qz2c2 Qze4a Qz1e Qz3de Qz81.
Import SourceSemantics Parameters.
Import Qze4e Qze49.
Import Qz4e7 Qze4f Qzdbb Qzdb3 Qz159.
Import Qz2b5 Qzf2 Qze91 Qze43 Qze93 Qze99 Qze50 Qzf01 Qzf52 Qzf53 Qzf21 Qzef6 Qzf0c Qzdbc Qzf55 Qz17c ProtectedGlobal Qzc06 Qze96 Qzebc.
Import Qzf62 Qzf26 Qzf61 Qzf65 Qz2c5.
Import Qzf66 Qzd78.
Import Qzf64 Qzf63 Qzf45.
Import Qzf69.
Import Qz54 Qz55.
Import Qzf6d Qz872 Qz480.
Import Qzf6b Qzf57 Qz1cc Qze0 Qzfc Qzf68.
Import Qzf6e Qz2c8 Qzf6f Qzf71 Qz31e Qz479.
Import Qzebd Qzec2 Qzf76 Qzeed Qzd65 Qz6a5 Qz158 Qzc08 Qz670 Qzd62 Qz4e8 Qz8b1.
Import Qz679 Qz1c6 Qz906 Qz18e Qz184 Qz8c.
Import Qzf77 Qzf11.
Import Qzf86 Qzf87 Qzf78.
Import Qzf88 Qz127b Qz12c1.
Import Qz1296 Qz1299 Qzf19.
Import Qz8f2 Qz12bc Qz12de Qz127f Qz127e Qz129a Qz12e4.
Import Qz12e6 Qzdf2.

(* warm_address keeps rj_inv: peel to its htab_set on the frame's warm table and apply setter_rj. *)



Import Qz18d.
(* warm_after_charge keeps rj_inv: either nothing happens, or warm_address runs on a frame-equal entry with the same addr. *)



Import Qzf84 Qz12e5.
(* warm_address also keeps the runtime message tables and read indexes. *)
Theorem warm_address_rj2 {F}(s t o:state 64 F) root stack ev rec tail l bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qz8b7.builder_region)msg fence first r hp addr ret:
nested_frames root stack((ev,rec)::tail) ->frame_record ev ->rj_inv o ev rec tail l bs tx msg fence first s ->
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->mapped s ->
FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->
gas_cell s ev 168=Word(table_address r) ->gas_cell s msg 152=Word(table_address r) ->
truncate_row s hp r ->heap_ptr_at s hp ->aligned 3 hp ->w2n hp<=w2n heap_limit ->table_bytes r=20 ->
w2n heap_limit<=w2n addr ->w2n addr+20<=dimword 64 ->has_word s(strlit "addr")addr ->read_indexes s bs tx ->
evaluate(function_body guestFn_warm_address,s)=(Some(panSem.Return ret),t) ->
rj_inv o ev rec tail l bs tx msg fence first t /\runtime_message_tables t bs pl rows n bo arr tx log builder msg fence first /\read_indexes t bs tx.
Proof.
intros N Fr Ix RM M Ev S168 S152 Row Hp Al Lim Bytes Hi Fit Addr Idx Run.
set(tab:=table_address r)in *.
assert(D:memaddrs s(ev+n2w 168)%w)by(apply(scalar_frame_access s ev 168 M Fr);[lia|reflexivity]).
assert(Slot:gas_cell s ev 168=Word(load_table(memory s)ev 168))by apply load_cell_word.
assert(Tab:load_table(memory s)ev 168=tab)by(rewrite S168 in Slot;injection Slot as E;exact(eq_sym E)).
change(evaluate(Seq warm_mark (panLang.Return(panLang.Const(n2w 0))),s)=(Some(panSem.Return ret),t))in Run;destruct(returning_sequence warm_mark _ s t ret eq_refl Run)as(mid & Write & End).
assert(EndFrame:state_frame t=state_frame mid).
{ rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;destruct(_<=?_)in End;injection End as _ <-;reflexivity. }
destruct(returning_local_call s mid None _ _ Write)as(pc & l0 & rt & rv & fin & (vals & Read & L & _) & SetCall & Inner & _).
change(extra.OPT_MMAP(eval s)[frame_slot 168;Var Local(strlit "addr");panLang.Const(n2w 1)]=Some vals)in Read.
cbn[extra.OPT_MMAP]in Read;rewrite(frame_slot_read s ev 168(load_table(memory s)ev 168)Ev D(load_cell_word s ev 168))in Read.
rewrite Tab in Read.
change(eval s(Var Local(strlit "addr")))with(FLOOKUP(locals s)(strlit "addr"))in Read;unfold has_word in Addr;rewrite Addr in Read;injection Read as <-.
assert(Fs:FLOOKUP guest_table(strlit "htab_set")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(function_body guestFn_htab_set,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fs in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of SetCall with evaluate(_,?st)=_=>set(en:=st)in * end.
assert(Men:mapped en)by exact M.
assert(Ien:rj_inv o ev rec tail l bs tx msg fence first en)by exact(rj_frame s en o root stack ev rec tail l bs tx msg fence first N eq_refl Ix).
assert(RMen:runtime_message_tables en bs pl rows n bo arr tx log builder msg fence first)by exact(runtime_msg_state_frame s en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM).
assert(Sup:supported_set_key tab(array_order(table_arrays_at r))(array_capacity(table_arrays_at r))addr hp(table_bytes r))by(right;rewrite Bytes;exact(conj Hi Fit)).
pose proof(setter_rj en fin o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first warm_fields(Build_record_table 152 20 24 4)r hp addr(n2w 1)rv
N Ien RMen Men(or_introl eq_refl)S152(truncate_row_data s en hp r eq_refl eq_refl eq_refl Row)Hp Al Lim Sup eq_refl eq_refl eq_refl SetCall)as Ifin.
assert(FrT:state_frame t=state_frame fin)by(now rewrite EndFrame,Inner).
destruct(runtime_supported_set en fin bs pl rows n bo arr tx log builder msg fence first warm_fields(Build_record_table 152 20 24 4)r hp addr(n2w 1)rv
RMen(or_introl eq_refl)S152(truncate_row_data s en hp r eq_refl eq_refl eq_refl Row)Hp Al Lim Sup Men eq_refl eq_refl eq_refl SetCall)
as(stop & target & _ & _ & _ & _ & _ & RMfin & _).
pose proof(warm_set_keeps_read_indexes en fin bs pl rows n bo arr tx log builder msg fence first(table_address r)addr(n2w 1)rv RMen
(read_indexes_state_frame s en _ _ eq_refl Idx)S152 Men eq_refl eq_refl eq_refl SetCall)as Ifn.
split;[exact(rj_frame fin t o root stack ev rec tail l bs tx msg fence first N FrT Ifin)|split].
- exact(runtime_msg_state_frame fin t _ _ _ _ _ _ _ _ _ _ _ _ FrT RMfin).
- exact(read_indexes_state_frame fin t _ _ FrT Ifn).
Qed.

(* warm_after_charge keeps rj_inv, the runtime message tables and read indexes. *)
Theorem warm_after_charge_rj2 {F}(s t o:state 64 F) root stack ev rec tail l bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qz8b7.builder_region)msg fence first r hp addr c ret:
nested_frames root stack((ev,rec)::tail) ->frame_record ev ->rj_inv o ev rec tail l bs tx msg fence first s ->
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->mapped s ->
FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->
gas_cell s ev 168=Word(table_address r) ->gas_cell s msg 152=Word(table_address r) ->
truncate_row s hp r ->heap_ptr_at s hp ->aligned 3 hp ->w2n hp<=w2n heap_limit ->table_bytes r=20 ->
w2n heap_limit<=w2n addr ->w2n addr+20<=dimword 64 ->has_word s(strlit "addr")addr ->has_word s(strlit "c")c ->read_indexes s bs tx ->
evaluate(function_body guestFn_warm_after_charge,s)=(Some(panSem.Return ret),t) ->
rj_inv o ev rec tail l bs tx msg fence first t /\runtime_message_tables t bs pl rows n bo arr tx log builder msg fence first /\read_indexes t bs tx.
Proof.
intros N Fr Ix RM M Ev S168 S152 Row Hp Al Lim Bytes Hi Fit Addr C Idx Run.
change(evaluate(Seq(If access_charge_guard call_warm_address panLang.Skip)(panLang.Return(panLang.Const(n2w 0))),s)=(Some(panSem.Return ret),t))in Run.
destruct(returning_sequence(If access_charge_guard call_warm_address panLang.Skip)_ s t ret eq_refl Run)as(u & Guard & End).
assert(EndFrame:state_frame t=state_frame u).
{ rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;destruct(_<=?_)in End;injection End as _ <-;reflexivity. }
enough(G:rj_inv o ev rec tail l bs tx msg fence first u /\runtime_message_tables u bs pl rows n bo arr tx log builder msg fence first /\read_indexes u bs tx).
{ destruct G as(G1 & G2 & G3);split;[exact(rj_frame u t o root stack ev rec tail l bs tx msg fence first N EndFrame G1)|split];
[exact(runtime_msg_state_frame u t _ _ _ _ _ _ _ _ _ _ _ _ EndFrame G2)|exact(read_indexes_state_frame u t _ _ EndFrame G3)]. }
rewrite evaluate_eqn in Guard;cbn[evaluate_body]in Guard.
cbn[access_charge_guard eval]in Guard;unfold has_word in C;rewrite C in Guard;cbn[ValWord word_cmp]in Guard.
destruct(bool_decide(c=n2w 3000)).
- change(negb(bool_decide((n2w 1:word 64)=n2w 0)))with true in Guard.
destruct(returning_local_call s u None _ _ Guard)as(pc & l0 & rt & rv & fin & (vals & Read & L & _) & WCall & Inner & _).
cbn[extra.OPT_MMAP eval]in Read;unfold has_word in Addr;rewrite Addr in Read;injection Read as <-.
assert(Fn:FLOOKUP guest_table(strlit "warm_address")=Some([(strlit "addr",One)],(function_body guestFn_warm_address,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- _|discriminate L].
lazymatch type of WCall with evaluate(_,?st)=_=>set(en:=st)in * end.
destruct(warm_address_rj2 en fin o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first r hp addr rv N Fr
(rj_frame s en o root stack ev rec tail l bs tx msg fence first N eq_refl Ix)
(runtime_msg_state_frame s en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM)M Ev S168 S152
(truncate_row_data s en hp r eq_refl eq_refl eq_refl Row)Hp Al Lim Bytes Hi Fit eq_refl(read_indexes_state_frame s en _ _ eq_refl Idx)WCall)as(I1 & I2 & I3).
split;[exact(rj_frame fin u o root stack ev rec tail l bs tx msg fence first N Inner I1)|split];
[exact(runtime_msg_state_frame fin u _ _ _ _ _ _ _ _ _ _ _ _ Inner I2)|exact(read_indexes_state_frame fin u _ _ Inner I3)].
- change(negb(bool_decide((n2w 0:word 64)=n2w 0)))with false in Guard.
rewrite evaluate_eqn in Guard;cbn[evaluate_body]in Guard;injection Guard as <-;exact(conj Ix(conj RM Idx)).
Qed.
End Qz1cfa.

Module Qz1cfb.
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
Import Qzd70.
Import Qzd65 Qzd62.
Import Qzd66.
Import Qz14b Qze98 Qze9b Qze9a Qze97 Qze99 Qze96 Qz2c8 Qzdf2 Qz5bc ProtectedGlobal Qz17c.
Definition delete_family:=member_name(List.map strlit ["htab_find_leaf";"memeq"]).
Definition delete_keeps k:=forallb(Qz17c.entry_ok k delete_family)(functions guestAst) && keeps_key k delete_family(function_body guestFn_htab_del).
Lemma delete_globals_checked:List.forallb delete_keeps(List.map strlit ["bs";"ts";"heap_ptr";"cur_cont"])=true.
Proof. vm_compute;reflexivity. Qed.
Lemma delete_global_read {F}(s t:state 64 F)k ret:List.In k(List.map strlit ["bs";"ts";"heap_ptr";"cur_cont"]) ->
code s=guest_table ->evaluate(function_body guestFn_htab_del,s)=(Some(panSem.Return ret),t) ->FLOOKUP(globals t)k=FLOOKUP(globals s)k.
Proof.
intros I C E;pose proof delete_globals_checked as Check;rewrite forallb_forall in Check;specialize(Check k I).
apply Bool.andb_true_iff in Check as(Closed & Body);exact(run_keeps_key k delete_family Closed (_,s) C Body _ _ E).
Qed.
Import Qze9c Qzebd Qzec2 Qz158 Qzeb3 Qzebc.
Import Qzde Qzed2 Qzef6 Qzf00 Qz6f5.
Import Qz1c3a Qzf0d Qz1524 Qz1556 Qz1466 Qz1844 Qz1522 Qz6a5.
Import Qzf51 Qz1551 Qz1566 Qz1560 Qz1538.
Lemma rebase_child_rows_to_runtime {F}(s:state 64 F)bs tx hp msg fence first owns child floor a b:
runtime_tables_owning s bs tx msg fence first owns ->heap_ptr_at s hp ->
child_access_rows s floor child a b ->
load_table(memory s)child 168=load_table(memory s)msg 152 ->load_table(memory s)child 176=load_table(memory s)msg 160 ->
child_access_rows s hp child a b.
Proof.
intros(h & old & fresh & warm & H & Al & Limit & Bsf & Txf & Floor & Top & First & Bs & Ts & Block & Tx & Warm & Group & Unique & Bounds) Ptr C Ac St.
unfold heap_ptr_at in Ptr,H;rewrite Ptr in H;injection H as <-.
inversion Warm as[|? ? ? ? Ba Tail];subst;inversion Tail as[|? ? ? ? Bb End];subst;inversion End;subst.
destruct Ba as((_ & Sa) & _),Bb as((_ & Sb) & _).
cbn[record_offset]in Sa,Sb.
pose proof C as(Pa & Pb & Wa & Wb & Ra & Rb & _);rewrite Ac in Pa;rewrite St in Pb.
unfold load_table in Pa,Pb;unfold gas_cell in Sa,Sb;rewrite Sa in Pa;rewrite Sb in Pb;cbn[theWord]in Pa,Pb.
lazymatch type of Pa with table_address a=table_address ?x=>set(account:=x) in * end.
lazymatch type of Pb with table_address b=table_address ?x=>set(storage:=x) in * end.
assert(Ia:List.In account((old++fresh)++[account;storage]))by(apply in_or_app;right;cbn;auto).
assert(Ib:List.In storage((old++fresh)++[account;storage]))by(apply in_or_app;right;cbn;auto).

assert(Aeq:a=account)by(exact(reusable_address_unique s floor hp a account(proj1 Ra)(proj1(proj1 Group account Ia))Pa)).
assert(Beq:b=storage)by(exact(reusable_address_unique s floor hp b storage(proj1 Rb)(proj1(proj1 Group storage Ib))Pb)).

destruct C as(P1 & P2 & W1 & W2 & L1 & L2 & Apart).
refine(conj P1(conj P2(conj W1(conj W2(conj _ (conj _ Apart)))))).
- split;[rewrite Aeq;exact(proj1(proj1 Group account Ia))|exact(proj2 L1)].
- split;[rewrite Beq;exact(proj1(proj1 Group storage Ib))|exact(proj2 L2)].
Qed.


Import Qz155d Qz16ea Qz1ba Qzd52 Qz1561 Qz153f Qz1522.
End Qz1cfb.

Module Qz1cfc.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz81 Qz1e Qz18 Qz8c3 Qz6a4 Qz6a5 Qz676 Qz515 Qz159 Qz4f Qz54 Qz184 Qz1 Qz670 Qz672 Qz4a Qzd4.
Import Qz64a Qz5ae Qz50e Qz66f Qz5b7 Qz640 Qz63e Qz5ad.
Import Qz16b Qz158 Qz873 Qz874 Qz50 Qz5b2 Qz5b6 Qz5b0 Qz189 Qz54b.
Import lemmas.
Import Qz679 Qz1c6 Qz384 Qz67 Qz15a Qz5b0.
Import panLang.
Import Qz8d5 Qz672 Qz662 Qz17c Qz8d6.
Import Parameters.
Import alignment.
Import Qz3ba Qz3b8 Qz8cc Qz8d7 Qz8d8 Qz3b7 Qz8c5.
Import Qz8dd Qz670 Qz66f.
Import Qz150 Qz173 Qzcde Qzaa1 Qz4f5 Qz55 Qze1 Qz2ac Qz16a Qza9f Qz3b5 Qzef Qz906.
Import Qzcdf Qzc01 Qz9d.
Import Qzceb Qzce5.
Import Qzded Qzad2.
Import Qzdee.
Import Qzddb Qzdef Qzdf0 Qzd64 Qz8f2.
Import Qzdf1 Qzd5d.
Import Qz127b Qz3e3 Qz5f8.
Import Qzf19 Qze97 Qzf76 Qzdf2 Qz158.
Import Qzc08 Qzd60 Qzeff Qze99.

Import Qzc06 Qzf83 Qzebc Qzd65.
Import Qz127c Qz127d.
Import Qz127e.
Import Qzef0 Qzed2 Qzefe Qzf79 Qzf84 Qzf7b Qzeed Qzc0c.
Import Qz1281 Qz6aa.
Import Qz1282.
Import Qz12ae.
Import Qz8b7.
Import Base.
Import words alignment.
Import panSem.
Import Qzd65 Qz6aa Qz6a8 Qzd5d Qze99 Qze97 Qz670 Qzc08 Qz6a5 Qz159 Qzd60 Qz8c5 Qz4f.
Import SourceSemantics Parameters.
Import Qz8d7 Qz2f2 Qz17c Qz450 Qz44f Qz23 Qz197 Qz31b Qz12ac Qz455 Qz18 Qz8e9 Qz5d5 Qze1 Qz31e Qz81 Qzc54 Qz129b Qze97 Qz5 Qz12ab Qz1e Qz159 Qzd6f Qzdda Qzcee Qz4f Qzd14.
Import Qz670.
Import SourceSemantics.
Import Qzcc9 Qz8d7 Qzd13 Qz8e9 Qze78 Qz8e8 Qzc74 Qzab6.
Import Qz1c4a.
Import Qz6a8.
Import Qzd5d.
Import Qz8b8.
Import Qz957.
Import Qz5d5 Qzaff Qzb00 Qzaea.
Import Qz5 Qz3 Qz81 Qze1 Qze0 Qz5bf Qz3ad Qz5c0 Qz317 Qz600 Qz5fa Qz5ff Qz382 Qz3b3 Qz3ab Qz333 Qz3ac ProtectedGlobal Qz6ac Qz628 Qz318.
Import Qz6ad Qz877 Qz330 Qz88f Qz7 Qz18.
Import Qze3 Qz890 Qz8b9 Qz8d0 Qz4a6 Qz4a5 Qz4f9 Qz3b8 Qzf7 Qz159 Qz4f Qz31e Qz2db.
Import Qz23 Qz453 Qz8d4 Qz6aa Qz6a4 Qz6a6 Qz6a5 Qz184 Qz64a Qz1e Qz874.
Import Qz8cb Qz8dd Qz676.
Import Qz8de.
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
Import Qzd59 Qzc08 Qzcca Qzcb7 Qzd5a Qzd4f Qzd52.
Import Qzc09 Qz8c5 Qzd5b Qz5ad Qzc06.
Import Qzd5c Qzd5e Qzd60.
Import Qzd61 Qzd62 Qzc0c Qzd64.
Import Qzd65.
Import Qzd66.
Import Qz670 Qze97 Qze96 Qze98.
Import Qzddd.
Import Ast HostMemory.
Import Qz1c49 Qz1c6 Qz3 Qz1 Qz450 Qz44f Qz23 Qz12a0 Qz18 Qz2ac Qz64 Qzf19 Qz54 Qz55 Qz81 Qzbfc Qz906 Qze3 Qze99 Qze97 Qz5 Qz12ab Qzab5 Qz1e Qz159 Qzddd Qz4f Qz173.
Import asm.
Import Qzc Qz10 Qz4bf Qz4c4 Qz8c Qz7.
Import Qzd3 Qz149 Qz3b9 Qz6ff Qz4ef.
Import Qz415 Qz16d Qz51 Qz50 Qz68 Qz1c Qz42.
Import Qz712 Qz1ca Qz1d2 Qz4d Qz8f Qz5c Qz1cb.
Import Qz86c Qz1d1 Qz2e9 Qz56 Qz4ee Qz2c0 Qz3d2 Qzf7 Qz1c7 Qz175 Qz3b5 Qz320 Qze4b Qz173.
Import Qze4c.
Import Qze4d Qzd81 Qzd80 Qze1 Qze3 Qz63 Qzd7b Qz14a Qz23 Qz2c4 Qz49e Qz2c2 Qze4a Qz1e Qz3de.
Import Qze4e Qze49.
Import Qz4e7 Qze4f Qzdbb Qzdb3.
Import Qz2b5 Qzf2 Qze91 Qze43 Qze93 Qze50 Qzf52 Qzf53 Qzf21 Qzdbc Qzf55 Qz17c ProtectedGlobal.
Import Qzf62 Qzf26 Qzf61 Qzf65 Qz2c5.
Import Qzf66 Qzd78.
Import Qzf64 Qzf63 Qzf45.
Import Qzf69.
Import Qz55.
Import Qzf6d Qz872 Qz480.
Import Qzf6b Qzf57 Qz1cc Qze0 Qzfc Qzf68.
Import Qzf6e Qz2c8 Qzf6f Qzf71 Qz479.
Import Qzebd Qzec2 Qzf76 Qzeed Qz158 Qzd62 Qz4e8 Qz8b1.
Import Qzf7a Qzed2 Qze9c Qze96 Qzc0c.
Import Qzed5 Qzf7c.
Import Qzef0 Qzf7d Qzf7b Qzf14 Qzf13 Qzf15 Qz54b.
Import Qzf83.


Import Qz6aa Qzd4 Qz4a Qz184 Qz67 Qzc08 Qz159 Qz8c5 Qzebc.
Import Qzf84.
Import Qz1c6 Qz3 Qz1 Qz18 Qz185e Qz2ac Qz81 Qz54 Qz5 Qz6a5 Qz4f.
Import Qz8d5.
Import Qzc06 Qz663 Qzc07 Qz662 Qz670.
Import Qzd5e Qzd5d Qzd5f Qz8c3.
Import Qzd64 Qzd6f Qz6a8.
Import Qzd71.
Import Qzdf2 Qzd60.

Import Qzdf4.
Import Qzf0f Qz6f5.
Import Qz1298.
Import Qzefe Qz128d Qz1291.
Import Qze19 Qzd65.
Import Qzdda Qz455 Qz31e Qz319 Qz2f2 Qz197 Qzc54 Qzcee Qzd14 Qz8e9 Qz8d7 Qzd13.
Import Qzddb.
Import Qzde3 Qzde4 Qzcdb.
Import Qze1a Qze1b Qzddc Qzdf7 Qzcda Qzcbf Qzcca Qzde6 Qzdef.
Import Qz679.
Import Qze31 Qzdf5 Qze32 Qze3f Qz621.
Import Qze41 Qzd0e Qzde Qzef6 Qzf0c Qz1283 Qz1284 Qzf01 Qz1285 Qzf1c Qz1286 Qzf18.
Import Qze97 Qze99 Qz8f2 Qz1287 Qz1280 Qz127e Qzf19.
Import Qz1282 Qze1c.
Import Qz1281 Qz1295.
Import Qz1296 Qz1297 Qz1299.
Import Qz12b4 Qz129a Qz12b3 Qz12b8.
Import Qz12ba Qz12bb Qz128a.
Import Qz12bc Qz1288 Qz12be Qzf79.
Import Qz1293 Qz128c Qz128b Qzeb2.
Import Parameters SourceSemantics.
Import Qz5 Qz3 Qzf0d Qze98 Qz1710 Qz170f Qzc0c Qzd65 Qz8c5 Qz6aa Qz1270 Qz4a Qz184 Qzd4 Qze97 Qzc08 Qzc06 Qz6a5 Qz670 Qz159 Qz4f Qz675 Qz11ab.
Import Qz128b Qz128d Qz128c Qz1291 Qzebc.
Import Qz1299 Qz1298 Qz1282 Qz127c Qz12bf Qz1293 Qz1292 Qz1828 Qz1c4b Qz1c4c.
Import Qzf84 Qz1281 Qz1297 Qz185f Qz1295 Qzf19.
Import Qze99 Qzddd Qz1c4e Qz1c4f Qz1c4d.
Import extra.
Import Qz55 Qz56 Qz42 Qz378 Qz2ef Qz50 Qz4a Qz154 Qz384 Qz629 Qz74 Qz51.
Import Qz1c7 Qz600 Qz62f Qz5ff Qz62d Qz5d5 Qz330.
Import Qz631 Qz630 Qz628.
Import Qze3 Qz632 Qz645 Qz646 Qz640 Qz5ad Qz158 Qz189 Qz16b.
Import Qz647 Qz649 Qz648.
Import Qz64a Qz50e Qz607.
Import Qz5af Qz5ae Qz54b.
Import Qz64b.
Import Qz5b9.
Import Qz64d Qz515 Qz5b7.
Import Qz653 Qz652.
Import Qz654 Qz659.
Import Qz65a Qz672 Qz66f.
Import Qz673 Qz153 Qz662.
Import Qz674 Qz14e Qz521 Qz151 Qz527 Qz560 Qz585 Qz549 Qz535 Qz581 Qz51e.
Import Qz675 Qz676 Qz691 Qz68f Qz683 Qz68b.
Import Qz692 Qz679 Qz5ba Qz67a Qz693.
Import Qz6a4 Qz184.
Import Qz6a5.
Import Qz8c Qz6a6 Qz6a2 Qz6a3.
Import Qz6a7 Qz6a8 Qz6a9 Qz64c.
Import Qz6aa Qz677 Qzd4.
Import Qz8d1 Qz8d2.
Import Qz8d3 Qzfc Qz2e9 Qz88e Qz320 Qz41a Qz63 Qz76.
Import Qz8df Qz8eb Qz8d4 Qz6ad Qz44f Qz2ac Qz4a6.
Import Qz8ec Qzbe7 Qz624.
Import Qzcc5 Qz8bc Qz5bd Qz8db.
Import Qzcc6.
Import Qzcc7 Qz8e8 Qz8e9 Qzcc8 Qzab6.


Import Qzcc9 Qz129b.
Import Qz12ca Qz1c52 Qz1c53 Qz1c51 Qz1c4f Qz1c4d Qz185f Qz1c4e Qze99 Qzddd Qz1297 Qz1295.

Import Qze1b Qzdf5 Qzcee Qzd14 Qze2c Qzd0e Qz621 Qz670.
Import Qz12ad Qze97 Qz1281 Qz1280 Qz127e Qzf19.
Import Qz1282 Qz129a Qz12af Qz12b2.
Import Qz1c54 Qz185d Qz1c55 Qzf79.
Import Qz187b.
Import Qz5 Qz3 Qz4f Qz159 Qz150 Qz708 Qz5bb Qz389 Qz173.
Import Qz709 Qz4f8 Qze7 Qz64 Qz1c6 Qz3ab.
Import Qz17c Qzbfd Qzcbb Qzcbc Qzc49 Qz334.
Import Qzad2.
Import Qze1 Qz1e Qz450 Qz18 Qze3d Qz479.
Import Qz81 Qze0 Qz40 Qz67 Qz54 Qz1.
Import Qz1c57 Qz1c56 Qze3e Qz906 Qzab5 Qz1c50 Qz186f.
Import option.

Import Qz2b5 ProtectedGlobal Qz36d Qz1da Qz55 Qz10.
Import Qzbce Qz12c6 Qz12c5.
Import Qz4f Qz67 Qz5 Qz1.
Import Qz87 Qz4d Qz4e Qz2ef Qz334 Qz76 Qz18.
Import Qz3.
Import Qz335 Qz40 Qz88 Qz11c Qz7b.
Import Qz336 Qz337 Qz81 Qz369 Qz7e Qz2d7 Qz2b0 Qz7c Qz2b1 Qz207 Qzc Qz7f.
Import Qz365 Qz8f Qz175.
Import Qzd0 Qzdf Qz393.
Import Qz42.
Import alist.
Import panProps.
Import Qz64 Qz35d Qz364 Qz65 Qz2.
Import Qz394.
Import Qz395 Qz396.
Import Qz82 Qz7 Qz7b Qz26 Qz1c5 Qz38b Qz55 Qz30a.

Import Qzc3 Qz399 Qz79 Qz398.
Import Qz39a Qz39c Qz39b Qz39d Qz39e.
Import Qz39f.
Import Qz3a0 Qz3a1 Qz3a2.
Import Qz3a3.
Import Qz3a4 Qz3a5 Qz35c Qz2b5.
Import Qz3a6 Qz3a9 Qz93.
Import Qz3e9 Qz3e8 Qz3ea Qz3eb Qze0 Qz30f Qz309 Qz63.
Import Qz3ec Qz443 Qz446 Qz447.
Import Qz448 Qz449 Qz411 Qz440.
Import Qz44a Qz44d Qz44b Qz1e Qz23 Qz450.


Import Qz455 Qz454 Qz5f9 Qz382.
Import Qz17a Qze1 Qz17b ProtectedGlobal.
Import Qz17c Qz2f2.
Import Qz319 Qz31a Qz31b Qz31c Qz31d.
Import Qz31e Qz2db Qz2f0 Qz2f1 Qz318.
Import Qze3 Qz601 Qz602 Qz607 Qz5be Qz606 Qz5bc.
Import Qz608 Qz44f Qz44e Qz453.
Import Qz77f Qz173 Qz41a Qz3ae Qz3ac.
Import Qz7c1 Qz8d4.
Import Qz8f6 Qz362 Qz170.
Import Qz3ad Qz333 Qz332 Qz8fe.
Import Qzd0 Qza1 Qz67 Qz20 Qz14a Qz42.
Import Qz19 Qzf0.
Import Qz14c Qzf4 Qzd1.
Import Qz14d Qz41.


Import Qz160.
Import Qz14f Qz7f Qzf Qzc Qz10 Qz73.
Import Qz161 Qz81 Qz162.

Import Qzf2.
Import Qz562 Qz561 Qz51e.
Import Qz159 Qz5b8 Qz4f Qz167 Qz16c Qz156 Qz9d Qz50 Qz51 Qz8c Qz1 Qz8f Qzde Qz16a Qz86 Qz184 Qz670 Qzd4 Qz68 Qz4a Qz152 Qz4d Qz40 Qz5 Qz3 Qz2f5 Qz1270 Qz6c8 Qz151 Qz14e.
Import Qz169 Qz155 Qz639 Qz17e Qz1c Qz6cc.
Import Qz63a Qz502 Qz594 Qz504 Qz6b7 Qz6b6 Qz6b8 Qz6be Qz183 Qz186 Qz6c3 Qz505 Qz150 Qz554 Qz16b Qz18 Qz153 Qz58c Qz584 Qz18c Qz17f Qz182 Qz53d Qz54 Qz6c9 Qz524 Qz14b Qz166 Qz6c7.
Import Qz1272 Qz1271 Qz5ba Qz3ab Qz6b9 Qz158 Qz6c0 Qz6cd Qz52d Qz653 Qz655 Qz2ac Qz6bc Qz6ba Qz6bb.
Import SourceAllocation.
Import Qz135e.
Import Qz1362.
Import Qz1363 Qz1272 Qz1866.
Import Qz64c.



Import Qz8b0 Qz8b5 Qz1da.
Import Qz8b6 Qzd66.


Import Qze67 Qzdf7 Qz120 Qzdb.
Import Qze65.
Import Qze73 Qze71.

Import Qzf21 Qzf22 Qzf25.

Import Qz1598 Qz1599.
Import Qz1888.
Import Qz3ca.

Import Qze6c.
Import Qze6b Qz4eb Qz4e9.
Import Qz4be Qz4b9 Qz4bf Qz4bd Qz4bc.

Import Qzf64.
Import Qzfb1 Qz1886.
Import Qz1887 Qze66 Qzf23 Qze6d Qz4c0 Qzf24.




Import Qzddd.




Import Qzf04 Qz4f4 Qz4f0 Qz755 Qz4f2 Qzf05 Qz4f6.



Import Qz74d Qz74e Qz757.
Import Qz159b Qz159d.
Import Qz1784.
Import Qz6aa Qz8c5 Qzd65 Qzc0c Qze97 Qz1321 Qze99.
Import Qz1982.

Import Qz1b28.
Import Qz75.
Import Qz1b34 Qz1b2b Qz1b26 Qz2ef Qz19d2 Qz1b33 Qz1b2a Qz18b4 Qzfbb Qz123d Qz49.
Import Qz1b1d.
Import Qz1b38 Qz15b0.
Import Qz1b43 Qz1b48 Qz1b4a Qz1b44 Qz1cb.

Import Qz1b49 Qz48b Qz3c6 Qz1b47 Qz1ca Qz1984.


Import Qzfcc Qz1a8 Qz1197 Qz1abc Qz17d Qzf98.
Import Qz1b4b.
Import Qz1b4e.

Import Qz1305 Qz1303.
Import Qz1b4f Qze01 Qz1b50.
Import Qz12d2 Qz12d4.
Import Qz1897 Qz1894 Qz4b7.

Import Qzf07 Qzf02.
Import Qzf0a Qzf44 Qzf43.
Import Qz1596 Qz8b4 Qz4e8.
Import Qz159a.
Import Qz1883 Qz1885.
Import Qz1890.
Import Qz1898 Qz189a Qzf.
Import Qz157c Qz157e.
Import Qz189b Qz1591 Qz1593 Qzf2e.
Import Qz189c Qz189d Qz1587 Qz1594 Qz2ee Qz3c8 Qz3c9.


Import Qz1b65 Qz1377 Qz670.
Import Qzf46 Qz5d5.

Import Qz1b59 Qz132e.
Import Qzf61 Qzf26.
Import Qz12fe Qz15a6 Qzdde.
Import Qz1b3f Qz1b5c Qzdbc.
Import Qz1b5d Qz1b62 Qz172f Qz197f Qz172e.
Import Qz1b63 Qz18bd.
Import Qz1b42 Qzf6b Qz86c Qz2c0.


Import Qz1c18 Qz1c17.
Import Qz470 Qz899.
Import Qzc Qz10.
Import Qz2e5.
Import Qz1b6c Qz1b9 Qz133e Qzf0c Qz1349 Qz1364.
Import Qz1b6e Qz1311.
Import Qz1afe.
Import Qz1aea Qz1ae9.

Import Qz1afa.
Import Qz1b6f Qz1aa2 Qzf0d Qz1828.
Import Qz1b10 Qz1ab1.
Import Qz1b71 Qz1b70 Qz8f2.
Import Qz1b0f Qz1b73 Qz5f7.
Import Qz1b1c Qz1bb7.
Import Qz1b1e Qz1ac2.
Import Qz1b25.
Import Qz1b24.
Import Qz1bbe.
Import Qz1be5 Qz1be4 Qz1be3.
Import Qz1b36 Qz1b35 Qz1b29 Qz1983 Qz1010.
Import Qzf59.
Import Qzf57 Qzf5c.
Import Qzf5d.
Import Qz136f Qz136c Qz1369 Qz1279 Qz1372 Qz159 Qz1980 Qz1375 Qz170f Qz10ff Qz18a0.

Import Qz1957 Qz60b Qz1874 Qz1882.
Import Qz18a4 Qze86 Qz195a.
Import Qze63.
Import Qz18a5 Qz18ad Qz3e3 Qze82 Qz458 Qz318 Qz45c Qz12a6 Qz321 Qze78 Qz3dc.
Import Qz195c.
Import Qz195b.

Import Qz18ac.
Import Qz6ed Qz86b Qz6b4 Qz60f.
Import Qz1958 Qze91 Qz49e Qz2c4 Qze43 Qz4b6 Qz378 Qz704 Qze72.

Import Qzd78 Qzf5e Qze75 Qzf3.

Import Qzf56.
Import Qz88c.

Import Qz1d1 Qz7 MessageFields.

Import Qz186f Qz31b Qz71b.
Import Qz1376 Qz1959 Qz1b68 Qz188e.

Import Qz1867 Qz6c0 Qz135f Qz6ba Qz1273 Qz1271 Qz6b7 Qz16b Qz184 Qz3ab Qz4f.
Import Qz1374.
Import Qz1be7 Qz1b66 Qz1b64 Qz1be6 Qz1981 Qz1be8.
Import Qz1bea Qz1240 Qze5f Qz171a.
Import Qz1cc Qz189f.

Import Qz1b67.
Import Qz872 Qze0.
Import Qz712 Qz8f Qze89.
Import Qz1011 Qz978 Qz1b58 Qz370.


Import Qz1b4c Qz48e Qz48f Qz490 Qz1cd Qz101f Qz2e9 Qzd7f.
Import Qz1b56 Qzfc.
Import Qz1beb Qz1b4d Qz1bed Qzf0 Qz1c6 Qz1c7 Qze50.


Import Qz2da.
Import Qz2db.
Import Qz2dd Qz197.
Import Qz2de Qz2f2.
Import Qz2f3 Qz1e.
Import Qz313 Qz314 Qz315.
Import Qz316 Qz31e Qz2dc.
Import Qz323 Qzef Qz35.
Import Qzd0 Qz3e5 Qz173.
Import Qz3e6 Qz2c5 Qz3de.
Import Qz3e7 Qz461.
Import Qz325.
Import Qz148 Qzf2.
Import Qz463 Qz465.
Import Qz468 Qz467.
Import Qz326 Qz44a Qze3 Qz1b4 Qz3e1.
Import Qz46d.
Import Qz471 Qz472 Qz46f Qz46c Qz54.

Import Qz473.
Import Qz17c Qz16f Qz17a Qz466.
Import Qz474 Qz469 Qz2c Qz1a9.
Import Qz475.

Import Qz477.
Import Qz478.
Import Qz47c.
Import Qz47d.
Import Qz47e Qz47f.
Import Qz480 Qz482.
Import Qz2e2.
Import Qz2c8 Qzd2 Qz3be.
Import Qz486.
Import Qz488 Qz489 Qz2b4 Qz2b2 Qz462.
Import Qz48a.
Import Qz48c.
Import Qz495 Qz3e4 Qz3df.
Import Qz2b5 Qz496 Qz497 Qz3c0 Qz3c5 Qze4 Qz3bf Qz55 Qz3d1 Qz2e3.

Import Qz1bec Qz498.
Import Qz1c1a Qz1c19 Qz1c1b.
Import Qz1c1c Qz1c20 Qz1c1e Qz1c1d.
Import Qz1c21 Qz1c22 Qz1c1f.
Import Qz1b27 Qz1899 Qz188c Qz1b51.
Import Qz36e Qz12c7 Qzc54 Qz1c23.

Import Qzf34 Qzf36.
Import Qz11c7 Qz1ae7 Qz450 Qz23 Qz624 Qz625 Qz121d.
Import Qz1aef Qz4f5 Qz4bb Qz1c Qz1d2 Qz185 Qz1af2 Qz1af1.
Import Qz1892 Qze6a Qze68 Qz1af6.
Import Qzf33.
Import Qz1af5 Qz165f.
Import Qz1af8 Qz1afb Qz1595 Qz476.
Import Qz479.
Import Qz1afc Qz1aeb.
Import Qze6e Qz4c4 Qz17b ProtectedGlobal.
Import Qz1aec Qz1aed Qz4c6 Qz491.
Import Qz8c Qzed Qz744 Qzeb Qz1b3 Qz1b0 Qz1bd Qza1.
Import Qz1af0 Qz67 Qz4b5 Qzf09 Qzec.
Import Qz40.
Import Qz6e3.
Import Qz429 Qz1aee Qz190.
Import Qz1ae6 Qzf35 Qz1b07 Qz1ae8 Qz1af7 Qz60c.
Import Qz1b08 Qz1b09 Qz1b0a Qz1b06 Qz1b03 Qz1b05 Qz1895 Qz1aff Qz1889 Qz1577 Qz1576 Qz1580 Qz1582 Qze92.
Import Qz1b11 Qz1b16 Qz1b1a Qz1b1b Qz1ac0.
Import Qz5 Qz3 Qz1 Qzb Qzf99 Qz4a Qzd4 Qzde Qz18 Qze9 Qzea Qz127b Qze6f Qz6f5 Qz3c3 Qz63 Qze93 Qz2c2 Qz4d Qz68 Qz18e Qz50 Qz8b1.
Import Qz189e Qz1893 Qz188f Qz188b Qz1881 Qz188a Qz1597 Qz2ec.
Import Qz12c1 Qz9d Qz3b9.
Import Qz1b12 Qzfc1 Qz1ada Qzfc0 Qz81 Qze1 Qz2ac Qzd7b Qz51 Qz3d2 Qzd3 Qz149.
Import Qz1b13 Qz1b14.
Import Qz1b15 Qz165e Qz14f9.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Submission.
Import Qz1f0 Qz1f1 Qz1f7 Qz3e1 Qz14ef Qz19d6 Qz19ea Qz8a8 Qz186d Qz84c Qz208 Qz8a7 Qz85b Qz854.
Import Qz1a95 Qz19fb Qz19fe Qz1454 Qzcb8.
Import Qz1a97.

Import Qz1aa3.
Import Qz1e Qzd4 Qz8af Qz899 Qz8b2 Qz321 Qz1da Qze1 Qze3 Qz895 Qz1b4 Qz2e5 Qzc Qz10 Qzf Qz4e8 Qz8b4 Qz703 Qz54 Qz1c6 Qz8f Qz173.
Import Qzf02 Qz1a9 Qze6a Qz2ac Qz472 Qz1b3 Qz46f Qz40 Qzf03 Qz55 Qz2c Qze6b.
Import Qzf3b Qzf3d Qzf39 Qzf44 Qzf42 Qzf2e Qze93.
Import Qzf45.
Import Qz31f Qz32a Qz327 Qz330 Qzf46.
Import Qzf47.
Import Qz318 Qz3b8 Qz3b7 Qzf48 Qz325 Qz326 Qzf49 Qz4ff.
Import Qzf4a Qzf4b Qzef6 Qzef5.
Import Qz46d Qz1af Qz1b0.
Import Qzf51 Qzf4e Qz64f Qz64e Qz629 Qzf4f Qz17c Qz3e4.
Import Qz187f Qz499 Qz467 Qz1c7 Qze50.
Import Qzf50 Qz6f8 Qz8ad Qz45a Qz5d5.


Import Qz1aae.
Import Qz1ab1 Qz1ab2 Qz23 Qz450 Qzc85.
Import Qz1ab3 Qz152b.
Import Qz1ab5 Qz1ab9.
Import Qz1aba Qz1abb Qz1abe Qzf98 Qzfa2 Qz1abd Qz63 Qz2c0.
Import Qz1abf Qz1ac2.
Import Qz1ac3 Qz1ac7 Qz165e Qz473 Qz479 Qz31e.
Import Qz1aa2 Qz1ab4 Qz1ac9.
Import Qz4f5 Qz4f6 Qze6c Qze71 Qze73 Qze6f Qz2b5 Qze72 ProtectedGlobal Qz2c2.
Import Qz3 Qz5 Qz81 Qzde Qz4a Qz1 Qzf26 Qz17d Qz4f2 Qz127b Qzf21 Qz8b1 Qz18.
Import Qz165f Qzf28 Qz1aca Qz1acb Qz1ac1 Qz1ac0 Qz12d4 Qz12d2 Qz12c1.
Import Qz1acc Qz1017 Qz120 Qzdb Qz1acd Qz1ad9 Qzfbb Qz1c Qz1595 Qz8c Qz3d2 Qz149 Qzd7b Qzd3 Qz47f Qzed Qzec Qz4b5 Qz1593 Qz476 Qzfc1 Qz1ada Qzf9a Qz6f5 Qzfb0.
Import Qz1011 Qz1010 Qz61c.
Import Qz1b1c Qzfd Qz16a Qz1b1f Qz1ade Qz1adc.
Import Qz1abc Qz1b1d Qz1b16 Qz49 Qz18e Qz1ae2.
Import Qz1af8 Qz1af5 Qz1b08 Qz188c Qz189c Qz1375 Qz1376 Qz1867 Qz1372 Qz1377 Qz136f Qz1981 Qz189f Qz1899 Qz1374.
Import Qzd60 Qze97 Qzd65 Qze99 Qzdef Qz8f2 Qz9d Qzc01.
Import Qz165b.
Import Qz1aaf Qz670 Qz6a8 Qzf0d Qz1b11 Qz1b10.
Import Qz1b1e.
Import list.
Import Qz1b20 Qz4f2 Qz1b21 Qz1b22 Qz1b23 Qz1b24.
Import Qze63 Qz3c9 Qz1312 Qz188a Qz479.
Import Qz1afe Qz15af Qz1981 Qzf0d Qz189f Qz1374 Qz1899.
Import Qz1369 Qz136f Qz136c Qz1372.
Import Qz188c Qz189c Qz1375 Qz1376 Qz1867.
Import Qza Qz1a Qz2e Qz2f Qz1c Qz7 Qz9 Qz4 Qz19.
Import Qz77 Qz28 Qz20 Qz21 Qz27 Qz38 Qz37.
Import Qz83 Qz7f Qzcf Qzc8 Qzc7 Qzc Qz10 Qz80.
Import Qz4d Qz5c.

Import Qzd1.
Import Qzd2.

Import Qzd3.
Import Qz4e Qz63 Qz9f Qzdd Qz42 Qz73.

Import Qzf2 Qz2c3 Qz2c0 Qz1bf Qz2b7.
Import Qz2c4.
Import Qz40.
Import Qz6b3 Qz6b4 Qz6b1.

Import Qz6bd Qz3ab.
Import Qz3 Qz5 Qz1 Qzd4 Qz2bd Qz67 Qz2bf Qz6af Qz6b0 Qz50 Qz51 Qz2b6 Qz8c Qz18 Qz68 Qzde Qz4a.
Import Qz2be Qz1274 Qzd7a Qz2c2 Qz76 Qz4e8 Qz6b2 Qz6ae Qz60f ProtectedGlobal Qz2b5 Qz54.
Import Qz6bc Qz6bb Qz6ba.
Import Qz1275 Qz1273.
Import ffi.
Import Qz2e3 Qz2c7.
Import Qzeb.
Import Qz3bd Qz2eb Qz1bd Qz2ea.
Import Qz2c9.
Import Qz3bf.
Import Qz3c0.
Import Qz2ed Qz3c1 Qz3c2 Qz2ca Qz2e2.
Import Qz3c4 Qz3c7 Qz3c3.
Import Qz3ca.
Import Qz3d1 Qz3cd.
Import Qz3d3 Qz3dd.
Import Qz3e1.



Import Qz3e2 Qz327 Qz60a Qz469.
Import Qz717.
Import Qz706.
Import Qz6bc Qz6bb Qz6c4 Qz2bf Qz2b6.
Import Qz1276.
Import Qz1275 Qz1278 Qz1277.
Import Qz127a Qz136b Qz134e Qz1044.
Import Qz1368 Qz1352 Qz1350.
Import Qz76 Qz335.
Import Qz1370 Qz1363 Qz6c0 Qz1270.

Import Qz710 Qz1371.
Import Qz1128.
Import Qz134f Qz1373.

Import Qz136e.
Import Qzdcd Qzdd3.


Import Qz1395 Qz1321.
Import Qz1896 Qz1323 Qz1273 Qz135f.
Import Qz148.
Import Qz1279 Qz1369.

Import Qz1828 Qz170f.


Import Qze86 Qz10ff.
Import Qz18a1 Qz3c8 Qz3db Qz8b3.
Import Qz15b0 Qzddd.
Import Qz18ba Qz18b9.
Import Qz1866.
Import Qz1432.
Import Qz157 Qz167 Qz12f.
Import Qz154 Qz156 Qz152 Qz86.
Import Qz155 Qz9e Qz169 Qz16b Qz16c.

Import Qz17e Qz183.
Import Qz14e.
Import Qz186.
Import Qz187 Qz188.
Import Qz189.
Import Qz500.
Import Qz501 Qz166 Qz16a Qz14b.

Import Qz50f Qz5b1 Qz5b0.
Import Qz153 Qz6b8 Qz6b7.
Import Qz6b9 Qz6b6 Qz569 Qz378.
Import Qz1c5a Qz1c23 Qz6ba.
Import Qz509 Qz507 Qz165 Qz15a Qz50d Qz50c Qz164.
Import Qz50e Qz514 Qz163.
Import Qz151 Qz51c Qz505.
Import Qze9d Qze95.
Import Qze9e Qze9f Qz582 Qzea2.
Import Qzd84 Qz52c Qz54d Qz521 Qzea3 Qzea4 Qzea5 Qze94 Qzea7 Qz52d Qz2f5 Qze9a Qzead Qz527.
Import Qzeae Qzeb5 Qzeb2 Qzea8.
Import Qzeb6 Qz515.
Import Qzeb7 Qzeb8 Qzeb3.
Import Qz54b.
Import Qzed5 Qzee5 Qzee1 Qzee4 Qz66e.
Import Qzee9 Qz5ae Qzed4.
Import Qzcd5 Qze9c.
Import Qzef9.
Import Qzefd Qzefa.
Import Qz64c Qz334.
Import Qz1c21 Qz1c22.
Import Qz4b7 Qz4bc Qz4b9 Qz9d.
Import Qzf06.
Import Qzf2f Qzf30 Qzf32 Qz620 Qz61f.
Import Qzf33 Qz157f.
Import Qz1889 Qz188b Qz189e Qz1893 Qzf31.
Import Qz1ab8 Qz1a9f Qz1ae7 Qz121d Qzcf2.

Import Qz1b6f Qz1af4.
Import Qz1aa2 Qz1aff Qz1895 Qz1aeb Qz3c9 Qz1312 Qz476.
Import Qz1af8 Qz152b Qzf0d Qz1374 Qz1af5.
Import Qz121e Qz11c7 Qz625 Qz927 Qzd2a.
Import Qz1580 Qz1577 Qz157d Qze68 Qze6a Qze6b Qz1576 Qz165d Qze72 Qz165e.
Import Qz1660.
Import Qz1b08 Qz189c Qz1375 Qz1867 Qz1372 Qz1377.
Import Qz1784 Qz1659 Qz1b0b Qz17f8.
Import Qz1c5e.
Import Qz1ba8.

Import Qz60e.
Import Qz610 Qz611.
Import Qz61a.
Import Qz89b Qz8ae Qze35 Qzd79 Qzaad Qz6f8 Qz8ad.
Import Qzd07 Qz3b4.
Import Qz75 Qz718 Qz6b1 Qz172e Qz172f Qz1730 Qz2ec.
Import Qzd0b Qzd0a Qz45c.

Import Qze5c Qz1870 Qz3e4 Qz321 Qz326.
Import Qz1881 Qz740.
Import Qz18a2 Qz171a Qz18a4 Qz1597 Qz5f7 Qz1880 Qz60f Qz189a Qz36e Qz329 Qz328 Qze6f Qze34.
Import Qz8b4 Qze63 Qz473 Qz3df Qz49f.
Import Qz18ac Qz60d Qz60c Qz477.
Import Qz1732 Qz18ad Qz18a5 Qz1c60 Qz1980 Qz1376 Qz136c Qz1b5d Qz188e Qz136f Qz771 Qz36d Qz6b4 Qz18b3 Qz1731.
Import Qz18bd Qz3dc Qz18a0.
Import Qz188c Qz189f Qz188a Qz60b.
Import Qz1874 Qz1898 Qz1957.
Import Qz1be6 Qz1981 Qz1b67.
Import Qzcd0.
Import Qzdf5 Qze19 Qz8b8 Qz957 Qzaff Qzb00 Qzaea.
Import Qz5bf Qz17c Qz3ad Qz5c0 Qz317 Qz600 Qz5fa Qz5ff Qz382.
Import Qz3b3 Qz3ab Qz333 Qz3ac ProtectedGlobal Qz6ac Qz628 Qz318 Qz6ad Qz876 Qz877.
Import Qz32b Qz88f Qz173 Qz7 Qz55 Qz4ff.
Import Qz32a Qz890 Qz8b9 Qz8d0 Qz4a6 Qz4a5 Qz4f9 Qz3b8.
Import Qz2db Qz2ac Qz453 Qz8d4 Qz6a6 Qz64a.
Import Qz44a Qz874 Qz8cb Qz8dd Qz676 Qz8de Qz8ec Qz8eb.
Import Qz8f3 Qz8ea Qz8e6 Qz7c5 Qz8f4 Qz362 Qz883 Qze6 Qz8f5 Qz8fd Qz8fe Qz8ff.
Import Qz908 Qz8f6 Qzae4 Qzae5 Qzb01 Qzae6 Qzb02 Qzb03 Qzb1d Qzb5f Qzb9c Qzb1e.
Import Qzb5c Qzb5b Qz82c Qzb9d Qzba0 Qz31b Qzc4a Qzc53 Qzc54 Qzc55 Qzc7f.
Import Qzc80 Qzc75 Qzc49 Qzc81 Qzc87 Qzc85 Qzc88 Qz624 Qzcab Qzcac Qzc77.
Import Qzc63 Qzc60 Qz2e9 Qz4fa Qzcad Qz1c2 Qzcb0 Qzcaf Qz1c3 Qzcb3 Qzcb8.
Import Qzcb9 Qzd1f Qzd20 Qzd21 Qzd22 Qzd23 Qzd45 Qzd43 Qzd41 Qzd46 Qzd57 Qzd58.
Import Qzcc1 Qzcc3 Qzcc2 Qzc0b Qzd59 Qzcca Qzcb7 Qzd5a.
Import Qzd4f Qzd52 Qzc09 Qzd5b Qz5ad Qzc06 Qz663 Qzc07 Qz662 Qzd5e.
Import Qzd5d Qzd5f Qz8c3 Qzd64 Qzd6f Qz6a8 Qzd71 Qzdda Qz455 Qz319 Qz2f2.
Import Qzcee Qzd14 Qz8e9 Qz8d7 Qzd13 Qzddb Qzde3 Qzde4 Qzcdb Qze1a Qze1b.
Import Qzddc Qzdf7 Qze1c Qzcda Qzcbf Qzde6 Qzdef Qzd66 Qze31 Qze32.
Import Qze3f Qz621 Qze41 Qzd0e Qz1283 Qz1284 Qzf01 Qz1285 Qzf1c.
Import Qz1286 Qzf18 Qze99 Qz1287 Qz128a Qz1280.
Import Qz1295 Qz1297 Qz12b4 Qz12b3 Qz12b8 Qz12ba Qz12bb.
Import Qz4bf Qz4c4 Qzd3 Qz149 Qz3b9 Qz6ff Qz4ef Qz415.
Import Qz16d Qz1c Qz712 Qz1ca Qz1d2.
Import Qz86c Qze4a Qz1d1 Qz56 Qz4ee Qz2c0 Qz175 Qz3b5 Qz320 Qze4b.
Import Qze4c Qze4d Qzd81 Qzd80 Qz6f5 Qzd7b Qz14a Qz2c4 Qz49e Qz2c2 Qz3de.
Import Qze4e Qze49 Qz4e7 Qze4f Qzdbb Qzdb3 Qz2b5 Qze91.
Import Qze43 Qze50 Qzf52 Qzf53 Qzdbc Qzf55 Qze96 Qzf62.
Import Qzf61 Qzf65 Qz2c5 Qzf66 Qzd78 Qzf64 Qzf63 Qzf69.
Import Qzf6b Qzf68 Qzf6d Qz872.

Import Qzf94 Qzf95.
Import Qz9a6 Qz12d1 Qz12dd Qz12e2 Qz12e7.


Import Qz12e9 Qz12cd.

Import Qzf6f Qz31e Qz479.
Import Qz17a Qzf74 Qz871 Qzf71 Qzf70 Qz17b Qz2c8.
Import Qzf6e Qzf75 Qz4f5.
Import Qzf89.

Import Qzf90 Qzf8b.
Import Qze67 Qzf92 Qz150.
Import Qzf93 Qzf91.
Import Qzf8a Qzf8c Qzf96.
Import Qz12eb.
Import Qz105f Qz12fc Qz12ea.

Import Qz1c65 Qz12fd.

Import Qz187b.
Import Qz1da Qz1b0 Qz1a9 Qz1b3.
Import Qzf44 Qzf Qz1b4 Qz1c66 Qzf45.
Import Qz1cd5.
Import Qz1c17 Qz1cd6 Qze1 Qze3.
Import Qz1cd7 Qz1cda Qz702 Qzf73 Qz480.
Import Qz1cdb Qz1cdc Qz1cd3 Qzf57.
Import Qz1cdd Qz1ce1.
Import Qz1ce4 Qzf97 Qz12e8 Qz1cca.
Import Qz1ce9.
Import Qz1345 Qz1cea Qz450 Qz3be.
Import Qz1959 Qz1ceb.
Import Qz1cec.

Import Qz1ced.
Import Qz1cee Qz472 Qz2e5 Qz46f.
Import Qz1cf7.

Import Qz1c5d Qz1c5f.
Import Qz1 Qz4d Qz67 Qzdd Qz8f Qzef Qzd0 Qza1 Qzf0 Qz2c.
Import Qzf1.
Import Qz4c Qz42 Qzf2.
Import Qzf3 Qz51 Qz50 Qzd1 Qzf4 Qz5c Qzf5 Qzde.
Import Qzf6 Qzdb Qz122.
Import MessageFields Qz4e Qz4a Qz40.
Import Qz1cf Qz1d0.
Import Qz2b7 Qz2b8.


Import Qz197.
Import Qz2df Qz2e0 Qz2e1.
Import Qz2ee.
Import Qz6aa Qzd4 Qzef0 Qz1282 Qz1281 Qzc0c Qz54 Qzed2 Qz6a4 Qze97 Qz159 Qzd60 Qz8c5 Qzebc.
Import Qz1c59 Qz1c4e Qz1c58 Qz2ef Qzbfc.
Import Qzf27.
Import Qzed Qzec Qz4b5.

Import Qz23 Qz1e Qz165f Qz130c Qz1af Qz1bf0 Qz3d2.
Import Qz68 Qz44f Qz5d5 Qz330 Qz63.
Import Qz1304.
Import Qz1cb Qz178 Qzf9 Qz177 Qz176 Qzfc Qz3 Qze0 Qzc Qz10 Qz11 Qz18 Qzc7 Qz80 Qzcf Qz106.
Import Qz5 Qz1cc Qz81 Qzf7 Qz1c7.

Import Qz1bec Qz1bed Qz1c19 Qz1c1b Qz1c1d Qz1c1e Qz1b26.
Import Qz1c5b Qz1cf8 Qz1bf1 Qz1c1f Qz186f.
Import Qzf46 Qz12d4 Qz12d2 Qze70.
Import Qz12d5 Qz12d7.
Import Qz12d9 Qz4f.
Import Qz12da.
Import Qz133c Qzf28 Qz895 Qzf3b Qzf39 Qzf21.
Import Qz133d Qz1310 Qz130e Qz130f Qzf3d Qzf42.
Import Qz133e.
Import Qz1899.
Import Qzeff Qzf79 Qz1c4d.
Import Qzebd Qzec2 Qzf76 Qzeed Qzd65 Qz6a5 Qz158 Qzc08 Qz670 Qzd62 Qz4e8 Qz8b1.
Import Qz1c6 Qz906 Qz184 Qz8c.
Import Qzf77 Qzf11.
Import Qzf86 Qzf87 Qzf78.
Import Qzf88 Qz127b Qz12c1.
Import Qz1296 Qz1299 Qzf19.
Import Qz8f2 Qz12bc Qz12de Qz127f Qz127e Qz129a Qz12e4.
Import Qz12e6 Qzdf2.
Import Qz18d.
Import Qzf84 Qz12e5.
Import Qz1cfa Qz1cf9 Qz1b51 Qz1c5c.
Import Qzf6c Qz12fe Qzf72 Qzf26 Qz1305 Qz701 Qz185 Qz1cfb Qzef6 Qzf0c Qz679 Qzc14 Qze89 Qz491 Qz48f Qze05 Qz18e Qz4c6 Qz1a8 Qz1b27 Qz1300 Qze93.


Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.

Definition bal_charge:prog 64:=panLang.Call(Some(None,None))(strlit "charge_gas")[panLang.Var Local(strlit "c")].
Definition bal_warm:prog 64:=panLang.Call(Some(None,None))(strlit "warm_after_charge")[panLang.Var Local(strlit "addr");panLang.Var Local(strlit "c")].
Definition bal_tail:prog 64:=match site [nested;nested;nested;right_seq;right_seq](function_body guestFn_op_balance) with panLang.DecCall _ _ _ _ q=>q|_=>panLang.Skip end.
Example op_balance_shape:function_body guestFn_op_balance=
panLang.DecCall(strlit "av")(Comb[One;One;One;One])(strlit "stack_pop")[]
(panLang.DecCall(strlit "addr")One(strlit "to_address_masked")[panLang.Var Local(strlit "av")]
(panLang.DecCall(strlit "c")One(strlit "access_gas_cost")[panLang.Var Local(strlit "addr")]
(panLang.Seq bal_charge(panLang.Seq bal_warm(panLang.DecCall(strlit "a")One(strlit "get_account")[panLang.Var Local(strlit "addr")]bal_tail))))).
Proof. reflexivity. Qed.



(* One DecCall step: either the callee returns and the continuation runs, or the callee's EvmErr is the result. *)
Lemma dec_step {F} root(start s t:state 64 F)key sh f es q r:
reached root start(DecCall key sh f es q)s ->evaluate(DecCall key sh f es q,s)=(r,t) ->finish_or_error r ->
exists b ls rt r0 z,Qz81.entry_call s f es b ls rt /\reached root start b(set_locals ls(dec_clock s)) /\
evaluate(b,set_locals ls(dec_clock s))=(r0,z) /\finish_or_error r0 /\
((exists val,r0=Some(panSem.Return val) /\reached root start q(set_var key val(set_locals(locals s)z)) /\
exists last,evaluate(q,set_var key val(set_locals(locals s)z))=(r,last) /\state_frame t=state_frame last) \/
(exists tag ex,r0=Some(Exception tag ex) /\r=r0 /\state_frame t=state_frame z)).
Proof.
intros Site E Fl;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A;[|injection E as <- <-;contradiction].
destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:L;[|injection E as <- <-;contradiction].
destruct(clock s=?0)eqn:Tick;[injection E as <- <-;contradiction|apply N.eqb_neq in Tick];rewrite fix_clock_evaluate in E.
assert(Entry:Qz81.entry_call s f es b ls rt)by(exists vs;auto).
assert(In:reached root start b(set_locals ls(dec_clock s)))by(eapply reached_child;[exact Site|exact(bound_run _ _ _ _ _ _ _ _ _ Entry)]).
destruct(evaluate(b,_))as[[res|]z]eqn:Call;[destruct res as[| | | |v|tag ex|evt]|];try solve[injection E as <- <-;contradiction].
- destruct(_ && _)%bool eqn:Sh in E;[|injection E as <- <-;contradiction].
apply Bool.andb_true_iff in Sh as[S T];apply bool_decide_spec in S,T.
exists b,ls,rt,(Some(panSem.Return v)),z;split;[exact Entry|split;[exact In|split;[exact Call|split;[exact Logic.I|left]]]].
exists v;split;[reflexivity|split;[eapply reached_child;[exact Site|eapply continuation_run;eassumption]|]].
destruct(evaluate(q,_))as[r1 last]eqn:Tail;injection E as <- <-;exists last;split;reflexivity.
- injection E as <- <-.
exists b,ls,rt,(Some(Exception tag ex)),z;split;[exact Entry|split;[exact In|split;[exact Call|split;[exact Fl|right]]]].
exists tag,ex;split;[reflexivity|split;reflexivity].
Qed.

Lemma seq_step {F} root(start s t:state 64 F)p q r:
reached root start(Seq p q)s ->evaluate(Seq p q,s)=(r,t) ->
(exists o,evaluate(p,s)=(Some o,t) /\r=Some o) \/(exists u,evaluate(p,s)=(None,u) /\reached root start q u /\evaluate(q,u)=(r,t)).
Proof.
intros Site E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(p,s))as[[o|]u]eqn:P in E.
- left;injection E as <- <-;exists o;split;[exact P|reflexivity].
- right;exists u;split;[exact P|split;[eapply reached_child;[exact Site|exact(seq_right_run _ _ _ _ P)]|exact E]].
Qed.

Lemma standalone_no_return {F}(s t:state 64 F)f es v:evaluate(panLang.Call(Some(None,None))f es,s)=(Some(panSem.Return v),t) ->False.
Proof.
intros E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _);[|discriminate E].
destruct(lookup_code _ _ _)as[[b[ls rt]]|];[|discriminate E].
destruct(clock s=?0);[discriminate E|];rewrite fix_clock_evaluate in E.
destruct(evaluate(b,_))as[[res|]z];[destruct res|];try discriminate E;
repeat match type of E with context[if ?c then _ else _]=>destruct c end;try discriminate E.
Qed.

(* The carrier through the BALANCE operand prefix. *)
Definition bal_inv {F}(o:state 64 F)root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b(x:state 64 F):=
nested_frames root stack((ev,rec)::tail) /\rj_inv o ev rec tail l bs tx msg fence first x /\
linked_frame_state x ev rec bs pl rows n bo arr tx log builder msg fence first a b /\lookup_handles x bs pl rows n bo arr tx log builder msg fence first.

Lemma has_word_set_same {F}(s z:state 64 F)k v:has_word(set_var k(ValWord v)(set_locals(locals s)z))k v.
Proof. unfold has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide(k=k))as[_|Ne];[reflexivity|congruence]. Qed.
Lemma has_word_set_other {F}(s z:state 64 F)k k' v w:k<>k' ->has_word s k' w ->has_word(set_var k v(set_locals(locals s)z))k' w.
Proof. unfold has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide(k=k'))as[E|_];[congruence|tauto]. Qed.

Lemma bal_pop_step {F} body(start s t o:state 64 F)root stack ev rec tail l bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qz8b7.builder_region)msg fence first a b key sh q r:
mapped start ->reached body start(panLang.DecCall key sh(strlit "stack_pop")[]q)s ->
bal_inv o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b s ->
evaluate(panLang.DecCall key sh(strlit "stack_pop")[]q,s)=(r,t) ->finish_or_error r ->
rj_inv o ev rec tail l bs tx msg fence first t \/
exists u last,reached body start q u /\mapped u /\bal_inv o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b u /\
evaluate(q,u)=(r,last) /\state_frame t=state_frame last.
Proof.
intros Mst Site(N & Ix & LF & LH)E Fl.
pose proof(path_mapped _ _ _ _ Mst Site)as Ms.
destruct(nested_frame_geometry _ _ _ N)as((Fr & Gap & _) & _).
destruct(dec_step body start s t key sh _ [] q r Site E Fl)as(bd & ls & rt & r0 & z & Entry & In & Body & Fl0 & Cases).
assert(Se:stack_effect(strlit "stack_pop")=true)by(vm_compute;reflexivity).
assert(Iz:rj_inv o ev rec tail l bs tx msg fence first z).
{ destruct Ix as(Lx & Cx & Ox).
destruct(reserved_stack_invocation body start root stack ev rec tail l bs tx msg fence first Mst N(panLang.DecCall key sh(strlit "stack_pop")[]q)(strlit "stack_pop")[]Se(conj eq_refl eq_refl)s bd ls rt r0 z Site(conj Lx Cx)Entry Body Fl0)as(Lz & Cz).
destruct(banked_stack_invocation body start o ev rec(panLang.DecCall key sh(strlit "stack_pop")[]q)(strlit "stack_pop")[]Mst Fr Gap Se(conj eq_refl eq_refl)s bd ls rt r0 z Site(conj(proj1 Lx)Ox)Entry Body Fl0)as(_ & Oz).
exact(conj Lz(conj Cz Oz)). }
destruct Cases as[(v & -> & Next & last & Tail & Ft)|(tag & ex & -> & -> & Ft)];[right|left;exact(rj_frame z t o root stack ev rec tail l bs tx msg fence first N Ft Iz)].
set(u:=set_var key v(set_locals(locals s)z))in *.
assert(Bind:binding_reaches s u key(strlit "stack_pop")[]).
{ destruct Entry as(vs & A & L & _);exists vs,bd,ls,rt,v,z;split;[exact A|split;[exact L|split;[exact Body|reflexivity]]]. }
assert(Price:operand_binding_price(strlit "stack_pop")=Some 1)by(vm_compute;reflexivity).
destruct(linked_operand_binding s u key(strlit "stack_pop")[]ev rec 1 bs pl rows n bo arr tx log builder msg fence first a b Price Ms Fr LF Bind)as(LFu & _ & _).
pose proof(operand_binding_lookup_handles s u key(strlit "stack_pop")[]ev 1 bs pl rows n bo arr tx log builder msg fence first Price Ms Fr(proj1(proj1 LF))Bind LH)as LHu.
exists u,last;split;[exact Next|split;[exact(binding_preserves_mapping _ _ _ _ _ Ms Bind)|split;[|exact(conj Tail Ft)]]].
exact(conj N(conj(rj_frame z u o root stack ev rec tail l bs tx msg fence first N eq_refl Iz)(conj LFu LHu))).
Qed.

Lemma bal_mask_step {F} body(start s t o:state 64 F)root stack ev rec tail l bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qz8b7.builder_region)msg fence first a b key sh es q r:
mapped start ->reached body start(panLang.DecCall key sh(strlit "to_address_masked")es q)s ->
bal_inv o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b s ->
evaluate(panLang.DecCall key sh(strlit "to_address_masked")es q,s)=(r,t) ->finish_or_error r ->
exists u last,reached body start q u /\mapped u /\bal_inv o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b u /\
has_word u key(ev+n2w 240)%w /\locals u=locals s |+ (key,ValWord(ev+n2w 240)%w) /\
evaluate(q,u)=(r,last) /\state_frame t=state_frame last.
Proof.
intros Mst Site(N & Ix & LF & LH)E Fl.
pose proof(path_mapped _ _ _ _ Mst Site)as Ms.
destruct(nested_frame_geometry _ _ _ N)as((Fr & Gap & _) & _).
destruct(dec_step body start s t key sh _ es q r Site E Fl)as(bd & ls & rt & r0 & z & Entry & In & Body & Fl0 & Cases).
pose proof Entry as(vs & A & L & _).
assert(Lg:=L);rewrite(proj1 Ms)in Lg.
destruct Cases as[(v & -> & Next & last & Tail & Ft)|(tag & ex & -> & -> & Ft)].
2:{ change(tag=strlit "EvmErr")in Fl0;subst tag;exfalso.
assert(Sf:evm_safe_callee 4(strlit "to_address_masked")=true)by(vm_compute;reflexivity).
exact(evm_safe_callee_sound 4(strlit "to_address_masked")Sf vs bd ls rt Lg(set_locals ls(dec_clock s))z ex(proj1 Ms)Body). }
assert(Fn:FLOOKUP guest_table(strlit "to_address_masked")=Some([(strlit "v",Comb[One;One;One;One])],(function_body guestFn_to_address_masked,One)))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _(proj1 Ms)Fn L)as Eb;subst bd.
assert(Ev:FLOOKUP(globals(set_locals ls(dec_clock s)))(strlit "ev")=Some(ValWord ev))by exact(proj1(proj1 LF)).
pose proof(masked_actual_key(set_locals ls(dec_clock s))z ev v Ev Body)as ->.
pose proof Fr as(Pf & Rf & _);change scratchEnd with 2965299200 in Rf.
assert(Roof:w2n ev+260<=dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
destruct(to_address_masked_writes(set_locals ls(dec_clock s))z ev _(proj1 Ms)Ev Roof Body)as(Gl & Mem).
destruct(evaluate_invariants _ _ _ _ Body)as(D & _ & B0 & _).
pose proof(rj_frame s(set_locals ls(dec_clock s))o root stack ev rec tail l bs tx msg fence first N eq_refl Ix)as(Lx & Cx & Ox).
assert(Off:forall i,i<=280 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
destruct(frame_keep(set_locals ls(dec_clock s))z o root stack ev rec tail l bs tx msg fence first N Gl D B0 ltac:(intros x[X|[X|(j & J & ->)]];apply Mem;[left;lia|right;lia|left;rewrite Off by(cbn in J;intuition lia);cbn in J;intuition lia]) Lx Cx Ox)as(Lz & Cz & Oz).
assert(Iz:rj_inv o ev rec tail l bs tx msg fence first z)by exact(conj Lz(conj Cz Oz)).
set(u:=set_var key(ValWord(ev+n2w 240)%w)(set_locals(locals s)z))in *.
assert(Bind:binding_reaches s u key(strlit "to_address_masked")es).
{ exists vs,(function_body guestFn_to_address_masked),ls,rt,(ValWord(ev+n2w 240)%w),z;split;[exact A|split;[exact L|split;[exact Body|reflexivity]]]. }
assert(Price:operand_binding_price(strlit "to_address_masked")=Some 0)by(vm_compute;reflexivity).
destruct(linked_operand_binding s u key(strlit "to_address_masked")es ev rec 0 bs pl rows n bo arr tx log builder msg fence first a b Price Ms Fr LF Bind)as(LFu & _ & _).
pose proof(operand_binding_lookup_handles s u key(strlit "to_address_masked")es ev 0 bs pl rows n bo arr tx log builder msg fence first Price Ms Fr(proj1(proj1 LF))Bind LH)as LHu.
exists u,last;split;[exact Next|split;[exact(binding_preserves_mapping _ _ _ _ _ Ms Bind)|split;[|split;[exact(has_word_set_same s z key _)|split;[reflexivity|exact(conj Tail Ft)]]]]].
exact(conj N(conj(rj_frame z u o root stack ev rec tail l bs tx msg fence first N eq_refl Iz)(conj LFu LHu))).
Qed.

Lemma bal_inv_data {F}(o x y:state 64 F)root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b:
memory_globals y=memory_globals x ->memaddrs y=memaddrs x ->be y=be x ->
bal_inv o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b x ->
bal_inv o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b y.
Proof.
intros E D B(N & Ix & LF & LH);split;[exact N|split;[exact(rj_inv_data o x y root stack ev rec tail l bs tx msg fence first N E D B Ix)|split]].
- exact(linked_frame_same_data x y ev rec bs pl rows n bo arr tx log builder msg fence first a b E D B LF).
- exact(lookup_handles_data x y bs pl rows n bo arr tx log builder msg fence first LH E D B).
Qed.
Lemma bal_inv_frame {F}(o x y:state 64 F)root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b:
state_frame y=state_frame x ->
bal_inv o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b x ->
bal_inv o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b y.
Proof.
intros Eq;assert(G:globals y=globals x)by exact(f_equal(@globals 64 F)Eq);assert(Mm:memory y=memory x)by exact(f_equal(@memory 64 F)Eq).
apply bal_inv_data;[unfold memory_globals;now rewrite G,Mm|exact(f_equal(@memaddrs 64 F)Eq)|exact(f_equal(@be 64 F)Eq)].
Qed.

Lemma bal_access_step {F} body(start s t o:state 64 F)root stack ev rec tail l bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qz8b7.builder_region)msg fence first a b key sh es q r:
mapped start ->reached body start(panLang.DecCall key sh(strlit "access_gas_cost")es q)s ->
bal_inv o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b s ->
evaluate(panLang.DecCall key sh(strlit "access_gas_cost")es q,s)=(r,t) ->finish_or_error r ->
rj_inv o ev rec tail l bs tx msg fence first t \/
exists u last w,reached body start q u /\mapped u /\bal_inv o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b u /\
locals u=locals s |+ (key,ValWord w) /\evaluate(q,u)=(r,last) /\state_frame t=state_frame last.
Proof.
intros Mst Site Bs E Fl.
pose proof(path_mapped _ _ _ _ Mst Site)as Ms.
pose proof Bs as(N & _).
destruct(dec_step body start s t key sh _ es q r Site E Fl)as(bd & ls & rt & r0 & z & Entry & In & Body & Fl0 & Cases).
set(Q:=bal_inv o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b).
assert(T:forall x y,memory_globals y=memory_globals x ->memaddrs y=memaddrs x ->be y=be x ->Q x ->Q y)
by(intros x y Ex Dx Bx;exact(bal_inv_data o x y root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b Ex Dx Bx)).
assert(Ar:arithmetic_reader 5(strlit "access_gas_cost")=true)by(vm_compute;reflexivity).
pose proof(reader_invocation body start Q(strlit "access_gas_cost")Ar T Mst(panLang.DecCall key sh(strlit "access_gas_cost")es q)es(conj eq_refl eq_refl)s bd ls rt r0 z Site Bs Entry Body Fl0)as Qz.
destruct Cases as[(v & -> & Next & last & Tail & Ft)|(tag & ex & -> & -> & Ft)];[right|left;exact(proj1(proj2(bal_inv_frame o z t root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b Ft Qz)))].
assert(W:exists w,v=ValWord w).
{ pose proof Entry as(vs & _ & L & _).
assert(Fn:FLOOKUP guest_table(strlit "access_gas_cost")=Some([(strlit "addr",One)],(function_body guestFn_access_gas_cost,One)))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _(proj1 Ms)Fn L)as Eb;subst bd.
destruct(access_cost_alternatives _ _ v Body)as[Ev|Ev];eexists;exact Ev. }
destruct W as(w & ->).
set(u:=set_var key(ValWord w)(set_locals(locals s)z))in *.
assert(Mu:mapped u).
{ assert(Bind:binding_reaches s u key(strlit "access_gas_cost")es)
by(destruct Entry as(vs & A & L & _);exists vs,bd,ls,rt,(ValWord w),z;split;[exact A|split;[exact L|split;[exact Body|reflexivity]]]).
exact(binding_preserves_mapping _ _ _ _ _ Ms Bind). }
exists u,last,w;split;[exact Next|split;[exact Mu|split;[exact(bal_inv_frame o z u root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b eq_refl Qz)|split;[reflexivity|exact(conj Tail Ft)]]]].
Qed.

(* The warm call of BALANCE: the account row of the frame's linked state, rebased to the live heap pointer, takes the masked address. *)
Lemma bal_warm_step {F}(s t o:state 64 F)root stack ev rec tail l bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qz8b7.builder_region)msg fence first a b c:
mapped s ->bal_inv o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b s ->
has_word s(strlit "addr")(ev+n2w 240)%w ->has_word s(strlit "c")c ->evaluate(bal_warm,s)=(None,t) ->
rj_inv o ev rec tail l bs tx msg fence first t /\runtime_message_tables t bs pl rows n bo arr tx log builder msg fence first /\
read_indexes t bs tx /\locals t=locals s.
Proof.
intros M(N & Ix & LF & LH)Addr C E.
destruct(nested_frame_geometry _ _ _ N)as((Fr & _ & _) & _).
pose proof LF as((Act & _) & RM & (fl & Rows) & Links).
pose proof RM as(hp & old & fresh & warm & Hp & Al & Lim & _).
pose proof(rebase_child_rows_to_runtime s bs tx hp msg fence first _ ev fl a b RM Hp Rows(proj1 Links)(proj2 Links))as Rows'.
pose proof Rows' as(TA & _ & Bytes & _ & Row & _ & _).
assert(S168:gas_cell s ev 168=Word(table_address a))by(rewrite TA;apply load_cell_word).
assert(S152:gas_cell s msg 152=Word(table_address a))by(rewrite TA,(proj1 Links);apply load_cell_word).
pose proof(proj2(proj2(proj1 LH)))as Idx.
pose proof Fr as(Pf & Rf & _);change scratchEnd with 2965299200 in Rf.
assert(Off:w2n(ev+n2w 240)%w=w2n ev+240)by(apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
assert(Hi:w2n heap_limit<=w2n(ev+n2w 240)%w)by(rewrite Off;change(w2n heap_limit)with scratchStart;lia).
assert(Fit:w2n(ev+n2w 240)%w+20<=dimword 64)by(rewrite Off;change(dimword 64)with 18446744073709551616;lia).
destruct(returning_local_call s t None _ _ E)as(bd & ls & sh & rv & z & (vals & Read & L & _) & Body & Ft & Loc).
cbn[extra.OPT_MMAP eval]in Read;unfold has_word in Addr,C;rewrite Addr,C in Read;injection Read as <-.
assert(Fn:FLOOKUP guest_table(strlit "warm_after_charge")=Some([(strlit "addr",One);(strlit "c",One)],(function_body guestFn_warm_after_charge,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- _|discriminate L].
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in * end.
destruct(warm_after_charge_rj2 en z o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a hp(ev+n2w 240)%w c rv N Fr
(rj_frame s en o root stack ev rec tail l bs tx msg fence first N eq_refl Ix)
(runtime_msg_state_frame s en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM)M Act S168 S152
(truncate_row_data s en hp a eq_refl eq_refl eq_refl Row)Hp Al Lim Bytes Hi Fit eq_refl eq_refl
(read_indexes_state_frame s en _ _ eq_refl Idx)Body)as(I1 & I2 & I3).
split;[exact(rj_frame z t o root stack ev rec tail l bs tx msg fence first N Ft I1)|split;[exact(runtime_msg_state_frame z t _ _ _ _ _ _ _ _ _ _ _ _ Ft I2)|split;[exact(read_indexes_state_frame z t _ _ Ft I3)|exact Loc]]].
Qed.

Lemma bal_warm_stops {F}(s t:state 64 F)o:mapped s ->evaluate(bal_warm,s)=(Some o,t) ->finish_or_error(Some o) ->False.
Proof.
intros M E Fl;destruct o as[| | | |v|tag ex|evt];try solve[cbn in Fl;contradiction].
- exact(standalone_no_return s t _ _ v E).
- change(tag=strlit "EvmErr")in Fl;subst tag.
assert(Q:evm_free evm_quiet_fn bal_warm=true)by(vm_compute;reflexivity).
exact(evm_free_sound(bal_warm,s)(proj1 M)Q _ _ E ex eq_refl).
Qed.

(* BALANCE end to end at handler level: the operand prefix keeps bal_inv, the warm call keeps rj with the tables and read indexes,
   and get_account runs on the frame-local masked (high) address. *)
Theorem account_tail_rj input ctxt s0 k fb T h t r lower root stack ev rec tail l bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qz8b7.builder_region)msg fence first a b:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
fb=panLang.DecCall(strlit "av")(Comb[One;One;One;One])(strlit "stack_pop")[]
(panLang.DecCall(strlit "addr")One(strlit "to_address_masked")[panLang.Var Local(strlit "av")]
(panLang.DecCall(strlit "c")One(strlit "access_gas_cost")[panLang.Var Local(strlit "addr")]
(panLang.Seq bal_charge(panLang.Seq bal_warm(panLang.DecCall(strlit "a")One(strlit "get_account")[panLang.Var Local(strlit "addr")]T))))) ->
checked_effects(effect_function stack_effect 3)T=true ->
reached Qz1e.entry_call start fb h ->
bal_inv h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b h ->w2n sponge_frontier<=w2n bs ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
evaluate(fb,h)=(r,t) ->finish_or_error r ->lower<=clock t ->
rj_inv h ev rec tail l bs tx msg fence first t.
Proof.
intros D start Shape Ct Root Bh Sponge U P Run Good Low.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 Root)as Ms.
pose proof Bh as(N & _).
destruct(nested_frame_geometry _ _ _ N)as((Fr & _ & _) & _).
rewrite Shape in Root,Run.
pose proof Run as Run0.
assert(Lf:launch_flow r)by(destruct r as[o|];[exact Good|contradiction]).
lazymatch type of Run with evaluate(?Q0,_)=_=>pose proof(reached_root Q0 h)as S0 end.
destruct(bal_pop_step _ h h t h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b _ _ _ r Ms S0 Bh Run Good)
as[Done|(u1 & l1 & S1 & M1 & B1 & R1 & F1)];[exact Done|apply(rj_frame l1 t h root stack ev rec tail l bs tx msg fence first N F1)].
destruct(bal_mask_step _ h u1 l1 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b _ _ _ _ r Ms S1 B1 R1 Good)
as(u2 & l2 & S2 & M2 & B2 & A2 & _ & R2 & F2);apply(rj_frame l2 l1 h root stack ev rec tail l bs tx msg fence first N F2).
destruct(bal_access_step _ h u2 l2 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b _ _ _ _ r Ms S2 B2 R2 Good)
as[Done|(u3 & l3 & c & S3 & M3 & B3 & Loc3 & R3 & F3)];[exact Done|apply(rj_frame l3 l2 h root stack ev rec tail l bs tx msg fence first N F3)].
assert(A3:has_word u3(strlit "addr")(ev+n2w 240)%w).
{ unfold has_word in *;rewrite Loc3,FLOOKUP_UPDATE;destruct(decide _)as[E|_];[exfalso;revert E;vm_compute;discriminate|exact A2]. }
assert(C3:has_word u3(strlit "c")c)by(unfold has_word;rewrite Loc3,FLOOKUP_UPDATE;destruct(decide _)as[_|Ne];[reflexivity|exfalso;exact(Ne eq_refl)]).
pose proof B3 as(_ & I3 & LF3 & LH3).
assert(Ch:checked_effects(effect_function stack_effect 2)bal_charge=true /\
keeps_local(strlit "addr")bal_charge=true /\keeps_local(strlit "c")bal_charge=true)by(vm_compute;repeat split;reflexivity).
destruct Ch as(Cc & Ka & Kc).
destruct(seq_step _ h u3 l3 _ _ r S3 R3)as[(o & E & ->)|(u4 & E & S4 & R4)].
{ exact(checked_stack_keep u3 l3 h root stack ev rec tail l bs tx msg fence first bal_charge 2 _ Cc M3 N I3 E Lf). }
pose proof(checked_stack_keep u3 u4 h root stack ev rec tail l bs tx msg fence first bal_charge 2 None Cc M3 N I3 E Logic.I)as I4.
pose proof(indexed_stack_phrase_flow bal_charge u3 u4 ev rec 2 None bs pl rows n bo arr tx log builder msg fence first Cc M3 Fr(conj(proj1 LF3)LH3)E Logic.I)as IS4.
pose proof(linked_phrase_flow bal_charge u3 u4 ev rec 2 None bs pl rows n bo arr tx log builder msg fence first a b Cc M3 Fr LF3 E Logic.I)as LF4.
pose proof(path_mapped _ _ _ _ Ms S4)as M4.
assert(A4:has_word u4(strlit "addr")(ev+n2w 240)%w)by(unfold has_word in *;rewrite(keeps_local_sound _(bal_charge,u3)Ka None u4 E(or_introl eq_refl));exact A3).
assert(C4:has_word u4(strlit "c")c)by(unfold has_word in *;rewrite(keeps_local_sound _(bal_charge,u3)Kc None u4 E(or_introl eq_refl));exact C3).
destruct(seq_step _ h u4 l3 _ _ r S4 R4)as[(o & E5 & ->)|(u5 & E5 & S5 & R5)].
{ exfalso;exact(bal_warm_stops u4 l3 o M4 E5 Good). }
destruct(bal_warm_step u4 u5 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b c M4
(conj N(conj I4(conj LF4(proj2 IS4))))A4 C4 E5)as(I5 & RM5 & Idx5 & Loc5).
pose proof(path_mapped _ _ _ _ Ms S5)as M5.
assert(A5:has_word u5(strlit "addr")(ev+n2w 240)%w)by(unfold has_word in *;rewrite Loc5;exact A4).
destruct(dec_step _ h u5 l3 _ _ _ _ _ r S5 R5 Good)as(bd & ls & rt & r0 & z & Entry & In & Body & Fl0 & Cases).
pose proof Entry as(vs & Av & L & _).
cbn[extra.OPT_MMAP eval]in Av;unfold has_word in A5;rewrite A5 in Av;injection Av as <-.
assert(Lg:=L);rewrite(proj1 M5)in Lg.
assert(Fn:FLOOKUP guest_table(strlit "get_account")=Some([(strlit "addr",One)],(function_body guestFn_get_account,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M5),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- _|discriminate L].
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in * end.
destruct Cases as[(v & -> & Next & last & Tail & Ft)|(tag & ex & -> & -> & Ft)].
2:{ change(tag=strlit "EvmErr")in Fl0;subst tag;exfalso.
assert(Dn:dispatch_nonfee(strlit "get_account")=true)by(vm_compute;reflexivity).
exact(no_dispatch_nonfee_error(strlit "get_account")Dn _ _ _ _ Lg en z ex(proj1 M5)Body). }
apply(rj_frame last l3 h root stack ev rec tail l bs tx msg fence first N Ft).
pose proof(rj_frame u5 en h root stack ev rec tail l bs tx msg fence first N eq_refl I5)as Ien.
destruct(executing_scratch_ptr en ev rec(proj1(proj1 Ien)))as(sp & Spen & SpLo & SpRec).
pose proof Fr as(Pf & Rf & _);change scratchEnd with 2965299200 in Rf.
assert(Off:w2n(ev+n2w 240)%w=w2n ev+240)by(apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
assert(Key:lookup_key en bs tx(ev+n2w 240)%w).
{ left;split;rewrite Off;[change(w2n heap_limit)with scratchStart;lia|change(dimword 64)with 18446744073709551616;lia]. }
destruct(key_facts_of_lookup en bs tx _(read_indexes_state_frame u5 en _ _ eq_refl Idx5)Key)as(Kp & Kb).
assert(Kaddr:has_word en(strlit "addr")(ev+n2w 240)%w)by exact eq_refl.
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ In Run0 Body)as Tz.
pose proof(get_account_rj_k input ctxt s0 k en z v lower h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first sp D
(Qze3.reached_trans _ _ _ _ _ _ Root In)U P Body ltac:(lia)N Ien(runtime_msg_state_frame u5 en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM5)Sponge
_ Kp Kb Kaddr Spen SpLo SpRec)as Iz.
lazymatch type of Tail with evaluate(_,?st)=_=>set(u6:=st)in * end.
exact(checked_stack_keep u6 last h root stack ev rec tail l bs tx msg fence first T 3 r Ct(path_mapped _ _ _ _ Ms Next)N
(rj_frame z u6 h root stack ev rec tail l bs tx msg fence first N eq_refl Iz)Tail Lf).
Qed.

Definition hash_tail:prog 64:=match site [nested;nested;nested;right_seq;right_seq](function_body guestFn_op_extcodehash) with panLang.DecCall _ _ _ _ q=>q|_=>panLang.Skip end.
Example op_extcodehash_shape:function_body guestFn_op_extcodehash=
panLang.DecCall(strlit "av")(Comb[One;One;One;One])(strlit "stack_pop")[]
(panLang.DecCall(strlit "addr")One(strlit "to_address_masked")[panLang.Var Local(strlit "av")]
(panLang.DecCall(strlit "c")One(strlit "access_gas_cost")[panLang.Var Local(strlit "addr")]
(panLang.Seq bal_charge(panLang.Seq bal_warm(panLang.DecCall(strlit "a")One(strlit "get_account")[panLang.Var Local(strlit "addr")]hash_tail))))).
Proof. reflexivity. Qed.
Example account_tails_checked:checked_effects(effect_function stack_effect 3)bal_tail=true /\checked_effects(effect_function stack_effect 3)hash_tail=true.
Proof. vm_compute;split;reflexivity. Qed.

(* EXTCODEHASH end to end at handler level. *)
Theorem extcodehash_rj input ctxt s0 k h t r lower root stack ev rec tail l bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qz8b7.builder_region)msg fence first a b:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start(function_body guestFn_op_extcodehash)h ->
bal_inv h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b h ->w2n sponge_frontier<=w2n bs ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
evaluate(function_body guestFn_op_extcodehash,h)=(r,t) ->finish_or_error r ->lower<=clock t ->
rj_inv h ev rec tail l bs tx msg fence first t.
Proof.
intros D start.
exact(account_tail_rj input ctxt s0 k _ hash_tail h t r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b D
op_extcodehash_shape(proj2 account_tails_checked)).
Qed.

(* BALANCE as an instance. *)
Theorem balance_rj input ctxt s0 k h t r lower root stack ev rec tail l bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qz8b7.builder_region)msg fence first a b:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start(function_body guestFn_op_balance)h ->
bal_inv h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b h ->w2n sponge_frontier<=w2n bs ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
evaluate(function_body guestFn_op_balance,h)=(r,t) ->finish_or_error r ->lower<=clock t ->
rj_inv h ev rec tail l bs tx msg fence first t.
Proof.
intros D start Root Bh Sponge U P Run Good Low.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 Root)as Ms.
pose proof Bh as(N & _).
destruct(nested_frame_geometry _ _ _ N)as((Fr & _ & _) & _).
rewrite op_balance_shape in Root,Run.
pose proof Run as Run0.
assert(Lf:launch_flow r)by(destruct r as[o|];[exact Good|contradiction]).
lazymatch type of Run with evaluate(?Q0,_)=_=>pose proof(reached_root Q0 h)as S0 end.
destruct(bal_pop_step _ h h t h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b _ _ _ r Ms S0 Bh Run Good)
as[Done|(u1 & l1 & S1 & M1 & B1 & R1 & F1)];[exact Done|apply(rj_frame l1 t h root stack ev rec tail l bs tx msg fence first N F1)].
destruct(bal_mask_step _ h u1 l1 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b _ _ _ _ r Ms S1 B1 R1 Good)
as(u2 & l2 & S2 & M2 & B2 & A2 & _ & R2 & F2);apply(rj_frame l2 l1 h root stack ev rec tail l bs tx msg fence first N F2).
destruct(bal_access_step _ h u2 l2 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b _ _ _ _ r Ms S2 B2 R2 Good)
as[Done|(u3 & l3 & c & S3 & M3 & B3 & Loc3 & R3 & F3)];[exact Done|apply(rj_frame l3 l2 h root stack ev rec tail l bs tx msg fence first N F3)].
assert(A3:has_word u3(strlit "addr")(ev+n2w 240)%w).
{ unfold has_word in *;rewrite Loc3,FLOOKUP_UPDATE;destruct(decide _)as[E|_];[exfalso;revert E;vm_compute;discriminate|exact A2]. }
assert(C3:has_word u3(strlit "c")c)by(unfold has_word;rewrite Loc3,FLOOKUP_UPDATE;destruct(decide _)as[_|Ne];[reflexivity|exfalso;exact(Ne eq_refl)]).
pose proof B3 as(_ & I3 & LF3 & LH3).
assert(Ch:checked_effects(effect_function stack_effect 2)bal_charge=true /\checked_effects(effect_function stack_effect 3)bal_tail=true /\
keeps_local(strlit "addr")bal_charge=true /\keeps_local(strlit "c")bal_charge=true)by(vm_compute;repeat split;reflexivity).
destruct Ch as(Cc & Ct & Ka & Kc).
destruct(seq_step _ h u3 l3 _ _ r S3 R3)as[(o & E & ->)|(u4 & E & S4 & R4)].
{ exact(checked_stack_keep u3 l3 h root stack ev rec tail l bs tx msg fence first bal_charge 2 _ Cc M3 N I3 E Lf). }
pose proof(checked_stack_keep u3 u4 h root stack ev rec tail l bs tx msg fence first bal_charge 2 None Cc M3 N I3 E Logic.I)as I4.
pose proof(indexed_stack_phrase_flow bal_charge u3 u4 ev rec 2 None bs pl rows n bo arr tx log builder msg fence first Cc M3 Fr(conj(proj1 LF3)LH3)E Logic.I)as IS4.
pose proof(linked_phrase_flow bal_charge u3 u4 ev rec 2 None bs pl rows n bo arr tx log builder msg fence first a b Cc M3 Fr LF3 E Logic.I)as LF4.
pose proof(path_mapped _ _ _ _ Ms S4)as M4.
assert(A4:has_word u4(strlit "addr")(ev+n2w 240)%w)by(unfold has_word in *;rewrite(keeps_local_sound _(bal_charge,u3)Ka None u4 E(or_introl eq_refl));exact A3).
assert(C4:has_word u4(strlit "c")c)by(unfold has_word in *;rewrite(keeps_local_sound _(bal_charge,u3)Kc None u4 E(or_introl eq_refl));exact C3).
destruct(seq_step _ h u4 l3 _ _ r S4 R4)as[(o & E5 & ->)|(u5 & E5 & S5 & R5)].
{ exfalso;exact(bal_warm_stops u4 l3 o M4 E5 Good). }
destruct(bal_warm_step u4 u5 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b c M4
(conj N(conj I4(conj LF4(proj2 IS4))))A4 C4 E5)as(I5 & RM5 & Idx5 & Loc5).
pose proof(path_mapped _ _ _ _ Ms S5)as M5.
assert(A5:has_word u5(strlit "addr")(ev+n2w 240)%w)by(unfold has_word in *;rewrite Loc5;exact A4).
destruct(dec_step _ h u5 l3 _ _ _ _ _ r S5 R5 Good)as(bd & ls & rt & r0 & z & Entry & In & Body & Fl0 & Cases).
pose proof Entry as(vs & Av & L & _).
cbn[extra.OPT_MMAP eval]in Av;unfold has_word in A5;rewrite A5 in Av;injection Av as <-.
assert(Lg:=L);rewrite(proj1 M5)in Lg.
assert(Fn:FLOOKUP guest_table(strlit "get_account")=Some([(strlit "addr",One)],(function_body guestFn_get_account,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M5),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- _|discriminate L].
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in * end.
destruct Cases as[(v & -> & Next & last & Tail & Ft)|(tag & ex & -> & -> & Ft)].
2:{ change(tag=strlit "EvmErr")in Fl0;subst tag;exfalso.
assert(Dn:dispatch_nonfee(strlit "get_account")=true)by(vm_compute;reflexivity).
exact(no_dispatch_nonfee_error(strlit "get_account")Dn _ _ _ _ Lg en z ex(proj1 M5)Body). }
apply(rj_frame last l3 h root stack ev rec tail l bs tx msg fence first N Ft).
pose proof(rj_frame u5 en h root stack ev rec tail l bs tx msg fence first N eq_refl I5)as Ien.
destruct(executing_scratch_ptr en ev rec(proj1(proj1 Ien)))as(sp & Spen & SpLo & SpRec).
pose proof Fr as(Pf & Rf & _);change scratchEnd with 2965299200 in Rf.
assert(Off:w2n(ev+n2w 240)%w=w2n ev+240)by(apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
assert(Key:lookup_key en bs tx(ev+n2w 240)%w).
{ left;split;rewrite Off;[change(w2n heap_limit)with scratchStart;lia|change(dimword 64)with 18446744073709551616;lia]. }
destruct(key_facts_of_lookup en bs tx _(read_indexes_state_frame u5 en _ _ eq_refl Idx5)Key)as(Kp & Kb).
assert(Kaddr:has_word en(strlit "addr")(ev+n2w 240)%w)by exact eq_refl.
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ In Run0 Body)as Tz.
pose proof(get_account_rj_k input ctxt s0 k en z v lower h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first sp D
(Qze3.reached_trans _ _ _ _ _ _ Root In)U P Body ltac:(lia)N Ien(runtime_msg_state_frame u5 en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM5)Sponge
_ Kp Kb Kaddr Spen SpLo SpRec)as Iz.
lazymatch type of Tail with evaluate(_,?st)=_=>set(u6:=st)in * end.
exact(checked_stack_keep u6 last h root stack ev rec tail l bs tx msg fence first bal_tail 3 r Ct(path_mapped _ _ _ _ Ms Next)N
(rj_frame z u6 h root stack ev rec tail l bs tx msg fence first N eq_refl Iz)Tail Lf).
Qed.

(* The simple-op post with a BALANCE branch: the warm driver's linked state at the handler frame identifies with the handler's frame. *)



(* The joint consumer with SELFBALANCE and BALANCE discharged at handler level. *)



(* The simple-op post with BALANCE and EXTCODEHASH branches. *)



(* The joint consumer with SELFBALANCE, BALANCE and EXTCODEHASH discharged at handler level. *)
End Qz1cfc.

Module Qz1cfd.
Import Qz55.
Import Qz8b1.
Import Qz473.
Import Qz2c.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import Qz1a9 Qzde Qz18 Qze93.
Import Qz81.
Open Scope N_scope.
Import Qzc Qz10 Qz2ee Qz1a9.
Import Ast.
Import Qz5 Qz3.
Local Opaque evaluate guest_table dispatcher guestAst.
Import Qz1682.
Import Qz15ac Qz15ab Qz701 Qz157d.
Import panLang.
Import Qz173 Qze63 Qz3c9 Qz190 Qz4c6 Qz1a8 Qz4b5 Qz491.
Import ListNotations.

Definition operand_untouched (ev a:word 64):=
a<>(ev+n2w 16)%w /\w2n a+8<=w2n ev+240.

Lemma operand_words {F}(s:state 64 F) ev f args cost p ls rt r z:
operand_binding_price f=Some cost ->mapped s ->frame_record ev ->active_child s ev ->
Qz81.entry_call s f args p ls rt ->evaluate(p,set_locals ls(dec_clock s))=(r,z) ->finish_or_error r ->
globals z=globals s /\forall a,operand_untouched ev a ->memory z a=memory s a.
Proof.
intros Price M Fr Ev Entry Run Flow;pose proof Entry as(vs & _ & Look & _).
set(en:=set_locals ls(dec_clock s))in *.
unfold operand_binding_price in Price;destruct(bool_decide(f=strlit "stack_pop"))eqn:Pop.
- apply bool_decide_spec in Pop;subst f.
pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 M) Qz4b5.stack_lookup Look)as ->.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction Flow.
+ destruct(active_frame_read en ev 16 M Fr Ev ltac:(lia) eq_refl)as(sp & Read).
destruct(stack_pop_frame en z ev sp rv Ev Read Run)as(G & _ & W).
split;[exact G|intros a(Ne & _);exact(W a Ne)].
+ pose proof(pop_exception_memory en z tag ex(proj1 M)Run)as Eq.
split;[exact(f_equal snd Eq)|intros a _;rewrite(f_equal fst Eq:memory z=memory en);reflexivity].
- destruct(bool_decide(f=strlit "to_address_masked"))eqn:Mask;[apply bool_decide_spec in Mask;subst f|discriminate].
destruct r as[[| | | |v|tag ex|evt]|];try contradiction Flow.
2:{ change(tag=strlit "EvmErr")in Flow;subst;exfalso;rewrite(proj1 M)in Look.
exact(evm_safe_callee_sound 4 (strlit "to_address_masked") ltac:(vm_compute;reflexivity) vs p ls rt Look en z ex (proj1 M) Run). }
assert(D:FLOOKUP guest_table(strlit "to_address_masked")=Some([(strlit "v",Comb[One;One;One;One])],(function_body guestFn_to_address_masked,One)))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 M) D Look)as ->.
assert(Roof:w2n ev+280<=dimword 64)by(destruct Fr as(_ & Hi & _);change(w2n ev+280<=2965299200)in Hi;change(dimword 64)with 18446744073709551616;lia).
destruct(to_address_masked_writes en z ev v(proj1 M)Ev ltac:(lia)Run)as(G & W).
split;[exact G|intros a(_ & Lo);apply W;now left].
Qed.

Import Qz15af Qz15a0 Qz159f Qz1af8 Qz12d4 Qz188a Qz189e Qz127b Qz54.
Lemma early_unchanged {F}(s z:state 64 F)(op:word 8)r:
early_dispatch_exit s op ->mapped s ->
evaluate(dispatcher,dispatch_entry s(w2w op))=(r,z) ->finish_or_error r ->
state_frame z=state_frame s.
Proof.
intros[(Pop & Zero)|(Byte & owner & message & flag & Static)] M Run Good.
- exact(rejecting_dispatch (dispatch_entry s(w2w op)) z (w2w op) r Pop eq_refl (proj1 M) Zero Run).
- exact(proj2(static_write_dispatch (w2n op)(dispatch_entry s(w2w op)) z owner message flag r Byte eq_refl (proj1 M) Static Run Good)).
Qed.

Lemma early_bank {F}(s t:state 64 F) ev rec(op:word 8):
early_dispatch_exit s op ->eval s frame_opcode_fetch=Some(ValWord(w2w op)) ->mapped s ->
frame_record ev ->w2n rec+104<=w2n ev ->executing_stack_state s ev rec ->
evaluate(frame_dispatch_call,s)=(None,t) ->bank_words s t ev rec.
Proof.
intros Early Fetch M Fr Gap L Call;apply(frame_call_banked s t ev rec _ Fetch M Fr Gap);[|exact Call].
intros z r Run Good;pose proof(early_unchanged s z op r Early M Run Good)as Eq.
split;[exact(executing_stack_data s z ev rec(f_equal (@memory_globals F)Eq)L)|].
intros a _;now rewrite(f_equal (@memory 64 F)Eq:memory z=memory s).
Qed.

Lemma early_buffer {F}(s t:state 64 F) ev rec(op:word 8):
early_dispatch_exit s op ->eval s frame_opcode_fetch=Some(ValWord(w2w op)) ->mapped s ->
frame_record ev ->w2n rec+104<=w2n ev ->executing_stack_state s ev rec ->placed_frame_buffer s ev ->
evaluate(frame_dispatch_call,s)=(None,t) ->placed_frame_buffer t ev.
Proof.
intros Early Fetch M Fr Gap L Buf Call.
refine(proj2(buffered_handler_frame_call s t ev rec _ Fetch M Fr Gap(conj(proj1 L)Buf)_ Call)).
intros z r Run Good;exact(buffered_frame_transfer s z ev rec(early_unchanged s z op r Early M Run Good)(conj(proj1 L)Buf)).
Qed.

Theorem short_keeps_headers {F}(s t:state 64 F)ev rec(op:word 8):
(early_dispatch_exit s op \/short_stack_at s op) ->eval s frame_opcode_fetch=Some(ValWord(w2w op)) ->mapped s ->frame_record ev ->
w2n rec+104<=w2n ev ->startup_stack s ev rec ->evaluate(frame_dispatch_call,s)=(None,t) ->
(forall key,List.In key Qz1682.rollback_counter_keys ->FLOOKUP(globals t)key=FLOOKUP(globals s)key) /\
forall a,operand_untouched ev a ->handler_outside ev rec a ->memory t a=memory s a.
Proof.
intros Case Fetch M Fr Gap St Call.
set(en:=dispatch_entry s(w2w op))in *.
set(Q:=fun x:state 64 F=>swap_catalog_state s x ev rec /\globals x=globals s /\
forall a,operand_untouched ev a ->memory x a=memory s a).
assert(Act:forall z r,evaluate(dispatcher,en)=(r,z) ->finish_or_error r ->Q z).
{ intros z r Run Good.
destruct Case as[Early|(e & Active & Short)].
{ pose proof(early_unchanged s z op r Early M Run Good)as Eq.
assert(G:globals z=globals s)by exact(f_equal (@globals 64 F)Eq).
assert(W:memory z=memory s)by exact(f_equal (@memory 64 F)Eq).
split;[apply(swap_catalog_data s s z ev rec (f_equal (@memory_globals F)Eq));exact(conj St(conj(fun _ _=>eq_refl)(fun _ _=>eq_refl)))|].
split;[exact G|intros a _;now rewrite W]. }
unfold active_child in Active;rewrite(proj1 St)in Active;injection Active as <-.
refine(short_operand_dispatch ev rec Q (fun x H=>proj1(proj1 H)) _ _ en z (w2w op) r Short eq_refl M Fr
(conj(conj St(conj(fun _ _=>eq_refl)(fun _ _=>eq_refl)))(conj eq_refl(fun _ _=>eq_refl))) Run Good).
- intros x y E (C & G & W);split;[exact(swap_catalog_data s x y ev rec E C)|].
split;[exact(eq_trans(f_equal snd E)G)|intros a A;rewrite(f_equal fst E:memory y=memory x);exact(W a A)].
- intros site x f args cost Price Mx Frame Here p ls rt res y (C & G & W) Entry Body End;split.
+ exact(operand_catalog_invocation s site x ev rec f args cost Price Mx Frame Here p ls rt res y C Entry Body End).
+ destruct(operand_words x ev f args cost p ls rt res y Price Mx Fr(proj1(proj1 C))Entry Body End)as(K & Keep).
split;[now rewrite K|intros a A;rewrite Keep by exact A;exact(W a A)]. }
destruct(source_work_total statement_steps frame_dispatch_call s)as(kk & W).
destruct(frame_call_execution s t _ kk(proj1 M)Fetch Call W)as(z & j & J & [(rv & Run & -> & _)|(exn & h & Run & Handler & H & _)]).
- destruct(Act z _ Run Logic.I)as(_ & G & Keep).
split;[intros key _;change(FLOOKUP(globals z)key=FLOOKUP(globals s)key);now rewrite G|intros a A _;exact(Keep a A)].
- destruct(Act z _ Run eq_refl)as(((Ev & Cur & Empty & _) & _) & G & Keep).
pose proof(mapped_preserved _ en _ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in * end.
destruct(caught_handler_body caught t exn(proj1 Mz)eq_refl Handler)as(err & ls & u & v & _ & Arg & Body & End).
set(entry:=set_locals ls(dec_clock caught))in *.
destruct(exception_frame_keys entry u ev rec err v Qz1682.rollback_counter_keys ltac:(vm_compute;reflexivity)
Mz Empty Ev Cur Fr Gap Arg Body)as(K & Keep2).
split.
+ intros key I;rewrite(f_equal(@globals 64 _)End:globals t=globals u),(K key I).
change(FLOOKUP(globals z)key=FLOOKUP(globals s)key);now rewrite G.
+ intros a A Hand;rewrite(f_equal(@memory 64 _)End:memory t=memory u),(Keep2 a Hand);exact(Keep a A).
Qed.
End Qz1cfd.

Module Qz1cfe.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz4f5 Qz1cfd Qz1c32 Qz184e Qz4a Qzde Qz8b1 Qzd52 Qz473 Qz18 Qz701 Qz1011 Qz81 Qz54 Qz5 Qz159.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.


Definition operand_heap {F}(s t:state 64 F):=
globals t=globals s /\memaddrs t=memaddrs s /\be t=be s /\
forall a,w2n a+8<=scratchStart ->memory t a=memory s a.

Lemma operand_heap_frame {F}(s t u:state 64 F):
state_frame u=state_frame t ->operand_heap s t ->operand_heap s u.
Proof.
intros Eq(G & D & B & W).
split;[exact(eq_trans(f_equal (@globals 64 _) Eq)G)|].
split;[exact(eq_trans(f_equal (@memaddrs 64 _) Eq)D)|].
split;[exact(eq_trans(f_equal (@be 64 _) Eq)B)|].
intros a I;exact(eq_trans(f_equal(fun x=>memory x a)Eq)(W a I)).
Qed.

Lemma binding_heap {F}(s:state 64 F) ev f args cost p ls rt r z:
operand_binding_price f=Some cost ->mapped s ->frame_record ev ->active_child s ev ->
Qz81.entry_call s f args p ls rt ->evaluate(p,set_locals ls(dec_clock s))=(r,z) ->finish_or_error r ->
operand_heap s z.
Proof.
intros Price M Fr Ev Entry Run Flow.
destruct(operand_words s ev f args cost p ls rt r z Price M Fr Ev Entry Run Flow)as(G & W).
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
refine(conj G(conj D(conj B _))).
destruct Fr as(Pf & Rf & _);change scratchEnd with 2965299200 in Rf.
intros a Hi;apply W;split;[|lia].
intro E;subst a;rewrite frame_slot_offset in Hi by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.

Lemma reader_heap {F}(s:state 64 F)f args p ls rt r z:
arithmetic_reader 5 f=true ->mapped s ->
Qz81.entry_call s f args p ls rt ->evaluate(p,set_locals ls(dec_clock s))=(r,z) ->
operand_heap s z.
Proof.
intros Ar M Entry Run.
destruct(reader_keep s z _ _ p ls rt _ Ar (proj1 M) Entry Run)as(Mz & Gz).
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
refine(conj Gz(conj D(conj B _)));intros a _;now rewrite Mz.
Qed.

Lemma operand_rows {F}(s t:state 64 F)bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L:
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
operand_heap s t ->
floored_rows s bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L ->
floored_rows t bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L.
Proof.
intros Before After (G & D & B & W) Rows.
pose proof Rows as(prior & (rn & _ & _ & _ & _ & (hp & old & fresh & warm & H & A & Max & _) & _) & _).
refine(rows_heap_step s t hp hp bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L Rows _ _ Before After).
- constructor;[exact H|unfold heap_ptr_at;rewrite G;exact H|exact A|exact(conj(N.le_refl _)Max)|
now rewrite G|now rewrite G|exact D|exact B|].
intros a End;apply W;exact(N.le_trans _ _ _ End Max).
- intros;now rewrite G.
Qed.
End Qz1cfe.

Module Qz1cff.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qze6b Qz4f5 Qz1a8 Qz1cfc Qz1cfe Qz1cfd Qz8b7 Qz1af7 Qz3 Qz1 Qz1c1f Qz4a Qz127b Qz473 Qz1b51 Qzf6c Qz1b27 Qz1984 Qz18 Qzf72 Qz1374 Qz1c67 Qz701 Qz12fe Qz2ac Qz18e Qz4c6 Qz185 Qz1011 Qz81 Qz54 Qz55 Qz491 Qz5 Qz12c1 Qz4b5 Qz173.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.

Definition operand_cells {F}(s t:state 64 F)ev:=
forall a,operand_untouched ev a ->memory t a=memory s a.

Lemma bal_pop_step_cells {F} body(start s t o:state 64 F)root stack ev rec tail l bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qz8b7.builder_region)msg fence first a b key sh q r:
mapped start ->reached body start(panLang.DecCall key sh(strlit "stack_pop")[]q)s ->
bal_inv o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b s ->
evaluate(panLang.DecCall key sh(strlit "stack_pop")[]q,s)=(r,t) ->finish_or_error r ->
bal_inv o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b t /\(operand_cells s t ev /\operand_heap s t) /\(placed_frame_buffer s ev ->placed_frame_buffer t ev) \/
exists u last v,reached body start q u /\mapped u /\bal_inv o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b u /\
(operand_cells s u ev /\operand_heap s u) /\(placed_frame_buffer s ev ->placed_frame_buffer u ev) /\locals u=locals s |+ (key,v) /\evaluate(q,u)=(r,last) /\state_frame t=state_frame last.
Proof.
intros Mst Site(N & Ix & LF & LH)E Fl.
pose proof(path_mapped _ _ _ _ Mst Site)as Ms.
destruct(nested_frame_geometry _ _ _ N)as((Fr & Gap & _) & _).
destruct(dec_step body start s t key sh _ [] q r Site E Fl)as(bd & ls & rt & r0 & z & Entry & In & Body & Fl0 & Cases).
assert(Se:stack_effect(strlit "stack_pop")=true)by(vm_compute;reflexivity).
assert(Iz:rj_inv o ev rec tail l bs tx msg fence first z).
{ destruct Ix as(Lx & Cx & Ox).
destruct(reserved_stack_invocation body start root stack ev rec tail l bs tx msg fence first Mst N(panLang.DecCall key sh(strlit "stack_pop")[]q)(strlit "stack_pop")[]Se(conj eq_refl eq_refl)s bd ls rt r0 z Site(conj Lx Cx)Entry Body Fl0)as(Lz & Cz).
destruct(banked_stack_invocation body start o ev rec(panLang.DecCall key sh(strlit "stack_pop")[]q)(strlit "stack_pop")[]Mst Fr Gap Se(conj eq_refl eq_refl)s bd ls rt r0 z Site(conj(proj1 Lx)Ox)Entry Body Fl0)as(_ & Oz).
exact(conj Lz(conj Cz Oz)). }
pose proof(binding_heap s ev (strlit "stack_pop") [] 1 bd ls rt r0 z eq_refl Ms Fr (proj1(proj1 LF)) Entry Body Fl0)as Heap.
assert(Cells:operand_cells s z ev).
{ exact(proj2(operand_words s ev (strlit "stack_pop") [] 1 bd ls rt r0 z eq_refl Ms Fr (proj1(proj1 LF)) Entry Body Fl0)). }
destruct Cases as[(v & -> & Next & last & Tail & Ft)|(tag & ex & -> & -> & Ft)];[right|left].
2:{
destruct Entry as(vs & A & Look & _).
pose proof(mapped_body _ _ _ _ _ _ _ _ _(proj1 Ms)stack_lookup Look)as Eb;subst bd.
pose proof(pop_exception_memory (set_locals ls(dec_clock s)) z tag ex (proj1 Ms) Body)as Mem.
split;[|split;[split;[intros i I;rewrite(f_equal (@memory 64 _)Ft:memory t=memory z);exact(Cells i I)|exact(operand_heap_frame s z t Ft Heap)]|]].
2:{ exact(buffer_data_transfer s t ev (eq_trans (f_equal (@memory_globals _)Ft) Mem)). }
destruct(evaluate_invariants _ _ _ _ Body)as(D & _ & B & _).
apply(bal_inv_frame o z t root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b Ft).
exact(bal_inv_data o s z root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b Mem D B
(conj N(conj Ix(conj LF LH)))). }
set(u:=set_var key v(set_locals(locals s)z))in *.
assert(Bind:binding_reaches s u key(strlit "stack_pop")[]).
{ destruct Entry as(vs & A & L & _);exists vs,bd,ls,rt,v,z;split;[exact A|split;[exact L|split;[exact Body|reflexivity]]]. }
assert(Price:operand_binding_price(strlit "stack_pop")=Some 1)by(vm_compute;reflexivity).
destruct(linked_operand_binding s u key(strlit "stack_pop")[]ev rec 1 bs pl rows n bo arr tx log builder msg fence first a b Price Ms Fr LF Bind)as(LFu & _ & _).
pose proof(operand_binding_lookup_handles s u key(strlit "stack_pop")[]ev 1 bs pl rows n bo arr tx log builder msg fence first Price Ms Fr(proj1(proj1 LF))Bind LH)as LHu.
exists u,last,v;split;[exact Next|split;[exact(binding_preserves_mapping _ _ _ _ _ Ms Bind)|split;[|split;[exact(conj Cells Heap)|exact(conj (operand_binding_buffer s u key _ [] ev 1 Price Ms Fr (proj1(proj1 LF)) Bind) (conj eq_refl(conj Tail Ft)))]]]].
exact(conj N(conj(rj_frame z u o root stack ev rec tail l bs tx msg fence first N eq_refl Iz)(conj LFu LHu))).
Qed.

Lemma bal_access_step_cells {F} body(start s t o:state 64 F)root stack ev rec tail l bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qz8b7.builder_region)msg fence first a b key sh es q r:
mapped start ->reached body start(panLang.DecCall key sh(strlit "access_gas_cost")es q)s ->
bal_inv o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b s ->
evaluate(panLang.DecCall key sh(strlit "access_gas_cost")es q,s)=(r,t) ->finish_or_error r ->
bal_inv o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b t /\(operand_cells s t ev /\operand_heap s t) /\(placed_frame_buffer s ev ->placed_frame_buffer t ev) \/
exists u last w,reached body start q u /\mapped u /\bal_inv o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b u /\
(operand_cells s u ev /\operand_heap s u) /\(placed_frame_buffer s ev ->placed_frame_buffer u ev) /\locals u=locals s |+ (key,ValWord w) /\evaluate(q,u)=(r,last) /\state_frame t=state_frame last.
Proof.
intros Mst Site Bs E Fl.
pose proof(path_mapped _ _ _ _ Mst Site)as Ms.
pose proof Bs as(N & _).
destruct(dec_step body start s t key sh _ es q r Site E Fl)as(bd & ls & rt & r0 & z & Entry & In & Body & Fl0 & Cases).
set(Q:=bal_inv o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b).
assert(T:forall x y,memory_globals y=memory_globals x ->memaddrs y=memaddrs x ->be y=be x ->Q x ->Q y)
by(intros x y Ex Dx Bx;exact(bal_inv_data o x y root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b Ex Dx Bx)).
assert(Ar:arithmetic_reader 5(strlit "access_gas_cost")=true)by(vm_compute;reflexivity).
pose proof(reader_invocation body start Q(strlit "access_gas_cost")Ar T Mst(panLang.DecCall key sh(strlit "access_gas_cost")es q)es(conj eq_refl eq_refl)s bd ls rt r0 z Site Bs Entry Body Fl0)as Qz.
pose proof(reader_heap s _ _ bd ls rt _ z Ar Ms Entry Body)as Heap.
assert(Cells:operand_cells s z ev).
{ refine(reader_invocation body start (fun u=>operand_cells s u ev)(strlit "access_gas_cost")Ar _ Mst(panLang.DecCall key sh(strlit "access_gas_cost")es q)es(conj eq_refl eq_refl)s bd ls rt r0 z Site (fun _ _=>eq_refl) Entry Body Fl0).
intros x y Eq _ _ C i I;rewrite(f_equal fst Eq:memory y=memory x);exact(C i I). }
destruct Cases as[(v & -> & Next & last & Tail & Ft)|(tag & ex & -> & -> & Ft)];[right|left;split;[exact(bal_inv_frame o z t root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b Ft Qz)|split;[split;[intros i I;rewrite(f_equal (@memory 64 _)Ft:memory t=memory z);exact(Cells i I)|exact(operand_heap_frame s z t Ft Heap)]|]]].
2:{ destruct(reader_keep s z _ _ bd ls rt _ Ar (proj1 Ms) Entry Body)as(Mz & Gz).
apply(buffer_data_transfer s t ev);rewrite(f_equal (@memory_globals _)Ft:memory_globals t=memory_globals z).
unfold memory_globals;now rewrite Mz,Gz. }
assert(W:exists w,v=ValWord w).
{ pose proof Entry as(vs & _ & L & _).
assert(Fn:FLOOKUP guest_table(strlit "access_gas_cost")=Some([(strlit "addr",One)],(function_body guestFn_access_gas_cost,One)))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _(proj1 Ms)Fn L)as Eb;subst bd.
destruct(access_cost_alternatives _ _ v Body)as[Ev|Ev];eexists;exact Ev. }
destruct W as(w & ->).
set(u:=set_var key(ValWord w)(set_locals(locals s)z))in *.
destruct(reader_keep s z _ _ bd ls rt _ Ar (proj1 Ms) Entry Body)as(Mz & Gz).
assert(Buf:placed_frame_buffer s ev ->placed_frame_buffer u ev).
{ apply(buffer_data_transfer s z ev);unfold memory_globals;now rewrite Mz,Gz. }
assert(Mu:mapped u).
{ assert(Bind:binding_reaches s u key(strlit "access_gas_cost")es)
by(destruct Entry as(vs & A & L & _);exists vs,bd,ls,rt,(ValWord w),z;split;[exact A|split;[exact L|split;[exact Body|reflexivity]]]).
exact(binding_preserves_mapping _ _ _ _ _ Ms Bind). }
exists u,last,w;split;[exact Next|split;[exact Mu|split;[exact(bal_inv_frame o z u root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b eq_refl Qz)|split;[exact(conj Cells Heap)|exact(conj Buf(conj eq_refl(conj Tail Ft)))]]]].
Qed.

Lemma bal_mask_step_cells {F} body(start s t o:state 64 F)root stack ev rec tail l bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qz8b7.builder_region)msg fence first a b key sh es q r:
mapped start ->reached body start(panLang.DecCall key sh(strlit "to_address_masked")es q)s ->
bal_inv o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b s ->
evaluate(panLang.DecCall key sh(strlit "to_address_masked")es q,s)=(r,t) ->finish_or_error r ->
exists u last,reached body start q u /\mapped u /\bal_inv o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b u /\
(operand_cells s u ev /\operand_heap s u) /\(placed_frame_buffer s ev ->placed_frame_buffer u ev) /\has_word u key(ev+n2w 240)%w /\locals u=locals s |+ (key,ValWord(ev+n2w 240)%w) /\
evaluate(q,u)=(r,last) /\state_frame t=state_frame last.
Proof.
intros Mst Site(N & Ix & LF & LH)E Fl.
pose proof(path_mapped _ _ _ _ Mst Site)as Ms.
destruct(nested_frame_geometry _ _ _ N)as((Fr & Gap & _) & _).
destruct(dec_step body start s t key sh _ es q r Site E Fl)as(bd & ls & rt & r0 & z & Entry & In & Body & Fl0 & Cases).
pose proof Entry as(vs & A & L & _).
assert(Lg:=L);rewrite(proj1 Ms)in Lg.
pose proof(binding_heap s ev (strlit "to_address_masked") es 0 bd ls rt r0 z eq_refl Ms Fr (proj1(proj1 LF)) Entry Body Fl0)as Heap.
assert(Cells:operand_cells s z ev).
{ exact(proj2(operand_words s ev (strlit "to_address_masked") es 0 bd ls rt r0 z eq_refl Ms Fr (proj1(proj1 LF)) Entry Body Fl0)). }
destruct Cases as[(v & -> & Next & last & Tail & Ft)|(tag & ex & -> & -> & Ft)].
2:{ change(tag=strlit "EvmErr")in Fl0;subst tag;exfalso.
assert(Sf:evm_safe_callee 4(strlit "to_address_masked")=true)by(vm_compute;reflexivity).
exact(evm_safe_callee_sound 4(strlit "to_address_masked")Sf vs bd ls rt Lg(set_locals ls(dec_clock s))z ex(proj1 Ms)Body). }
assert(Fn:FLOOKUP guest_table(strlit "to_address_masked")=Some([(strlit "v",Comb[One;One;One;One])],(function_body guestFn_to_address_masked,One)))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _(proj1 Ms)Fn L)as Eb;subst bd.
assert(Ev:FLOOKUP(globals(set_locals ls(dec_clock s)))(strlit "ev")=Some(ValWord ev))by exact(proj1(proj1 LF)).
pose proof(masked_actual_key(set_locals ls(dec_clock s))z ev v Ev Body)as ->.
pose proof Fr as(Pf & Rf & _);change scratchEnd with 2965299200 in Rf.
assert(Roof:w2n ev+260<=dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
destruct(to_address_masked_writes(set_locals ls(dec_clock s))z ev _(proj1 Ms)Ev Roof Body)as(Gl & Mem).
destruct(evaluate_invariants _ _ _ _ Body)as(D & _ & B0 & _).
pose proof(rj_frame s(set_locals ls(dec_clock s))o root stack ev rec tail l bs tx msg fence first N eq_refl Ix)as(Lx & Cx & Ox).
assert(Off:forall i,i<=280 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
destruct(frame_keep(set_locals ls(dec_clock s))z o root stack ev rec tail l bs tx msg fence first N Gl D B0 ltac:(intros x[X|[X|(j & J & ->)]];apply Mem;[left;lia|right;lia|left;rewrite Off by(cbn in J;intuition lia);cbn in J;intuition lia]) Lx Cx Ox)as(Lz & Cz & Oz).
assert(Iz:rj_inv o ev rec tail l bs tx msg fence first z)by exact(conj Lz(conj Cz Oz)).
set(u:=set_var key(ValWord(ev+n2w 240)%w)(set_locals(locals s)z))in *.
assert(Bind:binding_reaches s u key(strlit "to_address_masked")es).
{ exists vs,(function_body guestFn_to_address_masked),ls,rt,(ValWord(ev+n2w 240)%w),z;split;[exact A|split;[exact L|split;[exact Body|reflexivity]]]. }
assert(Price:operand_binding_price(strlit "to_address_masked")=Some 0)by(vm_compute;reflexivity).
destruct(linked_operand_binding s u key(strlit "to_address_masked")es ev rec 0 bs pl rows n bo arr tx log builder msg fence first a b Price Ms Fr LF Bind)as(LFu & _ & _).
pose proof(operand_binding_lookup_handles s u key(strlit "to_address_masked")es ev 0 bs pl rows n bo arr tx log builder msg fence first Price Ms Fr(proj1(proj1 LF))Bind LH)as LHu.
exists u,last;split;[exact Next|split;[exact(binding_preserves_mapping _ _ _ _ _ Ms Bind)|split;[|split;[exact(conj Cells Heap)|split;[exact(operand_binding_buffer s u key _ es ev 0 Price Ms Fr (proj1(proj1 LF)) Bind)|];split;[exact(has_word_set_same s z key _)|split;[reflexivity|exact(conj Tail Ft)]]]]]].
exact(conj N(conj(rj_frame z u o root stack ev rec tail l bs tx msg fence first N eq_refl Iz)(conj LFu LHu))).
Qed.
End Qz1cff.
