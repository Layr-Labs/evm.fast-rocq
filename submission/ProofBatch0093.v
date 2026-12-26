From Candidate Require Import ProofBatch0091 ProofBatch0092 ProofBatch0000 ProofBatch0084 ProofBatch0081 ProofBatch0013 ProofBatch0014 ProofBatch0023 ProofBatch0061 ProofBatch0066 ProofBatch0021 ProofBatch0004 ProofBatch0039 ProofBatch0003 ProofBatch0002 ProofBatch0082 ProofBatch0057 ProofBatch0088 ProofBatch0006 ProofBatch0071 ProofBatch0054 ProofBatch0062 ProofBatch0011 ProofBatch0089 ProofBatch0053 ProofBatch0077 ProofBatch0080 ProofBatch0070 ProofBatch0046 ProofBatch0079 ProofBatch0085 ProofBatch0072 ProofBatch0010 ProofBatch0073 ProofBatch0059 ProofBatch0040 ProofBatch0074 ProofBatch0044 ProofBatch0033 ProofBatch0056 ProofBatch0064 ProofBatch0075 ProofBatch0038 ProofBatch0042 ProofBatch0024 ProofBatch0060 ProofBatch0007 ProofBatch0035 ProofBatch0086 ProofBatch0067 ProofBatch0034 ProofBatch0045 ProofBatch0012 ProofBatch0055 ProofBatch0026 ProofBatch0028 ProofBatch0063 ProofBatch0051 ProofBatch0047 ProofBatch0076 ProofBatch0030 ProofBatch0068 ProofBatch0052 ProofBatch0049 ProofBatch0069 ProofBatch0031 ProofBatch0019 ProofBatch0037 ProofBatch0032 ProofBatch0001 ProofBatch0078 ProofBatch0005 ProofBatch0043 ProofBatch0036 ProofBatch0083 ProofBatch0018 ProofBatch0041 ProofBatch0022 ProofBatch0087.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.pancake Require panLang.
From Galette.cakeml.pancake.semantics Require panSem panProps pan_commonProps.
From InitE.Guest Require Ast HostMemory.
From InitE.InitE Require Parameters SourceSemantics SourceAllocation.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.cakeml.compiler.encoders.asm Require asm.
From Galette.HOL.src.list.src.list Require extra.
From Galette.HOL.src.list.src Require list.
From Stdlib.Sorting Require Permutation.

Module Qz2100.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import BBCopy Qz20b5 Qz20ff Qz20fe Qz2097 Qz3 Qz1cad Qz1b19 Qz1bf Qz1c6 Qz2e3 Qz113c Qz13c1 Qz17 Qz2a3 Qz13a3 Qz90 Qz60f Qz62f Qz7e Qz50 Qz1b90 Qz1a3 Qz5 Qz1d Qz5f.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guest_table dispatcher guestAst.
Import ListNotations.


Import Qzf43 Qzf.
(* The arena proof uses the system return bound. The bank and gas facts
   need only the particular head that supplied the dispatch. *)
Definition layout_funding (start head a:state 64 HostMemory.HostMemory) lower bs pl rows n bo arr tx log buf address msg fence first lo:Prop:=
exists cut pre,lower<=cut /\Qzf43.driver_prefix head pre /\enters_loop frame_guard pre=true /\
cut<clock pre /\state_frame a=state_frame(dec_clock pre) /\
earlier_heads start head bs pl rows n bo arr tx log buf address msg fence first lo cut /\
past_meter head cut.

Theorem layout_funded_frame start sys head a lower bs pl rows n bo arr tx log buf address msg fence first lo:
let main:=function_body guestFn_process_unchecked_system_transaction in
mapped start ->base_addr start=n2w sourceBase ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
reached Qz1d.entry_call start main sys ->reached main sys driver head ->reached driver head frame_dispatch_call a ->
lower<=clock(snd(evaluate(main,sys))) ->
layout_funding start head a lower bs pl rows n bo arr tx log buf address msg fence first lo ->
guest_arenas a /\copy_ready a /\
exists root stack ev rec tail l,nested_frames root stack ((ev,rec)::tail) /\xinv ev rec tail l a /\
reserved_chain a bs tx msg fence first ((ev,rec)::tail) /\placed_frame_buffer a ev.
Proof.
intros main M Base U P Sys Path At Time (cut & pre & Le & Prefix & On & Strict & Frame & Before & Past).
pose proof(reached_trans _ _ _ _ _ _ Sys Path)as Root.
destruct(Before pre Prefix On ltac:(lia))as(((Full & C) & _) & (ev & rec & tail & root & stack & X & N & Spill & _ & _ & Buffer & _) & _).
pose proof(proj1 X)as(Ev & Cur & _).
assert(Cs:current_chain pre ev rec tail)by exact(conj Ev(conj Cur Spill)).
destruct(proj2 Full ev rec tail Cs)as((l & Xs) & _).
destruct(rj_frame pre a pre root stack ev rec tail l bs tx msg fence first N Frame
(conj Xs(conj(C ev rec tail Cs)(fun addr _=>eq_refl))))as(Xa & Ca & _).
pose proof(reached_trans _ _ _ _ _ _ Root(buffer_prefix_reached head pre Prefix))as Visit.
pose proof(consumer_arenas start pre frame_loop lower M Base U P eq_refl Visit ltac:(lia))as Arena.
assert(Buf:placed_frame_buffer a ev)by(change(placed_frame_buffer(state_frame a)ev);rewrite Frame;exact Buffer).
assert(Aa:guest_arenas a)by(change(guest_arenas(state_frame a));rewrite Frame;exact Arena).
pose proof(proj1(meter_ranges pre a (Past pre Prefix On ltac:(lia)) Frame))as Span.
split;[exact Aa|split;[exact Span|]].
exists root,stack,ev,rec,tail,l;exact(conj N(conj Xa(conj Ca Buf))).
Qed.
End Qz2100.

Module Qz2101.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import BBCopy Qz1cb6 Qz1cba Qz1ef2 Qz20b3 Qz20b7 Qz20b6 Qz20cd Qzdb Qz2f5 Qz160b Qz1b19 Qzd91 Qz1bf Qz1b3c Qz1b09 Qzd8a Qz113c Qz11fa Qz17 Qz13a3 Qz90 Qz2ff Qz7e Qz50 Qz160c Qz5 Qz67b Qz1d Qz162 Qz5f.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Local Opaque dispatcher.



Import ListNotations.

(* In scratch this condition is automatic. After relocation, reserve the
   vector against both the message tables and the witness storage cache. *)
Definition cache_log_ready {F}(s:state 64 F) bs tx msg fence first:Prop:=
log_ready s bs tx msg fence first /\
forall ev,active_child s ev ->forall l data cap,gas_cell s ev 88=panSem.Word l ->
gas_cell s l 0=panSem.Word data ->gas_cell s l 16=panSem.Word(n2w cap) ->
cap<dimword 64 ->w2n data<scratchStart ->
forall ws item,live_cache s ws item ->forall base len,cache_regions ws item base len ->
segment_apart base len data (8*cap).

Lemma log_cache_storage {F}(s:state 64 F)ev rec l bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ws item:
full_packet s ev rec ->gas_cell s ev 88=panSem.Word l ->active_child s ev ->
cache_log_ready s bs tx msg fence first ->live_cache s ws item ->
runtime_lookup_layout s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ->
frame_log_storage s ev l hp (fun a=>lookup_layout_cell bs tx msg ((old++fresh)++warm) a \/
exists base len,cache_regions ws item base len /\contained_word base len a).
Proof.
intros Act Slot E (Res & Extra) Cache Layout.
destruct(reserved_log_storage s ev rec l bs pl rows n bo arr tx log builder msg fence first hp old fresh warm
Act Slot (Res ev E) Layout)as(data & count & cap & H & Hi & Vec & Pos & Fit & Low & Top & Gap & Apart).
exists data,count,cap;split;[exact H|split;[exact Hi|split;[exact Vec|]]].
refine(conj Pos(conj Fit(conj Low(conj Top(conj Gap _))))).
intros a [Cell|(base & len & R & W)];[exact(Apart a Cell)|].
pose proof Cache as(h & Hh & _ & _ & Ws & Live).
unfold heap_ptr_at in H,Hh;rewrite H in Hh;injection Hh as <-.
destruct(cache_regions_fit s hp ws item Ws Live base len R)as(_ & _ & Bound).
unfold contained_word in W;split;[lia|].
destruct(N.lt_ge_cases(w2n data)scratchStart)as[D|D];[|lia].
assert(Small:cap<dimword 64)by(pose proof(w2n_lt l);lia).
specialize(Extra ev E l data cap Slot (proj1 Vec)(proj2(proj2 Vec))Small D ws item Cache base len R).
unfold segment_apart in Extra;lia.
Qed.

Theorem log_dispatch_cache {F}(start s t:state 64 F)root stack ev rec tail l op bs pl rows n bo arr tx log builder msg fence first:
mapped start ->reached Qz1d.entry_call start frame_dispatch_call s ->
160<=op<=164 ->eval s frame_opcode_fetch=Some(ValWord(n2w op)) ->nested_frames root stack((ev,rec)::tail) ->
xinv ev rec tail l s ->placed_frame_buffer s ev ->guest_arenas s ->copy_ready s ->
cache_log_ready s bs tx msg fence first ->
evaluate(frame_dispatch_call,s)=(None,t) ->
sload_head_cache start (state_frame s) bs pl rows n bo arr tx log builder msg fence first ->
sload_head_cache start (state_frame t) bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros M Site Range Fetch N X Buf Arena Ready LogReady Call Cache kb Key.
pose proof(path_mapped _ _ _ _ M Site)as Ms.
pose proof X as(((E & _) & _) & (Act & _) & _ & L88).
destruct(copy_cells s ev Buf Arena (Ready ev E))as(H32 & H64 & Gas & Align & _).
assert(K:FLOOKUP(globals s)evm_key_name=Some(ValWord kb)).
{ pose proof(run_keeps_key _ _ (proj1(proj2(proj2 evm_startup_checks))) (frame_dispatch_call,s) (proj1 Ms) eq_refl _ _ Call)as Eq;cbn[snd]in Eq;rewrite <-Eq;exact Key. }
destruct(Cache kb K)as(ws & item & Work & Record & Input).
exists ws,item;split;[exact Work|split;[exact Record|]].
refine(cache_frame_eq t (state_frame t) ws item kb bs pl rows n bo arr tx log builder msg fence first eq_refl _).
destruct(cache_frame_eq (state_frame s) s ws item kb bs pl rows n bo arr tx log builder msg fence first eq_refl Input)
as(Live & Apart & KeyBuf & hp & old & fresh & warm & Layout & Sep).
pose proof(log_cache_storage s ev rec l bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ws item Act L88 E LogReady Live Layout)as Storage.
destruct(log_protected_dispatch start s t root stack ev rec tail l op _ _ hp _ Storage M Site Range Fetch
Ms N X Buf Arena (load_cell_word _ _ _) H64 Gas (ex_intro _ _ (conj H32 Align)) Call)
as(_ & Bs & Ts & Keep & _ & stop & Ptr & Al & Bounds).
destruct(evaluate_invariants _ _ _ _ Call)as(D & _ & B & _).
split.
- destruct Live as(h & H & _ & _ & Low & C).
pose proof(proj1 Layout)as H0;unfold heap_ptr_at in H,H0;rewrite H0 in H;injection H as <-.
exists stop;split;[exact Ptr|split;[exact Al|split;[exact(proj2 Bounds)|split;[exact Low|]]]].
refine(cache_regions_frame s t hp stop ws item C (proj1 Bounds) _ D B _).
+ exact(run_keeps_key _ _ (proj1 ws_pointer_after_init) (frame_dispatch_call,s)(proj1 Ms) eq_refl _ _ Call).
+ intros base len a R W;apply Keep;right;exists base,len;auto.
- split;[exact Apart|split;[exact KeyBuf|exists stop,old,fresh,warm;split;[|exact Sep]]].
exact(runtime_lookup_layout_frame s t bs pl rows n bo arr tx log builder msg fence first hp stop old fresh warm
Layout Ptr Al Bounds Bs Ts D B (fun a A=>Keep a(or_introl A))).
Qed.
End Qz2101.

Module Qz2102.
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
Import Qz2101 Qz1cba Qz1cc4 Qz20b4 Qz20bd Qz20b6 Qz20b9 Qz1cc5 Qz1f1f Qzd62 Qz1b19 Qz191e Qz1a85 Qz1b3c Qz15e6 Qzd57 Qz11fa Qzdea Qz5 Qz67b Qz9fd Qz162.
Open Scope N_scope.
Local Opaque guest_table evaluate.

Import Qz1f58 Qz15ba.
Lemma lookup_rows_unique {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp old fresh warm top os fs wm:
runtime_lookup_layout s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ->
runtime_lookup_layout s bs pl rows n bo arr tx log builder msg fence first top os fs wm ->
hp=top /\old=os /\fresh=fs /\warm=wm.
Proof.
intros(H & _ & _ & _ & _ & _ & _ & _ & _ & _ & O & T & W & (E & _) & _)
(P & _ & _ & _ & _ & _ & _ & _ & _ & _ & O' & T' & W' & (E' & _) & _).
split;[unfold heap_ptr_at in H,P;rewrite H in P;now injection P|].
split.
- refine(bound_reusable_rows_unique s hp top bs _ old os O O' _ _).
+ intros q I;exact(proj1(E q(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_introl I)))))).
+ intros q I;exact(proj1(E' q(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_introl I)))))).
- split.
+ refine(bound_reusable_rows_unique s hp top tx _ fresh fs T T' _ _).
* intros q I;exact(proj1(E q(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_intror I)))))).
* intros q I;exact(proj1(E' q(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_intror I)))))).
+ refine(bound_reusable_rows_unique s hp top msg _ warm wm W W' _ _).
* intros q I;exact(proj1(E q(in_or_app _ _ _(or_intror I)))).
* intros q I;exact(proj1(E' q(in_or_app _ _ _(or_intror I)))).
Qed.

Definition log_layout_ready {F}(s:state 64 F)bs pl rows n bo arr tx log buf address msg fence first lo:Prop:=
cache_log_ready s bs tx msg fence first /\
beacon_log_ready s bs pl rows n bo arr tx log buf address msg fence first lo.

Lemma scratch_log_layout {F}(s:state 64 F)bs pl rows n bo arr tx log buf address msg fence first lo:
scratch_log s ->log_layout_ready s bs pl rows n bo arr tx log buf address msg fence first lo.
Proof.
intros S;split.
- split;intros ev A l data cap Slot Data Cap Small D;pose proof(S ev A l data Slot Data);lia.
- now left.
Qed.

Lemma log_layout_storage {F}(s:state 64 F)ev rec tail l bs pl rows n bo arr tx log buf address msg fence first lo L0 ws item kb hp old fresh warm:
let builder:=BuilderKeyBuffer buf in
xinv ev rec tail l s ->w2n log+journal_bytes<=w2n tx ->
cache_prefix s ws item kb bs pl rows n bo arr tx log builder msg fence first ->
runtime_lookup_layout s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ->
storage_cache_gap bs pl bo tx log msg fence L0 item ->
floored_rows s bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo L0 ->
log_layout_ready s bs pl rows n bo arr tx log buf address msg fence first lo ->
exists L,storage_cache_gap bs pl bo tx log msg fence L item /\
floored_rows s bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo L /\
frame_log_storage s ev l hp (fun a=>log_row_cell bs tx msg log (L++(old++fresh)++warm)a \/w2n a+8<=w2n bs \/
exists base len,cache_regions ws item base len /\contained_word base len a).
Proof.
intros builder X After Prefix Lay Gap0 Live ((_ & Extra) & Ready).
pose proof(proj1(proj1(proj1 X)))as E.
pose proof X as(_ & _ & _ & L88).
pose proof Live as(prior & (rn & State) & Floor).
destruct(beacon_log_storage s ev rec tail l bs pl rows n bo arr tx log buf address msg fence first lo X After
(ex_intro _ prior(conj(ex_intro _ rn(ex_intro _ L0 State))Floor)) Ready)
as(R & top & os & fs & wm & Rows & Lookup & Storage).
destruct(lookup_rows_unique s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm top os fs wm Lay Lookup)
as(<- & <- & <- & <-).
destruct(floored_rows_meet s bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo L0 R Live Rows)
as(items & Common & Sub).
exists items;split.
{ intros b k c len J Seg;apply(Gap0 b k c len);[|exact Seg].
destruct J as[J|[J|[J|[J|[J|[J|[J|(r & Hit & S)]]]]]]];try tauto.
do 7 right;exists r;exact(conj(proj1(Sub r Hit)) S). }
split;[exact Common|].
pose proof Lay as(_ & _ & _ & BT & TF & _).
destruct Storage as(data & count & cap & Pt & Hi & Vec & Pos & Fit & Low & Top & Gap & Clear).
exists data,count,cap;refine(conj Pt(conj Hi(conj Vec(conj Pos(conj Fit(conj Low(conj Top(conj Gap _)))))))).
assert(Small:cap<dimword 64)by(pose proof(w2n_lt l);lia).
intros a [Cell|[U|(base & len & Reg & W)]].
+ apply Clear;left.
destruct Cell as[[B|[T|[M|(r & b & len & I & Seg & Cell)]]]|J];try solve[unfold log_row_cell,lookup_layout_cell;tauto].
left;right;right;right;exists r,b,len;split;[|auto].
apply in_or_app;apply in_app_or in I as[I|I];[left;exact(proj2(Sub r I))|now right].
+ apply Clear;right;lia.
+ pose proof(proj1 Prefix)as(h & Hh & _ & _ & Ws & Cache).
unfold heap_ptr_at in Pt,Hh;rewrite Pt in Hh;injection Hh as <-.
destruct(cache_regions_fit s hp ws item Ws Cache base len Reg)as(_ & _ & Bound).
unfold contained_word in W;split;[lia|].
destruct(N.lt_ge_cases(w2n data)scratchStart)as[D|D];[|lia].
specialize(Extra ev E l data cap L88 (proj1 Vec)(proj2(proj2 Vec))Small D ws item (proj1 Prefix) base len Reg).
unfold segment_apart in Extra;lia.
Qed.
End Qz2102.

Module Qz2103.
Import Parameters.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.

Import panSem panProps.
Import Ast.




Import BBCopy Qz1cb6 Qz1cba Qz1925 Qz20b5 Qz2100 Qz20b3 Qz2102 Qz20b2 Qz20b9 Qz20fe Qz20fd Qz1f41 Qzd62 Qz3 Qz2f5 Qzd91 Qz1bf Qzd57 Qz11fa Qz17 Qz2a3 Qz90 Qz2ff Qz60f Qz7e Qz1a3 Qz5 Qz1d Qz162.
Open Scope N_scope.
Local Opaque evaluate guest_table dispatcher guestAst.
Import ListNotations.

Theorem log_storage_layout_step start sys head s t lower op bs pl rows n bo arr tx log buf address msg fence first lo kb:
let main:=function_body guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
mapped start ->base_addr start=n2w sourceBase ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
reached Qz1d.entry_call start main sys ->reached main sys driver head ->reached driver head frame_dispatch_call s ->
lower<=clock(snd(evaluate(main,sys))) ->
layout_funding start head s lower bs pl rows n bo arr tx log buf address msg fence first lo ->160<=op<=164 ->eval s frame_opcode_fetch=Some(ValWord(n2w op)) ->
evaluate(frame_dispatch_call,s)=(None,t) ->w2n log+journal_bytes<=w2n tx ->
log_layout_ready s bs pl rows n bo arr tx log buf address msg fence first lo ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
storage_layout start t bs pl rows n bo arr tx log buf address msg fence first lo kb.
Proof.
intros main builder M Base U P Root Path At Time Funding Range Fetch Call After Ready
(ws & item & L0 & Work & PW & Placed & Loc & Prefix & Gap0 & Live).
pose proof Prefix as(Cache & Apart & KeyBuf & hp & old & fresh & warm & Lay & Sep).
destruct(layout_funded_frame start sys head s lower bs pl rows n bo arr tx log buf address msg fence first lo
M Base U P Root Path At Time Funding)as(Arena & Copy & root & stack & ev & rec & tail & l & N & X & C & Buf).
pose proof(proj1(proj1(proj1 X)))as E.
pose proof(reached_trans _ _ _ _ _ _ Root(reached_trans _ _ _ _ _ _ Path At))as Site.
pose proof(path_mapped _ _ _ _ M Site)as Ms.
destruct(log_layout_storage s ev rec tail l bs pl rows n bo arr tx log buf address msg fence first lo L0 ws item kb hp old fresh warm
X After Prefix Lay Gap0 Live Ready)as(L & Gap & Rows & Storage).
destruct(copy_cells s ev Buf Arena (Copy ev E))as(H32 & H64 & Gas & Align & _).
pose proof(log_protected_dispatch start s t root stack ev rec tail l op _ _ hp _ Storage
M Site Range Fetch Ms N X Buf Arena (load_cell_word _ _ _) H64 Gas (ex_intro _ _ (conj H32 Align)) Call)as Foot.
pose proof Foot as(St & Bs & Ts & Keep & High & top & Pt & Al & Span).
pose proof(dispatch_counter_frame s t _ Ms Fetch (log_counters op Range) Call)as J.
destruct(evaluate_invariants _ _ _ _ Call)as(Dom & _ & Byte & _).
pose proof Lay as(H & A & Max & BT & TF & FM & MF & FH & _).
assert(LK:forall a,lookup_layout_cell bs tx msg ((old++fresh)++warm)a ->memory t a=memory s a).
{ intros a Hit;apply Keep;left;left.
destruct Hit as[B|[T|[Msg|(row0 & b & len & I & Seg & Cell)]]];[now left|right;now left|right;right;now left|].
right;right;right;exists row0,b,len;split;[apply in_or_app;now right|auto]. }
exists ws,item,L;split;[exact Work|split;[exact PW|split]].
- apply(cache_placed_slab s t ws bs item kb pl rows n bo arr tx log builder msg fence first Prefix Placed).
intros a _ End;apply Keep;right;now left.
- split;[exact Loc|split].
2:{ split;[exact Gap|].
exact(log_rows_post s t ev rec bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo hp old fresh warm L
Rows Lay After Dom Byte J (conj St(conj Bs(conj Ts(conj (fun a K=>Keep a(or_introl K))(proj2(proj2(proj2(proj2 Foot))))))))). }
split.
+ destruct Cache as(h & H0 & _ & _ & Low & C0).
unfold heap_ptr_at in H,H0;rewrite H in H0;injection H0 as <-.
exists top;split;[exact Pt|split;[exact Al|split;[exact(proj2 Span)|split;[exact Low|]]]].
refine(cache_regions_frame s t hp top ws item C0 (proj1 Span) _ Dom Byte _).
* exact(run_keeps_key _ _ (proj1 ws_pointer_after_init) (frame_dispatch_call,s)(proj1 Ms) eq_refl _ _ Call).
* intros base len a R W;apply Keep;right;right;exists base,len;auto.
+ split;[exact Apart|split;[exact KeyBuf|exists top,old,fresh,warm;split;[|exact Sep]]].
exact(runtime_lookup_layout_frame s t bs pl rows n bo arr tx log builder msg fence first hp top old fresh warm
Lay Pt Al Span Bs Ts Dom Byte LK).
Qed.
End Qz2103.

Module Qz2104.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import BBCopy Qz20b5 Qz20ff Qz20fe Qz2097 Qz3 Qz1cad Qz1b19 Qz1bf Qz1c6 Qz2e3 Qz113c Qz13c1 Qz17 Qz2a3 Qz13a3 Qz90 Qz60f Qz62f Qz7e Qz50 Qz1b90 Qz1a3 Qz5 Qz1d Qz5f.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guest_table dispatcher guestAst.
Import ListNotations.
End Qz2104.

Module Qz2105.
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
Import Qz993 Qzd6b Qzdf9 Qz1f1b Qz1ef2 Qz1cc4 Qz1efd Qz1f40 Qz1a80 Qz1ef5 Qz1ef6 Qz1efc Qz20fd Qz1a55 Qz1ef7 Qz1a6b Qz1d6e Qz1f1a Qz1f22 Qz1f0f Qz1f21 Qz1cc2 Qz1cc0 Qzd62 Qzdb Qz3 Qz16f3 Qz1 Qz159 Qz17e Qz16f6 Qz1713 Qz1710 Qz1a85 Qz1688 Qzd57 Qz17 Qzdfe Qz1aa8 Qz1aaa Qzd63 Qz50 Qz5 Qz67b Qz9fd Qz100d Qz9ec Qz6b7 Qz170f Qz179f Qz6b0 Qzd66 Qz889 Qz8c.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate guest_table guestAst.

Theorem storage_mark_slab {F}(head s t:state 64 F)bs pl rows n bo arr tx log buf cell dir msg fence first floor packet endp prior kbuf address lo L:
let builder:=BuilderKeyBuffer buf in
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet endp in
let R:=fun x=>floored_rows x bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo L in
mapped s ->w2n log+journal_bytes<=w2n tx ->storage_key_order bs tx ->
G s ->R s ->has_word s(strlit "k")(block_key_address bs) ->evaluate(mark_read_call 24 "k",s)=(None,t) ->
forall a,88<=w2n a ->w2n a+8<=w2n bs ->memory t a=memory s a.
Proof.
intros builder G R M After Order Before Rows K Run.
pose proof Rows as(_ & (_ & _ & _ & _ & _ & RM & _ & Ext & _) & _).
pose proof(own_inner_rows s bs pl rows n bo arr tx log builder msg fence first L RM Ext)as Tables.
set(O:=layout_regions (message_table_regions bs pl rows n bo arr tx log builder fence first) L).
assert(BsR:O bs 80)by(left;left;left;left;split;reflexivity).
assert(TxR:O tx 72)by(left;left;right;split;reflexivity).
assert(MsgR:O fence(w2n first-w2n fence))by(left;right;split;reflexivity).

set(spec:=Build_record_table 24 52 56 32).
assert(Member:List.In spec tx_rows)by(unfold spec,tx_rows;cbn[List.In];tauto).
pose proof Tables as(hp & os & fs & ws & H & A & Lim & _ & _ & _ & _ & _ & _ & Tsg & _ & Tx & _).
destruct(row_binding_member s tx _ _ spec Tx Member)as(pre & item & post & Parts & (Slot & _)).
set(tab:=table_address item).
set(key:=block_key_address bs).
destruct(returning_mark_read s t 24 "k" tx tab key (proj1 M)Tsg Slot K Run)
as(en & fin & ret & T & Key & V & Entry & Body & Exit).
assert(Me:mapped en)by(change(mapped(state_frame en));rewrite Entry;exact M).
assert(SlotE:gas_cell en tx 24=Word tab)by(change(gas_cell(state_frame en)tx 24=Word tab);rewrite Entry;exact(proj2 Slot)).
pose proof(beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet endp s en Entry Before)as Pre.
assert(Mark:mark_slot en bs tx tab)by(right;exists spec;split;[exact Member|split;[cbn;tauto|exact SlotE]]).
pose proof(active_key_region bs pl rows n bo arr tx log builder)as Reg.
assert(Q:supported_mark en O tab key).
{ exact(storage_mark_support head en bs pl rows n bo arr tx log buf cell dir msg fence first floor packet endp tab O Pre SlotE (or_introl(or_introl Reg)) Order). }
destruct(mark_tables en fin bs tx msg fence first tab key (n2w 1) ret O BsR TxR MsgR Me
(runtime_tables_frame s en bs tx msg fence first O Entry Tables) Mark Q T Key V Body)as(Final & Protected & _).
pose proof(runtime_tables_frame fin t bs tx msg fence first O Exit Final)as Own.
assert(Keep:forall b len a,O b len ->contained_word b len a ->memory t a=memory s a).
{ intros b len a U C;change(memory(state_frame t)a=memory(state_frame s)a);rewrite Exit,<-Entry;exact(Protected b len a U C). }
intros ptr Lp Up;apply(Keep (n2w 88)(w2n bs+80-88)ptr).
- left;left;left;unfold withdrawal_block_regions;do 5 right;auto.
- unfold contained_word;change(w2n(n2w 88:word 64))with 88;lia.
Qed.
Theorem storage_placed_prefix {F}(head c t:state 64 F)bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items addr v ws cache kb:
let builder:=BuilderKeyBuffer buf in
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let R:=fun x=>floored_rows x bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items in
w2n pl+64<=w2n ws ->88<=w2n pl ->cache_placed c ws bs ->mapped c ->has_word c(strlit "addr")addr ->
FLOOKUP(globals c)sk_key=Some(ValWord(block_key_address bs)) ->storage_key_order bs tx ->
w2n pl+64<=w2n bs ->w2n(block_key_address bs)+64<=w2n log ->w2n log+journal_bytes<=w2n tx ->
w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->
cache_prefix c ws cache kb bs pl rows n bo arr tx log builder msg fence first ->
account_block_key c bs addr ->G c ->R c ->evaluate(read_storage_body,c)=(Some(panSem.Return v),t) ->
exists mid last,lreach read_storage_body c read_storage_suffix mid /\
evaluate(read_storage_suffix,mid)=(Some(panSem.Return v),last) /\state_frame t=state_frame last /\
cache_placed mid ws bs /\
has_word mid(strlit "addr")addr /\account_block_key mid bs addr /\cache_prefix mid ws cache kb bs pl rows n bo arr tx log builder msg fence first /\G mid /\R mid.
Proof.
intros builder G R PW Base Placed M Addr Sk Order PL Gap After O BA Low Cache Key Gc Rc Run.
pose proof(proj1 M)as C.
pose proof(proj1 Order)as BL.
assert(Before:w2n bs+80<=w2n log)by lia.
cbn[read_storage_body function_body guestFn_get_storage body]in Run.
destruct(lexical_binding_return read_storage_body c c t _ _ _ _ _ v (lr0 _ _) Run)
as(b & ls & rt & val & z1 & last & En & Run1 & L & Tail & ->).
pose proof(Qz1688.lookup_body _ _ _ _ _ _ _ _ _ C En skc_lookup)as ->.
set(c1:=set_locals ls(dec_clock c))in *.
assert(Sk1:FLOOKUP(globals c1)sk_key=Some(ValWord(block_key_address bs)))by exact Sk.
assert(Fit:w2n(block_key_address bs)+52<=dimword 64)by(destruct Order;pose proof(w2n_lt tx);lia).
pose proof(returning_storage_key_is_buffer c1 z1 _ val C Sk1 Fit Run1)as ->.
destruct(storage_key_range c1 z1 _ _ C Sk1 Fit Run1)as(G1 & U1).
destruct(evaluate_invariants _ _ _ _ Run1)as(D1 & _ & B1 & _).
set(x1:=set_var(strlit "k")(ValWord(block_key_address bs))(set_locals(locals c)z1))in *.
destruct(seq_call_ret _ _ _ _ _ _ Tail)as(mid & Mark & End).
assert(Mx:mapped x1)by exact(mapped_preserved _ _ _ _ Run1 M).
assert(Gx:G x1).
{ apply(beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop z1 x1 eq_refl).
exact(key_catalog head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop c1 z1 M
(beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop c c1 eq_refl Gc)
PL BL Gap ltac:(lia) O BA Low G1 D1 B1 U1). }
pose proof(key_buffer_rows c1 z1 bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items BL Gap After G1 D1 B1 U1
(rows_frame_step c c1 bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After eq_refl Rc))as Rz.
pose proof(rows_frame_step z1 x1 bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After eq_refl Rz)as Rx.
exists mid,last;split;[exact(lrs _ _ _ _ _ _ L(l_seqr _ _ _ _ Mark))|split;[exact End|split;[reflexivity|split]]].
- apply(cache_placed_slab c mid ws bs cache kb pl rows n bo arr tx log builder msg fence first Cache Placed).
intros a La U;rewrite(storage_mark_slab head x1 mid bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items
Mx After Order Gx Rx (bind_same _ _ _) Mark a ltac:(lia) U).
change(memory z1 a=memory c1 a);apply U1;left;lia.
- split.
+ destruct(ordinary_call_exit _ _ x1 mid None Mark Logic.I)as(vs & p2 & ls2 & rt2 & v2 & u2 & _ & _ & _ & _ & ->).
change(has_word x1(strlit "addr")addr);apply bind_other;[discriminate|exact Addr].
+ split.
{ pose proof(mark_message bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop head c Gc)as Rc0.
pose proof(rt_same c c1 _ _ _ _ _ _ _ _ _ _ _ _ Rc0 eq_refl eq_refl eq_refl eq_refl)as Rc1.
pose proof(returning_storage_key_keeps_runtime_tables c1 z1 bs pl rows n bo arr tx log builder msg fence first _ C Sk1 Order Rc1 Run1)as Rz1.
pose proof(buffer_block_key c1 z1 bs pl rows n bo arr tx log builder msg fence first addr Rc1 Order G1 D1 B1 U1
(account_block_key_frame_k c c1 bs addr eq_refl Key))as Kz.
exact(transaction_storage_block_key x1 mid bs pl rows n bo arr tx log builder msg fence first addr (block_key_address bs)
(rt_same z1 x1 _ _ _ _ _ _ _ _ _ _ _ _ Rz1 eq_refl eq_refl eq_refl eq_refl)
(account_block_key_frame_k z1 x1 bs addr eq_refl Kz) (mapped_preserved _ _ _ _ Run1 M) (bind_same _ _ _) Mark). }
split.
* pose proof(cache_code_key_frame c1 z1 ws cache kb bs pl rows n bo arr tx log builder msg fence first
(cache_frame_eq c c1 ws cache kb bs pl rows n bo arr tx log builder msg fence first eq_refl Cache) Order G1 D1 B1 U1)as Cz.
exact(transaction_storage_cache head x1 mid bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop ws cache kb Gx
(cache_frame_eq z1 x1 ws cache kb bs pl rows n bo arr tx log builder msg fence first eq_refl Cz) Order Mx (bind_same _ _ _) Mark).
* refine(storage_mark_preserves head x1 mid bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items
Mx After Order Gx Rx (bind_same _ _ _) Mark).
Qed.
End Qz2105.

Module Qz2106.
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
Import Qz1ef2 Qz1cc4 Qz1f40 Qz20fd Qz1a55 Qz20fc Qz2105 Qz1a6b Qz1f39 Qz1d6e Qz1f20 Qz1f1f Qz1f22 Qz1cc2 Qz1f2c Qzd62 Qz3 Qz1 Qz436 Qz1a85 Qzd57 Qzea5 Qz17 Qzdfe Qz1aa8 Qz1aaa Qz2ff Qz60f Qz13d7 Qz63b Qz7e Qz12f9 Qz50 Qz1a3 Qz5 Qz100d Qz1d Qz9ec Qz6b7 Qz1830.
Import Qz162.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Theorem get_storage_placed input ctxt s0 k lower sys head c t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items addr v ws item kb:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let R:=fun x=>floored_rows x bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items in
mapped start ->reached Qz1d.entry_call start main sys ->reached main sys read_storage_body c ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
w2n sponge_frontier<=w2n pl ->input_nibble_order start pl ->witness_cache_after_workspaces start ws ->
has_word c(strlit "addr")addr ->
FLOOKUP(globals c)sk_key=Some(ValWord(block_key_address bs)) ->storage_key_order bs tx ->
w2n pl+64<=w2n bs ->w2n(block_key_address bs)+64<=w2n log ->w2n log+journal_bytes<=w2n tx ->
w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->
account_block_key c bs addr ->
cache_prefix c ws item kb bs pl rows n bo arr tx log builder msg fence first ->
storage_cache_gap bs pl bo tx log msg fence items item ->
88<=w2n kb ->w2n kb+32<=w2n pl ->w2n pl+64<=w2n ws ->
cache_placed c ws bs ->cache_locations pl bs msg item ->
G c ->R c ->evaluate(read_storage_body,c)=(Some(panSem.Return v),t) ->lower<=clock t ->
cache_placed t ws bs /\exists next,
cache_prefix t ws next kb bs pl rows n bo arr tx log builder msg fence first /\
storage_cache_gap bs pl bo tx log msg fence items next /\cache_locations pl bs msg next /\
forall base:word 64,(forall x,reached read_storage_body c after_storage_mark x ->
exists h,heap_ptr_at x h /\w2n base<=w2n h) ->cache_carry base item next.
Proof.
intros D start main builder G R Map Sys At U P Sponge NibOrder Work Addr Sk Order PL Gap After O BA Low Key Cache Sep K88 Kpl PW Placed Loc Gc Rc Run Time.
pose proof(path_mapped _ _ _ _ Map(reached_trans _ _ _ _ _ _ Sys At))as M.
assert(Before:w2n bs+80<=w2n log)by(pose proof(proj1 Order);lia).
assert(Move:forall x y,state_frame y=state_frame x ->G x /\R x ->G y /\R y).
{ intros x y Eq (Gx & Rx);split.
- exact(beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x y Eq Gx).
- exact(rows_frame_step x y bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After Eq Rx). }
destruct(storage_placed_prefix head c t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items addr v ws item kb
PW ltac:(lia) Placed M Addr Sk Order PL Gap After O BA Low Cache Key Gc Rc Run)as(mid & last & Lmid & EndRun & Close & Pm & A & Km & Cm & Gm & Rm).
pose proof(lreach_reached _ _ _ _ Lmid)as Mid.
destruct(storage_read_split read_storage_body c mid last addr v Mid (proj1(path_mapped _ _ _ _ M Mid)) A EndRun)
as[Frame|(mark & marked & before & done_ & value & AtMark & Entry & K & Write & Next & Ab & AtWitness & Read & Exit)].
- pose proof(eq_trans Close Frame)as E.
split;[exact(cache_placed_eq mid t ws bs E Pm)|].
exists item;exact(conj(cache_frame_eq mid t ws item kb bs pl rows n bo arr tx log builder msg fence first E Cm)(conj Sep(conj Loc (fun _ _ _ A _=>A)))).
- destruct(Move mid mark Entry(conj Gm Rm))as(Gk & Rk).
pose proof(storage_block_preserves head mark marked bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items addr value
(path_mapped _ _ _ _ M AtMark) After (account_block_key_frame_k mid mark bs addr Entry Km) Gk Rk K Write)as(Slab & W).
destruct(Move marked before Next W)as(Gb & Rb).
pose proof(block_storage_cache mark marked bs pl rows n bo arr tx log builder msg fence first ws item kb addr value
(cache_frame_eq mid mark ws item kb bs pl rows n bo arr tx log builder msg fence first Entry Cm)
(account_block_key_frame_k mid mark bs addr Entry Km) (path_mapped _ _ _ _ M AtMark) K Write)as Ck.
pose proof(cache_frame_eq marked before ws item kb bs pl rows n bo arr tx log builder msg fence first Next Ck)as Cb.
assert(Bound:clock(snd(evaluate(read_storage_body,c)))<=clock(snd(evaluate(after_storage_mark,before)))).
{ clear -AtWitness;induction AtWitness;[reflexivity|].
eapply N.le_trans;[exact IHAtWitness|exact(child_exit_clock _ _ _ _ H)]. }
rewrite Run,Read in Bound;change(clock t<=clock done_)in Bound.
assert(End:lower<=clock done_)by lia.
assert(Keep:forall ptr,88<=w2n ptr ->w2n ptr+8<=w2n bs ->memory before ptr=memory mid ptr).
{ intros ptr L H;rewrite (f_equal (@memory 64 _) Next:memory before=memory marked), (Slab ptr L H).
rewrite (f_equal (@memory 64 _) Entry:memory mark=memory mid);reflexivity. }
pose proof(reached_trans _ _ _ _ _ _ At AtWitness)as Visit.
pose proof Work as(_ & _ & _ & nib & Nib & _).
pose proof(initialized_system_nibble_origin input ctxt s0 k sys after_storage_mark before D Sys Visit)as Eq.
pose proof(cache_placed_slab mid before ws bs item kb pl rows n bo arr tx log builder msg fence first Cm Pm
(fun a L H=>Keep a ltac:(lia) H))as Pb.
destruct(storage_cache_placed_post input ctxt s0 k sys head before done_ bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items nib lower v ws item kb D Sys Visit U P Gb Rb PL Before After O BA Low Sponge
(eq_trans Eq Nib) (NibOrder nib Nib) Gap K88 Kpl Work PW Pb Loc Cb Sep Read End)as(Pd & next & Cn & Sn & Locations & Carry).
pose proof(eq_trans Close Exit)as E.
split;[exact(cache_placed_eq done_ t ws bs E Pd)|].
exists next;refine(conj(cache_frame_eq done_ t ws next kb bs pl rows n bo arr tx log builder msg fence first E Cn)(conj Sn(conj Locations _))).
intros base BoundAt X Apart Bounds.
destruct(BoundAt before AtWitness)as(h & Ptr & LowH).
apply(Carry h Ptr X Apart).
intros b len I;specialize(Bounds b len I);lia.
Qed.
End Qz2106.

Module Qz2107.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qz5dc Qz3 Qz2f4 Qz5da Qz5dd Qz78e Qz13d7 Qz31f Qz7e Qz5 Qz162 Qz4b.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.


Definition witness_read_mark(p:prog 64):=match p with
|DecCall _ _ f _ _=>bool_decide(f=strlit "ws_get_storage")
|_=>false end.

Lemma witness_read_excluded:forallb(excluded_entry witness_read_mark writer_family)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.

Theorem sload_witness_floor {F}(s en:state 64 F)hp:
code s=guest_table ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->
reached (function_body guestFn_op_sload) s after_storage_mark en ->
exists top,heap_ptr_at en top /\w2n hp<=w2n top<=w2n heap_limit.
Proof.
intros C H Lim At.
assert(Check:excludes_site mem_init_mark after_memory_init (function_body guestFn_op_sload)=true)by(vm_compute;reflexivity).
refine(runtime_heap_floor (function_body guestFn_op_sload) s (w2n hp) C _ witness_read_mark witness_read_excluded
ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) (ex_intro _ hp(conj H(conj(N.le_refl _)Lim))) _ _ At eq_refl).
intros p u args R Here.
pose proof(excluded_reach _ _ (proj1 permanent_sponge_checks) _ _ _ _ C Check R)as Absent.
destruct p;cbn[calls_here]in Here;try contradiction;destruct Here as[-> _];discriminate Absent.
Qed.
End Qz2107.

Module Qz2108.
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
Import Qz1ef2 Qz1cc4 Qz1a55 Qz1a6b Qz1f1d Qz1f1e Qz1d6e Qz1f1f Qz1f32 Qz109f Qzd62 Qzdb Qz3 Qz436 Qz1a85 Qze5 Qzd57 Qzf1e Qz17 Qzdfe Qz1aa8 Qz1aaa Qz2ff Qz60f Qz31f Qz7e Qz12f9 Qz1a3 Qz5 Qz100d Qz1d Qz9ec Qz6b7 Qz1830 Qz4b.
Import Qz20fd Qz2106 Qz1f40 Qz1f39.
Import Qz20fc Qz162 Qz2107.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.


Theorem sload_placed_read input ctxt s0 k lower sys head h x t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b ws cache cm target site args p ls rt v:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let R:=fun s=>floored_rows s bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items in
mapped start ->reached Qz1d.entry_call start main sys ->reached main sys (function_body guestFn_op_sload) h ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
w2n sponge_frontier<=w2n pl ->input_nibble_order start pl ->witness_cache_after_workspaces start ws ->
linked_driver_memory h bs pl rows n bo arr tx log builder msg fence first ev a b ->
FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->frame_record ev ->
FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->FLOOKUP(globals head)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n pl ->
storage_key_order bs tx ->w2n pl+64<=w2n bs ->w2n(block_key_address bs)+64<=w2n log ->
w2n log+journal_bytes<=w2n tx ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->
(forall q u,lreach(function_body guestFn_op_sload)h q u ->FLOOKUP(globals u)sk_key=Some(ValWord(block_key_address bs))) ->
w2n cm+40<=scratchStart ->(w2n cm+40<=w2n kb \/w2n kb+32<=w2n cm+32) ->
gas_cell h ev 112=Word cm ->gas_cell h cm 32=Word target ->account_block_key h bs target ->
cache_prefix h ws cache kb bs pl rows n bo arr tx log builder msg fence first ->
storage_cache_gap bs pl bo tx log msg fence items cache ->
w2n pl+64<=w2n ws ->cache_placed h ws bs ->cache_locations pl bs msg cache ->
G h ->R h ->
lreach (function_body guestFn_op_sload) h site x ->calls_here site(strlit "get_storage")args ->
Qz7e.entry_call x(strlit "get_storage")args p ls rt ->
evaluate(p,set_locals ls(dec_clock x))=(Some(panSem.Return v),t) ->lower<=clock t ->
cache_placed t ws bs /\exists next,
cache_prefix t ws next kb bs pl rows n bo arr tx log builder msg fence first /\
storage_cache_gap bs pl bo tx log msg fence items next /\cache_locations pl bs msg next /\
(forall base,heap_ptr_at h base ->cache_carry base cache next).
Proof.
intros D start main builder G R Map Sys Hit U P Sponge Nib Work Links Ev Fr Kb KeyHead K88 Kpl Order PL Gap After O BA Low All
Top Away Ptr Cell Key Cache Sep PW Placed Loc Gh Rh At Here En Run Time.
pose proof(path_mapped _ _ _ _ Map(reached_trans _ _ _ _ _ _ Sys Hit))as M.
destruct(sload_prelude head h x bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b site args ws cache M Links Ev Fr Kb KeyHead K88 Kpl (All _ _ (lr0 _ _))
Order PL Gap After O BA Low All Gh Rh Cache At Here)as(Gx & Rx & Cx & Keys & Shape & Slab).
subst site.
pose proof(proj1 Links)as(hp & _ & _ & _ & _ & _ & Lim & BT & TF & FM & MF & FH & _).
assert(Fit:w2n kb+32<=scratchStart)by(change(w2n heap_limit)with scratchStart in Lim;lia).
pose proof(sload_target h x ev cm target kb M Fr Ev Kb Fit Top Away Ptr Cell At)as T.
destruct(sload_address_entry x target args p ls rt (lreach_code _ _ _ _ (proj1 M)At) T Here En)as(-> & Addr).
set(c:=set_locals ls(dec_clock x))in *.
pose proof(enter_observed_call _ _ _ _ _ _ _ _ _ (lreach_reached _ _ _ _ At) Here En)as Body.
assert(Before:w2n bs+80<=w2n log)by(destruct Order;lia).
pose proof(cache_placed_slab h c ws bs cache kb pl rows n bo arr tx log builder msg fence first Cache Placed
(fun a L H=>Slab a ltac:(lia) H))as Pc.
destruct(get_storage_placed input ctxt s0 k lower sys head c t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items target v ws cache kb D Map Sys (reached_trans _ _ _ _ _ _ Hit Body)
U P Sponge Nib Work Addr (All _ _ At) Order PL Gap After O BA Low
(account_block_key_frame_k x c bs target eq_refl (Keys target Key))
(cache_frame_eq x c ws cache kb bs pl rows n bo arr tx log builder msg fence first eq_refl Cx) Sep K88 ltac:(lia) PW Pc Loc
(beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x c eq_refl Gx)
(rows_frame_step x c bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After eq_refl Rx)
Run Time)as(PlacedOut & nextOut & CacheOut & GapOut & LocOut & Carry).
split;[exact PlacedOut|exists nextOut;split;[exact CacheOut|split;[exact GapOut|split;[exact LocOut|]]]].
intros base Hbase;apply(Carry base).
intros u Path.
pose proof(proj1 Cache)as(cursor & Pcursor & _ & Bound & _).
unfold heap_ptr_at in Hbase,Pcursor;rewrite Hbase in Pcursor;injection Pcursor as <-.
destruct(sload_witness_floor h u base (proj1 M) Hbase Bound (reached_trans _ _ _ _ _ _ Body Path))as(top & Pt & Growth & _).
exists top;auto.
Qed.
End Qz2108.

Module Qz2109.
Import Qz1aa2 Qz9e3 Qz891.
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
Import panLang.
Import Qzedd Qzed7 Qz464 Qz1cc4 Qz1efd Qz1d80 Qz1d7f Qz1d7c Qz1d6f Qz1f11 Qz1a55 Qz1f12 Qz1f15 Qz1f33 Qz1d99 Qz1f1d Qz1d6e Qz1f1f Qz1d95 Qz1f34 Qz109f Qzd62 Qzdb Qz3 Qz2a5 Qz1403 Qz436 Qz1a85 Qze5 Qzd57 Qz45b Qzf1e Qz17 Qz946 Qzdfe Qz1bdc Qz944 Qz1aa8 Qz2ff Qz60f Qz945 Qz7e Qz12f9 Qz51 Qz1950 Qz1a3 Qz5 Qz100d Qz1d Qz13e9 Qz9ec Qz6b7 Qz1830 Qz4b.
Import Qz20fd Qz1f40 Qz1f39 Qz1ef1 Qz2108.
Import Qz20fc Qz162 Qz2107.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.


Local Example stack_ws:forallb(preserves_key(strlit "ws")7)effect_helpers=true.
Proof. vm_compute;reflexivity. Qed.

Theorem sload_placed_exit input ctxt s0 k lower sys head h t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b ws cache cm target rec r:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let R:=fun s=>floored_rows s bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items in
mapped start ->reached Qz1d.entry_call start main sys ->reached main sys (function_body guestFn_op_sload) h ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
w2n sponge_frontier<=w2n pl ->input_nibble_order start pl ->witness_cache_after_workspaces start ws ->
linked_driver_memory h bs pl rows n bo arr tx log builder msg fence first ev a b ->
FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->frame_record ev ->
FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->FLOOKUP(globals head)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n pl ->
storage_key_order bs tx ->w2n pl+64<=w2n bs ->w2n(block_key_address bs)+64<=w2n log ->
w2n log+journal_bytes<=w2n tx ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->
(forall q u,reached(function_body guestFn_op_sload)h q u ->FLOOKUP(globals u)sk_key=Some(ValWord(block_key_address bs))) ->
w2n cm+40<=scratchStart ->(w2n cm+40<=w2n kb \/w2n kb+32<=w2n cm+32) ->
gas_cell h ev 112=Word cm ->gas_cell h cm 32=Word target ->account_block_key h bs target ->
cache_prefix h ws cache kb bs pl rows n bo arr tx log builder msg fence first ->
storage_cache_gap bs pl bo tx log msg fence items cache ->FLOOKUP(globals head)nibble_key=FLOOKUP(globals(startup_mpt_state start))nibble_key ->
w2n pl+64<=w2n ws ->cache_placed h ws bs ->cache_locations pl bs msg cache ->
G h ->R h ->
w2n rec+104<=w2n ev ->aligned_stack h ev rec ->
read_site_frames h rec bs pl rows n bo arr tx log builder msg fence first ev ->
evaluate(function_body guestFn_op_sload,h)=(r,t) ->finish_or_error r ->lower<=clock t ->
cache_placed t ws bs /\exists next,
cache_prefix t ws next kb bs pl rows n bo arr tx log builder msg fence first /\
storage_cache_gap bs pl bo tx log msg fence items next /\cache_locations pl bs msg next /\
(forall base,heap_ptr_at h base ->cache_carry base cache next).
Proof.
intros D start main builder G R Map Sys Hit U P Sponge Nib Work Links Ev Fr Kb KeyHead K88 Kpl Order PL Gap After O BA Low All
Top Away Ptr Cell Key Cache Sep HeadNib PW Ph Loc Gh Rh Room Live Frames Run Good Time.
pose proof(path_mapped _ _ _ _ Map(reached_trans _ _ _ _ _ _ Sys Hit))as M.
destruct(sload_metered_sites h t bs pl rows n bo arr tx log builder msg fence first ev rec kb a b r
M Links Ev Fr Room Kb K88 ltac:(lia) All Order Frames Live Run Good)as(Bank & Meter & Sites).
assert(Before:w2n bs+80<=w2n log)by(destruct Order;lia).
set(C:=fun (y:state 64 HostMemory) row=>cache_prefix y ws row kb bs pl rows n bo arr tx log builder msg fence first).
set(LiveCache:=fun y=>cache_placed y ws bs /\exists row,C y row /\
storage_cache_gap bs pl bo tx log msg fence items row /\cache_locations pl bs msg row /\
(forall base,heap_ptr_at h base ->cache_carry base cache row)).
set(Q:=fun y=>LiveCache y /\G y /\R y).
assert(Limit:w2n bs+80<=scratchStart).
{ pose proof(proj1 Links)as(hp & _ & _ & _ & _ & _ & Lim & BT & TF & FM & MF & FH & _).
change(w2n heap_limit)with scratchStart in Lim;lia. }
assert(Move:forall x y,mapped x ->memory_globals y=memory_globals x ->memaddrs y=memaddrs x ->be y=be x ->Q x ->Q y).
{ intros x y Mx Eq Dom Byte ((Px & row & Cx & Sx) & Gx & Rx).
split.
{ split.
- apply(cache_placed_slab x y ws bs row kb pl rows n bo arr tx log builder msg fence first Cx Px).
intros;now rewrite(f_equal fst Eq:memory y=memory x).
- exists row;split;[|exact Sx].
apply(cache_prefix_data ws row kb bs pl rows n bo arr tx log builder msg fence first x y);try assumption.
+ intros;now rewrite(f_equal snd Eq:globals y=globals x).
+ now rewrite(f_equal snd Eq:globals y=globals x).
+ intros;now rewrite(f_equal fst Eq:memory y=memory x). }
assert(Op:operand_heap x y).
{ refine(conj(f_equal snd Eq)(conj Dom(conj Byte _)));intros;now rewrite(f_equal fst Eq:memory y=memory x). }
exact(conj(catalog_operand head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x y Mx Op Gx)
(operand_rows x y bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After Op Rx)). }
assert(Post:Q t).
2:{ exact(proj1 Post). }
refine(checked_mapped_lexical_exit (function_body guestFn_op_sload) h Q Move sload_allowed _ M sload_checked r t
(conj (conj Ph(ex_intro _ cache(conj Cache(conj Sep(conj Loc(fun _ _ _ A _=>A)))))) (conj Gh Rh)) Run _).
2:{ destruct r;exact Good || contradiction. }
intros site f args Ch Here x body ls rt o z Visit (LiveX & Gx & Rx) En Body Flow.
pose proof(lreach_reached _ _ _ _ Visit)as At.
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof(proj1(proj1(Sites site x Visit)))as Current.
destruct(evaluate_invariants _ _ _ _ Body)as(Dom & _ & Byte & _).
unfold sload_allowed in Ch;apply orb_true_iff in Ch as[Ch|Ch];[apply orb_true_iff in Ch as[Ch|Ch];[apply orb_true_iff in Ch as[Ch|Ch]|]|].
- assert(Types:neutral_stack_call f=true \/f=strlit "charge_gas").
{ unfold metered_call in Ch;apply orb_true_iff in Ch as[H|H];[now left|right;now apply bool_decide_spec in H]. }
assert(Stack:stack_effect f=true).
{ destruct Types as[T| ->];[|reflexivity].
apply existsb_exists in T as(q & I & E);apply bool_decide_spec in E;subst q.
destruct I as[<-|[<-|[<-|[]]]];reflexivity. }
destruct(stack_call_catalog_observation _ h x ev rec M Fr site f args Stack Here x body ls rt o z At
(conj Current(conj(fun _ _=>eq_refl)(fun _ _=>eq_refl))) En Body Flow)as(_ & Keys & LowW).
split.
{ destruct LiveX as(Px & row & Cx & Sx).
split.
- apply(cache_placed_slab x z ws bs row kb pl rows n bo arr tx log builder msg fence first Cx Px).
intros;apply LowW;lia.
- exists row;split;[|exact Sx].
refine(cache_prefix_data ws row kb bs pl rows n bo arr tx log builder msg fence first x z _ _ Dom Byte LowW Cx).
+ intros k' I;apply Keys;apply in_or_app;right;apply in_or_app;now left.
+ destruct En as(vs & _ & Lookup & _);rewrite(proj1 Mx)in Lookup.
exact(preserves_key_sound _ 7 f ((proj1(forallb_forall _ _))stack_ws f(effect_member f Stack)) vs body ls rt Lookup (set_locals ls(dec_clock x)) z o (proj1 Mx) Body). }
split.
{ refine(beacon_heap_transfer head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x z Mx Dom Byte _ _ LowW Gx).
- intros name In;apply Keys;apply in_or_app;now right.
- destruct En as(vs & _ & Lookup & _);rewrite(proj1 Mx)in Lookup.
exact(preserves_key_sound _ 7 f ((proj1(forallb_forall _ _))stack_storage_key f(effect_member f Stack)) vs body ls rt Lookup (set_locals ls(dec_clock x)) z o (proj1 Mx) Body). }
pose proof Rx as(_ & (_ & _ & _ & _ & _ & (top & _ & _ & _ & Hp & A & Lim & _) & _) & _).
refine(rows_heap_step x z top top bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Rx _ _ Before After).
+ constructor;[exact Hp|unfold heap_ptr_at;rewrite Keys by(cbn;tauto);exact Hp|exact A|exact(conj(N.le_refl _)Lim)|
apply Keys;cbn;tauto|apply Keys;cbn;tauto|exact Dom|exact Byte|].
intros addr End;apply LowW;exact(N.le_trans _ _ _ End Lim).
+ intros key In;destruct En as(vs & _ & Lookup & _).
rewrite(proj1 Mx)in Lookup.
pose proof((proj1(forallb_forall _ _))stack_helpers_keep_rollback_counters key In)as Check.
exact(preserves_key_sound key 7 f ((proj1(forallb_forall _ _))Check f(effect_member f Stack)) vs body ls rt Lookup (set_locals ls(dec_clock x)) z o (proj1 Mx) Body).
- destruct En as(vs & _ & Lk & _);rewrite(proj1 Mx)in Lk.
exact(Move x z Mx (arithmetic_reader_sound 8 f Ch vs body ls rt Lk(set_locals ls(dec_clock x)) z o (proj1 Mx) Body) Dom Byte (conj LiveX(conj Gx Rx))).
- apply bool_decide_spec in Ch;subst f.
pose proof(proj1 Links)as(hp & _ & _ & _ & _ & _ & Lim & BT & TF & FM & MF & FH & _).
assert(Fit:w2n kb+32<=scratchStart)by(change(w2n heap_limit)with scratchStart in Lim;lia).
destruct(storage_key_around guestFn_op_sload h x z site args body ls rt o kb
(or_introl eq_refl)(proj1 M)Kb Fit Visit Here En Body Flow)as(Gl & Words).
destruct(sload_buffer_step head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x z
prior kbuf address lo items kb Mx Gx Rx KeyHead K88 Kpl Order PL Gap After O BA Low Gl Dom Byte
(or_intror(or_introl Words)))as(Gz & Rz & _ & Cp).
split;[|exact(conj Gz Rz)].
destruct LiveX as(Px & row & Cx & Sx).
split;[|exists row;exact(conj(Cp ws row Cx)Sx)].
apply(cache_placed_slab x z ws bs row kb pl rows n bo arr tx log builder msg fence first Cx Px).
intros;apply Words;right;lia.
- apply bool_decide_spec in Ch.
assert(Quiet:evm_quiet_fn f=true)by(destruct Ch as[->|[->| ->]];vm_compute;reflexivity).
destruct(quiet_call_finishes_as_return _ _ _ _ _ _ _ _ (proj1 Mx) Quiet En Body Flow)as(v & ->).
destruct(classic(f=strlit "get_storage"))as[->|Other].
+ pose proof(enter_observed_call _ _ _ _ _ _ _ _ _ At Here En)as Enter.
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ Enter Run Body)as Bound.
split.
exact(sload_placed_read input ctxt s0 k lower sys head h x z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b ws cache cm target site args body ls rt v D Map Sys Hit U P Sponge Nib Work Links
Ev Fr Kb KeyHead K88 Kpl Order PL Gap After O BA Low (fun q u L=>All q u(lreach_reached _ _ _ _ L))
Top Away Ptr Cell Key Cache Sep PW Ph Loc Gh Rh Visit Here En Body ltac:(lia)).
pose proof(proj1 Links)as(hp & _ & _ & _ & _ & _ & Lim & BT & TF & FM & MF & FH & _).
exact(beacon_sload_get input ctxt s0 k lower sys head h x z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b ws cache cm target site args body ls rt v D Map Sys Hit U P Sponge Nib Work Links
Ev Fr Kb K88 Kpl Order PL Gap After O BA Low (fun q u L=>All q u(lreach_reached _ _ _ _ L))
Top Away Ptr Cell Key Cache Sep HeadNib KeyHead (cache_input_gap pl bs msg cache ltac:(lia) ltac:(lia) Loc) Gh Rh Visit Here En Body ltac:(lia)).
+ assert(Allowed:before_storage_calls f=true)by(destruct Ch as[->|[->|Bad]];[reflexivity|reflexivity|contradiction]).
destruct(sload_prelude_call head h x z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b site f args body ls rt v M Links Ev Fr Kb KeyHead K88 Kpl (All _ _ (reached_root _ _))
Order PL Gap After O BA Low Visit Here Allowed En Body (proj1 Current) (All _ _ At) Gx Rx)as(_ & Gz & Rz & W & _ & Cp).
split;[|exact(conj Gz Rz)].
destruct LiveX as(Px & row & Cx & Sx).
split;[|exists row;exact(conj(Cp ws row Cx)Sx)].
apply(cache_placed_slab x z ws bs row kb pl rows n bo arr tx log builder msg fence first Cx Px).
intros;apply W;lia || assumption.
Qed.
End Qz2109.

Module Qz210a.
Import Qzea5 Qz1aa2.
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

Import extra.
Import Qz1eed Qz1ef2 Qz1cc4 Qz1d7c Qz1a55 Qz1a48 Qz1a6b Qz1ef3 Qz1eea Qz1f35 Qz1f1d Qz1d6e Qz1f1f Qz1ee9 Qz1da0 Qz1da1 Qz1d9f Qzd62 Qzdb Qz3 Qz2f5 Qz160b Qz13d6 Qz16f9 Qz1700 Qz16fe Qz436 Qz1a85 Qz1bf Qze5 Qz1ba9 Qzd57 Qz160d Qzf1e Qz17 Qz1aa8 Qz1aaa Qz2ff Qz60f Qzef9 Qz19d Qz996 Qz7e Qz9ff Qz12f9 Qz51 Qz1a3 Qz160c Qz5 Qz100d Qz1d Qz9ec Qz6b7 Qz1830.
Import Qz2109 Qz20fd Qz1f40 Qz1f39 Qz1ef1 Qz1cb6 Qze5f.
Import Qz20fc Qz162 Qz2107.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate guest_table guestAst.

Theorem sload_placed_dispatch input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
address lo ev rec a b ws kb cache items cm target:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
mapped start ->base_addr start=n2w sourceBase ->
reached Qz1d.entry_call start main sys ->reached main sys frame_dispatch_call s ->(exists p,reached main sys p head) ->
lower<=clock(snd(evaluate(main,sys))) ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
w2n sponge_frontier<=w2n pl ->input_nibble_order start pl ->installed_key_before start pl ->
w2n pl+64<=w2n bs ->w2n(block_key_address bs)+64<=w2n log ->w2n log+journal_bytes<=w2n tx ->
w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->
frame_record ev ->w2n rec+104<=w2n ev ->aligned_stack s ev rec ->
linked_driver_memory s bs pl rows n bo arr tx log builder msg fence first ev a b ->
FLOOKUP(globals s)evm_key_name=Some(ValWord kb) ->
w2n cm+40<=scratchStart ->(w2n cm+40<=w2n kb \/w2n kb+32<=w2n cm+32) ->
gas_cell s ev 112=Word cm ->gas_cell s cm 32=Word target ->account_block_key s bs target ->
witness_cache_after_workspaces start ws ->w2n pl+64<=w2n ws ->cache_placed s ws bs ->cache_locations pl bs msg cache ->
cache_prefix s ws cache kb bs pl rows n bo arr tx log builder msg fence first ->
storage_cache_gap bs pl bo tx log msg fence items cache ->
floored_rows s bs pl rows n bo arr tx first log (n2w 0) address builder msg fence first lo items ->G s ->
eval s frame_opcode_fetch=Some(ValWord(n2w 84)) ->evaluate(frame_dispatch_call,s)=(None,t) ->
floored_rows t bs pl rows n bo arr tx first log (n2w 0) address builder msg fence first lo items /\
cache_placed t ws bs /\exists next,cache_prefix t ws next kb bs pl rows n bo arr tx log builder msg fence first /\
storage_cache_gap bs pl bo tx log msg fence items next /\cache_locations pl bs msg next /\
(forall base,heap_ptr_at s base ->cache_carry base cache next).
Proof.
intros D start main builder G M Base Sys Path (phead & AtHead) Time U P Sponge Nib Early PL KeyGap After O BA LowFloor Fr Gap Live R Key0 Room Away Ptr Cell Account Work PW Placed Loc Prefix Sep Rows Gs Fetch Run.
pose proof(reached_trans _ _ _ _ _ _ Sys Path)as Site.
pose proof(proj1 R)as(hp & _ & _ & _ & _ & _ & Top & BT & TF & FM & MF & FH & Bs & Ts & _).
pose proof(initialized_dispatch_key_order input ctxt s0 k s bs tx D Site Bs Ts BT ltac:(lia))as Order.
destruct(sys_key_address input ctxt s0 k sys D Sys)as(bs0 & Bs0 & All).
destruct(All _ _ Path)as(Bs' & _);rewrite Bs in Bs';injection Bs' as <-.
assert(Fresh:reached Qz1d.entry_call start Qz996.fresh_tx_call sys).
{ eapply reached_child;[exact Sys|unfold main;rewrite sys_shape;constructor]. }
destruct(initialized_storage_key_buffer start sys Qz996.fresh_tx_call M Base ltac:(vm_compute;reflexivity)Fresh)
as(kb0 & Low & _ & Init & Ksys & _).
destruct evm_startup_checks as(_ & _ & Stable & _).
destruct fresh_checks as(_ & _ & Keep).
assert(Key:FLOOKUP(globals s)evm_key_name=Some(ValWord kb0)).
{ rewrite(proj2(reached_keeps_key _ _ Stable _ _ _ _ (path_code _ _ (proj1 M) _ _ Sys) Keep Path));exact Ksys. }
pose proof(path_mapped _ _ _ _ M Site)as Ms.
rewrite Key0 in Key;injection Key as <-.
assert(KeyHead:FLOOKUP(globals head)evm_key_name=Some(ValWord kb)).
{ rewrite(proj2(reached_keeps_key _ _ Stable _ _ _ _ (path_code _ _ (proj1 M) _ _ Sys) Keep AtHead));exact Ksys. }
pose proof(initialized_system_nibble_origin input ctxt s0 k sys phead head D Sys AtHead)as HeadNib.
pose proof(Early kb Init)as Kpl.
assert(K88:88<=w2n kb)by(change sourceBase with 2701131776 in Low;lia).
pose proof(cache_input_gap pl bs msg cache ltac:(lia) ltac:(lia) Loc)as InputGap.
assert(Before:w2n bs+80<=w2n log)by(destruct Order;lia).
(* Delay the frame application until the complete dispatch supplies ws. *)
set(Post:=cache_placed t ws bs /\exists next,cache_prefix t ws next kb bs pl rows n bo arr tx log builder msg fence first /\
storage_cache_gap bs pl bo tx log msg fence items next /\cache_locations pl bs msg next /\
(forall base,heap_ptr_at s base ->cache_carry base cache next)).
set(Q:=fun x:state 64 HostMemory.HostMemory=>memaddrs t=memaddrs x ->be t=be x ->
(forall name,List.In name table_global_keys ->FLOOKUP(globals t)name=FLOOKUP(globals x)name) ->
(forall a,w2n a+8<=scratchStart ->memory t a=memory x a) ->Post).
assert(KeepQ:forall x y,dispatch_return_frame x y ->(forall a,w2n a+8<=scratchStart ->memory y a=memory x a) ->Q x ->Q y).
{ intros x y Frame W H Dm Byte Keys Words.
apply H;[rewrite Dm|rewrite Byte|intros name I;rewrite Keys by exact I|intros q L;rewrite Words by exact L;exact(W q L)];
destruct Frame as[Eq|(_ & D' & B' & K' & _)];try assumption.
- exact(f_equal (@memaddrs 64 _) Eq).
- exact(f_equal (@be 64 _) Eq).
- now rewrite (f_equal (@globals 64 _) Eq:globals y=globals x).
- apply K';apply in_or_app;now left. }
assert(Result:floored_rows t bs pl rows n bo arr tx first log (n2w 0) address builder msg fence first lo items /\Q t /\startup_stack t ev rec).
2:{ destruct Result as(Rt & Qt & St);exact(conj Rt(Qt eq_refl eq_refl (fun _ _=>eq_refl)(fun _ _=>eq_refl))). }
refine(placed_rows_dispatch Q KeepQ main sys s t ev rec 84 bs pl rows n bo arr tx first log (n2w 0) address builder msg fence first lo items
ltac:(cbn;auto 9) Path Fetch Ms Fr Gap (executing_stack_floor s ev rec(proj1 Live)) Before After _ Run).
intros h y r Body Eq Eval Good.
change(reached main sys (function_body guestFn_op_sload)h)in Body.
change(evaluate(function_body guestFn_op_sload,h)=(r,y))in Eval.
pose proof(f_equal (@memory_globals _) Eq:memory_globals h=memory_globals s)as Data.
pose proof(linked_driver_same_data s h bs pl rows n bo arr tx log builder msg fence first ev a b Data
(f_equal (@memaddrs 64 _) Eq)(f_equal (@be 64 _) Eq) R)as Ready.
pose proof(aligned_stack_data s h ev rec Data Live)as Stack.
pose proof(beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop s h Eq Gs)as Gh.
pose proof(rows_frame_step s h bs pl rows n bo arr tx first log (n2w 0) address builder msg fence first lo items Before After Eq Rows)as Rh.
pose proof(cache_frame_eq s h ws cache kb bs pl rows n bo arr tx log builder msg fence first Eq Prefix)as Ch.
assert(Kh:FLOOKUP(globals h)evm_key_name=Some(ValWord kb))by(rewrite(f_equal (@globals 64 _) Eq:globals h=globals s);exact Key0).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys Body))as Mh.
assert(Sk:forall p u,reached(function_body guestFn_op_sload)h p u ->FLOOKUP(globals u)sk_key=Some(ValWord(block_key_address bs))).
{ intros p u At;exact(proj2(All p u(reached_trans _ _ _ _ _ _ Body At))). }
assert(Entry:sload_get_entry start h bs pl rows n bo arr tx log builder msg fence first).
{ intros site x args ls rt Visit Here En.
destruct(sload_prelude head h x bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
first (n2w 0) address lo items ev kb a b site args ws cache Mh Ready (proj1(proj1(proj1 Stack))) Fr Kh KeyHead K88 Kpl
(Sk _ _ (reached_root _ _)) Order PL KeyGap After O BA LowFloor (fun q u L=>Sk q u(lreach_reached _ _ _ _ L))
Gh Rh Ch Visit Here)as(_ & _ & Cx & _).
split;[exact(Sk _ _ (lreach_reached _ _ _ _ Visit))|exists ws,cache;split;[exact Work|]].
split;[exact(proj1(proj2 Cx))|].
exact(cache_prefix_reads _ ws cache kb bs pl rows n bo arr tx log builder msg fence first
(cache_frame_eq x (set_locals ls(dec_clock x)) ws cache kb bs pl rows n bo arr tx log builder msg fence first eq_refl Cx)). }
pose proof(cache_at_sload_from_get input ctxt s0 k sys h lower bs pl rows n bo arr tx log builder msg fence first D M Sys Body Time U P Order Entry)as Cache.
pose proof(sload_writers_from_cache start _ rec lower M Base
(reached_trans _ _ _ _ _ _ Sys Body) U P Cache)as Writers.
pose proof(world_sites_from_writers start _ rec lower M Base (reached_trans _ _ _ _ _ _ Sys Body)
(N.le_trans _ _ _ Time (reached_return_time _ _ _ _ Body))U P
(fun x z v sp At Ptr Bound End T=>world_read_writers input ctxt s0 k x (w2n rec) D
(reached_trans _ _ _ _ _ _ (reached_trans _ _ _ _ _ _ Sys Body)At)
(executing_stack_floor s ev rec(proj1 Live))(world_state_reads_from_trie input ctxt s0 k sys x z sp lower v bs (w2n rec)
D M Base Sys (reached_trans _ _ _ _ _ _ Body At) U P Bs0 ltac:(lia) Ptr T End
(executing_stack_floor s ev rec(proj1 Live)) Bound (Writers x z v sp At Ptr Bound End T))))as Sites.
pose proof(initialized_read_frames input ctxt s0 k sys _ rec bs pl rows n bo arr tx log builder msg fence first ev
D M Sys Body Bs0 ltac:(lia) Sites)as Frames.
pose proof(N.le_trans _ _ _ Time(reached_return_time _ _ _ _ Body))as End;rewrite Eval in End.
unfold gas_cell in Ptr,Cell;rewrite <-(f_equal (@memory 64 _) Eq:memory h=memory s) in Ptr,Cell.
destruct(beacon_sload_joint input ctxt s0 k lower sys head h y bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
first (n2w 0) address lo items ev kb a b ws cache cm target rec r D M Sys Body U P Sponge Nib Work Ready
(proj1(proj1(proj1 Stack))) Fr Kh KeyHead K88 Kpl Order PL KeyGap After O BA LowFloor Sk Room Away Ptr Cell
(account_block_key_frame_k s h bs target Eq Account) Ch Sep HeadNib InputGap Gh Rh Gap Stack Frames Eval Good End)
as(Gy & Ry & Bank & _).
split;[exact Ry|split;[|exact(proj1(proj1 Bank))]].
destruct(sload_placed_exit input ctxt s0 k lower sys head h y bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
first (n2w 0) address lo items ev kb a b ws cache cm target rec r D M Sys Body U P Sponge Nib Work Ready
(proj1(proj1(proj1 Stack))) Fr Kh KeyHead K88 Kpl Order PL KeyGap After O BA LowFloor Sk Room Away Ptr Cell
(account_block_key_frame_k s h bs target Eq Account) Ch Sep HeadNib PW (cache_placed_eq s h ws bs Eq Placed) Loc Gh Rh Gap Stack Frames Eval Good End)
as(Py & next & Cy & Sn & Locations & Carry).
intros Dm Byte Keys Words.
assert(Ws:FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals y)(strlit "ws")).
{ rewrite(run_keeps_key _ _ (proj1 ws_pointer_after_init) (frame_dispatch_call,s)(proj1 Ms) eq_refl _ _ Run).
pose proof(proj1 Prefix)as(_ & _ & _ & _ & _ & Ws & _).
pose proof(proj1 Cy)as(_ & _ & _ & _ & _ & Wy & _).
exact(eq_trans Ws(eq_sym Wy)). }
split.
- apply(cache_placed_slab y t ws bs next kb pl rows n bo arr tx log builder msg fence first Cy Py).
intros;apply Words;assert(Lim:w2n hp<=scratchStart)by exact Top;lia.
- exists next;split.
2:{ split;[exact Sn|split;[exact Locations|]].
intros base Hbase;apply(Carry base).
unfold heap_ptr_at;rewrite(f_equal (@globals 64 _) Eq:globals h=globals s);exact Hbase. }
exact(cache_prefix_data ws next kb bs pl rows n bo arr tx log builder msg fence first y t Keys Ws Dm Byte Words Cy).
Qed.
End Qz210a.

Module Qz210b.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.

Import Qzd6b Qz6b5 Qzdb Qz183 Qz1aa8 Qz1aa4 Qzd63 Qz115a Qzefa Qzf11 Qz116a Qzd6c Qz67b Qz9fd Qz6b0 Qz162 Qz1175 Qzd66 Qze1d.
Open Scope N_scope.

Local Lemma block_read_table_after_record {F}(s:state 64 F)
bs pl rows n bo arr tx log builder msg fence first hp row:
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->
heap_ptr_at s hp ->leaf_table_slot s bs 72(table_address row) ->truncate_row s hp row ->
w2n bs+80<=w2n(table_address row).
Proof.
intros(h & old & fresh & warm & Ptr & _ & _ & _ & _ & _ & _ & _ & _ & _ & Block & _ & _ & Group & _ & Bounds)
Heap Slot Linked.
unfold heap_ptr_at in Ptr,Heap;rewrite Heap in Ptr;injection Ptr as <-.
assert(Member:List.In account_index_table(block_rows++[account_index_table]))
by(apply in_or_app;right;left;reflexivity).
destruct(row_binding_member s bs _ old account_index_table Block Member)
as(pre & chosen & post & Old & ((_ & Cell) & _)).
assert(InRow:List.In chosen((old++fresh)++warm))
by(apply in_or_app;left;apply in_or_app;left;rewrite Old;apply in_elt).
destruct(proj1 Group chosen InRow)as(Ready & Apart).
assert(Same:chosen=row).
{ apply(reusable_address_unique s hp hp chosen row Ready(proj1 Linked));change(gas_cell s bs 72=Word(table_address chosen))in Cell;
pose proof(proj2 Slot)as Field;congruence. }
subst chosen.
assert(Gap:message_table_regions bs pl rows n bo arr tx log builder fence first (n2w 88) (w2n bs+80-88)).
{ left;left;unfold withdrawal_block_regions;right;right;right;right;right;auto. }
assert(Head:instance_segments row(table_address row)88)by(left;split;reflexivity).
pose proof(Apart _ _ _ _ Gap Head)as BoundsHead.
pose proof(proj1(Bounds bs 80 ltac:(left;left;left;split;reflexivity)))as Low.
pose proof(proj1 Ready)as Source.
unfold segment_apart in BoundsHead;change(w2n(n2w 88:word 64))with 88 in BoundsHead;unfold sourceBase in Source;lia.
Qed.

Theorem low_storage_keys {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first addr:
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->
transaction_fields_after_record s tx ->read_indexes s bs tx ->w2n addr+20<=w2n bs ->
account_key_phase true s tx addr /\account_block_key s bs addr.
Proof.
intros R Floor ((hp & r & H & Slot & Row & Size) & (top & q & P & Cell & Tr & Width)) Early.
pose proof R as(_ & _ & _ & _ & _ & _ & _ & Order & _).
split;right.
- exists hp,r;refine(conj H(conj Slot(conj Row(conj Size _)))).
pose proof(Floor (Build_record_table 8 20 24 32)(table_address r)(or_introl eq_refl)(proj2 Slot))as Sep.
unfold heap_read_key,first_read_key,relative_table_key;left;rewrite Size;lia.
- exists top,q;refine(conj P(conj Cell(conj Tr(conj Width _)))).
pose proof(block_read_table_after_record s bs pl rows n bo arr tx log builder msg fence first top q R P Cell Tr).
unfold first_read_key,relative_table_key;left;rewrite Width;lia.
Qed.
End Qz210b.

Module Qz210c.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import Parameters.
Import panLang.
Import Qz72 Qz1d86 Qz1f23 Qz1aa3 Qz3 Qz2f5 Qz2a5 Qz1a9d Qze5 Qz1cb1 Qz356 Qz17 Qz390 Qzef9 Qz13d7 Qz119b Qzd6c Qz5.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import list.
Import ListNotations.

Local Abbreviation mark:=(function_body guestFn_record_pre_state_read).

Local Example mark_keys:
List.forallb(fun k=>call_global_check k(enabled(checked_keys k))mark)frame_keys=true.
Proof. vm_compute;reflexivity. Qed.

Theorem mark_startup_stack {F}(x z:state 64 F)bs pl rows n bo arr tx log builder msg fence first ev rec v:
mapped x ->frame_record ev ->startup_stack x ev rec ->
runtime_message_tables x bs pl rows n bo arr tx log builder msg fence first ->
evaluate(mark,x)=(Some(panSem.Return v),z) ->startup_stack z ev rec.
Proof.
intros M Fr Live R Body.
refine(startup_stack_above x z ev rec scratchStart Fr (proj1 Fr) _ _ Live).
- intros k In;exact(full_globals_sound k _ (@checked_keys_sound F k) _ (proj1(forallb_forall _ _)mark_keys k In)
x z _ (proj1 M) Body).
- exact(block_read_mark_high x z bs pl rows n bo arr tx log builder msg fence first v R M Body).
Qed.

Local Example suffix_keys:
List.forallb(fun k=>bool_decide(k=strlit "scratch_ptr") ||
(List.forallb(Qz2f5.entry_ok k gs_allow)(functions guestAst) &&
Qz2f5.keeps_key k gs_allow after_storage_mark))frame_keys=true.
Proof. vm_compute;reflexivity. Qed.

Local Example suffix_scratch:arena_check storage_calls after_storage_mark=true.
Proof. vm_compute;reflexivity. Qed.

Lemma storage_suffix_keys {F}(x z:state 64 F)sp v:
mapped x ->scratch_value sp(globals x) ->evaluate(after_storage_mark,x)=(Some(panSem.Return v),z) ->
forall k,List.In k frame_keys ->FLOOKUP(globals z)k=FLOOKUP(globals x)k.
Proof.
intros M Sp Run k In.
pose proof(proj1(List.forallb_forall _ _)suffix_keys k In)as G.
apply orb_true_iff in G as[G|G].
- apply bool_decide_spec in G;subst k.
pose proof(fold_property add_arena_routine (@credit_env(scratch_value sp) F) (@extend_credit_env(scratch_value sp)(scratch_unrelated sp) F) storage_helpers storage_seed (storage_seed_env sp))as Env.
change(FLOOKUP(globals x)(strlit "scratch_ptr")=Some(ValWord sp))in Sp;rewrite Sp.
exact(credit_check_sound _ (scratch_unrelated sp) _ Env _ suffix_scratch x z _ M Sp Run Logic.I).
- apply andb_true_iff in G as[A B].
exact(Qz2f5.run_keeps_key k gs_allow A(after_storage_mark,x)(proj1 M) B _ z Run).
Qed.
End Qz210c.

Module Qz210d.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Qz1eea Qz1d8b Qz1ee9 Qz1da0 Qz1d88 Qz1da1 Qz1d9f Qz3 Qz1688 Qz17 Qz2ff Qz60f Qz62f Qz1242 Qz13d7 Qz31f Qz7e Qz9ff Qz12f9 Qz119b Qz1a3 Qz5 Qz100d Qz1d Qz1eeb Qz13d8 Qz1d85 Qz162 Qz8b Qz5f Qz4b Qzc31.
Open Scope N_scope.
Local Opaque guest_table evaluate.

Import asm.
Import Ast.
Import Parameters SourceSemantics.
Import panProps.


Theorem storage_world_above input ctxt s0 k sys s h lower ws item x z v sp floor bs:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
mapped start ->base_addr start=n2w sourceBase ->
reached Qz1d.entry_call start main sys ->reached main sys after_storage_mark s ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
witness_cache_after_workspaces start ws ->heap_ptr_at s h ->w2n h<=w2n heap_limit ->witness_storage_cache s h ws item ->
lower<=clock(snd(evaluate(after_storage_mark,s))) ->
FLOOKUP(globals sys)(strlit "bs")=Some(ValWord bs) ->w2n bs<=w2n heap_limit ->
reached after_storage_mark s world_body x ->scratch_value sp(globals x) ->scratchStart<=floor ->w2n sp<=floor ->
evaluate(world_body,x)=(Some(panSem.Return v),z) ->unchanged_above x z floor.
Proof.
intros D start main M Base Sys Pre U P Work Heap0 Lim WC Time Bs Limit At Ptr High Low Run.
pose proof(reached_trans _ _ _ _ _ _ Sys Pre)as H.
pose proof(reached_trans _ _ _ _ _ _ H At)as RootX.
pose proof(reached_trans _ _ _ _ _ _ Pre At)as Visit.
pose proof(reached_return_time _ _ _ _ At)as T0;rewrite Run in T0;cbn[snd]in T0.
assert(EndX:lower<=clock z)by lia.
refine(world_high x z floor sp v (path_mapped _ _ _ _ M RootX) Ptr Low _ _ Run).
- intros site y args L Here.
pose proof(lreach_reached _ _ _ _ L)as LocalSite.
pose proof(reached_trans _ _ _ _ _ _ (reached_trans _ _ _ _ _ _ H At)LocalSite)as Root.
pose proof(reached_return_time _ _ _ _ LocalSite)as End;rewrite Run in End;cbn[snd]in End.
destruct(evaluate(site,y))as[o u]eqn:E;cbn[snd]in End.
pose proof(evaluate_clock _ _ _ _ E)as Tick.
assert(Check:rlp_site site=true).
{ destruct site;cbn[calls_here]in Here;try contradiction;destruct Here as[-> _];reflexivity. }
refine(paired_source_arena rlp_site start y site lower(proj1 rlp_excluded)(proj2 rlp_excluded)
eq_refl eq_refl _ _ _ M Base U P Check Root ltac:(lia)).
+ vm_compute;reflexivity.
+ destruct tag;reflexivity.
+ intros tag tail;destruct tag;reflexivity.
- assert(Trie:storage_trie_frames x sp lower floor).
{ intros site y args b ls rt zz val L Here En K T Body.
pose proof(reached_trans _ _ _ _ _ _ At(lreach_reached _ _ _ _ L))as Site.
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ H Site))as My.
pose proof(Qz1688.lookup_body _ _ _ _ _ _ _ _ _ (proj1 My) En cache_decl)as ->.
pose proof(reached_child _ _ _ _ _ _ Site(Qz1242.call_child _ _ _ _ _ _ _ Here En))as Call.
set(e:=set_locals ls(dec_clock y))in *.
pose proof(reached_trans _ _ _ _ _ _ H Call)as Path.
destruct(storage_cache_entries input ctxt s0 k sys s e h lower ws item D Sys Pre U P Work Heap0 Lim WC Time Call)as(hp & Heap & Ready).
assert(WS:sourceBase<=w2n ws)by(pose proof(proj1 Work)as Floor;refine(N.le_trans _ _ _ _ Floor);vm_compute;discriminate).
assert(A:guest_arenas e).
{ refine(paired_source_arena cache_entry_mark start e cache_body lower(proj1 trie_entry_excluded)(proj2 trie_entry_excluded)
eq_refl eq_refl _ _ _ M Base U P _ Path _).
- vm_compute;reflexivity.
- destruct tag;reflexivity.
- intros tag tail;destruct tag;reflexivity.
- vm_compute;reflexivity.
- exact(N.le_trans _ _ _ T(evaluate_clock _ _ _ _ Body)). }
destruct A as(h0 & fp & sp0 & Pt & O).
assert(E:heap_ptr_at e h0)by exact(proj1 Pt).
unfold heap_ptr_at in E,Heap;rewrite Heap in E;injection E as <-.
change(FLOOKUP(globals e)(strlit "scratch_ptr")=Some(ValWord sp))in K.
rewrite(proj2(proj2 Pt))in K;injection K as ->.
intros a Big;exact(storage_trie_high e zz hp fp sp ws item val (path_mapped _ _ _ _ M Path)
Pt O WS Ready Body a (N.le_trans _ _ _ Low Big)). }
pose proof(world_read_writers input ctxt s0 k x floor D RootX High
(world_state_reads_from_trie input ctxt s0 k sys x z sp lower v bs floor
D M Base Sys Visit U P Bs Limit Ptr EndX Run High Low Trie))as Writers.
intros q y f inputs body local sh u rv L Call Leaf Entry Body.
destruct Leaf as[Root|[Read|[Hash| ->]]].
+ exact(Writers q y f inputs body local sh u rv L Call (or_introl Root) Entry Body).
+ exact(Writers q y f inputs body local sh u rv L Call (or_intror(or_introl Read)) Entry Body).
+ exact(Writers q y f inputs body local sh u rv L Call (or_intror(or_intror Hash)) Entry Body).
+ intros a A;exact(world_trie_frame input ctxt s0 k sys x u bs inputs body local sh rv D M Sys
Visit Bs Limit q y L Entry Body a (N.le_trans _ _ _ High A)).
Qed.
End Qz210d.

Module Qz210e.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Qz464 Qz210d Qz1d88 Qz1ba1 Qz3 Qz16f6 Qz1688 Qz17 Qz2ff Qz60f Qz945 Qz1242 Qz13d7 Qz7e Qz12f9 Qz51 Qz466 Qz1233 Qz119b Qz1a3 Qz5 Qz100d Qz1d Qz162 Qz8b Qz4b Qzc31.
Open Scope N_scope.
Local Opaque guest_table evaluate.

Import asm.
Import Ast.
Import Parameters SourceSemantics.
Import panProps.


Import HostMemory.
Import ListNotations.
Definition suffix_read_allow f:=arithmetic_reader 8 f || bool_decide(f=strlit "ws_get_storage").
Lemma suffix_read_check:invariant_check neutral_statement suffix_read_allow after_storage_mark=true /\
invariant_check neutral_statement storage_quiet after_storage_mark=true.
Proof. vm_compute;split;reflexivity. Qed.

Theorem storage_suffix_above input ctxt s0 k sys s h lower ws item t ret sp floor bs:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
mapped start ->base_addr start=n2w sourceBase ->
reached Qz1d.entry_call start main sys ->reached main sys after_storage_mark s ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
witness_cache_after_workspaces start ws ->heap_ptr_at s h ->w2n h<=w2n heap_limit ->witness_storage_cache s h ws item ->
FLOOKUP(globals sys)(strlit "bs")=Some(ValWord bs) ->w2n bs<=w2n heap_limit ->
scratch_value sp(globals s) ->scratchStart<=floor ->w2n sp<=floor ->
evaluate(after_storage_mark,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->unchanged_above s t floor.
Proof.
intros D start main M Base Sys Pre U Pair Work Heap Lim WC Bs Limit Ptr Low Bound Run Time.
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys Pre))as Ms.
set(P:=fun x:state 64 HostMemory.HostMemory=>unchanged_above s x floor).
assert(Same:forall x y,memory_globals y=memory_globals x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y).
{ intros x y Eq _ _ H a A;rewrite(f_equal fst Eq:memory y=memory x);exact(H a A). }
refine(checked_lexical_exit after_storage_mark s P Same suffix_read_allow _ Ms (proj1 suffix_read_check)
_ t (fun _ _=>eq_refl) Run Logic.I).
intros site f args Allowed Here x b ls rt r z L H En Body Flow a High.
pose proof(lreach_code _ _ _ _ (proj1 Ms)L)as C.
rewrite <-(H a High).
unfold suffix_read_allow in Allowed;apply orb_true_iff in Allowed as[Reader|Writer].
- now rewrite(proj1(reader_entry x z f args b ls rt r C Reader En Body)).
- apply bool_decide_spec in Writer;subst f.
destruct(quiet_call_finishes_as_return x z (strlit "ws_get_storage") args b ls rt r C ltac:(vm_compute;reflexivity) En Body Flow)as(v & ->).
assert(Fn:FLOOKUP guest_table(strlit "ws_get_storage")=Some([(strlit "addr",One);(strlit "key",One)],(world_body,Comb[One;One;One;One])))by(vm_compute;reflexivity).
pose proof(Qz1688.lookup_body _ _ _ _ _ _ _ _ _ C En Fn)as ->.
pose proof(storage_cursor_at s x after_storage_mark sp site Ms Ptr (proj2 suffix_read_check)L)as K.
exact(storage_world_above input ctxt s0 k sys s h lower ws item (set_locals ls(dec_clock x)) z v sp floor bs
D M Base Sys Pre U Pair Work Heap Lim WC ltac:(rewrite Run;exact Time) Bs Limit
(reached_child _ _ _ _ _ _ (lreach_reached _ _ _ _ L)(Qz1242.call_child _ _ _ _ _ _ _ Here En)) K Low Bound Body a High).
Qed.
End Qz210e.

Module Qz210f.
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
Import Qz1ef2 Qz1cc4 Qz20dd Qz1f23 Qz1f22 Qz210c Qz210e Qz3 Qz1 Qz16f6 Qze5 Qz17 Qz1aa8 Qz1aaa Qz2ff Qz60f Qzef9 Qz13d7 Qz7e Qz9ff Qz12f9 Qz50 Qz51 Qz1a3 Qzd6c Qz5 Qz1d Qz4b.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Local Abbreviation original:=(function_body guestFn_get_storage_original).


Lemma startup_stack_frame_eq {F}(x z:state 64 F)ev rec:
state_frame z=state_frame x ->startup_stack x ev rec ->startup_stack z ev rec.
Proof. intros Eq;exact(startup_stack_data x z ev rec(f_equal (@memory_globals _)Eq)). Qed.

Theorem marked_storage_stack input ctxt s0 k lower sys mark marked before done_ bs pl rows n bo arr tx log builder msg fence first
addr value v ws item kb ev rec:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
mapped start ->base_addr start=n2w sourceBase ->reached Qz1d.entry_call start main sys ->
reached main sys after_storage_mark before ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
witness_cache_after_workspaces start ws ->FLOOKUP(globals sys)(strlit "bs")=Some(ValWord bs) ->w2n bs<=w2n heap_limit ->
frame_record ev ->startup_stack mark ev rec ->mapped mark ->
runtime_message_tables mark bs pl rows n bo arr tx log builder msg fence first ->
cache_prefix mark ws item kb bs pl rows n bo arr tx log builder msg fence first ->
account_block_key mark bs addr ->has_word mark(strlit "addr")addr ->
evaluate(function_body guestFn_record_pre_state_read,mark)=(Some(panSem.Return value),marked) ->
state_frame before=state_frame marked ->
evaluate(after_storage_mark,before)=(Some(panSem.Return v),done_) ->lower<=clock done_ ->
startup_stack done_ ev rec.
Proof.
intros D start main Map Base Sys Visit U P Work Bs Limit Fr Stack Mk Tk Cache Key K Write Next Read End.
pose proof(mark_startup_stack mark marked bs pl rows n bo arr tx log builder msg fence first ev rec value Mk Fr Stack Tk Write)as Live.
pose proof(startup_stack_frame_eq marked before ev rec Next Live)as Sb.
pose proof Sb as(_ & _ & _ & base & sp & cap & fp & top & _ & _ & _ & _ & _ & _ & _ & Ptr & _ & _ & _ & Bound).
pose proof(block_storage_cache mark marked bs pl rows n bo arr tx log builder msg fence first ws item kb addr value
Cache Key Mk K Write)as Ck.
pose proof(cache_frame_eq marked before ws item kb bs pl rows n bo arr tx log builder msg fence first Next Ck)as Cb.
pose proof(proj1 Cb)as(hp & Heap & _ & Lim & _ & WC).
refine(startup_stack_above before done_ ev rec (w2n ev) Fr (N.le_refl _) _ _ Sb).
- exact(storage_suffix_keys before done_ top v (path_mapped _ _ _ _ Map(reached_trans _ _ _ _ _ _ Sys Visit)) Ptr Read).
- exact(storage_suffix_above input ctxt s0 k sys before hp lower ws item done_ v top (w2n ev) bs
D Map Base Sys Visit U P Work Heap Lim WC Bs Limit Ptr (proj1 Fr) Bound Read End).
Qed.

Theorem original_storage_stack input ctxt s0 k lower sys c t bs pl rows n bo arr tx log builder msg fence first
addr v ws item kb ev rec:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
mapped start ->base_addr start=n2w sourceBase ->reached Qz1d.entry_call start main sys ->
reached main sys original c ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
witness_cache_after_workspaces start ws ->FLOOKUP(globals sys)(strlit "bs")=Some(ValWord bs) ->w2n bs<=w2n heap_limit ->
frame_record ev ->startup_stack c ev rec ->
runtime_message_tables c bs pl rows n bo arr tx log builder msg fence first ->
cache_prefix c ws item kb bs pl rows n bo arr tx log builder msg fence first ->
account_block_key c bs addr ->has_word c(strlit "addr")addr ->
evaluate(original,c)=(Some(panSem.Return v),t) ->lower<=clock t ->startup_stack t ev rec.
Proof.
intros D start main Map Base Sys At U P Work Bs Limit Fr Live R Cache Key Addr Run Time.
pose proof(path_mapped _ _ _ _ Map(reached_trans _ _ _ _ _ _ Sys At))as M.
destruct(original_read_split original c c t addr v (reached_root _ _) (proj1 M) Addr Run)
as[Frame|(mark & marked & before & done_ & value & AtMark & Entry & K & Write & Next & Ab & AtWitness & Read & Exit)].
- exact(startup_stack_frame_eq c t ev rec Frame Live).
- apply(startup_stack_frame_eq done_ t ev rec Exit).
pose proof(reached_return_time _ _ _ _ AtWitness)as Bound;rewrite Run,Read in Bound;cbn[snd]in Bound.
refine(marked_storage_stack input ctxt s0 k lower sys mark marked before done_ bs pl rows n bo arr tx log builder msg fence first
addr value v ws item kb ev rec D Map Base Sys (reached_trans _ _ _ _ _ _ At AtWitness) U P Work Bs Limit Fr
(startup_stack_frame_eq c mark ev rec Entry Live)(path_mapped _ _ _ _ M AtMark) _
(cache_frame_eq c mark ws item kb bs pl rows n bo arr tx log builder msg fence first Entry Cache)
(account_block_key_frame_k c mark bs addr Entry Key) K Write Next Read ltac:(lia)).
exact(rt_same c mark _ _ _ _ _ _ _ _ _ _ _ _ R (f_equal (@memory 64 _) Entry)(f_equal (@globals 64 _) Entry)
(f_equal (@memaddrs 64 _) Entry)(f_equal (@be 64 _) Entry)).
Qed.
End Qz210f.

Module Qz2110.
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
Import Qzdb Qz3 Qz1 Qz1d18 Qz183 Qz943 Qz17 Qz7e Qz50 Qza12 Qz5 Qz49 Qz1606 Qz1608.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate guest_table guestAst.

Local Abbreviation opcode:=(function_body guestFn_op_sstore).

Definition four_word_value {F}(s:state 64 F):=
forall v,FLOOKUP(locals s)(strlit "value")=Some v ->length(flatten v)=4%nat.

Lemma storage_value_entry {F}(x:state 64 F) args ls rt:
code x=guest_table ->
Qz7e.entry_call x(strlit "set_storage")args (function_body guestFn_set_storage) ls rt ->
four_word_value (set_locals ls(dec_clock x)).
Proof.
intros C (vs & A & Look & _) value Read.
assert(Fn:FLOOKUP guest_table(strlit "set_storage")=Some([(strlit "addr",One);(strlit "key",One);(strlit "value",Comb[One;One;One;One])],(function_body guestFn_set_storage,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite C,Fn in Look;destruct(_ && _)%bool eqn:G in Look;[injection Look as <- <-|discriminate Look].
apply andb_true_iff in G as(_ & Shapes);apply bool_decide_spec in Shapes.
apply comb4_len.
cbn[set_locals dec_clock locals]in Read.
rewrite FLOOKUP_FUPDATE_LIST,FLOOKUP_EMPTY in Read.
destruct(ALOOKUP _ _)as[w|]eqn:R;[injection Read as ->|discriminate Read].
apply ALOOKUP_In in R;apply List.in_rev in R.
pose proof(Qz943.zip_shapes _ vs (strlit "value") value Shapes R)as I.
destruct I as[E|[E|[E|[]]]];try discriminate E;now injection E as <-.
Qed.

Lemma storage_write_value_origin {F}(s t:state 64 F)addr key ret:
mapped s ->has_word s(strlit "addr")addr ->has_word s(strlit "key")key ->
evaluate(function_body guestFn_set_storage,s)=(Some(panSem.Return ret),t) ->
exists account after v en fin,
reached(function_body guestFn_set_storage)s(function_body guestFn_get_account_optional)account /\
has_word account(strlit "addr")addr /\evaluate(function_body guestFn_get_account_optional,account)=(Some(panSem.Return v),after) /\
state_frame account=state_frame s /\state_frame en=state_frame after /\state_frame t=state_frame fin /\
(four_word_value s ->four_word_value en) /\
has_word en(strlit "addr")addr /\has_word en(strlit "key")key /\
(forall ts tab,FLOOKUP(globals after)(strlit "ts")=Some(ValWord ts) ->leaf_table_slot after ts 32 tab ->has_word en(strlit "outer")tab) /\
evaluate(initial_inner_lookup,en)=(Some(panSem.Return ret),fin).
Proof.
intros M A K Run.
change(function_body guestFn_set_storage)with(DecCall(strlit "a")One(strlit "get_account_optional")[Var Local(strlit "addr")]checked_storage_lookup)in Run.
destruct(binding_returns_to_frame _ s s t _ _ _ _ _ ret(reached_root _ s)Run)
as(vs & b & ls & rt & val & after & last & Args & Look & At & Get & _ & Rest & Exit).
cbn[extra.OPT_MMAP eval]in Args;unfold has_word in A;rewrite A in Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "get_account_optional")=Some([(strlit "addr",One)],(function_body guestFn_get_account_optional,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Get with evaluate(_,?x)=_=>set(account:=x)in * end.
lazymatch type of Rest with evaluate(_,?x)=_=>set(c:=x)in * end.
unfold checked_storage_lookup in Rest;rewrite evaluate_eqn in Rest;cbn[evaluate_body]in Rest;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in Rest;cbn[evaluate_body]in Rest.
destruct(eval c storage_account_check)as[[[w]|fs|tag fs]|]eqn:G;try discriminate Rest.
destruct(bool_decide(w=n2w 0))eqn:Z;cbn[negb]in Rest.
2:{ rewrite(evaluate_eqn(Raise _ _))in Rest;cbn[evaluate_body eval]in Rest;destruct(FLOOKUP _ _)in Rest;try destruct(_ && _)%bool in Rest;discriminate Rest. }
rewrite(evaluate_eqn panLang.Skip)in Rest;cbn[evaluate_body]in Rest.
destruct(returned_decl _ _ _ _ _ _ _ Rest)as(out & fin & Loaded & Tail & ->).
set(en:=set_var(strlit "outer")out c)in *.
exists account,after,val,en,fin;refine(conj At(conj eq_refl(conj Get(conj eq_refl(conj eq_refl(conj Exit(conj _(conj _(conj _(conj _ Tail)))))))))).
- intros Shape value Read;apply Shape;unfold en,c in Read;cbn[set_var set_locals locals]in Read;now rewrite !FLOOKUP_UPDATE in Read.
- unfold en,c,has_word;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact A.
- unfold en,c,has_word;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact K.
- intros ts tab Ts (Slot & Stored);cbn[storage_outer_load eval extra.OPT_MMAP]in Loaded.
change(FLOOKUP(globals c)(strlit "ts")=Some(ValWord ts))in Ts;rewrite Ts in Loaded.
change(mem_load One(ts+(n2w 32+n2w 0))%w(memaddrs c)(memory c)(structs c)=Some out)in Loaded.
rewrite(proj1 WORD_ADD_0)in Loaded;cbn[mem_load mem_load_f]in Loaded;destruct(classical_dec _)in Loaded;[|discriminate Loaded].
unfold gas_cell in Stored;change(memory c(ts+n2w 32)%w=Word tab)in Stored;rewrite Stored in Loaded;injection Loaded as <-.
unfold en,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
Qed.
End Qz2110.

Module Qz2111.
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
Import Qz2a0 Qz2110 Qz3 Qz1 Qz18c2 Qz4d Qz17 Qzc43 Qz63 Qz7e Qz50 Qz1a3 Qz5 Qz70 Qz9fd Qz1782 Qz15fc Qz162 Qz4b.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Permutation.
Import lemmas.
Lemma bounded_value_prefix {F}(s t:state 64 F)hp ret:
four_word_value s ->mapped s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->evaluate(value_publication_tail,s)=(Some(panSem.Return ret),t) ->
exists en fin,reached value_publication_tail s value_publication en /\mapped en /\locals en=locals s |+(strlit "v",ValWord hp) /\globals en=globals s |+(strlit "heap_ptr",ValWord(heap_next hp(n2w 32))) /\
w2n hp+32<=w2n(heap_next hp(n2w 32))<=w2n heap_limit /\memaddrs en=memaddrs s /\be en=be s /\
(forall x,w2n x<w2n hp \/ w2n hp+32<=w2n x ->memory en x=memory s x) /\evaluate(value_publication,en)=(None,fin) /\state_frame t=state_frame fin.
Proof.
intros Width M H Fit Run;unfold value_publication_tail in Run.
destruct(returning_binding_state _ _ _ _ _ _ _ _ _ _ (reached_root _ s)Run)as(vs & body & ls & rt & val & z & last & [= <-] & Look & _ & Call & Continuation & Body & ->).
unfold lookup_code in Look;rewrite(proj1 M),alloc_lookup_fields in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?a)=_=>set(entry:=a)in Call end.
destruct(heap_alloc_return entry z (n2w 32) val(proj1 M)eq_refl Call)as(p & P & Room & Limit & -> & Mem & G).
change(heap_ptr_at s p)in P;unfold heap_ptr_at in H,P;rewrite H in P;injection P as <-.
lazymatch type of Body with evaluate(_,?a)=_=>set(b:=a)in Body end.
destruct(returning_sequence value_store _ _ _ _ eq_refl Body)as(en & Store & Rest).
destruct(returning_sequence value_publication _ _ _ _ eq_refl Rest)as(fin & Write & End).
rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;injection End as _ <-.
assert(Mb:mapped b)by(exact(mapped_preserved _ _ _ _ Call M)).
assert(V:has_word b(strlit "v")hp)by(unfold b,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(store_keeps_bindings _ _ _ _ Store)as(L & Gl).
destruct(evaluate_invariants _ _ _ _ Store)as(D & _ & Byte & _);destruct(evaluate_invariants _ _ _ _ Call)as(D' & _ & Byte' & _).
exists en,fin;split;[eapply reached_child;[eapply reached_child;[exact Continuation|apply seq_right_run;exact Store]|apply seq_left_run]|].
split;[exact(mapped_preserved _ _ _ _ Store Mb)|split;[exact L|split;[exact(eq_trans Gl G)|]]].
split;[exact(conj(Room Fit)Limit)|split;[exact(eq_trans D D')|split;[exact(eq_trans Byte Byte')|]]].
split;[|auto].
intros x [Low|High].
- rewrite(store_above b en (Var Local(strlit "v")) (Var Local(strlit "value")) hp (w2n hp)Mb V (N.le_refl _) Store x Low).
change(memory z x=memory s x);rewrite Mem;reflexivity.
- destruct(Qz18c2.store_value _ _ _ _ Store)as(value & Read).
pose proof(proj2(Qz18c2.store_region b en (Var Local(strlit "v")) (Var Local(strlit "value")) hp value Mb V Read Store))as Preserve.
change(FLOOKUP(locals b)(strlit "value")=Some value)in Read.
unfold b in Read;cbn[set_var set_locals locals]in Read;rewrite FLOOKUP_UPDATE in Read.
pose proof(Width value Read)as Size.
assert(Sz:Galette.HOL.src.list.src.list.LENGTH(flatten value)=4)by(rewrite Galette.HOL.src.list.src.list.LENGTH_length,Size;reflexivity).
rewrite Preserve by(rewrite Sz;exact High);change(memory z x=memory s x);rewrite Mem;reflexivity.
Qed.
Theorem bounded_value_jset_frame {F}(s t:state 64 F)hp row key ret:
four_word_value s ->mapped s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->has_word s(strlit "inner")(table_address row) ->has_word s(strlit "key")key ->
evaluate(value_publication_tail,s)=(Some(panSem.Return ret),t) ->
exists en fin rv,reached value_publication_tail s(function_body guestFn_jset)en /\evaluate(function_body guestFn_jset,en)=(Some(panSem.Return rv),fin) /\
state_frame t=state_frame fin /\mapped en /\has_word en(strlit "t")(table_address row) /\has_word en(strlit "key")key /\has_word en(strlit "value")hp /\
globals en=globals s |+(strlit "heap_ptr",ValWord(heap_next hp(n2w 32))) /\w2n hp+32<=w2n(heap_next hp(n2w 32))<=w2n heap_limit /\
memaddrs en=memaddrs s /\be en=be s /\forall x,w2n x<w2n hp \/ w2n hp+32<=w2n x ->memory en x=memory s x.
Proof.
intros Width M H Fit T K Run;destruct(bounded_value_prefix s t hp ret Width M H Fit Run)as(u & last & Site & Mu & Loc & G & Span & Dom & Byte & Old & Write & End).
destruct(reached_named_jset_run u last row hp key(strlit "inner")(strlit "key")(strlit "v") Mu
ltac:(unfold has_word;rewrite Loc,FLOOKUP_UPDATE;exact T)ltac:(unfold has_word;rewrite Loc,FLOOKUP_UPDATE;exact K)
ltac:(unfold has_word;rewrite Loc,FLOOKUP_UPDATE;reflexivity)Write)as(en & fin & rv & Deep & Entry & Exit & Te & Ke & Ve & Body).
exists en,fin,rv;refine(conj(Qz1a3.reached_trans _ _ _ _ _ _ Site Deep)(conj Body(conj(eq_trans End Exit)(conj _(conj Te(conj Ke(conj Ve(conj _(conj Span(conj _ (conj _ _))))))))))).
- change(mapped(state_frame en));rewrite Entry;exact Mu.
- exact(eq_trans(f_equal (@globals 64 F)Entry)G).
- exact(eq_trans(f_equal (@memaddrs 64 F)Entry)Dom).
- exact(eq_trans(f_equal (@be 64 F)Entry)Byte).
- intros x B;change(memory(state_frame en)x=memory s x);rewrite Entry;exact(Old x B).
Qed.
End Qz2111.

Module Qz2112.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz210f Qz1f23 Qz2111 Qz2110 Qz3 Qz1 Qze5 Qzd57 Qz1f2a Qz17 Qz2ff Qzef9 Qz7e Qze51 Qz15f0 Qz15f7 Qz15ee Qz11a1 Qz5 Qz67b Qz9fd Qz1612 Qz15fc Qz162 Qze55 Qze1d Qz1787 Qz4b.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Parameters.
Import ListNotations.

Theorem journal_stack {F}(s t:state 64 F)hp log inner key value ret ev rec:
mapped s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->truncate_row s hp inner ->
w2n log+journal_bytes<=w2n(table_address inner) ->w2n log+journal_bytes<=w2n hp ->
frame_record ev ->startup_stack s ev rec ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->
FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) ->
has_word s(strlit "t")(table_address inner) ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->
evaluate(function_body guestFn_jset,s)=(Some(panSem.Return ret),t) ->startup_stack t ev rec.
Proof.
intros M H Lim Row Far Room Fr0 Live J Cap T K V Run.
pose proof(w2n_lt hp)as Dim.
destruct(typed_jset_writer_frame _ s s t hp log inner key value ret Row M H Lim ltac:(lia) J Cap T K V (reached_root _ _) Run)
as(en & fin & rv & count & At & Ev & Fr & _ & Te & Ke & Ve & Al & Span & _ & Ge & De & Be & Jf).
set(top:=heap_next hp(n2w(table_bytes inner)))in *.
assert(Hen:heap_ptr_at en top).
{ unfold heap_ptr_at;rewrite Ge,!FLOOKUP_UPDATE;destruct(decide _)as[E|_];[discriminate E|];destruct(decide _)as[_|Ne];[reflexivity|exfalso;exact(Ne eq_refl)]. }
assert(R:truncate_row en top inner).
{ apply(truncate_row_raise_bound en hp top inner);[|exact(proj1 Span)].
apply(truncate_row_segments s en hp inner Row De Be).
intros b len a Seg C.
pose proof(row_segments_below s hp inner b len Row Seg).
pose proof(journal_before_linked_row s hp log inner Row Far log journal_bytes b len(conj eq_refl eq_refl)Seg).
apply Jf;unfold contained_word,segment_apart in *;lia. }
apply(startup_stack_frame_eq fin t ev rec Fr).
refine(startup_stack_above s fin ev rec scratchStart Fr0 (proj1 Fr0) _ _ Live).
- intros name I;rewrite(htab_set_frame_keys en fin _ (proj1(path_mapped _ _ _ _ M At)) Ev name I).
rewrite Ge;destruct I as[<-|[<-|[<-|[<-|[<-|[]]]]]];rewrite !FLOOKUP_UPDATE;reflexivity.
- intros a High;change scratchStart with (w2n heap_limit)in High.
rewrite(reusable_set_high en fin top inner key value rv (proj1 R) Hen (proj2 Span)
(path_mapped _ _ _ _ M At) Te Ke Ve Ev a High).
apply Jf;lia.
Qed.

Theorem value_stack {F}(s t:state 64 F)hp log target key ret ev rec:
mapped s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->truncate_row s hp target ->
w2n log+journal_bytes<=w2n(table_address target) ->w2n log+journal_bytes<=w2n hp ->
frame_record ev ->startup_stack s ev rec ->four_word_value s ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->
FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) ->
has_word s(strlit "inner")(table_address target) ->has_word s(strlit "key")key ->
evaluate(value_publication_tail,s)=(Some(panSem.Return ret),t) ->startup_stack t ev rec.
Proof.
intros M H Fit Tr Far Room Fr Live Width J Cap T K Run.
destruct(bounded_value_jset_frame s t hp target key ret Width M H Fit T K Run)as(en & fin & rv & Site & Ev & Exit & Me & Tab & Key & Val & Gl & Span & Dom & Byte & Old).
set(h:=heap_next hp(n2w 32))in *.
assert(He:heap_ptr_at en h)by(unfold heap_ptr_at;rewrite Gl,FLOOKUP_UPDATE;reflexivity).
assert(Je:FLOOKUP(globals en)(strlit "journal")=Some(ValWord log))by(rewrite Gl,FLOOKUP_UPDATE;exact J).
assert(C:FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)))by(rewrite Gl,FLOOKUP_UPDATE;exact Cap).
assert(Re:truncate_row en h target).
{ apply(raise_row_bound en hp h target);[apply(truncate_row_segments s en hp target Tr Dom Byte)|lia].
intros b len x Seg W;apply Old;left;pose proof(row_segment_bounds s hp target b len Tr Seg);unfold contained_word in W;lia. }
apply(startup_stack_frame_eq fin t ev rec Exit).
refine(journal_stack en fin h log target key hp rv ev rec Me He (proj2 Span) Re Far ltac:(lia) Fr _ Je C Tab Key Val Ev).
refine(startup_stack_above s en ev rec scratchStart Fr (proj1 Fr) _ _ Live).
- intros name I;rewrite Gl;destruct I as[<-|[<-|[<-|[<-|[<-|[]]]]]];rewrite FLOOKUP_UPDATE;reflexivity.
- intros a High;apply Old;right;change scratchStart with (w2n heap_limit)in High;lia.
Qed.
End Qz2112.

Module Qz2113.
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
Import Qz1f23 Qz3 Qz2f5 Qze5 Qz1cb1 Qz2b8 Qz6c7 Qz6ae Qz3c3 Qz17 Qz15d4 Qz63 Qzef9 Qz7e Qz50 Qz684 Qz5 Qz162 Qz2b7 Qz4b.
Open Scope N_scope.
Local Opaque evaluate guest_table.


Local Lemma ctor_keys:forallb(fun key=>forallb(entry_ok key field_constructors)(functions guestAst) &&
keeps_key key field_constructors(function_body guestFn_htab_new))frame_keys=true.
Proof. vm_compute;reflexivity. Qed.

Theorem constructor_stack {F}(s t:state 64 F)name hp ev rec:
mapped s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->frame_record ev ->startup_stack s ev rec ->
evaluate(named_inner_constructor name,s)=(None,t) ->startup_stack t ev rec.
Proof.
intros M H Fit Fr Live Run.
destruct(returning_local_call s t (Some name) _ _ Run)as(body & ls & rt & rv & mid & (vs & Args & Lookup & Tick) & Body & Frame & Loc).
pose proof(table_input_shapes (dec_clock s) vs ls rt body (proj1 M) Lookup)as Lex.
pose proof(table_decl)as D.
unfold lookup_code in Lookup;rewrite(proj1 M),D in Lookup;destruct(_ && _)%bool in Lookup;[injection Lookup as <- <- <-|discriminate Lookup].
lazymatch type of Body with evaluate(_,?x)=_=>set(en:=x)in * end.
refine(startup_stack_above s t ev rec scratchStart Fr (proj1 Fr) _ _ Live).
- intros k I;change(FLOOKUP(globals(state_frame t))k=FLOOKUP(globals s)k);rewrite Frame.
pose proof(proj1(forallb_forall _ _)ctor_keys k I)as Check;apply andb_true_iff in Check as[Closed Checked].
exact(run_keeps_key _ _ Closed (_,en)(proj1 M) Checked _ _ Body).
- intros a High;change(memory(state_frame t)a=memory s a);rewrite Frame.
change(function_body guestFn_htab_new)with(DecCall(strlit "t")One(strlit "alloc")[panLang.Const(n2w 88)]table_fields)in Body.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Body) as(av & pc & ll & sh & val & u & last & A & Look & Call & Tail & ->).
cbn[extra.OPT_MMAP eval]in A;injection A as <-.
assert(C:code en=guest_table)by exact(proj1 M).
unfold lookup_code in Look;rewrite C,alloc_lookup_fields in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>destruct(heap_alloc_return st u (n2w 88) val C eq_refl Call)as(p & Ptr & Room & Lim & -> & Mem & G)end.
change(heap_ptr_at s p)in Ptr;unfold heap_ptr_at in H,Ptr;rewrite H in Ptr;injection Ptr as <-.
specialize(Room Fit);change(w2n hp+88<=w2n(heap_next hp(n2w 88)))in Room.
lazymatch type of Tail with evaluate(_,?st)=_=>set(bound:=st) in * end.
pose proof(proj1(mapped_preserved _ _ _ _ Call M))as Cu.
assert(W:table_writes_separate table_fields bound a).
{ apply(table_field_writes bound hp a);[exact Cu|reflexivity| |change scratchStart with (w2n heap_limit)in High;lia].
intros key shape Known;assert(Ne:key<>strlit "t")by(intro Eq;subst key;discriminate Known).
unfold slot_shape;unfold bound;cbn[set_var locals set_locals];rewrite FLOOKUP_UPDATE.
repeat match goal with |-context[if ?d then _ else _]=>destruct d end;try congruence;exact(Lex key shape Known). }
change(memory last a=memory s a).
rewrite(run_memory_cell table_fields bound a Cu W (table_fields,bound)(reached_root _ _)ltac:(vm_compute;reflexivity) _ _ Tail).
change(memory u a=memory s a);rewrite Mem;reflexivity.
Qed.
End Qz2113.

Module Qz2114.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import alignment.
Import panProps.
Import Parameters.
Import Qz2113 Qz2112 Qz210f Qz1 Qze5 Qzd57 Qz1614 Qz17 Qz15d4 Qz15fb Qzef9 Qz50 Qz15f7 Qz15ee Qz5 Qz67b Qz9fd Qz15db Qz162 Qze55 Qze1d.
Open Scope N_scope.

Local Opaque evaluate guest_table guestAst.
Lemma storage_miss_stack {F}(s t:state 64 F)tx hp log kb target registry addr ev rec:
mapped s ->transaction_storage_directory s tx hp log kb target registry ->w2n log+journal_bytes<=w2n hp ->
frame_record ev ->startup_stack s ev rec ->has_word s(strlit "outer")(table_address target) ->
has_word s(strlit "addr")addr ->evaluate(storage_write_miss,s)=(None,t) ->startup_stack t ev rec.
Proof.
intros M (_ & _ & Base & Al & H & Fit & J & Cap & (Tr & Far & _) & _) Bound Fr Live T K Run.
unfold storage_write_miss in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(storage_constructor_stmt,s))as[[res|]mid]eqn:Alloc in Run;[discriminate Run|].
destruct(named_inner_group s mid(strlit "inner")hp (fun _ _=>False) [] M H Base Fit Al ltac:(split;intros;contradiction) ltac:(intros b size Falsity;contradiction) Alloc)
as(Loc & G & Keep0 & h & src & Ptr & A & Span & Name & Addr & Width & _ & Ready & Others & Peers).
destruct(named_jset_run mid t target hp addr(strlit "outer")(strlit "addr")(strlit "inner")
(mapped_preserved _ _ _ _ Alloc M)ltac:(unfold has_word;rewrite Loc by discriminate;exact T)
ltac:(unfold has_word;rewrite Loc by discriminate;exact K) Name Run)
as(en & fin & rv & Entry & Exit & Tab & Key & Val & Ev).
assert(Old:forall a,w2n a+8<=w2n hp ->memory en a=memory s a).
{ intros a L;change(memory(state_frame en)a=memory s a);rewrite Entry;exact(Keep0 a L). }
assert(Me:mapped en)by(change(mapped(state_frame en));rewrite Entry;exact(mapped_preserved _ _ _ _ Alloc M)).
assert(He:heap_ptr_at en h)by(change(heap_ptr_at(state_frame en)h);rewrite Entry;exact Ptr).
assert(Gl:globals en=globals mid)by exact(f_equal (@globals 64 F)Entry).
destruct(evaluate_invariants _ _ _ _ Alloc)as(D & _ & B & _).
assert(Dom:memaddrs en=memaddrs s)by exact(eq_trans(f_equal (@memaddrs 64 F)Entry)D).
assert(Byte:be en=be s)by exact(eq_trans(f_equal (@be 64 F)Entry)B).
assert(Re:truncate_row en h target).
{ apply(raise_row_bound en hp h target);[apply(truncate_row_segments s en hp target Tr Dom Byte)|lia].
intros b len x Seg W;apply Old;pose proof(row_segment_bounds s hp target b len Tr Seg);unfold contained_word in W;lia. }
apply(startup_stack_frame_eq fin t ev rec Exit).
refine(journal_stack en fin h log target addr hp rv ev rec Me He (proj2 Span) Re Far ltac:(lia) Fr _ _ _ Tab Key Val Ev).
- apply(startup_stack_frame_eq mid en ev rec Entry). exact(constructor_stack s mid (strlit "inner") hp ev rec M H Fit Fr Live Alloc).
- rewrite Gl,G by(cbn;tauto);exact J.
- rewrite Gl,G by(cbn;tauto);exact Cap.
Qed.
End Qz2114.

Module Qz2115.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import alignment.
Import panProps.
Import Qz3 Qz1 Qz171f Qz1718 Qzd57 Qz1601 Qz17 Qz1609 Qzdea Qzd6c Qz5 Qz67b Qz9fd Qz162 Qze1d Qz4b.
Open Scope N_scope.

Local Opaque evaluate guest_table guestAst.
Local Abbreviation js:=(function_body guestFn_jset).

Theorem jset_group {F}(s t:state 64 F)hp log target key val ret owns peers:
mapped s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->
FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) ->
truncate_row s hp target ->storage_query_at s hp target key ->
has_word s(strlit "t")(table_address target) ->has_word s(strlit "key")key ->has_word s(strlit "value")val ->
reusable_instance_group s hp owns(target::peers) ->
(forall q,List.In q peers ->table_address target<>table_address q) ->
(forall b len,owns b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n hp) ->
owns log journal_bytes ->evaluate(js,s)=(Some(panSem.Return ret),t) ->
exists top row,heap_ptr_at t top /\aligned 3 top /\w2n hp<=w2n top<=w2n heap_limit /\
table_address row=table_address target /\table_bytes row=table_bytes target /\
truncate_row t top row /\reusable_instance_group t top owns(row::peers) /\
(forall b len a,owns b len ->segment_apart b len log journal_bytes ->contained_word b len a ->
memory t a=memory s a) /\
(forall q b len a,List.In q peers ->instance_segments q b len ->contained_word b len a ->
memory t a=memory s a).
Proof.
intros M H Fit J Cap Tr Q T K V Group Ne Bounds Log Run.
pose proof(proj2(proj1 Group target(or_introl eq_refl)))as Safe.
assert(Away:apart_from(fun b n=>b=log /\n=journal_bytes)target).
{ intros b n c k [-> ->] D;exact(Safe _ _ _ _ Log D). }
destruct(Bounds _ _ Log)as(_ & _ & End).
destruct(journal_linked_table_frame s t hp log target key val ret Tr H Fit ltac:(pose proof(w2n_lt hp);lia) J Cap Away Q M T K V Run)
as(top & row & P & A & Grow & Id & Width & Done & Apart & Keep).
assert(Each:forall q b len,List.In q peers ->instance_segments q b len ->
(88<=w2n b /\24<=len /\w2n b+len<=w2n hp) /\segment_apart b len log journal_bytes /\
apart_from(fun c k=>c=b /\k=len)target).
{ intros q b len I Seg.
destruct(proj1 Group q(or_intror I))as((Base & W & Wide & Rep) & Gap).
split;[exact(reusable_table_contents_segments s hp _ _ _ _ Rep Base Wide b len Seg)|].
split;[specialize(Gap _ _ _ _ Log Seg);unfold segment_apart in *;tauto|].
intros x n c k [-> ->] D;exact(proj2 Group target q(or_introl eq_refl)(or_intror I)(Ne q I)b len c k Seg D). }
assert(Peers:forall q b len a,List.In q peers ->instance_segments q b len ->contained_word b len a ->
memory t a=memory s a).
{ intros q b len a I Seg W;destruct(Each q b len I Seg)as((L & N & E) & Gap & S);exact(Keep b len a L N E Gap S W). }
exists top,row;refine(conj P(conj A(conj Grow(conj Id(conj Width(conj Done(conj _(conj _ Peers)))))))).
- apply group_cons.
+ destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
exact(runtime_group_data_frame s t hp top owns peers
(group_sub s hp owns (target::peers) peers(fun q I=>or_intror I)Group)(proj1 Grow)D B Peers).
+ exact(proj1 Done).
+ intros b n c k O D.
refine(Apart b n (proj2(proj2(Bounds _ _ O))) _ b n c k (conj eq_refl eq_refl) D).
intros x m d l [-> ->] S;exact(Safe _ _ _ _ O S).
+ intros q I _.
assert(Gap:apart_from(instance_segments q)row).
{ intros b n c k Seg D;destruct(Each q b n I Seg)as((_ & _ & E) & _ & S).
exact(Apart b n E S b n c k(conj eq_refl eq_refl)D). }
exact(conj Gap(apart_sym q row Gap)).
- intros b len a O Gap W;destruct(Bounds _ _ O)as(L & N & E).
refine(Keep b len a L N E Gap _ W);intros x m c k [-> ->] S;exact(Safe _ _ _ _ O S).
Qed.
End Qz2115.

Module Qz2116.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import alignment.
Import panProps.
Import Parameters.
Import Qz2115 Qzdb Qz3 Qz1 Qz160f Qz161 Qz1716 Qz46 Qz16ea Qzd57 Qz183 Qz17 Qz15d4 Qz15fb Qz50 Qz1609 Qz15f7 Qz15ee Qzdea Qzd6c Qz5 Qz67b Qz9fd Qz1604 Qz15db Qz162 Qze55 Qze1d Qz4b.
Open Scope N_scope.

Local Opaque evaluate guest_table guestAst.
Local Abbreviation js:=(function_body guestFn_jset).


Theorem outer_group {F}(s t:state 64 F)hp log target key owns peers:
mapped s ->heap_ptr_at s hp ->sourceBase<=w2n hp ->aligned 3 hp ->w2n hp<=w2n heap_limit ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->
FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) ->
truncate_row s hp target ->storage_query_at s hp target key ->
has_word s(strlit "outer")(table_address target) ->has_word s(strlit "addr")key ->
reusable_instance_group s hp owns(target::peers) ->
(forall q,List.In q peers ->table_address target<>table_address q) ->
(forall b len,owns b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n hp) ->
owns log journal_bytes ->evaluate(storage_write_miss,s)=(None,t) ->
exists top row src,heap_ptr_at t top /\aligned 3 top /\w2n hp+88<=w2n top<=w2n heap_limit /\
table_address row=table_address target /\table_bytes row=table_bytes target /\
table_address src=hp /\table_bytes src=32 /\truncate_row t top src /\root_known_empty t(table_address src) /\
has_word t(strlit "inner")(table_address src) /\
(forall k,k<>strlit "inner" ->FLOOKUP(locals t)k=FLOOKUP(locals s)k) /\
reusable_instance_group t top owns(src::row::peers) /\
(forall q,List.In q(row::peers) ->table_address src<>table_address q) /\
(forall b len a,owns b len ->segment_apart b len log journal_bytes ->contained_word b len a ->
memory t a=memory s a) /\
(forall q b len a,List.In q peers ->instance_segments q b len ->contained_word b len a ->
memory t a=memory s a).
Proof.
intros M H Base Al Fit J Cap Tr Q T K Group Ne Bounds Log Run.
unfold storage_write_miss in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(storage_constructor_stmt,s))as[[res|]mid]eqn:Alloc in Run;[discriminate Run|].
destruct(named_inner_group s mid(strlit "inner")hp owns _ M H Base Fit Al Group
(fun b len O=>proj2(proj2(Bounds _ _ O)))Alloc)
as(Loc & G & Keep0 & h & src & Ptr & A & Span & Name & Addr & Width & _ & Ready & Others & Peers).
destruct(named_jset_run mid t target hp key(strlit "outer")(strlit "addr")(strlit "inner")
(mapped_preserved _ _ _ _ Alloc M)ltac:(unfold has_word;rewrite Loc by discriminate;exact T)
ltac:(unfold has_word;rewrite Loc by discriminate;exact K) Name Run)
as(en & fin & rv & Entry & Exit & Tab & Key & Val & Ev).
assert(Old:forall a,w2n a+8<=w2n hp ->memory en a=memory s a).
{ intros a L;change(memory(state_frame en)a=memory s a);rewrite Entry;exact(Keep0 a L). }
assert(Me:mapped en)by(change(mapped(state_frame en));rewrite Entry;exact(mapped_preserved _ _ _ _ Alloc M)).
assert(He:heap_ptr_at en h)by(change(heap_ptr_at(state_frame en)h);rewrite Entry;exact Ptr).
assert(Gl:globals en=globals mid)by exact(f_equal (@globals 64 F)Entry).
destruct(evaluate_invariants _ _ _ _ Alloc)as(D & _ & B & _).
assert(Dom:memaddrs en=memaddrs s)by exact(eq_trans(f_equal (@memaddrs 64 F)Entry)D).
assert(Byte:be en=be s)by exact(eq_trans(f_equal (@be 64 F)Entry)B).
assert(Ge:reusable_instance_group en h owns(target::src::peers)).
{ eapply(runtime_group_data_frame mid en h h owns _ (group_same mid h owns(src::target::peers) (target::src::peers) ltac:(intros;cbn;tauto) Peers) (N.le_refl _)(f_equal (@memaddrs 64 F)Entry)(f_equal (@be 64 F)Entry)).
- intros r b len a I Seg W;exact(f_equal (fun z:state 64 F=>memory z a)Entry). }
assert(Re:truncate_row en h target).
{ apply(raise_row_bound en hp h target);[apply(truncate_row_segments s en hp target Tr Dom Byte)|lia].
intros b len x Seg W;apply Old;pose proof(row_segment_bounds s hp target b len Tr Seg);unfold contained_word in W;lia. }
assert(Qe:storage_query_at en h target key).
{ destruct Q as[Z|(Allocated & Pre & Apart)].
- left;unfold root_known_empty,gas_cell;rewrite Old;[exact Z|].
pose proof(row_segment_bounds s hp target _ _ Tr(or_introl(conj eq_refl eq_refl)));rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
- right;split;[intros b Ib;destruct(Allocated b Ib);split;[lia|assumption]|split;[lia|exact Apart]]. }
assert(Ne':forall q,List.In q(src::peers) ->table_address target<>table_address q).
{ intros q [<-|I];[rewrite Addr;exact(Others target(or_introl eq_refl))|exact(Ne q I)]. }
destruct(jset_group en fin h log target key hp rv owns (src::peers) Me He(proj2 Span)
ltac:(rewrite Gl,G by(cbn;tauto);exact J)ltac:(rewrite Gl,G by(cbn;tauto);exact Cap) Re Qe Tab Key Val Ge Ne'
ltac:(intros b len O;specialize(Bounds _ _ O);lia) Log Ev)
as(top & row & P & At & Grow & Id & Size & Done & Gf & Keep & Rest).
assert(Same:forall b len a,instance_segments src b len ->contained_word b len a ->memory t a=memory mid a).
{ intros b len a S W;change(memory(state_frame t)a=memory(state_frame mid)a);rewrite Exit,<-Entry;exact(Rest src b len a(or_introl eq_refl)S W). }
assert(Z:leaf_table_slot mid(table_address src)24(n2w 0))by(rewrite Addr;exact(named_inner_constructor_count s mid(strlit "inner")hp M H Base Fit Al Alloc)).
destruct(empty_storage_registry mid h src Ready Z)as(Src & Empty & _).
destruct(evaluate_invariants _ _ _ _ Run)as(Dt & _ & Bt & _).
exists top,row,src;split;[change(heap_ptr_at(state_frame t)top);rewrite Exit;exact P|].
split;[exact At|split;[lia|split;[exact Id|split;[exact Size|split;[exact Addr|split;[exact Width|]]]]]].
split;[exact(raise_row_bound t h top src(truncate_row_segments mid t h src Src Dt Bt Same)(proj1 Grow))|].
split.
- unfold root_known_empty,gas_cell;rewrite(Same(table_address src)88);[exact Empty|left;auto|].
unfold contained_word;rewrite Addr,frame_slot_offset by(pose proof(w2n_lt h);lia);lia.
- split;[unfold has_word;rewrite(kl _ _ (strlit "inner") _ Run eq_refl),Addr;exact Name|].
split;[intros k Diff;rewrite(kl _ _ k _ Run eq_refl);exact(Loc k Diff)|].
split.
+ eapply(runtime_group_data_frame fin t top top owns _ (group_same fin top owns(row::src::peers) (src::row::peers) ltac:(intros;cbn;tauto) Gf) (N.le_refl _)(f_equal (@memaddrs 64 F)Exit)(f_equal (@be 64 F)Exit)).
* intros r b len a I Seg W;exact(f_equal (fun z:state 64 F=>memory z a)Exit).
+ split.
* intros q [<-|I];rewrite Addr;[rewrite Id;exact(not_eq_sym(Others target(or_introl eq_refl)))|exact(not_eq_sym(Others q(or_intror I)))].
* split.
-- intros b len a O Gap W;change(memory(state_frame t)a=memory s a);rewrite Exit.
exact(eq_trans(Keep _ _ _ O Gap W)(Old a ltac:(specialize(Bounds _ _ O);unfold contained_word in W;lia))).
-- intros q b len a I Seg W;change(memory(state_frame t)a=memory s a);rewrite Exit.
destruct(proj1(proj1 Group q(or_intror I)))as(Bq & Wq & Wide & Rep).
pose proof(reusable_table_contents_segments s hp _ _ _ _ Rep Bq Wide b len Seg).
exact(eq_trans(Rest q b len a(or_intror I)Seg W)(Old a ltac:(unfold contained_word in W;lia))).
Qed.
End Qz2116.

Module Qz2117.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import alignment.
Import extra.
Import Qzd6b Qzdb Qz1715 Qz16f2 Qz1718 Qz46 Qzd57 Qz11fa Qzded Qzefa Qz1a0e Qzd6c Qz5 Qz67b Qz9fd Qz6b0 Qz162.
Open Scope N_scope.

Local Opaque evaluate guest_table guestAst.



Theorem extended_after_write {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp old fresh warm top next updated:
let owns:=message_table_regions bs pl rows n bo arr tx log builder fence first in
let items:=(old++fresh)++warm in
runtime_lookup_layout s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->heap_ptr_at t top ->
(forall b len a,owns b len ->segment_apart b len log journal_bytes ->contained_word b len a ->
memory t a=memory s a) ->
reusable_instance_group t top owns(next++updated) ->
(forall m,List.In m items ->exists q,List.In q updated /\table_address q=table_address m) ->
(forall r m,List.In r next ->List.In m items ->table_address r<>table_address m) ->
inner_extended t bs pl rows n bo arr tx log builder msg fence first next.
Proof.
intros owns items Lay Before After Pt Keep Group Cover Ne h os fs ws Post.
pose proof Lay as(_ & _ & _ & _ & Tx & Fm & Mf & Fh & _ & _ & Bl & Tl & Wl & _).
pose proof Post as(Ph & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bo & To & Wo & Gr & _).
unfold heap_ptr_at in Pt,Ph;rewrite Pt in Ph;injection Ph as <-.
assert(Cells:forall o spec,List.In spec(owner_rows o) ->
gas_cell t(owner_record o bs tx msg)(record_offset spec)=gas_cell s(owner_record o bs tx msg)(record_offset spec)).
{ intros o spec I;pose proof(owner_offset_fits o spec I)as B.
pose proof(w2n_lt hp);unfold gas_cell;destruct o;cbn[owner_record]in *.
- apply(Keep bs 80);[left;left;left;split;reflexivity|left;exact Before|].
unfold contained_word;rewrite frame_slot_offset by lia;lia.
- apply(Keep tx 72);[left;right;split;reflexivity|right;exact After|].
unfold contained_word;rewrite frame_slot_offset by lia;lia.
- apply(Keep fence(w2n first-w2n fence));[right;split;reflexivity|right;lia|].
unfold contained_word;rewrite frame_slot_offset by lia;lia. }
assert(From:forall q,List.In q((os++fs)++ws) ->exists m,List.In m items /\table_address q=table_address m).
{ intros q I;apply List.in_app_or in I as[I|I].
- apply List.in_app_or in I as[I|I].
+ destruct(bound_row_address_origin s t bs _ _ _ Bl Bo (Cells block_fields) q I)as(m & Im & E).
exists m;split;[apply List.in_or_app;left;apply List.in_or_app;left;exact Im|exact E].
+ destruct(bound_row_address_origin s t tx _ _ _ Tl To (Cells transaction_fields) q I)as(m & Im & E).
exists m;split;[apply List.in_or_app;left;apply List.in_or_app;right;exact Im|exact E].
- destruct(bound_row_address_origin s t msg _ _ _ Wl Wo (Cells warm_fields) q I)as(m & Im & E).
exists m;split;[apply List.in_or_app;right;exact Im|exact E]. }
split.
- apply(group_sub t top owns(next++updated));[|exact Group].
intros q I;apply List.in_app_or in I as[I|I];[apply List.in_or_app;left;exact I|].
destruct(From q I)as(m & Im & E);destruct(Cover m Im)as(r & Ir & Eq).
assert(Ir':List.In r(next++updated))by(apply List.in_or_app;right;exact Ir).
rewrite(reusable_address_unique t top top q r(proj1(proj1 Gr q I))(proj1(proj1 Group r Ir'))(eq_trans E(eq_sym Eq)));exact Ir'.
- intros r q Ir Iq;destruct(From q Iq)as(m & Im & E);rewrite E;exact(Ne r m Ir Im).
Qed.
End Qz2117.

Module Qz2118.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import alignment.
Import panProps.
Import Qz2115 Qzdb Qz3 Qz1 Qz161 Qz46 Qzd57 Qz17 Qz50 Qz1609 Qz15f7 Qz15ee Qzdea Qzd6c Qz5 Qz67b Qz9fd Qz1795 Qz15fc Qz162 Qze55 Qze1d Qz4b.
Open Scope N_scope.

Local Opaque evaluate guest_table guestAst.
Local Abbreviation js:=(function_body guestFn_jset).

Theorem value_group {F}(s t:state 64 F)hp log target key ret owns peers:
mapped s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->
FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) ->
truncate_row s hp target ->storage_query_at s hp target key ->
has_word s(strlit "inner")(table_address target) ->has_word s(strlit "key")key ->
reusable_instance_group s hp owns(target::peers) ->
(forall q,List.In q peers ->table_address target<>table_address q) ->
(forall b len,owns b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n hp) ->
owns log journal_bytes ->evaluate(value_publication_tail,s)=(Some(panSem.Return ret),t) ->
exists top row,heap_ptr_at t top /\aligned 3 top /\w2n hp<=w2n top<=w2n heap_limit /\
table_address row=table_address target /\table_bytes row=table_bytes target /\
truncate_row t top row /\reusable_instance_group t top owns(row::peers) /\
(forall b len a,owns b len ->segment_apart b len log journal_bytes ->contained_word b len a ->
memory t a=memory s a) /\
(forall q b len a,List.In q peers ->instance_segments q b len ->contained_word b len a ->
memory t a=memory s a).
Proof.
intros M H Fit J Cap Tr Q T K Group Ne Bounds Log Run.
destruct(value_write_jset_frame s t hp target key ret M H Fit T K Run)as(en & fin & rv & Site & Ev & Exit & Me & Tab & Key & Val & Gl & Span & Dom & Byte & Old).
set(h:=heap_next hp(n2w 32))in *.
assert(He:heap_ptr_at en h)by(unfold heap_ptr_at;rewrite Gl,FLOOKUP_UPDATE;reflexivity).
assert(Je:FLOOKUP(globals en)(strlit "journal")=Some(ValWord log))by(rewrite Gl,FLOOKUP_UPDATE;exact J).
assert(C:FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)))by(rewrite Gl,FLOOKUP_UPDATE;exact Cap).
assert(Below:forall r b len,List.In r(target::peers) ->instance_segments r b len ->w2n b+len<=w2n hp).
{ intros r b len I Seg;destruct(proj1(proj1 Group r I))as(B & W & Wide & Rep).
exact(proj2(proj2(reusable_table_contents_segments s hp _ _ _ _ Rep B Wide b len Seg))). }
assert(Ge:reusable_instance_group en h owns(target::peers)).
{ apply(runtime_group_data_frame s en hp h owns _ Group ltac:(lia) Dom Byte).
intros r b len a I Seg W;apply Old;specialize(Below _ _ _ I Seg);unfold contained_word in W;lia. }
assert(Re:truncate_row en h target).
{ apply(raise_row_bound en hp h target);[apply(truncate_row_segments s en hp target Tr Dom Byte)|lia].
intros b len x Seg W;apply Old;pose proof(row_segment_bounds s hp target b len Tr Seg);unfold contained_word in W;lia. }
assert(Qe:storage_query_at en h target key).
{ destruct Q as[Z|(Alloc & Pre & Apart)].
- left;unfold root_known_empty,gas_cell;rewrite Old;[exact Z|].
pose proof(row_segment_bounds s hp target _ _ Tr(or_introl(conj eq_refl eq_refl)));rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
- right;split;[intros b Ib;destruct(Alloc b Ib);split;[lia|assumption]|split;[lia|exact Apart]]. }
destruct(jset_group en fin h log target key hp rv owns peers Me He(proj2 Span)Je C Re Qe Tab Key Val Ge Ne
ltac:(intros b len O;specialize(Bounds _ _ O);lia) Log Ev)
as(top & row & P & A & Grow & Id & Width & Done & Gf & Keep & Rest).
exists top,row;split;[change(heap_ptr_at(state_frame t)top);rewrite Exit;exact P|].
split;[exact A|split;[lia|split;[exact Id|split;[exact Width|split;[exact(truncate_row_frame fin t top row Exit Done)|]]]]].
split.
- apply(runtime_group_data_frame fin t top top owns _ Gf(N.le_refl _)(f_equal (@memaddrs 64 F)Exit)(f_equal (@be 64 F)Exit)).
intros r b len a I Seg W;exact(f_equal (fun z:state 64 F=>memory z a)Exit).
- split.
+ intros b len a O Gap W;change(memory(state_frame t)a=memory s a);rewrite Exit.
exact(eq_trans(Keep _ _ _ O Gap W)(Old a ltac:(specialize(Bounds _ _ O);unfold contained_word in W;lia))).
+ intros q b len a I Seg W;change(memory(state_frame t)a=memory s a);rewrite Exit.
exact(eq_trans(Rest _ _ _ _ I Seg W)(Old a ltac:(specialize(Below _ _ _ (or_intror I) Seg);unfold contained_word in W;lia))).
Qed.
End Qz2118.

Module Qz2119.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import alignment.
Import Qz2118 Qz1605 Qz60 Qz2a0 Qz3 Qz1 Qzd57 Qz17 Qz5 Qz67b Qz9fd Qz162 Qze1d Qz4b Qzd6c Qzdea Qz1609.
Open Scope N_scope.

Local Opaque evaluate guest_table guestAst.
Local Abbreviation js:=(function_body guestFn_jset).

Theorem hit_group {F}(s t:state 64 F)hp log target key ret owns peers:
mapped s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->
FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) ->
truncate_row s hp target ->storage_query_at s hp target key ->
FLOOKUP(locals s)(strlit "m")=Some(panSem.RStruct[ValWord(n2w 1);ValWord(table_address target)]) ->has_word s(strlit "key")key ->
reusable_instance_group s hp owns(target::peers) ->
(forall q,List.In q peers ->table_address target<>table_address q) ->
(forall b len,owns b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n hp) ->
owns log journal_bytes ->evaluate(storage_selection_and_write,s)=(Some(panSem.Return ret),t) ->
exists top row,heap_ptr_at t top /\aligned 3 top /\w2n hp<=w2n top<=w2n heap_limit /\
table_address row=table_address target /\table_bytes row=table_bytes target /\
truncate_row t top row /\reusable_instance_group t top owns(row::peers) /\
(forall b len a,owns b len ->segment_apart b len log journal_bytes ->contained_word b len a ->
memory t a=memory s a) /\
(forall q b len a,List.In q peers ->instance_segments q b len ->contained_word b len a ->
memory t a=memory s a).
Proof.
intros M H Fit J Cap Tr Q Pair K Group Ne Bounds Log Run.
destruct(returning_sequence storage_selection _ s t ret eq_refl Run)as(u & Sel & Tail).
unfold storage_selection in Sel;rewrite evaluate_eqn in Sel;cbn[storage_selection_guard evaluate_body eval]in Sel;rewrite Pair in Sel.
change(evaluate(Assign Local(strlit "inner")(RField 1(Var Local(strlit "m"))),s)=(None,u))in Sel.
destruct(assignment_state _ _ _ _ Sel)as(value & E & ->);cbn[eval]in E;rewrite Pair in E.
change(Some(ValWord(table_address target))=Some value)in E;injection E as <-.
set(u:=set_var(strlit "inner")(ValWord(table_address target))s)in *.
assert(T:has_word u(strlit "inner")(table_address target))by(unfold u,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Ku:has_word u(strlit "key")key)by(unfold u,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact K).
assert(Gu:reusable_instance_group u hp owns(target::peers)).
{ exact(runtime_group_data_frame s u hp hp owns _ Group(N.le_refl _)eq_refl eq_refl(fun _ _ _ _ _ _ _=>eq_refl)). }
exact(value_group u t hp log target key ret owns peers M H Fit J Cap (truncate_row_frame s u hp target eq_refl Tr)
(storage_query_at_frame s u hp target key eq_refl Q) T Ku Gu Ne Bounds Log Tail).
Qed.
End Qz2119.

Module Qz211a.
Import Base.
Import words.
Import panSem.
Import Qzd6c Qz183 Qz162 Qz9fa Qzd78 Qz9fd Qz67b Qz1654 Qzdb Qz15f0 Qz1614 Qz50 Qz5 Qz3 Qz7e.
Open Scope N_scope.

Definition storage_iterator_rows {F}(s:state 64 F) hp sources (X:word 64->N->Prop) :=
forall row,List.In row sources ->table_bytes row=32 ->
reusable_instance_ready s hp row /\ forall b len,instance_segments row b len ->X b len.

Lemma storage_iterator_rows_seed {F}(s:state 64 F)tx hp log kbuf outer sources (X:word 64->N->Prop):
transaction_storage_directory s tx hp log kbuf outer sources ->
(forall row,List.In row sources ->table_bytes row=32 ->forall b len,instance_segments row b len ->X b len) ->
storage_iterator_rows s hp sources X.
Proof.
intros(_ & _ & _ & _ & _ & _ & _ & _ & (_ & _ & Rows & _) & _) Cover row I Width.
exact(conj(proj1(proj1(Rows row I)))(Cover row I Width)).
Qed.

Lemma storage_iterator_rows_step {F}(s t:state 64 F)hp sources X (Y:word 64->N->Prop):
storage_iterator_rows s hp sources X ->memaddrs t=memaddrs s ->be t=be s ->
(forall b len,X b len ->Y b len) ->
(forall row,List.In row sources ->table_bytes row=32 ->owns_kept(instance_segments row)s t) ->
storage_iterator_rows t hp sources Y.
Proof.
intros Rows D B More K row I Size;destruct(Rows row I Size)as((Base & Width & Wide & Contents) & Cover).
split;[|intros b len Part;exact(More b len(Cover b len Part))].
refine(conj Base(conj Width(conj Wide _))).
exact(reusable_contents_frame s t hp hp (table_address row)(table_bytes row)(table_stride row)(table_lanes row)(table_arrays_at row) Contents (N.le_refl _) Width eq_refl D B(K row I Size)).
Qed.

Lemma storage_iterator_rows_kept {F}(s t:state 64 F)hp sources X:
storage_iterator_rows s hp sources X ->memaddrs t=memaddrs s ->be t=be s ->owns_kept X s t ->
storage_iterator_rows t hp sources X.
Proof.
intros R D B Kept;apply(storage_iterator_rows_step s t hp sources X X R D B (fun _ _ W=>W)).
intros row I Size b len a Part W;exact(Kept b len a (proj2(R row I Size)b len Part) W).
Qed.

Lemma storage_iterator_rows_frame {F}(s t:state 64 F)hp sources X:
state_frame t=state_frame s ->storage_iterator_rows s hp sources X ->storage_iterator_rows t hp sources X.
Proof.
intros E R;apply(storage_iterator_rows_kept s t hp sources X R (f_equal (@memaddrs 64 F) E) (f_equal (@be 64 F) E)).
intros b len a Part W;exact(f_equal(fun z=>memory z a)E).
Qed.


Definition storage_iterator_segments sources b len :=
exists row,List.In row sources /\table_bytes row=32 /\instance_segments row b len.

Lemma storage_iterator_rows_extend {F}(s t:state 64 F)hp sources X (Y:word 64->N->Prop):
storage_iterator_rows s hp sources X ->memaddrs t=memaddrs s ->be t=be s ->
(forall b len,X b len ->Y b len) ->owns_kept(storage_iterator_segments sources)s t ->
storage_iterator_rows t hp sources Y.
Proof.
intros Rows D B More Keep;apply(storage_iterator_rows_step s t hp sources X Y Rows D B More).
intros row I Size b len a Part W;apply(Keep b len a);[exists row;auto|exact W].
Qed.
End Qz211a.

Module Qz211b.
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
Open Scope N_scope.
Local Abbreviation union_body := (function_body guestFn_htab_union_into).
Import alignment.
Import Qzde7 Qzd60.
Import Parameters.
Import Qz1436 Qz143f Qz1467 Qz5f7 Qz1490 Qz149c Qz39b Qz316 Qz5dd Qz2f5 Qz1ad Qz43d Qz31f Qz319 Qzc77 Qz31a Qz5f Qz1d Qz31c Qz436 Qz78e Qz5f6 Qzcef Qzb06 Qz2f4 Qz99a Qz5f9 Qz1460 Qz149d Qz51.
Import Qz149e Qz13e6 Qz13e7 Qz1458 Qz1499 Qz1440 Qz1227 Qzd6c Qz1457 Qz13e3.
Local Abbreviation alloc_body:=(index_record_alloc false).
Local Abbreviation setter:=(function_body guestFn_htab_set).
Import Qz1441 Qz14a0 Qz63d Qz634.
Import Qz14a1 Qz14a3 Qzdea Qzd78 Qzdf8 Qz1c8 Qz67b Qz2f5.
Import Qz14a4 Qz1517 Qz1518 Qz1519 Qzd5f Qz43b Qz5d5 Qz654.
Example index_set_heap_observer:
forallb(excluded_entry setter_header Qz43b.writer_family)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Theorem builder_index_setter_heap_range {F}storage(initial s en:state 64 F):
let allocation:=index_record_alloc storage in
mapped initial ->base_addr initial=n2w sourceBase ->reached Qz1d.entry_call initial allocation s ->
heap_in_range s ->reached allocation s setter en ->heap_in_range en.
Proof.
intros allocation M Base Root Range At.
assert(Rel:releases_in_range_from allocation s 0).
{ intros p u args body ls sh w R;exact(source_release_marks initial M Base p u args body ls sh w (reached_trans _ _ _ _ _ _ Root R)). }
refine(generic_heap_observer allocation s 0 (path_code _ _ (proj1 M) _ _ Root)
(eq_trans(path_base_address _ _ _ _ Root) Base) Rel setter_header index_set_heap_observer Range ltac:(destruct storage;reflexivity) setter en At eq_refl (N.le_0_l _)).
Qed.



Example index_allocation_keeps_destination storage :
forallb(Qz2f5.entry_ok (builder_index_name storage) builder_fill_member)(functions guestAst)=true /\
keeps_key (builder_index_name storage) builder_fill_member(index_record_alloc storage)=true.
Proof. destruct storage;vm_compute;split;reflexivity. Qed.

Theorem builder_index_allocation_updates_row {F}storage(initial s t:state 64 F)hp r buf rv owns:
let allocation:=index_record_alloc storage in
let protected:=with_builder_buffer owns buf in
mapped initial ->base_addr initial=n2w sourceBase ->reached Qz1d.entry_call initial allocation s ->
heap_ptr_at s hp ->aligned 3 hp ->sourceBase<=w2n hp ->w2n hp<=w2n heap_limit ->
table_bytes r<=60 ->instance_ready s hp r ->apart_from protected r ->
(forall b len,protected b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n hp) ->
aligned 3 buf ->w2n buf+64<=dimword 64 ->has_word s(strlit "kb")buf ->
FLOOKUP(globals s)(builder_index_name storage)=Some(ValWord(table_address r)) ->
evaluate(allocation,s)=(Some(panSem.Return rv),t) ->
exists top arrays,heap_ptr_at t top /\aligned 3 top /\w2n hp<=w2n top<=w2n heap_limit /\
instance_ready t top(replace_arrays r arrays) /\apart_from protected(replace_arrays r arrays) /\
(replace_arrays r arrays=r \/w2n hp<=w2n(array_keys arrays)) /\
forall b len x,owns b len ->contained_word b len x ->(w2n x+8<=w2n buf \/w2n buf+64<=w2n x) ->memory t x=memory s x.
Proof.
intros allocation protected M Base Root H A Low Max Width Ready Apart Bounds Align Fit KB Name Run.
pose proof(path_mapped _ _ _ _ M Root)as Ms;pose proof(proj1 Ms)as C.
destruct(builder_index_allocation_returned_setter storage s t rv C Run)as(en & z & ret & Site & SetRun & End).
destruct(builder_fill_setter_source storage s en C Site)as(tab & key & val & Table & T & K & V).
rewrite(proj2(reached_keeps_key _ _ (proj1 (index_allocation_keeps_destination storage)) _ _ _ _ C (proj2 (index_allocation_keeps_destination storage)) Site)),Name in Table;injection Table as <-.
pose proof(builder_allocation_setter_key storage s en buf C KB Site)as Arg.
destruct(observed_output_floor table_set_entry_observer allocation s en setter (w2n hp)
setter_floor_checked C ltac:(destruct storage;vm_compute;reflexivity) (ex_intro _ hp(conj H(conj(N.le_refl _)Max))) Site eq_refl)as(h & Ptr & Grow & Limit).
destruct(builder_index_setter_heap_range storage initial s en M Base Root (ex_intro _ hp(conj H(conj Low(conj Max A)))) Site)
as(h' & P & _ & _ & Al).
rewrite Ptr in P;injection P as <-.
assert(Live:instance_ready en h r).
{ destruct Ready as(L & W & Wide & Content);split;[exact L|split;[exact W|split;[exact Wide|]]].
refine(table_contents_frame s en hp h _ _ _ (table_lanes r) _ Content Grow W eq_refl (reached_domain _ _ _ _ Site)(reached_byte_order _ _ _ _ Site) _).
intros b len a Seg Cell;destruct(table_contents_segments s hp _ _ _ _ Content L Wide b len Seg)as(_ & _ & B).
pose proof(Apart buf 64 b len (or_intror(conj eq_refl eq_refl)) Seg)as Away.
apply(builder_allocation_setter_older_words storage s en hp buf Ms H Max KB Fit Site a);unfold contained_word in Cell;unfold segment_apart in Away;lia. }
destruct(returning_builder_index_set_bounded_width en z h r buf val ret owns (path_mapped _ _ _ _ Ms Site) Ptr Al Limit Width Live Apart
ltac:(intros b len O;specialize(Bounds b len O);lia) Align Fit T Arg V SetRun)
as(top & arrays & Hp & Ag & Span & New & Away & Origin & Words).
exists top,arrays;split;[change(heap_ptr_at(state_frame t)top);rewrite End;exact Hp|split;[exact Ag|split;[lia|split;[|split;[exact Away|split]]]]].
- change(instance_ready(state_frame t)top(replace_arrays r arrays));rewrite End;exact New.
- destruct Origin as[Same|NewArrays];[left;exact Same|right;lia].
- intros b len x O Cell Outside;change(memory(state_frame t)x=memory s x);rewrite End.
change(memory z x=memory s x);rewrite(Words b len x (or_introl O) Cell).
apply(builder_allocation_setter_older_words storage s en hp buf Ms H Max KB Fit Site x);[specialize(Bounds b len (or_introl O));unfold contained_word in Cell;lia|exact Outside].
Qed.

Import Qz151a Qz211a Qz1654.

(* An account index allocation keeps the storage source words (above the key buffer) and leaves the relocated index apart from them. *)
End Qz211b.

Module Qz211c.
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
Import extra.
Import alignment.
Import Qz464 Qz101c Qz3 Qz1 Qz17e Qz16f1 Qz16e9 Qzd57 Qzdd9 Qzdd7 Qz3fa Qz17 Qz63 Qz1686 Qz100e Qz196 Qz31f Qz1684 Qz5 Qz100d Qz93 Qz162 Qz4b.
Import Qz16ea.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.
(* The outer insertion can change the runtime group. To order the subsequent
   inner insertion, only the journal and the selected row are needed. *)
Theorem jset_row_prefix {F}(s y:state 64 F) log tab hp p args:
mapped s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->w2n log+journal_bytes<=dimword 64 ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) ->
has_word s(strlit "t")tab ->lreach(function_body guestFn_jset)s p y ->calls_here p(strlit "htab_set")args ->
has_word y(strlit "t")tab /\journal_older_frame s y hp log /\mapped y.
Proof.
intros M Hp Hi0 LogFit J Cap T L Hc.
unfold heap_ptr_at in Hp.
pose proof(proj1 M)as C;unfold has_word in T.
cbn[function_body guestFn_jset body]in L.
apply lreach_deccall_inv in L;destruct L as[[E0 _]|(b1 & ls1 & rt1 & v1 & z1 & En1 & Run1 & S1 & _ & L)];[ncall E0 Hc|].
destruct(shaped_pair v1 S1)as(ox & oy & ->).
pose proof En1 as(vs1 & _ & Lk1 & _);unfold lookup_code in Lk1;rewrite C in Lk1.
pose proof(arithmetic_reader_sound 8(strlit "htab_get")ltac:(vm_compute;reflexivity)vs1 b1 ls1 rt1 Lk1(set_locals ls1(dec_clock s))z1 _ C Run1)as Data.
injection Data as Mem1 Gl1.
set(x1:=set_var(strlit "old")(panSem.RStruct[ValWord ox;ValWord oy])(set_locals(locals s)z1))in L.
assert(C1:code x1=guest_table)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Run1)C).
assert(Gx1:globals x1=globals s)by exact Gl1.
assert(Mx1:memory x1=memory s)by exact Mem1.
destruct(evaluate_invariants _ _ _ _ Run1)as(D1 & _ & B1 & _).
apply lreach_seq_inv in L;destruct L as[[E0 _]|[L|(x2 & E2 & L)]];[ncall E0 Hc|exfalso;refine(ncall_reach _ _ _ _ _ _ _ L Hc);vm_compute;reflexivity|].
assert(E2':evaluate(journal_guard,x1)=(None,x2))by(rewrite<-E2;f_equal;f_equal;vm_compute;reflexivity).
destruct(guard_has_room x1 x2 _ C1 ltac:(rewrite Gx1;exact Cap)E2')as(-> & n0 & N0 & Room).
change(w2n n0<journal_capacity)in Room.
apply lreach_dec_inv in L;destruct L as[[E0 _]|(v3 & Ev3 & _ & L)];[ncall E0 Hc|].
destruct(ld1 x1 _ v3 Ev3)as(ad & _ & ->).
assert(V3:exists bytes,Val(memory x1 ad)=ValWord bytes)by(destruct(memory x1 ad)as[w];exists w;reflexivity).
destruct V3 as(bytes & V3);rewrite V3 in L.
set(x3:=set_var(strlit "klen")(ValWord bytes)x1)in L.
apply lreach_deccall_inv in L;destruct L as[[E0 _]|(b4 & ls4 & rt4 & v4 & z4 & En4 & Run4 & _ & _ & L)];[ncall E0 Hc|].
pose proof En4 as(vs4 & A4 & Lk4 & _).
cbn[extra.OPT_MMAP eval]in A4;unfold x3 in A4;rewrite setv_here in A4;cbn in A4;injection A4 as <-.
unfold lookup_code in Lk4;change(code x3)with(code x1)in Lk4;rewrite C1,alloc_lookup_fields in Lk4.
destruct(_ && _)%bool in Lk4;[injection Lk4 as <- <- <-|discriminate Lk4].
set(c4:=set_locals(FEMPTY |++ list.ZIP(List.map fst[(strlit "n",One)],[ValWord bytes]))(dec_clock x3))in Run4.
assert(Hn:has_word c4(strlit "n")bytes)by(unfold has_word,c4;cbn[set_locals locals list.ZIP list.MAP List.map fst];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(heap_alloc_return c4 z4 bytes v4 C1 Hn Run4)as(p0 & Pp & Room4 & Lim4 & -> & Mem4 & G4).
change(FLOOKUP(globals x1)(strlit "heap_ptr")=Some(ValWord p0))in Pp;rewrite Gx1,Hp in Pp;injection Pp as <-.
set(stop:=heap_next hp bytes)in *.
specialize(Room4 Hi0).
set(x4:=set_var(strlit "kc")(ValWord hp)(set_locals(locals x3)z4))in L.
assert(C4:code x4=guest_table)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Run4)C1).
assert(Gx4:globals x4=globals s |+(strlit "heap_ptr",ValWord stop))by(change(globals z4=globals s |+(strlit "heap_ptr",ValWord stop));rewrite G4;change(globals x1 |+(strlit "heap_ptr",ValWord stop)=globals s |+(strlit "heap_ptr",ValWord stop));rewrite Gx1;reflexivity).
assert(Mx4:memory x4=memory s)by(change(memory z4=memory s);rewrite Mem4;exact Mx1).
destruct(evaluate_invariants _ _ _ _ Run4)as(D4 & _ & B4 & _).
apply lreach_seq_inv in L;destruct L as[[E0 _]|[L|(x5 & E5 & L)]];[ncall E0 Hc| |].
{ destruct(call_leaf _ _ _ _ _ L)as(E0 & _);ncall E0 Hc. }
assert(Lkc:eval x4(Var Local(strlit "kc"))=Some(ValWord hp))by(cbn[eval];unfold x4;lk;reflexivity).
assert(Lkl:eval x4(Var Local(strlit "klen"))=Some(ValWord(n2w(w2n bytes))))by(rewrite n2w_w2n;cbn[eval];unfold x4,x3;lk;reflexivity).
rewrite limit_val in Lim4,Hi0.
pose proof(copy_call_range x4 x5 _ _ _ hp(w2n bytes)C4 Lkc Lkl ltac:(change(dimword 64)with 18446744073709551616;lia)
ltac:(change(dimword 64)with 18446744073709551616;lia)E5)as W5.
assert(G5:globals x5=globals x4).
{ exact(Qz93.globals_check_sound _ copy_globals_env
(panLang.Call(Some(None,None))(strlit "memcpy")[Var Local(strlit "kc");Var Local(strlit "key");Var Local(strlit "klen")])eq_refl x4 x5 None C4 E5). }
destruct(evaluate_invariants _ _ _ _ E5)as(D5 & _ & B5 & _).
assert(C5:code x5=guest_table)by exact(eq_trans(evaluate_code_invariant _ _ _ _ E5)C4).
assert(Lt5:FLOOKUP(locals x5)(strlit "t")=Some(ValWord tab))
by(rewrite(kl _ _(strlit "t")_ E5 ltac:(vm_compute;reflexivity));unfold x4,x3,x1;lk;exact T).
assert(Lo5:FLOOKUP(locals x5)(strlit "old")=Some(panSem.RStruct[ValWord ox;ValWord oy]))
by(rewrite(kl _ _(strlit "old")_ E5 ltac:(vm_compute;reflexivity));unfold x4,x3,x1;lk;reflexivity).
assert(Lk5:FLOOKUP(locals x5)(strlit "kc")=Some(ValWord hp))
by(rewrite(kl _ _(strlit "kc")_ E5 ltac:(vm_compute;reflexivity));unfold x4;lk;reflexivity).
assert(Go:forall k,k<>strlit "heap_ptr" ->FLOOKUP(globals x5)k=FLOOKUP(globals s)k).
{ intros k Nk;rewrite G5,Gx4,FLOOKUP_UPDATE;destruct(decide _);[congruence|reflexivity]. }
assert(J5:FLOOKUP(globals x5)(strlit "journal")=Some(ValWord log))by(rewrite Go by(intro Q;vm_compute in Q;discriminate Q);exact J).
assert(N5:FLOOKUP(globals x5)(strlit "journal_n")=Some(ValWord n0))by(rewrite Go by(intro Q;vm_compute in Q;discriminate Q);rewrite<-Gx1;exact N0).
apply lreach_dec_inv in L;destruct L as[[E0 _]|(v6 & Ev6 & _ & L)];[ncall E0 Hc|].
pose proof(journal_slot_eval x5 log n0 J5 N5)as Es;change(eval x5 journal_slot_exp=Some v6)in Ev6;rewrite Es in Ev6;injection Ev6 as <-.
set(slot:=journal_slot log n0)in *.
set(x6:=set_var(strlit "r")(ValWord slot)x5)in L.
destruct(slot_bounds log n0 LogFit Room)as(SE & SH);fold slot in SE,SH.
assert(SL:w2n log<=w2n slot)by lia.
assert(I6:jinv x6 s tab ox hp slot log oy(globals x5)).
{ unfold jinv,x6;lk;split;[exact Lt5|split;[exact Lo5|split;[exact Lk5|split;[reflexivity|]]]].
split;[reflexivity|split;[exact C5|split;[exact(eq_trans D5(eq_trans D4 D1))|split;[exact(eq_trans B5(eq_trans B4 B1))|]]]].
intros a Low _;change(memory x5 a=memory s a);rewrite(W5 a(or_introl Low));rewrite Mx4;reflexivity. }
jst I6 L Hc x7 E7 0 SL SH LogFit.
jst I6 L Hc x8 E8 8 SL SH LogFit.
jst I6 L Hc x9 E9 16 SL SH LogFit.
jst I6 L Hc x10 E10 24 SL SH LogFit.
apply lreach_seq_inv in L;destruct L as[[E0 _]|[L|(xi & Ei & L)]];[ncall E0 Hc|apply lreach_leaf in L;[ncall L Hc|intros ? ? Hq;inversion Hq]|].
pose proof I6 as(Lt & _ & _ & _ & G & Cx & Dx & Bx & Mo).
assert(N10:FLOOKUP(globals x10)(strlit "journal_n")=Some(ValWord n0))by(rewrite G;exact N5).
pose proof(inc_eval x10 xi n0 N10 Ei)as ->.
apply lreach_seq_inv in L;destruct L as[[E0 _]|[L|(xr & _ & L)]];[ncall E0 Hc| |apply lreach_leaf in L;[ncall L Hc|intros ? ? Hq;inversion Hq]].
destruct(call_leaf _ _ _ _ _ L)as(_ & ->).
split;[exact Lt|split;[exact Mo|split;[exact Cx|exact(eq_trans Dx(proj2 M))]]].
Qed.
End Qz211c.

Module Qz211d.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qz211b Qz211c Qz5dc Qz3 Qz1 Qz2f4 Qz16f2 Qz16e4 Qzd57 Qz797 Qz1f07 Qz17 Qz654 Qz5dd Qz78e Qz31f Qz7e Qz1633 Qzd78 Qz15f7 Qzd6c Qz5 Qz67b Qz9fd Qz100d Qz1612 Qz162 Qz1c8 Qze55 Qze1d Qz4b.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Local Abbreviation js:=(function_body guestFn_jset).
Local Abbreviation hs:=(function_body guestFn_htab_set).

Lemma jset_heap_at_set {F}(s en:state 64 F)hp:
code s=guest_table ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->reached js s hs en ->
exists top,heap_ptr_at en top /\w2n hp<=w2n top<=w2n heap_limit.
Proof.
intros C H Lim At.
assert(Check:excludes_site mem_init_mark after_memory_init js=true)by(vm_compute;reflexivity).
refine(runtime_heap_floor js s (w2n hp) C _ setter_header index_set_heap_observer
ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) (ex_intro _ hp(conj H(conj(N.le_refl _)Lim))) _ _ At eq_refl).
intros p u args R Here.
pose proof(excluded_reach _ _ (proj1 permanent_sponge_checks) _ _ _ _ C Check R)as Absent.
destruct p;cbn[calls_here]in Here;try contradiction;destruct Here as[-> _];discriminate Absent.
Qed.

Theorem row_ordered_jset {F}(s:state 64 F)log hp r:
mapped s ->
heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->
FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) ->
truncate_row s hp r ->has_word s(strlit "t")(table_address r) ->
w2n log+journal_bytes<=w2n(table_address r) ->ordered_journal_updates js s log.
Proof.
intros M H Lim J Cap Tr T Floor.
split.
2:{ intros en At;destruct(journal_update_origin false true s en (proj1 M) At)as(Bad & _);discriminate. }
intros en At.
destruct(jset_heap_at_set s en hp (proj1 M) H Lim At)as(top & Pt & Grow & Max).
destruct(journal_update_origin false false s en(proj1 M)At)as(_ & site & y & args & ls & rt & L & Call & Enter & ->).
pose proof(row_segment_bounds s hp r (table_address r) 88 Tr (or_introl(conj eq_refl eq_refl)))as(_ & _ & End0).
destruct(jset_row_prefix s y log (table_address r) hp site args
M H Lim ltac:(pose proof(w2n_lt hp);lia) J Cap T L Call)as(Ty & Frame & My).
destruct(targ js s site y (update_name false) args (proj1 journal_targs) L Call)as(rest & ->).
pose proof(hfam_t_value y (update_name false)(strlit "t")rest _ ls rt ltac:(cbn;tauto)(proj1 My)Enter)as Tc.
assert(Te:has_word(set_locals ls(dec_clock y))(strlit "t")(table_address r)).
{ unfold has_word in *;rewrite Tc;exact Ty. }
pose proof(journal_before_linked_row s hp log r Tr Floor)as Apart.
assert(TrY:truncate_row y hp r).
{ eapply(truncate_row_segments s y hp r Tr (reached_domain _ _ _ _ (lreach_reached _ _ _ _ L))
(Qz797.reached_byte_order _ _ _ _ (lreach_reached _ _ _ _ L))).
intros b len a Seg W;pose proof(row_segment_bounds s hp r b len Tr Seg)as(_ & _ & End).
pose proof(Apart log journal_bytes b len(conj eq_refl eq_refl)Seg)as Gap.
unfold segment_apart in Gap;unfold contained_word in W;apply Frame;lia. }
destruct TrY as((Base & Width & Wide & Live) & Link).
assert(Ready:reusable_instance_ready y top r).
{ refine(conj Base(conj Width(conj Wide _))).
exact(reusable_contents_frame y y hp top _ _ _ (table_lanes r) _ Live Grow Width eq_refl eq_refl eq_refl (fun _ _ _ _ _=>eq_refl)). }
assert(TrE:truncate_row(set_locals ls(dec_clock y))top r)by(exact(truncate_row_data y (set_locals ls(dec_clock y)) top r eq_refl eq_refl eq_refl (conj Ready Link))).
destruct Enter as(vs & _ & Lookup & _);rewrite(proj1 My)in Lookup.
destruct(setter_lookup_words vs ls rt Lookup)as(_ & key & value & _ & _ & K & V).
exists top,r,key,value;refine(conj TrE(conj Pt(conj Max(conj Te(conj K(conj V(conj Floor _))))))).
lia.
Qed.
End Qz211d.

Module Qz211e.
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
Import Qz2a0 Qz3 Qz1 Qz2f4 Qz4d Qz43b Qz431 Qz1f07 Qz17 Qzc43 Qz63 Qz7e Qz50 Qz5 Qz70 Qz15fc Qz162 Qz4b.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Permutation.
Import lemmas.

Local Lemma alloc_no_update {F} writer(s en:state 64 F):
code s=guest_table ->reached(function_body guestFn_alloc)s(update_body writer)en ->False.
Proof.
intros C At.
assert(Check:forallb(excluded_entry(update_head writer)writer_family)(functions guestAst)=true)
by(destruct writer;vm_compute;reflexivity).
pose proof(excluded_reach _ _ Check (function_body guestFn_alloc) s _ _ C ltac:(destruct writer;vm_compute;reflexivity) At)as Bad.
destruct writer;discriminate Bad.
Qed.
Local Lemma alloc_continuation {F} writer(s en:state 64 F)k sh args q vs body ls rt val z:
code s=guest_table ->extra.OPT_MMAP(eval s)args=Some vs ->
lookup_code(code s)(strlit "alloc")vs=Some(body,(ls,rt)) ->
evaluate(body,set_locals ls(dec_clock s))=(Some(panSem.Return val),z) ->
reached(DecCall k sh(strlit "alloc")args q)s(update_body writer)en ->
reached q(set_var k val(set_locals(locals s)z))(update_body writer)en.
Proof.
intros C A L E R.
destruct(reach_first _ _ _ _ R)as[(Bad & _)|(a & u & Step & Rest)];[destruct writer;discriminate Bad|].
inversion Step;subst;match goal with H:Qz7e.entry_call _ _ _ _ _ _|-_=>destruct H as(ws & W & B & _) end;rewrite A in W;injection W as <-;rewrite L in B;injection B as <- <- _.
- unfold lookup_code in L;rewrite C,alloc_lookup_fields in L;destruct(_ && _)%bool in L;[injection L as <- _ _|discriminate L].
exfalso;eapply alloc_no_update;[|exact Rest];exact C.
- match goal with H:evaluate _=_|-_=>first[rewrite E in H;injection H as <- <-;exact Rest|rewrite H in E;injection E as -> ->;exact Rest]end.
Qed.
Lemma value_writer_prefix {F}(s t:state 64 F)hp ret:
mapped s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->evaluate(value_publication_tail,s)=(Some(panSem.Return ret),t) ->
exists en fin,mapped en /\locals en=locals s |+(strlit "v",ValWord hp) /\globals en=globals s |+(strlit "heap_ptr",ValWord(heap_next hp(n2w 32))) /\
w2n hp+32<=w2n(heap_next hp(n2w 32))<=w2n heap_limit /\memaddrs en=memaddrs s /\be en=be s /\
(forall x,w2n x<w2n hp ->memory en x=memory s x) /\evaluate(value_publication,en)=(None,fin) /\state_frame t=state_frame fin /\
(forall writer u,reached value_publication_tail s(update_body writer)u ->reached value_publication en(update_body writer)u).
Proof.
intros M H Fit Run;unfold value_publication_tail in Run.
destruct(returning_binding_state _ _ _ _ _ _ _ _ _ _ (reached_root _ s)Run)as(vs & body & ls & rt & val & z & last & Args & Look & _ & Call & _ & Body & ->).
assert(Route:forall writer u,reached value_publication_tail s(update_body writer)u -> reached (Seq value_store(Seq value_publication(panLang.Return(panLang.Const(n2w 0))))) (set_var(strlit "v")val(set_locals(locals s)z))(update_body writer)u).
{ intros writer u At;exact(alloc_continuation writer s u _ _ _ _ _ _ _ _ _ _ (proj1 M)Args Look Call At). }
injection Args as <-.
unfold lookup_code in Look;rewrite(proj1 M),alloc_lookup_fields in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?a)=_=>set(entry:=a)in Call end.
destruct(heap_alloc_return entry z (n2w 32) val(proj1 M)eq_refl Call)as(p & P & Room & Limit & -> & Mem & G).
change(heap_ptr_at s p)in P;unfold heap_ptr_at in H,P;rewrite H in P;injection P as <-.
lazymatch type of Body with evaluate(_,?a)=_=>set(b:=a)in Body end.
destruct(returning_sequence value_store _ _ _ _ eq_refl Body)as(en & Store & Rest).
destruct(returning_sequence value_publication _ _ _ _ eq_refl Rest)as(fin & Write & End).
rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;injection End as _ <-.
assert(Mb:mapped b)by(exact(mapped_preserved _ _ _ _ Call M)).
assert(V:has_word b(strlit "v")hp)by(unfold b,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(store_keeps_bindings _ _ _ _ Store)as(L & Gl).
destruct(evaluate_invariants _ _ _ _ Store)as(D & _ & Byte & _);destruct(evaluate_invariants _ _ _ _ Call)as(D' & _ & Byte' & _).
exists en,fin;split;[exact(mapped_preserved _ _ _ _ Store Mb)|split;[exact L|split;[exact(eq_trans Gl G)|]]].
split;[exact(conj(Room Fit)Limit)|split;[exact(eq_trans D D')|split;[exact(eq_trans Byte Byte')|]]].
split;[intros x Low;rewrite(store_above b en (Var Local(strlit "v")) (Var Local(strlit "value")) hp (w2n hp)Mb V (N.le_refl _) Store x Low);change(memory z x=memory s x);rewrite Mem;reflexivity|].
split;[exact Write|split;[reflexivity|]].
intros writer u At.
destruct(reach_first _ _ _ _ (Route writer u At))as[(Bad & _)|(p & a & Step & Deep)];[destruct writer;discriminate Bad|].
inversion Step;subst.
- destruct(reach_first _ _ _ _ Deep)as[(Bad & _)|(q & c & S & _)];[destruct writer;discriminate Bad|inversion S].
- unfold b in Store;assert(en=a)by congruence;subst a.
destruct(reach_first _ _ _ _ Deep)as[(Bad & _)|(q & c & S & Dp)];[destruct writer;discriminate Bad|].
inversion S;subst;[exact Dp|].
destruct(reach_first _ _ _ _ Dp)as[(Bad & _)|(w & d & Z & _)];[destruct writer;discriminate Bad|inversion Z].
Qed.
End Qz211e.

Module Qz211f.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import alignment.
Import extra.
Import Qz211d Qz211e Qz3 Qz1 Qzd57 Qz431 Qz1f07 Qz17 Qz15fb Qz7e Qz1633 Qzd78 Qz15f7 Qzd6c Qz5 Qz67b Qz9fd Qz15fc Qz162 Qze55 Qze1d Qz4b.
Open Scope N_scope.

Local Opaque evaluate guest_table guestAst.
Local Abbreviation js:=(function_body guestFn_jset).

Lemma named_update_origin {F} writer(s u:state 64 F)r value key target query val:
mapped s ->has_word s target(table_address r) ->has_word s query key ->has_word s val value ->
reached(named_jset target query val)s(update_body writer)u ->
exists ls,has_word(set_locals ls(dec_clock s))(strlit "t")(table_address r) /\
reached js(set_locals ls(dec_clock s))(update_body writer)u.
Proof.
intros M T K V Run.
destruct(reach_first _ _ _ _ Run)as[(Bad & _)|(a & b & Step & Rest)];[destruct writer;discriminate Bad|].
inversion Step;subst;match goal with H:Qz7e.entry_call _ _ _ _ _ _|-_=>destruct H as(vs & Args & Lookup & _)end.
cbn[extra.OPT_MMAP eval]in Args;unfold has_word in T,K,V;rewrite T,K,V in Args;injection Args as <-.
unfold lookup_code in Lookup;rewrite(proj1 M)in Lookup.
assert(D:FLOOKUP guest_table(strlit "jset")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(js,One)))by(vm_compute;reflexivity).
rewrite D in Lookup;destruct(_ && _)%bool in Lookup;[injection Lookup as <- <- _|discriminate Lookup].
eexists;split;[|exact Rest];reflexivity.
Qed.

Theorem value_ordered {F}(s t:state 64 F)log hp r addr ret:
mapped s ->
heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->
FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) ->
truncate_row s hp r ->has_word s(strlit "inner")(table_address r) ->has_word s(strlit "key")addr ->
w2n log+journal_bytes<=w2n(table_address r) ->
evaluate(value_publication_tail,s)=(Some(panSem.Return ret),t) ->
ordered_journal_updates value_publication_tail s log.
Proof.
intros M H Fit J Cap Tr T K Floor Run.
destruct(value_writer_prefix s t hp ret M H Fit Run)as(y & fin & My & Loc & G & Span & Dom & Byte & Old & _ & _ & Route).
set(top:=heap_next hp(n2w 32))in *.
assert(Hy:heap_ptr_at y top)by(unfold heap_ptr_at;rewrite G,FLOOKUP_UPDATE;reflexivity).
assert(TrY:truncate_row y hp r).
{ refine(truncate_row_segments s y hp r Tr Dom Byte _).
intros b len x Seg W;pose proof(row_segment_bounds s hp r b len Tr Seg)as(_ & _ & End).
unfold contained_word in W;apply Old;lia. }
destruct TrY as((Base & Width & Wide & Live) & Link).
assert(Ready:reusable_instance_ready y top r).
{ refine(conj Base(conj Width(conj Wide _))).
exact(reusable_contents_frame y y hp top _ _ _ (table_lanes r) _ Live ltac:(lia) Width eq_refl eq_refl eq_refl (fun _ _ _ _ _=>eq_refl)). }
assert(P:forall ls,has_word(set_locals ls(dec_clock y))(strlit "t")(table_address r) ->
ordered_journal_updates js(set_locals ls(dec_clock y))log).
{ intros ls Te;refine(row_ordered_jset (set_locals ls(dec_clock y)) log top r My Hy (proj2 Span) _ _
(truncate_row_data y (set_locals ls(dec_clock y)) top r eq_refl eq_refl eq_refl(conj Ready Link))Te Floor).
- change(FLOOKUP(globals y)(strlit "journal")=Some(ValWord log));rewrite G,FLOOKUP_UPDATE;exact J.
- change(FLOOKUP(globals y)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)));rewrite G,FLOOKUP_UPDATE;exact Cap. }
assert(Origin:forall writer u,reached value_publication_tail s(update_body writer)u ->
exists ls,has_word(set_locals ls(dec_clock y))(strlit "t")(table_address r) /\
reached js(set_locals ls(dec_clock y))(update_body writer)u).
{ intros writer u At;refine(named_update_origin writer y u r hp addr (strlit "inner")(strlit "key")(strlit "v") My _ _ _ (Route writer u At));
unfold has_word;rewrite Loc,FLOOKUP_UPDATE;[exact T|exact K|reflexivity]. }
split;intros u At.
- destruct(Origin false u At)as(ls & Te & Deep);exact(proj1(P ls Te)u Deep).
- destruct(Origin true u At)as(ls & Te & Deep);exact(proj2(P ls Te)u Deep).
Qed.
End Qz211f.

Module Qz2120.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import alignment.
Import extra.
Import Qz2a0 Qz211f Qz1 Qzd57 Qz431 Qz1f07 Qz17 Qz60 Qz7e Qz1633 Qz5 Qz9fd Qz1605 Qz15fc Qz162 Qze1d Qz4b.
Open Scope N_scope.

Local Opaque evaluate guest_table guestAst.


Theorem hit_ordered {F}(s t:state 64 F)log hp r addr ret:
mapped s ->
heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->
FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) ->
truncate_row s hp r ->FLOOKUP(locals s)(strlit "m")=Some(panSem.RStruct[ValWord(n2w 1);ValWord(table_address r)]) ->has_word s(strlit "key")addr ->
w2n log+journal_bytes<=w2n(table_address r) ->
evaluate(storage_selection_and_write,s)=(Some(panSem.Return ret),t) ->
ordered_journal_updates storage_selection_and_write s log.
Proof.
intros M H Fit J Cap Tr Pair K Floor Run.
destruct(returning_sequence storage_selection _ s t ret eq_refl Run)as(u & Sel & Tail).
assert(Route:forall writer x,reached storage_selection_and_write s(update_body writer)x ->
reached value_publication_tail u(update_body writer)x).
{ intros writer x At.
destruct(reach_first _ _ _ _ At)as[(Bad & _)|(a & b & Step & Rest)];[destruct writer;discriminate Bad|].
inversion Step;subst.
- destruct(reach_first _ _ _ _ Rest)as[(Bad & _)|(p & c & S & D)];[destruct writer;discriminate Bad|].
inversion S;subst.
match goal with W:eval _ _=Some(ValWord ?v)|-_=>cbn[storage_selection_guard eval]in W;rewrite Pair in W;
change(Some(ValWord(n2w 0))=Some(ValWord v))in W;injection W as <- end.
change(reached(Assign Local(strlit "inner")(RField 1(Var Local(strlit "m"))))c(update_body writer)x)in D.
destruct(reach_first _ _ _ _ D)as[(Bad & _)|(q & d & Z & _)];[destruct writer;discriminate Bad|inversion Z].
- assert(b=u)by congruence;subst b;exact Rest. }
unfold storage_selection in Sel;rewrite evaluate_eqn in Sel;cbn[storage_selection_guard evaluate_body eval]in Sel;rewrite Pair in Sel.
change(evaluate(Assign Local(strlit "inner")(RField 1(Var Local(strlit "m"))),s)=(None,u))in Sel.
destruct(assignment_state _ _ _ _ Sel)as(value & E & ->);cbn[eval]in E;rewrite Pair in E.
change(Some(ValWord(table_address r))=Some value)in E;injection E as <-.
set(u:=set_var(strlit "inner")(ValWord(table_address r))s)in *.
assert(T:has_word u(strlit "inner")(table_address r))by(unfold u,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Ku:has_word u(strlit "key")addr)by(unfold u,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact K).
destruct(value_ordered u t log hp r addr ret M H Fit J Cap
(truncate_row_data s u hp r eq_refl eq_refl eq_refl Tr) T Ku Floor Tail)as(Sets & Deletes).
split;intros x At;[exact(Sets x(Route false x At))|exact(Deletes x(Route true x At))].
Qed.
End Qz2120.

Module Qz2121.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import alignment.
Import panProps.
Import Parameters.
Import Qz2a0 Qz2116 Qz2118 Qzd59 Qz3 Qz2f5 Qz1 Qz99a Qzd57 Qz17 Qz1609 Qzd6c Qz5 Qz67b Qz9fd Qz1605 Qz15db Qz162 Qze1d Qz4b.
Open Scope N_scope.

Local Opaque evaluate guest_table guestAst.
Local Abbreviation js:=(function_body guestFn_jset).


Theorem miss_group {F}(s t:state 64 F)hp log target key valuekey ret owns peers:
mapped s ->heap_ptr_at s hp ->sourceBase<=w2n hp ->aligned 3 hp ->w2n hp<=w2n heap_limit ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->
FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) ->
truncate_row s hp target ->storage_query_at s hp target key ->
has_word s(strlit "outer")(table_address target) ->has_word s(strlit "addr")key ->
reusable_instance_group s hp owns(target::peers) ->
(forall q,List.In q peers ->table_address target<>table_address q) ->
(forall b len,owns b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n hp) ->
owns log journal_bytes ->has_word s(strlit "key")valuekey ->
eval s storage_selection_guard=Some(ValWord(n2w 1)) ->
evaluate(storage_selection_and_write,s)=(Some(panSem.Return ret),t) ->
exists top row src,heap_ptr_at t top /\aligned 3 top /\w2n hp+88<=w2n top<=w2n heap_limit /\
table_address row=table_address target /\table_bytes row=table_bytes target /\
table_address src=hp /\table_bytes src=32 /\truncate_row t top src /\
reusable_instance_group t top owns(src::row::peers) /\
(forall q,List.In q(row::peers) ->table_address src<>table_address q) /\
(forall b len a,owns b len ->segment_apart b len log journal_bytes ->contained_word b len a ->
memory t a=memory s a) /\
(forall q b len a,List.In q peers ->instance_segments q b len ->contained_word b len a ->
memory t a=memory s a).
Proof.
intros M H Base Al Fit J Cap Tr Q T K Group Ne Bounds Log KV Guard Run.
destruct(returning_sequence storage_selection _ s t ret eq_refl Run)as(u & Sel & Tail).
unfold storage_selection in Sel;rewrite evaluate_eqn in Sel;cbn[evaluate_body]in Sel;rewrite Guard in Sel;change(evaluate(storage_write_miss,s)=(None,u))in Sel.
destruct(outer_group s u hp log target key owns peers M H Base Al Fit J Cap Tr Q T K Group Ne Bounds Log Sel)
as(h & row & src & Ptr & A & Grow & Id & Width & Addr & Size & Ready & Empty & Name & Loc & Gu & Nu & Keep & Rest).
assert(Stable:forall k,fixed_journal_global k ->keeps_key k after_init_name storage_write_miss=true ->FLOOKUP(globals u)k=FLOOKUP(globals s)k).
{ intros k (_ & Table) Checked;exact(run_keeps_key _ _ Table (_,s)(proj1 M) Checked _ _ Sel). }
destruct journal_globals_fixed as(Jf & Cf).
destruct(value_group u t h log src valuekey ret owns (row::peers) (mapped_preserved _ _ _ _ Sel M) Ptr (proj2 Grow)
ltac:(rewrite(Stable _ Jf eq_refl);exact J)ltac:(rewrite(Stable _ Cf eq_refl);exact Cap)
Ready (or_introl Empty) Name ltac:(unfold has_word;rewrite Loc by discriminate;exact KV) Gu Nu
ltac:(intros b len O;specialize(Bounds _ _ O);lia) Log Tail)
as(top & updated & Pt & At & Span & Eq & W & Rt & Gt & Keep' & Rest').
exists top,row,updated;split;[exact Pt|split;[exact At|split;[lia|split;[exact Id|split;[exact Width|]]]]].
split;[exact(eq_trans Eq Addr)|split;[exact(eq_trans W Size)|split;[exact Rt|split;[exact Gt|]]]].
split;[rewrite Eq;exact Nu|split].
- intros b len a O Gap Cell;exact(eq_trans(Keep' b len a O Gap Cell)(Keep b len a O Gap Cell)).
- intros q b len a I Seg Cell;exact(eq_trans(Rest' q b len a(or_intror I)Seg Cell)(Rest q b len a I Seg Cell)).
Qed.
End Qz2121.

Module Qz2122.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qz1a55 Qz1a6b Qz1d6e Qzd62 Qz1 Qz1a85 Qz15e6 Qzd57 Qz1614 Qz260 Qz1622 Qz1639 Qz17 Qz191d Qz50 Qz1607 Qz1618 Qz15f1 Qz1640 Qz9fd Qz1619 Qz1606 Qz1605.
Import Qz2110.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate.

(* Keep the directory witnesses that own this particular lookup result. *)
Definition selected_storage {F}(en:state 64 F) tx (floor:word 64) log kb address lo items hp outer registry count:=
FLOOKUP(globals en)journal_key=Some(ValWord count) /\
w2n floor<=w2n hp /\table_address outer=address /\
transaction_storage_directory en tx hp log kb outer registry /\
journal_targets en log(w2n count)(known_journal_table en tx address registry) /\
retained_journal_pointers en log(w2n count)outer registry /\
retained_journal_keys en log(w2n count)hp outer /\inner_key_history en tx log(w2n count)hp registry /\
pointer_floor lo registry /\
(forall ptr,registered_storage_table registry ptr ->exists q,List.In q items /\table_address q=ptr) /\
(eval en storage_selection_guard=Some(ValWord(n2w 1)) \/exists src,List.In src registry /\table_bytes src=32 /\
FLOOKUP(locals en)(strlit "m")=Some(panSem.RStruct[ValWord(n2w 1);ValWord(table_address src)])).

Theorem sstore_selection {F}(head s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first prior kb address lo items target ret:
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let R:=fun x=>floored_rows x bs pl rows n bo arr tx prior log kb address (BuilderKeyBuffer buf) msg fence first lo items in
mapped s ->G s ->R s ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
has_word s(strlit "addr")target ->has_word s(strlit "key")kb ->has_word s(strlit "outer")address ->
evaluate(initial_inner_lookup,s)=(Some(panSem.Return ret),t) ->
exists en fin hp outer registry count,(four_word_value s ->four_word_value en) /\state_frame en=state_frame s /\mapped en /\G en /\R en /\has_word en(strlit "addr")target /\
has_word en(strlit "key")kb /\has_word en(strlit "outer")address /\
selected_storage en tx prior log kb address lo items hp outer registry count /\
evaluate(storage_selection_and_write,en)=(Some(panSem.Return ret),fin) /\state_frame t=state_frame fin.
Proof.
intros G R M Gs Rs Before After Addr Key Table Run.
pose proof Rs as(reg & (count & Count & Cap & (hp & outer & registry & Eq & Grow & Id & Live & Ptr & Keys & Inner)
& Targets & _ & _ & _ & Cover) & Low).
subst address.
pose proof Live as(_ & _ & _ & _ & _ & _ & _ & _ & (Row & _) & Owned).
destruct(registered_storage_lookup s t hp outer registry target ret M Row Owned Table Addr Run)
as(en & fin & Frame & Exit & Loc & Body & Choice).
exists en,fin,hp,outer,registry,count;split.
{ intros Width value Read;apply Width;rewrite Loc in Read by discriminate;exact Read. }
split;[exact Frame|].
split;[change(mapped(state_frame en));now rewrite Frame|].
split;[exact(beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop s en Frame Gs)|].
split;[exact(rows_frame_step s en bs pl rows n bo arr tx prior log kb (table_address outer) (BuilderKeyBuffer buf) msg fence first lo items Before After Frame Rs)|].
split;[unfold has_word;rewrite Loc by discriminate;exact Addr|].
split;[unfold has_word;rewrite Loc by discriminate;exact Key|].
split;[unfold has_word;rewrite Loc by discriminate;exact Table|].
split;[|exact(conj Body Exit)].
unfold selected_storage.
assert(J:journal_targets s log(w2n count)(known_journal_table s tx (table_address outer) registry)).
{ intros i I;destruct(Targets i I)as(tab & key & old & A & B & C & T).
exists tab,key,old;refine(conj A(conj B(conj C _))).
destruct T as[T|[T|T]];[now left|right;now left|right;right;exact(proj2(Eq tab)T)]. }
refine(conj _ (conj Grow(conj eq_refl(conj _(conj _(conj _(conj _(conj _(conj _(conj _ Choice)))))))))).
- rewrite(f_equal (@globals 64 _) Frame:globals en=globals s);exact Count.
- exact(transaction_directory_same_frame s en tx hp log kb outer registry Frame Live).
- change(journal_targets(state_frame en)log(w2n count)(known_journal_table(state_frame en)tx(table_address outer)registry));rewrite Frame;exact J.
- change(retained_journal_pointers(state_frame en)log(w2n count)outer registry);rewrite Frame;exact Ptr.
- change(retained_journal_keys(state_frame en)log(w2n count)hp outer);rewrite Frame;exact Keys.
- change(inner_key_history(state_frame en)tx log(w2n count)hp registry);rewrite Frame;exact Inner.
- intros p H;exact(Low p(proj1(Eq p)H)).
- intros p H;exact(Cover p(proj1(Eq p)H)).
Qed.
End Qz2122.

Module Qz2123.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import alignment.
Import extra.
Import panProps.
Import Qz211d Qz211f Qz3 Qz1 Qz2f4 Qz16ea Qzd57 Qz1614 Qz6ae Qz431 Qz1f07 Qz17 Qz15d4 Qz7e Qz1633 Qzd78 Qz15f7 Qzd6c Qz5 Qz67b Qz9fd Qz15db Qze55 Qze1d.
Open Scope N_scope.

Local Opaque evaluate guest_table guestAst.
Local Abbreviation js:=(function_body guestFn_jset).


Lemma constructor_no_writer {F} writer(s u:state 64 F):
code s=guest_table ->reached storage_constructor_stmt s(update_body writer)u ->False.
Proof.
intros C At.
assert(Check:forallb(excluded_entry(update_head writer)field_constructors)(functions guestAst)=true)
by(destruct writer;vm_compute;reflexivity).
pose proof(excluded_reach _ _ Check storage_constructor_stmt s _ _ C ltac:(destruct writer;vm_compute;reflexivity) At)as Bad.
destruct writer;discriminate Bad.
Qed.

Theorem outer_ordered {F}(s t:state 64 F)tx hp log buf r prior addr:
mapped s ->transaction_storage_directory s tx hp log buf r prior ->
has_word s(strlit "outer")(table_address r) ->has_word s(strlit "addr")addr ->
evaluate(storage_write_miss,s)=(None,t) ->
ordered_journal_updates storage_write_miss s log /\
(forall k,k<>strlit "inner" ->FLOOKUP(locals t)k=FLOOKUP(locals s)k).
Proof.
intros M (_ & _ & Base0 & Al & H & Fit & J & Cap & (Tr & Floor & _) & _) T K Run.
unfold storage_write_miss in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(storage_constructor_stmt,s))as[[res|]y]eqn:Alloc in Run;[discriminate Run|].
destruct(named_inner_group s y(strlit "inner")hp (fun _ _=>False) [] M H Base0 Fit Al ltac:(split;intros;contradiction) ltac:(intros b size Falsity;contradiction) Alloc)
as(Loc & G & Old & top & src & Hy & Align & Span & Name & _).
pose proof(mapped_preserved _ _ _ _ Alloc M)as My.
destruct(evaluate_invariants _ _ _ _ Alloc)as(Dom & _ & Byte & _).
assert(Route:forall writer u,reached storage_write_miss s(update_body writer)u ->
reached storage_outer_publication y(update_body writer)u).
{ intros writer u At.
destruct(reach_first _ _ _ _ At)as[(Bad & _)|(a & b & Step & Rest)];[destruct writer;discriminate Bad|].
inversion Step;subst.
- exfalso;exact(constructor_no_writer writer _ _ (proj1 M) Rest).
- assert(b=y)by congruence;subst b;exact Rest. }
split.
2:{ intros k Ne;rewrite(kl _ _ k _ Run ltac:(vm_compute;reflexivity));exact(Loc k Ne). }
assert(TrY:truncate_row y hp r).
{ refine(truncate_row_segments s y hp r Tr Dom Byte _).
intros b len x Seg W;pose proof(row_segment_bounds s hp r b len Tr Seg)as(_ & _ & End).
unfold contained_word in W;apply Old;lia. }
destruct TrY as((Base & Width & Wide & Live) & Link).
assert(Ready:reusable_instance_ready y top r).
{ refine(conj Base(conj Width(conj Wide _))).
exact(reusable_contents_frame y y hp top _ _ _ (table_lanes r) _ Live ltac:(lia) Width eq_refl eq_refl eq_refl (fun _ _ _ _ _=>eq_refl)). }
assert(P:forall ls,has_word(set_locals ls(dec_clock y))(strlit "t")(table_address r) ->
ordered_journal_updates js(set_locals ls(dec_clock y))log).
{ intros ls Te;refine(row_ordered_jset (set_locals ls(dec_clock y)) log top r My Hy (proj2 Span) _ _
(truncate_row_data y (set_locals ls(dec_clock y)) top r eq_refl eq_refl eq_refl(conj Ready Link))Te Floor).
- change(FLOOKUP(globals y)(strlit "journal")=Some(ValWord log));rewrite G by(cbn;tauto);exact J.
- change(FLOOKUP(globals y)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)));rewrite G by(cbn;tauto);exact Cap. }
assert(Origin:forall writer u,reached storage_write_miss s(update_body writer)u ->
exists ls,has_word(set_locals ls(dec_clock y))(strlit "t")(table_address r) /\
reached js(set_locals ls(dec_clock y))(update_body writer)u).
{ intros writer u At;refine(named_update_origin writer y u r hp addr (strlit "outer")(strlit "addr")(strlit "inner") My _ _ Name (Route writer u At));
unfold has_word;rewrite Loc by discriminate;[exact T|exact K]. }
split;intros u At.
- destruct(Origin false u At)as(ls & Te & Deep);exact(proj1(P ls Te)u Deep).
- destruct(Origin true u At)as(ls & Te & Deep);exact(proj2(P ls Te)u Deep).
Qed.
End Qz2123.

Module Qz2124.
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
Open Scope N_scope.
Local Opaque evaluate guest_table.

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
Import Qz15e6 Qzf11 Qze20 Qz15f9 Qz15ef Qz679 Qze1e Qz15de.
Import Qz15fa Qz15f0 Qze55 Qz15ee Qz657 Qz40a Qz2ff.
Import Qz160e Qz15fb.
Import Qz15d4.
Import Qz160f Qz1604 Qz1610 Qzd59 Qz2f5 Qz99a.
Theorem register_storage_miss_layout {F}(s t:state 64 F)hp log outer prior key owns peers:
let a:=table_arrays_at outer in let bits:=(n2w(table_bytes outer)*n2w 8)%w in
sourceBase<=w2n hp ->aligned 3 hp ->reusable_instance_group s hp owns(outer::peers) ->(forall b n,owns b n ->w2n b+n<=w2n hp) ->
truncate_row s hp outer ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->w2n log+journal_bytes<=dimword 64 ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) ->
owns log journal_bytes ->
(root_known_empty s(table_address outer) \/resident_table_query(table_address outer)hp(array_keys a)(array_nodes a)(array_order a)(array_capacity a)(table_stride outer)key(table_bytes outer)) ->
mapped s ->has_word s(strlit "outer")(table_address outer) ->has_word s(strlit "addr")key ->
owned_terminal_table s(table_address outer)bits(registered_storage_table prior) ->
evaluate(storage_write_miss,s)=(None,t) ->
exists top row src,table_address src=hp /\table_bytes src=32 /\heap_ptr_at t top /\aligned 3 top /\w2n hp+88<=w2n top<=w2n heap_limit /\table_address row=table_address outer /\
truncate_row t top row /\owned_terminal_table t(table_address row)bits(registered_storage_table(src::prior)) /\indexed_inner_values t row(src::prior) /\table_bytes row=table_bytes outer /\truncate_row t top src /\root_known_empty t(table_address src) /\
apart_from(fun b n=>b=log /\n=journal_bytes)row /\apart_from(fun b n=>b=log /\n=journal_bytes)src /\apart_from(instance_segments row)src /\
has_word t(strlit "inner")(table_address src) /\(forall k,k<>strlit "inner" ->FLOOKUP(locals t)k=FLOOKUP(locals s)k).
Proof.
intros a bits Base Al Group Bounds Row H Fit Bound J Cap Log Query M T K Owned Run.
unfold storage_write_miss in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(storage_constructor_stmt,s))as[[res|]mid]eqn:Alloc in Run;[discriminate Run|].
destruct(named_inner_group s mid(strlit "inner")hp owns _ M H Base Fit Al Group Bounds Alloc)
as(Loc & G & Keep & next & src & Ptr & A & Grow & Name & Addr & Width & _ & Ready & Others & Peers).
destruct(evaluate_invariants _ _ _ _ Alloc)as(Dom & _ & Byte & _).
assert(Old:forall b n x,instance_segments outer b n ->contained_word b n x ->memory mid x=memory s x).
{ intros b n x Seg Cell;apply Keep;pose proof(row_segments_below s hp outer b n Row Seg);unfold contained_word in Cell;lia. }
assert(Q:root_known_empty mid(table_address outer) \/resident_table_query(table_address outer)next(array_keys a)(array_nodes a)(array_order a)(array_capacity a)(table_stride outer)key(table_bytes outer)).
{ destruct Query as[Z|Q].
- left;unfold root_known_empty,gas_cell in *;rewrite(Old(table_address outer)88);[exact Z|left;auto|].
pose proof(row_segments_below s hp outer (table_address outer)88 Row(or_introl(conj eq_refl eq_refl)));unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
- right;destruct Q as(Allocated & Fit' & Disjoint);split;[intros x I;destruct(Allocated x I);split;[lia|assumption]|split;[lia|exact Disjoint]]. }
assert(Outside:apart_from(fun b n=>b=log /\n=journal_bytes)outer).
{ intros b n c k [-> ->] D;exact(proj2(proj1 Group outer(or_introl eq_refl))_ _ _ _ Log D). }
assert(Inside:apart_from(fun b n=>b=log /\n=journal_bytes)src).
{ intros b n c k [-> ->] D;exact(proj2(proj1 Peers src(or_introl eq_refl))_ _ _ _ Log D). }
assert(Z:leaf_table_slot mid(table_address src)24(n2w 0))by(rewrite Addr;exact(named_inner_constructor_count s mid(strlit "inner")hp M H Base Fit Al Alloc)).
destruct(empty_storage_registry mid next src Ready Z)as(Src & Empty & _).
assert(Apart:apart_from(instance_segments src)outer).
{ apply(proj2 Peers outer src);[right;left;reflexivity|left;reflexivity|rewrite Addr;exact(Others outer(or_introl eq_refl))]. }
destruct(registered_publication_frames_peer mid t next log outer src prior key
(raise_row_bound mid hp next outer(truncate_row_segments s mid hp outer Row Dom Byte Old)ltac:(lia))
Ptr(proj2 Grow)Bound ltac:(rewrite G by(cbn;tauto);exact J)ltac:(rewrite G by(cbn;tauto);exact Cap)
Outside Q(mapped_preserved _ _ _ _ Alloc M)ltac:(unfold has_word;rewrite Loc by discriminate;exact T)
ltac:(unfold has_word;rewrite Loc by discriminate;exact K)ltac:(rewrite Addr;exact Name)Src Empty Apart Inside ltac:(pose proof(Bounds _ _ Log);lia)Width
(owned_terminal_segments s mid hp outer _ _ Row Dom Old Owned)Run)as(top & row & P & Align & Size & Id & R & O & I & W & Linked & E & Out & Pair).
destruct(returning_local_call mid t None _ _ Run)as(fn & ls & rt & rv & fin & _ & _ & _ & Locals).
exists top,row,src;refine(conj Addr(conj Width(conj P(conj Align(conj _(conj Id(conj R(conj O(conj I(conj W(conj Linked(conj E(conj Out(conj Inside(conj Pair _)))))))))))))));[lia|].
split;[unfold has_word;rewrite Locals,Addr;exact Name|intros k Ne;rewrite Locals;apply Loc;exact Ne].
Qed.
End Qz2124.

Module Qz2125.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import alignment.
Import extra.
Import panProps.
Import Qz2a0 Qz2123 Qz211f Qzd59 Qz3 Qz2f5 Qz1 Qz99a Qzd57 Qz1614 Qz431 Qz1f07 Qz17 Qz7e Qz1633 Qz1609 Qz15f7 Qzd6c Qz5 Qz9fd Qz1612 Qz1605 Qz2124 Qz15db Qz15fc.
Open Scope N_scope.

Local Opaque evaluate guest_table guestAst.
Local Abbreviation js:=(function_body guestFn_jset).



Theorem miss_ordered {F}(s t:state 64 F)tx hp log buf r prior addr key ret:
mapped s ->transaction_storage_directory s tx hp log buf r prior ->
has_word s(strlit "outer")(table_address r) ->has_word s(strlit "addr")addr ->
storage_query_at s hp r addr ->has_word s(strlit "key")key ->
eval s storage_selection_guard=Some(ValWord(n2w 1)) ->
evaluate(storage_selection_and_write,s)=(Some(panSem.Return ret),t) ->
ordered_journal_updates storage_selection_and_write s log.
Proof.
intros M Dir T K Query KV Guard Run.
destruct(returning_sequence storage_selection _ s t ret eq_refl Run)as(u & Sel & Tail).
assert(Route:forall writer x,reached storage_selection_and_write s(update_body writer)x ->
reached storage_write_miss s(update_body writer)x \/ reached value_publication_tail u(update_body writer)x).
{ intros writer x At.
destruct(reach_first _ _ _ _ At)as[(Bad & _)|(a & b & Step & Rest)];[destruct writer;discriminate Bad|].
inversion Step;subst.
- left;destruct(reach_first _ _ _ _ Rest)as[(Bad & _)|(p & c & S & D)];[destruct writer;discriminate Bad|].
inversion S;subst.
match goal with W:eval _ _=Some(ValWord _)|-_=>rewrite Guard in W;injection W as <- end.
exact D.
- assert(b=u)by congruence;subst b;right;exact Rest. }
unfold storage_selection in Sel;rewrite evaluate_eqn in Sel;cbn[evaluate_body]in Sel;rewrite Guard in Sel;change(evaluate(storage_write_miss,s)=(None,u))in Sel.
destruct(outer_ordered s u tx hp log buf r prior addr M Dir T K Sel)as((Sets & Dels) & Loc).
destruct Dir as(_ & _ & Base & Al & H & Fit & J & Cap & (R & L & _) & O).
pose proof(row_segment_bounds s hp r _ _ R(or_introl(conj eq_refl eq_refl)))as(_ & _ & Header).
set(P:=fun (b:word 64)(n:N)=>b=log /\n=journal_bytes).
assert(G:reusable_instance_group s hp P[r]).
{ split;[intros q [<-|[]];exact(conj(proj1 R)(journal_before_linked_row s hp log r R L))|intros q p [<-|[]][<-|[]];congruence]. }
destruct(register_storage_miss_layout s u hp log r prior addr P [] Base Al G ltac:(intros c len [-> ->];lia)
R H Fit ltac:(pose proof(w2n_lt hp);lia) J Cap (conj eq_refl eq_refl) Query M T K O Sel)
as(top & row & src & Created & _ & Ptr & _ & Grow & _ & _ & _ & _ & _ & Ready & _ & _ & _ & _ & Name & _).
assert(Stable:forall k,fixed_journal_global k ->keeps_key k after_init_name storage_write_miss=true ->FLOOKUP(globals u)k=FLOOKUP(globals s)k).
{ intros k (_ & Table) Checked;exact(run_keeps_key _ _ Table (_,s)(proj1 M) Checked _ _ Sel). }
destruct journal_globals_fixed as(Jf & Cf).
destruct(value_ordered u t log top src key ret (mapped_preserved _ _ _ _ Sel M) Ptr (proj2 Grow)
ltac:(rewrite(Stable _ Jf eq_refl);exact J)ltac:(rewrite(Stable _ Cf eq_refl);exact Cap)
Ready Name ltac:(unfold has_word;rewrite Loc by discriminate;exact KV) ltac:(rewrite Created;lia) Tail)as(VS & VD).
split;intros x At.
- destruct(Route false x At)as[A|A];[exact(Sets x A)|exact(VS x A)].
- destruct(Route true x At)as[A|A];[exact(Dels x A)|exact(VD x A)].
Qed.
End Qz2125.

Module Qz2126.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qz1a55 Qz1a6b Qz1d6e Qzd62 Qz1 Qz1a85 Qz15e6 Qzd57 Qz1614 Qz260 Qz1622 Qz1639 Qz17 Qz191d Qz50 Qz1607 Qz1618 Qz15f1 Qz1640 Qz9fd Qz1606 Qz1605 Qz2122 Qz46 Qz1611 Qz1633 Qz1609 Qzf0b Qz179e Qz179d Qz67b Qz162 Qzf11 Qz5c4.
Import Qz2125 Qz2120.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate.

Lemma storage_early_query {F}(s:state 64 F) tx hp log kb outer registry target:
transaction_storage_directory s tx hp log kb outer registry ->w2n target<=w2n log ->
storage_query_at s hp outer target.
Proof.
intros (_ & _ & _ & Al & _ & _ & _ & _ & ((Ready & _) & Bound & _) & _) Early.
destruct Ready as(_ & Width & _ & _ & _ & _ & _ & End & pos & z & ls & free & Lay & _).
assert(Small:table_bytes outer<=60)by(unfold table_key_width in Width;intuition lia).
change journal_bytes with 16777216 in Bound.
right;eapply relative_key_query;[exact Lay|exact End|exact Al|left;lia].
Qed.

Theorem sstore_history {F}(s t:state 64 F)bs tx floor log kb address lo items hp outer registry count msg fence first owns target ret:
mapped s ->runtime_tables_owning s bs tx msg fence first owns ->
selected_storage s tx floor log kb address lo items hp outer registry count ->
88<=w2n log ->w2n log+journal_bytes<=w2n tx ->w2n tx+72<=w2n address ->
w2n kb+128<=w2n log ->lo<=w2n hp ->
has_word s(strlit "addr")target ->has_word s(strlit "key")kb ->has_word s(strlit "outer")address ->
(eval s storage_selection_guard=Some(ValWord(n2w 1)) ->w2n target<=w2n log \/storage_query_at s hp outer target) ->
evaluate(storage_selection_and_write,s)=(Some(panSem.Return ret),t) ->
exists last sources,FLOOKUP(globals t)journal_key=Some(ValWord last) /\w2n last<=journal_capacity /\
full_journal_directory t tx floor log kb address sources(w2n last) /\
journal_targets t log(w2n last)(known_journal_table t tx address sources) /\pointer_floor lo sources /\
((w2n last=w2n count+1 /\sources=registry) \/
(w2n last=w2n count+2 /\exists fresh,table_address fresh=hp /\table_bytes fresh=32 /\sources=fresh::registry)).
Proof.
intros M Tables (N0 & Grow & Id & Live & Targets & Ptr & Keys & Inner & Low & Cover & Choice)
L After Older Buf Hp Addr K Table Query Run.
subst address.
assert(Inc:forall n:word 64,w2n n<journal_capacity ->w2n(n+n2w 1)%w=w2n n+1).
{ intros n I;apply frame_slot_offset;change(dimword 64)with 18446744073709551616;unfold journal_capacity in I;lia. }
assert(Weaken:forall rs n,full_journal_directory t tx hp log kb (table_address outer) rs n ->
full_journal_directory t tx floor log kb (table_address outer) rs n).
{ intros rs n (top & row & members & Eq & G & Rest).
exists top,row,members;exact(conj Eq(conj(N.le_trans _ _ _ Grow G)Rest)). }
pose proof Live as(_ & _ & _ & Al & _ & _ & _ & _ & (_ & _ & Each & _) & _).
destruct Choice as[Miss|(src & I & _ & Pair)].
- pose proof Tables as(top & _ & _ & _ & H & _ & _ & _ & Tx & Fst & Msg & Bound & _).
pose proof Live as(_ & _ & _ & _ & H0 & _).
unfold heap_ptr_at in H,H0;rewrite H0 in H;injection H as <-.
assert(Q:storage_query_at s hp outer target).
{ destruct(Query Miss)as[Early|Q];[exact(storage_early_query s tx hp log kb outer registry target Live Early)|exact Q]. }
pose proof(miss_ordered s t tx hp log kb outer registry target kb ret M Live Table Addr Q K Miss Run)as Updates.
destruct(storage_selection_miss_history s t bs tx hp log kb outer registry msg fence first owns count target kb ret
M Tables Live Targets Ptr Keys Inner N0 L ltac:(lia) Older (or_intror After) ltac:(lia) Table Addr Q K Miss Updates Run)
as(fresh & A & Width & C & Cap & Dir & Last).
exists ((count+n2w 1)+n2w 1)%w,(fresh::registry);split;[exact C|].
rewrite !Inc by (try rewrite Inc by lia;lia).
replace (w2n count+1+1)with(w2n count+2)by lia.
refine(conj Cap(conj(Weaken _ _ Dir)(conj Last(conj _ _)))).
+ apply pointer_floor_cons;[exact Low|now rewrite A].
+ right;split;[reflexivity|exists fresh;auto].
- destruct(Each src I)as(Tr & Earlier & Floor & _).
pose proof Live as(_ & _ & _ & _ & Ptr0 & Fit & J & Capacity & _).
pose proof(hit_ordered s t log hp src kb ret M Ptr0 Fit J Capacity Tr Pair K Floor Run)as Updates.
destruct(storage_selection_hit_history s t tx hp log kb outer registry count src kb ret M Live I Targets Ptr Keys Inner
N0 L ltac:(lia) (or_intror After) Pair K (earlier_storage_key_query s hp kb src Al Tr Earlier) Updates Run)
as(C & Cap & Dir & Last).
exists (count+n2w 1)%w,registry;split;[exact C|].
rewrite Inc by exact Cap.
refine(conj _(conj(Weaken _ _ Dir)(conj Last(conj Low _))));[lia|left;auto].
Qed.
End Qz2126.

Module Qz2127.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import alignment.
Import extra.
Import Qzd6b Qz2117 Qz2119 Qz2120 Qz2121 Qz2126 Qz2122 Qz1 Qz1715 Qz1718 Qz1721 Qz1a85 Qz46 Qzd57 Qz1611 Qz260 Qz17 Qzefa Qz1609 Qzdea Qzd6c Qz5 Qz9fd Qz1605 Qz179e Qz162.
Open Scope N_scope.

Local Opaque evaluate guest_table guestAst.




Local Lemma decided_refl (a:word 64):bool_decide(a=a)=true. Proof. apply bool_decide_spec;reflexivity. Qed.
Definition remove_address (target:table_instance) (xs:list table_instance):=
List.filter(fun q=>negb(bool_decide(table_address q=table_address target)))xs.
Lemma remove_spec target xs q:List.In q(remove_address target xs) <->
List.In q xs /\table_address q<>table_address target.
Proof.
unfold remove_address;rewrite List.filter_In,negb_true_iff;split;intros(I & E);split;try assumption.
- intro Eq;rewrite Eq,decided_refl in E;discriminate.
- destruct(bool_decide _)eqn:D;[apply bool_decide_spec in D;contradiction|reflexivity].
Qed.
End Qz2127.

Module Qz2128.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import alignment.
Import extra.
Import Qzd6b Qz2a0 Qz2112 Qz2114 Qz210f Qz2116 Qz2127 Qz2126 Qz2122 Qz2110 Qzd59 Qzd62 Qz2f5 Qz1 Qz1718 Qz1721 Qz1a85 Qze5 Qz99a Qzd57 Qz17 Qzef9 Qz60 Qzd6c Qz5 Qz9fd Qz1605 Qz15db Qz162 Qze1d.
Open Scope N_scope.

Local Opaque evaluate guest_table guestAst.




Import panProps.
Import Parameters.
Theorem selected_stack {F}(s t:state 64 F)bs pl rows n bo arr tx log buf msg fence first prior kb address lo items hp outer registry count target ret ev rec:
let builder:=BuilderKeyBuffer buf in
mapped s ->floored_rows s bs pl rows n bo arr tx prior log kb address builder msg fence first lo items ->
selected_storage s tx prior log kb address lo items hp outer registry count ->
w2n log+journal_bytes<=w2n tx ->w2n target<=w2n log ->
has_word s(strlit "addr")target ->has_word s(strlit "key")kb ->has_word s(strlit "outer")address ->
four_word_value s ->frame_record ev ->startup_stack s ev rec ->
evaluate(storage_selection_and_write,s)=(Some(panSem.Return ret),t) ->startup_stack t ev rec.
Proof.
intros builder M (prev & (rn & _ & _ & _ & _ & (top & old & fresh & warm & Lay) & Owners & Ext & _) & _)
(Count & _ & Id & Live & Targets & Ptr & Keys & Inner & PF & Cover & Choice) After Low Addr K Table Four Fr Stack Run.
subst address.
pose proof Live as(_ & Slot & Base & Al & H & Fit & J & Cap & (Ro & _ & Each & _) & _).
pose proof Lay as(P & _).
unfold heap_ptr_at in H,P;rewrite H in P;injection P as <-.
destruct(Ext hp old fresh warm Lay)as(Gr & Ne).
set(owns:=message_table_regions bs pl rows n bo arr tx log builder fence first).
set(active:=(old++fresh)++warm)in *.
assert(Log:owns log journal_bytes)by(left;left;right;right;right;left;right;split;reflexivity).
pose proof Lay as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bounds).
pose proof Lay as(_ & _ & _ & _ & TxEnd & FM & MF & FH & _).
assert(Room:w2n log+journal_bytes<=w2n hp)by lia.
destruct Choice as[Miss|(r & I & W & Pair)].
- destruct(outer_in_items s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm outer Lay(proj2 Slot)Ro)as(InO & Apart).
pose proof(storage_early_query s tx hp log kb outer registry target Live Low)as Q.
set(rest:=remove_address outer active).
assert(Group:reusable_instance_group s hp owns(outer::(items++rest))).
{ apply(group_sub s hp owns(items++active));[|exact Gr].
intros q [<-|I0];apply List.in_or_app;[right;exact InO|].
apply List.in_app_or in I0 as[I0|I0];[left;exact I0|right;exact(proj1(proj1(remove_spec _ _ _)I0))]. }
assert(Diff:forall q,List.In q(items++rest) ->table_address outer<>table_address q).
{ intros q I0;apply List.in_app_or in I0 as[I0|I0];[exact(not_eq_sym(Ne q outer I0 InO))|exact(not_eq_sym(proj2(proj1(remove_spec _ _ _)I0)))]. }
destruct(returning_sequence storage_selection _ s t ret eq_refl Run)as(u & Sel & Tail).
unfold storage_selection in Sel;rewrite evaluate_eqn in Sel;cbn[evaluate_body]in Sel;rewrite Miss in Sel;change(evaluate(storage_write_miss,s)=(None,u))in Sel.
destruct(outer_group s u hp log outer target owns (items++rest) M H Base Al Fit J Cap Ro Q Table Addr Group Diff Bounds Log Sel)
as(h & row & src & PtrU & A & Grow & Id & Width & New & Size & Ready & Empty & Name & Loc & Gu & Nu & Keep & Rest).
assert(Stable:forall k,fixed_journal_global k ->keeps_key k after_init_name storage_write_miss=true ->FLOOKUP(globals u)k=FLOOKUP(globals s)k).
{ intros k (_ & Closed) Checked;exact(run_keeps_key _ _ Closed (_,s)(proj1 M) Checked _ _ Sel). }
destruct journal_globals_fixed as(Jf & Cf).
refine(value_stack u t h log src kb ret ev rec (mapped_preserved _ _ _ _ Sel M) PtrU (proj2 Grow) Ready ltac:(rewrite New;lia) ltac:(lia) Fr
(storage_miss_stack s u tx hp log kb outer registry target ev rec M Live Room Fr Stack Table Addr Sel) _
ltac:(rewrite(Stable _ Jf eq_refl);exact J)ltac:(rewrite(Stable _ Cf eq_refl);exact Cap) Name ltac:(unfold has_word;rewrite Loc by discriminate;exact K) Tail).
intros value Read;eapply Four;rewrite Loc in Read by discriminate;exact Read.
- destruct(Each r I)as(Tr & Earlier & Far & _).
destruct(returning_sequence storage_selection _ s t ret eq_refl Run)as(u & Sel & Tail).
unfold storage_selection in Sel;rewrite evaluate_eqn in Sel;cbn[storage_selection_guard evaluate_body eval]in Sel;rewrite Pair in Sel.
change(evaluate(Assign Local(strlit "inner")(RField 1(Var Local(strlit "m"))),s)=(None,u))in Sel.
destruct(assignment_state _ _ _ _ Sel)as(value & E & ->);cbn[eval]in E;rewrite Pair in E.
change(Some(ValWord(table_address r))=Some value)in E;injection E as <-.
set(u:=set_var(strlit "inner")(ValWord(table_address r))s)in *.
assert(T:has_word u(strlit "inner")(table_address r))by(unfold u,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Ku:has_word u(strlit "key")kb)by(unfold u,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact K).
refine(value_stack u t hp log r kb ret ev rec M H Fit (truncate_row_frame s u hp r eq_refl Tr) Far Room Fr (startup_stack_frame_eq s u ev rec eq_refl Stack) _ J Cap T Ku Tail).
intros val Read;eapply Four;unfold u in Read;cbn[set_var set_locals locals]in Read;rewrite FLOOKUP_UPDATE in Read;exact Read.
Qed.
End Qz2128.

Module Qz2129.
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
Import Qz472 Qz1ef3 Qz1d6e Qz3 Qz1 Qz1a85 Qz1bf Qze5 Qzd57 Qz45b Qz17 Qz90 Qz10 Qzef9 Qz7e Qz50 Qz51 Qz1919 Qz5 Qz1cd2 Qzc.
Import Qz9fd.
Open Scope N_scope.
Import Ast.
Local Opaque evaluate guest_table dispatcher guestAst.
Local Lemma sstore_route:exists n,dispatch_route(n2w 85)dispatcher=Some(n,Some(handler_leaf(strlit "op_sstore"))).
Proof. eexists;reflexivity. Qed.
Local Lemma sstore_fn:FLOOKUP guest_table(strlit "op_sstore")=Some([], (function_body guestFn_op_sstore,One)).
Proof. vm_compute;reflexivity. Qed.

Lemma sstore_coupled_dispatch {F} (Q:list table_instance->state 64 F->Prop)
(Keep:forall items x y,dispatch_return_frame x y ->(forall a,w2n a+8<=scratchStart ->memory y a=memory x a) ->Q items x ->Q items y) main(start a out:state 64 F)ev rec bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo:
reached main start frame_dispatch_call a ->
eval a frame_opcode_fetch=Some(ValWord(n2w 85)) ->mapped a ->
frame_record ev ->w2n rec+104<=w2n ev ->scratchStart<=w2n rec ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
let P:=fun z:state 64 F=>exists items,floored_rows z bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items /\Q items z in
(forall h y r,reached main start (function_body guestFn_op_sstore)h ->
state_frame h=state_frame a ->evaluate(function_body guestFn_op_sstore,h)=(r,y) ->finish_or_error r ->
P y /\startup_stack y ev rec) ->
evaluate(frame_dispatch_call,a)=(None,out) ->P out /\startup_stack out ev rec.
Proof.
intros Site Fetch M Fe Gap Low Before After P Body Call.
set(en_d:=dispatch_entry a(n2w 85)).
pose proof(reached_dispatch_entry main start a out _(proj1 M)Site Fetch Call)as Dispatch.
assert(Pcl:forall x y,state_frame y=state_frame x ->P x /\startup_stack x ev rec ->P y /\startup_stack y ev rec).
{ intros x y SF ((items & I & Qx) & St);split;[exists items;split;[exact(rows_frame_step x y bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items Before After SF I)|refine(Keep items x y (or_introl SF) _ Qx);intros;rewrite (f_equal (@memory 64 _) SF:memory y=memory x);reflexivity]|].
exact(startup_stack_data x y ev rec (f_equal (@memory_globals _) SF) St). }
assert(Transfer:forall z r,evaluate(dispatcher,en_d)=(r,z) ->finish_or_error r ->P z /\startup_stack z ev rec).
2:{ destruct(source_work_total statement_steps frame_dispatch_call a)as(k & W).
destruct(frame_call_execution a out _ k (proj1 M) Fetch Call W)as(z & j & J & Result).
assert(Good:exists r,evaluate(dispatcher,en_d)=(r,z) /\finish_or_error r).
{ destruct Result as[(rv & Run & _)|(exn & h & Run & _)];[eexists;exact(conj Run Logic.I)|eexists;exact(conj Run eq_refl)]. }
destruct Good as(r & Run & Ok).
destruct(Transfer z r Run Ok)as((items & Live & Qz) & Stack).
assert(Post:floored_rows out bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items /\Q items out /\startup_stack out ev rec).
{ refine(rows_dispatch_call bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items Before After (Q items) (Keep items) a out _ ev rec Fetch M Fe Low Gap _ Call).
intros z' r' Eval _;change(evaluate(dispatcher,en_d)=(r',z'))in Eval;rewrite Run in Eval;injection Eval as <- <-;auto. }
exact(conj(ex_intro _ items(conj (proj1 Post)(proj1(proj2 Post))))(proj2(proj2 Post))). }
intros z r Run Good.
assert(Hop:has_word en_d(strlit "op")(n2w 85)).
{ unfold has_word,en_d,dispatch_entry;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|Nq];[reflexivity|contradiction Nq;reflexivity]. }
destruct r as[[| | | |ret|tag exn|evt]|];try contradiction.
- destruct(handler_return_gen main start en_d z 85 _ _ ret sstore_route sstore_fn(proj1 M)Hop Dispatch Run)
as(h & y & val & Visit & Eq & Eval & Fin).
exact(Pcl y z Fin(Body h y _ Visit Eq Eval Logic.I)).
- change(tag=strlit "EvmErr")in Good;subst tag.
destruct(handler_exception_gen main start en_d z 85 _ _ exn sstore_route sstore_fn(proj1 M)Hop Dispatch Run)
as(h & y & Visit & Eq & Eval & Fin).
exact(Pcl y z Fin(Body h y _ Visit Eq Eval eq_refl)).
Qed.
End Qz2129.

Module Qz212a.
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
Import Qz993 Qz2a0 Qz1efb Qz9b7 Qzd62 Qz3 Qz1 Qz116e Qz1158 Qz17 Qz1aa8 Qz1aa4 Qze93 Qz1aaa Qz2ff Qzcfa Qz7e Qz50 Qzd6c Qz5.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.




Section Account.
Context {F:Type}.
Variables bs pl rows n bo arr tx log:word 64.
Variable builder:Qzd62.builder_region.
Variables msg fence first:word 64.
Local Abbreviation RM:=(fun x:state 64 F=>runtime_message_tables x bs pl rows n bo arr tx log builder msg fence first).
Local Abbreviation Q:=(@query_effect F bs pl rows n bo arr tx log builder msg fence first).
Local Abbreviation Move:=(@query_frame F bs pl rows n bo arr tx log builder msg fence first).
Local Abbreviation Join:=(@query_trans F bs pl rows n bo arr tx log builder msg fence first).

Variables (root:prog 64)(start:state 64 F).
Hypothesis Map:mapped start.
Hypothesis Witness:forall en t v,reached root start after_block_read en ->RM en ->
evaluate(after_block_read,en)=(Some(panSem.Return v),t) ->Q en t.

Lemma query_block (s t:state 64 F)key ret:
reached root start block_lookup_tail s ->RM s ->account_block_key s bs key ->has_word s(strlit "addr")key ->
evaluate(block_lookup_tail,s)=(Some(panSem.Return ret),t) ->Q s t.
Proof.
intros Visit Tables Phase Addr Run.
pose proof(path_mapped _ _ _ _ Map Visit)as Ms.
destruct(block_lookup_frame_reached_read _ _ s t key ret Visit (proj1 Ms)Addr Run)
as[Frame|(mark & marked & before & done_ & value & AtMark & Entry & Key & Write & Next & _ & AtWitness & Read & Exit)].
- exact(Move s t Tables Frame).
- assert(Mm:mapped mark)by(change(mapped(state_frame mark));rewrite Entry;exact Ms).
pose proof(Move s mark Tables Entry)as Start.
pose proof(proj1 Start)as Tm.
assert(Tz:RM marked).
{ destruct(account_block_key_frame_k s mark bs key Entry Phase)as[(Linked & Lo & Hi)|Heap].
- exact(proj1(high_block_read_mark mark marked bs pl rows n bo arr tx log builder msg fence first
key value Tm Linked Lo Hi Mm Key Write)).
- exact(heap_block_read_mark mark marked bs pl rows n bo arr tx log builder msg fence first
key value Tm Heap Mm Key Write). }
pose proof(query_block_mark bs pl rows n bo arr tx log builder msg fence first mark marked value Tm Tz Mm Write)as W.
pose proof(Move marked before Tz Next)as B.
pose proof(Witness before done_ ret AtWitness (proj1 B) Read)as End.
exact(Join s mark t Start (Join mark marked t W (Join marked before t B (Join before done_ t End (Move done_ t (proj1 End) Exit))))).
Qed.

Lemma query_optional (s t:state 64 F)key ret:
reached root start(function_body guestFn_get_account_optional)s ->RM s ->
account_key_phase true s tx key ->account_block_key s bs key ->has_word s(strlit "addr")key ->
evaluate(function_body guestFn_get_account_optional,s)=(Some(panSem.Return ret),t) ->Q s t.
Proof.
intros Visit Tables Phase Block Addr Run.
pose proof(path_mapped _ _ _ _ Map Visit)as Ms.
rewrite(proj1 installed_account_marks)in Run.
set(tail:=after_account_mark(function_body guestFn_get_account_optional)).
destruct(returning_sequence (mark_read_call 8 "addr")tail s t ret eq_refl Run)as(u & Mark & Tail).
destruct(query_mark bs pl rows n bo arr tx log builder msg fence first true s u key Tables Phase Ms Addr Mark)as(A & PhaseU).
apply(Join s u t A).
pose proof(proj1 A)as Ru.
pose proof(mark_keeps_block_key_k s u bs pl rows n bo arr tx log builder msg fence first key Tables Block Ms Addr Mark)as BlockU.
assert(AtTail:reached root start tail u).
{ rewrite(proj1 installed_account_marks)in Visit;exact(reached_child _ _ _ _ _ _ Visit(seq_right_run _ _ _ _ Mark)). }
pose proof(path_mapped _ _ _ _ Map AtTail)as Mu.
pose proof(account_mark_keeps_bindings s u key Addr Mark)as Au.
destruct(optional_mark_branches _ _ u t key ret AtTail (proj1 Mu)Au Tail)
as[Same|(mark & marked & last & value & AddrM & Entry & MarkM & AtBlock & Read & Exit)].
- exact(Move u t Ru Same).
- assert(Mm:mapped mark)by(change(mapped(state_frame mark));rewrite Entry;exact Mu).
pose proof(Move u mark Ru Entry)as B.
pose proof(proj1 B)as Rm.
destruct(query_mark bs pl rows n bo arr tx log builder msg fence first false mark marked key
Rm (account_key_phase_frame false u mark tx key Entry(PhaseU eq_refl)) Mm AddrM MarkM)as(C & _).
pose proof(mark_keeps_block_key_k mark marked bs pl rows n bo arr tx log builder msg fence first key
Rm (account_block_key_frame_k u mark bs key Entry BlockU) Mm AddrM MarkM)as BlockZ.
pose proof(query_block marked last key value AtBlock (proj1 C) BlockZ
(account_mark_keeps_bindings mark marked key AddrM MarkM) Read)as D.
exact(Join u mark t B (Join mark marked t C (Join marked last t D (Move last t (proj1 D) Exit)))).
Qed.
End Account.
End Qz212a.

Module Qz212b.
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
Import Qzd6b Qz1a80 Qz3 Qz1 Qz1a88 Qz1715 Qz1713 Qz436 Qz22 Qz186f Qz17 Qz946 Qz1aa8 Qz1aa4 Qz1aad Qz2ff Qz60f Qz19d Qz7e Qz40a Qzc77 Qz1a3 Qz1171 Qzd6c Qzf0b Qz1183 Qz5 Qz67b Qz1d Qz1cb2.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.


Lemma optional_growth {F}(s t:state 64 F) low ret:
code s=guest_table ->allocated_through low(globals s) ->
evaluate(function_body guestFn_get_account_optional,s)=(Some(panSem.Return ret),t) ->
allocated_through low(globals t).
Proof.
intros C Init Run;refine(returning_marked_heap_floor _ s t low ret C _ _ _ Init Run);vm_compute;reflexivity.
Qed.

Theorem optional_inner input ctxt initial k s t ret lower bs pl rows n bo arr tx log builder msg fence first L:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let start:=set_clock k initial in
reached Qz1d.entry_call start(function_body guestFn_get_account_optional)s ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
evaluate(function_body guestFn_get_account_optional,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
w2n sponge_frontier<=w2n bs ->
forall key,account_key_phase true s tx key ->account_block_key s bs key ->has_word s(strlit "addr")key ->
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->
inner_extended s bs pl rows n bo arr tx log builder msg fence first L ->
runtime_message_tables t bs pl rows n bo arr tx log builder msg fence first /\
inner_extended t bs pl rows n bo arr tx log builder msg fence first L /\
frozen (layout_regions (message_table_regions bs pl rows n bo arr tx log builder fence first) L) bs s t.
Proof.
intros D start Visit U P Run Time Sponge key Kp Kb Ka RM Ext.
pose proof(path_code _ start (evaluate_decls_functions _ guestAst initial D) _ _ Visit)as Code.
pose proof(own_inner_rows s bs pl rows n bo arr tx log builder msg fence first L RM Ext)as Tables.
set(O:=layout_regions (message_table_regions bs pl rows n bo arr tx log builder fence first) L).
assert(BsR:O bs 80)by(left;left;left;left;split;reflexivity).
assert(TxR:O tx 72)by(left;left;right;split;reflexivity).
assert(MsgR:O fence(w2n first-w2n fence))by(left;right;split;reflexivity).
assert(P88:O(n2w 88)(w2n bs+80-88))by(left;left;left;right;right;right;right;right;split;reflexivity).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst initial D)|exact(Qz22.declaration_domain guestAst _ initial D)]).
pose proof(path_mapped _ _ _ _ M Visit)as Ms.
assert(W: returning_witness_tables(function_body guestFn_get_account_optional)s
(fun u=>runtime_message_tables u bs pl rows n bo arr tx log builder msg fence first /\runtime_tables_owning u bs tx msg fence first O /\frozen O bs s u)).
{ intros en last v AtW (Rm & Ro & Fz) Read.
pose proof(Qz1a3.reached_trans _ _ _ _ _ _ Visit AtW)as Where.
destruct(indexed_witness_nibble_order input ctxt initial k en D Where)as(bs' & nib & B & Nib & Before).
pose proof Rm as(hp & old & fresh & warm & H & Al & Hi & BsTx & TxF & Fence & Msg & First & Bs & _).
rewrite Bs in B;injection B as <-.
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ AtW Run Read)as Tl.
destruct(returning_witness_block_heap_effect input ctxt initial k en last lower bs hp nib v D Where U P ltac:(lia) H Al ltac:(lia) Sponge Nib Before Read)
as(next & Hn & Aln & Span & BG & TG & Dom & Be & Keep).
split;[exact(runtime_block_heap_frame en last bs pl rows n bo arr tx log builder msg fence first hp next Rm H Hn Aln Span BG TG Dom Be Keep)|].
split;[exact(owning_block_heap_frame en last bs tx msg fence first O hp next Ro P88 H Hn Aln Span BG TG Dom Be Keep)|].
intros a T;rewrite(Keep a(proj1 T)(tracked_below en bs tx msg fence first O hp a Ro H T));exact(Fz a T). }
destruct(tri_optional_account_tables (function_body guestFn_get_account_optional)s s t s key ret bs pl rows n bo arr tx log builder msg fence first O
Ms (reached_root _ _) RM Tables (fun a _=>eq_refl) BsR TxR MsgR Kp Kb Ka W Run)
as(Post & Own & Keep).
split;[exact Post|split;[|exact Keep]].
pose proof RM as(hp & old & fresh & warm & Lay).
pose proof Lay as(H & _ & Lim & _).
destruct(optional_growth s t (w2n hp) ret Code (ex_intro _ hp(conj H(conj(N.le_refl _)Lim))) Run)
as(stop & Ptr & Grow & _).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & B & _).
refine(restore_inner_rows s t bs pl rows n bo arr tx log builder msg fence first L hp stop RM Ext H Ptr Grow Dom B _ Own).
intros r b len a I Seg Cell;apply Keep;split;[|exists b,len;split;[right;exists r;auto|exact Cell]].
pose proof(extended_row_above_block s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm L r b len Lay Ext
(in_or_app _ _ _(or_introl I))Seg).
unfold contained_word in Cell;lia.
Qed.
End Qz212b.

Module Qz212c.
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
Import Qz212a Qz212b Qz1efb Qz1a87 Qz3 Qz2a5 Qz1 Qz1a88 Qz16f4 Qz436 Qz1a85 Qz22 Qzd57 Qz186f Qz260 Qz17 Qz946 Qz1aa8 Qz1aa4 Qz2ff Qz60f Qz390 Qz19d Qz7e Qz1a3 Qzd6c Qz1183 Qz5 Qz67b Qz1d Qz162.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Theorem optional_query_effect input ctxt initial k s t ret lower bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let start:=set_clock k initial in
reached Qz1d.entry_call start(function_body guestFn_get_account_optional)s ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
evaluate(function_body guestFn_get_account_optional,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
w2n sponge_frontier<=w2n bs ->
forall key,account_key_phase true s tx key ->account_block_key s bs key ->has_word s(strlit "addr")key ->
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->
query_effect bs pl rows n bo arr tx log builder msg fence first s t.
Proof.
intros D start Visit U P Run Time Sponge key Kp Kb Ka RM.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst initial D)|exact(declaration_domain guestAst _ initial D)]).
pose proof(path_mapped _ _ _ _ M Visit)as Ms.
refine(query_optional bs pl rows n bo arr tx log builder msg fence first (function_body guestFn_get_account_optional) s Ms _
s t key ret (reached_root _ _) RM Kp Kb Ka Run).
intros x y rv AtW Rm Read.
pose proof(Qz1a3.reached_trans _ _ _ _ _ _ Visit AtW)as Where.
destruct(indexed_witness_nibble_order input ctxt initial k x D Where)as(bs' & nib & B & Nib & Before).
pose proof Rm as(hp & old & fresh & warm & H & Al & Hi & BsTx & TxF & Fence & Msg & First & Bs & _).
rewrite Bs in B;injection B as <-.
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ AtW Run Read)as Tl.
destruct(returning_witness_block_heap_effect input ctxt initial k x y lower bs hp nib rv D Where U P ltac:(lia) H Al ltac:(lia) Sponge Nib Before Read)
as(next & Hn & Aln & Span & BG & TG & Dom & Be & Keep).
exact(query_heap_words bs pl rows n bo arr tx log builder msg fence first x y hp Rm
(returning_witness_keeps_runtime_tables input ctxt initial k x y lower bs pl rows n bo arr tx log builder msg fence first nib rv
D Where U P ltac:(lia) Rm Sponge Nib Before Read) H Dom Be Keep).
Qed.

Lemma optional_journal_globals {F}(s t:state 64 F)r:
panSem.code s=guest_table ->evaluate(function_body guestFn_get_account_optional,s)=(r,t) ->
forall key,List.In key[journal_key;strlit "journal";strlit "journal_cap"] ->
FLOOKUP(globals t)key=FLOOKUP(globals s)key.
Proof.
intros C Run key K.
exact(full_globals_sound _ _ (@checked_keys_sound F key) (function_body guestFn_get_account_optional)
ltac:(destruct K as[<-|[<-|[<-|[]]]];vm_compute;reflexivity) s t r C Run).
Qed.

Theorem optional_query_rows input ctxt initial k s t ret lower bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L hp:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let start:=set_clock k initial in
reached Qz1d.entry_call start(function_body guestFn_get_account_optional)s ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
evaluate(function_body guestFn_get_account_optional,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
w2n sponge_frontier<=w2n bs ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
forall key,account_key_phase true s tx key ->account_block_key s bs key ->has_word s(strlit "addr")key ->
floored_rows s bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L ->
heap_ptr_at s hp ->mutable_cells s t tx hp ->
floored_rows t bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L.
Proof.
intros D start Visit U P Run Time Sponge Before After key Kp Kb Ka Rows H Mutable.
pose proof(path_code _ start (evaluate_decls_functions _ guestAst initial D) _ _ Visit)as Code.
pose proof Rows as(_ & (_ & _ & _ & _ & _ & RM & _ & Ext & _) & _).
destruct(optional_inner input ctxt initial k s t ret lower bs pl rows n bo arr tx log builder msg fence first L
D Visit U P Run Time Sponge key Kp Kb Ka RM Ext)as((stop & old' & fresh' & warm' & New) & Et & Keep).
destruct RM as(h & old & fresh & warm & Lay).
pose proof(heap_fold s hp h H(proj1 Lay))as Eq;subst h.
pose proof Lay as(_ & _ & Lim & BT & _ & _ & _ & _ & Bs & Ts & _).
pose proof New as(Pt & _ & _ & _ & _ & _ & _ & _ & Bs' & Ts' & _).
destruct(optional_growth s t (w2n hp) ret Code (ex_intro _ hp(conj H(conj(N.le_refl _)Lim))) Run)
as(next & Ptr & Grow & _).
pose proof(heap_fold t stop next Pt Ptr)as Eq;subst next.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & B & _).
refine(query_rows_preserved s t bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo hp stop old fresh warm old' fresh' warm' L
Rows Lay New Grow After Dom B _ _ _ Et Mutable _).
- intros name I;destruct I as[<-|[<-|[<-|[<-|[<-|[]]]]]];try congruence;
apply(optional_journal_globals s t _ Code Run);cbn;auto.
- intros a Cell;apply Keep;split;[unfold contained_word in Cell;lia|].
exists tx,72;split;[left;left;right;split;reflexivity|exact Cell].
- intros a Cell;apply Keep;split;[unfold contained_word in Cell;lia|].
exists log,journal_bytes;split;[left;left;left;right;right;right;left;right;split;reflexivity|exact Cell].
- intros r I b len a Seg Cell;apply Keep;split;[|exists b,len;split;[right;exists r;auto|exact Cell]].
pose proof(extended_row_above_block s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm L r b len Lay Ext
(in_or_app _ _ _(or_introl I))Seg).
unfold contained_word in Cell;lia.
Qed.
Theorem optional_rows input ctxt initial k s t ret lower bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let start:=set_clock k initial in
reached Qz1d.entry_call start(function_body guestFn_get_account_optional)s ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
evaluate(function_body guestFn_get_account_optional,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
w2n sponge_frontier<=w2n bs ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
forall key,account_key_phase true s tx key ->account_block_key s bs key ->has_word s(strlit "addr")key ->
floored_rows s bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L ->
floored_rows t bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L.
Proof.
intros D start Visit U P Run Time Sponge Before After key Kp Kb Ka Rows.
pose proof Rows as(_ & (_ & _ & _ & _ & _ & RM & _) & _).
destruct(optional_query_effect input ctxt initial k s t ret lower bs pl rows n bo arr tx log builder msg fence first
D Visit U P Run Time Sponge key Kp Kb Ka RM)as(_ & _ & _ & _ & Keep).
destruct RM as(hp & _ & _ & _ & H & _).
exact(optional_query_rows input ctxt initial k s t ret lower bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L hp
D Visit U P Run Time Sponge Before After key Kp Kb Ka Rows H (Keep hp H)).
Qed.
End Qz212c.

Module Qz212d.
Import Qz1a4a.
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
Import Qz1a45 Qz1a86 Qz1efc Qz1a55 Qz9b7 Qz1427 Qz13e7 Qz13e5 Qzd62 Qzdb Qz2f5 Qz436 Qz46 Qz1ccc Qz11fa Qz17 Qz19b1 Qz19a2 Qz9e3 Qz2ff Qz60f Qz7e Qz1183 Qz5 Qz166d Qz1d Qz1a33 Qz162 Qz1175 Qz4b.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Example witness_builder_keys:
keeps_key(builder_index_name true)after_builder_name after_block_read=true /\
keeps_key(builder_index_name false)after_builder_name after_block_read=true /\
keeps_key(strlit "bal_accounts")after_builder_name after_block_read=true.
Proof. vm_compute;repeat split;reflexivity. Qed.

Theorem beacon_read_heap {F}(head s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first hp top:
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
mapped s ->G s ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log<=w2n tx ->
w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->
heap_ptr_at s hp ->heap_ptr_at t top ->aligned 3 top ->w2n hp<=w2n top<=w2n heap_limit ->
FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->
FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") ->
FLOOKUP(globals t)(strlit "bal_accounts")=FLOOKUP(globals s)(strlit "bal_accounts") ->
(forall flag,FLOOKUP(globals t)(builder_index_name flag)=FLOOKUP(globals s)(builder_index_name flag)) ->
memaddrs t=memaddrs s ->be t=be s ->
(forall a,(w2n pl<=w2n a \/driver_input_word head bs pl bo a) ->w2n a+8<=w2n hp ->memory t a=memory s a) ->G t.
Proof.
intros G M Before PL B L O BA Low Ptr Pt Al Span BG TG Ac Names Dom By Preserve.
assert(Keep:forall a,w2n pl<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a)
by(intros a Start;exact(Preserve a(or_introl Start))).
pose proof Before as(Pair & (Warm & Fields) & Early).
destruct(mark_message bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop head s Before)
as(h & old & fresh & warm & Lay).
pose proof Lay as(H & A & Max & BT & TF & FM & MF & FH & _).
unfold heap_ptr_at in Ptr,H;rewrite Ptr in H;injection H as <-.
split.
- refine(beacon_key_transfer s t bs pl rows n bo arr tx log buf cell dir msg fence first floor _ hp top old fresh warm
M Pair Lay Pt Al Span BG TG Ac Names Dom By Low ltac:(lia) L _ _).
+ intros;apply Keep;lia.
+ intros a Cell;apply Keep.
* pose proof(lookup_layout_above_block s bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first hp old fresh warm Lay a Cell);lia.
* exact(lookup_layout_below s bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first hp old fresh warm Lay a Cell).
- pose proof(w2n_lt hp);pose proof(w2n_lt arr);split.
+ split.
* apply(message_warm_order_frame s t msg ltac:(lia));[intros a [Start Limit];apply Keep;lia|exact Warm].
* apply(transaction_field_floor_frame s t tx Fields);intros spec I;pose proof(tx_record_offsets spec I).
unfold gas_cell;apply Keep;rewrite frame_slot_offset by lia;lia.
+ intros a E;rewrite <-(Early a E);apply Preserve;[right;exact E|].
exact(driver_input_heap head s bs pl rows n bo arr tx log buf msg fence first packet stop hp(proj1 Pair) Ptr a E).
Qed.

Theorem beacon_read_witness input ctxt s0 k lower head s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first nib ret:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
mapped start ->reached Qz1d.entry_call start after_block_read s ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
G s ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log<=w2n tx ->
w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->
w2n sponge_frontier<=w2n pl ->FLOOKUP(globals s)nibble_key=Some(ValWord nib) ->w2n nib+64<=w2n pl ->FLOOKUP(globals head)nibble_key=Some(ValWord nib) ->
evaluate(after_block_read,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->G t.
Proof.
intros D start G M Site U P State PL B L O BA Low Sponge Nib Bound HeadNib Run Time.
pose proof(path_mapped _ _ _ _ M Site)as Ms.
pose proof(proj1(proj1 State))as(hp & os & fs & ws & H & A & Hi & BT & TF & FM & MF & FH & _).
destruct(returning_witness_block_heap_effect input ctxt s0 k s t lower pl hp nib ret D Site U P Time H A ltac:(lia) Sponge Nib Bound Run)
as(top & Pt & Al & Span & BG & TG & Dom & By & Keep).
destruct witness_builder_keys as(KT & KF & KA).
refine(beacon_read_heap head s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first hp top
Ms State PL B L O BA Low H Pt Al Span BG TG _ _ Dom By _).
- exact(run_keeps_key _ _ (proj1 accounts_key_preserved)(after_block_read,s)(proj1 Ms)KA _ _ Run).
- intros [].
+ exact(run_keeps_key _ _ (proj1 system_keeps_builder_globals)(after_block_read,s)(proj1 Ms)KT _ _ Run).
+ exact(run_keeps_key _ _ (proj1 system_account_index_name)(after_block_read,s)(proj1 Ms)KF _ _ Run).
- intros a [Lo|[E|(_ & Below & Frontier & _ & Gap)]] End.
+ exact(Keep a Lo End).
+ apply Keep;[|exact End];pose proof(w2n_lt arr);destruct E as[<-|[<-|[<-|[<-|[]]]]];rewrite frame_slot_offset by lia;lia.
+ destruct(returning_witness_block_heap_effect input ctxt s0 k s t lower a hp nib ret D Site U P Time H A ltac:(lia)
Frontier Nib (Gap nib HeadNib) Run)as(_ & _ & _ & _ & _ & _ & _ & _ & Same).
exact(Same a (N.le_refl _) End).
Qed.
End Qz212d.

Module Qz212e.
Import Qz9e3 Qz891.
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
Import Qz1efc Qz212c Qz1a55 Qz212d Qz9b7 Qzd62 Qz3 Qz1 Qz436 Qz1a85 Qzd57 Qzea5 Qz186f Qz17 Qz946 Qz1aa8 Qz1aa4 Qz2ff Qz60f Qz7e Qz1a3 Qz5 Qz1d Qz1830.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.
Theorem beacon_optional_joint input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first prior kbuf address lo items key ret:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let R:=fun x=>floored_rows x bs pl rows n bo arr tx prior log kbuf address (BuilderKeyBuffer buf) msg fence first lo items in
let main:=function_body guestFn_process_unchecked_system_transaction in
mapped start ->reached Qz1d.entry_call start main sys ->reached main sys(function_body guestFn_get_account_optional)s ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
G s ->R s ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->
w2n sponge_frontier<=w2n pl ->input_nibble_order start pl ->
FLOOKUP(globals head)nibble_key=FLOOKUP(globals(startup_mpt_state start))nibble_key ->
account_key_phase true s tx key ->account_block_key s bs key ->has_word s(strlit "addr")key ->
evaluate(function_body guestFn_get_account_optional,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->G t /\R t.
Proof.
intros D start G R main Map Sys Path U P Tables Rows PL B L O BA Low Sponge Order OriginHead Phase Block Addr Run Time.
pose proof(Qz1a3.reached_trans _ _ _ _ _ _ Sys Path)as Root.
pose proof(path_mapped _ _ _ _ Map Root)as Ms.
split.
2:{ exact(optional_rows input ctxt s0 k s t ret lower bs pl rows n bo arr tx prior log kbuf address (BuilderKeyBuffer buf) msg fence first lo items
D Root U P Run Time ltac:(lia) B L key Phase Block Addr Rows). }
refine(catalog_optional bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop head
(function_body guestFn_get_account_optional)s Ms _ s t key ret (reached_root _ _) Tables Phase Block Addr Run).
intros x y rv AtW Gx Read.
pose proof(Qz1a3.reached_trans _ _ _ _ _ _ Root AtW)as Hit.
destruct(indexed_witness_nibble_order input ctxt s0 k x D Hit)as(bs' & nib & BG & Nib & _).
pose proof(initialized_system_nibble_origin input ctxt s0 k sys after_block_read x D Sys
(Qz1a3.reached_trans _ _ _ _ _ _ Path AtW))as Eq.
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ AtW Run Read)as Cut.
exact(beacon_read_witness input ctxt s0 k lower head x y bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first nib rv
D Map Hit U P Gx PL B ltac:(lia) O BA Low Sponge Nib (Order nib(eq_trans(eq_sym Eq)Nib)) (eq_trans OriginHead(eq_trans(eq_sym Eq)Nib)) Read ltac:(lia)).
Qed.
End Qz212e.

Module Qz212f.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import Parameters.
Import panLang.
Import Qz72 Qz1f23 Qz3 Qz2a5 Qz1 Qz119d Qze5 Qz1cb3 Qz1cb1 Qz356 Qz17 Qz1aa4 Qz2ff Qz60f Qz390 Qzef9 Qz7e Qz119b Qzd6c Qz5 Qz1d.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import list.
Import ListNotations.

Import SourceSemantics.
Local Abbreviation query:=(function_body guestFn_get_account_optional).
Local Example query_keys:
List.forallb(fun k=>bool_decide(k=strlit "scratch_ptr") ||
call_global_check k(enabled(checked_keys k))query)frame_keys=true.
Proof. vm_compute;reflexivity. Qed.

Local Example query_scratch:arena_check ext_scratch_calls query=true.
Proof. vm_compute;reflexivity. Qed.

Theorem optional_startup_stack input ctxt s0 k en result target rv lower bs pl rows n bo arr tx log builder msg fence first ev rec:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->reached Qz1d.entry_call start query en ->
runtime_message_tables en bs pl rows n bo arr tx log builder msg fence first ->account_key_phase true en tx target ->
has_word en(strlit "addr")target ->frame_record ev ->startup_stack en ev rec ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
evaluate(query,en)=(Some(panSem.Return rv),result) ->lower<=clock result ->
startup_stack result ev rec.
Proof.
intros D start Map At R Phase Key Fr Live U P Run Time.
pose proof(path_mapped _ _ _ _ Map At)as M.
pose proof Live as(_ & _ & _ & base & h & cap & fp & sp & _ & _ & _ & _ & _ & _ & _ & Ptr & _ & _ & _ & Bound).
refine(startup_stack_above en result ev rec (w2n ev) Fr (N.le_refl _) _ _ Live).
- intros k0 In;pose proof(proj1(List.forallb_forall _ _)query_keys k0 In)as G.
apply orb_true_iff in G as[G|G].
+ apply bool_decide_spec in G;subst k0;rewrite Ptr.
pose proof(fold_property add_arena_routine (@credit_env(scratch_value sp) _) (@extend_credit_env(scratch_value sp)(scratch_unrelated sp) _) ext_scratch_helpers ext_scratch_seed (@ext_scratch_seed_env HostMemory.HostMemory sp))as Env.
exact(credit_check_sound _ (scratch_unrelated sp) _ Env _ query_scratch en result _ M Ptr Run Logic.I).
+ exact(full_globals_sound k0 _ (@checked_keys_sound _ k0) _ G en result _ (proj1 M) Run).
- intros a A;exact(optional_high_ga input ctxt s0 k en result target rv a sp lower bs pl rows n bo arr tx log builder msg fence first
D At R Phase Key Ptr ltac:(lia) (N.le_trans _ _ _ (proj1 Fr) A) U P Run Time).
Qed.
End Qz212f.

Module Qz2130.
Import Qz9e3 Qz891.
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
Import Qz212e Qz1a55 Qz1a6b Qz1d6e Qzd62 Qz3 Qz1 Qz436 Qz1a85 Qzd57 Qz17 Qz946 Qz1aa8 Qz1aa4 Qz1aaa Qz2ff Qz60f Qz7e Qz50 Qz1a3 Qz5 Qz1d Qz1606 Qz1608 Qz1830.
Import Qz210f Qz212f Qz1efc Qzef9 Qze5.
Import Qz2110.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Local Abbreviation body:=(function_body guestFn_set_storage).

Theorem sstore_lookup input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first prior kb address lo items target ret:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let R:=fun x=>floored_rows x bs pl rows n bo arr tx prior log kb address (BuilderKeyBuffer buf) msg fence first lo items in
let main:=function_body guestFn_process_unchecked_system_transaction in
mapped start ->reached Qz1d.entry_call start main sys ->reached main sys body s ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
G s ->R s ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->
w2n sponge_frontier<=w2n pl ->input_nibble_order start pl ->FLOOKUP(globals head)nibble_key=FLOOKUP(globals(startup_mpt_state start))nibble_key ->
account_key_phase true s tx target ->account_block_key s bs target ->
has_word s(strlit "addr")target ->has_word s(strlit "key")kb ->
evaluate(body,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
exists en fin,(four_word_value s ->four_word_value en) /\(forall ev rec,frame_record ev ->startup_stack s ev rec ->startup_stack en ev rec) /\
mapped en /\G en /\R en /\has_word en(strlit "addr")target /\
has_word en(strlit "key")kb /\has_word en(strlit "outer")address /\
evaluate(initial_inner_lookup,en)=(Some(panSem.Return ret),fin) /\state_frame t=state_frame fin.
Proof.
intros D start G R main Map Sys Path U P Tables Rows PL B L O BA Low Sponge Order OriginHead Phase Block Addr Key Run Time.
pose proof(path_mapped _ _ _ _ Map (Qz1a3.reached_trans _ _ _ _ _ _ Sys Path))as M.
destruct(storage_write_value_origin s t target kb ret M Addr Key Run)
as(account & after & v & en & fin & At & Arg & Read & Entry & Frame & Exit & Width & Ad & K & Outer & Tail).
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ At Run Read)as Cut.
pose (MoveG:=beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop).
assert(MoveR:forall x y,state_frame y=state_frame x ->R x ->R y).
{ intros x y;exact(rows_frame_step x y bs pl rows n bo arr tx prior log kb address (BuilderKeyBuffer buf) msg fence first lo items B L). }
destruct(beacon_optional_joint input ctxt s0 k lower sys head account after bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first prior kb address lo items target v
D Map Sys (Qz1a3.reached_trans _ _ _ _ _ _ Path At) U P (MoveG s account Entry Tables)
(MoveR s account Entry Rows) PL B L O BA Low Sponge Order OriginHead
(account_key_phase_frame true s account tx target Entry Phase)
(account_block_key_frame_k s account bs target Entry Block) Arg Read ltac:(lia))as(Ga & Ra).
exists en,fin;split;[exact Width|split].
{ intros ev rec Fr Live.
apply(startup_stack_frame_eq after en ev rec Frame).
exact(optional_startup_stack input ctxt s0 k account after target v lower bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first ev rec
D Map (Qz1a3.reached_trans _ _ _ _ _ _ (Qz1a3.reached_trans _ _ _ _ _ _ Sys Path) At)
(mark_message bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop head account (MoveG s account Entry Tables))
(account_key_phase_frame true s account tx target Entry Phase) Arg Fr
(startup_stack_frame_eq s account ev rec Entry Live) U P Read ltac:(lia)). }
refine(conj _(conj (MoveG after en Frame Ga)(conj (MoveR after en Frame Ra)
(conj Ad(conj K(conj _(conj Tail Exit))))))).
- pose proof(path_mapped _ _ _ _ M At)as(Mc & Md).
split;[exact(eq_trans(f_equal (@code 64 _) Frame)(eq_trans(evaluate_code_invariant _ _ _ _ Read)Mc))|
exact(eq_trans(f_equal (@memaddrs 64 _) Frame)(eq_trans(proj1(evaluate_invariants _ _ _ _ Read))Md))].
- destruct Ra as(reg & (rn & _ & _ & (hp & outer & members & _ & _ & Id & (Ts & Slot & _) & _) & _) & _).
subst address;exact(Outer tx _ Ts Slot).
Qed.
End Qz2130.

Module Qz2131.
Import SourceSemantics.
Import HostMemory.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qzd6b Qz1a55 Qz1aa1 Qz1a93 Qz6b5 Qzd62 Qzdb Qz3 Qz1 Qz437 Qz1a9f Qz1a88 Qz177c Qz436 Qz1a85 Qz46 Qz22 Qz1189 Qz1158 Qzd57 Qz183 Qz17 Qz9e3 Qz1aa8 Qzc30 Qz2ff Qz60f Qzd63 Qz13d7 Qz7e Qzefa Qzc77 Qzd78 Qz1a3 Qz116a Qzd6c Qz5 Qz67b Qz9fd Qz1d Qz1aa0 Qz1454 Qz6b0 Qz162 Qzd66 Qze55 Qze1d Qz4b.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import lemmas.
Import panLang.
Import Parameters.
Import alignment.
Lemma original_index_key {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first key:
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->
linked_block_index s bs ->
(w2n key+20<=w2n bs \/ (w2n heap_limit<=w2n key /\ w2n key+20<=dimword 64)) ->
account_block_key s bs key.
Proof.
intros RM Index [Low|High];[right|left;exact(conj Index High)].
destruct RM as(hp & old & fresh & warm & H & Al & Lim & BT & Th & Fm & Msg & Top & BG & TG & Block & Tx & Warm & Group & ND & Bounds).
destruct Index as(hb & b & Hb & Sb & Rb & Wb).
unfold heap_ptr_at in Hb;rewrite H in Hb;injection Hb as <-.
assert(O:message_table_regions bs pl rows n bo arr tx log builder fence first(n2w 88)(w2n bs+80-88))by(left;left;unfold withdrawal_block_regions;right;right;right;right;right;auto).
destruct(Bounds _ _ O)as(_ & Len & _).
assert(Carry:forall base specs items spec q,(forall r,List.In r items ->List.In r((old++fresh)++warm)) ->List.Forall2(represents_block_row s base)specs items ->List.In spec specs ->
leaf_table_slot s base(record_offset spec)(table_address q) ->truncate_row s hp q ->table_bytes q=20 ->first_read_key hp q key).
{ intros base specs items spec q Side Re In Slot R Width;destruct(row_binding_member s base specs items spec Re In)as(pr & actual & po & Eq & Sa0 & _).
assert(I:List.In actual((old++fresh)++warm))by(apply Side;rewrite Eq;apply in_elt).
destruct(proj1 Group actual I)as(Ready & Away).
assert(Same:q=actual)by(apply(reusable_address_unique s hp hp q actual(proj1 R)Ready);pose proof(proj2 Slot);pose proof(proj2 Sa0);congruence).
subst actual;left;rewrite Width;destruct(Away _ _ _ _ O (or_introl(conj eq_refl eq_refl)))as[Sep|Sep];change(w2n(n2w 88:word 64))with 88 in Sep;pose proof(proj1 Ready)as Base;unfold sourceBase in Base;lia. }
exists hp,b;split;[exact H|split;[exact Sb|split;[exact Rb|split;[exact Wb|]]]].
apply(Carry bs (block_rows++[account_index_table]) old account_index_table b);[intros;apply in_or_app;left;apply in_or_app;auto|exact Block|apply in_or_app;right;left;reflexivity|exact Sb|exact Rb|exact Wb].
Qed.
Lemma original_mark_index {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first key ret:
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->
account_block_key s bs key ->mapped s ->has_word s(strlit "addr")key ->
evaluate(function_body guestFn_record_pre_state_read,s)=(Some(panSem.Return ret),t) ->
linked_block_index t bs.
Proof.
intros RM [(Index & High & Fit)|Low] M Addr Run.
- exact(proj2(high_block_read_mark s t bs pl rows n bo arr tx log builder msg fence first key ret RM Index High Fit M Addr Run)).
- exact(proj2(heap_block_read_returns_index s t bs pl rows n bo arr tx log builder msg fence first key ret RM Low M Addr Run)).
Qed.
Theorem storage_witness_index input ctxt s0 k sys head s t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo L nib lower ret:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let builder:=BuilderKeyBuffer buf in
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let R:=fun x=>floored_rows x bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo L in
let X:=storage_read_regions s bs pl rows n bo arr tx log builder msg fence first L in
reached Qz1d.entry_call start(function_body guestFn_process_unchecked_system_transaction)sys ->
reached (function_body guestFn_process_unchecked_system_transaction)sys after_storage_mark s ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
G s ->R s ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->
w2n sponge_frontier<=w2n pl ->FLOOKUP(globals s)nibble_key=Some(ValWord nib) ->w2n nib+64<=w2n pl ->
storage_cache_sites s X ->evaluate(after_storage_mark,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
linked_block_index s bs ->linked_block_index t bs.
Proof.
intros Decl start builder G R X Sys At U Pair Gs Rs PL BL After O BA DirLow Sponge Nib Bound Cache Run Time Index.
pose proof Rs as(_ & (_ & _ & _ & _ & _ & RM & _ & Ext & _) & _).
destruct RM as(hp & old & fresh & warm & Lay).
pose proof Lay as(H & Al & Limit & BT & TF & FM & MF & FH & _ & _ & Block & _ & _ & Group & _).
assert(LowPl:sourceBase<=w2n pl)by(change(2701132496<=w2n pl)in Sponge;unfold sourceBase;lia).
assert(Low:sourceBase<=w2n hp)by lia.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 Decl)(declaration_domain guestAst _ s0 Decl)).
pose proof(declaration_base _ _ _ Decl)as Base.
pose proof(reached_trans _ _ _ _ _ _ Sys At)as Root.
pose proof(path_mapped _ _ _ _ M Root)as Ms.
destruct(returning_marked_heap_floor after_storage_mark s t(w2n hp)ret (proj1 Ms) eq_refl eq_refl eq_refl(ex_intro _ hp(conj H(conj(N.le_refl _)Limit)))Run)as(top & P & Span).
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & Byte & _).
destruct Index as(hb & b & Hb & Sb & Rb & Wb).
unfold heap_ptr_at in Hb;rewrite H in Hb;injection Hb as <-.
destruct(row_binding_member s bs (block_rows++[account_index_table]) old account_index_table Block
ltac:(apply in_or_app;right;left;reflexivity))as(pr & actual & po & Eq & Sa & _).
assert(I:List.In actual((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;left;rewrite Eq;apply in_elt).
assert(Same:b=actual)by(apply(reusable_address_unique s hp hp b actual(proj1 Rb)(proj1(proj1 Group actual I)));clear -Sb Sa;change (leaf_table_slot s bs 72 (table_address actual)) in Sa;pose proof(proj2 Sb);pose proof(proj2 Sa);congruence).
subst actual.
assert(Live:storage_live_row s bs pl rows n bo arr tx log builder msg fence first L b).
{ exists hp,old,fresh,warm;split;[exact Lay|split;[exact Ext|apply in_or_app;now right]]. }
assert(Pl88:88<=w2n pl)by(unfold sourceBase in LowPl;lia).
assert(Keep:forall base len a,X base len ->contained_word base len a ->
88<=w2n base ->24<=len ->w2n base+len<=w2n hp ->w2n pl<=w2n a ->memory t a=memory s a).
{ intros base len a Part C B Sz Max Lw.
apply(storage_suffix_input_word input ctxt s0 k sys s t ret nib hp a lower X Decl Sys At U Pair H Limit Nib ltac:(lia) ltac:(lia));[exists base,len;auto|exact Cache|exact Run|exact Time]. }
assert(Row:forall base len a,instance_segments b base len ->contained_word base len a ->memory t a=memory s a).
{ intros base len a Sg C.
assert(Fp:wit_footprint s bs pl rows n bo arr tx log builder msg fence first kbuf a).
{ right;right;right;right;exists b,base,len;split;[left;exists hp,old,fresh,warm,L;split;[exact Lay|split;[exact Ext|apply in_or_app;now right]]|auto]. }
pose proof(rollback_footprint_above_block s bs pl rows n bo arr tx log builder msg fence first kbuf a
(ex_intro _ hp(ex_intro _ old(ex_intro _ fresh(ex_intro _ warm Lay)))) ltac:(lia) Fp)as B.
destruct(live_row_bounds s bs pl rows n bo arr tx log builder msg fence first kbuf hp b base len H
ltac:(destruct Live as(h & os & fs & ws & Data);left;exists h,os,fs,ws,L;exact Data) Sg)as(Lb & Sz & Hi).
apply(Keep base len a);[left;right;right;right;right;exists b;auto|exact C|exact Lb|exact Sz|exact Hi|lia]. }
exists top,b;split;[exact P|split].
- unfold leaf_table_slot,gas_cell;rewrite D.
pose proof(w2n_lt hp);rewrite (Keep bs 80 (bs+n2w 72)%w);[exact Sb|left;left;auto|unfold contained_word;rewrite frame_slot_offset by lia;lia|lia|lia|lia|rewrite frame_slot_offset by lia;lia].
- split;[|exact Wb];split;[|exact(proj2(truncate_row_segments s t hp b Rb D Byte Row))].
destruct(proj1 Rb)as(B & Width & Wide & Rep).
split;[exact B|split;[exact Width|split;[exact Wide|]]].
exact(reusable_contents_frame s t hp top _ _ _ (table_lanes b)_ Rep (proj1 Span)Width eq_refl D Byte Row).
Qed.
End Qz2131.

Module Qz2132.
Import Base.
Import words.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Qz464 Qz10cd Qz12de Qzc7e Qz3 Qz10c6 Qz16f1 Qz12dd Qz1686 Qz31f Qz50 Qz1684 Qz5 Qz100d.
Open Scope N_scope.
Import string.
Import Ast.
Local Opaque evaluate guest_table guestAst.


Local Abbreviation opcode:=(function_body guestFn_op_sstore).
Definition prefix_call f:=List.existsb(fun n=>bool_decide(f=n))
(List.map strlit ["stack_pop";"u256_to_be32";"is_warm_storage_key";"charge_gas"]) || arithmetic_reader 8 f.
Definition warm_branch(p:prog 64):=match p with
|Seq (If _ (Call _ f _) Skip) _=>bool_decide(f=strlit "warm_storage_key")
|_=>false end.
Definition warm_phrase:=Eval vm_compute in match first_mark_before_call warm_branch (strlit "warm_storage_key")
opcode with Some p=>p|None=>Skip end.
Local Example warm_checked:contextual_prefix_check (fun _=>false) warm_branch prefix_call opcode=true.
Proof. vm_compute;reflexivity. Qed.

Theorem sstore_before_warm {F}(h x:state 64 F)(P:state 64 F->Prop)site args:
code h=guest_table ->P(state_frame h) ->
lexical_frame_calls opcode h P prefix_call ->
lreach opcode h site x ->calls_here site(strlit "warm_storage_key")args ->
P(state_frame x).
Proof.
intros C Init Calls At Here.
destruct(first_mark_run warm_branch (strlit "warm_storage_key") opcode
warm_phrase h x site args eq_refl At Here)as(mid & Prefix & Rest).
pose proof(lexical_prefix_state_frame _ h P (fun _=>false) warm_branch prefix_call _ _ _ _ C
ltac:(intros p Bad;discriminate) Calls Prefix warm_checked (lr0 _ _) Init)as Ready.
unfold warm_phrase in Rest.
apply lreach_seq_inv in Rest;destruct Rest as[[-> _]|[Branch|(z & _ & Later)]].
- contradiction.
- apply lreach_if_inv in Branch;destruct Branch as[[-> _]|(w & _ & B)];[contradiction|].
destruct(negb _)in B.
+ destruct(call_leaf _ _ _ _ _ B)as(_ & ->);exact Ready.
+ exfalso;refine(ncall_reach _ _ _ _ _ _ _ B Here);vm_compute;reflexivity.
- exfalso;refine(ncall_reach _ _ _ _ _ _ _ Later Here);vm_compute;reflexivity.
Qed.

Definition original_calls f:=prefix_call f || bool_decide(f=strlit "warm_storage_key").
Definition original_binding:=bind_key(strlit "original").
Definition original_phrase:=Eval vm_compute in match first_mark_before_call original_binding (strlit "get_storage_original")
opcode with Some p=>p|None=>Skip end.
Local Example original_checked:contextual_prefix_check (fun _=>false) original_binding original_calls opcode=true.
Proof. vm_compute;reflexivity. Qed.
Theorem sstore_before_original {F}(h x:state 64 F)(P:state 64 F->Prop)site args:
code h=guest_table ->P(state_frame h) ->
lexical_frame_calls (function_body guestFn_op_sstore) h P original_calls ->
lreach (function_body guestFn_op_sstore) h site x ->calls_here site(strlit "get_storage_original")args ->
P(state_frame x) /\site=original_phrase.
Proof.
intros C Init Calls At Here.
destruct(first_mark_run original_binding (strlit "get_storage_original") (function_body guestFn_op_sstore)
original_phrase h x site args eq_refl At Here)as(mid & Prefix & Rest).
pose proof(lexical_prefix_state_frame _ h P (fun _=>false) original_binding original_calls _ _ _ _ C
ltac:(intros p Bad;discriminate) Calls Prefix original_checked (lr0 _ _) Init)as Ready.
unfold original_phrase in Rest.
apply lreach_deccall_inv in Rest;destruct Rest as[[-> ->]|(b & ls & rt & v & u & _ & _ & _ & _ & Later)].
- split;[exact Ready|reflexivity].
- exfalso;refine(ncall_reach _ _ _ _ _ _ _ Later Here);vm_compute;reflexivity.
Qed.
End Qz2132.

Module Qz2133.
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
Import Qz2132 Qz3 Qz1 Qz10c6 Qz16f1 Qz1686 Qz31f Qz7e Qz5 Qz100d.
Import Qz16ea.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate guest_table guestAst.

Local Abbreviation opcode:=(function_body guestFn_op_sstore).
Definition current_phrase:=match original_phrase with DecCall _ _ _ _ q=>q|_=>panLang.Skip end.
Definition read_args:list(exp 64):=[Var Local(strlit "target");Var Local(strlit "key")].

Lemma sstore_current_site {F}(h x:state 64 F)site args:
lreach opcode h site x ->calls_here site(strlit "get_storage")args ->
site=current_phrase /\
exists prior p ls rt v z,lreach opcode h original_phrase prior /\
calls_here original_phrase(strlit "get_storage_original")read_args /\
Qz7e.entry_call prior(strlit "get_storage_original")read_args p ls rt /\
evaluate(p,set_locals ls(dec_clock prior))=(Some(panSem.Return v),z) /\
x=set_var(strlit "original")v(set_locals(locals prior)z).
Proof.
intros At Here.
destruct(first_mark_run original_binding (strlit "get_storage") opcode
original_phrase h x site args eq_refl At Here)as(mid & Prefix & Rest).
unfold original_phrase in Rest.
apply lreach_deccall_inv in Rest;destruct Rest as[[-> _]|(b & ls & rt & v & u & En & Call & _ & _ & Later)].
{ destruct Here as[Bad _];discriminate. }
apply lreach_deccall_inv in Later;destruct Later as[[-> ->]|(p & l & r & w & z & _ & _ & _ & _ & Next)].
- split;[reflexivity|exists mid,b,ls,rt,v,u].
split;[exact(caller_path_lexical _ _ _ _ _ Prefix)|].
split;[split;reflexivity|exact(conj En(conj Call eq_refl))].
- exfalso;refine(ncall_reach _ _ _ _ _ _ _ Next Here);vm_compute;reflexivity.
Qed.

Lemma current_address_entry {F}(x:state 64 F)target args p ls rt:
code x=guest_table ->has_word x(strlit "target")target ->
calls_here current_phrase(strlit "get_storage")args ->
Qz7e.entry_call x(strlit "get_storage")args p ls rt ->
p=(function_body guestFn_get_storage) /\has_word(set_locals ls(dec_clock x))(strlit "addr")target.
Proof.
intros C T [_ <-] (vs & A & L & _).
change(OPT_MMAP(eval x)[Var Local(strlit "target");Var Local(strlit "key")]=Some vs)in A.
unfold has_word in T;cbn[OPT_MMAP eval]in A;rewrite T in A.
destruct(FLOOKUP(locals x)(strlit "key"))as[key|]eqn:K;rewrite ?K in A;try discriminate A.
injection A as <-.
assert(Fn:FLOOKUP guest_table(strlit "get_storage")=
Some([(strlit "addr",One);(strlit "key",One)],((function_body guestFn_get_storage),Comb[One;One;One;One])))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite C,Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
split;[reflexivity|unfold has_word;cbn[set_locals locals ZIP map fst];lk;reflexivity].
Qed.
End Qz2133.

Module Qz2134.
Import Qz9fd Qz9e3 Qz891.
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
Import Qz1ef2 Qz1cc4 Qz20dd Qz1a55 Qz1a6b Qz1d6e Qz1f20 Qz1f1f Qz1f22 Qz1aa1 Qzd62 Qz3 Qz1 Qz436 Qz1a85 Qzd57 Qzea5 Qz17 Qzdfe Qz1aa8 Qz1aaa Qz2ff Qz60f Qz13d7 Qz63b Qz7e Qz12f9 Qz50 Qz1a3 Qz5 Qz1d Qz9ec Qz1f31 Qz6b7 Qz1830.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Local Abbreviation original:=(function_body guestFn_get_storage_original).

Theorem original_read_joint {F}(head c t:state 64 F)bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items addr v ws cache kb:
let builder:=BuilderKeyBuffer buf in
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let R:=fun x=>floored_rows x bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items in
mapped c ->has_word c(strlit "addr")addr ->
FLOOKUP(globals c)sk_key=Some(ValWord(block_key_address bs)) ->storage_key_order bs tx ->
w2n pl+64<=w2n bs ->w2n(block_key_address bs)+64<=w2n log ->w2n log+journal_bytes<=w2n tx ->
w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->
cache_prefix c ws cache kb bs pl rows n bo arr tx log builder msg fence first ->
account_block_key c bs addr ->
(forall before last,reached original c after_storage_mark before ->has_word before(strlit "addr")addr ->
cache_prefix before ws cache kb bs pl rows n bo arr tx log builder msg fence first ->G before ->R before ->evaluate(after_storage_mark,before)=(Some(panSem.Return v),last) ->
clock t<=clock last ->G last /\R last) ->
G c ->R c ->evaluate(original,c)=(Some(panSem.Return v),t) ->G t /\R t.
Proof.
intros builder G R M Addr Sk Order PL Gap After O BA Low Cache Key Witness Gc Rc Run.
assert(Before:w2n bs+80<=w2n log)by(pose proof(proj1 Order);lia).
assert(Move:forall x y,state_frame y=state_frame x ->G x /\R x ->G y /\R y).
{ intros x y Eq (Gx & Rx);split.
- exact(beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x y Eq Gx).
- exact(rows_frame_step x y bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After Eq Rx). }
destruct(original_read_split original c c t addr v (reached_root _ _) (proj1 M) Addr Run)
as[Frame|(mark & marked & before & done_ & value & AtMark & Entry & K & Write & Next & Ab & AtWitness & Read & Exit)].
- exact(Move c t Frame(conj Gc Rc)).
- destruct(Move c mark Entry(conj Gc Rc))as(Gk & Rk).
pose proof(storage_block_preserves head mark marked bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items addr value
(path_mapped _ _ _ _ M AtMark) After (account_block_key_frame_k c mark bs addr Entry Key) Gk Rk K Write)as(Slab & W).
destruct(Move marked before Next W)as(Gb & Rb).
apply(Move done_ t Exit).
pose proof(block_storage_cache mark marked bs pl rows n bo arr tx log builder msg fence first ws cache kb addr value
(cache_frame_eq c mark ws cache kb bs pl rows n bo arr tx log builder msg fence first Entry Cache)
(account_block_key_frame_k c mark bs addr Entry Key) (path_mapped _ _ _ _ M AtMark) K Write)as Ck.
apply(Witness before done_ AtWitness Ab (cache_frame_eq marked before ws cache kb bs pl rows n bo arr tx log builder msg fence first Next Ck) Gb Rb Read).
assert(Bound:clock(snd(evaluate(original,c)))<=clock(snd(evaluate(after_storage_mark,before)))).
{ clear -AtWitness;induction AtWitness;[reflexivity|].
eapply N.le_trans;[exact IHAtWitness|exact(child_exit_clock _ _ _ _ H)]. }
rewrite Run,Read in Bound;exact Bound.
Qed.
Theorem beacon_get_storage_original input ctxt s0 k lower sys head c t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items addr v ws item kb:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let R:=fun x=>floored_rows x bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items in
mapped start ->reached Qz1d.entry_call start main sys ->reached main sys original c ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
w2n sponge_frontier<=w2n pl ->input_nibble_order start pl ->witness_cache_after_workspaces start ws ->
has_word c(strlit "addr")addr ->
FLOOKUP(globals c)sk_key=Some(ValWord(block_key_address bs)) ->storage_key_order bs tx ->
w2n pl+64<=w2n bs ->w2n(block_key_address bs)+64<=w2n log ->w2n log+journal_bytes<=w2n tx ->
w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->
account_block_key c bs addr ->
cache_prefix c ws item kb bs pl rows n bo arr tx log builder msg fence first ->
storage_cache_gap bs pl bo tx log msg fence items item ->
FLOOKUP(globals head)nibble_key=FLOOKUP(globals(startup_mpt_state start))nibble_key ->
apart_from (storage_input_prefix pl) item ->
G c ->R c ->evaluate(original,c)=(Some(panSem.Return v),t) ->lower<=clock t ->G t /\R t.
Proof.
intros D start main builder G R Map Sys At U P Sponge Order Work Addr Sk KeyOrd PL Gap After O BA Low Key Cache Sep HeadNib InputGap Gc Rc Run Time.
pose proof(reached_trans _ _ _ _ _ _ Sys At)as Root.
refine(original_read_joint head c t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items addr v ws item kb
(path_mapped _ _ _ _ Map Root) Addr Sk KeyOrd PL Gap After O BA Low Cache Key _ Gc Rc Run).
intros before last Site _ Cb Gb Rb Read Cut.
pose proof(reached_trans _ _ _ _ _ _ At Site)as Visit.
pose proof(proj1 Cb)as(hp & Ptr & _ & Limit & _ & Ready).
pose proof Work as Proj.
destruct Proj as(_ & _ & _ & nib & Nib & _).
pose proof(initialized_system_nibble_origin input ctxt s0 k sys after_storage_mark before D Sys Visit)as Eq.
assert(End:lower<=clock last)by lia.
refine(storage_witness_joint input ctxt s0 k sys head before last bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items nib lower v D Sys Visit U P Gb Rb PL _ After O BA Low Sponge (eq_trans Eq Nib) (Order nib Nib) (eq_trans HeadNib Nib) _ _ Read End).
- destruct KeyOrd;lia.
- apply(cache_sites_from_owned_storage input ctxt s0 k sys before hp ws item lower _ D Sys Visit U P Ptr Limit Work Ready InputGap).
rewrite Read;exact End.
- apply(cache_sites_from_owned_storage input ctxt s0 k sys before hp ws item lower _ D Sys Visit U P Ptr Limit Work Ready
(storage_cache_gap_at before bs pl rows n bo arr tx log builder msg fence first items ws item kb Cb Sep)).
rewrite Read;exact End.
Qed.
End Qz2134.

Module Qz2135.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import panLang.
Import Qz464 Qz2132 Qz1d95 Qz3 Qz1710 Qz16f5 Qz7f Qz16ea Qz1688 Qz17 Qza4 Qz1a6 Qz31f Qz7e Qz5 Qz49 Qz100d Qz1a8 Qz9ec Qz6b7.
Open Scope N_scope.
Import extra.
Local Opaque evaluate guest_table guestAst.


Import ListNotations.
Local Abbreviation opcode:=(function_body guestFn_op_sstore).

Local Lemma any_pop_call {F}(s:state 64 F) b ls rt v z ev args:code s=guest_table ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->
Qz7e.entry_call s(strlit "stack_pop")args b ls rt ->evaluate(b,set_locals ls(dec_clock s))=(Some(panSem.Return v),z) ->
globals z=globals s /\memaddrs z=memaddrs s /\be z=be s /\code z=code s /\forall a,a<>(ev+n2w 16)%w ->memory z a=memory s a.
Proof.
intros C Ev En Run.
pose proof(Qz1688.lookup_body s _ _ _ _ _ _ _ _ C En pop_lookup)as ->.
pose proof Run as Run';cbn[function_body guestFn_stack_pop body]in Run'.
destruct(returned_decl _ _ _ _ _ _ _ Run')as(sv & _ & Read & _ & _).
destruct(ld1 _ _ sv Read)as(ad & _ & ->).
destruct(stack_pop_frame(set_locals ls(dec_clock s))z ev(match memory s ad with Word w=>w end)v Ev ltac:(change(eval(set_locals ls(dec_clock s))(gas_load(strlit "ev")16)=Some(Val(memory s ad)))in Read;rewrite Read;destruct(memory s ad);reflexivity)Run)as(Gz & _ & Mz).
destruct(evaluate_invariants _ _ _ _ Run)as(Dz & _ & Bz & _).
repeat split;try assumption;try exact(evaluate_code_invariant _ _ _ _ Run).
Qed.

Definition sstore_stack_cells(ev a:word 64):=
a=(ev+n2w 16)%w \/a=(ev+n2w 64)%w \/a=(ev+n2w 184)%w.

Theorem prefix_effect {F}(h x z:state 64 F) ev kb bs site f args body ls rt v:
mapped h ->FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->
w2n kb+32<=scratchStart ->w2n(block_key_address bs)+52<=dimword 64 ->
lreach opcode h site x ->calls_here site f args ->prefix_call f=true ->
Qz7e.entry_call x f args body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->
FLOOKUP(globals x)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals x)sk_key=Some(ValWord(block_key_address bs)) ->
globals z=globals x /\
((forall a,~sstore_stack_cells ev a -> memory z a=memory x a) \/
unchanged_around_bytes x z(w2n kb)32 \/unchanged_around_bytes x z(w2n(block_key_address bs))52).
Proof.
intros M Key Fit Room At Here Allow En Run Ex Sk.
pose proof(lreach_code _ _ _ _ (proj1 M) At)as C.
unfold prefix_call in Allow;apply orb_true_iff in Allow as[Names|Read].
2:{ destruct En as(vs & _ & Lk & _);rewrite C in Lk.
pose proof(arithmetic_reader_sound 8 f Read vs body ls rt Lk(set_locals ls(dec_clock x)) z _ C Run)as Eq.
split;[exact(f_equal snd Eq)|left;intros a _;rewrite(f_equal fst Eq:memory z=memory x);reflexivity]. }
apply existsb_exists in Names as(q & I & E);apply bool_decide_spec in E;subst q.
cbn[List.map List.In]in I;destruct I as[<-|[<-|[<-|[<-|[]]]]].
- destruct(any_pop_call x body ls rt v z ev args C Ex En Run)as(G & _ & _ & _ & W).
split;[exact G|left;intros a N;apply W;intro Eq;apply N;now left].
- destruct(storage_key_around guestFn_op_sstore h x z site args body ls rt _ kb
(or_intror(or_introl eq_refl))(proj1 M)Key Fit At Here En Run Logic.I)as(G & W).
split;[exact G|right;now left].
- pose proof(Qz1688.lookup_body _ _ _ _ _ _ _ _ _ C En iwsk_lookup)as ->.
destruct(iwsk_frame(set_locals ls(dec_clock x))z v(block_key_address bs)C Sk Room Run)as(G & _ & _ & _ & W & _).
split;[exact G|right;right;exact W].
- pose proof(Qz1688.lookup_body _ _ _ _ _ _ _ _ _ C En Qz16f5.charge_lookup)as ->.
destruct(charge_gas_frame (set_locals ls(dec_clock x))z ev v Ex Run)as(G & W).
split;[exact G|left;intros a N;apply W;intro Eq;apply N;right;auto].
Qed.
End Qz2135.

Module Qz2136.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import panLang.
Import Qz1d93 Qz1d94 Qz2135 Qz46 Qze5 Qzf1d Qzf1e Qzdfe Qza4 Qzd6c Qz5 Qz9ec Qz4b.
Open Scope N_scope.
Import extra.
Local Opaque evaluate guest_table guestAst.


Import ListNotations.

Lemma stack_cells_high ev a:
frame_record ev ->sstore_stack_cells ev a -> w2n heap_limit<=w2n a.
Proof.
intros (Start & Top & _) [->|[->| ->]];change scratchStart with (w2n heap_limit)in Start;
change scratchEnd with 2965299200 in Top;
rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.

Lemma sstore_links_step {F}(x z:state 64 F)bs pl rows n bo arr tx log builder msg fence first ev (kb:word 64) a b:
frame_record ev ->88<=w2n kb ->w2n kb+128<=w2n bs ->storage_key_order bs tx ->
linked_driver_memory x bs pl rows n bo arr tx log builder msg fence first ev a b ->
runtime_message_tables z bs pl rows n bo arr tx log builder msg fence first ->
memaddrs z=memaddrs x ->be z=be x ->
((forall addr,~sstore_stack_cells ev addr ->memory z addr=memory x addr) \/
unchanged_around_bytes x z(w2n kb)32 \/unchanged_around_bytes x z(w2n(block_key_address bs))52) ->
exists c d,linked_driver_memory z bs pl rows n bo arr tx log builder msg fence first ev c d.
Proof.
intros Fr Lo Hi Order Links Rz D B Effect.
pose proof Links as(Rx & (hp & Car) & L).
destruct Effect as[Stack|[Key|Sk]].
- pose proof(linked_cold x bs pl rows n bo arr tx log builder msg fence first ev kb a b Links Lo Hi)as Q.
assert(Safe:forall p,Qz1d93.link_cell msg ev p ->~sstore_stack_cells ev p).
{ intros p Link Bad.
pose proof(Qz1d93.link_bounds x bs pl rows n bo arr tx log builder msg fence first ev kb Rx Fr Lo Hi p Link)as(_ & Bound).
destruct Fr as(_ & Top & _);change scratchEnd with 2965299200 in Top.
destruct Bad as[->|[->| ->]];rewrite frame_slot_offset in Bound by(change(dimword 64)with 18446744073709551616;lia);lia. }
destruct(Qz1d93.cold_step bs msg ev kb Lo Hi x z (sstore_stack_cells ev) Q D B Stack Safe (fun p H=>or_introl(stack_cells_high ev p Fr H)))as(fl & a' & b' & New & _).
exists a',b';split;[exact Rz|split;[now exists fl|]].
exact(Qz1d93.links_keep msg ev x z L(fun p Link=>Stack p(Safe p Link))).
- pose proof(linked_cold x bs pl rows n bo arr tx log builder msg fence first ev kb a b Links Lo Hi)as Q.
set(W:=fun p:word 64=>~(w2n p+8<=w2n kb \/w2n kb+32<=w2n p)).
assert(Safe:forall p,Qz1d93.link_cell msg ev p ->~W p).
{ intros p Link Bad;apply Bad;right.
pose proof(Qz1d93.link_bounds x bs pl rows n bo arr tx log builder msg fence first ev kb Rx Fr Lo Hi p Link).
destruct Order;lia. }
destruct(Qz1d93.cold_step bs msg ev kb Lo Hi x z W Q D B (fun p N=>Key p(NNPP _ N)) Safe (fun p H=>or_intror H))as(fl & c & d & New & _).
exists c,d;split;[exact Rz|split;[now exists fl|]].
exact(Qz1d93.links_keep msg ev x z L(fun p Link=>Key p(NNPP _ (Safe p Link)))).
- destruct(key_buffer_child_rows x z bs pl rows n bo arr tx log builder msg fence first ev hp a b Rx Car L Fr Order D B Sk)as(New & Lz).
exists a,b;split;[exact Rz|split;[now exists hp|exact Lz]].
Qed.
End Qz2136.

Module Qz2137.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qzd6b Qz6b5 Qzdb Qz3 Qz1 Qz46 Qz183 Qz17 Qzc30 Qz115a Qzefa Qzefd Qzdea Qzd6c Qz5 Qz67b Qz9fd Qzf76 Qz6b0 Qzd66 Qz889.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import lemmas.
Import panLang.
Import Parameters.
Import alignment.
Theorem storage_set_keeps_read_indexes {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first tab key value ret:
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->read_indexes s bs tx ->(gas_cell s tx 24=Word tab \/gas_cell s msg 160=Word tab) ->
mapped s ->has_word s(strlit "t")tab ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->read_indexes t bs tx.
Proof.
intros Tables Idx Field M T K V Run.
pose proof Tables as(hp & old & fresh & warm & H & Al & Lim & BsLo & TxLo & Fence & Msg & Hi & BG & TG & Block & Tx & Warm & Group & ND & Bounds).
assert(Member:exists r,List.In r((old++fresh)++warm) /\table_address r=tab /\table_bytes r=52).
{ destruct Field as[Field|Field].
- set(spec:=Build_record_table 24 52 56 32).
assert(Mem:List.In spec tx_rows)by(right;right;left;reflexivity).
destruct(row_binding_member s tx tx_rows fresh spec Tx Mem)as(pre & r & post & Ef & ((_ & Cell) & Size & _)).
exists r;split;[apply in_or_app;left;apply in_or_app;right;rewrite Ef;apply in_elt|].
change(gas_cell s tx 24=Word(table_address r))in Cell;split;[congruence|exact Size].
- set(spec:=Build_record_table 160 52 56 4).
assert(Mem:List.In spec message_access_rows)by(right;left;reflexivity).
destruct(row_binding_member s msg message_access_rows warm spec Warm Mem)as(pre & r & post & Ef & ((_ & Cell) & Size & _)).
exists r;split;[apply in_or_app;right;rewrite Ef;apply in_elt|].
change(gas_cell s msg 160=Word(table_address r))in Cell;split;[congruence|exact Size]. }
destruct Member as(r & Ir & <- & Size).
destruct(proj1 Group r Ir)as(Ready & Away).
destruct(setter_layout_globals s t hp ret M H Al Lim Run)as(_ & stop & Hp & Ast & Span).
pose proof(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
pose proof(reusable_set_segment s t hp r key value ret Ready H Lim M T K V Run)as W.
assert(Record:forall base len off,message_table_regions bs pl rows n bo arr tx log builder fence first base len ->off+8<=len ->gas_cell t base off=gas_cell s base off).
{ intros base len off Own Fit;destruct(Bounds base len Own)as(L & Le & End);unfold gas_cell.
apply(W base len _ L Le End (proj1(apart_as_segments _ _)Away base len Own));unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia. }
apply(read_indexes_transfer s t bs pl rows n bo arr tx log builder msg fence first hp stop Tables Idx H Hp (proj1 Span)Dom Byte).
- apply(Record tx 72);[left;right;auto|lia].
- apply(Record bs 80);[left;left;left;auto|lia].
- intros base off q Which Slot Row _ b len a Seg C.
assert(Find:forall rw rs items base, (forall i,List.In i items ->List.In i((old++fresh)++warm)) ->List.Forall2(represents_block_row s base)rs items ->List.In rw rs ->
leaf_table_slot s base(record_offset rw)(table_address q) ->List.In q((old++fresh)++warm) /\table_bytes q=record_key_size rw).
{ intros rw rs items owner Side Bind Member QS.
destruct(row_binding_member s owner rs items rw Bind Member)as(p & actual & z & Eq & ((_ & Sc) & Wi & _)).
assert(I:List.In actual((old++fresh)++warm))by(apply Side;rewrite Eq;apply in_elt).
assert(q=actual)by(apply(reusable_address_unique s hp hp q actual(proj1 Row)(proj1(proj1 Group actual I)));pose proof(proj2 QS);congruence).
subst actual;auto. }
assert(Q:List.In q((old++fresh)++warm) /\table_bytes q=20).
{ destruct Which as[(-> & ->)|(-> & ->)].
- apply(Find account_index_table _ old bs ltac:(intros;apply in_or_app;left;apply in_or_app;auto) Block);[apply in_or_app;right;left;reflexivity|exact Slot].
- apply(Find (Build_record_table 8 20 24 32) _ fresh tx ltac:(intros;apply in_or_app;left;apply in_or_app;auto) Tx);[left;reflexivity|exact Slot]. }
destruct Q as(Iq & Width).
assert(Ne:table_address r<>table_address q)by(intro Eq;pose proof(reusable_address_unique s hp hp r q Ready(proj1 Row)Eq)as ->;change(table_bytes q=52)in Size;lia).
pose proof Row as((Base & Wi & Str & Rep) & _);destruct(reusable_table_contents_segments s hp _ _ _ _ Rep Base Str b len Seg)as(L & N & End).
exact(W b len a L N End (proj1(apart_as_segments _ _)(proj2 Group r q Ir Iq Ne)b len Seg)C).
Qed.
End Qz2137.

Module Qz2138.
Import Qz16ea.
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
Import Qz993 Qz2137 Qzefc Qzf0a Qzdb Qz3 Qz16f3 Qz1 Qzf16 Qz17e Qz16f6 Qz1710 Qz16f8 Qze5 Qzf1d Qz17 Qzdfe Qzded Qz63 Qz3c Qz1187 Qz115a Qzf17 Qz50 Qz843 Qzd6c Qz5 Qz9fd Qz9ec Qz6b7 Qz170f Qz6b0 Qzd66 Qz889 Qz8c.
Open Scope N_scope.
Import ListNotations.
Local Opaque guest_table guestAst evaluate.

(* On a storage access the selected table is the second warm row.
   The 52-byte temporary key lies below the journal and the message. *)
Lemma warm_storage_indexes {F}(c t:state 64 F)bs pl rows n bo arr tx log builder msg fence first ev fl a b v:
mapped c ->frame_record ev ->FLOOKUP(globals c)(strlit "ev")=Some(ValWord ev) ->
FLOOKUP(globals c)sk_key=Some(ValWord(block_key_address bs)) ->
child_access_rows c fl ev a b ->child_message_links c ev msg ->storage_key_order bs tx ->
runtime_message_tables c bs pl rows n bo arr tx log builder msg fence first ->
read_indexes c bs tx ->evaluate(function_body guestFn_warm_storage_key,c)=(Some(panSem.Return v),t) ->
read_indexes t bs tx.
Proof.
intros M Fr Ev Sk Car Links Order Rx Idx Run.
pose proof(proj1 M)as C.
cbn[function_body guestFn_warm_storage_key body]in Run.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Run)as(vs1 & b1 & ls1 & rt1 & v1 & z1 & u1 & _ & L1 & Run1 & Tail & ->).
assert(Cc:code c=guest_table)by exact C.
unfold lookup_code in L1;lazymatch type of L1 with context[code ?st]=>assert(Cst:code st=guest_table)by exact C;rewrite Cst,skc_lookup in L1 end;destruct(_ && _)%bool in L1;[injection L1 as <- <- <-|discriminate L1].
set(c1:=set_locals(FEMPTY |++ list.ZIP(map fst[(strlit "addr",One);(strlit "key",One)],vs1))(dec_clock c))in *.
assert(Sk1:FLOOKUP(globals c1)sk_key=Some(ValWord(block_key_address bs)))by exact Sk.
assert(Fit:w2n(block_key_address bs)+52<=dimword 64)by(destruct Order;pose proof(w2n_lt tx);lia).
pose proof(returning_storage_key_is_buffer c1 z1 _ v1 C Sk1 Fit Run1)as ->.
destruct(storage_key_range c1 z1 _ _ C Sk1 Fit Run1)as(G1 & U1).
destruct(evaluate_invariants _ _ _ _ Run1)as(D1 & _ & B1 & _).
assert(C1:code z1=guest_table)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Run1)C).
pose proof(rt_same c c1 _ _ _ _ _ _ _ _ _ _ _ _ Rx eq_refl eq_refl eq_refl eq_refl)as Rc1.
pose proof(returning_storage_key_keeps_runtime_tables c1 z1 bs pl rows n bo arr tx log builder msg fence first _ C Sk1 Order Rc1 Run1)as Rz1.
destruct(key_buffer_child_rows c1 z1 bs pl rows n bo arr tx log builder msg fence first ev fl a b Rc1(child_access_rows_frame c c1 fl ev a b eq_refl Car)Links Fr Order D1 B1 U1)as(Car1 & Lz1).
set(x1:=set_var(strlit "k")(ValWord(block_key_address bs))(set_locals(locals c)z1))in Tail.
destruct(seq_call_ret _ _ _ _ _ _ Tail)as(m & Em & Er).
destruct(ordinary_call_exit _ _ x1 m None Em Logic.I)as(vs2 & p2 & ls2 & rt2 & v2 & u2 & A2 & Lk2 & Run2 & _ & ->).
assert(Cx1:code x1=guest_table)by exact C1.
assert(Ev1:FLOOKUP(globals x1)(strlit "ev")=Some(ValWord ev))by(change(FLOOKUP(globals z1)(strlit "ev")=Some(ValWord ev));rewrite G1;exact Ev).
assert(Kl:FLOOKUP(locals x1)(strlit "k")=Some(ValWord(block_key_address bs)))by(unfold x1;lk;reflexivity).
destruct(hset_entry x1 ev(block_key_address bs)vs2 p2 ls2 rt2 Cx1 Ev1 Kl A2 Lk2)as(tab & -> & Slot & T & K & V).
set(e:=set_locals ls2(dec_clock x1))in *.
pose proof Car1 as(_ & Pb1 & _).
assert(Tb:table_address b=tab)by(rewrite Pb1;unfold load_table;change(memory z1)with(memory x1);unfold gas_cell in Slot;rewrite Slot;reflexivity).
assert(Field:gas_cell e(owner_record warm_fields bs tx msg)(record_offset(Build_record_table 160 52 56 4))=Word(table_address b)).
{ unfold gas_cell in *;cbn[owner_record record_offset];rewrite Tb;exact(theword_cell x1 _ _ tab Slot(proj2 Lz1)). }
assert(Re:runtime_message_tables e bs pl rows n bo arr tx log builder msg fence first)
by exact(rt_same z1 e _ _ _ _ _ _ _ _ _ _ _ _ Rz1 eq_refl eq_refl eq_refl eq_refl).
assert(Me:mapped e)by(split;[exact Cx1|change(memaddrs z1=ordinaryDomain);rewrite D1;exact(proj2 M)]).
assert(Final:state_frame(leave_local c u1(strlit "k"))=state_frame u2).
{ change(state_frame u1=state_frame u2).
rewrite evaluate_eqn in Er;cbn[evaluate_body eval]in Er;destruct(_<=?_)in Er;injection Er as _ <-;reflexivity. }
apply(read_indexes_state_frame u2 _ bs tx Final).
refine(storage_set_keeps_read_indexes e u2 bs pl rows n bo arr tx log builder msg fence first tab _ _ v2 Re _ _ Me T K V Run2).
- apply(read_indexes_state_frame z1 e bs tx eq_refl).
exact(read_indexes_key_copy c1 z1 bs pl rows n bo arr tx log builder msg fence first Rc1
(read_indexes_state_frame c c1 bs tx eq_refl Idx)(proj1 Order)(proj2 Order)G1 D1 B1 U1).
- right;rewrite <-Tb;exact Field.
Qed.

Lemma transaction_storage_indexes {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first key:
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->
read_indexes s bs tx ->mapped s ->has_word s(strlit "k")key ->
evaluate(mark_read_call 24 "k",s)=(None,t) ->read_indexes t bs tx.
Proof.
intros G Idx M Key Run.
set(row:=Build_record_table 24 52 56 32).
assert(Member:List.In row tx_rows)by(unfold row,tx_rows;cbn[List.In];tauto).
pose proof G as(hp & old & fresh & warm & H & Al & Lim & BsLo & TxLo & Fence & Msg & Hi & BG & TG & Block & Tx & Warm & Group & ND & Bounds).
destruct(row_binding_member s tx tx_rows fresh row Tx Member)as(pre & item & post & _ & (Slot & _)).
destruct(returning_mark_read s t (record_offset row) "k" tx (table_address item)key (proj1 M) TG Slot Key Run)
as(en & fin & rv & T & K & V & Entry & Body & Exit).
assert(Me:mapped en)by(change(mapped(state_frame en));rewrite Entry;exact M).

assert(SlotE:gas_cell en tx (record_offset row)=Word(table_address item))by(change(gas_cell(state_frame en)tx(record_offset row)=Word(table_address item));rewrite Entry;exact(proj2 Slot)).
apply(read_indexes_state_frame fin t bs tx Exit).
exact(storage_set_keeps_read_indexes en fin bs pl rows n bo arr tx log builder msg fence first _ _ _ rv
(runtime_msg_state_frame s en _ _ _ _ _ _ _ _ _ _ _ _ Entry G)
(read_indexes_state_frame s en bs tx Entry Idx)(or_introl SlotE) Me T K V Body).
Qed.
End Qz2138.

Module Qz2139.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import panLang.
Import Qz1ef2 Qz1cc4 Qz1a55 Qz1a6b Qz1f15 Qz2132 Qz2135 Qz2136 Qz1d6e Qz1f1c Qzd62 Qz3 Qz2a5 Qzf16 Qz1710 Qz1a85 Qze5 Qz1688 Qzd57 Qz12dd Qzf1e Qz17 Qzdfe Qz1aa8 Qz1aaa Qz2ff Qz31f Qz50 Qz51 Qz5 Qz100d Qz9ec Qz6b7 Qz4b.
Import Qza4 Qz7e.
Import Qz115a Qz2138 Qzf17.
Open Scope N_scope.
Import extra.
Local Opaque evaluate guest_table guestAst.


Import ListNotations.
Local Example warm_ev:call_global_check(strlit "ev")(preserves_key(strlit "ev") 8)(function_body guestFn_warm_storage_key)=true.
Proof. vm_compute;reflexivity. Qed.

Local Abbreviation opcode:=(function_body guestFn_op_sstore).

Theorem sstore_prelude_sites {F}(head h:state 64 F)bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b ws cache:
let builder:=BuilderKeyBuffer buf in
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let R:=fun s=>floored_rows s bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items in
mapped h ->linked_driver_memory h bs pl rows n bo arr tx log builder msg fence first ev a b ->
FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->frame_record ev ->
FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->FLOOKUP(globals head)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n pl ->
FLOOKUP(globals h)sk_key=Some(ValWord(block_key_address bs)) ->
storage_key_order bs tx ->w2n pl+64<=w2n bs ->w2n(block_key_address bs)+64<=w2n log ->
w2n log+journal_bytes<=w2n tx ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->
(forall q u,lreach(function_body guestFn_op_sstore)h q u ->FLOOKUP(globals u)sk_key=Some(ValWord(block_key_address bs))) ->
G h ->R h ->cache_prefix h ws cache kb bs pl rows n bo arr tx log builder msg fence first ->
(forall x site args,lreach (function_body guestFn_op_sstore) h site x ->calls_here site(strlit "get_storage_original")args ->
(forall ptr,w2n pl<=w2n ptr ->w2n ptr+8<=w2n bs ->memory x ptr=memory h ptr) /\
G x /\R x /\cache_prefix x ws cache kb bs pl rows n bo arr tx log builder msg fence first /\
(forall addr,account_block_key h bs addr ->account_block_key x bs addr) /\site=original_phrase) /\
(forall x site args body ls rt v z,lreach opcode h site x ->calls_here site(strlit "warm_storage_key")args ->
Qz7e.entry_call x(strlit "warm_storage_key")args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->(G z /\R z) /\(read_indexes x bs tx ->read_indexes z bs tx) /\
(exists c d,linked_driver_memory x bs pl rows n bo arr tx log builder msg fence first ev c d)).
Proof.
intros builder G R M Links Ev Fr Kb KeyHead K88 Kpl Sk Order PL Gap After O BA Low All Gh Rh Ch.
assert(Before:w2n bs+80<=w2n log)by(destruct Order;lia).
set(P:=fun u:state 64 F=>(forall ptr,w2n pl<=w2n ptr ->w2n ptr+8<=w2n bs ->memory u ptr=memory h ptr) /\
FLOOKUP(globals u)(strlit "ev")=Some(ValWord ev) /\G u /\R u /\
cache_prefix u ws cache kb bs pl rows n bo arr tx log builder msg fence first /\
forall addr,account_block_key h bs addr ->account_block_key u bs addr).
assert(Move:forall u z,state_frame z=state_frame u ->P u ->P z).
{ intros u z Eq (Sl & E & Gu & Ru & Cu & K).
split;[rewrite (f_equal (@memory 64 _) Eq:memory z=memory u);exact Sl|].
split;[rewrite (f_equal (@globals 64 _) Eq:globals z=globals u);exact E|].
split;[exact(beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop u z Eq Gu)|].
split;[exact(rows_frame_step u z bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After Eq Ru)|].
split;[exact(cache_frame_eq u z ws cache kb bs pl rows n bo arr tx log builder msg fence first Eq Cu)|].
intros addr A;exact(account_block_key_frame_k u z bs addr Eq(K addr A)). }
assert(Initial:P h)by(split;[intros;reflexivity|exact(conj Ev(conj Gh(conj Rh(conj Ch(fun addr A=>A)))))]).
set(Q:=fun u:state 64 F=>P u /\exists c d,linked_driver_memory u bs pl rows n bo arr tx log builder msg fence first ev c d).
assert(MoveQ:forall u z,state_frame z=state_frame u ->Q u ->Q z).
{ intros u z Eq (Prior & c & d & L).
split;[exact(Move u z Eq Prior)|exists c,d].
exact(linked_driver_same_data u z bs pl rows n bo arr tx log builder msg fence first ev c d
(f_equal (@memory_globals _) Eq)(f_equal (@memaddrs 64 _) Eq)(f_equal (@be 64 _) Eq)L). }
assert(Qh:Q h)by(split;[exact Initial|now exists a,b]).
assert(KB:w2n kb+128<=w2n bs)by lia.
pose proof(proj1 Links)as(hp & _ & _ & _ & _ & _ & Lim & BT & TF & FM & MF & FH & _).
assert(Fit:w2n kb+32<=scratchStart)by(change(w2n heap_limit)with scratchStart in Lim;lia).
assert(PrefixSlab:forall (u z:state 64 F),
(forall ptr,w2n pl<=w2n ptr ->w2n ptr+8<=w2n bs ->memory u ptr=memory h ptr) ->
((forall ptr,~sstore_stack_cells ev ptr ->memory z ptr=memory u ptr) \/
unchanged_around_bytes u z(w2n kb)32 \/unchanged_around_bytes u z(w2n(block_key_address bs))52) ->
forall ptr,w2n pl<=w2n ptr ->w2n ptr+8<=w2n bs ->memory z ptr=memory h ptr).
{ intros u z Prior [S|[W|W]] ptr L H;rewrite <-(Prior ptr L H).
- apply S;intro Bad;pose proof(stack_cells_high ev ptr Fr Bad);lia.
- apply W;right;lia.
- apply W;left;destruct Order;lia. }
assert(Calls:lexical_frame_calls opcode h Q prefix_call).
{ intros q u f argv bdy ls rt Visit Call Allowed En z v Run Pre.
destruct(MoveQ (state_frame u) u eq_refl Pre)as((Sl & E & Gu & Ru & Cu & K) & c & d & Lu).
destruct(prefix_effect h u z ev kb bs q f argv bdy ls rt v M Kb Fit ltac:(pose proof(w2n_lt log);lia)
Visit Call Allowed En Run E (All q u Visit))as(Gl & Eff).
pose proof(path_mapped _ _ _ _ M(lreach_reached _ _ _ _ Visit))as Mu.
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
destruct(sload_buffer_step head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop u z
prior kbuf address lo items kb Mu Gu Ru KeyHead K88 Kpl Order PL Gap After O BA Low Gl D B)
as(Gz & Rz & Kz & Cz).
- destruct Eff as[S|W];[left|now right].
intros ptr H;apply S;intro Bad;pose proof(stack_cells_high ev ptr Fr Bad);lia.
- apply(MoveQ z (state_frame z) eq_refl).
split;[split;[exact(PrefixSlab u z Sl Eff)|]|];[exact(conj(eq_trans(f_equal (fun gs=>FLOOKUP gs(strlit "ev"))Gl)E)
(conj Gz(conj Rz(conj(Cz ws cache Cu)(fun addr A=>Kz addr(K addr A))))))|].
pose proof Rz as(_ & (_ & _ & _ & _ & _ & Tables & _) & _).
exact(sstore_links_step u z bs pl rows n bo arr tx log builder msg fence first ev kb c d Fr K88 KB Order Lu Tables D B Eff). }
assert(Whole:lexical_frame_calls opcode h P original_calls).
{ intros q u f argv bdy ls rt Visit Call Allowed En z v Run Pre.
destruct(Move (state_frame u) u eq_refl Pre)as(Sl & E & Gu & Ru & Cu & K).
unfold original_calls in Allowed;apply orb_true_iff in Allowed as[Prefix|Warm].
- destruct(prefix_effect h u z ev kb bs q f argv bdy ls rt v M Kb Fit ltac:(pose proof(w2n_lt log);lia)
Visit Call Prefix En Run E (All q u Visit))as(Gl & Eff).
pose proof(path_mapped _ _ _ _ M(lreach_reached _ _ _ _ Visit))as Mu.
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
destruct(sload_buffer_step head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop u z
prior kbuf address lo items kb Mu Gu Ru KeyHead K88 Kpl Order PL Gap After O BA Low Gl D B)
as(Gz & Rz & Kz & Cz).
+ destruct Eff as[S|W];[left|now right].
intros ptr H;apply S;intro Bad;pose proof(stack_cells_high ev ptr Fr Bad);lia.
+ apply(Move z (state_frame z) eq_refl).
split;[exact(PrefixSlab u z Sl Eff)|].
split;[rewrite Gl;exact E|exact(conj Gz(conj Rz(conj(Cz ws cache Cu)(fun addr A=>Kz addr(K addr A))))) ].
- apply bool_decide_spec in Warm;subst f.
pose proof(sstore_before_warm h u Q q argv (proj1 M)(MoveQ h (state_frame h) eq_refl Qh)Calls Visit Call)as Ready.
destruct(MoveQ (state_frame u) u eq_refl Ready)as(_ & c & d & _ & (fl & Car) & L).
pose proof(path_mapped _ _ _ _ M(lreach_reached _ _ _ _ Visit))as Mu.
pose proof(Qz1688.lookup_body _ _ _ _ _ _ _ _ _ (proj1 Mu) En wsk2_lookup)as ->.
set(en:=set_locals ls(dec_clock u))in *.
destruct(storage_warm_preserves head en z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
ev fl c d prior kbuf address lo items v Mu Fr E (All q u Visit) (child_access_rows_frame u en fl ev c d eq_refl Car) L
Order PL Gap After O BA Low (beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop u en eq_refl Gu)
(rows_frame_step u en bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After eq_refl Ru) Run)
as(Wz & Gz & Rz & Kz & Cz).
apply(Move z (state_frame z) eq_refl).
split;[intros ptr Lp Up;rewrite (Wz ptr ltac:(lia) Up);exact(Sl ptr Lp Up)|].
split;[exact(eq_trans(full_globals_sound (strlit "ev") _(preserves_key_sound _ 8)_ warm_ev en z _ (proj1 Mu) Run)E)|].
split;[exact Gz|split;[exact Rz|split]].
+ exact(Cz ws cache kb(cache_frame_eq u en ws cache kb bs pl rows n bo arr tx log builder msg fence first eq_refl Cu)).
+ intros addr A;exact(Kz addr(account_block_key_frame_k u en bs addr eq_refl(K addr A))). }
split.
2:{ intros u q argv bdy ls rt v z Visit Call En Run.
pose proof(sstore_before_warm h u Q q argv (proj1 M)(MoveQ h (state_frame h) eq_refl Qh)Calls Visit Call)as Ready.
pose proof(Whole q u (strlit "warm_storage_key") argv bdy ls rt Visit Call eq_refl En z v Run (proj1 Ready))as Post.
destruct(Move (state_frame z) z eq_refl Post)as(_ & _ & Gz & Rz & _).
split;[exact(conj Gz Rz)|split].
2:{ exact(proj2(MoveQ (state_frame u) u eq_refl Ready)). }
intros Iu.
destruct(MoveQ (state_frame u) u eq_refl Ready)as((_ & E & _) & c & d & Tables & (fl & Car) & L).
pose proof(path_mapped _ _ _ _ M(lreach_reached _ _ _ _ Visit))as Mu.
pose proof(Qz1688.lookup_body _ _ _ _ _ _ _ _ _ (proj1 Mu) En wsk2_lookup)as ->.
set(en:=set_locals ls(dec_clock u))in *.
exact(warm_storage_indexes en z bs pl rows n bo arr tx log builder msg fence first ev fl c d v Mu Fr E
(All q u Visit) (child_access_rows_frame u en fl ev c d eq_refl Car) L Order
(runtime_msg_state_frame u en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Tables)
(read_indexes_state_frame u en bs tx eq_refl Iu) Run). }
intros x site args At Here.
destruct(sstore_before_original h x P site args (proj1 M)(Move h (state_frame h) eq_refl Initial) Whole At Here)as(End & Shape).
destruct(Move (state_frame x) x eq_refl End)as(Sl & _ & Gx & Rx & Cx & Kx).
split;[exact Sl|].
exact(conj Gx(conj Rx(conj Cx(conj Kx Shape)))).
Qed.

Theorem sstore_prelude {F}(head h x:state 64 F)bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b site args ws cache:
let builder:=BuilderKeyBuffer buf in
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let R:=fun s=>floored_rows s bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items in
mapped h ->linked_driver_memory h bs pl rows n bo arr tx log builder msg fence first ev a b ->
FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->frame_record ev ->
FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->FLOOKUP(globals head)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n pl ->
FLOOKUP(globals h)sk_key=Some(ValWord(block_key_address bs)) ->
storage_key_order bs tx ->w2n pl+64<=w2n bs ->w2n(block_key_address bs)+64<=w2n log ->
w2n log+journal_bytes<=w2n tx ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->
(forall q u,lreach(function_body guestFn_op_sstore)h q u ->FLOOKUP(globals u)sk_key=Some(ValWord(block_key_address bs))) ->
G h ->R h ->cache_prefix h ws cache kb bs pl rows n bo arr tx log builder msg fence first ->
lreach (function_body guestFn_op_sstore) h site x ->calls_here site(strlit "get_storage_original")args ->
(forall ptr,w2n pl<=w2n ptr ->w2n ptr+8<=w2n bs ->memory x ptr=memory h ptr) /\
G x /\R x /\cache_prefix x ws cache kb bs pl rows n bo arr tx log builder msg fence first /\
(forall addr,account_block_key h bs addr ->account_block_key x bs addr) /\site=original_phrase.
Proof.
intros builder G R M Links Ev Fr Kb KeyHead K88 Kpl Sk Order PL Gap After O BA Low All Gh Rh Ch.
exact(proj1(sstore_prelude_sites head h bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b ws cache M Links Ev Fr Kb KeyHead K88 Kpl Sk Order PL Gap After O BA Low All Gh Rh Ch) x site args).
Qed.
End Qz2139.

Module Qz213a.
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
Import Qz464 Qz1cd0 Qz2132 Qz101c Qzdb Qz3 Qz1 Qz16f1 Qz16f5 Qz46 Qze5 Qz941 Qz17 Qz1686 Qz31f Qz7e Qz51 Qz1684 Qz5 Qz100d Qz8c.
Import Qz16ea.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate guest_table guestAst.

Lemma sstore_target {F}(h x:state 64 F)ev cm target kb:
mapped h ->frame_record ev ->FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->
FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->w2n kb+32<=scratchStart ->
w2n cm+40<=scratchStart ->(w2n cm+40<=w2n kb \/w2n kb+32<=w2n cm+32) ->
gas_cell h ev 112=Word cm ->gas_cell h cm 32=Word target ->
lreach (function_body guestFn_op_sstore) h original_phrase x ->
has_word x(strlit "target")target.
Proof.
intros M Fr Ev Kb Fit Top Away Ptr Cell L.
pose proof(proj1 M)as C.
pose proof(frame_record_room ev Fr)as(End & Lo).
change scratchEnd with 2965299200 in End.
assert(Small:scratchStart<dimword 64)by(vm_compute;reflexivity).
cbn[function_body guestFn_op_sstore body]in L.
apply lreach_seq_inv in L;destruct L as[[E0 _]|[L|(u & Require & L)]];[discriminate E0|destruct(call_leaf _ _ _ _ _ L)as(E0 & _);discriminate E0|].
assert(Data:memory_globals u=memory_globals h).
{ destruct(ordinary_call_exit _ _ _ _ _ Require Logic.I)as(vs & pc & ls & rt & val & mid & Args & Look & Call & _ & ->).
rewrite C in Look.
exact(arithmetic_reader_sound 8(strlit "require_not_static")ltac:(vm_compute;reflexivity)vs pc ls rt Look(set_locals ls(dec_clock h))mid _ C Call). }
pose proof(f_equal fst Data:memory u=memory h)as Mu.
pose proof(f_equal snd Data:globals u=globals h)as Gu.
pose proof(evaluate_code_invariant _ _ _ _ Require)as Cu.
pose proof(proj1(evaluate_invariants _ _ _ _ Require))as Du.
apply lreach_deccall_inv in L;destruct L as[[E0 _]|(b0 & ls0 & rt0 & v0 & z0 & En0 & Run0 & _ & _ & L)];[discriminate E0|].
destruct(pop_call u b0 ls0 rt0 v0 z0 ev (eq_trans Cu C)ltac:(now rewrite Gu) En0 Run0)as(G0 & D0 & B0 & C0 & M0).
set(x0:=set_var(strlit "kv")v0(set_locals(locals u)z0))in L.
apply lreach_deccall_inv in L;destruct L as[[E0 _]|(b1 & ls1 & rt1 & v1 & z1 & En1 & Run1 & _ & _ & L)];[discriminate E0|].
destruct(pop_call x0 b1 ls1 rt1 v1 z1 ev (eq_trans C0(eq_trans Cu C))
ltac:(change(FLOOKUP(globals z0)(strlit "ev")=Some(ValWord ev));now rewrite G0,Gu) En1 Run1)as(G1 & D1 & B1 & C1 & M1).
change(globals z1=globals z0)in G1;rewrite G0,Gu in G1.
change(memaddrs z1=memaddrs z0)in D1;rewrite D0,Du in D1.
change(code z1=code z0)in C1;rewrite C0,Cu in C1.
assert(Keep:forall a,a<>(ev+n2w 16)%w ->memory z1 a=memory h a).
{ intros a A;rewrite M1 by exact A;change(memory z0 a=memory h a);now rewrite M0,Mu. }
set(x1:=set_var(strlit "new_value")v1(set_locals(locals x0)z1))in L.
apply lreach_dec_inv in L;destruct L as[[E0 _]|(v2 & Ev2 & _ & L)];[discriminate E0|].
cbn[eval]in Ev2;change(FLOOKUP(globals z1)(strlit "evm_key_buf")=Some v2)in Ev2;rewrite G1,Kb in Ev2;injection Ev2 as <-.
set(x2:=set_var(strlit "key")(ValWord kb)x1)in L.
apply lreach_seq_inv in L;destruct L as[[E0 _]|[L|(x3 & E3 & L)]];[discriminate E0|destruct(call_leaf _ _ _ _ _ L)as(E0 & _);discriminate E0|].
destruct(u256_call x2 x3 _ _ kb (eq_trans C1 C)ltac:(unfold x2;lk;reflexivity)ltac:(lia) E3)as(G3 & D3 & B3 & C3 & L3 & M3).
assert(Mx:mapped x3).
{ split;[exact(eq_trans C3(eq_trans C1 C))|rewrite D3;change(memaddrs z1=ordinaryDomain);rewrite D1;exact(proj2 M)]. }
assert(Ex:FLOOKUP(globals x3)(strlit "ev")=Some(ValWord ev))by(rewrite G3;change(FLOOKUP(globals z1)(strlit "ev")=Some(ValWord ev));now rewrite G1).
assert(Off:forall i,i<=112 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros;apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
assert(Px:gas_cell x3 ev 112=Word cm).
{ unfold gas_cell;rewrite M3 by(right;rewrite Off by lia;lia);change(memory z1(ev+n2w 112)%w=Word cm).
rewrite Keep;[exact Ptr|intros E;apply(f_equal w2n)in E;rewrite !Off in E by lia;lia]. }
assert(Cx:gas_cell x3 cm 32=Word target).
{ assert(A:w2n(cm+n2w 32)%w=w2n cm+32)by(rewrite frame_slot_offset by lia;reflexivity).
unfold gas_cell;rewrite M3 by(rewrite A;lia);change(memory z1(cm+n2w 32)%w=Word target).
rewrite Keep;[exact Cell|intros E;apply(f_equal w2n)in E;rewrite A,Off in E by lia;lia]. }
apply lreach_dec_inv in L;destruct L as[[E0 _]|(v4 & Val & _ & L)];[discriminate E0|].
assert(V:[v4]=[ValWord target]).
{ apply(balance_input x3 ev cm target _ Mx Fr Ex Px Cx).
change(eval x3 balance_target=Some v4)in Val;cbn[OPT_MMAP];now rewrite Val. }
injection V as ->.
unfold has_word;lazymatch type of L with lreach ?root _ _ _ =>
rewrite(lreach_lkeep (strlit "target") root _ _ _ ltac:(vm_compute;reflexivity)L) end.
lk;reflexivity.
Qed.

Lemma sstore_address_entry {F}(x:state 64 F)target args p ls rt:
code x=guest_table ->has_word x(strlit "target")target ->
calls_here original_phrase(strlit "get_storage_original")args ->
Qz7e.entry_call x(strlit "get_storage_original")args p ls rt ->
p=(function_body guestFn_get_storage_original) /\has_word(set_locals ls(dec_clock x))(strlit "addr")target.
Proof.
intros C T [_ <-] (vs & A & L & _).
change(OPT_MMAP(eval x)[Var Local(strlit "target");Var Local(strlit "key")]=Some vs)in A.
unfold has_word in T;cbn[OPT_MMAP eval]in A;rewrite T in A.
destruct(FLOOKUP(locals x)(strlit "key"))as[key|]eqn:K;rewrite ?K in A;try discriminate A.
injection A as <-.
assert(Fn:FLOOKUP guest_table(strlit "get_storage_original")=
Some([(strlit "addr",One);(strlit "key",One)],((function_body guestFn_get_storage_original),Comb[One;One;One;One])))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite C,Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
split;[reflexivity|unfold has_word;cbn[set_locals locals ZIP map fst];lk;reflexivity].
Qed.
End Qz213a.

Module Qz213b.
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
Import Qz1a55 Qz1a68 Qz1aa1 Qz1a93 Qz6b5 Qzd62 Qz3 Qz437 Qz1a9f Qz1a88 Qz177c Qz436 Qz1a85 Qz22 Qzd57 Qz17 Qz9e3 Qz2ff Qz60f Qz13d7 Qz7e Qz115a Qzc77 Qz1a3 Qz5 Qz67b Qz1d Qz1aa0 Qz1454 Qz6b0 Qz162.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Theorem storage_witness_indexes input ctxt s0 k sys head s t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo L nib lower ret:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let builder:=BuilderKeyBuffer buf in
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let R:=fun x=>floored_rows x bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo L in
let X:=storage_read_regions s bs pl rows n bo arr tx log builder msg fence first L in
reached Qz1d.entry_call start(function_body guestFn_process_unchecked_system_transaction)sys ->
reached (function_body guestFn_process_unchecked_system_transaction)sys after_storage_mark s ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
G s ->R s ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->
w2n sponge_frontier<=w2n pl ->FLOOKUP(globals s)nibble_key=Some(ValWord nib) ->w2n nib+64<=w2n pl ->
storage_cache_sites s X ->evaluate(after_storage_mark,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
read_indexes s bs tx ->read_indexes t bs tx.
Proof.
intros Decl start builder G R X Sys At U Pair Gs Rs PL BL After O BA DirLow Sponge Nib Bound Cache Run Time Idx.
pose proof Rs as(_ & (_ & _ & _ & _ & _ & RM & _ & Ext & _) & _).
pose proof RM as(hp & old & fresh & warm & H & Al & Limit & BT & TF & FM & MF & FH & _).
assert(LowPl:sourceBase<=w2n pl)by(change(2701132496<=w2n pl)in Sponge;unfold sourceBase;lia).
assert(Low:sourceBase<=w2n hp)by lia.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 Decl)(declaration_domain guestAst _ s0 Decl)).
pose proof(declaration_base _ _ _ Decl)as Base.
pose proof(reached_trans _ _ _ _ _ _ Sys At)as Root.
pose proof(path_mapped _ _ _ _ M Root)as Ms.
destruct(returning_marked_heap_floor after_storage_mark s t(w2n hp)ret (proj1 Ms) eq_refl eq_refl eq_refl(ex_intro _ hp(conj H(conj(N.le_refl _)Limit)))Run)as(top & P & Span).
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & Byte & _).
assert(J:24<=journal_bytes)by(vm_compute;discriminate).
assert(Pl88:88<=w2n pl)by(unfold sourceBase in LowPl;lia).
assert(W:forall b len a,X b len ->contained_word b len a ->
88<=w2n b ->24<=len ->w2n b+len<=w2n hp ->w2n pl<=w2n a ->memory t a=memory s a).
{ intros b len a Part C B Sz Max Lw.
apply(storage_suffix_input_word input ctxt s0 k sys s t ret nib hp a lower X Decl Sys At U Pair H Limit Nib ltac:(lia) ltac:(lia));[exists b,len;auto|exact Cache|exact Run|exact Time]. }
assert(Keep:forall a,storage_live_cell s bs pl rows n bo arr tx log builder msg fence first L a ->memory t a=memory s a).
{ intros a I.
assert(Fp:wit_footprint s bs pl rows n bo arr tx log builder msg fence first kbuf a).
{ destruct I as[C|[C|[C|[C|(r & b & len & Rw & Sg & C)]]]];[now left|right;now left|right;right;now left|right;right;right;now left|].
right;right;right;right;exists r,b,len;split;[|auto].
destruct Rw as(h & os & fs & ws & Data);left;exists h,os,fs,ws,L;exact Data. }
pose proof(rollback_footprint_above_block s bs pl rows n bo arr tx log builder msg fence first kbuf a RM ltac:(lia) Fp)as B.
destruct I as[C|[C|[C|[C|(r & b & len & Lr & Sg & C)]]]].
+ apply(W bs 80 a);[left;left;auto|exact C|lia|lia|lia|lia].
+ apply(W tx 72 a);[left;right;left;auto|exact C|lia|lia|lia|lia].
+ apply(W msg 176 a);[left;right;right;left;auto|exact C|lia|lia|lia|lia].
+ apply(W log journal_bytes a);[left;right;right;right;left;auto|exact C|lia|lia|lia|lia].
+ destruct(live_row_bounds s bs pl rows n bo arr tx log builder msg fence first kbuf hp r b len H ltac:(destruct Lr as(h & os & fs & ws & Data);left;exists h,os,fs,ws,L;exact Data) Sg)as(Lb & Sz & Hi).
apply(W b len a);[left;right;right;right;right;exists r;auto|exact C|exact Lb|exact Sz|exact Hi|lia].
}
pose proof RM as(h & os & fs & ws & Lay).
pose proof(proj1 Lay)as H';pose proof(eq_trans(eq_sym H)H')as Eq;injection Eq as <-.
assert(Frame:forall a,undo_read_cell s bs tx msg os fs ws a ->memory t a=memory s a).
{ intros a I;apply Keep;destruct I as[C|[C|[C|(r & b & len & Ir & _ & Sg & C)]]];[now left|right;now left|right;right;now left|].
do 4 right;exists r,b,len;split;[|auto];exists hp,os,fs,ws;split;[exact Lay|split;[exact Ext|apply List.in_or_app;now right]]. }
destruct Idx as((ha & a & Ha & Sa & Ra & Wa) & hb & b & Hb & Sb & Rb & Wb).
unfold heap_ptr_at in Ha,Hb;rewrite H in Ha,Hb;injection Ha as <-;injection Hb as <-.
assert(Bin:List.In account_index_table(block_rows++[account_index_table]))by(apply List.in_or_app;right;left;reflexivity).
destruct(undo_index_field s t bs pl rows n bo arr tx log builder msg fence first hp top os fs ws false (Build_record_table 8 20 24 32) a Lay (or_introl eq_refl) ltac:(intros;cbn;tauto) ltac:(change(8+8<=72);lia) Sa Ra (proj1 Span) D Byte Frame)as(As & Ar).
destruct(undo_index_field s t bs pl rows n bo arr tx log builder msg fence first hp top os fs ws true _ b Lay Bin ltac:(discriminate) ltac:(change(72+8<=80);lia) Sb Rb (proj1 Span) D Byte Frame)as(Bs & Br).
split;[exists top,a;exact(conj P(conj As(conj Ar Wa)))|exists top,b;exact(conj P(conj Bs(conj Br Wb)))].
Qed.
End Qz213b.

Module Qz213c.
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
Import Qz1ef2 Qz1cc4 Qz1efc Qz2131 Qz20dd Qz1a55 Qz1a6b Qz1d6e Qz1f20 Qz1f1f Qz1f22 Qz213b Qz1185 Qzd62 Qz3 Qz1 Qz436 Qz1a85 Qzd57 Qzea5 Qz17 Qzdfe Qz1aa8 Qz1aaa Qz2ff Qz60f Qz13d7 Qz63b Qz7e Qz12f9 Qz115a Qz50 Qz1a3 Qz5 Qz1d Qz9ec Qz1f31 Qz6b7 Qz1830.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Local Abbreviation original:=(function_body guestFn_get_storage_original).

Theorem beacon_original_indexes input ctxt s0 k lower sys head c t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items addr v ws item kb:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let R:=fun x=>floored_rows x bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items in
mapped start ->reached Qz1d.entry_call start main sys ->reached main sys original c ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
w2n sponge_frontier<=w2n pl ->input_nibble_order start pl ->witness_cache_after_workspaces start ws ->
has_word c(strlit "addr")addr ->
FLOOKUP(globals c)sk_key=Some(ValWord(block_key_address bs)) ->storage_key_order bs tx ->
w2n pl+64<=w2n bs ->w2n(block_key_address bs)+64<=w2n log ->w2n log+journal_bytes<=w2n tx ->
w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->
account_block_key c bs addr ->
cache_prefix c ws item kb bs pl rows n bo arr tx log builder msg fence first ->
storage_cache_gap bs pl bo tx log msg fence items item ->
G c ->R c ->read_indexes c bs tx ->evaluate(original,c)=(Some(panSem.Return v),t) ->lower<=clock t ->read_indexes t bs tx.
Proof.
intros D start main builder G R Map Sys At U P Sponge Order Work Addr Sk KeyOrd PL Gap After O BA Low Key Cache Sep Gc Rc Idx Run Time.
pose proof(reached_trans _ _ _ _ _ _ Sys At)as Root.
pose proof(path_mapped _ _ _ _ Map Root)as M.
assert(Before:w2n bs+80<=w2n log)by(pose proof(proj1 KeyOrd);lia).
assert(Move:forall x y,state_frame y=state_frame x ->G x /\R x ->G y /\R y).
{ intros x y Eq (Gx & Rx);split.
- exact(beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x y Eq Gx).
- exact(rows_frame_step x y bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After Eq Rx). }
destruct(original_read_split original c c t addr v (reached_root _ _) (proj1 M) Addr Run)
as[Frame|(mark & marked & before & done_ & value & AtMark & Entry & K & Write & Next & Ab & AtWitness & Read & Exit)].
- exact(read_indexes_state_frame c t bs tx Frame Idx).
- destruct(Move c mark Entry(conj Gc Rc))as(Gk & Rk).
pose proof(storage_block_preserves head mark marked bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items addr value
(path_mapped _ _ _ _ M AtMark) After (account_block_key_frame_k c mark bs addr Entry Key) Gk Rk K Write)as(Slab & W).
destruct(Move marked before Next W)as(Gb & Rb).
apply(read_indexes_state_frame done_ t bs tx Exit).
pose proof(path_mapped _ _ _ _ M AtMark)as Mk.
pose proof(mark_message bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop head mark Gk)as Tk.
assert(Ik:read_indexes marked bs tx).
{ split.
- exact(block_mark_keeps_account_index mark marked bs pl rows n bo arr tx log builder msg fence first value Tk
(proj1(read_indexes_state_frame c mark bs tx Entry Idx)) Mk Write).
- exact(original_mark_index mark marked bs pl rows n bo arr tx log builder msg fence first addr value Tk
(account_block_key_frame_k c mark bs addr Entry Key) Mk K Write). }
pose proof(block_storage_cache mark marked bs pl rows n bo arr tx log builder msg fence first ws item kb addr value
(cache_frame_eq c mark ws item kb bs pl rows n bo arr tx log builder msg fence first Entry Cache)
(account_block_key_frame_k c mark bs addr Entry Key) (path_mapped _ _ _ _ M AtMark) K Write)as Ck.
pose proof(cache_frame_eq marked before ws item kb bs pl rows n bo arr tx log builder msg fence first Next Ck)as Cb.
assert(Bound:clock(snd(evaluate(original,c)))<=clock(snd(evaluate(after_storage_mark,before)))).
{ clear -AtWitness;induction AtWitness;[reflexivity|].
eapply N.le_trans;[exact IHAtWitness|exact(child_exit_clock _ _ _ _ H)]. }
rewrite Run,Read in Bound;change(clock t<=clock done_)in Bound.
pose proof(reached_trans _ _ _ _ _ _ At AtWitness)as Visit.
pose proof(proj1 Cb)as(hp & Ptr & _ & Limit & _ & Ready).
pose proof Work as Proj.
destruct Proj as(_ & _ & _ & nib & Nib & _).
pose proof(initialized_system_nibble_origin input ctxt s0 k sys after_storage_mark before D Sys Visit)as Eq.
assert(End:lower<=clock done_)by lia.
refine(storage_witness_indexes input ctxt s0 k sys head before done_ bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items nib lower v D Sys Visit U P Gb Rb PL Before After O BA Low Sponge (eq_trans Eq Nib) (Order nib Nib) _ Read End (read_indexes_state_frame marked before bs tx Next Ik)).
apply(cache_sites_from_owned_storage input ctxt s0 k sys before hp ws item lower _ D Sys Visit U P Ptr Limit Work Ready
(storage_cache_gap_at before bs pl rows n bo arr tx log builder msg fence first items ws item kb Cb Sep)).
rewrite Read;exact End.
Qed.
End Qz213c.

Module Qz213d.
Import Qz9e3 Qz891 Qz9fd Qz1aa1.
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
Import Qz1ef2 Qz1cc4 Qz2134 Qz1a55 Qz1a6b Qz2139 Qz213a Qz1d6e Qz1f1f Qz109f Qzd62 Qzdb Qz3 Qz436 Qz1a85 Qze5 Qzd57 Qzf1e Qz17 Qzdfe Qz1aa8 Qz1aaa Qz2ff Qz60f Qz31f Qz7e Qz12f9 Qz1a3 Qz5 Qz100d Qz1d Qz9ec Qz6b7 Qz1830 Qz4b.
Import Qz115a Qz213c.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.


Theorem beacon_sstore_original input ctxt s0 k lower sys head h x t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b ws cache cm target site args p ls rt v:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let R:=fun s=>floored_rows s bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items in
mapped start ->reached Qz1d.entry_call start main sys ->reached main sys (function_body guestFn_op_sstore) h ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
w2n sponge_frontier<=w2n pl ->input_nibble_order start pl ->witness_cache_after_workspaces start ws ->
linked_driver_memory h bs pl rows n bo arr tx log builder msg fence first ev a b ->
FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->frame_record ev ->
FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n pl ->
storage_key_order bs tx ->w2n pl+64<=w2n bs ->w2n(block_key_address bs)+64<=w2n log ->
w2n log+journal_bytes<=w2n tx ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->
(forall q u,lreach(function_body guestFn_op_sstore)h q u ->FLOOKUP(globals u)sk_key=Some(ValWord(block_key_address bs))) ->
w2n cm+40<=scratchStart ->(w2n cm+40<=w2n kb \/w2n kb+32<=w2n cm+32) ->
gas_cell h ev 112=Word cm ->gas_cell h cm 32=Word target ->account_block_key h bs target ->
cache_prefix h ws cache kb bs pl rows n bo arr tx log builder msg fence first ->
storage_cache_gap bs pl bo tx log msg fence items cache ->
FLOOKUP(globals head)nibble_key=FLOOKUP(globals(startup_mpt_state start))nibble_key ->
FLOOKUP(globals head)(strlit "evm_key_buf")=Some(ValWord kb) ->
apart_from (storage_input_prefix pl) cache ->
G h ->R h ->
lreach (function_body guestFn_op_sstore) h site x ->calls_here site(strlit "get_storage_original")args ->
Qz7e.entry_call x(strlit "get_storage_original")args p ls rt ->
evaluate(p,set_locals ls(dec_clock x))=(Some(panSem.Return v),t) ->lower<=clock t ->(G t /\R t) /\(read_indexes x bs tx ->read_indexes t bs tx).
Proof.
intros D start main builder G R Map Sys Hit U P Sponge Nib Work Links Ev Fr Kb K88 Kpl Order PL Gap After O BA Low All
Top Away Ptr Cell Key Cache Sep HeadNib KeyHead InputGap Gh Rh At Here En Run Time.
pose proof(path_mapped _ _ _ _ Map(reached_trans _ _ _ _ _ _ Sys Hit))as M.
destruct(sstore_prelude head h x bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b site args ws cache M Links Ev Fr Kb KeyHead K88 Kpl (All _ _ (lr0 _ _))
Order PL Gap After O BA Low All Gh Rh Cache At Here)as(_ & Gx & Rx & Cx & Keys & Shape).
subst site.
pose proof(proj1 Links)as(hp & _ & _ & _ & _ & _ & Lim & BT & TF & FM & MF & FH & _).
assert(Fit:w2n kb+32<=scratchStart)by(change(w2n heap_limit)with scratchStart in Lim;lia).
pose proof(sstore_target h x ev cm target kb M Fr Ev Kb Fit Top Away Ptr Cell At)as T.
destruct(sstore_address_entry x target args p ls rt (lreach_code _ _ _ _ (proj1 M)At) T Here En)as(-> & Addr).
set(c:=set_locals ls(dec_clock x))in *.
pose proof(enter_observed_call _ _ _ _ _ _ _ _ _ (lreach_reached _ _ _ _ At) Here En)as Body.
assert(Before:w2n bs+80<=w2n log)by(destruct Order;lia).
split.
- exact(beacon_get_storage_original input ctxt s0 k lower sys head c t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items target v ws cache kb D Map Sys (reached_trans _ _ _ _ _ _ Hit Body)
U P Sponge Nib Work Addr (All _ _ At) Order PL Gap After O BA Low
(account_block_key_frame_k x c bs target eq_refl (Keys target Key))
(cache_frame_eq x c ws cache kb bs pl rows n bo arr tx log builder msg fence first eq_refl Cx) Sep HeadNib InputGap
(beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x c eq_refl Gx)
(rows_frame_step x c bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After eq_refl Rx)
Run Time).
- intros Ix.
exact(beacon_original_indexes input ctxt s0 k lower sys head c t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items target v ws cache kb D Map Sys (reached_trans _ _ _ _ _ _ Hit Body)
U P Sponge Nib Work Addr (All _ _ At) Order PL Gap After O BA Low
(account_block_key_frame_k x c bs target eq_refl (Keys target Key))
(cache_frame_eq x c ws cache kb bs pl rows n bo arr tx log builder msg fence first eq_refl Cx) Sep
(beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x c eq_refl Gx)
(rows_frame_step x c bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After eq_refl Rx)
(read_indexes_state_frame x c bs tx eq_refl Ix) Run Time).
Qed.
End Qz213d.

Module Qz213e.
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
Import Qz1f1b Qz1ef2 Qz1cc4 Qz1efd Qz1efc Qz1a55 Qz1a6b Qz1d6e Qz1f1a Qz1f20 Qz1f22 Qz2138 Qz1f0f Qz1f21 Qz1cc2 Qz1f2c Qz1cc0 Qz1185 Qzd62 Qz3 Qz16f3 Qz1 Qz159 Qz17e Qz16f6 Qz1710 Qz1a85 Qz1189 Qz1158 Qz1688 Qzd57 Qz17 Qzdfe Qz1aa8 Qz1aaa Qz2ff Qz13d7 Qz63b Qz7e Qz1187 Qz115a Qz50 Qz5 Qz100d Qz9ec Qz6b7 Qz170f Qz8c.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate guest_table guestAst.

Theorem storage_read_indexes {F}(head c t:state 64 F)bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items addr v ws cache kb:
let builder:=BuilderKeyBuffer buf in
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let R:=fun x=>floored_rows x bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items in
mapped c ->has_word c(strlit "addr")addr ->
FLOOKUP(globals c)sk_key=Some(ValWord(block_key_address bs)) ->storage_key_order bs tx ->
w2n pl+64<=w2n bs ->w2n(block_key_address bs)+64<=w2n log ->w2n log+journal_bytes<=w2n tx ->
w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->
cache_prefix c ws cache kb bs pl rows n bo arr tx log builder msg fence first ->
account_block_key c bs addr ->read_indexes c bs tx ->
(forall before last,reached read_storage_body c after_storage_mark before ->has_word before(strlit "addr")addr ->
cache_prefix before ws cache kb bs pl rows n bo arr tx log builder msg fence first ->G before ->R before ->evaluate(after_storage_mark,before)=(Some(panSem.Return v),last) ->
clock t<=clock last ->read_indexes before bs tx ->read_indexes last bs tx) ->
G c ->R c ->evaluate(read_storage_body,c)=(Some(panSem.Return v),t) ->read_indexes t bs tx.
Proof.
intros builder G R M Addr Sk Order PL Gap After O BA Low Cache Key Idx Witness Gc Rc Run.
assert(Before:w2n bs+80<=w2n log)by(pose proof(proj1 Order);lia).
assert(Prefix:exists mid last,lreach read_storage_body c read_storage_suffix mid /\
evaluate(read_storage_suffix,mid)=(Some(panSem.Return v),last) /\state_frame t=state_frame last /\
has_word mid(strlit "addr")addr /\account_block_key mid bs addr /\cache_prefix mid ws cache kb bs pl rows n bo arr tx log builder msg fence first /\(G mid /\R mid) /\read_indexes mid bs tx).
{ pose proof(proj1 M)as C;pose proof(proj1 Order)as BL.
cbn[read_storage_body function_body guestFn_get_storage body]in Run.
destruct(lexical_binding_return read_storage_body c c t _ _ _ _ _ v (lr0 _ _) Run)
as(b & ls & rt & val & z1 & last & En & Run1 & L & Tail & ->).
pose proof(Qz1688.lookup_body _ _ _ _ _ _ _ _ _ C En skc_lookup)as ->.
set(c1:=set_locals ls(dec_clock c))in *.
assert(Sk1:FLOOKUP(globals c1)sk_key=Some(ValWord(block_key_address bs)))by exact Sk.
assert(Fit:w2n(block_key_address bs)+52<=dimword 64)by(destruct Order;pose proof(w2n_lt tx);lia).
pose proof(returning_storage_key_is_buffer c1 z1 _ val C Sk1 Fit Run1)as ->.
destruct(storage_key_range c1 z1 _ _ C Sk1 Fit Run1)as(G1 & U1).
destruct(evaluate_invariants _ _ _ _ Run1)as(D1 & _ & B1 & _).
set(x1:=set_var(strlit "k")(ValWord(block_key_address bs))(set_locals(locals c)z1))in *.
destruct(seq_call_ret _ _ _ _ _ _ Tail)as(mid & Mark & End).
exists mid,last;split;[exact(lrs _ _ _ _ _ _ L(l_seqr _ _ _ _ Mark))|split;[exact End|split;[reflexivity|split]]].
- destruct(ordinary_call_exit _ _ x1 mid None Mark Logic.I)as(vs & p2 & ls2 & rt2 & v2 & u2 & _ & _ & _ & _ & ->).
change(has_word x1(strlit "addr")addr);apply bind_other;[discriminate|exact Addr].
- split.
{ pose proof(mark_message bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop head c Gc)as Rc0.
pose proof(rt_same c c1 _ _ _ _ _ _ _ _ _ _ _ _ Rc0 eq_refl eq_refl eq_refl eq_refl)as Rc1.
pose proof(returning_storage_key_keeps_runtime_tables c1 z1 bs pl rows n bo arr tx log builder msg fence first _ C Sk1 Order Rc1 Run1)as Rz1.
pose proof(buffer_block_key c1 z1 bs pl rows n bo arr tx log builder msg fence first addr Rc1 Order G1 D1 B1 U1
(account_block_key_frame_k c c1 bs addr eq_refl Key))as Kz.
exact(transaction_storage_block_key x1 mid bs pl rows n bo arr tx log builder msg fence first addr (block_key_address bs)
(rt_same z1 x1 _ _ _ _ _ _ _ _ _ _ _ _ Rz1 eq_refl eq_refl eq_refl eq_refl)
(account_block_key_frame_k z1 x1 bs addr eq_refl Kz) (mapped_preserved _ _ _ _ Run1 M) (bind_same _ _ _) Mark). }
assert(Mx:mapped x1)by exact(mapped_preserved _ _ _ _ Run1 M).
assert(Gx:G x1).
{ apply(beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop z1 x1 eq_refl).
exact(key_catalog head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop c1 z1 M
(beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop c c1 eq_refl Gc)
PL BL Gap ltac:(lia) O BA Low G1 D1 B1 U1). }
split.
+ pose proof(cache_code_key_frame c1 z1 ws cache kb bs pl rows n bo arr tx log builder msg fence first
(cache_frame_eq c c1 ws cache kb bs pl rows n bo arr tx log builder msg fence first eq_refl Cache) Order G1 D1 B1 U1)as Cz.
exact(transaction_storage_cache head x1 mid bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop ws cache kb Gx
(cache_frame_eq z1 x1 ws cache kb bs pl rows n bo arr tx log builder msg fence first eq_refl Cz) Order Mx (bind_same _ _ _) Mark).
+ split.
2:{ pose proof(mark_message bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop head c Gc)as Rc0.
pose proof(rt_same c c1 _ _ _ _ _ _ _ _ _ _ _ _ Rc0 eq_refl eq_refl eq_refl eq_refl)as Rc1.
exact(transaction_storage_indexes x1 mid bs pl rows n bo arr tx log builder msg fence first (block_key_address bs)
(mark_message bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop head x1 Gx)
(read_indexes_state_frame z1 x1 bs tx eq_refl
(read_indexes_key_copy c1 z1 bs pl rows n bo arr tx log builder msg fence first Rc1
(read_indexes_state_frame c c1 bs tx eq_refl Idx) BL (proj2 Order) G1 D1 B1 U1))
Mx (bind_same _ _ _) Mark). }
refine(storage_mark_preserves head x1 mid bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items
Mx After Order Gx _ (bind_same _ _ _) Mark).
apply(rows_frame_step z1 x1 bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After eq_refl).
exact(key_buffer_rows c1 z1 bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items BL Gap After G1 D1 B1 U1
(rows_frame_step c c1 bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After eq_refl Rc)).
}
assert(Move:forall x y,state_frame y=state_frame x ->G x /\R x ->G y /\R y).
{ intros x y Eq (Gx & Rx);split.
- exact(beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x y Eq Gx).
- exact(rows_frame_step x y bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After Eq Rx). }
destruct Prefix as(mid & last & L & End & Close & A & Km & Cm & (Gm & Rm) & Im).
apply(read_indexes_state_frame last t bs tx Close).
pose proof(lreach_reached _ _ _ _ L)as Visit.
destruct(storage_read_split read_storage_body c mid last addr v Visit (proj1(path_mapped _ _ _ _ M Visit)) A End)
as[Frame|(mark & marked & before & done_ & value & AtMark & Entry & K & Write & Next & Ab & AtWitness & Read & Exit)].
- exact(read_indexes_state_frame mid last bs tx Frame Im).
- destruct(Move mid mark Entry(conj Gm Rm))as(Gk & Rk).
pose proof(storage_block_preserves head mark marked bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items addr value
(path_mapped _ _ _ _ M AtMark) After (account_block_key_frame_k mid mark bs addr Entry Km) Gk Rk K Write)as(Slab & W).
destruct(Move marked before Next W)as(Gb & Rb).
apply(read_indexes_state_frame done_ last bs tx Exit).
pose proof(path_mapped _ _ _ _ M AtMark)as Mk.
pose proof(mark_message bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop head mark Gk)as Tk.
assert(Ik:read_indexes marked bs tx).
{ split.
- exact(block_mark_keeps_account_index mark marked bs pl rows n bo arr tx log builder msg fence first value Tk
(proj1(read_indexes_state_frame mid mark bs tx Entry Im)) Mk Write).
- destruct(account_block_key_frame_k mid mark bs addr Entry Km)as[(Linked & Lo & Fit)|Heap].
+ exact(proj2(high_block_read_mark mark marked bs pl rows n bo arr tx log builder msg fence first addr value Tk Linked Lo Fit Mk K Write)).
+ exact(proj2(heap_block_read_returns_index mark marked bs pl rows n bo arr tx log builder msg fence first addr value Tk Heap Mk K Write)). }
pose proof(block_storage_cache mark marked bs pl rows n bo arr tx log builder msg fence first ws cache kb addr value
(cache_frame_eq mid mark ws cache kb bs pl rows n bo arr tx log builder msg fence first Entry Cm)
(account_block_key_frame_k mid mark bs addr Entry Km) (path_mapped _ _ _ _ M AtMark) K Write)as Ck.
apply(Witness before done_ AtWitness Ab (cache_frame_eq marked before ws cache kb bs pl rows n bo arr tx log builder msg fence first Next Ck) Gb Rb Read);[|exact(read_indexes_state_frame marked before bs tx Next Ik)].
assert(Bound:clock(snd(evaluate(read_storage_body,c)))<=clock(snd(evaluate(after_storage_mark,before)))).
{ clear -AtWitness;induction AtWitness;[reflexivity|].
eapply N.le_trans;[exact IHAtWitness|exact(child_exit_clock _ _ _ _ H)]. }
rewrite Run,Read in Bound;exact Bound.
Qed.
End Qz213e.

Module Qz213f.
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
Import Qz1cc4 Qz1a55 Qz1f1f Qz1cc2 Qz213e Qz213b Qzd62 Qz3 Qz1 Qz436 Qz1a85 Qzd57 Qzea5 Qz17 Qzdfe Qz1aa8 Qz2ff Qz60f Qz13d7 Qz7e Qz12f9 Qz115a Qz1a3 Qz5 Qz1d Qz9ec Qz1f31 Qz6b7 Qz1830.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Theorem beacon_get_storage_indexes input ctxt s0 k lower sys head c t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items addr v ws item kb:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let R:=fun x=>floored_rows x bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items in
mapped start ->reached Qz1d.entry_call start main sys ->reached main sys read_storage_body c ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
w2n sponge_frontier<=w2n pl ->input_nibble_order start pl ->witness_cache_after_workspaces start ws ->
has_word c(strlit "addr")addr ->
FLOOKUP(globals c)sk_key=Some(ValWord(block_key_address bs)) ->storage_key_order bs tx ->
w2n pl+64<=w2n bs ->w2n(block_key_address bs)+64<=w2n log ->w2n log+journal_bytes<=w2n tx ->
w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->
account_block_key c bs addr ->
cache_prefix c ws item kb bs pl rows n bo arr tx log builder msg fence first ->
storage_cache_gap bs pl bo tx log msg fence items item ->
G c ->R c ->read_indexes c bs tx ->evaluate(read_storage_body,c)=(Some(panSem.Return v),t) ->lower<=clock t ->read_indexes t bs tx.
Proof.
intros D start main builder G R Map Sys At U P Sponge Order Work Addr Sk KeyOrd PL Gap After O BA Low Key Cache Sep Gc Rc Idx Run Time.
pose proof(reached_trans _ _ _ _ _ _ Sys At)as Root.
refine(storage_read_indexes head c t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items addr v ws item kb
(path_mapped _ _ _ _ Map Root) Addr Sk KeyOrd PL Gap After O BA Low Cache Key Idx _ Gc Rc Run).
intros before last Site _ Cb Gb Rb Read Cut Ib.
pose proof(reached_trans _ _ _ _ _ _ At Site)as Visit.
pose proof(proj1 Cb)as(hp & Ptr & _ & Limit & _ & Ready).
pose proof Work as Proj.
destruct Proj as(_ & _ & _ & nib & Nib & _).
pose proof(initialized_system_nibble_origin input ctxt s0 k sys after_storage_mark before D Sys Visit)as Eq.
assert(End:lower<=clock last)by lia.
refine(storage_witness_indexes input ctxt s0 k sys head before last bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items nib lower v D Sys Visit U P Gb Rb PL _ After O BA Low Sponge (eq_trans Eq Nib) (Order nib Nib) _ Read End Ib).
- destruct KeyOrd;lia.
- apply(cache_sites_from_owned_storage input ctxt s0 k sys before hp ws item lower _ D Sys Visit U P Ptr Limit Work Ready
(storage_cache_gap_at before bs pl rows n bo arr tx log builder msg fence first items ws item kb Cb Sep)).
rewrite Read;exact End.
Qed.
End Qz213f.

Module Qz2140.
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
Import Qz1a55 Qz1a6b Qz1d6e Qz1f20 Qz1cc2 Qz1f2b Qz1f2c Qzd62 Qz3 Qz1 Qz1a85 Qzd57 Qz17 Qzdfe Qz1aa8 Qz2ff Qz13d7 Qz63b Qz7e Qz50 Qz5 Qz100d Qz9ec Qz6b7.
Import Qz1aaa.
Import Qz1f22 Qz1cc4 Qz1ef2 Qz1f1b.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate guest_table guestAst.

Import Qz210f Qz1efc Qze5 Qzef9 Qz1a3 Qz1d Qz12f9 Qz60f Qz4b Qz9ff.

Theorem current_storage_stack input ctxt s0 k lower sys head c t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items addr v ws cache kb ev rec:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
mapped start ->base_addr start=n2w sourceBase ->reached Qz1d.entry_call start main sys ->
reached main sys read_storage_body c ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
witness_cache_after_workspaces start ws ->FLOOKUP(globals sys)(strlit "bs")=Some(ValWord bs) ->w2n bs<=w2n heap_limit ->
frame_record ev ->startup_stack c ev rec ->
let builder:=BuilderKeyBuffer buf in
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let R:=fun x=>floored_rows x bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items in
has_word c(strlit "addr")addr ->
FLOOKUP(globals c)sk_key=Some(ValWord(block_key_address bs)) ->storage_key_order bs tx ->
w2n pl+64<=w2n bs ->w2n(block_key_address bs)+64<=w2n log ->w2n log+journal_bytes<=w2n tx ->
w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->
cache_prefix c ws cache kb bs pl rows n bo arr tx log builder msg fence first ->
account_block_key c bs addr ->
G c ->R c ->evaluate(read_storage_body,c)=(Some(panSem.Return v),t) ->lower<=clock t ->startup_stack t ev rec.
Proof.
intros D start main Map Base Sys At U P Work Bs Limit Fr Stack builder G R Addr Sk Order PL Gap After O BA Low Cache Key Gc Rc Run Time.
pose proof(path_mapped _ _ _ _ Map(reached_trans _ _ _ _ _ _ Sys At))as M.
destruct(storage_read_prefix head c t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items addr v ws cache kb
M Addr Sk Order PL Gap After O BA Low Cache Key Gc Rc Run)as(mid & last & L & End & Close & StackMid & A & Km & Cm & Gm & Rm).
apply(startup_stack_frame_eq last t ev rec Close).
pose proof(StackMid ev rec Fr Stack)as Live.
pose proof(lreach_reached _ _ _ _ L)as Visit.
destruct(storage_read_split read_storage_body c mid last addr v Visit (proj1(path_mapped _ _ _ _ M Visit)) A End)
as[Frame|(mark & marked & before & done_ & value & AtMark & Entry & K & Write & Next & Ab & AtWitness & Read & Exit)].
- exact(startup_stack_frame_eq mid last ev rec Frame Live).
- apply(startup_stack_frame_eq done_ last ev rec Exit).
pose proof(reached_return_time _ _ _ _ AtWitness)as Bound;rewrite Run,Read in Bound;cbn[snd]in Bound.
exact(marked_storage_stack input ctxt s0 k lower sys mark marked before done_ bs pl rows n bo arr tx log builder msg fence first
addr value v ws cache kb ev rec D Map Base Sys (reached_trans _ _ _ _ _ _ At AtWitness) U P Work Bs Limit Fr
(startup_stack_frame_eq mid mark ev rec Entry Live)(path_mapped _ _ _ _ M AtMark)
(mark_message bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop head mark
(beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop mid mark Entry Gm))
(cache_frame_eq mid mark ws cache kb bs pl rows n bo arr tx log builder msg fence first Entry Cm)
(account_block_key_frame_k mid mark bs addr Entry Km) K Write Next Read ltac:(lia)).
Qed.
End Qz2140.

Module Qz2141.
Import Qz9e3 Qz891 Qz1aa1 Qz9fd.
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
Import Qz1ef2 Qz1cc4 Qz20dd Qz1a55 Qz1a6b Qz2132 Qz2133 Qz213d Qz2139 Qz213a Qz1d6e Qz1f1f Qz1f32 Qz109f Qzd62 Qzdb Qz3 Qz1 Qz436 Qz1a85 Qze5 Qzd57 Qzf1e Qz17 Qzdfe Qz1aa8 Qz1aaa Qz2ff Qz60f Qz13d7 Qz31f Qz7e Qz12f9 Qz50 Qz1a3 Qz5 Qz100d Qz1d Qz9ec Qz6b7 Qz1830 Qz4b.
Import Qz115a Qz213f.
Import Qzef9 Qz2140 Qz210f.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.


Local Abbreviation opcode:=(function_body guestFn_op_sstore).
Local Abbreviation original:=(function_body guestFn_get_storage_original).

Theorem beacon_sstore_current input ctxt s0 k lower sys head h x t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b ws cache cm target site args p ls rt v:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let R:=fun s=>floored_rows s bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items in
mapped start ->reached Qz1d.entry_call start main sys ->reached main sys (function_body guestFn_op_sstore) h ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
w2n sponge_frontier<=w2n pl ->input_nibble_order start pl ->witness_cache_after_workspaces start ws ->
linked_driver_memory h bs pl rows n bo arr tx log builder msg fence first ev a b ->
FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->frame_record ev ->
FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->FLOOKUP(globals head)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n pl ->
storage_key_order bs tx ->w2n pl+64<=w2n bs ->w2n(block_key_address bs)+64<=w2n log ->
w2n log+journal_bytes<=w2n tx ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->
(forall q u,lreach(function_body guestFn_op_sstore)h q u ->FLOOKUP(globals u)sk_key=Some(ValWord(block_key_address bs))) ->
w2n cm+40<=scratchStart ->(w2n cm+40<=w2n kb \/w2n kb+32<=w2n cm+32) ->
gas_cell h ev 112=Word cm ->gas_cell h cm 32=Word target ->account_block_key h bs target ->
cache_prefix h ws cache kb bs pl rows n bo arr tx log builder msg fence first ->
storage_cache_gap bs pl bo tx log msg fence items cache ->
FLOOKUP(globals head)nibble_key=FLOOKUP(globals(startup_mpt_state start))nibble_key ->
apart_from (storage_input_prefix pl) cache ->
(* Only a miss in the original read can change the lookup tables or relocate the cache. *)
(forall e z value,reached opcode h original e ->has_word e(strlit "addr")target ->
evaluate(original,e)=(Some(panSem.Return value),z) ->lower<=clock z ->
(forall ptr,w2n pl<=w2n ptr ->w2n ptr+8<=w2n bs ->memory e ptr=memory h ptr) ->
G e ->R e ->G z ->R z ->account_block_key e bs target ->
cache_prefix e ws cache kb bs pl rows n bo arr tx log builder msg fence first ->
(exists m fin,reached original e after_storage_mark m /\
evaluate(after_storage_mark,m)=(Some(panSem.Return value),fin) /\state_frame z=state_frame fin) ->
account_block_key z bs target /\exists next,
cache_prefix z ws next kb bs pl rows n bo arr tx log builder msg fence first /\
storage_cache_gap bs pl bo tx log msg fence items next /\ apart_from (storage_input_prefix pl) next) ->
G h ->R h ->
lreach (function_body guestFn_op_sstore) h site x ->calls_here site(strlit "get_storage")args ->
Qz7e.entry_call x(strlit "get_storage")args p ls rt ->
evaluate(p,set_locals ls(dec_clock x))=(Some(panSem.Return v),t) ->lower<=clock t ->(G t /\R t) /\(read_indexes x bs tx ->read_indexes t bs tx) /\
(forall rec,base_addr start=n2w sourceBase ->FLOOKUP(globals sys)(strlit "bs")=Some(ValWord bs) ->
startup_stack x ev rec ->startup_stack t ev rec).
Proof.
intros D start main builder G R Map Sys Hit U P Sponge Nib Work Links Ev Fr Kb KeyHead K88 Kpl Order PL Gap After O BA Low All
Top Away Ptr Cell Key Cache Sep HeadNib InputGap Miss Gh Rh At Here En Run Time.
pose proof(path_mapped _ _ _ _ Map(reached_trans _ _ _ _ _ _ Sys Hit))as M.
destruct(sstore_current_site h x site args At Here)as(-> & u & op & ol & ort & value & z & Visit & Called & Enter & Read & Resume).
assert(Close:state_frame x=state_frame z)by(rewrite Resume;reflexivity).
assert(Tz:lower<=clock z).
{ pose proof(evaluate_clock _ _ _ _ Run)as Le;change(clock t<=clock(dec_clock x))in Le.
assert(Sm:clock(dec_clock x)<=clock x)by(change(clock x-1<=clock x);lia).
assert(Eq:clock x=clock z)by(rewrite Resume;reflexivity);lia. }
destruct(beacon_sstore_original input ctxt s0 k lower sys head h u z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b ws cache cm target original_phrase read_args op ol ort value
D Map Sys Hit U P Sponge Nib Work Links Ev Fr Kb K88 Kpl Order PL Gap After O BA Low All Top Away Ptr Cell Key Cache Sep HeadNib KeyHead InputGap Gh Rh Visit Called Enter Read Tz)
as((Gz & Rz) & _).
destruct(sstore_prelude head h u bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b original_phrase read_args ws cache M Links Ev Fr Kb KeyHead K88 Kpl (All _ _ (lr0 _ _))
Order PL Gap After O BA Low All Gh Rh Cache Visit Called)as(Slab & Gu & Ru & Cu & Keys & _).
pose proof(proj1 Links)as(hp & _ & _ & _ & _ & _ & Lim & BT & TF & FM & MF & FH & _).
assert(Fit:w2n kb+32<=scratchStart)by(change(w2n heap_limit)with scratchStart in Lim;lia).
pose proof(sstore_target h u ev cm target kb M Fr Ev Kb Fit Top Away Ptr Cell Visit)as Tu.
destruct(sstore_address_entry u target read_args op ol ort (lreach_code _ _ _ _ (proj1 M)Visit) Tu Called Enter)as(-> & Addr).
set(e:=set_locals ol(dec_clock u))in *.
pose proof(enter_observed_call _ _ _ _ _ _ _ _ _ (lreach_reached _ _ _ _ Visit) Called Enter)as Original.
assert(Before:w2n bs+80<=w2n log)by(destruct Order;lia).
assert(Next:account_block_key z bs target /\exists next,
cache_prefix z ws next kb bs pl rows n bo arr tx log builder msg fence first /\
storage_cache_gap bs pl bo tx log msg fence items next /\ apart_from (storage_input_prefix pl) next).
{ destruct(original_read_split original e e z target value (reached_root _ _) (lreach_code _ _ _ _ (proj1 M)Visit) Addr Read)
as[Eq|(mark & marked & m & fin & ret & _ & _ & _ & _ & _ & _ & AtM & ReadM & Frame)].
- split;[exact(account_block_key_frame_k u z bs target Eq (Keys target Key))|].
exists cache;exact(conj(cache_frame_eq u z ws cache kb bs pl rows n bo arr tx log builder msg fence first Eq Cu)(conj Sep InputGap)).
- exact(Miss e z value Original Addr Read Tz Slab
(beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop u e eq_refl Gu)
(rows_frame_step u e bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After eq_refl Ru)
Gz Rz (account_block_key_frame_k u e bs target eq_refl (Keys target Key))
(cache_frame_eq u e ws cache kb bs pl rows n bo arr tx log builder msg fence first eq_refl Cu)
(ex_intro _ m(ex_intro _ fin(conj AtM(conj ReadM Frame))))). }
destruct Next as(Kz & next & Cz & GapZ & InputNext).
assert(Tx:has_word x(strlit "target")target)by(rewrite Resume;unfold has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Tu).
destruct(current_address_entry x target args p ls rt (lreach_code _ _ _ _ (proj1 M)At) Tx Here En)as(-> & Ax).
set(c:=set_locals ls(dec_clock x))in *.
pose proof(enter_observed_call _ _ _ _ _ _ _ _ _ (lreach_reached _ _ _ _ At) Here En)as Body.
split.
- exact(beacon_get_storage input ctxt s0 k lower sys head c t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items target v ws next kb D Map Sys (reached_trans _ _ _ _ _ _ Hit Body)
U P Sponge Nib Work Ax (All _ _ At) Order PL Gap After O BA Low
(account_block_key_frame_k z c bs target Close Kz)
(cache_frame_eq z c ws next kb bs pl rows n bo arr tx log builder msg fence first Close Cz) GapZ HeadNib InputNext
(beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop z c Close Gz)
(rows_frame_step z c bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After Close Rz)
Run Time).
- split.
+ intros Ix.
exact(beacon_get_storage_indexes input ctxt s0 k lower sys head c t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items target v ws next kb D Map Sys (reached_trans _ _ _ _ _ _ Hit Body)
U P Sponge Nib Work Ax (All _ _ At) Order PL Gap After O BA Low
(account_block_key_frame_k z c bs target Close Kz)
(cache_frame_eq z c ws next kb bs pl rows n bo arr tx log builder msg fence first Close Cz) GapZ
(beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop z c Close Gz)
(rows_frame_step z c bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After Close Rz)
(read_indexes_state_frame x c bs tx eq_refl Ix) Run Time).
+ intros rec Base Bs Live.
exact(current_storage_stack input ctxt s0 k lower sys head c t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items target v ws next kb ev rec D Map Base Sys (reached_trans _ _ _ _ _ _ Hit Body)
U P Work Bs ltac:(lia) Fr (startup_stack_frame_eq x c ev rec eq_refl Live)
Ax (All _ _ At) Order PL Gap After O BA Low
(cache_frame_eq z c ws next kb bs pl rows n bo arr tx log builder msg fence first Close Cz)
(account_block_key_frame_k z c bs target Close Kz)
(beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop z c Close Gz)
(rows_frame_step z c bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After Close Rz)
Run Time).
Qed.
End Qz2141.

Module Qz2142.
Import Qz9e3 Qz891 Qz1aa1 Qz9fd.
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
Import Qz1ef2 Qz1cc4 Qz2131 Qz20dd Qz1a55 Qz1a6b Qz1d6e Qz1f20 Qz1f1f Qz1f22 Qzd62 Qz3 Qz1 Qz436 Qz1a85 Qz1158 Qzd57 Qzea5 Qz17 Qzdfe Qz1aa8 Qz1aaa Qz2ff Qz60f Qz13d7 Qz63b Qz7e Qz12f9 Qz50 Qz1a3 Qz5 Qz1d Qz9ec Qz1f31 Qz1830 Qz4b.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Local Abbreviation original:=(function_body guestFn_get_storage_original).

Theorem original_resume_input input ctxt s0 k lower sys head c t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items addr v ws item kb:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let R:=fun x=>floored_rows x bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items in
mapped start ->reached Qz1d.entry_call start main sys ->reached main sys original c ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
w2n sponge_frontier<=w2n pl ->input_nibble_order start pl ->witness_cache_after_workspaces start ws ->
has_word c(strlit "addr")addr ->
storage_key_order bs tx ->
w2n pl+64<=w2n bs ->w2n(block_key_address bs)+64<=w2n log ->w2n log+journal_bytes<=w2n tx ->
w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->
account_block_key c bs addr ->
cache_prefix c ws item kb bs pl rows n bo arr tx log builder msg fence first ->
storage_cache_gap bs pl bo tx log msg fence items item ->apart_from (storage_input_prefix pl) item ->
(w2n addr+20<=w2n bs \/ (w2n heap_limit<=w2n addr /\ w2n addr+20<=dimword 64)) ->
(forall x y,reached original c after_storage_mark x ->has_word x(strlit "addr")addr ->
cache_prefix x ws item kb bs pl rows n bo arr tx log builder msg fence first ->G x ->R x ->
evaluate(after_storage_mark,x)=(Some(panSem.Return v),y) ->lower<=clock y ->
(forall ptr,88<=w2n ptr ->w2n ptr+8<=w2n bs ->memory x ptr=memory c ptr) ->
exists next,cache_prefix y ws next kb bs pl rows n bo arr tx log builder msg fence first /\
storage_cache_gap bs pl bo tx log msg fence items next /\ apart_from (storage_input_prefix pl) next) ->
G c ->R c ->R t ->evaluate(original,c)=(Some(panSem.Return v),t) ->lower<=clock t ->
account_block_key t bs addr /\exists next,
cache_prefix t ws next kb bs pl rows n bo arr tx log builder msg fence first /\
storage_cache_gap bs pl bo tx log msg fence items next /\ apart_from (storage_input_prefix pl) next.
Proof.
intros D start main builder G R Map Sys At U P Sponge NibOrder Work Addr Order PL Gap After O BA Low Key Cache Sep InputGap Position Grow Gc Rc Rt Run Time.
pose proof(path_mapped _ _ _ _ Map(reached_trans _ _ _ _ _ _ Sys At))as M.
assert(Before:w2n bs+80<=w2n log)by(pose proof(proj1 Order);lia).
assert(Move:forall x y,state_frame y=state_frame x ->G x /\R x ->G y /\R y).
{ intros x y Eq (Gx & Rx);split.
- exact(beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x y Eq Gx).
- exact(rows_frame_step x y bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After Eq Rx). }
destruct(original_read_split original c c t addr v (reached_root _ _) (proj1 M) Addr Run)
as[Frame|(mark & marked & before & done_ & value & AtMark & Entry & K & Write & Next & Ab & AtWitness & Read & Exit)].
- split;[exact(account_block_key_frame_k c t bs addr Frame Key)|].
exists item;exact(conj(cache_frame_eq c t ws item kb bs pl rows n bo arr tx log builder msg fence first Frame Cache)(conj Sep InputGap)).
- destruct(Move c mark Entry(conj Gc Rc))as(Gk & Rk).
pose proof(storage_block_preserves head mark marked bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items addr value
(path_mapped _ _ _ _ M AtMark) After (account_block_key_frame_k c mark bs addr Entry Key) Gk Rk K Write)as(Slab & W).
destruct(Move marked before Next W)as(Gb & Rb).
pose proof(block_storage_cache mark marked bs pl rows n bo arr tx log builder msg fence first ws item kb addr value
(cache_frame_eq c mark ws item kb bs pl rows n bo arr tx log builder msg fence first Entry Cache)
(account_block_key_frame_k c mark bs addr Entry Key) (path_mapped _ _ _ _ M AtMark) K Write)as Ck.
pose proof(cache_frame_eq marked before ws item kb bs pl rows n bo arr tx log builder msg fence first Next Ck)as Cb.
assert(Bound:clock(snd(evaluate(original,c)))<=clock(snd(evaluate(after_storage_mark,before)))).
{ clear -AtWitness;induction AtWitness;[reflexivity|].
eapply N.le_trans;[exact IHAtWitness|exact(child_exit_clock _ _ _ _ H)]. }
rewrite Run,Read in Bound;change(clock t<=clock done_)in Bound.
assert(End:lower<=clock done_)by lia.
split.
+ pose proof Rk as(_ & (_ & _ & _ & _ & _ & RM & _) & _).
pose proof Rt as(_ & (_ & _ & _ & _ & _ & RMt & _) & _).
pose proof(original_mark_index mark marked bs pl rows n bo arr tx log builder msg fence first addr value RM
(account_block_key_frame_k c mark bs addr Entry Key)(path_mapped _ _ _ _ M AtMark) K Write)as Idx.
apply(original_index_key t bs pl rows n bo arr tx log builder msg fence first addr RMt);[|exact Position].
apply(block_index_frame done_ t bs Exit).
pose proof(reached_trans _ _ _ _ _ _ At AtWitness)as Visit.
pose proof(proj1 Cb)as(hp & Ptr & _ & Limit & _ & Ready).
pose proof Work as(_ & _ & _ & nib & Nib & _).
pose proof(initialized_system_nibble_origin input ctxt s0 k sys after_storage_mark before D Sys Visit)as Eq.
refine(storage_witness_index input ctxt s0 k sys head before done_ bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items nib lower v D Sys Visit U P Gb Rb PL Before After O BA Low Sponge (eq_trans Eq Nib) (NibOrder nib Nib) _ Read End
(block_index_frame marked before bs Next Idx)).
apply(cache_sites_from_owned_storage input ctxt s0 k sys before hp ws item lower _ D Sys Visit U P Ptr Limit Work Ready
(storage_cache_gap_at before bs pl rows n bo arr tx log builder msg fence first items ws item kb Cb Sep)).
rewrite Read;exact End.
+ assert(Keep:forall ptr,88<=w2n ptr ->w2n ptr+8<=w2n bs ->memory before ptr=memory c ptr).
{ intros ptr L H;rewrite (f_equal (@memory 64 _) Next:memory before=memory marked), (Slab ptr L H).
rewrite (f_equal (@memory 64 _) Entry:memory mark=memory c);reflexivity. }
destruct(Grow before done_ AtWitness Ab Cb Gb Rb Read End Keep)as(next & Cn & Sn).
exists next;exact(conj(cache_frame_eq done_ t ws next kb bs pl rows n bo arr tx log builder msg fence first Exit Cn)Sn).
Qed.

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
Import Qz1cc4 Qz1a55 Qz2141 Qz1f1f Qzd62 Qzdb Qz3 Qz1 Qz436 Qz1a85 Qze5 Qzd57 Qzf1e Qz17 Qzdfe Qz1aa8 Qz60f Qz13d7 Qz31f Qz7e Qz12f9 Qz1a3 Qz5 Qz100d Qz1d Qz9ec Qz6b7 Qz1830 Qz4b.
Import Qz115a.
Import Qzef9.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.


Local Abbreviation opcode:=(function_body guestFn_op_sstore).


Theorem beacon_sstore_resume input ctxt s0 k lower sys head h x t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b ws cache cm target site args p ls rt v:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let R:=fun s=>floored_rows s bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items in
mapped start ->reached Qz1d.entry_call start main sys ->reached main sys (function_body guestFn_op_sstore) h ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
w2n sponge_frontier<=w2n pl ->input_nibble_order start pl ->witness_cache_after_workspaces start ws ->
linked_driver_memory h bs pl rows n bo arr tx log builder msg fence first ev a b ->
FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->frame_record ev ->
FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n pl ->
storage_key_order bs tx ->w2n pl+64<=w2n bs ->w2n(block_key_address bs)+64<=w2n log ->
w2n log+journal_bytes<=w2n tx ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->
(forall q u,lreach(function_body guestFn_op_sstore)h q u ->FLOOKUP(globals u)sk_key=Some(ValWord(block_key_address bs))) ->
w2n cm+40<=scratchStart ->(w2n cm+40<=w2n kb \/w2n kb+32<=w2n cm+32) ->
gas_cell h ev 112=Word cm ->gas_cell h cm 32=Word target ->account_block_key h bs target ->
cache_prefix h ws cache kb bs pl rows n bo arr tx log builder msg fence first ->
storage_cache_gap bs pl bo tx log msg fence items cache ->
FLOOKUP(globals head)nibble_key=FLOOKUP(globals(startup_mpt_state start))nibble_key ->
FLOOKUP(globals head)(strlit "evm_key_buf")=Some(ValWord kb) ->
apart_from (storage_input_prefix pl) cache ->
(w2n target+20<=w2n bs \/ (w2n heap_limit<=w2n target /\ w2n target+20<=dimword 64)) ->
(forall m y value,reached opcode h after_storage_mark m ->has_word m(strlit "addr")target ->
cache_prefix m ws cache kb bs pl rows n bo arr tx log builder msg fence first ->G m ->R m ->
evaluate(after_storage_mark,m)=(Some(panSem.Return value),y) ->lower<=clock y ->
(forall ptr,w2n pl<=w2n ptr ->w2n ptr+8<=w2n bs ->memory m ptr=memory h ptr) ->
exists next,cache_prefix y ws next kb bs pl rows n bo arr tx log builder msg fence first /\
storage_cache_gap bs pl bo tx log msg fence items next /\ apart_from (storage_input_prefix pl) next) ->
G h ->R h ->
lreach (function_body guestFn_op_sstore) h site x ->calls_here site(strlit "get_storage")args ->
Qz7e.entry_call x(strlit "get_storage")args p ls rt ->
evaluate(p,set_locals ls(dec_clock x))=(Some(panSem.Return v),t) ->lower<=clock t ->(G t /\R t) /\(read_indexes x bs tx ->read_indexes t bs tx) /\
(forall rec,base_addr start=n2w sourceBase ->FLOOKUP(globals sys)(strlit "bs")=Some(ValWord bs) ->
startup_stack x ev rec ->startup_stack t ev rec).
Proof.
intros D start main builder G R Map Sys Hit U P Sponge Nib Work Links Ev Fr Kb K88 Kpl Order PL Gap After O BA Low All
Top Away Ptr Cell Key Cache Sep HeadNib KeyHead InputGap Position Grow Gh Rh At Here En Run Time.
refine(beacon_sstore_current input ctxt s0 k lower sys head h x t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b ws cache cm target site args p ls rt v
D Map Sys Hit U P Sponge Nib Work Links Ev Fr Kb KeyHead K88 Kpl Order PL Gap After O BA Low All Top Away Ptr Cell Key Cache Sep HeadNib InputGap _ Gh Rh At Here En Run Time).
intros e z value Original Addr Read Tz Slab Ge Re Gz Rz Ke Ce _.
refine(original_resume_input input ctxt s0 k lower sys head e z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items target value ws cache kb D Map Sys (reached_trans _ _ _ _ _ _ Hit Original)
U P Sponge Nib Work Addr Order PL Gap After O BA Low Ke Ce Sep InputGap Position _ Ge Re Rz Read Tz).
intros m y Visit Am Cm Gm Rm Eval Cut Post.
apply(Grow m y value (reached_trans _ _ _ _ _ _ Original Visit) Am Cm Gm Rm Eval Cut).
intros ptr L H;rewrite (Post ptr ltac:(lia) H);exact(Slab ptr L H).
Qed.
End Qz2142.

Module Qz2143.
Import Qz9e3 Qz891 Qz1aa1 Qz9fd Qz17c4.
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
Import Qz20de Qz20df Qz20f7 Qz1cc4 Qz1a55 Qz2142 Qz1f1f Qzd62 Qzdb Qz3 Qz1 Qz436 Qz1a85 Qze5 Qzd57 Qzea5 Qzf1e Qz17 Qzdfe Qz1aa8 Qz60f Qz13d7 Qz31f Qz7e Qz12f9 Qz1a3 Qz5 Qz9fd Qz100d Qz1d Qz9ec Qz1f31 Qz6b7 Qz162 Qz1830 Qz4b Qzc31.
Import Qz115a.
Import Qzef9.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.


Local Abbreviation opcode:=(function_body guestFn_op_sstore).
Local Abbreviation original:=(function_body guestFn_get_storage_original).

Theorem beacon_sstore_cache input ctxt s0 k lower sys head h x t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b ws cache cm target site args p ls rt v:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let R:=fun s=>floored_rows s bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items in
mapped start ->reached Qz1d.entry_call start main sys ->reached main sys (function_body guestFn_op_sstore) h ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
w2n sponge_frontier<=w2n pl ->input_nibble_order start pl ->witness_cache_after_workspaces start ws ->
linked_driver_memory h bs pl rows n bo arr tx log builder msg fence first ev a b ->
FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->frame_record ev ->
FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n pl ->
storage_key_order bs tx ->w2n pl+64<=w2n bs ->w2n(block_key_address bs)+64<=w2n log ->
w2n log+journal_bytes<=w2n tx ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->
(forall q u,lreach(function_body guestFn_op_sstore)h q u ->FLOOKUP(globals u)sk_key=Some(ValWord(block_key_address bs))) ->
w2n cm+40<=scratchStart ->(w2n cm+40<=w2n kb \/w2n kb+32<=w2n cm+32) ->
gas_cell h ev 112=Word cm ->gas_cell h cm 32=Word target ->account_block_key h bs target ->
cache_prefix h ws cache kb bs pl rows n bo arr tx log builder msg fence first ->
storage_cache_gap bs pl bo tx log msg fence items cache ->
FLOOKUP(globals head)nibble_key=FLOOKUP(globals(startup_mpt_state start))nibble_key ->
FLOOKUP(globals head)(strlit "evm_key_buf")=Some(ValWord kb) ->
apart_from (storage_input_prefix pl) cache ->
(w2n target+20<=w2n bs \/ (w2n heap_limit<=w2n target /\ w2n target+20<=dimword 64)) ->
(forall m y value,reached opcode h after_storage_mark m ->has_word m(strlit "addr")target ->
cache_prefix m ws cache kb bs pl rows n bo arr tx log builder msg fence first ->G m ->R m ->
evaluate(after_storage_mark,m)=(Some(panSem.Return value),y) ->lower<=clock y ->
(forall ptr,w2n pl<=w2n ptr ->w2n ptr+8<=w2n bs ->memory m ptr=memory h ptr) ->
forall hp,heap_ptr_at m hp ->
let X:=fun b len=>storage_input_prefix pl b len \/ storage_resume_regions m bs pl rows n bo arr tx log builder msg fence first items kb b len in
apart_from X cache ->(forall b len,X b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n hp) ->
exists top next,heap_ptr_at y top /\witness_storage_cache y top ws next /\apart_from X next) ->
G h ->R h ->
lreach (function_body guestFn_op_sstore) h site x ->calls_here site(strlit "get_storage")args ->
Qz7e.entry_call x(strlit "get_storage")args p ls rt ->
evaluate(p,set_locals ls(dec_clock x))=(Some(panSem.Return v),t) ->lower<=clock t ->(G t /\R t) /\(read_indexes x bs tx ->read_indexes t bs tx) /\
(forall rec,base_addr start=n2w sourceBase ->FLOOKUP(globals sys)(strlit "bs")=Some(ValWord bs) ->
startup_stack x ev rec ->startup_stack t ev rec).
Proof.
intros D start main builder G R Map Sys Hit U P Sponge Nib Work Links Ev Fr Kb K88 Kpl Order PL Gap After O BA Low All
Top Away Ptr Cell Key Cache Sep HeadNib KeyHead InputGap Position Grow Gh Rh At Here En Run Time.
refine(beacon_sstore_resume input ctxt s0 k lower sys head h x t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b ws cache cm target site args p ls rt v
D Map Sys Hit U P Sponge Nib Work Links Ev Fr Kb K88 Kpl Order PL Gap After O BA Low All Top Away Ptr Cell Key Cache Sep HeadNib KeyHead InputGap Position _ Gh Rh At Here En Run Time).
intros m y value Site Addr Cb Gb Rb Read End Keep.
pose proof(reached_trans _ _ _ _ _ _ Hit Site)as Visit.
pose proof(proj1 Cb)as(hp & HpPtr & _ & Limit & _ & Ready).
pose proof Work as(_ & _ & _ & nib & Nw & _).
pose proof(initialized_system_nibble_origin input ctxt s0 k sys after_storage_mark m D Sys Visit)as Eq.
assert(Before:w2n bs+80<=w2n log)by(destruct Order;lia).
pose proof(cache_sites_from_owned_storage input ctxt s0 k sys m hp ws cache lower _ D Sys Visit U P HpPtr Limit Work Ready
(storage_cache_gap_at m bs pl rows n bo arr tx log builder msg fence first items ws cache kb Cb Sep)
ltac:(rewrite Read;exact End))as Sites.
pose proof(resume_regions_apart m bs pl rows n bo arr tx log builder msg fence first items kb ws cache Cb Sep)as Old.
assert(BoundX:forall b len,storage_input_prefix pl b len \/ storage_resume_regions m bs pl rows n bo arr tx log builder msg fence first items kb b len ->
88<=w2n b /\24<=len /\w2n b+len<=w2n hp).
{ intros base len [(-> & ->)|[I|[(-> & ->)|(-> & ->)]]].
+ pose proof Rb as(_ & (_ & _ & _ & _ & _ & (q & _ & _ & _ & Hq & _ & _ & BT & TF & FM & MF & FH & _) & _) & _).
unfold heap_ptr_at in Hq;rewrite HpPtr in Hq;injection Hq as <-.
change(w2n(n2w 88:word 64))with 88;change(2701132496<=w2n pl)in Sponge;lia.
+ destruct(storage_read_bounds head m bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items hp
Gb Rb HpPtr Sponge PL Before After O BA base len I)as(Lb & Sz & Hi & _);auto.
+ pose proof Rb as(_ & (_ & _ & _ & _ & _ & (q & _ & _ & _ & Hq & _ & _ & BT & TF & FM & MF & FH & _) & _) & _).
unfold heap_ptr_at in Hq;rewrite HpPtr in Hq;injection Hq as <-.
change(2701132496<=w2n pl)in Sponge;destruct Order;lia.
+ pose proof Rb as(_ & (_ & _ & _ & _ & _ & (q & _ & _ & _ & Hq & _ & _ & BT & TF & FM & MF & FH & _) & _) & _).
unfold heap_ptr_at in Hq;rewrite HpPtr in Hq;injection Hq as <-;lia. }
destruct(Grow m y value Site Addr Cb Gb Rb Read End Keep hp HpPtr
ltac:(intros b0 n0 c0 k0 [I|I];[apply(InputGap b0 n0 c0 k0 I)|apply(Old b0 n0 c0 k0 I )]) BoundX)
as(top & next & PtrNew & New & Apart).
destruct(storage_cache_post input ctxt s0 k sys head m y bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items nib lower value ws cache kb D Sys Visit U P Gb Rb PL Before After O BA Low Sponge
(eq_trans Eq Nw) (Nib nib Nw) Sites Read End Cb
(ex_intro _ top(ex_intro _ next(conj PtrNew(conj New ltac:(intros b0 n0 c0 k0 I;exact(Apart b0 n0 c0 k0(or_intror I))))))))as(row & Ct & GapOut).
pose proof(proj1 Ct)as(hr & _ & _ & _ & _ & _ & (_ & A) & _ & _ & R1).
pose proof New as(_ & (_ & B) & _ & _ & R2).
rewrite A in B;injection B as Same.
assert(row=next)by(rewrite <-(read_ready_instance y hr row R1),<-(read_ready_instance y top next R2),Same;reflexivity).
subst row;exists next;split;[exact Ct|split;[exact GapOut|]].
intros b0 n0 c0 k0 I;exact(Apart b0 n0 c0 k0(or_introl I)).
Qed.
End Qz2143.

Module Qz2144.
Import Qz9e3 Qz891 Qz1aa1 Qz9fd Qz17c4.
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
Import Qz1cc4 Qz1a55 Qz2143 Qz1f1f Qz20f5 Qzd62 Qzdb Qz3 Qz1 Qz436 Qz1a85 Qze5 Qzd57 Qzf1e Qz17 Qzdfe Qz1aa8 Qz60f Qz13d7 Qz31f Qz7e Qz12f9 Qz1a3 Qz5 Qz100d Qz1d Qz9ec Qz6b7 Qz162 Qz1830 Qz4b.
Import Qz115a.
Import Qzef9.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.


Local Abbreviation opcode:=(function_body guestFn_op_sstore).
Local Abbreviation original:=(function_body guestFn_get_storage_original).

Theorem beacon_sstore_ready input ctxt s0 k lower sys head h x t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b ws cache cm target site args p ls rt v:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let R:=fun s=>floored_rows s bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items in
mapped start ->reached Qz1d.entry_call start main sys ->reached main sys (function_body guestFn_op_sstore) h ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
w2n sponge_frontier<=w2n pl ->input_nibble_order start pl ->witness_cache_after_workspaces start ws ->
linked_driver_memory h bs pl rows n bo arr tx log builder msg fence first ev a b ->
FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->frame_record ev ->
FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n pl ->
storage_key_order bs tx ->w2n pl+64<=w2n bs ->w2n(block_key_address bs)+64<=w2n log ->
w2n log+journal_bytes<=w2n tx ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->
(forall q u,lreach(function_body guestFn_op_sstore)h q u ->FLOOKUP(globals u)sk_key=Some(ValWord(block_key_address bs))) ->
w2n cm+40<=scratchStart ->(w2n cm+40<=w2n kb \/w2n kb+32<=w2n cm+32) ->
gas_cell h ev 112=Word cm ->gas_cell h cm 32=Word target ->account_block_key h bs target ->
cache_prefix h ws cache kb bs pl rows n bo arr tx log builder msg fence first ->
storage_cache_gap bs pl bo tx log msg fence items cache ->
FLOOKUP(globals head)nibble_key=FLOOKUP(globals(startup_mpt_state start))nibble_key ->
FLOOKUP(globals head)(strlit "evm_key_buf")=Some(ValWord kb) ->
apart_from (storage_input_prefix pl) cache ->
(w2n target+20<=w2n bs \/ (w2n heap_limit<=w2n target /\ w2n target+20<=dimword 64)) ->
(forall m y value,reached opcode h after_storage_mark m ->has_word m(strlit "addr")target ->
cache_prefix m ws cache kb bs pl rows n bo arr tx log builder msg fence first ->G m ->R m ->
evaluate(after_storage_mark,m)=(Some(panSem.Return value),y) ->lower<=clock y ->
(forall ptr,w2n pl<=w2n ptr ->w2n ptr+8<=w2n bs ->memory m ptr=memory h ptr) ->
reader_ready m ws) ->
G h ->R h ->
lreach (function_body guestFn_op_sstore) h site x ->calls_here site(strlit "get_storage")args ->
Qz7e.entry_call x(strlit "get_storage")args p ls rt ->
evaluate(p,set_locals ls(dec_clock x))=(Some(panSem.Return v),t) ->lower<=clock t ->(G t /\R t) /\(read_indexes x bs tx ->read_indexes t bs tx) /\
(forall rec,base_addr start=n2w sourceBase ->FLOOKUP(globals sys)(strlit "bs")=Some(ValWord bs) ->
startup_stack x ev rec ->startup_stack t ev rec).
Proof.
intros D start main builder G R Map Sys Hit U P Sponge Nib Work Links Ev Fr Kb K88 Kpl Order PL Gap After O BA Low All
Top Away Ptr Cell Key Cache Sep HeadNib KeyHead InputGap Position Reader Gh Rh At Here En Run Time.
refine(beacon_sstore_cache input ctxt s0 k lower sys head h x t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b ws cache cm target site args p ls rt v
D Map Sys Hit U P Sponge Nib Work Links Ev Fr Kb K88 Kpl Order PL Gap After O BA Low All Top Away Ptr Cell Key Cache Sep HeadNib KeyHead InputGap Position _ Gh Rh At Here En Run Time).
intros m y value Site Addr Cb Gb Rb Read End Keep hp HpPtr X SepX Bounds.
pose proof(proj1 Cb)as(q & Hq & _ & _ & _ & Ready).
unfold heap_ptr_at in Hq;rewrite HpPtr in Hq;injection Hq as <-.
exact(after_mark_cache input ctxt s0 k sys m y lower hp ws cache X value D Sys
(reached_trans _ _ _ _ _ _ Hit Site) U P Work HpPtr Ready
(Reader m y value Site Addr Cb Gb Rb Read End Keep) SepX Bounds Read End).
Qed.
End Qz2144.

Module Qz2145.
Import Qz9e3 Qz891 Qz9fd Qz1aa1.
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
Import Qz1cc4 Qz1a55 Qz2143 Qz1f1f Qz20f5 Qzd62 Qzdb Qz3 Qz1 Qz436 Qz1a85 Qze5 Qzd57 Qzf1e Qz17 Qzdfe Qz1aa8 Qz60f Qz13d7 Qz31f Qz7e Qz12f9 Qz1a3 Qz5 Qz100d Qz1d Qz9ec Qz6b7 Qz162 Qz1830 Qz4b.
Import Qz2144 Qz20fb Qzc62.
Import Qz115a.
Import Qzef9.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.


Local Abbreviation opcode:=(function_body guestFn_op_sstore).
Local Abbreviation original:=(function_body guestFn_get_storage_original).

Theorem beacon_sstore_forest input ctxt s0 k lower sys head h x t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b ws cache cm target site args p ls rt v:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let R:=fun s=>floored_rows s bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items in
mapped start ->reached Qz1d.entry_call start main sys ->reached main sys (function_body guestFn_op_sstore) h ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
w2n sponge_frontier<=w2n pl ->input_nibble_order start pl ->witness_cache_after_workspaces start ws ->
linked_driver_memory h bs pl rows n bo arr tx log builder msg fence first ev a b ->
FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->frame_record ev ->
FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n pl ->
storage_key_order bs tx ->w2n pl+64<=w2n bs ->w2n(block_key_address bs)+64<=w2n log ->
w2n log+journal_bytes<=w2n tx ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->
(forall q u,lreach(function_body guestFn_op_sstore)h q u ->FLOOKUP(globals u)sk_key=Some(ValWord(block_key_address bs))) ->
w2n cm+40<=scratchStart ->(w2n cm+40<=w2n kb \/w2n kb+32<=w2n cm+32) ->
gas_cell h ev 112=Word cm ->gas_cell h cm 32=Word target ->account_block_key h bs target ->
cache_prefix h ws cache kb bs pl rows n bo arr tx log builder msg fence first ->
storage_cache_gap bs pl bo tx log msg fence items cache ->
FLOOKUP(globals head)nibble_key=FLOOKUP(globals(startup_mpt_state start))nibble_key ->
FLOOKUP(globals head)(strlit "evm_key_buf")=Some(ValWord kb) ->
apart_from (storage_input_prefix pl) cache ->
(w2n target+20<=w2n bs \/ (w2n heap_limit<=w2n target /\ w2n target+20<=dimword 64)) ->
(forall m y value,reached opcode h after_storage_mark m ->has_word m(strlit "addr")target ->
cache_prefix m ws cache kb bs pl rows n bo arr tx log builder msg fence first ->G m ->R m ->
evaluate(after_storage_mark,m)=(Some(panSem.Return value),y) ->lower<=clock y ->
(forall ptr,w2n pl<=w2n ptr ->w2n ptr+8<=w2n bs ->memory m ptr=memory h ptr) ->
exists beg last,88<=beg /\block_witness_forest m ws bs beg last) ->
G h ->R h ->
lreach (function_body guestFn_op_sstore) h site x ->calls_here site(strlit "get_storage")args ->
Qz7e.entry_call x(strlit "get_storage")args p ls rt ->
evaluate(p,set_locals ls(dec_clock x))=(Some(panSem.Return v),t) ->lower<=clock t ->(G t /\R t) /\(read_indexes x bs tx ->read_indexes t bs tx) /\
(forall rec,base_addr start=n2w sourceBase ->FLOOKUP(globals sys)(strlit "bs")=Some(ValWord bs) ->
startup_stack x ev rec ->startup_stack t ev rec).
Proof.
intros D start main builder G R Map Sys Hit U P Sponge Nib Work Links Ev Fr Kb K88 Kpl Order PL Gap After O BA Low All
Top Away Ptr Cell Key Cache Sep HeadNib KeyHead InputGap Position Reader Gh Rh At Here En Run Time.
refine(beacon_sstore_ready input ctxt s0 k lower sys head h x t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b ws cache cm target site args p ls rt v
D Map Sys Hit U P Sponge Nib Work Links Ev Fr Kb K88 Kpl Order PL Gap After O BA Low All Top Away Ptr Cell Key Cache Sep HeadNib KeyHead InputGap Position _ Gh Rh At Here En Run Time).
intros m y value Site Addr Cb Gb Rb Read End Keep.
destruct(Reader m y value Site Addr Cb Gb Rb Read End Keep)as(beg & last & L & Forest).
exact(system_reader_ready input ctxt s0 k sys m lower ws bs beg last D Sys
(reached_trans _ _ _ _ _ _ Hit Site) U P Work (N.le_trans _ _ _ End(evaluate_clock _ _ _ _ Read)) L Forest).
Qed.
End Qz2145.

Module Qz2146.
Import Qz9e3 Qz891 Qz9fd Qz1aa1.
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
Import Qz1cc4 Qz1a55 Qz2143 Qz1f1f Qz20f5 Qzd62 Qzdb Qz3 Qz1 Qz436 Qz1a85 Qze5 Qzd57 Qzf1e Qz17 Qzdfe Qz1aa8 Qz60f Qz13d7 Qz31f Qz7e Qz12f9 Qz1a3 Qz5 Qz100d Qz1d Qz9ec Qz6b7 Qz162 Qz1830 Qz4b.
Import Qz2144 Qz20fb Qzc62.
Import Qz2145 Qzc61.
Import Qz115a.
Import Qzef9.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.


Local Abbreviation opcode:=(function_body guestFn_op_sstore).
Local Abbreviation original:=(function_body guestFn_get_storage_original).

Theorem beacon_sstore_owned input ctxt s0 k lower sys head h x t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b ws cache cm target site args p ls rt v:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let R:=fun s=>floored_rows s bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items in
mapped start ->reached Qz1d.entry_call start main sys ->reached main sys (function_body guestFn_op_sstore) h ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
w2n sponge_frontier<=w2n pl ->input_nibble_order start pl ->witness_cache_after_workspaces start ws ->
linked_driver_memory h bs pl rows n bo arr tx log builder msg fence first ev a b ->
FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->frame_record ev ->
FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n pl ->
storage_key_order bs tx ->w2n pl+64<=w2n bs ->w2n(block_key_address bs)+64<=w2n log ->
w2n log+journal_bytes<=w2n tx ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->
(forall q u,lreach(function_body guestFn_op_sstore)h q u ->FLOOKUP(globals u)sk_key=Some(ValWord(block_key_address bs))) ->
w2n cm+40<=scratchStart ->(w2n cm+40<=w2n kb \/w2n kb+32<=w2n cm+32) ->
gas_cell h ev 112=Word cm ->gas_cell h cm 32=Word target ->account_block_key h bs target ->
cache_prefix h ws cache kb bs pl rows n bo arr tx log builder msg fence first ->
storage_cache_gap bs pl bo tx log msg fence items cache ->
FLOOKUP(globals head)nibble_key=FLOOKUP(globals(startup_mpt_state start))nibble_key ->
FLOOKUP(globals head)(strlit "evm_key_buf")=Some(ValWord kb) ->
apart_from (storage_input_prefix pl) cache ->
(w2n target+20<=w2n bs \/ (w2n heap_limit<=w2n target /\ w2n target+20<=dimword 64)) ->
w2n pl<=w2n ws ->
(exists beg last,88<=beg /\block_witness_forest h ws bs beg last) ->
G h ->R h ->
lreach (function_body guestFn_op_sstore) h site x ->calls_here site(strlit "get_storage")args ->
Qz7e.entry_call x(strlit "get_storage")args p ls rt ->
evaluate(p,set_locals ls(dec_clock x))=(Some(panSem.Return v),t) ->lower<=clock t ->(G t /\R t) /\(read_indexes x bs tx ->read_indexes t bs tx) /\
(forall rec,base_addr start=n2w sourceBase ->FLOOKUP(globals sys)(strlit "bs")=Some(ValWord bs) ->
startup_stack x ev rec ->startup_stack t ev rec).
Proof.
intros D start main builder G R Map Sys Hit U P Sponge Nib Work Links Ev Fr Kb K88 Kpl Order PL Gap After O BA Low All
Top Away Ptr Cell Key Cache Sep HeadNib KeyHead InputGap Position Below (beg & last & L & Forest) Gh Rh At Here En Run Time.
refine(beacon_sstore_forest input ctxt s0 k lower sys head h x t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b ws cache cm target site args p ls rt v
D Map Sys Hit U P Sponge Nib Work Links Ev Fr Kb K88 Kpl Order PL Gap After O BA Low All Top Away Ptr Cell Key Cache Sep HeadNib KeyHead InputGap Position _ Gh Rh At Here En Run Time).
intros m y value Site Addr Cb Gb Rb Read End Keep.
exists beg,last;split;[exact L|].
destruct Forest as(_ & _ & Witness & Upper).
pose proof Rb as(_ & (_ & _ & _ & _ & _ & (hp & old & fresh & warm & PtrM & _ & Lim & BT & TF & FM & MF & FH & Bs & _) & _) & _).
split;[exact Bs|split;[exists hp;split;[exact PtrM|lia]|split;[|exact Upper]]].
destruct(proj1 Cache)as(_ & _ & _ & _ & _ & Ws & _).
destruct(proj1 Cb)as(_ & _ & _ & _ & _ & WsM & _).
apply(protected_witness_forest_frame h m ws bs beg last Witness (eq_trans WsM(eq_sym Ws))).
intros ptr Lo Hi;apply Keep;lia.
Qed.
End Qz2146.

Module Qz2147.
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
Import Qzdfe Qza4 Qz1187 Qz115a Qzd6c Qz5 Qz9ec Qz162 Qz4b.
Open Scope N_scope.
Import ListNotations.
Local Opaque guest_table guestAst evaluate.

(* On a storage access the selected table is the second warm row.
   The 52-byte temporary key lies below the journal and the message. *)
Lemma storage_buffer_indexes {F}(x z:state 64 F)bs pl rows n bo arr tx log builder msg fence first (kb:word 64):
runtime_message_tables x bs pl rows n bo arr tx log builder msg fence first ->
read_indexes x bs tx ->w2n kb+32<=w2n bs ->storage_key_order bs tx ->
globals z=globals x ->memaddrs z=memaddrs x ->be z=be x ->
((forall a,w2n a+8<=w2n heap_limit ->memory z a=memory x a) \/
unchanged_around_bytes x z(w2n kb)32 \/unchanged_around_bytes x z(w2n(block_key_address bs))52) ->
read_indexes z bs tx.
Proof.
intros R I Lo Order G D B W.
destruct W as[Heap|[Early|Key]].
- pose proof R as(hp & _ & _ & _ & H & _ & Fit & _).
refine(read_indexes_block_words x z bs pl rows n bo arr tx log builder msg fence first hp hp R I H _ (N.le_refl _) D B _).
+ unfold heap_ptr_at;now rewrite G.
+ intros;apply Heap;lia.
- pose proof R as(hp & _ & _ & _ & H & _ & Fit & _).
refine(read_indexes_block_words x z bs pl rows n bo arr tx log builder msg fence first hp hp R I H _ (N.le_refl _) D B _).
+ unfold heap_ptr_at;now rewrite G.
+ intros;apply Early;right;lia.
- exact(read_indexes_key_copy x z bs pl rows n bo arr tx log builder msg fence first R I (proj1 Order)(proj2 Order)G D B Key).
Qed.
End Qz2147.

Module Qz2148.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qz464 Qz1d6f Qz3 Qz2a5 Qz46 Qze5 Qz4d Qz4c Qz2bf Qz101b Qz45f Qz195d Qz17 Qz2ff Qz51 Qz7e Qz466 Qz1233 Qz1a3 Qz5 Qz100d.

Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation opcode:=(function_body guestFn_op_sstore).

Definition sstore_leaf p:=neutral_statement p ||
match p with Store a e=>slot_write [96] a e|_=>false end.
Definition sstore_calls f:=arithmetic_reader 8 f ||
member_name (List.map strlit ["stack_pop";"charge_gas";"pc_add";"credit_state_gas_refund";"charge_state_gas"]) f ||
member_name (List.map strlit ["u256_to_be32";"is_warm_storage_key";"warm_storage_key";
"get_storage_original";"get_storage";"set_storage"]) f.
Lemma sstore_checked:invariant_check sstore_leaf sstore_calls opcode=true.
Proof. vm_compute;reflexivity. Qed.


Lemma sstore_leaf_heap {F}(h x z:state 64 F) ev q r:
code h=guest_table ->FLOOKUP(globals x)(strlit "ev")=Some(ValWord ev) ->frame_record ev ->
sstore_leaf q=true ->lreach opcode h q x ->evaluate(q,x)=(r,z) ->launch_flow r ->operand_heap x z.
Proof.
intros C Ev (Lo & Hi & _) Check At Run Flow.
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
apply orb_true_iff in Check as[Check|Sq].
- assert(Read:read_only(fun _=>false)q=true).
{ destruct q;cbn[neutral_statement]in Check;try discriminate Check;
cbn[Qz51.read_only Qz50.read_only];try reflexivity.
destruct v;[reflexivity|discriminate Check]. }
assert(NoCalls:@read_env F(fun _=>false))by(intros f Impossible;discriminate Impossible).
pose proof(read_only_sound _ NoCalls q Read x z r (lreach_code _ _ _ _ C At) Run)as Eq.
refine(conj(f_equal snd Eq)(conj D(conj B _)));intros;now rewrite(f_equal fst Eq:memory z=memory x).
- destruct q;try discriminate Sq.
lazymatch type of Sq with slot_write _ ?a ?e=true=>rename a into dstExp;rename e into valExp end.
pose proof Run as E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval x dstExp)as[[[dst]| |]|]eqn:A,(eval x valExp)as[v|]eqn:V;
try(injection E as <- <-;cbn in Flow;contradiction).
destruct(mem_stores _ _ _ _)eqn:St in E;try(injection E as <- <-;cbn in Flow;contradiction).
injection E as <- _.
destruct(checked_slot_word _ _ _ x ev dst v Sq Ev A V)as(i & wv & In & -> & ->).
refine(conj(proj2(store_keeps_bindings _ _ _ _ Run))(conj D(conj B _))).
intros addr End;apply(proj2(proj2(stored_word _ _ _ _ _ _ A V Run)));intro Eq;subst addr.
destruct In as[<-|[]];change scratchEnd with 2965299200 in Hi.
rewrite frame_slot_offset in End by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
End Qz2148.

Module Qz2149.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qz1d6f Qz3 Qz2a5 Qz16f5 Qze5 Qz2bf Qz1688 Qz45b Qz1ca7 Qz17 Qzed4 Qz48b Qz7e Qz5 Qz13e9.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate guest_table guestAst.

Lemma sstore_frame_call {F}(x z:state 64 F) ev f args p ls rt r:
mapped x ->frame_record ev ->FLOOKUP(globals x)(strlit "ev")=Some(ValWord ev) ->
member_name (List.map strlit ["stack_pop";"charge_gas";"pc_add";"credit_state_gas_refund";"charge_state_gas"]) f=true ->
Qz7e.entry_call x f args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(r,z) ->
finish_or_error r ->operand_heap x z.
Proof.
intros M Fr Ev Name En Run Good.
pose proof(proj1 M)as C.
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
assert(Far:forall addr,w2n addr+8<=scratchStart ->forall i,List.In i [64;72;192] ->addr<>(ev+n2w i)%w).
{ intros a Low i [<-|[<-|[<-|[]]]];apply scratch_frame_slot_disjoint;try exact Fr;lia. }
apply member_name_in in Name;cbn[List.map List.In]in Name.
destruct Name as[<-|[<-|[<-|[<-|[<-|[]]]]]].
- pose proof(Qz1688.lookup_body _ _ _ _ _ _ _ _ _ C En Qz16f5.pop_lookup)as ->.
refine(conj _(conj D(conj B(catalog_pop_older_words(set_locals ls(dec_clock x)) z ev r M Fr Ev Run Good)))).
apply fmap_eq_flookup;intro k;exact(full_globals_sound k _(preserves_key_sound k 4)(function_body guestFn_stack_pop)ltac:(vm_compute;reflexivity)(set_locals ls(dec_clock x)) z r C Run).
- refine(conj _(conj D(conj B(catalog_slot_older_words x z (strlit "charge_gas") args p ls rt ev r eq_refl M Ev Fr En Run)))).
pose proof(Qz1688.lookup_body _ _ _ _ _ _ _ _ _ C En Qz16f5.charge_lookup)as ->.
apply fmap_eq_flookup;intro k;exact(full_globals_sound k _(preserves_key_sound k 4)(function_body guestFn_charge_gas)ltac:(vm_compute;reflexivity)(set_locals ls(dec_clock x)) z r C Run).
- refine(conj _(conj D(conj B(catalog_slot_older_words x z (strlit "pc_add") args p ls rt ev r eq_refl M Ev Fr En Run)))).
destruct En as(vs & _ & Lk & _);rewrite C in Lk.
apply fmap_eq_flookup;intro k;exact(preserves_key_sound k 4(strlit "pc_add")ltac:(vm_compute;reflexivity)vs p ls rt Lk(set_locals ls(dec_clock x)) z r C Run).
- pose proof(Qz1688.lookup_body _ _ _ _ _ _ _ _ _ C En credit_lookup)as ->.
refine(conj(credit_globals (set_locals ls(dec_clock x)) z r C Run)(conj D(conj B _))).
destruct credit_writes_checked as(A & G & W).
intros a Low;exact(slot3_body_keep (set_locals ls(dec_clock x)) z ev _ _ r C Ev A G W credit_cw Run a(Far a Low)).
- pose proof(Qz1688.lookup_body _ _ _ _ _ _ _ _ _ C En Qz1ca7.charge_lookup)as ->.
refine(conj(charge_globals (set_locals ls(dec_clock x)) z r C Run)(conj D(conj B _))).
destruct state_charge_writes_checked as(A & G & W).
intros a Low;exact(slot3_body_keep (set_locals ls(dec_clock x)) z ev _ _ r C Ev A G W charge_cw Run a(Far a Low)).
Qed.
End Qz2149.

Module Qz214a.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qz464 Qz1d6f Qz2148 Qz2149 Qz109f Qz3 Qz2f5 Qz352 Qze5 Qz2bf Qz45b Qz45f Qz1c2b Qz195d Qz17 Qz946 Qz944 Qz2ff Qz945 Qz51 Qz31f Qz7e Qz1233 Qz1a3 Qz5 Qz100d.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation opcode:=(function_body guestFn_op_sstore).

Lemma sstore_active:keeps_key(strlit "ev")leaves_active opcode=true.
Proof. vm_compute;reflexivity. Qed.

Definition sstore_writers:=List.map strlit ["u256_to_be32";"is_warm_storage_key";"warm_storage_key";
"get_storage_original";"get_storage";"set_storage"].
Lemma sstore_quiet:List.forallb evm_quiet_fn sstore_writers=true.
Proof. vm_compute;reflexivity. Qed.

Theorem sstore_flow {F}(h t:state 64 F) ev (P:state 64 F->Prop) r lower:
mapped h ->FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->frame_record ev ->
(forall x y,mapped x ->operand_heap x y ->P x ->P y) ->
(forall site f args x body ls rt v z,List.In f sstore_writers ->
lreach opcode h site x ->calls_here site f args ->P x ->
Qz7e.entry_call x f args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->P z) ->
P h ->evaluate(opcode,h)=(r,t) ->finish_or_error r ->lower<=clock t ->P t.
Proof.
intros M Ev Fr Move Write Init Run Good Time.
assert(Active:forall q x,lreach opcode h q x ->FLOOKUP(globals x)(strlit "ev")=Some(ValWord ev)).
{ intros q x L;exact(eq_trans(proj2(lreach_keeps_key _ _ (proj1 active_writer_table) _ _ _ _ (proj1 M) sstore_active L))Ev). }
refine(mapped_lexical_check opcode h P sstore_leaf sstore_calls M _ _ _ sstore_checked r t Init Run _).
- intros x y Mx Eq D B;apply(Move x y Mx).
refine(conj(f_equal snd Eq)(conj D(conj B _)));intros;now rewrite(f_equal fst Eq:memory y=memory x).
- intros q Check x o z L Px Body Flow.
exact(Move x z(path_mapped _ _ _ _ M(lreach_reached _ _ _ _ L))
(sstore_leaf_heap h x z ev q o (proj1 M)(Active q x L)Fr Check L Body Flow)Px).
- intros site f args Check Here x body ls rt o z L Px En Body Flow.
pose proof(lreach_reached _ _ _ _ L)as At.
pose proof(path_mapped _ _ _ _ M At)as Mx.
unfold sstore_calls in Check;repeat rewrite orb_true_iff in Check;destruct Check as[[Read|Gas]|W].
+ destruct En as(vs & _ & Lk & _);rewrite(proj1 Mx)in Lk.
pose proof(arithmetic_reader_sound 8 f Read vs body ls rt Lk(set_locals ls(dec_clock x)) z o (proj1 Mx) Body)as Eq.
destruct(evaluate_invariants _ _ _ _ Body)as(D & _ & B & _).
refine(Move x z Mx(conj(f_equal snd Eq)(conj D(conj B _)))Px);intros;now rewrite(f_equal fst Eq:memory z=memory x).
+ exact(Move x z Mx(sstore_frame_call x z ev f args body ls rt o Mx Fr (Active site x L) Gas En Body Flow)Px).
+ apply member_name_in in W.
pose proof((proj1(List.forallb_forall _ _))sstore_quiet f W)as Quiet.
destruct(quiet_call_finishes_as_return _ _ _ _ _ _ _ _ (proj1 Mx) Quiet En Body Flow)as(v & ->).
pose proof(enter_observed_call _ _ _ _ _ _ _ _ _ At Here En)as Enter.
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ Enter Run Body)as Bound.
exact(Write site f args x body ls rt v z W L Here Px En Body ltac:(lia)).
- destruct r;exact Good || contradiction.
Qed.
End Qz214a.

Module Qz214b.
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
Import Qz2147 Qz1cc4 Qz1efc Qz1a55 Qz1a6b Qz1f15 Qz2132 Qz2135 Qz214a Qz2136 Qz2139 Qz1d6e Qzd62 Qz3 Qz352 Qz1a85 Qze5 Qzd57 Qz1c2b Qzf1e Qz17 Qzdfe Qz2ff Qz31f Qz115a Qz50 Qz5 Qz100d Qz9ec Qz6b7 Qz4b.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.


Local Abbreviation opcode:=(function_body guestFn_op_sstore).
Local Abbreviation original:=(function_body guestFn_get_storage_original).

Theorem before_original_indexes {FF}(head h:state 64 FF) bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b ws cache site0 x0 args0:
let builder:=BuilderKeyBuffer buf in
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let R:=fun s L=>floored_rows s bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo L in
mapped h ->linked_driver_memory h bs pl rows n bo arr tx log builder msg fence first ev a b ->
FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->frame_record ev ->
FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->FLOOKUP(globals head)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n pl ->
storage_key_order bs tx ->w2n pl+64<=w2n bs ->w2n(block_key_address bs)+64<=w2n log ->
w2n log+journal_bytes<=w2n tx ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->
(forall q u,lreach(function_body guestFn_op_sstore)h q u ->FLOOKUP(globals u)sk_key=Some(ValWord(block_key_address bs))) ->
cache_prefix h ws cache kb bs pl rows n bo arr tx log builder msg fence first ->
G h ->R h items ->read_indexes h bs tx ->
lreach opcode h site0 x0 ->calls_here site0(strlit "get_storage_original")args0 ->G x0 /\R x0 items /\read_indexes x0 bs tx.
Proof.
intros builder G R M Links Ev Fr Kb KeyHead K88 Kpl Order PL Gap After O BA Low All Cache Gh Rh Ih At0 Here0.
assert(Before:w2n bs+80<=w2n log)by(destruct Order;lia).
set(Inv:=fun u=>G u /\R u items /\read_indexes u bs tx).

assert(Frame:forall x y,state_frame y=state_frame x ->Inv x ->Inv y).
{ intros x y Eq (Gx & Rx & Ix).
exact(conj(beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x y Eq Gx)
(conj(rows_frame_step x y bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After Eq Rx)
(read_indexes_state_frame x y bs tx Eq Ix))).
}
apply(Frame (state_frame x0) x0 eq_refl).
refine(proj1(sstore_before_original h x0 Inv site0 args0 (proj1 M)
(Frame h (state_frame h) eq_refl (conj Gh(conj Rh Ih))) _ At0 Here0)).
intros site x f args p ls rt At Here Split En z v Body Pre.
apply(Frame z (state_frame z) eq_refl).
destruct(Frame (state_frame x) x eq_refl Pre)as(Gx & Rx & Ix).
unfold original_calls in Split;apply orb_true_iff in Split.
assert(Keep:(G z /\ R z items) /\(read_indexes x bs tx ->read_indexes z bs tx) ->Inv z)
by(intros ((A & B) & F);exact(conj A(conj B(F Ix)))).
destruct Split as[Allowed|Warm].
+ {
pose proof(proj1 Links)as(hp & _ & _ & _ & _ & _ & Lim & BT & TF & FM & MF & FH & _).
assert(Fit:w2n kb+32<=scratchStart)by(change(w2n heap_limit)with scratchStart in Lim;lia).
pose proof(eq_trans(proj2(lreach_keeps_key _ _ (proj1 active_writer_table) _ _ _ _ (proj1 M) sstore_active At))Ev)as Ex.
destruct(prefix_effect h x z ev kb bs site f args p ls rt v M Kb Fit ltac:(pose proof(w2n_lt log);lia)
At Here Allowed En Body Ex (All site x At))as(Gl & Eff).
pose proof(path_mapped _ _ _ _ M(lreach_reached _ _ _ _ At))as Mx.
destruct(evaluate_invariants _ _ _ _ Body)as(Dom & _ & Byte & _).
destruct(sload_buffer_step head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x z
prior kbuf address lo items kb Mx Gx Rx KeyHead K88 Kpl Order PL Gap After O BA Low Gl Dom Byte)as(Gz & Rz & _).
- destruct Eff as[S|W];[left|now right].
intros ptr H;apply S;intro Bad;pose proof(stack_cells_high ev ptr Fr Bad);lia.
- split;[exact Gz|split;[exact Rz|]].
refine(storage_buffer_indexes x z bs pl rows n bo arr tx log builder msg fence first kb
(mark_message bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop head x Gx)
Ix ltac:(lia) Order Gl Dom Byte _).
destruct Eff as[S|W];[left|now right].
intros ptr H;apply S;intro Bad;pose proof(stack_cells_high ev ptr Fr Bad);lia. }
+ apply bool_decide_spec in Warm;subst f;apply Keep;destruct(proj2(sstore_prelude_sites head h bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b ws cache M Links Ev Fr Kb KeyHead K88 Kpl (All _ _ (lr0 _ _))
Order PL Gap After O BA Low All Gh Rh Cache) x site args p ls rt v z At Here En Body)as(Post & Iwarm & _);exact(conj Post Iwarm).
Qed.
End Qz214b.

Module Qz214c.
Import Qz1a4a.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzd6b Qz1a45 Qz1eff Qz1a55 Qzd62 Qzdb Qzd68 Qz16f4 Qz46 Qzd57 Qzdd9 Qz17 Qz19a2 Qzd63 Qz5 Qz67b Qz1a40 Qz162 Qz1175 Qz4b.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Lemma journal_state {F}(head s en:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop hp top nj:
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
mapped s ->G s ->heap_ptr_at s hp ->aligned 3 top ->w2n hp<=w2n top<=w2n heap_limit ->
w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
w2n log+journal_bytes<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+journal_bytes<=floor ->
globals en=(globals s |+(strlit "heap_ptr",ValWord top))|+(strlit "journal_n",ValWord nj) ->
memaddrs en=memaddrs s ->be en=be s ->journal_write_frame s en hp top log ->
G en.
Proof.
intros G M (P & (Warm0 & Fields) & Old) H Al Span PL Before After Bo Arr FloorLo Ge De Be Jf.
set(owns:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop)in *.
assert(IdxLo:w2n log+journal_bytes<=w2n arr+128)by lia.
pose proof(proj1 P)as(h & _ & _ & _ & Ptr & _ & _ & _ & TxEnd & FM & MF & FH & _).
pose proof(heap_fold s hp h H Ptr)as Eq;subst h.
assert(Own:owns log journal_bytes)by(left;left;left;unfold withdrawal_block_regions;right;right;right;left;right;split;reflexivity).
assert(Hen:heap_ptr_at en top).
{ unfold heap_ptr_at;rewrite Ge,!FLOOKUP_UPDATE;destruct(decide _)as[E|_];[discriminate E|];destruct(decide _)as[_|Ne];[reflexivity|exfalso;exact(Ne eq_refl)]. }
assert(Keys:forall k,k<>strlit "heap_ptr" ->k<>strlit "journal_n" ->FLOOKUP(globals en)k=FLOOKUP(globals s)k).
{ intros k A B;rewrite Ge,!FLOOKUP_UPDATE;repeat destruct(decide _);congruence. }
split.
- refine(beacon_journal_transfer s en bs pl rows n bo arr tx log buf cell dir msg fence first floor owns hp top
M P H Hen Al Span Before After IdxLo FloorLo Own _ _ _ _ De Be (fun a Bound=>Jf a(or_introl Bound))).
+ apply Keys;discriminate.
+ apply Keys;discriminate.
+ apply Keys;discriminate.
+ intros [];apply Keys;discriminate.
- pose proof(w2n_lt hp);pose proof(w2n_lt arr).
split.
+ split.
* apply(message_warm_order_frame s en msg ltac:(lia));[|exact Warm0].
intros x A;apply Jf;unfold contained_word in *;lia.
* apply(transaction_field_floor_frame s en tx Fields).
intros q J;pose proof(tx_offsets q J);unfold gas_cell;apply Jf;rewrite frame_slot_offset by lia;lia.
+ intros x E.
refine(eq_trans _ (Old x E)).
apply Jf;[left;exact(driver_input_heap head s bs pl rows n bo arr tx log buf msg fence first packet stop hp (proj1 P) H x E)|].
destruct E as[[<-|[<-|[<-|[<-|[]]]]]|[Lword _]];try rewrite frame_slot_offset by lia;lia.
Qed.
End Qz214c.

Module Qz214d.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz214c Qz1a55 Qz1a6b Qz1a67 Qz1a5b Qzdb Qz3 Qz1 Qz16f4 Qz46 Qzd57 Qz17 Qz2ff Qz7e Qzf11 Qz15f0 Qz11a1 Qz5 Qz67b Qz9fd Qz1612 Qz6b0 Qz162 Qz5c4 Qze55 Qze1d Qz1787 Qz4b.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Theorem beacon_outer_jset {F}(head s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop hp outer key value ret:
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
mapped s ->G s ->heap_ptr_at s hp ->truncate_row s hp outer ->
w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
w2n log+journal_bytes<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+journal_bytes<=floor ->
w2n log+journal_bytes<=w2n(table_address outer) ->w2n key<=w2n log ->
gas_cell s tx 32=Word(table_address outer) ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->
FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) ->
has_word s(strlit "t")(table_address outer) ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->
evaluate(function_body guestFn_jset,s)=(Some(panSem.Return ret),t) ->G t.
Proof.
intros G M P H Row PL Before After Bo Arr FloorLo Far Early Slot J Cap T K V Run.
pose proof(proj1(proj1 P))as(h & _ & _ & _ & Ptr & _ & Lim & _ & TxEnd & FM & MF & FH & _).
pose proof(heap_fold s hp h H Ptr)as Eq;subst h.
pose proof(w2n_lt hp)as Dim.
destruct(typed_jset_writer_frame _ s s t hp log outer key value ret Row M H Lim ltac:(lia) J Cap T K V (reached_root _ _) Run)
as(en & fin & rv & count & At & Ev & Fr & _ & Te & Ke & Ve & Al & Span & _ & Ge & De & Be & Jf).
set(top:=heap_next hp(n2w(table_bytes outer)))in *.
pose proof(journal_state head s en bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop hp top _
M P H Al Span PL Before After Bo Arr FloorLo Ge De Be Jf)as Pen.
assert(Se:gas_cell en tx 32=Word(table_address outer)).
{ unfold gas_cell;rewrite Jf;[exact Slot|left;rewrite frame_slot_offset by lia;lia|rewrite frame_slot_offset by lia;lia]. }
assert(Hen:heap_ptr_at en top).
{ unfold heap_ptr_at;rewrite Ge,!FLOOKUP_UPDATE;destruct(decide _)as[E|_];[discriminate E|];destruct(decide _)as[_|Ne];[reflexivity|exfalso;exact(Ne eq_refl)]. }
assert(R:truncate_row en top outer).
{ apply(truncate_row_raise_bound en hp top outer);[|exact(proj1 Span)].
apply(truncate_row_segments s en hp outer Row De Be).
intros b len a Seg C.
pose proof(row_segments_below s hp outer b len Row Seg).
pose proof(journal_before_linked_row s hp log outer Row Far log journal_bytes b len(conj eq_refl eq_refl)Seg).
apply Jf;unfold contained_word,segment_apart in *;lia. }
assert(Q:resident_tx_key en(table_address outer)key).
{ exists top,outer;split;[exact Hen|split;[reflexivity|split;[exact R|]]].
destruct R as((_ & Width & _ & _ & _ & _ & _ & End & pos & z & ls & free & Lay & _) & _).
assert(Small:table_bytes outer<=60)by(unfold table_key_width in Width;intuition lia).
change journal_bytes with 16777216 in Far.
eapply relative_key_query;[exact Lay|exact End|exact Al|left;lia]. }
apply(beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop fin t Fr).
exact(beacon_resident_tx_set head en fin bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first
(Build_record_table 32 20 24 8)(table_address outer)key value rv (path_mapped _ _ _ _ M At) Pen
ltac:(cbn;auto 10) ltac:(cbn;intuition discriminate) Se Q Te Ke Ve Ev).
Qed.
End Qz214d.

Module Qz214e.
Import Qz1a4b Qz1a4a Qz1a49 Qz436.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import alignment.
Import panProps.
Import Parameters.
Import Qzd6b Qz1a45 Qz1eff Qz214d Qz1a55 Qz1a6b Qzd62 Qzdb Qz3 Qz2f5 Qz1 Qzd68 Qz1716 Qz46 Qzd57 Qz1614 Qz6ae Qz17 Qz15d4 Qz15fb Qzd63 Qz50 Qz684 Qz15f7 Qz15ee Qz5 Qz67b Qz9fd Qz15db Qz162 Qze55 Qze1d.
Open Scope N_scope.

Local Opaque evaluate guest_table guestAst.
Local Abbreviation js:=(function_body guestFn_jset).


Import extra.
Lemma inner_constructor_catalog_keys:forallb(fun key=>forallb(entry_ok key field_constructors)(functions guestAst) && keeps_key key field_constructors(function_body guestFn_htab_new))[strlit "bal_accounts";strlit "bal_idx_stor";strlit "bal_idx_accts"]=true.
Proof. vm_compute;reflexivity. Qed.
Lemma ctor_catalog_keys {F}(s t:state 64 F) name k:List.In k[strlit "bal_accounts";strlit "bal_idx_stor";strlit "bal_idx_accts"] ->mapped s ->
evaluate(named_inner_constructor name,s)=(None,t) ->FLOOKUP(globals t)k=FLOOKUP(globals s)k.
Proof.
intros I M Run.
destruct(returning_local_call s t(Some name)_ _ Run)as(body & ls & sh & ret & u & (vs & Args & Lookup & Tick) & Body & Frame & Loc).
cbn[extra.OPT_MMAP eval]in Args;injection Args as <-.
unfold lookup_code in Lookup;rewrite(proj1 M)in Lookup.
assert(D:FLOOKUP guest_table(strlit "htab_new")=Some([(strlit "key_len",One);(strlit "cap",One)],(function_body guestFn_htab_new,One)))by(vm_compute;reflexivity).
rewrite D in Lookup;destruct(_ && _)%bool in Lookup;[injection Lookup as <- <- <-|discriminate Lookup].
change(FLOOKUP(globals(state_frame t))k=FLOOKUP(globals s)k);rewrite Frame.
pose proof(proj1(forallb_forall _ _)inner_constructor_catalog_keys k I)as Check;apply andb_true_iff in Check as[Closed Checked].
lazymatch type of Body with evaluate(_,?x)=_=>set(en:=x)in Body end.
exact(run_keeps_key _ _ Closed(_,en)(proj1 M)Checked _ _ Body).
Qed.

Theorem beacon_storage_miss {F}(head s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop hp target kb registry key:
let P:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
mapped s ->P s ->transaction_storage_directory s tx hp log kb target registry ->
w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
w2n log+journal_bytes<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+journal_bytes<=floor ->
w2n key<=w2n log ->has_word s(strlit "outer")(table_address target) ->has_word s(strlit "addr")key ->
evaluate(storage_write_miss,s)=(None,t) ->P t.
Proof.
intros P M (Pair & Orders) (_ & (_ & Slot) & Base & Al & H & Fit & J & Cap & (Tr & Far & _) & _) PL Before After Bo Arr FloorLo Early T K Run.
unfold storage_write_miss in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(storage_constructor_stmt,s))as[[res|]mid]eqn:Alloc in Run;[discriminate Run|].
destruct(named_inner_group s mid(strlit "inner")hp (fun _ _=>False) [] M H Base Fit Al ltac:(split;intros;contradiction) ltac:(intros b size Falsity;contradiction) Alloc)
as(Loc & G & Keep0 & h & src & Ptr & A & Span & Name & Addr & Width & _ & Ready & Others & Peers).
destruct(named_jset_run mid t target hp key(strlit "outer")(strlit "addr")(strlit "inner")
(mapped_preserved _ _ _ _ Alloc M)ltac:(unfold has_word;rewrite Loc by discriminate;exact T)
ltac:(unfold has_word;rewrite Loc by discriminate;exact K) Name Run)
as(en & fin & rv & Entry & Exit & Tab & Key & Val & Ev).
assert(Old:forall a,w2n a+8<=w2n hp ->memory en a=memory s a).
{ intros a L;change(memory(state_frame en)a=memory s a);rewrite Entry;exact(Keep0 a L). }
assert(Me:mapped en)by(change(mapped(state_frame en));rewrite Entry;exact(mapped_preserved _ _ _ _ Alloc M)).
assert(He:heap_ptr_at en h)by(change(heap_ptr_at(state_frame en)h);rewrite Entry;exact Ptr).
assert(Gl:globals en=globals mid)by exact(f_equal (@globals 64 F)Entry).
destruct(evaluate_invariants _ _ _ _ Alloc)as(D & _ & B & _).
assert(Dom:memaddrs en=memaddrs s)by exact(eq_trans(f_equal (@memaddrs 64 F)Entry)D).
assert(Byte:be en=be s)by exact(eq_trans(f_equal (@be 64 F)Entry)B).
assert(Re:truncate_row en h target).
{ apply(raise_row_bound en hp h target);[apply(truncate_row_segments s en hp target Tr Dom Byte)|lia].
intros b len x Seg W;apply Old;pose proof(row_segment_bounds s hp target b len Tr Seg);unfold contained_word in W;lia. }
set(owns:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop)in *.
assert(Pen:P en).
{ split.
- refine(beacon_journal_transfer s en bs pl rows n bo arr tx log buf cell dir msg fence first floor owns hp h
M Pair H He A ltac:(lia) Before After ltac:(lia) FloorLo _ _ _ _ _ Dom Byte (fun a Bound _=>Old a Bound)).
+ left;left;left;unfold withdrawal_block_regions;right;right;right;left;right;split;reflexivity.
+ rewrite Gl;apply(ctor_globals s mid (strlit "inner"));[cbn;tauto|exact M|exact Alloc].
+ rewrite Gl;apply(ctor_globals s mid (strlit "inner"));[cbn;tauto|exact M|exact Alloc].
+ rewrite Gl;apply(ctor_catalog_keys s mid (strlit "inner"));[cbn;tauto|exact M|exact Alloc].
+ intros [];rewrite Gl;apply(ctor_catalog_keys s mid (strlit "inner"));[cbn;tauto|exact M|exact Alloc|cbn;tauto|exact M|exact Alloc].
- exact(driver_orders_low head s en bs pl rows n bo arr tx log buf msg fence first packet stop hp H Old (proj1 Pair) Orders). }
pose proof(proj1 Pair)as(u & _ & _ & _ & Pu & _ & _ & _ & TxEnd & FM & MF & FH & _).
pose proof(eq_trans(eq_sym H)Pu)as Eq;injection Eq as <-.
apply(beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop fin t Exit).
refine(beacon_outer_jset head en fin bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop h target key hp rv
Me Pen He Re PL Before After Bo Arr FloorLo Far Early _ _ _ Tab Key Val Ev).
- unfold gas_cell;rewrite Old;[exact Slot|rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia].
- rewrite Gl,G by(cbn;tauto);exact J.
- rewrite Gl,G by(cbn;tauto);exact Cap.
Qed.
End Qz214e.

Module Qz214f.
Import Qz1a4b Qz1a4a Qz1a49 Qz436.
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
Import Qzd6b Qz12 Qz1a5e Qz1a55 Qz13e7 Qzd62 Qzdb Qz3 Qz2a5 Qz1 Qzd68 Qz1713 Qz46 Qz2b8 Qz11fa Qz17 Qz654 Qz19a2 Qz1a61 Qzd6c Qz5 Qz67b Qz1227 Qz9fd Qzf76 Qz1a62 Qz1a40 Qz1599 Qz1175.
Open Scope N_scope.
Local Opaque guest_table evaluate.


Theorem beacon_forward_set {F}(head s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first hp old fresh warm r key value ret:
let builder:=BuilderKeyBuffer buf in
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
mapped s ->G s ->runtime_lookup_layout s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ->
reusable_instance_ready s hp r ->
apart_from(layout_regions(message_table_regions bs pl rows n bo arr tx log builder fence first)((old++fresh)++warm))r ->
w2n msg+176<=w2n(table_address r) ->
has_word s(strlit "t")(table_address r) ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->G t.
Proof.
intros builder G M (Inv & (Warm0 & Fields) & Old) Layen Rs Apart Above T K V Run.
pose proof Layen as(Hen & Al & Lim & BsTx & TxF & FM & MF & FH & _ & _ & _ & _ & _ & _ & _ & Bounds).
destruct(setter_layout_globals s t hp ret M Hen Al Lim Run)as(Names & top & Ht & Alt & Span).
assert(Early:forall a,w2n a+8<=w2n msg+176 ->memory t a=memory s a).
{ intros a A;destruct(N.le_gt_cases 88(w2n a))as[L0|L0].
- apply(reusable_set_earlier_segment s t hp r key value ret (n2w 88)(w2n msg+176-88)a Rs Hen Lim M T K V Run);
unfold contained_word;change(w2n(n2w 88:word 64))with 88;lia.
- assert(Bad:~memaddrs s a)by(rewrite(proj2 M);intros Inside;pose proof(proj1(ordinary_cell a Inside))as FalseRange;change sourceBase with 2701131776 in FalseRange;lia).
exact(guest_unmapped_cell s t _ _ a (proj1 M) Bad (checked_fun_lookup _ _ _ _ setter_decl) Run). }
assert(LK:forall a,lookup_layout_cell bs tx msg((old++fresh)++warm)a ->memory t a=memory s a).
{ intros a La;apply(separated_row_set_word s t hp r key value ret a Rs Hen Lim M T K V Run).
destruct(layout_cell_region s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm a Layen La)as(b & len & Reg & Lb & Ln & Eb & Cc).
exists b,len;exact(conj Lb(conj Ln(conj Eb(conj(proj1(apart_as_segments _ r)Apart b len Reg)Cc)))). }
assert(Keys:forall k,List.In k [strlit "bs";strlit "ts";strlit "bal_accounts";builder_index_name true;builder_index_name false] ->
FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros k I;exact(full_globals_sound k _ (preserves_key_sound k 10)(function_body guestFn_htab_set)
ltac:(destruct I as[<-|[<-|[<-|[<-|[<-|[]]]]]];vm_compute;reflexivity) s t _ (proj1 M) Run). }
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
split.
- refine(beacon_lookup_transfer s t bs pl rows n bo arr tx log buf cell dir msg fence first floor
(add_interval(message_table_regions bs pl rows n bo arr tx log builder fence first)packet stop)hp top old fresh warm
M Inv Layen Ht Alt Span _ _ _ _ D B _ LK).
+ apply Keys;now left.
+ apply Keys;right;now left.
+ apply Keys;cbn;tauto.
+ intros flag;apply Keys;destruct flag;cbn;tauto.
+ intros;apply Early;lia.
- pose proof(w2n_lt hp);split.
+ split.
* apply(message_warm_order_frame s t msg ltac:(lia));[intros a C;apply Early;unfold contained_word in C;lia|exact Warm0].
* apply(transaction_field_floor_frame s t tx Fields).
intros q J;pose proof(tx_offsets q J);unfold gas_cell;apply Early;rewrite frame_slot_offset by lia;lia.
+ intros x E.
pose proof(Bounds pl 64 ltac:(left;left;right;left;auto))as P.
pose proof(Bounds bo 72 ltac:(left;left;right;right;right;left;left;right;left;auto))as Bo.
destruct(driver_input_owned head bs pl rows n log bo arr builder tx x ltac:(lia) ltac:(lia) E)as(b & len & Rg & Within).
rewrite <-(Old x E);apply(separated_row_set_word s t hp r key value ret x Rs Hen Lim M T K V Run).
assert(O:message_table_regions bs pl rows n bo arr tx log builder fence first b len)by(left;left;exact Rg).
destruct(Bounds b len O)as(Lb & Ln & Eb).
exists b,len;exact(conj Lb(conj Ln(conj Eb(conj(proj1(apart_as_segments _ r)Apart b len (or_introl O))Within)))).
Qed.
End Qz214f.

Module Qz2150.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzd6b Qz214f Qz214c Qz1a55 Qz1a6b Qzd62 Qz3 Qz1 Qz1713 Qzd57 Qz11fa Qz17 Qz2ff Qzd63 Qz7e Qz15f0 Qz11a1 Qzdea Qz5 Qz67b Qz9fd Qz1612 Qz162 Qze55 Qze1d Qz1787 Qz4b.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Theorem beacon_inner_jset {F}(head s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop hp old fresh warm inner key value ret:
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
mapped s ->G s ->heap_ptr_at s hp ->truncate_row s hp inner ->
w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
w2n log+journal_bytes<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+journal_bytes<=floor ->
w2n msg+176<=w2n(table_address inner) ->
runtime_lookup_layout s bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first hp old fresh warm ->
apart_from(layout_regions(message_table_regions bs pl rows n bo arr tx log (BuilderKeyBuffer buf) fence first)((old++fresh)++warm))inner ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->
FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) ->
has_word s(strlit "t")(table_address inner) ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->
evaluate(function_body guestFn_jset,s)=(Some(panSem.Return ret),t) ->G t.
Proof.
intros G M P H Row PL Before After Bo Arr FloorLo Above Layout Apart J Cap T K V Run.
pose proof Layout as(_ & _ & Lim & _ & TxEnd & FM & MF & FH & _ & _ & _ & _ & _ & Gr & _).
assert(Far:w2n log+journal_bytes<=w2n(table_address inner))by lia.
pose proof(w2n_lt hp)as Dim.
destruct(typed_jset_writer_frame _ s s t hp log inner key value ret Row M H Lim ltac:(lia) J Cap T K V (reached_root _ _) Run)
as(en & fin & rv & count & At & Ev & Fr & _ & Te & Ke & Ve & Al & Span & _ & Ge & De & Be & Jf).
set(top:=heap_next hp(n2w(table_bytes inner)))in *.
pose proof(journal_state head s en bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop hp top _
M P H Al Span PL Before After Bo Arr FloorLo Ge De Be Jf)as Pen.
assert(Hen:heap_ptr_at en top).
{ unfold heap_ptr_at;rewrite Ge,!FLOOKUP_UPDATE;destruct(decide _)as[E|_];[discriminate E|];destruct(decide _)as[_|Ne];[reflexivity|exfalso;exact(Ne eq_refl)]. }
assert(R:truncate_row en top inner).
{ apply(truncate_row_raise_bound en hp top inner);[|exact(proj1 Span)].
apply(truncate_row_segments s en hp inner Row De Be).
intros b len a Seg C.
pose proof(row_segments_below s hp inner b len Row Seg).
pose proof(journal_before_linked_row s hp log inner Row Far log journal_bytes b len(conj eq_refl eq_refl)Seg).
apply Jf;unfold contained_word,segment_apart in *;lia. }
assert(L:runtime_lookup_layout en bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first top old fresh warm).
{ refine(runtime_lookup_layout_frame s en bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first hp top old fresh warm
Layout Hen Al Span _ _ De Be _).
- rewrite Ge,!FLOOKUP_UPDATE;reflexivity.
- rewrite Ge,!FLOOKUP_UPDATE;reflexivity.
- intros a [C|[C|[C|(r & b & len & I & Seg & C)]]];try (apply Jf;unfold contained_word in C;lia).
destruct(proj1 Gr r I)as((Base & W & Wide & Live) & Sep).
destruct(reusable_table_contents_segments s hp _ _ _ _ Live Base Wide b len Seg)as(_ & _ & End).
assert(Own:message_table_regions bs pl rows n bo arr tx log (BuilderKeyBuffer buf) fence first log journal_bytes)
by(left;left;unfold withdrawal_block_regions;right;right;right;left;right;split;reflexivity).
specialize(Sep log journal_bytes b len Own Seg);apply Jf;unfold contained_word,segment_apart in *;lia. }
apply(beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop fin t Fr).
exact(beacon_forward_set head en fin bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first
top old fresh warm inner key value rv (path_mapped _ _ _ _ M At) Pen L (proj1 R) Apart Above Te Ke Ve Ev).
Qed.
End Qz2150.

Module Qz2151.
Import Qz1a4b Qz1a4a Qz1a49 Qz436.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzd6b Qz1a45 Qz2150 Qz1a5e Qz1a55 Qz1a6b Qzd62 Qz1 Qz1713 Qzd57 Qz11fa Qz17 Qz15f7 Qz15ee Qz5 Qz67b Qz9fd Qz1795 Qz15fc Qz162 Qze55 Qze1d Qz4b.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Theorem beacon_value_publication {F}(head s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop hp old fresh warm target key ret:
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
mapped s ->G s ->heap_ptr_at s hp ->truncate_row s hp target ->
w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
w2n log+journal_bytes<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+journal_bytes<=floor ->
w2n msg+176<=w2n(table_address target) ->
runtime_lookup_layout s bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first hp old fresh warm ->
apart_from(layout_regions(message_table_regions bs pl rows n bo arr tx log (BuilderKeyBuffer buf) fence first)((old++fresh)++warm))target ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->
FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) ->
has_word s(strlit "inner")(table_address target) ->has_word s(strlit "key")key ->
evaluate(value_publication_tail,s)=(Some(panSem.Return ret),t) ->G t.
Proof.
intros G M P H Tr PL Before After Bo Arr FloorLo Above Layout Apart J Cap T K Run.
pose proof Layout as(_ & _ & Fit & _ & TxEnd & FM & MF & FH & _).
destruct(value_write_jset_frame s t hp target key ret M H Fit T K Run)as(en & fin & rv & Site & Ev & Exit & Me & Tab & Key & Val & Gl & Span & Dom & Byte & Old).
set(h:=heap_next hp(n2w 32))in *.
assert(He:heap_ptr_at en h)by(unfold heap_ptr_at;rewrite Gl,FLOOKUP_UPDATE;reflexivity).
assert(Je:FLOOKUP(globals en)(strlit "journal")=Some(ValWord log))by(rewrite Gl,FLOOKUP_UPDATE;exact J).
assert(C:FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)))by(rewrite Gl,FLOOKUP_UPDATE;exact Cap).
assert(Re:truncate_row en h target).
{ apply(raise_row_bound en hp h target);[apply(truncate_row_segments s en hp target Tr Dom Byte)|lia].
intros b len x Seg W;apply Old;pose proof(row_segment_bounds s hp target b len Tr Seg);unfold contained_word in W;lia. }
assert(A:aligned 3 h)by(unfold h,heap_next;apply aligned_align).
assert(Keep:forall a,lookup_layout_cell bs tx msg ((old++fresh)++warm) a ->memory en a=memory s a).
{ intros a Cell;apply Old;pose proof(lookup_layout_below s bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first hp old fresh warm Layout a Cell);lia. }
assert(Le:runtime_lookup_layout en bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first h old fresh warm).
{ refine(runtime_lookup_layout_frame s en bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first hp h old fresh warm
Layout He A ltac:(lia) _ _ Dom Byte Keep);rewrite Gl,FLOOKUP_UPDATE;reflexivity. }
assert(Pe:G en).
{ split.
- refine(beacon_lookup_transfer s en bs pl rows n bo arr tx log buf cell dir msg fence first floor _
hp h old fresh warm M (proj1 P) Layout He A ltac:(lia) _ _ _ _ Dom Byte _ Keep).
+ rewrite Gl,FLOOKUP_UPDATE;reflexivity.
+ rewrite Gl,FLOOKUP_UPDATE;reflexivity.
+ rewrite Gl,FLOOKUP_UPDATE;reflexivity.
+ intros [];rewrite Gl,FLOOKUP_UPDATE;reflexivity.
+ intros;apply Old;lia.
- exact(driver_orders_low head s en bs pl rows n bo arr tx log buf msg fence first packet stop hp H
(fun a Bound=>Old a ltac:(lia)) (proj1(proj1 P)) (proj2 P)). }
apply(beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop fin t Exit).
exact(beacon_inner_jset head en fin bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop
h old fresh warm target key hp rv Me Pe He Re PL Before After Bo Arr FloorLo Above Le Apart Je C Tab Key Val Ev).
Qed.
End Qz2151.

Module Qz2152.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import alignment.
Import extra.
Import Qzd6b Qz2a0 Qz2117 Qz2116 Qz1a55 Qz1a6b Qz2127 Qz2126 Qz2122 Qz214e Qz2151 Qzd59 Qzd62 Qz2f5 Qz1 Qz1715 Qz1718 Qz1721 Qz1a85 Qz99a Qzd57 Qz11fa Qz17 Qz60 Qzefa Qzdea Qzd6c Qzf0b Qz5 Qz9fd Qz1605 Qz15db Qz162 Qze1d.
Open Scope N_scope.

Local Opaque evaluate guest_table guestAst.




Import panProps.
Import Parameters.
Local Lemma decided_refl (a:word 64):bool_decide(a=a)=true. Proof. apply bool_decide_spec;reflexivity. Qed.

Theorem beacon_selected_state {F}(head s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop prior kb address lo items hp outer registry count target ret:
let builder:=BuilderKeyBuffer buf in
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
mapped s ->G s ->floored_rows s bs pl rows n bo arr tx prior log kb address builder msg fence first lo items ->
selected_storage s tx prior log kb address lo items hp outer registry count ->
w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
w2n log+journal_bytes<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+journal_bytes<=floor ->
w2n msg+176<=lo ->w2n target<=w2n log ->
has_word s(strlit "addr")target ->has_word s(strlit "key")kb ->has_word s(strlit "outer")address ->
evaluate(storage_selection_and_write,s)=(Some(panSem.Return ret),t) ->G t.
Proof.
intros builder G M Gs (prev & (rn & _ & _ & _ & _ & (top & old & fresh & warm & Lay) & Owners & Ext & _) & _)
(Count & _ & Id & Live & Targets & Ptr & Keys & Inner & PF & Cover & Choice) PL BLog After Bo Arr FloorLo Above Low Addr K Table Run.
subst address.
pose proof Live as(_ & Slot & Base & Al & H & Fit & J & Cap & (Ro & _ & Each & _) & _).
pose proof Lay as(P & _).
unfold heap_ptr_at in H,P;rewrite H in P;injection P as <-.
destruct(Ext hp old fresh warm Lay)as(Gr & Ne).
set(owns:=message_table_regions bs pl rows n bo arr tx log builder fence first).
set(active:=(old++fresh)++warm)in *.
assert(Log:owns log journal_bytes)by(left;left;right;right;right;left;right;split;reflexivity).
pose proof Lay as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bounds).
destruct Choice as[Miss|(r & I & W & Pair)].
- destruct(outer_in_items s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm outer Lay(proj2 Slot)Ro)as(InO & Apart).
pose proof(storage_early_query s tx hp log kb outer registry target Live Low)as Q.
set(rest:=remove_address outer active).
assert(Group:reusable_instance_group s hp owns(outer::(items++rest))).
{ apply(group_sub s hp owns(items++active));[|exact Gr].
intros q [<-|I0];apply List.in_or_app;[right;exact InO|].
apply List.in_app_or in I0 as[I0|I0];[left;exact I0|right;exact(proj1(proj1(remove_spec _ _ _)I0))]. }
assert(Diff:forall q,List.In q(items++rest) ->table_address outer<>table_address q).
{ intros q I0;apply List.in_app_or in I0 as[I0|I0];[exact(not_eq_sym(Ne q outer I0 InO))|exact(not_eq_sym(proj2(proj1(remove_spec _ _ _)I0)))]. }
destruct(returning_sequence storage_selection _ s t ret eq_refl Run)as(u & Sel & Tail).
unfold storage_selection in Sel;rewrite evaluate_eqn in Sel;cbn[evaluate_body]in Sel;rewrite Miss in Sel;change(evaluate(storage_write_miss,s)=(None,u))in Sel.
destruct(outer_group s u hp log outer target owns (items++rest) M H Base Al Fit J Cap Ro Q Table Addr Group Diff Bounds Log Sel)
as(h & row & src & PtrU & A & Grow & Id & Width & New & Size & Ready & Empty & Name & Loc & Gu & Nu & Keep & Rest).
assert(Stable:forall k,fixed_journal_global k ->keeps_key k after_init_name storage_write_miss=true ->FLOOKUP(globals u)k=FLOOKUP(globals s)k).
{ intros k (_ & Closed) Checked;exact(run_keeps_key _ _ Closed (_,s)(proj1 M) Checked _ _ Sel). }
destruct journal_globals_fixed as(Jf & Cf).
pose proof(beacon_storage_miss head s u bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop hp outer kb registry target
M Gs Live PL BLog After Bo Arr FloorLo Low Table Addr Sel)as GuState.
assert(Ex:inner_extended u bs pl rows n bo arr tx log builder msg fence first (src::items)).
{ refine(extended_after_write s u bs pl rows n bo arr tx log builder msg fence first hp old fresh warm h (src::items)(row::rest)
Lay BLog After PtrU Keep _ _ _).
+ apply(group_sub u h owns(src::row::(items++rest)));[|exact Gu].
intros q [<-|Iq];[left;reflexivity|right];apply List.in_app_or in Iq as[Iq|[<-|Iq]];[right;apply List.in_or_app;left;exact Iq|left;reflexivity|right;apply List.in_or_app;right;exact Iq].
+ intros q Iq;destruct(bool_decide(table_address q=table_address outer))eqn:E.
* apply bool_decide_spec in E;exists row;split;[left;reflexivity|congruence].
* exists q;split;[right;apply remove_spec;split;[exact Iq|intro Eq;rewrite Eq,decided_refl in E;discriminate]|reflexivity].
+ intros q m [<-|Iq] Im;[|exact(Ne q m Iq Im)].
destruct(proj1(proj1 Gr m(List.in_or_app _ _ _ (or_intror Im))))as(B & _ & Wide & Rep).
pose proof(reusable_table_contents_segments s hp _ _ _ _ Rep B Wide(table_address m)88(or_introl(conj eq_refl eq_refl))).
rewrite New;intro E;rewrite E in *;lia.
}
destruct(runtime_tables_with_packet u bs pl rows n bo arr tx log builder msg fence first packet stop (proj1(proj1 GuState)))as(h' & os & fs & ws & Lu).
pose proof(proj1 Lu)as Hu;pose proof(eq_trans(eq_sym PtrU)Hu)as Eq;injection Eq as <-.
pose proof(proj2(inner_extended_sep u bs pl rows n bo arr tx log builder msg fence first _ src Ex (or_introl eq_refl) h os fs ws Lu))as Sep.
pose proof Lay as(_ & _ & _ & _ & _ & _ & End & Bound & _).
exact(beacon_value_publication head u t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop h os fs ws src kb ret
(mapped_preserved _ _ _ _ Sel M) GuState PtrU Ready PL BLog After Bo Arr FloorLo ltac:(rewrite New;lia) Lu Sep
ltac:(rewrite(Stable _ Jf eq_refl);exact J)ltac:(rewrite(Stable _ Cf eq_refl);exact Cap)
Name ltac:(unfold has_word;rewrite Loc by discriminate;exact K) Tail).
- destruct(Each r I)as(Tr & Earlier & _).
destruct(Cover (table_address r)(ex_intro _ r(conj I(conj eq_refl W))))as(q & Iq & Eq).
assert(Iq':List.In q(items++active))by(apply List.in_or_app;left;exact Iq).
pose proof(reusable_address_unique s hp hp q r(proj1(proj1 Gr q Iq'))(proj1 Tr)Eq)as ->.
destruct(returning_sequence storage_selection _ s t ret eq_refl Run)as(u & Sel & Tail).
unfold storage_selection in Sel;rewrite evaluate_eqn in Sel;cbn[storage_selection_guard evaluate_body eval]in Sel;rewrite Pair in Sel.
change(evaluate(Assign Local(strlit "inner")(RField 1(Var Local(strlit "m"))),s)=(None,u))in Sel.
destruct(assignment_state _ _ _ _ Sel)as(value & E & ->);cbn[eval]in E;rewrite Pair in E.
change(Some(ValWord(table_address r))=Some value)in E;injection E as <-.
set(u:=set_var(strlit "inner")(ValWord(table_address r))s)in *.
assert(T:has_word u(strlit "inner")(table_address r))by(unfold u,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Ku:has_word u(strlit "key")kb)by(unfold u,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact K).
pose proof(proj2(inner_extended_sep s bs pl rows n bo arr tx log builder msg fence first items r Ext Iq hp old fresh warm Lay))as Sep.
pose proof(PF (table_address r)(ex_intro _ r(conj I(conj eq_refl W))))as Bound.
pose proof(runtime_lookup_layout_frame s u bs pl rows n bo arr tx log builder msg fence first hp hp old fresh warm Lay H Al
(conj(N.le_refl _)Fit) eq_refl eq_refl eq_refl eq_refl (fun _ _=>eq_refl))as Lu.
exact(beacon_value_publication head u t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop hp old fresh warm r kb ret
M (beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop s u eq_refl Gs)
H (truncate_row_frame s u hp r eq_refl Tr) PL BLog After Bo Arr FloorLo ltac:(lia) Lu Sep J Cap T Ku Tail).
Qed.
End Qz2152.

Module Qz2153.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import alignment.
Import Qz211d Qzdb Qz3 Qz1 Qz171c Qz46 Qzd57 Qz1617 Qz1601 Qz1602 Qz260 Qz17 Qz2ff Qz7e Qz50 Qz1618 Qz17ac Qz1609 Qz15f7 Qz5 Qz67b Qz9fd Qz657 Qz1612 Qz162 Qze1d Qz1797 Qz1787 Qz4b.
Open Scope N_scope.

Local Opaque evaluate guest_table guestAst.
Local Abbreviation js:=(function_body guestFn_jset).

Definition owner_separated {F}(s:state 64 F)hp tx target:=
forall off peer,List.In off[16;48;64] ->gas_cell s tx off=Word(table_address peer) ->
truncate_row s hp peer ->apart_from(instance_segments peer)target.

Theorem jset_owners {F}(s t:state 64 F)hp tx log n target key val ret:
mapped s ->heap_ptr_at s hp ->aligned 3 hp ->w2n hp<=w2n heap_limit ->
88<=w2n log ->w2n log+journal_bytes<=w2n tx ->w2n tx+72<=w2n(table_address target) ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->
FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) ->
FLOOKUP(globals s)journal_key=Some(ValWord n) ->
truncate_row s hp target ->storage_query_at s hp target key ->
has_word s(strlit "t")(table_address target) ->has_word s(strlit "key")key ->has_word s(strlit "value")val ->
owner_hist s tx log ->owner_separated s hp tx target ->
evaluate(js,s)=(Some(panSem.Return ret),t) ->owner_hist t tx log /\
(forall off,off+8<=72 ->gas_cell t tx off=gas_cell s tx off).
Proof.
intros M H Al Fit Low After Before J Cap Count Tr Q T K V Owners Sep Run.
pose proof(row_segment_bounds s hp target _ _ Tr(or_introl(conj eq_refl eq_refl)))as(_ & _ & End).
assert(Bound:w2n log+journal_bytes<=dimword 64)by(pose proof(w2n_lt hp);lia).
pose proof(journal_before_linked_row s hp log target Tr ltac:(lia))as Away.
pose proof(row_ordered_jset s log hp target M H Fit J Cap Tr T ltac:(lia))as U.
destruct(returning_jset_count s t hp log n _ ret M H Fit Bound J Cap Count T Run)as(Nt & Room).
destruct(typed_jset_writer_frame js s s t hp log target key val ret Tr M H Fit Bound J Cap T K V (reached_root _ _) Run)
as(en & fin & rv & j & At & SetRun & Exit & _ & _ & _ & _ & _ & Span & _ & Names & _).
set(next:=heap_next hp(n2w(table_bytes target)))in *.
assert(P:heap_ptr_at en next)by(unfold heap_ptr_at;rewrite Names,!FLOOKUP_UPDATE;reflexivity).
destruct(setter_keeps_frontier (w2n next)en fin _ (path_mapped _ _ _ _ M At)
ltac:(exists next;split;[exact P|lia])SetRun Logic.I)as(top & Pt & More & Limit).
assert(Ht:heap_ptr_at t top)by(change(heap_ptr_at(state_frame t)top);rewrite Exit;exact Pt).
destruct(journal_linked_table_frame s t hp log target key val ret Tr H Fit Bound J Cap Away Q M T K V Run)
as(_top & _row & _ & _ & _ & _ & _ & _ & _ & Keep).
assert(Tx:apart_from(fun b len=>b=tx /\ len=72)target).
{ pose proof Tr as((_ & _ & _ & _ & _ & _ & _ & _ & pos & z & ls & free & Lay & _) & _).
destruct Lay as((Head & NodeEnd & OrdEnd) & Key & KeyEnd & _).
intros b len c k [-> ->] Seg;destruct Seg as[(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]];left;lia. }
destruct(journal_linked_table_peers s t hp log target key val ret Tr H Fit Bound J Cap Away Q M T K V Run)
as(stop & row & Ps & _ & _ & _ & _ & _ & Peers).
unfold heap_ptr_at in Ps;rewrite Ht in Ps;injection Ps as <-.
assert(TxKeep:forall off,off+8<=72 ->gas_cell t tx off=gas_cell s tx off).
{ intros off Size;unfold gas_cell;rewrite(Keep tx 72);[reflexivity|lia|lia|lia|right;exact After|exact Tx|].
unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia. }
split;[|exact TxKeep].
intros endhp last Hp C off I.
unfold heap_ptr_at in Hp;rewrite Ht in Hp;injection Hp as <-.
rewrite Nt in C;injection C as <-.
destruct(Owners hp n H Count off I)as(peer & Slot & Ready & Gap & Hist).
exists peer;split.
- rewrite TxKeep;[exact Slot|cbn in I;intuition lia].
- split;[exact(proj1(Peers peer Ready Gap(Sep off peer I Slot Ready)))|split;[exact Gap|]].
pose proof(jset_returns_peer_keys js s s t hp log n ret target peer Tr M H Fit ltac:(lia)
J Cap Count T Ready Al Hist Low U M (reached_root _ _) Run)as Keys.
assert(Inc:w2n(n+n2w 1)%w=w2n n+1).
{ apply frame_slot_offset;change(dimword 64)with 18446744073709551616;unfold journal_capacity in Room;lia. }
rewrite Inc;apply(retained_keys_transport t t log(w2n n+1)(w2n n+1)next top peer peer(N.le_refl _)eq_refl);
[reflexivity|intros k Reg;exact(journal_key_region_grow next peer k top Reg More)|exact Keys].
Qed.
End Qz2153.

Module Qz2154.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import alignment.
Import Qz2153 Qzdb Qz3 Qz1 Qz161 Qz172a Qz171c Qz46 Qzd57 Qzdd7 Qz260 Qz17 Qz50 Qzefa Qz1618 Qz1609 Qz15f7 Qz15ee Qz5 Qz67b Qz9fd Qz162 Qze55 Qze1d Qz4b.
Open Scope N_scope.

Local Opaque evaluate guest_table guestAst.
Local Abbreviation js:=(function_body guestFn_jset).

Theorem owner_jset_prefix {F}(s en fin t:state 64 F)hp top tx log n target key val ret:
heap_ptr_at s hp ->88<=w2n log ->w2n log+journal_bytes<=w2n tx ->w2n tx+72<=w2n(table_address target) ->
FLOOKUP(globals s)journal_key=Some(ValWord n) ->w2n n<=journal_capacity ->
truncate_row s hp target ->storage_query_at s hp target key ->
owner_hist s tx log ->owner_separated s hp tx target ->
mapped en ->heap_ptr_at en top ->aligned 3 top ->w2n hp<=w2n top<=w2n heap_limit ->
FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->
FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) ->
FLOOKUP(globals en)journal_key=Some(ValWord n) ->
memaddrs en=memaddrs s ->be en=be s ->(forall a,w2n a+8<=w2n hp ->memory en a=memory s a) ->
has_word en(strlit "t")(table_address target) ->has_word en(strlit "key")key ->has_word en(strlit "value")val ->
evaluate(js,en)=(Some(panSem.Return ret),fin) ->state_frame t=state_frame fin ->owner_hist t tx log /\
(forall off,off+8<=72 ->gas_cell t tx off=gas_cell s tx off).
Proof.
intros H Low After Before Count Room Tr Q Owners Sep M P A Grow J Cap N D B Old T K V Run Exit.
assert(Row:forall r,truncate_row s hp r ->truncate_row en top r).
{ intros r R;apply(raise_row_bound en hp top r);[apply(truncate_row_segments s en hp r R D B)|lia].
intros b len x Seg W;apply Old;pose proof(row_segment_bounds s hp r b len R Seg);unfold contained_word in W;lia. }
pose proof(row_segment_bounds s hp target _ _ Tr(or_introl(conj eq_refl eq_refl)))as(_ & _ & End).
assert(Tx:forall o,o+8<=72 ->gas_cell en tx o=gas_cell s tx o).
{ intros o Bound;unfold gas_cell;apply Old;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia. }
assert(O:owner_hist en tx log).
{ apply(owner_hist_keep_c s en tx log hp n top n H Count (N.le_refl _) Owners P (proj1 Grow) N D B).
- intros off r I Slot R b len x Seg W;apply Old;pose proof(row_segment_bounds s hp r b len R Seg);unfold contained_word in W;lia.
- exact Tx.
- intros i o Lt Off;unfold gas_cell;apply Old.
destruct(journal_slot_range log i ltac:(lia)ltac:(pose proof(w2n_lt hp);lia))as(Lb & Rb).
destruct Off;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia. }
assert(S:owner_separated en top tx target).
{ intros off peer I Slot R.
destruct(Owners hp n H Count off I)as(q & OldSlot & Ready & _).
rewrite Tx,OldSlot in Slot by(cbn in I;intuition lia);injection Slot as Eq.
rewrite <-(reusable_address_unique en top top q peer (proj1(Row q Ready))(proj1 R)Eq).
exact(Sep off q I OldSlot Ready). }
assert(Qe:storage_query_at en top target key).
{ destruct Q as[Z|(Alloc & Fit & Apart)].
- left;unfold root_known_empty,gas_cell;rewrite Old;[exact Z|rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia].
- right;split;[intros b Ib;destruct(Alloc b Ib);split;[lia|assumption]|split;[lia|exact Apart]]. }
destruct(jset_owners en fin top tx log n target key val ret M P A(proj2 Grow)Low After Before J Cap N(Row target Tr)Qe T K V O S Run)as(Done & Keep).
split.
2:{ intros o Size;change(gas_cell(state_frame t)tx o=gas_cell s tx o);rewrite Exit;exact(eq_trans(Keep o Size)(Tx o Size)). }
intros endhp last Hp C off I.
assert(Pf:heap_ptr_at fin endhp)by(change(heap_ptr_at(state_frame fin)endhp);rewrite <-Exit;exact Hp).
assert(Cf:FLOOKUP(globals fin)journal_key=Some(ValWord last))by(rewrite <-(f_equal (@globals 64 F)Exit:globals t=globals fin);exact C).
destruct(Done endhp last Pf Cf off I)as(r & Slot & R & Gap & Hist).
exists r;split;[change(gas_cell(state_frame t)tx off=Word(table_address r));rewrite Exit;exact Slot|].
split;[exact(truncate_row_frame fin t endhp r Exit R)|].
split;[exact Gap|change(retained_journal_keys(state_frame t)log(w2n last)endhp r);rewrite Exit;exact Hist].
Qed.
End Qz2154.

Module Qz2155.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import alignment.
Import extra.
Import panProps.
Import Qz2a0 Qz2153 Qz2123 Qz2154 Qzd59 Qz3 Qz2f5 Qz1 Qz171c Qz99a Qzd57 Qz1614 Qz260 Qz17 Qzefa Qz17ac Qz1609 Qz15f7 Qzd6c Qz5 Qz9fd Qz1612 Qz1605 Qz1785 Qz1790 Qz15db Qz1795 Qz15fc Qz162 Qze1d Qz4b.
Open Scope N_scope.

Local Opaque evaluate guest_table guestAst.
Local Abbreviation js:=(function_body guestFn_jset).




Lemma value_owners {F}(s t:state 64 F)hp tx log n target key ret:
mapped s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->
88<=w2n log ->w2n log+journal_bytes<=w2n tx ->w2n tx+72<=w2n(table_address target) ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->
FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) ->
FLOOKUP(globals s)journal_key=Some(ValWord n) ->
truncate_row s hp target ->storage_query_at s hp target key ->
has_word s(strlit "inner")(table_address target) ->has_word s(strlit "key")key ->
owner_hist s tx log ->owner_separated s hp tx target ->
evaluate(value_publication_tail,s)=(Some(panSem.Return ret),t) ->owner_hist t tx log.
Proof.
intros M H Fit Low After Before J Cap Count Tr Q T K Owners Sep Run.
destruct(value_write_jset_frame s t hp target key ret M H Fit T K Run)as(en & fin & rv & Site & Ev & Exit & Me & Tab & Key & Val & Gl & Span & Dom & Byte & Old).
set(h:=heap_next hp(n2w 32))in *.
assert(He:heap_ptr_at en h)by(unfold heap_ptr_at;rewrite Gl,FLOOKUP_UPDATE;reflexivity).
assert(Je:FLOOKUP(globals en)(strlit "journal")=Some(ValWord log))by(rewrite Gl,FLOOKUP_UPDATE;exact J).
assert(C:FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)))by(rewrite Gl,FLOOKUP_UPDATE;exact Cap).
assert(N:FLOOKUP(globals en)journal_key=Some(ValWord n))by(unfold journal_key;rewrite Gl,FLOOKUP_UPDATE;exact Count).
assert(A:aligned 3 h)by(unfold h,heap_next;apply aligned_align).
destruct(returning_jset_count en fin h log n _ rv Me He(proj2 Span)ltac:(pose proof(w2n_lt tx);lia)Je C N Tab Ev)as(_ & Room).
exact(proj1(owner_jset_prefix s en fin t hp h tx log n target key hp rv H Low After Before Count ltac:(lia)
Tr Q Owners Sep Me He A ltac:(lia) Je C N Dom Byte ltac:(intros a W;apply Old;lia) Tab Key Val Ev Exit)).
Qed.

Theorem miss_owners {F}(s t:state 64 F)tx hp log buf r prior addr key n ret:
mapped s ->transaction_storage_directory s tx hp log buf r prior ->
88<=w2n log ->w2n log+journal_bytes<=w2n tx ->w2n tx+72<=w2n(table_address r) ->
FLOOKUP(globals s)journal_key=Some(ValWord n) ->
owner_hist s tx log ->owner_separated s hp tx r ->
has_word s(strlit "outer")(table_address r) ->has_word s(strlit "addr")addr ->
storage_query_at s hp r addr ->has_word s(strlit "key")key ->
eval s storage_selection_guard=Some(ValWord(n2w 1)) ->
evaluate(storage_selection_and_write,s)=(Some(panSem.Return ret),t) ->
owner_hist t tx log.
Proof.
intros M Dir Low After Before Count Owners Sep T K Query KV Guard Run.
destruct(returning_sequence storage_selection _ s t ret eq_refl Run)as(u & Sel & Tail).
unfold storage_selection in Sel;rewrite evaluate_eqn in Sel;cbn[evaluate_body]in Sel;rewrite Guard in Sel;change(evaluate(storage_write_miss,s)=(None,u))in Sel.
destruct(outer_ordered s u tx hp log buf r prior addr M Dir T K Sel)as(Updates & Loc).
destruct(storage_miss_journal_publication s u tx hp log buf r prior n addr M Dir Count Low T K Updates Sel)
as(en & fin & h & rv & Me & _ & Ev & Exit & He & Ae & Span & Je & Ce & CountE & Room & Tab & Key & Val & _ & Dom & Byte & Old).
destruct Dir as(_ & _ & Base & Al & H & Fit & J & Cap & (R & L & _) & O).
destruct(owner_jset_prefix s en fin u hp h tx log n r addr hp rv H Low After Before Count ltac:(lia)
R Query Owners Sep Me He Ae ltac:(lia) Je Ce CountE Dom Byte Old Tab Key Val Ev Exit)as(Ou & Tx).
destruct(returning_jset_count en fin h log n _ rv Me He(proj2 Span)ltac:(pose proof(w2n_lt tx);lia)Je Ce CountE Tab Ev)as(Cf & _).
assert(Cu:FLOOKUP(globals u)journal_key=Some(ValWord(n+n2w 1)%w)).
{ rewrite(f_equal (@globals 64 F)Exit:globals u=globals fin);exact Cf. }
pose proof(row_segment_bounds s hp r _ _ R(or_introl(conj eq_refl eq_refl)))as(_ & _ & Header).
set(P:=fun (b:word 64)(n:N)=>b=log /\n=journal_bytes).
assert(G:reusable_instance_group s hp P[r]).
{ split;[intros q [<-|[]];exact(conj(proj1 R)(journal_before_linked_row s hp log r R L))|intros q p [<-|[]][<-|[]];congruence]. }
destruct(register_storage_miss_peers s u hp log r prior addr P [] Base Al G ltac:(intros c len [-> ->];lia)
R H Fit ltac:(pose proof(w2n_lt hp);lia) J Cap (conj eq_refl eq_refl) Query M T K O Sel)
as(top & row & src & Created & _ & Ptr & _ & Grow & _ & _ & _ & _ & _ & Ready & Empty & _ & _ & _ & Name & _ & Peers).
assert(Stable:forall k,fixed_journal_global k ->keeps_key k after_init_name storage_write_miss=true ->FLOOKUP(globals u)k=FLOOKUP(globals s)k).
{ intros k (_ & Table) Checked;exact(run_keeps_key _ _ Table (_,s)(proj1 M) Checked _ _ Sel). }
destruct journal_globals_fixed as(Jf & Cf0).
assert(Su:owner_separated u top tx src).
{ intros off peer I Slot Tr.
destruct(Owners hp n H Count off I)as(q & OldSlot & ReadyQ & Gap & _).
rewrite Tx,OldSlot in Slot by(cbn in I;intuition lia);injection Slot as Eq.
destruct(Peers q ReadyQ Gap(Sep off q I OldSlot ReadyQ))as(Qu & _ & Apart).
rewrite <-(reusable_address_unique u top top q peer (proj1 Qu)(proj1 Tr)Eq);exact Apart. }
exact(value_owners u t top tx log (n+n2w 1)%w src key ret (mapped_preserved _ _ _ _ Sel M) Ptr (proj2 Grow)
Low After ltac:(rewrite Created;lia) ltac:(rewrite(Stable _ Jf eq_refl);exact J)ltac:(rewrite(Stable _ Cf0 eq_refl);exact Cap)
Cu Ready (or_introl Empty) Name ltac:(unfold has_word;rewrite Loc by discriminate;exact KV) Ou Su Tail).
Qed.
End Qz2155.

Module Qz2156.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import alignment.
Import extra.
Import Qz2a0 Qz2153 Qz2126 Qz2122 Qz2155 Qz1 Qz1721 Qz171c Qz171d Qz1a85 Qzd57 Qz1611 Qz17 Qz60 Qz50 Qzefa Qz1618 Qz1609 Qz5 Qz9fd Qz1605 Qz162 Qze1d.
Open Scope N_scope.

Local Opaque evaluate guest_table guestAst.



Theorem selected_owners {F}(s t:state 64 F)bs pl rows n bo arr tx floor log kb address builder msg fence first lo items hp outer registry count target ret:
mapped s ->floored_rows s bs pl rows n bo arr tx floor log kb address builder msg fence first lo items ->
selected_storage s tx floor log kb address lo items hp outer registry count ->
88<=w2n log ->w2n log+journal_bytes<=w2n tx ->w2n tx+72<=w2n address ->
has_word s(strlit "addr")target ->has_word s(strlit "key")kb ->has_word s(strlit "outer")address ->
(eval s storage_selection_guard=Some(ValWord(n2w 1)) ->w2n target<=w2n log \/storage_query_at s hp outer target) ->
evaluate(storage_selection_and_write,s)=(Some(panSem.Return ret),t) ->
owner_hist t tx log.
Proof.
intros M (prior & (rn & _ & _ & _ & _ & (top & old & fresh & warm & Lay) & Owners & Ext & _) & _)
(Count & _ & Id & Live & _ & _ & _ & Inner & _ & Cover & Choice) Low After Before Addr K Table Query Run.
subst address.
pose proof Live as(_ & Slot & _ & Al & H & Fit & J & Cap & (Ro & _ & Each & _) & _).
pose proof Lay as(P & _).
unfold heap_ptr_at in H,P;rewrite H in P;injection P as <-.
destruct(Ext hp old fresh warm Lay)as(Gr & Ne).
destruct Choice as[Miss|(r & I & W & Pair)].
- destruct(outer_in_items s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm outer Lay(proj2 Slot)Ro)as(InO & Apart).
assert(Sep:owner_separated s hp tx outer).
{ intros off peer Io Cell R.
pose proof(owner_in_items s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm off peer Lay Io Cell R)as Ip.
apply(proj2 Gr outer peer);[apply List.in_or_app;right;exact InO|apply List.in_or_app;right;exact Ip|].
exact(fun E=>Apart off peer Io Cell(eq_sym E)). }
assert(Q:storage_query_at s hp outer target).
{ destruct(Query Miss)as[Early|Q];[exact(storage_early_query s tx hp log kb outer registry target Live Early)|exact Q]. }
exact(miss_owners s t tx hp log kb outer registry target kb count ret M Live Low After Before Count Owners Sep Table Addr Q K Miss Run).
- destruct(Each r I)as(Tr & Earlier & _).
destruct(Cover (table_address r)(ex_intro _ r(conj I(conj eq_refl W))))as(q & Iq & Eq).
assert(Iq':List.In q(items++(old++fresh)++warm))by(apply List.in_or_app;left;exact Iq).
pose proof(reusable_address_unique s hp hp q r(proj1(proj1 Gr q Iq'))(proj1 Tr)Eq)as ->.
assert(Sep:owner_separated s hp tx r).
{ intros off peer Io Cell R.
pose proof(owner_in_items s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm off peer Lay Io Cell R)as Ip.
exact(proj2 Gr r peer Iq' (List.in_or_app _ _ _ (or_intror Ip)) (Ne r peer Iq Ip)). }
destruct(returning_sequence storage_selection _ s t ret eq_refl Run)as(u & Sel & Tail).
unfold storage_selection in Sel;rewrite evaluate_eqn in Sel;cbn[storage_selection_guard evaluate_body eval]in Sel;rewrite Pair in Sel.
change(evaluate(Assign Local(strlit "inner")(RField 1(Var Local(strlit "m"))),s)=(None,u))in Sel.
destruct(assignment_state _ _ _ _ Sel)as(value & E & ->);cbn[eval]in E;rewrite Pair in E.
change(Some(ValWord(table_address r))=Some value)in E;injection E as <-.
set(u:=set_var(strlit "inner")(ValWord(table_address r))s)in *.
assert(T:has_word u(strlit "inner")(table_address r))by(unfold u,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Ku:has_word u(strlit "key")kb)by(unfold u,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact K).
assert(Ou:owner_hist u tx log).
{ intros p j Hp C off Io;destruct(Owners p j Hp C off Io)as(peer & Cell & R & Gap & Hist).
exists peer;split;[exact Cell|split;[exact(truncate_row_frame s u p peer eq_refl R)|split;[exact Gap|]]].
change(retained_journal_keys(state_frame u)log(w2n j)p peer);exact Hist. }
assert(Su:owner_separated u hp tx r).
{ intros off peer Io Cell R;exact(Sep off peer Io Cell(truncate_row_frame u s hp peer eq_refl R)). }
exact(value_owners u t hp tx log count r kb ret M H Fit Low After (proj1(Inner r I)) J Cap Count
(truncate_row_frame s u hp r eq_refl Tr)
(storage_query_at_frame s u hp r kb eq_refl(earlier_storage_key_query s hp kb r Al Tr Earlier))
T Ku Ou Su Tail).
Qed.
End Qz2156.

Module Qz2157.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import panLang.
Import Qzd6b Qz1eef Qz1cba Qz1cc4 Qz1f40 Qz1f1f Qzdb Qz1715 Qz11fa Qzd6c Qz5 Qz67b Qz162.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import extra.
Import ListNotations.

Import alignment.


Lemma cache_slot_below_block {F}(s:state 64 F) ws bs item:
live_cache s ws item ->cache_placed s ws bs ->88<=w2n ws /\w2n ws+40<=w2n bs.
Proof.
intros(_ & _ & _ & _ & Low & _ & (_ & Slot) & _ & Gap & _)
(_ & _ & _ & tab & _ & _ & _ & _ & Eq & Bound & _).
unfold gas_cell in Slot;rewrite Eq in Slot;injection Slot as ->.
change sourceBase with 2701131776 in Low;lia.
Qed.

Lemma write_cache_group {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp old fresh warm items ws item kb:
let owns:=cache_ownership ws item bs pl rows n bo arr tx log builder fence first in
cache_prefix s ws item kb bs pl rows n bo arr tx log builder msg fence first ->
cache_placed s ws bs ->storage_cache_gap bs pl bo tx log msg fence items item ->
inner_extended s bs pl rows n bo arr tx log builder msg fence first items ->
runtime_lookup_layout s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ->
reusable_instance_group s hp owns(items++(old++fresh)++warm) /\
(forall b len,owns b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n hp).
Proof.
intros owns C Placed Gap Ext Lay.
destruct(Ext hp old fresh warm Lay)as((Items & Pair) & _).
pose proof(cache_slot_below_block s ws bs item (proj1 C) Placed)as(Low & Span).
split.
- split;[|exact Pair].
intros q I;destruct(Items q I)as(R & A);split;[exact R|].
intros b len c k [Orig|[(-> & ->)|S]] Seg.
+ exact(A b len c k Orig Seg).
+ assert(Early:message_table_regions bs pl rows n bo arr tx log builder fence first(n2w 88)(w2n bs+80-88))
by(left;left;right;right;right;right;right;split;reflexivity).
specialize(A _ _ _ _ Early Seg);unfold segment_apart in *;change(w2n(n2w 88:word 64))with 88 in A;lia.
+ assert(Away:segment_apart c k b len).
{ apply(storage_cache_gap_at s bs pl rows n bo arr tx log builder msg fence first items ws item kb C Gap);[|exact S].
left;do 4 right;exists q;split;[exists hp,old,fresh,warm;auto|exact Seg]. }
unfold segment_apart in *;tauto.
- pose proof Lay as(H & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bounds).
pose proof(proj1 C)as(h & P & _ & _ & Base & Ready).
unfold heap_ptr_at in H;rewrite P in H;injection H as <-.
intros b len [I|I];[exact(Bounds b len I)|exact(cache_regions_fit s h ws item Base Ready b len I)].
Qed.
End Qz2157.

Module Qz2158.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import alignment.
Import extra.
Import Parameters.
Import Qzd6b Qz1eef Qz1cba Qz1cc4 Qz2117 Qz1f40 Qz20fd Qz1f1f Qz2157 Qzdb Qz1715 Qz16f2 Qz46 Qzd57 Qz11fa Qzded Qzefa Qz1a52 Qz1a0e Qzd6c Qz5 Qz67b Qz9fd Qz6b0 Qz162.
Open Scope N_scope.

Local Opaque evaluate guest_table guestAst.



Theorem cache_after_write {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp old fresh warm top next updated ws item kb prior:
let full:=cache_ownership ws item bs pl rows n bo arr tx log builder fence first in
let owns:=message_table_regions bs pl rows n bo arr tx log builder fence first in
let items:=(old++fresh)++warm in
runtime_lookup_layout s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ->
cache_prefix s ws item kb bs pl rows n bo arr tx log builder msg fence first ->
cache_placed s ws bs ->storage_cache_gap bs pl bo tx log msg fence prior item ->
runtime_message_tables t bs pl rows n bo arr tx log builder msg fence first ->
FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals s)(strlit "ws") ->memaddrs t=memaddrs s ->be t=be s ->
w2n hp<=w2n top ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->heap_ptr_at t top ->
(forall b len a,full b len ->segment_apart b len log journal_bytes ->contained_word b len a ->
memory t a=memory s a) ->
reusable_instance_group t top full(next++updated) ->
(forall m,List.In m items ->exists q,List.In q updated /\table_address q=table_address m) ->
(forall r m,List.In r next ->List.In m items ->table_address r<>table_address m) ->
inner_extended t bs pl rows n bo arr tx log builder msg fence first next /\
cache_placed t ws bs /\cache_prefix t ws item kb bs pl rows n bo arr tx log builder msg fence first /\
storage_cache_gap bs pl bo tx log msg fence next item.
Proof.
intros full owns items Lay Cache Placed Gap (h & os & fs & warm2 & Post) Ws D B Grow Before After Pt Hold Group Cover Ne.
assert(Keep:forall b len a,owns b len ->segment_apart b len log journal_bytes ->contained_word b len a ->
memory t a=memory s a)by(intros b len a I;exact(Hold b len a (or_introl I))).
split.
{ refine(extended_after_write s t bs pl rows n bo arr tx log builder msg fence first hp old fresh warm top next updated
Lay Before After Pt Keep _ Cover Ne).
exact(group_owners_weaken t top _ full _ (fun b len Own=>or_introl Own) Group). }
pose proof(cache_slot_below_block s ws bs item (proj1 Cache) Placed)as(Low & Span).
split.
{ apply(cache_placed_slab s t ws bs item kb pl rows n bo arr tx log builder msg fence first Cache Placed).
intros a L U;apply(Keep (n2w 88)(w2n bs+80-88)).
- left;left;right;right;right;right;right;split;reflexivity.
- left;change(w2n(n2w 88:word 64))with 88;lia.
- unfold contained_word;change(w2n(n2w 88:word 64))with 88;lia. }
split.
2:{ intros b len c k I Seg.
destruct I as[I|[I|[I|[I|[I|[I|[I|(q & I & S)]]]]]]];try solve[apply(Gap b len c k);[tauto|exact Seg]].
pose proof(proj2(proj1 Group q(List.in_or_app _ _ _ (or_introl I))) c k b len (or_intror(or_intror Seg)) S).
unfold segment_apart in *;tauto. }
pose proof Lay as(_ & _ & _ & _ & Tx & Fm & Mf & Fh & _ & _ & Bl & Tl & Wl & _).
pose proof Post as(Ph & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bo & To & Wo & Gr & _).
unfold heap_ptr_at in Pt,Ph;rewrite Pt in Ph;injection Ph as <-.
assert(Cells:forall o spec,List.In spec(owner_rows o) ->
gas_cell t(owner_record o bs tx msg)(record_offset spec)=gas_cell s(owner_record o bs tx msg)(record_offset spec)).
{ intros o spec I;pose proof(owner_offset_fits o spec I)as Fit.
pose proof(w2n_lt hp);unfold gas_cell;destruct o;cbn[owner_record]in *.
- apply(Keep bs 80);[left;left;left;split;reflexivity|left;exact Before|].
unfold contained_word;rewrite frame_slot_offset by lia;lia.
- apply(Keep tx 72);[left;right;split;reflexivity|right;exact After|].
unfold contained_word;rewrite frame_slot_offset by lia;lia.
- apply(Keep fence(w2n first-w2n fence));[right;split;reflexivity|right;lia|].
unfold contained_word;rewrite frame_slot_offset by lia;lia. }
assert(From:forall q,List.In q((os++fs)++warm2) ->exists m,List.In m items /\table_address q=table_address m).
{ intros q I;apply List.in_app_or in I as[I|I].
- apply List.in_app_or in I as[I|I].
+ destruct(bound_row_address_origin s t bs _ _ _ Bl Bo (Cells block_fields) q I)as(m & Im & E).
exists m;split;[apply List.in_or_app;left;apply List.in_or_app;left;exact Im|exact E].
+ destruct(bound_row_address_origin s t tx _ _ _ Tl To (Cells transaction_fields) q I)as(m & Im & E).
exists m;split;[apply List.in_or_app;left;apply List.in_or_app;right;exact Im|exact E].
- destruct(bound_row_address_origin s t msg _ _ _ Wl Wo (Cells warm_fields) q I)as(m & Im & E).
exists m;split;[apply List.in_or_app;right;exact Im|exact E]. }
destruct Cache as((h & H & A & Cap & Base & Ready) & Key & Buf & _).
pose proof(proj1 Lay)as P.
unfold heap_ptr_at in H,P;rewrite P in H;injection H as <-.
split.
- exists top;split;[exact Pt|].
pose proof Post as(_ & Al & Max & _).
refine(conj Al(conj Max(conj Base _))).
refine(cache_regions_frame s t hp top ws item Ready Grow Ws D B _).
intros b len a Reg Cell;apply(Hold b len a (or_intror Reg));[|exact Cell].
destruct Reg as[(-> & ->)|Seg];[left;lia|].
pose proof(Gap log journal_bytes b len ltac:(tauto) Seg);unfold segment_apart in *;tauto.
- split;[exact Key|split;[exact Buf|]].
exists top,os,fs,warm2;split;[exact Post|].
intros q I b len c k Reg Seg.
destruct(From q I)as(m & Im & E);destruct(Cover m Im)as(r & Ir & Eq).
assert(Ir':List.In r(next++updated))by(apply List.in_or_app;right;exact Ir).
pose proof(reusable_address_unique t top top q r(proj1(proj1 Gr q I))(proj1(proj1 Group r Ir'))(eq_trans E(eq_sym Eq)))as ->.
exact(proj2(proj1 Group r Ir') b len c k (or_intror Reg) Seg).
Qed.
End Qz2158.

Module Qz2159.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import alignment.
Import extra.
Import Qz2158 Qz1cb6 Qz1eef Qz1cc4 Qz1f40 Qz2119 Qz2120 Qz2121 Qz2127 Qz2126 Qz2122 Qz1f1f Qz2157 Qz2f5 Qz1 Qz1715 Qz1718 Qz1721 Qz1a85 Qz46 Qzd57 Qz1611 Qz260 Qz17 Qzefa Qz1609 Qzdea Qzd6c Qz5 Qz9fd Qz1605 Qz179e Qz162.
Open Scope N_scope.

Local Opaque evaluate guest_table guestAst.




Local Lemma decided_refl (a:word 64):bool_decide(a=a)=true. Proof. apply bool_decide_spec;reflexivity. Qed.
Theorem selected_cache {F}(s t:state 64 F)bs pl rows n bo arr tx floor log kb address builder msg fence first lo items hp outer registry count target ret ws item:
cache_prefix s ws item kb bs pl rows n bo arr tx log builder msg fence first ->
cache_placed s ws bs ->storage_cache_gap bs pl bo tx log msg fence items item ->
runtime_message_tables t bs pl rows n bo arr tx log builder msg fence first ->
mapped s ->floored_rows s bs pl rows n bo arr tx floor log kb address builder msg fence first lo items ->
selected_storage s tx floor log kb address lo items hp outer registry count ->
w2n bs+80<=w2n log ->88<=w2n log ->w2n log+journal_bytes<=w2n tx ->w2n tx+72<=w2n address ->
has_word s(strlit "addr")target ->has_word s(strlit "key")kb ->has_word s(strlit "outer")address ->
(eval s storage_selection_guard=Some(ValWord(n2w 1)) ->w2n target<=w2n log \/storage_query_at s hp outer target) ->
evaluate(storage_selection_and_write,s)=(Some(panSem.Return ret),t) ->
exists next,(inner_extended t bs pl rows n bo arr tx log builder msg fence first next /\
cache_placed t ws bs /\cache_prefix t ws item kb bs pl rows n bo arr tx log builder msg fence first /\
storage_cache_gap bs pl bo tx log msg fence next item) /\
(forall r,List.In r items ->exists q,List.In q next /\table_address q=table_address r) /\
(forall last,FLOOKUP(globals t)journal_key=Some(ValWord last) ->w2n last=w2n count+2 ->
exists q,List.In q next /\table_address q=hp).
Proof.
intros Cache Placed Gap RMt M (prior & (rn & _ & _ & _ & _ & (top & old & fresh & warm & Lay) & Owners & Ext & _) & _)
(Count & _ & Id & Live & Targets & Ptr & Keys & Inner & _ & Cover & Choice) BLog Low After Before Addr K Table Query Run.
subst address.
pose proof Live as(_ & Slot & Base & Al & H & Fit & J & Cap & (Ro & _ & Each & _) & _).
pose proof Lay as(P & _).
unfold heap_ptr_at in H,P;rewrite H in P;injection P as <-.
destruct(Ext hp old fresh warm Lay)as(_ & Ne).
destruct(write_cache_group s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm items ws item kb Cache Placed Gap Ext Lay)as(Gr & Bounds).
set(owns:=cache_ownership ws item bs pl rows n bo arr tx log builder fence first).
set(active:=(old++fresh)++warm)in *.
assert(Log:owns log journal_bytes)by(left;left;left;right;right;right;left;right;split;reflexivity).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & BE & _).
assert(Ws:FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals s)(strlit "ws"))
by exact(run_keeps_key _ _ (proj1 ws_pointer_after_init) (storage_selection_and_write,s) (proj1 M) eq_refl _ _ Run).
destruct Choice as[Miss|(r & I & W & Pair)].
- destruct(outer_in_items s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm outer Lay(proj2 Slot)Ro)as(InO & Apart).
assert(Q:storage_query_at s hp outer target).
{ destruct(Query Miss)as[Early|Q];[exact(storage_early_query s tx hp log kb outer registry target Live Early)|exact Q]. }
set(rest:=remove_address outer active).
assert(Group:reusable_instance_group s hp owns(outer::(items++rest))).
{ apply(group_sub s hp owns(items++active));[|exact Gr].
intros q [<-|I0];apply List.in_or_app;[right;exact InO|].
apply List.in_app_or in I0 as[I0|I0];[left;exact I0|right;exact(proj1(proj1(remove_spec _ _ _)I0))]. }
assert(Diff:forall q,List.In q(items++rest) ->table_address outer<>table_address q).
{ intros q I0;apply List.in_app_or in I0 as[I0|I0];[exact(not_eq_sym(Ne q outer I0 InO))|exact(not_eq_sym(proj2(proj1(remove_spec _ _ _)I0)))]. }
destruct(miss_group s t hp log outer target kb ret owns (items++rest)
M H Base Al Fit J Cap Ro Q Table Addr Group Diff Bounds Log K Miss Run)
as(stop & row & src & Pt & _ & Grow & Id & _ & New & _ & _ & Gt & Unique & Keep & _).
exists(src::items);split;[|split;[intros q Iq;exists q;auto using List.in_cons|intros;exists src;split;[left;reflexivity|exact New]]].
refine(cache_after_write s t bs pl rows n bo arr tx log builder msg fence first hp old fresh warm stop (src::items)(row::rest)
ws item kb items Lay Cache Placed Gap RMt Ws Dom BE ltac:(lia) BLog After Pt Keep _ _ _).
+ apply(group_sub t stop owns(src::row::(items++rest)));[|exact Gt].
intros q [<-|Iq];[left;reflexivity|right];apply List.in_app_or in Iq as[Iq|[<-|Iq]];[right;apply List.in_or_app;left;exact Iq|left;reflexivity|right;apply List.in_or_app;right;exact Iq].
+ intros q Iq;destruct(bool_decide(table_address q=table_address outer))eqn:E.
* apply bool_decide_spec in E;exists row;split;[left;reflexivity|congruence].
* exists q;split;[right;apply remove_spec;split;[exact Iq|intro Eq;rewrite Eq,decided_refl in E;discriminate]|reflexivity].
+ intros q m [<-|Iq] Im;[|exact(Ne q m Iq Im)].
destruct(proj1(proj1 Gr m(List.in_or_app _ _ _ (or_intror Im))))as(B & _ & Wide & Rep).
pose proof(reusable_table_contents_segments s hp _ _ _ _ Rep B Wide(table_address m)88(or_introl(conj eq_refl eq_refl))).
rewrite New;intro E;rewrite E in *;lia.
- destruct(Each r I)as(Tr & Earlier & _).
destruct(Cover (table_address r)(ex_intro _ r(conj I(conj eq_refl W))))as(q & Iq & Eq).
assert(Iq':List.In q(items++active))by(apply List.in_or_app;left;exact Iq).
pose proof(reusable_address_unique s hp hp q r(proj1(proj1 Gr q Iq'))(proj1 Tr)Eq)as ->.
set(rest:=remove_address r items).
assert(Group:reusable_instance_group s hp owns(r::(rest++active))).
{ apply(group_sub s hp owns(items++active));[|exact Gr].
intros q [<-|I0];[exact Iq'|];apply List.in_or_app.
apply List.in_app_or in I0 as[I0|I0];[left;exact(proj1(proj1(remove_spec _ _ _)I0))|right;exact I0]. }
assert(Diff:forall q,List.In q(rest++active) ->table_address r<>table_address q).
{ intros q I0;apply List.in_app_or in I0 as[I0|I0];[exact(not_eq_sym(proj2(proj1(remove_spec _ _ _)I0)))|exact(Ne r q Iq I0)]. }
pose proof(earlier_storage_key_query s hp kb r Al Tr Earlier)as Q.
destruct(hit_group s t hp log r kb ret owns (rest++active) M H Fit J Cap Tr Q Pair K Group Diff Bounds Log Run)
as(stop & row & Pt & _ & Grow & Id & _ & _ & Gt & Keep & _).
exists(row::rest);split.
+ refine(cache_after_write s t bs pl rows n bo arr tx log builder msg fence first hp old fresh warm stop (row::rest) active
ws item kb items Lay Cache Placed Gap RMt Ws Dom BE ltac:(lia) BLog After Pt Keep Gt _ _).
* intros m Im;exists m;auto.
* intros a m [<-|Ia] Im;[rewrite Id;exact(Ne r m Iq Im)|exact(Ne a m(proj1(proj1(remove_spec _ _ _)Ia))Im)].
+ split.
* intros a Ia;destruct(bool_decide(table_address a=table_address r))eqn:E.
-- apply bool_decide_spec in E;exists row;split;[left;reflexivity|congruence].
-- exists a;split;[right;apply remove_spec;split;[exact Ia|intro Ea;rewrite Ea,decided_refl in E;discriminate]|reflexivity].
* intros last C Two.
pose proof(hit_ordered s t log hp r kb ret M H Fit J Cap Tr Pair K ltac:(exact(proj1(proj2(proj2(Each r I))))) Run)as Updates.
destruct(storage_selection_hit_history s t tx hp log kb outer registry count r kb ret M Live I Targets Ptr Keys Inner
Count Low ltac:(lia)(or_intror After) Pair K Q Updates Run)as(Ct & Room & _).
unfold journal_key in C;rewrite Ct in C;injection C as <-.
rewrite frame_slot_offset in Two by(change(dimword 64)with 18446744073709551616;unfold journal_capacity in Room;lia);lia.
Qed.
End Qz2159.

Module Qz215a.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qz1efc Qz1a55 Qz2126 Qz2122 Qzd62 Qz1 Qz1715 Qz171c Qz1a85 Qz15e6 Qzd57 Qz260 Qz17 Qz1633 Qz1609 Qz9fd Qz1605.
Import Qz2156 Qz2159 Qz1eef Qz1cc4 Qz1f1f Qz1f40 Qz20fd.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate.

Theorem sstore_cache_post {F}(head s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first prior kb address lo items target ret hp outer registry count ws item:
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let builder:=BuilderKeyBuffer buf in
cache_prefix s ws item kb bs pl rows n bo arr tx log builder msg fence first ->
cache_placed s ws bs ->storage_cache_gap bs pl bo tx log msg fence items item ->
mapped s ->G s ->selected_storage s tx prior log kb address lo items hp outer registry count ->
w2n bs+80<=w2n log ->88<=w2n log ->w2n log+journal_bytes<=w2n tx ->w2n tx+72<=w2n address ->
w2n kb+128<=w2n log ->lo<=w2n hp ->
has_word s(strlit "addr")target ->has_word s(strlit "key")kb ->has_word s(strlit "outer")address ->
(eval s storage_selection_guard=Some(ValWord(n2w 1)) ->w2n target<=w2n log \/storage_query_at s hp outer target) ->
evaluate(storage_selection_and_write,s)=(Some(panSem.Return ret),t) ->
G t ->floored_rows s bs pl rows n bo arr tx prior log kb address builder msg fence first lo items ->
G t /\exists next,floored_rows t bs pl rows n bo arr tx prior log kb address builder msg fence first lo next /\
cache_placed t ws bs /\cache_prefix t ws item kb bs pl rows n bo arr tx log builder msg fence first /\
storage_cache_gap bs pl bo tx log msg fence next item.
Proof.
intros G builder Cache Placed Gap M Gs State Before L After Older Buf Hp Addr K Table Query Run Gt Rows.
pose proof(mark_message bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop head t Gt)as RM.
destruct(selected_cache s t bs pl rows n bo arr tx prior log kb address builder msg fence first lo items hp outer registry count target ret ws item Cache Placed Gap RM
M Rows State Before L After Older Addr K Table Query Run)as(next & (Ext & Saved) & Old & New).
pose proof(selected_owners s t bs pl rows n bo arr tx prior log kb address builder msg fence first lo items hp outer registry count target ret
M Rows State L After Older Addr K Table Query Run)as Owners.
destruct(sstore_history s t bs tx prior log kb address lo items hp outer registry count msg fence first _ target ret M
(proj1(proj1 Gs)) State L After Older Buf Hp Addr K Table Query Run)as(last & sources & C & Cap & Dir & Targets & Low & Change).
split;[exact Gt|exists next;split;[|exact Saved];exists sources;split;[exists last|exact Low]].
refine(conj C(conj Cap(conj Dir(conj Targets(conj RM(conj Owners(conj Ext _))))))).
destruct State as(_ & _ & _ & _ & _ & _ & _ & _ & _ & Cover & _).
assert(Kept:forall p,registered_storage_table registry p ->exists q,List.In q next /\table_address q=p).
{ intros p R;destruct(Cover p R)as(r & I & <-);exact(Old r I). }
destruct Change as[(_ & ->)|(Two & fresh & A & _ & ->)];[exact Kept|].
intros p (src & [<-|I] & Id & Width).
- rewrite <-Id,A;exact(New last C Two).
- exact(Kept p(ex_intro _ src(conj I(conj Id Width)))).
Qed.
End Qz215a.

Module Qz215b.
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
Import Qz1eee Qz1cb6 Qz1eef Qz1cba Qz1cc4 Qz1f40 Qz212b Qz20fd Qz9b7 Qzdb Qz3 Qz2f5 Qz1 Qz436 Qz22 Qzea5 Qz17 Qz946 Qz1aa8 Qz1aa4 Qz1aad Qz2ff Qz60f Qz14f4 Qz19d Qz7e Qz12f9 Qz1a3 Qz1171 Qzd6c Qzf0b Qz1183 Qz5 Qz67b Qz1d Qz162 Qz1cb2.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Theorem optional_placed_cache input ctxt initial k sys s t ret lower ws item kb bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let start:=set_clock k initial in
reached Qz1d.entry_call start(function_body guestFn_process_unchecked_system_transaction)sys ->
reached (function_body guestFn_process_unchecked_system_transaction)sys(function_body guestFn_get_account_optional)s ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
evaluate(function_body guestFn_get_account_optional,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
witness_cache_after_workspaces start ws ->w2n sponge_frontier<=w2n bs ->
forall key,account_key_phase true s tx key ->account_block_key s bs key ->has_word s(strlit "addr")key ->
cache_prefix s ws item kb bs pl rows n bo arr tx log builder msg fence first ->
cache_placed s ws bs ->cache_placed t ws bs /\cache_prefix t ws item kb bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros D start Sys At U P Run Time Work Sponge key Kp Kb Ka Prefix Placed.
pose proof Prefix as Initial.
pose proof(Qz1a3.reached_trans _ _ _ _ _ _ Sys At)as Visit.
pose proof(path_code _ start (evaluate_decls_functions _ guestAst initial D) _ _ Visit)as Code.
pose proof(cache_owns s ws item kb bs pl rows n bo arr tx log builder msg fence first Prefix)as Tables.
set(O:=cache_ownership ws item bs pl rows n bo arr tx log builder fence first).
assert(BsR:O bs 80)by(left;left;left;left;split;reflexivity).
assert(TxR:O tx 72)by(left;left;right;split;reflexivity).
assert(MsgR:O fence(w2n first-w2n fence))by(left;right;split;reflexivity).
assert(P88:O(n2w 88)(w2n bs+80-88))by(left;left;left;right;right;right;right;right;split;reflexivity).
assert(WsR:O ws 40)by(right;left;split;reflexivity).
destruct Prefix as((hp & H & Al & Lim & Low & C) & Gap & Buf & h & old & fresh & warm & Layout & _).
assert(RM:runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first)
by(exists h,old,fresh,warm;exact Layout).
pose proof Placed as(l & r & Min & tab & _ & _ & _ & _ & Slot & Below & _).
pose proof(proj2(proj1(proj2 C)))as Tab.
unfold Qzdb.gas_cell in Tab;rewrite Slot in Tab;injection Tab as ->.
pose proof(proj1(proj2(proj2(proj2 C))))as Span0.
assert(Early:w2n ws<=w2n bs)by lia.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst initial D)(Qz22.declaration_domain guestAst _ initial D)).
assert(W: returning_witness_tables(function_body guestFn_get_account_optional)s
(fun u=>runtime_message_tables u bs pl rows n bo arr tx log builder msg fence first /\runtime_tables_owning u bs tx msg fence first O /\frozen O ws s u)).
{ intros en last v AtW (Rm & Ro & Fz) Read.
pose proof(Qz1a3.reached_trans _ _ _ _ _ _ Visit AtW)as Where.
destruct Work as(Front & _ & _ & nib & Nib & Before).
pose proof(eq_trans(initialized_system_nibble_origin input ctxt initial k sys after_block_read en D Sys
(Qz1a3.reached_trans _ _ _ _ _ _ At AtW))Nib)as NibNow.
pose proof Rm as(q & os & fs & warm' & Hq & Aq & Hi & BsTx & TxF & Fence & Msg & First & Bs & _).
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ AtW Run Read)as Tl.
destruct(returning_witness_block_heap_effect input ctxt initial k en last lower ws q nib v D Where U P ltac:(lia) Hq Aq ltac:(lia) Front NibNow Before Read)
as(next & Hn & Aln & Span & BG & TG & Dom & Be & Keep).
assert(BK:forall a,w2n bs<=w2n a ->w2n a+8<=w2n q ->memory last a=memory en a)by(intros;apply Keep;lia).
split;[exact(runtime_block_heap_frame en last bs pl rows n bo arr tx log builder msg fence first q next Rm Hq Hn Aln Span BG TG Dom Be BK)|].
split;[exact(owning_block_heap_frame en last bs tx msg fence first O q next Ro P88 Hq Hn Aln Span BG TG Dom Be BK)|].
intros a T;rewrite(Keep a(proj1 T)(cache_tracked_below ws en bs tx msg fence first O q a Ro Hq T));exact(Fz a T). }
destruct(cache_tri_optional_account_tables ws (function_body guestFn_get_account_optional)s s t s key ret bs pl rows n bo arr tx log builder msg fence first O
(path_mapped _ _ _ _ M Visit) (reached_root _ _) RM Tables (fun a _=>eq_refl) BsR TxR MsgR Kp Kb Ka W Run)
as((stop & _ & _ & _ & Ptr & A & Cap & _) & Post & Keep).
split.
{ apply(cache_placed_slab s t ws bs item kb pl rows n bo arr tx log builder msg fence first Initial Placed).
intros a L Upper;apply Keep;split;[lia|].
exists (n2w 88),(w2n bs+80-88);split;[exact P88|].
change sourceBase with 2701131776 in Low;unfold contained_word;change(w2n(n2w 88:word 64))with 88;lia. }
refine(cache_owned_return t ws item kb bs pl rows n bo arr tx log builder msg fence first _ Gap Buf Post).
exists stop;refine(conj Ptr(conj A(conj Cap(conj Low _)))).
destruct(optional_growth s t (w2n hp) ret Code (ex_intro _ hp(conj H(conj(N.le_refl _)Lim))) Run)
as(next & N & Grow & _).
unfold heap_ptr_at in Ptr;rewrite Ptr in N;injection N as <-.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & B & _).
refine(cache_regions_frame s t hp stop ws item C Grow _ Dom B _).
- exact(run_keeps_key _ _ (proj1 ws_pointer_after_init) (function_body guestFn_get_account_optional,s) Code eq_refl _ _ Run).
- intros b len a Reg Cell;apply Keep;split;[|exists b,len;exact(conj(or_intror Reg)Cell)].
destruct Cell as(L & _);destruct Reg as[(-> & ->)|Seg];[exact L|].
destruct C as(_ & _ & _ & Bound & Ready).
pose proof(instance_segment_after_header s hp item Ready b len Seg);lia.
Qed.
End Qz215b.

Module Qz215c.
Import Qz9e3 Qz891.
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
Import Qz1ef2 Qz1cc4 Qz1f40 Qz212e Qz215b Qz20fd Qz1a55 Qz1a6b Qz2122 Qz1d6e Qz2110 Qzd62 Qz3 Qz1 Qz436 Qz1a85 Qzd57 Qz17 Qz946 Qz1aa8 Qz1aa4 Qz1aaa Qz2ff Qz60f Qz7e Qz12f9 Qz50 Qz1a3 Qz5 Qz1d Qz1605 Qz1830.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Local Abbreviation body:=(function_body guestFn_set_storage).

Theorem sstore_placed_selection input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first prior kb address lo items target ret ws item:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let R:=fun x=>floored_rows x bs pl rows n bo arr tx prior log kb address (BuilderKeyBuffer buf) msg fence first lo items in
let main:=function_body guestFn_process_unchecked_system_transaction in
mapped start ->reached Qz1d.entry_call start main sys ->reached main sys body s ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
G s ->R s ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->
w2n sponge_frontier<=w2n pl ->input_nibble_order start pl ->FLOOKUP(globals head)nibble_key=FLOOKUP(globals(startup_mpt_state start))nibble_key ->
account_key_phase true s tx target ->account_block_key s bs target ->
has_word s(strlit "addr")target ->has_word s(strlit "key")kb ->
witness_cache_after_workspaces start ws ->cache_placed s ws bs ->
cache_prefix s ws item kb bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first ->
evaluate(body,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
exists en fin hp outer registry count,(four_word_value s ->four_word_value en) /\cache_placed en ws bs /\
cache_prefix en ws item kb bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first /\mapped en /\G en /\R en /\has_word en(strlit "addr")target /\
has_word en(strlit "key")kb /\has_word en(strlit "outer")address /\
selected_storage en tx prior log kb address lo items hp outer registry count /\
evaluate(storage_selection_and_write,en)=(Some(panSem.Return ret),fin) /\state_frame t=state_frame fin.
Proof.
intros D start G R main Map Sys Path U P Tables Rows PL B L O BA Low Sponge Order OriginHead Phase Block Addr Key Work Placed Cache Run Time.
pose proof(path_mapped _ _ _ _ Map (Qz1a3.reached_trans _ _ _ _ _ _ Sys Path))as M.
destruct(storage_write_value_origin s t target kb ret M Addr Key Run)
as(account & after & v & en & fin & At & Arg & Read & Entry & Frame & Exit & Width & Ad & K & Outer & Tail).
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ At Run Read)as Cut.
pose (MoveG:=beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop).
assert(MoveR:forall x y,state_frame y=state_frame x ->R x ->R y).
{ intros x y;exact(rows_frame_step x y bs pl rows n bo arr tx prior log kb address (BuilderKeyBuffer buf) msg fence first lo items B L). }
destruct(beacon_optional_joint input ctxt s0 k lower sys head account after bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first prior kb address lo items target v
D Map Sys (Qz1a3.reached_trans _ _ _ _ _ _ Path At) U P (MoveG s account Entry Tables)
(MoveR s account Entry Rows) PL B L O BA Low Sponge Order OriginHead
(account_key_phase_frame true s account tx target Entry Phase)
(account_block_key_frame_k s account bs target Entry Block) Arg Read ltac:(lia))as(Ga & Ra).
destruct(optional_placed_cache input ctxt s0 k sys account after v lower ws item kb bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first
D Sys (Qz1a3.reached_trans _ _ _ _ _ _ Path At) U P Read ltac:(lia) Work ltac:(lia) target
(account_key_phase_frame true s account tx target Entry Phase)
(account_block_key_frame_k s account bs target Entry Block) Arg
(cache_frame_eq s account ws item kb bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first Entry Cache)
(cache_placed_eq s account ws bs Entry Placed))as(Pa & Ca).
assert(Me:mapped en).
{ pose proof(path_mapped _ _ _ _ M At)as(Mc & Md).
split;[exact(eq_trans(f_equal (@code 64 _) Frame)(eq_trans(evaluate_code_invariant _ _ _ _ Read)Mc))|
exact(eq_trans(f_equal (@memaddrs 64 _) Frame)(eq_trans(proj1(evaluate_invariants _ _ _ _ Read))Md))]. }
assert(Ox:has_word en(strlit "outer")address).
{ destruct Ra as(reg & (rn & _ & _ & (hp & outer & members & _ & _ & Id & (Ts & Slot & _) & _) & _) & _).
subst address;exact(Outer tx _ Ts Slot). }
destruct(sstore_selection head en fin bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first prior kb address lo items target ret
Me (MoveG after en Frame Ga) (MoveR after en Frame Ra) B L Ad K Ox Tail)
as(x & y & hp & outer & registry & count & W & Eq & Rest).
exists x,y,hp,outer,registry,count;split;[intro A;exact(W(Width A))|].
pose proof(eq_trans Eq Frame)as E.
split;[exact(cache_placed_eq after x ws bs E Pa)|].
split;[exact(cache_frame_eq after x ws item kb bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first E Ca)|].
destruct Rest as(A & X & Y & Z & I & J & Q & T & F).
exact(conj A(conj X(conj Y(conj Z(conj I(conj J(conj Q(conj T(eq_trans Exit F))))))))).
Qed.
End Qz215c.

Module Qz215d.
Import Qz9e3 Qz891.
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
Import Qz1ef2 Qz1cc4 Qz1f40 Qz210b Qz20fd Qz1a55 Qz1a6b Qz2152 Qz215a Qz215c Qz1d6e Qz1f1f Qzd62 Qz3 Qz1 Qz436 Qz1a85 Qzd57 Qz17 Qz60f Qz7e Qz12f9 Qz115a Qzf0b Qz5 Qz1d Qz162 Qz1830.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.


Theorem set_storage_low_layout input ctxt s0 k lower sys head y z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first prior kb address lo L target v ws item:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let builder:=BuilderKeyBuffer buf in
let R:=fun s rows'=>floored_rows s bs pl rows n bo arr tx prior log kb address builder msg fence first lo rows' in
mapped start ->reached Qz1d.entry_call start (function_body guestFn_process_unchecked_system_transaction) sys ->
reached (function_body guestFn_process_unchecked_system_transaction) sys (function_body guestFn_set_storage) y ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
G y ->R y L ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
w2n log+journal_bytes<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+journal_bytes<=floor ->
w2n sponge_frontier<=w2n pl ->input_nibble_order start pl ->FLOOKUP(globals head)nibble_key=FLOOKUP(globals(startup_mpt_state start))nibble_key ->read_indexes y bs tx ->w2n target+20<=w2n bs ->
has_word y(strlit "addr")target ->has_word y(strlit "key")kb ->
witness_cache_after_workspaces start ws ->cache_placed y ws bs ->
cache_prefix y ws item kb bs pl rows n bo arr tx log builder msg fence first ->
storage_cache_gap bs pl bo tx log msg fence L item ->
w2n kb+128<=w2n pl ->w2n tx+72<=w2n address ->w2n msg+176<=lo ->lo<=w2n stop ->
evaluate(function_body guestFn_set_storage,y)=(Some(panSem.Return v),z) ->lower<=clock z ->
G z /\exists next,R z next /\cache_placed z ws bs /\
cache_prefix z ws item kb bs pl rows n bo arr tx log builder msg fence first /\storage_cache_gap bs pl bo tx log msg fence next item.
Proof.
intros D start G builder R Map Sys Path U P Gy Wy PL Before After O BA Low Sponge Nib OriginHead Iy Position Addr Arg Work Placed Cache Sep Kpl Older Above Packet Body Bound.
destruct(low_storage_keys y bs pl rows n bo arr tx log builder msg fence first target
(runtime_tables_with_packet y bs pl rows n bo arr tx log builder msg fence first packet stop (proj1(proj1 Gy)))
(proj2(proj1(proj2 Gy))) Iy Position)as(Phase & Block).
destruct(sstore_placed_selection input ctxt s0 k lower sys head y z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first prior kb address lo L target v ws item
D Map Sys Path U P Gy Wy PL Before After ltac:(lia) BA ltac:(lia) Sponge Nib OriginHead Phase Block Addr Arg Work Placed Cache Body Bound)
as(en & fin & hp & outer & registry & count & _ & Pe & Ce & Me & Ge & We & A & K & T & Selected & Update & Frame).
pose proof(beacon_selected_state head en fin bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop prior kb address lo L hp outer registry count target v
Me Ge We Selected PL Before After O BA Low Above ltac:(lia) A K T Update)as Gf.
assert(Floor:lo<=w2n hp).
{ pose proof(proj1(proj1 Ge))as(top & _ & _ & _ & H & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bounds).
pose proof Selected as(_ & _ & _ & (_ & _ & _ & _ & He & _) & _).
unfold heap_ptr_at in H,He;rewrite He in H;injection H as <-.
specialize(Bounds packet (w2n stop-w2n packet)(or_intror(conj eq_refl eq_refl)));lia. }
destruct(sstore_cache_post head en fin bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first prior kb address lo L target v hp outer registry count ws item
Ce Pe Sep Me Ge Selected Before ltac:(lia) After Older ltac:(lia) Floor A K T ltac:(intros;left;lia) Update Gf We)
as(_ & next & Wf & Pf & Cf & Gap).
split;[exact(beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop fin z Frame Gf)|].
exists next;split.
2:{ split;[exact(cache_placed_eq fin z ws bs Frame Pf)|].
split;[exact(cache_frame_eq fin z ws item kb bs pl rows n bo arr tx log builder msg fence first Frame Cf)|exact Gap]. }
exact(rows_frame_step fin z bs pl rows n bo arr tx prior log kb address builder msg fence first lo next Before After Frame Wf).
Qed.
End Qz215d.

Module Qz215e.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qz5dc Qz3 Qz2f4 Qz5da Qz5dd Qz78e Qz13d7 Qz31f Qz7e Qz5 Qz162 Qz4b.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.


Import Qz2107.
Theorem sstore_witness_floor {F}(s en:state 64 F)hp:
code s=guest_table ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->
reached (function_body guestFn_op_sstore) s after_storage_mark en ->
exists top,heap_ptr_at en top /\w2n hp<=w2n top<=w2n heap_limit.
Proof.
intros C H Lim At.
assert(Check:excludes_site mem_init_mark after_memory_init (function_body guestFn_op_sstore)=true)by(vm_compute;reflexivity).
refine(runtime_heap_floor (function_body guestFn_op_sstore) s (w2n hp) C _ witness_read_mark witness_read_excluded
ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) (ex_intro _ hp(conj H(conj(N.le_refl _)Lim))) _ _ At eq_refl).
intros p u args R Here.
pose proof(excluded_reach _ _ (proj1 permanent_sponge_checks) _ _ _ _ C Check R)as Absent.
destruct p;cbn[calls_here]in Here;try contradiction;destruct Here as[-> _];discriminate Absent.
Qed.
End Qz215e.

Module Qz215f.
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
Import Qz1ef2 Qz1cc4 Qz1f40 Qz20fd Qz1a55 Qz1a6b Qz1f39 Qz2139 Qz213a Qz1d6e Qz1f1f Qz109f Qzd62 Qzdb Qz3 Qz436 Qz1a85 Qze5 Qzd57 Qzf1e Qz17 Qzdfe Qz1aa8 Qz1aaa Qz2ff Qz60f Qz31f Qz7e Qz12f9 Qz1a3 Qz5 Qz100d Qz1d Qz9ec Qz6b7 Qz1830 Qz4b.
Import Qz20fc Qz162 Qz215e.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.


Theorem sstore_placed_original input ctxt s0 k lower sys head h x t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b ws cache cm target site args p ls rt v:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let R:=fun s=>floored_rows s bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items in
mapped start ->reached Qz1d.entry_call start main sys ->reached main sys (function_body guestFn_op_sstore) h ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
w2n sponge_frontier<=w2n pl ->input_nibble_order start pl ->witness_cache_after_workspaces start ws ->
linked_driver_memory h bs pl rows n bo arr tx log builder msg fence first ev a b ->
FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->frame_record ev ->
FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->FLOOKUP(globals head)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n pl ->
storage_key_order bs tx ->w2n pl+64<=w2n bs ->w2n(block_key_address bs)+64<=w2n log ->
w2n log+journal_bytes<=w2n tx ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->
(forall q u,lreach(function_body guestFn_op_sstore)h q u ->FLOOKUP(globals u)sk_key=Some(ValWord(block_key_address bs))) ->
w2n cm+40<=scratchStart ->(w2n cm+40<=w2n kb \/w2n kb+32<=w2n cm+32) ->
gas_cell h ev 112=Word cm ->gas_cell h cm 32=Word target ->account_block_key h bs target ->
cache_prefix h ws cache kb bs pl rows n bo arr tx log builder msg fence first ->
storage_cache_gap bs pl bo tx log msg fence items cache ->
w2n pl+64<=w2n ws ->cache_placed h ws bs ->cache_locations pl bs msg cache ->
G h ->R h ->
lreach (function_body guestFn_op_sstore) h site x ->calls_here site(strlit "get_storage_original")args ->
Qz7e.entry_call x(strlit "get_storage_original")args p ls rt ->
evaluate(p,set_locals ls(dec_clock x))=(Some(panSem.Return v),t) ->lower<=clock t ->
cache_placed t ws bs /\exists next,
cache_prefix t ws next kb bs pl rows n bo arr tx log builder msg fence first /\
storage_cache_gap bs pl bo tx log msg fence items next /\cache_locations pl bs msg next /\(forall base,heap_ptr_at h base ->cache_carry base cache next).
Proof.
intros D start main builder G R Map Sys Hit U P Sponge Nib Work Links Ev Fr Kb KeyHead K88 Kpl Order PL Gap After O BA Low All
Top Away Ptr Cell Key Cache Sep PW Ph Loc Gh Rh At Here En Run Time.
pose proof(path_mapped _ _ _ _ Map(reached_trans _ _ _ _ _ _ Sys Hit))as M.
destruct(sstore_prelude head h x bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b site args ws cache M Links Ev Fr Kb KeyHead K88 Kpl (All _ _ (lr0 _ _))
Order PL Gap After O BA Low All Gh Rh Cache At Here)as(Slab & Gx & Rx & Cx & Keys & Shape).
subst site.
pose proof(proj1 Links)as(hp & _ & _ & _ & _ & _ & Lim & BT & TF & FM & MF & FH & _).
assert(Fit:w2n kb+32<=scratchStart)by(change(w2n heap_limit)with scratchStart in Lim;lia).
pose proof(sstore_target h x ev cm target kb M Fr Ev Kb Fit Top Away Ptr Cell At)as T.
destruct(sstore_address_entry x target args p ls rt (lreach_code _ _ _ _ (proj1 M)At) T Here En)as(-> & Addr).
set(c:=set_locals ls(dec_clock x))in *.
pose proof(enter_observed_call _ _ _ _ _ _ _ _ _ (lreach_reached _ _ _ _ At) Here En)as Body.
assert(Before:w2n bs+80<=w2n log)by(destruct Order;lia).
pose proof(cache_placed_slab h c ws bs cache kb pl rows n bo arr tx log builder msg fence first Cache Ph
(fun a L H=>Slab a ltac:(lia) H))as Pc.
destruct(original_placed input ctxt s0 k lower sys head c t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items target v ws cache kb D Map Sys (reached_trans _ _ _ _ _ _ Hit Body)
U P Sponge Nib Work Addr Order PL Gap After O BA Low
(account_block_key_frame_k x c bs target eq_refl (Keys target Key))
(cache_frame_eq x c ws cache kb bs pl rows n bo arr tx log builder msg fence first eq_refl Cx) Sep K88 ltac:(lia) PW Pc Loc
(beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x c eq_refl Gx)
(rows_frame_step x c bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After eq_refl Rx)
Run Time)as(Pz & next & Cz & GapZ & LocZ & Carry).
split;[exact Pz|exists next;split;[exact Cz|split;[exact GapZ|split;[exact LocZ|]]]].
intros base Hbase;apply(Carry base).
intros u0 Path.
pose proof(proj1 Cache)as(cursor & Pcursor & _ & Bound & _).
unfold heap_ptr_at in Hbase,Pcursor;rewrite Hbase in Pcursor;injection Pcursor as <-.
destruct(sstore_witness_floor h u0 base (proj1 M) Hbase Bound (reached_trans _ _ _ _ _ _ Body Path))as(top & Pt & Growth & _).
exists top;auto.
Qed.
End Qz215f.

Module Qz2160.
Import Qz9e3 Qz891 Qz9fd Qz1aa1.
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
Import Qz1ef2 Qz1cc4 Qz2106 Qz1f40 Qz2131 Qz20fd Qz1a55 Qz1a6b Qz1f39 Qz2132 Qz2133 Qz213d Qz2139 Qz213a Qz1d6e Qz1f1f Qz109f Qzd62 Qzdb Qz3 Qz1 Qz436 Qz1a85 Qze5 Qzd57 Qzf1e Qz17 Qzdfe Qz1aa8 Qz1aaa Qz2ff Qz60f Qz31f Qz7e Qz12f9 Qz115a Qz50 Qz1a3 Qz5 Qz100d Qz1d Qz9ec Qz6b7 Qz1830 Qz4b.
Import Qz20fc Qz162 Qz215e.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.


Local Abbreviation opcode:=(function_body guestFn_op_sstore).
Local Abbreviation original:=(function_body guestFn_get_storage_original).

Theorem sstore_placed_reads input ctxt s0 k lower sys head h x t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b ws cache cm target site args p ls rt v:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let R:=fun s=>floored_rows s bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items in
mapped start ->reached Qz1d.entry_call start main sys ->reached main sys (function_body guestFn_op_sstore) h ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
w2n sponge_frontier<=w2n pl ->input_nibble_order start pl ->witness_cache_after_workspaces start ws ->
linked_driver_memory h bs pl rows n bo arr tx log builder msg fence first ev a b ->
FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->frame_record ev ->
FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->FLOOKUP(globals head)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n pl ->
storage_key_order bs tx ->w2n pl+64<=w2n bs ->w2n(block_key_address bs)+64<=w2n log ->
w2n log+journal_bytes<=w2n tx ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->
(forall q u,lreach(function_body guestFn_op_sstore)h q u ->FLOOKUP(globals u)sk_key=Some(ValWord(block_key_address bs))) ->
w2n cm+40<=scratchStart ->(w2n cm+40<=w2n kb \/w2n kb+32<=w2n cm+32) ->
gas_cell h ev 112=Word cm ->gas_cell h cm 32=Word target ->account_block_key h bs target ->
cache_prefix h ws cache kb bs pl rows n bo arr tx log builder msg fence first ->
storage_cache_gap bs pl bo tx log msg fence items cache ->
FLOOKUP(globals head)nibble_key=FLOOKUP(globals(startup_mpt_state start))nibble_key ->
apart_from (storage_input_prefix pl) cache ->
w2n pl+64<=w2n ws ->cache_placed h ws bs ->cache_locations pl bs msg cache ->
(w2n target+20<=w2n bs \/ (w2n heap_limit<=w2n target /\ w2n target+20<=dimword 64)) ->
G h ->R h ->
lreach (function_body guestFn_op_sstore) h site x ->calls_here site(strlit "get_storage")args ->
Qz7e.entry_call x(strlit "get_storage")args p ls rt ->
evaluate(p,set_locals ls(dec_clock x))=(Some(panSem.Return v),t) ->lower<=clock t ->
read_indexes x bs tx ->cache_placed t ws bs /\exists next,
cache_prefix t ws next kb bs pl rows n bo arr tx log builder msg fence first /\
storage_cache_gap bs pl bo tx log msg fence items next /\cache_locations pl bs msg next /\(forall base,heap_ptr_at h base ->cache_carry base cache next).
Proof.
intros D start main builder G R Map Sys Hit U P Sponge Nib Work Links Ev Fr Kb KeyHead K88 Kpl Order PL Gap After O BA Low All
Top Away Ptr Cell Key Cache Sep HeadNib InputGap PW Placed Loc Position Gh Rh At Here En Run Time Ix.
pose proof(path_mapped _ _ _ _ Map(reached_trans _ _ _ _ _ _ Sys Hit))as M.
destruct(sstore_current_site h x site args At Here)as(-> & u & op & ol & ort & value & z & Visit & Called & Enter & Read & Resume).
assert(Close:state_frame x=state_frame z)by(rewrite Resume;reflexivity).
assert(Tz:lower<=clock z).
{ pose proof(evaluate_clock _ _ _ _ Run)as Le;change(clock t<=clock(dec_clock x))in Le.
assert(Sm:clock(dec_clock x)<=clock x)by(change(clock x-1<=clock x);lia).
assert(Eq:clock x=clock z)by(rewrite Resume;reflexivity);lia. }
destruct(beacon_sstore_original input ctxt s0 k lower sys head h u z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b ws cache cm target original_phrase read_args op ol ort value
D Map Sys Hit U P Sponge Nib Work Links Ev Fr Kb K88 Kpl Order PL Gap After O BA Low All Top Away Ptr Cell Key Cache Sep HeadNib KeyHead InputGap Gh Rh Visit Called Enter Read Tz)
as((Gz & Rz) & _).
destruct(sstore_prelude head h u bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b original_phrase read_args ws cache M Links Ev Fr Kb KeyHead K88 Kpl (All _ _ (lr0 _ _))
Order PL Gap After O BA Low All Gh Rh Cache Visit Called)as(Slab & Gu & Ru & Cu & Keys & _).
pose proof(proj1 Links)as(hp & _ & _ & _ & _ & _ & Lim & BT & TF & FM & MF & FH & _).
assert(Fit:w2n kb+32<=scratchStart)by(change(w2n heap_limit)with scratchStart in Lim;lia).
pose proof(sstore_target h u ev cm target kb M Fr Ev Kb Fit Top Away Ptr Cell Visit)as Tu.
destruct(sstore_address_entry u target read_args op ol ort (lreach_code _ _ _ _ (proj1 M)Visit) Tu Called Enter)as(-> & Addr).
set(e:=set_locals ol(dec_clock u))in *.
pose proof(enter_observed_call _ _ _ _ _ _ _ _ _ (lreach_reached _ _ _ _ Visit) Called Enter)as Original.
assert(Before:w2n bs+80<=w2n log)by(destruct Order;lia).
pose proof(cache_placed_slab h e ws bs cache kb pl rows n bo arr tx log builder msg fence first Cache Placed
(fun a L H=>Slab a ltac:(lia) H))as Pe.
destruct(original_placed input ctxt s0 k lower sys head e z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items target value ws cache kb D Map Sys (reached_trans _ _ _ _ _ _ Hit Original)
U P Sponge Nib Work Addr Order PL Gap After O BA Low
(account_block_key_frame_k u e bs target eq_refl (Keys target Key))
(cache_frame_eq u e ws cache kb bs pl rows n bo arr tx log builder msg fence first eq_refl Cu) Sep K88 ltac:(lia) PW Pe Loc
(beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop u e eq_refl Gu)
(rows_frame_step u e bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After eq_refl Ru)
Read Tz)as(Pz & next & Cz & GapZ & LocZ & First).
pose proof Rz as(_ & (_ & _ & _ & _ & _ & RMz & _) & _).
pose proof(original_index_key z bs pl rows n bo arr tx log builder msg fence first target RMz
(proj2(read_indexes_state_frame x z bs tx (eq_sym Close) Ix)) Position)as Kz.
assert(Tx:has_word x(strlit "target")target)by(rewrite Resume;unfold has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Tu).
destruct(current_address_entry x target args p ls rt (lreach_code _ _ _ _ (proj1 M)At) Tx Here En)as(-> & Ax).
set(c:=set_locals ls(dec_clock x))in *.
pose proof(enter_observed_call _ _ _ _ _ _ _ _ _ (lreach_reached _ _ _ _ At) Here En)as Body.
destruct(get_storage_placed input ctxt s0 k lower sys head c t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items target v ws next kb D Map Sys (reached_trans _ _ _ _ _ _ Hit Body)
U P Sponge Nib Work Ax (All _ _ At) Order PL Gap After O BA Low
(account_block_key_frame_k z c bs target Close Kz)
(cache_frame_eq z c ws next kb bs pl rows n bo arr tx log builder msg fence first Close Cz) GapZ K88 ltac:(lia) PW (cache_placed_eq z c ws bs Close Pz) LocZ
(beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop z c Close Gz)
(rows_frame_step z c bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After Close Rz)
Run Time)as(PlacedOut & nextOut & CacheOut & GapOut & LocOut & Second).
split;[exact PlacedOut|exists nextOut;split;[exact CacheOut|split;[exact GapOut|split;[exact LocOut|]]]].
intros base Hbase X Clear FitX.
refine(Second base _ X (First base _ X Clear FitX) FitX).
-
intros u0 Path.
pose proof(proj1 Cache)as(cursor & Pcursor & _ & Bound & _).
unfold heap_ptr_at in Hbase,Pcursor;rewrite Hbase in Pcursor;injection Pcursor as <-.
destruct(sstore_witness_floor h u0 base (proj1 M) Hbase Bound (reached_trans _ _ _ _ _ _ Body Path))as(top & Pt & Growth & _).
exists top;auto.
-
intros u0 Path.
pose proof(proj1 Cache)as(cursor & Pcursor & _ & Bound & _).
unfold heap_ptr_at in Hbase,Pcursor;rewrite Hbase in Pcursor;injection Pcursor as <-.
destruct(sstore_witness_floor h u0 base (proj1 M) Hbase Bound (reached_trans _ _ _ _ _ _ Original Path))as(top & Pt & Growth & _).
exists top;auto.
Qed.
End Qz2160.

Module Qz2161.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qz1a85 Qz1614 Qz1611 Qzd57 Qz1640 Qz1612.
Open Scope N_scope.

(* The directory stores a lower bound for each inner header. The concrete
   SSTORE buffer may replace the driver's placeholder below the journal. *)
Lemma storage_buffer_rows {F}(x:state 64 F) bs pl rows n bo arr tx floor log old key address builder msg fence first lo L:
w2n key+128<=w2n log+journal_bytes ->
floored_rows x bs pl rows n bo arr tx floor log old address builder msg fence first lo L ->
floored_rows x bs pl rows n bo arr tx floor log key address builder msg fence first lo L.
Proof.
intros Low (prior & (rn & Count & Cap & Dir & Rest) & Floor).
exists prior;split;[|exact Floor].
exists rn;refine(conj Count(conj Cap(conj _ Rest))).
destruct Dir as(hp & outer & members & Eq & Grow & Id & Live & History).
exists hp,outer,members;refine(conj Eq(conj Grow(conj Id(conj _ History)))).
destruct Live as(Ts & Slot & Base & Align & Heap & Fit & J & Capacity & Rows & Owned).
refine(conj Ts(conj Slot(conj Base(conj Align(conj Heap(conj Fit(conj J(conj Capacity(conj _ Owned))))))))).
destruct Rows as(Root & Limit & Each & Apart).
refine(conj Root(conj Limit(conj _ Apart))).
intros r I;destruct(Each r I)as(Tr & (Size & _) & Bound & Far).
exact(conj Tr(conj(conj Size(N.le_trans _ _ _ Low Bound))(conj Bound Far))).
Qed.
End Qz2161.

Module Qz2162.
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
Import Qz3 Qz5 Qz162 Qz4b Qz400 Qz2a0 Qz17.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz88e Qz2a5 Qz7.
Import list.
Import Qz88f Qz7e Qz2f5 Qz435 Qz2f4 Qz5dc Qz5da Qz31a Qz31b Qz319 Qz40a Qz316 Qz1ad Qz31f Qz1a2 ProtectedGlobal Qz2b7 Qz191 Qz8c.
Import extra.
Import Parameters.
Import Qz890 Qz434 Qz432 Qz72 Qz5f Qz433 Qz431 Qz1d Qz7 Qza Qz1a2.
Definition mpt_ssz_start:=discard "ssz_init" [].
Import Qz74c.
Import Qz160b.
Import Qz160c Qz4.
Import Qz1 Qz19d Qz160d Qz160a Qz684 Qz1a3 Qz50.
Local Abbreviation opcode:=(function_body guestFn_op_sstore).
Definition binds_storage_key(p:prog 64):=match p with Dec k One(Var Global g)_=>bool_decide(k=strlit "key") &&bool_decide(g=evm_key_name)|_=>false end.
Definition key_bound_code:=match normal_tail_target binds_storage_key [] opcode with Some(Dec _ _ _ q)=>q|_=>Skip end.
Definition storage_call_mark(p:prog 64):=match p with Seq(Call _ f _) _=>bool_decide(f=strlit "set_storage")|_=>false end.
Definition storage_actual_args: list(exp 64):=[Var Local(strlit "target");Var Local(strlit "key");Var Local(strlit "new_value")].
Definition storage_call_tail:=Seq(Call(Some(None,None))(strlit "set_storage")storage_actual_args)
(Seq(discard "pc_add"[panLang.Const(n2w 1)])(panLang.Return(panLang.Const(n2w 0)))).
Lemma sstore_key_check:normal_tail_target binds_storage_key [] opcode=Some(Dec(strlit "key")One(Var Global evm_key_name)key_bound_code) /\
normal_tail_target storage_call_mark [strlit "key"] key_bound_code=Some storage_call_tail /\keeps_key evm_key_name key_after_init_calls opcode=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
End Qz2162.

Module Qz2163.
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
Import Qz2132 Qz3 Qz1 Qz10c6 Qz16f1 Qz1686 Qz31f Qz7e Qz5 Qz100d.
Import Qz1684 Qz16ea Qz101c Qz213a Qz160b Qz160c Qz2162 Qz1c2b Qze5 Qz17 Qzdb.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate guest_table guestAst.

Local Abbreviation opcode:=(function_body guestFn_op_sstore).

Lemma sstore_write_entry {F}(h x:state 64 F) ev cm target kb site args p ls rt:
mapped h ->frame_record ev ->FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->
FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->w2n kb+32<=scratchStart ->
w2n cm+40<=scratchStart ->(w2n cm+40<=w2n kb \/w2n kb+32<=w2n cm+32) ->
gas_cell h ev 112=Word cm ->gas_cell h cm 32=Word target ->
lreach opcode h site x ->calls_here site(strlit "set_storage")args ->
Qz7e.entry_call x(strlit "set_storage")args p ls rt ->
p=function_body guestFn_set_storage /\
has_word(set_locals ls(dec_clock x))(strlit "addr")target /\
has_word(set_locals ls(dec_clock x))(strlit "key")kb.
Proof.
intros M Fr Ev Kb Fit Top Away Ptr Cell At Here En.
assert(T:has_word x(strlit "target")target).
{ destruct(first_mark_run original_binding (strlit "set_storage") opcode
original_phrase h x site args eq_refl At Here)as(mid & Prefix & Rest).
pose proof(sstore_target h mid ev cm target kb M Fr Ev Kb Fit Top Away Ptr Cell
(caller_path_lexical _ _ _ _ _ Prefix))as T.
unfold has_word;rewrite(lreach_lkeep (strlit "target") original_phrase _ _ _ ltac:(vm_compute;reflexivity)Rest);exact T. }
assert(K:has_word x(strlit "key")kb).
{ destruct(first_mark_run binds_storage_key (strlit "set_storage") opcode
(Dec(strlit "key")One(Var Global evm_key_name)key_bound_code) h x site args eq_refl At Here)as(mid & Prefix & Rest).
destruct evm_startup_checks as(_ & _ & Closed & _).
pose proof(proj2(lreach_keeps_key _ _ Closed _ _ _ _ (proj1 M)(proj2(proj2 sstore_key_check))
(caller_path_lexical _ _ _ _ _ Prefix)))as G.
apply lreach_dec_inv in Rest;destruct Rest as[[-> _]|(v & E & _ & Next)];[contradiction|].
change(FLOOKUP(globals mid)evm_key_name=Some v)in E;rewrite G in E;unfold evm_key_name in E;rewrite Kb in E;injection E as <-.
unfold has_word;rewrite(lreach_lkeep (strlit "key") key_bound_code _ _ _ ltac:(vm_compute;reflexivity)Next).
cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity. }
pose proof(allcalls_reach _ _ _ _ _ _ At Here)as Args.
change(List.In args [storage_actual_args])in Args;destruct Args as[<-|[]].
destruct En as(vs & A & Look & _).
unfold has_word in T,K;cbn[storage_actual_args OPT_MMAP eval]in A;rewrite T,K in A.
destruct(FLOOKUP(locals x)(strlit "new_value"))as[value|]in A;[injection A as <-|discriminate A].
assert(Fn:FLOOKUP guest_table(strlit "set_storage")=Some([(strlit "addr",One);(strlit "key",One);(strlit "value",Comb[One;One;One;One])],(function_body guestFn_set_storage,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(lreach_code _ _ _ _ (proj1 M) At),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
repeat split;reflexivity.
Qed.
End Qz2163.

Module Qz2164.
Import Base.
Import words.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Qz464 Qz10cd Qz12de Qzc7e Qz3 Qz10c6 Qz16f1 Qz12dd Qz1686 Qz31f Qz50 Qz1684 Qz5 Qz100d.
Open Scope N_scope.
Import string.
Import Ast.
Local Opaque evaluate guest_table guestAst.


Local Abbreviation opcode:=(function_body guestFn_op_sstore).
Import Qz2132 Qz2148.
Definition write_calls f:=original_calls f ||
List.existsb(fun n=>bool_decide(f=n))
(List.map strlit ["get_storage_original";"get_storage";"credit_state_gas_refund";"charge_state_gas"]).
Definition write_branch(p:prog 64):=match p with
|Seq (Call _ f _) _=>bool_decide(f=strlit "set_storage")
|_=>false end.
Definition write_phrase:=Eval vm_compute in match first_mark_before_call write_branch (strlit "set_storage")
opcode with Some p=>p|None=>Skip end.
Local Example write_checked:contextual_prefix_check sstore_leaf write_branch write_calls opcode=true.
Proof. vm_compute;reflexivity. Qed.

Theorem sstore_before_write {F}(h x:state 64 F)(P:state 64 F->Prop)site args:
code h=guest_table ->P(state_frame h) ->
(forall p,sstore_leaf p=true ->lexical_frame opcode h P p) ->
lexical_frame_calls opcode h P write_calls ->
lreach opcode h site x ->calls_here site(strlit "set_storage")args ->
P(state_frame x).
Proof.
intros C Init Leaf Calls At Here.
destruct(first_mark_run write_branch (strlit "set_storage") opcode
write_phrase h x site args eq_refl At Here)as(mid & Prefix & Rest).
pose proof(lexical_prefix_state_frame _ h P sstore_leaf write_branch write_calls _ _ _ _ C
Leaf Calls Prefix write_checked (lr0 _ _) Init)as Ready.
unfold write_phrase in Rest.
apply lreach_seq_inv in Rest;destruct Rest as[[-> _]|[Branch|(z & _ & Later)]].
- contradiction.
- destruct(call_leaf _ _ _ _ _ Branch)as(_ & ->);exact Ready.
- exfalso;refine(ncall_reach _ _ _ _ _ _ _ Later Here);vm_compute;reflexivity.
Qed.
End Qz2164.

Module Qz2165.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qz2164 Qz1d6f Qz2132 Qz2148 Qz214a Qz2149 Qz109f Qz3 Qz352 Qze5 Qz2bf Qz45f Qz1c2b Qz17 Qz946 Qz2ff Qz31f Qz7e Qz50 Qz1233 Qz5 Qz100d.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation opcode:=(function_body guestFn_op_sstore).

Theorem sstore_write_flow {F}(h t:state 64 F) ev (P:state 64 F->Prop) r lower site0 x0 args0:
mapped h ->FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->frame_record ev ->
(forall x y,state_frame y=state_frame x ->P x ->P y) ->
(forall x y,mapped x ->operand_heap x y ->P x ->P y) ->
(forall site f args x body ls rt v z,
(prefix_call f=true \/ f=strlit "warm_storage_key" \/ f=strlit "get_storage_original" \/f=strlit "get_storage") ->
lreach opcode h site x ->calls_here site f args ->P x ->
Qz7e.entry_call x f args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->P z) ->
P h ->evaluate(opcode,h)=(r,t) ->lower<=clock t ->
lreach opcode h site0 x0 ->calls_here site0(strlit "set_storage")args0 ->P x0.
Proof.
intros M Ev Fr Frame Move Write Init Run Time At Here.
assert(Active:forall q x,lreach opcode h q x ->FLOOKUP(globals x)(strlit "ev")=Some(ValWord ev)).
{ intros q x L;exact(eq_trans(proj2(lreach_keeps_key _ _ (proj1 active_writer_table) _ _ _ _ (proj1 M) sstore_active L))Ev). }
apply(Frame (state_frame x0) x0 eq_refl).
refine(sstore_before_write h x0 P site0 args0 (proj1 M) (Frame h (state_frame h) eq_refl Init) _ _ At Here).
- intros q Check x z o L Body Normal Px.
assert(Flow:launch_flow o).
{ destruct o as[res|];[destruct res|];try exact Logic.I;try contradiction;
destruct q;cbn[sstore_leaf Qz1233.neutral_statement]in Check;try discriminate Check;
rewrite evaluate_eqn in Body;cbn[evaluate_body]in Body;repeat match type of Body with context[match ?x with _=>_ end]=>destruct x end;discriminate. }
exact(Frame z (state_frame z) eq_refl (Move x z(path_mapped _ _ _ _ M(lreach_reached _ _ _ _ L))
(sstore_leaf_heap h x z ev q o (proj1 M)(Active q x L)Fr Check L Body Flow)(Frame (state_frame x) x eq_refl Px))).
- intros site x f args body ls rt L Call Check En z v Body Pre.
apply(Frame z (state_frame z) eq_refl).
pose proof(Frame (state_frame x) x eq_refl Pre)as Px.
pose proof(lreach_reached _ _ _ _ L)as Visit.
pose proof(path_mapped _ _ _ _ M Visit)as Mx.
pose proof(enter_observed_call _ _ _ _ _ _ _ _ _ Visit Call En)as Enter.
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ Enter Run Body)as Bound.
assert(Cases: (prefix_call f=true \/ f=strlit "warm_storage_key" \/ f=strlit "get_storage_original" \/f=strlit "get_storage") \/
member_name (List.map strlit ["stack_pop";"charge_gas";"pc_add";"credit_state_gas_refund";"charge_state_gas"]) f=true).
{ unfold write_calls,original_calls in Check;repeat rewrite orb_true_iff in Check.
destruct Check as[[A|B]|C];[left;now left|apply bool_decide_spec in B;left;right;now left|].
apply List.existsb_exists in C;destruct C as(n & In & E);apply bool_decide_spec in E;subst f.
destruct In as[<-|[<-|[<-|[<-|[]]]]];[left;auto|left;auto|right;reflexivity|right;reflexivity]. }
destruct Cases as[Ok|Gas].
+ exact(Write site f args x body ls rt v z Ok L Call Px En Body ltac:(lia)).
+ exact(Move x z Mx (sstore_frame_call x z ev f args body ls rt _ Mx Fr (Active site x L) Gas En Body Logic.I) Px).
Qed.
End Qz2165.

Module Qz2166.
Import Qz9e3 Qz891 Qz9fd Qz1aa1.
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
Import Qz2147 Qz1ef2 Qz1ef1 Qz1cc4 Qz1efd Qz1f3a Qz1f40 Qz1d6f Qz1efc Qz20fd Qz1a55 Qz1a6b Qz1f15 Qz1f39 Qz2135 Qz214a Qz2136 Qz213d Qz2146 Qz215f Qz2160 Qz2139 Qz1d6e Qz1f1f Qz1f1c Qz2165 Qzc62 Qzd62 Qzdb Qz3 Qzf16 Qz352 Qz1710 Qz436 Qz1a85 Qze5 Qz1688 Qzd57 Qz1c2b Qzf1e Qz17 Qzdfe Qz1aa8 Qz2ff Qz60f Qz31f Qz7e Qz12f9 Qz115a Qz1a3 Qz5 Qz100d Qz1d Qz9ec Qz6b7 Qz1830 Qz4b.
Import Qz20fc Qz162.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.


Local Abbreviation opcode:=(function_body guestFn_op_sstore).
Local Abbreviation original:=(function_body guestFn_get_storage_original).

Theorem write_site_layout input ctxt s0 k lower sys head h t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b ws cache cm target r site0 x0 args0:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let R:=fun s L=>floored_rows s bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo L in
mapped start ->reached Qz1d.entry_call start main sys ->reached main sys (function_body guestFn_op_sstore) h ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
w2n sponge_frontier<=w2n pl ->input_nibble_order start pl ->witness_cache_after_workspaces start ws ->
linked_driver_memory h bs pl rows n bo arr tx log builder msg fence first ev a b ->
FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->frame_record ev ->
FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->FLOOKUP(globals head)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n pl ->
storage_key_order bs tx ->w2n pl+64<=w2n bs ->w2n(block_key_address bs)+64<=w2n log ->
w2n log+journal_bytes<=w2n tx ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->
(forall q u,lreach(function_body guestFn_op_sstore)h q u ->FLOOKUP(globals u)sk_key=Some(ValWord(block_key_address bs))) ->
w2n cm+40<=scratchStart ->(w2n cm+40<=w2n kb \/w2n kb+32<=w2n cm+32) ->
gas_cell h ev 112=Word cm ->gas_cell h cm 32=Word target ->account_block_key h bs target ->
cache_prefix h ws cache kb bs pl rows n bo arr tx log builder msg fence first ->
storage_cache_gap bs pl bo tx log msg fence items cache ->
FLOOKUP(globals head)nibble_key=FLOOKUP(globals(startup_mpt_state start))nibble_key ->
apart_from (storage_input_prefix pl) cache ->
(w2n target+20<=w2n bs \/ (w2n heap_limit<=w2n target /\ w2n target+20<=dimword 64)) ->
w2n pl+64<=w2n ws ->cache_placed h ws bs ->cache_locations pl bs msg cache ->
G h ->R h items ->
read_indexes h bs tx ->evaluate(opcode,h)=(r,t) ->lower<=clock t ->
lreach opcode h site0 x0 ->calls_here site0(strlit "set_storage")args0 ->G x0 /\R x0 items /\read_indexes x0 bs tx /\
cache_placed x0 ws bs /\exists next,
cache_prefix x0 ws next kb bs pl rows n bo arr tx log builder msg fence first /\
storage_cache_gap bs pl bo tx log msg fence items next /\cache_locations pl bs msg next /\(forall base,heap_ptr_at h base ->cache_carry base cache next).
Proof.
intros D start main builder G R Map Sys Hit U P Sponge Nib Work Links Ev Fr Kb KeyHead K88 Kpl Order PL Gap After O BA Low All
Top Away Ptr Cell Key Cache Sep HeadNib InputGap Position PW Ph Loc Gh Rh Ih Run Time At0 Here0.
pose proof(path_mapped _ _ _ _ Map(reached_trans _ _ _ _ _ _ Sys Hit))as M.
assert(Before:w2n bs+80<=w2n log)by(destruct Order;lia).
assert(Forest:exists beg last,88<=beg /\block_witness_forest h ws bs beg last).
{ pose proof(proj1 Links)as(hp & _ & _ & _ & Hp & _ & Limit & BT & TF & FM & MF & FH & Bs & _).
pose proof(proj1 Cache)as(_ & _ & _ & _ & _ & W & _).
destruct Ph as(beg & last & Min & tab & bound & kinds & live & child & _ & _ & _ & Graph).
exists beg,last;split;[exact Min|].
refine(forest_graph_frame h h ws bs beg last bound kinds live child Graph Bs _ W (fun _ _=>eq_refl)).
exists hp;split;[exact Hp|lia]. }
set(C:=fun u:state 64 HostMemory=>cache_placed u ws bs /\exists next,
cache_prefix u ws next kb bs pl rows n bo arr tx log builder msg fence first /\
storage_cache_gap bs pl bo tx log msg fence items next /\cache_locations pl bs msg next /\(forall base,heap_ptr_at h base ->cache_carry base cache next)).
set(Inv:=fun u=>G u /\R u items /\read_indexes u bs tx /\C u).
assert(LimBs:w2n bs<=scratchStart).
{ pose proof(proj1 Links)as(hp & _ & _ & _ & _ & _ & Lim & BT & TF & FM & MF & FH & _).
change(w2n heap_limit)with scratchStart in Lim;lia. }

refine(sstore_write_flow h t ev Inv r lower site0 x0 args0 M Ev Fr _ _ _ (conj Gh(conj Rh(conj Ih(conj Ph(ex_intro _ cache(conj Cache(conj Sep (conj Loc (fun _ _ _ Clear _=>Clear))))))))) Run Time At0 Here0).
- intros x y Eq (Gx & Rx & Ix & Px & row & Cx & Sx).
exact(conj(beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x y Eq Gx)
(conj(rows_frame_step x y bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After Eq Rx)
(conj (read_indexes_state_frame x y bs tx Eq Ix)
(conj (cache_placed_eq x y ws bs Eq Px) (ex_intro _ row(conj
(cache_frame_eq x y ws row kb bs pl rows n bo arr tx log builder msg fence first Eq Cx) Sx)))))).
- intros x y Mx Op (Gx & Rx & Ix & Px & row & Cx & Sx).
split;[exact(catalog_operand head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x y Mx Op Gx)|].
split;[exact(operand_rows x y bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After Op Rx)|].
destruct Op as(Gl & Dm & B & W).
split.
2:{ split.
- apply(cache_placed_slab x y ws bs row kb pl rows n bo arr tx log builder msg fence first Cx Px);intros;apply W;lia.
- exists row;split;[|exact Sx].
refine(cache_prefix_data ws row kb bs pl rows n bo arr tx log builder msg fence first x y _ _ Dm B W Cx);
intros;now rewrite Gl. }
exact(storage_buffer_indexes x y bs pl rows n bo arr tx log builder msg fence first kb
(mark_message bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop head x Gx)
Ix ltac:(lia) Order Gl Dm B (or_introl W)).
- intros site f args x p ls rt v z Split At Here (Gx & Rx & Ix & Px & row & Cx & Sx) En Body Bound.
assert(Keep:(G z /\ R z items) /\(read_indexes x bs tx ->read_indexes z bs tx) ->C z ->Inv z)
by(intros ((A & B) & F) Cz;exact(conj A(conj B(conj (F Ix) Cz)))).
destruct Split as[Allowed|[->|[->| ->]]].
+ {
pose proof(proj1 Links)as(hp & _ & _ & _ & _ & _ & Lim & BT & TF & FM & MF & FH & _).
assert(Fit:w2n kb+32<=scratchStart)by(change(w2n heap_limit)with scratchStart in Lim;lia).
pose proof(eq_trans(proj2(lreach_keeps_key _ _ (proj1 active_writer_table) _ _ _ _ (proj1 M) sstore_active At))Ev)as Ex.
destruct(prefix_effect h x z ev kb bs site f args p ls rt v M Kb Fit ltac:(pose proof(w2n_lt log);lia)
At Here Allowed En Body Ex (All site x At))as(Gl & Eff).
pose proof(path_mapped _ _ _ _ M(lreach_reached _ _ _ _ At))as Mx.
destruct(evaluate_invariants _ _ _ _ Body)as(Dom & _ & Byte & _).
destruct(sload_buffer_step head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x z
prior kbuf address lo items kb Mx Gx Rx KeyHead K88 Kpl Order PL Gap After O BA Low Gl Dom Byte)as(Gz & Rz & _ & CacheZ).
- destruct Eff as[S|W];[left|now right].
intros ptr H;apply S;intro Bad;pose proof(stack_cells_high ev ptr Fr Bad);lia.
- split;[exact Gz|split;[exact Rz|split]].
2:{ split;[|exists row;exact(conj(CacheZ ws row Cx)Sx)].
apply(cache_placed_slab x z ws bs row kb pl rows n bo arr tx log builder msg fence first Cx Px).
intros a0 L0 H0;destruct Eff as[S|[W|W]].
- apply S;intro Bad;pose proof(stack_cells_high ev a0 Fr Bad);lia.
- apply W;right;lia.
- apply W;left;destruct Order;lia. }
refine(storage_buffer_indexes x z bs pl rows n bo arr tx log builder msg fence first kb
(mark_message bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop head x Gx)
Ix ltac:(lia) Order Gl Dom Byte _).
destruct Eff as[S|W];[left|now right].
intros ptr H;apply S;intro Bad;pose proof(stack_cells_high ev ptr Fr Bad);lia. }
+ destruct(proj2(sstore_prelude_sites head h bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b ws cache M Links Ev Fr Kb KeyHead K88 Kpl (All _ _ (lr0 _ _))
Order PL Gap After O BA Low All Gh Rh Cache) x site args p ls rt v z At Here En Body)as(Post & Iwarm & c & d & _ & (fl & Car) & L).
apply(Keep (conj Post Iwarm)).
pose proof(path_mapped _ _ _ _ M(lreach_reached _ _ _ _ At))as Mx.
pose proof(eq_trans(proj2(lreach_keeps_key _ _ (proj1 active_writer_table) _ _ _ _ (proj1 M) sstore_active At))Ev)as Ex.
pose proof(Qz1688.lookup_body _ _ _ _ _ _ _ _ _ (proj1 Mx) En wsk2_lookup)as ->.
set(e:=set_locals ls(dec_clock x))in *.
destruct(storage_warm_preserves head e z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
ev fl c d prior kbuf address lo items v Mx Fr Ex (All site x At) (child_access_rows_frame x e fl ev c d eq_refl Car) L
Order PL Gap After O BA Low (beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x e eq_refl Gx)
(rows_frame_step x e bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After eq_refl Rx) Body)
as(Wz & _ & _ & _ & Cz).
split.
* apply(cache_placed_slab x z ws bs row kb pl rows n bo arr tx log builder msg fence first Cx Px).
intros;apply Wz;lia || assumption.
* exists row;split;[|exact Sx].
exact(Cz ws row kb(cache_frame_eq x e ws row kb bs pl rows n bo arr tx log builder msg fence first eq_refl Cx)).
+ apply Keep.
* exact(beacon_sstore_original input ctxt s0 k lower sys head h x z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b ws cache cm target site args p ls rt v D Map Sys Hit U P Sponge Nib Work Links Ev Fr Kb K88 Kpl Order PL Gap After O BA Low All
Top Away Ptr Cell Key Cache Sep HeadNib KeyHead InputGap Gh Rh At Here En Body Bound).
* exact(sstore_placed_original input ctxt s0 k lower sys head h x z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b ws cache cm target site args p ls rt v D Map Sys Hit U P Sponge Nib Work Links Ev Fr Kb KeyHead K88 Kpl Order PL Gap After O BA Low All
Top Away Ptr Cell Key Cache Sep PW Ph Loc Gh Rh At Here En Body Bound).
+ apply Keep.
2:{ exact(sstore_placed_reads input ctxt s0 k lower sys head h x z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b ws cache cm target site args p ls rt v D Map Sys Hit U P Sponge Nib Work Links Ev Fr Kb KeyHead K88 Kpl Order PL Gap After O BA Low All
Top Away Ptr Cell Key Cache Sep HeadNib InputGap PW Ph Loc Position Gh Rh At Here En Body Bound Ix). }
destruct(beacon_sstore_owned input ctxt s0 k lower sys head h x z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b ws cache cm target site args p ls rt v D Map Sys Hit U P Sponge Nib Work Links Ev Fr Kb K88 Kpl Order PL Gap After O BA Low All
Top Away Ptr Cell Key Cache Sep HeadNib KeyHead InputGap Position ltac:(lia) Forest Gh Rh At Here En Body Bound)as(Post & CurIx & _);exact(conj Post CurIx).
Qed.
End Qz2166.

Module Qz2167.
Import Qz9fd Qz1aa1.
Import Qz9e3 Qz891.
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
Import Qz214b Qz1ef2 Qz1ef1 Qz1cc4 Qz1efd Qz1f3a Qz1f40 Qz1d6f Qz20fd Qz1a55 Qz1a6b Qz215d Qz1f15 Qz1f39 Qz2132 Qz2133 Qz2135 Qz214a Qz2136 Qz213d Qz2146 Qz215f Qz2160 Qz2139 Qz2161 Qz2163 Qz1d6e Qz1f1f Qz1f1c Qz2166 Qz109f Qzc62 Qzd62 Qzdb Qz3 Qzf16 Qz352 Qz1710 Qz436 Qz1a85 Qze5 Qz1688 Qzd57 Qz45b Qz1c2b Qzf1e Qz17 Qzdfe Qz1aa8 Qz2ff Qz60f Qz7e Qz12f9 Qz115a Qz50 Qz1a3 Qz5 Qz100d Qz1d Qz9ec Qz6b7 Qz1830 Qz4b.
Import Qz20fc Qz162.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.


Local Abbreviation opcode:=(function_body guestFn_op_sstore).
Local Abbreviation original:=(function_body guestFn_get_storage_original).

Theorem sstore_placed_exit input ctxt s0 k lower sys head h t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior address lo items ev kb a b ws cache cm target r:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let R:=fun s L=>floored_rows s bs pl rows n bo arr tx prior log (n2w 0) address builder msg fence first lo L in
mapped start ->reached Qz1d.entry_call start main sys ->reached main sys (function_body guestFn_op_sstore) h ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
w2n sponge_frontier<=w2n pl ->input_nibble_order start pl ->FLOOKUP(globals head)nibble_key=FLOOKUP(globals(startup_mpt_state start))nibble_key ->witness_cache_after_workspaces start ws ->
linked_driver_memory h bs pl rows n bo arr tx log builder msg fence first ev a b ->
FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->frame_record ev ->
FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->FLOOKUP(globals head)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n pl ->
storage_key_order bs tx ->w2n pl+64<=w2n bs ->w2n(block_key_address bs)+64<=w2n log ->
w2n log+journal_bytes<=w2n tx ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->
(forall q u,lreach(function_body guestFn_op_sstore)h q u ->FLOOKUP(globals u)sk_key=Some(ValWord(block_key_address bs))) ->
w2n cm+40<=scratchStart ->(w2n cm+40<=w2n kb \/w2n kb+32<=w2n cm+32) ->
gas_cell h ev 112=Word cm ->gas_cell h cm 32=Word target ->account_block_key h bs target ->
cache_prefix h ws cache kb bs pl rows n bo arr tx log builder msg fence first ->
storage_cache_gap bs pl bo tx log msg fence items cache ->
FLOOKUP(globals head)nibble_key=FLOOKUP(globals(startup_mpt_state start))nibble_key ->
apart_from (storage_input_prefix pl) cache ->
w2n target+20<=w2n bs ->w2n log+journal_bytes<=w2n bo ->w2n log+journal_bytes<=floor ->
w2n tx+72<=w2n address ->w2n msg+176<=lo ->lo<=w2n stop ->
w2n pl+64<=w2n ws ->cache_placed h ws bs ->cache_locations pl bs msg cache ->
G h ->R h items ->
read_indexes h bs tx ->evaluate(opcode,h)=(r,t) ->finish_or_error r ->lower<=clock t ->
G t /\exists L,R t L /\cache_placed t ws bs /\exists next,
cache_prefix t ws next kb bs pl rows n bo arr tx log builder msg fence first /\
storage_cache_gap bs pl bo tx log msg fence L next /\cache_locations pl bs msg next /\(forall base,heap_ptr_at h base ->cache_carry base cache next).
Proof.
intros D start main builder G R Map Sys Hit U P Sponge Nib OriginHead Work Links Ev Fr Kb KeyHead K88 Kpl Order PL Gap After O BA Low All
Top Away Ptr Cell Key Cache Sep HeadNib InputGap Target LB LF Older Above Packet PW Ph Loc Gh Rh Ih Run Good Time.
assert(Position:w2n target+20<=w2n bs \/ (w2n heap_limit<=w2n target /\ w2n target+20<=dimword 64))by now left.
pose proof(path_mapped _ _ _ _ Map(reached_trans _ _ _ _ _ _ Sys Hit))as M.
assert(Before:w2n bs+80<=w2n log)by(destruct Order;lia).
assert(Forest:exists beg last,88<=beg /\block_witness_forest h ws bs beg last).
{ pose proof(proj1 Links)as(hp & _ & _ & _ & Hp & _ & Limit & BT & TF & FM & MF & FH & Bs & _).
pose proof(proj1 Cache)as(_ & _ & _ & _ & _ & W & _).
destruct Ph as(beg & last & Min & tab & bound & kinds & live & child & _ & _ & _ & Graph).
exists beg,last;split;[exact Min|].
refine(forest_graph_frame h h ws bs beg last bound kinds live child Graph Bs _ W (fun _ _=>eq_refl)).
exists hp;split;[exact Hp|lia]. }
set(C:=fun (u:state 64 HostMemory) L=>cache_placed u ws bs /\exists next,
cache_prefix u ws next kb bs pl rows n bo arr tx log builder msg fence first /\
storage_cache_gap bs pl bo tx log msg fence L next /\cache_locations pl bs msg next /\(forall base,heap_ptr_at h base ->cache_carry base cache next)).
set(Inv:=fun u=>G u /\exists L,R u L /\C u L).
assert(LimBs:w2n bs<=scratchStart).
{ pose proof(proj1 Links)as(hp & _ & _ & _ & _ & _ & Lim & BT & TF & FM & MF & FH & _).
change(w2n heap_limit)with scratchStart in Lim;lia. }

refine(sstore_flow h t ev Inv r lower M Ev Fr _ _ (conj Gh(ex_intro _ items(conj Rh(conj Ph(ex_intro _ cache(conj Cache(conj Sep (conj Loc (fun _ _ _ Clear _=>Clear))))))))) Run Good Time).
- intros x y Mx Op (Gx & L & Rx & Px & row & Cx & Sx).
split;[exact(catalog_operand head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x y Mx Op Gx)|].
exists L;split;[exact(operand_rows x y bs pl rows n bo arr tx prior log (n2w 0) address builder msg fence first lo L Before After Op Rx)|].
destruct Op as(Gl & Dm & B & W).
split.
+ apply(cache_placed_slab x y ws bs row kb pl rows n bo arr tx log builder msg fence first Cx Px);intros;apply W;lia.
+ exists row;split;[|exact Sx].
refine(cache_prefix_data ws row kb bs pl rows n bo arr tx log builder msg fence first x y _ _ Dm B W Cx);
intros;now rewrite Gl.
- intros site f args x p ls rt v z In At Here (Gx & L & Rx & Px & row & Cx & Sx) En Body Bound.
assert(Keep:(G z /\ R z items) /\(read_indexes x bs tx ->read_indexes z bs tx) ->C z items ->Inv z)
by(intros ((A & B) & _) Cz;exact(conj A(ex_intro _ items(conj B Cz)))).
cbn[sstore_writers List.map List.In]in In.
assert(Split:prefix_call f=true \/ f=strlit "warm_storage_key" \/ f=strlit "get_storage_original" \/ f=strlit "get_storage" \/ f=strlit "set_storage").
{ destruct In as[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]];[left;reflexivity|left;reflexivity| | | | ];right;auto. }
destruct Split as[Allowed|[->|[->|[->| ->]]]].
+ {
pose proof(proj1 Links)as(hp & _ & _ & _ & _ & _ & Lim & BT & TF & FM & MF & FH & _).
assert(Fit:w2n kb+32<=scratchStart)by(change(w2n heap_limit)with scratchStart in Lim;lia).
pose proof(eq_trans(proj2(lreach_keeps_key _ _ (proj1 active_writer_table) _ _ _ _ (proj1 M) sstore_active At))Ev)as Ex.
destruct(prefix_effect h x z ev kb bs site f args p ls rt v M Kb Fit ltac:(pose proof(w2n_lt log);lia)
At Here Allowed En Body Ex (All site x At))as(Gl & Eff).
pose proof(path_mapped _ _ _ _ M(lreach_reached _ _ _ _ At))as Mx.
destruct(evaluate_invariants _ _ _ _ Body)as(Dom & _ & Byte & _).
destruct(sload_buffer_step head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x z
prior (n2w 0) address lo L kb Mx Gx Rx KeyHead K88 Kpl Order PL Gap After O BA Low Gl Dom Byte)as(Gz & Rz & _ & CacheZ).
- destruct Eff as[S|W];[left|now right].
intros ptr H;apply S;intro Bad;pose proof(stack_cells_high ev ptr Fr Bad);lia.
- split;[exact Gz|exists L;split;[exact Rz|split;[|exists row;exact(conj(CacheZ ws row Cx)Sx)]]].
apply(cache_placed_slab x z ws bs row kb pl rows n bo arr tx log builder msg fence first Cx Px).
intros a0 L0 H0;destruct Eff as[S|[W|W]].
+ apply S;intro Bad;pose proof(stack_cells_high ev a0 Fr Bad);lia.
+ apply W;right;lia.
+ apply W;left;destruct Order;lia. }

+ destruct(proj2(sstore_prelude_sites head h bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior (n2w 0) address lo items ev kb a b ws cache M Links Ev Fr Kb KeyHead K88 Kpl (All _ _ (lr0 _ _))
Order PL Gap After O BA Low All Gh Rh Cache) x site args p ls rt v z At Here En Body)as(Post & Iwarm & c & d & _ & (fl & Car) & ML).

pose proof(path_mapped _ _ _ _ M(lreach_reached _ _ _ _ At))as Mx.
pose proof(eq_trans(proj2(lreach_keeps_key _ _ (proj1 active_writer_table) _ _ _ _ (proj1 M) sstore_active At))Ev)as Ex.
pose proof(Qz1688.lookup_body _ _ _ _ _ _ _ _ _ (proj1 Mx) En wsk2_lookup)as ->.
set(e:=set_locals ls(dec_clock x))in *.
destruct(storage_warm_preserves head e z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
ev fl c d prior (n2w 0) address lo L v Mx Fr Ex (All site x At) (child_access_rows_frame x e fl ev c d eq_refl Car) ML
Order PL Gap After O BA Low (beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x e eq_refl Gx)
(rows_frame_step x e bs pl rows n bo arr tx prior log (n2w 0) address builder msg fence first lo L Before After eq_refl Rx) Body)
as(Wz & Gz & Rz & _ & Cz).
split;[exact Gz|exists L;split;[exact Rz|split]].
* apply(cache_placed_slab x z ws bs row kb pl rows n bo arr tx log builder msg fence first Cx Px).
intros;apply Wz;lia || assumption.
* exists row;split;[|exact Sx].
exact(Cz ws row kb(cache_frame_eq x e ws row kb bs pl rows n bo arr tx log builder msg fence first eq_refl Cx)).
+ apply Keep.
* exact(beacon_sstore_original input ctxt s0 k lower sys head h x z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior (n2w 0) address lo items ev kb a b ws cache cm target site args p ls rt v D Map Sys Hit U P Sponge Nib Work Links Ev Fr Kb K88 Kpl Order PL Gap After O BA Low All
Top Away Ptr Cell Key Cache Sep HeadNib KeyHead InputGap Gh Rh At Here En Body Bound).
* exact(sstore_placed_original input ctxt s0 k lower sys head h x z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior (n2w 0) address lo items ev kb a b ws cache cm target site args p ls rt v D Map Sys Hit U P Sponge Nib Work Links Ev Fr Kb KeyHead K88 Kpl Order PL Gap After O BA Low All
Top Away Ptr Cell Key Cache Sep PW Ph Loc Gh Rh At Here En Body Bound).
+ assert(Ix:read_indexes x bs tx).
{ destruct(sstore_current_site h x site args At Here)as(_ & u & op & ol & ort & value & end0 & Visit & Called & Enter & Read & Resume).
assert(Close:state_frame x=state_frame end0)by(rewrite Resume;reflexivity).
assert(Tz:lower<=clock end0).
{ pose proof(evaluate_clock _ _ _ _ Body)as Le;change(clock z<=clock(dec_clock x))in Le.
assert(Sm:clock(dec_clock x)<=clock x)by(change(clock x-1<=clock x);lia).
assert(Eq:clock x=clock end0)by(rewrite Resume;reflexivity);lia. }
destruct(before_original_indexes head h bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior (n2w 0) address lo items ev kb a b ws cache original_phrase u read_args M Links Ev Fr Kb KeyHead K88 Kpl Order PL Gap After O BA Low All Cache Gh Rh Ih Visit Called)as(_ & _ & Iu).
apply(read_indexes_state_frame end0 x bs tx Close).
exact(proj2(beacon_sstore_original input ctxt s0 k lower sys head h u end0 bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior (n2w 0) address lo items ev kb a b ws cache cm target original_phrase read_args op ol ort value
D Map Sys Hit U P Sponge Nib Work Links Ev Fr Kb K88 Kpl Order PL Gap After O BA Low All Top Away Ptr Cell Key Cache Sep HeadNib KeyHead InputGap Gh Rh Visit Called Enter Read Tz) Iu). }
apply Keep.
2:{ exact(sstore_placed_reads input ctxt s0 k lower sys head h x z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior (n2w 0) address lo items ev kb a b ws cache cm target site args p ls rt v D Map Sys Hit U P Sponge Nib Work Links Ev Fr Kb KeyHead K88 Kpl Order PL Gap After O BA Low All
Top Away Ptr Cell Key Cache Sep HeadNib InputGap PW Ph Loc Position Gh Rh At Here En Body Bound Ix). }
destruct(beacon_sstore_owned input ctxt s0 k lower sys head h x z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior (n2w 0) address lo items ev kb a b ws cache cm target site args p ls rt v D Map Sys Hit U P Sponge Nib Work Links Ev Fr Kb K88 Kpl Order PL Gap After O BA Low All
Top Away Ptr Cell Key Cache Sep HeadNib KeyHead InputGap Position ltac:(lia) Forest Gh Rh At Here En Body Bound)as(Post & CurIx & _);exact(conj Post CurIx).
+ pose proof(proj1 Links)as(hp & _ & _ & _ & _ & _ & Lim & BT & TF & FM & MF & FH & _).
assert(Fit:w2n kb+32<=scratchStart)by(change(w2n heap_limit)with scratchStart in Lim;lia).
destruct(sstore_write_entry h x ev cm target kb site args p ls rt M Fr Ev Kb Fit Top Away Ptr Cell At Here En)
as(-> & Addr & KeyArg).
set(y:=set_locals ls(dec_clock x))in *.
destruct(write_site_layout input ctxt s0 k lower sys head h t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior (n2w 0) address lo items ev kb a b ws cache cm target r site x args D Map Sys Hit U P Sponge Nib Work Links Ev Fr Kb KeyHead K88 Kpl Order PL Gap After O BA Low All
Top Away Ptr Cell Key Cache Sep HeadNib InputGap Position PW Ph Loc Gh Rh Ih Run Time At Here)as(_ & R0 & Ix & P0 & q & C0 & S0 & Loc0).
pose proof(enter_observed_call _ _ _ _ _ _ _ _ _ (lreach_reached _ _ _ _ At) Here En)as Site.
pose proof(rows_frame_step x y bs pl rows n bo arr tx prior log (n2w 0) address builder msg fence first lo items Before After eq_refl R0)as Ry.
destruct(set_storage_low_layout input ctxt s0 k lower sys head y z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first prior kb address lo items target v ws q
D Map Sys (reached_trans _ _ _ _ _ _ Hit Site) U P
(beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x y eq_refl Gx)
(storage_buffer_rows y bs pl rows n bo arr tx prior log (n2w 0) kb address builder msg fence first lo items ltac:(lia) Ry)
PL Before After LB BA LF Sponge Nib OriginHead (read_indexes_state_frame x y bs tx eq_refl Ix) Target Addr KeyArg Work
(cache_placed_eq x y ws bs eq_refl P0) (cache_frame_eq x y ws q kb bs pl rows n bo arr tx log builder msg fence first eq_refl C0)
S0 Kpl Older Above Packet Body Bound)as(Gz & next & Wz & Pz & Cz & Sz).
split;[exact Gz|exists next;split;[|exact(conj Pz(ex_intro _ q(conj Cz(conj Sz Loc0))))]].
refine(storage_buffer_rows z bs pl rows n bo arr tx prior log kb (n2w 0) address builder msg fence first lo next _ Wz).
change(w2n (n2w 0:word 64))with 0;lia.
Qed.
End Qz2167.

Module Qz2168.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qz1d6f Qz3 Qz2a5 Qz16f5 Qze5 Qz2bf Qz1688 Qz45b Qz1ca7 Qz17 Qzed4 Qz48b Qz7e Qz5 Qz13e9.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate guest_table guestAst.

Import Qz2149 Qzef9 Qzedb Qzede Qzedf Qzdb Qz46 Qzd8a Qz2b2.
Lemma sstore_stack_cells_keep {F}(x z:state 64 F) ev rec:
globals z=globals x ->
(forall i,List.In i [8;16;232] ->gas_cell z ev i=gas_cell x ev i) ->
startup_stack x ev rec ->startup_stack z ev rec.
Proof.
intros G W (E & R & B & b & sp & cap & fp & top & Ptr & Sp & Cap & Rest).
split;[unfold active_child;now rewrite G|split;[now rewrite G|split;[unfold empty_word;now rewrite G|]]].
exists b,sp,cap,fp,top;rewrite !W by(cbn;auto);rewrite G;auto 8.
Qed.

Lemma sstore_frame_stack {F}(x z:state 64 F) ev rec f args p ls rt r:
mapped x ->frame_record ev ->startup_stack x ev rec ->
member_name (List.map strlit ["stack_pop";"charge_gas";"pc_add";"credit_state_gas_refund";"charge_state_gas"]) f=true ->
Qz7e.entry_call x f args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(r,z) ->
finish_or_error r ->startup_stack z ev rec.
Proof.
intros M Fr Live Name En Run Good.
pose proof Live as(Ev & Cur & Base & Pl).
pose proof(proj1 M)as C.
pose proof(proj1(sstore_frame_call x z ev f args p ls rt r M Fr Ev Name En Run Good))as G.
assert(Placed:placed_stack z ev ->startup_stack z ev rec).
{ intros P;split;[unfold active_child;now rewrite G|split;[now rewrite G|split;[unfold empty_word;now rewrite G|exact P]]]. }
assert(Far:forall j,List.In j [8;16;232] ->forall i,List.In i [64;72;192] ->(ev+n2w j)%w<>(ev+n2w i)%w).
{ destruct Fr as(_ & Hi & _);change scratchEnd with 2965299200 in Hi.
intros j J i I Eq;apply(f_equal w2n)in Eq.
cbn[List.In]in J,I;rewrite !frame_slot_offset in Eq by(change(dimword 64)with 18446744073709551616;lia);lia. }
apply member_name_in in Name;cbn[List.map List.In]in Name.
destruct Name as[<-|[<-|[<-|[<-|[<-|[]]]]]].
- pose proof(Qz1688.lookup_body _ _ _ _ _ _ _ _ _ C En Qz16f5.pop_lookup)as ->.
exact(Placed(stack_pop_placed(set_locals ls(dec_clock x))z ev r M Fr Ev Pl Run Good)).
- exact(Placed(slot_helper_placed x z (strlit "charge_gas") args p ls rt ev r eq_refl M Ev Pl En Run)).
- exact(Placed(slot_helper_placed x z (strlit "pc_add") args p ls rt ev r eq_refl M Ev Pl En Run)).
- pose proof(Qz1688.lookup_body _ _ _ _ _ _ _ _ _ C En credit_lookup)as ->.
destruct credit_writes_checked as(A & K & W).
refine(sstore_stack_cells_keep x z ev rec G _ Live);intros j J.
exact(slot3_body_keep (set_locals ls(dec_clock x)) z ev _ _ r C Ev A K W credit_cw Run _(Far j J)).
- pose proof(Qz1688.lookup_body _ _ _ _ _ _ _ _ _ C En Qz1ca7.charge_lookup)as ->.
destruct state_charge_writes_checked as(A & K & W).
refine(sstore_stack_cells_keep x z ev rec G _ Live);intros j J.
exact(slot3_body_keep (set_locals ls(dec_clock x)) z ev _ _ r C Ev A K W charge_cw Run _(Far j J)).
Qed.
End Qz2168.

Module Qz2169.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.

Import Qz464 Qz2148 Qz214a Qz2168 Qz109f Qzdb Qz3 Qz46 Qze5 Qz4d Qz4c Qz2bf Qz45b Qz45f Qz195d Qz17 Qz946 Qz2ff Qz945 Qzef9 Qz31f Qz7e Qz50 Qz51 Qz1233 Qz5 Qz100d.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation opcode:=(function_body guestFn_op_sstore).

Lemma sstore_leaf_stack {F}(h x z:state 64 F) ev rec q r:
code h=guest_table ->FLOOKUP(globals x)(strlit "ev")=Some(ValWord ev) ->frame_record ev ->
sstore_leaf q=true ->lreach opcode h q x ->evaluate(q,x)=(r,z) ->launch_flow r ->startup_stack x ev rec ->startup_stack z ev rec.
Proof.
intros C Ev (Lo & Hi & _) Check At Run Flow Live.
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
apply orb_true_iff in Check as[Check|Sq].
- assert(Read:read_only(fun _=>false)q=true).
{ destruct q;cbn[neutral_statement]in Check;try discriminate Check;
cbn[Qz51.read_only Qz50.read_only];try reflexivity.
destruct v;[reflexivity|discriminate Check]. }
assert(NoCalls:@read_env F(fun _=>false))by(intros f Impossible;discriminate Impossible).
pose proof(read_only_sound _ NoCalls q Read x z r (lreach_code _ _ _ _ C At) Run)as Eq.
exact(startup_stack_data x z ev rec Eq Live).
- destruct q;try discriminate Sq.
lazymatch type of Sq with slot_write _ ?a ?e=true=>rename a into dstExp;rename e into valExp end.
pose proof Run as E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval x dstExp)as[[[dst]| |]|]eqn:A,(eval x valExp)as[v|]eqn:V;
try(injection E as <- <-;cbn in Flow;contradiction).
destruct(mem_stores _ _ _ _)eqn:St in E;try(injection E as <- <-;cbn in Flow;contradiction).
injection E as <- _.
destruct(checked_slot_word _ _ _ x ev dst v Sq Ev A V)as(i & wv & In & -> & ->).
refine(sstore_stack_cells_keep x z ev rec (proj2(store_keeps_bindings _ _ _ _ Run)) _ Live).
intros j J;unfold Qzdb.gas_cell.
apply(proj2(proj2(stored_word _ _ _ _ _ _ A V Run)));intro Eq.
destruct In as[<-|[]];change scratchEnd with 2965299200 in Hi.
apply(f_equal w2n)in Eq;cbn[List.In]in J.
rewrite !frame_slot_offset in Eq by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.

Theorem sstore_stack_flow {F}(h t:state 64 F) ev rec r lower:
mapped h ->frame_record ev ->
(forall site f args x body ls rt v z,List.In f sstore_writers ->
lreach opcode h site x ->calls_here site f args ->startup_stack x ev rec ->
Qz7e.entry_call x f args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->startup_stack z ev rec) ->
startup_stack h ev rec ->evaluate(opcode,h)=(r,t) ->finish_or_error r ->lower<=clock t ->startup_stack t ev rec.
Proof.
intros M Fr Write Init Run Good Time.
refine(mapped_lexical_check opcode h (fun u=>startup_stack u ev rec) sstore_leaf sstore_calls M _ _ _ sstore_checked r t Init Run _).
- intros x y Mx Eq D B;exact(startup_stack_data x y ev rec Eq).
- intros q Check x o z L Px Body Flow.
exact(sstore_leaf_stack h x z ev rec q o (proj1 M)(proj1 Px)Fr Check L Body Flow Px).
- intros site f args Check Here x body ls rt o z L Px En Body Flow.
pose proof(lreach_reached _ _ _ _ L)as At.
pose proof(path_mapped _ _ _ _ M At)as Mx.
unfold sstore_calls in Check;repeat rewrite orb_true_iff in Check;destruct Check as[[Read|Gas]|W].
+ destruct En as(vs & _ & Lk & _);rewrite(proj1 Mx)in Lk.
pose proof(arithmetic_reader_sound 8 f Read vs body ls rt Lk(set_locals ls(dec_clock x)) z o (proj1 Mx) Body)as Eq.
exact(startup_stack_data x z ev rec Eq Px).
+ exact(sstore_frame_stack x z ev rec f args body ls rt o Mx Fr Px Gas En Body Flow).
+ apply member_name_in in W.
pose proof((proj1(List.forallb_forall _ _))sstore_quiet f W)as Quiet.
destruct(quiet_call_finishes_as_return _ _ _ _ _ _ _ _ (proj1 Mx) Quiet En Body Flow)as(v & ->).
pose proof(enter_observed_call _ _ _ _ _ _ _ _ _ At Here En)as Enter.
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ Enter Run Body)as Bound.
exact(Write site f args x body ls rt v z W L Here Px En Body ltac:(lia)).
- destruct r;exact Good || contradiction.
Qed.
End Qz2169.

Module Qz216a.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qz2168 Qz2169 Qz1d95 Qzdb Qz3 Qz1710 Qz46 Qze5 Qz1688 Qz45b Qz17 Qza4 Qzef9 Qz31f Qz7e Qz5 Qz100d Qz9ec Qz6b7.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation opcode:=(function_body guestFn_op_sstore).

Definition storage_table_writers:=List.map strlit ["warm_storage_key";"get_storage_original";"get_storage";"set_storage"].

Theorem sstore_stack_tables {F}(h t:state 64 F) ev rec r lower kb bs:
mapped h ->frame_record ev ->
FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->
w2n kb+32<=scratchStart ->w2n(block_key_address bs)+52<=scratchStart ->
(forall q x,lreach opcode h q x ->FLOOKUP(globals x)sk_key=Some(ValWord(block_key_address bs))) ->
(forall site f args x body ls rt v z,List.In f storage_table_writers ->
lreach opcode h site x ->calls_here site f args ->startup_stack x ev rec ->
Qz7e.entry_call x f args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->startup_stack z ev rec) ->
startup_stack h ev rec ->evaluate(opcode,h)=(r,t) ->finish_or_error r ->lower<=clock t ->startup_stack t ev rec.
Proof.
intros M Fr Key Fit Room Sk Write Init Run Good Time.
refine(sstore_stack_flow h t ev rec r lower M Fr _ Init Run Good Time).
intros site f args x body ls rt v z W L Here Px En Body Bound.
assert(NoWrap:w2n(block_key_address bs)+52<=dimword 64).
{ change(dimword 64)with 18446744073709551616;change scratchStart with 2952790016 in Room;lia. }
assert(Effect:globals z=globals x /\ (unchanged_around_bytes x z(w2n kb)32 \/unchanged_around_bytes x z(w2n(block_key_address bs))52) \/ startup_stack z ev rec).
{ destruct W as[<-|[<-|I]].
- destruct(storage_key_around guestFn_op_sstore h x z site args body ls rt _ kb
(or_intror(or_introl eq_refl))(proj1 M)Key Fit L Here En Body Logic.I)as(G & Frame).
exact(or_introl(conj G(or_introl Frame))).
- pose proof(lreach_code _ _ _ _ (proj1 M)L)as C.
pose proof(Qz1688.lookup_body _ _ _ _ _ _ _ _ _ C En iwsk_lookup)as ->.
destruct(iwsk_frame(set_locals ls(dec_clock x))z v(block_key_address bs)C (Sk site x L) NoWrap Body)as(G & _ & _ & _ & Frame & _).
exact(or_introl(conj G(or_intror Frame))).
- right;exact(Write site f args x body ls rt v z I L Here Px En Body Bound). }
destruct Effect as[[G Effect]|Done];[|exact Done].
refine(sstore_stack_cells_keep x z ev rec G _ Px);intros j J.
destruct Fr as(Lo & Hi & _);change scratchEnd with 2965299200 in Hi.
assert(Off:w2n(ev+n2w j)%w=w2n ev+j).
{ apply frame_slot_offset;change(dimword 64)with 18446744073709551616;cbn[List.In]in J;lia. }
unfold gas_cell;destruct Effect as[KB|SK].
- apply KB;right;lia.
- apply SK;right;lia.
Qed.
End Qz216a.

Module Qz216b.
Import Qz9e3 Qz891 Qz9fd Qz1aa1.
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
Import Qz2147 Qz1cc4 Qz1efd Qz1d6f Qz1efc Qz1a55 Qz1a6b Qz1f15 Qz2135 Qz214a Qz2136 Qz213d Qz2146 Qz2139 Qz1d6e Qz1f1f Qz2165 Qzc62 Qzd62 Qzdb Qz3 Qz352 Qz436 Qz1a85 Qze5 Qzd57 Qz1c2b Qzf1e Qz17 Qzdfe Qz1aa8 Qz2ff Qz60f Qz31f Qz7e Qz12f9 Qz115a Qz1a3 Qz5 Qz100d Qz1d Qz9ec Qz6b7 Qz1830 Qz4b.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.


Local Abbreviation opcode:=(function_body guestFn_op_sstore).
Local Abbreviation original:=(function_body guestFn_get_storage_original).

Theorem beacon_write_indexes input ctxt s0 k lower sys head h t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b ws cache cm target r site0 x0 args0:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let R:=fun s L=>floored_rows s bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo L in
mapped start ->reached Qz1d.entry_call start main sys ->reached main sys (function_body guestFn_op_sstore) h ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
w2n sponge_frontier<=w2n pl ->input_nibble_order start pl ->witness_cache_after_workspaces start ws ->
linked_driver_memory h bs pl rows n bo arr tx log builder msg fence first ev a b ->
FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->frame_record ev ->
FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->FLOOKUP(globals head)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n pl ->
storage_key_order bs tx ->w2n pl+64<=w2n bs ->w2n(block_key_address bs)+64<=w2n log ->
w2n log+journal_bytes<=w2n tx ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->
(forall q u,lreach(function_body guestFn_op_sstore)h q u ->FLOOKUP(globals u)sk_key=Some(ValWord(block_key_address bs))) ->
w2n cm+40<=scratchStart ->(w2n cm+40<=w2n kb \/w2n kb+32<=w2n cm+32) ->
gas_cell h ev 112=Word cm ->gas_cell h cm 32=Word target ->account_block_key h bs target ->
cache_prefix h ws cache kb bs pl rows n bo arr tx log builder msg fence first ->
storage_cache_gap bs pl bo tx log msg fence items cache ->
FLOOKUP(globals head)nibble_key=FLOOKUP(globals(startup_mpt_state start))nibble_key ->
apart_from (storage_input_prefix pl) cache ->
(w2n target+20<=w2n bs \/ (w2n heap_limit<=w2n target /\ w2n target+20<=dimword 64)) ->
w2n pl<=w2n ws ->
(exists beg last,88<=beg /\block_witness_forest h ws bs beg last) ->
G h ->R h items ->
read_indexes h bs tx ->evaluate(opcode,h)=(r,t) ->lower<=clock t ->
lreach opcode h site0 x0 ->calls_here site0(strlit "set_storage")args0 ->G x0 /\R x0 items /\read_indexes x0 bs tx.
Proof.
intros D start main builder G R Map Sys Hit U P Sponge Nib Work Links Ev Fr Kb KeyHead K88 Kpl Order PL Gap After O BA Low All
Top Away Ptr Cell Key Cache Sep HeadNib InputGap Position Below Forest Gh Rh Ih Run Time At0 Here0.
pose proof(path_mapped _ _ _ _ Map(reached_trans _ _ _ _ _ _ Sys Hit))as M.
assert(Before:w2n bs+80<=w2n log)by(destruct Order;lia).
set(Inv:=fun u=>G u /\R u items /\read_indexes u bs tx).

refine(sstore_write_flow h t ev Inv r lower site0 x0 args0 M Ev Fr _ _ _ (conj Gh(conj Rh Ih)) Run Time At0 Here0).
- intros x y Eq (Gx & Rx & Ix).
exact(conj(beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x y Eq Gx)
(conj(rows_frame_step x y bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After Eq Rx)
(read_indexes_state_frame x y bs tx Eq Ix))).
- intros x y Mx Op (Gx & Rx & Ix).
split;[exact(catalog_operand head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x y Mx Op Gx)|].
split;[exact(operand_rows x y bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After Op Rx)|].
destruct Op as(Gl & Dm & B & W).
exact(storage_buffer_indexes x y bs pl rows n bo arr tx log builder msg fence first kb
(mark_message bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop head x Gx)
Ix ltac:(lia) Order Gl Dm B (or_introl W)).
- intros site f args x p ls rt v z Split At Here (Gx & Rx & Ix) En Body Bound.
assert(Keep:(G z /\ R z items) /\(read_indexes x bs tx ->read_indexes z bs tx) ->Inv z)
by(intros ((A & B) & F);exact(conj A(conj B(F Ix)))).
destruct Split as[Allowed|[->|[->| ->]]].
+ {
pose proof(proj1 Links)as(hp & _ & _ & _ & _ & _ & Lim & BT & TF & FM & MF & FH & _).
assert(Fit:w2n kb+32<=scratchStart)by(change(w2n heap_limit)with scratchStart in Lim;lia).
pose proof(eq_trans(proj2(lreach_keeps_key _ _ (proj1 active_writer_table) _ _ _ _ (proj1 M) sstore_active At))Ev)as Ex.
destruct(prefix_effect h x z ev kb bs site f args p ls rt v M Kb Fit ltac:(pose proof(w2n_lt log);lia)
At Here Allowed En Body Ex (All site x At))as(Gl & Eff).
pose proof(path_mapped _ _ _ _ M(lreach_reached _ _ _ _ At))as Mx.
destruct(evaluate_invariants _ _ _ _ Body)as(Dom & _ & Byte & _).
destruct(sload_buffer_step head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x z
prior kbuf address lo items kb Mx Gx Rx KeyHead K88 Kpl Order PL Gap After O BA Low Gl Dom Byte)as(Gz & Rz & _).
- destruct Eff as[S|W];[left|now right].
intros ptr H;apply S;intro Bad;pose proof(stack_cells_high ev ptr Fr Bad);lia.
- split;[exact Gz|split;[exact Rz|]].
refine(storage_buffer_indexes x z bs pl rows n bo arr tx log builder msg fence first kb
(mark_message bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop head x Gx)
Ix ltac:(lia) Order Gl Dom Byte _).
destruct Eff as[S|W];[left|now right].
intros ptr H;apply S;intro Bad;pose proof(stack_cells_high ev ptr Fr Bad);lia. }
+ apply Keep;destruct(proj2(sstore_prelude_sites head h bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b ws cache M Links Ev Fr Kb KeyHead K88 Kpl (All _ _ (lr0 _ _))
Order PL Gap After O BA Low All Gh Rh Cache) x site args p ls rt v z At Here En Body)as(Post & Iwarm & _);exact(conj Post Iwarm).
+ apply Keep;exact(beacon_sstore_original input ctxt s0 k lower sys head h x z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b ws cache cm target site args p ls rt v D Map Sys Hit U P Sponge Nib Work Links Ev Fr Kb K88 Kpl Order PL Gap After O BA Low All
Top Away Ptr Cell Key Cache Sep HeadNib KeyHead InputGap Gh Rh At Here En Body Bound).
+ apply Keep;destruct(beacon_sstore_owned input ctxt s0 k lower sys head h x z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b ws cache cm target site args p ls rt v D Map Sys Hit U P Sponge Nib Work Links Ev Fr Kb K88 Kpl Order PL Gap After O BA Low All
Top Away Ptr Cell Key Cache Sep HeadNib KeyHead InputGap Position Below Forest Gh Rh At Here En Body Bound)as(Post & CurIx & _);exact(conj Post CurIx).
Qed.
End Qz216b.

Module Qz216c.
Import Qz1aa2 Qzea5.
Import Qz9e3 Qz891.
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

Import extra.
Import Qz1cb6 Qz1ef2 Qz1ef1 Qz1cc4 Qz1f3a Qz1f40 Qz210b Qz1d7c Qz1efc Qz20fd Qz210f Qz1a55 Qz1a48 Qz1a6b Qz1ef3 Qz2128 Qz1f39 Qz2129 Qz2130 Qz2146 Qz2167 Qz2139 Qz2161 Qz2122 Qz216a Qz213a Qz1f23 Qz2163 Qz1d6e Qz1f1f Qz1f41 Qz216b Qz2110 Qz109f Qzc62 Qzd62 Qzdb Qz3 Qz2f5 Qz160b Qz13d6 Qz16f9 Qz1700 Qz16fe Qz436 Qz1a85 Qz1bf Qze5 Qz1ba9 Qzd57 Qz160d Qzf1e Qz17 Qz1aaa Qz2ff Qz60f Qzef9 Qz19d Qz996 Qz7e Qz9ff Qz115a Qz50 Qz51 Qz1a3 Qz160c Qz5 Qz100d Qze5f Qz1d Qz9ec Qz6b7 Qz1830 Qz4b.
Import Qz20fc Qz162 Qz12f9.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate guest_table guestAst.

Theorem sstore_placed_carry input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
address lo ev rec a b kb cm target ws cache items:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
mapped start ->base_addr start=n2w sourceBase ->
reached Qz1d.entry_call start main sys ->reached main sys frame_dispatch_call s ->
lower<=clock(snd(evaluate(main,sys))) ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
w2n sponge_frontier<=w2n pl ->input_nibble_order start pl ->(exists p,reached main sys p head) ->installed_key_before start pl ->
w2n pl+64<=w2n bs ->w2n(block_key_address bs)+64<=w2n log ->w2n log+journal_bytes<=w2n tx ->
w2n log+journal_bytes<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+journal_bytes<=floor ->
w2n tx+72<=w2n address ->w2n msg+176<=lo ->lo<=w2n stop ->read_indexes s bs tx ->
frame_record ev ->w2n rec+104<=w2n ev ->aligned_stack s ev rec ->
linked_driver_memory s bs pl rows n bo arr tx log builder msg fence first ev a b ->
FLOOKUP(globals s)evm_key_name=Some(ValWord kb) ->
w2n pl<=w2n cm ->w2n cm+40<=scratchStart ->gas_cell s ev 112=Word cm ->gas_cell s cm 32=Word target ->
w2n target+20<=w2n bs ->witness_cache_after_workspaces start ws ->w2n pl+64<=w2n ws ->cache_placed s ws bs ->cache_locations pl bs msg cache ->
cache_prefix s ws cache kb bs pl rows n bo arr tx log builder msg fence first ->
storage_cache_gap bs pl bo tx log msg fence items cache ->
floored_rows s bs pl rows n bo arr tx first log (n2w 0) address builder msg fence first lo items ->G s ->
eval s frame_opcode_fetch=Some(ValWord(n2w 85)) ->evaluate(frame_dispatch_call,s)=(None,t) ->
exists L,floored_rows t bs pl rows n bo arr tx first log (n2w 0) address builder msg fence first lo L /\
cache_placed t ws bs /\exists next,cache_prefix t ws next kb bs pl rows n bo arr tx log builder msg fence first /\
storage_cache_gap bs pl bo tx log msg fence L next /\cache_locations pl bs msg next /\
(forall base,heap_ptr_at s base ->cache_carry base cache next).
Proof.
intros D start main builder G M Base Sys Path Time U P Sponge Nib HeadPath Early PL KeyGap After O BA LowFloor Older Above Packet Reads Fr Gap Live R K0 PC Room Ptr Cell Position Work PW Placed Loc Prefix Sep Rows Gs Fetch Run.
pose proof(reached_trans _ _ _ _ _ _ Sys Path)as Site.
pose proof(proj1 R)as(hp & _ & _ & _ & Hp & _ & Top & BT & TF & FM & MF & FH & Bs & Ts & _).
pose proof(initialized_dispatch_key_order input ctxt s0 k s bs tx D Site Bs Ts BT ltac:(lia))as Order.
destruct(sys_key_address input ctxt s0 k sys D Sys)as(bs0 & Bs0 & All).
destruct(All _ _ Path)as(Bs' & _);rewrite Bs in Bs';injection Bs' as <-.
assert(Fresh:reached Qz1d.entry_call start Qz996.fresh_tx_call sys).
{ eapply reached_child;[exact Sys|unfold main;rewrite sys_shape;constructor]. }
destruct(initialized_storage_key_buffer start sys Qz996.fresh_tx_call M Base ltac:(vm_compute;reflexivity)Fresh)
as(kb0 & Low & _ & Init & Ksys & _).
destruct evm_startup_checks as(_ & _ & Stable & _).
destruct fresh_checks as(_ & _ & Keep).
assert(Key:FLOOKUP(globals s)evm_key_name=Some(ValWord kb0)).
{ rewrite(proj2(reached_keeps_key _ _ Stable _ _ _ _ (path_code _ _ (proj1 M) _ _ Sys) Keep Path));exact Ksys. }
pose proof(path_mapped _ _ _ _ M Site)as Ms.
rewrite K0 in Key;injection Key as <-.
rename K0 into Key.
destruct HeadPath as(phead & AtHead).
pose proof(initialized_system_nibble_origin input ctxt s0 k sys phead head D Sys AtHead)as OriginHead.
assert(KeyHead:FLOOKUP(globals head)evm_key_name=Some(ValWord kb)).
{ rewrite(proj2(reached_keeps_key _ _ Stable _ _ _ _ (path_code _ _ (proj1 M) _ _ Sys) Keep AtHead));exact Ksys. }
pose proof(cache_input_gap pl bs msg cache ltac:(change(2701132496<=w2n pl)in Sponge;lia) ltac:(lia) Loc)as InputGap.
pose proof(Early kb Init)as Kpl.
assert(Away:w2n cm+40<=w2n kb \/w2n kb+32<=w2n cm+32)by(right;lia).
assert(Below:w2n pl<=w2n ws)by lia.
assert(Forest0:exists beg last,88<=beg /\block_witness_forest s ws bs beg last).
{ pose proof(proj1 Prefix)as(_ & _ & _ & _ & _ & W & _).
destruct Placed as(beg & last & Min & tab & bound & kinds & live & child & _ & _ & _ & Graph).
exists beg,last;split;[exact Min|].
refine(forest_graph_frame s s ws bs beg last bound kinds live child Graph Bs _ W (fun _ _=>eq_refl)).
exists hp;split;[exact Hp|lia]. }
destruct Forest0 as(beg & last & Lbeg & Forest).
assert(K88:88<=w2n kb)by(change sourceBase with 2701131776 in Low;lia).
assert(Before:w2n bs+80<=w2n log)by(destruct Order;lia).
set(Post:=fun items=>cache_placed t ws bs /\exists next,cache_prefix t ws next kb bs pl rows n bo arr tx log builder msg fence first /\
storage_cache_gap bs pl bo tx log msg fence items next /\cache_locations pl bs msg next /\(forall base,heap_ptr_at s base ->cache_carry base cache next)).
set(Q:=fun items (x:state 64 HostMemory.HostMemory)=>memaddrs t=memaddrs x ->be t=be x ->
(forall name,List.In name table_global_keys ->FLOOKUP(globals t)name=FLOOKUP(globals x)name) ->
(forall a,w2n a+8<=scratchStart ->memory t a=memory x a) ->Post items).
assert(KeepQ:forall items x y,dispatch_return_frame x y ->(forall a,w2n a+8<=scratchStart ->memory y a=memory x a) ->Q items x ->Q items y).
{ intros L0 x y Frame W H Dm Byte Keys Words.
apply H;[rewrite Dm|rewrite Byte|intros name I;rewrite Keys by exact I|intros q L;rewrite Words by exact L;exact(W q L)];
destruct Frame as[Eq|(_ & D' & B' & K' & _)];try assumption.
- exact(f_equal (@memaddrs 64 _) Eq).
- exact(f_equal (@be 64 _) Eq).
- now rewrite (f_equal (@globals 64 _) Eq:globals y=globals x).
- apply K';apply in_or_app;now left. }
assert(Result:(exists L,floored_rows t bs pl rows n bo arr tx first log (n2w 0) address builder msg fence first lo L /\Q L t) /\startup_stack t ev rec).
2:{ destruct Result as((L & Rt & Qt) & St).
exists L;exact(conj Rt(Qt eq_refl eq_refl (fun _ _=>eq_refl)(fun _ _=>eq_refl))). }
refine(sstore_coupled_dispatch Q KeepQ main sys s t ev rec bs pl rows n bo arr tx first log (n2w 0) address builder msg fence first lo
Path Fetch Ms Fr Gap (executing_stack_floor s ev rec(proj1 Live)) Before After _ Run).
intros h y r Body Eq Eval Good.
change(reached main sys (function_body guestFn_op_sstore)h)in Body.
change(evaluate(function_body guestFn_op_sstore,h)=(r,y))in Eval.
pose proof(f_equal (@memory_globals _) Eq:memory_globals h=memory_globals s)as Data.
pose proof(linked_driver_same_data s h bs pl rows n bo arr tx log builder msg fence first ev a b Data
(f_equal (@memaddrs 64 _) Eq)(f_equal (@be 64 _) Eq) R)as Ready.
pose proof(aligned_stack_data s h ev rec Data Live)as Stack.
pose proof(beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop s h Eq Gs)as Gh.
pose proof(rows_frame_step s h bs pl rows n bo arr tx first log (n2w 0) address builder msg fence first lo items Before After Eq Rows)as Rh.
pose proof(cache_frame_eq s h ws cache kb bs pl rows n bo arr tx log builder msg fence first Eq Prefix)as Ch.
assert(Kh:FLOOKUP(globals h)evm_key_name=Some(ValWord kb))by(rewrite(f_equal (@globals 64 _) Eq:globals h=globals s);exact Key).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys Body))as Mh.
assert(Sk:forall p u,reached(function_body guestFn_op_sstore)h p u ->FLOOKUP(globals u)sk_key=Some(ValWord(block_key_address bs))).
{ intros p u At;exact(proj2(All p u(reached_trans _ _ _ _ _ _ Body At))). }
pose proof(N.le_trans _ _ _ Time(reached_return_time _ _ _ _ Body))as End;rewrite Eval in End.
unfold gas_cell in Ptr,Cell;rewrite <-(f_equal (@memory 64 _) Eq:memory h=memory s) in Ptr,Cell.
assert(Fh:block_witness_forest h ws bs beg last).
{ change(block_witness_forest (state_frame h) ws bs beg last);rewrite Eq;exact Forest. }
pose proof(proj2(low_storage_keys h bs pl rows n bo arr tx log builder msg fence first target
(proj1 Ready) (proj2(proj1(proj2 Gh))) (read_indexes_state_frame s h bs tx Eq Reads) Position))as BK.
destruct(sstore_placed_exit input ctxt s0 k lower sys head h y bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
first address lo items ev kb a b ws cache cm target r D M Sys Body U P Sponge Nib OriginHead Work Ready
(proj1(proj1(proj1 Stack))) Fr Kh KeyHead K88 Kpl Order PL KeyGap After ltac:(lia) BA ltac:(lia)
(fun q u L=>Sk q u(lreach_reached _ _ _ _ L)) Room Away Ptr Cell BK Ch Sep OriginHead InputGap Position O LowFloor Older Above Packet PW
(cache_placed_eq s h ws bs Eq Placed) Loc Gh Rh (read_indexes_state_frame s h bs tx Eq Reads) Eval Good End)
as(Gy & L0 & Ry & Py & next & Cy & Sn & Locations & Carry).
split.
{ exists L0;split;[exact Ry|].
intros Dm Byte Keys Words.
assert(Ws:FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals y)(strlit "ws")).
{ rewrite(run_keeps_key _ _ (proj1 ws_pointer_after_init) (frame_dispatch_call,s)(proj1 Ms) eq_refl _ _ Run).
pose proof(proj1 Prefix)as(_ & _ & _ & _ & _ & Ws & _).
pose proof(proj1 Cy)as(_ & _ & _ & _ & _ & Wy & _).
exact(eq_trans Ws(eq_sym Wy)). }
split.
- apply(cache_placed_slab y t ws bs next kb pl rows n bo arr tx log builder msg fence first Cy Py).
intros;apply Words;assert(Lim:w2n hp<=scratchStart)by exact Top;lia.
- exists next;split.
2:{ split;[exact Sn|split;[exact Locations|]].
intros base Hbase;apply(Carry base).
unfold heap_ptr_at;rewrite(f_equal (@globals 64 _) Eq:globals h=globals s);exact Hbase. }
exact(cache_prefix_data ws next kb bs pl rows n bo arr tx log builder msg fence first y t Keys Ws Dm Byte Words Cy).
}

assert(Fit:w2n kb+32<=scratchStart)by(change(w2n heap_limit)with scratchStart in Top;lia).
assert(RoomSk:w2n(block_key_address bs)+52<=scratchStart)
by(change(w2n heap_limit)with scratchStart in Top;lia).
refine(sstore_stack_tables h y ev rec r lower kb bs Mh Fr Kh Fit RoomSk
(fun q u L=>Sk q u(lreach_reached _ _ _ _ L)) _ (proj1(proj1 Stack)) Eval Good End).
intros site f args x p ls rt v z [<-|[<-|[<-|[<-|[]]]]] At Here Px En Call Bound.
- destruct(proj2(sstore_prelude_sites head h bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
first (n2w 0) address lo items ev kb a b ws cache Mh Ready (proj1(proj1(proj1 Stack))) Fr Kh KeyHead K88 Kpl
(Sk _ _ (reached_root _ _)) Order PL KeyGap After ltac:(lia) BA ltac:(lia)
(fun q u L=>Sk q u(lreach_reached _ _ _ _ L)) Gh Rh Ch) x site args p ls rt v z At Here En Call)
as(_ & _ & c & d & Tables).
exact(sstore_warm_stack x z bs pl rows n bo arr tx log builder msg fence first ev rec c d args p ls rt v
(path_mapped _ _ _ _ Mh(lreach_reached _ _ _ _ At)) Fr Px Tables (Sk _ _ (lreach_reached _ _ _ _ At)) Order En Call).
- destruct(sstore_prelude head h x bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
first (n2w 0) address lo items ev kb a b site args ws cache Mh Ready (proj1(proj1(proj1 Stack))) Fr Kh KeyHead K88 Kpl
(Sk _ _ (reached_root _ _)) Order PL KeyGap After ltac:(lia) BA ltac:(lia)
(fun q u L=>Sk q u(lreach_reached _ _ _ _ L)) Gh Rh Ch At Here)as(_ & Gx & _ & Cx & Keys & Shape).
subst site.
pose proof(sstore_target h x ev cm target kb Mh Fr (proj1(proj1(proj1 Stack))) Kh Fit Room Away Ptr Cell At)as T.
destruct(sstore_address_entry x target args p ls rt (lreach_code _ _ _ _ (proj1 Mh)At) T Here En)as(-> & Addr).
pose proof(enter_observed_call _ _ _ _ _ _ _ _ _ (lreach_reached _ _ _ _ At) Here En)as Visit.
pose proof(proj2(low_storage_keys h bs pl rows n bo arr tx log builder msg fence first target
(proj1 Ready) (proj2(proj1(proj2 Gh))) (read_indexes_state_frame s h bs tx Eq Reads) Position))as BlockKey.
set(c:=set_locals ls(dec_clock x))in *.
exact(original_storage_stack input ctxt s0 k lower sys c z bs pl rows n bo arr tx log builder msg fence first target v ws cache kb ev rec
D M Base Sys (reached_trans _ _ _ _ _ _ Body Visit) U P Work Bs0 ltac:(lia)
Fr (startup_stack_frame_eq x c ev rec eq_refl Px)
(mark_message bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop head c
(beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x c eq_refl Gx))
(cache_frame_eq x c ws cache kb bs pl rows n bo arr tx log builder msg fence first eq_refl Cx)
(account_block_key_frame_k x c bs target eq_refl (Keys target BlockKey)) Addr Call Bound).
- pose proof(proj2(low_storage_keys h bs pl rows n bo arr tx log builder msg fence first target
(proj1 Ready) (proj2(proj1(proj2 Gh))) (read_indexes_state_frame s h bs tx Eq Reads) Position))as BlockKey.
destruct(beacon_sstore_owned input ctxt s0 k lower sys head h x z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
first (n2w 0) address lo items ev kb a b ws cache cm target site args p ls rt v D M Sys Body U P Sponge Nib Work Ready
(proj1(proj1(proj1 Stack))) Fr Kh K88 Kpl Order PL KeyGap After ltac:(lia) BA ltac:(lia)
(fun q u L=>Sk q u(lreach_reached _ _ _ _ L)) Room Away Ptr Cell BlockKey Ch Sep OriginHead KeyHead InputGap
(or_introl Position) Below (ex_intro _ beg(ex_intro _ last(conj Lbeg Fh))) Gh Rh At Here En Call Bound)
as(_ & _ & Stay).
exact(Stay rec Base Bs0 Px).
- pose proof(proj2(low_storage_keys h bs pl rows n bo arr tx log builder msg fence first target
(proj1 Ready) (proj2(proj1(proj2 Gh))) (read_indexes_state_frame s h bs tx Eq Reads) Position))as BlockKey.
destruct(beacon_write_indexes input ctxt s0 k lower sys head h y bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
first (n2w 0) address lo items ev kb a b ws cache cm target r site x args D M Sys Body U P Sponge Nib Work Ready
(proj1(proj1(proj1 Stack))) Fr Kh KeyHead K88 Kpl Order PL KeyGap After ltac:(lia) BA ltac:(lia)
(fun q u L=>Sk q u(lreach_reached _ _ _ _ L)) Room Away Ptr Cell BlockKey Ch Sep OriginHead InputGap
(or_introl Position) Below (ex_intro _ beg(ex_intro _ last(conj Lbeg Fh))) Gh Rh
(read_indexes_state_frame s h bs tx Eq Reads) Eval End At Here)as(Gx & Rx & Ix).
destruct(sstore_write_entry h x ev cm target kb site args p ls rt Mh Fr (proj1(proj1(proj1 Stack))) Kh Fit Room Away Ptr Cell At Here En)
as(-> & Addr & KeyArg).
pose proof(enter_observed_call _ _ _ _ _ _ _ _ _ (lreach_reached _ _ _ _ At) Here En)as Visit.
set(c:=set_locals ls(dec_clock x))in *.
pose proof(beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x c eq_refl Gx)as Gc.
pose proof(rows_frame_step x c bs pl rows n bo arr tx first log (n2w 0) address builder msg fence first lo items Before After eq_refl Rx)as Rc.
destruct(low_storage_keys c bs pl rows n bo arr tx log builder msg fence first target
(mark_message bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop head c Gc)
(proj2(proj1(proj2 Gc))) (read_indexes_state_frame x c bs tx eq_refl Ix) Position)as(Phase & Block).
destruct(sstore_lookup input ctxt s0 k lower sys head c z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first first kb address lo items target v
D M Sys (reached_trans _ _ _ _ _ _ Body Visit) U P Gc (storage_buffer_rows c bs pl rows n bo arr tx first log (n2w 0) kb address builder msg fence first lo items ltac:(lia) Rc) PL Before After ltac:(lia) BA ltac:(lia) Sponge Nib OriginHead Phase Block Addr KeyArg Call Bound)
as(mid & lastWrite & WidthQuery & KeepQuery & Mm & Gm & Rm & Target & KeyM & Outer & Tail & Exit).
destruct(sstore_selection head mid lastWrite bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first first kb address lo items target v
Mm Gm Rm Before After Target KeyM Outer Tail)
as(en & fin & hp0 & outer & registry & count & WidthLookup & Frame & Me & Ge & Re & A & K & T & Selected & Update & Finish).
apply(startup_stack_frame_eq fin z ev rec (eq_trans Exit Finish)).
exact(selected_stack en fin bs pl rows n bo arr tx log buf msg fence first first kb address lo items hp0 outer registry count target v ev rec Me Re Selected After ltac:(lia) A K T
(WidthLookup(WidthQuery(storage_value_entry x args ls rt (lreach_code _ _ _ _ (proj1 Mh) At) En))) Fr
(startup_stack_frame_eq mid en ev rec Frame (KeepQuery ev rec Fr (startup_stack_frame_eq x c ev rec eq_refl Px))) Update).
Qed.

Theorem sstore_placed_dispatch input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
address lo ev rec a b kb cm target:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
mapped start ->base_addr start=n2w sourceBase ->
reached Qz1d.entry_call start main sys ->reached main sys frame_dispatch_call s ->
lower<=clock(snd(evaluate(main,sys))) ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
w2n sponge_frontier<=w2n pl ->input_nibble_order start pl ->(exists p,reached main sys p head) ->installed_key_before start pl ->
w2n pl+64<=w2n bs ->w2n(block_key_address bs)+64<=w2n log ->w2n log+journal_bytes<=w2n tx ->
w2n log+journal_bytes<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+journal_bytes<=floor ->
w2n tx+72<=w2n address ->w2n msg+176<=lo ->lo<=w2n stop ->read_indexes s bs tx ->
frame_record ev ->w2n rec+104<=w2n ev ->aligned_stack s ev rec ->
linked_driver_memory s bs pl rows n bo arr tx log builder msg fence first ev a b ->
FLOOKUP(globals s)evm_key_name=Some(ValWord kb) ->
w2n pl<=w2n cm ->w2n cm+40<=scratchStart ->gas_cell s ev 112=Word cm ->gas_cell s cm 32=Word target ->
w2n target+20<=w2n bs ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->G s ->
eval s frame_opcode_fetch=Some(ValWord(n2w 85)) ->evaluate(frame_dispatch_call,s)=(None,t) ->
storage_layout start t bs pl rows n bo arr tx log buf address msg fence first lo kb.
Proof.
intros D start main builder G M Base Sys Path Time U P Sponge Nib HeadPath Early PL KeyGap After O BA LowFloor Older Above Packet Reads Fr Gap Live R K0 PC Room Ptr Cell Position (ws & cache & items & Work & PW & Placed & Loc & Prefix & Sep & Rows) Gs Fetch Run.
destruct(sstore_placed_carry input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
address lo ev rec a b kb cm target ws cache items D M Base Sys Path Time U P Sponge Nib HeadPath Early PL KeyGap After O BA LowFloor Older Above Packet Reads Fr Gap Live R K0 PC Room Ptr Cell Position Work PW Placed Loc Prefix Sep Rows Gs Fetch Run)
as(L & Rt & Pt & next & Ct & GapT & Lt & _).
exists ws,next,L;exact(conj Work(conj PW(conj Pt(conj Lt(conj Ct(conj GapT Rt)))))).
Qed.
End Qz216c.

Module Qz216d.
Import Qzea5.
Import Qz9e3 Qz891.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import BBCopy Qz20b5 Qz2100 Qz20fe Qz1a55 Qz1a48 Qz1f36 Qzd62 Qz3 Qz436 Qz191e Qz1bf Qzd8a Qzd57 Qz1ad0 Qz17 Qz2a3 Qz60f Qz1911 Qz7e Qz1a3 Qz5 Qz1d Qz9ec Qz1830.
Import Qz210a Qz1f41 Qz15e6 Qz1192 Qz11da Qz160c Qz160b Qz1cb5.
Import Qz216c Qz115a Qzdb.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.



Definition low_storage_operand {F}(s:state 64 F)(bs pl:word 64):=
forall ev,active_child s ev ->exists cm target,
w2n pl<=w2n cm /\w2n cm+40<=scratchStart /\
gas_cell s ev 112=Word cm /\gas_cell s cm 32=Word target /\w2n target+20<=w2n bs.

Theorem sstore_layout_step input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address lo kb:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let builder:=BuilderKeyBuffer buf in
let Live:=fun x:state 64 HostMemory=>floored_live x bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo in
let main:=function_body guestFn_process_unchecked_system_transaction in
mapped start ->base_addr start=n2w sourceBase ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
reached Qz1d.entry_call start main sys ->reached main sys driver head ->reached driver head frame_dispatch_call s ->
lower<=clock(snd(evaluate(main,sys))) ->
layout_funding start head s lower bs pl rows n bo arr tx log buf address msg fence first lo ->joint_live bs pl rows n bo arr tx log builder msg fence first s ->
w2n sponge_frontier<=w2n pl ->input_nibble_order start pl ->
w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
w2n log+journal_bytes<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+journal_bytes<=floor ->
w2n(block_key_address bs)+64<=w2n log ->installed_key_before start pl ->eval s frame_opcode_fetch=Some(ValWord(n2w 85)) ->evaluate(frame_dispatch_call,s)=(None,t) ->
G s ->FLOOKUP(globals s)evm_key_name=Some(ValWord kb) ->read_indexes s bs tx ->
w2n tx+72<=w2n address ->w2n msg+176<=lo ->lo<=w2n stop ->low_storage_operand s bs pl ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
storage_layout start t bs pl rows n bo arr tx log buf address msg fence first lo kb.
Proof.
intros D start G builder Live main M Base U P Sys Path At Time Funding (Ix & (child & r & a & b & Fr & Lo & Gap & St & L) & _)
Sponge Nib PL B After O BA Low KeyGap Early Fetch Call Before Key Reads Older Above Packet Target Layout.
destruct(layout_funded_frame start sys head s lower bs pl rows n bo arr tx log buf address msg fence first lo
M Base U P Sys Path At Time Funding)as(Arena & Ready & root & stack & ev & rec & tail & l & N & X & C & Buf).
pose proof(proj1(proj1 X))as(E & R & _).
pose proof St as(E' & R' & _).
unfold active_child in E,E';rewrite E in E';injection E' as <-;rewrite R in R';injection R' as <-.
destruct(copy_cells s ev Buf Arena (Ready ev E))as(H32 & _ & _ & Al & _).
destruct(Target ev E)as(cm & target & PC & Fit & Ptr & Cell & Where).
exact(sstore_placed_dispatch input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
address lo ev rec a b kb cm target D M Base Sys (reached_trans _ _ _ _ _ _ Path At) Time U P Sponge Nib (ex_intro _ driver Path) Early PL KeyGap After O BA Low
Older Above Packet Reads Fr Gap (conj(proj1 X)(ex_intro _ _ (conj H32 Al))) L Key PC Fit Ptr Cell Where Layout Before Fetch Call).
Qed.
End Qz216d.

Module Qz216e.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import BBCopy Qz20b5 Qz2100 Qz20fe Qz1a55 Qz1a48 Qz1f36 Qzd62 Qz3 Qz436 Qz191e Qz1bf Qzd8a Qzd57 Qz1ad0 Qz17 Qz2a3 Qz60f Qz1911 Qz7e Qz1a3 Qz5 Qz1d Qz9ec Qz1830.
Import Qz210a Qz1f41 Qz15e6 Qz1192 Qz11da Qz160c Qz160b Qz1cb5.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.



Theorem sload_layout_step input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address lo kb:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let builder:=BuilderKeyBuffer buf in
let Live:=fun x:state 64 HostMemory=>floored_live x bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo in
let main:=function_body guestFn_process_unchecked_system_transaction in
mapped start ->base_addr start=n2w sourceBase ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
reached Qz1d.entry_call start main sys ->reached main sys driver head ->reached driver head frame_dispatch_call s ->
lower<=clock(snd(evaluate(main,sys))) ->
layout_funding start head s lower bs pl rows n bo arr tx log buf address msg fence first lo ->joint_live bs pl rows n bo arr tx log builder msg fence first s ->
w2n sponge_frontier<=w2n pl ->input_nibble_order start pl ->
w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->
w2n(block_key_address bs)+64<=w2n log ->installed_key_before start pl ->eval s frame_opcode_fetch=Some(ValWord(n2w 84)) ->evaluate(frame_dispatch_call,s)=(None,t) ->
G s ->FLOOKUP(globals s)evm_key_name=Some(ValWord kb) ->w2n kb+32<=w2n pl ->
storage_operand s bs tx pl ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
storage_layout start t bs pl rows n bo arr tx log buf address msg fence first lo kb.
Proof.
intros D start G builder Live main M Base U P Sys Path At Time Funding (Ix & (child & r & a & b & Fr & Lo & Gap & St & L) & _)
Sponge Nib PL B After O BA Low KeyGap Early Fetch Call Before Key Kpl Target
(ws & cache & items & Work & PW & Placed & Loc & Prefix & Sep & Rows).
destruct(layout_funded_frame start sys head s lower bs pl rows n bo arr tx log buf address msg fence first lo
M Base U P Sys Path At Time Funding)as(Arena & Ready & root & stack & ev & rec & tail & l & N & X & C & Buf).
pose proof(proj1(proj1 X))as(E & R & _).
pose proof St as(E' & R' & _).
unfold active_child in E,E';rewrite E in E';injection E' as <-;rewrite R in R';injection R' as <-.
destruct(copy_cells s ev Buf Arena (Ready ev E))as(H32 & _ & _ & Al & _).
destruct(Target ev E)as(cm & target & PC & Fit & Ptr & Cell & Where).
assert(K:lookup_key s bs tx target).
{ destruct Where as[LowT|Known];[exact(low_lookup_key s bs pl rows n bo arr tx log _ msg fence first target (proj1 Ix) LowT)|exact Known]. }
pose proof(proj2(key_facts_of_lookup s bs tx target(proj2(proj2(proj1 Ix)))K))as Account.
destruct(sload_placed_dispatch input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
address lo ev rec a b ws kb cache items cm target D M Base Sys (reached_trans _ _ _ _ _ _ Path At) (ex_intro _ driver Path) Time U P Sponge Nib Early PL KeyGap After O BA Low
Fr Gap (conj(proj1 X)(ex_intro _ _ (conj H32 Al))) L Key Fit ltac:(right;lia) Ptr Cell Account
Work PW Placed Loc Prefix Sep Rows Before Fetch Call)
as(Rt & Pt & next & Ct & GapT & LocT & _).
exists ws,next,items;exact(conj Work(conj PW(conj Pt(conj LocT(conj Ct(conj GapT Rt)))))).
Qed.
End Qz216e.

Module Qz216f.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1ace Qz1cb6 Qz1cba Qz20ce Qz20b5 Qz2068 Qz20cd Qz20db Qzd62 Qz3 Qzf3a Qz455 Qz2f5 Qz456 Qz1 Qz160b Qz1bf Qz1c5 Qz1c6 Qze5 Qz1c2 Qz45a Qzf43 Qz11fa Qzf Qz17 Qzf3f Qz2a3 Qz2c4 Qz2ff Qz3c Qz1911 Qzef9 Qz19d Qz7e Qz12f9 Qz50 Qz1985 Qz197d Qz1a3 Qz160c Qz5 Qz67b Qz1d Qz162 Qzc31.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Parameters.


Import SourceSemantics.

Import Qz2062 Qz1bec Qz20fd Qz1f41 Qz1cc4 Qz1d6e Qz1925 Qzd57 Qz1403 Qz1402.

Lemma priced_storage_layout {F}(start a b:state 64 F)bs pl rows n bo arr tx log buf address msg fence first lo kb ev rec (op:word 8):
mapped a ->frame_record ev ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->startup_stack a ev rec ->
priced_stack_at a op ->eval a frame_opcode_fetch=Some(ValWord(w2w op)) ->
evaluate(frame_dispatch_call,a)=(None,b) ->
(forall k,List.In k Qz1925.rollback_counter_keys ->FLOOKUP(globals b)k=FLOOKUP(globals a)k) ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
storage_layout start a bs pl rows n bo arr tx log buf address msg fence first lo kb ->
storage_layout start b bs pl rows n bo arr tx log buf address msg fence first lo kb.
Proof.
intros M Fr Low Gap St Price Fetch Body J Before After (ws & item & Ls & Work & PW & Placed & Loc & C & SepL & Rows).
pose proof C as((h & H & A & Cap & L & R) & KeyAway & BufAway & hp & old & fresh & warm & Layout & Sep).
pose proof Layout as(P & Al & Max & BT & TF & FM & MF & FH & _).
assert(h=hp)by(unfold heap_ptr_at in P;rewrite H in P;injection P;auto).
subst h.
destruct(priced_dispatch_footprint a b ev rec hp op Price Fetch M Fr Low Gap St H Max Body)as(_ & Keys & W).
destruct(evaluate_invariants _ _ _ _ Body)as(D & _ & B & _).
assert(Hb:heap_ptr_at b hp)by(unfold heap_ptr_at;rewrite Keys;[exact H|cbn;tauto]).
exists ws,item,Ls;split;[exact Work|split;[exact PW|split]].
- apply(cache_placed_slab a b ws bs item kb pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first C Placed).
intros;apply W;lia.
- split;[exact Loc|split].
2:{ split;[exact SepL|].
refine(rows_heap_step a b hp hp bs pl rows n bo arr tx first log (n2w 0) address (BuilderKeyBuffer buf) msg fence first lo Ls Rows _ J Before After).
constructor;[exact H|exact Hb|exact Al|exact(conj(N.le_refl _)Max)|apply Keys;cbn;tauto|apply Keys;cbn;tauto|exact D|exact B|exact W]. }
split.
+ exists hp;refine(conj Hb(conj A(conj Cap(conj L _)))).
refine(cache_regions_frame a b hp hp ws item R (N.le_refl _) _ D B _).
* exact(run_keeps_key _ _ (proj1 ws_pointer_after_init) (frame_dispatch_call,a) (proj1 M) eq_refl _ _ Body).
* intros c len q Seg Fit;apply W.
pose proof(cache_regions_fit a hp ws item L R c len Seg)as(_ & _ & End).
unfold contained_word in Fit;lia.
+ split;[exact KeyAway|split;[exact BufAway|]].
exists hp,old,fresh,warm;split;[|exact Sep].
refine(runtime_lookup_layout_frame a b bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first hp hp old fresh warm Layout Hb Al (conj(N.le_refl _)Max) _ _ D B _).
* apply Keys;cbn;tauto.
* apply Keys;cbn;tauto.
* intros q Cell;apply W;exact(lookup_layout_below a bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first hp old fresh warm Layout q Cell).
Qed.

Lemma bank_storage_layout {F}(start a b:state 64 F)bs pl rows n bo arr tx log buf address msg fence first lo kb ev rec (op:word 8):
mapped a ->frame_record ev ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->startup_stack a ev rec ->
extended_bank_byte(w2n op)=true ->eval a frame_opcode_fetch=Some(ValWord(w2w op)) ->
evaluate(frame_dispatch_call,a)=(None,b) ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
storage_layout start a bs pl rows n bo arr tx log buf address msg fence first lo kb ->
storage_layout start b bs pl rows n bo arr tx log buf address msg fence first lo kb.
Proof.
intros M Fr Low Gap St Check Fetch Body.
exact(priced_storage_layout start a b bs pl rows n bo arr tx log buf address msg fence first lo kb ev rec op
M Fr Low Gap St (or_introl(bank_priced op Check)) Fetch Body (bank_counters a b op Check M Fetch Body)).
Qed.
End Qz216f.

Module Qz2170.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import alignment.
Import panProps.
Import Qz3 Qz1 Qz171f Qz1718 Qzd57 Qze15 Qz17 Qz2ff Qz7e Qzdeb Qz1e7c Qz11a1 Qzdea Qzd6c Qzf1a Qz5 Qz67b Qz9fd Qz162 Qze55 Qze1d Qz4b.
Open Scope N_scope.

Local Opaque evaluate guest_table guestAst.
Theorem jdel_group {F} root(start s t:state 64 F)hp log target key n ret owns peers:
mapped start ->reached root start(function_body guestFn_jdel)s ->
heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->
FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) ->
FLOOKUP(globals s)(strlit "journal_n")=Some(ValWord n) ->
truncate_row s hp target ->has_word s(strlit "t")(table_address target) ->has_word s(strlit "key")key ->
reusable_instance_group s hp owns(target::peers) ->
(forall q,List.In q peers ->table_address target<>table_address q) ->
(forall b len,owns b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n hp) ->
owns log journal_bytes ->evaluate(function_body guestFn_jdel,s)=(Some(panSem.Return ret),t) ->
exists top,heap_ptr_at t top /\w2n hp<=w2n top /\reusable_instance_group t top owns(target::peers) /\
(forall b len a,owns b len ->segment_apart b len log journal_bytes ->contained_word b len a ->
memory t a=memory s a).
Proof.
intros M At H Fit J Cap N Tr T K Group Ne Bounds Log Run.
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
pose proof(Bounds _ _ Log)as(_ & _ & Limit).
destruct(returning_jdel_writer_frame root start s t hp log (table_address target) key n ret
(path_mapped _ _ _ _ M At) H Fit ltac:(pose proof(w2n_lt hp);lia) J Cap T K N At Run)
as[Same|(en & fin & rv & top & Visit & RunD & Frame & Te & Ke & Al & Span & Ge & De & Be & W)].
- exists hp;split;[unfold heap_ptr_at;rewrite(f_equal snd Same:globals t=globals s);exact H|].
split;[lia|split].
+ apply(runtime_group_data_frame s t hp hp _ _ Group (N.le_refl _) D B);intros;now rewrite(f_equal fst Same:memory t=memory s).
+ intros;now rewrite(f_equal fst Same:memory t=memory s).
- assert(Keep:forall q b len a,List.In q(target::peers) ->instance_segments q b len ->contained_word b len a ->
memory en a=memory s a).
{ intros q b len a I Seg Cell.
destruct(proj1 Group q I)as((Base & Width & Wide & Rep) & Away).
pose proof(reusable_table_contents_segments s hp _ _ _ _ Rep Base Wide b len Seg).
specialize(Away _ _ _ _ Log Seg);apply W;unfold contained_word,segment_apart in *;lia. }
pose proof(runtime_group_data_frame s en hp top _ _ Group (proj1 Span) De Be Keep)as G.
pose proof(proj1(proj1 G target(or_introl eq_refl)))as Ready.
assert(TrE:truncate_row en top target).
{ apply(truncate_row_raise_bound en hp top target);[|exact(proj1 Span)].
apply(truncate_row_segments s en hp target Tr De Be);intros b len a Sg Cell;exact(Keep target b len a (or_introl eq_refl) Sg Cell). }
pose proof(proj1(path_mapped _ _ _ _ M Visit))as Code.
pose proof(runtime_delete_writes en fin target top rv Ready Code Te RunD)as Del.
assert(Out:forall b len a,apart_from(fun c k=>c=b /\ k=len)target ->contained_word b len a ->memory t a=memory en a).
{ intros b len a Away Cell;rewrite(f_equal (@memory 64 _) Frame:memory t=memory fin).
apply Del;intros(c & k & Sg & C);specialize(Away b len c k (conj eq_refl eq_refl) Sg).
unfold contained_word,segment_apart in *;lia. }
exists top;split.
+ unfold heap_ptr_at;rewrite(f_equal (@globals 64 _) Frame:globals t=globals fin),
(delete_global_read en fin (strlit "heap_ptr") rv ltac:(cbn;tauto) Code RunD),Ge,!FLOOKUP_UPDATE.
destruct(decide _)as[E|_];[discriminate E|];destruct(decide _)as[_|Bad];[reflexivity|exact(False_rect _ (Bad eq_refl))].
+ split;[exact(proj1 Span)|split].
* apply group_cons.
-- apply(runtime_group_data_frame s t hp top owns peers (group_sub s hp owns (target::peers) peers (fun q I=>or_intror I) Group) (proj1 Span) D B).
intros q b len a I Seg Cell;rewrite <-(Keep q b len a (or_intror I) Seg Cell).
apply(Out b len a);[|exact Cell].
intros c k d m [-> ->] Sg;exact(proj2 Group target q (or_introl eq_refl)(or_intror I)(Ne q I) b len d m Seg Sg).
-- destruct(linked_member_delete en fin top target rv Ready(proj2 TrE)Code Te RunD)as(Ct & Lt).
destruct Ready as(Base & Width & Wide & _).
exact(proj1(truncate_row_data fin t top target (f_equal (@memory 64 _) Frame)
(f_equal (@memaddrs 64 _) Frame)(f_equal (@be 64 _) Frame)(conj (conj Base(conj Width(conj Wide Ct))) Lt))).
-- exact(proj2(proj1 Group target(or_introl eq_refl))).
-- intros q I E;split;[exact(proj2 Group target q (or_introl eq_refl)(or_intror I) E)|
exact(proj2 Group q target (or_intror I)(or_introl eq_refl)(not_eq_sym E))].
* intros b len a Own Away Cell;transitivity(memory en a).
-- apply(Out b len a);[|exact Cell].
intros c k d m [-> ->] Sg;exact(proj2(proj1 Group target(or_introl eq_refl)) b len d m Own Sg).
-- pose proof(Bounds b len Own);apply W;unfold contained_word,segment_apart in *;lia.
Qed.
End Qz2170.

Module Qz2171.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import alignment.
Import extra.
Import Qz2158 Qz1cb6 Qz1eef Qz1cc4 Qz1f40 Qz2170 Qz2115 Qz2127 Qz1f1f Qz2157 Qzdb Qz3 Qz2f5 Qz1 Qz1718 Qz171d Qz1a85 Qzd57 Qz183 Qz17 Qz2ff Qz7e Qzefa Qz1609 Qz1a99 Qzd6c Qz1642 Qz5 Qz67b Qz9fd Qz1d Qz9ec Qz6b0 Qz162.
Open Scope N_scope.

Local Opaque evaluate guest_table guestAst.




Import ListNotations.

Theorem transient_journal_cache {F}(start s t:state 64 F) tab ret bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L ws item kb:
mapped start ->w2n bs+80<=w2n log ->88<=w2n log ->w2n log+journal_bytes<=w2n tx ->
has_word s(strlit "t")tab ->has_word s(strlit "key")(block_key_address bs) ->
leaf_table_slot s tx 64 tab ->
floored_rows s bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L ->
cache_placed s ws bs ->cache_prefix s ws item kb bs pl rows n bo arr tx log builder msg fence first ->
storage_cache_gap bs pl bo tx log msg fence L item ->
runtime_message_tables t bs pl rows n bo arr tx log builder msg fence first ->
((exists value,has_word s(strlit "value")value /\reached Qz1d.entry_call start(function_body guestFn_jset)s /\
evaluate(function_body guestFn_jset,s)=(Some(panSem.Return ret),t)) \/
(reached Qz1d.entry_call start(function_body guestFn_jdel)s /\evaluate(function_body guestFn_jdel,s)=(Some(panSem.Return ret),t))) ->
cache_placed t ws bs /\cache_prefix t ws item kb bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros M Before Low After T K Slot (prior & (rn & N & _ & D & _ & (hp & old & fresh & warm & Lay) & O & Ext & _) & _) Placed Cache Gap RM Cases.
pose proof Lay as(H & Al & Fit & _ & _ & _ & _ & _ & _ & _ & _ & Tx & _).
destruct D as(_ & _ & _ & _ & _ & _ & (_ & _ & _ & _ & _ & _ & J & Cap & _) & _).
destruct(O hp rn H N 64 ltac:(cbn;tauto))as(r & Sr & Tr & _).
assert(Ar:table_address r=tab)by(rewrite(proj2 Slot)in Sr;injection Sr;auto).
subst tab.
destruct(write_cache_group s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm L ws item kb Cache Placed Gap Ext Lay)as(Gr & Bounds).
pose proof(proj2(Ext hp old fresh warm Lay))as Ne.
pose proof(owner_in_items s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm 64 r Lay ltac:(cbn;tauto) Sr Tr)as Ir.
set(active:=(old++fresh)++warm)in *.
set(rest:=remove_address r active).
set(owns:=cache_ownership ws item bs pl rows n bo arr tx log builder fence first).
assert(Log:owns log journal_bytes)by(left;left;left;right;right;right;left;right;split;reflexivity).
assert(Group:reusable_instance_group s hp owns(r::(L++rest))).
{ apply(group_sub s hp owns(L++active));[|exact Gr].
intros q [<-|I];apply List.in_or_app;[right;exact Ir|].
apply List.in_app_or in I as[I|I];[left;exact I|right;exact(proj1(proj1(remove_spec _ _ _)I))]. }
assert(Diff:forall q,List.In q(L++rest) ->table_address r<>table_address q).
{ intros q I;apply List.in_app_or in I as[I|I];[exact(not_eq_sym(Ne q r I Ir))|exact(not_eq_sym(proj2(proj1(remove_spec _ _ _)I)))]. }
assert(Post:forall top row,heap_ptr_at t top ->w2n hp<=w2n top ->table_address row=table_address r ->
reusable_instance_group t top owns(row::(L++rest)) ->
(forall b len a,owns b len ->segment_apart b len log journal_bytes ->contained_word b len a ->memory t a=memory s a) ->
FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals s)(strlit "ws") ->memaddrs t=memaddrs s ->be t=be s ->
cache_placed t ws bs /\cache_prefix t ws item kb bs pl rows n bo arr tx log builder msg fence first).
{ intros top row Pt Grow Id Gt Keep Ws Dom Byte.
assert(Cover:forall m,List.In m active ->exists q,List.In q(row::rest) /\table_address q=table_address m).
{ intros m I;destruct(classic(table_address m=table_address r))as[E|E].
- exists row;split;[left;reflexivity|congruence].
- exists m;split;[right;apply remove_spec;auto|reflexivity]. }
assert(G:reusable_instance_group t top owns(L++row::rest)).
{ apply(group_sub t top owns(row::(L++rest)));[|exact Gt].
intros q I;apply List.in_app_or in I as[I|[<-|I]];[right;apply List.in_or_app;left;exact I|left;reflexivity|right;apply List.in_or_app;right;exact I]. }
destruct(cache_after_write s t bs pl rows n bo arr tx log builder msg fence first hp old fresh warm top L (row::rest) ws item kb L
Lay Cache Placed Gap RM Ws Dom Byte Grow Before After Pt Keep G Cover Ne)as(_ & P & C & _);exact(conj P C). }
destruct Cases as[(value & V & At & Run)|(At & Run)].
- assert(Query:storage_query_at s hp r(block_key_address bs)).
{ right;apply(rollback_sk_buffer_resident_query s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm r Lay Ir).
destruct(bound_row_nth _ _ _ 7%nat (Build_record_table 64 52 56 8) Tx eq_refl)as(q & AtQ & (_ & Val) & Width & _).
change(gas_cell s tx 64=Word(table_address q))in Val;rewrite Sr in Val;injection Val as A.
assert(Iq:List.In q(L++active))by(apply in_or_app;right;apply in_or_app;left;apply in_or_app;right;eapply List.nth_error_In;exact AtQ).
assert(E:r=q)by(eapply(reusable_address_unique s hp hp);[exact(proj1 Tr)|exact(proj1(proj1 Gr q Iq))|congruence]).
subst q;change(table_bytes r=52)in Width;lia. }
pose proof(path_mapped _ _ _ _ M At)as Ms.
destruct(jset_group s t hp log r (block_key_address bs) value ret owns (L++rest) Ms H Fit J Cap Tr Query T K V Group Diff Bounds Log Run)
as(top & row & Pt & _ & Grow & Id & _ & _ & Gt & Keep & _).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
exact(Post top row Pt (proj1 Grow) Id Gt Keep (run_keeps_key _ _ (proj1 ws_pointer_after_init) (function_body guestFn_jset,s)(proj1 Ms) eq_refl _ _ Run) Dom Byte).
- destruct(jdel_group Qz1d.entry_call start s t hp log r (block_key_address bs) rn ret owns (L++rest) M At H Fit J Cap N Tr T K Group Diff Bounds Log Run)
as(top & Pt & Grow & Gt & Keep).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
exact(Post top r Pt Grow eq_refl Gt Keep (run_keeps_key _ _ (proj1 ws_pointer_after_init) (function_body guestFn_jdel,s)(proj1(path_mapped _ _ _ _ M At)) eq_refl _ _ Run) Dom Byte).
Qed.
End Qz2171.

Module Qz2172.
Import Qz1f04 Qzd6b.
Import Qz67b.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import panLang.
Import Qz1d6e Qzdb Qz3 Qz1 Qz16f2 Qz1710 Qz1a85 Qz1688 Qzd57 Qz183 Qz17 Qz1f0a Qz1242 Qz19d Qz31f Qz1e82 Qz7e Qz1642 Qz5 Qz1d Qz9ec Qz6b0 Qz1f0c Qz8c Qz12b9.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.


Import extra.
Import ListNotations.



Import list.
Import alist.
Import ListNotations.

Import Qz1f0d Qz2171 Qz1cc4 Qz20fd Qz1f40 Qz1ef2 Qz1f1f Qzd6c.
Theorem transient_tail_cache {F}(start u t:state 64 F) f rest ret bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L ws item kb:
let args:=transient_tab::Var Local(strlit "k")::rest in
let site:=panLang.Call(Some(None,None))f args in
let P:=fun s=>floored_rows s bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L in
mapped start ->reached Qz1d.entry_call start site u ->
f=strlit "jset" \/f=strlit "jdel" ->
w2n bs+80<=w2n log ->88<=w2n log ->w2n log+journal_bytes<=w2n tx ->
has_word u(strlit "k")(block_key_address bs) ->
(forall tab,gas_cell u tx 64=Word tab ->w2n log+journal_bytes<=w2n tab) ->
P u ->cache_placed u ws bs ->cache_prefix u ws item kb bs pl rows n bo arr tx log builder msg fence first ->
storage_cache_gap bs pl bo tx log msg fence L item ->
evaluate(Seq site(panLang.Return(panLang.Const(n2w 0))),u)=(Some(panSem.Return ret),t) ->
cache_placed t ws bs /\cache_prefix t ws item kb bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros args site P M At Kind Before Low After Key Floor Rows Placed Cache Gap Run.
destruct(seq_call_ret _ _ _ _ _ _ Run)as(mid & Call & End).
rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;injection End as _ <-.
destruct(ordinary_call_exit _ _ u mid None Call Logic.I)as(vs & b & ls & rt & v & z & A & D & Body & _ & ->).
assert(En:Qz7e.entry_call u f args b ls rt).
{ exists vs;exact(conj A(conj D(call_clock_nonzero _ _ _ _ _ Call))). }
pose proof(path_code _ _ (proj1 M) _ _ At)as C.
pose proof Rows as(_ & (_ & _ & _ & _ & _ & (hp & old & fresh & warm & Lay) & _) & _).
pose proof Lay as(_ & _ & _ & _ & _ & _ & _ & _ & _ & Ts & _ & Tx & _).
destruct(jrow_entry u f tx 64 _ b ls rt C Kind Ts En)as(tab & T & Slot).
pose proof(transient_key_entry u f transient_tab rest b ls rt _ C Kind Key En)as K.
destruct(bound_row_nth _ _ _ 7%nat (Build_record_table 64 52 56 8) Tx eq_refl)as(q & _ & (Dom & _) & _).
set(en:=set_locals ls(dec_clock u))in *.
assert(SlotE:leaf_table_slot en tx 64 tab)by exact(conj Dom Slot).
pose proof(rows_frame_step u en bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L Before After eq_refl Rows)as Inp.
assert(Here:calls_here site f args)by(split;reflexivity).
pose proof(reached_child _ _ _ _ _ _ At(Qz1242.call_child _ _ _ _ _ _ _ Here En))as Visit.
assert(Back:cache_placed z ws bs /\cache_prefix z ws item kb bs pl rows n bo arr tx log builder msg fence first ->
cache_placed (empty_locals(set_locals(locals u)z)) ws bs /\
cache_prefix (empty_locals(set_locals(locals u)z)) ws item kb bs pl rows n bo arr tx log builder msg fence first).
{ intros(Pz & Cz);split.
- exact(cache_placed_eq z (empty_locals(set_locals(locals u)z)) ws bs eq_refl Pz).
- exact(cache_frame_eq z (empty_locals(set_locals(locals u)z)) ws item kb bs pl rows n bo arr tx log builder msg fence first eq_refl Cz). }
apply Back.
refine(transient_journal_cache start en z tab v bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L ws item kb
M Before Low After T K SlotE Inp (cache_placed_eq u en ws bs eq_refl Placed)
(cache_frame_eq u en ws item kb bs pl rows n bo arr tx log builder msg fence first eq_refl Cache) Gap _ _).
- destruct Kind as[->| ->].
+ pose proof(Qz1688.lookup_body _ _ _ _ _ _ _ _ _ C En jset_lookup)as ->.
destruct(reached_journal_argument_words false start en(proj1 M)Visit)as(_ & _ & _ & _ & Value).
destruct(Value eq_refl)as(val & V).
destruct(transient_journal_set_rows start en z tab val v bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L
M Before Low After Visit Body T K V SlotE (Floor tab Slot) Inp)as((_ & (_ & _ & _ & _ & _ & RM & _) & _) & _);exact RM.
+ pose proof(Qz1688.lookup_body _ _ _ _ _ _ _ _ _ C En jdel_lookup)as ->.
destruct(owner_jdel_rows start en z 64 tab (block_key_address bs) v bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L
M ltac:(lia) Low Before After Visit Body T K ltac:(cbn;tauto) SlotE Inp (Floor tab Slot))as((_ & (_ & _ & _ & _ & _ & RM & _) & _) & _);exact RM.
- destruct Kind as[->| ->].
+ pose proof(Qz1688.lookup_body _ _ _ _ _ _ _ _ _ C En jset_lookup)as ->.
destruct(reached_journal_argument_words false start en(proj1 M)Visit)as(_ & _ & _ & _ & Value).
destruct(Value eq_refl)as(val & V);left;exists val;auto.
+ pose proof(Qz1688.lookup_body _ _ _ _ _ _ _ _ _ C En jdel_lookup)as ->.
right;auto.
Qed.
End Qz2172.

Module Qz2173.
Import Qz1a86 Qz1eff Qz1f0e Qz1a42 Qzd62 Qzd68 Qzd63.
Import Qzd6b.
Import Qz67b.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import panLang.
Import Qz2f9 Qz464 Qz2a0 Qz1d6e Qz1f0f Qz1d96 Qz1cc0 Qz1f0d Qz101c Qzdb Qz3 Qz1 Qz16db Qz17e Qz16f4 Qz1a85 Qz46 Qz16e9 Qz16ea Qz1688 Qzd57 Qz17 Qzdfe Qz63 Qz2ff Qz1647 Qz1242 Qz7e Qz50 Qz1a3 Qz5 Qz100d Qz1d Qz9ec Qz6b7 Qz170f Qz162 Qz4b.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.


Import extra.
Import ListNotations.


Import lemmas.


Import alignment.
Definition beacon_pair_step {F}bs pl rows n bo arr tx log builder msg fence first(s t:state 64 F):Prop:=
forall buf cell dir lower packet last,builder=BuilderKeyBuffer buf ->
w2n log+journal_bytes<=w2n arr+128 ->w2n log+journal_bytes<=lower ->
let owns:=add_interval(message_table_regions bs pl rows n bo arr tx log (BuilderKeyBuffer buf) fence first)packet last in
let G:=beacon_runtime_pair bs pl rows n bo arr tx log buf cell dir msg fence first lower owns in
G s ->G t.

Import Qz2172 Qz1cc4 Qz1cba Qz1ef2 Qz1f40 Qz20fd Qz1f1f Qz11fa Qzd6c.
Import alignment.

Lemma cache_heap_step {F}(x y:state 64 F) ws item kb bs pl rows n bo arr tx log builder msg fence first hp stop:
cache_placed x ws bs ->cache_prefix x ws item kb bs pl rows n bo arr tx log builder msg fence first ->
heap_ptr_at x hp ->heap_ptr_at y stop ->aligned 3 stop ->w2n hp<=w2n stop<=w2n heap_limit ->
(forall k,k<>strlit "heap_ptr" ->FLOOKUP(globals y)k=FLOOKUP(globals x)k) ->
memaddrs y=memaddrs x ->be y=be x ->(forall a,w2n a+8<=w2n hp ->memory y a=memory x a) ->
cache_placed y ws bs /\cache_prefix y ws item kb bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros P C H Ptr Al Bounds Keys D B Keep.
pose proof C as((h & H0 & _ & _ & Low & Ready) & Apart & KeyBuf & top & old & fresh & warm & Layout & Sep).
pose proof Layout as(Ht & _ & _ & BT & TF & FM & MF & FH & _).
unfold heap_ptr_at in H,H0,Ht;rewrite H in H0,Ht;injection H0 as <-;injection Ht as <-.
split.
- apply(cache_placed_slab x y ws bs item kb pl rows n bo arr tx log builder msg fence first C P);intros;apply Keep;lia.
- split.
+ exists stop;refine(conj Ptr(conj Al(conj(proj2 Bounds)(conj Low _)))).
refine(cache_regions_frame x y hp stop ws item Ready (proj1 Bounds) (Keys (strlit "ws") ltac:(discriminate)) D B _).
intros base len a R W;apply Keep.
pose proof(cache_regions_fit x hp ws item Low Ready base len R);unfold contained_word in W;lia.
+ split;[exact Apart|split;[exact KeyBuf|exists stop,old,fresh,warm;split;[|exact Sep]]].
refine(runtime_lookup_layout_frame x y bs pl rows n bo arr tx log builder msg fence first hp stop old fresh warm
Layout Ptr Al Bounds (Keys (strlit "bs") ltac:(discriminate)) (Keys (strlit "ts") ltac:(discriminate)) D B _).
intros a Cell;apply Keep;exact(lookup_layout_below _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Layout a Cell).
Qed.

Theorem transient_cache {F}(start e t:state 64 F) bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L ret ws item kb:
let P:=fun s=>floored_rows s bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L in
mapped start ->reached Qz1d.entry_call start transient_body e ->
storage_key_order bs tx ->w2n(block_key_address bs)+64<=w2n log ->w2n log+journal_bytes<=w2n tx ->
FLOOKUP(globals e)sk_key=Some(ValWord(block_key_address bs)) ->
(forall tab,gas_cell e tx 64=Word tab ->w2n log+journal_bytes<=w2n tab) ->
sok(params(strlit "set_transient_storage"))e ->P e ->
88<=w2n kb ->w2n kb+128<=w2n bs ->
cache_placed e ws bs ->cache_prefix e ws item kb bs pl rows n bo arr tx log builder msg fence first ->
storage_cache_gap bs pl bo tx log msg fence L item ->
evaluate(transient_body,e)=(Some(panSem.Return ret),t) ->
cache_placed t ws bs /\cache_prefix t ws item kb bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros P M0 At Order KeyGap After Sk Floor So Rows K88 Kbs Placed Cache Sep Run.
pose proof Order as(Early & _).
assert(Before:w2n bs+80<=w2n log)by lia.
assert(Low:88<=w2n log)by lia.
pose proof(path_mapped _ _ _ _ M0 At)as M.
pose proof Rows as(_ & (_ & _ & _ & _ & _ & R & _) & _).
pose proof(proj1 M)as C.
destruct(So(strlit "value")(Comb[One;One;One;One])ltac:(vm_compute;reflexivity))as(vv & Lv & Sv).
destruct(shape4 vv Sv)as(w1 & w2 & w3 & w4 & ->).
pose proof R as(h & _ & _ & _ & Hp & Al & Hi & _ & TxF & FM & MF & FH & _ & _ & _ & _ & _ & _ & _ & Bnd).
assert(Fit:w2n(block_key_address bs)+52<=scratchStart)by
(change scratchStart with 2952790016;rewrite limit_val in Hi;lia).
cbn[transient_body function_body guestFn_set_transient_storage body]in Run.
destruct(lexical_binding_return transient_body e e t _ _ _ _ _ ret (lr0 _ _) Run)
as(b1 & ls1 & rt1 & v1 & z1 & t1 & En1 & Run1 & L1 & Post1 & ->).
pose proof(Qz1688.lookup_body e _ _ _ _ _ _ _ _ C En1 sk_lookup)as ->.
destruct(storage_key_range(set_locals ls1(dec_clock e))z1(block_key_address bs)v1 C Sk
ltac:(change scratchStart with 2952790016 in Fit;change(dimword 64)with 18446744073709551616;lia) Run1)as(G1 & W1).
pose proof(returning_storage_key_is_buffer (set_locals ls1(dec_clock e)) z1 (block_key_address bs) v1 C Sk ltac:(pose proof(w2n_lt tx);lia) Run1)as Ekey.
set(x1:=set_var(strlit "k")v1(set_locals(locals e)z1))in *.
destruct(lexical_binding_return _ _ _ _ _ _ _ _ _ _ L1 Post1)
as(b2 & ls2 & rt2 & v2 & z2 & t2 & En2 & Run2 & L2 & Post2 & ->).
pose proof(lreach_code _ _ _ _ C L1)as C1.
destruct En2 as(vs2 & _ & D2 & _);rewrite C1 in D2.
pose proof(arithmetic_reader_sound 8(strlit "u256_is_zero")ltac:(vm_compute;reflexivity)vs2 b2 ls2 rt2 D2(set_locals ls2(dec_clock x1))z2 _ C1 Run2)as Data.
injection Data as W2 G2.
set(x2:=set_var(strlit "z")v2(set_locals(locals x1)z2))in *.
destruct(evaluate_invariants _ _ _ _ Run1)as(D1 & _ & B1 & _).
destruct(evaluate_invariants _ _ _ _ Run2)as(Dom2 & _ & B2 & _).
assert(W:forall a,w2n a+8<=w2n(block_key_address bs) \/ w2n(block_key_address bs)+52<=w2n a ->memory x2 a=memory e a).
{ intros a Good;change(memory z2 a=memory e a);rewrite W2;exact(W1 a Good). }
assert(R2:P x2).
{ exact(key_buffer_rows e x2 bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L
Early KeyGap After (eq_trans G2 G1) (eq_trans Dom2 D1) (eq_trans B2 B1) W Rows). }
assert(C2x:cache_prefix x2 ws item kb bs pl rows n bo arr tx log builder msg fence first).
{ refine(cache_prefix_frame e x2 ws item kb bs pl rows n bo arr tx log builder msg fence first Cache K88 Kbs Order
(eq_trans G2 G1) (eq_trans Dom2 D1) (eq_trans B2 B1) _);intros;apply W;assumption. }
assert(P2x:cache_placed x2 ws bs).
{ apply(cache_placed_slab e x2 ws bs item kb pl rows n bo arr tx log builder msg fence first Cache Placed);intros;apply W;left;lia. }
assert(K2:has_word x2(strlit "k")(block_key_address bs)).
{ unfold has_word,x2,x1;lk;now rewrite Ekey. }
assert(Adr:w2n(tx+n2w 64)%w=w2n tx+64)by(rewrite frame_slot_offset by(pose proof(w2n_lt fence);lia);reflexivity).
assert(F2:forall tab,gas_cell x2 tx 64=Word tab ->w2n log+journal_bytes<=w2n tab).
{ intros tab S;apply Floor;unfold gas_cell in *;rewrite W in S by(right;lia);exact S. }
set(Post:=fun u:state 64 F=>cache_placed u ws bs /\cache_prefix u ws item kb bs pl rows n bo arr tx log builder msg fence first).
assert(Move:forall x y,state_frame y=state_frame x ->Post x ->Post y).
{ intros x y Eq (Px & Cx);exact(conj(cache_placed_eq x y ws bs Eq Px)(cache_frame_eq x y ws item kb bs pl rows n bo arr tx log builder msg fence first Eq Cx)). }
eapply(Move t2);[reflexivity|].
destruct(transient_if _ _ _ _ _ _ _ L2 Post2)as[(Ly & Ey)|[(Ln & En)|(u & Bad)]].
- exact(transient_tail_cache start x2 t2 (strlit "jdel") [] ret bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L ws item kb
M0 ltac:(exact(reached_trans _ _ _ _ _ _ At(lreach_reached _ _ _ _ (lrs _ _ _ _ _ _ Ly(l_seql _ _ _))))) (or_intror eq_refl) Before Low After K2 F2 R2 P2x C2x Sep Ey).
- pose proof(lreach_code _ _ _ _ C Ln)as C2.
destruct(lexical_binding_return _ _ _ _ _ _ _ _ _ _ Ln En)
as(b4 & ls4 & rt4 & v4 & z4 & t4 & (vs4 & A4 & D4 & _) & Run4 & L4 & Post4 & ->).
rewrite C2 in D4.
destruct(unary_entry_value _ _ _ _ _ _ _ _ alloc_lookup_fields D4)as(size & -> & N4 & ->).
cbn[extra.OPT_MMAP eval]in A4;injection A4 as <-.
destruct(heap_alloc_return (set_locals ls4(dec_clock x2)) z4 (n2w 32) v4 C2 N4 Run4)as(p0 & Pp & Room & Lim & -> & Mem & G4).
change(FLOOKUP(globals z2)(strlit "heap_ptr")=Some(ValWord p0))in Pp;rewrite G2 in Pp.
change(FLOOKUP(globals z1)(strlit "heap_ptr")=Some(ValWord p0))in Pp;rewrite G1 in Pp.
change(heap_ptr_at e p0)in Pp;unfold heap_ptr_at in Hp,Pp;rewrite Hp in Pp;injection Pp as <-.
specialize(Room Hi);change(w2n(n2w 32:word 64))with 32 in Room.
set(x4:=set_var(strlit "v")(ValWord h)(set_locals(locals x2)z4))in *.
destruct(returning_sequence (panLang.Store (Var Local(strlit "v")) (Var Local(strlit "value"))) _ x4 t4 ret eq_refl Post4)as(x5 & E5 & Rest).
pose proof(lrs _ _ _ _ _ _ L4(l_seqr _ _ _ _ E5))as L5.
destruct(store_eval_frame _ _ _ _ E5)as(Names & G5 & _ & Writes).
assert(Keep:forall a,w2n a+8<=w2n h ->memory x5 a=memory x2 a).
{ intros a Earlier.
rewrite Writes;[change(memory z4 a=memory x2 a);rewrite Mem;reflexivity|].
assert(V:FLOOKUP(locals x4)(strlit "value")=Some(panSem.RStruct[Val w1;Val w2;Val w3;Val w4]))by(unfold x4,x2,x1;lk;exact Lv).
intros dst v D E;cbn[eval]in D,E;rewrite V in E;unfold x4 in D;rewrite setv_here in D.
injection D as <-;injection E as <-;apply misses_above;[exact Earlier|].
change(w2n h+8*4<dimword 64);pose proof(w2n_lt(heap_next h(n2w 32)));lia. }
set(stop:=heap_next h(n2w 32))in *.
assert(G:globals x5=globals x2 |+ (strlit "heap_ptr",ValWord stop))by exact(eq_trans G5 G4).
assert(RestG:forall k,k<>strlit "heap_ptr" ->FLOOKUP(globals x5)k=FLOOKUP(globals x2)k).
{ intros k Ne;rewrite G,FLOOKUP_UPDATE;destruct(decide _);congruence. }
destruct(evaluate_invariants _ _ _ _ Run4)as(D4' & _ & B4 & _).
destruct(evaluate_invariants _ _ _ _ E5)as(D5 & _ & B5 & _).
assert(R5:P x5).
{ refine(rows_heap_step x2 x5 h stop bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L R2 _ _ Before After).
- constructor.
+ unfold heap_ptr_at;change(FLOOKUP(globals z2)(strlit "heap_ptr")=Some(ValWord h));rewrite G2;change(FLOOKUP(globals z1)(strlit "heap_ptr")=Some(ValWord h));rewrite G1;exact Hp.
+ unfold heap_ptr_at;rewrite G,FLOOKUP_UPDATE;destruct(decide _);congruence.
+ unfold stop,heap_next;apply aligned_align.
+ lia.
+ apply RestG;discriminate.
+ apply RestG;discriminate.
+ exact(eq_trans D5 D4').
+ exact(eq_trans B5 B4).
+ exact Keep.
- intros k In;apply RestG;destruct In as[<-|[<-|[<-|[]]]];discriminate. }
eapply(Move t4);[reflexivity|].
assert(F5:forall tab,gas_cell x5 tx 64=Word tab ->w2n log+journal_bytes<=w2n tab).
{ intros tab S;apply F2;unfold gas_cell in *;rewrite Keep in S by lia;exact S. }
assert(K5:has_word x5(strlit "k")(block_key_address bs))by(unfold has_word;rewrite Names;unfold x4;lk;exact K2).
assert(P2:heap_ptr_at x2 h).
{ unfold heap_ptr_at;change(FLOOKUP(globals z2)(strlit "heap_ptr")=Some(ValWord h));rewrite G2;change(FLOOKUP(globals z1)(strlit "heap_ptr")=Some(ValWord h));rewrite G1;exact Hp. }
assert(P5:heap_ptr_at x5 stop)by(unfold heap_ptr_at;rewrite G,FLOOKUP_UPDATE;destruct(decide _);congruence).
destruct(cache_heap_step x2 x5 ws item kb bs pl rows n bo arr tx log builder msg fence first h stop
P2x C2x P2 P5 ltac:(unfold stop,heap_next;apply aligned_align) ltac:(lia) RestG (eq_trans D5 D4') (eq_trans B5 B4) Keep)as(P5x & C5x).
exact(transient_tail_cache start x5 t4 (strlit "jset") [Var Local(strlit "v")] ret bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L ws item kb
M0 ltac:(exact(reached_trans _ _ _ _ _ _ At(lreach_reached _ _ _ _ (lrs _ _ _ _ _ _ L5(l_seql _ _ _))))) (or_introl eq_refl) Before Low After K5 F5 R5 P5x C5x Sep Rest).
- rewrite evaluate_eqn in Bad;cbn[evaluate_body]in Bad;rewrite fix_clock_evaluate in Bad.
destruct(evaluate _)as[[o|]z]in Bad;[discriminate|rewrite evaluate_eqn in Bad;discriminate].
Qed.
End Qz2173.

Module Qz2174.
Import Qzd6b Qzd68 Qzd64.
Import Qz67b.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import panLang.
Import Qzedd Qzed7 Qz464 Qz1f13 Qz1d80 Qz1d6f Qz1d6e Qz1d95 Qz1f10 Qz1d98 Qz1d97 Qz1ba1 Qzdb Qz3 Qz2a5 Qz16f5 Qz1a85 Qz46 Qz2b2 Qze5 Qz1cb1 Qzd8a Qz1688 Qzd57 Qz45b Qz1017 Qz17 Qzdfe Qz1bdc Qz944 Qz2ff Qz945 Qz1242 Qzef9 Qz7e Qz51 Qz1233 Qz1950 Qz1a3 Qz5 Qz13ac Qz100d Qz1d Qz13e9 Qz9ec Qz6b7 Qz162 Qz4b.
Import Qz1f11 Qz1a86 Qz1a42 Qz13e7 Qz13e8 Qzd63.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import Qz1f34 Qz1cc4 Qz1ef1 Qz20fd Qz1f40 Qz1f1f Qz2173 Qz2157 Qz1ef2.
Local Example tstore_stack_ws:forallb(preserves_key(strlit "ws")7)effect_helpers=true.
Proof. vm_compute;reflexivity. Qed.

Theorem tstore_cache {F}(start h t:state 64 F) bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L ev rec kb r ws item:
let Q:=fun x=>floored_rows x bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L in
let C:=fun x=>cache_placed x ws bs /\cache_prefix x ws item kb bs pl rows n bo arr tx log builder msg fence first in
w2n kb+128<=w2n bs ->w2n kb+32<=w2n ws ->storage_cache_gap bs pl bo tx log msg fence L item ->C h ->
mapped start ->reached Qz1d.entry_call start(function_body guestFn_op_tstore)h ->
rfq h bs pl rows n bo arr tx log builder msg fence first(tstore_side ev kb) ->
FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->frame_record ev ->w2n rec+104<=w2n ev ->
FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+32<=w2n bs ->
w2n(block_key_address bs)+64<=w2n log ->w2n log+journal_bytes<=w2n tx ->
FLOOKUP(globals h)sk_key=Some(ValWord(block_key_address bs)) ->storage_key_order bs tx ->
(forall tab,gas_cell h tx 64=Word tab ->w2n log+journal_bytes<=w2n tab) ->
startup_stack h ev rec ->Q h ->evaluate(function_body guestFn_op_tstore,h)=(r,t) ->finish_or_error r ->
C t.
Proof.
intros Q Cache Kbs KW Sep InitCache M0 Site Rh Ev Fr Gap Kb Low Kgap KeyGap After Sk Order Floor Live Rows Run Good.
pose proof(path_mapped _ _ _ _ M0 Site)as M.
pose proof Rows as(_ & (_ & _ & _ & (hp0 & _ & _ & _ & _ & _ & (_ & _ & _ & _ & _ & _ & J & Cap & _) & _) & _ &
(hp & _ & _ & _ & _ & _ & Max & _ & TxEnd & FM & MF & FH & _ & _ & _ & _ & _ & _ & _ & Bnd) & _) & _).
assert(Before:w2n bs+80<=w2n log)by(destruct Order;lia).
assert(Fit:w2n kb+32<=scratchStart)by(change scratchStart with 2952790016;change(w2n heap_limit)with 2952790016 in Max;lia).
assert(Adr:contained_word tx 72 (tx+n2w 64)%w)by(unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia).
assert(Tx:forall a,tstore_word bs pl rows n bo arr tx log builder fence first kb a ->w2n a+8<=scratchStart)
by(intros a (_ & _ & _ & b & len & Rg & Cell);pose proof(Bnd b len Rg);unfold contained_word in Cell;change scratchStart with 2952790016;change(w2n heap_limit)with 2952790016 in Max;lia).
set(P:=fun x=>Cache x /\Q x /\beacon_pair_step bs pl rows n bo arr tx log builder msg fence first h x /\(forall a,tstore_word bs pl rows n bo arr tx log builder fence first kb a ->memory x a=memory h a) /\startup_stack x ev rec).
assert(Move:forall x y,mapped x ->memory_globals y=memory_globals x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y).
{ intros x y Mx E D B ((Px & Cx) & Rx & PairX & Slot & Current).
split.
{ split.
- apply(cache_placed_slab x y ws bs item kb pl rows n bo arr tx log builder msg fence first Cx Px);intros;now rewrite(f_equal fst E:memory y=memory x).
- refine(cache_prefix_data ws item kb bs pl rows n bo arr tx log builder msg fence first x y _ _ D B _ Cx);
intros;rewrite ?(f_equal fst E:memory y=memory x), ?(f_equal snd E:globals y=globals x);reflexivity. }
split;[|split].
2:{ refine(beacon_pair_then h x y bs pl rows n bo arr tx log builder msg fence first PairX (beacon_pair_low x y bs pl rows n bo arr tx log builder msg fence first Mx Before After D B _ _ _));
intros;rewrite ?(f_equal fst E:memory y=memory x), ?(f_equal snd E:globals y=globals x);reflexivity. }
2:{ split;[rewrite(f_equal fst E:memory y=memory x);exact Slot|exact(startup_stack_data x y ev rec E Current)]. }
refine(operand_rows x y bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L Before After _ Rx).
refine(conj(f_equal snd E)(conj D(conj B _)));intros;rewrite(f_equal fst E:memory y=memory x);reflexivity. }
assert(Out:P t);[|exact(proj1 Out)].
refine(checked_mapped_lexical_exit (function_body guestFn_op_tstore) h P Move tstore_allowed _ M tstore_checked r t
(conj InitCache(conj Rows(conj (beacon_pair_frame h h bs pl rows n bo arr tx log builder msg fence first eq_refl)(conj (fun _ _=>eq_refl) Live)))) Run _).
2:{ destruct r;exact Good || contradiction. }
intros site f args Ch Here.
unfold tstore_allowed in Ch;apply orb_true_iff in Ch as[Ch|Ch];[apply orb_true_iff in Ch as[Ch|Ch];[apply orb_true_iff in Ch as[Ch|Ch]|]|].
- assert(Types:neutral_stack_call f=true \/f=strlit "charge_gas").
{ unfold metered_call in Ch;apply orb_true_iff in Ch as[H|H];[now left|right;now apply bool_decide_spec in H]. }
assert(Stack:stack_effect f=true).
{ destruct Types as[T| ->];[|reflexivity].
apply existsb_exists in T as(q & I & E);apply bool_decide_spec in E;subst q.
destruct I as[<-|[<-|[<-|[]]]];reflexivity. }
apply lexical_invocation_from_reached;intros x b ls rt o z At ((Px & Cx) & Rx & PairX & Slot & Current) En Body Flow.
destruct(stack_call_catalog_observation _ h x ev rec M Fr site f args Stack Here x b ls rt o z At
(conj Current(conj(fun _ _=>eq_refl)(fun _ _=>eq_refl))) En Body Flow)as(StackZ & Keys & LowW).
destruct(evaluate_invariants _ _ _ _ Body)as(D & _ & B & _).
split.
{ split.
- apply(cache_placed_slab x z ws bs item kb pl rows n bo arr tx log builder msg fence first Cx Px);intros;apply LowW;change(w2n heap_limit)with scratchStart in Max;lia.
- refine(cache_prefix_data ws item kb bs pl rows n bo arr tx log builder msg fence first x z _ _ D B LowW Cx).
+ intros k I;apply Keys;apply in_or_app;right;apply in_or_app;now left.
+ destruct En as(vs & _ & Lookup & _).
pose proof(path_mapped _ _ _ _ M At)as Mx;rewrite(proj1 Mx)in Lookup.
exact(preserves_key_sound _ 7 f ((proj1(forallb_forall _ _))tstore_stack_ws f(effect_member f Stack)) vs b ls rt Lookup (set_locals ls(dec_clock x)) z o (proj1 Mx) Body). }
split;[|split].
2:{ pose proof(path_mapped _ _ _ _ M At)as Mx.
refine(beacon_pair_then h x z bs pl rows n bo arr tx log builder msg fence first PairX (beacon_pair_low x z bs pl rows n bo arr tx log builder msg fence first Mx Before After D B _ _ LowW)).
- intros k In;apply Keys;apply in_or_app;now right.
- destruct En as(vs & _ & Lookup & _);rewrite(proj1 Mx)in Lookup.
exact(preserves_key_sound _ 7 f ((proj1(forallb_forall _ _))stack_storage_key f(effect_member f Stack)) vs b ls rt Lookup (set_locals ls(dec_clock x)) z o (proj1 Mx) Body). }
2:{ split;[intros i Hi;rewrite LowW by exact(Tx i Hi);exact(Slot i Hi)|exact StackZ]. }
pose proof Rx as(_ & (_ & _ & _ & _ & _ & (top & _ & _ & _ & Ptr & A & Lim & _) & _) & _).
refine(rows_heap_step x z top top bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L Rx _ _ Before After).
+ constructor;[exact Ptr|unfold heap_ptr_at;rewrite Keys by(cbn;tauto);exact Ptr|exact A|exact(conj(N.le_refl _)Lim)|
apply Keys;cbn;tauto|apply Keys;cbn;tauto|exact D|exact B|].
intros a End;apply LowW;exact(N.le_trans _ _ _ End Lim).
+ intros key In;destruct En as(vs & _ & Lookup & _).
pose proof(path_mapped _ _ _ _ M At)as Mx;rewrite(proj1 Mx)in Lookup.
pose proof((proj1(forallb_forall _ _))stack_helpers_keep_rollback_counters key In)as Check.
exact(preserves_key_sound key 7 f ((proj1(forallb_forall _ _))Check f(effect_member f Stack)) vs b ls rt Lookup (set_locals ls(dec_clock x)) z o (proj1 Mx) Body).
- intros x b ls rt o z At W (vs & A & Lk & _) Body Flow.
pose proof(lreach_code _ _ _ _ (proj1 M) At)as C;rewrite C in Lk.
destruct(evaluate_invariants _ _ _ _ Body)as(D & _ & B & _).
exact(Move x z (path_mapped _ _ _ _ M(lreach_reached _ _ _ _ At)) (arithmetic_reader_sound 8 f Ch vs b ls rt Lk(set_locals ls(dec_clock x)) z o C Body) D B W).
- apply bool_decide_spec in Ch;subst f.
intros x b ls rt o z At ((Px & Cx) & Rx & PairX & Slot & Current) En Body Flow.
destruct(storage_key_around guestFn_op_tstore h x z site args b ls rt o kb
ltac:(unfold key_handlers;cbn[List.In];tauto)(proj1 M)Kb Fit At Here En Body Flow)as(G & Words).
destruct(evaluate_invariants _ _ _ _ Body)as(D & _ & B & _).
split.
{ split.
- apply(cache_placed_slab x z ws bs item kb pl rows n bo arr tx log builder msg fence first Cx Px).
intros;apply Words;right;pose proof(cache_slot_below_block x ws bs item (proj1 Cx) Px);lia.
- refine(cache_prefix_frame x z ws item kb bs pl rows n bo arr tx log builder msg fence first Cx Low Kbs Order G D B _).
intros;apply Words;assumption. }
split;[exact(evm_buffer_rows x z bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L kb Low Kgap Before After G D B Words Rx)|split].
+ refine(beacon_pair_then h x z bs pl rows n bo arr tx log builder msg fence first PairX _).
intros buf cell dir lower packet last Eq IdxLo FloorLo owns Inv Pair;subst builder.
pose proof Rx as(_ & (_ & _ & _ & _ & _ & RM & _) & _).
refine(beacon_key_buffer x z bs pl rows n bo arr tx log buf cell dir msg fence first lower owns kb 32
(path_mapped _ _ _ _ M(lreach_reached _ _ _ _ At)) Pair RM ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) (or_introl Kgap) _ G D B Words).
exists(n2w 88),(w2n bs+80-88);split;[left;left;unfold withdrawal_block_regions;right;right;right;right;right;split;reflexivity|change(w2n(n2w 88:word 64))with 88;lia].
+ split.
* intros i Hi;rewrite Words by exact(proj1 Hi);exact(Slot i Hi).
* apply(transient_stack x z ev rec Fr Current);[intros k _;now rewrite G|].
intros a A;exact(Words a(or_intror(N.le_trans _ _ _ Fit A))).
- apply bool_decide_spec in Ch;subst f.
intros x b ls rt o z At ((Px & Cx) & Rx & PairX & Slot & Current) En Body Flow.
assert(Fit64:w2n kb+32<=dimword 64)by(pose proof(w2n_lt bs);lia).
destruct(tstore_transient_entry h x bs pl rows n bo arr tx log builder msg fence first ev kb site args b ls rt
M Rh Ev Fr Kb Fit64 At Here En)as(_ & _ & G).
pose proof(lreach_code _ _ _ _ (proj1 M) At)as C.
pose proof(transient_stack x z ev rec Fr Current (transient_frame_keys x z args b ls rt o C En Body)
(tstore_site_high h x z bs pl rows n bo arr tx log builder msg fence first ev kb site args b ls rt o
M Rh Ev Fr Kb Fit64 Before After J Cap Sk Order At Here En Body Flow))as End.
assert(Quiet:evm_quiet_fn(strlit "set_transient_storage")=true)by(vm_compute;reflexivity).
destruct(quiet_call_finishes_as_return _ _ _ _ _ _ _ _ C Quiet En Body Flow)as(ret & ->).
pose proof(Qz13ac.entry_sok _ _ _ _ _ _ C En)as So.
pose proof(Qz1688.lookup_body _ _ _ _ _ _ _ _ _ C En st_lookup)as ->.
set(en:=set_locals ls(dec_clock x))in *.
pose proof(reached_trans _ _ _ _ _ _ Site(lreach_reached _ _ _ _ At))as Hit.
destruct(transient_rows start en z bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L ret
M0 (reached_child _ _ _ _ _ _ Hit(Qz1242.call_child _ _ _ _ _ _ _ Here En))
Order KeyGap After ltac:(rewrite G;exact Sk) (fun tab F0=>Floor tab(eq_trans(eq_sym(Slot (tx+n2w 64)%w (tstore_record_word bs pl rows n bo arr tx log builder fence first kb _ Kgap Before KeyGap After TxEnd (or_introl Adr))))F0)) So
(rows_frame_step x en bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L Before After eq_refl Rx) Body)as(Rz & PairEn & Keep).
split.
{ exact(transient_cache start en z bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L ret ws item kb
M0 (reached_child _ _ _ _ _ _ Hit(Qz1242.call_child _ _ _ _ _ _ _ Here En))
Order KeyGap After ltac:(rewrite G;exact Sk) (fun tab F0=>Floor tab(eq_trans(eq_sym(Slot (tx+n2w 64)%w (tstore_record_word bs pl rows n bo arr tx log builder fence first kb _ Kgap Before KeyGap After TxEnd (or_introl Adr))))F0)) So
(rows_frame_step x en bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L Before After eq_refl Rx)
Low Kbs (cache_placed_eq x en ws bs eq_refl Px) (cache_frame_eq x en ws item kb bs pl rows n bo arr tx log builder msg fence first eq_refl Cx) Sep Body). }
split;[exact Rz|split].
+ exact(beacon_pair_then h x z bs pl rows n bo arr tx log builder msg fence first PairX (beacon_pair_then x en z bs pl rows n bo arr tx log builder msg fence first (beacon_pair_frame x en bs pl rows n bo arr tx log builder msg fence first eq_refl) PairEn)).
+ split;[|exact End].
intros i Hi;pose proof Hi as(_ & KeyAway & Away & b0 & len & Rg & Cell).
exact(eq_trans(Keep b0 len i Rg Cell Away KeyAway)(Slot i Hi)).
Qed.
End Qz2174.

Module Qz2175.
Import Qz9ec.
Import Qz19a2.
Import Qz67b.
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
Import Qz1ef3 Qz1d6e Qz1f34 Qzdb Qz3 Qz2f5 Qz160b Qz16f9 Qz1704 Qz1700 Qz16fe Qz16f5 Qz16ff Qz191e Qz1a85 Qz1bf Qz46 Qze5 Qz1703 Qz1ba9 Qzd57 Qz160d Qz17 Qz90 Qz2ff Qz60f Qz1911 Qzef9 Qz19d Qz996 Qz7e Qz51 Qz1a3 Qz160c Qz5 Qz1d Qz6b0 Qz1175 Qz175e.
Import Qz1f11 Qz1f10.
Open Scope N_scope.
Import ListNotations.
Local Opaque guest_table guestAst evaluate dispatcher.
Import extra.


Import Qz2174 Qz1ef2 Qz1cc4 Qz1ef1 Qz20fd Qz1f40 Qz1f41 Qz1cb6 Qze5f Qzd62.

Theorem tstore_layout_dispatch input ctxt s0 k sys s t ev rec bs pl rows n bo arr tx log buf msg fence first lower address lo kb:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
mapped start ->base_addr start=n2w sourceBase ->
reached Qz1d.entry_call start main sys ->reached main sys frame_dispatch_call s ->
lower<=clock sys ->unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
w2n log+journal_bytes<=w2n tx ->
frame_record ev ->w2n rec+104<=w2n ev ->scratchStart<=w2n rec ->startup_stack s ev rec ->
transaction_fields_after_record s tx ->FLOOKUP(globals s)evm_key_name=Some(ValWord kb) ->
w2n kb+128<=w2n pl ->w2n pl+64<=w2n bs ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
eval s frame_opcode_fetch=Some(ValWord(n2w 93)) ->
evaluate(frame_dispatch_call,s)=(None,t) ->
storage_layout start t bs pl rows n bo arr tx log buf address msg fence first lo kb.
Proof.
intros D start main builder M Base Sys Path Time U P After Fr Gap Lim Live Fields K0s Kpl PL
(ws & cache & items & Work & PW & Placed & Loc & Prefix & Sep & Rows) Fetch Run.
assert(Floor:forall tab,gas_cell s tx 64=Word tab ->w2n log+journal_bytes<=w2n tab).
{ intros tab Slot;pose proof(Fields (Build_record_table 64 52 56 8) tab ltac:(cbn;auto 10) Slot);lia. }
pose proof Rows as(_ & (_ & _ & _ & (_ & _ & _ & _ & _ & _ & (_ & _ & _ & _ & _ & _ & Journal & _) & _) & _ & R & _) & _).
pose proof(reached_trans _ _ _ _ _ _ Sys Path)as Site.
pose proof R as(hp & _ & _ & _ & _ & _ & Top & BT & TF & FM & MF & FH & Bs & Ts & _ & _ & _ & _ & _ & Bnd).
pose proof(initialized_dispatch_key_order input ctxt s0 k s bs tx D Site Bs Ts BT ltac:(lia))as Order.
destruct(sys_key_address input ctxt s0 k sys D Sys)as(bs0 & Bs0 & All).
destruct(All _ _ Path)as(Bs' & _);rewrite Bs in Bs';injection Bs' as <-.
destruct(sys_journal_globals input ctxt s0 k sys lower D Sys Time U P)as(key & log0 & bo0 & KeyGap & _ & _ & Globals).
destruct(Globals _ _ Path)as(J & Cap & Sk).
rewrite Journal in J;injection J as <-.
destruct(All _ _ Path)as(_ & K0);rewrite K0 in Sk;injection Sk as <-.
assert(Before:w2n bs+80<=w2n log)by(destruct Order;lia).
pose proof(path_mapped _ _ _ _ M Site)as Ms.
assert(Fresh:reached Qz1d.entry_call start Qz996.fresh_tx_call sys).
{ eapply reached_child;[exact Sys|unfold main;rewrite sys_shape;constructor]. }
destruct(initialized_storage_key_buffer start sys Qz996.fresh_tx_call M Base ltac:(vm_compute;reflexivity)Fresh)
as(kb0 & Low & _ & Init & Ksys & _).
destruct evm_startup_checks as(_ & _ & Stable & _).
destruct fresh_checks as(_ & _ & Keep).
assert(Key:FLOOKUP(globals s)evm_key_name=Some(ValWord kb0)).
{ rewrite(proj2(reached_keeps_key _ _ Stable _ _ _ _ (path_code _ _ (proj1 M) _ _ Sys) Keep Path));exact Ksys. }
rewrite K0s in Key;injection Key as <-;rename K0s into Key.
destruct(initialized_dispatch_after_evm_key input ctxt s0 k s D Site)as(bs' & kb' & _ & B & K & Hi).
rewrite Bs in B;injection B as <-;rewrite Key in K;injection K as <-.
assert(Low88:88<=w2n kb)by(change sourceBase with 2701131776 in Low;lia).
set(Post:=cache_placed t ws bs /\cache_prefix t ws cache kb bs pl rows n bo arr tx log builder msg fence first).
set(Q:=fun x:state 64 HostMemory.HostMemory=>memaddrs t=memaddrs x ->be t=be x ->
(forall name,List.In name table_global_keys ->FLOOKUP(globals t)name=FLOOKUP(globals x)name) ->
(forall a,w2n a+8<=scratchStart ->memory t a=memory x a) ->Post).
assert(KeepQ:forall x y,dispatch_return_frame x y ->(forall a,w2n a+8<=scratchStart ->memory y a=memory x a) ->Q x ->Q y).
{ intros x y Frame W H Dm Byte Keys Words.
apply H;[rewrite Dm|rewrite Byte|intros name I;rewrite Keys by exact I|intros q L;rewrite Words by exact L;exact(W q L)];
destruct Frame as[Eq|(_ & D' & B' & K' & _)];try assumption.
- exact(f_equal (@memaddrs 64 _) Eq).
- exact(f_equal (@be 64 _) Eq).
- now rewrite (f_equal (@globals 64 _) Eq:globals y=globals x).
- apply K';apply in_or_app;now left. }
assert(Result:floored_rows t bs pl rows n bo arr tx first log (n2w 0) address builder msg fence first lo items /\Q t /\startup_stack t ev rec).
2:{ destruct Result as(Rt & Qt & St);destruct(Qt eq_refl eq_refl (fun _ _=>eq_refl)(fun _ _=>eq_refl))as(Pt & Ct).
exists ws,cache,items;exact(conj Work(conj PW(conj Pt(conj Loc(conj Ct(conj Sep Rt)))))). }
refine(placed_rows_dispatch Q KeepQ main sys s t ev rec 93 bs pl rows n bo arr tx first log (n2w 0) address builder msg fence first lo items
ltac:(cbn;auto 9) Path Fetch (path_mapped _ _ _ _ M Site) Fr Gap Lim Before After _ Run).
intros h y r Hit Eq Body Good.
pose proof(rows_frame_step s h bs pl rows n bo arr tx first log (n2w 0) address builder msg fence first lo items Before After Eq Rows)as H.
pose proof H as(_ & (_ & _ & _ & _ & _ & Rh & _) & _).
pose proof(key_apart_actual h bs pl rows n bo arr tx log builder msg fence first kb Low88 Hi)as Apart.
pose proof(key_apart_rfq h bs pl rows n bo arr tx log builder msg fence first ev kb
(key_apart_from_tables h _ _ _ _ _ _ _ _ _ _ _ _ _ Rh Apart))as Ready.
pose proof(startup_stack_data s h ev rec (f_equal (@memory_globals _) Eq) Live)as Stack.
pose proof(f_equal (@globals 64 _) Eq:globals h=globals s)as G.
assert(F:forall tab,gas_cell h tx 64=Word tab ->w2n log+journal_bytes<=w2n tab).
{ unfold gas_cell;rewrite(f_equal (@memory 64 _) Eq:memory h=memory s);exact Floor. }
destruct(tstore_rows start h y bs pl rows n bo arr tx first log (n2w 0) address builder msg fence first lo items ev rec kb r
M (reached_trans _ _ _ _ _ _ Sys Hit) Ready (proj1 Stack) Fr Gap
ltac:(rewrite G;exact Key) Low88 ltac:(lia) KeyGap After ltac:(rewrite G;exact K0) Order F Stack H Body Good)
as(Ry & Py & Saved & St).
split;[exact Ry|split;[|exact St]].
destruct(tstore_cache start h y bs pl rows n bo arr tx first log (n2w 0) address builder msg fence first lo items ev rec kb r ws cache
ltac:(lia) ltac:(lia) Sep (conj (cache_placed_eq s h ws bs Eq Placed) (cache_frame_eq s h ws cache kb bs pl rows n bo arr tx log builder msg fence first Eq Prefix))
M (reached_trans _ _ _ _ _ _ Sys Hit) Ready (proj1 Stack) Fr Gap
ltac:(rewrite G;exact Key) Low88 ltac:(lia) KeyGap After ltac:(rewrite G;exact K0) Order F Stack H Body Good)as(Py0 & Cy).
intros Dm Byte Keys Words.
assert(Ws:FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals y)(strlit "ws")).
{ rewrite(run_keeps_key _ _ (proj1 ws_pointer_after_init) (frame_dispatch_call,s)(proj1 Ms) eq_refl _ _ Run).
pose proof(proj1 Prefix)as(_ & _ & _ & _ & _ & Ws & _).
pose proof(proj1 Cy)as(_ & _ & _ & _ & _ & Wy & _).
exact(eq_trans Ws(eq_sym Wy)). }
split.
- apply(cache_placed_slab y t ws bs cache kb pl rows n bo arr tx log builder msg fence first Cy Py0).
intros;apply Words;assert(LimHp:w2n hp<=scratchStart)by exact Top;lia.
-
exact(cache_prefix_data ws cache kb bs pl rows n bo arr tx log builder msg fence first y t Keys Ws Dm Byte Words Cy).
Qed.
End Qz2175.

Module Qz2176.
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
Import Qz1925 Qz1a92 Qz1a87 Qz1a88 Qz1d9c Qz1733 Qz16f4 Qz177c Qz191e Qz1a85 Qzd57 Qz13e8 Qz5 Qz162.
Import Qz1a9a Qz9ec.
Open Scope N_scope.

Local Opaque evaluate guest_table guestAst.




Definition sk_safe (bs log a:word 64):=
w2n bs+80<=w2n(block_key_address bs) ->w2n(block_key_address bs)+64<=w2n log ->
w2n a+8<=w2n(block_key_address bs) \/ w2n(block_key_address bs)+64<=w2n a.

Theorem beacon_interval_rows {F}(s t:state 64 F)bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L:
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
(forall k,List.In k catalog_opcode_keys ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->
(forall k,List.In k rollback_counter_keys ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->
memaddrs t=memaddrs s ->be t=be s ->
(forall hp a,heap_ptr_at s hp ->w2n bs<=w2n a ->w2n a+8<=w2n hp ->sk_safe bs log a ->memory t a=memory s a) ->
floored_rows s bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L ->
floored_rows t bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L.
Proof.
intros Before After G J D B W Rows.
assert(Live:rollback_live s bs pl rows n bo arr tx floor log kbuf address builder msg fence first).
{ apply(floored_live_live s bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo).
destruct Rows as(prior & (rn & State) & Bound);exists prior;split;[exists rn,L;exact State|exact Bound]. }
pose proof Rows as(_ & (_ & _ & _ & _ & _ & RM & _ & Ext & _) & _).
pose proof RM as(hp & old & fresh & warm & Lay).
pose proof Lay as(H & A & Max & _ & _ & _ & _ & _ & _ & _ & _ & Tx & _ & Group & _).
assert(Keep:forall a,wit_footprint s bs pl rows n bo arr tx log builder msg fence first kbuf a ->memory t a=memory s a).
{ intros a I;apply(W hp a H).
- exact(rollback_footprint_above_block s bs pl rows n bo arr tx log builder msg fence first kbuf a RM ltac:(lia) I).
- exact(wit_below s bs pl rows n bo arr tx floor log kbuf address builder msg fence first hp a Before After Live H I).
- intros Low High;exact(rollback_footprint_sk_buffer s bs pl rows n bo arr tx log builder msg fence first kbuf a RM Low High ltac:(lia) I). }
assert(Pt:heap_ptr_at t hp)by(unfold heap_ptr_at;rewrite G by(cbn;tauto);exact H).
destruct(wfootprint_tables s t bs pl rows n bo arr tx log kbuf builder msg fence first hp hp H Pt A
(conj(N.le_refl _)Max)D B Keep L ltac:(apply G;cbn;tauto) ltac:(apply G;cbn;tauto) RM Ext)as((top & old' & fresh' & warm' & New) & Et).
pose proof(heap_fold t hp top Pt(proj1 New))as E;subst top.
refine(query_rows_preserved s t bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo hp hp old fresh warm old' fresh' warm' L
Rows Lay New (N.le_refl _) After D B _ _ _ Et _ _).
- intros key In;destruct In as[<-|[<-|[<-|[<-|[<-|[]]]]]];first [apply J;cbn;tauto|apply G;cbn;tauto].
- intros a C;apply Keep;right;now left.
- intros a C;apply Keep;right;right;right;now left.
- intros off r I Slot Tr b len a Seg C.
pose proof(mutable_member s tx hp hp off r old fresh warm _ Tx Group I Slot Tr)as InR.
apply Keep;right;right;right;right;exists r,b,len;split;[|auto].
left;exists hp,old,fresh,warm,L;exact(conj Lay(conj Ext(in_or_app _ _ _(or_intror InR)))).
- intros r I b len a Seg C;apply Keep;right;right;right;right;exists r,b,len;split;[|auto].
left;exists hp,old,fresh,warm,L;exact(conj Lay(conj Ext(in_or_app _ _ _(or_introl I)))).
Qed.
End Qz2176.

Module Qz2177.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzd6b Qz12f1 Qz1bae Qz2f9 Qz1918 Qz6b5 Qz6b3 Qzdb Qz3 Qz2f5 Qz1bf Qz46 Qze5 Qzd8a Qz99a Qz11fa Qz17 Qz90 Qzed6 Qz2ff Qzef9 Qz19d Qz7e Qz13e8 Qz1919 Qz1bac Qzdea Qz5 Qz67b Qz1d Qz13e9 Qz6b0 Qzc97 Qz162 Qz1c57 Qzd66 Qz889 Qz4b.
Open Scope N_scope.
Import Parameters.
Local Opaque guest_table guestAst evaluate dispatcher.
Local Example dispatch_keeps_bs:keeps_key(strlit "bs")after_init_name frame_dispatch_call=true.
Proof. vm_compute;reflexivity. Qed.

Import Parameters.

Definition outside_ancestor (bs a:word 64):=w2n a<w2n bs+56 \/w2n bs+72<=w2n a.
Theorem ancestor_sparse_dispatch {F}(start s t:state 64 F) ev rec op bs:
mapped start ->reached Qz1d.entry_call start frame_dispatch_call s ->ancestor_dispatch_check op=true ->
eval s frame_opcode_fetch=Some(ValWord op) ->frame_record ev ->scratchStart<=w2n rec ->
w2n rec+104<=w2n ev ->startup_stack s ev rec ->FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) ->w2n bs+80<=scratchStart ->
evaluate(frame_dispatch_call,s)=(None,t) ->
startup_stack t ev rec /\(forall k,List.In k catalog_opcode_keys ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) /\
forall a,outside_ancestor bs a ->w2n a+8<=scratchStart ->memory t a=memory s a.
Proof.
intros M Site Check Fetch Fr Rec Gap St Bs Lb Call.
pose proof(path_mapped _ _ _ _ M Site)as Ms.
apply(dispatch_frame_hole s t ev rec _(outside_ancestor bs)Fetch Ms Fr Rec Gap St);[|exact Call].
pose proof(reached_dispatch_entry frame_dispatch_call s s t op(proj1 Ms)(reached_root _ _)Fetch Call)as At.
set(P:=fun x=>catalog_hole s x ev rec(outside_ancestor bs)).
intros z r Run Good.
refine(checked_opcode_effects frame_dispatch_call s P
(fun x y D0 _ _=>catalog_hole_data s x y ev rec(outside_ancestor bs)D0)ancestor_boundary _ Ms 5 op
(dispatch_entry s op)z r Check eq_refl At(conj St(conj(fun _ _=>eq_refl)(fun _ _ _=>eq_refl)))Run Good).
intros site f args B Here x p ls rt o u Visit(Sx & Kx & Wx)Enter Body Flow.
apply orb_true_iff in B as[Basic|Action].
- destruct(stack_call_catalog_observation frame_dispatch_call s x ev rec Ms Fr site f args Basic Here x p ls rt o u Visit
(conj Sx(conj(fun _ _=>eq_refl)(fun _ _=>eq_refl)))Enter Body Flow)as(Su & Ku & Wu).
exact(conj Su(conj(fun k0 I=>eq_trans(Ku k0 I)(Kx k0 I))(fun a A B0=>eq_trans(Wu a B0)(Wx a A B0)))).
- apply bool_decide_spec in Action;subst f.
pose proof(path_code _ _(proj1 Ms)_ _ Visit)as C.
assert(Dd:FLOOKUP guest_table(strlit "track_ancestor_access")=Some([(strlit "offset",One)],(function_body guestFn_track_ancestor_access,One)))by(vm_compute;reflexivity).
pose proof Enter as(vs & _ & Look & _);rewrite C in Look.
destruct(unary_entry_value _ _ _ _ _ _ _ _ Dd Look)as(off & _ & Of & ->).
set(en:=set_locals ls(dec_clock x))in *.
assert(Bx:FLOOKUP(globals en)(strlit "bs")=Some(ValWord bs)).
{ change(FLOOKUP(globals x)(strlit "bs")=Some(ValWord bs)).
rewrite(proj2(reached_keeps_key _ _(proj1 block_pointer_after_init)_ _ _ _(proj1 Ms)dispatch_keeps_bs Visit));exact Bs. }
destruct o as[[| | | |ret|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Flow;subst tag.
exfalso;exact(primitive_evm_error_free_sound _(primitive_evm_safe_callee_sound 6)(function_body guestFn_track_ancestor_access)ltac:(vm_compute;reflexivity)en u _ C Body). }
assert(Bound:w2n bs+80<dimword 64)by(pose proof(w2n_lt heap_limit)as Hl;change(w2n heap_limit)with scratchStart in Hl;lia).
pose proof(ancestor_return_word_frame en u bs off(n2w 0)ret Bx Of Bound ltac:(left;change(w2n(n2w 0:word 64))with 0;lia)Body)as(G & _).
assert(Keep:forall a,w2n bs+72<=w2n a ->memory u a=memory x a)by(intros a A;exact(proj2(ancestor_return_word_frame en u bs off a ret Bx Of Bound(or_intror A)Body))).
assert(Field:forall off0,off0<=232 ->gas_cell u ev off0=gas_cell x ev off0).
{ intros off0 H;unfold gas_cell;apply Keep;destruct Fr as(R & Fit & _);change(w2n ev+280<=2965299200)in Fit.
rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia. }
assert(Gx:globals u=globals x)by exact G.
destruct Sx as(Ex & Cx & Empty & base & h & cap & fp & sp & B0 & H & Cap & Rest).
split.
+ split;[unfold active_child in *;rewrite Gx;exact Ex|split;[rewrite Gx;exact Cx|split]].
* destruct Empty as(w & E);exists w;rewrite Gx;exact E.
* exists base,h,cap,fp,sp;rewrite !Field by lia;rewrite !Gx;auto.
+ split;[intros k0 I;rewrite Gx;exact(Kx k0 I)|].
intros a A Bnd;exact(eq_trans(proj2(ancestor_return_word_frame en u bs off a ret Bx Of Bound A Body))(Wx a A Bnd)).
Qed.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qzd6b Qz12f1 Qz1bae Qz2f9 Qz1918 Qz6b5 Qz6b3 Qzdb Qz3 Qz2f5 Qz1bf Qz46 Qze5 Qzd8a Qz99a Qz11fa Qz17 Qz90 Qzed6 Qz2ff Qzef9 Qz19d Qz7e Qz13e8 Qz1919 Qz1bac Qzdea Qz5 Qz67b Qz1d Qz13e9 Qz6b0 Qzc97 Qz162 Qz1c57 Qzd66 Qz889 Qz4b.
Open Scope N_scope.


Lemma ancestor_lookup_layout {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp stop old fresh warm:
runtime_lookup_layout s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ->heap_ptr_at t stop ->
aligned 3 stop ->w2n hp<=w2n stop<=w2n heap_limit ->
FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") ->
memaddrs t=memaddrs s ->be t=be s ->(forall a,outside_ancestor bs a ->w2n a+8<=w2n hp ->memory t a=memory s a) ->
runtime_lookup_layout t bs pl rows n bo arr tx log builder msg fence first stop old fresh warm.
Proof.
intros (H & Ah & Hi & BsFit & TxFit & Floor & Top & First & Bs & Ts & Block & Tx & Warm & Gr & Unique & Bounds) Stop Al Span BG TG Dom Byte Keep.
split;[exact Stop|split;[exact Al|split;[lia|split;[exact BsFit|split;[exact TxFit|split;[exact Floor|split;[exact Top|split;[lia|]]]]]]]].
split;[rewrite BG;exact Bs|split;[rewrite TG;exact Ts|]].
split.
- assert(Fields:forall row,List.In row(block_rows++[account_index_table]) ->gas_cell t bs(record_offset row)=gas_cell s bs(record_offset row)).
{ intros row In;unfold gas_cell;apply Keep.
- unfold outside_ancestor;rewrite frame_slot_offset by(pose proof(w2n_lt hp);pose proof(planned_offsets 56 block_rows eq_refl)as Off;apply in_app_or in In as[Old|[<-|[]]];[specialize(Off row Old);lia|change(record_offset account_index_table)with 72;lia]).
apply in_app_or in In as[Old|[<-|[]]];[left;pose proof(planned_offsets 56 block_rows eq_refl row Old);lia|right;change(record_offset account_index_table)with 72;lia].
- assert(record_offset row<=72)by(apply in_app_or in In as[Old|[<-|[]]];[pose proof(planned_offsets 56 block_rows eq_refl row Old);lia|reflexivity]).
rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia. }
clear Tx Warm Gr Unique Bounds. revert Fields.
induction Block as[|row item more tail Entry Rest IH];intro Fields;constructor.
+ destruct Entry as((D & V) & Width & Stride);split;[split;[rewrite Dom;exact D|rewrite(Fields _ (or_introl eq_refl));exact V]|exact(conj Width Stride)].
+ apply IH;intros row' In;exact(Fields row' (or_intror In)).
- split.
+ apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x [L E];apply Keep;[right;lia|lia]]|exact Tx].
intros row I;unfold tx_rows in I;cbn[List.In]in I;repeat destruct I as[<-|I];try contradiction;reflexivity || (vm_compute;discriminate).
+ split.
* apply(transfer_table_bindings s t msg _ _ 176 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x [L E];apply Keep;[right;lia|lia]]|exact Warm].
intros row [<-|[<-|[]]];vm_compute;discriminate.
* split;[|split;[exact Unique|intros b len O;specialize(Bounds b len O);lia]].
apply(runtime_group_data_frame s t hp stop _ _ Gr (proj1 Span) Dom Byte);intros r b len a I Seg Word.
destruct(proj1 Gr r I)as(Ready & Away).
assert(Pfx:message_table_regions bs pl rows n bo arr tx log builder fence first (n2w 88)(w2n bs+80-88))
by(left;left;right;right;right;right;right;split;reflexivity).
pose proof(table_segment_above_block s hp r bs b len Ready Seg (Away _ _ _ _ Pfx Seg)).
destruct Ready as(Base & Width & Wide & Rep).
destruct(reusable_table_contents_segments s hp _ _ _ _ Rep Base Wide b len Seg)as(_ & _ & End).
unfold contained_word in Word;apply Keep;[right;lia|lia].
Qed.
End Qz2177.

Module Qz2178.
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
Import Qz1925 Qz1a92 Qz1a87 Qz1a88 Qz1d9c Qz1733 Qz16f4 Qz177c Qz191e Qz1a85 Qzd57 Qz13e8 Qz5 Qz162.
Import Qz1a9a Qz9ec.
Open Scope N_scope.

Local Opaque evaluate guest_table guestAst.





Import Qz2177 Qzdea Qz11fa Qzd6c Qz1715 Qz1714 Qzd6b Qz67b Qz9fd.

Lemma ancestor_counter:counter_route(n2w 64)=true.
Proof. vm_compute;reflexivity. Qed.

Lemma ancestor_group_words {F}(s t:state 64 F)bs pl rows n bo arr tx log builder fence first hp group:
reusable_instance_group s hp(message_table_regions bs pl rows n bo arr tx log builder fence first)group ->
(forall a,outside_ancestor bs a ->w2n a+8<=w2n hp ->memory t a=memory s a) ->
forall r b len a,List.In r group ->instance_segments r b len ->contained_word b len a ->memory t a=memory s a.
Proof.
intros Group W r b len a I Seg [Lo Hi].
pose proof(runtime_group_row_above_block s bs pl rows n bo arr tx log builder fence first hp group r b len Group I Seg).
destruct(proj1(proj1 Group r I))as(Base & _ & Stride & Ready).
pose proof(reusable_table_contents_segments s hp _ _ _ _ Ready Base Stride b len Seg).
apply W;[right;lia|lia].
Qed.

Theorem ancestor_rows {F}(s t:state 64 F)bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L hp old fresh warm:
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
(forall k,List.In k catalog_opcode_keys ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->
(forall k,List.In k rollback_counter_keys ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->
memaddrs t=memaddrs s ->be t=be s ->
(forall a,outside_ancestor bs a ->w2n a+8<=w2n hp ->memory t a=memory s a) ->
runtime_lookup_layout s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ->
runtime_lookup_layout t bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ->
floored_rows s bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L ->
floored_rows t bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L.
Proof.
intros Before After G J Dom Byt W Lay Layt Rows.
pose proof Rows as(_ & (_ & _ & _ & _ & _ & _ & _ & Ext & _) & _).
pose proof Lay as(H & A & Max & BT & TF & FM & MF & FH & _ & _ & _ & Tx & _ & Group & _).
pose proof(proj1 Layt)as Pt.
destruct(Ext hp old fresh warm Lay)as(Gr & Ne).
pose proof(ancestor_group_words s t bs pl rows n bo arr tx log builder fence first hp _ Gr W)as Keep.
refine(query_rows_preserved s t bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo hp hp old fresh warm old fresh warm L
Rows Lay Layt (N.le_refl _) After Dom Byt _ _ _ _ _ _).
- intros key In;destruct In as[<-|[<-|[<-|[<-|[<-|[]]]]]];first [apply J;cbn;tauto|apply G;cbn;tauto].
- intros a [Lo Hi];apply W;[right;lia|lia].
- intros a [Lo Hi];apply W;[right;lia|lia].
- assert(Gt:reusable_instance_group t hp(message_table_regions bs pl rows n bo arr tx log builder fence first)(L++(old++fresh)++warm))
by exact(runtime_group_data_frame s t hp hp _ _ Gr (N.le_refl _) Dom Byt Keep).
intros hq o2 f2 w2 Lay2.
pose proof Layt as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bl & Tl & Wl & _).
pose proof Lay2 as(Hq2 & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bo & To & Wo & Gr2 & _).
pose proof(heap_fold t hp hq Pt Hq2)as Eq;subst hq.
assert(RdA:forall x,List.In x((old++fresh)++warm) ->reusable_instance_ready t hp x)by(intros x I;exact(proj1(proj1 Gt x(in_or_app _ _ _(or_intror I))))).
assert(RdB:forall x,List.In x((o2++f2)++w2) ->reusable_instance_ready t hp x)by(intros x I;exact(proj1(proj1 Gr2 x I))).
assert(Eo:o2=old)by(apply(rows_unique t bs _ hp hp o2 old Bo Bl);intros x I;[apply RdB|apply RdA];apply in_or_app;left;apply in_or_app;left;exact I).
assert(Ef:f2=fresh)by(apply(rows_unique t tx _ hp hp f2 fresh To Tl);intros x I;[apply RdB|apply RdA];apply in_or_app;left;apply in_or_app;right;exact I).
assert(Ew:w2=warm)by(apply(rows_unique t msg _ hp hp w2 warm Wo Wl);intros x I;[apply RdB|apply RdA];apply in_or_app;right;exact I).
subst o2 f2 w2;exact(conj Gt Ne).
- intros off r I Slot Tr b len a Seg C.
pose proof(mutable_member s tx hp hp off r old fresh warm _ Tx Group I Slot Tr)as InR.
exact(Keep r b len a (in_or_app _ _ _(or_intror InR)) Seg C).
- intros r I b len a Seg C;exact(Keep r b len a (in_or_app _ _ _(or_introl I)) Seg C).
Qed.
End Qz2178.

Module Qz2179.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1ace Qz1cb6 Qz1cba Qz20ce Qz20b5 Qz2068 Qz20cd Qz20db Qzd62 Qz3 Qzf3a Qz455 Qz2f5 Qz456 Qz1 Qz160b Qz1bf Qz1c5 Qz1c6 Qze5 Qz1c2 Qz45a Qzf43 Qz11fa Qzf Qz17 Qzf3f Qz2a3 Qz2c4 Qz2ff Qz3c Qz1911 Qzef9 Qz19d Qz7e Qz12f9 Qz50 Qz1985 Qz197d Qz1a3 Qz160c Qz5 Qz67b Qz1d Qz162 Qzc31.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Parameters.


Import SourceSemantics.

Import Qz2062 Qz1bec Qz20fd Qz1f41 Qz1cc4 Qz1d6e Qz1925 Qzd57 Qz1403 Qz1402.

Import Qz2176 Qz2157 Qz1f39 Qzd6b Qzdf9 Qz9fd Qz13e8 Qz1ccc.
Import Qz2177 Qz2178 Qz1bae.
Lemma blockhash_storage_layout {F}(start s t:state 64 F)bs pl rows n bo arr tx log buf address msg fence first lo kb ev rec:
mapped start ->reached Qz1d.entry_call start frame_dispatch_call s ->
eval s frame_opcode_fetch=Some(ValWord(n2w 64)) ->frame_record ev ->
scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->startup_stack s ev rec ->
evaluate(frame_dispatch_call,s)=(None,t) ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
storage_layout start t bs pl rows n bo arr tx log buf address msg fence first lo kb.
Proof.
intros M0 Site Fetch Fr Lo Gap Stack Call Before After (ws & item & Ls & Work & PW & Placed & Loc & C & SepL & Rows).
pose proof(path_mapped _ _ _ _ M0 Site)as M.
pose proof(cache_slot_below_block s ws bs item (proj1 C) Placed)as(_ & Span).
pose proof C as((h & H0 & A0 & Cap & L & R) & KeyAway & BufAway & hp & old & fresh & warm & Lay & Sep).
pose proof Lay as(H & A & Max & BT & TF & FM & MF & FH & Bs & _).
assert(h=hp)by(unfold heap_ptr_at in H,H0;rewrite H in H0;injection H0;auto).
subst h.
change(w2n hp<=scratchStart)in Max.
destruct(ancestor_sparse_dispatch start s t ev rec _ bs M0 Site ancestor_byte_checked Fetch Fr Lo Gap Stack Bs ltac:(lia) Call)
as(St & G & Mem).
pose proof(dispatch_counter_frame s t _ M Fetch ancestor_counter Call)as J.
destruct(evaluate_invariants _ _ _ _ Call)as(Dom & _ & Byte & _).
assert(W:forall a,outside_ancestor bs a ->w2n a+8<=w2n hp ->memory t a=memory s a)
by(intros a B D;apply Mem;[exact B|lia]).
assert(Pt:heap_ptr_at t hp)by(unfold heap_ptr_at;rewrite G by(cbn;tauto);exact H).
pose proof(ancestor_lookup_layout s t bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first hp hp old fresh warm
Lay Pt A (conj(N.le_refl _)Max) ltac:(apply G;cbn;tauto) ltac:(apply G;cbn;tauto) Dom Byte W)as Post.
exists ws,item,Ls;split;[exact Work|split;[exact PW|split]].
- apply(cache_placed_slab s t ws bs item kb pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first C Placed).
intros;apply W;[left|];lia.
- split;[exact Loc|split].
2:{ split;[exact SepL|].
exact(ancestor_rows s t bs pl rows n bo arr tx first log(n2w 0)address (BuilderKeyBuffer buf) msg fence first lo Ls hp old fresh warm
Before After G J Dom Byte W Lay Post Rows). }
split.
+ exists hp;refine(conj Pt(conj A(conj Cap(conj L _)))).
refine(cache_regions_frame s t hp hp ws item R (N.le_refl _) _ Dom Byte _).
* exact(run_keeps_key _ _ (proj1 ws_pointer_after_init) (frame_dispatch_call,s) (proj1 M) eq_refl _ _ Call).
* intros c len q Seg Fit;apply W.
-- unfold contained_word,outside_ancestor in *;destruct Seg as[(-> & ->)|Seg];[lia|].
destruct(Loc c len Seg)as[Pair|High];lia.
-- pose proof(cache_regions_fit s hp ws item L R c len Seg)as(_ & _ & End).
unfold contained_word in Fit;lia.
+ split;[exact KeyAway|split;[exact BufAway|]].
exists hp,old,fresh,warm;exact(conj Post Sep).
Qed.
End Qz2179.

Module Qz217a.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1ace Qz1cb6 Qz1cba Qz20ce Qz20b5 Qz2068 Qz20cd Qz20db Qzd62 Qz3 Qzf3a Qz455 Qz2f5 Qz456 Qz1 Qz160b Qz1bf Qz1c5 Qz1c6 Qze5 Qz1c2 Qz45a Qzf43 Qz11fa Qzf Qz17 Qzf3f Qz2a3 Qz2c4 Qz2ff Qz3c Qz1911 Qzef9 Qz19d Qz7e Qz12f9 Qz50 Qz1985 Qz197d Qz1a3 Qz160c Qz5 Qz67b Qz1d Qz162 Qzc31.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Parameters.


Import SourceSemantics.

Import Qz2062 Qz1bec Qz20fd Qz1f41 Qz1cc4 Qz1d6e Qz1925 Qzd57 Qz1403 Qz1402.

Import Qz2176 Qz2157 Qz1f39 Qzd6b Qzdf9 Qz9fd Qz13e8 Qz1ccc Qz9ec.
Lemma interval_storage_layout {F}(start a b:state 64 F)bs pl rows n bo arr tx log buf address msg fence first lo kb:
mapped a ->w2n pl+64<=w2n bs ->
evaluate(frame_dispatch_call,a)=(None,b) ->
(forall k,List.In k catalog_opcode_keys ->FLOOKUP(globals b)k=FLOOKUP(globals a)k) ->
(forall hp q,heap_ptr_at a hp ->w2n pl<=w2n q ->w2n q+8<=w2n hp ->sk_safe bs log q ->memory b q=memory a q) ->
(forall k,List.In k Qz1925.rollback_counter_keys ->FLOOKUP(globals b)k=FLOOKUP(globals a)k) ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
storage_layout start a bs pl rows n bo arr tx log buf address msg fence first lo kb ->
storage_layout start b bs pl rows n bo arr tx log buf address msg fence first lo kb.
Proof.
intros M PL Body Keys W J Before After (ws & item & Ls & Work & PW & Placed & Loc & C & SepL & Rows).
pose proof C as((h & H & A & Cap & L & R) & KeyAway & BufAway & hp & old & fresh & warm & Layout & Sep).
pose proof Layout as(P & Al & Max & BT & TF & FM & MF & FH & _).
assert(h=hp)by(unfold heap_ptr_at in P;rewrite H in P;injection P;auto).
subst h.
pose proof(cache_slot_below_block a ws bs item (proj1 C) Placed)as(_ & Span).
destruct(evaluate_invariants _ _ _ _ Body)as(D & _ & B & _).
assert(Hb:heap_ptr_at b hp)by(unfold heap_ptr_at;rewrite Keys;[exact H|cbn;tauto]).
exists ws,item,Ls;split;[exact Work|split;[exact PW|split]].
- apply(cache_placed_slab a b ws bs item kb pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first C Placed).
intros;apply(W hp _ H);unfold sk_safe;lia.
- split;[exact Loc|split].
2:{ split;[exact SepL|].
refine(beacon_interval_rows a b bs pl rows n bo arr tx first log (n2w 0) address (BuilderKeyBuffer buf) msg fence first lo Ls Before After Keys J D B _ Rows).
intros top q Ptr I Z S;apply(W top q Ptr);lia || assumption. }
split.
+ exists hp;refine(conj Hb(conj A(conj Cap(conj L _)))).
refine(cache_regions_frame a b hp hp ws item R (N.le_refl _) _ D B _).
* exact(run_keeps_key _ _ (proj1 ws_pointer_after_init) (frame_dispatch_call,a) (proj1 M) eq_refl _ _ Body).
* intros c len q Seg Fit;apply(W hp q H);
pose proof(cache_regions_fit a hp ws item L R c len Seg)as(_ & _ & End);
unfold contained_word in Fit;unfold sk_safe;destruct Seg as[(-> & ->)|Seg];try lia;
destruct(Loc c len Seg)as[Pair|High];lia.
+ split;[exact KeyAway|split;[exact BufAway|]].
exists hp,old,fresh,warm;split;[|exact Sep].
refine(runtime_lookup_layout_frame a b bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first hp hp old fresh warm Layout Hb Al (conj(N.le_refl _)Max) _ _ D B _).
* apply Keys;cbn;tauto.
* apply Keys;cbn;tauto.
* intros q Cell;apply(W hp q H).
-- pose proof(lookup_layout_above_block _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Layout q Cell);lia.
-- exact(lookup_layout_below _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Layout q Cell).
-- intros K1 K2.
destruct Cell as[I|[I|[I|(r & c & len & I & Seg & Fq)]]];unfold contained_word in *;try lia.
pose proof Layout as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Group & _).
destruct(proj1 Group r I)as(_ & Away).
assert(Key:message_table_regions bs pl rows n bo arr tx log (BuilderKeyBuffer buf) fence first (block_key_address bs) 64)
by(left;apply Qzdf9.active_key_region).
specialize(Away _ _ c len Key Seg);unfold segment_apart in Away;lia.
Qed.
End Qz217a.

Module Qz217b.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1ace Qz1cd5 Qz1cd4 Qz1c55 Qz1b9f Qz1cb6 Qz1cba Qz1cc4 Qz2095 Qz20cd Qzd62 Qz2f5 Qz437 Qz160b Qz1bf Qz1702 Qz5eb Qz1ccc Qz11fa Qz17 Qz2ff Qz14f4 Qz12f8 Qz7e Qz12f9 Qz50 Qz160c Qz5 Qz67b Qz1d Qz162 Qz4b Qzc31.
Import Qze5f Qz13e8.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Parameters.


Import SourceSemantics.


Example dispatch_digit_observer:digit_observer_checked invokes_dispatch=true.
Proof. vm_compute;reflexivity. Qed.

Section Cache.
Context {F:Type}(start:state 64 F)(bs pl rows n bo arr tx log buf msg fence first:word 64).
Local Abbreviation C:=(fun x:state 64 F=>sload_head_cache start (state_frame x) bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first).


Import ListNotations.
Lemma cache_dispatch_frame (a b:state 64 F):
mapped a ->evaluate(frame_dispatch_call,a)=(None,b) ->
(forall k,List.In k table_global_keys ->FLOOKUP(globals b)k=FLOOKUP(globals a)k) ->
(forall kb ws item hp old fresh warm,
FLOOKUP(globals a)evm_key_name=Some(ValWord kb) ->
witness_cache_after_workspaces start ws ->
cache_prefix (state_frame a) ws item kb bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first ->
witness_storage_cache (state_frame a) hp ws item ->
runtime_lookup_layout (state_frame a) bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first hp old fresh warm ->
forall q,w2n q+8<=w2n hp ->
((exists c len,cache_regions ws item c len /\contained_word c len q) \/
lookup_layout_cell bs tx msg (List.app (List.app old fresh) warm) q) ->memory b q=memory a q) ->
C a ->C b.
Proof.
intros M Body Keys Keep Cache kb Key.
assert(K:FLOOKUP(globals a)evm_key_name=Some(ValWord kb)).
{ pose proof(run_keeps_key _ _ (proj1(proj2(proj2 evm_startup_checks))) (frame_dispatch_call,a) (proj1 M) eq_refl _ _ Body)as Eq;cbn[snd]in Eq;rewrite <-Eq;exact Key. }
destruct(Cache kb K)as(ws & item & Work & Record & Input).
pose proof Input as((h & H & A & Cap & L & R) & KeyAway & BufAway & hp & old & fresh & warm & Layout & Sep).
pose proof Layout as(P & Al & Max & _).
assert(h=hp)by(change(heap_ptr_at a h)in H;change(heap_ptr_at a hp)in P;unfold heap_ptr_at in H,P;rewrite H in P;injection P;auto).
subst h.
specialize(Keep kb ws item hp old fresh warm K Work Input R Layout).
destruct(evaluate_invariants _ _ _ _ Body)as(D & _ & B & _).
assert(Hb:heap_ptr_at b hp)by(unfold heap_ptr_at;rewrite Keys;[exact H|cbn;tauto]).
exists ws,item;split;[exact Work|split;[exact Record|split]].
- exists hp;split;[exact Hb|split;[exact A|split;[exact Cap|split;[exact L|]]]].
refine(cache_regions_frame (state_frame a)(state_frame b) hp hp ws item R (N.le_refl _) _ D B _).
+ exact(run_keeps_key _ _ (proj1 ws_pointer_after_init) (frame_dispatch_call,a) (proj1 M) eq_refl _ _ Body).
+ intros c len q Seg Fit;apply Keep;[|left;exists c,len;auto].
pose proof(cache_regions_fit (state_frame a) hp ws item L R c len Seg)as(_ & _ & End).
unfold contained_word in Fit;lia.
- split;[exact KeyAway|split;[exact BufAway|]].
exists hp,old,fresh,warm;split;[|exact Sep].
refine(runtime_lookup_layout_frame (state_frame a)(state_frame b) bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first hp hp old fresh warm Layout Hb Al (conj(N.le_refl _)Max) _ _ D B _).
+ apply Keys;cbn;tauto.
+ apply Keys;cbn;tauto.
+ intros q Cell;apply Keep;[|now right];exact(lookup_layout_below (state_frame a) bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first hp old fresh warm Layout q Cell).
Qed.


End Cache.

Section Initialized.
Variables bs pl rows n bo arr tx log buf msg fence first:word 64.
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Local Abbreviation C:=(fun start x:state 64 HostMemory.HostMemory=>sload_head_cache start (state_frame x) bs pl rows n bo arr tx log builder msg fence first).
Lemma arithmetic_cache input ctxt s0 k s t op:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->reached Qz1d.entry_call start frame_dispatch_call s ->read_arithmetic op ->
eval s frame_opcode_fetch=Some(ValWord(w2w op)) ->active_warm_driver bs pl rows n bo arr tx log builder msg fence first s ->evaluate(frame_dispatch_call,s)=(None,t) ->C start s ->C start t.
Proof.
intros D start M Site Check Fetch Warm Call.
destruct Warm as(ev & rec & a & b & Fr & Lo & Gap & St & Tables & _).
destruct(initialized_dispatch_after_digits input ctxt s0 k s D Site)as(block & ws & B & Wk & Fit).
pose proof Tables as(hp & old & fresh & warm & H & Al & Max & _ & _ & _ & _ & _ & Bs & _).
rewrite Bs in B;injection B as <-.
assert(Keep:(forall key,List.In key catalog_opcode_keys ->FLOOKUP(globals t)key=FLOOKUP(globals s)key) /\
forall p,w2n ws+640<=w2n p ->w2n p+8<=scratchStart ->memory t p=memory s p).
{ destruct Check as[C|C].
+ exact(proj2(arith_interval_dispatch input ctxt s0 k s t ev rec _ ws D Site
(proj1(forallb_forall _ _)arithmetic_dispatch_bytes _ C) Fetch Fr Lo Gap St Wk Call)).
+ exact(proj2(arith_interval_dispatch2 input ctxt s0 k s t ev rec _ ws D Site
(proj1(arith2_byte_checks _ C)) Fetch Fr Lo Gap St Wk Call)). }
destruct Keep as(Keys & Mem).

destruct(reached_digit_workspace start s invokes_dispatch frame_dispatch_call M (declaration_base _ _ _ D)
(declared_workspace_zero _ _ D) dispatch_digit_observer eq_refl Site)as(d & Origin & K & _).
rewrite Wk in K;injection K as <-.
refine(cache_dispatch_frame start bs pl rows n bo arr tx log buf msg fence first s t (path_mapped _ _ _ _ M Site) Call (fun key I=>Keys key (in_or_app _ _ _ (or_introl I))) _).
intros kb world item top olds new hot _ (_ & _ & (digits & Ptr & Room) & _) _ Cache Layout q End Cell.
unfold heap_ptr_at in Ptr,Origin;rewrite Origin in Ptr;injection Ptr as <-.
pose proof Layout as(_ & _ & Cap & _);change(w2n heap_limit)with scratchStart in Cap.
apply Mem;[|lia].
destruct Cell as[(c & len & Seg & Cell)|Cell].
- unfold contained_word in Cell;destruct Seg as[(-> & _)|Seg];[lia|].
destruct Cache as(_ & _ & _ & Before & Ready).
pose proof(instance_segment_after_header _ _ _ Ready _ _ Seg);lia.
- pose proof(lookup_layout_above_block _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Layout q Cell);lia.
Qed.
End Initialized.
End Qz217b.

Module Qz217c.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1cd5 Qz1cd4 Qz1c55 Qz1b9f Qz217b Qz1925 Qz2095 Qz13e7 Qz13e5 Qz2f5 Qz437 Qz1bf Qz1702 Qz5eb Qz17 Qz2ff Qz1911 Qzef9 Qz12f8 Qz7e Qz13e8 Qz5 Qzd2f Qz166d Qz1d.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Parameters.


Import SourceSemantics.



Local Example dispatch_storage_index:
keeps_key(builder_index_name true)after_builder_name frame_dispatch_call=true.
Proof. vm_compute;reflexivity. Qed.

Lemma arithmetic_counters (op:word 8):read_arithmetic op ->counter_route(w2w op)=true.
Proof.
unfold w2w;intros [[<-|[<-|[<-|[<-|[<-|[]]]]]]|[<-|[<-|[]]]];vm_compute;reflexivity.
Qed.

Lemma arithmetic_interval input ctxt s0 k s t op pl:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->reached Qz1d.entry_call start frame_dispatch_call s ->read_arithmetic op ->
eval s frame_opcode_fetch=Some(ValWord(w2w op)) ->evaluate(frame_dispatch_call,s)=(None,t) ->
digit_workspace_before start pl ->driver_stack_placed s ->
driver_stack_placed t /\
(forall key,List.In key catalog_opcode_keys ->FLOOKUP(globals t)key=FLOOKUP(globals s)key) /\
FLOOKUP(globals t)(builder_index_name true)=FLOOKUP(globals s)(builder_index_name true) /\
(forall key,List.In key Qz1925.rollback_counter_keys ->FLOOKUP(globals t)key=FLOOKUP(globals s)key) /\
forall a,w2n pl<=w2n a ->w2n a+8<=scratchStart ->memory t a=memory s a.
Proof.
intros D start M Site Check Fetch Call Low (ev & rec & Fr & Lo & Gap & St).
pose proof(path_mapped _ _ _ _ M Site)as Ms.
destruct(reached_digit_workspace start s invokes_dispatch frame_dispatch_call M (declaration_base _ _ _ D)
(declared_workspace_zero _ _ D) dispatch_digit_observer eq_refl Site)as(ws & Origin & Wk & _).
specialize(Low ws Origin).
assert(Keep:startup_stack t ev rec /\
(forall key,List.In key catalog_opcode_keys ->FLOOKUP(globals t)key=FLOOKUP(globals s)key) /\
forall p,w2n ws+640<=w2n p ->w2n p+8<=scratchStart ->memory t p=memory s p).
{ destruct Check as[C|C].
+ exact(arith_interval_dispatch input ctxt s0 k s t ev rec _ ws D Site
(proj1(forallb_forall _ _)arithmetic_dispatch_bytes _ C) Fetch Fr Lo Gap St Wk Call).
+ exact(arith_interval_dispatch2 input ctxt s0 k s t ev rec _ ws D Site
(proj1(arith2_byte_checks _ C)) Fetch Fr Lo Gap St Wk Call). }
destruct Keep as(Stack & Keys & Mem).
split;[exists ev,rec;exact(conj Fr(conj Lo(conj Gap Stack)))|split;[exact Keys|split]].
- exact(run_keeps_key _ _ (proj1 system_keeps_builder_globals)(frame_dispatch_call,s)(proj1 Ms)dispatch_storage_index _ _ Call).
- split;[exact(dispatch_counter_frame s t _ Ms Fetch (arithmetic_counters op Check) Call)|].
intros;apply Mem;lia.
Qed.
End Qz217c.

Module Qz217d.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzd6b Qzdf9 Qz1ace Qz217b Qz20cd Qzd62 Qz2f5 Qz1bf Qz22 Qz99a Qz1703 Qz1ba9 Qz1baa Qz1ccc Qz17 Qz90 Qz2ff Qz7e Qz50 Qz5 Qz67b Qz1d Qz9ec Qz6b7 Qzc6c Qz1c57 Qz4b.
Import Qze5f Qz13e8.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guest_table dispatcher guestAst.
Local Example tload_keeps_bs:keeps_key(strlit "bs")after_init_name frame_dispatch_call=true.
Proof. vm_compute;reflexivity. Qed.

Import Qz1ef3 Qz1d6e Qz1f34 Qzdb Qz3 Qz2f5 Qz160b Qz16f9 Qz1704 Qz1700 Qz16fe Qz16f5 Qz16ff Qz191e Qz1a85 Qz1bf Qz46 Qze5 Qz1703 Qz1ba9 Qzd57 Qz160d Qz17 Qz90 Qz2ff Qz60f Qz1911 Qzef9 Qz19d Qz996 Qz7e Qz51 Qz1a3 Qz160c Qz5 Qz1d Qz6b0 Qz1175 Qz175e.
Import Qz1f11 Qz1f10.

Import Qz2176 Qz1925 Qz1a48 Qz13e7 Qz166d Qz13e5 Qz437 Qzf0b Qz1baa.
Local Example tload_index:
keeps_key(builder_index_name true)after_builder_name frame_dispatch_call=true.
Proof. vm_compute;reflexivity. Qed.
Local Example tload_counter:counter_route(n2w 92)=true.
Proof. vm_compute;reflexivity. Qed.

Theorem beacon_tload_interval input ctxt s0 k sys s t bs pl tx msg fence first owns log:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
mapped start ->reached Qz1d.entry_call start main sys ->reached main sys frame_dispatch_call s ->
eval s frame_opcode_fetch=Some(ValWord(n2w 92)) ->evaluate(frame_dispatch_call,s)=(None,t) ->
installed_key_before start pl ->w2n pl+64<=w2n bs ->w2n(block_key_address bs)+64<=w2n log ->
runtime_tables_owning s bs tx msg fence first owns ->driver_stack_placed s ->
driver_stack_placed t /\
(forall key,List.In key catalog_opcode_keys ->FLOOKUP(globals t)key=FLOOKUP(globals s)key) /\
FLOOKUP(globals t)(builder_index_name true)=FLOOKUP(globals s)(builder_index_name true) /\
(forall key,List.In key Qz1925.rollback_counter_keys ->FLOOKUP(globals t)key=FLOOKUP(globals s)key) /\
forall a,w2n pl<=w2n a ->w2n a+8<=scratchStart ->sk_safe bs log a ->memory t a=memory s a.
Proof.
intros D start main M Sys Path Fetch Call KeyFloor PL KeyGap
(hp & old & fresh & warm & Ptr & A & Top & BT & TF & FM & MF & FH & Bs & Ts & _) (ev & rec & Fe & LowR & Gap & St).
pose proof(reached_trans _ _ _ _ _ _ Sys Path)as Site.
pose proof(path_mapped _ _ _ _ M Site)as Ms.
pose proof(Qz437.declaration_base guestAst _ s0 D)as Base.
change(w2n hp<=scratchStart)in Top.
destruct(initialized_dispatch_key_order input ctxt s0 k s bs tx D Site Bs Ts BT ltac:(change(w2n heap_limit)with scratchStart;lia))as(Ok1 & Ok2).
assert(Fresh:reached Qz1d.entry_call start Qz996.fresh_tx_call sys).
{ eapply reached_child;[exact Sys|unfold main;rewrite sys_shape;constructor]. }
destruct(initialized_storage_key_buffer start sys Qz996.fresh_tx_call M Base ltac:(vm_compute;reflexivity)Fresh)
as(kb & Low & _ & Init & Ksys & _).
destruct evm_startup_checks as(_ & _ & Stable & _).
destruct fresh_checks as(_ & _ & Keep).
assert(Key:FLOOKUP(globals s)evm_key_name=Some(ValWord kb)).
{ rewrite(proj2(reached_keeps_key _ _ Stable _ _ _ _ (path_code _ _ (proj1 M) _ _ Sys) Keep Path));exact Ksys. }
specialize(KeyFloor kb Init).
assert(Sk:forall q u,reached frame_dispatch_call s q u ->FLOOKUP(globals u)sk_key=Some(ValWord(block_key_address bs))).
{ intros q u R;destruct(initialized_dispatch_storage_key input ctxt s0 k s q u D Site R)as(b' & B' & K').
rewrite(proj2(reached_keeps_key _ _(proj1 block_pointer_after_init)_ _ _ _(proj1 Ms)tload_keeps_bs R))in B'.
rewrite Bs in B';injection B' as <-;exact K'. }
destruct(tload_hole_dispatch input ctxt s0 k s t ev rec kb(block_key_address bs)D Site Fetch Fe LowR Gap St Key Sk ltac:(lia) ltac:(lia) Call)as(Stack & Keys & W).
split;[exists ev,rec;exact(conj Fe(conj LowR(conj Gap Stack)))|split;[exact Keys|split]].
- exact(run_keeps_key _ _ (proj1 system_keeps_builder_globals)(frame_dispatch_call,s)(proj1 Ms)tload_index _ _ Call).
- split;[exact(dispatch_counter_frame s t _ Ms Fetch tload_counter Call)|].
intros a X Y Safe;specialize(Safe Ok1 KeyGap);apply W;[unfold tload_keep;lia|exact Y].
Qed.

Import Qz2095 Qz217c Qzd2f.
Theorem beacon_read_interval input ctxt s0 k sys s t (op:word 8) bs pl tx msg fence first owns log:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
mapped start ->reached Qz1d.entry_call start main sys ->reached main sys frame_dispatch_call s ->
(read_arithmetic op \/w2n op=92) ->eval s frame_opcode_fetch=Some(ValWord(w2w op)) ->evaluate(frame_dispatch_call,s)=(None,t) ->
digit_workspace_before start pl ->installed_key_before start pl ->w2n pl+64<=w2n bs ->w2n(block_key_address bs)+64<=w2n log ->
runtime_tables_owning s bs tx msg fence first owns ->driver_stack_placed s ->
driver_stack_placed t /\
(forall key,List.In key catalog_opcode_keys ->FLOOKUP(globals t)key=FLOOKUP(globals s)key) /\
FLOOKUP(globals t)(builder_index_name true)=FLOOKUP(globals s)(builder_index_name true) /\
(forall key,List.In key Qz1925.rollback_counter_keys ->FLOOKUP(globals t)key=FLOOKUP(globals s)key) /\
forall a,w2n pl<=w2n a ->w2n a+8<=scratchStart ->sk_safe bs log a ->memory t a=memory s a.
Proof.
intros D start main M Sys Path Kind Fetch Call Digits KeyFloor PL KeyGap Tables Stack.
destruct Kind as[Ar|Code].
- destruct(arithmetic_interval input ctxt s0 k s t op pl D M (reached_trans _ _ _ _ _ _ Sys Path)
Ar Fetch Call Digits Stack)as(St & G & I & J & W).
exact(conj St(conj G(conj I(conj J(fun a L H _=>W a L H))))).
- unfold w2w in Fetch;rewrite Code in Fetch.
exact(beacon_tload_interval input ctxt s0 k sys s t bs pl tx msg fence first owns log
D M Sys Path Fetch Call KeyFloor PL KeyGap Tables Stack).
Qed.
End Qz217d.

Module Qz217e.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1925 Qz20c9 Qz1f55 Qz1427 Qz13e7 Qz13e5 Qz3 Qz2f5 Qz437 Qz13ce Qz436 Qz1bf Qz1c6 Qzd8a Qz113c Qz13c1 Qz2069 Qzf43 Qzf Qz17 Qz2a3 Qz90 Qz2ff Qz60f Qz62f Qz1911 Qz7e Qz9ff Qz50 Qz13e8 Qz1a3 Qz5 Qz166d Qz1d Qz1d5b Qz1a33 Qz162 Qz5f Qz4b.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guest_table dispatcher guestAst.






Example memory_route_keys:
keeps_key(builder_index_name true)after_builder_name frame_dispatch_call=true /\
keeps_key(builder_index_name false)after_builder_name frame_dispatch_call=true /\
keeps_key(strlit "bal_accounts")after_builder_name frame_dispatch_call=true.
Proof. vm_compute;repeat split;reflexivity. Qed.

Lemma memory_route_counter {F}(s:state 64 F) v:
read_memory_code s v ->counter_route(n2w v)=true.
Proof.
intros [->|[([->|[->|[->| ->]]] & _)|[->|[([|] & ->)|([->| ->] & _)]]]];vm_compute;reflexivity.
Qed.
End Qz217e.

Module Qz217f.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import BBCopy Qz20b5 Qz2100 Qz20fe Qz1a55 Qz1a48 Qz1f36 Qzd62 Qz3 Qz436 Qz191e Qz1bf Qzd8a Qzd57 Qz1ad0 Qz17 Qz2a3 Qz60f Qz1911 Qz7e Qz1a3 Qz5 Qz1d Qz9ec Qz1830.
Import Qz210a Qz1f41 Qz15e6 Qz1192 Qz11da Qz160c Qz160b Qz1cb5.
Import Qz216c Qz115a Qzdb.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.



Import Qz217a Qz217d Qz217e Qz20c9 Qz1925 Qz2095 Qzd2f Qzd6b Qzd6c Qz2069 Qz13e8 Qz13e7 Qz1a33 Qz2f5 Qz13e5 Qz162 Qz2ff Qz1427 Qz4b.
Theorem read_layout_step input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address lo kb (op:word 8):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let builder:=BuilderKeyBuffer buf in
let Live:=fun x:state 64 HostMemory=>floored_live x bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo in
let main:=function_body guestFn_process_unchecked_system_transaction in
mapped start ->base_addr start=n2w sourceBase ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
reached Qz1d.entry_call start main sys ->reached main sys driver head ->reached driver head frame_dispatch_call s ->
lower<=clock(snd(evaluate(main,sys))) ->
layout_funding start head s lower bs pl rows n bo arr tx log buf address msg fence first lo ->joint_live bs pl rows n bo arr tx log builder msg fence first s ->
w2n sponge_frontier<=w2n pl ->digit_workspace_before start pl ->
w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
w2n(block_key_address bs)+64<=w2n log ->installed_key_before start pl ->
eval s frame_opcode_fetch=Some(ValWord(w2w op)) ->evaluate(frame_dispatch_call,s)=(None,t) ->
((read_arithmetic op \/w2n op=92) \/read_memory_code s (w2n op)) ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
storage_layout start t bs pl rows n bo arr tx log buf address msg fence first lo kb.
Proof.
intros D start G builder Live main M Base U P Sys Path At Time Funding (Ix & (child & r & a & b & Fr & Lo & Gap & St & Links) & _)
Sponge Digits PL B After KeyGap Early Fetch Call Kind Layout.
destruct(layout_funded_frame start sys head s lower bs pl rows n bo arr tx log buf address msg fence first lo
M Base U P Sys Path At Time Funding)as(Arena & Ready & root & stack & ev & rec & tail & l & N & X & C & Buf).
pose proof(proj1(proj1 X))as(E & R & _).
pose proof St as(E' & R' & _).
unfold active_child in E,E';rewrite E in E';injection E' as <-;rewrite R in R';injection R' as <-.
pose proof(reached_trans _ _ _ _ _ _ Path At)as Visit.
pose proof(reached_trans _ _ _ _ _ _ Sys Visit)as Site.
pose proof(path_mapped _ _ _ _ M Site)as Ms.
pose proof(proj1(proj1 Ix))as Tables.
pose proof Tables as(hp & old & fresh & warm & Ptr & _ & Max & _).
destruct Kind as[Ar|Mem].
- destruct(beacon_read_interval input ctxt s0 k sys s t op bs pl tx msg fence first
(message_table_regions bs pl rows n bo arr tx log builder fence first) log D M Sys Visit Ar Fetch Call Digits Early PL KeyGap Tables
(ex_intro _ ev(ex_intro _ rec(conj Fr(conj Lo(conj Gap(proj1(proj1 X))))))))as(_ & Keys & _ & J & W).
refine(interval_storage_layout start s t bs pl rows n bo arr tx log buf address msg fence first lo kb Ms PL Call Keys _ J B After Layout).
intros h q H L Upper Safe;unfold heap_ptr_at in Ptr,H;rewrite Ptr in H;injection H as <-.
exact(W q L (N.le_trans _ _ _ Upper Max) Safe).
- destruct(memory_read_interval input ctxt s0 k s t (w2n op) ev rec hp D Site Mem (keccak_ready_at_dispatch start s M Base Site)
Ms Arena (proj1 X) Buf Fetch Fr Lo Gap Ptr Max Call)as(_ & Keys & W).
refine(interval_storage_layout start s t bs pl rows n bo arr tx log buf address msg fence first lo kb Ms PL Call _ _
(dispatch_counter_frame s t _ Ms Fetch (memory_route_counter s (w2n op) Mem) Call) B After Layout).
+ destruct memory_route_keys as(KT & KF & KA).
intros key I;apply List.in_app_iff in I as[I|[<-|[<-|[]]]].
* exact(Keys key I).
* exact(run_keeps_key _ _ (proj1 accounts_key_preserved)(frame_dispatch_call,s)(proj1 Ms)KA _ _ Call).
* exact(run_keeps_key _ _ (proj1 system_account_index_name)(frame_dispatch_call,s)(proj1 Ms)KF _ _ Call).
+ intros h q H L Upper Safe;unfold heap_ptr_at in Ptr,H;rewrite Ptr in H;injection H as <-.
apply W;lia.
Qed.
End Qz217f.
